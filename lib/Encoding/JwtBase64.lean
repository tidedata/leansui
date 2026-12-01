import Crypto.ZkLoginFail

/-!
# Base64 the way Sui's signatures read it

- `decode`: base64ct 1.8, strict and canonical. The standard alphabet with padding (multisig
  legacy keys) or the URL alphabet without padding (JWT headers, JWK moduli, WebAuthn
  challenges). A remainder of one character, characters outside the alphabet, wrong padding and
  non-zero trailing bits are all rejected.
- `encodeUrl`: base64ct URL-unpadded encoding (zkLogin nonces).
- `decodeBits`: fastcrypto-zkp `decode_base64_url(s, index_mod_4)`, the bit-level decoder for
  the slice of a JWT payload that holds the `iss` claim.

Ported from zui `src/crypto/sig/user.zig` (`base64Decode`) and `src/crypto/zk/b64.zig`.
-/

namespace JwtBase64

/-- The 6-bit value of `c` (64: not in the alphabet). -/
def value (c : UInt8) (url : Bool) : Nat :=
  if c >= 65 && c <= 90 then (c - 65).toNat
  else if c >= 97 && c <= 122 then (c - 97).toNat + 26
  else if c >= 48 && c <= 57 then (c - 48).toNat + 52
  else if c == 43 then (if url then 64 else 62)
  else if c == 47 then (if url then 64 else 63)
  else if c == 45 then (if url then 62 else 64)
  else if c == 95 then (if url then 63 else 64)
  else 64

/-- Decodes `s[o, o + n)`; `none` unless it is the canonical encoding of the result. -/
def decode (s : ByteArray) (o n : Nat) (url : Bool) : Option ByteArray := Id.run do
  let mut bodyLen := n
  if !url then
    if n % 4 != 0 then
      return none
    let mut pad := 0
    if n >= 1 && s[o + n - 1]! == 61 then
      pad := 1
    if n >= 2 && s[o + n - 2]! == 61 && pad == 1 then
      pad := 2
    bodyLen := n - pad
  if bodyLen % 4 == 1 then
    return none
  let mut out := ByteArray.emptyWithCapacity (bodyLen / 4 * 3 + 2)
  let mut acc : Nat := 0
  let mut bits : Nat := 0
  for i in [0:bodyLen] do
    let v := value s[o + i]! url
    if v == 64 then
      return none
    acc := acc * 64 + v
    bits := bits + 6
    if bits >= 8 then
      bits := bits - 8
      out := out.push (acc >>> bits).toUInt8
      acc := acc % (1 <<< bits)
  if acc != 0 then
    return none
  if !url then
    let wantPad := if bodyLen % 4 == 2 then 2 else if bodyLen % 4 == 3 then 1 else 0
    if n - bodyLen != wantPad then
      return none
  return some out

def decodeAll (s : ByteArray) (url : Bool) : Option ByteArray := decode s 0 s.size url

def alphabetUrl : ByteArray := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toUTF8

/-- URL-safe encoding without padding. -/
def encodeUrl (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (b.size * 4 / 3 + 4)
  let mut i := 0
  while i + 3 <= b.size do
    let v := (b[i]!.toNat <<< 16) ||| (b[i + 1]!.toNat <<< 8) ||| b[i + 2]!.toNat
    out := out.push alphabetUrl[(v >>> 18) % 64]!
    out := out.push alphabetUrl[(v >>> 12) % 64]!
    out := out.push alphabetUrl[(v >>> 6) % 64]!
    out := out.push alphabetUrl[v % 64]!
    i := i + 3
  let rem := b.size - i
  if rem == 1 then
    let v := b[i]!.toNat <<< 16
    out := out.push alphabetUrl[(v >>> 18) % 64]!
    out := out.push alphabetUrl[(v >>> 12) % 64]!
  else if rem == 2 then
    let v := (b[i]!.toNat <<< 16) ||| (b[i + 1]!.toNat <<< 8)
    out := out.push alphabetUrl[(v >>> 18) % 64]!
    out := out.push alphabetUrl[(v >>> 12) % 64]!
    out := out.push alphabetUrl[(v >>> 6) % 64]!
  return out

/-- Is `b[o, o + n)` valid UTF-8 (Rust's rules: no overlongs, no surrogates, at most U+10FFFF)? -/
def utf8Valid (b : ByteArray) (o n : Nat) : Bool := Id.run do
  let stop := o + n
  let mut i := o
  while i < stop do
    let c := b[i]!
    if c < 0x80 then
      i := i + 1
    else
      let need := if c >= 0xC2 && c <= 0xDF then 1 else if c >= 0xE0 && c <= 0xEF then 2
        else if c >= 0xF0 && c <= 0xF4 then 3 else 0
      if need == 0 || i + need >= stop then
        return false
      let c1 := b[i + 1]!
      let lo : UInt8 := if c == 0xE0 then 0xA0 else if c == 0xF0 then 0x90 else 0x80
      let hi : UInt8 := if c == 0xED then 0x9F else if c == 0xF4 then 0x8F else 0xBF
      if c1 < lo || c1 > hi then
        return false
      for k in [2:need + 1] do
        let ck := b[i + k]!
        if ck < 0x80 || ck > 0xBF then
          return false
      i := i + need + 1
  return true

def utf8ValidAll (b : ByteArray) : Bool := utf8Valid b 0 b.size

/-- fastcrypto-zkp `decode_base64_url(s, index_mod_4)`: `s` as a bit string with 0, 2 or 4
leading bits (index 0, 1, 2) and the matching trailing bits dropped; the bytes must be UTF-8.
Errors in Rust's order and wording. -/
def decodeBits (s : ByteArray) (indexMod4 : Nat) : ZkFail.Fail × ByteArray := Id.run do
  if s.size < 2 then
    return (ZkFail.general "Base64 string smaller than 2", ByteArray.empty)
  for c in s do
    if value c true == 64 then
      return (ZkFail.invalidInput, ByteArray.empty)
  let dropFront := if indexMod4 == 0 then 0 else if indexMod4 == 1 then 2 else if indexMod4 == 2 then 4 else 99
  if dropFront == 99 then
    return (ZkFail.general "Invalid first_char_offset", ByteArray.empty)
  -- (i + s.len() as u8 - 1) % 4 in wrapping u8 arithmetic
  let last := ((indexMod4 + s.size % 256 + 255) % 256) % 4
  let dropBack := if last == 3 then 0 else if last == 2 then 2 else if last == 1 then 4 else 99
  if dropBack == 99 then
    return (ZkFail.general "Invalid last_char_offset", ByteArray.empty)
  let total := s.size * 6
  let nbits := total - dropFront - dropBack
  if nbits % 8 != 0 then
    return (ZkFail.general "Invalid bits length", ByteArray.empty)
  let nbytes := nbits / 8
  let mut out := ByteArray.emptyWithCapacity nbytes
  for bi in [0:nbytes] do
    let mut byte : Nat := 0
    for bit in [0:8] do
      let pos := dropFront + bi * 8 + bit
      let d := value s[pos / 6]! true
      byte := byte * 2 + ((d >>> (5 - pos % 6)) % 2)
    out := out.push byte.toUInt8
  if !(utf8ValidAll out) then
    return (ZkFail.general "Invalid UTF8 string", ByteArray.empty)
  return (ZkFail.success, out)

end JwtBase64
