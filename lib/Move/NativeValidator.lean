import Fast
import Encoding.Bcs
import Crypto.Ed25519
import Crypto.Bls12381
import Move.NativeCrypto

/-!
# Sui Validator Metadata Validation (`0x3::validator::validate_metadata_bcs`) & Multiaddr Parser

Exact port of `zui/src/natives/{validator,multiaddr}.zig` (`sui-types::ValidatorMetadataV1::verify`,
`multiaddr 0.18.2`, `multibase 0.9.1`, `multihash 0.19`, `libp2p-identity 0.2`, `data-encoding 2.10`).
-/

namespace Move
namespace NativeValidator

open Move.NativeCrypto

def E_METADATA_INVALID_POP : UInt64 := 0
def E_METADATA_INVALID_PUBKEY : UInt64 := 1
def E_METADATA_INVALID_NET_PUBKEY : UInt64 := 2
def E_METADATA_INVALID_WORKER_PUBKEY : UInt64 := 3
def E_METADATA_INVALID_NET_ADDR : UInt64 := 4
def E_METADATA_INVALID_P2P_ADDR : UInt64 := 5
def E_METADATA_INVALID_PRIMARY_ADDR : UInt64 := 6
def E_METADATA_INVALID_WORKER_ADDR : UInt64 := 7

-- ============================================================================
-- Multiaddr Parser (`multiaddr 0.18.2`)
-- ============================================================================

namespace MKind
def none : UInt8 := 0
def ip4 : UInt8 := 1
def ip6 : UInt8 := 2
def dns : UInt8 := 3
def udp : UInt8 := 4
def other : UInt8 := 5
end MKind

private def parseUintMax (s : ByteArray) (maxVal : UInt64) : Option UInt64 := Id.run do
  if s.size == 0 then return none
  let mut i : Nat := 0
  if s[0]! == 43 then -- '+'
    if s.size == 1 then return none
    i := 1
  let mut v : UInt64 := 0
  while i < s.size do
    let c := s[i]!
    if c < 48 || c > 57 then return none
    let d := (c - 48).toUInt64
    if v > (maxVal - d) / 10 then return none
    v := v * 10 + d
    i := i + 1
  return some v

-- ---- Rust core::net IPv4 / IPv6 parser ----

private def hexDigitVal (ch : UInt8) (radix : UInt64) : Option UInt64 :=
  let v : UInt64 :=
    if ch >= 48 && ch <= 57 then (ch - 48).toUInt64
    else if ch >= 97 && ch <= 122 then (ch - 97 + 10).toUInt64
    else if ch >= 65 && ch <= 90 then (ch - 65 + 10).toUInt64
    else 99
  if v < radix then some v else none

private def readNetNumber (s : ByteArray) (i0 : Nat) (radix maxDigits : Nat) (maxVal : UInt64)
    (allowZeroPrefix : Bool) : Option (UInt64 × Nat) := Id.run do
  let leadZero := i0 < s.size && s[i0]! == 48
  let mut i := i0
  let mut r : UInt64 := 0
  let mut count : Nat := 0
  while i < s.size do
    match hexDigitVal s[i]! radix.toUInt64 with
    | none => break
    | some dg =>
      i := i + 1
      r := r * radix.toUInt64 + dg
      count := count + 1
      if count > maxDigits then return none
  if count == 0 || (!allowZeroPrefix && leadZero && count > 1) || r > maxVal then
    return none
  return some (r, i)

private def readIpv4At (s : ByteArray) (i0 : Nat) : Option Nat := Id.run do
  let mut i := i0
  for k in [0:4] do
    if k > 0 then
      if i >= s.size || s[i]! != 46 then return none -- '.'
      i := i + 1
    match readNetNumber s i 10 3 255 false with
    | none => return none
    | some (_, i1) => i := i1
  return some i

private def readIpv6Groups (s : ByteArray) (i0 limit : Nat) : Nat × Nat × Bool := Id.run do
  -- Returns (nextPos, numGroups, endedWithV4)
  let mut i := i0
  let mut g : Nat := 0
  while g < limit do
    if g + 1 < limit then
      let save := i
      let sepOk := if g == 0 then true else (i < s.size && s[i]! == 58) -- ':'
      if sepOk then
        let start4 := if g == 0 then i else i + 1
        match readIpv4At s start4 with
        | some i1 => return (i1, g + 2, true)
        | none => i := save
    let save := i
    if g > 0 then
      if i >= s.size || s[i]! != 58 then return (save, g, false)
      i := i + 1
    match readNetNumber s i 16 4 65535 true with
    | none => return (save, g, false)
    | some (_, i1) =>
      i := i1
      g := g + 1
  return (i, limit, false)

private def parseIp4 (s : ByteArray) : Bool :=
  if s.size > 15 then false
  else
    match readIpv4At s 0 with
    | some endPos => endPos == s.size
    | none => false

private def parseIp6 (s : ByteArray) : Bool :=
  let (i1, hn, hv4) := readIpv6Groups s 0 8
  if hn == 8 then i1 == s.size
  else if hv4 || i1 + 2 > s.size || s[i1]! != 58 || s[i1 + 1]! != 58 then false
  else
    let lim := 8 - (hn + 1)
    let (i2, _, _) := readIpv6Groups s (i1 + 2) lim
    i2 == s.size

-- ---- base-x (Base10 / Base36 / Base58) ----

private def baseXTable (alpha : ByteArray) : Array UInt8 := Id.run do
  let mut t : Array UInt8 := Array.replicate 256 0xff
  for i in [0:alpha.size] do
    t := t.set! alpha[i]!.toNat i.toUInt8
  return t

private def base58btcStr : ByteArray := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toUTF8
private def base58flickrStr : ByteArray := "123456789abcdefghijkmnopqrstuvwxyzABCDEFGHJKLMNPQRSTUVWXYZ".toUTF8
private def base10Str : ByteArray := "0123456789".toUTF8
private def base36LowerStr : ByteArray := "0123456789abcdefghijklmnopqrstuvwxyz".toUTF8
private def base36UpperStr : ByteArray := "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ".toUTF8

private def base58btcTbl : Array UInt8 := baseXTable base58btcStr
private def base58flickrTbl : Array UInt8 := baseXTable base58flickrStr
private def base10Tbl : Array UInt8 := baseXTable base10Str
private def base36LowerTbl : Array UInt8 := baseXTable base36LowerStr
private def base36UpperTbl : Array UInt8 := baseXTable base36UpperStr

private def baseXDecode (tbl : Array UInt8) (base : UInt64) (zeroCh : UInt8) (s : ByteArray) : Option ByteArray := Id.run do
  if s.size == 0 then return some ByteArray.empty
  let mut limbs : Array UInt64 := Array.replicate (s.size / 4 + 2) 0
  let mut nl : Nat := 1
  for i in [0:s.size] do
    let dv := tbl[s[i]!.toNat]!
    if dv == 0xff then return none
    let mut carry : UInt64 := dv.toUInt64
    for j in [0:nl] do
      carry := carry + limbs[j]! * base
      limbs := limbs.set! j (carry &&& 0xffffffff)
      carry := carry >>> 32
    if carry > 0 then
      limbs := limbs.set! nl carry
      nl := nl + 1
  let mut leaders : Nat := 0
  while leaders < s.size && s[leaders]! == zeroCh do
    leaders := leaders + 1
  let mut nb : Nat := nl * 4
  while nb > 0 do
    let idx := nb - 1
    let bval := ((limbs[idx / 4]! >>> ((8 * (idx % 4)).toUInt64)) &&& 0xff).toUInt8
    if bval != 0 then break
    nb := nb - 1
  let mut out := ByteArray.emptyWithCapacity (leaders + nb)
  for _ in [0:leaders] do out := out.push 0
  for k in [0:nb] do
    let idx := nb - 1 - k
    let bval := ((limbs[idx / 4]! >>> ((8 * (idx % 4)).toUInt64)) &&& 0xff).toUInt8
    out := out.push bval
  return some out

-- ---- data-encoding 2.10 ----

private structure DataEnc where
  bit : Nat
  pad : Bool
  vals : Array UInt8
  deriving Inhabited

private def mkDataEnc (syms trFrom trTo : String) (pad : Bool) : DataEnc := Id.run do
  let sb := syms.toUTF8
  let fb := trFrom.toUTF8
  let tb := trTo.toUTF8
  let mut bit : Nat := 1
  let mut p : Nat := 2
  while p < sb.size do
    p := p * 2
    bit := bit + 1
  let mut vals : Array UInt8 := Array.replicate 256 0xff
  for i in [0:sb.size] do
    vals := vals.set! sb[i]!.toNat i.toUInt8
  for i in [0:fb.size] do
    vals := vals.set! fb[i]!.toNat vals[tb[i]!.toNat]!
  if pad then vals := vals.set! 61 0x80 -- '='
  return ⟨bit, pad, vals⟩

private def lowerAz : String := "abcdefghijklmnopqrstuvwxyz"
private def upperAz : String := "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
private def b32l : String := "abcdefghijklmnopqrstuvwxyz234567"
private def b32u : String := "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567"
private def b32hl : String := "0123456789abcdefghijklmnopqrstuv"
private def b32hu : String := "0123456789ABCDEFGHIJKLMNOPQRSTUV"
private def b64s : String := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
private def b64u : String := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
private def upperAV : String := "ABCDEFGHIJKLMNOPQRSTUV"
private def lowerAV : String := "abcdefghijklmnopqrstuv"

private def encBase2 : DataEnc := mkDataEnc "01" "" "" false
private def encBase8 : DataEnc := mkDataEnc "01234567" "" "" false
private def encHexLower : DataEnc := mkDataEnc "0123456789abcdef" "ABCDEF" "abcdef" false
private def encHexUpper : DataEnc := mkDataEnc "0123456789ABCDEF" "abcdef" "ABCDEF" false
private def encBase32Lower : DataEnc := mkDataEnc b32l upperAz lowerAz false
private def encBase32Upper : DataEnc := mkDataEnc b32u lowerAz upperAz false
private def encBase32PadLower : DataEnc := mkDataEnc b32l upperAz lowerAz true
private def encBase32PadUpper : DataEnc := mkDataEnc b32u lowerAz upperAz true
private def encBase32HexLower : DataEnc := mkDataEnc b32hl upperAV lowerAV false
private def encBase32HexUpper : DataEnc := mkDataEnc b32hu lowerAV upperAV false
private def encBase32HexPadLower : DataEnc := mkDataEnc b32hl upperAV lowerAV true
private def encBase32HexPadUpper : DataEnc := mkDataEnc b32hu lowerAV upperAV true
private def encBase32Z : DataEnc := mkDataEnc "ybndrfg8ejkmcpqxot1uwisza345h769" "" "" false
private def encBase64 : DataEnc := mkDataEnc b64s "" "" false
private def encBase64Pad : DataEnc := mkDataEnc b64s "" "" true
private def encBase64Url : DataEnc := mkDataEnc b64u "" "" false
private def encBase64UrlPad : DataEnc := mkDataEnc b64u "" "" true
private def encBase32Onion : DataEnc := mkDataEnc b32u "" "" true

private def decodeRun (e : DataEnc) (inp : ByteArray) (start len : Nat) (out0 : ByteArray) : Option ByteArray := Id.run do
  let bit := e.bit
  if (bit * len) % 8 >= bit then return none
  let maxSym : UInt64 := (1 : UInt64) <<< bit.toUInt64
  let mut acc : UInt64 := 0
  let mut nbits : Nat := 0
  let mut out := out0
  for i in [0:len] do
    let v := e.vals[inp[start + i]!.toNat]!.toUInt64
    if v >= maxSym then return none
    acc := (acc <<< bit.toUInt64) ||| v
    nbits := nbits + bit
    if nbits >= 8 then
      nbits := nbits - 8
      out := out.push (acc >>> nbits.toUInt64).toUInt8
      acc := acc &&& (((1 : UInt64) <<< nbits.toUInt64) - 1)
  if 8 % bit != 0 && nbits != 0 && acc != 0 then return none
  return some out

private def dataDecode (e : DataEnc) (inp : ByteArray) : Option ByteArray := Id.run do
  if !e.pad then
    return decodeRun e inp 0 inp.size (ByteArray.emptyWithCapacity (inp.size * e.bit / 8 + 1))
  let dec : Nat := if e.bit == 4 then 2 else if e.bit == 6 then 4 else 8
  if inp.size % dec != 0 then return none
  let mut out := ByteArray.emptyWithCapacity (inp.size * e.bit / 8 + 1)
  let mut i : Nat := 0
  while i < inp.size do
    let mut cnt : Nat := 0
    while cnt < dec && e.vals[inp[i + dec - 1 - cnt]!.toNat]! == 0x80 do
      cnt := cnt + 1
    let len := dec - cnt
    if len == 0 || (e.bit * len) % 8 >= e.bit then return none
    match decodeRun e inp i len out with
    | none => return none
    | some o2 => out := o2
    i := i + dec
  return some out

private def asciiLowerBytes (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [0:b.size] do
    let c := b[i]!
    out := out.push (if c >= 65 && c <= 90 then c + 32 else c)
  return out

private def asciiUpperBytes (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [0:b.size] do
    let c := b[i]!
    out := out.push (if c >= 97 && c <= 122 then c - 32 else c)
  return out

private def multibaseDecode (s : ByteArray) : Option ByteArray :=
  if s.size == 0 then none
  else
    let c := s[0]!
    let rest := s.extract 1 s.size
    if c == 0 then some rest
    else if c == 48 then dataDecode encBase2 rest -- '0'
    else if c == 55 then dataDecode encBase8 rest -- '7'
    else if c == 57 then baseXDecode base10Tbl 10 48 rest -- '9'
    else if c == 102 then dataDecode encHexLower rest -- 'f'
    else if c == 70 then dataDecode encHexUpper rest -- 'F'
    else if c == 98 then dataDecode encBase32Lower rest -- 'b'
    else if c == 66 then dataDecode encBase32Upper rest -- 'B'
    else if c == 99 then dataDecode encBase32PadLower rest -- 'c'
    else if c == 67 then dataDecode encBase32PadUpper rest -- 'C'
    else if c == 118 then dataDecode encBase32HexLower rest -- 'v'
    else if c == 86 then dataDecode encBase32HexUpper rest -- 'V'
    else if c == 116 then dataDecode encBase32HexPadLower rest -- 't'
    else if c == 84 then dataDecode encBase32HexPadUpper rest -- 'T'
    else if c == 104 then dataDecode encBase32Z rest -- 'h'
    else if c == 107 then baseXDecode base36LowerTbl 36 48 (asciiLowerBytes rest) -- 'k'
    else if c == 75 then baseXDecode base36UpperTbl 36 48 (asciiUpperBytes rest) -- 'K'
    else if c == 90 then baseXDecode base58flickrTbl 58 49 rest -- 'Z'
    else if c == 122 then baseXDecode base58btcTbl 58 49 rest -- 'z'
    else if c == 109 then dataDecode encBase64 rest -- 'm'
    else if c == 77 then dataDecode encBase64Pad rest -- 'M'
    else if c == 117 then dataDecode encBase64Url rest -- 'u'
    else if c == 85 then dataDecode encBase64UrlPad rest -- 'U'
    else none

private def readVarint64 (b : ByteArray) (pos0 : Nat) : Option (UInt64 × Nat) := Id.run do
  let mut n : UInt64 := 0
  let mut pos := pos0
  for i in [0:10] do
    if pos >= b.size then return none
    let byte := b[pos]!
    pos := pos + 1
    let shift : UInt64 := (7 * i).toUInt64
    if shift < 64 then
      n := n ||| ((byte &&& 0x7f).toUInt64 <<< shift)
    if (byte &&& 0x80) == 0 then
      if byte == 0 && i > 0 then return none
      return some (n, pos)
  return none

private def parseMultihash (b : ByteArray) : Option (UInt64 × Nat) :=
  match readVarint64 b 0 with
  | none => none
  | some (code, p1) =>
    match readVarint64 b p1 with
    | none => none
    | some (sz, p2) =>
      if sz > 64 || (b.size - p2).toUInt64 != sz then none
      else some (code, sz.toNat)

private def isPeerId (b : ByteArray) : Bool :=
  match parseMultihash b with
  | none => false
  | some (code, dlen) => code == 0x12 || (code == 0 && dlen <= 42)

private def parseOnion (s : ByteArray) (b32Len : Nat) : Bool := Id.run do
  let mut up := ByteArray.emptyWithCapacity (s.size * 3)
  let mut i : Nat := 0
  while i < s.size do
    let c0 := s[i]!
    if c0 < 0x80 then
      let c := if c0 >= 97 && c0 <= 122 then c0 - 32 else c0
      up := up.push c
      i := i + 1
    else if (c0 &&& 0xe0) == 0xc0 && i + 1 < s.size then
      let cp := ((c0 &&& 0x1f).toNat <<< 6) ||| (s[i + 1]! &&& 0x3f).toNat
      if cp == 0x131 then up := up.push 73 -- 'I'
      else if cp == 0x17f then up := up.push 83 -- 'S'
      else if cp == 0xdf then up := (up.push 83).push 83 -- "SS"
      else return false
      i := i + 2
    else if (c0 &&& 0xf0) == 0xe0 && i + 2 < s.size then
      let cp := ((c0 &&& 0x0f).toNat <<< 12) ||| ((s[i + 1]! &&& 0x3f).toNat <<< 6) ||| (s[i + 2]! &&& 0x3f).toNat
      if cp == 0xfb00 then up := up ++ "FF".toUTF8
      else if cp == 0xfb01 then up := up ++ "FI".toUTF8
      else if cp == 0xfb02 then up := up ++ "FL".toUTF8
      else if cp == 0xfb03 then up := up ++ "FFI".toUTF8
      else if cp == 0xfb04 then up := up ++ "FFL".toUTF8
      else if cp == 0xfb05 || cp == 0xfb06 then up := up ++ "ST".toUTF8
      else return false
      i := i + 3
    else
      return false
  -- split on ':'
  let mut colonIdx : Option Nat := none
  for k in [0:up.size] do
    if up[k]! == 58 then
      match colonIdx with
      | none => colonIdx := some k
      | some _ => return false -- more than one ':'
  match colonIdx with
  | none => return false
  | some ci =>
    if ci != b32Len then return false
    let b32 := up.extract 0 ci
    let portStr := up.extract (ci + 1) up.size
    match parseUintMax portStr 65535 with
    | none => return false
    | some pv =>
      if pv == 0 then return false
      return (dataDecode encBase32Onion b32).isSome

private def parsePercentUtf8 (s : ByteArray) : Bool := Id.run do
  let mut out := ByteArray.emptyWithCapacity s.size
  let mut i : Nat := 0
  while i < s.size do
    if s[i]! == 37 && i + 2 < s.size then -- '%'
      match hexDigitVal s[i + 1]! 16, hexDigitVal s[i + 2]! 16 with
      | some h, some l =>
        out := out.push (h * 16 + l).toUInt8
        i := i + 3
        continue
      | _, _ => ()
    out := out.push s[i]!
    i := i + 1
  return Bcs.utf8Valid out 0 out.size

private def splitSlash (s : ByteArray) : Array ByteArray := Id.run do
  let mut parts : Array ByteArray := #[]
  let mut start : Nat := 0
  for i in [0:s.size] do
    if s[i]! == 47 then -- '/'
      parts := parts.push (s.extract start i)
      start := i + 1
  parts := parts.push (s.extract start s.size)
  return parts

private def isZeroArgProto (name : String) : Bool :=
  name == "tls" || name == "noise" || name == "udt" || name == "utp" ||
  name == "http" || name == "https" || name == "quic" || name == "quic-v1" ||
  name == "webtransport" || name == "ws" || name == "wss" ||
  name == "p2p-websocket-star" || name == "p2p-webrtc-star" ||
  name == "webrtc-direct" || name == "p2p-webrtc-direct" ||
  name == "p2p-circuit" || name == "p2p-stardust" || name == "webrtc"

def multiaddrCheck (s : ByteArray) (requireAnemo : Bool) : Bool := Id.run do
  let parts := splitSlash s
  if parts.size == 0 || parts[0]!.size != 0 then return false
  let mut first := MKind.none
  let mut second := MKind.none
  let mut idx : Nat := 1
  let mut protoCount : Nat := 0
  while idx < parts.size do
    let name := String.fromUTF8! parts[idx]!
    idx := idx + 1
    let mut k := MKind.other
    if isZeroArgProto name then
      k := MKind.other
    else
      if idx >= parts.size then return false
      let v := parts[idx]!
      idx := idx + 1
      if name == "ip4" then
        if !(parseIp4 v) then return false
        k := MKind.ip4
      else if name == "ip6" then
        if !(parseIp6 v) then return false
        k := MKind.ip6
      else if name == "udp" then
        if (parseUintMax v 65535).isNone then return false
        k := MKind.udp
      else if name == "tcp" || name == "dccp" || name == "sctp" then
        if (parseUintMax v 65535).isNone then return false
      else if name == "memory" then
        if (parseUintMax v 0xffffffffffffffff).isNone then return false
      else if name == "ipcidr" then
        if (parseUintMax v 255).isNone then return false
      else if name == "dns" then
        k := MKind.dns
      else if name == "dns4" || name == "dns6" || name == "dnsaddr" ||
              name == "unix" || name == "ip6zone" || name == "sni" then
        k := MKind.other
      else if name == "p2p" || name == "ipfs" then
        match baseXDecode base58btcTbl 58 49 v with
        | none => return false
        | some d => if !(isPeerId d) then return false
      else if name == "onion" then
        if !(parseOnion v 16) then return false
      else if name == "onion3" then
        if !(parseOnion v 56) then return false
      else if name == "x-parity-ws" || name == "x-parity-wss" then
        if !(parsePercentUtf8 v) then return false
      else if name == "certhash" then
        match multibaseDecode v with
        | none => return false
        | some d => if (parseMultihash d).isNone then return false
      else if name == "garlic64" then
        if v.size < 516 || v.size > 616 then return false
        let mut r := ByteArray.emptyWithCapacity v.size
        for j in [0:v.size] do
          let ch := v[j]!
          r := r.push (if ch == 45 then 43 else if ch == 126 then 47 else ch)
        if (dataDecode encBase64 r).isNone then return false
      else if name == "garlic32" then
        if v.size < 55 && v.size != 52 then return false
        if (dataDecode encBase32Lower v).isNone then return false
      else
        return false
    if protoCount == 0 then first := k
    else if protoCount == 1 then second := k
    protoCount := protoCount + 1
  if !requireAnemo then return true
  return (first == MKind.ip4 || first == MKind.ip6 || first == MKind.dns) && second == MKind.udp

-- ============================================================================
-- `ValidatorMetadataV1` BCS Decode & Verify
-- ============================================================================

private structure ValMeta where
  suiAddress : ByteArray
  protocolPubkey : ByteArray
  networkPubkey : ByteArray
  workerPubkey : ByteArray
  pop : ByteArray
  netAddress : ByteArray
  p2pAddress : ByteArray
  primaryAddress : ByteArray
  workerAddress : ByteArray
  nextProtocolPubkey : Option ByteArray
  nextPop : Option ByteArray
  nextNetworkPubkey : Option ByteArray
  nextWorkerPubkey : Option ByteArray
  nextNetAddress : Option ByteArray
  nextP2pAddress : Option ByteArray
  nextPrimaryAddress : Option ByteArray
  nextWorkerAddress : Option ByteArray
  deriving Inhabited

private def rdVecU8 (b : ByteArray) (pos : Nat) : Option (ByteArray × Nat) :=
  let r := Bcs.uleb32 b (Bcs.start pos)
  if !r.cur.ok || r.cur.pos + r.val > b.size then none
  else some (b.extract r.cur.pos (r.cur.pos + r.val), r.cur.pos + r.val)

private def rdStr (b : ByteArray) (pos : Nat) : Option (ByteArray × Nat) :=
  match rdVecU8 b pos with
  | none => none
  | some (s, p) => if Bcs.utf8Valid s 0 s.size then some (s, p) else none

private def rdOptBytes (b : ByteArray) (pos : Nat) (isStr : Bool) : Option (Option ByteArray × Nat) :=
  if pos >= b.size then none
  else
    let t := b[pos]!
    if t == 0 then some (none, pos + 1)
    else if t == 1 then
      let res := if isStr then rdStr b (pos + 1) else rdVecU8 b (pos + 1)
      match res with
      | none => none
      | some (s, p) => some (some s, p)
    else none

private def decodeValMeta (b : ByteArray) : Option ValMeta := Id.run do
  if b.size < 32 then return none
  let suiAddress := b.extract 0 32
  let mut p : Nat := 32
  let mut protocolPubkey := ByteArray.empty
  match rdVecU8 b p with | none => return none | some (v, p1) => protocolPubkey := v; p := p1
  let mut networkPubkey := ByteArray.empty
  match rdVecU8 b p with | none => return none | some (v, p1) => networkPubkey := v; p := p1
  let mut workerPubkey := ByteArray.empty
  match rdVecU8 b p with | none => return none | some (v, p1) => workerPubkey := v; p := p1
  let mut pop := ByteArray.empty
  match rdVecU8 b p with | none => return none | some (v, p1) => pop := v; p := p1
  match rdStr b p with | none => return none | some (_, p1) => p := p1 -- name
  match rdStr b p with | none => return none | some (_, p1) => p := p1 -- description
  match rdStr b p with | none => return none | some (_, p1) => p := p1 -- image_url
  match rdStr b p with | none => return none | some (_, p1) => p := p1 -- project_url
  let mut netAddress := ByteArray.empty
  match rdStr b p with | none => return none | some (v, p1) => netAddress := v; p := p1
  let mut p2pAddress := ByteArray.empty
  match rdStr b p with | none => return none | some (v, p1) => p2pAddress := v; p := p1
  let mut primaryAddress := ByteArray.empty
  match rdStr b p with | none => return none | some (v, p1) => primaryAddress := v; p := p1
  let mut workerAddress := ByteArray.empty
  match rdStr b p with | none => return none | some (v, p1) => workerAddress := v; p := p1
  let mut nextProtocolPubkey : Option ByteArray := none
  match rdOptBytes b p false with | none => return none | some (v, p1) => nextProtocolPubkey := v; p := p1
  let mut nextPop : Option ByteArray := none
  match rdOptBytes b p false with | none => return none | some (v, p1) => nextPop := v; p := p1
  let mut nextNetworkPubkey : Option ByteArray := none
  match rdOptBytes b p false with | none => return none | some (v, p1) => nextNetworkPubkey := v; p := p1
  let mut nextWorkerPubkey : Option ByteArray := none
  match rdOptBytes b p false with | none => return none | some (v, p1) => nextWorkerPubkey := v; p := p1
  let mut nextNetAddress : Option ByteArray := none
  match rdOptBytes b p true with | none => return none | some (v, p1) => nextNetAddress := v; p := p1
  let mut nextP2pAddress : Option ByteArray := none
  match rdOptBytes b p true with | none => return none | some (v, p1) => nextP2pAddress := v; p := p1
  let mut nextPrimaryAddress : Option ByteArray := none
  match rdOptBytes b p true with | none => return none | some (v, p1) => nextPrimaryAddress := v; p := p1
  let mut nextWorkerAddress : Option ByteArray := none
  match rdOptBytes b p true with | none => return none | some (v, p1) => nextWorkerAddress := v; p := p1
  -- extra_fields: id (32B) + size (u64) = 40B, nothing trailing
  if p + 40 != b.size then return none
  return some ⟨suiAddress, protocolPubkey, networkPubkey, workerPubkey, pop,
               netAddress, p2pAddress, primaryAddress, workerAddress,
               nextProtocolPubkey, nextPop, nextNetworkPubkey, nextWorkerPubkey,
               nextNetAddress, nextP2pAddress, nextPrimaryAddress, nextWorkerAddress⟩

private def popOk (pk : Bls.G2A) (sig : Bls.G1A) (addr : ByteArray) : Bool :=
  if !(Bls.publicKeyValid pk) then false
  else
    let hdr := ((((ByteArray.emptyWithCapacity 141).push 5).push 0).push 0).push 0x80 |>.push 0x01
    let msg := hdr ++ blsG2Compress pk ++ addr ++ Fast.zeroed 8 8
    Bls.coreVerify pk msg sig

private def edKeyOk (b : ByteArray) : Bool :=
  b.size == 32 && (Ed25519.Point.decode b).isSome

private def bytesEq (a b : ByteArray) : Bool :=
  a.size == b.size && Fast.sameAt a 0 b 0 a.size

/-- Returns: `100` = ok, `99` = MALFORMED (VM error), `0..7` = abort code. -/
def validateMetadataBcs (bytes : ByteArray) (metadataV2 : Bool) : Nat := Id.run do
  let mut m : ValMeta := default
  match decodeValMeta bytes with | none => return 99 | some v => m := v
  let mut pk : Bls.G2A := default
  match Bls.publicKeyOfBytes m.protocolPubkey with | none => return E_METADATA_INVALID_PUBKEY.toNat | some v => pk := v
  let mut pop : Bls.G1A := default
  match Bls.signatureOfBytes m.pop with | none => return E_METADATA_INVALID_POP.toNat | some v => pop := v
  if !(popOk pk pop m.suiAddress) then return E_METADATA_INVALID_POP.toNat

  if !(edKeyOk m.networkPubkey) then return E_METADATA_INVALID_NET_PUBKEY.toNat
  if !(edKeyOk m.workerPubkey) then return E_METADATA_INVALID_WORKER_PUBKEY.toNat
  if bytesEq m.networkPubkey m.workerPubkey then return E_METADATA_INVALID_WORKER_PUBKEY.toNat

  if !(multiaddrCheck m.netAddress false) then return E_METADATA_INVALID_NET_ADDR.toNat
  if !(multiaddrCheck m.p2pAddress true) then return E_METADATA_INVALID_P2P_ADDR.toNat
  if !(multiaddrCheck m.primaryAddress true) then return E_METADATA_INVALID_PRIMARY_ADDR.toNat
  if !(multiaddrCheck m.workerAddress true) then return E_METADATA_INVALID_WORKER_ADDR.toNat

  let nextPkOpt : Option Bls.G2A :=
    match m.nextProtocolPubkey with
    | none => none
    | some b => Bls.publicKeyOfBytes b
  if m.nextProtocolPubkey.isSome && nextPkOpt.isNone then return E_METADATA_INVALID_PUBKEY.toNat
  let nextPopOpt : Option Bls.G1A :=
    match m.nextPop with
    | none => none
    | some b => Bls.signatureOfBytes b
  if m.nextPop.isSome && nextPopOpt.isNone then return E_METADATA_INVALID_POP.toNat
  match nextPkOpt with
  | some npk =>
    match nextPopOpt with
    | none => return E_METADATA_INVALID_POP.toNat
    | some np =>
      if !(popOk npk np m.suiAddress) then return E_METADATA_INVALID_POP.toNat
  | none => ()

  match m.nextNetworkPubkey with
  | some b => if !(edKeyOk b) then return E_METADATA_INVALID_NET_PUBKEY.toNat
  | none => ()
  match m.nextWorkerPubkey with
  | some b => if !(edKeyOk b) then return E_METADATA_INVALID_WORKER_PUBKEY.toNat
  | none => ()

  if !metadataV2 then
    match m.nextNetworkPubkey, m.nextWorkerPubkey with
    | some nn, some nw => if bytesEq nn nw then return E_METADATA_INVALID_WORKER_PUBKEY.toNat
    | _, _ => ()
  else
    match m.nextNetworkPubkey, m.nextWorkerPubkey with
    | some nn, some nw => if bytesEq nn nw then return E_METADATA_INVALID_WORKER_PUBKEY.toNat
    | some nn, none => if bytesEq nn m.workerPubkey then return E_METADATA_INVALID_NET_PUBKEY.toNat
    | none, some nw => if bytesEq nw m.networkPubkey then return E_METADATA_INVALID_WORKER_PUBKEY.toNat
    | none, none => ()

  match m.nextNetAddress with
  | some s => if !(multiaddrCheck s false) then return E_METADATA_INVALID_NET_ADDR.toNat
  | none => ()
  match m.nextP2pAddress with
  | some s => if !(multiaddrCheck s true) then return E_METADATA_INVALID_P2P_ADDR.toNat
  | none => ()
  match m.nextPrimaryAddress with
  | some s => if !(multiaddrCheck s true) then return E_METADATA_INVALID_PRIMARY_ADDR.toNat
  | none => ()
  match m.nextWorkerAddress with
  | some s => if !(multiaddrCheck s true) then return E_METADATA_INVALID_WORKER_ADDR.toNat
  | none => ()

  return 100

end NativeValidator
end Move
