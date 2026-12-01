import Fast
import Crypto.Sha256
import Crypto.Sha512

/-!
# RSA Signature Verification (RFC 8017)

Pure Lean 4 arbitrary-precision Montgomery modular exponentiation (`modPow` over 64-bit
limbs using `Fast.mulHi`, supporting 1024/2048/3072/4096-bit and larger odd moduli),
together with **RSASSA-PKCS1-v1_5** (SHA-256, SHA-384, SHA-512) and **RSASSA-PSS**
(SHA-256, SHA-384, SHA-512, MGF1) verification for X.509 certificates and TLS 1.3
`CertificateVerify`.
-/

namespace Rsa

inductive HashAlg where
  | sha256
  | sha384
  | sha512
  deriving Inhabited

def HashAlg.hash (alg : HashAlg) (data : ByteArray) : ByteArray :=
  match alg with
  | .sha256 => Sha256.hash data
  | .sha384 => Sha384.hash data
  | .sha512 => Sha512.hash data

def HashAlg.digestLen (alg : HashAlg) : Nat :=
  match alg with
  | .sha256 => 32
  | .sha384 => 48
  | .sha512 => 64

-- ------------------------------------------------------------------ big-integer helpers

/-- Drops leading `0x00` bytes from a big-endian unsigned integer encoding. -/
def stripZeros (b : ByteArray) : ByteArray := Id.run do
  let mut i := 0
  while i < b.size && b[i]! == 0 do
    i := i + 1
  return b.extract i b.size

/-- Exact bit length of a big-endian unsigned integer. -/
def bitLength (b : ByteArray) : Nat := Id.run do
  let s := stripZeros b
  if s.size == 0 then
    return 0
  let top := s[0]!.toNat
  let mut bits := 0
  let mut v := top
  while v > 0 do
    bits := bits + 1
    v := v >>> 1
  return (s.size - 1) * 8 + bits

/-- Big-endian bytes into `k` little-endian 64-bit limbs. Requires `b.size <= 8 * k`. -/
def ofBeBytes (b : ByteArray) (k : Nat) : Array UInt64 := Id.run do
  let mut limbs : Array UInt64 := Array.replicate k 0
  let n := b.size
  for i in [0:n] do
    let bytePos := n - 1 - i
    let limbIdx := i / 8
    if limbIdx < k then
      let shift := ((i % 8) * 8).toUInt64
      limbs := limbs.set! limbIdx (limbs[limbIdx]! ||| (b[bytePos]!.toUInt64 <<< shift))
  return limbs

/-- Little-endian 64-bit limbs into `len` big-endian bytes. -/
def toBeBytes (limbs : Array UInt64) (len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    let rev := len - 1 - i
    let limbIdx := rev / 8
    let shift := ((rev % 8) * 8).toUInt64
    let v : UInt64 := if limbIdx < limbs.size then limbs[limbIdx]! else 0
    out := out.push (v >>> shift).toUInt8
  return out

/-- Whether `a >= b` for two `k`-limb little-endian numbers. -/
def ge (a b : Array UInt64) : Bool := Id.run do
  let mut i := a.size
  while i > 0 do
    i := i - 1
    let ai := a[i]!
    let bi := b[i]!
    if ai != bi then
      return ai > bi
  return true

/-- `a - b` modulo `2^(64*k)` for two `k`-limb little-endian numbers. -/
def subRaw (a b : Array UInt64) : Array UInt64 := Id.run do
  let k := a.size
  let mut out : Array UInt64 := Array.emptyWithCapacity k
  let mut borrow : UInt64 := 0
  for i in [0:k] do
    let ai := a[i]!
    let bi := b[i]!
    let d1 := ai - bi
    let b1 := Fast.bit (ai < bi)
    let d2 := d1 - borrow
    let b2 := Fast.bit (d1 < borrow)
    out := out.push d2
    borrow := b1 + b2
  return out

/-- `(a + b) mod m` for `a, b < m` (`k` limbs). -/
def addMod (m a b : Array UInt64) : Array UInt64 := Id.run do
  let k := m.size
  let mut out : Array UInt64 := Array.emptyWithCapacity k
  let mut carry : UInt64 := 0
  for i in [0:k] do
    let ai := a[i]!
    let bi := b[i]!
    let s1 := ai + bi
    let c1 := Fast.bit (s1 < ai)
    let s2 := s1 + carry
    let c2 := Fast.bit (s2 < carry)
    out := out.push s2
    carry := c1 + c2
  if carry != 0 || ge out m then
    return subRaw out m
  return out

/-- `-m0⁻¹ mod 2⁶⁴` for odd `m0`, by Newton's iteration. -/
def montInv64 (m0 : UInt64) : UInt64 := Id.run do
  let mut y : UInt64 := 1
  for _ in [0:6] do
    y := y * (2 - m0 * y)
  return 0 - y

/-- Coarsely Integrated Operand Scanning (CIOS) Montgomery product:
`a * b * R⁻¹ mod m` where `R = 2^(64*k)`, `m` is odd of `k` limbs, and `a, b < m`. -/
def montMul (m : Array UInt64) (inv : UInt64) (a b : Array UInt64) : Array UInt64 := Id.run do
  let k := m.size
  let mut t : Array UInt64 := Array.replicate (k + 2) 0
  for i in [0:k] do
    let bi := b[i]!
    let mut c : UInt64 := 0
    for j in [0:k] do
      let aj := a[j]!
      let lo := aj * bi
      let hi := Fast.mulHi aj bi
      let s1 := lo + t[j]!
      let c1 := Fast.bit (s1 < lo)
      let s2 := s1 + c
      let c2 := Fast.bit (s2 < c)
      t := t.set! j s2
      c := hi + c1 + c2
    let sTop := t[k]! + c
    let cTop := Fast.bit (sTop < c)
    t := t.set! k sTop
    t := t.set! (k + 1) (t[k + 1]! + cTop)
    -- Montgomery reduction step: add q * m so t[0] becomes 0, shift right by 1 limb
    let q := t[0]! * inv
    let m0 := m[0]!
    let lo0 := q * m0
    let hi0 := Fast.mulHi q m0
    let s0 := t[0]! + lo0
    let mut c2 := hi0 + Fast.bit (s0 < lo0)
    for j in [1:k] do
      let mj := m[j]!
      let lo := q * mj
      let hi := Fast.mulHi q mj
      let s1 := lo + t[j]!
      let c1 := Fast.bit (s1 < lo)
      let s2 := s1 + c2
      let c2b := Fast.bit (s2 < c2)
      t := t.set! (j - 1) s2
      c2 := hi + c1 + c2b
    let sK := t[k]! + c2
    let cK := Fast.bit (sK < c2)
    t := t.set! (k - 1) sK
    t := t.set! k (t[k + 1]! + cK)
    t := t.set! (k + 1) 0
  let mut out : Array UInt64 := Array.emptyWithCapacity k
  for i in [0:k] do
    out := out.push t[i]!
  if t[k]! != 0 || ge out m then
    return subRaw out m
  return out

/-- Precomputes `(inv, R mod m, R² mod m)` for odd `k`-limb modulus `m` with `m[k-1] != 0`. -/
def montSetup (m : Array UInt64) : UInt64 × Array UInt64 × Array UInt64 := Id.run do
  let k := m.size
  let inv := montInv64 m[0]!
  -- Find highest set bit in top limb so `1 << topBit < m`
  let topWord := m[k - 1]!
  let mut topBit : Nat := 63
  while topBit > 0 && ((topWord >>> topBit.toUInt64) &&& 1) == 0 do
    topBit := topBit - 1
  let mut rModM : Array UInt64 := Array.replicate k 0
  rModM := rModM.set! (k - 1) ((1 : UInt64) <<< topBit.toUInt64)
  for _ in [0:64 - topBit] do
    rModM := addMod m rModM rModM
  -- base = 2^64 * R mod m (only 64 doublings)
  let mut base := rModM
  for _ in [0:64] do
    base := addMod m base base
  -- R² mod m = 2^(64*k) * R mod m by binary exponentiation on `k`
  let mut acc := rModM
  let mut cur := base
  let mut rem := k
  while rem > 0 do
    if rem % 2 == 1 then
      acc := montMul m inv acc cur
    rem := rem / 2
    if rem > 0 then
      cur := montMul m inv cur cur
  return (inv, rModM, acc)

/-- Computes `base^exp mod modulus` for big-endian unsigned integers, requiring an odd modulus
`>= 3`, non-zero exponent, and `base < modulus`. Returns big-endian bytes of exact length
`(stripZeros modulus).size`, or `none` if inputs are invalid. -/
def modPow (baseBytes expBytes modBytes : ByteArray) : Option ByteArray := Id.run do
  let n := stripZeros modBytes
  let e := stripZeros expBytes
  let b := stripZeros baseBytes
  if n.size == 0 || e.size == 0 then
    return none
  -- modulus must be odd and >= 3
  if (n[n.size - 1]! &&& 1) == 0 then
    return none
  if n.size == 1 && n[0]! < 3 then
    return none
  if b.size > n.size then
    return none
  let k := (n.size + 7) / 8
  let m := ofBeBytes n k
  let bl := ofBeBytes b k
  if ge bl m then
    return none
  let (inv, rModM, r2ModM) := montSetup m
  let baseMont := montMul m inv bl r2ModM
  let mut acc := rModM
  let mut started := false
  for byteIdx in [0:e.size] do
    let eb := e[byteIdx]!.toNat
    let mut bit : Nat := 8
    while bit > 0 do
      bit := bit - 1
      if started then
        acc := montMul m inv acc acc
      if ((eb >>> bit) &&& 1) == 1 then
        acc := if started then montMul m inv acc baseMont else baseMont
        started := true
  let mut oneLimbs : Array UInt64 := Array.replicate k 0
  oneLimbs := oneLimbs.set! 0 1
  let res := montMul m inv acc oneLimbs
  return some (toBeBytes res n.size)

-- ------------------------------------------------------------------ RSASSA-PKCS1-v1_5

def bytesOf (a : Array UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity a.size
  for x in a do
    b := b.push x
  return b

/-- DER DigestInfo prefixes from RFC 8017 §9.2 Note 1 (with explicit NULL parameters). -/
def digestInfoPrefix (alg : HashAlg) : ByteArray :=
  match alg with
  | .sha256 =>
    bytesOf #[0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01,
              0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20]
  | .sha384 =>
    bytesOf #[0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01,
              0x65, 0x03, 0x04, 0x02, 0x02, 0x05, 0x00, 0x04, 0x30]
  | .sha512 =>
    bytesOf #[0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01,
              0x65, 0x03, 0x04, 0x02, 0x03, 0x05, 0x00, 0x04, 0x40]

/-- Constant-time-style byte equality. -/
def eqBytes (a b : ByteArray) : Bool := Id.run do
  if a.size != b.size then
    return false
  let mut diff : UInt8 := 0
  for i in [0:a.size] do
    diff := diff ||| (a[i]! ^^^ b[i]!)
  return diff == 0

/-- Checks basic RSA public key validity for signature verification:
odd modulus `n` with `minBits <= bitLength n <= 8192`, odd exponent `e >= 3` (at most 64 bits). -/
def validPubKey (nBytes eBytes : ByteArray) (minBits : Nat) : Bool :=
  let n := stripZeros nBytes
  let e := stripZeros eBytes
  let bits := bitLength n
  if bits < minBits || bits > 8192 then false
  else if n.size == 0 || (n[n.size - 1]! &&& 1) == 0 then false
  else if e.size == 0 || e.size > 8 then false
  else if (e[e.size - 1]! &&& 1) == 0 then false
  else if e.size == 1 && e[0]! < 3 then false
  else true

/-- Verifies an RSASSA-PKCS1-v1_5 signature (RFC 8017 §8.2.2) over `msg`.
Enforces exact signature length equal to modulus byte length, strict PKCS#1 v1.5
`00 01 FF...FF 00 DigestInfo` padding, and `>= 8` padding bytes (`0xFF`). -/
def verifyPkcs1v15 (nBytes eBytes : ByteArray) (alg : HashAlg) (msg sig : ByteArray) : Bool := Id.run do
  if !validPubKey nBytes eBytes 512 then
    return false
  let n := stripZeros nBytes
  let k := n.size
  if sig.size != k then
    return false
  let h := alg.hash msg
  let t := digestInfoPrefix alg ++ h
  if k < t.size + 11 then
    return false
  match modPow sig eBytes n with
  | none => return false
  | some em =>
    if em.size != k then
      return false
    -- Build expected EM = 0x00 || 0x01 || 0xFF^(k - t.size - 3) || 0x00 || T
    let psLen := k - t.size - 3
    let mut expected := ByteArray.emptyWithCapacity k
    expected := expected.push 0x00
    expected := expected.push 0x01
    for _ in [0:psLen] do
      expected := expected.push 0xFF
    expected := expected.push 0x00
    expected := expected ++ t
    return eqBytes em expected

-- ------------------------------------------------------------------ RSASSA-PSS

/-- MGF1 (RFC 8017 Appendix B.2.1) with `alg`. -/
def mgf1 (alg : HashAlg) (seed : ByteArray) (maskLen : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (maskLen + alg.digestLen)
  let mut counter : Nat := 0
  while out.size < maskLen do
    let mut input := ByteArray.emptyWithCapacity (seed.size + 4)
    input := input ++ seed
    input := input.push ((counter >>> 24) &&& 0xFF).toUInt8
    input := input.push ((counter >>> 16) &&& 0xFF).toUInt8
    input := input.push ((counter >>> 8) &&& 0xFF).toUInt8
    input := input.push (counter &&& 0xFF).toUInt8
    out := out ++ alg.hash input
    counter := counter + 1
  return out.extract 0 maskLen

/-- Verifies an RSASSA-PSS signature (RFC 8017 §8.1.2 / §9.1.2) over `msg`, with
explicit message hash `hashAlg`, MGF1 hash `mgfAlg`, and exact salt length `sLen`. -/
def verifyPssWith (nBytes eBytes : ByteArray) (hashAlg mgfAlg : HashAlg) (sLen : Nat)
    (msg sig : ByteArray) : Bool := Id.run do
  if !validPubKey nBytes eBytes 512 then
    return false
  let n := stripZeros nBytes
  let k := n.size
  if sig.size != k then
    return false
  let modBits := bitLength n
  if modBits < 2 then
    return false
  let emBits := modBits - 1
  let emLen := (emBits + 7) / 8
  let mHash := hashAlg.hash msg
  let hLen := mHash.size
  if emLen < hLen + sLen + 2 then
    return false
  match modPow sig eBytes n with
  | none => return false
  | some mBytes =>
    if mBytes.size != k then
      return false
    -- If emLen < k (when modBits == 8*m + 1), top byte must be 0
    let em := if emLen < k then
        if mBytes[0]! != 0 then ByteArray.empty else mBytes.extract (k - emLen) k
      else mBytes
    if em.size != emLen then
      return false
    -- Step 4: rightmost octet must be 0xBC
    if em[emLen - 1]! != 0xBC then
      return false
    let dbLen := emLen - hLen - 1
    let maskedDB := em.extract 0 dbLen
    let h := em.extract dbLen (dbLen + hLen)
    -- Step 6: leftmost (8 * emLen - emBits) bits of maskedDB[0] must be 0
    let zeroBits := 8 * emLen - emBits
    if zeroBits > 0 then
      let topMask : UInt8 := ((0xFF <<< (8 - zeroBits)) &&& 0xFF).toUInt8
      if (maskedDB[0]! &&& topMask) != 0 then
        return false
    -- Step 7-8: DB = maskedDB XOR MGF1(H, dbLen)
    let dbMask := mgf1 mgfAlg h dbLen
    let mut db := ByteArray.emptyWithCapacity dbLen
    for i in [0:dbLen] do
      db := db.push (maskedDB[i]! ^^^ dbMask[i]!)
    -- Step 9: clear leftmost zeroBits of DB[0]
    if zeroBits > 0 then
      let keepMask : UInt8 := (0xFF >>> zeroBits).toUInt8
      db := db.set! 0 (db[0]! &&& keepMask)
    -- Step 10: DB = 0x00^(emLen - hLen - sLen - 2) || 0x01 || salt
    let psLen := emLen - hLen - sLen - 2
    for i in [0:psLen] do
      if db[i]! != 0x00 then
        return false
    if db[psLen]! != 0x01 then
      return false
    -- Step 11-14: H' = Hash(0x00^8 || mHash || salt), compare H == H'
    let salt := db.extract (psLen + 1) dbLen
    let mut mPrime := ByteArray.emptyWithCapacity (8 + hLen + sLen)
    for _ in [0:8] do
      mPrime := mPrime.push 0x00
    mPrime := mPrime ++ mHash
    mPrime := mPrime ++ salt
    let hPrime := hashAlg.hash mPrime
    return eqBytes h hPrime

/-- Verifies an RSASSA-PSS signature using matching hash & MGF1 hash and `saltLen = hashLen`
(the standard TLS 1.3 `rsa_pss_rsae_*` / `rsa_pss_pss_*` parameters). -/
def verifyPss (nBytes eBytes : ByteArray) (alg : HashAlg) (msg sig : ByteArray) : Bool :=
  verifyPssWith nBytes eBytes alg alg alg.digestLen msg sig

end Rsa
