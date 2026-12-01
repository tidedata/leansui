import Fast
import Crypto.Sha256
import Crypto.Sha512
import Crypto.P256
import Crypto.Ecdsa

/-!
# ECDSA over NIST P-384 (secp384r1) & X.509 / TLS DER ECDSA Verification

Pure Lean 4 secp384r1 (`y² = x³ − 3x + b (mod p)`) verification using six 64-bit
Montgomery limbs with `Fast.mulHi`, Jacobian coordinates, and Shamir's trick.
Also includes strict ASN.1 DER `Ecdsa-Sig-Value` parsing and WebPKI/TLS verification
helpers for both P-256 and P-384 (accepting any `1 <= r, s < n`, as required by
RFC 5280 / RFC 8446 — unlike blockchain low-s rules).
-/

namespace P384

/-- A 384-bit integer as six 64-bit limbs, least significant first. -/
structure U384 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  l4 : UInt64
  l5 : UInt64
  deriving Inhabited

def zero : U384 := ⟨0, 0, 0, 0, 0, 0⟩
def oneRaw : U384 := ⟨1, 0, 0, 0, 0, 0⟩

def isZero (a : U384) : Bool :=
  (a.l0 ||| a.l1 ||| a.l2 ||| a.l3 ||| a.l4 ||| a.l5) == 0

def eq (a b : U384) : Bool :=
  a.l0 == b.l0 && a.l1 == b.l1 && a.l2 == b.l2 && a.l3 == b.l3 && a.l4 == b.l4 && a.l5 == b.l5

/-- `a >= b`. -/
def ge (a b : U384) : Bool :=
  if a.l5 != b.l5 then a.l5 > b.l5
  else if a.l4 != b.l4 then a.l4 > b.l4
  else if a.l3 != b.l3 then a.l3 > b.l3
  else if a.l2 != b.l2 then a.l2 > b.l2
  else if a.l1 != b.l1 then a.l1 > b.l1
  else a.l0 >= b.l0

/-- `a - b` modulo `2³⁸⁴`. -/
def subRaw (a b : U384) : U384 :=
  let d0 := a.l0 - b.l0
  let k0 := Fast.bit (a.l0 < b.l0)
  let e1 := a.l1 - b.l1
  let d1 := e1 - k0
  let k1 := Fast.bit (a.l1 < b.l1) ||| Fast.bit (e1 < k0)
  let e2 := a.l2 - b.l2
  let d2 := e2 - k1
  let k2 := Fast.bit (a.l2 < b.l2) ||| Fast.bit (e2 < k1)
  let e3 := a.l3 - b.l3
  let d3 := e3 - k2
  let k3 := Fast.bit (a.l3 < b.l3) ||| Fast.bit (e3 < k2)
  let e4 := a.l4 - b.l4
  let d4 := e4 - k3
  let k4 := Fast.bit (a.l4 < b.l4) ||| Fast.bit (e4 < k3)
  let e5 := a.l5 - b.l5
  let d5 := e5 - k4
  ⟨d0, d1, d2, d3, d4, d5⟩

/-- `(a + b) mod m` for `a, b < m`. -/
def addMod (m a b : U384) : U384 :=
  let s0 := a.l0 + b.l0
  let c0 := Fast.bit (s0 < a.l0)
  let t1 := a.l1 + b.l1
  let s1 := t1 + c0
  let c1 := Fast.bit (t1 < a.l1) + Fast.bit (s1 < c0)
  let t2 := a.l2 + b.l2
  let s2 := t2 + c1
  let c2 := Fast.bit (t2 < a.l2) + Fast.bit (s2 < c1)
  let t3 := a.l3 + b.l3
  let s3 := t3 + c2
  let c3 := Fast.bit (t3 < a.l3) + Fast.bit (s3 < c2)
  let t4 := a.l4 + b.l4
  let s4 := t4 + c3
  let c4 := Fast.bit (t4 < a.l4) + Fast.bit (s4 < c3)
  let t5 := a.l5 + b.l5
  let s5 := t5 + c4
  let c5 := Fast.bit (t5 < a.l5) + Fast.bit (s5 < c4)
  let out : U384 := ⟨s0, s1, s2, s3, s4, s5⟩
  if c5 != 0 || ge out m then subRaw out m else out

/-- `(a - b) mod m` for `a, b < m`. -/
def subMod (m a b : U384) : U384 :=
  if ge a b then subRaw a b else subRaw m (subRaw b a)

def word (a : U384) (i : Nat) : UInt64 :=
  if i == 0 then a.l0 else if i == 1 then a.l1 else if i == 2 then a.l2
  else if i == 3 then a.l3 else if i == 4 then a.l4 else a.l5

def montInv64 (m0 : UInt64) : UInt64 := Id.run do
  let mut y : UInt64 := 1
  for _ in [0:6] do
    y := y * (2 - m0 * y)
  return 0 - y

structure Field where
  m : U384
  inv : UInt64
  one : U384
  r2 : U384
  deriving Inhabited

/-- 6-limb CIOS Montgomery product `a * b * 2⁻³⁸⁴ mod m` handling full 384-bit moduli
(where `m.l5` may be `0xFFFFFFFFFFFFFFFF`, so an extra top carry limb is kept). -/
def mulMont (f : Field) (a b : U384) : U384 := Id.run do
  let m := f.m
  let inv := f.inv
  let mut t0 : UInt64 := 0
  let mut t1 : UInt64 := 0
  let mut t2 : UInt64 := 0
  let mut t3 : UInt64 := 0
  let mut t4 : UInt64 := 0
  let mut t5 : UInt64 := 0
  let mut t6 : UInt64 := 0
  for i in [0:6] do
    let bi := word b i
    -- Multiply-add a * bi into (t0..t6, t7)
    let lo0 := a.l0 * bi
    let hi0 := Fast.mulHi a.l0 bi
    let s0 := t0 + lo0
    let c0 := hi0 + Fast.bit (s0 < lo0)

    let lo1 := a.l1 * bi
    let hi1 := Fast.mulHi a.l1 bi
    let p1 := t1 + lo1
    let s1 := p1 + c0
    let c1 := hi1 + Fast.bit (p1 < lo1) + Fast.bit (s1 < c0)

    let lo2 := a.l2 * bi
    let hi2 := Fast.mulHi a.l2 bi
    let p2 := t2 + lo2
    let s2 := p2 + c1
    let c2 := hi2 + Fast.bit (p2 < lo2) + Fast.bit (s2 < c1)

    let lo3 := a.l3 * bi
    let hi3 := Fast.mulHi a.l3 bi
    let p3 := t3 + lo3
    let s3 := p3 + c2
    let c3 := hi3 + Fast.bit (p3 < lo3) + Fast.bit (s3 < c2)

    let lo4 := a.l4 * bi
    let hi4 := Fast.mulHi a.l4 bi
    let p4 := t4 + lo4
    let s4 := p4 + c3
    let c4 := hi4 + Fast.bit (p4 < lo4) + Fast.bit (s4 < c3)

    let lo5 := a.l5 * bi
    let hi5 := Fast.mulHi a.l5 bi
    let p5 := t5 + lo5
    let s5 := p5 + c4
    let c5 := hi5 + Fast.bit (p5 < lo5) + Fast.bit (s5 < c4)

    let s6 := t6 + c5
    let t7 := Fast.bit (s6 < c5)

    -- Reduction step: add q * m and shift right by 1 limb
    let q := s0 * inv
    let rlo0 := q * m.l0
    let rhi0 := Fast.mulHi q m.l0
    let rs0 := s0 + rlo0
    let rc0 := rhi0 + Fast.bit (rs0 < rlo0)

    let rlo1 := q * m.l1
    let rhi1 := Fast.mulHi q m.l1
    let rp1 := s1 + rlo1
    let rs1 := rp1 + rc0
    let rc1 := rhi1 + Fast.bit (rp1 < rlo1) + Fast.bit (rs1 < rc0)

    let rlo2 := q * m.l2
    let rhi2 := Fast.mulHi q m.l2
    let rp2 := s2 + rlo2
    let rs2 := rp2 + rc1
    let rc2 := rhi2 + Fast.bit (rp2 < rlo2) + Fast.bit (rs2 < rc1)

    let rlo3 := q * m.l3
    let rhi3 := Fast.mulHi q m.l3
    let rp3 := s3 + rlo3
    let rs3 := rp3 + rc2
    let rc3 := rhi3 + Fast.bit (rp3 < rlo3) + Fast.bit (rs3 < rc2)

    let rlo4 := q * m.l4
    let rhi4 := Fast.mulHi q m.l4
    let rp4 := s4 + rlo4
    let rs4 := rp4 + rc3
    let rc4 := rhi4 + Fast.bit (rp4 < rlo4) + Fast.bit (rs4 < rc3)

    let rlo5 := q * m.l5
    let rhi5 := Fast.mulHi q m.l5
    let rp5 := s5 + rlo5
    let rs5 := rp5 + rc4
    let rc5 := rhi5 + Fast.bit (rp5 < rlo5) + Fast.bit (rs5 < rc4)

    let rs6 := s6 + rc5
    let rc6 := t7 + Fast.bit (rs6 < rc5)

    t0 := rs1
    t1 := rs2
    t2 := rs3
    t3 := rs4
    t4 := rs5
    t5 := rs6
    t6 := rc6
  let out : U384 := ⟨t0, t1, t2, t3, t4, t5⟩
  if t6 != 0 || ge out m then subRaw out m else out

def Field.make (m : U384) : Field := Id.run do
  let inv := montInv64 m.l0
  -- 2^384 mod m and 2^768 mod m by doubling
  let mut v : U384 := ⟨0, 0, 0, 0, 0, 0x8000000000000000⟩
  -- v = 2^383 < m (since m.l5 == 0xFFFFFFFFFFFFFFFF for both p and n)
  v := addMod m v v -- 2^384 mod m
  let rModM := v
  let mut r2 := rModM
  for _ in [0:384] do
    r2 := addMod m r2 r2
  return ⟨m, inv, rModM, r2⟩

def Field.enter (f : Field) (a : U384) : U384 := mulMont f a f.r2
def Field.leave (f : Field) (a : U384) : U384 := mulMont f a oneRaw

def Field.pow (f : Field) (a e : U384) : U384 := Id.run do
  let mut acc := f.one
  let mut started := false
  let mut i : Nat := 384
  while i > 0 do
    i := i - 1
    if started then
      acc := mulMont f acc acc
    if ((word e (i / 64) >>> (i % 64).toUInt64) &&& 1) == 1 then
      acc := if started then mulMont f acc a else a
      started := true
  return acc

def Field.invF (f : Field) (a : U384) : U384 :=
  f.pow a (subRaw f.m ⟨2, 0, 0, 0, 0, 0⟩)

-- ------------------------------------------------------------------ secp384r1 parameters

def p : U384 :=
  ⟨0x00000000FFFFFFFF, 0xFFFFFFFF00000000, 0xFFFFFFFFFFFFFFFE,
   0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩

def n : U384 :=
  ⟨0xECEC196ACCC52973, 0x581A0DB248B0A77A, 0xC7634D81F4372DDF,
   0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩

def fp : Field := Field.make p
def fn : Field := Field.make n

def fadd (a b : U384) : U384 := addMod p a b
def fsub (a b : U384) : U384 := subMod p a b
def fmul (a b : U384) : U384 := mulMont fp a b

def curveB : U384 := fp.enter
  ⟨0x2A85C8EDD3EC2AEF, 0xC656398D8A2ED19D, 0x0314088F5013875A,
   0x181D9C6EFE814112, 0x988E056BE3F82D19, 0xB3312FA7E23EE7E4⟩

def three : U384 := fp.enter ⟨3, 0, 0, 0, 0, 0⟩

/-- `(p + 1) / 4` for square roots modulo `p ≡ 3 (mod 4)`. -/
def sqrtExp : U384 :=
  ⟨0x0000000040000000, 0xBFFFFFFFC0000000, 0xFFFFFFFFFFFFFFFF,
   0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0x3FFFFFFFFFFFFFFF⟩

structure Point where
  x : U384
  y : U384
  z : U384
  deriving Inhabited

def infinity : Point := ⟨fp.one, fp.one, zero⟩

def generator : Point :=
  ⟨fp.enter ⟨0x3A545E3872760AB7, 0x5502F25DBF55296C, 0x59F741E082542A38,
             0x6E1D3B628BA79B98, 0x8EB1C71EF320AD74, 0xAA87CA22BE8B0537⟩,
   fp.enter ⟨0x7A431D7C90EA0E5F, 0x0A60B1CE1D7E819D, 0xE9DA3113B5F0B8C0,
             0xF8F41DBD289A147C, 0x5D9E98BF9292DC29, 0x3617DE4A96262C6F⟩,
   fp.one⟩

def double (a : Point) : Point :=
  if isZero a.z || isZero a.y then infinity
  else
    let zz := fmul a.z a.z
    let m0 := fmul (fsub a.x zz) (fadd a.x zz)
    let m := fadd (fadd m0 m0) m0
    let yy := fmul a.y a.y
    let xyy := fmul a.x yy
    let s := fadd (fadd xyy xyy) (fadd xyy xyy)
    let x := fsub (fmul m m) (fadd s s)
    let y4 := fmul yy yy
    let y8 := fadd (fadd y4 y4) (fadd y4 y4)
    let y := fsub (fmul m (fsub s x)) (fadd y8 y8)
    let yz := fmul a.y a.z
    ⟨x, y, fadd yz yz⟩

def add (a b : Point) : Point :=
  if isZero a.z then b
  else if isZero b.z then a
  else
    let z1z1 := fmul a.z a.z
    let z2z2 := fmul b.z b.z
    let u1 := fmul a.x z2z2
    let u2 := fmul b.x z1z1
    let s1 := fmul a.y (fmul z2z2 b.z)
    let s2 := fmul b.y (fmul z1z1 a.z)
    let h := fsub u2 u1
    let r := fsub s2 s1
    if isZero h then
      if isZero r then double a else infinity
    else
      let hh := fmul h h
      let hhh := fmul hh h
      let v := fmul u1 hh
      let x := fsub (fsub (fmul r r) hhh) (fadd v v)
      let y := fsub (fmul r (fsub v x)) (fmul s1 hhh)
      ⟨x, y, fmul h (fmul a.z b.z)⟩

/-- `j·a + k·b` by Shamir's trick. -/
def combine (j : U384) (a : Point) (k : U384) (b : Point) : Point := Id.run do
  let both := add a b
  let mut result := infinity
  let mut i : Nat := 384
  while i > 0 do
    i := i - 1
    result := double result
    let wi := i / 64
    let sh := (i % 64).toUInt64
    let bitJ := ((word j wi >>> sh) &&& 1) == 1
    let bitK := ((word k wi >>> sh) &&& 1) == 1
    if bitJ && bitK then
      result := add result both
    else if bitJ then
      result := add result a
    else if bitK then
      result := add result b
  return result

def be64 (b : ByteArray) (o : Nat) : UInt64 :=
  (b[o]!.toUInt64 <<< 56) ||| (b[o + 1]!.toUInt64 <<< 48) |||
  (b[o + 2]!.toUInt64 <<< 40) ||| (b[o + 3]!.toUInt64 <<< 32) |||
  (b[o + 4]!.toUInt64 <<< 24) ||| (b[o + 5]!.toUInt64 <<< 16) |||
  (b[o + 6]!.toUInt64 <<< 8) ||| b[o + 7]!.toUInt64

/-- Reads 48 big-endian bytes starting at offset `o`. -/
def ofBe48 (b : ByteArray) (o : Nat) : U384 :=
  ⟨be64 b (o + 40), be64 b (o + 32), be64 b (o + 24),
   be64 b (o + 16), be64 b (o + 8), be64 b o⟩

def rhsOf (xm : U384) : U384 :=
  fadd (fsub (fmul (fmul xm xm) xm) (fmul three xm)) curveB

/-- Parses a SEC1 P-384 public key: 97-byte uncompressed (`0x04 || x || y`) or
49-byte compressed (`0x02`/`0x03 || x`). Verifies point is on the curve. -/
def parsePublicKey (key : ByteArray) : Option Point :=
  if key.size == 97 && key[0]! == 0x04 then
    let x := ofBe48 key 1
    let y := ofBe48 key 49
    if ge x p || ge y p then none
    else
      let xm := fp.enter x
      let ym := fp.enter y
      if eq (fmul ym ym) (rhsOf xm) then some ⟨xm, ym, fp.one⟩ else none
  else if key.size == 49 && (key[0]! == 0x02 || key[0]! == 0x03) then
    let x := ofBe48 key 1
    if ge x p then none
    else
      let xm := fp.enter x
      let rhs := rhsOf xm
      let y := fp.pow rhs sqrtExp
      if !(eq (fmul y y) rhs) then none
      else
        let isOdd := ((fp.leave y).l0 &&& 1) == 1
        let wantOdd := key[0]! == 0x03
        let yFin := if isOdd == wantOdd then y else subMod p zero y
        some ⟨xm, yFin, fp.one⟩
  else none

/-- Verifies a P-384 ECDSA signature `(r, s)` (48-byte big-endian each) over a pre-hashed
digest (any length: truncated to leftmost 48 bytes if > 48, left-padded with zeros if < 48). -/
def verifyDigestRaw (q : Point) (digest rBytes sBytes : ByteArray) : Bool := Id.run do
  if rBytes.size != 48 || sBytes.size != 48 then
    return false
  let r := ofBe48 rBytes 0
  let s := ofBe48 sBytes 0
  if isZero r || isZero s || ge r n || ge s n then
    return false
  -- Truncate/pad digest to 48 bytes per FIPS 186-4 §4.1.4
  let d48 := if digest.size >= 48 then digest.extract 0 48
    else Fast.zeroed (48 - digest.size) 48 ++ digest
  let rawZ := ofBe48 d48 0
  let z := if ge rawZ n then subRaw rawZ n else rawZ
  let w := fn.invF (fn.enter s)
  let u1 := fn.leave (mulMont fn (fn.enter z) w)
  let u2 := fn.leave (mulMont fn (fn.enter r) w)
  let pt := combine u1 generator u2 q
  if isZero pt.z then
    return false
  let zi := fp.invF pt.z
  let x := fp.leave (fmul pt.x (fmul zi zi))
  let xr := if ge x n then subRaw x n else x
  return eq xr r

/-- Verifies a P-384 ECDSA signature (raw 96 bytes `r || s`) over SHA-384 of `msg`. -/
def verifyRawSha384 (key msg sig : ByteArray) : Bool :=
  if sig.size != 96 then false
  else match parsePublicKey key with
  | none => false
  | some q => verifyDigestRaw q (Sha384.hash msg) (sig.extract 0 48) (sig.extract 48 96)

-- ------------------------------------------------------------------ DER Ecdsa-Sig-Value

/-- Parses a DER length at `pos` within `[pos, stop)`. Returns `(contentOff, contentLen, nextPos)`. -/
def readDerLen (b : ByteArray) (pos stop : Nat) : Option (Nat × Nat × Nat) := Id.run do
  if pos >= stop then
    return none
  let b0 := b[pos]!.toNat
  if (b0 &&& 0x80) == 0 then
    if pos + 1 + b0 > stop then return none
    return some (pos + 1, b0, pos + 1 + b0)
  let n := b0 &&& 0x7F
  if n == 0 || n > 2 || pos + 1 + n > stop then
    return none
  if b[pos + 1]! == 0 then
    return none
  let mut len := 0
  for i in [0:n] do
    len := (len <<< 8) ||| b[pos + 1 + i]!.toNat
  if len < 128 || pos + 1 + n + len > stop then
    return none
  return some (pos + 1 + n, len, pos + 1 + n + len)

/-- Parses one positive canonical DER INTEGER into fixed-width `coordLen` big-endian bytes. -/
def readDerPosInt (b : ByteArray) (pos stop coordLen : Nat) : Option (ByteArray × Nat) := Id.run do
  if pos >= stop || b[pos]! != 0x02 then
    return none
  match readDerLen b (pos + 1) stop with
  | none => return none
  | some (cOff, cLen, nextPos) =>
    if cLen == 0 then
      return none
    -- Must be positive (MSB clear) and minimally encoded
    if (b[cOff]! &&& 0x80) != 0 then
      return none
    if cLen > 1 && b[cOff]! == 0x00 && (b[cOff + 1]! &&& 0x80) == 0 then
      return none
    let start := if b[cOff]! == 0x00 then cOff + 1 else cOff
    let valLen := (cOff + cLen) - start
    if valLen == 0 || valLen > coordLen then
      return none
    let mut out := ByteArray.emptyWithCapacity coordLen
    for _ in [0:coordLen - valLen] do
      out := out.push 0
    out := out ++ b.extract start (cOff + cLen)
    return some (out, nextPos)

/-- Parses a strict ASN.1 DER `Ecdsa-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }`
into fixed-width `(r, s)` byte arrays of length `coordLen` (32 for P-256, 48 for P-384). -/
def parseDerSig (sig : ByteArray) (coordLen : Nat) : Option (ByteArray × ByteArray) := Id.run do
  if sig.size < 6 || sig[0]! != 0x30 then
    return none
  match readDerLen sig 1 sig.size with
  | none => return none
  | some (seqOff, seqLen, seqEnd) =>
    if seqEnd != sig.size then
      return none
    let stop := seqOff + seqLen
    match readDerPosInt sig seqOff stop coordLen with
    | none => return none
    | some (r, afterR) =>
      match readDerPosInt sig afterR stop coordLen with
      | none => return none
      | some (s, afterS) =>
        if afterS != stop then
          return none
        return some (r, s)

/-- Verifies a DER-encoded P-384 ECDSA signature over a pre-hashed digest. -/
def verifyDerDigest (key digest derSig : ByteArray) : Bool :=
  match parsePublicKey key, parseDerSig derSig 48 with
  | some q, some (r, s) => verifyDigestRaw q digest r s
  | _, _ => false

/-- Verifies a DER-encoded P-384 ECDSA signature over SHA-384 of `msg`. -/
def verifyDerSha384 (key msg derSig : ByteArray) : Bool :=
  verifyDerDigest key (Sha384.hash msg) derSig

/-- Verifies a DER-encoded P-384 ECDSA signature over SHA-256 of `msg`. -/
def verifyDerSha256 (key msg derSig : ByteArray) : Bool :=
  verifyDerDigest key (Sha256.hash msg) derSig

/-- Verifies a DER-encoded P-384 ECDSA signature over SHA-512 of `msg`. -/
def verifyDerSha512 (key msg derSig : ByteArray) : Bool :=
  verifyDerDigest key (Sha512.hash msg) derSig

/-- Verifies a DER-encoded P-256 ECDSA signature over a pre-hashed digest (accepting
any `1 <= r, s < n`, per RFC 5280 / RFC 8446 — supporting both 65-byte uncompressed
and 33-byte compressed SEC1 keys). -/
def verifyP256DerDigest (key digest derSig : ByteArray) : Bool :=
  match Ecdsa.R1.parse key, parseDerSig derSig 32 with
  | some q, some (rBytes, sBytes) =>
    let r := Mont.ofBytes rBytes 0 true
    let s := Mont.ofBytes sBytes 0 true
    if Mont.isZero r || Mont.isZero s || Mont.atLeast r P256.n || Mont.atLeast s P256.n then
      false
    else
      let d32 := if digest.size >= 32 then digest.extract 0 32
        else Fast.zeroed (32 - digest.size) 32 ++ digest
      let hash := Mont.ofBytes d32 0 true
      let z := if Mont.atLeast hash P256.n then Mont.subRaw hash P256.n else hash
      let w := Mont.inv P256.fn (P256.fn.enter s)
      let u1 := P256.fn.leave (Mont.mul P256.fn (P256.fn.enter z) w)
      let u2 := P256.fn.leave (Mont.mul P256.fn (P256.fn.enter r) w)
      let pt := P256.combine u1 P256.generator u2 q
      if Mont.isZero pt.z then false
      else
        let zi := Mont.inv P256.fp pt.z
        let x := P256.fp.leave (P256.fmul pt.x (P256.fmul zi zi))
        Mont.same (if Mont.atLeast x P256.n then Mont.subRaw x P256.n else x) r
  | _, _ => false

/-- Verifies a DER-encoded P-256 ECDSA signature over SHA-256 of `msg`. -/
def verifyP256DerSha256 (key msg derSig : ByteArray) : Bool :=
  verifyP256DerDigest key (Sha256.hash msg) derSig

/-- Verifies a DER-encoded P-256 ECDSA signature over SHA-384 of `msg`. -/
def verifyP256DerSha384 (key msg derSig : ByteArray) : Bool :=
  verifyP256DerDigest key (Sha384.hash msg) derSig

/-- Verifies a DER-encoded P-256 ECDSA signature over SHA-512 of `msg`. -/
def verifyP256DerSha512 (key msg derSig : ByteArray) : Bool :=
  verifyP256DerDigest key (Sha512.hash msg) derSig

end P384
