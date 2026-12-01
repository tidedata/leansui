import Crypto.Ed25519
import Crypto.Sha256
import Crypto.Sha512
import Encoding.Hex
import Fast

/-!
# Ristretto255 (RFC 9496) and Sui's Elliptic Curve Multiset Hash (ECMH)

Implements the prime-order group Ristretto255 over Curve25519 (`Ed25519.Fe` /
`Ed25519.Point`), matching `curve25519-dalek` 4.1 and `fastcrypto`'s
`groups::ristretto255` and `EllipticCurveMultisetHash` (used by Sui's
`GlobalStateHasher` and `ECMHLiveObjectSetDigest`).

- `Ristretto.decode` / `Ristretto.encode`: canonical 32-byte encoding (RFC 9496).
- `Ristretto.fromUniformBytes`: 64-byte uniform map via two Elligator2 maps.
- `Ristretto.hashToGroup`: `fromUniformBytes (Sha512.hash msg)`.
- `Ecmh`: additive multiset hash accumulator over Ristretto255; `Ecmh.digest` is
  `Sha256.hash (Ecmh.toBytes acc)`, matching fastcrypto's `EllipticCurveMultisetHash`.
-/

namespace Ecmh

open Ed25519

-- ------------------------------------------------------------------ Ristretto255 constants

/-- `1 / sqrt(a - d) mod p`, where `a = -1` and `d = -121665/121666`. -/
def invSqrtAMinusD : Fe :=
  Fe.fromBytes (Hex.decode "ea405d80aafdc899be72415a17162f9d40d801fe917bc216a2fcafcf05896c78")

/-- `1 - d^2 mod p`. -/
def oneMinusDSq : Fe :=
  Fe.fromBytes (Hex.decode "76c15f94c1097ce20f355ecd38a1812ce4df70beddab9499d7e0b3b2a8729002")

/-- `(d - 1)^2 mod p`. -/
def dMinusOneSq : Fe :=
  Fe.fromBytes (Hex.decode "204ded44aa5aad3199191eb02c4a9ed2eb4e9b522fd3dc4c41226cf67ab36859")

/-- `sqrt(a * d - 1) mod p` (odd root per RFC 9496 / dalek). -/
def sqrtAdMinusOne : Fe :=
  Fe.fromBytes (Hex.decode "1b2e7b49a0f6977ebd54781b0c8e9daffdd1f531c9fc3c0fac48832bbf316937")

/-- `-1 mod p`. -/
def minusOne : Fe := Fe.sub Fe.zero Fe.one

-- ------------------------------------------------------------------ field helper

structure SqrtRatioRes where
  ok : Bool
  r : Fe
  deriving Inhabited

/-- RFC 9496 `SQRT_RATIO_M1(u, v)`: computes `(true, +sqrt(u/v))` when `u/v` is square,
or `(false, +sqrt(i*u/v))` otherwise, returning the non-negative root. -/
def sqrtRatioI (u v : Fe) : SqrtRatioRes :=
  let v3 := Fe.mul (Fe.sq v) v
  let v7 := Fe.mul (Fe.sq v3) v
  let r0 := Fe.mul (Fe.mul u v3) (Fe.pow22523 (Fe.mul u v7))
  let check := Fe.mul v (Fe.sq r0)
  let negU := Fe.neg u
  let correct := Fe.eq check u
  let flipped := Fe.eq check negU
  let flippedI := Fe.eq check (Fe.mul negU sqrtM1)
  let r1 := if flipped || flippedI then Fe.mul r0 sqrtM1 else r0
  let r2 := if Fe.isNegative r1 then Fe.neg r1 else r1
  ⟨correct || flipped, r2⟩

-- ------------------------------------------------------------------ Ristretto255

/-- A Ristretto255 group element, represented by an extended Edwards point in the even subgroup. -/
structure Ristretto where
  p : Point
  deriving Inhabited

namespace Ristretto

def identity : Ristretto := ⟨Point.identity⟩

def generator : Ristretto := ⟨Ed25519.basePoint⟩

def add (a b : Ristretto) : Ristretto := ⟨Point.add a.p b.p⟩

def neg (a : Ristretto) : Ristretto := ⟨Point.neg a.p⟩

def sub (a b : Ristretto) : Ristretto := ⟨Point.add a.p (Point.neg b.p)⟩

/-- Ristretto equivalence: `X1*Y2 == Y1*X2` or `Y1*Y2 == X1*X2`. -/
def eq (a b : Ristretto) : Bool :=
  let c1 := Fe.eq (Fe.mul a.p.x b.p.y) (Fe.mul a.p.y b.p.x)
  let c2 := Fe.eq (Fe.mul a.p.y b.p.y) (Fe.mul a.p.x b.p.x)
  c1 || c2

def isIdentity (a : Ristretto) : Bool := eq a identity

/-- Canonical 32-byte Ristretto255 encoding (RFC 9496 Section 4.3.2). -/
def encode (r : Ristretto) : ByteArray :=
  let x0 := r.p.x
  let y0 := r.p.y
  let z := r.p.z
  let t := r.p.t
  let u1 := Fe.mul (Fe.add z y0) (Fe.sub z y0)
  let u2 := Fe.mul x0 y0
  let inv := sqrtRatioI Fe.one (Fe.mul u1 (Fe.sq u2))
  let i1 := Fe.mul inv.r u1
  let i2 := Fe.mul inv.r u2
  let zInv := Fe.mul i1 (Fe.mul i2 t)
  let iX := Fe.mul x0 sqrtM1
  let iY := Fe.mul y0 sqrtM1
  let enchanted := Fe.mul i1 invSqrtAMinusD
  let rotate := Fe.isNegative (Fe.mul t zInv)
  let x := if rotate then iY else x0
  let y1 := if rotate then iX else y0
  let denInv := if rotate then enchanted else i2
  let y := if Fe.isNegative (Fe.mul x zInv) then Fe.neg y1 else y1
  let s0 := Fe.mul denInv (Fe.sub z y)
  let s := if Fe.isNegative s0 then Fe.neg s0 else s0
  Fe.toBytes s

/-- Canonical 32-byte Ristretto255 decoding (RFC 9496 Section 4.3.1).
Returns `none` unless `b` is 32 bytes, canonical, non-negative, and represents a valid point. -/
def decode (b : ByteArray) : Option Ristretto :=
  if b.size != 32 then none
  else
    let s := Fe.fromBytes b
    if Fe.toBytes s != b then none
    else if Fe.isNegative s then none
    else
      let ss := Fe.sq s
      let u1 := Fe.sub Fe.one ss
      let u2 := Fe.add Fe.one ss
      let u2Sq := Fe.sq u2
      let v := Fe.sub (Fe.neg (Fe.mul Ed25519.d (Fe.sq u1))) u2Sq
      let inv := sqrtRatioI Fe.one (Fe.mul v u2Sq)
      let dx := Fe.mul inv.r u2
      let dy := Fe.mul (Fe.mul inv.r dx) v
      let x0 := Fe.mul (Fe.add s s) dx
      let x := if Fe.isNegative x0 then Fe.neg x0 else x0
      let y := Fe.mul u1 dy
      let t := Fe.mul x y
      if !inv.ok || Fe.isNegative t || Fe.isZero y then none
      else some ⟨⟨x, y, Fe.one, t⟩⟩

/-- Single Elligator2 Ristretto map (RFC 9496 Section 4.3.4). -/
def elligator2 (r0 : Fe) : Point :=
  let r := Fe.mul sqrtM1 (Fe.sq r0)
  let ns := Fe.mul (Fe.add r Fe.one) oneMinusDSq
  let dd := Fe.mul (Fe.sub minusOne (Fe.mul Ed25519.d r)) (Fe.add r Ed25519.d)
  let sr := sqrtRatioI ns dd
  let sPrime0 := Fe.mul sr.r r0
  let sPrime := if !Fe.isNegative sPrime0 then Fe.neg sPrime0 else sPrime0
  let s := if sr.ok then sr.r else sPrime
  let c := if sr.ok then minusOne else r
  let nt := Fe.sub (Fe.mul (Fe.mul c (Fe.sub r Fe.one)) dMinusOneSq) dd
  let sSq := Fe.sq s
  -- Completed point (cx/cz, cy/ct) converted to extended (cx*ct, cy*cz, cz*ct, cx*cy)
  let cx := Fe.mul (Fe.add s s) dd
  let cz := Fe.mul nt sqrtAdMinusOne
  let cy := Fe.sub Fe.one sSq
  let ct := Fe.add Fe.one sSq
  ⟨Fe.mul cx ct, Fe.mul cy cz, Fe.mul cz ct, Fe.mul cx cy⟩

/-- Maps 64 uniform bytes to a Ristretto255 point (`from_uniform_bytes`, RFC 9496 Section 4.3.4). -/
def fromUniformBytes (b : ByteArray) : Ristretto :=
  let r0 := Fe.fromBytes (b.extract 0 32)
  let r1 := Fe.fromBytes (b.extract 32 64)
  ⟨Point.add (elligator2 r0) (elligator2 r1)⟩

/-- `fastcrypto`'s `RistrettoPoint::hash_to_group_element`: SHA-512 then `fromUniformBytes`. -/
def hashToGroup (msg : ByteArray) : Ristretto :=
  fromUniformBytes (Sha512.hash msg)

/-- RFC 9380 `expand_message_xmd` with SHA-512 and `len_in_bytes = 64` (`dst.size <= 255`). -/
def expandMessageXmd64 (msg dst : ByteArray) : ByteArray := Id.run do
  let dlen : UInt8 := dst.size.toUInt8
  let mut buf0 := ByteArray.emptyWithCapacity (128 + msg.size + 3 + dst.size + 1)
  buf0 := Fast.pushZeros buf0 128
  buf0 := buf0 ++ msg
  buf0 := buf0.push 0 |>.push 64 |>.push 0
  buf0 := buf0 ++ dst
  buf0 := buf0.push dlen
  let b0 := Sha512.hash buf0
  let mut buf1 := ByteArray.emptyWithCapacity (64 + 1 + dst.size + 1)
  buf1 := buf1 ++ b0
  buf1 := buf1.push 1
  buf1 := buf1 ++ dst
  buf1 := buf1.push dlen
  return Sha512.hash buf1

/-- `hash_to_ristretto255_with_dst(msg, dst)`. -/
def hashWithDst (msg dst : ByteArray) : Ristretto :=
  fromUniformBytes (expandMessageXmd64 msg dst)

end Ristretto

-- ------------------------------------------------------------------ EllipticCurveMultisetHash

/-- Sui's `EllipticCurveMultisetHash` accumulator (fastcrypto `hash.rs`). -/
structure Accumulator where
  acc : Ristretto
  deriving Inhabited

def empty : Accumulator := ⟨Ristretto.identity⟩

def insert (a : Accumulator) (item : ByteArray) : Accumulator :=
  ⟨Ristretto.add a.acc (Ristretto.hashToGroup item)⟩

def remove (a : Accumulator) (item : ByteArray) : Accumulator :=
  ⟨Ristretto.sub a.acc (Ristretto.hashToGroup item)⟩

def insertAll (a : Accumulator) (items : Array ByteArray) : Accumulator := Id.run do
  let mut acc := a.acc
  for i in [0:items.size] do
    acc := Ristretto.add acc (Ristretto.hashToGroup items[i]!)
  return ⟨acc⟩

def union (a b : Accumulator) : Accumulator :=
  ⟨Ristretto.add a.acc b.acc⟩

def diff (a b : Accumulator) : Accumulator :=
  ⟨Ristretto.sub a.acc b.acc⟩

/-- Canonical 32-byte BCS encoding of the accumulator point. -/
def toBytes (a : Accumulator) : ByteArray :=
  Ristretto.encode a.acc

/-- Decodes a 32-byte BCS-serialized `EllipticCurveMultisetHash`. -/
def fromBytes (b : ByteArray) : Option Accumulator :=
  match Ristretto.decode b with
  | some r => some ⟨r⟩
  | none => none

/-- 32-byte digest: `SHA-256(encode(acc))`, matching fastcrypto's `EllipticCurveMultisetHash::digest`. -/
def digest (a : Accumulator) : ByteArray :=
  Sha256.hash (toBytes a)

end Ecmh
