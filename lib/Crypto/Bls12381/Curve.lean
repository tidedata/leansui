import Crypto.Bls12381.Tower

/-!
# The two groups of BLS12-381

G1 is the curve `y² = x³ + 4` over Fp, G2 its twist `y² = x³ + 4(1 + u)` over Fp2. Points are
Jacobian `(X, Y, Z)` standing for `(X/Z², Y/Z³)`, `Z = 0` the point at infinity; affine points
use `(0, 0)` for infinity. Both conventions are blst's, so the byte formats and the edge cases
(infinity, doubling inside an addition, points outside the prime-order subgroup) line up with
blst, fastcrypto and zui one to one.

Leanc has no polymorphism, so the two groups are written out twice, word for word the same but
for the field.

The subgroup checks are Scott's (eprint 2021/1130, as blst does them): on G1, `σ²(P) = [−z²]P`
with `σ(x, y) = (βx, y)`; on G2, `ψ(P) = [z]P`. Both are equivalent to `[r]P = O` for points
of the curve and cost two (G1) or one (G2) multiplication by the 64-bit `|z|`.
-/

namespace Bls

-- ------------------------------------------------------------------------------------- G1

/-- A point of G1 in Jacobian coordinates. -/
structure G1 where
  x : Fp
  y : Fp
  z : Fp
  deriving Inhabited

/-- A point of G1 in affine coordinates; `(0, 0)` is infinity. -/
structure G1A where
  x : Fp
  y : Fp
  deriving Inhabited

namespace G1A
def infinity : G1A := ⟨Fp.zero, Fp.zero⟩
def isInf (a : G1A) : Bool := Fp.isZero a.x && Fp.isZero a.y
def onCurve (a : G1A) : Bool := Fp.eq (Fp.sqr a.y) (Fp.add (Fp.mul (Fp.sqr a.x) a.x) C.b1)
def neg (a : G1A) : G1A := ⟨a.x, Fp.neg a.y⟩
def eq (a b : G1A) : Bool := Fp.eq a.x b.x && Fp.eq a.y b.y
def generator : G1A := ⟨C.g1x, C.g1y⟩
end G1A

namespace G1

def infinity : G1 := ⟨Fp.zero, Fp.one, Fp.zero⟩
def isInf (p : G1) : Bool := Fp.isZero p.z
def neg (p : G1) : G1 := ⟨p.x, Fp.neg p.y, p.z⟩

/-- blst's `FROM_AFFINE`: `Z = 1`, or 0 for `(0, 0)`. -/
def ofAffine (a : G1A) : G1 := ⟨a.x, a.y, if G1A.isInf a then Fp.zero else Fp.one⟩

/-- dbl-2009-l (`a = 0`); infinity doubles to infinity. -/
def dbl (p : G1) : G1 :=
  let a := Fp.sqr p.x
  let b := Fp.sqr p.y
  let c := Fp.sqr b
  let d := Fp.dbl (Fp.subMod (Fp.subMod (Fp.sqr (Fp.add p.x b)) a) c)
  let e := Fp.mul3 a
  let f := Fp.sqr e
  let x3 := Fp.subMod f (Fp.dbl d)
  let y3 := Fp.subMod (Fp.mul e (Fp.subMod d x3)) (Fp.dbl (Fp.dbl (Fp.dbl c)))
  ⟨x3, y3, Fp.dbl (Fp.mul p.y p.z)⟩

/-- add-2007-bl, with infinity and doubling handled by branches (public data only). -/
def add (p q : G1) : G1 :=
  if isInf p then q
  else if isInf q then p
  else
    let z1z1 := Fp.sqr p.z
    let z2z2 := Fp.sqr q.z
    let u1 := Fp.mul p.x z2z2
    let u2 := Fp.mul q.x z1z1
    let s1 := Fp.mul (Fp.mul p.y q.z) z2z2
    let s2 := Fp.mul (Fp.mul q.y p.z) z1z1
    let h := Fp.subMod u2 u1
    let r0 := Fp.subMod s2 s1
    if Fp.isZero h then
      if Fp.isZero r0 then dbl p else infinity
    else
      let i := Fp.sqr (Fp.dbl h)
      let j := Fp.mul h i
      let r := Fp.dbl r0
      let v := Fp.mul u1 i
      let x3 := Fp.subMod (Fp.subMod (Fp.sqr r) j) (Fp.dbl v)
      let y3 := Fp.subMod (Fp.mul r (Fp.subMod v x3)) (Fp.dbl (Fp.mul s1 j))
      let z3 := Fp.mul (Fp.subMod (Fp.subMod (Fp.sqr (Fp.add p.z q.z)) z1z1) z2z2) h
      ⟨x3, y3, z3⟩

/-- madd-2007-bl: `p + q` for an affine `q`. -/
def addAffine (p : G1) (q : G1A) : G1 :=
  if G1A.isInf q then p
  else if isInf p then ofAffine q
  else
    let z1z1 := Fp.sqr p.z
    let u2 := Fp.mul q.x z1z1
    let s2 := Fp.mul (Fp.mul q.y p.z) z1z1
    let h := Fp.subMod u2 p.x
    let r0 := Fp.subMod s2 p.y
    if Fp.isZero h then
      if Fp.isZero r0 then dbl p else infinity
    else
      let hh := Fp.sqr h
      let i := Fp.dbl (Fp.dbl hh)
      let j := Fp.mul h i
      let r := Fp.dbl r0
      let v := Fp.mul p.x i
      let x3 := Fp.subMod (Fp.subMod (Fp.sqr r) j) (Fp.dbl v)
      let y3 := Fp.subMod (Fp.mul r (Fp.subMod v x3)) (Fp.dbl (Fp.mul p.y j))
      let z3 := Fp.subMod (Fp.subMod (Fp.sqr (Fp.add p.z h)) z1z1) hh
      ⟨x3, y3, z3⟩

/-- blst's `POINT_IS_EQUAL`. -/
def eq (p q : G1) : Bool :=
  let z1z1 := Fp.sqr p.z
  let z2z2 := Fp.sqr q.z
  Fp.eq (Fp.mul p.x z2z2) (Fp.mul q.x z1z1) &&
    Fp.eq (Fp.mul (Fp.mul p.y q.z) z2z2) (Fp.mul (Fp.mul q.y p.z) z1z1) &&
    isInf p == isInf q

def toAffine (p : G1) : G1A :=
  if isInf p then G1A.infinity
  else
    let zi := Fp.invert p.z
    let zi2 := Fp.sqr zi
    ⟨Fp.mul p.x zi2, Fp.mul (Fp.mul p.y zi2) zi⟩

def addThenDouble (acc p : G1) (n : Nat) : G1 := Id.run do
  let mut out := add acc p
  for _ in [0:n] do
    out := dbl out
  return out

/-- `[|z|]P` for `|z| = 0xd201000000010000`, by blst's chain of additions and doublings. -/
def timesMinusZ (p : G1) : G1 :=
  let out := dbl p
  let out := addThenDouble out p 2
  let out := addThenDouble out p 3
  let out := addThenDouble out p 9
  let out := addThenDouble out p 32
  addThenDouble out p 16

/-- `k·P` for a public scalar, 64-bit words least significant first (tests). -/
def scale (p : G1) (k : Array UInt64) : G1 := Id.run do
  let mut acc := infinity
  let mut i := 64 * k.size
  while i > 0 do
    i := i - 1
    acc := dbl acc
    if (k[i / 64]! >>> (i % 64).toUInt64) &&& 1 == 1 then
      acc := add acc p
  return acc

/-- `σ(x, y) = (βx, y)`, on Jacobian coordinates as blst writes it (`Z·β`). -/
def sigma (p : G1) : G1 := ⟨p.x, p.y, Fp.mul p.z C.beta⟩

/-- Is the point in the subgroup of order `r`? -/
def inGroup (p : G1) : Bool :=
  let t0 := timesMinusZ p
  let t1 := neg (timesMinusZ t0)
  eq (sigma (sigma p)) t1

end G1

-- ------------------------------------------------------------------------------------- G2

/-- A point of G2 in Jacobian coordinates. -/
structure G2 where
  x : Fp2
  y : Fp2
  z : Fp2
  deriving Inhabited

/-- A point of G2 in affine coordinates; `(0, 0)` is infinity. -/
structure G2A where
  x : Fp2
  y : Fp2
  deriving Inhabited

def b2 : Fp2 := ⟨C.b2c0, C.b2c1⟩

namespace G2A
def infinity : G2A := ⟨Fp2.zero, Fp2.zero⟩
def isInf (a : G2A) : Bool := Fp2.isZero a.x && Fp2.isZero a.y
def onCurve (a : G2A) : Bool := Fp2.eq (Fp2.sqr a.y) (Fp2.add (Fp2.mul (Fp2.sqr a.x) a.x) b2)
def neg (a : G2A) : G2A := ⟨a.x, Fp2.neg a.y⟩
def eq (a b : G2A) : Bool := Fp2.eq a.x b.x && Fp2.eq a.y b.y
def generator : G2A := ⟨⟨C.g2x0, C.g2x1⟩, ⟨C.g2y0, C.g2y1⟩⟩
end G2A

namespace G2

def infinity : G2 := ⟨Fp2.zero, Fp2.one, Fp2.zero⟩
def isInf (p : G2) : Bool := Fp2.isZero p.z
def neg (p : G2) : G2 := ⟨p.x, Fp2.neg p.y, p.z⟩

def ofAffine (a : G2A) : G2 := ⟨a.x, a.y, if G2A.isInf a then Fp2.zero else Fp2.one⟩

def dbl (p : G2) : G2 :=
  let a := Fp2.sqr p.x
  let b := Fp2.sqr p.y
  let c := Fp2.sqr b
  let d := Fp2.dbl (Fp2.sub (Fp2.sub (Fp2.sqr (Fp2.add p.x b)) a) c)
  let e := Fp2.mul3 a
  let f := Fp2.sqr e
  let x3 := Fp2.sub f (Fp2.dbl d)
  let y3 := Fp2.sub (Fp2.mul e (Fp2.sub d x3)) (Fp2.dbl (Fp2.dbl (Fp2.dbl c)))
  ⟨x3, y3, Fp2.dbl (Fp2.mul p.y p.z)⟩

def add (p q : G2) : G2 :=
  if isInf p then q
  else if isInf q then p
  else
    let z1z1 := Fp2.sqr p.z
    let z2z2 := Fp2.sqr q.z
    let u1 := Fp2.mul p.x z2z2
    let u2 := Fp2.mul q.x z1z1
    let s1 := Fp2.mul (Fp2.mul p.y q.z) z2z2
    let s2 := Fp2.mul (Fp2.mul q.y p.z) z1z1
    let h := Fp2.sub u2 u1
    let r0 := Fp2.sub s2 s1
    if Fp2.isZero h then
      if Fp2.isZero r0 then dbl p else infinity
    else
      let i := Fp2.sqr (Fp2.dbl h)
      let j := Fp2.mul h i
      let r := Fp2.dbl r0
      let v := Fp2.mul u1 i
      let x3 := Fp2.sub (Fp2.sub (Fp2.sqr r) j) (Fp2.dbl v)
      let y3 := Fp2.sub (Fp2.mul r (Fp2.sub v x3)) (Fp2.dbl (Fp2.mul s1 j))
      let z3 := Fp2.mul (Fp2.sub (Fp2.sub (Fp2.sqr (Fp2.add p.z q.z)) z1z1) z2z2) h
      ⟨x3, y3, z3⟩

def addAffine (p : G2) (q : G2A) : G2 :=
  if G2A.isInf q then p
  else if isInf p then ofAffine q
  else
    let z1z1 := Fp2.sqr p.z
    let u2 := Fp2.mul q.x z1z1
    let s2 := Fp2.mul (Fp2.mul q.y p.z) z1z1
    let h := Fp2.sub u2 p.x
    let r0 := Fp2.sub s2 p.y
    if Fp2.isZero h then
      if Fp2.isZero r0 then dbl p else infinity
    else
      let hh := Fp2.sqr h
      let i := Fp2.dbl (Fp2.dbl hh)
      let j := Fp2.mul h i
      let r := Fp2.dbl r0
      let v := Fp2.mul p.x i
      let x3 := Fp2.sub (Fp2.sub (Fp2.sqr r) j) (Fp2.dbl v)
      let y3 := Fp2.sub (Fp2.mul r (Fp2.sub v x3)) (Fp2.dbl (Fp2.mul p.y j))
      let z3 := Fp2.sub (Fp2.sub (Fp2.sqr (Fp2.add p.z h)) z1z1) hh
      ⟨x3, y3, z3⟩

def eq (p q : G2) : Bool :=
  let z1z1 := Fp2.sqr p.z
  let z2z2 := Fp2.sqr q.z
  Fp2.eq (Fp2.mul p.x z2z2) (Fp2.mul q.x z1z1) &&
    Fp2.eq (Fp2.mul (Fp2.mul p.y q.z) z2z2) (Fp2.mul (Fp2.mul q.y p.z) z1z1) &&
    isInf p == isInf q

def toAffine (p : G2) : G2A :=
  if isInf p then G2A.infinity
  else
    let zi := Fp2.invert p.z
    let zi2 := Fp2.sqr zi
    ⟨Fp2.mul p.x zi2, Fp2.mul (Fp2.mul p.y zi2) zi⟩

def addThenDouble (acc p : G2) (n : Nat) : G2 := Id.run do
  let mut out := add acc p
  for _ in [0:n] do
    out := dbl out
  return out

def timesMinusZ (p : G2) : G2 :=
  let out := dbl p
  let out := addThenDouble out p 2
  let out := addThenDouble out p 3
  let out := addThenDouble out p 9
  let out := addThenDouble out p 32
  addThenDouble out p 16

def scale (p : G2) (k : Array UInt64) : G2 := Id.run do
  let mut acc := infinity
  let mut i := 64 * k.size
  while i > 0 do
    i := i - 1
    acc := dbl acc
    if (k[i / 64]! >>> (i % 64).toUInt64) &&& 1 == 1 then
      acc := add acc p
  return acc

/-- `ψ`: untwist, Frobenius, twist (blst `psi`). -/
def psi (p : G2) : G2 :=
  ⟨Fp2.mul (Fp2.conj p.x) ⟨C.psiX0, C.psiX1⟩, Fp2.mul (Fp2.conj p.y) ⟨C.psiY0, C.psiY1⟩, Fp2.conj p.z⟩

def inGroup (p : G2) : Bool := eq (psi p) (neg (timesMinusZ p))

end G2

-- ------------------------------------------------------------------------------- encodings
--
-- ZCash's format, read exactly as blst 0.3.16 reads it (zui `encoding.zig`): compressed is x
-- big-endian with three flags in the top bits of the first byte (0x80 compressed, 0x40
-- infinity, 0x20 "y is the larger root"); uncompressed is x then y with only the infinity flag.
-- Fp2 numbers are written c1 first. blst's quirks are kept: the three flag bits are cleared
-- before x's range check, infinity needs every other bit zero, and a G1 point with x = 0 (on
-- the curve as (0, ±2), outside the subgroup) is refused by the decoder itself. Decoding does
-- not check the subgroup; the signature check does that for signatures.

def allZeroFrom (b : ByteArray) (o n : Nat) : Bool := Id.run do
  for i in [o:o + n] do
    if b[i]! != 0 then
      return false
  return true

/-- Forty-eight bytes at `o` with the top three bits cleared, if below `p`. -/
def fpMasked (b : ByteArray) (o : Nat) : Option Fp :=
  let x := Fp.ofBytesRaw b o
  let x : Fp := { x with l5 := x.l5 &&& 0x1FFFFFFFFFFFFFFF }
  if Fp.isCanonical x then some (Fp.enter x) else none

/-- The 48-byte compressed form. -/
def g1Uncompress (b : ByteArray) (o : Nat) : Option G1A :=
  let b0 := b[o]!
  if b0 &&& 0x80 == 0 then none
  else if b0 &&& 0x40 != 0 then
    if b0 &&& 0x3F == 0 && allZeroFrom b (o + 1) 47 then some G1A.infinity else none
  else
    match fpMasked b o with
    | none => none
    | some x =>
      match Fp.sqrt (Fp.add (Fp.mul (Fp.sqr x) x) C.b1) with
      | none => none
      | some y0 =>
        let wantLarge := b0 &&& 0x20 != 0
        let y := if Fp.isLexLargest y0 != wantLarge then Fp.neg y0 else y0
        if Fp.isZero x then none else some ⟨x, y⟩

/-- The 96-byte uncompressed form (or a compressed point in its first half). -/
def g1Deserialize (b : ByteArray) (o : Nat) : Option G1A :=
  let b0 := b[o]!
  if b0 &&& 0xE0 == 0 then
    match fpMasked b o, Fp.ofBytes b (o + 48) with
    | some x, some y =>
      let a : G1A := ⟨x, y⟩
      if !(G1A.onCurve a) || Fp.isZero x then none else some a
    | _, _ => none
  else if b0 &&& 0x80 != 0 then g1Uncompress b o
  else if b0 &&& 0x40 != 0 && b0 &&& 0x3F == 0 && allZeroFrom b (o + 1) 95 then some G1A.infinity
  else none

/-- blst `Signature::from_bytes` for min-sig: 48 compressed or 96 uncompressed bytes, on the
curve, no subgroup check. -/
def g1FromBytes (b : ByteArray) : Option G1A :=
  if b.size == 96 && b[0]! &&& 0x80 == 0 then g1Deserialize b 0
  else if b.size == 48 && b[0]! &&& 0x80 != 0 then g1Uncompress b 0
  else none

def g1Compress (a : G1A) : ByteArray :=
  if G1A.isInf a then (Fast.zeroed 48 48).set! 0 0xC0
  else
    let out := Fp.toBytes a.x
    let flags : UInt8 := if Fp.isLexLargest a.y then 0xA0 else 0x80
    out.set! 0 (out[0]! ||| flags)

def fp2Masked (b : ByteArray) (o : Nat) : Option Fp2 :=
  match fpMasked b o, Fp.ofBytes b (o + 48) with
  | some c1, some c0 => some ⟨c0, c1⟩
  | _, _ => none

def fp2Plain (b : ByteArray) (o : Nat) : Option Fp2 :=
  match Fp.ofBytes b o, Fp.ofBytes b (o + 48) with
  | some c1, some c0 => some ⟨c0, c1⟩
  | _, _ => none

/-- The 96-byte compressed form. -/
def g2Uncompress (b : ByteArray) (o : Nat) : Option G2A :=
  let b0 := b[o]!
  if b0 &&& 0x80 == 0 then none
  else if b0 &&& 0x40 != 0 then
    if b0 &&& 0x3F == 0 && allZeroFrom b (o + 1) 95 then some G2A.infinity else none
  else
    match fp2Masked b o with
    | none => none
    | some x =>
      match Fp2.sqrt (Fp2.add (Fp2.mul (Fp2.sqr x) x) b2) with
      | none => none
      | some y0 =>
        let wantLarge := b0 &&& 0x20 != 0
        let y := if Fp2.isLexLargest y0 != wantLarge then Fp2.neg y0 else y0
        some ⟨x, y⟩

def g2Deserialize (b : ByteArray) (o : Nat) : Option G2A :=
  let b0 := b[o]!
  if b0 &&& 0xE0 == 0 then
    match fp2Masked b o, fp2Plain b (o + 96) with
    | some x, some y =>
      let a : G2A := ⟨x, y⟩
      if G2A.onCurve a then some a else none
    | _, _ => none
  else if b0 &&& 0x80 != 0 then g2Uncompress b o
  else if b0 &&& 0x40 != 0 && b0 &&& 0x3F == 0 && allZeroFrom b (o + 1) 191 then some G2A.infinity
  else none

/-- blst `PublicKey::from_bytes` for min-sig: 96 compressed or 192 uncompressed bytes, on the
curve, no subgroup check. -/
def g2FromBytes (b : ByteArray) : Option G2A :=
  if b.size == 192 && b[0]! &&& 0x80 == 0 then g2Deserialize b 0
  else if b.size == 96 && b[0]! &&& 0x80 != 0 then g2Uncompress b 0
  else none

def g2Compress (a : G2A) : ByteArray :=
  if G2A.isInf a then (Fast.zeroed 96 96).set! 0 0xC0
  else
    let out := Fp.toBytes a.x.c1 ++ Fp.toBytes a.x.c0
    let flags : UInt8 := if Fp2.isLexLargest a.y then 0xA0 else 0x80
    out.set! 0 (out[0]! ||| flags)

end Bls
