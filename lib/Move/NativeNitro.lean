import Fast
import Encoding.Bcs
import Encoding.Hex
import Crypto.Sha256
import Crypto.Sha512
import Crypto.Mont
import Crypto.P256
import Crypto.Ecdsa

/-!
# AWS Nitro Enclave Attestation (`0x2::nitro_attestation::load_nitro_attestation_internal`)

Exact port of `zui/src/natives/{cbor,x509,nitro}.zig` plus SHA-384 and ECDSA P-384 verification.
* CBOR decoder matching `ciborium 0.2.0` (including indefinite strings/arrays/maps, 4096B UTF-8
  window quirk, bignum tags 2/3, float16/32/64, and `roundTrip` normalization)
* Strict DER X.509 certificate parser (`x509-parser 0.17` / `asn1-rs 0.7`)
* SHA-384 (FIPS 180-4) and ECDSA P-384 / P-256 verification (matching `ring 0.17` ASN.1 DER sigs
  and raw 96-byte COSE_Sign1 ES384 signatures)
-/

namespace Move
namespace NativeNitro

-- ============================================================================
-- SHA-384 (FIPS 180-4, reusing `Sha512.compress` & `Sha512.tail`)
-- ============================================================================

def sha384Init : Array UInt64 := #[
  0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
  0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4]

def sha384 (data : ByteArray) : ByteArray := Id.run do
  let mut h := sha384Init
  let full := data.size / 128
  for i in [0:full] do
    h := Sha512.compress h data (i * 128)
  let t := Sha512.tail data
  let tBlocks := t.size / 128
  for i in [0:tBlocks] do
    h := Sha512.compress h t (i * 128)
  let mut out := ByteArray.emptyWithCapacity 48
  for i in [0:6] do
    let w := h[i]!
    for k in [0:8] do
      out := out.push (w >>> ((7 - k).toUInt64 * 8)).toUInt8
  return out

-- ============================================================================
-- 384-bit Montgomery Arithmetic & NIST P-384 ECDSA Verification
-- ============================================================================

private abbrev Num12 := Array UInt64

private def n12Zero : Num12 := Array.replicate 12 0
private def n12One : Num12 := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def n12IsZero (a : Num12) : Bool := Id.run do
  for i in [0:12] do
    if a[i]! != 0 then return false
  return true

private def n12Same (a b : Num12) : Bool := Id.run do
  for i in [0:12] do
    if a[i]! != b[i]! then return false
  return true

private def n12AtLeast (a b : Num12) : Bool := Id.run do
  let mut i : Nat := 12
  while i > 0 do
    i := i - 1
    if a[i]! != b[i]! then return a[i]! > b[i]!
  return true

private def n12SubRaw (a b : Num12) : Num12 := Id.run do
  let mut out : Num12 := Array.emptyWithCapacity 12
  let mut borrow : UInt64 := 0
  for i in [0:12] do
    let need := b[i]! + borrow
    if a[i]! >= need then
      out := out.push (a[i]! - need)
      borrow := 0
    else
      out := out.push ((0x100000000 : UInt64) + a[i]! - need)
      borrow := 1
  return out

private def n12AddMod (m a b : Num12) : Num12 := Id.run do
  let mut out : Num12 := Array.emptyWithCapacity 12
  let mut carry : UInt64 := 0
  for i in [0:12] do
    let s := a[i]! + b[i]! + carry
    out := out.push (s &&& 0xFFFFFFFF)
    carry := s >>> 32
  if carry != 0 || n12AtLeast out m then return n12SubRaw out m
  return out

private def n12SubMod (m a b : Num12) : Num12 := Id.run do
  if n12AtLeast a b then return n12SubRaw a b
  let mut out : Num12 := Array.emptyWithCapacity 12
  let mut carry : UInt64 := 0
  for i in [0:12] do
    let s := a[i]! + m[i]! + carry
    out := out.push (s &&& 0xFFFFFFFF)
    carry := s >>> 32
  return n12SubRaw out b

private def n12Inv32 (m0 : UInt64) : UInt64 := Id.run do
  let mut x : UInt64 := 1
  for _ in [0:5] do
    x := (x * (2 - m0 * x)) &&& 0xFFFFFFFF
  return ((0x100000000 : UInt64) - x) &&& 0xFFFFFFFF

private def n12MulRaw (m : Num12) (inv0 : UInt64) (a b : Num12) : Num12 := Id.run do
  let mut t : Array UInt64 := Array.replicate 14 0
  for i in [0:12] do
    let ai := a[i]!
    let mut carry : UInt64 := 0
    for j in [0:12] do
      let s := t[j]! + ai * b[j]! + carry
      t := t.set! j (s &&& 0xFFFFFFFF)
      carry := s >>> 32
    let s12 := t[12]! + carry
    t := t.set! 12 (s12 &&& 0xFFFFFFFF)
    t := t.set! 13 (t[13]! + (s12 >>> 32))
    let q := (t[0]! * inv0) &&& 0xFFFFFFFF
    let mut c2 := (t[0]! + q * m[0]!) >>> 32
    for j in [1:12] do
      let s := t[j]! + q * m[j]! + c2
      t := t.set! (j - 1) (s &&& 0xFFFFFFFF)
      c2 := s >>> 32
    let s11 := t[12]! + c2
    t := t.set! 11 (s11 &&& 0xFFFFFFFF)
    t := t.set! 12 (t[13]! + (s11 >>> 32))
    t := t.set! 13 0
  let mut res : Num12 := Array.emptyWithCapacity 12
  for i in [0:12] do res := res.push t[i]!
  if t[12]! != 0 || n12AtLeast res m then return n12SubRaw res m
  return res

private structure Field12 where
  m : Num12
  inv0 : UInt64
  one : Num12
  r2 : Num12
  deriving Inhabited

private def Field12.make (m : Num12) : Field12 := Id.run do
  let inv0 := n12Inv32 m[0]!
  let mut r := n12One
  for _ in [0:384] do r := n12AddMod m r r
  let mut r2 := r
  for _ in [0:384] do r2 := n12AddMod m r2 r2
  return ⟨m, inv0, r, r2⟩

private def Field12.mul (f : Field12) (a b : Num12) : Num12 := n12MulRaw f.m f.inv0 a b
private def Field12.enter (f : Field12) (a : Num12) : Num12 := f.mul a f.r2
private def Field12.leave (f : Field12) (a : Num12) : Num12 := f.mul a n12One

private def Field12.pow (f : Field12) (base exp : Num12) : Num12 := Id.run do
  let mut acc := f.one
  let mut cur := base
  for i in [0:12] do
    let w := exp[i]!
    for b in [0:32] do
      if (w >>> b.toUInt64) &&& 1 == 1 then
        acc := f.mul acc cur
      cur := f.mul cur cur
  return acc

private def Field12.inv (f : Field12) (a : Num12) : Num12 :=
  f.pow a (n12SubRaw f.m #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])

private def n12FromBe (b : ByteArray) (o : Nat) : Num12 := Id.run do
  let mut out : Num12 := Array.emptyWithCapacity 12
  for i in [0:12] do
    let p := o + (11 - i) * 4
    let w := (b[p]!.toUInt64 <<< 24) ||| (b[p + 1]!.toUInt64 <<< 16) |||
             (b[p + 2]!.toUInt64 <<< 8) ||| b[p + 3]!.toUInt64
    out := out.push w
  return out

private def p384P : Num12 := #[
  0xFFFFFFFF, 0x00000000, 0x00000000, 0xFFFFFFFF, 0xFFFFFFFE, 0xFFFFFFFF,
  0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]

private def p384N : Num12 := #[
  0xCCC52973, 0xECEC196A, 0x48B0A77A, 0x581A0DB2, 0xF4372DDF, 0xC7634D81,
  0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]

private def p384Fp : Field12 := Field12.make p384P
private def p384Fn : Field12 := Field12.make p384N
private def p384B : Num12 :=
  p384Fp.enter (n12FromBe (Hex.decode "b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef") 0)
private def p384Three : Num12 := p384Fp.enter #[3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p384SqrtExp : Num12 := #[
  0x00000000, 0x40000000, 0x00000000, 0xC0000000, 0xFFFFFFFF, 0xFFFFFFFF,
  0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0x3FFFFFFF]

private structure P384Pt where
  x : Num12
  y : Num12
  z : Num12
  deriving Inhabited

private def p384Inf : P384Pt := ⟨p384Fp.one, p384Fp.one, n12Zero⟩
private def p384Gen : P384Pt := ⟨
  p384Fp.enter (n12FromBe (Hex.decode "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7") 0),
  p384Fp.enter (n12FromBe (Hex.decode "3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f") 0),
  p384Fp.one⟩

private def p384Add (a b : Num12) : Num12 := n12AddMod p384P a b
private def p384Sub (a b : Num12) : Num12 := n12SubMod p384P a b
private def p384Mul (a b : Num12) : Num12 := p384Fp.mul a b

private def p384Double (a : P384Pt) : P384Pt :=
  if n12IsZero a.z then p384Inf
  else
    let zz := p384Mul a.z a.z
    let m0 := p384Mul (p384Add a.x zz) (p384Sub a.x zz)
    let m := p384Add (p384Add m0 m0) m0
    let y2 := p384Mul a.y a.y
    let xy2 := p384Mul a.x y2
    let s := p384Add (p384Add xy2 xy2) (p384Add xy2 xy2)
    let x3 := p384Sub (p384Mul m m) (p384Add s s)
    let y4 := p384Mul y2 y2
    let y4_2 := p384Add y4 y4
    let y4_4 := p384Add y4_2 y4_2
    let y4_8 := p384Add y4_4 y4_4
    let y3 := p384Sub (p384Mul m (p384Sub s x3)) y4_8
    let yz := p384Mul a.y a.z
    ⟨x3, y3, p384Add yz yz⟩

private def p384PtAdd (a b : P384Pt) : P384Pt :=
  if n12IsZero a.z then b
  else if n12IsZero b.z then a
  else
    let z1z1 := p384Mul a.z a.z
    let z2z2 := p384Mul b.z b.z
    let u1 := p384Mul a.x z2z2
    let u2 := p384Mul b.x z1z1
    let s1 := p384Mul (p384Mul a.y b.z) z2z2
    let s2 := p384Mul (p384Mul b.y a.z) z1z1
    let h := p384Sub u2 u1
    let r := p384Sub s2 s1
    if n12IsZero h then
      if n12IsZero r then p384Double a else p384Inf
    else
      let hh := p384Mul h h
      let hhh := p384Mul hh h
      let u1hh := p384Mul u1 hh
      let x3 := p384Sub (p384Sub (p384Mul r r) hhh) (p384Add u1hh u1hh)
      let y3 := p384Sub (p384Mul r (p384Sub u1hh x3)) (p384Mul s1 hhh)
      let z3 := p384Mul (p384Mul a.z b.z) h
      ⟨x3, y3, z3⟩

private def p384Combine (j : Num12) (a : P384Pt) (k : Num12) (b : P384Pt) : P384Pt := Id.run do
  let ab := p384PtAdd a b
  let mut acc := p384Inf
  let mut wi : Nat := 12
  while wi > 0 do
    wi := wi - 1
    let jw := j[wi]!
    let kw := k[wi]!
    let mut bi : Nat := 32
    while bi > 0 do
      bi := bi - 1
      acc := p384Double acc
      let jb := (jw >>> bi.toUInt64) &&& 1
      let kb := (kw >>> bi.toUInt64) &&& 1
      if jb == 1 && kb == 1 then acc := p384PtAdd acc ab
      else if jb == 1 then acc := p384PtAdd acc a
      else if kb == 1 then acc := p384PtAdd acc b
  return acc

private def p384Rhs (xm : Num12) : Num12 :=
  p384Add (p384Sub (p384Mul (p384Mul xm xm) xm) (p384Mul p384Three xm)) p384B

private def p384ParseSec1 (key : ByteArray) (uncompressedOnly : Bool) : Option P384Pt :=
  if key.size == 97 && key[0]! == 4 then
    let x := n12FromBe key 1
    let y := n12FromBe key 49
    if n12AtLeast x p384P || n12AtLeast y p384P then none
    else
      let xm := p384Fp.enter x
      let ym := p384Fp.enter y
      if n12Same (p384Mul ym ym) (p384Rhs xm) then some ⟨xm, ym, p384Fp.one⟩ else none
  else if !uncompressedOnly && key.size == 49 && (key[0]! == 2 || key[0]! == 3) then
    let x := n12FromBe key 1
    if n12AtLeast x p384P then none
    else
      let xm := p384Fp.enter x
      let rhs := p384Rhs xm
      let y := p384Fp.pow rhs p384SqrtExp
      if !(n12Same (p384Mul y y) rhs) then none
      else
        let isOdd := (p384Fp.leave y)[0]! &&& 1 == 1
        let wantOdd := key[0]! == 3
        let yFin := if isOdd == wantOdd then y else p384Sub n12Zero y
        some ⟨xm, yFin, p384Fp.one⟩
  else none

private def p384ModN (x : Num12) : Num12 :=
  if n12AtLeast x p384N then n12SubRaw x p384N else x

private def p384MulN (a b : Num12) : Num12 :=
  p384Fn.leave (p384Fn.mul (p384Fn.enter a) (p384Fn.enter b))

private def p384InvN (a : Num12) : Num12 :=
  p384Fn.leave (p384Fn.inv (p384Fn.enter a))

private def p384VerifyRaw (key msg sig : ByteArray) (isSha384 uncompressedOnly : Bool) : Bool := Id.run do
  if sig.size != 96 then return false
  let mut q : P384Pt := default
  match p384ParseSec1 key uncompressedOnly with | none => return false | some pt0 => q := pt0
  let r := n12FromBe sig 0
  let s := n12FromBe sig 48
  if n12IsZero r || n12IsZero s || n12AtLeast r p384N || n12AtLeast s p384N then return false
  let digest := if isSha384 then sha384 msg else (Fast.zeroed 16 16) ++ Sha256.hash msg
  let z := p384ModN (n12FromBe digest 0)
  let w := p384InvN s
  let pt := p384Combine (p384MulN z w) p384Gen (p384MulN r w) q
  if n12IsZero pt.z then return false
  let zi := p384Fp.inv pt.z
  let zz := p384Mul zi zi
  let x := p384Fp.leave (p384Mul pt.x zz)
  return n12Same (p384ModN x) r

private def p256VerifyRaw (key msg sig : ByteArray) (isSha384 : Bool) : Bool := Id.run do
  if key.size != 65 || key[0]! != 4 || sig.size != 64 then return false
  let mut q : P256.Point := default
  match Ecdsa.R1.parse key with | none => return false | some pt0 => q := pt0
  let r := Ecdsa.be sig 0
  let s := Ecdsa.be sig 32
  if Mont.isZero r || Mont.isZero s || Mont.atLeast r Ecdsa.R1.n || Mont.atLeast s Ecdsa.R1.n then
    return false
  let digest := if isSha384 then (sha384 msg).extract 0 32 else Sha256.hash msg
  let z := Ecdsa.R1.modN (Ecdsa.be digest 0)
  let w := Ecdsa.R1.invN s
  let pt := P256.combine (Ecdsa.R1.mulN z w) P256.generator (Ecdsa.R1.mulN r w) q
  if Mont.isZero pt.z then return false
  let (x, _) := Ecdsa.R1.affine pt
  return Mont.same (Ecdsa.R1.modN x) r

-- ============================================================================
-- CBOR Decoder (`ciborium 0.2.0`)
-- ============================================================================

private inductive CborVal where
  | int (isNeg : Bool) (mag : UInt64) -- isNeg=false: +mag; isNeg=true: -1 - mag
  | bytes (b : ByteArray)
  | floatBits (bits : UInt64)
  | text (b : ByteArray)
  | bool (v : Bool)
  | null
  | tag (t : UInt64) (inner : CborVal)
  | array (items : Array CborVal)
  | map (keys : Array CborVal) (vals : Array CborVal)
  deriving Inhabited

private def bytesEq (a b : ByteArray) : Bool :=
  a.size == b.size && Fast.sameAt a 0 b 0 a.size

private def f64BitsEq (a b : UInt64) : Bool :=
  let aNan := (a &&& 0x7ff0000000000000) == 0x7ff0000000000000 && (a &&& 0x000fffffffffffff) != 0
  let bNan := (b &&& 0x7ff0000000000000) == 0x7ff0000000000000 && (b &&& 0x000fffffffffffff) != 0
  if aNan || bNan then false
  else if (a &&& 0x7fffffffffffffff) == 0 && (b &&& 0x7fffffffffffffff) == 0 then true -- +0.0 == -0.0
  else a == b

private partial def cborValEq (a b : CborVal) : Bool :=
  match a, b with
  | .int an am, .int bn bm => an == bn && am == bm
  | .bytes x, .bytes y => bytesEq x y
  | .floatBits x, .floatBits y => f64BitsEq x y
  | .text x, .text y => bytesEq x y
  | .bool x, .bool y => x == y
  | .null, .null => true
  | .tag ta va, .tag tb vb => ta == tb && cborValEq va vb
  | .array xa, .array xb => Id.run do
    if xa.size != xb.size then return false
    for i in [0:xa.size] do
      if !(cborValEq xa[i]! xb[i]!) then return false
    return true
  | .map ka va, .map kb vb => Id.run do
    if ka.size != kb.size then return false
    for i in [0:ka.size] do
      if !(cborValEq ka[i]! kb[i]!) || !(cborValEq va[i]! vb[i]!) then return false
    return true
  | _, _ => false

private def clz16 (x : UInt64) : Nat := Id.run do
  let mut c : Nat := 0
  let mut v := x &&& 0xffff
  for _ in [0:16] do
    if (v &&& 0x8000) != 0 then break
    c := c + 1
    v := v <<< 1
  return c

private def halfToF64Bits (h : UInt64) : UInt64 :=
  let sign : UInt64 := (h &&& 0x8000) <<< 48
  let exp : UInt64 := h &&& 0x7c00
  let man : UInt64 := h &&& 0x03ff
  if (h &&& 0x7fff) == 0 then sign
  else if exp == 0x7c00 then
    if man == 0 then sign ||| (0x7ff0000000000000 : UInt64)
    else sign ||| (0x7ff8000000000000 : UInt64) ||| (man <<< 42)
  else if exp == 0 then
    let e := (clz16 man - 6).toUInt64
    let exp64 := (1023 - 15 - e) <<< 52
    let man64 := ((man <<< (e + 1)) &&& 0x3ff) <<< 42
    sign ||| exp64 ||| man64
  else
    let exp64 := ((exp >>> 10) + 1023 - 15) <<< 52
    sign ||| exp64 ||| (man <<< 42)

private def f32ToF64Bits (u : UInt64) : UInt64 :=
  let sign : UInt64 := (u &&& 0x80000000) <<< 32
  let exp : UInt64 := (u >>> 23) &&& 0xff
  let man : UInt64 := u &&& 0x7fffff
  if exp == 0 && man == 0 then sign
  else if exp == 0xff then
    if man == 0 then sign ||| (0x7ff0000000000000 : UInt64)
    else sign ||| (0x7ff8000000000000 : UInt64) ||| (man <<< 29)
  else if exp == 0 then Id.run do
    let mut m := man
    let mut e : UInt64 := 1023 - 126
    while (m &&& 0x800000) == 0 do
      m := m <<< 1
      e := e - 1
    let mClean := m &&& 0x7fffff
    return sign ||| (e <<< 52) ||| (mClean <<< 29)
  else
    let exp64 := (exp + 1023 - 127) <<< 52
    sign ||| exp64 ||| (man <<< 29)

private def cborTextValid (s : ByteArray) : Bool := Id.run do
  let mut i : Nat := 0
  while i < s.size do
    let stop := if i + 4096 < s.size then i + 4096 else s.size
    if !(Bcs.utf8Valid s i stop) then return false
    i := i + 4096
  return true

private inductive CborHdr where
  | pos (x : UInt64)
  | neg (x : UInt64)
  | floatBits (bits : UInt64)
  | simple (s : UInt8)
  | tag (t : UInt64)
  | brk
  | bytes (len : Option UInt64)
  | text (len : Option UInt64)
  | array (len : Option UInt64)
  | map (len : Option UInt64)
  deriving Inhabited

private def be16 (b : ByteArray) (p : Nat) : UInt64 :=
  (b[p]!.toUInt64 <<< 8) ||| b[p + 1]!.toUInt64

private def be32 (b : ByteArray) (p : Nat) : UInt64 :=
  (b[p]!.toUInt64 <<< 24) ||| (b[p + 1]!.toUInt64 <<< 16) |||
  (b[p + 2]!.toUInt64 <<< 8) ||| b[p + 3]!.toUInt64

private def be64 (b : ByteArray) (p : Nat) : UInt64 :=
  (be32 b p <<< 32) ||| be32 b (p + 4)

private def cborReadHdr (inp : ByteArray) (pos : Nat) : Option (CborHdr × Nat) := Id.run do
  if pos >= inp.size then return none
  let b := inp[pos]!
  let major := b >>> 5
  let minor := b &&& 0x1f
  let mut p := pos + 1
  let mut argOpt : Option UInt64 := none
  if minor <= 23 then
    argOpt := some minor.toUInt64
  else if minor == 24 then
    if p >= inp.size then return none
    argOpt := some inp[p]!.toUInt64; p := p + 1
  else if minor == 25 then
    if p + 2 > inp.size then return none
    argOpt := some (be16 inp p); p := p + 2
  else if minor == 26 then
    if p + 4 > inp.size then return none
    argOpt := some (be32 inp p); p := p + 4
  else if minor == 27 then
    if p + 8 > inp.size then return none
    argOpt := some (be64 inp p); p := p + 8
  else if minor == 31 then
    argOpt := none
  else
    return none
  if major == 0 then
    match argOpt with | some x => return some (.pos x, p) | none => return none
  else if major == 1 then
    match argOpt with | some x => return some (.neg x, p) | none => return none
  else if major == 2 then return some (.bytes argOpt, p)
  else if major == 3 then return some (.text argOpt, p)
  else if major == 4 then return some (.array argOpt, p)
  else if major == 5 then return some (.map argOpt, p)
  else if major == 6 then
    match argOpt with | some x => return some (.tag x, p) | none => return none
  else
    if minor <= 23 then return some (.simple minor, p)
    else if minor == 24 then
      match argOpt with | some x => return some (.simple x.toUInt8, p) | none => return none
    else if minor == 25 then
      match argOpt with | some x => return some (.floatBits (halfToF64Bits x), p) | none => return none
    else if minor == 26 then
      match argOpt with | some x => return some (.floatBits (f32ToF64Bits x), p) | none => return none
    else if minor == 27 then
      match argOpt with | some x => return some (.floatBits x, p) | none => return none
    else return some (.brk, p)

private def cborReadString (inp : ByteArray) (pos0 : Nat) (firstLen : Option UInt64) (isText : Bool)
    (rejectIndefBytes : Bool) : Option (ByteArray × Nat) := Id.run do
  match firstLen with
  | some n =>
    if n > (inp.size - pos0).toUInt64 then return none
    let stop := pos0 + n.toNat
    let s := inp.extract pos0 stop
    if isText && !(cborTextValid s) then return none
    return some (s, stop)
  | none =>
    if !isText && rejectIndefBytes then return none
    let mut out := ByteArray.empty
    let mut nested : Nat := 1
    let mut pos := pos0
    while true do
      match cborReadHdr inp pos with
      | none => return none
      | some (h, p1) =>
        pos := p1
        match h with
        | .brk =>
          if nested == 1 then return some (out, pos)
          nested := nested - 1
        | .bytes lOpt =>
          if isText then return none
          match lOpt with
          | some n =>
            if n > (inp.size - pos).toUInt64 then return none
            let stop := pos + n.toNat
            out := out ++ inp.extract pos stop
            pos := stop
          | none => nested := nested + 1
        | .text lOpt =>
          if !isText then return none
          match lOpt with
          | some n =>
            if n > (inp.size - pos).toUInt64 then return none
            let stop := pos + n.toNat
            let s := inp.extract pos stop
            if !(cborTextValid s) then return none
            out := out ++ s
            pos := stop
          | none => nested := nested + 1
        | _ => return none
    return none

private def cborBignum (isNeg : Bool) (b : ByteArray) : Option CborVal := Id.run do
  -- b.size <= 16; big-endian u128
  let mut hi : UInt64 := 0
  let mut lo : UInt64 := 0
  for i in [0:b.size] do
    hi := (hi <<< 8) ||| (lo >>> 56)
    lo := (lo <<< 8) ||| b[i]!.toUInt64
  if !isNeg then
    if hi == 0 then return some (.int false lo)
    -- strip leading zeros of 16-byte BE
    let mut be16b := ByteArray.emptyWithCapacity 16
    for k in [0:8] do be16b := be16b.push (hi >>> ((7 - k).toUInt64 * 8)).toUInt8
    for k in [0:8] do be16b := be16b.push (lo >>> ((7 - k).toUInt64 * 8)).toUInt8
    let mut i : Nat := 0
    while i < 16 && be16b[i]! == 0 do i := i + 1
    return some (.tag 2 (.bytes (be16b.extract i 16)))
  else
    if hi >= 0x8000000000000000 then return none -- > i128::MAX
    if hi == 0 then return some (.int true lo)
    let mut be16b := ByteArray.emptyWithCapacity 16
    for k in [0:8] do be16b := be16b.push (hi >>> ((7 - k).toUInt64 * 8)).toUInt8
    for k in [0:8] do be16b := be16b.push (lo >>> ((7 - k).toUInt64 * 8)).toUInt8
    let mut i : Nat := 0
    while i < 16 && be16b[i]! == 0 do i := i + 1
    return some (.tag 3 (.bytes (be16b.extract i 16)))

private partial def cborDecodeFromHdr (inp : ByteArray) (pos : Nat) (h : CborHdr) (recLeft : Nat)
    (rejectIndefBytes : Bool) : Option (CborVal × Nat) := Id.run do
  match h with
  | .pos x => return some (.int false x, pos)
  | .neg x => return some (.int true x, pos)
  | .bytes lOpt =>
    match cborReadString inp pos lOpt false rejectIndefBytes with
    | none => return none
    | some (s, p1) => return some (.bytes s, p1)
  | .text lOpt =>
    match cborReadString inp pos lOpt true rejectIndefBytes with
    | none => return none
    | some (s, p1) => return some (.text s, p1)
  | .array lOpt =>
    if recLeft == 0 then return none
    let mut out : Array CborVal := #[]
    let mut p := pos
    match lOpt with
    | some n =>
      if n > (inp.size - p).toUInt64 then return none
      for _ in [0:n.toNat] do
        match cborReadHdr inp p with
        | none => return none
        | some (eh, p1) =>
          match cborDecodeFromHdr inp p1 eh (recLeft - 1) rejectIndefBytes with
          | none => return none
          | some (ev, p2) => out := out.push ev; p := p2
      return some (.array out, p)
    | none =>
      while true do
        match cborReadHdr inp p with
        | none => return none
        | some (eh, p1) =>
          match eh with
          | .brk => return some (.array out, p1)
          | _ =>
            match cborDecodeFromHdr inp p1 eh (recLeft - 1) rejectIndefBytes with
            | none => return none
            | some (ev, p2) => out := out.push ev; p := p2
      return none
  | .map lOpt =>
    if recLeft == 0 then return none
    let mut ks : Array CborVal := #[]
    let mut vs : Array CborVal := #[]
    let mut p := pos
    match lOpt with
    | some n =>
      if n > ((inp.size - p) / 2).toUInt64 then return none
      for _ in [0:n.toNat] do
        match cborReadHdr inp p with
        | none => return none
        | some (kh, p1) =>
          match cborDecodeFromHdr inp p1 kh (recLeft - 1) rejectIndefBytes with
          | none => return none
          | some (kv, p2) =>
            match cborReadHdr inp p2 with
            | none => return none
            | some (vh, p3) =>
              match cborDecodeFromHdr inp p3 vh (recLeft - 1) rejectIndefBytes with
              | none => return none
              | some (vv, p4) =>
                ks := ks.push kv; vs := vs.push vv; p := p4
      return some (.map ks vs, p)
    | none =>
      while true do
        match cborReadHdr inp p with
        | none => return none
        | some (kh, p1) =>
          match kh with
          | .brk => return some (.map ks vs, p1)
          | _ =>
            match cborDecodeFromHdr inp p1 kh (recLeft - 1) rejectIndefBytes with
            | none => return none
            | some (kv, p2) =>
              match cborReadHdr inp p2 with
              | none => return none
              | some (vh, p3) =>
                match cborDecodeFromHdr inp p3 vh (recLeft - 1) rejectIndefBytes with
                | none => return none
                | some (vv, p4) =>
                  ks := ks.push kv; vs := vs.push vv; p := p4
      return none
  | .tag t =>
    match cborReadHdr inp pos with
    | none => return none
    | some (nh, p1) =>
      if t == 2 || t == 3 then
        match nh with
        | .bytes (some n) =>
          if n <= 16 then
            if n > (inp.size - p1).toUInt64 then return none
            let b := inp.extract p1 (p1 + n.toNat)
            match cborBignum (t == 3) b with
            | none => return none
            | some bv => return some (bv, p1 + n.toNat)
        | _ => ()
      if recLeft == 0 then return none
      match cborDecodeFromHdr inp p1 nh (recLeft - 1) rejectIndefBytes with
      | none => return none
      | some (iv, p2) => return some (.tag t iv, p2)
  | .floatBits bits => return some (.floatBits bits, pos)
  | .simple s =>
    if s == 20 then return some (.bool false, pos)
    else if s == 21 then return some (.bool true, pos)
    else if s == 22 || s == 23 then return some (.null, pos)
    else return none
  | .brk => return none

private def cborDecode (inp : ByteArray) : Option CborVal :=
  match cborReadHdr inp 0 with
  | none => none
  | some (h, p1) =>
    match cborDecodeFromHdr inp p1 h 256 false with
    | none => none
    | some (v, _) => some v

/-- Total top-level header pre-check for Protocol 143 strict CBOR (`simplify_nitro_header_validation`):
rejects empty input, invalid/truncated CBOR headers, and top-level indefinite-length byte strings (`0x5f`). -/
def cborStrictHeaderOk (inp : ByteArray) : Bool :=
  match cborReadHdr inp 0 with
  | none => false
  | some (.bytes none, _) => false
  | some _ => true

/-- Strict CBOR decode (Protocol 143 `simplify_nitro_header_validation`): rejects trailing
bytes after the top-level value and any indefinite-length byte strings (`0x5f ... 0xff`). -/
private def cborDecodeStrict (inp : ByteArray) : Option CborVal :=
  match cborReadHdr inp 0 with
  | none => none
  | some (.bytes none, _) => none
  | some (h, p1) =>
    match cborDecodeFromHdr inp p1 h 256 true with
    | none => none
    | some (v, pEnd) => if pEnd == inp.size then some v else none

/-- Public check for strict CBOR validity (Protocol 143 `simplify_nitro_header_validation`). -/
def cborStrictValid (inp : ByteArray) : Bool :=
  (cborDecodeStrict inp).isSome

private def cborMapSkippingTags (inp : ByteArray) : Option (Array CborVal × Array CborVal) := Id.run do
  let mut p : Nat := 0
  while true do
    match cborReadHdr inp p with
    | none => return none
    | some (h, p1) =>
      p := p1
      match h with
      | .tag _ => continue
      | .map lOpt =>
        match cborDecodeFromHdr inp p (.map lOpt) 256 false with
        | some (.map ks vs, _) => return some (ks, vs)
        | _ => return none
      | _ => return none
  return none

private partial def cborRoundTrip (v : CborVal) : Option CborVal :=
  match v with
  | .int _ _ | .bytes _ | .floatBits _ | .bool _ | .null => some v
  | .text t => if cborTextValid t then some v else none
  | .array arr => Id.run do
    let mut out : Array CborVal := Array.emptyWithCapacity arr.size
    for i in [0:arr.size] do
      match cborRoundTrip arr[i]! with
      | none => return none
      | some x => out := out.push x
    return some (.array out)
  | .map ks vs => Id.run do
    let mut ks2 : Array CborVal := Array.emptyWithCapacity ks.size
    let mut vs2 : Array CborVal := Array.emptyWithCapacity vs.size
    for i in [0:ks.size] do
      match cborRoundTrip ks[i]!, cborRoundTrip vs[i]! with
      | some k2, some v2 => ks2 := ks2.push k2; vs2 := vs2.push v2
      | _, _ => return none
    return some (.map ks2 vs2)
  | .tag t inner =>
    if t == 2 || t == 3 then
      match inner with
      | .bytes b => if b.size <= 16 then cborBignum (t == 3) b else
        match cborRoundTrip inner with | some i2 => some (.tag t i2) | none => none
      | _ => match cborRoundTrip inner with | some i2 => some (.tag t i2) | none => none
    else
      match cborRoundTrip inner with | some i2 => some (.tag t i2) | none => none

private def cborWriteHead (out0 : ByteArray) (major : UInt8) (n : UInt64) : ByteArray :=
  let m := major <<< 5
  if n < 24 then out0.push (m ||| n.toUInt8)
  else if n <= 0xff then (out0.push (m ||| 24)).push n.toUInt8
  else if n <= 0xffff then
    ((out0.push (m ||| 25)).push (n >>> 8).toUInt8).push n.toUInt8
  else if n <= 0xffffffff then
    let o1 := out0.push (m ||| 26)
    (((o1.push (n >>> 24).toUInt8).push (n >>> 16).toUInt8).push (n >>> 8).toUInt8).push n.toUInt8
  else Id.run do
    let mut o := out0.push (m ||| 27)
    for k in [0:8] do
      o := o.push (n >>> ((7 - k).toUInt64 * 8)).toUInt8
    return o

-- ============================================================================
-- X.509 DER Parser & Chain Verifier (`x509.zig`)
-- ============================================================================

private structure DerTlv where
  id : UInt8
  contentStart : Nat
  contentEnd : Nat
  rawStart : Nat
  rawEnd : Nat
  deriving Inhabited

private def derTlv (b : ByteArray) (pos stop : Nat) : Option DerTlv := Id.run do
  if pos + 2 > stop then return none
  let id := b[pos]!
  if (id &&& 0x1f) == 0x1f then return none
  let mut i := pos + 1
  let l0 := b[i]!
  i := i + 1
  let mut len : UInt64 := 0
  if l0 < 0x80 then
    len := l0.toUInt64
  else
    let n := (l0 &&& 0x7f).toNat
    if n == 0 || n == 0x7f || i + n > stop then return none
    for k in [0:n] do
      if len >= ((1 : UInt64) <<< 56) then return none
      len := (len <<< 8) ||| b[i + k]!.toUInt64
    i := i + n
  if len > (stop - i).toUInt64 then return none
  let endPos := i + len.toNat
  return some ⟨id, i, endPos, pos, endPos⟩

private def derExpect (b : ByteArray) (pos stop : Nat) (wantId : UInt8) : Option DerTlv :=
  match derTlv b pos stop with
  | some t => if t.id == wantId then some t else none
  | none => none

private def oidEcPublicKey : ByteArray := Hex.decode "2a8648ce3d0201"
private def oidP384 : ByteArray := Hex.decode "2b81040022"
private def oidP256 : ByteArray := Hex.decode "2a8648ce3d030107"
private def oidEcdsaSha256 : ByteArray := Hex.decode "2a8648ce3d040302"
private def oidEcdsaSha384 : ByteArray := Hex.decode "2a8648ce3d040303"
private def oidKeyUsage : ByteArray := Hex.decode "551d0f"
private def oidBasicConstraints : ByteArray := Hex.decode "551d13"

private structure X509AlgId where
  oid : ByteArray
  paramsOid : Option ByteArray
  deriving Inhabited

private def parseAlgId (b : ByteArray) (pos stop : Nat) : Option (X509AlgId × Nat) :=
  match derExpect b pos stop 0x30 with
  | none => none
  | some s =>
    match derExpect b s.contentStart s.contentEnd 0x06 with
    | none => none
    | some o =>
      let oid := b.extract o.contentStart o.contentEnd
      let params : Option ByteArray :=
        if o.rawEnd < s.contentEnd then
          match derTlv b o.rawEnd s.contentEnd with
          | some p => if p.id == 0x06 then some (b.extract p.contentStart p.contentEnd) else none
          | none => none
        else none
      some (⟨oid, params⟩, s.rawEnd)

private def dig2 (b : ByteArray) (p : Nat) : Option Nat :=
  let c0 := b[p]!; let c1 := b[p + 1]!
  if c0 < 48 || c0 > 57 || c1 < 48 || c1 > 57 then none
  else some ((c0 - 48).toNat * 10 + (c1 - 48).toNat)

private def daysInMonth (y m : Nat) : Nat :=
  if m == 2 then (if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else 31

/-- Days since 0000-03-01 (always >= 0 for year >= 1), shifted to Unix epoch (`epochShift = 719468`).
We store X.509 time as seconds since 0000-03-01 (always positive `UInt64` for valid years 0001..9999),
and shift `now_unix` by `+ 719468 * 86400`! -/
private def EPOCH_SHIFT_SECS : UInt64 := 719468 * 86400

private def parseX509Time (b : ByteArray) (pos stop : Nat) : Option (UInt64 × Nat) := Id.run do
  let mut t : DerTlv := default
  match derTlv b pos stop with | none => return none | some v => t := v
  let s := b.extract t.contentStart t.contentEnd
  let mut year : Nat := 0
  let mut off : Nat := 0
  if t.id == 0x17 then
    if s.size != 13 then return none
    match dig2 s 0 with
    | none => return none
    | some yy => year := if yy >= 50 then 1900 + yy else 2000 + yy
    off := 2
  else if t.id == 0x18 then
    if s.size != 15 then return none
    let mut c : Nat := 0
    match dig2 s 0 with | none => return none | some v => c := v
    let mut y2 : Nat := 0
    match dig2 s 2 with | none => return none | some v => y2 := v
    year := c * 100 + y2
    off := 4
  else return none
  if s[s.size - 1]! != 90 then return none -- 'Z'
  let mut mo : Nat := 0
  match dig2 s off with | none => return none | some v => mo := v
  let mut d : Nat := 0
  match dig2 s (off + 2) with | none => return none | some v => d := v
  let mut h : Nat := 0
  match dig2 s (off + 4) with | none => return none | some v => h := v
  let mut mi : Nat := 0
  match dig2 s (off + 6) with | none => return none | some v => mi := v
  let mut se : Nat := 0
  match dig2 s (off + 8) with | none => return none | some v => se := v
  if mo < 1 || mo > 12 || d < 1 || d > daysInMonth year mo || h > 23 || mi > 59 || se > 59 then
    return none
  if year == 0 && mo <= 2 then return none
  let y := if mo <= 2 then year - 1 else year
  let era := y / 400
  let yoe := y % 400
  let mp := if mo > 2 then mo - 3 else mo + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  let daysSince0000 := (era * 146097 + doe).toUInt64
  let secs := daysSince0000 * 86400 + (h * 3600 + mi * 60 + se).toUInt64
  return some (secs, t.rawEnd)

private def bitReverseU8 (x : UInt8) : UInt64 := Id.run do
  let mut out : UInt64 := 0
  let mut v := x
  for _ in [0:8] do
    out := (out <<< 1) ||| (v &&& 1).toUInt64
    v := v >>> 1
  return out

private structure X509Basic where
  critical : Bool
  ca : Bool
  pathLen : Option UInt64
  deriving Inhabited

private structure X509Cert where
  tbs : ByteArray
  issuer : ByteArray
  subject : ByteArray
  notBefore : UInt64   -- seconds since 0000-03-01
  notAfter : UInt64
  spkiAlg : X509AlgId
  spkiKey : ByteArray
  sigAlg : X509AlgId
  sig : ByteArray
  keyUsage : Option UInt64
  basic : Option X509Basic
  basicDup : Bool
  deriving Inhabited

private def parseX509Cert (der : ByteArray) : Option X509Cert := Id.run do
  let mut outer : DerTlv := default
  match derExpect der 0 der.size 0x30 with | none => return none | some v => outer := v
  let mut tbs : DerTlv := default
  match derExpect der outer.contentStart outer.contentEnd 0x30 with | none => return none | some v => tbs := v
  let mut sigAlg : X509AlgId := default
  let mut afterAlg : Nat := 0
  match parseAlgId der tbs.rawEnd outer.contentEnd with | none => return none | some (a, p0) => sigAlg := a; afterAlg := p0
  let mut sv : DerTlv := default
  match derExpect der afterAlg outer.contentEnd 0x03 with | none => return none | some v => sv := v
  if sv.contentStart >= sv.contentEnd || der[sv.contentStart]! != 0 then return none
  let sigBytes := der.extract (sv.contentStart + 1) sv.contentEnd
  let tbsBytes := der.extract tbs.rawStart tbs.rawEnd

  let mut p := tbs.contentStart
  let tbsEnd := tbs.contentEnd
  if p < tbsEnd && der[p]! == 0xa0 then
    match derTlv der p tbsEnd with
    | none => return none
    | some v =>
      match derExpect der v.contentStart v.contentEnd 0x02 with
      | none => return none
      | some vi =>
        if vi.rawEnd != v.contentEnd then return none
        p := v.rawEnd
  let mut serial : DerTlv := default
  match derExpect der p tbsEnd 0x02 with | none => return none | some v => serial := v
  let mut pAfterAlg : Nat := 0
  match parseAlgId der serial.rawEnd tbsEnd with | none => return none | some (_, p0) => pAfterAlg := p0
  let mut issuer : DerTlv := default
  match derExpect der pAfterAlg tbsEnd 0x30 with | none => return none | some v => issuer := v
  let mut validity : DerTlv := default
  match derExpect der issuer.rawEnd tbsEnd 0x30 with | none => return none | some v => validity := v
  let mut nb : UInt64 := 0
  let mut pNa : Nat := 0
  match parseX509Time der validity.contentStart validity.contentEnd with | none => return none | some (t0, p0) => nb := t0; pNa := p0
  let mut na : UInt64 := 0
  match parseX509Time der pNa validity.contentEnd with | none => return none | some (t0, _) => na := t0
  let mut subject : DerTlv := default
  match derExpect der validity.rawEnd tbsEnd 0x30 with | none => return none | some v => subject := v
  let mut spki : DerTlv := default
  match derExpect der subject.rawEnd tbsEnd 0x30 with | none => return none | some v => spki := v
  let mut kalg : X509AlgId := default
  let mut kbitsPos : Nat := 0
  match parseAlgId der spki.contentStart spki.contentEnd with | none => return none | some (a, p0) => kalg := a; kbitsPos := p0
  let mut kbits : DerTlv := default
  match derExpect der kbitsPos spki.contentEnd 0x03 with | none => return none | some v => kbits := v
  if kbits.contentStart >= kbits.contentEnd || der[kbits.contentStart]! != 0 then return none
  let spkiKey := der.extract (kbits.contentStart + 1) kbits.contentEnd

  p := spki.rawEnd
  if p < tbsEnd && der[p]! == 0x81 then
    match derTlv der p tbsEnd with | none => return none | some t => p := t.rawEnd
  if p < tbsEnd && der[p]! == 0x82 then
    match derTlv der p tbsEnd with | none => return none | some t => p := t.rawEnd

  let mut kuSeen : Nat := 0
  let mut keyUsage : Option UInt64 := none
  let mut basic : Option X509Basic := none
  let mut basicDup := false
  if p < tbsEnd && der[p]! == 0xa3 then
    let mut x : DerTlv := default
    match derTlv der p tbsEnd with | none => return none | some v => x := v
    let mut list : DerTlv := default
    match derExpect der x.contentStart x.contentEnd 0x30 with | none => return none | some v => list := v
    let mut ePos := list.contentStart
    while ePos < list.contentEnd do
      let mut ext : DerTlv := default
      match derExpect der ePos list.contentEnd 0x30 with | none => return none | some v => ext := v
      ePos := ext.rawEnd
      let mut oid : DerTlv := default
      match derExpect der ext.contentStart ext.contentEnd 0x06 with | none => return none | some v => oid := v
      let oidBytes := der.extract oid.contentStart oid.contentEnd
      let mut critical := false
      let mut rest := oid.rawEnd
      if rest < ext.contentEnd && der[rest]! == 0x01 then
        match derTlv der rest ext.contentEnd with
        | none => return none
        | some bv =>
          if bv.contentEnd - bv.contentStart != 1 then return none
          critical := der[bv.contentStart]! != 0
          rest := bv.rawEnd
      let mut val : DerTlv := default
      match derExpect der rest ext.contentEnd 0x04 with | none => return none | some v => val := v
      if bytesEq oidBytes oidKeyUsage then
        kuSeen := kuSeen + 1
        let mut bits : DerTlv := default
        match derExpect der val.contentStart val.contentEnd 0x03 with | none => return none | some v => bits := v
        if bits.contentStart >= bits.contentEnd then return none
        let mut flags : UInt64 := 0
        let dataStart := bits.contentStart + 1
        let dataLen := bits.contentEnd - dataStart
        let mut k := dataLen
        while k > 0 do
          k := k - 1
          flags := ((flags <<< 8) ||| bitReverseU8 der[dataStart + k]!) &&& 0xffff
        keyUsage := some flags
      else if bytesEq oidBytes oidBasicConstraints then
        if basic.isSome then basicDup := true
        let mut s : DerTlv := default
        match derExpect der val.contentStart val.contentEnd 0x30 with | none => return none | some v => s := v
        let mut ca := false
        let mut pl : Option UInt64 := none
        let mut q := s.contentStart
        if q < s.contentEnd && der[q]! == 0x01 then
          match derTlv der q s.contentEnd with
          | none => return none
          | some bv =>
            if bv.contentEnd - bv.contentStart != 1 then return none
            ca := der[bv.contentStart]! != 0
            q := bv.rawEnd
        if q < s.contentEnd then
          let mut nv : DerTlv := default
          match derExpect der q s.contentEnd 0x02 with | none => return none | some v => nv := v
          let nLen := nv.contentEnd - nv.contentStart
          if nLen == 0 || nLen > 5 || (der[nv.contentStart]! &&& 0x80) != 0 then return none
          let mut v : UInt64 := 0
          for k in [0:nLen] do v := (v <<< 8) ||| der[nv.contentStart + k]!.toUInt64
          if v > 0xffffffff then return none
          pl := some v
        basic := some ⟨critical, ca, pl⟩
  if kuSeen > 1 then keyUsage := none
  return some ⟨tbsBytes, der.extract issuer.rawStart issuer.rawEnd,
               der.extract subject.rawStart subject.rawEnd,
               nb, na, kalg, spkiKey, sigAlg, sigBytes, keyUsage, basic, basicDup⟩

private def decodeDerEcdsaSig (der : ByteArray) (n : Nat) : Option ByteArray := Id.run do
  let mut s : DerTlv := default
  match derExpect der 0 der.size 0x30 with | none => return none | some v => s := v
  if s.rawEnd != der.size then return none
  let mut out := Fast.zeroed (2 * n) (2 * n)
  let mut rPos := s.contentStart
  for k in [0:2] do
    let mut x : DerTlv := default
    match derExpect der rPos s.contentEnd 0x02 with | none => return none | some v => x := v
    rPos := x.rawEnd
    let mut vStart := x.contentStart
    let vEnd := x.contentEnd
    if vStart >= vEnd || (der[vStart]! &&& 0x80) != 0 then return none
    if der[vStart]! == 0 then
      if vEnd - vStart == 1 || (der[vStart + 1]! &&& 0x80) == 0 then return none
      vStart := vStart + 1
    let vLen := vEnd - vStart
    if vLen > n then return none
    let dstOff := k * n + (n - vLen)
    for j in [0:vLen] do
      out := out.set! (dstOff + j) der[vStart + j]!
  if rPos != s.contentEnd then return none
  return some out

private def verifyCertSignedBy (c issuer : X509Cert) : Bool :=
  match issuer.spkiAlg.paramsOid with
  | none => false
  | some curve =>
    let isSha384 := bytesEq c.sigAlg.oid oidEcdsaSha384
    let isSha256 := bytesEq c.sigAlg.oid oidEcdsaSha256
    if !isSha384 && !isSha256 then false
    else if bytesEq curve oidP384 then
      match decodeDerEcdsaSig c.sig 48 with
      | none => false
      | some raw => p384VerifyRaw issuer.spkiKey c.tbs raw isSha384 true
    else if bytesEq curve oidP256 then
      match decodeDerEcdsaSig c.sig 32 with
      | none => false
      | some raw => p256VerifyRaw issuer.spkiKey c.tbs raw isSha384
    else false

-- ============================================================================
-- AWS Nitro Root Certificate & Attestation Verification
-- ============================================================================

private def base64DecodeStd (s : String) : ByteArray := Id.run do
  let b := s.toUTF8
  let mut tbl : Array UInt8 := Array.replicate 256 0xff
  let alpha := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  for i in [0:64] do tbl := tbl.set! alpha[i]!.toNat i.toUInt8
  let mut out := ByteArray.emptyWithCapacity (b.size * 3 / 4)
  let mut i : Nat := 0
  while i + 3 < b.size do
    let v0 := tbl[b[i]!.toNat]!.toUInt64
    let v1 := tbl[b[i + 1]!.toNat]!.toUInt64
    let pad2 := b[i + 2]! == 61
    let pad3 := b[i + 3]! == 61
    let v2 := if pad2 then 0 else tbl[b[i + 2]!.toNat]!.toUInt64
    let v3 := if pad3 then 0 else tbl[b[i + 3]!.toNat]!.toUInt64
    let triple := (v0 <<< 18) ||| (v1 <<< 12) ||| (v2 <<< 6) ||| v3
    out := out.push (triple >>> 16).toUInt8
    if !pad2 then out := out.push (triple >>> 8).toUInt8
    if !pad3 then out := out.push triple.toUInt8
    i := i + 4
  return out

private def nitroRootDer : ByteArray :=
  base64DecodeStd "MIICETCCAZagAwIBAgIRAPkxdWgbkK/hHUbMtOTn+FYwCgYIKoZIzj0EAwMwSTELMAkGA1UEBhMCVVMxDzANBgNVBAoMBkFtYXpvbjEMMAoGA1UECwwDQVdTMRswGQYDVQQDDBJhd3Mubml0cm8tZW5jbGF2ZXMwHhcNMTkxMDI4MTMyODA1WhcNNDkxMDI4MTQyODA1WjBJMQswCQYDVQQGEwJVUzEPMA0GA1UECgwGQW1hem9uMQwwCgYDVQQLDANBV1MxGzAZBgNVBAMMEmF3cy5uaXRyby1lbmNsYXZlczB2MBAGByqGSM49AgEGBSuBBAAiA2IABPwCVOumCMHzaHDimtqQvkY4MpJzbolL//Zy2YlES1BR5TSksfbb48C8WBoyt7F2Bw7eEtaaP+ohG2bnUs990d0JX28TcPQXCEPZ3BABIeTPYwEoCWZEh8l5YoQwTcU/9KNCMEAwDwYDVR0TAQH/BAUwAwEB/zAdBgNVHQ4EFgQUkCW1DdkFR+eWw5b6cp3PmanfS5YwDgYDVR0PAQH/BAQDAgGGMAoGCCqGSM49BAMDA2kAMGYCMQCjfy+Rocm9Xue4YnwWmNJVA44fA0P5W2OpYow9OYCVRaEevL8uO1XYru5xtMPWrfMCMQCi85sWBbJwKKXdS6BptQFuZbT73o/gBh1qUxl/nNr12UO8Yfwr6wPLb+6NIwLz3/Y="

private def noDupCborKeys (ks : Array CborVal) : Bool := Id.run do
  for i in [0:ks.size] do
    for j in [0:i] do
      if cborValEq ks[i]! ks[j]! then return false
  return true

private def validProtectedHdr (b : ByteArray) (strict : Bool) : Bool :=
  match (if strict then cborDecodeStrict b else cborDecode b) with
  | some (.map ks vs) =>
    if ks.size != 1 then false
    else
      match ks[0]!, vs[0]! with
      | .int false 1, .int true 34 => true -- {1: -35}
      | _, _ => false
  | _ => false

/-- Public strict protected header check (Protocol 143): exact `{1: -35}` with no trailing bytes
and no indefinite-length byte strings. -/
def validProtectedHdrStrict (b : ByteArray) : Bool :=
  validProtectedHdr b true

private structure CoseSign1 where
  protectedBytes : ByteArray
  payload : ByteArray
  sig : ByteArray
  deriving Inhabited

private def parseCoseSign1With (bytes : ByteArray) (simplify : Bool) : Option CoseSign1 := Id.run do
  let mut v0 : CborVal := default
  match (if simplify then cborDecodeStrict bytes else cborDecode bytes) with
  | none => return none
  | some v => v0 := v
  let v := match v0 with
    | .tag t inner => if t == 18 then inner else CborVal.null
    | other => other
  let items := match v with | .array a => a | _ => #[]
  if simplify then
    -- Protocol 143 (`simplify_nitro_header_validation`): exact 4 fields, empty unprotected map,
    -- strict protected header `{1: -35}` with no trailing bytes.
    if items.size != 4 then return none
    match items[0]!, items[1]!, items[2]!, items[3]! with
    | .bytes pb, .map uks _, .bytes plb, .bytes sb =>
      if uks.size != 0 then return none
      if !(validProtectedHdr pb true) then return none
      if plb.size < 1 || plb.size >= 16384 || sb.size != 96 then return none
      return some ⟨pb, plb, sb⟩
    | _, _, _, _ => return none
  if items.size < 4 then return none
  let mut p : CborVal := default
  match cborRoundTrip items[0]! with | none => return none | some x => p := x
  let pBytes := match p with | .bytes b => b | _ => ByteArray.empty
  match p with | .bytes _ => () | _ => return none
  let mut u : CborVal := default
  match cborRoundTrip items[1]! with | none => return none | some x => u := x
  while true do
    match u with
    | .tag _ inner => u := inner
    | _ => break
  match u with
  | .map uks _ => if !(noDupCborKeys uks) then return none
  | _ => return none
  let mut pl : CborVal := default
  match cborRoundTrip items[2]! with | none => return none | some x => pl := x
  let plBytes := match pl with | .bytes b => b | _ => ByteArray.empty
  match pl with | .bytes _ => () | _ => return none
  let mut s : CborVal := default
  match cborRoundTrip items[3]! with | none => return none | some x => s := x
  let sBytes := match s with | .bytes b => b | _ => ByteArray.empty
  match s with | .bytes _ => () | _ => return none
  match cborMapSkippingTags pBytes with
  | none => return none
  | some (pks, _) => if !(noDupCborKeys pks) then return none
  if !(validProtectedHdr pBytes false) then return none
  if plBytes.size < 1 || plBytes.size >= 16384 || sBytes.size != 96 then return none
  return some ⟨pBytes, plBytes, sBytes⟩

private def parseCoseSign1 (bytes : ByteArray) : Option CoseSign1 :=
  parseCoseSign1With bytes false

structure NitroPcr where
  index : UInt8
  value : ByteArray
  deriving Inhabited

structure NitroDoc where
  moduleId : ByteArray
  timestamp : UInt64
  digest : ByteArray
  pcrs : Array NitroPcr
  publicKey : Option ByteArray
  userData : Option ByteArray
  nonce : Option ByteArray
  deriving Inhabited

private structure ParsedDoc where
  moduleId : ByteArray
  timestamp : UInt64
  digest : ByteArray
  pcrVec : Array ByteArray
  pcrMap : Array (Option ByteArray)
  certificate : ByteArray
  cabundle : Array ByteArray
  publicKey : Option ByteArray
  userData : Option ByteArray
  nonce : Option ByteArray
  deriving Inhabited

private def lookupTextMap (ks vs : Array CborVal) (key : ByteArray) : Option CborVal := Id.run do
  let mut found : Option CborVal := none
  for i in [0:ks.size] do
    match ks[i]! with
    | .text k => if bytesEq k key then found := some vs[i]!
    | _ => ()
  return found

private def optMapBytes (ks vs : Array CborVal) (key : ByteArray) : Option ByteArray :=
  match lookupTextMap ks vs key with
  | some (.bytes b) => some b
  | _ => none

private def isRequiredPcr (k : UInt64) : Bool :=
  k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 8

private def parseNitroDocWith (payload : ByteArray) (upgraded allNonzero alwaysReq simplify : Bool) : Option ParsedDoc := Id.run do
  let mut v : CborVal := default
  match (if simplify then cborDecodeStrict payload else cborDecode payload) with
  | none => return none
  | some x => v := x
  let (ks, vs) := match v with | .map k vv => (k, vv) | _ => (#[], #[])
  match v with | .map _ _ => () | _ => return none
  for i in [0:ks.size] do
    match ks[i]! with | .text _ => () | _ => return none
  if upgraded && !(noDupCborKeys ks) then return none

  let moduleId := match lookupTextMap ks vs "module_id".toUTF8 with
    | some (.text b) => b | _ => ByteArray.empty
  if moduleId.size == 0 then return none

  let digest := match lookupTextMap ks vs "digest".toUTF8 with
    | some (.text b) => b | _ => ByteArray.empty
  if !(bytesEq digest "SHA384".toUTF8) then return none

  let cert := match lookupTextMap ks vs "certificate".toUTF8 with
    | some (.bytes b) => b | _ => ByteArray.empty
  if cert.size == 0 || cert.size > 1024 then return none

  let timestamp := match lookupTextMap ks vs "timestamp".toUTF8 with
    | some (.int false ts) => ts | _ => 0
  match lookupTextMap ks vs "timestamp".toUTF8 with
  | some (.int false _) => () | _ => return none

  let pk := optMapBytes ks vs "public_key".toUTF8
  match pk with
  | some b =>
    if upgraded then
      if b.size > 1024 then return none
    else
      if b.size == 0 || b.size > 1024 then return none
  | none => ()
  let ud := optMapBytes ks vs "user_data".toUTF8
  match ud with
  | some b => if b.size > 512 then return none
  | none => ()
  let nonce := optMapBytes ks vs "nonce".toUTF8
  match nonce with
  | some b => if b.size > 512 then return none
  | none => ()

  let mut pks : Array CborVal := #[]
  let mut pvs : Array CborVal := #[]
  match lookupTextMap ks vs "pcrs".toUTF8 with
  | some (.map k0 v0) => pks := k0; pvs := v0
  | _ => return none
  if pks.size > 32 then return none
  let mut pcrVec : Array ByteArray := #[]
  let mut pcrMap : Array (Option ByteArray) := Array.replicate 256 none
  for i in [0:pks.size] do
    let k64 := match pks[i]! with | .int false x => x | _ => 0xffffffffffffffff
    match pks[i]! with | .int false _ => () | _ => return none
    let pval := match pvs[i]! with | .bytes b => b | _ => ByteArray.empty
    match pvs[i]! with | .bytes _ => () | _ => return none
    if pval.size != 32 && pval.size != 48 && pval.size != 64 then return none
    if isRequiredPcr k64 then pcrVec := pcrVec.push pval
    if upgraded then
      if k64 > 255 then return none
      let ki := k64.toNat
      if pcrMap[ki]!.isSome then return none
      if allNonzero then
        let mut nz := false
        for j in [0:pval.size] do
          if pval[j]! != 0 then nz := true; break
        if k64 <= 31 && (nz || (isRequiredPcr k64 && alwaysReq)) then
          pcrMap := pcrMap.set! ki (some pval)
      else if isRequiredPcr k64 then
        pcrMap := pcrMap.set! ki (some pval)

  let mut cabArr : Array CborVal := #[]
  match lookupTextMap ks vs "cabundle".toUTF8 with
  | some (.array a0) => cabArr := a0
  | _ => return none
  if cabArr.size == 0 || cabArr.size > 10 then return none
  let mut cabundle : Array ByteArray := Array.emptyWithCapacity cabArr.size
  for i in [0:cabArr.size] do
    match cabArr[i]! with
    | .bytes b =>
      if b.size == 0 || b.size > 1024 then return none
      cabundle := cabundle.push b
    | _ => return none

  return some ⟨moduleId, timestamp, digest, pcrVec, pcrMap, cert, cabundle, pk, ud, nonce⟩

private def coseSignedMessage (c : CoseSign1) : ByteArray :=
  let o0 := (ByteArray.emptyWithCapacity (c.protectedBytes.size + c.payload.size + 32)).push 0x84
  let o1 := (o0.push 0x6a) ++ "Signature1".toUTF8
  let o2 := (cborWriteHead o1 2 c.protectedBytes.size.toUInt64) ++ c.protectedBytes
  let o3 := o2.push 0x40
  (cborWriteHead o3 2 c.payload.size.toUInt64) ++ c.payload

private def verifyNitroChain (sig msg : ByteArray) (doc : ParsedDoc) (nowMs : UInt64) : Bool := Id.run do
  let mut leaf : X509Cert := default
  match parseX509Cert doc.certificate with | none => return false | some c => leaf := c
  if !(bytesEq leaf.spkiAlg.oid oidEcPublicKey) then return false
  if !(p384VerifyRaw leaf.spkiKey msg sig true false) then return false
  let mut root : X509Cert := default
  match parseX509Cert nitroRootDer with | none => return false | some c => root := c
  -- now_ms as signed i64 / 1000: if high bit set (negative), before 1970 -> fails validity check
  if nowMs >= 0x8000000000000000 then return false
  let nowSecShifted := (nowMs / 1000) + EPOCH_SHIFT_SECS
  let n := 1 + doc.cabundle.size
  let mut chain : Array ByteArray := Array.emptyWithCapacity n
  chain := chain.push doc.certificate
  for i in [0:doc.cabundle.size] do
    chain := chain.push doc.cabundle[doc.cabundle.size - 1 - i]!
  let mut cert := leaf
  for i in [0:n] do
    if i > 0 then
      match parseX509Cert chain[i]! with
      | none => return false
      | some c => cert := c
    let mut ku : UInt64 := 0
    match cert.keyUsage with | none => return false | some v => ku := v
    if i == 0 then
      if (ku &&& 1) == 0 then return false
    else
      if ((ku >>> 5) &&& 1) == 0 then return false
    if i != 0 then
      if cert.basicDup then return false
      let mut bc : X509Basic := default
      match cert.basic with | none => return false | some v => bc := v
      if !bc.critical || !bc.ca then return false
      match bc.pathLen with
      | some pl => if (i - 1).toUInt64 > pl then return false
      | none => ()
    else if !cert.basicDup then
      match cert.basic with
      | some bc => if bc.pathLen.isSome || bc.ca then return false
      | none => ()
    if !(nowSecShifted >= cert.notBefore && nowSecShifted <= cert.notAfter) then return false
    let mut issuer := root
    if i + 1 < n then
      match parseX509Cert chain[i + 1]! with
      | some c => issuer := c
      | none => return false
    if !(bytesEq cert.issuer issuer.subject) then return false
    if !(verifyCertSignedBy cert issuer) then return false
  return true

structure NitroParseRes where
  ok : Bool
  cabundleLen : UInt64
  cose : CoseSign1
  doc : ParsedDoc
  deriving Inhabited

def nitroParse (bytes : ByteArray) (upgraded allNonzero alwaysReq : Bool) : NitroParseRes :=
  let emptyCose : CoseSign1 := ⟨ByteArray.empty, ByteArray.empty, ByteArray.empty⟩
  let emptyDoc : ParsedDoc := ⟨ByteArray.empty, 0, ByteArray.empty, #[], #[], ByteArray.empty, #[], none, none, none⟩
  match parseCoseSign1 bytes with
  | none => ⟨false, 0, emptyCose, emptyDoc⟩
  | some cose =>
    match parseNitroDocWith cose.payload upgraded allNonzero alwaysReq false with
    | none => ⟨false, 0, emptyCose, emptyDoc⟩
    | some doc => ⟨true, doc.cabundle.size.toUInt64, cose, doc⟩

def nitroParseWith (bytes : ByteArray) (upgraded allNonzero alwaysReq simplify : Bool) : NitroParseRes :=
  if !simplify then nitroParse bytes upgraded allNonzero alwaysReq
  else
    let emptyCose : CoseSign1 := ⟨ByteArray.empty, ByteArray.empty, ByteArray.empty⟩
    let emptyDoc : ParsedDoc := ⟨ByteArray.empty, 0, ByteArray.empty, #[], #[], ByteArray.empty, #[], none, none, none⟩
    match parseCoseSign1With bytes true with
    | none => ⟨false, 0, emptyCose, emptyDoc⟩
    | some cose =>
      match parseNitroDocWith cose.payload upgraded allNonzero alwaysReq true with
      | none => ⟨false, 0, emptyCose, emptyDoc⟩
      | some doc => ⟨true, doc.cabundle.size.toUInt64, cose, doc⟩

/-- Returns `(status, doc)`: `status = 0` ok, `2` VERIFY_ERROR, `3` INVALID_PCRS. -/
def nitroVerifyAndBuild (pr : NitroParseRes) (nowMs : UInt64) (upgraded : Bool) : Nat × NitroDoc := Id.run do
  let emptyOut : NitroDoc := ⟨ByteArray.empty, 0, ByteArray.empty, #[], none, none, none⟩
  let msg := coseSignedMessage pr.cose
  if !(verifyNitroChain pr.cose.sig msg pr.doc nowMs) then
    return (2, emptyOut)
  let mut pcrs : Array NitroPcr := #[]
  if upgraded then
    for i in [0:256] do
      match pr.doc.pcrMap[i]! with
      | some v => pcrs := pcrs.push ⟨i.toUInt8, v⟩
      | none => ()
  else
    if pr.doc.pcrVec.size != 6 then return (3, emptyOut)
    let idxs : Array UInt8 := #[0, 1, 2, 3, 4, 8]
    for i in [0:6] do
      pcrs := pcrs.push ⟨idxs[i]!, pr.doc.pcrVec[i]!⟩
  return (0, ⟨pr.doc.moduleId, pr.doc.timestamp, pr.doc.digest, pcrs,
              pr.doc.publicKey, pr.doc.userData, pr.doc.nonce⟩)

end NativeNitro
end Move
