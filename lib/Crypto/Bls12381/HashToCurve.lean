import Crypto.Bls12381.Curve
import Crypto.Sha256

/-!
# Hashing to G1 (RFC 9380)

The suite `BLS12381G1_XMD:SHA-256_SSWU_RO_` (and its `NU_` sibling), which is what blst's
`hash_to_g1` computes and what Sui's min-sig signatures sign: the message is expanded with
`expand_message_xmd` over SHA-256 into two field elements, each is mapped by the simplified SWU
map onto a curve 11-isogenous to G1's, the isogeny takes both to G1, they are added, and the
cofactor is cleared by multiplying with `1 − z`.

As in zui, the map works without divisions: SWU in RFC 9380's straight-line form (appendix F.2,
`sqrt_ratio` for `p ≡ 3 mod 4`) returns a Jacobian point and the isogeny is evaluated on Jacobian
coordinates (blst's `isogeny_map_to_E1` layout). The only exponentiation is the one inside
`sqrt_ratio`.
-/

namespace Bls

/-- `expand_message_xmd` with SHA-256 (RFC 9380 §5.3.1), with a DST longer than 255 bytes first
hashed as §5.3.3 says. `n` at most 8160. -/
def expandMessageXmd (msg dst0 : ByteArray) (n : Nat) : ByteArray := Id.run do
  let dst := if dst0.size > 255 then Sha256.hash ("H2C-OVERSIZE-DST-".toUTF8 ++ dst0) else dst0
  let dstPrime := dst.push dst.size.toUInt8
  let ell := (n + 31) / 32
  let mut first := Fast.zeroed 64 (64 + msg.size + 3 + dstPrime.size)
  first := first ++ msg
  first := first.push (n / 256).toUInt8
  first := first.push (n % 256).toUInt8
  first := first.push 0
  let b0 := Sha256.hash (first ++ dstPrime)
  let mut bi := Sha256.hash ((b0.push 1) ++ dstPrime)
  let mut out := bi
  for i in [2:ell + 1] do
    let mut x := ByteArray.emptyWithCapacity (33 + dstPrime.size)
    for k in [0:32] do
      x := x.push (b0[k]! ^^^ bi[k]!)
    x := x.push i.toUInt8
    bi := Sha256.hash (x ++ dstPrime)
    out := out ++ bi
  return out.extract 0 n

/-- Sixty-four big-endian bytes at `o`, reduced modulo `p` (`OS2IP mod p`), in Montgomery form:
the top 32 bytes times 2²⁵⁶ plus the bottom 32. -/
def fpFrom64 (b : ByteArray) (o : Nat) : Fp :=
  let hi : Fp := ⟨Fp.be64 b (o + 24), Fp.be64 b (o + 16), Fp.be64 b (o + 8), Fp.be64 b o, 0, 0⟩
  let lo : Fp := ⟨Fp.be64 b (o + 56), Fp.be64 b (o + 48), Fp.be64 b (o + 40), Fp.be64 b (o + 32), 0, 0⟩
  Fp.add (Fp.mulMont hi C.k2pow256) (Fp.mulMont lo Fp.r2)

/-- `hash_to_field` for `count` elements of Fp. -/
def hashToField (msg dst : ByteArray) (count : Nat) : Array Fp := Id.run do
  let buf := expandMessageXmd msg dst (64 * count)
  let mut out : Array Fp := Array.emptyWithCapacity count
  for i in [0:count] do
    out := out.push (fpFrom64 buf (64 * i))
  return out

/-- The simplified SWU map onto the isogenous curve, as a Jacobian point. -/
def sswu (u : Fp) : G1 :=
  let tv1 := Fp.mul C.sswuZ (Fp.sqr u)
  let tv2 := Fp.add (Fp.sqr tv1) tv1
  let tv3 := Fp.mul C.sswuB (Fp.add tv2 Fp.one)
  let tv4 := Fp.mul C.sswuA (if Fp.isZero tv2 then C.sswuZ else Fp.neg tv2)
  let tv6a := Fp.sqr tv4
  let tv5a := Fp.mul C.sswuA tv6a
  let tv2b := Fp.mul (Fp.add (Fp.sqr tv3) tv5a) tv3
  let tv6 := Fp.mul tv6a tv4
  let tv5 := Fp.mul C.sswuB tv6
  -- g(x) = tv2c / tv6 for x = tv3 / tv4
  let tv2c := Fp.add tv2b tv5
  let x0 := Fp.mul tv1 tv3
  -- sqrt_ratio(tv2c, tv6)
  let stv1 := Fp.sqr tv6
  let stv2 := Fp.mul tv2c tv6
  let y1a := Fp.mul (Fp.pow (Fp.mul stv1 stv2) Fp.pMinus3Div4) stv2
  let y2a := Fp.mul y1a C.sswuC2
  let isQr := Fp.eq (Fp.mul (Fp.sqr y1a) tv6) tv2c
  let y1 := if isQr then y1a else y2a
  let y0 := Fp.mul (Fp.mul tv1 u) y1
  let x := if isQr then tv3 else x0
  let y := if isQr then y1 else y0
  let y := if Fp.sgn0 u != Fp.sgn0 y then Fp.neg y else y
  -- (x / tv4, y) in Jacobian coordinates
  ⟨Fp.mul x tv4, Fp.mul y (Fp.mul (Fp.sqr tv4) tv4), tv4⟩

/-- `Σ kᵢ·Xⁱ·Z²⁽ᵈ⁻ⁱ⁾` for Jacobian `X` with `zz[j] = Z²ʲ`; a monic polynomial's leading 1 is
implicit (degree `k.size`), otherwise the degree is `k.size − 1`. -/
def isoPoly (k : Array Fp) (x : Fp) (zz : Array Fp) (monic : Bool) : Fp := Id.run do
  let n := k.size
  let deg := if monic then n else n - 1
  let mut acc := if monic then Fp.add x (Fp.mul k[n - 1]! zz[1]!)
    else Fp.add (Fp.mul k[n - 1]! x) (Fp.mul k[n - 2]! zz[1]!)
  let mut i := if monic then n - 1 else n - 2
  while i > 0 do
    i := i - 1
    acc := Fp.add (Fp.mul acc x) (Fp.mul k[i]! zz[deg - i]!)
  return acc

/-- The 11-isogeny onto G1's curve, on Jacobian coordinates. -/
def isoMap (p : G1) : G1 := Id.run do
  let z2 := Fp.sqr p.z
  let mut zz : Array Fp := Array.emptyWithCapacity 16
  zz := zz.push Fp.one
  zz := zz.push z2
  for j in [2:16] do
    zz := zz.push (Fp.mul zz[j - 1]! z2)
  let xn := isoPoly C.isoXNum p.x zz false
  let xd := Fp.mul (isoPoly C.isoXDen p.x zz true) z2
  let yn := Fp.mul (isoPoly C.isoYNum p.x zz false) p.y
  let yd := Fp.mul (isoPoly C.isoYDen p.x zz true) (Fp.mul z2 p.z)
  let z := Fp.mul xd yd
  return ⟨Fp.mul (Fp.mul xn yd) z, Fp.mul (Fp.mul (Fp.sqr z) xd) yn, z⟩

/-- Clears the cofactor: `[1 − z]P = [|z|]P + P`. -/
def clearCofactor (p : G1) : G1 := G1.add (G1.timesMinusZ p) p

/-- `hash_to_curve` (the `RO` suite): two field elements, both mapped, added. -/
def hashToG1 (msg dst : ByteArray) : G1 :=
  let u := hashToField msg dst 2
  clearCofactor (G1.add (isoMap (sswu u[0]!)) (isoMap (sswu u[1]!)))

/-- `encode_to_curve` (the `NU` suite): one field element. -/
def encodeToG1 (msg dst : ByteArray) : G1 :=
  let u := hashToField msg dst 1
  clearCofactor (isoMap (sswu u[0]!))

end Bls
