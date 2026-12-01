import Crypto.Bls12381.Curve

/-!
# The optimal ate pairing on BLS12-381

The same Miller loop and final exponentiation as blst 0.3.16 (`pairing.c`) and zui: a Jacobian
accumulator on the twist, the line functions of eprint 2010/354 with the common factors moved
into the G1 point (which enters as `(−2x, 2y)`), the loop over `|z| = 0xd201000000010000`, a
conjugation at the end because `z` is negative, and blst's (zkcrypto-derived) hard part of the
final exponentiation. Every step being the same, the values are the Fp12 elements blst computes.

A product of pairings shares one loop: one squaring of the accumulator per bit for all pairs,
and pairs whose G2 point is the generator (the other side of every signature check) use lines
computed once (`genLines`). Verifying a signature is then one two-pair Miller loop and one final
exponentiation.
-/

namespace Bls

/-- A line of the Miller loop, before it is evaluated at the G1 point. -/
structure Line where
  l0 : Fp2
  l1 : Fp2
  l2 : Fp2
  deriving Inhabited

/-- blst `line_dbl`: doubles `t` and returns the tangent there. -/
def lineDbl (t : G2) : G2 × Line :=
  let a := Fp2.sqr t.x
  let b := Fp2.sqr t.y
  let zz := Fp2.sqr t.z
  let c := Fp2.sqr b
  let d := Fp2.dbl (Fp2.sub (Fp2.sub (Fp2.sqr (Fp2.add t.x b)) a) c)
  let e := Fp2.mul3 a
  let f := Fp2.sqr e
  let x3 := Fp2.sub (Fp2.sub f d) d
  let z3 := Fp2.sub (Fp2.sub (Fp2.sqr (Fp2.add t.y t.z)) b) zz
  let y3 := Fp2.sub (Fp2.mul e (Fp2.sub d x3)) (Fp2.dbl (Fp2.dbl (Fp2.dbl c)))
  let l0 := Fp2.sub (Fp2.sub (Fp2.sub (Fp2.sqr (Fp2.add e t.x)) a) f) (Fp2.dbl (Fp2.dbl b))
  (⟨x3, y3, z3⟩, ⟨l0, Fp2.mul e zz, Fp2.mul z3 zz⟩)

/-- blst `line_add`: `t + q` (`q` affine) and the chord through them. -/
def lineAdd (t : G2) (q : G2A) : G2 × Line :=
  let z1z1 := Fp2.sqr t.z
  let u2 := Fp2.mul q.x z1z1
  let s2 := Fp2.mul (Fp2.mul q.y t.z) z1z1
  let h := Fp2.sub u2 t.x
  let hh := Fp2.sqr h
  let i := Fp2.dbl (Fp2.dbl hh)
  let j := Fp2.mul h i
  let r := Fp2.dbl (Fp2.sub s2 t.y)
  let v := Fp2.mul t.x i
  let x3 := Fp2.sub (Fp2.sub (Fp2.sub (Fp2.sqr r) j) v) v
  let jy := Fp2.mul j t.y
  let y3 := Fp2.sub (Fp2.sub (Fp2.mul (Fp2.sub v x3) r) jy) jy
  let z3 := Fp2.sub (Fp2.sub (Fp2.sqr (Fp2.add t.z h)) z1z1) hh
  let l0 := Fp2.dbl (Fp2.sub (Fp2.mul r q.x) (Fp2.mul q.y z3))
  (⟨x3, y3, z3⟩, ⟨l0, r, z3⟩)

/-- After the first doubling, the loop over `|z|` is: add, then this many doublings, five times. -/
def schedule : Array Nat := #[2, 3, 9, 32, 16]

/-- `f` times the line evaluated at the G1 point `(px, py) = (−2x, 2y)`. -/
def mulLine (f : Fp12) (l : Line) (px py : Fp) : Fp12 :=
  Fp12.mulByLine f l.l0 (Fp2.mulFp l.l1 px) (Fp2.mulFp l.l2 py)

def lineToFp12 (l : Line) (px py : Fp) : Fp12 :=
  ⟨⟨l.l0, Fp2.mulFp l.l1 px, Fp2.zero⟩, ⟨Fp2.zero, Fp2.mulFp l.l2 py, Fp2.zero⟩⟩

/-- The 68 lines of the loop for a fixed point of G2 (blst `precompute_lines`). -/
def precomputeLines (q : G2A) : Array Line := Id.run do
  let mut out : Array Line := Array.emptyWithCapacity 68
  let mut t : G2 := ⟨q.x, q.y, Fp2.one⟩
  let (t1, l1) := lineDbl t
  t := t1
  out := out.push l1
  for n in schedule do
    let (ta, la) := lineAdd t q
    t := ta
    out := out.push la
    for _ in [0:n] do
      let (td, ld) := lineDbl t
      t := td
      out := out.push ld
  return out

/-- The G2 generator's lines, computed once. -/
def genLines : Array Line := precomputeLines G2A.generator

/-- `∏ f_{|z|,Qᵢ}(Pᵢ)`, conjugated, over the pairs `(ps[i], qs[i])` and over the pairs
`(gs[j], generator of G2)`. A pair with a point at infinity contributes 1 (as blst's and
fastcrypto's multi-pairings skip it); with nothing left the result is 1. -/
def millerLoop (ps : Array G1A) (qs : Array G2A) (gs : Array G1A) : Fp12 := Id.run do
  let mut ts : Array G2 := Array.emptyWithCapacity ps.size
  let mut qa : Array G2A := Array.emptyWithCapacity ps.size
  let mut px : Array Fp := Array.emptyWithCapacity ps.size
  let mut py : Array Fp := Array.emptyWithCapacity ps.size
  for i in [0:ps.size] do
    let p := ps[i]!
    let q := qs[i]!
    if !(G1A.isInf p) && !(G2A.isInf q) then
      ts := ts.push ⟨q.x, q.y, Fp2.one⟩
      qa := qa.push q
      px := px.push (Fp.neg (Fp.dbl p.x))
      py := py.push (Fp.dbl p.y)
  let mut gx : Array Fp := Array.emptyWithCapacity gs.size
  let mut gy : Array Fp := Array.emptyWithCapacity gs.size
  for p in gs do
    if !(G1A.isInf p) then
      gx := gx.push (Fp.neg (Fp.dbl p.x))
      gy := gy.push (Fp.dbl p.y)
  let n := ts.size
  let m := gx.size
  if n + m == 0 then
    return Fp12.one
  let lines := if m == 0 then #[] else genLines
  -- the first doubling: the accumulator starts as the first line itself
  let mut f := Fp12.one
  let mut first := true
  for i in [0:n] do
    let (t, l) := lineDbl ts[i]!
    ts := ts.set! i t
    f := if first then lineToFp12 l px[i]! py[i]! else mulLine f l px[i]! py[i]!
    first := false
  for i in [0:m] do
    f := if first then lineToFp12 lines[0]! gx[i]! gy[i]! else mulLine f lines[0]! gx[i]! gy[i]!
    first := false
  let mut li := 1
  for k in schedule do
    for i in [0:n] do
      let (t, l) := lineAdd ts[i]! qa[i]!
      ts := ts.set! i t
      f := mulLine f l px[i]! py[i]!
    for i in [0:m] do
      f := mulLine f lines[li]! gx[i]! gy[i]!
    li := li + 1
    for _ in [0:k] do
      f := Fp12.sqr f
      for i in [0:n] do
        let (t, l) := lineDbl ts[i]!
        ts := ts.set! i t
        f := mulLine f l px[i]! py[i]!
      for i in [0:m] do
        f := mulLine f lines[li]! gx[i]! gy[i]!
      li := li + 1
  return Fp12.conj f

def mulThenSquare (acc a : Fp12) (n : Nat) : Fp12 := Id.run do
  let mut r := Fp12.mul acc a
  for _ in [0:n] do
    r := Fp12.cyclotomicSqr r
  return r

/-- `a^(z/2)` (in the cyclotomic subgroup), by blst's chain for `0xd201000000010000 / 2`. -/
def raiseToZDiv2 (a : Fp12) : Fp12 :=
  let r := Fp12.cyclotomicSqr a
  let r := mulThenSquare r a 2
  let r := mulThenSquare r a 3
  let r := mulThenSquare r a 9
  let r := mulThenSquare r a 32
  let r := mulThenSquare r a 15
  Fp12.conj r

def raiseToZ (a : Fp12) : Fp12 := Fp12.cyclotomicSqr (raiseToZDiv2 a)

/-- blst `final_exp`: the easy part `(p⁶ − 1)(p² + 1)` by a conjugation, one inversion and a
Frobenius, then the hard part as a chain of powers by `z` and Frobenius maps. -/
def finalExp (f : Fp12) : Fp12 :=
  let ret0 := Fp12.mul (Fp12.conj f) (Fp12.invert f)
  let ret := Fp12.mul ret0 (Fp12.frobenius ret0 2)
  let y0 := Fp12.cyclotomicSqr ret
  let y1 := raiseToZ y0
  let y2 := raiseToZDiv2 y1
  let y3 := Fp12.conj ret
  let y1 := Fp12.mul (Fp12.conj (Fp12.mul y1 y3)) y2
  let y2 := raiseToZ y1
  let y3 := raiseToZ y2
  let y1 := Fp12.conj y1
  let y3 := Fp12.mul y3 y1
  let y1 := Fp12.frobenius (Fp12.conj y1) 3
  let y2 := Fp12.frobenius y2 2
  let y1 := Fp12.mul y1 y2
  let y2 := Fp12.mul (Fp12.mul (raiseToZ y3) y0) ret
  let y1 := Fp12.mul y1 y2
  Fp12.mul y1 (Fp12.frobenius y3 1)

/-- `e(P, Q)`. -/
def pairing (p : G1A) (q : G2A) : Fp12 := finalExp (millerLoop #[p] #[q] #[])

/-- `∏ e(ps[i], qs[i]) = 1`: one shared Miller loop, one final exponentiation. -/
def pairingCheck (ps : Array G1A) (qs : Array G2A) : Bool := Fp12.isOne (finalExp (millerLoop ps qs #[]))

end Bls
