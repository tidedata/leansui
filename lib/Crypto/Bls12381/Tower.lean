import Crypto.Bls12381.Consts

/-!
# The extension fields of BLS12-381

Laid out as blst (and zui) lay them out, so that intermediate values of the pairing are the same
field elements those libraries compute:

* `Fp2  = Fp[u]  / (u² + 1)`
* `Fp6  = Fp2[v] / (v³ − ξ)`, `ξ = u + 1`
* `Fp12 = Fp6[w] / (w² − v)`

The formulas are blst's `fp12_tower.c` (the plain, not the lazily reduced, variants: the values
are the same). Variable time: only public values (signatures, keys, messages) ever pass through.
-/

namespace Bls

/-- `c0 + c1·u`. -/
structure Fp2 where
  c0 : Fp
  c1 : Fp
  deriving Inhabited

namespace Fp2

def zero : Fp2 := ⟨Fp.zero, Fp.zero⟩
def one : Fp2 := ⟨Fp.one, Fp.zero⟩

def isZero (a : Fp2) : Bool := Fp.isZero a.c0 && Fp.isZero a.c1
def eq (a b : Fp2) : Bool := Fp.eq a.c0 b.c0 && Fp.eq a.c1 b.c1

def add (a b : Fp2) : Fp2 := ⟨Fp.add a.c0 b.c0, Fp.add a.c1 b.c1⟩
def sub (a b : Fp2) : Fp2 := ⟨Fp.subMod a.c0 b.c0, Fp.subMod a.c1 b.c1⟩
def dbl (a : Fp2) : Fp2 := ⟨Fp.dbl a.c0, Fp.dbl a.c1⟩
def neg (a : Fp2) : Fp2 := ⟨Fp.neg a.c0, Fp.neg a.c1⟩
def conj (a : Fp2) : Fp2 := ⟨a.c0, Fp.neg a.c1⟩
def mul3 (a : Fp2) : Fp2 := add (dbl a) a

/-- Karatsuba: three products of the base field. -/
def mul (a b : Fp2) : Fp2 :=
  let t0 := Fp.mul a.c0 b.c0
  let t1 := Fp.mul a.c1 b.c1
  let t2 := Fp.mul (Fp.add a.c0 a.c1) (Fp.add b.c0 b.c1)
  ⟨Fp.subMod t0 t1, Fp.subMod (Fp.subMod t2 t0) t1⟩

/-- `(c0 + c1)(c0 − c1) + 2·c0·c1·u`: two products. -/
def sqr (a : Fp2) : Fp2 :=
  let t0 := Fp.mul (Fp.add a.c0 a.c1) (Fp.subMod a.c0 a.c1)
  let t1 := Fp.mul a.c0 a.c1
  ⟨t0, Fp.dbl t1⟩

def mulFp (a : Fp2) (b : Fp) : Fp2 := ⟨Fp.mul a.c0 b, Fp.mul a.c1 b⟩

/-- `a·ξ = a·(1 + u)`. -/
def mulByXi (a : Fp2) : Fp2 := ⟨Fp.subMod a.c0 a.c1, Fp.add a.c0 a.c1⟩

/-- The inverse (zero for zero): the conjugate over the norm. -/
def invert (a : Fp2) : Fp2 :=
  let t := Fp.invert (Fp.add (Fp.sqr a.c0) (Fp.sqr a.c1))
  ⟨Fp.mul a.c0 t, Fp.neg (Fp.mul a.c1 t)⟩

/-- `a` to a public power given as 64-bit words, least significant first. -/
def pow (a : Fp2) (e : Array UInt64) : Fp2 := Id.run do
  let mut acc := one
  let mut started := false
  let mut i := 64 * e.size
  while i > 0 do
    i := i - 1
    if started then
      acc := sqr acc
    if (e[i / 64]! >>> (i % 64).toUInt64) &&& 1 == 1 then
      acc := if started then mul acc a else a
      started := true
  return acc

/-- `1/2 = (p + 1)/2`. -/
def halfFp : Fp := C.halfFp

/-- A square root by the generic algorithm (Adj and Rodríguez-Henríquez, algorithm 9, `p ≡ 3 mod 4`). -/
def sqrtGeneric (a : Fp2) : Option Fp2 :=
  let a1 := pow a Fp.pMinus3Div4
  let alpha := mul (sqr a1) a
  let x0 := mul a1 a
  let minusOne : Fp2 := ⟨Fp.neg Fp.one, Fp.zero⟩
  let x := if eq alpha minusOne then mul ⟨Fp.zero, Fp.one⟩ x0
    else mul (pow (add alpha one) Fp.pMinus1Div2) x0
  if eq (sqr x) a then some x else none

/-- A square root, if there is one (which root: whatever this returns; callers fix the sign).
zui's method: `a` is a square iff its norm `a0² + a1²` is a square `α²` in Fp; then with
`δ = (a0 ± α)/2` a square, `√a = √δ + a1/(2√δ)·u`, and `r = δ^((p−3)/4)` gives both
`√δ = δ·r` and `1/√δ = r`. -/
def sqrt (a : Fp2) : Option Fp2 :=
  if Fp.isZero a.c1 then
    match Fp.sqrt a.c0 with
    | some s => some ⟨s, Fp.zero⟩
    | none =>
      -- −1 is not a square modulo p, so −a0 is: √a0 = √(−a0)·u
      match Fp.sqrt (Fp.neg a.c0) with
      | some s => some ⟨Fp.zero, s⟩
      | none => none
  else
    match Fp.sqrt (Fp.add (Fp.sqr a.c0) (Fp.sqr a.c1)) with
    | none => none
    | some alpha =>
      let delta0 := Fp.mul (Fp.add a.c0 alpha) halfFp
      let r0 := Fp.pow delta0 Fp.pMinus3Div4
      let ok := Fp.eq (Fp.mul delta0 (Fp.sqr r0)) Fp.one
      let delta := if ok then delta0 else Fp.mul (Fp.subMod a.c0 alpha) halfFp
      let r := if ok then r0 else Fp.pow delta Fp.pMinus3Div4
      let x : Fp2 := ⟨Fp.mul delta r, Fp.mul (Fp.mul a.c1 halfFp) r⟩
      if eq (sqr x) a then some x else sqrtGeneric a

/-- RFC 9380 `sgn0` for `m = 2`. -/
def sgn0 (a : Fp2) : Bool := Fp.sgn0 a.c0 || (Fp.isZero a.c0 && Fp.sgn0 a.c1)

/-- The compressed-point sign of ZCash and blst: decided by `c1` unless it is zero. -/
def isLexLargest (a : Fp2) : Bool := if Fp.isZero a.c1 then Fp.isLexLargest a.c0 else Fp.isLexLargest a.c1

end Fp2

/-- `c0 + c1·v + c2·v²`. -/
structure Fp6 where
  c0 : Fp2
  c1 : Fp2
  c2 : Fp2
  deriving Inhabited

namespace Fp6

def zero : Fp6 := ⟨Fp2.zero, Fp2.zero, Fp2.zero⟩
def one : Fp6 := ⟨Fp2.one, Fp2.zero, Fp2.zero⟩

def isZero (a : Fp6) : Bool := Fp2.isZero a.c0 && Fp2.isZero a.c1 && Fp2.isZero a.c2
def eq (a b : Fp6) : Bool := Fp2.eq a.c0 b.c0 && Fp2.eq a.c1 b.c1 && Fp2.eq a.c2 b.c2

def add (a b : Fp6) : Fp6 := ⟨Fp2.add a.c0 b.c0, Fp2.add a.c1 b.c1, Fp2.add a.c2 b.c2⟩
def sub (a b : Fp6) : Fp6 := ⟨Fp2.sub a.c0 b.c0, Fp2.sub a.c1 b.c1, Fp2.sub a.c2 b.c2⟩
def neg (a : Fp6) : Fp6 := ⟨Fp2.neg a.c0, Fp2.neg a.c1, Fp2.neg a.c2⟩

/-- `a·v`. -/
def mulByV (a : Fp6) : Fp6 := ⟨Fp2.mulByXi a.c2, a.c0, a.c1⟩

def mul (a b : Fp6) : Fp6 :=
  let t0 := Fp2.mul a.c0 b.c0
  let t1 := Fp2.mul a.c1 b.c1
  let t2 := Fp2.mul a.c2 b.c2
  let t3 := Fp2.mulByXi (Fp2.sub (Fp2.sub (Fp2.mul (Fp2.add a.c1 a.c2) (Fp2.add b.c1 b.c2)) t1) t2)
  let r1 := Fp2.add (Fp2.sub (Fp2.sub (Fp2.mul (Fp2.add a.c0 a.c1) (Fp2.add b.c0 b.c1)) t0) t1) (Fp2.mulByXi t2)
  let r2 := Fp2.add (Fp2.sub (Fp2.sub (Fp2.mul (Fp2.add a.c0 a.c2) (Fp2.add b.c0 b.c2)) t0) t2) t1
  ⟨Fp2.add t3 t0, r1, r2⟩

def sqr (a : Fp6) : Fp6 :=
  let s0 := Fp2.sqr a.c0
  let m01 := Fp2.dbl (Fp2.mul a.c0 a.c1)
  let m12 := Fp2.dbl (Fp2.mul a.c1 a.c2)
  let s2 := Fp2.sqr a.c2
  let r2 := Fp2.sub (Fp2.sub (Fp2.sub (Fp2.sub (Fp2.sqr (Fp2.add (Fp2.add a.c2 a.c1) a.c0)) s0) s2) m01) m12
  ⟨Fp2.add (Fp2.mulByXi m12) s0, Fp2.add (Fp2.mulByXi s2) m01, r2⟩

/-- `a·(b0 + b1·v)`. -/
def mulBy01 (a : Fp6) (b0 b1 : Fp2) : Fp6 :=
  let t0 := Fp2.mul a.c0 b0
  let t1 := Fp2.mul a.c1 b1
  let t3 := Fp2.mulByXi (Fp2.mul a.c2 b1)
  let r1 := Fp2.sub (Fp2.sub (Fp2.mul (Fp2.add a.c0 a.c1) (Fp2.add b0 b1)) t0) t1
  let r2 := Fp2.add (Fp2.mul a.c2 b0) t1
  ⟨Fp2.add t3 t0, r1, r2⟩

/-- `a·(b·v)`. -/
def mulBy1 (a : Fp6) (b : Fp2) : Fp6 :=
  ⟨Fp2.mulByXi (Fp2.mul a.c2 b), Fp2.mul a.c0 b, Fp2.mul a.c1 b⟩

def invert (a : Fp6) : Fp6 :=
  let c0 := Fp2.sub (Fp2.sqr a.c0) (Fp2.mulByXi (Fp2.mul a.c1 a.c2))
  let c1 := Fp2.sub (Fp2.mulByXi (Fp2.sqr a.c2)) (Fp2.mul a.c0 a.c1)
  let c2 := Fp2.sub (Fp2.sqr a.c1) (Fp2.mul a.c0 a.c2)
  let n := Fp2.add (Fp2.mulByXi (Fp2.add (Fp2.mul c1 a.c2) (Fp2.mul c2 a.c1))) (Fp2.mul c0 a.c0)
  let t := Fp2.invert n
  ⟨Fp2.mul c0 t, Fp2.mul c1 t, Fp2.mul c2 t⟩

def frobC1 (n : Nat) : Fp2 :=
  if n == 1 then ⟨C.frob6c1_1_0, C.frob6c1_1_1⟩
  else if n == 2 then ⟨C.frob6c1_2_0, C.frob6c1_2_1⟩
  else ⟨C.frob6c1_3_0, C.frob6c1_3_1⟩

def frobC2 (n : Nat) : Fp :=
  if n == 1 then C.frob6c2_1 else if n == 2 then C.frob6c2_2 else C.frob6c2_3

/-- `a^(pⁿ)`, `n` from 1 to 3. -/
def frobenius (a : Fp6) (n : Nat) : Fp6 :=
  let odd := n % 2 == 1
  let f0 := if odd then Fp2.conj a.c0 else a.c0
  let f1 := if odd then Fp2.conj a.c1 else a.c1
  let f2 := if odd then Fp2.conj a.c2 else a.c2
  ⟨f0, Fp2.mul f1 (frobC1 n), Fp2.mulFp f2 (frobC2 n)⟩

end Fp6

/-- `c0 + c1·w`. -/
structure Fp12 where
  c0 : Fp6
  c1 : Fp6
  deriving Inhabited

namespace Fp12

def one : Fp12 := ⟨Fp6.one, Fp6.zero⟩

def eq (a b : Fp12) : Bool := Fp6.eq a.c0 b.c0 && Fp6.eq a.c1 b.c1
def isOne (a : Fp12) : Bool := eq a one

/-- `a^(p⁶)`: the conjugate over Fp6. In the cyclotomic subgroup, the inverse. -/
def conj (a : Fp12) : Fp12 := ⟨a.c0, Fp6.neg a.c1⟩

def mul (a b : Fp12) : Fp12 :=
  let t0 := Fp6.mul a.c0 b.c0
  let t1 := Fp6.mul a.c1 b.c1
  let r1 := Fp6.sub (Fp6.sub (Fp6.mul (Fp6.add a.c0 a.c1) (Fp6.add b.c0 b.c1)) t0) t1
  ⟨Fp6.add t0 (Fp6.mulByV t1), r1⟩

def sqr (a : Fp12) : Fp12 :=
  let t0 := Fp6.mul (Fp6.add a.c0 a.c1) (Fp6.add a.c0 (Fp6.mulByV a.c1))
  let t1 := Fp6.mul a.c0 a.c1
  ⟨Fp6.sub (Fp6.sub t0 t1) (Fp6.mulByV t1), Fp6.add t1 t1⟩

/-- `a` times a line of the Miller loop, `(l0 + l1·v) + (l2·v)·w` (blst's "xy00z0" shape). -/
def mulByLine (a : Fp12) (l0 l1 l2 : Fp2) : Fp12 :=
  let t0 := Fp6.mulBy01 a.c0 l0 l1
  let t1 := Fp6.mulBy1 a.c1 l2
  let r1 := Fp6.sub (Fp6.sub (Fp6.mulBy01 (Fp6.add a.c0 a.c1) l0 (Fp2.add l1 l2)) t0) t1
  ⟨Fp6.add t0 (Fp6.mulByV t1), r1⟩

def invert (a : Fp12) : Fp12 :=
  let t := Fp6.invert (Fp6.sub (Fp6.sqr a.c0) (Fp6.mulByV (Fp6.sqr a.c1)))
  ⟨Fp6.mul a.c0 t, Fp6.neg (Fp6.mul a.c1 t)⟩

def frobW (n : Nat) : Fp2 :=
  if n == 1 then ⟨C.frob12_1_0, C.frob12_1_1⟩
  else if n == 2 then ⟨C.frob12_2_0, C.frob12_2_1⟩
  else ⟨C.frob12_3_0, C.frob12_3_1⟩

/-- `a^(pⁿ)`, `n` from 1 to 3. -/
def frobenius (a : Fp12) (n : Nat) : Fp12 :=
  let c1 := Fp6.frobenius a.c1 n
  let w := frobW n
  ⟨Fp6.frobenius a.c0 n, ⟨Fp2.mul c1.c0 w, Fp2.mul c1.c1 w, Fp2.mul c1.c2 w⟩⟩

/-- The square of `a0 + a1·t` in `Fp4 = Fp2[t]/(t² − ξ)`. -/
def sqrFp4 (a0 a1 : Fp2) : Fp2 × Fp2 :=
  let t0 := Fp2.sqr a0
  let t1 := Fp2.sqr a1
  (Fp2.add (Fp2.mulByXi t1) t0, Fp2.sub (Fp2.sub (Fp2.sqr (Fp2.add a0 a1)) t0) t1)

/-- Granger and Scott's squaring, right only in the cyclotomic subgroup (after the easy part of
the final exponentiation): nine squarings of Fp2 where a general square takes eighteen products. -/
def cyclotomicSqr (a : Fp12) : Fp12 :=
  let (t00, t01) := sqrFp4 a.c0.c0 a.c1.c1
  let (t10, t11) := sqrFp4 a.c1.c0 a.c0.c2
  let (t20, t21) := sqrFp4 a.c0.c1 a.c1.c2
  let r00 := Fp2.add (Fp2.dbl (Fp2.sub t00 a.c0.c0)) t00
  let r01 := Fp2.add (Fp2.dbl (Fp2.sub t10 a.c0.c1)) t10
  let r02 := Fp2.add (Fp2.dbl (Fp2.sub t20 a.c0.c2)) t20
  let x21 := Fp2.mulByXi t21
  let r10 := Fp2.add (Fp2.dbl (Fp2.add x21 a.c1.c0)) x21
  let r11 := Fp2.add (Fp2.dbl (Fp2.add t01 a.c1.c1)) t01
  let r12 := Fp2.add (Fp2.dbl (Fp2.add t11 a.c1.c2)) t11
  ⟨⟨r00, r01, r02⟩, ⟨r10, r11, r12⟩⟩

/-- 576 bytes in fastcrypto's `GTElement` order: for each Fp2 index of Fp6, each Fp6 index, each
Fp index, the plain value big-endian. -/
def toBytes (a : Fp12) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 576
  let cs : Array Fp2 := #[a.c0.c0, a.c1.c0, a.c0.c1, a.c1.c1, a.c0.c2, a.c1.c2]
  for c in cs do
    out := out ++ Fp.toBytes c.c0
    out := out ++ Fp.toBytes c.c1
  return out

end Fp12

end Bls
