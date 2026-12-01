/-!
# Move `u64` arithmetic on 64-bit words

leanc represents `Nat` as one unsigned 64-bit word (a result that does not fit traps), while
DeepBook's fixed-point `math::mul` / `math::div` multiply in `u128` first. The functions here
compute exactly what Move computes using only values that fit 64 bits:

* `mulWide a b` is `a * b` as `(high word, low word)`, from 32-bit limbs;
* `ldiv` is the 128-by-64 division `(hi * 2^64 + lo) / d` for `hi < d`, one bit at a time, with
  every intermediate value below `d`;
* `mulDiv a b d` is `⌊a * b / d⌋` when it fits a `u64` and `none` (Move's abort on the `as u64`
  cast) when it does not.

`Sui/FactsMathProof.lean` proves each one equal to the plain `Nat` formula
(`mulWide_eq`, `ldiv_eq`, `mulDiv_eq`, and the `u64` operations `addE_eq`, `mulE_eq`, `divE_eq`).
-/

namespace Facts.U64

/-- `2^64 − 1`, the largest `u64`. -/
def MAX : Nat := 18446744073709551615
def B32 : Nat := 4294967296
/-- `2^63`: the top bit of a 64-bit word. -/
def TOP : Nat := 9223372036854775808
/-- DeepBook `constants::float_scaling()`. -/
def FLOAT : Nat := 1000000000

/-- `a * b = hi * 2^64 + lo` for `a, b < 2^64`. -/
def mulWide (a b : Nat) : Nat × Nat :=
  let a0 := a % B32
  let a1 := a / B32
  let b0 := b % B32
  let b1 := b / B32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := p00 / B32 + p01 % B32 + p10 % B32
  (p11 + p01 / B32 + p10 / B32 + mid / B32, (mid % B32) * B32 + p00 % B32)

/-- Long division, bits `k − 1 .. 0` of `lo` (`p = 2^(k−1)`) brought down into the remainder
`r < d`; `q` collects the quotient bits. Returns `(quotient, remainder)`. -/
def ldiv (d r q lo p k : Nat) : Nat × Nat :=
  if k = 0 then (q, r)
  else
    let b := lo / p % 2
    let t := d - r
    if r + b ≥ t then ldiv d (r + b - t) (2 * q + 1) lo (p / 2) (k - 1)
    else ldiv d (r + r + b) (2 * q) lo (p / 2) (k - 1)

/-- `⌊a * b / d⌋` if it is a `u64`, else `none` (`a, b < 2^64`, `0 < d < 2^64`). -/
def mulDiv (a b d : Nat) : Option Nat :=
  let w := mulWide a b
  if w.1 < d then some (ldiv d w.1 0 w.2 TOP 64).1 else none

/-- Move `a + b` on `u64` (abort on overflow). -/
def addE (a b : Nat) : Option Nat := if a ≤ MAX - b then some (a + b) else none

/-- Move `a - b` on `u64` (abort on underflow). -/
def subE (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none

/-- Move `a % m` (abort on `m = 0`). -/
def modE (a m : Nat) : Option Nat := if m = 0 then none else some (a % m)

/-- DeepBook `math::mul(x, y)`: `((x as u128) * (y as u128) / FLOAT) as u64`. -/
def mulE (x y : Nat) : Option Nat := mulDiv x y FLOAT

/-- DeepBook `math::div(x, y)`: `((x as u128) * FLOAT / (y as u128)) as u64` (abort on `y = 0`). -/
def divE (x y : Nat) : Option Nat := if y = 0 then none else mulDiv x FLOAT y

end Facts.U64
