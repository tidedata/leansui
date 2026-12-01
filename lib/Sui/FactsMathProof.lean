import Sui.FactsMath

/-!
# The 64-bit-word arithmetic of `Sui/FactsMath.lean` equals the `Nat` formulas

* `mulWide_eq`: `mulWide a b = (a * b / 2^64, a * b % 2^64)` for `a, b < 2^64`.
* `ldiv_eq`: the bit-serial division gives `(hi * 2^64 + lo) / d` and its remainder.
* `mulDiv_eq`: `mulDiv a b d = some (a * b / d)` exactly when that is below `2^64`, else `none`.
* `addE_eq`, `mulE_eq`, `divE_eq`: Move's `u64` `+`, DeepBook's `math::mul` and `math::div`, with
  the abort of an overflowing `as u64` cast as `none`.
-/

namespace Facts.U64

theorem B32_sq : B32 * B32 = 2 ^ 64 := by decide

theorem mulWide_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    mulWide a b = (a * b / 2 ^ 64, a * b % 2 ^ 64) := by
  unfold mulWide
  simp only
  have hB : (0 : Nat) < B32 := by decide
  have ea := Nat.div_add_mod a B32
  have eb := Nat.div_add_mod b B32
  have e00 := Nat.div_add_mod (a % B32 * (b % B32)) B32
  have e01 := Nat.div_add_mod (a % B32 * (b / B32)) B32
  have e10 := Nat.div_add_mod (a / B32 * (b % B32)) B32
  generalize hmid : a % B32 * (b % B32) / B32 + a % B32 * (b / B32) % B32 + a / B32 * (b % B32) % B32 = mid
  have em := Nat.div_add_mod mid B32
  have r0 := Nat.mod_lt (a % B32 * (b % B32)) hB
  have rm := Nat.mod_lt mid hB
  have hsplit : a * b = (a / B32 * (b / B32) + a % B32 * (b / B32) / B32 + a / B32 * (b % B32) / B32 + mid / B32) * 2 ^ 64
      + (mid % B32 * B32 + a % B32 * (b % B32) % B32) := by
    rw [← B32_sq]
    generalize a / B32 = a1 at *
    generalize a % B32 = a0 at *
    generalize b / B32 = b1 at *
    generalize b % B32 = b0 at *
    generalize a0 * b0 / B32 = q00 at *
    generalize a0 * b0 % B32 = r00 at *
    generalize a0 * b1 / B32 = q01 at *
    generalize a0 * b1 % B32 = r01 at *
    generalize a1 * b0 / B32 = q10 at *
    generalize a1 * b0 % B32 = r10 at *
    generalize mid / B32 = qm at *
    generalize mid % B32 = rm' at *
    subst ea eb
    grind
  have hlo : mid % B32 * B32 + a % B32 * (b % B32) % B32 < 2 ^ 64 := by
    rw [← B32_sq]
    have : mid % B32 * B32 ≤ (B32 - 1) * B32 := Nat.mul_le_mul_right _ (by omega)
    have h2 : (B32 - 1) * B32 + B32 = B32 * B32 := by decide
    omega
  rw [hsplit]
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h64] at hlo ⊢
  generalize mid % B32 * B32 + a % B32 * (b % B32) % B32 = L at *
  generalize a / B32 * (b / B32) + a % B32 * (b / B32) / B32 + a / B32 * (b % B32) / B32 + mid / B32 = H
  simp only [Prod.mk.injEq]
  omega

/-- The invariant of the long division: with `r < d` and `p = 2^(k−1)`, the bits `k − 1 .. 0` of
`lo` brought down into `r` give the quotient `q * 2^k + V / d` and remainder `V % d`, where
`V = r * 2^k + lo % 2^k`. -/
theorem ldiv_spec (d lo : Nat) : ∀ (k r q : Nat), r < d →
    ldiv d r q lo (2 ^ k / 2) k = (q * 2 ^ k + (r * 2 ^ k + lo % 2 ^ k) / d, (r * 2 ^ k + lo % 2 ^ k) % d) := by
  intro k
  induction k with
  | zero =>
    intro r q hr
    rw [ldiv]
    simp [Nat.mod_one, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  | succ k ih =>
    intro r q hr
    rw [ldiv]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hp : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; simp
    have hp2 : 2 ^ (k + 1) / 2 / 2 = 2 ^ k / 2 := by rw [hp]
    rw [hp2, hp]
    have hd : 0 < d := by omega
    -- lo % 2^(k+1) = b * 2^k + lo % 2^k
    have hk : 0 < 2 ^ k := Nat.two_pow_pos k
    have hb : lo / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have hsplit : lo % 2 ^ (k + 1) = lo / 2 ^ k % 2 * 2 ^ k + lo % 2 ^ k := by
      rw [Nat.pow_succ, Nat.mod_mul, Nat.add_comm]
      congr 1
      rw [Nat.mul_comm]
    generalize lo / 2 ^ k % 2 = b at *
    have hlt : lo % 2 ^ k < 2 ^ k := Nat.mod_lt _ hk
    generalize lo % 2 ^ k = l at *
    rw [hsplit]
    by_cases hc : r + b ≥ d - r
    · simp only [hc, ↓reduceIte]
      have hr' : r + b - (d - r) < d := by omega
      rw [ih _ _ hr']
      -- V = d * 2^k + V'
      have hV : r * 2 ^ (k + 1) + (b * 2 ^ k + l) = (r + b - (d - r)) * 2 ^ k + l + d * 2 ^ k := by
        have e : r + b - (d - r) + d = 2 * r + b := by omega
        rw [Nat.pow_succ]
        have : (r + b - (d - r)) * 2 ^ k + d * 2 ^ k = (2 * r + b) * 2 ^ k := by
          rw [← Nat.add_mul, e]
        grind
      rw [hV, Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left]
      simp only [Prod.mk.injEq, and_true]
      rw [Nat.pow_succ]; grind
    · simp only [hc, ↓reduceIte]
      have hr' : r + r + b < d := by omega
      rw [ih _ _ hr']
      have hV : r * 2 ^ (k + 1) + (b * 2 ^ k + l) = (r + r + b) * 2 ^ k + l := by
        rw [Nat.pow_succ]; grind
      rw [hV]
      simp only [Prod.mk.injEq, and_true]
      rw [Nat.pow_succ]; grind

theorem ldiv_eq (d hi lo : Nat) (hhi : hi < d) (hlo : lo < 2 ^ 64) :
    ldiv d hi 0 lo TOP 64 = ((hi * 2 ^ 64 + lo) / d, (hi * 2 ^ 64 + lo) % d) := by
  have : TOP = 2 ^ 64 / 2 := by decide
  rw [this, ldiv_spec d lo 64 hi 0 hhi, Nat.mod_eq_of_lt hlo]
  simp

theorem mulDiv_eq (a b d : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hd : 0 < d) :
    mulDiv a b d = if a * b / d < 2 ^ 64 then some (a * b / d) else none := by
  unfold mulDiv
  rw [mulWide_eq a b ha hb]
  simp only
  have e := Nat.div_add_mod (a * b) (2 ^ 64)
  have hm := Nat.mod_lt (a * b) (show 0 < 2 ^ 64 by decide)
  generalize a * b / 2 ^ 64 = h at *
  generalize a * b % 2 ^ 64 = l at *
  have eab : a * b = h * 2 ^ 64 + l := by rw [← e]; grind
  rw [eab]
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  by_cases hh : h < d
  · rw [ite_eq_left hh, ldiv_eq d h l hh hm]
    have : (h * 2 ^ 64 + l) / d < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul hd, h64]
      rw [h64] at hm
      have : (h + 1) * 18446744073709551616 ≤ d * 18446744073709551616 := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this
      rw [Nat.mul_comm 18446744073709551616 d]
      omega
    rw [ite_eq_left this]
  · rw [ite_eq_right hh]
    have : ¬ (h * 2 ^ 64 + l) / d < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul hd, h64]
      have : d * 18446744073709551616 ≤ h * 18446744073709551616 := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm 18446744073709551616 d]
      omega
    rw [ite_eq_right this]

theorem addE_eq (a b : Nat) (hb : b < 2 ^ 64) :
    addE a b = if a + b < 2 ^ 64 then some (a + b) else none := by
  unfold addE MAX
  by_cases h : a + b < 2 ^ 64
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

theorem mulE_eq (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    mulE x y = if x * y / FLOAT < 2 ^ 64 then some (x * y / FLOAT) else none :=
  mulDiv_eq x y FLOAT hx hy (by decide)

theorem divE_eq (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    divE x y = if y = 0 then none else if x * FLOAT / y < 2 ^ 64 then some (x * FLOAT / y) else none := by
  unfold divE
  by_cases h : y = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h]
    exact mulDiv_eq x FLOAT y hx (by decide) (by omega)

end Facts.U64
