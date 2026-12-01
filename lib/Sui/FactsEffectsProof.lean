import Sui.FactsEffects
import Sui.FactsVault
import Sui.FactsMathProof

/-!
# What op 29's choices and op 22's allowance figures are

* `firstFrom_some`, `firstFrom_none`: `first cs p` is the least index whose change satisfies `p`,
  and `none` exactly when no change does.
* `anchor_written`: the anchor is always a written object (an object or package write), so
  proving it proves the effects; `anchor_gas`: when the gas coin was written it is the anchor;
  `anchor_none`: there is no anchor only when the effects wrote nothing.
* `netGas_eq`: the gas figure is exactly `computation + storage − rebate` as an integer (negative
  when the rebate is larger), whenever it is `some`; `netGas_some`: it is `some` whenever that
  integer fits a `u64` in magnitude.
* `drawnNow_add_available`: what op 22 says is drawn now plus what is available is the cap,
  whenever the draws are within the cap (`drawn ≤ per`).
-/

set_option linter.deprecated false

namespace Facts.Eff

theorem firstFrom_some (cs : Array Chg) (p : Nat) :
    ∀ n i k, firstFrom cs p i n = some k → i ≤ k ∧ k < cs.size ∧ sel p cs[k]! = true ∧
      ∀ j, i ≤ j → j < k → sel p cs[j]! = false := by
  intro n
  induction n with
  | zero => intro i k h; simp [firstFrom] at h
  | succ n ih =>
    intro i k h
    unfold firstFrom at h
    simp only [Nat.add_one_ne_zero, ↓reduceIte] at h
    by_cases hi : i < cs.size
    · simp only [hi, ↓reduceIte] at h
      by_cases hp : sel p cs[i]! = true
      · rw [if_pos hp] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨Nat.le_refl _, hi, hp, fun j h1 h2 => absurd h2 (by omega)⟩
      · rw [if_neg hp] at h
        obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1) k h
        refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = i
        · subst hj; simpa using hp
        · exact h4 j (by omega) hj2
    · simp [hi] at h

theorem firstFrom_none (cs : Array Chg) (p : Nat) :
    ∀ n i, i + n ≥ cs.size → firstFrom cs p i n = none → ∀ j, i ≤ j → j < cs.size → sel p cs[j]! = false := by
  intro n
  induction n with
  | zero => intro i hn _ j h1 h2; omega
  | succ n ih =>
    intro i hn h j h1 h2
    unfold firstFrom at h
    simp only [Nat.add_one_ne_zero, ↓reduceIte] at h
    by_cases hi : i < cs.size
    · simp only [hi, ↓reduceIte] at h
      by_cases hp : sel p cs[i]! = true
      · rw [if_pos hp] at h; simp at h
      · rw [if_neg hp] at h
        by_cases hj : j = i
        · subst hj; simpa using hp
        · exact ih (i + 1) (by omega) h j (by omega) h2
    · omega

/-- `first cs p` is the least index passing test `p`. -/
theorem first_some {cs : Array Chg} {p k : Nat} (h : first cs p = some k) :
    k < cs.size ∧ sel p cs[k]! = true ∧ ∀ j, j < k → sel p cs[j]! = false := by
  obtain ⟨_, h2, h3, h4⟩ := firstFrom_some cs p cs.size 0 k h
  exact ⟨h2, h3, fun j hj => h4 j (Nat.zero_le _) hj⟩

/-- `first cs p` is `none` only when no index passes test `p`. -/
theorem first_none {cs : Array Chg} {p : Nat} (h : first cs p = none) :
    ∀ j, j < cs.size → sel p cs[j]! = false :=
  fun j hj => firstFrom_none cs p cs.size 0 (by omega) h j (Nat.zero_le _) hj

theorem isCreatedWrite_written {c : Chg} (h : isCreatedWrite c = true) : c.written = true := by
  unfold isCreatedWrite at h; unfold Chg.written; simp_all

theorem isObjectWrite_written {c : Chg} (h : isObjectWrite c = true) : c.written = true := by
  unfold isObjectWrite at h; unfold Chg.written; simp_all

theorem sel_written {p : Nat} {c : Chg} (h : sel p c = true) : c.written = true := by
  unfold sel at h
  by_cases h0 : p = 0
  · rw [if_pos h0] at h; exact isCreatedWrite_written h
  · rw [if_neg h0] at h
    by_cases h1 : p = 1
    · rw [if_pos h1] at h; exact isObjectWrite_written h
    · rw [if_neg h1] at h; exact h

theorem gasPick_some {cs : Array Chg} {gas : Option Nat} {k : Nat} (h : gasPick cs gas = some k) :
    gas = some k ∧ k < cs.size ∧ cs[k]!.written = true := by
  unfold gasPick at h
  cases gas with
  | none => simp at h
  | some g =>
    simp only at h
    by_cases hc : (decide (g < cs.size) && cs[g]!.written) = true
    · rw [if_pos hc] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨rfl, hc.1, hc.2⟩
    · rw [if_neg hc] at h; simp at h

/-- **The anchor is a written object** (an object or package write of these effects). -/
theorem anchor_written (cs : Array Chg) (gas : Option Nat) (k : Nat) (h : anchor cs gas = some k) :
    k < cs.size ∧ cs[k]!.written = true := by
  unfold anchor at h
  cases hg : gasPick cs gas with
  | some i =>
    rw [hg] at h; simp only [Option.some.injEq] at h; subst h
    exact (gasPick_some hg).2
  | none =>
    rw [hg] at h; simp only at h
    cases h0 : first cs 0 with
    | some i =>
      rw [h0] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨(first_some h0).1, sel_written (first_some h0).2.1⟩
    | none =>
      rw [h0] at h; simp only at h
      cases h1 : first cs 1 with
      | some i =>
        rw [h1] at h; simp only [Option.some.injEq] at h; subst h
        exact ⟨(first_some h1).1, sel_written (first_some h1).2.1⟩
      | none =>
        rw [h1] at h; simp only at h
        exact ⟨(first_some h).1, sel_written (first_some h).2.1⟩

/-- **The gas coin, when written, is the anchor.** -/
theorem anchor_gas (cs : Array Chg) (g : Nat) (hg : g < cs.size) (hw : cs[g]!.written = true) :
    anchor cs (some g) = some g := by
  have : gasPick cs (some g) = some g := by
    unfold gasPick
    have hc : (decide (g < cs.size) && cs[g]!.written) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hg, hw⟩
    simp only [hc, ↓reduceIte]
  unfold anchor; rw [this]

/-- **No anchor only when the effects wrote nothing.** -/
theorem anchor_none (cs : Array Chg) (gas : Option Nat) (h : anchor cs gas = none) :
    ∀ j, j < cs.size → cs[j]!.written = false := by
  unfold anchor at h
  cases hg : gasPick cs gas with
  | some i => rw [hg] at h; simp at h
  | none =>
    rw [hg] at h; simp only at h
    cases h0 : first cs 0 with
    | some i => rw [h0] at h; simp at h
    | none =>
      rw [h0] at h; simp only at h
      cases h1 : first cs 1 with
      | some i => rw [h1] at h; simp at h
      | none =>
        rw [h1] at h; simp only at h
        intro j hj
        have := first_none h j hj
        unfold sel at this
        simpa using this

/-- **The gas figure is `computation + storage − rebate`.** -/
theorem netGas_eq (c s r : Nat) (neg : Bool) (m : Nat) (h : netGas c s r = some (neg, m)) :
    (if neg then -(m : Int) else (m : Int)) = (c : Int) + s - r := by
  unfold netGas at h
  by_cases h1 : r ≤ c
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : c - r ≤ U64.MAX - s
    · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp [h2] at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : r - c ≤ s
    · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [↓reduceIte]; omega

theorem netGas_some (c s r : Nat) (h : c + s - r ≤ U64.MAX) : (netGas c s r).isSome := by
  unfold netGas
  by_cases h1 : r ≤ c
  · simp only [h1, ↓reduceIte]
    have : c - r ≤ U64.MAX - s := by omega
    simp [this]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r - c ≤ s <;> simp [h2]

end Facts.Eff

namespace Facts

/-- **Drawn now plus available is the cap** (when the draws are within it). -/
theorem drawnNow_add_available (per window start drawn now : Nat) (h : drawn ≤ per) :
    drawnNow window start drawn now + available per window start drawn now = per := by
  unfold drawnNow available
  by_cases hr : (now ≥ start && now - start ≥ window) = true
  · simp only [hr, ↓reduceIte]; omega
  · simp only [Bool.not_eq_true] at hr
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : per > drawn
    · simp only [hp, ↓reduceIte]; omega
    · simp only [hp, ↓reduceIte]; omega

end Facts
