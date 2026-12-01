import Sui.FactsDeepBookPlan
import Sui.FactsMathProof

/-!
# The route choice and the floor

* `pick_direct`, `pick_via`: the chosen route was quoted, gives some WAL, and gives at least as
  much WAL as the other route whenever that one was quoted (`pick_best` says both at once).
* `pick_none`: no route is chosen only when neither quoted route gives any WAL.
* `minOut_le`: the swap's floor `minOut walOut bps` never exceeds the quote (`bps ≤ 10000`), and
  `minOut_eq` is the formula `walOut * (10000 − bps) / 10000`.
-/

namespace Facts.DB

open Facts.U64

theorem pick_direct {dOk vOk : Bool} {dw vw : Nat} (h : pick dOk dw vOk vw = 0) :
    dOk = true ∧ dw > 0 ∧ (vOk = true → vw ≤ dw) := by
  unfold pick at h
  cases dOk <;> cases vOk <;> by_cases h1 : dw > 0 <;> by_cases h2 : vw > dw <;> by_cases h3 : vw > 0 <;>
    simp_all <;> omega

theorem pick_via {dOk vOk : Bool} {dw vw : Nat} (h : pick dOk dw vOk vw = 1) :
    vOk = true ∧ vw > 0 ∧ (dOk = true → dw ≤ vw) := by
  unfold pick at h
  cases dOk <;> cases vOk <;> by_cases h1 : dw > 0 <;> by_cases h2 : vw > dw <;> by_cases h3 : vw > 0 <;>
    simp_all <;> omega

theorem pick_none {dOk vOk : Bool} {dw vw : Nat} (h : pick dOk dw vOk vw = 2) :
    ¬ (dOk = true ∧ dw > 0) ∧ ¬ (vOk = true ∧ vw > 0) := by
  unfold pick at h
  cases dOk <;> cases vOk <;> by_cases h1 : dw > 0 <;> by_cases h2 : vw > dw <;> by_cases h3 : vw > 0 <;>
    simp_all

theorem pick_range (dOk vOk : Bool) (dw vw : Nat) : pick dOk dw vOk vw ≤ 2 := by
  unfold pick; split <;> (try split) <;> omega

/-- **The route choice returns the larger WAL out**: whichever route `pick` names gives positive
WAL, at least as much as each quoted route. -/
theorem pick_best (dOk vOk : Bool) (dw vw : Nat) (h : pick dOk dw vOk vw ≠ 2) :
    let w := if pick dOk dw vOk vw = 0 then dw else vw
    w > 0 ∧ (dOk = true → dw ≤ w) ∧ (vOk = true → vw ≤ w) := by
  have hr := pick_range dOk vOk dw vw
  by_cases h0 : pick dOk dw vOk vw = 0
  · obtain ⟨hd, hp, hv⟩ := pick_direct h0
    simp only [h0, ↓reduceIte]
    exact ⟨hp, fun _ => Nat.le_refl _, hv⟩
  · have h1 : pick dOk dw vOk vw = 1 := by omega
    obtain ⟨hv, hp, hd⟩ := pick_via h1
    simp only [h0, ↓reduceIte]
    exact ⟨hp, hd, fun _ => Nat.le_refl _⟩

theorem minOut_eq (q bps : Nat) (hq : q < 2 ^ 64) (hb : bps ≤ 10000) :
    minOut q bps = q * (10000 - bps) / 10000 := by
  unfold minOut
  rw [mulDiv_eq q (10000 - bps) 10000 hq (by omega) (by decide)]
  have : q * (10000 - bps) / 10000 ≤ q := by
    apply Nat.div_le_of_le_mul
    have : q * (10000 - bps) ≤ q * 10000 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm 10000 q]; exact this
  rw [ite_eq_left (by omega)]

/-- **The floor never exceeds the quote.** -/
theorem minOut_le (q bps : Nat) (hq : q < 2 ^ 64) (hb : bps ≤ 10000) : minOut q bps ≤ q := by
  rw [minOut_eq q bps hq hb]
  apply Nat.div_le_of_le_mul
  have : q * (10000 - bps) ≤ q * 10000 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_comm 10000 q]; exact this

end Facts.DB
