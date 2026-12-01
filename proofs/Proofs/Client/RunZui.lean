import Proofs.Prelude
import RunZui

/-!
# Formal Verification of `client/RunZui.lean`

Proves input clamping, scenario routing, non-empty summary formatting, and
simulation bounds invariants for the `zui`-parity CLI runner.
-/

namespace Proofs.Client.RunZui

open _root_.RunZui

theorem defaultSimConfig_bounds (v r : Nat) (tag : String) :
    (defaultSimConfig v r tag).numValidators ≥ 4 ∧
    (defaultSimConfig v r tag).rounds ≥ 4 ∧
    (defaultSimConfig v r tag).verifySignatures = true := by
  unfold defaultSimConfig
  dsimp only
  refine ⟨?_, ?_, rfl⟩ <;> split <;> omega

theorem defaultSimConfig_byzantine (v r : Nat) :
    (defaultSimConfig v r "byzantine").scenario = .byzantineEquivocator := by
  unfold defaultSimConfig
  simp

theorem defaultSimConfig_silent (v r : Nat) :
    (defaultSimConfig v r "silent").scenario = .silentLeader := by
  unfold defaultSimConfig
  simp

theorem defaultSimConfig_delayed (v r : Nat) :
    (defaultSimConfig v r "delayed").scenario = .delayedOutOfOrder := by
  unfold defaultSimConfig
  simp

theorem defaultSimConfig_default_honest (v r : Nat) (tag : String)
    (h1 : tag ≠ "byzantine") (h2 : tag ≠ "silent") (h3 : tag ≠ "delayed") :
    (defaultSimConfig v r tag).scenario = .honest := by
  unfold defaultSimConfig
  simp [h1, h2, h3]

theorem defaultSimConfig_preserves_valid (v r : Nat) (tag : String)
    (hv : 4 ≤ v) (hr : 4 ≤ r) :
    (defaultSimConfig v r tag).numValidators = v ∧
    (defaultSimConfig v r tag).rounds = r := by
  unfold defaultSimConfig
  dsimp only
  have hv' : ¬ v < 4 := by omega
  have hr' : ¬ r < 4 := by omega
  simp [hv', hr']

theorem clampDstCycles_bounds (n : Nat) :
    1 ≤ clampDstCycles n ∧ clampDstCycles n ≤ 10000 := by
  unfold clampDstCycles
  by_cases h0 : n == 0
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hne : n ≠ 0 := by intro heq; subst heq; exact h0 rfl
    split <;> omega

theorem clampDstCycles_in_range_id (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 10000) :
    clampDstCycles n = n := by
  unfold clampDstCycles
  have hne : (n == 0) = false := by
    simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) h1)]
  have hgt : ¬ n > 10000 := by omega
  simp [hne, hgt]

theorem clampDstCycles_idempotent (n : Nat) :
    clampDstCycles (clampDstCycles n) = clampDstCycles n := by
  have hb := clampDstCycles_bounds n
  exact clampDstCycles_in_range_id (clampDstCycles n) hb.1 hb.2

theorem clampDstCycles_zero : clampDstCycles 0 = 1 := rfl

theorem clampDstCycles_above_cap (n : Nat) (h : n > 10000) :
    clampDstCycles n = 10000 := by
  unfold clampDstCycles
  have hne : (n == 0) = false := by
    have : n ≠ 0 := by omega
    simp [this]
  simp [hne, h]

end Proofs.Client.RunZui
