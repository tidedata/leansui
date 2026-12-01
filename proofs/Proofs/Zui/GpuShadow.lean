import Proofs.Prelude
import Crypto.GpuEngine
import Sui.ShadowDiff

/-!
# Formal Verification of GPU Acceleration Engine & Live RPC Shadow-Diff (`Proofs.Zui.GpuShadow`)

100% Lean 4.36.0 kernel-checked proofs covering BOTH Wave 3 Workstream H modules:
* `Crypto.GpuEngine`
* `Sui.ShadowDiff`

Zero `sorry`, zero custom `axiom`, zero `admit`, zero `native_decide`, zero `bv_decide`,
zero `unsafe`, zero `implemented_by`, and zero warnings.

## Verified Security, Correctness & Cutover Guarantees
1. **`Crypto.GpuEngine` Soundness**:
   - `selectBackend` safety & monotonicity: `.off`, unavailable, demoted, non-GPU, failed self-check,
     empty batch, and sub-threshold batches in `.auto` mode unconditionally return `.cpuFallback`;
     `.auto` selection is monotonically non-decreasing in `batchSize`.
   - `calibrateOp` global optimality: finds the minimal non-zero batch size with `gpuTimeUs < cpuTimeUs`
     (witness existence + global minimality across all samples) and disables GPU if none beats CPU.
   - Metal MSL & CUDA PTX emitters (`emitMetalShader`, `emitCudaPtx`): non-empty and guaranteed to
     contain exact entry points, thread-grid indexing, and bounds guards across ALL 5 `GpuOpKind`s,
     backed by a general `containsSubstr_of_decomp` theorem.
   - Tiled batch partitioning & reassembly exact equivalence: `partitionIndices` bounds & contiguity,
     `chunkBatch_reassemble_id`, `batchBlake2b_eq_map`, `batchEd25519_eq_map`, `batchBlsVerify_eq_map`,
     `batchBlsG1Msm_eq_fold`, and `batchEcmh_eq_fold`.
   - Deterministic cross-check soundness & auto-demotion: `crossCheckBytesBatch_zero_mismatch_iff_eq`,
     `crossCheckNatBatch_zero_mismatch_iff_eq`, `crossCheckBoolBatch_zero_mismatch_iff_eq`,
     `autoDemote_on_mismatch`, and unconditional CPU-equivalence of `runBlake2bChecked` / `runEd25519Checked`.
2. **`Sui.ShadowDiff` Parity & Cutover Gate Soundness**:
   - `compareResponses` reflexivity (`compareResponses cfg r r = .exactMatch` for non-error `r`),
     exact-match iff characterization & symmetry, status-mismatch symmetry, and strict non-masking
     of primary/reference transport errors.
   - `firstDiffByteOffset_none_iff_eq` & `compareProtoFields_none_iff_eq` exact characterizations.
   - `LatencyHist` exact count conservation (`sum(buckets) = totalCount` across arbitrary `record`
     sequences), unconditional upper bound, and percentile monotonicity (`p50 ≤ p95 ≤ p99`).
   - `ShadowStats` exact conservation (`total = exactMatch + normalizedMatch + statusMismatch +
     bodyDivergence + primaryErrors + referenceErrors`) preserved across `recordDiff` and
     `ShadowSession.recordPair`, plus `parityBps ≤ 10000` and `parityBps = 10000 ↔ diverged = 0 ∧
     primaryErrors = 0` (for `total > 0`).
   - Cutover gate soundness (`evaluateCutover_ready_iff`, `evaluateCutover_ready_implies_zero_divergence`):
     `.ready` strictly certifies `total ≥ minSamples`, zero divergences, bounded primary errors,
     bounded p99 regression, and parity bps threshold.
-/

namespace Proofs.Zui.GpuShadow

open Crypto.GpuEngine
open Sui.ShadowDiff

-- ============================================================================
-- Section 0: Shared Range, Array & List Loop Proof Combinators
-- ============================================================================

private theorem range_forIn_eq_range' {β : Type} (n : Nat) (s0 : β)
    (f : Nat → β → Id (ForInStep β)) :
    (forIn (m := Id) ([0:n] : Std.Legacy.Range) s0 f : β) =
      (forIn (m := Id) (List.range' 0 n) s0 f : β) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

private theorem list_range'_succ (s n : Nat) :
    List.range' s (n + 1) = List.range' s n ++ [s + n] := by
  have h := List.range'_append (s := s) (m := n) (n := 1) (step := 1)
  simpa [Nat.one_mul] using h.symm

private theorem list_forIn_yield_eq_foldl {α β : Type} (xs : List α)
    (step : α → β → β) (s0 : β) :
    (forIn (m := Id) xs s0 (fun x s => ForInStep.yield (step x s)) : β) =
      xs.foldl (fun s x => step x s) s0 := by
  induction xs generalizing s0 with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind]
    exact ih (step a s0)

private theorem list_forIn_congr_yield {α β : Type} (xs : List α) (s0 : β)
    (f : α → β → Id (ForInStep β)) (step : α → β → β)
    (hstep : ∀ x s, f x s = ForInStep.yield (step x s)) :
    (forIn (m := Id) xs s0 f : β) = xs.foldl (fun s x => step x s) s0 := by
  have hf : f = fun x s => ForInStep.yield (step x s) := by
    funext x s; exact hstep x s
  rw [hf]
  exact list_forIn_yield_eq_foldl xs step s0

private theorem list_foldl_push_toList {α β : Type} (xs : List α) (f : α → β) (acc : Array β) :
    (xs.foldl (fun a x => a.push (f x)) acc).toList = acc.toList ++ xs.map f := by
  induction xs generalizing acc with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih (acc.push (f x))]
    simp [Array.toList_push, List.append_assoc]

private theorem list_range'_map_getBang {α : Type} [Inhabited α] (arr : Array α) :
    (List.range' 0 arr.size).map (fun i => arr[i]!) = arr.toList := by
  apply List.ext_getElem
  · simp
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add]
    have hi : i < arr.size := by simpa using h2
    simp [getElem!_pos arr i hi]

private theorem list_range'_map_getBang_f {α β : Type} [Inhabited α] (arr : Array α) (f : α → β) :
    (List.range' 0 arr.size).map (fun i => f arr[i]!) = (arr.map f).toList := by
  have h := congrArg (List.map f) (list_range'_map_getBang arr)
  rw [List.map_map] at h
  simpa [Array.toList_map, Function.comp_def] using h

private theorem list_foldl_array_append_toList {α : Type} [Inhabited α]
    (chunks : List (Array α)) (acc : Array α) :
    (chunks.foldl (fun out (chunk : Array α) =>
      (List.range' 0 chunk.size).foldl (fun o k => o.push chunk[k]!) out) acc).toList =
      acc.toList ++ chunks.flatMap Array.toList := by
  induction chunks generalizing acc with
  | nil => simp
  | cons c tl ih =>
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih]
    rw [list_foldl_push_toList, list_range'_map_getBang, List.append_assoc]

private theorem array_foldl_range'_getBang_eq_foldl {α β : Type} [Inhabited α]
    (arr : Array α) (f : β → α → β) (init : β) :
    (List.range' 0 arr.size).foldl (fun s i => f s arr[i]!) init = arr.foldl f init := by
  rw [← Array.foldl_toList, ← list_range'_map_getBang arr, List.foldl_map]

private theorem flatten_tiles_eq_range' (n tileSize k : Nat) :
    ((List.range' 0 k).flatMap (fun t =>
      let s := t * tileSize
      let e := if s + tileSize ≤ n then s + tileSize else n
      List.range' s (e - s))) =
      List.range' 0 (if k * tileSize ≤ n then k * tileSize else n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [list_range'_succ, Nat.zero_add, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    dsimp only
    by_cases h1 : k * tileSize ≤ n
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k * tileSize + tileSize ≤ n
      · have h3 : (k + 1) * tileSize ≤ n := by rw [Nat.succ_mul]; exact h2
        simp only [h2, h3, ↓reduceIte]
        have hsub : k * tileSize + tileSize - k * tileSize = tileSize := by omega
        rw [hsub]
        have happ := List.range'_append (s := 0) (m := k * tileSize) (n := tileSize) (step := 1)
        simpa [Nat.zero_add, Nat.one_mul, Nat.succ_mul] using happ
      · have h3 : ¬ ((k + 1) * tileSize ≤ n) := by rw [Nat.succ_mul]; exact h2
        simp only [h2, h3, ↓reduceIte]
        have happ := List.range'_append (s := 0) (m := k * tileSize) (n := n - k * tileSize) (step := 1)
        have hadd : k * tileSize + (n - k * tileSize) = n := by omega
        simpa [Nat.zero_add, Nat.one_mul, hadd] using happ
    · have h2 : ¬ (k * tileSize + tileSize ≤ n) := by omega
      have h3 : ¬ ((k + 1) * tileSize ≤ n) := by rw [Nat.succ_mul]; omega
      have hsub : n - k * tileSize = 0 := by omega
      simp [h1, h2, h3, hsub]

private theorem ceilDiv_mul_ge (n t : Nat) (ht : t > 0) :
    n ≤ ((n + t - 1) / t) * t := by
  have hdiv := Nat.div_add_mod (n + t - 1) t
  have hmod : (n + t - 1) % t < t := Nat.mod_lt _ ht
  rw [Nat.mul_comm] at hdiv
  omega

-- ============================================================================
-- Section 1: `Crypto.GpuEngine` — Backend Selection & Calibration Soundness
-- ============================================================================

theorem gpuBackend_eq_iff (a b : GpuBackend) : GpuBackend.eq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [GpuBackend.eq, GpuBackend.toNat]

theorem gpuMode_eq_iff (a b : GpuMode) : GpuMode.eq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [GpuMode.eq, GpuMode.toNat]

theorem gpuOpKind_eq_iff (a b : GpuOpKind) : GpuOpKind.eq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [GpuOpKind.eq, GpuOpKind.toNat]

theorem gpuOpKind_ofNat_toNat (op : GpuOpKind) : GpuOpKind.ofNat op.toNat = op := by
  cases op <;> rfl

theorem calibrationTable_getOp_setOp_same (cal : CalibrationTable) (op : GpuOpKind) (e : OpCalibration) :
    (cal.setOp op e).getOp op = e := by
  cases op <;> rfl

theorem calibrationTable_getOp_setOp_ne (cal : CalibrationTable) (op1 op2 : GpuOpKind)
    (e : OpCalibration) (hne : op1 ≠ op2) :
    (cal.setOp op1 e).getOp op2 = cal.getOp op2 := by
  cases op1 <;> cases op2 <;> first | rfl | exact absurd rfl hne

theorem calibrationTable_dropFailedOp_selfCheck_false (cal : CalibrationTable) (op : GpuOpKind) :
    ((cal.dropFailedOp op).getOp op).selfCheckPassed = false := by
  unfold CalibrationTable.dropFailedOp
  rw [calibrationTable_getOp_setOp_same]

/-- `mode = .off` unconditionally selects `.cpuFallback`. -/
theorem selectBackend_off_eq_cpuFallback (dev : GpuDeviceInfo) (cal : CalibrationTable)
    (op : GpuOpKind) (batchSize : Nat) :
    selectBackend .off dev cal op batchSize = .cpuFallback := rfl

/-- An unavailable device (`available = false`) unconditionally falls back to `.cpuFallback`. -/
theorem selectBackend_unavailable_eq_cpuFallback (mode : GpuMode) (dev : GpuDeviceInfo)
    (cal : CalibrationTable) (op : GpuOpKind) (batchSize : Nat)
    (hunavail : dev.available = false) :
    selectBackend mode dev cal op batchSize = .cpuFallback := by
  cases mode <;> simp [selectBackend, hunavail]

/-- A demoted device (`demoted = true`) unconditionally falls back to `.cpuFallback`. -/
theorem selectBackend_demoted_eq_cpuFallback (mode : GpuMode) (dev : GpuDeviceInfo)
    (cal : CalibrationTable) (op : GpuOpKind) (batchSize : Nat)
    (hdem : dev.demoted = true) :
    selectBackend mode dev cal op batchSize = .cpuFallback := by
  cases mode <;> simp [selectBackend, hdem]

/-- A non-GPU device (`backend.isGpu = false`) unconditionally falls back to `.cpuFallback`. -/
theorem selectBackend_nonGpu_eq_cpuFallback (mode : GpuMode) (dev : GpuDeviceInfo)
    (cal : CalibrationTable) (op : GpuOpKind) (batchSize : Nat)
    (hnon : dev.backend.isGpu = false) :
    selectBackend mode dev cal op batchSize = .cpuFallback := by
  cases mode <;> simp [selectBackend, hnon]

/-- An operation that failed its self-check unconditionally falls back to `.cpuFallback`,
even in `.forceGpu` or `.checkCpuVsGpu` mode. -/
theorem selectBackend_failedCheck_eq_cpuFallback (mode : GpuMode) (dev : GpuDeviceInfo)
    (cal : CalibrationTable) (op : GpuOpKind) (batchSize : Nat)
    (hfail : (cal.getOp op).selfCheckPassed = false) :
    selectBackend mode dev cal op batchSize = .cpuFallback := by
  cases mode <;> simp [selectBackend, hfail]

/-- An empty batch (`batchSize = 0`) unconditionally falls back to `.cpuFallback`. -/
theorem selectBackend_empty_eq_cpuFallback (mode : GpuMode) (dev : GpuDeviceInfo)
    (cal : CalibrationTable) (op : GpuOpKind) :
    selectBackend mode dev cal op 0 = .cpuFallback := by
  cases mode <;> simp [selectBackend]

/-- In `.auto` mode, any batch strictly smaller than `minBatchSize` falls back to `.cpuFallback`. -/
theorem selectBackend_auto_below_threshold (dev : GpuDeviceInfo) (cal : CalibrationTable)
    (op : GpuOpKind) (batchSize : Nat)
    (hlt : batchSize < (cal.getOp op).minBatchSize) :
    selectBackend .auto dev cal op batchSize = .cpuFallback := by
  unfold selectBackend
  dsimp only
  split
  · rfl
  · have hcond : (!(cal.getOp op).selfCheckPassed || (batchSize == 0) || decide (batchSize < (cal.getOp op).minBatchSize)) = true := by
      simp [hlt]
    simp [hcond]

/-- In `.auto` mode, GPU selection is monotonically preserved as `batchSize` grows. -/
theorem selectBackend_auto_monotone (dev : GpuDeviceInfo) (cal : CalibrationTable)
    (op : GpuOpKind) (n m : Nat)
    (hgpu : selectBackend .auto dev cal op n ≠ .cpuFallback)
    (hle : n ≤ m) :
    selectBackend .auto dev cal op m = selectBackend .auto dev cal op n := by
  unfold selectBackend at hgpu ⊢
  dsimp only at hgpu ⊢
  split at hgpu
  · exact absurd rfl hgpu
  · rename_i hdev
    simp only [hdev]
    split at hgpu
    · exact absurd rfl hgpu
    · rename_i hok
      have hsc : (cal.getOp op).selfCheckPassed = true := by
        cases hc : (cal.getOp op).selfCheckPassed
        · simp [hc] at hok
        · rfl
      have hne0 : n ≠ 0 := by
        intro hz; subst hz; simp at hok
      have hge : (cal.getOp op).minBatchSize ≤ n := by
        by_cases hlt : n < (cal.getOp op).minBatchSize
        · simp [hlt] at hok
        · omega
      have hm_ne0 : (m == 0) = false := beq_false_of_ne (by omega)
      have hn_ne0 : (n == 0) = false := beq_false_of_ne hne0
      have hm_notlt : ¬ (m < (cal.getOp op).minBatchSize) := by omega
      have hn_notlt : ¬ (n < (cal.getOp op).minBatchSize) := by omega
      simp [hsc, hm_ne0, hn_ne0, hm_notlt, hn_notlt]

/-- Positive characterization: in `.auto` mode, a healthy GPU with passing self-check
and `batchSize ≥ minBatchSize` (`batchSize > 0`) selects `dev.backend`. -/
theorem selectBackend_auto_selects_gpu (dev : GpuDeviceInfo) (cal : CalibrationTable)
    (op : GpuOpKind) (batchSize : Nat)
    (hcan : dev.canRunGpu = true)
    (hcheck : (cal.getOp op).selfCheckPassed = true)
    (hpos : batchSize > 0)
    (hge : (cal.getOp op).minBatchSize ≤ batchSize) :
    selectBackend .auto dev cal op batchSize = dev.backend := by
  unfold GpuDeviceInfo.canRunGpu at hcan
  have havail : dev.available = true := by
    cases h : dev.available <;> simp [h] at hcan ⊢
  have hdem : dev.demoted = false := by
    cases h : dev.demoted <;> simp [havail, h] at hcan ⊢
  have hisgpu : dev.backend.isGpu = true := by
    cases h : dev.backend.isGpu <;> simp [havail, hdem, h] at hcan ⊢
  have hne0 : (batchSize == 0) = false := beq_false_of_ne (by omega)
  have hnotlt : ¬ (batchSize < (cal.getOp op).minBatchSize) := by omega
  unfold selectBackend
  simp [havail, hdem, hisgpu, hcheck, hne0, hnotlt]

-- ----------------------------------------------------------------------------
-- Calibration Runner (`calibrateOp`) Global Optimality Theorems
-- ----------------------------------------------------------------------------

private abbrev CalibLoopState := Bool × Nat × UInt64 × UInt64 × UInt64 × UInt64

private def calibStep (samples : Array CalibSample) (i : Nat) (st : CalibLoopState) : CalibLoopState :=
  let (found, bestBatch, bestCpuOps, bestGpuOps, _, _) := st
  let s := samples[i]!
  let cOps := throughputOpsPerSec s.batchSize s.cpuTimeUs
  let gOps := throughputOpsPerSec s.batchSize s.gpuTimeUs
  if s.batchSize > 0 && s.gpuTimeUs < s.cpuTimeUs then
    if !found || s.batchSize < bestBatch then
      (true, s.batchSize, cOps, gOps, cOps, gOps)
    else
      (found, bestBatch, bestCpuOps, bestGpuOps, cOps, gOps)
  else
    (found, bestBatch, bestCpuOps, bestGpuOps, cOps, gOps)

private theorem calibrateOp_foldl_inv (samples : Array CalibSample) :
    let st := (List.range' 0 samples.size).foldl (fun s i => calibStep samples i s)
      ((false, 0, 0, 0, 0, 0) : CalibLoopState)
    (∀ i, i < samples.size → samples[i]!.batchSize > 0 → samples[i]!.gpuTimeUs < samples[i]!.cpuTimeUs →
      st.1 = true ∧ st.2.1 ≤ samples[i]!.batchSize) ∧
    (st.1 = true → ∃ i, i < samples.size ∧
      samples[i]!.batchSize = st.2.1 ∧ samples[i]!.batchSize > 0 ∧
      samples[i]!.gpuTimeUs < samples[i]!.cpuTimeUs) := by
  suffices hgen : ∀ (k : Nat), k ≤ samples.size →
      let st := (List.range' 0 k).foldl (fun s i => calibStep samples i s)
        ((false, 0, 0, 0, 0, 0) : CalibLoopState)
      (∀ i, i < k → samples[i]!.batchSize > 0 → samples[i]!.gpuTimeUs < samples[i]!.cpuTimeUs →
        st.1 = true ∧ st.2.1 ≤ samples[i]!.batchSize) ∧
      (st.1 = true → ∃ i, i < k ∧
        samples[i]!.batchSize = st.2.1 ∧ samples[i]!.batchSize > 0 ∧
        samples[i]!.gpuTimeUs < samples[i]!.cpuTimeUs) by
    exact hgen samples.size (Nat.le_refl _)
  intro k hk
  induction k with
  | zero =>
    constructor
    · intro i hi; omega
    · intro hf; cases hf
  | succ k ih =>
    obtain ⟨hmin, hwit⟩ := ih (by omega)
    dsimp only at hmin hwit ⊢
    rw [list_range'_succ, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hprev : (List.range' 0 k).foldl (fun s i => calibStep samples i s)
      (false, 0, 0, 0, 0, 0) = prev at hmin hwit ⊢
    rcases prev with ⟨found, bestBatch, bestCpuOps, bestGpuOps, lastCpuOps, lastGpuOps⟩
    dsimp only at hmin hwit ⊢
    unfold calibStep
    dsimp only
    by_cases hwin : samples[k]!.batchSize > 0 ∧ samples[k]!.gpuTimeUs < samples[k]!.cpuTimeUs
    · have hcond : (decide (samples[k]!.batchSize > 0) && decide (samples[k]!.gpuTimeUs < samples[k]!.cpuTimeUs)) = true := by
        simp [hwin.1, hwin.2]
      simp only [hcond, ↓reduceIte]
      by_cases hbetter : (!found || decide (samples[k]!.batchSize < bestBatch)) = true
      · simp only [hbetter, ↓reduceIte]
        constructor
        · intro i hi hpos hlt
          by_cases hik : i = k
          · subst hik; exact ⟨trivial, Nat.le_refl _⟩
          · obtain ⟨hf, hle⟩ := hmin i (by omega) hpos hlt
            rw [hf] at hbetter
            have hklt : samples[k]!.batchSize < bestBatch := by simpa using hbetter
            exact ⟨trivial, by omega⟩
        · intro _
          exact ⟨k, by omega, rfl, hwin.1, hwin.2⟩
      · simp only [hbetter]
        have hf : found = true := by
          cases found <;> simp at hbetter ⊢
        have hle_k : bestBatch ≤ samples[k]!.batchSize := by
          rw [hf] at hbetter
          have hnotlt : ¬ (samples[k]!.batchSize < bestBatch) := by simpa using hbetter
          omega
        constructor
        · intro i hi hpos hlt
          by_cases hik : i = k
          · subst hik; exact ⟨hf, hle_k⟩
          · exact hmin i (by omega) hpos hlt
        · intro hf'
          obtain ⟨i, hilt, hbe, hpos, hlt⟩ := hwit hf'
          exact ⟨i, by omega, hbe, hpos, hlt⟩
    · have hcond : (decide (samples[k]!.batchSize > 0) && decide (samples[k]!.gpuTimeUs < samples[k]!.cpuTimeUs)) = false := by
        cases h1 : decide (samples[k]!.batchSize > 0)
        · rfl
        · cases h2 : decide (samples[k]!.gpuTimeUs < samples[k]!.cpuTimeUs)
          · rfl
          · exfalso; exact hwin ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro i hi hpos hlt
        by_cases hik : i = k
        · subst hik; exact absurd ⟨hpos, hlt⟩ hwin
        · exact hmin i (by omega) hpos hlt
      · intro hf'
        obtain ⟨i, hilt, hbe, hpos, hlt⟩ := hwit hf'
        exact ⟨i, by omega, hbe, hpos, hlt⟩

private theorem calibrateOp_unfold (op : GpuOpKind) (samples : Array CalibSample) (tileSize : Nat) :
    let st := (List.range' 0 samples.size).foldl (fun s i => calibStep samples i s)
      ((false, 0, 0, 0, 0, 0) : CalibLoopState)
    let eff := if tileSize == 0 then op.defaultTileSize else tileSize
    calibrateOp op samples tileSize =
      if st.1 then
        { entry := { op := op, minBatchSize := st.2.1, cpuOpsPerSec := st.2.2.1,
                     gpuOpsPerSec := st.2.2.2.1, tileSize := eff, selfCheckPassed := true },
          foundCrossover := true, samplesChecked := samples.size }
      else
        { entry := { op := op, minBatchSize := 0, cpuOpsPerSec := st.2.2.2.2.1,
                     gpuOpsPerSec := st.2.2.2.2.2, tileSize := eff, selfCheckPassed := false },
          foundCrossover := false, samplesChecked := samples.size } := by
  unfold calibrateOp
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  have hloop :
      (forIn (m := Id) (List.range' 0 samples.size) ((false, 0, 0, 0, 0, 0) : CalibLoopState)
        (fun i st =>
          let s := samples[i]!
          let cOps := throughputOpsPerSec s.batchSize s.cpuTimeUs
          let gOps := throughputOpsPerSec s.batchSize s.gpuTimeUs
          if (decide (s.batchSize > 0) && decide (s.gpuTimeUs < s.cpuTimeUs)) = true then
            if (!st.1 || decide (s.batchSize < st.2.1)) = true then
              ForInStep.yield (true, s.batchSize, cOps, gOps, cOps, gOps)
            else
              ForInStep.yield (st.1, st.2.1, st.2.2.1, st.2.2.2.1, cOps, gOps)
          else
            ForInStep.yield (st.1, st.2.1, st.2.2.1, st.2.2.2.1, cOps, gOps)) : CalibLoopState) =
      (List.range' 0 samples.size).foldl (fun s i => calibStep samples i s) (false, 0, 0, 0, 0, 0) := by
    apply list_forIn_congr_yield
    intro i st
    unfold calibStep
    dsimp only
    split
    · split <;> rfl
    · rfl
  rw [hloop]

/-- `calibrateOp` finds the global minimum non-zero batch size where GPU beats CPU. -/
theorem calibrateOp_minimal_crossover (op : GpuOpKind) (samples : Array CalibSample)
    (tileSize i : Nat) (hi : i < samples.size)
    (hpos : samples[i]!.batchSize > 0)
    (hfaster : samples[i]!.gpuTimeUs < samples[i]!.cpuTimeUs) :
    (calibrateOp op samples tileSize).foundCrossover = true ∧
    (calibrateOp op samples tileSize).entry.minBatchSize ≤ samples[i]!.batchSize := by
  rw [calibrateOp_unfold]
  have ⟨hmin, _⟩ := calibrateOp_foldl_inv samples
  obtain ⟨hf, hle⟩ := hmin i hi hpos hfaster
  rw [hf]
  exact ⟨rfl, hle⟩

/-- Whenever `calibrateOp` reports `foundCrossover = true`, there is an actual measured
sample at `entry.minBatchSize` where `gpuTimeUs < cpuTimeUs`. -/
theorem calibrateOp_witness_exists (op : GpuOpKind) (samples : Array CalibSample)
    (tileSize : Nat)
    (hfound : (calibrateOp op samples tileSize).foundCrossover = true) :
    ∃ i, i < samples.size ∧
      samples[i]!.batchSize = (calibrateOp op samples tileSize).entry.minBatchSize ∧
      samples[i]!.batchSize > 0 ∧
      samples[i]!.gpuTimeUs < samples[i]!.cpuTimeUs := by
  rw [calibrateOp_unfold] at hfound ⊢
  have ⟨_, hwit⟩ := calibrateOp_foldl_inv samples
  split at hfound
  · rename_i hf
    simp only [hf, ↓reduceIte]
    exact hwit hf
  · cases hfound

/-- If no measured sample beats CPU, `calibrateOp` reports `foundCrossover = false`
and sets `selfCheckPassed = false` so `.auto` dispatch stays on CPU. -/
theorem calibrateOp_no_crossover_disables_gpu (op : GpuOpKind) (samples : Array CalibSample)
    (tileSize : Nat)
    (hnone : ∀ i, i < samples.size → samples[i]!.batchSize = 0 ∨ ¬ (samples[i]!.gpuTimeUs < samples[i]!.cpuTimeUs)) :
    (calibrateOp op samples tileSize).foundCrossover = false ∧
    (calibrateOp op samples tileSize).entry.selfCheckPassed = false := by
  rw [calibrateOp_unfold]
  have ⟨_, hwit⟩ := calibrateOp_foldl_inv samples
  split
  · rename_i hf
    obtain ⟨i, hi, _, hpos, hlt⟩ := hwit hf
    rcases hnone i hi with hz | hnot
    · omega
    · exact absurd hlt hnot
  · exact ⟨rfl, rfl⟩

-- ============================================================================
-- Section 2: Metal MSL & CUDA PTX Shader Emitter Soundness
-- ============================================================================

private theorem fast_sameAt_true_of_eq (hb nb : ByteArray) (off : Nat)
    (hfit : off + nb.size ≤ hb.size)
    (heq : ∀ k, k < nb.size → hb[off + k]! = nb[k]!) :
    Fast.sameAt hb off nb 0 nb.size = true := by
  unfold Fast.sameAt
  have hnotout : (decide (off + nb.size > hb.size) || decide (0 + nb.size > nb.size)) = false := by
    have h1 : ¬ (off + nb.size > hb.size) := by omega
    simp [h1]
  simp only [hnotout, Bool.false_eq_true, ↓reduceIte, Id.run, pure, bind, range_forIn_eq_range']
  suffices h : ∀ (xs : List Nat), (∀ k, k ∈ xs → k < nb.size) →
      (forIn (m := Id) xs ((none : Option Bool), ()) (fun i _ =>
        if (hb[off + i]! != nb[0 + i]!) = true then ForInStep.done (some false, ())
        else ForInStep.yield (none, ())) : Option Bool × Unit).1 = none by
    rw [h (List.range' 0 nb.size) (fun k hk => by simp [List.mem_range'] at hk; omega)]
  intro xs hxs
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.forIn_cons]
    have ha : a < nb.size := hxs a (List.Mem.head tl)
    have hbyte : hb[off + a]! = nb[a]! := heq a ha
    have hne : (hb[off + a]! != nb[0 + a]!) = false := by
      simp [Nat.zero_add, hbyte]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun k hk => hxs k (List.Mem.tail a hk))

private theorem list_forIn_early_true (xs : List Nat) (pred : Nat → Bool)
    (i : Nat) (hmem : i ∈ xs) (hpred : pred i = true) :
    (forIn (m := Id) xs ((none : Option Bool), ()) (fun j _ =>
      if pred j = true then ForInStep.done (some true, ())
      else ForInStep.yield (none, ())) : Option Bool × Unit).1 = some true := by
  induction xs with
  | nil => cases hmem
  | cons a tl ih =>
    simp only [List.forIn_cons]
    cases hp : pred a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hmem with
      | head => rw [hp] at hpred; cases hpred
      | tail _ htl => exact ih htl
    · simp only [↓reduceIte, bind, pure]

/-- General substring soundness: if `haystack = pre ++ needle ++ post` (as strings),
then `containsSubstr haystack needle = true`. -/
theorem containsSubstr_of_decomp (pre needle post : String) :
    containsSubstr (pre ++ needle ++ post) needle = true := by
  unfold containsSubstr
  by_cases hne : needle.toUTF8.size = 0
  · have hbeq : (needle.toUTF8.size == 0) = true := beq_iff_eq.mpr hne
    simp only [Id.run, pure, hbeq, ↓reduceIte]
  · have hneB : (needle.toUTF8.size == 0) = false := beq_false_of_ne hne
    have hutf : (pre ++ needle ++ post).toUTF8 = pre.toUTF8 ++ needle.toUTF8 ++ post.toUTF8 := by
      change (pre ++ needle ++ post).toByteArray = pre.toByteArray ++ needle.toByteArray ++ post.toByteArray
      rw [String.toByteArray_append, String.toByteArray_append]
    have hsize : (pre ++ needle ++ post).toUTF8.size =
        pre.toUTF8.size + needle.toUTF8.size + post.toUTF8.size := by
      rw [hutf, ByteArray.size_append, ByteArray.size_append]
    have hnotgt : ¬ (needle.toUTF8.size > (pre ++ needle ++ post).toUTF8.size) := by omega
    simp only [Id.run, pure, bind, hneB, Bool.false_eq_true, ↓reduceIte, hnotgt, range_forIn_eq_range']
    have hsome :
        (forIn (m := Id)
          (List.range' 0 ((pre ++ needle ++ post).toUTF8.size - needle.toUTF8.size + 1))
          ((none : Option Bool), ())
          (fun j _ =>
            if Fast.sameAt (pre ++ needle ++ post).toUTF8 j needle.toUTF8 0 needle.toUTF8.size = true then
              ForInStep.done (some true, ())
            else ForInStep.yield (none, ())) : Option Bool × Unit).1 = some true := by
      apply list_forIn_early_true _ _ pre.toUTF8.size
      · rw [List.mem_range']
        exact ⟨pre.toUTF8.size, by omega, by omega⟩
      · apply fast_sameAt_true_of_eq
        · omega
        · intro k hk
          rw [hutf]
          have hlt1 : pre.toUTF8.size + k < (pre.toUTF8 ++ needle.toUTF8).size := by
            rw [ByteArray.size_append]; omega
          have hlt2 : pre.toUTF8.size + k < (pre.toUTF8 ++ needle.toUTF8 ++ post.toUTF8).size := by
            rw [ByteArray.size_append]; omega
          rw [getElem!_pos (pre.toUTF8 ++ needle.toUTF8 ++ post.toUTF8) (pre.toUTF8.size + k) hlt2,
              getElem!_pos needle.toUTF8 k hk]
          rw [ByteArray.getElem_append_left hlt1,
              ByteArray.getElem_append_right (Nat.le_add_right pre.toUTF8.size k)]
          simp [Nat.add_sub_cancel_left]
    rw [hsome]

/-- Every Metal MSL kernel emitted by `emitMetalShader` is non-empty. -/
theorem emitMetalShader_nonempty (op : GpuOpKind) :
    (emitMetalShader op).utf8ByteSize > 0 := by
  unfold emitMetalShader metalKernelSignature
  simp only [String.utf8ByteSize_append]
  have hkv : ("kernel void ").utf8ByteSize > 0 := by decide
  omega

/-- Every CUDA PTX kernel emitted by `emitCudaPtx` is non-empty. -/
theorem emitCudaPtx_nonempty (op : GpuOpKind) :
    (emitCudaPtx op).utf8ByteSize > 0 := by
  unfold emitCudaPtx cudaPtxSignature
  simp only [String.utf8ByteSize_append]
  have hve : (".visible .entry ").utf8ByteSize > 0 := by decide
  omega

/-- Every emitted Metal MSL shader contains its exact `kernel void <entryPointName>` entry point. -/
theorem emitMetalShader_has_entry_point (op : GpuOpKind) :
    containsSubstr (emitMetalShader op) ("kernel void " ++ op.entryPointName) = true := by
  have h : emitMetalShader op =
      metalPrelude ++ ("kernel void " ++ op.entryPointName) ++
      (metalKernelParams op ++ metalBoundsGuard ++ metalKernelBody op) := by
    simp [emitMetalShader, metalKernelSignature, String.append_assoc]
  rw [h]
  exact containsSubstr_of_decomp _ _ _

/-- Every emitted Metal MSL shader contains the Metal prelude and thread bounds guard. -/
theorem emitMetalShader_has_prelude_and_guard (op : GpuOpKind) :
    containsSubstr (emitMetalShader op) metalPrelude = true ∧
    containsSubstr (emitMetalShader op) metalBoundsGuard = true := by
  constructor
  · have h : emitMetalShader op = "" ++ metalPrelude ++ (metalKernelSignature op ++ metalBoundsGuard ++ metalKernelBody op) := by
      simp [emitMetalShader, String.append_assoc]
    rw [h]; exact containsSubstr_of_decomp _ _ _
  · have h : emitMetalShader op = (metalPrelude ++ metalKernelSignature op) ++ metalBoundsGuard ++ metalKernelBody op := by
      simp [emitMetalShader, String.append_assoc]
    rw [h]; exact containsSubstr_of_decomp _ _ _

/-- Every emitted CUDA PTX kernel contains its exact `.visible .entry <entryPointName>` entry point. -/
theorem emitCudaPtx_has_entry_point (op : GpuOpKind) :
    containsSubstr (emitCudaPtx op) (".visible .entry " ++ op.entryPointName) = true := by
  have h : emitCudaPtx op =
      cudaPtxPrelude ++ (".visible .entry " ++ op.entryPointName) ++
      (cudaPtxParams op ++ cudaPtxThreadIndexGuard ++ cudaPtxKernelBody op) := by
    simp [emitCudaPtx, cudaPtxSignature, String.append_assoc]
  rw [h]
  exact containsSubstr_of_decomp _ _ _

/-- Every emitted CUDA PTX kernel contains the PTX 8.0 header and thread-index bounds guard. -/
theorem emitCudaPtx_has_header_and_guard (op : GpuOpKind) :
    containsSubstr (emitCudaPtx op) cudaPtxPrelude = true ∧
    containsSubstr (emitCudaPtx op) cudaPtxThreadIndexGuard = true := by
  constructor
  · have h : emitCudaPtx op = "" ++ cudaPtxPrelude ++ (cudaPtxSignature op ++ cudaPtxThreadIndexGuard ++ cudaPtxKernelBody op) := by
      simp [emitCudaPtx, String.append_assoc]
    rw [h]; exact containsSubstr_of_decomp _ _ _
  · have h : emitCudaPtx op = (cudaPtxPrelude ++ cudaPtxSignature op) ++ cudaPtxThreadIndexGuard ++ cudaPtxKernelBody op := by
      simp [emitCudaPtx, String.append_assoc]
    rw [h]; exact containsSubstr_of_decomp _ _ _

-- ============================================================================
-- Section 3: Batch Partitioning & Reassembly Exact Equivalence
-- ============================================================================

private theorem partitionIndices_toList (n tileSize : Nat) (hn : n > 0) (ht : tileSize > 0) :
    (partitionIndices n tileSize).toList =
      (List.range' 0 ((n + tileSize - 1) / tileSize)).map (fun t =>
        let s := t * tileSize
        let e := if s + tileSize ≤ n then s + tileSize else n
        (⟨s, e⟩ : IndexTile)) := by
  unfold partitionIndices
  have hne : ((n == 0) || (tileSize == 0)) = false := by
    simp [beq_false_of_ne (by omega : n ≠ 0), beq_false_of_ne (by omega : tileSize ≠ 0)]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run, pure, bind, range_forIn_eq_range',
             Array.emptyWithCapacity_eq]
  rw [list_forIn_yield_eq_foldl]
  rw [list_foldl_push_toList]
  simp

/-- Every tile in `partitionIndices n tileSize` is non-empty, bounded by `n`, and has length ≤ `tileSize`. -/
theorem partitionIndices_tile_bounds (n tileSize t : Nat)
    (ht : t < (partitionIndices n tileSize).size) :
    let tile := (partitionIndices n tileSize)[t]!
    tile.start < tile.stop ∧ tile.stop ≤ n ∧ tile.stop - tile.start ≤ tileSize := by
  by_cases h0 : n = 0 ∨ tileSize = 0
  · rcases h0 with rfl | rfl <;> simp [partitionIndices] at ht
  · have hn : n > 0 := by omega
    have hts : tileSize > 0 := by omega
    have hlist := partitionIndices_toList n tileSize hn hts
    have hsize : (partitionIndices n tileSize).size = (n + tileSize - 1) / tileSize := by
      rw [← Array.length_toList, hlist, List.length_map, List.length_range']
    have hget : (partitionIndices n tileSize)[t]! =
        ⟨t * tileSize, if t * tileSize + tileSize ≤ n then t * tileSize + tileSize else n⟩ := by
      rw [getElem!_pos (partitionIndices n tileSize) t ht]
      change (partitionIndices n tileSize).toList[t]'(by simpa using ht) = _
      simp [hlist]
    rw [hget]
    dsimp only
    have hstart_lt : t * tileSize < n := by
      have hle1 : t + 1 ≤ (n + tileSize - 1) / tileSize := by omega
      have hmul : (t + 1) * tileSize ≤ ((n + tileSize - 1) / tileSize) * tileSize :=
        Nat.mul_le_mul_right tileSize hle1
      have hdiv : ((n + tileSize - 1) / tileSize) * tileSize ≤ n + tileSize - 1 := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (n + tileSize - 1) tileSize
      rw [Nat.succ_mul] at hmul
      omega
    split <;> omega

/-- Adjacent tiles in `partitionIndices n tileSize` are strictly contiguous (`tiles[t].stop = tiles[t+1].start`). -/
theorem partitionIndices_adjacent_contiguous (n tileSize t : Nat)
    (ht1 : t + 1 < (partitionIndices n tileSize).size) :
    (partitionIndices n tileSize)[t]!.stop = (partitionIndices n tileSize)[t + 1]!.start := by
  by_cases h0 : n = 0 ∨ tileSize = 0
  · rcases h0 with rfl | rfl <;> simp [partitionIndices] at ht1
  · have hn : n > 0 := by omega
    have hts : tileSize > 0 := by omega
    have hlist := partitionIndices_toList n tileSize hn hts
    have hsize : (partitionIndices n tileSize).size = (n + tileSize - 1) / tileSize := by
      rw [← Array.length_toList, hlist, List.length_map, List.length_range']
    have ht0 : t < (partitionIndices n tileSize).size := by omega
    have hget0 : (partitionIndices n tileSize)[t]! =
        ⟨t * tileSize, if t * tileSize + tileSize ≤ n then t * tileSize + tileSize else n⟩ := by
      rw [getElem!_pos (partitionIndices n tileSize) t ht0]
      change (partitionIndices n tileSize).toList[t]'(by simpa using ht0) = _
      simp [hlist]
    have hget1 : (partitionIndices n tileSize)[t + 1]! =
        ⟨(t + 1) * tileSize, if (t + 1) * tileSize + tileSize ≤ n then (t + 1) * tileSize + tileSize else n⟩ := by
      rw [getElem!_pos (partitionIndices n tileSize) (t + 1) ht1]
      change (partitionIndices n tileSize).toList[t + 1]'(by simpa using ht1) = _
      simp [hlist]
    rw [hget0, hget1]
    dsimp only
    have hle : (t + 1) * tileSize < n := by
      have hle2 : t + 2 ≤ (n + tileSize - 1) / tileSize := by omega
      have hmul : (t + 2) * tileSize ≤ ((n + tileSize - 1) / tileSize) * tileSize :=
        Nat.mul_le_mul_right tileSize hle2
      have hdiv : ((n + tileSize - 1) / tileSize) * tileSize ≤ n + tileSize - 1 := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (n + tileSize - 1) tileSize
      have hmul2 : (t + 2) * tileSize = (t + 1) * tileSize + tileSize := by
        rw [Nat.succ_mul]
      omega
    have hcond : t * tileSize + tileSize ≤ n := by
      rw [Nat.succ_mul] at hle; omega
    simp [hcond, Nat.succ_mul]

private theorem tile_extract_toList {α : Type} [Inhabited α] (items : Array α) (s len : Nat) :
    ((List.range' 0 len).foldl (fun (c : Array α) k => c.push items[s + k]!) #[]).toList =
      (List.range' s len).map (fun j => items[j]!) := by
  rw [list_foldl_push_toList]
  simp only [List.nil_append]
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

private theorem chunked_flatten_eq_self {α : Type} [Inhabited α]
    (items : Array α) (tileSize : Nat) (ht : tileSize > 0) :
    ((List.range' 0 (partitionIndices items.size tileSize).size).foldl
      (fun (out : Array (Array α)) ti =>
        out.push ((List.range' 0 ((partitionIndices items.size tileSize)[ti]!.stop -
            (partitionIndices items.size tileSize)[ti]!.start)).foldl
          (fun (c : Array α) k => c.push items[(partitionIndices items.size tileSize)[ti]!.start + k]!) #[]))
      #[]).toList.flatMap Array.toList = items.toList := by
  by_cases hn0 : items.size = 0
  · have hempty : items = #[] := Array.eq_empty_of_size_eq_zero hn0
    subst hempty
    simp [partitionIndices]
  · have hn : items.size > 0 := by omega
    rw [list_foldl_push_toList]
    simp only [List.nil_append, List.flatMap_map]
    simp only [tile_extract_toList]
    have htiles := partitionIndices_toList items.size tileSize hn ht
    have htmap : (List.range' 0 (partitionIndices items.size tileSize).size).map
        (fun ti => (partitionIndices items.size tileSize)[ti]!) =
        (partitionIndices items.size tileSize).toList :=
      list_range'_map_getBang (partitionIndices items.size tileSize)
    have hre : (List.range' 0 (partitionIndices items.size tileSize).size).flatMap
        (fun ti => (List.range' (partitionIndices items.size tileSize)[ti]!.start
          ((partitionIndices items.size tileSize)[ti]!.stop - (partitionIndices items.size tileSize)[ti]!.start)).map
          (fun j => items[j]!)) =
        ((partitionIndices items.size tileSize).toList.flatMap
          (fun tile => List.range' tile.start (tile.stop - tile.start))).map (fun j => items[j]!) := by
      rw [← htmap, List.flatMap_map, List.map_flatMap]
    rw [hre, htiles, List.flatMap_map]
    dsimp only
    rw [flatten_tiles_eq_range']
    have hge := ceilDiv_mul_ge items.size tileSize ht
    have hsel : (if ((items.size + tileSize - 1) / tileSize) * tileSize ≤ items.size
        then ((items.size + tileSize - 1) / tileSize) * tileSize else items.size) = items.size := by
      split <;> omega
    rw [hsel, list_range'_map_getBang]

private theorem flatten_chunks_toList {β : Type} [Inhabited β] (rc : Array (Array β)) :
    ((List.range' 0 rc.size).foldl (fun (out : Array β) ti =>
      (List.range' 0 rc[ti]!.size).foldl (fun (o : Array β) k => o.push rc[ti]![k]!) out) #[]).toList =
    rc.toList.flatMap Array.toList := by
  rw [array_foldl_range'_getBang_eq_foldl rc (fun out ch =>
    (List.range' 0 ch.size).foldl (fun o k => o.push ch[k]!) out) #[]]
  rw [← Array.foldl_toList, list_foldl_array_append_toList]
  simp

private theorem map_chunks_flatMap_toList {α β : Type} [Inhabited α] [Inhabited β]
    (cs : Array (Array α)) (f : α → β) :
    ((List.range' 0 cs.size).foldl (fun (out : Array (Array β)) ti =>
      out.push ((List.range' 0 cs[ti]!.size).foldl (fun (m : Array β) i => m.push (f cs[ti]![i]!)) #[])) #[]).toList.flatMap Array.toList =
    (cs.toList.flatMap Array.toList).map f := by
  rw [list_foldl_push_toList]
  simp only [List.nil_append, List.flatMap_map]
  have hinner : ∀ (ti : Nat),
      ((List.range' 0 cs[ti]!.size).foldl (fun (m : Array β) i => m.push (f cs[ti]![i]!)) #[]).toList =
      (cs[ti]!.toList).map f := by
    intro ti
    rw [list_foldl_push_toList]
    simp only [List.nil_append]
    rw [list_range'_map_getBang_f, Array.toList_map]
  simp only [hinner]
  rw [List.map_flatMap]
  have hcs : (List.range' 0 cs.size).map (fun ti => cs[ti]!) = cs.toList :=
    list_range'_map_getBang cs
  rw [← hcs, List.flatMap_map]

private theorem chunked_map_flatten_eq_map {α β : Type} [Inhabited α] [Inhabited β]
    (items : Array α) (f : α → β) (tileSize : Nat) (ht : tileSize > 0) :
    let chunks := (List.range' 0 (partitionIndices items.size tileSize).size).foldl
      (fun (out : Array (Array α)) ti =>
        out.push ((List.range' 0 ((partitionIndices items.size tileSize)[ti]!.stop -
            (partitionIndices items.size tileSize)[ti]!.start)).foldl
          (fun (c : Array α) k => c.push items[(partitionIndices items.size tileSize)[ti]!.start + k]!) #[])) #[]
    let resChunks := (List.range' 0 chunks.size).foldl
      (fun (out : Array (Array β)) ti =>
        out.push ((List.range' 0 chunks[ti]!.size).foldl (fun (m : Array β) i => m.push (f chunks[ti]![i]!)) #[])) #[]
    ((List.range' 0 resChunks.size).foldl (fun (out : Array β) ti =>
      (List.range' 0 resChunks[ti]!.size).foldl (fun (o : Array β) k => o.push resChunks[ti]![k]!) out) #[]) =
    items.map f := by
  dsimp only
  apply Array.toList_inj.mp
  rw [flatten_chunks_toList, map_chunks_flatMap_toList, chunked_flatten_eq_self items tileSize ht,
      Array.toList_map]

/-- Splitting any `ByteArray` batch into tiles of size `tileSize > 0` and reassembling
yields the EXACT original array. -/
theorem chunkBatch_reassemble_id (items : Array ByteArray) (tileSize : Nat) (ht : tileSize > 0) :
    reassembleResults (chunkBatch items tileSize) = items := by
  unfold reassembleResults chunkBatch
  simp only [Id.run, pure, bind, range_forIn_eq_range', list_forIn_yield_eq_foldl,
             Array.emptyWithCapacity_eq]
  apply Array.toList_inj.mp
  rw [flatten_chunks_toList]
  exact chunked_flatten_eq_self items tileSize ht

/-- Tiled BLAKE2b-256 batch execution equals `msgs.map Blake2b.hash256` for ALL `tileSize > 0`. -/
theorem batchBlake2b_eq_map (msgs : Array ByteArray) (tileSize : Nat) (ht : tileSize > 0) :
    batchBlake2b msgs tileSize = msgs.map Blake2b.hash256 := by
  unfold batchBlake2b chunkBatch blake2bTile reassembleResults
  have hne : (tileSize == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run, pure, bind, range_forIn_eq_range',
             list_forIn_yield_eq_foldl, Array.emptyWithCapacity_eq]
  exact chunked_map_flatten_eq_map msgs Blake2b.hash256 tileSize ht

/-- Tiled Ed25519 ZIP-215 batch verification equals `items.map ed25519VerifySingle` for ALL `tileSize > 0`. -/
theorem batchEd25519_eq_map (items : Array Ed25519BatchItem) (tileSize : Nat) (ht : tileSize > 0) :
    batchEd25519 items tileSize = items.map ed25519VerifySingle := by
  unfold batchEd25519 chunkEd25519Batch ed25519Tile reassembleNatResults
  have hne : (tileSize == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run, pure, bind, range_forIn_eq_range',
             list_forIn_yield_eq_foldl, Array.emptyWithCapacity_eq]
  exact chunked_map_flatten_eq_map items ed25519VerifySingle tileSize ht

/-- Tiled BLS12-381 verification equals `items.map blsVerifySingle` for ALL `tileSize > 0`. -/
theorem batchBlsVerify_eq_map (items : Array BlsVerifyItem) (tileSize : Nat) (ht : tileSize > 0) :
    batchBlsVerify items tileSize = items.map blsVerifySingle := by
  unfold batchBlsVerify chunkBlsVerifyBatch blsVerifyTile reassembleBoolResults
  have hne : (tileSize == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run, pure, bind, range_forIn_eq_range',
             list_forIn_yield_eq_foldl, Array.emptyWithCapacity_eq]
  exact chunked_map_flatten_eq_map items blsVerifySingle tileSize ht

/-- Tiled ECMH batch accumulation equals sequential `items.foldl Ecmh.insert init` for ALL `tileSize > 0`. -/
theorem batchEcmh_eq_fold (init : Ecmh.Accumulator) (items : Array ByteArray) (tileSize : Nat)
    (ht : tileSize > 0) :
    batchEcmh init items tileSize = items.foldl Ecmh.insert init := by
  unfold batchEcmh chunkBatch ecmhHashTile reassembleRistretto
  have hne : (tileSize == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run, pure, bind, range_forIn_eq_range',
             list_forIn_yield_eq_foldl, Array.emptyWithCapacity_eq]
  have hpts := chunked_map_flatten_eq_map items Ecmh.Ristretto.hashToGroup tileSize ht
  dsimp only at hpts
  rw [hpts]
  rw [array_foldl_range'_getBang_eq_foldl (items.map Ecmh.Ristretto.hashToGroup)
    (fun (acc : Ecmh.Accumulator) (pt : Ecmh.Ristretto) => ⟨Ecmh.Ristretto.add acc.acc pt⟩) init]
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  rfl

/-- Tiled BLS12-381 G1 MSM equals sequential Jacobian scalar-mul fold for ALL `tileSize`. -/
theorem batchBlsG1Msm_eq_fold (items : Array BlsG1MsmItem) (tileSize : Nat) :
    batchBlsG1Msm items tileSize =
      items.foldl (fun acc it => Bls.G1.add acc (Bls.G1.scale (Bls.G1.ofAffine it.point) it.scalar))
        Bls.G1.infinity := by
  unfold batchBlsG1Msm
  simp only [Id.run, pure, bind, range_forIn_eq_range', list_forIn_yield_eq_foldl,
             Array.emptyWithCapacity_eq]
  by_cases hn0 : items.size = 0
  · have hempty : items = #[] := Array.eq_empty_of_size_eq_zero hn0
    subst hempty
    simp [partitionIndices]
  · have hn : items.size > 0 := by omega
    let effTile := if tileSize == 0 then (if items.size == 0 then 1 else items.size) else tileSize
    have heff : effTile > 0 := by
      dsimp only [effTile]
      by_cases ht0 : tileSize = 0
      · simp [ht0, beq_false_of_ne hn0]; exact hn
      · simp [beq_false_of_ne ht0]; omega
    let f : BlsG1MsmItem → Bls.G1 := fun it => Bls.G1.scale (Bls.G1.ofAffine it.point) it.scalar
    let tiles := partitionIndices items.size effTile
    let scaledChunks := (List.range' 0 tiles.size).foldl (fun (out : Array (Array Bls.G1)) ti =>
      let tile := tiles[ti]!
      let len := tile.stop - tile.start
      let chunk := (List.range' 0 len).foldl (fun (c : Array Bls.G1) k => c.push (f items[tile.start + k]!)) #[]
      out.push chunk) #[]
    change (List.range' 0 scaledChunks.size).foldl
        (fun acc ti => (List.range' 0 scaledChunks[ti]!.size).foldl
          (fun a k => Bls.G1.add a scaledChunks[ti]![k]!) acc) Bls.G1.infinity =
      items.foldl (fun acc it => Bls.G1.add acc (f it)) Bls.G1.infinity
    have houter : (List.range' 0 scaledChunks.size).foldl
        (fun acc ti => (List.range' 0 scaledChunks[ti]!.size).foldl
          (fun a k => Bls.G1.add a scaledChunks[ti]![k]!) acc) Bls.G1.infinity =
        (scaledChunks.toList.flatMap Array.toList).foldl Bls.G1.add Bls.G1.infinity := by
      rw [array_foldl_range'_getBang_eq_foldl scaledChunks
        (fun acc ch => (List.range' 0 ch.size).foldl (fun a k => Bls.G1.add a ch[k]!) acc) Bls.G1.infinity]
      rw [← Array.foldl_toList]
      suffices h : ∀ (cs : List (Array Bls.G1)) (a0 : Bls.G1),
          cs.foldl (fun acc ch => (List.range' 0 ch.size).foldl (fun a k => Bls.G1.add a ch[k]!) acc) a0 =
          (cs.flatMap Array.toList).foldl Bls.G1.add a0 from h scaledChunks.toList Bls.G1.infinity
      intro cs
      induction cs with
      | nil => intro a0; rfl
      | cons c tl ih =>
        intro a0
        simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append]
        rw [ih, array_foldl_range'_getBang_eq_foldl, ← Array.foldl_toList]
    rw [houter]
    have hsc : scaledChunks.toList.flatMap Array.toList = items.toList.map f := by
      dsimp only [scaledChunks]
      rw [list_foldl_push_toList]
      simp only [List.nil_append, List.flatMap_map]
      have hinner : ∀ (ti : Nat),
          ((List.range' 0 (tiles[ti]!.stop - tiles[ti]!.start)).foldl
            (fun (c : Array Bls.G1) k => c.push (f items[tiles[ti]!.start + k]!)) #[]).toList =
          (List.range' tiles[ti]!.start (tiles[ti]!.stop - tiles[ti]!.start)).map (fun j => f items[j]!) := by
        intro ti
        rw [list_foldl_push_toList]
        simp only [List.nil_append]
        apply List.ext_getElem <;> simp
      simp only [hinner]
      have htmap : (List.range' 0 tiles.size).map (fun ti => tiles[ti]!) = tiles.toList :=
        list_range'_map_getBang tiles
      have hre : (List.range' 0 tiles.size).flatMap
          (fun ti => (List.range' tiles[ti]!.start (tiles[ti]!.stop - tiles[ti]!.start)).map (fun j => f items[j]!)) =
          (tiles.toList.flatMap (fun tile => List.range' tile.start (tile.stop - tile.start))).map
            (fun j => f items[j]!) := by
        rw [← htmap, List.flatMap_map, List.map_flatMap]
      rw [hre, partitionIndices_toList items.size effTile hn heff, List.flatMap_map]
      dsimp only
      rw [flatten_tiles_eq_range']
      have hge := ceilDiv_mul_ge items.size effTile heff
      have hsel : (if ((items.size + effTile - 1) / effTile) * effTile ≤ items.size
          then ((items.size + effTile - 1) / effTile) * effTile else items.size) = items.size := by
        split <;> omega
      rw [hsel, list_range'_map_getBang_f, Array.toList_map]
    rw [hsc, List.foldl_map, Array.foldl_toList]

-- ============================================================================
-- Section 4: Cross-Check Safety & Automatic GPU Demotion Soundness
-- ============================================================================

private def crossCheckStep {α : Type} [Inhabited α] [BEq α]
    (a b : Array α) (i : Nat) (s : Nat × Nat × Option Nat) : Nat × Nat × Option Nat :=
  if (a[i]! == b[i]!) = true then (s.1 + 1, s.2.1, s.2.2)
  else (s.1, s.2.1 + 1, if s.2.2.isNone then some i else s.2.2)

private theorem crossCheck_forIn_eq_foldl {α : Type} [Inhabited α] [BEq α]
    (a b : Array α) (n : Nat) :
    (forIn (m := Id) (List.range' 0 n) ((0, 0, (none : Option Nat)) : Nat × Nat × Option Nat)
      (fun i s =>
        if (a[i]! == b[i]!) = true then
          ForInStep.yield (s.1 + 1, s.2.1, s.2.2)
        else if s.2.2.isNone = true then
          ForInStep.yield (s.1, s.2.1 + 1, some i)
        else
          ForInStep.yield (s.1, s.2.1 + 1, s.2.2)) : Nat × Nat × Option Nat) =
    (List.range' 0 n).foldl (fun s i => crossCheckStep a b i s) (0, 0, none) := by
  apply list_forIn_congr_yield
  intro i s
  unfold crossCheckStep
  split
  · rfl
  · split <;> rfl

private theorem crossCheck_foldl_props {α : Type} [Inhabited α] [BEq α] [LawfulBEq α]
    (a b : Array α) :
    let minLen := if a.size ≤ b.size then a.size else b.size
    let st := (List.range' 0 minLen).foldl (fun s i => crossCheckStep a b i s) (0, 0, none)
    st.1 + st.2.1 = minLen ∧
    (st.2.1 = 0 ↔ ∀ i, i < minLen → a[i]! = b[i]!) := by
  suffices h : ∀ (k : Nat), k ≤ (if a.size ≤ b.size then a.size else b.size) →
      let st := (List.range' 0 k).foldl (fun s i => crossCheckStep a b i s) (0, 0, none)
      st.1 + st.2.1 = k ∧ (st.2.1 = 0 ↔ ∀ i, i < k → a[i]! = b[i]!) by
    exact h _ (Nat.le_refl _)
  intro k hk
  induction k with
  | zero =>
    constructor
    · rfl
    · constructor
      · intro _ i hi; omega
      · intro _; rfl
  | succ k ih =>
    obtain ⟨hsum, hzero⟩ := ih (by omega)
    dsimp only at hsum hzero ⊢
    rw [list_range'_succ, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hprev : (List.range' 0 k).foldl (fun s i => crossCheckStep a b i s) (0, 0, none) = prev at hsum hzero ⊢
    unfold crossCheckStep
    by_cases heq : a[k]! = b[k]!
    · have hbeq : (a[k]! == b[k]!) = true := beq_iff_eq.mpr heq
      simp only [hbeq, ↓reduceIte]
      constructor
      · omega
      · constructor
        · intro hz i hi
          by_cases hik : i = k
          · subst hik; exact heq
          · exact hzero.mp hz i (by omega)
        · intro hall
          exact hzero.mpr (fun i hi => hall i (by omega))
    · have hbeq : (a[k]! == b[k]!) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      constructor
      · omega
      · constructor
        · intro hz; omega
        · intro hall; exact absurd (hall k (by omega)) heq

/-- Conservation: `matched + mismatched = totalChecked` for `crossCheckBytesBatch`. -/
theorem crossCheckBytesBatch_conservation (gpuOut cpuOut : Array ByteArray) :
    let r := crossCheckBytesBatch gpuOut cpuOut
    r.matched + r.mismatched = r.totalChecked := by
  unfold crossCheckBytesBatch
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  rw [crossCheck_forIn_eq_foldl]
  have ⟨hsum, _⟩ := crossCheck_foldl_props gpuOut cpuOut
  by_cases hsz : gpuOut.size = cpuOut.size
  · have hne : (gpuOut.size != cpuOut.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    simp only [hsz, Nat.le_refl, ↓reduceIte] at hsum ⊢
    exact hsum
  · have hne : (gpuOut.size != cpuOut.size) = true := by simp [hsz]
    simp only [hne, ↓reduceIte]
    cases ((List.range' 0 (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size)).foldl
      (fun s i => crossCheckStep gpuOut cpuOut i s) (0, 0, none)).2.2.isNone <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;>
      (by_cases hle : gpuOut.size ≤ cpuOut.size
       · have hge : ¬ (gpuOut.size ≥ cpuOut.size) := by omega
         simp only [hle, hge, ↓reduceIte] at hsum ⊢; omega
       · have hge : gpuOut.size ≥ cpuOut.size := by omega
         simp only [hle, hge, ↓reduceIte] at hsum ⊢; omega)

/-- Exact equivalence: `crossCheckBytesBatch` reports 0 mismatches iff `gpuOut = cpuOut`. -/
theorem crossCheckBytesBatch_zero_mismatch_iff_eq (gpuOut cpuOut : Array ByteArray) :
    (crossCheckBytesBatch gpuOut cpuOut).mismatched = 0 ↔ gpuOut = cpuOut := by
  unfold crossCheckBytesBatch
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  rw [crossCheck_forIn_eq_foldl]
  have ⟨_, hzero⟩ := crossCheck_foldl_props gpuOut cpuOut
  by_cases hsz : gpuOut.size = cpuOut.size
  · have hne : (gpuOut.size != cpuOut.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [hzero]
    have hmin : (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size) = gpuOut.size := by
      simp [hsz]
    rw [hmin]
    constructor
    · intro hall
      apply Array.ext hsz
      intro i hi1 hi2
      have h := hall i hi1
      rwa [getElem!_pos gpuOut i hi1, getElem!_pos cpuOut i hi2] at h
    · intro heq; subst heq; intro i _; rfl
  · have hne : (gpuOut.size != cpuOut.size) = true := by simp [hsz]
    simp only [hne, ↓reduceIte]
    constructor
    · intro hz
      have hmax : (if gpuOut.size ≥ cpuOut.size then gpuOut.size else cpuOut.size) >
          (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size) := by
        split <;> split <;> omega
      cases hfm : ((List.range' 0 (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size)).foldl
        (fun s i => crossCheckStep gpuOut cpuOut i s) (0, 0, none)).2.2.isNone <;>
        simp only [hfm, ↓reduceIte, Bool.false_eq_true] at hz <;> omega
    · intro heq; subst heq; exact absurd rfl hsz

/-- Conservation: `matched + mismatched = totalChecked` for `crossCheckNatBatch`. -/
theorem crossCheckNatBatch_conservation (gpuOut cpuOut : Array Nat) :
    let r := crossCheckNatBatch gpuOut cpuOut
    r.matched + r.mismatched = r.totalChecked := by
  unfold crossCheckNatBatch
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  rw [crossCheck_forIn_eq_foldl]
  have ⟨hsum, _⟩ := crossCheck_foldl_props gpuOut cpuOut
  by_cases hsz : gpuOut.size = cpuOut.size
  · have hne : (gpuOut.size != cpuOut.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    simp only [hsz, Nat.le_refl, ↓reduceIte] at hsum ⊢
    exact hsum
  · have hne : (gpuOut.size != cpuOut.size) = true := by simp [hsz]
    simp only [hne, ↓reduceIte]
    cases ((List.range' 0 (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size)).foldl
      (fun s i => crossCheckStep gpuOut cpuOut i s) (0, 0, none)).2.2.isNone <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;>
      (by_cases hle : gpuOut.size ≤ cpuOut.size
       · have hge : ¬ (gpuOut.size ≥ cpuOut.size) := by omega
         simp only [hle, hge, ↓reduceIte] at hsum ⊢; omega
       · have hge : gpuOut.size ≥ cpuOut.size := by omega
         simp only [hle, hge, ↓reduceIte] at hsum ⊢; omega)

/-- Exact equivalence: `crossCheckNatBatch` reports 0 mismatches iff `gpuOut = cpuOut`. -/
theorem crossCheckNatBatch_zero_mismatch_iff_eq (gpuOut cpuOut : Array Nat) :
    (crossCheckNatBatch gpuOut cpuOut).mismatched = 0 ↔ gpuOut = cpuOut := by
  unfold crossCheckNatBatch
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  rw [crossCheck_forIn_eq_foldl]
  have ⟨_, hzero⟩ := crossCheck_foldl_props gpuOut cpuOut
  by_cases hsz : gpuOut.size = cpuOut.size
  · have hne : (gpuOut.size != cpuOut.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [hzero]
    have hmin : (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size) = gpuOut.size := by
      simp [hsz]
    rw [hmin]
    constructor
    · intro hall
      apply Array.ext hsz
      intro i hi1 hi2
      have h := hall i hi1
      rwa [getElem!_pos gpuOut i hi1, getElem!_pos cpuOut i hi2] at h
    · intro heq; subst heq; intro i _; rfl
  · have hne : (gpuOut.size != cpuOut.size) = true := by simp [hsz]
    simp only [hne, ↓reduceIte]
    constructor
    · intro hz
      have hmax : (if gpuOut.size ≥ cpuOut.size then gpuOut.size else cpuOut.size) >
          (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size) := by
        split <;> split <;> omega
      cases hfm : ((List.range' 0 (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size)).foldl
        (fun s i => crossCheckStep gpuOut cpuOut i s) (0, 0, none)).2.2.isNone <;>
        simp only [hfm, ↓reduceIte, Bool.false_eq_true] at hz <;> omega
    · intro heq; subst heq; exact absurd rfl hsz

/-- Exact equivalence: `crossCheckBoolBatch` reports 0 mismatches iff `gpuOut = cpuOut`. -/
theorem crossCheckBoolBatch_zero_mismatch_iff_eq (gpuOut cpuOut : Array Bool) :
    (crossCheckBoolBatch gpuOut cpuOut).mismatched = 0 ↔ gpuOut = cpuOut := by
  unfold crossCheckBoolBatch
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  rw [crossCheck_forIn_eq_foldl]
  have ⟨_, hzero⟩ := crossCheck_foldl_props gpuOut cpuOut
  by_cases hsz : gpuOut.size = cpuOut.size
  · have hne : (gpuOut.size != cpuOut.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [hzero]
    have hmin : (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size) = gpuOut.size := by
      simp [hsz]
    rw [hmin]
    constructor
    · intro hall
      apply Array.ext hsz
      intro i hi1 hi2
      have h := hall i hi1
      rwa [getElem!_pos gpuOut i hi1, getElem!_pos cpuOut i hi2] at h
    · intro heq; subst heq; intro i _; rfl
  · have hne : (gpuOut.size != cpuOut.size) = true := by simp [hsz]
    simp only [hne, ↓reduceIte]
    constructor
    · intro hz
      have hmax : (if gpuOut.size ≥ cpuOut.size then gpuOut.size else cpuOut.size) >
          (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size) := by
        split <;> split <;> omega
      cases hfm : ((List.range' 0 (if gpuOut.size ≤ cpuOut.size then gpuOut.size else cpuOut.size)).foldl
        (fun s i => crossCheckStep gpuOut cpuOut i s) (0, 0, none)).2.2.isNone <;>
        simp only [hfm, ↓reduceIte, Bool.false_eq_true] at hz <;> omega
    · intro heq; subst heq; exact absurd rfl hsz

/-- Auto-demotion safety: ANY mismatch in `CheckReport` permanently demotes the engine
to `.cpuFallback`, marks `op` failed in `cal`, and causes ALL future `select` calls
across EVERY operation and batch size to return `.cpuFallback`. -/
theorem autoDemote_on_mismatch (st : GpuEngineState) (op : GpuOpKind) (report : CheckReport)
    (hmis : report.mismatched > 0) :
    let st' := st.applyCrossCheck op report
    st'.device.demoted = true ∧
    st'.device.backend = .cpuFallback ∧
    (st'.cal.getOp op).selfCheckPassed = false ∧
    (∀ op' batchSize, st'.select op' batchSize = .cpuFallback) := by
  unfold GpuEngineState.applyCrossCheck
  simp only [hmis, ↓reduceIte]
  refine ⟨trivial, trivial, calibrationTable_dropFailedOp_selfCheck_false st.cal op, ?_⟩
  intro op' batchSize
  exact selectBackend_demoted_eq_cpuFallback st.mode _ _ op' batchSize rfl

/-- Unconditional output integrity: `runBlake2bChecked` ALWAYS returns the exact reference
`msgs.map Blake2b.hash256` output, even when an adversarial GPU candidate is supplied. -/
theorem runBlake2bChecked_always_eq_cpu_map (st : GpuEngineState)
    (msgs gpuCandidate : Array ByteArray) :
    (st.runBlake2bChecked msgs gpuCandidate).2.1 = msgs.map Blake2b.hash256 := by
  unfold GpuEngineState.runBlake2bChecked
  let entry := st.cal.getOp .blake2bBatch
  let tile := if entry.tileSize == 0 then GpuOpKind.blake2bBatch.defaultTileSize else entry.tileSize
  have htile : tile > 0 := by
    dsimp only [tile]
    by_cases hz : entry.tileSize = 0
    · simp [hz, GpuOpKind.defaultTileSize]
    · simp [beq_false_of_ne hz]; omega
  have hmap : batchBlake2b msgs tile = msgs.map Blake2b.hash256 :=
    batchBlake2b_eq_map msgs tile htile
  cases st.mode <;> dsimp only <;> first | exact hmap | (split <;> exact hmap)

/-- Unconditional output integrity: `runEd25519Checked` ALWAYS returns the exact reference
`items.map ed25519VerifySingle` verdicts, even when an adversarial GPU candidate is supplied. -/
theorem runEd25519Checked_always_eq_cpu_map (st : GpuEngineState)
    (items : Array Ed25519BatchItem) (gpuCandidate : Array Nat) :
    (st.runEd25519Checked items gpuCandidate).2.1 = items.map ed25519VerifySingle := by
  unfold GpuEngineState.runEd25519Checked
  let entry := st.cal.getOp .ed25519VerifyBatch
  let tile := if entry.tileSize == 0 then GpuOpKind.ed25519VerifyBatch.defaultTileSize else entry.tileSize
  have htile : tile > 0 := by
    dsimp only [tile]
    by_cases hz : entry.tileSize = 0
    · simp [hz, GpuOpKind.defaultTileSize]
    · simp [beq_false_of_ne hz]; omega
  have hmap : batchEd25519 items tile = items.map ed25519VerifySingle :=
    batchEd25519_eq_map items tile htile
  cases st.mode <;> dsimp only <;> first | exact hmap | (split <;> exact hmap)

-- ============================================================================
-- Section 5: `Sui.ShadowDiff` — Wire Comparators & `compareResponses` Soundness
-- ============================================================================

theorem rpcProtocol_eq_iff (a b : RpcProtocol) : RpcProtocol.eq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [RpcProtocol.eq, RpcProtocol.toNat]

theorem diffKind_eq_iff (a b : DiffKind) : DiffKind.eq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [DiffKind.eq, DiffKind.toNat]

theorem cutoverVerdict_eq_iff (a b : CutoverVerdict) : CutoverVerdict.eq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [CutoverVerdict.eq, CutoverVerdict.toNat]

theorem protoFieldEq_iff_eq (a b : ProtoField) : protoFieldEq a b = true ↔ a = b := by
  cases a with | mk n1 w1 v1 b1 =>
  cases b with | mk n2 w2 v2 b2 =>
  unfold protoFieldEq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
  · intro h; cases h; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

private def headersEqStep (a b : Array RpcHeader) (i : Nat) (eq : Bool) : Bool :=
  if (a[i]!.name != b[i]!.name || a[i]!.value != b[i]!.value) = true then false else eq

private theorem headersEq_foldl_iff (a b : Array RpcHeader) :
    (List.range' 0 a.size).foldl (fun eq i => headersEqStep a b i eq) true = true ↔
      ∀ i, i < a.size → a[i]! = b[i]! := by
  suffices h : ∀ (k : Nat), k ≤ a.size →
      ((List.range' 0 k).foldl (fun eq i => headersEqStep a b i eq) true = true ↔
        ∀ i, i < k → a[i]! = b[i]!) by
    exact h a.size (Nat.le_refl _)
  intro k hk
  induction k with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    have hprev := ih (by omega)
    rw [list_range'_succ, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hacc : (List.range' 0 k).foldl (fun eq i => headersEqStep a b i eq) true = acc at hprev ⊢
    unfold headersEqStep
    have hcond_iff : (a[k]!.name != b[k]!.name || a[k]!.value != b[k]!.value) = false ↔ a[k]! = b[k]! := by
      cases a[k]! with | mk na va =>
      cases b[k]! with | mk nb vb =>
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; cases h; exact ⟨rfl, rfl⟩
    by_cases heqk : a[k]! = b[k]!
    · have hf := hcond_iff.mpr heqk
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [hprev]
      constructor
      · intro hall i hi
        by_cases hik : i = k
        · subst hik; exact heqk
        · exact hall i (by omega)
      · intro hall i hi; exact hall i (by omega)
    · have ht : (a[k]!.name != b[k]!.name || a[k]!.value != b[k]!.value) = true := by
        cases hc : (a[k]!.name != b[k]!.name || a[k]!.value != b[k]!.value)
        · exact absurd (hcond_iff.mp hc) heqk
        · rfl
      simp only [ht, ↓reduceIte]
      constructor
      · intro hf; cases hf
      · intro hall; exact absurd (hall k (by omega)) heqk

/-- `headersEq a b = true` iff `a = b`. -/
theorem headersEq_iff_eq (a b : Array RpcHeader) : headersEq a b = true ↔ a = b := by
  unfold headersEq
  by_cases hsz : a.size = b.size
  · have hne : (a.size != b.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run, pure, bind, range_forIn_eq_range']
    have hloop :
        (forIn (m := Id) (List.range' 0 a.size) true (fun i eq =>
          if (a[i]!.name != b[i]!.name || a[i]!.value != b[i]!.value) = true then
            ForInStep.yield false
          else
            ForInStep.yield eq) : Bool) =
        (List.range' 0 a.size).foldl (fun eq i => headersEqStep a b i eq) true := by
      apply list_forIn_congr_yield
      intro i eq; unfold headersEqStep; split <;> rfl
    rw [hloop, headersEq_foldl_iff]
    constructor
    · intro hall
      apply Array.ext hsz
      intro i hi1 hi2
      have h := hall i hi1
      rwa [getElem!_pos a i hi1, getElem!_pos b i hi2] at h
    · intro heq; subst heq; intro i _; rfl
  · have hne : (a.size != b.size) = true := by simp [hsz]
    simp only [hne, ↓reduceIte, Id.run, pure]
    constructor
    · intro hf; cases hf
    · intro heq; subst heq; exact absurd rfl hsz

theorem headersEq_refl (a : Array RpcHeader) : headersEq a a = true :=
  (headersEq_iff_eq a a).mpr rfl

theorem headersEq_symm (a b : Array RpcHeader) : headersEq a b = headersEq b a := by
  cases hab : headersEq a b
  · cases hba : headersEq b a
    · rfl
    · have h := (headersEq_iff_eq b a).mp hba
      subst h; rw [headersEq_refl] at hab; cases hab
  · have h := (headersEq_iff_eq a b).mp hab
    subst h; exact (headersEq_refl a).symm

private def firstDiffByteStep (a b : ByteArray) (i : Nat) (found : Option Nat) : Option Nat :=
  if (found.isNone && (a[i]! != b[i]!)) = true then some i else found

private theorem firstDiffByte_foldl_iff (a b : ByteArray) :
    let minLen := if a.size ≤ b.size then a.size else b.size
    (List.range' 0 minLen).foldl (fun found i => firstDiffByteStep a b i found) none = none ↔
      ∀ i, i < minLen → a[i]! = b[i]! := by
  suffices h : ∀ (k : Nat), k ≤ (if a.size ≤ b.size then a.size else b.size) →
      ((List.range' 0 k).foldl (fun found i => firstDiffByteStep a b i found) none = none ↔
        ∀ i, i < k → a[i]! = b[i]!) by
    exact h _ (Nat.le_refl _)
  intro k hk
  induction k with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    have hprev := ih (by omega)
    rw [list_range'_succ, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hp : (List.range' 0 k).foldl (fun found i => firstDiffByteStep a b i found) none = p at hprev ⊢
    unfold firstDiffByteStep
    cases p with
    | some idx =>
      simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro hall
        have hnone := hprev.mpr (fun i hi => hall i (by omega))
        cases hnone
    | none =>
      simp only [Option.isNone_none, Bool.true_and]
      by_cases heqk : a[k]! = b[k]!
      · have hne : (a[k]! != b[k]!) = false := by simp [heqk]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro _ i hi
          by_cases hik : i = k
          · subst hik; exact heqk
          · exact hprev.mp rfl i (by omega)
        · intro _; trivial
      · have hne : (a[k]! != b[k]!) = true := by simp [heqk]
        simp only [hne, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro hall; exact absurd (hall k (by omega)) heqk

/-- `firstDiffByteOffset a b = none` iff `a = b` byte-for-byte. -/
theorem firstDiffByteOffset_none_iff_eq (a b : ByteArray) :
    firstDiffByteOffset a b = none ↔ a = b := by
  unfold firstDiffByteOffset
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  have hloop :
      (forIn (m := Id) (List.range' 0 (if a.size ≤ b.size then a.size else b.size)) (none : Option Nat)
        (fun i found =>
          if (found.isNone && (a[i]! != b[i]!)) = true then ForInStep.yield (some i)
          else ForInStep.yield found) : Option Nat) =
      (List.range' 0 (if a.size ≤ b.size then a.size else b.size)).foldl
        (fun found i => firstDiffByteStep a b i found) none := by
    apply list_forIn_congr_yield
    intro i found; unfold firstDiffByteStep; split <;> rfl
  rw [hloop]
  have hl := firstDiffByte_foldl_iff a b
  dsimp only at hl
  generalize hres : (List.range' 0 (if a.size ≤ b.size then a.size else b.size)).foldl
    (fun found i => firstDiffByteStep a b i found) none = res at hl ⊢
  cases res with
  | some idx =>
    simp only [Option.isSome_some, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro heq; subst heq
      have hnone := hl.mpr (fun _ _ => rfl)
      cases hnone
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    by_cases hsz : a.size = b.size
    · have hne : (a.size != b.size) = false := by simp [hsz]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro _
        have hall := hl.mp rfl
        have hmin : (if a.size ≤ b.size then a.size else b.size) = a.size := by simp [hsz]
        rw [hmin] at hall
        apply Proofs.byteArray_ext
        apply Array.ext hsz
        intro i hi1 hi2
        have h := hall i hi1
        have hi1' : i < a.size := hi1
        have hi2' : i < b.size := hi2
        rwa [getElem!_pos a i hi1', getElem!_pos b i hi2'] at h
      · intro _; trivial
    · have hne : (a.size != b.size) = true := by simp [hsz]
      simp only [hne, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro heq; subst heq; exact absurd rfl hsz

private def compareProtoStep (a b : Array ProtoField) (i : Nat) (found : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if (found.isNone && !protoFieldEq a[i]! b[i]!) = true then some (i, a[i]!.number) else found

private theorem compareProto_foldl_iff (a b : Array ProtoField) :
    let minLen := if a.size ≤ b.size then a.size else b.size
    (List.range' 0 minLen).foldl (fun found i => compareProtoStep a b i found) none = none ↔
      ∀ i, i < minLen → a[i]! = b[i]! := by
  suffices h : ∀ (k : Nat), k ≤ (if a.size ≤ b.size then a.size else b.size) →
      ((List.range' 0 k).foldl (fun found i => compareProtoStep a b i found) none = none ↔
        ∀ i, i < k → a[i]! = b[i]!) by
    exact h _ (Nat.le_refl _)
  intro k hk
  induction k with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    have hprev := ih (by omega)
    rw [list_range'_succ, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hp : (List.range' 0 k).foldl (fun found i => compareProtoStep a b i found) none = p at hprev ⊢
    unfold compareProtoStep
    cases p with
    | some pair =>
      simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro hall
        have hnone := hprev.mpr (fun i hi => hall i (by omega))
        cases hnone
    | none =>
      simp only [Option.isNone_none, Bool.true_and]
      by_cases heqk : a[k]! = b[k]!
      · have hpeq : protoFieldEq a[k]! b[k]! = true := (protoFieldEq_iff_eq _ _).mpr heqk
        simp only [hpeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro _ i hi
          by_cases hik : i = k
          · subst hik; exact heqk
          · exact hprev.mp rfl i (by omega)
        · intro _; trivial
      · have hpeq : protoFieldEq a[k]! b[k]! = false := by
          cases hc : protoFieldEq a[k]! b[k]!
          · rfl
          · exact absurd ((protoFieldEq_iff_eq _ _).mp hc) heqk
        simp only [hpeq, Bool.not_false, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro hall; exact absurd (hall k (by omega)) heqk

/-- `compareProtoFields a b = none` iff `a = b` field-for-field. -/
theorem compareProtoFields_none_iff_eq (a b : Array ProtoField) :
    compareProtoFields a b = none ↔ a = b := by
  unfold compareProtoFields
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  have hloop :
      (forIn (m := Id) (List.range' 0 (if a.size ≤ b.size then a.size else b.size)) (none : Option (Nat × Nat))
        (fun i found =>
          if (found.isNone && !protoFieldEq a[i]! b[i]!) = true then ForInStep.yield (some (i, a[i]!.number))
          else ForInStep.yield found) : Option (Nat × Nat)) =
      (List.range' 0 (if a.size ≤ b.size then a.size else b.size)).foldl
        (fun found i => compareProtoStep a b i found) none := by
    apply list_forIn_congr_yield
    intro i found; unfold compareProtoStep; split <;> rfl
  rw [hloop]
  have hl := compareProto_foldl_iff a b
  dsimp only at hl
  generalize hres : (List.range' 0 (if a.size ≤ b.size then a.size else b.size)).foldl
    (fun found i => compareProtoStep a b i found) none = res at hl ⊢
  cases res with
  | some pair =>
    simp only [Option.isSome_some, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro heq; subst heq
      have hnone := hl.mpr (fun _ _ => rfl)
      cases hnone
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    by_cases hsz : a.size = b.size
    · have hne : (a.size != b.size) = false := by simp [hsz]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro _
        have hall := hl.mp rfl
        have hmin : (if a.size ≤ b.size then a.size else b.size) = a.size := by simp [hsz]
        rw [hmin] at hall
        apply Array.ext hsz
        intro i hi1 hi2
        have h := hall i hi1
        rwa [getElem!_pos a i hi1, getElem!_pos b i hi2] at h
      · intro _; trivial
    · have hne : (a.size != b.size) = true := by simp [hsz]
      simp only [hne, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro heq; subst heq; exact absurd rfl hsz

theorem compareProtoFields_refl (a : Array ProtoField) : compareProtoFields a a = none :=
  (compareProtoFields_none_iff_eq a a).mpr rfl

/-- Stripping an empty set of ignored Protobuf fields is the exact identity. -/
theorem stripIgnoredFields_empty (fs : Array ProtoField) :
    stripIgnoredFields fs #[] = fs := by
  unfold stripIgnoredFields natArrayContains
  simp only [Id.run, pure, bind, range_forIn_eq_range', Array.size_empty, List.range'_zero,
             Array.emptyWithCapacity_eq]
  have hnorm : ∀ (i : Nat) (out : Array ProtoField),
      (if (!(forIn (m := Id) ([] : List Nat) false fun j found =>
        if ((#[][j]! : Nat) == fs[i]!.number) = true then ForInStep.yield true else ForInStep.yield found)) = true then
        ForInStep.yield (out.push fs[i]!)
      else ForInStep.yield out) = ForInStep.yield (out.push fs[i]!) := by
    intro i out; rfl
  rw [list_forIn_congr_yield _ _ _ (fun i out => out.push fs[i]!) hnorm]
  apply Array.toList_inj.mp
  rw [list_foldl_push_toList]
  simp [list_range'_map_getBang]

/-- Reflexivity of `compareResponses`: comparing any non-error response with itself yields `.exactMatch`. -/
theorem compareResponses_refl (cfg : NormalizeConfig) (r : RpcResponse)
    (hok : r.transportOk = true) :
    (compareResponses cfg r r).kind = .exactMatch := by
  unfold compareResponses
  simp [hok, headersEq_refl]

/-- Exact characterization: `compareResponses` returns `.exactMatch` iff both responses
succeeded at transport, have identical status codes and body bytes, and (when `compareHeaders = true`)
identical headers. -/
theorem compareResponses_exactMatch_iff (cfg : NormalizeConfig) (p r : RpcResponse) :
    (compareResponses cfg p r).kind = .exactMatch ↔
      p.transportOk = true ∧ r.transportOk = true ∧
      p.statusCode = r.statusCode ∧ p.body = r.body ∧
      (cfg.compareHeaders = false ∨ p.headers = r.headers) := by
  unfold compareResponses
  cases hp : p.transportOk
  · simp
  · cases hr : r.transportOk
    · simp
    · by_cases hst : p.statusCode = r.statusCode
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hst, bne_self_eq_false]
        by_cases hcond : ((p.body == r.body) && (!cfg.compareHeaders || headersEq p.headers r.headers)) = true
        · simp only [hcond, ↓reduceIte, true_and]
          rw [Bool.and_eq_true] at hcond
          have hbody : p.body = r.body := beq_iff_eq.mp hcond.1
          have hhdr : cfg.compareHeaders = false ∨ p.headers = r.headers := by
            cases hc : cfg.compareHeaders
            · exact Or.inl rfl
            · simp only [hc, Bool.not_true, Bool.false_or] at hcond
              exact Or.inr ((headersEq_iff_eq _ _).mp hcond.2)
          exact ⟨fun _ => ⟨hbody, hhdr⟩, fun _ => trivial⟩
        · have hcondF : ((p.body == r.body) && (!cfg.compareHeaders || headersEq p.headers r.headers)) = false :=
            Bool.eq_false_iff.mpr hcond
          simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hex
            exfalso
            split at hex
            · cases hex
            · split at hex
              · cases hex
              · cases hpp : p.protocol <;> cases hrp : r.protocol <;> simp only [hpp, hrp] at hex
                · split at hex
                  · split at hex <;> cases hex
                  · cases hex
                · cases hex
                · cases hex
                · split at hex <;> cases hex
          · rintro ⟨_, _, _, hbody, hhdr⟩
            exfalso; apply hcond
            rw [Bool.and_eq_true]
            refine ⟨beq_iff_eq.mpr hbody, ?_⟩
            rcases hhdr with hc | hh
            · simp [hc]
            · simp [hh, headersEq_refl]
      · have hstB : (p.statusCode != r.statusCode) = true := by simp [hst]
        simp [hstB, hst]

/-- Symmetry of `compareResponses` on `.exactMatch`. -/
theorem compareResponses_exactMatch_symm (cfg : NormalizeConfig) (p r : RpcResponse) :
    (compareResponses cfg p r).kind = .exactMatch ↔
    (compareResponses cfg r p).kind = .exactMatch := by
  rw [compareResponses_exactMatch_iff, compareResponses_exactMatch_iff]
  constructor
  · rintro ⟨hp, hr, hs, hb, hh⟩
    exact ⟨hr, hp, hs.symm, hb.symm, hh.imp id Eq.symm⟩
  · rintro ⟨hr, hp, hs, hb, hh⟩
    exact ⟨hp, hr, hs.symm, hb.symm, hh.imp id Eq.symm⟩

private theorem compareResponses_not_statusMismatch_of_eq (cfg : NormalizeConfig) (a b : RpcResponse)
    (ha : a.transportOk = true) (hb : b.transportOk = true) (hs : a.statusCode = b.statusCode) :
    (compareResponses cfg a b).kind ≠ .statusMismatch := by
  unfold compareResponses
  simp only [ha, hb, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  intro h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases hap : a.protocol <;> cases hbp : b.protocol <;> simp only [hap, hbp] at h
        · split at h
          · split at h <;> cases h
          · cases h
        · cases h
        · cases h
        · split at h <;> cases h

/-- Symmetry of `compareResponses` on `.statusMismatch` when both transports succeed. -/
theorem compareResponses_statusMismatch_symm (cfg : NormalizeConfig) (p r : RpcResponse)
    (hp : p.transportOk = true) (hr : r.transportOk = true) :
    (compareResponses cfg p r).kind = .statusMismatch ↔
    (compareResponses cfg r p).kind = .statusMismatch := by
  by_cases hst : p.statusCode = r.statusCode
  · exact ⟨fun h => absurd h (compareResponses_not_statusMismatch_of_eq cfg p r hp hr hst),
           fun h => absurd h (compareResponses_not_statusMismatch_of_eq cfg r p hr hp hst.symm)⟩
  · have h1 : (p.statusCode != r.statusCode) = true := by simp [hst]
    have h2 : (r.statusCode != p.statusCode) = true := by simp [Ne.symm hst]
    unfold compareResponses
    simp only [hp, hr, h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Primary transport errors are NEVER masked as a match. -/
theorem compareResponses_primaryError_never_match (cfg : NormalizeConfig) (p r : RpcResponse)
    (herr : p.transportOk = false) :
    (compareResponses cfg p r).kind = .primaryError ∧
    (compareResponses cfg p r).kind.isMatch = false := by
  unfold compareResponses
  simp [herr, DiffKind.isMatch]

/-- Reference transport errors (when primary succeeded) are NEVER masked as a match. -/
theorem compareResponses_referenceError_never_match (cfg : NormalizeConfig) (p r : RpcResponse)
    (hp : p.transportOk = true) (herr : r.transportOk = false) :
    (compareResponses cfg p r).kind = .referenceError ∧
    (compareResponses cfg p r).kind.isMatch = false := by
  unfold compareResponses
  simp [hp, herr, DiffKind.isMatch]

-- ============================================================================
-- Section 6: `LatencyHist` Count Conservation & Percentile Monotonicity
-- ============================================================================

private theorem ite_lt_16 {c : Prop} [Decidable c] {a b : Nat} (ha : a < 16) (hb : b < 16) :
    (if c then a else b) < 16 := by
  split <;> assumption

theorem bucketIndex_lt_16 (latUs : UInt64) : bucketIndex latUs < numLatencyBuckets := by
  unfold bucketIndex numLatencyBuckets
  repeat apply ite_lt_16 (by decide)
  decide

private theorem bucketBound_ge_15 (k : Nat) (hk : k ≥ 15) : bucketBound k = 10000000 := by
  unfold bucketBound
  have h0 : (k == 0) = false := beq_false_of_ne (by omega)
  have h1 : (k == 1) = false := beq_false_of_ne (by omega)
  have h2 : (k == 2) = false := beq_false_of_ne (by omega)
  have h3 : (k == 3) = false := beq_false_of_ne (by omega)
  have h4 : (k == 4) = false := beq_false_of_ne (by omega)
  have h5 : (k == 5) = false := beq_false_of_ne (by omega)
  have h6 : (k == 6) = false := beq_false_of_ne (by omega)
  have h7 : (k == 7) = false := beq_false_of_ne (by omega)
  have h8 : (k == 8) = false := beq_false_of_ne (by omega)
  have h9 : (k == 9) = false := beq_false_of_ne (by omega)
  have h10 : (k == 10) = false := beq_false_of_ne (by omega)
  have h11 : (k == 11) = false := beq_false_of_ne (by omega)
  have h12 : (k == 12) = false := beq_false_of_ne (by omega)
  have h13 : (k == 13) = false := beq_false_of_ne (by omega)
  have h14 : (k == 14) = false := beq_false_of_ne (by omega)
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem bucketBound_step (k : Nat) : bucketBound k ≤ bucketBound (k + 1) := by
  by_cases hk : k < 15
  · match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => decide
  · rw [bucketBound_ge_15 k (by omega), bucketBound_ge_15 (k + 1) (by omega)]
    exact UInt64.le_refl _

theorem bucketBound_monotone {i j : Nat} (hle : i ≤ j) : bucketBound i ≤ bucketBound j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact UInt64.le_refl _
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; exact UInt64.le_refl _
    · exact UInt64.le_trans (ih (by omega)) (bucketBound_step j)

theorem bucketBound_le_max (i : Nat) : bucketBound i ≤ 10000000 := by
  by_cases hi : i < 15
  · have h := bucketBound_monotone (show i ≤ 15 by omega)
    rw [bucketBound_ge_15 15 (Nat.le_refl _)] at h
    exact h
  · rw [bucketBound_ge_15 i (by omega)]
    exact UInt64.le_refl _

/-- Inductive count-conservation invariant for `LatencyHist`. -/
def LatencyHistInv (h : LatencyHist) : Prop :=
  h.buckets.size = numLatencyBuckets ∧ h.bucketSum = h.totalCount

private theorem array_sum_set!_inc (arr : Array Nat) (idx : Nat) (hidx : idx < arr.size) :
    ((List.range' 0 arr.size).foldl (fun s i => s + (arr.set! idx (arr[idx]! + 1))[i]!) 0) =
      ((List.range' 0 arr.size).foldl (fun s i => s + arr[i]!) 0) + 1 := by
  suffices h : ∀ (k : Nat), k ≤ arr.size →
      ((List.range' 0 k).foldl (fun s i => s + (arr.set! idx (arr[idx]! + 1))[i]!) 0) =
      ((List.range' 0 k).foldl (fun s i => s + arr[i]!) 0) + (if idx < k then 1 else 0) by
    have hfull := h arr.size (Nat.le_refl _)
    simpa [hidx] using hfull
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [list_range'_succ, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (by omega)]
    have hklt : k < arr.size := by omega
    have hset_sz : (arr.set! idx (arr[idx]! + 1)).size = arr.size :=
      Array.size_set! arr idx (arr[idx]! + 1)
    by_cases heq : idx = k
    · subst heq
      have hget : (arr.set! idx (arr[idx]! + 1))[idx]! = arr[idx]! + 1 := by
        rw [getElem!_pos (arr.set! idx (arr[idx]! + 1)) idx (by rw [hset_sz]; exact hidx)]
        simp [Array.set!_eq_setIfInBounds, hidx]
      rw [hget]
      have h1 : ¬ (idx < idx) := by omega
      have h2 : idx < idx + 1 := by omega
      simp [h1, h2]; omega
    · have hget : (arr.set! idx (arr[idx]! + 1))[k]! = arr[k]! := by
        rw [getElem!_pos (arr.set! idx (arr[idx]! + 1)) k (by rw [hset_sz]; exact hklt),
            getElem!_pos arr k hklt]
        simp only [Array.set!_eq_setIfInBounds]
        exact Array.getElem_setIfInBounds_ne hklt heq
      rw [hget]
      have hiff : (idx < k + 1) ↔ (idx < k) := by omega
      by_cases hlt : idx < k
      · have hlt1 : idx < k + 1 := hiff.mpr hlt
        simp [hlt, hlt1]; omega
      · have hlt1 : ¬ (idx < k + 1) := fun h => hlt (hiff.mp h)
        simp [hlt, hlt1]

/-- `LatencyHist.empty` satisfies count conservation (`sum(buckets) = 0 = totalCount`). -/
theorem latencyHist_empty_inv : LatencyHistInv LatencyHist.empty := by
  constructor
  · rfl
  · unfold LatencyHist.bucketSum LatencyHist.empty numLatencyBuckets
    simp only [Id.run, pure, bind, range_forIn_eq_range', list_forIn_yield_eq_foldl]
    decide

/-- `LatencyHist.record` strictly preserves count conservation (`sum(buckets) = totalCount`). -/
theorem latencyHist_record_inv (h : LatencyHist) (latUs : UInt64)
    (hinv : LatencyHistInv h) :
    LatencyHistInv (h.record latUs) := by
  obtain ⟨hsz, hsum⟩ := hinv
  unfold LatencyHistInv LatencyHist.record LatencyHist.bucketSum
  have hidx : bucketIndex latUs < numLatencyBuckets := bucketIndex_lt_16 latUs
  have hsz_eq : (h.buckets.size == numLatencyBuckets) = true := beq_iff_eq.mpr hsz
  simp only [hsz_eq, ↓reduceIte, Array.size_set!, Id.run, pure, bind, range_forIn_eq_range',
             list_forIn_yield_eq_foldl]
  refine ⟨hsz, ?_⟩
  rw [array_sum_set!_inc h.buckets (bucketIndex latUs) (by omega)]
  unfold LatencyHist.bucketSum at hsum
  simp only [Id.run, pure, bind, range_forIn_eq_range', list_forIn_yield_eq_foldl] at hsum
  omega

private def rankStep (buckets : Array Nat) (t : Nat) (st : Nat × Nat × Bool) (i : Nat) : Nat × Nat × Bool :=
  let c := if i < buckets.size then buckets[i]! else 0
  let cum := st.1 + c
  if (!st.2.2 && decide (cum ≥ t)) = true then (cum, i, true) else (cum, st.2.1, st.2.2)

private theorem findBucketForRank_eq_foldl (buckets : Array Nat) (t : Nat) :
    findBucketForRank buckets t =
      ((List.range' 0 numLatencyBuckets).foldl (rankStep buckets t) (0, 15, false)).2.1 := by
  unfold findBucketForRank
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  have hloop :
      (forIn (m := Id) (List.range' 0 numLatencyBuckets) ((0, 15, false) : Nat × Nat × Bool)
        (fun i st =>
          let c := if i < buckets.size then buckets[i]! else 0
          let cum := st.1 + c
          if (!st.2.2 && decide (cum ≥ t)) = true then ForInStep.yield (cum, i, true)
          else ForInStep.yield (cum, st.2.1, st.2.2)) : Nat × Nat × Bool) =
      (List.range' 0 numLatencyBuckets).foldl (rankStep buckets t) (0, 15, false) := by
    apply list_forIn_congr_yield
    intro i st
    unfold rankStep
    dsimp only
    by_cases hlt : i < buckets.size
    · simp only [hlt, ↓reduceIte]; split <;> rfl
    · simp only [hlt, ↓reduceIte]; split <;> rfl
  rw [hloop]

/-- Lockstep monotonicity: a larger rank target selects a bucket index `≥` a smaller target. -/
theorem findBucketForRank_monotone (buckets : Array Nat) {t1 t2 : Nat} (hle : t1 ≤ t2) :
    findBucketForRank buckets t1 ≤ findBucketForRank buckets t2 := by
  rw [findBucketForRank_eq_foldl, findBucketForRank_eq_foldl]
  suffices h : ∀ (k : Nat), k ≤ numLatencyBuckets →
      let s1 := (List.range' 0 k).foldl (rankStep buckets t1) (0, 15, false)
      let s2 := (List.range' 0 k).foldl (rankStep buckets t2) (0, 15, false)
      s1.1 = s2.1 ∧ (s2.2.2 = true → s1.2.2 = true) ∧
      (s1.2.2 = true → s1.2.1 < k) ∧ (s2.2.2 = true → s2.2.1 < k) ∧
      (s2.2.2 = false → s2.2.1 = 15) ∧
      s1.2.1 ≤ s2.2.1 ∧ s1.2.1 ≤ 15 ∧ s2.2.1 ≤ 15 by
    exact (h numLatencyBuckets (Nat.le_refl _)).2.2.2.2.2.1
  intro k hk
  induction k with
  | zero =>
    exact ⟨rfl, fun h => h, (fun h => by cases h), (fun h => by cases h), (fun _ => rfl),
           Nat.le_refl 15, Nat.le_refl 15, Nat.le_refl 15⟩
  | succ k ih =>
    obtain ⟨hcum, hfimp, hlt1, hlt2, hdef2, hcle, hle15_1, hle15_2⟩ := ih (by omega)
    dsimp only at hcum hfimp hlt1 hlt2 hdef2 hcle hle15_1 hle15_2 ⊢
    rw [list_range'_succ, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hs1 : (List.range' 0 k).foldl (rankStep buckets t1) (0, 15, false) = s1 at hcum hfimp hlt1 hcle hle15_1 ⊢
    generalize hs2 : (List.range' 0 k).foldl (rankStep buckets t2) (0, 15, false) = s2 at hcum hfimp hlt2 hdef2 hcle hle15_2 ⊢
    unfold rankStep
    dsimp only
    rw [← hcum]
    generalize hcum' : s1.1 + (if k < buckets.size then buckets[k]! else 0) = cum'
    have hk15 : k ≤ 15 := by unfold numLatencyBuckets at hk; omega
    cases hf1 : s1.2.2 <;> cases hf2 : s2.2.2
    · have hs2eq : s2.2.1 = 15 := hdef2 hf2
      by_cases hg2 : cum' ≥ t2
      · have hg1 : cum' ≥ t1 := by omega
        simp only [Bool.not_false, Bool.true_and, decide_eq_true hg1, decide_eq_true hg2, ↓reduceIte]
        exact ⟨trivial, (fun _ => trivial), (fun _ => by omega), (fun _ => by omega), (fun h => by cases h),
               Nat.le_refl k, hk15, hk15⟩
      · by_cases hg1 : cum' ≥ t1
        · simp only [Bool.not_false, Bool.true_and, decide_eq_true hg1, decide_eq_false hg2,
                     ↓reduceIte, Bool.false_eq_true]
          exact ⟨trivial, (fun h => by cases h), (fun _ => by omega), (fun h => by cases h),
                 (fun _ => hs2eq), by omega, hk15, hle15_2⟩
        · simp only [Bool.not_false, Bool.true_and, decide_eq_false hg1, decide_eq_false hg2,
                     Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
                 (fun _ => hs2eq), hcle, hle15_1, hle15_2⟩
    · have := hfimp hf2; rw [hf1] at this; cases this
    · have hs1lt : s1.2.1 < k := hlt1 hf1
      have hs2eq : s2.2.1 = 15 := hdef2 hf2
      by_cases hg2 : cum' ≥ t2
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                   Bool.not_false, Bool.true_and, decide_eq_true hg2]
        exact ⟨trivial, (fun _ => trivial), (fun _ => by omega), (fun _ => by omega), (fun h => by cases h),
               by omega, hle15_1, hk15⟩
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                   Bool.not_false, Bool.true_and, decide_eq_false hg2]
        exact ⟨trivial, (fun h => by cases h), (fun _ => by omega), (fun h => by cases h),
               (fun _ => hs2eq), hcle, hle15_1, hle15_2⟩
    · have hs1lt : s1.2.1 < k := hlt1 hf1
      have hs2lt : s2.2.1 < k := hlt2 hf2
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, (fun _ => trivial), (fun _ => by omega), (fun _ => by omega), (fun h => by cases h),
             hcle, hle15_1, hle15_2⟩

/-- General percentile monotonicity: `p1 ≤ p2 → h.percentile p1 ≤ h.percentile p2`. -/
theorem latencyHist_percentile_monotone (h : LatencyHist) {p1 p2 : Nat} (hle : p1 ≤ p2) :
    h.percentile p1 ≤ h.percentile p2 := by
  unfold LatencyHist.percentile
  by_cases hz : h.totalCount = 0
  · simp [hz]
  · have hne : (h.totalCount == 0) = false := beq_false_of_ne hz
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    apply bucketBound_monotone
    apply findBucketForRank_monotone
    have hcp : (if p1 ≤ 100 then p1 else 100) ≤ (if p2 ≤ 100 then p2 else 100) := by
      split <;> split <;> omega
    have hmul : h.totalCount * (if p1 ≤ 100 then p1 else 100) + 99 ≤
        h.totalCount * (if p2 ≤ 100 then p2 else 100) + 99 := by
      have hm := Nat.mul_le_mul_left h.totalCount hcp
      omega
    exact Nat.div_le_div_right hmul

/-- Percentile ordering: `p50 ≤ p95 ≤ p99` unconditionally for EVERY `LatencyHist`. -/
theorem latencyHist_p50_le_p95_le_p99 (h : LatencyHist) :
    h.p50 ≤ h.p95 ∧ h.p95 ≤ h.p99 :=
  ⟨latencyHist_percentile_monotone h (by omega), latencyHist_percentile_monotone h (by omega)⟩

/-- Strict upper bound on any histogram percentile. -/
theorem latencyHist_percentile_bounded (h : LatencyHist) (p : Nat) :
    h.percentile p ≤ 10000000 := by
  unfold LatencyHist.percentile
  split
  · decide
  · exact bucketBound_le_max _

-- ============================================================================
-- Section 7: `ShadowStats` Conservation, `parityBps` & Cutover Gate Soundness
-- ============================================================================

/-- Exact accounting conservation invariant for `ShadowStats`. -/
def ShadowStatsConserved (s : ShadowStats) : Prop :=
  s.total = s.exactMatch + s.normalizedMatch + s.statusMismatch +
    s.bodyDivergence + s.primaryErrors + s.referenceErrors ∧
  LatencyHistInv s.primaryLatency ∧
  LatencyHistInv s.referenceLatency

/-- `ShadowStats.empty` is conserved. -/
theorem shadowStats_empty_conserved : ShadowStatsConserved ShadowStats.empty :=
  ⟨rfl, latencyHist_empty_inv, latencyHist_empty_inv⟩

/-- Exact conservation theorem: `recordDiff` preserves `total = exactMatch + normalizedMatch +
statusMismatch + bodyDivergence + primaryErrors + referenceErrors` AND latency histogram
bucket-count conservation across EVERY `DiffKind`. -/
theorem shadowStats_conservation (s : ShadowStats) (kind : DiffKind)
    (primaryLatUs refLatUs : UInt64)
    (hcons : ShadowStatsConserved s) :
    ShadowStatsConserved (s.recordDiff kind primaryLatUs refLatUs) := by
  obtain ⟨hsum, hp, hr⟩ := hcons
  have hp' := latencyHist_record_inv s.primaryLatency primaryLatUs hp
  have hr' := latencyHist_record_inv s.referenceLatency refLatUs hr
  cases kind <;> unfold ShadowStats.recordDiff <;> exact ⟨by dsimp only; omega, hp', hr'⟩

/-- `ShadowSession.recordPair` strictly preserves aggregate `ShadowStats` conservation. -/
theorem shadowSession_recordPair_preserves_conservation (sess : ShadowSession)
    (primary reference : RpcResponse)
    (hcons : ShadowStatsConserved sess.aggregate) :
    ShadowStatsConserved (sess.recordPair primary reference).1.aggregate := by
  unfold ShadowSession.recordPair
  simp only [Id.run, pure, bind]
  split
  · exact shadowStats_conservation sess.aggregate (compareResponses sess.cfg primary reference).kind
      primary.latencyUs reference.latencyUs hcons
  · exact shadowStats_conservation sess.aggregate (compareResponses sess.cfg primary reference).kind
      primary.latencyUs reference.latencyUs hcons

/-- `parityBps` is strictly bounded in `[0, 10000]` unconditionally. -/
theorem parityBps_le_10000 (s : ShadowStats) : s.parityBps ≤ 10000 := by
  unfold ShadowStats.parityBps
  by_cases hz : s.total = 0
  · simp [hz]
  · have hne : (s.total == 0) = false := beq_false_of_ne hz
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hgood : (if s.diverged + s.primaryErrors ≤ s.total
        then s.total - (s.diverged + s.primaryErrors) else 0) ≤ s.total := by
      split <;> omega
    have hmul : (if s.diverged + s.primaryErrors ≤ s.total
        then s.total - (s.diverged + s.primaryErrors) else 0) * 10000 ≤ s.total * 10000 :=
      Nat.mul_le_mul_right 10000 hgood
    have hdiv := Nat.div_le_div_right (c := s.total) hmul
    rw [Nat.mul_div_right 10000 (by omega : s.total > 0)] at hdiv
    exact hdiv

/-- Exact 100% parity characterization: for `total > 0`, `parityBps = 10000` iff
there are ZERO divergences AND ZERO primary errors. -/
theorem parityBps_eq_10000_iff (s : ShadowStats) (hpos : s.total > 0) :
    s.parityBps = 10000 ↔ s.diverged = 0 ∧ s.primaryErrors = 0 := by
  unfold ShadowStats.parityBps
  have hne : (s.total == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro heq
    by_cases hok : s.diverged = 0 ∧ s.primaryErrors = 0
    · exact hok
    · exfalso
      have hgt : s.diverged + s.primaryErrors > 0 := by
        by_cases hd : s.diverged = 0
        · by_cases hp : s.primaryErrors = 0
          · exact absurd ⟨hd, hp⟩ hok
          · omega
        · omega
      have hlt : (if s.diverged + s.primaryErrors ≤ s.total
          then s.total - (s.diverged + s.primaryErrors) else 0) < s.total := by
        split <;> omega
      have hmul : (if s.diverged + s.primaryErrors ≤ s.total
          then s.total - (s.diverged + s.primaryErrors) else 0) * 10000 < s.total * 10000 := by
        have hle1 : (if s.diverged + s.primaryErrors ≤ s.total
            then s.total - (s.diverged + s.primaryErrors) else 0) + 1 ≤ s.total := hlt
        have hm := Nat.mul_le_mul_right 10000 hle1
        rw [Nat.succ_mul] at hm
        omega
      have hdivlt : ((if s.diverged + s.primaryErrors ≤ s.total
          then s.total - (s.diverged + s.primaryErrors) else 0) * 10000) / s.total < 10000 :=
        Nat.div_lt_of_lt_mul hmul
      omega
  · rintro ⟨hd, hp⟩
    have hzero : s.diverged + s.primaryErrors = 0 := by omega
    simp only [hzero, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [Nat.mul_div_right 10000 hpos]

/-- Any single divergence strictly drops `parityBps` below 10000 (for `total > 0`). -/
theorem parityBps_lt_10000_of_diverged (s : ShadowStats) (hpos : s.total > 0) (hd : s.diverged > 0) :
    s.parityBps < 10000 := by
  have hle := parityBps_le_10000 s
  have hne : s.parityBps ≠ 10000 := by
    intro heq
    have ⟨hd0, _⟩ := (parityBps_eq_10000_iff s hpos).mp heq
    omega
  omega

/-- Full iff characterization of cutover readiness. -/
theorem evaluateCutover_ready_iff (policy : CutoverPolicy) (stats : ShadowStats) :
    evaluateCutover policy stats = .ready ↔
      stats.total ≥ policy.minSamples ∧
      stats.diverged = 0 ∧
      stats.primaryErrors ≤ policy.maxPrimaryErrors ∧
      stats.p99DeltaUs ≤ policy.maxP99RegressionUs ∧
      stats.parityBps ≥ policy.minParityBps := by
  unfold evaluateCutover
  by_cases h1 : stats.total < policy.minSamples
  · simp [h1]; omega
  · by_cases h2 : stats.diverged > 0
    · simp [h1, h2]; omega
    · by_cases h3 : stats.primaryErrors > policy.maxPrimaryErrors
      · simp [h1, h2, h3]; omega
      · by_cases h4 : stats.p99DeltaUs > policy.maxP99RegressionUs
        · have hnotle : ¬ (stats.p99DeltaUs ≤ policy.maxP99RegressionUs) := by
            rw [UInt64.le_iff_toNat_le]
            have h4' : policy.maxP99RegressionUs < stats.p99DeltaUs := h4
            rw [UInt64.lt_iff_toNat_lt] at h4'
            omega
          simp [h1, h2, h3, h4, hnotle]
        · have hle4 : stats.p99DeltaUs ≤ policy.maxP99RegressionUs := by
            rw [UInt64.le_iff_toNat_le]
            have hnotlt : ¬ (policy.maxP99RegressionUs.toNat < stats.p99DeltaUs.toNat) :=
              fun hlt => h4 (UInt64.lt_iff_toNat_lt.mpr hlt)
            omega
          by_cases h5 : stats.parityBps < policy.minParityBps
          · simp [h1, h2, h3, h4, h5]
          · simp [h1, h2, h3, h4, h5, hle4]
            omega

/-- Cutover Gate Soundness: `evaluateCutover = .ready` STRICTLY implies sufficient sample count,
ZERO divergences (both `statusMismatch = 0` and `bodyDivergence = 0`), bounded primary errors,
bounded p99 latency regression, and parity bps ≥ threshold. -/
theorem evaluateCutover_ready_implies_zero_divergence (policy : CutoverPolicy) (stats : ShadowStats)
    (hready : evaluateCutover policy stats = .ready) :
    stats.total ≥ policy.minSamples ∧
    stats.diverged = 0 ∧
    stats.statusMismatch = 0 ∧
    stats.bodyDivergence = 0 ∧
    stats.primaryErrors ≤ policy.maxPrimaryErrors ∧
    stats.p99DeltaUs ≤ policy.maxP99RegressionUs ∧
    stats.parityBps ≥ policy.minParityBps := by
  obtain ⟨htot, hdiv, herr, hp99, hbps⟩ := (evaluateCutover_ready_iff policy stats).mp hready
  unfold ShadowStats.diverged at hdiv
  exact ⟨htot, by unfold ShadowStats.diverged; omega, by omega, by omega, herr, hp99, hbps⟩

/-- Any divergence unconditionally blocks cutover. -/
theorem evaluateCutover_diverged_never_ready (policy : CutoverPolicy) (stats : ShadowStats)
    (hdiv : stats.diverged > 0) :
    evaluateCutover policy stats ≠ .ready := by
  intro hready
  have h := (evaluateCutover_ready_implies_zero_divergence policy stats hready).2.1
  omega

/-- Insufficient samples unconditionally block cutover. -/
theorem evaluateCutover_insufficient_never_ready (policy : CutoverPolicy) (stats : ShadowStats)
    (hlow : stats.total < policy.minSamples) :
    evaluateCutover policy stats ≠ .ready := by
  intro hready
  have h := (evaluateCutover_ready_implies_zero_divergence policy stats hready).1
  omega

end Proofs.Zui.GpuShadow
