import Proofs.Prelude
import Sui.SourceRacer
import Sui.EdgeProxy
import Sui.Standby

/-!
# Formal Verification of Multi-Source Checkpoint Racing, Edge Proxy & Hot-Standby HA (`Proofs.Zui.EdgeStandby`)

100% Lean 4.36.0 kernel-checked proofs covering ALL 3 Wave 3 Workstream G modules:
* `Sui.SourceRacer`
* `Sui.EdgeProxy`
* `Sui.Standby`

Zero `sorry`, zero custom `axiom`, zero `admit`, zero `native_decide`, zero `bv_decide`,
zero `unsafe`, zero `implemented_by`, and zero warnings.

## Verified Security & Protocol Guarantees
1. **4-Way Multi-Source Checkpoint Racer (`Sui.SourceRacer`)**:
   - `doubledClamped_le_cap` and `computeBackoffMs_le_max`: exponential backoff + circuit-breaker
     cooldown is unconditionally bounded by `cfg.maxBackoffMs`.
   - `updateEwmaUs_bounds`: integer EWMA latency stays strictly inside `[min prev sample, max prev sample]`.
   - `racer_never_accepts_unverified`: `onCandidate` NEVER marks a non-won slot `.won` when `verified = false`.
   - `racer_onCandidateBls_rejects_bad_bls`: real BLS12-381 `Sui.verifyCheckpointBls` failures are strictly rejected.
   - `racer_invalid_candidate_does_not_poison_slot`: an invalid candidate from a malicious source NEVER
     closes an open race slot, preserves `winner = none`, and leaves ALL other sources' stats unchanged.
   - `racer_honest_peer_wins_after_invalid_rejection`: a slower honest peer still wins after a fast
     malicious peer is rejected.
   - `racer_winner_immutable`: once won, `RaceSlot.winner` is permanently immutable under all future calls.
   - `selectRaceOrder_size_le_maxFanout` and `selectRaceOrder_all_healthy`: every selected race source
     is healthy at `nowMs` and capped by `maxFanout`.
2. **Edge Reverse Proxy, Coalescer, Fallback Router & Rate-Limit Gate (`Sui.EdgeProxy`)**:
   - `edge_executeTx_never_coalesced`, `edge_mutating_never_coalesced`, and
     `edge_known_executeTx_endpoints_never_coalesced`: mutations (`executeTx`) are NEVER classified
     coalesceable or cacheable, and `InflightTable.tryJoin` strictly bypasses them leaving the table unchanged.
   - `inflight_tryJoin_preserves_bounds` & `inflight_complete_removes_key`: inductive `InflightInv`
     proving `entries.size ≤ maxEntries` and `waiters.size ≤ maxWaitersPerKey`, plus `complete` key removal.
   - `tokenBucket_refill_le_capacity`, `tokenBucket_refill_monotone_and_bounded`, `tokenBucket_allow_sound`,
     `tokenBucket_allow_false_insufficient`, and `edgeGate_allowRequest_preserves_global_capacity`: deterministic
     integer token-bucket safety (no underflow, never exceeds capacity, exact token conservation).
   - `upstream_fallback_selects_healthy_backup`, `upstream_pick_never_unhealthy`,
     `upstream_pick_complete_when_any_available`, and `upstream_prefers_healthy_primary`: round-robin
     upstream routing strictly selects a healthy backup when all primaries are unhealthy, and never
     returns an unhealthy upstream or `none` while any healthy upstream exists.
   - `certSlot_reload_monotone`, `certSlot_reload_strict_on_accept`, `certSlot_reload_rejects_rollback`:
     TLS certificate hot-reload strictly enforces monotonic generations and rejects rollbacks.
3. **Hot-Standby HA Lease & Split-Brain-Free Failover (`Sui.Standby`)**:
   - `LeaseStoreInv` inductive invariant preserved by `init`, `tryAcquire`, `tryRenew`, `release`,
     `requestHandoff`, and `completeHandoff`.
   - `lease_mutual_exclusion` & `no_two_distinct_active_holders`: active unexpired leases strictly reject
     any `tryAcquire` (leaving the store unchanged), and no two distinct nodes can simultaneously pass
     `validateFencingAction`.
   - `lease_takeover_strictly_increments_fencing` & global monotonicity across all 5 `LeaseStore` operations.
   - `stale_fencing_token_rejected` & `stale_token_rejected_forever`: once a takeover completes, the
     superseded primary's fencing token is strictly rejected forever.
   - `graceful_handoff_atomic_and_monotone`: zero-downtime handoff transfers leadership atomically with
     strictly incremented fencing token and immediate fencing of the old primary.
   - `standby_controller_primary_demotes_on_expiry`, `standby_controller_primary_demotes_on_stale_token`,
     and `standby_controller_cannot_promote_while_active_lease`: controller lifecycle split-brain safety.
-/

namespace Proofs.Zui.EdgeStandby

open Sui
open Sui.SourceRacer
open Sui.EdgeProxy
open Sui.Standby

-- ============================================================================
-- Section 0: Shared UInt64, Range & Array Loop Helpers
-- ============================================================================

private theorem uint64_toNat_le_max (x : UInt64) :
    x.toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat := by
  have hlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  rw [hmax]
  exact Nat.le_sub_one_of_lt hlt

private theorem uint64_sub_from_max_toNat (b : UInt64) :
    (0xFFFFFFFFFFFFFFFF - b).toNat = (0xFFFFFFFFFFFFFFFF : UInt64).toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (uint64_toNat_le_max b))

private theorem uint64_add_one_toNat (x : UInt64) (hne : x ≠ 0xFFFFFFFFFFFFFFFF) :
    (x + 1).toNat = x.toNat + 1 := by
  have hlt : x.toNat < (0xFFFFFFFFFFFFFFFF : UInt64).toNat := by
    have hle := uint64_toNat_le_max x
    by_cases heq : x.toNat = (0xFFFFFFFFFFFFFFFF : UInt64).toNat
    · exfalso; exact hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
    · omega
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hsum : x.toNat + 1 < 2 ^ 64 := by omega
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hsum]

private theorem uint64_lt_add_one (x : UInt64) (hne : x ≠ 0xFFFFFFFFFFFFFFFF) :
    x < x + 1 := by
  rw [UInt64.lt_iff_toNat_lt, uint64_add_one_toNat x hne]
  omega

private theorem uint64_add_toNat_no_overflow (a b : UInt64)
    (hno : ¬ (0xFFFFFFFFFFFFFFFF - a < b)) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hnotLt : ¬ ((0xFFFFFFFFFFFFFFFF - a).toNat < b.toNat) :=
    fun h => hno (UInt64.lt_iff_toNat_lt.mpr h)
  have hle : b.toNat ≤ (0xFFFFFFFFFFFFFFFF - a).toNat := Nat.le_of_not_lt hnotLt
  rw [uint64_sub_from_max_toNat] at hle
  have ha := uint64_toNat_le_max a
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hsum : a.toNat + b.toNat < 2 ^ 64 := by omega
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum]

private theorem uint64_ofNat_toNat_of_lt (n : Nat) (hlt : n < 2 ^ 64) :
    n.toUInt64.toNat = n := by
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem uint64_ofNat_toNat_of_le (n : Nat) (bound : UInt64) (hle : n ≤ bound.toNat) :
    n.toUInt64.toNat = n :=
  uint64_ofNat_toNat_of_lt n (Nat.lt_of_le_of_lt hle bound.toBitVec.isLt)

private theorem uint64_pos_of_ne_zero (x : UInt64) (hne : x ≠ 0) : 0 < x.toNat := by
  by_cases hz : x.toNat = 0
  · exfalso; exact hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
  · omega

private theorem range_forIn_eq_range' {β : Type} (n : Nat) (s0 : β)
    (f : Nat → β → Id (ForInStep β)) :
    (forIn (m := Id) ([0:n] : Std.Legacy.Range) s0 f : β) =
      (forIn (m := Id) (List.range' 0 n) s0 f : β) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

private theorem array_forIn_eq_toList {α β : Type} (arr : Array α) (s0 : β)
    (f : α → β → Id (ForInStep β)) :
    (forIn (m := Id) arr s0 f : β) = (forIn (m := Id) arr.toList s0 f : β) := by
  simp [Array.forIn_toList]

private theorem list_forIn_yield_inv {α β : Type} (xs : List α) (P : β → Prop)
    (step : α → β → β) (s0 : β)
    (h0 : P s0)
    (hstep : ∀ x s, x ∈ xs → P s → P (step x s)) :
    P ((forIn (m := Id) xs s0 (fun x s => pure (ForInStep.yield (step x s))) : Id β).run) := by
  induction xs generalizing s0 with
  | nil => exact h0
  | cons a tl ih =>
    simp only [List.forIn_cons, pure, bind, Id.run]
    apply ih (step a s0)
    · exact hstep a s0 (List.Mem.head tl) h0
    · intro x s hx hs
      exact hstep x s (List.Mem.tail a hx) hs

-- ============================================================================
-- Section 1: `Sui.SourceRacer` — Verification Soundness & Byzantine Isolation
-- ============================================================================

theorem sourceKind_toNat_lt_four (k : SourceKind) : k.toNat < 4 := by
  cases k <;> decide

theorem sourceKind_toNat_injective {a b : SourceKind} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem sourceKind_eq_iff (a b : SourceKind) : SourceKind.eq a b = true ↔ a = b := by
  unfold SourceKind.eq
  constructor
  · intro h
    exact sourceKind_toNat_injective (beq_iff_eq.mp h)
  · intro h; subst h; simp

theorem sourceKind_ofNat_toNat (k : SourceKind) : SourceKind.ofNat k.toNat = k := by
  cases k <;> rfl

/-- `doubledClamped` never exceeds `cap` for any starting value, cap, and step count. -/
theorem doubledClamped_le_cap (v cap steps : Nat) :
    doubledClamped v cap steps ≤ cap := by
  unfold doubledClamped
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  exact list_forIn_yield_inv (List.range' 0 steps) (fun cur => cur ≤ cap)
    (fun _ cur => if cur + cur ≤ cap then cur + cur else cap)
    (if v ≤ cap then v else cap)
    (by split <;> omega)
    (by intro _ cur _ _; split <;> omega)

/-- Exponential backoff (including circuit-breaker cooldown) is unconditionally bounded
above by `cfg.maxBackoffMs` for ALL configurations and failure counts. -/
theorem computeBackoffMs_le_max (cfg : RacerConfig) (fails : UInt64) :
    computeBackoffMs cfg fails ≤ cfg.maxBackoffMs := by
  unfold computeBackoffMs
  dsimp only
  let shift : Nat :=
    if fails ≤ 1 then 0
    else if fails - 1 ≥ 20 then 20
    else (fails - 1).toNat
  let capNat := cfg.maxBackoffMs.toNat
  let expNat := doubledClamped cfg.baseBackoffMs.toNat capNat shift
  let cdNat := if cfg.circuitCooldownMs.toNat ≤ capNat then cfg.circuitCooldownMs.toNat else capNat
  let finalNat := if (decide (fails ≥ cfg.circuitThreshold) && decide (cdNat > expNat)) = true then cdNat else expNat
  change finalNat.toUInt64 ≤ cfg.maxBackoffMs
  have hexp : expNat ≤ capNat := doubledClamped_le_cap cfg.baseBackoffMs.toNat capNat shift
  have hcd : cdNat ≤ capNat := by
    change (if cfg.circuitCooldownMs.toNat ≤ capNat then cfg.circuitCooldownMs.toNat else capNat) ≤ capNat
    split <;> omega
  have hfin : finalNat ≤ capNat := by
    change (if (decide (fails ≥ cfg.circuitThreshold) && decide (cdNat > expNat)) = true then cdNat else expNat) ≤ capNat
    split <;> omega
  rw [UInt64.le_iff_toNat_le, uint64_ofNat_toNat_of_le finalNat cfg.maxBackoffMs hfin]
  exact hfin

/-- Integer EWMA latency always lies between `min prev sample` and `max prev sample`. -/
theorem updateEwmaUs_bounds (prev sample alphaPermille : UInt64) :
    min prev.toNat sample.toNat ≤ (updateEwmaUs prev sample alphaPermille).toNat ∧
    (updateEwmaUs prev sample alphaPermille).toNat ≤ max prev.toNat sample.toNat := by
  unfold updateEwmaUs
  dsimp only
  let a : Nat := if alphaPermille.toNat ≤ 1000 then alphaPermille.toNat else 1000
  let num : Nat := a * sample.toNat + (1000 - a) * prev.toNat
  change min prev.toNat sample.toNat ≤ (num / 1000).toUInt64.toNat ∧
    (num / 1000).toUInt64.toNat ≤ max prev.toNat sample.toNat
  have ha : a ≤ 1000 := by
    change (if alphaPermille.toNat ≤ 1000 then alphaPermille.toNat else 1000) ≤ 1000
    split <;> omega
  have hlo : 1000 * min prev.toNat sample.toNat ≤ num := by
    have h1 : a * min prev.toNat sample.toNat ≤ a * sample.toNat :=
      Nat.mul_le_mul_left a (Nat.min_le_right _ _)
    have h2 : (1000 - a) * min prev.toNat sample.toNat ≤ (1000 - a) * prev.toNat :=
      Nat.mul_le_mul_left (1000 - a) (Nat.min_le_left _ _)
    have h3 : a * min prev.toNat sample.toNat + (1000 - a) * min prev.toNat sample.toNat =
        1000 * min prev.toNat sample.toNat := by
      rw [← Nat.add_mul, Nat.add_sub_of_le ha]
    omega
  have hhi : num ≤ 1000 * max prev.toNat sample.toNat := by
    have h1 : a * sample.toNat ≤ a * max prev.toNat sample.toNat :=
      Nat.mul_le_mul_left a (Nat.le_max_right _ _)
    have h2 : (1000 - a) * prev.toNat ≤ (1000 - a) * max prev.toNat sample.toNat :=
      Nat.mul_le_mul_left (1000 - a) (Nat.le_max_left _ _)
    have h3 : a * max prev.toNat sample.toNat + (1000 - a) * max prev.toNat sample.toNat =
        1000 * max prev.toNat sample.toNat := by
      rw [← Nat.add_mul, Nat.add_sub_of_le ha]
    omega
  have hdivLo : min prev.toNat sample.toNat ≤ num / 1000 := by omega
  have hdivHi : num / 1000 ≤ max prev.toNat sample.toNat := by omega
  have hp : prev.toNat < 2 ^ 64 := prev.toBitVec.isLt
  have hs : sample.toNat < 2 ^ 64 := sample.toBitVec.isLt
  have hmaxLt : max prev.toNat sample.toNat < 2 ^ 64 := by omega
  rw [uint64_ofNat_toNat_of_lt (num / 1000) (Nat.lt_of_le_of_lt hdivHi hmaxLt)]
  exact ⟨hdivLo, hdivHi⟩

/-- Low-level slot candidate check: `verified = false` NEVER transitions a non-won slot to `.won`
and NEVER changes `winner`. -/
theorem applySlotCandidate_never_accepts_unverified
    (slot : RaceSlot) (src : SourceKind) (blob : ByteArray) (latencyUs nowMs : UInt64)
    (hnotWon : slot.status ≠ .won) :
    (applySlotCandidate slot src blob false latencyUs nowMs).1.status ≠ .won ∧
    (applySlotCandidate slot src blob false latencyUs nowMs).1.winner = slot.winner := by
  unfold applySlotCandidate
  cases hs : slot.status with
  | won => exact absurd hs hnotWon
  | exhausted => simp [hs]
  | openSlot =>
    cases hw : slot.winner with
    | some w => simp [hs, hw]
    | none => simp

/-- **Verification Soundness (`racer_never_accepts_unverified`)**:
`SourceRacer.onCandidate` NEVER marks a non-won race slot as `.won` when `verified = false`,
and leaves `winner` completely unchanged. -/
theorem racer_never_accepts_unverified
    (r : SourceRacer) (slot : RaceSlot) (src : SourceKind) (blob : ByteArray)
    (latencyUs nowMs : UInt64) (hnotWon : slot.status ≠ .won) :
    (r.onCandidate slot src blob false latencyUs nowMs).2.1.status ≠ .won ∧
    (r.onCandidate slot src blob false latencyUs nowMs).2.1.winner = slot.winner := by
  have hslot := applySlotCandidate_never_accepts_unverified slot src blob latencyUs nowMs hnotWon
  unfold SourceRacer.onCandidate
  cases h : applySlotCandidate slot src blob false latencyUs nowMs with
  | mk slot' outcome =>
    rw [h] at hslot
    cases outcome <;> exact hslot

/-- `SourceRacer.getStats` after `setStats` on the same source (given 4-source table). -/
theorem racer_getStats_setStats_same (r : SourceRacer) (k : SourceKind) (st : SourceStats)
    (hsz : r.sources.size = 4) :
    (r.setStats k st).getStats k = st := by
  unfold SourceRacer.setStats SourceRacer.getStats
  have hlt : k.toNat < r.sources.size := by rw [hsz]; exact sourceKind_toNat_lt_four k
  simp [hlt]

/-- `SourceRacer.getStats` after `setStats` on a DIFFERENT source is completely unchanged. -/
theorem racer_getStats_setStats_other (r : SourceRacer) (k other : SourceKind) (st : SourceStats)
    (hne : other ≠ k) (hsz : r.sources.size = 4) :
    (r.setStats k st).getStats other = r.getStats other := by
  unfold SourceRacer.setStats SourceRacer.getStats
  have hltK : k.toNat < r.sources.size := by rw [hsz]; exact sourceKind_toNat_lt_four k
  have hltO : other.toNat < r.sources.size := by rw [hsz]; exact sourceKind_toNat_lt_four other
  have hneNat : k.toNat ≠ other.toNat := fun heq => hne (sourceKind_toNat_injective heq.symm)
  simp only [hltK, ↓reduceIte, Array.size_set!, hltO]
  have hltS : other.toNat < (r.sources.set! k.toNat st).size := by
    rw [Array.size_set!]; exact hltO
  rw [getElem!_pos (r.sources.set! k.toNat st) other.toNat hltS,
      getElem!_pos r.sources other.toNat hltO]
  simp only [Array.set!_eq_setIfInBounds]
  exact Array.getElem_setIfInBounds_ne (xs := r.sources) (i := k.toNat) (j := other.toNat)
    (a := st) hltO hneNat

/-- **No Slot Poisoning & Byzantine Isolation (`racer_invalid_candidate_does_not_poison_slot`)**:
An invalid candidate (`verified = false`) from a malicious/faulty source `src` on an open slot:
1. NEVER closes the slot (`slot'.status = .openSlot`),
2. preserves `slot'.winner = none`,
3. returns `.rejectedInvalid`,
4. penalizes ONLY `src` (`invalidCount` incremented, backoff updated), and
5. leaves EVERY other source `other ≠ src` completely untouched! -/
theorem racer_invalid_candidate_does_not_poison_slot
    (r : SourceRacer) (slot : RaceSlot) (src : SourceKind) (blob : ByteArray)
    (latencyUs nowMs : UInt64)
    (hsz : r.sources.size = 4)
    (hopen : slot.status = .openSlot)
    (hnone : slot.winner = none) :
    let res := r.onCandidate slot src blob false latencyUs nowMs
    res.2.1.status = .openSlot ∧
    res.2.1.winner = none ∧
    res.2.2 = .rejectedInvalid ∧
    res.1.getStats src = (r.getStats src).recordInvalid r.cfg nowMs ∧
    (∀ other, other ≠ src → res.1.getStats other = r.getStats other) ∧
    res.1.sources.size = 4 := by
  unfold SourceRacer.onCandidate applySlotCandidate
  rw [hopen, hnone]
  dsimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (r.setStats src ((r.getStats src).recordInvalid r.cfg nowMs)).getStats src = _
    exact racer_getStats_setStats_same r src _ hsz
  · intro other hne
    change (r.setStats src ((r.getStats src).recordInvalid r.cfg nowMs)).getStats other = _
    exact racer_getStats_setStats_other r src other _ hne hsz
  · change (r.setStats src ((r.getStats src).recordInvalid r.cfg nowMs)).sources.size = 4
    unfold SourceRacer.setStats
    have hlt4 : src.toNat < 4 := sourceKind_toNat_lt_four src
    simp [hsz, hlt4]

/-- After a fast malicious source delivers an invalid blob, a slower honest source delivering a
verified blob STILL wins the race slot cleanly. -/
theorem racer_honest_peer_wins_after_invalid_rejection
    (r : SourceRacer) (slot : RaceSlot) (badSrc goodSrc : SourceKind)
    (badBlob goodBlob : ByteArray) (badLat goodLat t1 t2 : UInt64)
    (hopen : slot.status = .openSlot) (hnone : slot.winner = none) :
    let step1 := r.onCandidate slot badSrc badBlob false badLat t1
    let step2 := step1.1.onCandidate step1.2.1 goodSrc goodBlob true goodLat t2
    step2.2.1.status = .won ∧
    ∃ w, step2.2.1.winner = some w ∧ w.source = goodSrc ∧ w.blob = goodBlob := by
  unfold SourceRacer.onCandidate applySlotCandidate
  rw [hopen, hnone]
  dsimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
  exact ⟨rfl, ⟨⟨goodSrc, goodBlob, Blake2b.hash256 goodBlob, goodLat, t2⟩, rfl, rfl, rfl⟩⟩

/-- **Winner Immutability (`racer_winner_immutable`)**:
Once a race slot has status `.won`, ANY subsequent candidate delivery (valid or invalid,
from any source) is strictly ignored and leaves `slot` (and its `winner`) bit-for-bit unchanged. -/
theorem racer_winner_immutable
    (r : SourceRacer) (slot : RaceSlot) (src : SourceKind) (blob : ByteArray)
    (verified : Bool) (latencyUs nowMs : UInt64)
    (hwon : slot.status = .won) :
    let res := r.onCandidate slot src blob verified latencyUs nowMs
    res.2.1 = slot ∧ res.2.2 = .ignoredAlreadyWon := by
  unfold SourceRacer.onCandidate applySlotCandidate
  simp [hwon]

/-- `verifyCandidateBlobBls` strictly rejects any blob that fails real `Sui.verifyCheckpointBls`. -/
theorem verifyCandidateBlobBls_false_of_bad_bls
    (committee : PreparedCommittee) (expectedSeq : UInt64) (blob : ByteArray) (prev : Option Prev)
    (hbad : (Sui.verifyCheckpointBls committee blob prev).isOk = false) :
    verifyCandidateBlobBls committee expectedSeq blob prev = false := by
  unfold verifyCandidateBlobBls
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact hbad

/-- Real BLS12-381 candidate gate: `onCandidateBls` NEVER accepts a blob whose
`Sui.verifyCheckpointBls` verdict is not `.ok`! -/
theorem racer_onCandidateBls_rejects_bad_bls
    (r : SourceRacer) (slot : RaceSlot) (src : SourceKind) (blob : ByteArray)
    (committee : PreparedCommittee) (prev : Option Prev) (latencyUs nowMs : UInt64)
    (hnotWon : slot.status ≠ .won)
    (hbad : (Sui.verifyCheckpointBls committee blob prev).isOk = false) :
    (r.onCandidateBls slot src blob committee prev latencyUs nowMs).2.1.status ≠ .won ∧
    (r.onCandidateBls slot src blob committee prev latencyUs nowMs).2.1.winner = slot.winner := by
  unfold SourceRacer.onCandidateBls
  rw [verifyCandidateBlobBls_false_of_bad_bls committee slot.seq blob prev hbad]
  exact racer_never_accepts_unverified r slot src blob latencyUs nowMs hnotWon

/-- Transport/network errors on `src` isolate all other sources' stats. -/
theorem racer_sourceError_isolates_other_sources
    (r : SourceRacer) (slot : RaceSlot) (src other : SourceKind) (nowMs : UInt64)
    (hne : other ≠ src) (hsz : r.sources.size = 4) :
    (r.onSourceError slot src nowMs).1.getStats other = r.getStats other := by
  unfold SourceRacer.onSourceError
  cases slot.status <;>
    exact racer_getStats_setStats_other r src other _ hne hsz

/-- Helper: `insertStatsSorted` preserves any element-wise predicate `P`. -/
private theorem insertStatsSorted_all (arr : Array SourceStats) (x : SourceStats)
    (P : SourceStats → Prop)
    (hx : P x)
    (harr : ∀ s, s ∈ arr.toList → P s) :
    ∀ s, s ∈ (insertStatsSorted arr x).toList → P s := by
  unfold insertStatsSorted
  simp only [Id.run, pure, bind, array_forIn_eq_toList]
  have hloop :
      ∀ (xs : List SourceStats) (acc : Array SourceStats) (placed : Bool),
        (∀ s, s ∈ xs → P s) →
        (∀ s, s ∈ acc.toList → P s) →
        ∀ s, s ∈ (forIn (m := Id) xs (acc, placed) fun cur st =>
          if (!st.2 && statsBetter x cur) = true then
            ForInStep.yield ((st.1.push x).push cur, true)
          else
            ForInStep.yield (st.1.push cur, st.2)).1.toList → P s := by
    intro xs
    induction xs with
    | nil =>
      intro acc placed _ hacc
      exact hacc
    | cons a tl ih =>
      intro acc placed hxs hacc
      simp only [List.forIn_cons]
      have ha : P a := hxs a (List.Mem.head tl)
      have htl : ∀ s, s ∈ tl → P s := fun s hs => hxs s (List.Mem.tail a hs)
      cases hc : (!placed && statsBetter x a)
      · simp only [Bool.false_eq_true, ↓reduceIte, bind]
        apply ih (acc.push a) placed htl
        intro s hs
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hs
        rcases hs with hs0 | rfl
        · exact hacc s hs0
        · exact ha
      · simp only [↓reduceIte, bind]
        apply ih ((acc.push x).push a) true htl
        intro s hs
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hs
        rcases hs with hs1 | rfl
        · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hs1
          rcases hs1 with hs0 | rfl
          · exact hacc s hs0
          · exact hx
        · exact ha
  have hres := hloop arr.toList (Array.emptyWithCapacity (arr.size + 1)) false harr
    (by intro s hs; simp at hs)
  split
  · intro s hs
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hs
    rcases hs with h1 | rfl
    · exact hres s h1
    · exact hx
  · exact hres

/-- `selectRaceOrder` returns at most `cfg.maxFanout` sources. -/
theorem selectRaceOrder_size_le_maxFanout (r : SourceRacer) (nowMs : UInt64) :
    (r.selectRaceOrder nowMs).size ≤ r.cfg.maxFanout := by
  unfold SourceRacer.selectRaceOrder
  simp only [Id.run, pure, bind, range_forIn_eq_range']
  let sorted : Array SourceStats := (forIn (m := Id) r.sources #[] fun st acc =>
    if st.isHealthy nowMs = true then ForInStep.yield (insertStatsSorted acc st)
    else ForInStep.yield acc)
  let limit : Nat := if r.cfg.maxFanout < sorted.size then r.cfg.maxFanout else sorted.size
  have hlen :
      ∀ (xs : List Nat) (acc : Array SourceKind),
        ((forIn (m := Id) xs acc (fun i out => ForInStep.yield (out.push sorted[i]!.kind))) : Array SourceKind).size =
          acc.size + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp [pure]
    | cons a tl ih =>
      intro acc
      simp only [List.forIn_cons, bind, List.length_cons]
      rw [ih (acc.push sorted[a]!.kind), Array.size_push]
      omega
  have h1 := hlen (List.range' 0 limit) (Array.emptyWithCapacity limit)
  have hempty : (Array.emptyWithCapacity (α := SourceKind) limit).size = 0 := by
    simp
  rw [hempty, Nat.zero_add, List.length_range'] at h1
  have hlim : limit ≤ r.cfg.maxFanout := by
    change (if r.cfg.maxFanout < sorted.size then r.cfg.maxFanout else sorted.size) ≤ r.cfg.maxFanout
    split <;> omega
  change ((forIn (m := Id) (List.range' 0 limit) (Array.emptyWithCapacity limit)
    (fun i out => ForInStep.yield (out.push sorted[i]!.kind))) : Array SourceKind).size ≤ r.cfg.maxFanout
  omega

/-- Every `SourceKind` returned by `selectRaceOrder` comes from a healthy entry in `r.sources`
at `nowMs`. -/
theorem selectRaceOrder_all_healthy (r : SourceRacer) (nowMs : UInt64)
    (hidx : ∀ i (hi : i < r.sources.size), (r.sources[i]'hi).kind.toNat = i) :
    ∀ k, k ∈ (r.selectRaceOrder nowMs).toList → (r.getStats k).isHealthy nowMs = true := by
  unfold SourceRacer.selectRaceOrder
  simp only [Id.run, pure, bind, range_forIn_eq_range', array_forIn_eq_toList]
  let sorted : Array SourceStats := (forIn (m := Id) r.sources.toList #[] fun st acc =>
    if st.isHealthy nowMs = true then ForInStep.yield (insertStatsSorted acc st)
    else ForInStep.yield acc)
  let limit : Nat := if r.cfg.maxFanout < sorted.size then r.cfg.maxFanout else sorted.size
  have hP : ∀ s, s ∈ sorted.toList → s.isHealthy nowMs = true ∧ s ∈ r.sources.toList := by
    have hgen :
        ∀ (xs : List SourceStats) (acc : Array SourceStats),
          (∀ s, s ∈ xs → s ∈ r.sources.toList) →
          (∀ s, s ∈ acc.toList → s.isHealthy nowMs = true ∧ s ∈ r.sources.toList) →
          ∀ s, s ∈ ((forIn (m := Id) xs acc fun st a =>
            if st.isHealthy nowMs = true then ForInStep.yield (insertStatsSorted a st)
            else ForInStep.yield a) : Array SourceStats).toList →
            s.isHealthy nowMs = true ∧ s ∈ r.sources.toList := by
      intro xs
      induction xs with
      | nil => intro acc _ hacc; exact hacc
      | cons a tl ih =>
        intro acc hxs hacc
        simp only [List.forIn_cons]
        have ha : a ∈ r.sources.toList := hxs a (List.Mem.head tl)
        have htl : ∀ s, s ∈ tl → s ∈ r.sources.toList := fun s hs => hxs s (List.Mem.tail a hs)
        cases hh : a.isHealthy nowMs
        · simp only [Bool.false_eq_true, ↓reduceIte, bind]
          exact ih acc htl hacc
        · simp only [↓reduceIte, bind]
          apply ih (insertStatsSorted acc a) htl
          exact insertStatsSorted_all acc a (fun s => s.isHealthy nowMs = true ∧ s ∈ r.sources.toList)
            ⟨hh, ha⟩ hacc
    exact hgen r.sources.toList #[] (fun _ h => h) (by intro s hs; simp at hs)
  have hlimLe : limit ≤ sorted.size := by
    change (if r.cfg.maxFanout < sorted.size then r.cfg.maxFanout else sorted.size) ≤ sorted.size
    split <;> omega
  have hmemStat : ∀ s, s ∈ r.sources.toList → r.getStats s.kind = s := by
    intro s hs
    rw [List.mem_iff_getElem] at hs
    obtain ⟨i, hi, hget⟩ := hs
    have hi' : i < r.sources.size := by simpa using hi
    have hsEq : r.sources[i]'hi' = s := by simpa using hget
    subst hsEq
    unfold SourceRacer.getStats
    have hki := hidx i hi'
    rw [hki]
    simp [hi']
  have hpush :
      ∀ (xs : List Nat) (acc : Array SourceKind),
        (∀ i, i ∈ xs → i < sorted.size) →
        (∀ k, k ∈ acc.toList → (r.getStats k).isHealthy nowMs = true) →
        ∀ k, k ∈ ((forIn (m := Id) xs acc (fun i out =>
          ForInStep.yield (out.push sorted[i]!.kind))) : Array SourceKind).toList →
          (r.getStats k).isHealthy nowMs = true := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons a tl ih =>
      intro acc hxs hacc
      simp only [List.forIn_cons, bind]
      have ha : a < sorted.size := hxs a (List.Mem.head tl)
      have htl : ∀ i, i ∈ tl → i < sorted.size := fun i hi => hxs i (List.Mem.tail a hi)
      apply ih (acc.push sorted[a]!.kind) htl
      intro k hk
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hk
      rcases hk with h0 | rfl
      · exact hacc k h0
      · rw [getElem!_pos sorted a ha]
        have hmemS : (sorted[a]'ha) ∈ sorted.toList := Array.getElem_mem_toList ha
        have ⟨hhlth, hsrc⟩ := hP (sorted[a]'ha) hmemS
        rw [hmemStat (sorted[a]'ha) hsrc]
        exact hhlth
  change ∀ k, k ∈ ((forIn (m := Id) (List.range' 0 limit) (Array.emptyWithCapacity limit)
    (fun i out => ForInStep.yield (out.push sorted[i]!.kind))) : Array SourceKind).toList →
    (r.getStats k).isHealthy nowMs = true
  apply hpush (List.range' 0 limit) (Array.emptyWithCapacity limit)
  · intro i hi
    rw [List.mem_range'] at hi
    omega
  · intro k hk; simp at hk

-- ============================================================================
-- Section 2: `Sui.EdgeProxy` — Coalescer, Token Bucket, Fallback & CertSlot
-- ============================================================================

theorem policyOfClass_executeTx :
    (policyOfClass .executeTx).coalesceable = false ∧
    (policyOfClass .executeTx).cacheable = false ∧
    (policyOfClass .executeTx).mutating = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- **Mutations Never Coalesced (`edge_executeTx_never_coalesced`)**:
Any route classified as `.executeTx` is NEVER coalesceable and NEVER cacheable, and
`InflightTable.tryJoin` unconditionally returns `(t, .bypassNonCoalesceable)`. -/
theorem edge_executeTx_never_coalesced (pathOrMethod : String)
    (h : classifyRouteClass pathOrMethod = .executeTx) :
    (classifyRoute pathOrMethod).coalesceable = false ∧
    (classifyRoute pathOrMethod).cacheable = false ∧
    (∀ (t : InflightTable) key callerId nowMs,
      t.tryJoin (classifyRoute pathOrMethod) key callerId nowMs = (t, .bypassNonCoalesceable)) := by
  have hpol : classifyRoute pathOrMethod = policyOfClass .executeTx := by
    unfold classifyRoute; rw [h]
  rw [hpol]
  refine ⟨rfl, rfl, ?_⟩
  intro t key callerId nowMs
  unfold InflightTable.tryJoin policyOfClass
  rfl

/-- Every mutating route policy (`mutating = true`) is strictly non-coalesceable. -/
theorem edge_mutating_never_coalesced (pathOrMethod : String)
    (hmut : (classifyRoute pathOrMethod).mutating = true) :
    (classifyRoute pathOrMethod).coalesceable = false := by
  unfold classifyRoute at hmut ⊢
  cases hc : classifyRouteClass pathOrMethod <;> rw [hc] at hmut <;> cases hmut <;> rfl

/-- Standard Sui transaction execution endpoints (gRPC v2 & JSON-RPC) are never coalesced. -/
theorem edge_known_executeTx_endpoints_never_coalesced :
    (classifyRoute "/sui.rpc.v2.TransactionExecutionService/ExecuteTransaction").coalesceable = false ∧
    (classifyRoute "sui_executeTransactionBlock").coalesceable = false ∧
    (classifyRoute "sui_executeTransaction").coalesceable = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Structural capacity invariant for `InflightTable`. -/
def InflightInv (t : InflightTable) : Prop :=
  t.entries.size ≤ t.maxEntries ∧
  ∀ i (hi : i < t.entries.size), (t.entries[i]'hi).waiters.size ≤ t.maxWaitersPerKey

theorem inflight_init_inv (maxEntries maxWaitersPerKey : Nat) :
    InflightInv (InflightTable.init maxEntries maxWaitersPerKey) := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro i hi
  simp [InflightTable.init] at hi

/-- `InflightTable.tryJoin` strictly preserves both `maxEntries` and `maxWaitersPerKey` bounds. -/
theorem inflight_tryJoin_preserves_bounds (t : InflightTable) (policy : RoutePolicy)
    (key : ByteArray) (callerId nowMs : UInt64) (hinv : InflightInv t) :
    InflightInv (t.tryJoin policy key callerId nowMs).1 := by
  rcases hinv with ⟨hEnt, hWait⟩
  unfold InflightTable.tryJoin
  cases hcoal : policy.coalesceable with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨hEnt, hWait⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hfind : t.findKey key with
    | some idx =>
      dsimp only
      by_cases hlt : idx < t.entries.size
      · simp only [hlt, ↓reduceIte]
        by_cases hfull : t.entries[idx]!.waiters.size ≥ t.maxWaitersPerKey
        · simp only [hfull, ↓reduceIte]
          exact ⟨hEnt, hWait⟩
        · simp only [hfull, ↓reduceIte]
          refine ⟨by simpa [Array.size_set!] using hEnt, ?_⟩
          intro i hi
          have hi0 : i < t.entries.size := by simpa [Array.size_set!] using hi
          by_cases heq : i = idx
          · subst heq
            have hgetElem :
                (t.entries.set! i { t.entries[i]! with waiters := t.entries[i]!.waiters.push callerId })[i]'hi =
                { t.entries[i]! with waiters := t.entries[i]!.waiters.push callerId } := by
              simp only [Array.set!_eq_setIfInBounds]
              exact Array.getElem_setIfInBounds_self (xs := t.entries) (i := i) (by simpa [Array.set!_eq_setIfInBounds] using hi)
            change ((t.entries.set! i { t.entries[i]! with waiters := t.entries[i]!.waiters.push callerId })[i]'hi).waiters.size ≤ t.maxWaitersPerKey
            rw [hgetElem]
            simp only [Array.size_push]
            omega
          · have hgetElem :
                (t.entries.set! idx { t.entries[idx]! with waiters := t.entries[idx]!.waiters.push callerId })[i]'hi =
                t.entries[i]'hi0 := by
              simp only [Array.set!_eq_setIfInBounds]
              exact Array.getElem_setIfInBounds_ne (xs := t.entries) (i := idx) (j := i) hi0 (Ne.symm heq)
            change ((t.entries.set! idx { t.entries[idx]! with waiters := t.entries[idx]!.waiters.push callerId })[i]'hi).waiters.size ≤ t.maxWaitersPerKey
            rw [hgetElem]
            exact hWait i hi0
      · simp only [hlt, ↓reduceIte]
        exact ⟨hEnt, hWait⟩
    | none =>
      dsimp only
      cases hmw : (t.maxWaitersPerKey == 0) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hEnt, hWait⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases htf : t.entries.size ≥ t.maxEntries
        · simp only [htf, ↓reduceIte]
          exact ⟨hEnt, hWait⟩
        · simp only [htf, ↓reduceIte]
          have hmwPos : 1 ≤ t.maxWaitersPerKey := by
            have : t.maxWaitersPerKey ≠ 0 := fun hz => by simp [hz] at hmw
            omega
          refine ⟨by change (t.entries.push _).size ≤ t.maxEntries; rw [Array.size_push]; omega, ?_⟩
          intro i hi
          have hi' : i < t.entries.size + 1 := by
            change i < (t.entries.push _).size at hi
            rw [Array.size_push] at hi
            exact hi
          by_cases hlt : i < t.entries.size
          · change ((t.entries.push _)[i]'hi).waiters.size ≤ t.maxWaitersPerKey
            rw [Array.getElem_push_lt hlt]
            exact hWait i hlt
          · have heq : i = t.entries.size := by omega
            subst heq
            change ((t.entries.push _)[t.entries.size]'hi).waiters.size ≤ t.maxWaitersPerKey
            rw [Array.getElem_push_eq]
            exact hmwPos

/-- `InflightTable.complete` never increases table size and removes every entry matching `key`. -/
theorem inflight_complete_removes_key (t : InflightTable) (key : ByteArray) :
    let t' := (t.complete key).1
    t'.entries.size ≤ t.entries.size ∧
    (∀ e, e ∈ t'.entries.toList → e ∈ t.entries.toList ∧ (e.key == key) = false) := by
  unfold InflightTable.complete
  simp only [Id.run, pure, bind, array_forIn_eq_toList]
  have hloop :
      ∀ (xs : List InflightEntry) (kept : Array InflightEntry) (waiters : Array UInt64),
        kept.size + xs.length ≤ t.entries.size →
        (∀ e, e ∈ xs → e ∈ t.entries.toList) →
        (∀ e, e ∈ kept.toList → e ∈ t.entries.toList ∧ (e.key == key) = false) →
        let r : Array InflightEntry × Array UInt64 := (forIn (m := Id) xs (kept, waiters) fun e st =>
          if (e.key == key) = true then
            let ws : Array UInt64 := forIn (m := Id) e.waiters.toList st.2 fun w acc => ForInStep.yield (acc.push w)
            ForInStep.yield (st.1, ws)
          else
            ForInStep.yield (st.1.push e, st.2))
        r.1.size ≤ t.entries.size ∧
        (∀ e, e ∈ r.1.toList → e ∈ t.entries.toList ∧ (e.key == key) = false) := by
    intro xs
    induction xs with
    | nil =>
      intro kept waiters hsz _ hkept
      simp only [List.forIn_nil, pure]
      exact ⟨by simpa using hsz, hkept⟩
    | cons a tl ih =>
      intro kept waiters hsz hxs hkept
      simp only [List.forIn_cons]
      have ha : a ∈ t.entries.toList := hxs a (List.Mem.head tl)
      have htl : ∀ e, e ∈ tl → e ∈ t.entries.toList := fun e he => hxs e (List.Mem.tail a he)
      cases hk : (a.key == key)
      · simp only [Bool.false_eq_true, ↓reduceIte, bind]
        apply ih (kept.push a) waiters (by rw [Array.size_push]; simp at hsz; omega) htl
        intro e he
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with h0 | rfl
        · exact hkept e h0
        · exact ⟨ha, hk⟩
      · simp only [↓reduceIte, bind]
        apply ih kept _ (by simp at hsz; omega) htl hkept
  exact hloop t.entries.toList (Array.emptyWithCapacity t.entries.size) #[]
    (by simp) (fun _ h => h) (by intro e he; simp at he)

/-- **Token Bucket Capacity Bound (`tokenBucket_refill_le_capacity`)**:
`TokenBucket.refill` NEVER produces more tokens than `b.capacity`. -/
theorem tokenBucket_refill_le_capacity (b : TokenBucket) (nowMs : UInt64) :
    (b.refill nowMs).tokens ≤ b.capacity := by
  unfold TokenBucket.refill
  dsimp only
  have hcur : (if b.tokens ≤ b.capacity then b.tokens else b.capacity) ≤ b.capacity := by
    split
    · assumption
    · exact UInt64.le_refl _
  by_cases htime : nowMs ≤ b.lastRefillMs
  · simp only [htime, ↓reduceIte]
    exact hcur
  · simp only [htime, ↓reduceIte]
    cases hzero : (((nowMs.toNat - b.lastRefillMs.toNat) * b.refillPerSec.toNat) / 1000 == 0) with
    | true =>
      simp only [↓reduceIte]
      exact hcur
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let sumNat : Nat :=
        (if b.tokens ≤ b.capacity then b.tokens else b.capacity).toNat +
          ((nowMs.toNat - b.lastRefillMs.toNat) * b.refillPerSec.toNat) / 1000
      let clampedNat : Nat := if sumNat ≤ b.capacity.toNat then sumNat else b.capacity.toNat
      change clampedNat.toUInt64 ≤ b.capacity
      have hcl : clampedNat ≤ b.capacity.toNat := by
        change (if sumNat ≤ b.capacity.toNat then sumNat else b.capacity.toNat) ≤ b.capacity.toNat
        split <;> omega
      rw [UInt64.le_iff_toNat_le, uint64_ofNat_toNat_of_le clampedNat b.capacity hcl]
      exact hcl

/-- `TokenBucket.refill` preserves `capacity`, is non-decreasing when `b.tokens ≤ b.capacity`,
and never adds more than `floor((nowMs - lastRefillMs) * refillPerSec / 1000)` tokens. -/
theorem tokenBucket_refill_monotone_and_bounded (b : TokenBucket) (nowMs : UInt64)
    (hle : b.tokens ≤ b.capacity) :
    (b.refill nowMs).capacity = b.capacity ∧
    b.tokens ≤ (b.refill nowMs).tokens ∧
    (b.refill nowMs).tokens.toNat ≤
      b.tokens.toNat + ((nowMs.toNat - b.lastRefillMs.toNat) * b.refillPerSec.toNat) / 1000 := by
  unfold TokenBucket.refill
  simp only [hle, ↓reduceIte]
  by_cases htime : nowMs ≤ b.lastRefillMs
  · simp only [htime, ↓reduceIte]
    exact ⟨trivial, UInt64.le_refl _, Nat.le_add_right _ _⟩
  · simp only [htime, ↓reduceIte]
    cases hzero : (((nowMs.toNat - b.lastRefillMs.toNat) * b.refillPerSec.toNat) / 1000 == 0) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨trivial, UInt64.le_refl _, Nat.le_add_right _ _⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let addedNat : Nat := ((nowMs.toNat - b.lastRefillMs.toNat) * b.refillPerSec.toNat) / 1000
      let sumNat : Nat := b.tokens.toNat + addedNat
      let clampedNat : Nat := if sumNat ≤ b.capacity.toNat then sumNat else b.capacity.toNat
      have hclCap : clampedNat ≤ b.capacity.toNat := by
        change (if sumNat ≤ b.capacity.toNat then sumNat else b.capacity.toNat) ≤ b.capacity.toNat
        split <;> omega
      have hclSum : clampedNat ≤ sumNat := by
        change (if sumNat ≤ b.capacity.toNat then sumNat else b.capacity.toNat) ≤ sumNat
        split <;> omega
      have hgeTok : b.tokens.toNat ≤ clampedNat := by
        have hb := UInt64.le_iff_toNat_le.mp hle
        change b.tokens.toNat ≤ (if b.tokens.toNat + addedNat ≤ b.capacity.toNat then b.tokens.toNat + addedNat else b.capacity.toNat)
        split <;> omega
      have htoNat : clampedNat.toUInt64.toNat = clampedNat :=
        uint64_ofNat_toNat_of_le clampedNat b.capacity hclCap
      refine ⟨trivial, ?_, ?_⟩
      · change b.tokens ≤ clampedNat.toUInt64
        rw [UInt64.le_iff_toNat_le, htoNat]; exact hgeTok
      · change clampedNat.toUInt64.toNat ≤ b.tokens.toNat + addedNat
        rw [htoNat]; exact hclSum

/-- **Token Bucket Allow Soundness (`tokenBucket_allow_sound`)**:
Whenever `b.allow cost nowMs` returns `(b', true)`:
1. `cost ≤ (b.refill nowMs).tokens` (no underflow!),
2. exact token conservation: `b'.tokens.toNat + cost.toNat = (b.refill nowMs).tokens.toNat`,
3. `b'.tokens ≤ b.capacity` (never exceeds capacity!). -/
theorem tokenBucket_allow_sound (b : TokenBucket) (cost nowMs : UInt64)
    (hok : (b.allow cost nowMs).2 = true) :
    cost ≤ (b.refill nowMs).tokens ∧
    (b.allow cost nowMs).1.tokens.toNat + cost.toNat = (b.refill nowMs).tokens.toNat ∧
    (b.allow cost nowMs).1.tokens ≤ b.capacity := by
  unfold TokenBucket.allow at hok ⊢
  dsimp only at hok ⊢
  by_cases hle : cost ≤ (b.refill nowMs).tokens
  · have hsub := UInt64.toNat_sub_of_le (b.refill nowMs).tokens cost hle
    have hleNat := UInt64.le_iff_toNat_le.mp hle
    have hcap := UInt64.le_iff_toNat_le.mp (tokenBucket_refill_le_capacity b nowMs)
    refine ⟨hle, ?_, ?_⟩
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte]; rw [UInt64.le_iff_toNat_le, hsub]; omega
  · simp only [hle, ↓reduceIte] at hok
    cases hok

/-- When `b.allow cost nowMs` returns `false`, `cost` strictly exceeded refilled tokens,
no tokens were consumed, and `tokens ≤ capacity` still holds. -/
theorem tokenBucket_allow_false_insufficient (b : TokenBucket) (cost nowMs : UInt64)
    (hfail : (b.allow cost nowMs).2 = false) :
    (b.refill nowMs).tokens < cost ∧
    (b.allow cost nowMs).1 = b.refill nowMs ∧
    (b.allow cost nowMs).1.tokens ≤ b.capacity := by
  unfold TokenBucket.allow at hfail ⊢
  dsimp only at hfail ⊢
  by_cases hle : cost ≤ (b.refill nowMs).tokens
  · simp only [hle, ↓reduceIte] at hfail
    cases hfail
  · have hlt : (b.refill nowMs).tokens < cost := by
      rw [UInt64.lt_iff_toNat_lt]
      have hnot : ¬ (cost.toNat ≤ (b.refill nowMs).tokens.toNat) :=
        fun h => hle (UInt64.le_iff_toNat_le.mpr h)
      omega
    refine ⟨hlt, ?_, ?_⟩
    · simp only [hle, ↓reduceIte]
    · simp only [hle, ↓reduceIte]; exact tokenBucket_refill_le_capacity b nowMs

/-- `EdgeGate.allowRequest` always keeps the global bucket within capacity and admits only when
global refilled tokens cover `cost`. -/
theorem edgeGate_allowRequest_preserves_global_capacity (g : EdgeGate) (clientKey : String)
    (cost nowMs : UInt64) :
    (g.allowRequest clientKey cost nowMs).1.globalBucket.tokens ≤ g.globalBucket.capacity ∧
    ((g.allowRequest clientKey cost nowMs).2 = true → cost ≤ (g.globalBucket.refill nowMs).tokens) := by
  unfold EdgeGate.allowRequest
  dsimp only
  cases hg : g.globalBucket.allow cost nowMs with
  | mk gb1 gOk =>
    have hg1 : gb1 = (g.globalBucket.allow cost nowMs).1 := by rw [hg]
    have hg2 : gOk = (g.globalBucket.allow cost nowMs).2 := by rw [hg]
    cases gOk with
    | false =>
      have hfail := tokenBucket_allow_false_insufficient g.globalBucket cost nowMs hg2.symm
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨by rw [hg1]; exact hfail.2.2, fun h => by cases h⟩
    | true =>
      have hok := tokenBucket_allow_sound g.globalBucket cost nowMs hg2.symm
      have href := tokenBucket_refill_le_capacity g.globalBucket nowMs
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases findClientIdx g.clients (Blake2b.hash256 clientKey.toUTF8) with
      | some idx =>
        by_cases hlt : idx < g.clients.size
        · simp only [hlt, ↓reduceIte]
          cases hc : (g.clients[idx]!.bucket.allow cost nowMs) with
          | mk cb1 cOk =>
            cases cOk with
            | true =>
              simp only [↓reduceIte]
              exact ⟨by rw [hg1]; exact hok.2.2, fun _ => hok.1⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨href, fun h => by cases h⟩
        · simp only [hlt, ↓reduceIte]
          exact ⟨href, fun h => by cases h⟩
      | none =>
        cases hc : ((TokenBucket.init g.defaultCapacity g.defaultRefillPerSec nowMs).allow cost nowMs) with
        | mk cb1 cOk =>
          cases cOk with
          | true =>
            simp only [↓reduceIte]
            exact ⟨by rw [hg1]; exact hok.2.2, fun _ => hok.1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨href, fun h => by cases h⟩

theorem upstreamRole_eq_iff (a b : UpstreamRole) : UpstreamRole.eq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [UpstreamRole.eq]

/-- **Upstream Scan Soundness (`pickFromRole_sound`)**:
Any index returned by `pickFromRole` is in bounds, has the requested role, and is available
at `nowMs`. -/
theorem pickFromRole_sound (ups : Array UpstreamNode) (wantRole : UpstreamRole)
    (cursor : Nat) (nowMs : UInt64) (idx : Nat)
    (h : pickFromRole ups wantRole cursor nowMs = some idx) :
    ∃ (hi : idx < ups.size),
      (ups[idx]'hi).role = wantRole ∧ (ups[idx]'hi).isAvailable nowMs = true := by
  unfold pickFromRole at h
  simp only [Id.run, pure, bind, range_forIn_eq_range'] at h
  cases hn : (ups.size == 0) with
  | true =>
    rw [hn] at h
    simp at h
  | false =>
    rw [hn] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hpos : 0 < ups.size := by
      have : ups.size ≠ 0 := fun hz => by simp [hz] at hn
      omega
    have hstep : ∃ step, step ∈ List.range' 0 ups.size ∧
        (UpstreamRole.eq ups[(cursor % ups.size + step) % ups.size]!.role wantRole &&
          ups[(cursor % ups.size + step) % ups.size]!.isAvailable nowMs) = true ∧
        (cursor % ups.size + step) % ups.size = idx := by
      generalize List.range' 0 ups.size = xs at h ⊢
      induction xs with
      | nil => simp at h
      | cons a tl ih =>
        simp only [List.forIn_cons] at h
        cases hp : (UpstreamRole.eq ups[(cursor % ups.size + a) % ups.size]!.role wantRole &&
            ups[(cursor % ups.size + a) % ups.size]!.isAvailable nowMs)
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, bind] at h
          obtain ⟨s, hs, hcond, heq⟩ := ih h
          exact ⟨s, List.Mem.tail a hs, hcond, heq⟩
        · simp only [hp, ↓reduceIte, pure, bind] at h
          cases h
          exact ⟨a, List.Mem.head tl, hp, rfl⟩
    obtain ⟨step, _, hcond, hidxEq⟩ := hstep
    rw [Bool.and_eq_true] at hcond
    have hlt : idx < ups.size := by
      rw [← hidxEq]
      exact Nat.mod_lt _ hpos
    rw [hidxEq, getElem!_pos ups idx hlt] at hcond
    exact ⟨hlt, (upstreamRole_eq_iff _ _).mp hcond.1, hcond.2⟩

/-- **Upstream Scan Completeness (`pickFromRole_complete`)**:
If ANY upstream in `ups` has role `wantRole` and `isAvailable nowMs = true`, then
`pickFromRole` is guaranteed to find an available upstream of `wantRole`. -/
theorem pickFromRole_complete (ups : Array UpstreamNode) (wantRole : UpstreamRole)
    (cursor : Nat) (nowMs : UInt64)
    (hex : ∃ (j : Nat) (hj : j < ups.size), (ups[j]'hj).role = wantRole ∧ (ups[j]'hj).isAvailable nowMs = true) :
    ∃ idx, pickFromRole ups wantRole cursor nowMs = some idx := by
  obtain ⟨j, hj, hrole, havail⟩ := hex
  have hpos : 0 < ups.size := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have hne : (ups.size == 0) = false := by
    cases h : ups.size with
    | zero => omega
    | succ _ => rfl
  unfold pickFromRole
  simp only [Id.run, pure, bind, range_forIn_eq_range', hne, Bool.false_eq_true, ↓reduceIte]
  let base := cursor % ups.size
  have hbase : base < ups.size := Nat.mod_lt cursor hpos
  let step : Nat := if base ≤ j then j - base else ups.size + j - base
  have hstepLt : step < ups.size := by
    change (if base ≤ j then j - base else ups.size + j - base) < ups.size
    split <;> omega
  have hmod : (cursor % ups.size + step) % ups.size = j := by
    change (base + if base ≤ j then j - base else ups.size + j - base) % ups.size = j
    split
    · have heq : base + (j - base) = j := by omega
      rw [heq, Nat.mod_eq_of_lt hj]
    · have heq : base + (ups.size + j - base) = ups.size + j := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  have hmemStep : ∃ s, s ∈ List.range' 0 ups.size ∧
      (UpstreamRole.eq ups[(cursor % ups.size + s) % ups.size]!.role wantRole &&
        ups[(cursor % ups.size + s) % ups.size]!.isAvailable nowMs) = true := by
    refine ⟨step, ?_, ?_⟩
    · rw [List.mem_range']
      exact ⟨step, hstepLt, by simp⟩
    · rw [hmod, getElem!_pos ups j hj, Bool.and_eq_true]
      exact ⟨(upstreamRole_eq_iff _ _).mpr hrole, havail⟩
  generalize List.range' 0 ups.size = xs at hmemStep ⊢
  induction xs with
  | nil =>
    obtain ⟨_, hm, _⟩ := hmemStep
    cases hm
  | cons a tl ih =>
    simp only [List.forIn_cons]
    cases hp : (UpstreamRole.eq ups[(cursor % ups.size + a) % ups.size]!.role wantRole &&
        ups[(cursor % ups.size + a) % ups.size]!.isAvailable nowMs)
    · simp only [Bool.false_eq_true, ↓reduceIte, bind]
      apply ih
      obtain ⟨s, hmem, hs⟩ := hmemStep
      cases hmem with
      | head => rw [hp] at hs; cases hs
      | tail _ htl => exact ⟨s, htl, hs⟩
    · simp only [↓reduceIte, pure, bind]
      exact ⟨(cursor % ups.size + a) % ups.size, rfl⟩

/-- **Automatic Backup Fallback (`upstream_fallback_selects_healthy_backup`)**:
When NO primary upstream is available at `nowMs` and AT LEAST ONE backup upstream is available
at `nowMs`, `UpstreamPool.pickUpstream` strictly selects a healthy `.backup` upstream. -/
theorem upstream_fallback_selects_healthy_backup (pool : UpstreamPool) (nowMs : UInt64)
    (hNoPrim : ∀ i (hi : i < pool.upstreams.size),
      (pool.upstreams[i]'hi).role = .primary → (pool.upstreams[i]'hi).isAvailable nowMs = false)
    (hHasBak : ∃ (j : Nat) (hj : j < pool.upstreams.size),
      (pool.upstreams[j]'hj).role = .backup ∧ (pool.upstreams[j]'hj).isAvailable nowMs = true) :
    ∃ idx u,
      (pool.pickUpstream nowMs).2 = some (idx, u) ∧
      u.role = .backup ∧
      u.isAvailable nowMs = true := by
  have hPrimNone : pickFromRole pool.upstreams .primary pool.nextPrimaryCursor nowMs = none := by
    cases hp : pickFromRole pool.upstreams .primary pool.nextPrimaryCursor nowMs with
    | none => rfl
    | some idx =>
      obtain ⟨hi, hrole, hav⟩ := pickFromRole_sound pool.upstreams .primary pool.nextPrimaryCursor nowMs idx hp
      have hf := hNoPrim idx hi hrole
      rw [hf] at hav
      cases hav
  obtain ⟨idx, hBakSome⟩ := pickFromRole_complete pool.upstreams .backup pool.nextBackupCursor nowMs hHasBak
  obtain ⟨hi, hrole, hav⟩ := pickFromRole_sound pool.upstreams .backup pool.nextBackupCursor nowMs idx hBakSome
  unfold UpstreamPool.pickUpstream
  rw [hPrimNone, hBakSome]
  dsimp only
  refine ⟨idx, pool.upstreams[idx]!, rfl, ?_, ?_⟩
  · rw [getElem!_pos pool.upstreams idx hi]; exact hrole
  · rw [getElem!_pos pool.upstreams idx hi]; exact hav

/-- `UpstreamPool.pickUpstream` NEVER returns an unhealthy/unavailable upstream. -/
theorem upstream_pick_never_unhealthy (pool : UpstreamPool) (nowMs : UInt64)
    (idx : Nat) (u : UpstreamNode)
    (h : (pool.pickUpstream nowMs).2 = some (idx, u)) :
    u.isAvailable nowMs = true := by
  unfold UpstreamPool.pickUpstream at h
  cases hp : pickFromRole pool.upstreams .primary pool.nextPrimaryCursor nowMs with
  | some pIdx =>
    rw [hp] at h
    dsimp only at h
    cases h
    obtain ⟨hi, _, hav⟩ := pickFromRole_sound pool.upstreams .primary pool.nextPrimaryCursor nowMs idx hp
    rw [getElem!_pos pool.upstreams idx hi]; exact hav
  | none =>
    rw [hp] at h
    cases hb : pickFromRole pool.upstreams .backup pool.nextBackupCursor nowMs with
    | some bIdx =>
      rw [hb] at h
      dsimp only at h
      cases h
      obtain ⟨hi, _, hav⟩ := pickFromRole_sound pool.upstreams .backup pool.nextBackupCursor nowMs idx hb
      rw [getElem!_pos pool.upstreams idx hi]; exact hav
    | none =>
      rw [hb] at h
      cases h

/-- Whenever ANY upstream (primary or backup) is available at `nowMs`, `pickUpstream`
is guaranteed to return an available upstream (never returns `none`). -/
theorem upstream_pick_complete_when_any_available (pool : UpstreamPool) (nowMs : UInt64)
    (hex : ∃ (j : Nat) (hj : j < pool.upstreams.size), (pool.upstreams[j]'hj).isAvailable nowMs = true) :
    ∃ idx u, (pool.pickUpstream nowMs).2 = some (idx, u) ∧ u.isAvailable nowMs = true := by
  obtain ⟨j, hj, hav⟩ := hex
  cases hr : (pool.upstreams[j]'hj).role with
  | primary =>
    obtain ⟨idx, hp⟩ := pickFromRole_complete pool.upstreams .primary pool.nextPrimaryCursor nowMs ⟨j, hj, hr, hav⟩
    obtain ⟨hi, _, hav'⟩ := pickFromRole_sound pool.upstreams .primary pool.nextPrimaryCursor nowMs idx hp
    unfold UpstreamPool.pickUpstream
    rw [hp]
    dsimp only
    exact ⟨idx, pool.upstreams[idx]!, rfl, by rw [getElem!_pos pool.upstreams idx hi]; exact hav'⟩
  | backup =>
    cases hp : pickFromRole pool.upstreams .primary pool.nextPrimaryCursor nowMs with
    | some pIdx =>
      obtain ⟨hi, _, hav'⟩ := pickFromRole_sound pool.upstreams .primary pool.nextPrimaryCursor nowMs pIdx hp
      unfold UpstreamPool.pickUpstream
      rw [hp]
      dsimp only
      exact ⟨pIdx, pool.upstreams[pIdx]!, rfl, by rw [getElem!_pos pool.upstreams pIdx hi]; exact hav'⟩
    | none =>
      obtain ⟨bIdx, hb⟩ := pickFromRole_complete pool.upstreams .backup pool.nextBackupCursor nowMs ⟨j, hj, hr, hav⟩
      obtain ⟨hi, _, hav'⟩ := pickFromRole_sound pool.upstreams .backup pool.nextBackupCursor nowMs bIdx hb
      unfold UpstreamPool.pickUpstream
      rw [hp, hb]
      dsimp only
      exact ⟨bIdx, pool.upstreams[bIdx]!, rfl, by rw [getElem!_pos pool.upstreams bIdx hi]; exact hav'⟩

/-- Primary preference: if any primary is available at `nowMs`, `pickUpstream` strictly picks a primary. -/
theorem upstream_prefers_healthy_primary (pool : UpstreamPool) (nowMs : UInt64)
    (hPrim : ∃ (j : Nat) (hj : j < pool.upstreams.size),
      (pool.upstreams[j]'hj).role = .primary ∧ (pool.upstreams[j]'hj).isAvailable nowMs = true) :
    ∃ idx u,
      (pool.pickUpstream nowMs).2 = some (idx, u) ∧
      u.role = .primary ∧
      u.isAvailable nowMs = true := by
  obtain ⟨idx, hp⟩ := pickFromRole_complete pool.upstreams .primary pool.nextPrimaryCursor nowMs hPrim
  obtain ⟨hi, hrole, hav⟩ := pickFromRole_sound pool.upstreams .primary pool.nextPrimaryCursor nowMs idx hp
  unfold UpstreamPool.pickUpstream
  rw [hp]
  dsimp only
  exact ⟨idx, pool.upstreams[idx]!, rfl,
    by rw [getElem!_pos pool.upstreams idx hi]; exact hrole,
    by rw [getElem!_pos pool.upstreams idx hi]; exact hav⟩

/-- **TLS Cert Hot-Reload Monotonicity (`certSlot_reload_monotone`)**:
`CertSlot.tryReload` NEVER decreases the certificate generation counter. -/
theorem certSlot_reload_monotone (slot : CertSlot) (candidateGen : UInt64)
    (certPem : ByteArray) (notBeforeMs notAfterMs nowMs : UInt64) :
    slot.generation ≤ (slot.tryReload candidateGen certPem notBeforeMs notAfterMs nowMs).1.generation := by
  unfold CertSlot.tryReload
  by_cases hgen : candidateGen ≤ slot.generation
  · simp [hgen]
  · simp only [hgen, ↓reduceIte]
    split
    · exact UInt64.le_refl _
    · split
      · exact UInt64.le_refl _
      · dsimp only
        rw [UInt64.le_iff_toNat_le]
        have hnot : ¬ (candidateGen.toNat ≤ slot.generation.toNat) :=
          fun h => hgen (UInt64.le_iff_toNat_le.mpr h)
        omega

/-- Every accepted TLS cert reload strictly increases `generation` to `candidateGen`. -/
theorem certSlot_reload_strict_on_accept (slot : CertSlot) (candidateGen : UInt64)
    (certPem : ByteArray) (notBeforeMs notAfterMs nowMs : UInt64)
    (hok : (slot.tryReload candidateGen certPem notBeforeMs notAfterMs nowMs).2 = true) :
    slot.generation < (slot.tryReload candidateGen certPem notBeforeMs notAfterMs nowMs).1.generation ∧
    (slot.tryReload candidateGen certPem notBeforeMs notAfterMs nowMs).1.generation = candidateGen := by
  unfold CertSlot.tryReload at hok ⊢
  by_cases hgen : candidateGen ≤ slot.generation
  · simp [hgen] at hok
  · simp only [hgen, ↓reduceIte] at hok ⊢
    cases hempty : (certPem.size == 0) with
    | true => simp [hempty] at hok
    | false =>
      simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      cases hwin : (decide (notAfterMs ≤ notBeforeMs) || decide (nowMs ≥ notAfterMs)) with
      | true => simp [hwin] at hok
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt : slot.generation < candidateGen := by
          rw [UInt64.lt_iff_toNat_lt]
          have hnot : ¬ (candidateGen.toNat ≤ slot.generation.toNat) :=
            fun h => hgen (UInt64.le_iff_toNat_le.mpr h)
          omega
        exact ⟨hlt, trivial⟩

/-- Any rollback/replay reload (`candidateGen ≤ slot.generation`) is strictly rejected and
leaves `slot` untouched. -/
theorem certSlot_reload_rejects_rollback (slot : CertSlot) (candidateGen : UInt64)
    (certPem : ByteArray) (notBeforeMs notAfterMs nowMs : UInt64)
    (hroll : candidateGen ≤ slot.generation) :
    slot.tryReload candidateGen certPem notBeforeMs notAfterMs nowMs = (slot, false) := by
  unfold CertSlot.tryReload
  simp [hroll]

-- ============================================================================
-- Section 3: `Sui.Standby` — Lease Mutual Exclusion & Fencing Token Safety
-- ============================================================================

theorem holderIdOfName_nonzero (name : String) : holderIdOfName name ≠ 0 := by
  unfold holderIdOfName
  dsimp only
  cases h : (Fast.le64 (Blake2b.hash256 name.toUTF8) 0 == 0) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro hz
    rw [hz] at h
    cases h

/-- Core well-formedness invariant of `LeaseStore`:
whenever a lease `l` is present, its holder is non-zero, its fencing token is positive and
equals `s.highestFencingToken`, and `l.acquiredAtMs < l.expiresAtMs`. -/
def LeaseStoreInv (s : LeaseStore) : Prop :=
  match s.current with
  | none => True
  | some l =>
    l.holderId ≠ 0 ∧
    0 < l.fencingToken ∧
    l.fencingToken = s.highestFencingToken ∧
    l.acquiredAtMs < l.expiresAtMs

theorem leaseStore_init_inv (maxLeaseMs : UInt64) :
    LeaseStoreInv (LeaseStore.init maxLeaseMs) := by
  simp [LeaseStoreInv, LeaseStore.init]

/-- Helper properties of `grantNewLease`. -/
private theorem grantNewLease_props (s : LeaseStore) (nodeId leaseMs nowMs : UInt64)
    (hinv : LeaseStoreInv s) :
    LeaseStoreInv (grantNewLease s nodeId leaseMs nowMs).1 ∧
    s.highestFencingToken ≤ (grantNewLease s nodeId leaseMs nowMs).1.highestFencingToken ∧
    (∀ newLease,
      (grantNewLease s nodeId leaseMs nowMs).2 = .acquired newLease →
      newLease.holderId = nodeId ∧
      newLease.fencingToken = s.highestFencingToken + 1 ∧
      s.highestFencingToken < newLease.fencingToken ∧
      (grantNewLease s nodeId leaseMs nowMs).1.highestFencingToken = newLease.fencingToken ∧
      (grantNewLease s nodeId leaseMs nowMs).1.current = some newLease ∧
      newLease.isActiveAt nowMs = true) := by
  unfold grantNewLease
  cases hp : (nodeId == 0 || leaseMs == 0 || decide (leaseMs > s.maxLeaseMs)) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hinv, UInt64.le_refl _, fun _ h => by cases h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hov : (decide (0xFFFFFFFFFFFFFFFF - nowMs < leaseMs) ||
        s.highestFencingToken == 0xFFFFFFFFFFFFFFFF) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hinv, UInt64.le_refl _, fun _ h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hNodeNz : nodeId ≠ 0 := fun hz => by simp [hz] at hp
      have hLeaseNz : leaseMs ≠ 0 := fun hz => by simp [hz] at hp
      have hNoExpOv : ¬ (0xFFFFFFFFFFFFFFFF - nowMs < leaseMs) := fun hlt => by simp [hlt] at hov
      have hTokNeMax : s.highestFencingToken ≠ 0xFFFFFFFFFFFFFFFF := fun heq => by simp [heq] at hov
      have hTokInc : s.highestFencingToken < s.highestFencingToken + 1 :=
        uint64_lt_add_one s.highestFencingToken hTokNeMax
      have hTokPos : (0 : UInt64) < s.highestFencingToken + 1 := by
        rw [UInt64.lt_iff_toNat_lt, uint64_add_one_toNat s.highestFencingToken hTokNeMax]
        exact Nat.succ_pos _
      have hExpGt : nowMs < nowMs + leaseMs := by
        rw [UInt64.lt_iff_toNat_lt, uint64_add_toNat_no_overflow nowMs leaseMs hNoExpOv]
        have hpos := uint64_pos_of_ne_zero leaseMs hLeaseNz
        omega
      refine ⟨?_, UInt64.le_of_lt hTokInc, ?_⟩
      · simp [LeaseStoreInv, hNodeNz, hTokPos, hExpGt]
      · intro newLease heq
        cases heq
        refine ⟨rfl, rfl, hTokInc, rfl, rfl, ?_⟩
        unfold Lease.isActiveAt
        simp [hNodeNz, hExpGt]

/-- **Lease Mutual Exclusion Theorem (`lease_mutual_exclusion`)**:
If an active lease `l` exists at `nowMs` (`l.holderId ≠ 0` and `nowMs < l.expiresAtMs`),
then `tryAcquire` by ANY different node `other ≠ l.holderId` (and in fact any node)
STRICTLY FAILS with `.rejectedActiveLease l.holderId l.expiresAtMs` and leaves the
entire `LeaseStore` (including `current = some l`) completely unchanged! -/
theorem lease_mutual_exclusion (s : LeaseStore) (l : Lease) (other leaseMs nowMs : UInt64)
    (hcur : s.current = some l)
    (hvalidHolder : l.holderId ≠ 0)
    (hunexpired : nowMs < l.expiresAtMs)
    (_hdiff : other ≠ l.holderId) :
    s.tryAcquire other leaseMs nowMs = (s, .rejectedActiveLease l.holderId l.expiresAtMs) := by
  unfold LeaseStore.tryAcquire
  rw [hcur]
  have hact : l.isActiveAt nowMs = true := by
    unfold Lease.isActiveAt
    simp [hvalidHolder, hunexpired]
  simp [hact]

/-- **Split-Brain Impossibility (`no_two_distinct_active_holders`)**:
At any timestamp `nowMs`, two actions authorized by `validateFencingAction` MUST belong to
the EXACT SAME `holderId` and `fencingToken`. -/
theorem no_two_distinct_active_holders (s : LeaseStore) (h1 t1 h2 t2 nowMs : UInt64)
    (ha1 : s.validateFencingAction h1 t1 nowMs = true)
    (ha2 : s.validateFencingAction h2 t2 nowMs = true) :
    h1 = h2 ∧ t1 = t2 := by
  unfold LeaseStore.validateFencingAction at ha1 ha2
  cases hv1 : s.validateFencingToken t1 <;> rw [hv1] at ha1
  · cases ha1
  cases hv2 : s.validateFencingToken t2 <;> rw [hv2] at ha2
  · cases ha2
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha1 ha2
  cases hcur : s.current with
  | none => rw [hcur] at ha1; cases ha1
  | some l =>
    rw [hcur] at ha1 ha2
    simp only [Bool.and_eq_true, beq_iff_eq] at ha1 ha2
    exact ⟨ha1.1.1.symm.trans ha2.1.1, ha1.1.2.symm.trans ha2.1.2⟩

/-- **Fencing Token Strict Monotonicity on Takeover (`lease_takeover_strictly_increments_fencing`)**:
Every successful `tryAcquire` strictly increments `fencingToken` (`new.fencingToken = old.highestFencingToken + 1`),
and when taking over from a previous lease `old` under `LeaseStoreInv`, strictly satisfies
`old.fencingToken < new.fencingToken`! -/
theorem lease_takeover_strictly_increments_fencing
    (s s' : LeaseStore) (nodeId leaseMs nowMs : UInt64) (newLease : Lease)
    (hinv : LeaseStoreInv s)
    (hacq : s.tryAcquire nodeId leaseMs nowMs = (s', .acquired newLease)) :
    newLease.fencingToken = s.highestFencingToken + 1 ∧
    s.highestFencingToken < newLease.fencingToken ∧
    s'.highestFencingToken = newLease.fencingToken ∧
    s'.current = some newLease ∧
    LeaseStoreInv s' ∧
    (∀ old, s.current = some old → old.fencingToken < newLease.fencingToken) := by
  have hgp := grantNewLease_props s nodeId leaseMs nowMs hinv
  unfold LeaseStore.tryAcquire at hacq
  cases hcur : s.current with
  | none =>
    rw [hcur] at hacq
    dsimp only at hacq
    have h1 : s' = (grantNewLease s nodeId leaseMs nowMs).1 := by rw [hacq]
    have h2 : (grantNewLease s nodeId leaseMs nowMs).2 = .acquired newLease := by rw [hacq]
    obtain ⟨_, htokEq, htokGt, hhiEq, hcurEq, _⟩ := hgp.2.2 newLease h2
    refine ⟨htokEq, htokGt, by rw [h1]; exact hhiEq, by rw [h1]; exact hcurEq,
      by rw [h1]; exact hgp.1, ?_⟩
    intro old hsome
    cases hsome
  | some old =>
    rw [hcur] at hacq
    dsimp only at hacq
    cases hact : old.isActiveAt nowMs with
    | true =>
      rw [hact] at hacq
      simp at hacq
    | false =>
      rw [hact] at hacq
      simp only [Bool.false_eq_true, ↓reduceIte] at hacq
      have h1 : s' = (grantNewLease s nodeId leaseMs nowMs).1 := by rw [hacq]
      have h2 : (grantNewLease s nodeId leaseMs nowMs).2 = .acquired newLease := by rw [hacq]
      obtain ⟨_, htokEq, htokGt, hhiEq, hcurEq, _⟩ := hgp.2.2 newLease h2
      have holdEq : old.fencingToken = s.highestFencingToken := by
        unfold LeaseStoreInv at hinv
        rw [hcur] at hinv
        exact hinv.2.2.1
      refine ⟨htokEq, htokGt, by rw [h1]; exact hhiEq, by rw [h1]; exact hcurEq,
        by rw [h1]; exact hgp.1, ?_⟩
      intro old' hsome
      cases hsome
      rw [holdEq]
      exact htokGt

/-- **Global Monotonicity & Invariant Preservation** across `tryAcquire`, `tryRenew`, `release`,
`requestHandoff`, and `completeHandoff`. -/
theorem leaseStore_tryAcquire_inv_and_mono (s : LeaseStore) (nodeId leaseMs nowMs : UInt64)
    (hinv : LeaseStoreInv s) :
    LeaseStoreInv (s.tryAcquire nodeId leaseMs nowMs).1 ∧
    s.highestFencingToken ≤ (s.tryAcquire nodeId leaseMs nowMs).1.highestFencingToken := by
  have hgp := grantNewLease_props s nodeId leaseMs nowMs hinv
  unfold LeaseStore.tryAcquire
  cases s.current with
  | none => exact ⟨hgp.1, hgp.2.1⟩
  | some l =>
    dsimp only
    cases hact : l.isActiveAt nowMs with
    | true => simp only [↓reduceIte]; exact ⟨hinv, UInt64.le_refl _⟩
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hgp.1, hgp.2.1⟩

theorem leaseStore_tryRenew_inv_and_mono (s : LeaseStore) (nodeId token leaseMs nowMs : UInt64)
    (hinv : LeaseStoreInv s) :
    LeaseStoreInv (s.tryRenew nodeId token leaseMs nowMs).1 ∧
    s.highestFencingToken ≤ (s.tryRenew nodeId token leaseMs nowMs).1.highestFencingToken := by
  unfold LeaseStore.tryRenew
  split
  · exact ⟨hinv, UInt64.le_refl _⟩
  · split
    · exact ⟨hinv, UInt64.le_refl _⟩
    · cases hcur : s.current with
      | none => exact ⟨hinv, UInt64.le_refl _⟩
      | some l =>
        dsimp only
        split
        · exact ⟨hinv, UInt64.le_refl _⟩
        · split
          · exact ⟨hinv, UInt64.le_refl _⟩
          · split
            · exact ⟨hinv, UInt64.le_refl _⟩
            · dsimp only
              unfold LeaseStoreInv at hinv ⊢
              rw [hcur] at hinv
              rcases hinv with ⟨hh, hpos, htok, hexp⟩
              refine ⟨⟨hh, hpos, htok, ?_⟩, UInt64.le_refl _⟩
              dsimp only
              split
              · rename_i hge
                exact UInt64.lt_of_lt_of_le hexp hge
              · exact hexp

theorem leaseStore_release_inv_and_mono (s : LeaseStore) (nodeId token : UInt64)
    (hinv : LeaseStoreInv s) :
    LeaseStoreInv (s.release nodeId token).1 ∧
    s.highestFencingToken ≤ (s.release nodeId token).1.highestFencingToken := by
  unfold LeaseStore.release
  cases s.current with
  | none => exact ⟨hinv, UInt64.le_refl _⟩
  | some l =>
    dsimp only
    split
    · exact ⟨hinv, UInt64.le_refl _⟩
    · split
      · exact ⟨hinv, UInt64.le_refl _⟩
      · exact ⟨by simp [LeaseStoreInv], UInt64.le_refl _⟩

theorem leaseStore_requestHandoff_inv_and_mono (s : LeaseStore) (fromId token toId nowMs : UInt64)
    (hinv : LeaseStoreInv s) :
    LeaseStoreInv (s.requestHandoff fromId token toId nowMs).1 ∧
    s.highestFencingToken ≤ (s.requestHandoff fromId token toId nowMs).1.highestFencingToken := by
  unfold LeaseStore.requestHandoff
  split
  · exact ⟨hinv, UInt64.le_refl _⟩
  · split
    · exact ⟨hinv, UInt64.le_refl _⟩
    · exact ⟨hinv, UInt64.le_refl _⟩

/-- **Stale Primary Rejection Theorem (`stale_fencing_token_rejected`)**:
Any token strictly below `s.highestFencingToken` is strictly rejected by BOTH
`validateFencingToken` AND `validateFencingAction` (for every holder and timestamp). -/
theorem stale_fencing_token_rejected (s : LeaseStore) (staleToken : UInt64)
    (hstale : staleToken < s.highestFencingToken) :
    s.validateFencingToken staleToken = false ∧
    (∀ holderId nowMs, s.validateFencingAction holderId staleToken nowMs = false) := by
  have hnotGe : ¬ (staleToken ≥ s.highestFencingToken) := by
    intro hge
    have hlt := UInt64.lt_iff_toNat_lt.mp hstale
    have hle := UInt64.le_iff_toNat_le.mp hge
    omega
  have hval : s.validateFencingToken staleToken = false := by
    unfold LeaseStore.validateFencingToken
    simp [hnotGe]
  refine ⟨hval, ?_⟩
  intro holderId nowMs
  unfold LeaseStore.validateFencingAction
  simp [hval]

/-- **Permanent Stale-Primary Fencing (`stale_token_rejected_forever`)**:
Once a takeover `s.tryAcquire nodeId leaseMs nowMs = (s', .acquired newLease)` completes from
an earlier lease `old`, the old primary's fencing token is rejected in `s'` AND in EVERY future
store `sFuture` with `s'.highestFencingToken ≤ sFuture.highestFencingToken`! -/
theorem stale_token_rejected_forever
    (s s' sFuture : LeaseStore) (old newLease : Lease) (nodeId leaseMs nowMs : UInt64)
    (hinv : LeaseStoreInv s)
    (hcur : s.current = some old)
    (hacq : s.tryAcquire nodeId leaseMs nowMs = (s', .acquired newLease))
    (hmono : s'.highestFencingToken ≤ sFuture.highestFencingToken) :
    s'.validateFencingToken old.fencingToken = false ∧
    sFuture.validateFencingToken old.fencingToken = false ∧
    (∀ t, sFuture.validateFencingAction old.holderId old.fencingToken t = false) := by
  obtain ⟨_, _, hhiEq, _, _, hgt⟩ :=
    lease_takeover_strictly_increments_fencing s s' nodeId leaseMs nowMs newLease hinv hacq
  have hlt1 : old.fencingToken < s'.highestFencingToken := by
    rw [hhiEq]; exact hgt old hcur
  have hlt2 : old.fencingToken < sFuture.highestFencingToken :=
    UInt64.lt_of_lt_of_le hlt1 hmono
  exact ⟨(stale_fencing_token_rejected s' old.fencingToken hlt1).1,
    (stale_fencing_token_rejected sFuture old.fencingToken hlt2).1,
    fun t => (stale_fencing_token_rejected sFuture old.fencingToken hlt2).2 old.holderId t⟩

/-- **Zero-Downtime Graceful Handoff Theorem (`graceful_handoff_atomic_and_monotone`)**:
A successful `completeHandoff` atomically transfers leadership from `old` to `toId` with
ZERO unowned gap, strictly increments `fencingToken` (`newLease.fencingToken = old.fencingToken + 1`),
preserves `LeaseStoreInv`, and IMMEDIATELY fences off `old.fencingToken`! -/
theorem graceful_handoff_atomic_and_monotone
    (s s' : LeaseStore) (old newLease : Lease) (toId leaseMs nowMs : UInt64)
    (hinv : LeaseStoreInv s)
    (hcur : s.current = some old)
    (hho : s.completeHandoff toId leaseMs nowMs = (s', .handedOff newLease)) :
    s'.current = some newLease ∧
    newLease.holderId = toId ∧
    newLease.fencingToken = old.fencingToken + 1 ∧
    old.fencingToken < newLease.fencingToken ∧
    s'.highestFencingToken = newLease.fencingToken ∧
    LeaseStoreInv s' ∧
    s'.validateFencingToken old.fencingToken = false ∧
    s'.validateFencingAction toId newLease.fencingToken nowMs = true := by
  unfold LeaseStore.completeHandoff at hho
  cases hp : (toId == 0 || leaseMs == 0 || decide (leaseMs > s.maxLeaseMs)) with
  | true => rw [hp] at hho; simp at hho
  | false =>
    rw [hp] at hho
    simp only [Bool.false_eq_true, ↓reduceIte] at hho
    cases hov : (decide (0xFFFFFFFFFFFFFFFF - nowMs < leaseMs) ||
        s.highestFencingToken == 0xFFFFFFFFFFFFFFFF) with
    | true => rw [hov] at hho; simp at hho
    | false =>
      rw [hov] at hho
      simp only [Bool.false_eq_true, ↓reduceIte] at hho
      cases htgt : (s.handoffTarget != toId) with
      | true => rw [htgt] at hho; simp at hho
      | false =>
        rw [htgt] at hho
        simp only [Bool.false_eq_true, ↓reduceIte, hcur] at hho
        cases hsame : (old.holderId == toId) with
        | true => rw [hsame] at hho; simp at hho
        | false =>
          rw [hsame] at hho
          simp only [Bool.false_eq_true, ↓reduceIte] at hho
          have hToNz : toId ≠ 0 := fun hz => by simp [hz] at hp
          have hLeaseNz : leaseMs ≠ 0 := fun hz => by simp [hz] at hp
          have hNoExpOv : ¬ (0xFFFFFFFFFFFFFFFF - nowMs < leaseMs) := fun hlt => by simp [hlt] at hov
          have hTokNeMax : s.highestFencingToken ≠ 0xFFFFFFFFFFFFFFFF := fun heq => by simp [heq] at hov
          have holdEq : old.fencingToken = s.highestFencingToken := by
            unfold LeaseStoreInv at hinv
            rw [hcur] at hinv
            exact hinv.2.2.1
          have hTokInc : s.highestFencingToken < s.highestFencingToken + 1 :=
            uint64_lt_add_one s.highestFencingToken hTokNeMax
          have hTokPos : (0 : UInt64) < s.highestFencingToken + 1 := by
            rw [UInt64.lt_iff_toNat_lt, uint64_add_one_toNat s.highestFencingToken hTokNeMax]
            exact Nat.succ_pos _
          have hTokNz : s.highestFencingToken + 1 ≠ 0 := by
            intro hz
            rw [hz] at hTokPos
            exact UInt64.lt_irrefl _ hTokPos
          have hExpGt : nowMs < nowMs + leaseMs := by
            rw [UInt64.lt_iff_toNat_lt, uint64_add_toNat_no_overflow nowMs leaseMs hNoExpOv]
            have hpos := uint64_pos_of_ne_zero leaseMs hLeaseNz
            omega
          cases hho
          have hltOld : old.fencingToken < s.highestFencingToken + 1 := by
            rw [holdEq]; exact hTokInc
          refine ⟨rfl, rfl, by rw [holdEq], hltOld, rfl,
            by simp [LeaseStoreInv, hToNz, hTokPos, hExpGt], ?_, ?_⟩
          · exact (stale_fencing_token_rejected _ old.fencingToken hltOld).1
          · unfold LeaseStore.validateFencingAction LeaseStore.validateFencingToken Lease.isActiveAt
            simp [hTokNz, hToNz, hExpGt]

/-- `completeHandoff` unconditionally preserves `LeaseStoreInv` and fencing monotonicity. -/
theorem leaseStore_completeHandoff_inv_and_mono (s : LeaseStore) (toId leaseMs nowMs : UInt64)
    (hinv : LeaseStoreInv s) :
    LeaseStoreInv (s.completeHandoff toId leaseMs nowMs).1 ∧
    s.highestFencingToken ≤ (s.completeHandoff toId leaseMs nowMs).1.highestFencingToken := by
  unfold LeaseStore.completeHandoff
  cases hp : (toId == 0 || leaseMs == 0 || decide (leaseMs > s.maxLeaseMs)) with
  | true => simp only [↓reduceIte]; exact ⟨hinv, UInt64.le_refl _⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hov : (decide (0xFFFFFFFFFFFFFFFF - nowMs < leaseMs) ||
        s.highestFencingToken == 0xFFFFFFFFFFFFFFFF) with
    | true => simp only [↓reduceIte]; exact ⟨hinv, UInt64.le_refl _⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases htgt : (s.handoffTarget != toId) with
      | true => simp only [↓reduceIte]; exact ⟨hinv, UInt64.le_refl _⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hcur : s.current with
        | none => exact ⟨hinv, UInt64.le_refl _⟩
        | some old =>
          dsimp only
          cases hsame : (old.holderId == toId) with
          | true => simp only [↓reduceIte]; exact ⟨hinv, UInt64.le_refl _⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hToNz : toId ≠ 0 := fun hz => by simp [hz] at hp
            have hLeaseNz : leaseMs ≠ 0 := fun hz => by simp [hz] at hp
            have hNoExpOv : ¬ (0xFFFFFFFFFFFFFFFF - nowMs < leaseMs) := fun hlt => by simp [hlt] at hov
            have hTokNeMax : s.highestFencingToken ≠ 0xFFFFFFFFFFFFFFFF := fun heq => by simp [heq] at hov
            have hTokInc : s.highestFencingToken < s.highestFencingToken + 1 :=
              uint64_lt_add_one s.highestFencingToken hTokNeMax
            have hTokPos : (0 : UInt64) < s.highestFencingToken + 1 := by
              rw [UInt64.lt_iff_toNat_lt, uint64_add_one_toNat s.highestFencingToken hTokNeMax]
              exact Nat.succ_pos _
            have hExpGt : nowMs < nowMs + leaseMs := by
              rw [UInt64.lt_iff_toNat_lt, uint64_add_toNat_no_overflow nowMs leaseMs hNoExpOv]
              have hpos := uint64_pos_of_ne_zero leaseMs hLeaseNz
              omega
            exact ⟨by simp [LeaseStoreInv, hToNz, hTokPos, hExpGt], UInt64.le_of_lt hTokInc⟩

/-- **Automatic Demotion on Lease Expiry (`standby_controller_primary_demotes_on_expiry`)**:
A primary whose lease has expired (`c.leaseExpiresAtMs ≤ nowMs`) strictly demotes to `.standby`
with `heldToken = 0` on its next `tick`. -/
theorem standby_controller_primary_demotes_on_expiry
    (c : StandbyController) (store : LeaseStore) (nowMs : UInt64)
    (hprim : c.role = .primary) (hexp : c.leaseExpiresAtMs ≤ nowMs) :
    let res := c.tick store nowMs
    res.1.role = .standby ∧ res.1.heldToken = 0 ∧ res.2.2 = .demoted := by
  unfold StandbyController.tick
  rw [hprim]
  have hnotLt : ¬ (nowMs < c.leaseExpiresAtMs) := by
    intro hlt
    have h1 := UInt64.lt_iff_toNat_lt.mp hlt
    have h2 := UInt64.le_iff_toNat_le.mp hexp
    omega
  simp [hnotLt]

/-- **Automatic Demotion on Superseded Token (`standby_controller_primary_demotes_on_stale_token`)**:
A zombie primary holding a stale fencing token (`c.heldToken < store.highestFencingToken`)
strictly demotes to `.standby` on its next `tick`. -/
theorem standby_controller_primary_demotes_on_stale_token
    (c : StandbyController) (store : LeaseStore) (nowMs : UInt64)
    (hprim : c.role = .primary) (hstale : c.heldToken < store.highestFencingToken) :
    let res := c.tick store nowMs
    res.1.role = .standby ∧ res.1.heldToken = 0 ∧ res.2.2 = .demoted := by
  unfold StandbyController.tick
  rw [hprim]
  have hbad := (stale_fencing_token_rejected store c.heldToken hstale).2 c.nodeId nowMs
  simp [hbad]

/-- **Candidate Cannot Split-Brain Promote (`standby_controller_cannot_promote_while_active_lease`)**:
While any active lease exists in `store` at `nowMs`, a `.candidate` node NEVER promotes to `.primary`. -/
theorem standby_controller_cannot_promote_while_active_lease
    (c : StandbyController) (store : LeaseStore) (l : Lease) (nowMs : UInt64)
    (hcand : c.role = .candidate)
    (hcur : store.current = some l)
    (hvalid : l.holderId ≠ 0)
    (hunexp : nowMs < l.expiresAtMs) :
    (c.tick store nowMs).1.role ≠ .primary := by
  unfold StandbyController.tick
  rw [hcand]
  dsimp only
  split
  · simp
  · have hact : l.isActiveAt nowMs = true := by
      unfold Lease.isActiveAt
      simp [hvalid, hunexp]
    have hacq : store.tryAcquire c.nodeId c.cfg.leaseDurationMs nowMs =
        (store, .rejectedActiveLease l.holderId l.expiresAtMs) := by
      unfold LeaseStore.tryAcquire
      rw [hcur]
      simp [hact]
    rw [hacq]
    simp [hcand]

end Proofs.Zui.EdgeStandby
