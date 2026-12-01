import Proofs.Prelude
import Sui.ConsensusTypes
import Sui.ConsensusDag
import Sui.ConsensusCommitter
import Sui.ConsensusCore

/-!
# Formal Verification of Mysticeti DAG Consensus Engine (`Sui.Consensus*`)

Kernel-checked Lean 4.36.0 proofs covering ALL 4 Mysticeti production modules:
* `Sui.ConsensusTypes` — overflow-free quorum/validity arithmetic (`2*total/3 + 1`, `total/3 + 1`),
  **Byzantine Quorum Intersection Theorem** (any two quorums intersect in `≥ validityThreshold > total/3`
  stake and share an honest positive-stake validator under `< 1/3` Byzantine stake), `StakeTracker`
  exactness & no-double-counting, `BlockRef`/`Slot`/`CommitRef` equality & strict ordering,
  32-byte BLAKE2b-256 block/commit digest invariants, 35-byte `[8,0,2] ++ InnerBlockDigest` signing
  message invariants, and Ed25519 invalid-author guard.
* `Sui.ConsensusDag` — `ThresholdClock` unconditional round monotonicity, stale-block invariance,
  exact same-round quorum advancement, higher-round jump, `DagState` acceptance monotonicity &
  genesis/GC rejection guards, `gcBelow` monotonicity & eviction soundness, `setCommitted` idempotence,
  `isLinked` reflexivity, `BlockManager` invariants, and `LeaderSchedule` / `LeaderSwapTable` bounds.
* `Sui.ConsensusCommitter` — **Mysticeti Safety Theorems** directly over the executable committer:
  1. Exact blame characterization (`isBlame_iff_no_slot_ancestor`) and mutual exclusivity with
     `isVote` on valid round-`(r+1)` voting blocks (`isVote_and_isBlame_impossible`);
  2. Unique leader vote per voting block (`isVote_unique_leader`);
  3. **Mysticeti Certificate-vs-Blame Safety** (`mysticeti_certificate_and_blame_impossible`);
  4. **Mysticeti Direct-Decision Safety Theorem** (`mysticeti_direct_commit_and_direct_skip_impossible`):
     under `< 1/3` Byzantine stake and honest non-equivocation, a slot can NEVER have both a
     direct-commit support quorum and a direct-skip blame quorum;
  5. **Mysticeti Certificate Uniqueness Safety Theorem** (`mysticeti_no_equivocating_certificates`):
     no two distinct equivocating leader blocks at the same slot can both be certified;
  6. **Mysticeti Direct-Commit Prevents Indirect-Skip** (`mysticeti_direct_commit_prevents_indirect_skip`):
     any later anchor covering a quorum of decision-round blocks must see a certificate for a
     directly committed leader;
  7. **Linearizer** determinism, size preservation, below-GC guard, duplicate-freedom (`Nodup`),
     causal ancestor inclusion & ordering, commit timestamp monotonicity, and commit-index chaining;
  8. **CommitFinalizer** exact accepted/rejected transaction partitioning (`accepted + rejected = total`,
     strict disjointness, completeness) and strict commit-index & counter monotonicity.
* `Sui.ConsensusCore` — full `validateBlock` soundness (wrong-epoch, genesis-round, invalid-author,
  invalid-signature, ancestor bounds/order/round/uniqueness, parent-stake quorum, and timestamp
  monotonicity), `BlockVerdict.name` injectivity, `subDagsEqual` reflexivity, and
  **`ConsensusCore.tryPropose` Watermark Equivocation Safety**.

Zero `sorry`, zero custom `axiom`, zero `admit`, zero `native_decide`, zero `bv_decide`,
zero `unsafe`, zero `implemented_by`.
-/

namespace Proofs.Zui.Consensus

open Sui.Consensus

-- ============================================================================
-- Shared Loop & ByteArray Helpers
-- ============================================================================

private theorem list_forIn_inv {α β : Type}
    (l : List α) (s0 : β) (f : α → β → Id (ForInStep β))
    (P : List α → β → Prop) (Q : β → Prop)
    (hinit : P l s0)
    (hstep : ∀ x xs s, P (x :: xs) s →
      match (f x s : ForInStep β) with
      | .yield s' => P xs s'
      | .done s' => Q s')
    (hdone : ∀ s, P [] s → Q s) :
    Q (forIn (m := Id) l s0 f) := by
  induction l generalizing s0 with
  | nil => exact hdone s0 hinit
  | cons x xs ih =>
    have h := hstep x xs s0 hinit
    rw [List.forIn_cons]
    change Q (match (f x s0 : ForInStep β) with | .done s' => s' | .yield s' => forIn (m := Id) xs s' f)
    cases hf : (f x s0 : ForInStep β) with
    | done s' => rw [hf] at h; exact h
    | yield s' => rw [hf] at h; exact ih s' h

private theorem list_forIn_mem_inv {α β : Type}
    (l : List α) (s0 : β) (f : α → β → Id (ForInStep β))
    (P : List α → List α → β → Prop) (Q : β → Prop)
    (hinit : P [] l s0)
    (hstep : ∀ pref x xs s, pref ++ (x :: xs) = l → P pref (x :: xs) s →
      match (f x s : ForInStep β) with
      | .yield s' => P (pref ++ [x]) xs s'
      | .done s' => Q s')
    (hdone : ∀ s, P l [] s → Q s) :
    Q (forIn (m := Id) l s0 f) := by
  suffices h : ∀ rem pref s, pref ++ rem = l → P pref rem s → Q (forIn (m := Id) rem s f) by
    exact h l [] s0 rfl hinit
  intro rem
  induction rem with
  | nil =>
    intro pref s hsplit hp
    rw [List.append_nil] at hsplit
    subst hsplit
    exact hdone s hp
  | cons x xs ih =>
    intro pref s hsplit hp
    have hs := hstep pref x xs s hsplit hp
    rw [List.forIn_cons]
    change Q (match (f x s : ForInStep β) with | .done s' => s' | .yield s' => forIn (m := Id) xs s' f)
    cases hf : (f x s : ForInStep β) with
    | done s' => rw [hf] at hs; exact hs
    | yield s' =>
      rw [hf] at hs
      exact ih (pref ++ [x]) s' (by simpa [List.append_assoc] using hsplit) hs

private theorem array_forIn_eq_toList {α β : Type} (arr : Array α) (s0 : β)
    (f : α → β → Id (ForInStep β)) :
    (forIn (m := Id) arr s0 f : β) = (forIn (m := Id) arr.toList s0 f : β) := by
  simp [Array.forIn_toList]

private theorem range_zero_size (n : Nat) : [:n].size = n := by
  simp [Std.Legacy.Range.size]

private theorem range'_eq_cons_iff {a n : Nat} :
    ∀ {x xs}, x :: xs = List.range' a n → n > 0 ∧ x = a ∧ xs = List.range' (a + 1) (n - 1) := by
  cases n with
  | zero => intro _ _ h; simp at h
  | succ k =>
    intro x xs h
    simp only [List.range'_succ, List.cons.injEq] at h
    exact ⟨Nat.succ_pos k, h.1, by simpa using h.2⟩

private theorem range'_eq_nil_iff {a n : Nat} (h : [] = List.range' a n) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k => simp [List.range'_succ] at h

private theorem push16_size (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16
  rw [ByteArray.size_push, ByteArray.size_push]

private theorem push32_size (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32
  rw [push16_size, push16_size]

private theorem push64_size (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64
  rw [push32_size, push32_size]

private theorem blake2b_hash256_size (data : ByteArray) : (Blake2b.hash256 data).size = 32 := by
  unfold Blake2b.hash256 Blake2b.hash Fast.a64
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Blake2b.output
  simp only [Id.run, pure, ByteArray.size_extract, push64_size]
  change min 32 (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) - 0 = 32
  omega

private theorem byteArray_beq_iff (a b : ByteArray) : (a == b) = true ↔ a = b := by
  cases a with | mk ad =>
  cases b with | mk bd =>
  constructor
  · intro h
    have hd : ad = bd := beq_iff_eq.mp (h : (ad == bd) = true)
    cases hd; rfl
  · intro h
    cases h
    exact beq_self_eq_true _

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a with | ofBitVec av =>
  cases b with | ofBitVec bv =>
  congr 1
  exact BitVec.eq_of_toNat_eq h

-- ============================================================================
-- Section 1: Quorum/Validity Arithmetic, Byzantine Quorum Intersection & StakeTracker
-- ============================================================================

/-- Overflow-free `quorumThresholdOf total` equals exact `(2 * total) / 3 + 1` for all `total > 0`. -/
theorem quorumThresholdOf_eq_two_thirds_plus_one (total : Stake) (hpos : total.toNat > 0) :
    (quorumThresholdOf total).toNat = (2 * total.toNat) / 3 + 1 := by
  unfold quorumThresholdOf
  have hne : (total == 0) = false := by
    cases h : (total == 0)
    · rfl
    · have hz : total = 0 := beq_iff_eq.mp h
      subst hz; simp at hpos
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have h1le : (1 : UInt64) ≤ total := UInt64.le_iff_toNat_le.mpr (by
    have h1 : (1 : UInt64).toNat = 1 := rfl
    omega)
  have h1 : (total - 1).toNat = total.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ h1le]; rfl
  have hdiv : ((total - 1) / 3).toNat = (total.toNat - 1) / 3 := by
    rw [UInt64.toNat_div, h1]; rfl
  have hle : (total - 1) / 3 ≤ total :=
    UInt64.le_iff_toNat_le.mpr (by rw [hdiv]; omega)
  rw [UInt64.toNat_sub_of_le _ _ hle, hdiv]
  omega

/-- Overflow-free `validityThresholdOf total` equals exact `total / 3 + 1` for all `total > 0`. -/
theorem validityThresholdOf_eq_one_third_plus_one (total : Stake) (hpos : total.toNat > 0) :
    (validityThresholdOf total).toNat = total.toNat / 3 + 1 := by
  unfold validityThresholdOf
  have hne : (total == 0) = false := by
    cases h : (total == 0)
    · rfl
    · have hz : total = 0 := beq_iff_eq.mp h
      subst hz; simp at hpos
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hbound : total.toNat < UInt64.size := UInt64.toNat_lt total
  have hdiv : (total / 3).toNat = total.toNat / 3 := by
    rw [UInt64.toNat_div]; rfl
  have hsz : UInt64.size = 18446744073709551616 := rfl
  rw [UInt64.toNat_add, hdiv]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- Two quorums always sum to at least `totalStake + validityThreshold`. -/
theorem quorum_plus_quorum_ge_total_plus_validity (total : Stake) (hpos : total.toNat > 0) :
    (quorumThresholdOf total).toNat + (quorumThresholdOf total).toNat ≥
      total.toNat + (validityThresholdOf total).toNat := by
  rw [quorumThresholdOf_eq_two_thirds_plus_one total hpos,
      validityThresholdOf_eq_one_third_plus_one total hpos]
  omega

/-- `quorumThreshold + quorumThreshold > totalStake` for every positive-stake committee. -/
theorem quorum_plus_quorum_gt_total (total : Stake) (hpos : total.toNat > 0) :
    (quorumThresholdOf total).toNat + (quorumThresholdOf total).toNat > total.toNat := by
  rw [quorumThresholdOf_eq_two_thirds_plus_one total hpos]
  omega

/-- Exact BFT threshold inequalities: `0 < validity ≤ quorum ≤ total`, `3 * validity > total`,
`3 * quorum > 2 * total`. -/
theorem threshold_bounds (total : Stake) (hpos : total.toNat > 0) :
    (validityThresholdOf total).toNat > 0 ∧
    (validityThresholdOf total).toNat ≤ (quorumThresholdOf total).toNat ∧
    (quorumThresholdOf total).toNat ≤ total.toNat ∧
    3 * (validityThresholdOf total).toNat > total.toNat ∧
    3 * (quorumThresholdOf total).toNat > 2 * total.toNat := by
  rw [quorumThresholdOf_eq_two_thirds_plus_one total hpos,
      validityThresholdOf_eq_one_third_plus_one total hpos]
  omega

/-- Concrete sanity checks for 4-node, 7-node, and Sui mainnet 10,000-voting-power committees. -/
theorem threshold_concrete_4_7_10000 :
    quorumThresholdOf 4 = 3 ∧ validityThresholdOf 4 = 2 ∧
    quorumThresholdOf 7 = 5 ∧ validityThresholdOf 7 = 3 ∧
    quorumThresholdOf 10000 = 6667 ∧ validityThresholdOf 10000 = 3334 := by
  decide

/-- Sum of all authority stakes in prefix `[0, k)` of `auths` (unbounded `Nat`). -/
def stakeSumPrefix (auths : Array AuthorityInfo) : Nat → Nat
  | 0 => 0
  | k + 1 => stakeSumPrefix auths k +
      (if h : k < auths.size then auths[k].stake.toNat else 0)

def stakeSumAll (auths : Array AuthorityInfo) : Nat :=
  stakeSumPrefix auths auths.size

/-- Stake of authorities in prefix `[0, k)` selected by boolean mask `mask`. -/
def subsetStakePrefix (auths : Array AuthorityInfo) (mask : Array Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => subsetStakePrefix auths mask k +
      (if h1 : k < auths.size then
        if h2 : k < mask.size then
          if mask[k] then auths[k].stake.toNat else 0
        else 0
      else 0)

def subsetStake (auths : Array AuthorityInfo) (mask : Array Bool) : Nat :=
  subsetStakePrefix auths mask auths.size

/-- Stake of authorities in prefix `[0, k)` selected by BOTH `A` and `B`. -/
def interStakePrefix (auths : Array AuthorityInfo) (A B : Array Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => interStakePrefix auths A B k +
      (if h1 : k < auths.size then
        if hA : k < A.size then
          if hB : k < B.size then
            if A[k] && B[k] then auths[k].stake.toNat else 0
          else 0
        else 0
      else 0)

def interStake (auths : Array AuthorityInfo) (A B : Array Bool) : Nat :=
  interStakePrefix auths A B auths.size

/-- Stake of authorities in `[0, k)` in `A ∩ B` that are NOT in `byz` (honest intersection). -/
def honestInterStakePrefix (auths : Array AuthorityInfo) (A B byz : Array Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => honestInterStakePrefix auths A B byz k +
      (if h1 : k < auths.size then
        if hA : k < A.size then
          if hB : k < B.size then
            if hZ : k < byz.size then
              if A[k] && B[k] && !(byz[k]) then auths[k].stake.toNat else 0
            else if A[k] && B[k] then auths[k].stake.toNat else 0
          else 0
        else 0
      else 0)

private theorem subsetStakePrefix_le_total (auths : Array AuthorityInfo) (mask : Array Bool) (k : Nat) :
    subsetStakePrefix auths mask k ≤ stakeSumPrefix auths k := by
  induction k with
  | zero => simp [subsetStakePrefix, stakeSumPrefix]
  | succ k ih =>
    simp only [subsetStakePrefix, stakeSumPrefix]
    by_cases h1 : k < auths.size
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : k < mask.size
      · simp only [h2, ↓reduceDIte]
        cases mask[k] <;> simp <;> omega
      · simp only [h2, ↓reduceDIte]; omega
    · simp only [h1, ↓reduceDIte]; omega

theorem subsetStake_le_total (auths : Array AuthorityInfo) (mask : Array Bool) :
    subsetStake auths mask ≤ stakeSumAll auths :=
  subsetStakePrefix_le_total auths mask auths.size

private theorem inclusion_exclusion_prefix (auths : Array AuthorityInfo) (A B : Array Bool) (k : Nat) :
    subsetStakePrefix auths A k + subsetStakePrefix auths B k ≤
      stakeSumPrefix auths k + interStakePrefix auths A B k := by
  induction k with
  | zero => simp [subsetStakePrefix, stakeSumPrefix, interStakePrefix]
  | succ k ih =>
    simp only [subsetStakePrefix, stakeSumPrefix, interStakePrefix]
    by_cases h1 : k < auths.size
    · simp only [h1, ↓reduceDIte]
      by_cases hA : k < A.size <;> by_cases hB : k < B.size
      · simp only [hA, hB, ↓reduceDIte]
        cases A[k] <;> cases B[k] <;> simp <;> omega
      · simp only [hA, hB, ↓reduceDIte]
        cases A[k] <;> simp <;> omega
      · simp only [hA, hB, ↓reduceDIte]
        cases B[k] <;> simp <;> omega
      · simp only [hA, hB, ↓reduceDIte]; omega
    · simp only [h1, ↓reduceDIte]; omega

/-- General Inclusion-Exclusion for authority stake subsets. -/
theorem subsetStake_inclusion_exclusion (auths : Array AuthorityInfo) (A B : Array Bool) :
    subsetStake auths A + subsetStake auths B ≤ stakeSumAll auths + interStake auths A B :=
  inclusion_exclusion_prefix auths A B auths.size

/-- **Byzantine Quorum Intersection Theorem**: any two `≥ quorumThreshold` subsets of a committee
share `≥ validityThreshold` (`> totalStake / 3`) stake. -/
theorem quorum_intersection_stake (c : ConsensusCommittee)
    (htotal : c.totalStake.toNat = stakeSumAll c.authorities)
    (hpos : c.totalStake.toNat > 0)
    (A B : Array Bool)
    (hA : subsetStake c.authorities A ≥ c.quorumThreshold.toNat)
    (hB : subsetStake c.authorities B ≥ c.quorumThreshold.toNat) :
    interStake c.authorities A B ≥ c.validityThreshold.toNat ∧
    3 * interStake c.authorities A B > c.totalStake.toNat := by
  have hie := subsetStake_inclusion_exclusion c.authorities A B
  have hqq := quorum_plus_quorum_ge_total_plus_validity c.totalStake hpos
  have htb := threshold_bounds c.totalStake hpos
  have hinter : interStake c.authorities A B ≥ c.validityThreshold.toNat := by
    unfold ConsensusCommittee.quorumThreshold ConsensusCommittee.validityThreshold at *
    omega
  exact ⟨hinter, by unfold ConsensusCommittee.validityThreshold at *; omega⟩

private theorem interStake_le_honest_plus_byz_prefix
    (auths : Array AuthorityInfo) (A B byz : Array Bool) (k : Nat) :
    interStakePrefix auths A B k ≤
      honestInterStakePrefix auths A B byz k + subsetStakePrefix auths byz k := by
  induction k with
  | zero => simp [interStakePrefix, honestInterStakePrefix, subsetStakePrefix]
  | succ k ih =>
    simp only [interStakePrefix, honestInterStakePrefix, subsetStakePrefix]
    by_cases h1 : k < auths.size
    · simp only [h1, ↓reduceDIte]
      by_cases hA : k < A.size <;> by_cases hB : k < B.size <;> by_cases hZ : k < byz.size
      · simp only [hA, hB, hZ, ↓reduceDIte]
        cases A[k] <;> cases B[k] <;> cases byz[k] <;> simp <;> omega
      · simp only [hA, hB, hZ, ↓reduceDIte]
        cases A[k] <;> cases B[k] <;> simp <;> omega
      · simp only [hA, hB, hZ, ↓reduceDIte]
        cases byz[k] <;> simp <;> omega
      · simp only [hA, hB, hZ, ↓reduceDIte]; omega
      · simp only [hA, hZ, ↓reduceDIte]
        cases byz[k] <;> simp <;> omega
      · simp only [hA, hZ, ↓reduceDIte]; omega
      · simp only [hA, hZ, ↓reduceDIte]
        cases byz[k] <;> simp <;> omega
      · simp only [hA, hZ, ↓reduceDIte]; omega
    · simp only [h1, ↓reduceDIte]; omega

private theorem honestInterStakePrefix_pos_exists
    (auths : Array AuthorityInfo) (A B byz : Array Bool) (k : Nat)
    (hpos : honestInterStakePrefix auths A B byz k > 0) :
    ∃ i, ∃ (hi : i < auths.size) (hA : i < A.size) (hB : i < B.size),
      i < k ∧ A[i] = true ∧ B[i] = true ∧
      (∀ (hZ : i < byz.size), byz[i] = false) ∧ auths[i].stake.toNat > 0 := by
  induction k with
  | zero => simp [honestInterStakePrefix] at hpos
  | succ k ih =>
    simp only [honestInterStakePrefix] at hpos
    by_cases hprev : honestInterStakePrefix auths A B byz k > 0
    · obtain ⟨i, hi, hA, hB, hik, ha, hb, hz, hs⟩ := ih hprev
      exact ⟨i, hi, hA, hB, Nat.lt_succ_of_lt hik, ha, hb, hz, hs⟩
    · have hterm : (if h1 : k < auths.size then
          if hA : k < A.size then
            if hB : k < B.size then
              if hZ : k < byz.size then
                if A[k] && B[k] && !byz[k] then auths[k].stake.toNat else 0
              else if A[k] && B[k] then auths[k].stake.toNat else 0
            else 0
          else 0
        else 0) > 0 := by omega
      by_cases h1 : k < auths.size
      · simp only [h1, ↓reduceDIte] at hterm
        by_cases hA : k < A.size
        · simp only [hA, ↓reduceDIte] at hterm
          by_cases hB : k < B.size
          · simp only [hB, ↓reduceDIte] at hterm
            by_cases hZ : k < byz.size
            · simp only [hZ, ↓reduceDIte] at hterm
              cases ha : A[k] <;> cases hb : B[k] <;> cases hz : byz[k] <;>
                simp [ha, hb, hz] at hterm
              exact ⟨k, h1, hA, hB, Nat.lt_succ_self k, ha, hb, fun _ => hz, hterm⟩
            · simp only [hZ, ↓reduceDIte] at hterm
              cases ha : A[k] <;> cases hb : B[k] <;> simp [ha, hb] at hterm
              exact ⟨k, h1, hA, hB, Nat.lt_succ_self k, ha, hb,
                fun h => False.elim (hZ h), hterm⟩
          · simp [hB] at hterm
        · simp [hA] at hterm
      · simp [h1] at hterm

/-- **Byzantine Quorum Intersection Honest-Witness Theorem**: under `< validityThreshold`
Byzantine stake (`≤ (totalStake - 1) / 3`), ANY two `≥ quorumThreshold` subsets share at least
one **honest, positive-stake validator**. -/
theorem quorum_intersection_honest_validator (c : ConsensusCommittee)
    (htotal : c.totalStake.toNat = stakeSumAll c.authorities)
    (hpos : c.totalStake.toNat > 0)
    (A B byz : Array Bool)
    (hA : subsetStake c.authorities A ≥ c.quorumThreshold.toNat)
    (hB : subsetStake c.authorities B ≥ c.quorumThreshold.toNat)
    (hByz : subsetStake c.authorities byz < c.validityThreshold.toNat) :
    ∃ i, ∃ (hi : i < c.authorities.size) (hA' : i < A.size) (hB' : i < B.size),
      A[i] = true ∧ B[i] = true ∧
      (∀ (hZ : i < byz.size), byz[i] = false) ∧ c.authorities[i].stake.toNat > 0 := by
  have ⟨hinter, _⟩ := quorum_intersection_stake c htotal hpos A B hA hB
  have hle := interStake_le_honest_plus_byz_prefix c.authorities A B byz c.authorities.size
  have hhon : honestInterStakePrefix c.authorities A B byz c.authorities.size > 0 := by
    unfold interStake subsetStake at *
    omega
  obtain ⟨i, hi, hA', hB', _, ha, hb, hz, hs⟩ :=
    honestInterStakePrefix_pos_exists c.authorities A B byz c.authorities.size hhon
  exact ⟨i, hi, hA', hB', ha, hb, hz, hs⟩

private theorem subsetStakePrefix_pos_exists
    (auths : Array AuthorityInfo) (mask : Array Bool) (k : Nat)
    (hpos : subsetStakePrefix auths mask k > 0) :
    ∃ i, ∃ (hi : i < auths.size) (hm : i < mask.size),
      i < k ∧ mask[i] = true ∧ auths[i].stake.toNat > 0 := by
  induction k with
  | zero => simp [subsetStakePrefix] at hpos
  | succ k ih =>
    simp only [subsetStakePrefix] at hpos
    by_cases hprev : subsetStakePrefix auths mask k > 0
    · obtain ⟨i, hi, hm, hik, ht, hs⟩ := ih hprev
      exact ⟨i, hi, hm, Nat.lt_succ_of_lt hik, ht, hs⟩
    · have hterm : (if h1 : k < auths.size then
          if h2 : k < mask.size then
            if mask[k] then auths[k].stake.toNat else 0
          else 0
        else 0) > 0 := by omega
      by_cases h1 : k < auths.size
      · simp only [h1, ↓reduceDIte] at hterm
        by_cases h2 : k < mask.size
        · simp only [h2, ↓reduceDIte] at hterm
          cases hm : mask[k] <;> simp [hm] at hterm
          exact ⟨k, h1, h2, Nat.lt_succ_self k, hm, hterm⟩
        · simp [h2] at hterm
      · simp [h1] at hterm

/-- `ConsensusCommittee.new` returns `none` on empty authority arrays. -/
theorem committee_new_empty (epoch : Epoch) :
    ConsensusCommittee.new epoch #[] = none := rfl

/-- `StakeTracker.empty n` starts with `seen.size = n`, all false, and zero stake. -/
theorem stakeTracker_empty_spec (auths : Array AuthorityInfo) :
    let st := StakeTracker.empty auths.size
    st.seen.size = auths.size ∧ st.stake = 0 ∧
    subsetStake auths st.seen = 0 ∧
    (∀ i (hi : i < st.seen.size), st.seen[i] = false) := by
  have hzero : ∀ k, subsetStakePrefix auths (Array.replicate auths.size false) k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [subsetStakePrefix, ih, Nat.zero_add]
      by_cases h1 : k < auths.size
      · simp only [h1, ↓reduceDIte]
        simp [Array.getElem_replicate]
      · simp [h1]
  refine ⟨by simp [StakeTracker.empty], rfl, hzero auths.size, ?_⟩
  intro i hi
  simp [StakeTracker.empty, Array.getElem_replicate]

/-- **No Double-Counting**: adding an already-seen authority to `StakeTracker` is a strict no-op. -/
theorem stakeTracker_add_idempotent (st : StakeTracker) (c : ConsensusCommittee)
    (idx : AuthorityIndex) (hseen : st.hasSeen idx = true) :
    st.add c idx = st := by
  unfold StakeTracker.hasSeen at hseen
  unfold StakeTracker.add
  split at hseen
  · rename_i hlt
    by_cases hc : idx.toNat < c.authorities.size
    · have hbang : st.seen[idx.toNat]! = st.seen[idx.toNat]'hlt := getElem!_pos st.seen idx.toNat hlt
      rw [hbang] at hseen
      simp [hc, hlt, hseen]
    · simp [hc]
  · simp at hseen

private theorem subsetStakePrefix_set_false_to_true
    (auths : Array AuthorityInfo) (mask : Array Bool) (idx : Nat)
    (hi : idx < auths.size) (hm : idx < mask.size) (hfalse : mask[idx] = false) :
    ∀ k, subsetStakePrefix auths (mask.set! idx true) k =
      subsetStakePrefix auths mask k + (if idx < k then auths[idx].stake.toNat else 0) := by
  intro k
  induction k with
  | zero => simp [subsetStakePrefix]
  | succ k ih =>
    simp only [subsetStakePrefix, ih]
    have hsz : (mask.set! idx true).size = mask.size := by simp [Array.set!]
    by_cases hEq : k = idx
    · subst hEq
      have hget : (mask.set! k true)[k]'(by omega) = true := by
        simp [Array.set!]
      have hnlt : ¬(k < k) := Nat.lt_irrefl k
      have hlt1 : k < k + 1 := Nat.lt_succ_self k
      simp only [hi, hm, hsz, ↓reduceDIte, hget, hfalse, Bool.false_eq_true, ↓reduceIte, hnlt, hlt1]
    · have hne : idx ≠ k := fun h => hEq h.symm
      by_cases h1 : k < auths.size
      · by_cases h2 : k < mask.size
        · have hget : (mask.set! idx true)[k]'(by omega) = mask[k]'h2 := by
            simp only [Array.set!, Array.setIfInBounds, hm, ↓reduceDIte]
            exact Array.getElem_set_ne (by omega) (by omega) hne
          simp only [h1, h2, hsz, ↓reduceDIte, hget]
          by_cases hlt : idx < k
          · have hlt1 : idx < k + 1 := by omega
            simp only [hlt, hlt1, ↓reduceIte]; omega
          · have hlt1 : ¬(idx < k + 1) := by omega
            simp only [hlt, hlt1, ↓reduceIte]; omega
        · simp only [h1, h2, hsz, ↓reduceDIte]
          by_cases hlt : idx < k
          · have hlt1 : idx < k + 1 := by omega
            simp only [hlt, hlt1, ↓reduceIte]; omega
          · have hlt1 : ¬(idx < k + 1) := by omega
            simp only [hlt, hlt1, ↓reduceIte]
      · simp only [h1, ↓reduceDIte]
        by_cases hlt : idx < k
        · have hlt1 : idx < k + 1 := by omega
          simp only [hlt, hlt1, ↓reduceIte]; omega
        · have hlt1 : ¬(idx < k + 1) := by omega
          simp only [hlt, hlt1, ↓reduceIte]

/-- **`StakeTracker.add` Exact Sum Preservation**: adding an authority preserves `seen.size`,
maintains `stake.toNat = subsetStake c.authorities seen` without overflow, and marks at most `idx`. -/
theorem stakeTracker_add_preserves (st : StakeTracker) (c : ConsensusCommittee)
    (idx : AuthorityIndex)
    (htotal : c.totalStake.toNat = stakeSumAll c.authorities)
    (hsz : st.seen.size = c.authorities.size)
    (hsum : st.stake.toNat = subsetStake c.authorities st.seen) :
    let st' := st.add c idx
    st'.seen.size = c.authorities.size ∧
    st'.stake.toNat = subsetStake c.authorities st'.seen ∧
    (∀ j (hj : j < c.authorities.size) (hj' : j < st'.seen.size),
      st'.seen[j]'hj' = true → st.seen[j]'(hsz ▸ hj) = true ∨ j = idx.toNat) := by
  dsimp only
  unfold StakeTracker.add
  by_cases hc : idx.toNat < c.authorities.size
  · have hm : idx.toNat < st.seen.size := hsz ▸ hc
    have hcond : (decide (idx.toNat < c.authorities.size) && decide (idx.toNat < st.seen.size)) = true := by
      simp [hc, hm]
    simp only [hcond, ↓reduceIte]
    have hbang : st.seen[idx.toNat]! = st.seen[idx.toNat]'hm := getElem!_pos st.seen idx.toNat hm
    cases hseen : st.seen[idx.toNat]'hm
    · have hseenBang : st.seen[idx.toNat]! = false := by rw [hbang, hseen]
      simp only [hseenBang, Bool.false_eq_true, ↓reduceIte]
      have hsz' : (st.seen.set! idx.toNat true).size = c.authorities.size := by
        simp [Array.set!, hsz]
      have hsub := subsetStakePrefix_set_false_to_true c.authorities st.seen idx.toNat hc hm hseen c.authorities.size
      simp only [hc, ↓reduceIte] at hsub
      have hleTot : subsetStake c.authorities (st.seen.set! idx.toNat true) ≤ stakeSumAll c.authorities :=
        subsetStake_le_total c.authorities _
      have hgetA : c.authorities[idx.toNat]! = c.authorities[idx.toNat]'hc := getElem!_pos c.authorities idx.toNat hc
      have hlt64 : st.stake.toNat + c.authorities[idx.toNat]!.stake.toNat < UInt64.size := by
        rw [hgetA, hsum]
        have hltC : c.totalStake.toNat < UInt64.size := UInt64.toNat_lt c.totalStake
        unfold subsetStake at hleTot ⊢
        omega
      refine ⟨hsz', ?_, ?_⟩
      · rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt64, hgetA, hsum]
        unfold subsetStake; exact hsub.symm
      · intro j hj hj' htrue
        by_cases hjeq : j = idx.toNat
        · exact Or.inr hjeq
        · left
          have hne : idx.toNat ≠ j := fun h => hjeq h.symm
          have hget : (st.seen.set! idx.toNat true)[j]'hj' = st.seen[j]'(hsz ▸ hj) := by
            simp only [Array.set!, Array.setIfInBounds, hm, ↓reduceDIte]
            exact Array.getElem_set_ne (by omega) (by omega) hne
          rw [← hget]; exact htrue
    · have hseenBang : st.seen[idx.toNat]! = true := by rw [hbang, hseen]
      simp only [hseenBang, ↓reduceIte]
      refine ⟨hsz, hsum, fun j _ _ htrue => Or.inl htrue⟩
  · have hcond : (decide (idx.toNat < c.authorities.size) && decide (idx.toNat < st.seen.size)) = false := by
      simp [hc]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsz, hsum, fun j _ _ htrue => Or.inl htrue⟩

-- ============================================================================
-- Section 2: BlockRef, Slot, CommitRef Equality, Ordering & Digest Determinism
-- ============================================================================

/-- `BlockRef.beq` is exact propositional equality. -/
theorem blockRef_beq_iff (a b : BlockRef) : BlockRef.beq a b = true ↔ a = b := by
  cases a with | mk ar aa ad =>
  cases b with | mk br ba bd =>
  unfold BlockRef.beq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; rcases h with ⟨⟨rfl, rfl⟩, hd⟩; rw [(byteArray_beq_iff ad bd).mp (by simpa using hd)]
  · intro h; cases h; exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem blockRef_beq_refl (a : BlockRef) : BlockRef.beq a a = true :=
  (blockRef_beq_iff a a).mpr rfl

/-- `Slot.beq` is exact propositional equality. -/
theorem slot_beq_iff (a b : Slot) : Slot.beq a b = true ↔ a = b := by
  cases a with | mk ar aa =>
  cases b with | mk br ba =>
  unfold Slot.beq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; rcases h with ⟨rfl, rfl⟩; rfl
  · intro h; cases h; exact ⟨rfl, rfl⟩

/-- `CommitRef.beq` is exact propositional equality. -/
theorem commitRef_beq_iff (a b : CommitRef) : CommitRef.beq a b = true ↔ a = b := by
  cases a with | mk ai ad =>
  cases b with | mk bi bd =>
  unfold CommitRef.beq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; rcases h with ⟨rfl, hd⟩; rw [(byteArray_beq_iff ad bd).mp (by simpa using hd)]
  · intro h; cases h; exact ⟨rfl, rfl⟩

/-- Exact characterization of `bytesLess a c = true`. -/
theorem bytesLess_iff (a c : ByteArray) :
    bytesLess a c = true ↔
      (∃ i, i < min a.size c.size ∧ (∀ j < i, a[j]! = c[j]!) ∧ a[i]! < c[i]!) ∨
      ((∀ j < min a.size c.size, a[j]! = c[j]!) ∧ a.size < c.size) := by
  unfold bytesLess
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  have hmin : (if a.size < c.size then a.size else c.size) = min a.size c.size := by
    simp only [Nat.min_def]; split <;> split <;> omega
  rw [hmin]
  let n := min a.size c.size
  have hinv := list_forIn_inv (List.range' 0 n) ((none : Option Bool), ())
    (fun i _ =>
      if a[i]! < c[i]! then ForInStep.done (some true, ())
      else if a[i]! > c[i]! then ForInStep.done (some false, ())
      else ForInStep.yield (none, ()))
    (fun rem st =>
      ∃ t m, rem = List.range' t m ∧ t + m = n ∧ st.1 = none ∧ (∀ j < t, a[j]! = c[j]!))
    (fun st =>
      match st.1 with
      | some true => ∃ i, i < n ∧ (∀ j < i, a[j]! = c[j]!) ∧ a[i]! < c[i]!
      | some false => ∃ i, i < n ∧ (∀ j < i, a[j]! = c[j]!) ∧ c[i]! < a[i]!
      | none => ∀ j < n, a[j]! = c[j]!)
    ⟨0, n, rfl, Nat.zero_add n, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    (fun x xs st ⟨t, m, hrem, htm, hst, hall⟩ => by
      obtain ⟨hmpos, rfl, hxs⟩ := range'_eq_cons_iff hrem
      by_cases hlt : a[x]! < c[x]!
      · simp only [hlt, ↓reduceIte]
        exact ⟨x, by omega, hall, hlt⟩
      · by_cases hgt : a[x]! > c[x]!
        · simp only [hlt, hgt, ↓reduceIte]
          exact ⟨x, by omega, hall, hgt⟩
        · simp only [hlt, hgt, ↓reduceIte]
          refine ⟨x + 1, m - 1, hxs, by omega, trivial, fun j hj => ?_⟩
          by_cases hjeq : j = x
          · subst hjeq
            have h1 : ¬(a[j]!.toNat < c[j]!.toNat) := fun h => hlt (UInt8.lt_iff_toNat_lt.mpr h)
            have h2 : ¬(c[j]!.toNat < a[j]!.toNat) := fun h => hgt (UInt8.lt_iff_toNat_lt.mpr h)
            exact uint8_eq_of_toNat_eq (by omega)
          · exact hall j (by omega))
    (fun st ⟨t, m, hrem, htm, hst, hall⟩ => by
      have hm0 := range'_eq_nil_iff hrem
      have ht : t = n := by omega
      subst ht; rw [hst]; exact hall)
  cases hres : (forIn (m := Id) (List.range' 0 n) ((none : Option Bool), ())
    (fun i _ =>
      if a[i]! < c[i]! then ForInStep.done (some true, ())
      else if a[i]! > c[i]! then ForInStep.done (some false, ())
      else ForInStep.yield (none, ()))).1 with
  | some b =>
    rw [hres] at hinv
    cases b with
    | true =>
      simp only [true_iff]; exact Or.inl hinv
    | false =>
      simp only [Bool.false_eq_true, false_iff]
      obtain ⟨i, hi, heq, hgt⟩ := hinv
      rintro (⟨k, hk, hkeq, hklt⟩ | ⟨hall, _⟩)
      · by_cases hik : i = k
        · subst hik
          have := UInt8.lt_iff_toNat_lt.mp hgt
          have := UInt8.lt_iff_toNat_lt.mp hklt
          omega
        · by_cases hlt : i < k
          · have := hkeq i hlt
            rw [this] at hgt
            exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hgt)
          · have := heq k (by omega)
            rw [this] at hklt
            exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hklt)
      · have := hall i hi
        rw [this] at hgt
        exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hgt)
  | none =>
    rw [hres] at hinv
    simp only [decide_eq_true_eq]
    constructor
    · intro hlt; exact Or.inr ⟨hinv, hlt⟩
    · rintro (⟨k, hk, _, hklt⟩ | ⟨_, hlt⟩)
      · have := hinv k hk
        rw [this] at hklt
        exact False.elim (Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hklt))
      · exact hlt

theorem bytesLess_irrefl (a : ByteArray) : bytesLess a a = false := by
  cases h : bytesLess a a
  · rfl
  · exfalso
    rcases (bytesLess_iff a a).mp h with ⟨i, _, _, hlt⟩ | ⟨_, hlt⟩
    · exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hlt)
    · exact Nat.lt_irrefl _ hlt

theorem bytesLess_asymm (a b : ByteArray) (h : bytesLess a b = true) : bytesLess b a = false := by
  cases h2 : bytesLess b a
  · rfl
  · exfalso
    rcases (bytesLess_iff a b).mp h with ⟨i, hi, heq, hlt⟩ | ⟨hall, hslt⟩
    · rcases (bytesLess_iff b a).mp h2 with ⟨k, hk, hkeq, hklt⟩ | ⟨hall2, _⟩
      · by_cases hik : i = k
        · subst hik
          have := UInt8.lt_iff_toNat_lt.mp hlt
          have := UInt8.lt_iff_toNat_lt.mp hklt
          omega
        · by_cases hlt' : i < k
          · have := hkeq i hlt'; rw [this] at hlt
            exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hlt)
          · have := heq k (by omega); rw [this] at hklt
            exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hklt)
      · have := hall2 i (by omega); rw [this] at hlt
        exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hlt)
    · rcases (bytesLess_iff b a).mp h2 with ⟨k, hk, _, hklt⟩ | ⟨_, hslt2⟩
      · have := hall k (by omega); rw [this] at hklt
        exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hklt)
      · omega

theorem blockRef_lt_irrefl (a : BlockRef) : BlockRef.lt a a = false := by
  unfold BlockRef.lt
  simp [bytesLess_irrefl]

theorem blockRef_lt_asymm (a b : BlockRef) (h : BlockRef.lt a b = true) : BlockRef.lt b a = false := by
  unfold BlockRef.lt at h ⊢
  by_cases hr : a.round = b.round
  · rw [hr] at h ⊢
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases ha : a.author = b.author
    · rw [ha] at h ⊢
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact bytesLess_asymm a.digest b.digest h
    · have h1 : (a.author != b.author) = true := bne_iff_ne.mpr ha
      have h2 : (b.author != a.author) = true := bne_iff_ne.mpr (Ne.symm ha)
      rw [h1] at h; rw [h2]; simp only [↓reduceIte] at h ⊢
      have hlt := UInt32.lt_iff_toNat_lt.mp (decide_eq_true_eq.mp h)
      exact decide_eq_false (fun hba => Nat.lt_asymm hlt (UInt32.lt_iff_toNat_lt.mp hba))
  · have h1 : (a.round != b.round) = true := bne_iff_ne.mpr hr
    have h2 : (b.round != a.round) = true := bne_iff_ne.mpr (Ne.symm hr)
    rw [h1] at h; rw [h2]; simp only [↓reduceIte] at h ⊢
    have hlt := UInt32.lt_iff_toNat_lt.mp (decide_eq_true_eq.mp h)
    exact decide_eq_false (fun hba => Nat.lt_asymm hlt (UInt32.lt_iff_toNat_lt.mp hba))

/-- `innerBlockDigest` is always an exact 32-byte BLAKE2b-256 digest. -/
theorem innerBlockDigest_size (b : Block) : (innerBlockDigest b).size = 32 :=
  blake2b_hash256_size _

/-- `blockSigningMessage` is always 35 bytes (`[8, 0, 2] ++ InnerBlockDigest`). -/
theorem blockSigningMessage_size (b : Block) : (blockSigningMessage b).size = 35 := by
  unfold blockSigningMessage consensusBlockIntent
  rw [ByteArray.size_append, innerBlockDigest_size]
  simp [ByteArray.size_push]

/-- `computeBlockDigest` is always an exact 32-byte BLAKE2b-256 digest. -/
theorem computeBlockDigest_size (b : Block) : (computeBlockDigest b).size = 32 :=
  blake2b_hash256_size _

/-- `computeBlockDigest` is purely deterministic. -/
theorem computeBlockDigest_deterministic (b₁ b₂ : Block) (h : b₁ = b₂) :
    computeBlockDigest b₁ = computeBlockDigest b₂ := by
  rw [h]

/-- `computeCommitDigest` is always an exact 32-byte BLAKE2b-256 digest. -/
theorem computeCommitDigest_size (idx : CommitIndex) (prev : CommitDigest)
    (ts : TimestampMs) (leader : BlockRef) (blocks : Array BlockRef) :
    (computeCommitDigest idx prev ts leader blocks).size = 32 :=
  blake2b_hash256_size _

/-- `genesisBlock` produces a round-0 block for `author` with a 32-byte digest. -/
theorem genesisBlock_spec (epoch : Epoch) (author : AuthorityIndex) (ts : TimestampMs) :
    let g := genesisBlock epoch author ts
    g.block.epoch = epoch ∧ g.block.round = 0 ∧ g.block.author = author ∧ g.digest.size = 32 :=
  ⟨rfl, rfl, rfl, computeBlockDigest_size _⟩

/-- `verifyBlockSig` rejects any block whose author is outside committee bounds. -/
theorem verifyBlockSig_invalid_author (c : ConsensusCommittee) (b : Block)
    (h : c.isValidIndex b.author = false) :
    verifyBlockSig c b = false := by
  unfold verifyBlockSig
  rw [h]; rfl

-- ============================================================================
-- Section 3: ThresholdClock Monotonicity, DagState, BlockManager & LeaderSchedule
-- ============================================================================

private theorem roundInc_ge (r : Round) : roundInc r ≥ r := by
  unfold roundInc
  by_cases h : r < maxRound
  · simp only [h, ↓reduceIte]
    have hlt : r.toNat < maxRound.toNat := UInt32.lt_iff_toNat_lt.mp h
    have hmax : maxRound.toNat = 4294967295 := rfl
    exact UInt32.le_iff_toNat_le.mpr (by
      rw [UInt32.toNat_add]; change r.toNat ≤ (r.toNat + 1) % 4294967296; omega)
  · simp only [h, ↓reduceIte]; exact UInt32.le_refl r

private theorem roundInc_toNat_of_lt (r : Round) (h : r < maxRound) :
    (roundInc r).toNat = r.toNat + 1 := by
  unfold roundInc
  simp only [h, ↓reduceIte]
  have hlt : r.toNat < maxRound.toNat := UInt32.lt_iff_toNat_lt.mp h
  have hmax : maxRound.toNat = 4294967295 := rfl
  rw [UInt32.toNat_add]
  change (r.toNat + 1) % 4294967296 = r.toNat + 1
  omega

private theorem commitInc_gt_of_lt (idx : CommitIndex) (h : idx < maxCommitIndex) :
    commitInc idx > idx := by
  unfold commitInc
  simp only [h, ↓reduceIte]
  have hlt : idx.toNat < maxCommitIndex.toNat := UInt32.lt_iff_toNat_lt.mp h
  have hmax : maxCommitIndex.toNat = 4294967295 := rfl
  exact UInt32.lt_iff_toNat_lt.mpr (by
    rw [UInt32.toNat_add]; change idx.toNat < (idx.toNat + 1) % 4294967296; omega)

/-- **`ThresholdClock` Round Monotonicity**: `addBlock` NEVER decreases the clock's round. -/
theorem thresholdClock_addBlock_round_monotone (tc : ThresholdClock) (c : ConsensusCommittee)
    (ref : BlockRef) (nowMs : TimestampMs) :
    (tc.addBlock c ref nowMs).1.round ≥ tc.round := by
  unfold ThresholdClock.addBlock
  by_cases hlt : ref.round < tc.round
  · simp only [hlt, ↓reduceIte]; exact UInt32.le_refl _
  · simp only [hlt, ↓reduceIte]
    cases heq : (ref.round == tc.round)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hgt : tc.round ≤ ref.round := UInt32.le_iff_toNat_le.mpr (by
        have h1 : ¬(ref.round.toNat < tc.round.toNat) := fun h => hlt (UInt32.lt_iff_toNat_lt.mpr h)
        omega)
      cases c.reachedQuorum ((StakeTracker.empty c.size).add c ref.author).stake
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hgt
      · simp only [↓reduceIte]; exact UInt32.le_trans hgt (roundInc_ge ref.round)
    · simp only [↓reduceIte]
      have hre : ref.round = tc.round := beq_iff_eq.mp heq
      rw [hre]
      cases c.reachedQuorum (StakeTracker.add ⟨tc.seen, tc.stake⟩ c ref.author).stake
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact UInt32.le_refl tc.round
      · simp only [↓reduceIte]; exact roundInc_ge tc.round

/-- Stale blocks (`ref.round < tc.round`) leave `ThresholdClock` untouched and return `false`. -/
theorem thresholdClock_addBlock_stale_unchanged (tc : ThresholdClock) (c : ConsensusCommittee)
    (ref : BlockRef) (nowMs : TimestampMs) (h : ref.round < tc.round) :
    tc.addBlock c ref nowMs = (tc, false) := by
  unfold ThresholdClock.addBlock
  simp [h]

/-- Exact same-round quorum rule: at `ref.round = tc.round`, `ThresholdClock.addBlock` advances
IF AND ONLY IF the updated deduplicated stake reaches `c.quorumThreshold`. -/
theorem thresholdClock_addBlock_same_round_advances_iff (tc : ThresholdClock) (c : ConsensusCommittee)
    (ref : BlockRef) (nowMs : TimestampMs) (heq : ref.round = tc.round) :
    (tc.addBlock c ref nowMs).2 = true ↔
      c.reachedQuorum (StakeTracker.add ⟨tc.seen, tc.stake⟩ c ref.author).stake = true := by
  unfold ThresholdClock.addBlock
  have hnlt : ¬(ref.round < tc.round) := by
    rw [heq]; exact fun h => Nat.lt_irrefl _ (UInt32.lt_iff_toNat_lt.mp h)
  have hbeq : (ref.round == tc.round) = true := beq_iff_eq.mpr heq
  simp only [hnlt, hbeq, ↓reduceIte]
  cases c.reachedQuorum (StakeTracker.add ⟨tc.seen, tc.stake⟩ c ref.author).stake <;> simp

/-- Higher-round blocks (`ref.round > tc.round`) always advance the clock to at least `ref.round`. -/
theorem thresholdClock_addBlock_higher_round_advances (tc : ThresholdClock) (c : ConsensusCommittee)
    (ref : BlockRef) (nowMs : TimestampMs) (hgt : ref.round > tc.round) :
    (tc.addBlock c ref nowMs).2 = true ∧ (tc.addBlock c ref nowMs).1.round ≥ ref.round := by
  unfold ThresholdClock.addBlock
  have hgtNat := UInt32.lt_iff_toNat_lt.mp hgt
  have hnlt : ¬(ref.round < tc.round) := fun h => by
    have := UInt32.lt_iff_toNat_lt.mp h; omega
  have hneq : (ref.round == tc.round) = false := by
    cases h : (ref.round == tc.round)
    · rfl
    · exfalso
      have heq : ref.round = tc.round := beq_iff_eq.mp h
      rw [heq] at hgtNat; omega
  simp only [hnlt, hneq, Bool.false_eq_true, ↓reduceIte]
  cases c.reachedQuorum ((StakeTracker.empty c.size).add c ref.author).stake
  · exact ⟨rfl, UInt32.le_refl ref.round⟩
  · exact ⟨rfl, roundInc_ge ref.round⟩

/-- `DagState.acceptBlock` rejects genesis-round blocks. -/
theorem dagState_acceptBlock_rejects_genesis (dag : DagState) (vb : VerifiedBlock)
    (ts : TimestampMs) (h : vb.block.round = genesisRound) :
    dag.acceptBlock vb ts = (dag, false) := by
  unfold DagState.acceptBlock
  simp [h]

/-- `DagState.acceptBlock` rejects blocks at or below `gcRound`. -/
theorem dagState_acceptBlock_rejects_below_gc (dag : DagState) (vb : VerifiedBlock)
    (ts : TimestampMs) (h : vb.block.round ≤ dag.gcRound) :
    dag.acceptBlock vb ts = (dag, false) := by
  unfold DagState.acceptBlock
  have hle : decide (vb.block.round ≤ dag.gcRound) = true := decide_eq_true h
  simp [hle]

/-- `DagState.acceptBlock` monotonically preserves `highestRound` and `clock.round`. -/
theorem dagState_acceptBlock_monotone (dag : DagState) (vb : VerifiedBlock) (ts : TimestampMs) :
    (dag.acceptBlock vb ts).1.highestRound ≥ dag.highestRound ∧
    (dag.acceptBlock vb ts).1.clock.round ≥ dag.clock.round := by
  unfold DagState.acceptBlock
  split
  · exact ⟨UInt32.le_refl _, UInt32.le_refl _⟩
  · split
    · exact ⟨UInt32.le_refl _, UInt32.le_refl _⟩
    · refine ⟨?_, thresholdClock_addBlock_round_monotone _ _ _ _⟩
      dsimp only
      split
      · rename_i hgt; exact UInt32.le_of_lt hgt
      · exact UInt32.le_refl _

/-- `DagState.gcBelow` monotonically advances `gcRound` and retains ONLY blocks strictly above `gcRound'`. -/
theorem dagState_gcBelow_monotone (dag : DagState) (r : Round) :
    (dag.gcBelow r).gcRound ≥ dag.gcRound ∧
    ∀ e ∈ (dag.gcBelow r).entries.toList, e.block.block.round > (dag.gcBelow r).gcRound := by
  unfold DagState.gcBelow
  simp only [Id.run, pure, Bind.bind, array_forIn_eq_toList]
  let gc' := if r > dag.gcRound then r else dag.gcRound
  have hge : gc' ≥ dag.gcRound := by
    dsimp only [gc']
    split
    · rename_i hgt; exact UInt32.le_of_lt hgt
    · exact UInt32.le_refl _
  have hall := list_forIn_inv dag.entries.toList
    (Array.emptyWithCapacity dag.entries.size)
    (fun e kept => if e.block.block.round > gc' then ForInStep.yield (kept.push e) else ForInStep.yield kept)
    (fun _ kept => ∀ x ∈ kept.toList, x.block.block.round > gc')
    (fun kept => ∀ x ∈ kept.toList, x.block.block.round > gc')
    (fun _ h => by simp [Array.emptyWithCapacity] at h)
    (fun e _ kept hk => by
      by_cases hgt : e.block.block.round > gc'
      · simp only [hgt, ↓reduceIte]
        intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hk x hx
        · exact hgt
      · simp only [hgt, ↓reduceIte]; exact hk)
    (fun _ h => h)
  exact ⟨hge, hall⟩

/-- `isLinked` is reflexive on every block. -/
theorem isLinked_refl (dag : DagState) (b : VerifiedBlock) :
    isLinked dag b b.ref = true := by
  unfold isLinked
  simp [Id.run, pure, blockRef_beq_refl]

/-- `BlockManager.empty` starts with zero suspended blocks. -/
theorem blockManager_empty_count : BlockManager.empty.suspendedCount = 0 := rfl

/-- `LeaderSchedule.electRawLeader` in round-robin mode always elects an in-bounds authority. -/
theorem leaderSchedule_roundRobin_in_bounds (c : ConsensusCommittee) (nL : UInt32)
    (r : Round) (off : UInt32) (hpos : c.size > 0) (hlt32 : c.size < UInt32.size) :
    ((LeaderSchedule.init c .roundRobin nL).electRawLeader r off).toNat < c.size := by
  unfold LeaderSchedule.init LeaderSchedule.electRawLeader
  have hne : (c.size == 0) = false := by
    cases h : (c.size == 0)
    · rfl
    · have := beq_iff_eq.mp h; omega
  simp only [Id.run, pure, hne, Bool.false_eq_true, ↓reduceIte]
  have hmod : (r.toNat + off.toNat) % c.size < c.size := Nat.mod_lt _ hpos
  have hltU : (r.toNat + off.toNat) % c.size < UInt32.size := Nat.lt_trans hmod hlt32
  have hsz : UInt32.size = 4294967296 := rfl
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact hmod

/-- `LeaderSwapTable.swap` leaves non-bad authorities untouched. -/
theorem leaderSwapTable_swap_non_bad (tbl : LeaderSwapTable) (leader : AuthorityIndex)
    (r : Round) (off : UInt32) (h : tbl.isBad leader = false) :
    tbl.swap leader r off = leader := by
  unfold LeaderSwapTable.swap
  simp [h]

/-- `LeaderSwapTable.swap` leaves multi-leader secondary offsets (`off ≠ 0`) untouched. -/
theorem leaderSwapTable_swap_nonzero_offset (tbl : LeaderSwapTable) (leader : AuthorityIndex)
    (r : Round) (off : UInt32) (h : off ≠ 0) :
    tbl.swap leader r off = leader := by
  unfold LeaderSwapTable.swap
  have hne : (off != 0) = true := bne_iff_ne.mpr h
  simp [hne]

-- ============================================================================
-- Section 4: THE MYSTICETI SAFETY THEOREMS (`Sui.ConsensusCommitter`)
-- ============================================================================

/-- Exact characterization of `isBlame vb slot = true`: NO ancestor of `vb` lies at `slot`. -/
theorem isBlame_iff_no_slot_ancestor (vb : VerifiedBlock) (slot : Slot) :
    isBlame vb slot = true ↔
      ∀ anc ∈ vb.block.ancestors.toList, ¬(anc.round = slot.round ∧ anc.author = slot.authority) := by
  unfold isBlame
  simp only [Id.run, pure, Bind.bind, array_forIn_eq_toList]
  have hinv := list_forIn_mem_inv vb.block.ancestors.toList ((none : Option Bool), ())
    (fun anc _ =>
      if (anc.round == slot.round && anc.author == slot.authority) = true then
        ForInStep.done (some false, ())
      else
        ForInStep.yield (none, ()))
    (fun pref _ st =>
      st.1 = none ∧ ∀ a ∈ pref, ¬(a.round = slot.round ∧ a.author = slot.authority))
    (fun st =>
      match st.1 with
      | some false => ∃ a ∈ vb.block.ancestors.toList, a.round = slot.round ∧ a.author = slot.authority
      | _ => ∀ a ∈ vb.block.ancestors.toList, ¬(a.round = slot.round ∧ a.author = slot.authority))
    ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    (fun pref x xs st hsplit ⟨hst, hpref⟩ => by
      by_cases hm : (x.round == slot.round && x.author == slot.authority) = true
      · simp only [hm, ↓reduceIte]
        have ⟨hr, ha⟩ := Bool.and_eq_true _ _ |>.mp hm
        refine ⟨x, ?_, beq_iff_eq.mp hr, beq_iff_eq.mp ha⟩
        rw [← hsplit]; simp
      · simp only [hm]
        refine ⟨rfl, fun a ha => ?_⟩
        rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hpref a ha
        · rintro ⟨hr, ha'⟩
          apply hm
          simp [hr, ha'])
    (fun st ⟨hst, hpref⟩ => by rw [hst]; exact hpref)
  cases hres : (forIn (m := Id) vb.block.ancestors.toList ((none : Option Bool), ())
    (fun anc _ =>
      if (anc.round == slot.round && anc.author == slot.authority) = true then
        ForInStep.done (some false, ())
      else
        ForInStep.yield (none, ()))).1 with
  | none =>
    rw [hres] at hinv
    simp only [true_iff]; exact hinv
  | some b =>
    rw [hres] at hinv
    cases b with
    | true =>
      simp only [true_iff]; exact hinv
    | false =>
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      obtain ⟨a, ha, hr, hauth⟩ := hinv
      exact hall a ha ⟨hr, hauth⟩

/-- For any voting block `vb` whose ancestors all have `round ≤ slot.round`,
blaming `slot` guarantees `findSupportedBlock dag slot vb = none`. -/
theorem findSupportedBlock_none_of_isBlame (dag : DagState) (slot : Slot) (vb : VerifiedBlock)
    (hblame : isBlame vb slot = true)
    (hancLe : ∀ anc ∈ vb.block.ancestors.toList, anc.round ≤ slot.round) :
    findSupportedBlock dag slot vb = none := by
  have hno := (isBlame_iff_no_slot_ancestor vb slot).mp hblame
  unfold findSupportedBlock
  by_cases hle : vb.block.round ≤ slot.round
  · simp [Id.run, pure, hle]
  · simp only [Id.run, pure, Bind.bind, hle, ↓reduceIte,
      Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
    -- Outer loop invariant: return-slot stays `none` and `work` is either `#[vb]` or `#[]`.
    split
    · rename_i res hEq
      exfalso
      revert hEq
      apply list_forIn_inv
        (P := fun _ (r : Option (Option BlockRef) × Array VerifiedBlock × Array BlockRef) =>
          r.1 = none ∧ (r.2.1 = #[vb] ∨ r.2.1 = #[]))
        (Q := fun (r : Option (Option BlockRef) × Array VerifiedBlock × Array BlockRef) =>
          r.1 = some res → False)
      · exact ⟨rfl, Or.inl rfl⟩
      · intro _ _ r ⟨_, hrw⟩
        rcases hrw with hw | hw
        · rw [hw]
          simp only [Array.size_singleton, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
          have hcur : (#[vb])[1 - 1]! = vb := rfl
          have hpop : (#[vb]).pop = (#[] : Array VerifiedBlock) := rfl
          rw [hcur, hpop, array_forIn_eq_toList]
          split
          · rename_i r1 hEq1
            split at hEq1
            · cases hEq1
            · injection hEq1 with hr1
              rw [← hr1]
              refine ⟨rfl, Or.inr ?_⟩
              apply list_forIn_mem_inv
                (P := fun _ _ (s : Option (Option BlockRef) × Array VerifiedBlock × Array BlockRef) =>
                  s.1 = none ∧ s.2.1 = #[])
                (Q := fun (s : Option (Option BlockRef) × Array VerifiedBlock × Array BlockRef) =>
                  s.2.1 = #[])
              · exact ⟨rfl, rfl⟩
              · intro pref x xs s hsplit ⟨_, hs2⟩
                have hx : x ∈ vb.block.ancestors.toList := by rw [← hsplit]; simp
                have h1 : (x.round == slot.round && x.author == slot.authority) = false := by
                  cases h : (x.round == slot.round && x.author == slot.authority)
                  · rfl
                  · exfalso
                    have ⟨hr, ha⟩ := Bool.and_eq_true _ _ |>.mp h
                    exact hno x hx ⟨beq_iff_eq.mp hr, beq_iff_eq.mp ha⟩
                have h2 : ¬(x.round > slot.round) := by
                  have hxl := hancLe x hx
                  intro hgt
                  have := UInt32.le_iff_toNat_le.mp hxl
                  have := UInt32.lt_iff_toNat_lt.mp hgt
                  omega
                have h3 : (decide (x.round > slot.round) && !refArrayContains s.2.2 x) = false := by
                  simp [h2]
                simp only [h1, h3, Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, hs2⟩
              · intro s ⟨_, hs2⟩; exact hs2
          · rename_i s1 hEq2
            split at hEq2
            · rename_i r1 hInnerEq
              intro _
              revert hInnerEq
              apply list_forIn_mem_inv
                (P := fun _ _ (s : Option (Option BlockRef) × Array VerifiedBlock × Array BlockRef) =>
                  s.1 = none ∧ s.2.1 = #[])
                (Q := fun (s : Option (Option BlockRef) × Array VerifiedBlock × Array BlockRef) =>
                  s.1 = some r1 → False)
              · exact ⟨rfl, rfl⟩
              · intro pref x xs s hsplit ⟨_, hs2⟩
                have hx : x ∈ vb.block.ancestors.toList := by rw [← hsplit]; simp
                have h1 : (x.round == slot.round && x.author == slot.authority) = false := by
                  cases h : (x.round == slot.round && x.author == slot.authority)
                  · rfl
                  · exfalso
                    have ⟨hr, ha⟩ := Bool.and_eq_true _ _ |>.mp h
                    exact hno x hx ⟨beq_iff_eq.mp hr, beq_iff_eq.mp ha⟩
                have h2 : ¬(x.round > slot.round) := by
                  have hxl := hancLe x hx
                  intro hgt
                  have := UInt32.le_iff_toNat_le.mp hxl
                  have := UInt32.lt_iff_toNat_lt.mp hgt
                  omega
                have h3 : (decide (x.round > slot.round) && !refArrayContains s.2.2 x) = false := by
                  simp [h2]
                simp only [h1, h3, Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, hs2⟩
              · intro s ⟨hs1, _⟩ hcontra; rw [hs1] at hcontra; cases hcontra
            · cases hEq2
        · rw [hw]
          simp
      · intro _ ⟨hr1, _⟩ hcontra; rw [hr1] at hcontra; cases hcontra
    · rfl

/-- **Core Vote-vs-Blame Mutual Exclusivity**: no voting block `vb` with valid ancestors
(`anc.round ≤ leaderBlock.block.round`) can BOTH vote for `leaderBlock` AND blame `leaderBlock.slot`. -/
theorem isVote_and_isBlame_impossible (dag : DagState) (vb leaderBlock : VerifiedBlock)
    (hancLe : ∀ anc ∈ vb.block.ancestors.toList, anc.round ≤ leaderBlock.block.round) :
    ¬(isVote dag vb leaderBlock = true ∧ isBlame vb leaderBlock.slot = true) := by
  rintro ⟨hvote, hblame⟩
  unfold isVote at hvote
  have hnone := findSupportedBlock_none_of_isBlame dag leaderBlock.slot vb hblame hancLe
  rw [hnone] at hvote
  simp at hvote

/-- **Vote Uniqueness**: a single voting block `vb` can vote for at most ONE `BlockRef` at any slot. -/
theorem isVote_unique_leader (dag : DagState) (vb B₁ B₂ : VerifiedBlock)
    (hslot : B₁.slot = B₂.slot)
    (hv1 : isVote dag vb B₁ = true)
    (hv2 : isVote dag vb B₂ = true) :
    B₁.ref = B₂.ref := by
  unfold isVote at hv1 hv2
  rw [hslot] at hv1
  cases hfs : findSupportedBlock dag B₂.slot vb with
  | none => rw [hfs] at hv1; simp at hv1
  | some r =>
    rw [hfs] at hv1 hv2
    have h1 := (blockRef_beq_iff r B₁.ref).mp hv1
    have h2 := (blockRef_beq_iff r B₂.ref).mp hv2
    rw [← h1, h2]

/-- Exact stake and witness invariant of `collectVoteTracker`. -/
theorem collectVoteTracker_spec (dag : DagState) (cert leaderBlock : VerifiedBlock)
    (htotal : dag.committee.totalStake.toNat = stakeSumAll dag.committee.authorities) :
    let tr := collectVoteTracker dag cert leaderBlock
    tr.seen.size = dag.committee.authorities.size ∧
    tr.stake.toNat = subsetStake dag.committee.authorities tr.seen ∧
    (∀ i, i < dag.committee.authorities.size → ∀ (hs : i < tr.seen.size),
      tr.seen[i]'hs = true →
        ∃ ancRef ∈ cert.block.ancestors.toList, ∃ pv,
          ancRef.round > leaderBlock.block.round ∧
          ancRef.author.toNat = i ∧
          dag.getBlock ancRef = some pv ∧
          isVote dag pv leaderBlock = true) := by
  unfold collectVoteTracker ConsensusCommittee.size
  simp only [Id.run, pure, array_forIn_eq_toList]
  have ⟨h0sz, h0st, h0sub, h0f⟩ := stakeTracker_empty_spec dag.committee.authorities
  exact list_forIn_mem_inv cert.block.ancestors.toList (StakeTracker.empty dag.committee.authorities.size)
    (fun ancRef st =>
      if ancRef.round > leaderBlock.block.round then
        match dag.getBlock ancRef with
        | some pv =>
          if isVote dag pv leaderBlock = true then
            ForInStep.yield (StakeTracker.add st dag.committee ancRef.author)
          else ForInStep.yield st
        | none => ForInStep.yield st
      else ForInStep.yield st)
    (fun _ _ st =>
      st.seen.size = dag.committee.authorities.size ∧
      st.stake.toNat = subsetStake dag.committee.authorities st.seen ∧
      (∀ i, i < dag.committee.authorities.size → ∀ (hs : i < st.seen.size),
        st.seen[i]'hs = true →
          ∃ ancRef ∈ cert.block.ancestors.toList, ∃ pv,
            ancRef.round > leaderBlock.block.round ∧
            ancRef.author.toNat = i ∧
            dag.getBlock ancRef = some pv ∧
            isVote dag pv leaderBlock = true))
    (fun st =>
      st.seen.size = dag.committee.authorities.size ∧
      st.stake.toNat = subsetStake dag.committee.authorities st.seen ∧
      (∀ i, i < dag.committee.authorities.size → ∀ (hs : i < st.seen.size),
        st.seen[i]'hs = true →
          ∃ ancRef ∈ cert.block.ancestors.toList, ∃ pv,
            ancRef.round > leaderBlock.block.round ∧
            ancRef.author.toNat = i ∧
            dag.getBlock ancRef = some pv ∧
            isVote dag pv leaderBlock = true))
    ⟨h0sz, by rw [h0st, h0sub]; rfl, fun i _ hs ht => by rw [h0f i hs] at ht; simp at ht⟩
    (fun pref x xs st hsplit ⟨hsz, hsum, hwit⟩ => by
      have hx : x ∈ cert.block.ancestors.toList := by rw [← hsplit]; simp
      by_cases hgt : x.round > leaderBlock.block.round
      · simp only [hgt, ↓reduceIte]
        cases hgb : dag.getBlock x with
        | none => exact ⟨hsz, hsum, hwit⟩
        | some pv =>
          by_cases hv : isVote dag pv leaderBlock = true
          · simp only [hv, ↓reduceIte]
            have ⟨hsz', hsum', hseen'⟩ := stakeTracker_add_preserves st dag.committee x.author htotal hsz hsum
            refine ⟨hsz', hsum', fun i hi hs ht => ?_⟩
            rcases hseen' i hi hs ht with hold | heq
            · exact hwit i hi (hsz ▸ hi) hold
            · exact ⟨x, hx, pv, hgt, heq.symm, hgb, hv⟩
          · simp only [hv]; exact ⟨hsz, hsum, hwit⟩
      · simp only [hgt, ↓reduceIte]; exact ⟨hsz, hsum, hwit⟩)
    (fun _ h => h)

/-- Exact stake and witness invariant of `collectBlameTracker`. -/
theorem collectBlameTracker_spec (dag : DagState) (votingRound : Round) (slot : Slot)
    (htotal : dag.committee.totalStake.toNat = stakeSumAll dag.committee.authorities) :
    let tr := collectBlameTracker dag votingRound slot
    tr.seen.size = dag.committee.authorities.size ∧
    tr.stake.toNat = subsetStake dag.committee.authorities tr.seen ∧
    (∀ i, i < dag.committee.authorities.size → ∀ (hs : i < tr.seen.size),
      tr.seen[i]'hs = true →
        ∃ vb ∈ (dag.blocksAtRound votingRound).toList,
          vb.block.author.toNat = i ∧ isBlame vb slot = true) := by
  unfold collectBlameTracker ConsensusCommittee.size
  simp only [Id.run, pure, array_forIn_eq_toList]
  have ⟨h0sz, h0st, h0sub, h0f⟩ := stakeTracker_empty_spec dag.committee.authorities
  exact list_forIn_mem_inv (dag.blocksAtRound votingRound).toList (StakeTracker.empty dag.committee.authorities.size)
    (fun vb st =>
      if isBlame vb slot = true then
        ForInStep.yield (StakeTracker.add st dag.committee vb.block.author)
      else ForInStep.yield st)
    (fun _ _ st =>
      st.seen.size = dag.committee.authorities.size ∧
      st.stake.toNat = subsetStake dag.committee.authorities st.seen ∧
      (∀ i, i < dag.committee.authorities.size → ∀ (hs : i < st.seen.size),
        st.seen[i]'hs = true →
          ∃ vb ∈ (dag.blocksAtRound votingRound).toList,
            vb.block.author.toNat = i ∧ isBlame vb slot = true))
    (fun st =>
      st.seen.size = dag.committee.authorities.size ∧
      st.stake.toNat = subsetStake dag.committee.authorities st.seen ∧
      (∀ i, i < dag.committee.authorities.size → ∀ (hs : i < st.seen.size),
        st.seen[i]'hs = true →
          ∃ vb ∈ (dag.blocksAtRound votingRound).toList,
            vb.block.author.toNat = i ∧ isBlame vb slot = true))
    ⟨h0sz, by rw [h0st, h0sub]; rfl, fun i _ hs ht => by rw [h0f i hs] at ht; simp at ht⟩
    (fun pref x xs st hsplit ⟨hsz, hsum, hwit⟩ => by
      have hx : x ∈ (dag.blocksAtRound votingRound).toList := by rw [← hsplit]; simp
      by_cases hb : isBlame x slot = true
      · simp only [hb, ↓reduceIte]
        have ⟨hsz', hsum', hseen'⟩ := stakeTracker_add_preserves st dag.committee x.block.author htotal hsz hsum
        refine ⟨hsz', hsum', fun i hi hs ht => ?_⟩
        rcases hseen' i hi hs ht with hold | heq
        · exact hwit i hi (hsz ▸ hi) hold
        · exact ⟨x, hx, heq.symm, hb⟩
      · simp only [hb]; exact ⟨hsz, hsum, hwit⟩)
    (fun _ h => h)

/-- Exact stake and witness invariant of `collectSupportTracker`. -/
theorem collectSupportTracker_spec (dag : DagState) (decRound : Round) (leaderBlock : VerifiedBlock)
    (htotal : dag.committee.totalStake.toNat = stakeSumAll dag.committee.authorities) :
    let tr := collectSupportTracker dag decRound leaderBlock
    tr.seen.size = dag.committee.authorities.size ∧
    tr.stake.toNat = subsetStake dag.committee.authorities tr.seen ∧
    (∀ i, i < dag.committee.authorities.size → ∀ (hs : i < tr.seen.size),
      tr.seen[i]'hs = true →
        ∃ db ∈ (dag.blocksAtRound decRound).toList,
          db.block.author.toNat = i ∧ isCertificate dag db leaderBlock = true) := by
  unfold collectSupportTracker ConsensusCommittee.size
  simp only [Id.run, pure, array_forIn_eq_toList]
  have ⟨h0sz, h0st, h0sub, h0f⟩ := stakeTracker_empty_spec dag.committee.authorities
  exact list_forIn_mem_inv (dag.blocksAtRound decRound).toList (StakeTracker.empty dag.committee.authorities.size)
    (fun db st =>
      if isCertificate dag db leaderBlock = true then
        ForInStep.yield (StakeTracker.add st dag.committee db.block.author)
      else ForInStep.yield st)
    (fun _ _ st =>
      st.seen.size = dag.committee.authorities.size ∧
      st.stake.toNat = subsetStake dag.committee.authorities st.seen ∧
      (∀ i, i < dag.committee.authorities.size → ∀ (hs : i < st.seen.size),
        st.seen[i]'hs = true →
          ∃ db ∈ (dag.blocksAtRound decRound).toList,
            db.block.author.toNat = i ∧ isCertificate dag db leaderBlock = true))
    (fun st =>
      st.seen.size = dag.committee.authorities.size ∧
      st.stake.toNat = subsetStake dag.committee.authorities st.seen ∧
      (∀ i, i < dag.committee.authorities.size → ∀ (hs : i < st.seen.size),
        st.seen[i]'hs = true →
          ∃ db ∈ (dag.blocksAtRound decRound).toList,
            db.block.author.toNat = i ∧ isCertificate dag db leaderBlock = true))
    ⟨h0sz, by rw [h0st, h0sub]; rfl, fun i _ hs ht => by rw [h0f i hs] at ht; simp at ht⟩
    (fun pref x xs st hsplit ⟨hsz, hsum, hwit⟩ => by
      have hx : x ∈ (dag.blocksAtRound decRound).toList := by rw [← hsplit]; simp
      by_cases hc : isCertificate dag x leaderBlock = true
      · simp only [hc, ↓reduceIte]
        have ⟨hsz', hsum', hseen'⟩ := stakeTracker_add_preserves st dag.committee x.block.author htotal hsz hsum
        refine ⟨hsz', hsum', fun i hi hs ht => ?_⟩
        rcases hseen' i hi hs ht with hold | heq
        · exact hwit i hi (hsz ▸ hi) hold
        · exact ⟨x, hx, heq.symm, hc⟩
      · simp only [hc]; exact ⟨hsz, hsum, hwit⟩)
    (fun _ h => h)

/-- Any direct-commit support quorum guarantees at least one certifying decision block exists. -/
theorem enoughLeaderSupport_exists_cert (dag : DagState) (decRound : Round) (B : VerifiedBlock)
    (htotal : dag.committee.totalStake.toNat = stakeSumAll dag.committee.authorities)
    (hsup : enoughLeaderSupport dag decRound B = true) :
    ∃ db ∈ (dag.blocksAtRound decRound).toList, isCertificate dag db B = true := by
  unfold enoughLeaderSupport ConsensusCommittee.reachedQuorum at hsup
  have ⟨hposB, hgeB⟩ := Bool.and_eq_true _ _ |>.mp hsup
  have hpos : dag.committee.totalStake.toNat > 0 := UInt64.lt_iff_toNat_lt.mp (decide_eq_true_eq.mp hposB)
  have hge : (collectSupportTracker dag decRound B).stake.toNat ≥ dag.committee.quorumThreshold.toNat :=
    UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hgeB)
  have ⟨_, hsum, hwit⟩ := collectSupportTracker_spec dag decRound B htotal
  have htb := threshold_bounds dag.committee.totalStake hpos
  have hsubPos : subsetStakePrefix dag.committee.authorities (collectSupportTracker dag decRound B).seen
      dag.committee.authorities.size > 0 := by
    unfold subsetStake at hsum
    unfold ConsensusCommittee.quorumThreshold at hge
    omega
  obtain ⟨i, hi, hs, _, ht, _⟩ := subsetStakePrefix_pos_exists _ _ _ hsubPos
  obtain ⟨db, hmem, _, hcert⟩ := hwit i hi hs ht
  exact ⟨db, hmem, hcert⟩

/-- **CROWN JEWEL #1 — Mysticeti Certificate-vs-Blame Safety Theorem**:
Under `< 1/3` Byzantine stake (`subsetStake byz < validityThreshold`) and honest non-equivocation
at voting round `r + 1`, it is **mathematically impossible** for a round-`r` leader block `B` to
have a round-`(r + 2)` certificate (`isCertificate`) AND for `B.slot` to simultaneously have a
round-`(r + 1)` blame quorum (`enoughLeaderBlame`)! -/
theorem mysticeti_certificate_and_blame_impossible
    (dag : DagState) (cert B : VerifiedBlock) (byz : Array Bool)
    (htotal : dag.committee.totalStake.toNat = stakeSumAll dag.committee.authorities)
    (hpos : dag.committee.totalStake.toNat > 0)
    (hByz : subsetStake dag.committee.authorities byz < dag.committee.validityThreshold.toNat)
    (hround : B.block.round < maxRound)
    (hcertAnc : ∀ anc ∈ cert.block.ancestors.toList, anc.round ≤ roundInc B.block.round)
    (hdagRef : ∀ ref b, dag.getBlock ref = some b → b.ref = ref)
    (hdagAnc : ∀ ref b, dag.getBlock ref = some b → ∀ a ∈ b.block.ancestors.toList, a.round < b.block.round)
    (hAtRound : ∀ vb ∈ (dag.blocksAtRound (roundInc B.block.round)).toList,
      dag.getBlock vb.ref = some vb ∧ vb.block.round = roundInc B.block.round)
    (hHonestUnique : ∀ i, i < dag.committee.authorities.size →
      (∀ hz : i < byz.size, byz[i] = false) →
      ∀ b₁ b₂, dag.getBlock b₁.ref = some b₁ → dag.getBlock b₂.ref = some b₂ →
        b₁.block.round = roundInc B.block.round → b₂.block.round = roundInc B.block.round →
        b₁.block.author.toNat = i → b₂.block.author.toNat = i → b₁ = b₂) :
    ¬(isCertificate dag cert B = true ∧
      enoughLeaderBlame dag (roundInc B.block.round) B.slot = true) := by
  rintro ⟨hcert, hblame⟩
  unfold isCertificate ConsensusCommittee.reachedQuorum at hcert
  unfold enoughLeaderBlame ConsensusCommittee.reachedQuorum at hblame
  have hVge : (collectVoteTracker dag cert B).stake.toNat ≥ dag.committee.quorumThreshold.toNat :=
    UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hcert).2)
  have hBge : (collectBlameTracker dag (roundInc B.block.round) B.slot).stake.toNat ≥
      dag.committee.quorumThreshold.toNat :=
    UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hblame).2)
  have ⟨_, hVsum, hVwit⟩ := collectVoteTracker_spec dag cert B htotal
  have ⟨_, hBsum, hBwit⟩ := collectBlameTracker_spec dag (roundInc B.block.round) B.slot htotal
  -- Apply Byzantine Quorum Intersection to obtain a common HONEST validator `i`
  obtain ⟨i, hi, hVi, hBi, hVt, hBt, hHon, _⟩ :=
    quorum_intersection_honest_validator dag.committee htotal hpos
      (collectVoteTracker dag cert B).seen
      (collectBlameTracker dag (roundInc B.block.round) B.slot).seen
      byz (hVsum ▸ hVge) (hBsum ▸ hBge) hByz
  -- Extract the honest validator's voting block `pv` and blaming block `vb`
  obtain ⟨ancRef, hancMem, pv, hancGt, hancAuth, hgetPv, hvotePv⟩ := hVwit i hi hVi hVt
  obtain ⟨vb, hvbMem, hvbAuth, hblameVb⟩ := hBwit i hi hBi hBt
  have hpvRef : pv.ref = ancRef := hdagRef ancRef pv hgetPv
  have hancLe := hcertAnc ancRef hancMem
  -- Since `B.block.round < ancRef.round ≤ B.block.round + 1`, `ancRef.round = roundInc B.block.round`!
  have hincNat := roundInc_toNat_of_lt B.block.round hround
  have hpvRound : pv.block.round = roundInc B.block.round := by
    have hr1 : ancRef.round = pv.block.round := by rw [← hpvRef]; rfl
    have hgtN := UInt32.lt_iff_toNat_lt.mp hancGt
    have hleN := UInt32.le_iff_toNat_le.mp hancLe
    rw [← hr1]
    cases ha : ancRef.round with | ofBitVec av =>
    cases hb : roundInc B.block.round with | ofBitVec bv =>
    congr 1; apply BitVec.eq_of_toNat_eq
    have ha' : av.toNat = ancRef.round.toNat := by rw [ha]; rfl
    have hb' : bv.toNat = (roundInc B.block.round).toNat := by rw [hb]; rfl
    omega
  have hpvAuth : pv.block.author.toNat = i := by
    have hauth : pv.block.author = ancRef.author := congrArg BlockRef.author hpvRef
    rw [hauth]; exact hancAuth
  have ⟨hgetVb, hvbRound⟩ := hAtRound vb hvbMem
  have hgetPvSelf : dag.getBlock pv.ref = some pv := by rw [hpvRef]; exact hgetPv
  -- Honest non-equivocation forces `pv = vb`!
  have heqBlock : pv = vb :=
    hHonestUnique i hi hHon pv vb hgetPvSelf hgetVb hpvRound hvbRound hpvAuth hvbAuth
  -- Every ancestor of `pv` has round `< roundInc B.block.round`, hence `≤ B.block.round`!
  have hpvAncLe : ∀ a ∈ pv.block.ancestors.toList, a.round ≤ B.block.round := by
    intro a ha
    have hlt := hdagAnc ancRef pv hgetPv a ha
    have hltN := UInt32.lt_iff_toNat_lt.mp hlt
    rw [hpvRound, hincNat] at hltN
    exact UInt32.le_iff_toNat_le.mpr (by omega)
  -- Contradiction: `pv` simultaneously votes for `B` and blames `B.slot`!
  rw [← heqBlock] at hblameVb
  exact isVote_and_isBlame_impossible dag pv B hpvAncLe ⟨hvotePv, hblameVb⟩

/-- **CROWN JEWEL #2 — Mysticeti Direct-Decision Safety Theorem**:
Under `< 1/3` Byzantine stake and honest non-equivocation at voting round `r + 1`,
it is **mathematically impossible** for a leader block `B` at round `r` to have BOTH a
direct-commit support quorum (`enoughLeaderSupport`) at decision round `r + 2` AND a
direct-skip blame quorum (`enoughLeaderBlame`) at voting round `r + 1`! -/
theorem mysticeti_direct_commit_and_direct_skip_impossible
    (dag : DagState) (decRound : Round) (B : VerifiedBlock) (byz : Array Bool)
    (htotal : dag.committee.totalStake.toNat = stakeSumAll dag.committee.authorities)
    (hpos : dag.committee.totalStake.toNat > 0)
    (hByz : subsetStake dag.committee.authorities byz < dag.committee.validityThreshold.toNat)
    (hround : B.block.round < maxRound)
    (hdecAnc : ∀ db ∈ (dag.blocksAtRound decRound).toList,
      ∀ anc ∈ db.block.ancestors.toList, anc.round ≤ roundInc B.block.round)
    (hdagRef : ∀ ref b, dag.getBlock ref = some b → b.ref = ref)
    (hdagAnc : ∀ ref b, dag.getBlock ref = some b → ∀ a ∈ b.block.ancestors.toList, a.round < b.block.round)
    (hAtRound : ∀ vb ∈ (dag.blocksAtRound (roundInc B.block.round)).toList,
      dag.getBlock vb.ref = some vb ∧ vb.block.round = roundInc B.block.round)
    (hHonestUnique : ∀ i, i < dag.committee.authorities.size →
      (∀ hz : i < byz.size, byz[i] = false) →
      ∀ b₁ b₂, dag.getBlock b₁.ref = some b₁ → dag.getBlock b₂.ref = some b₂ →
        b₁.block.round = roundInc B.block.round → b₂.block.round = roundInc B.block.round →
        b₁.block.author.toNat = i → b₂.block.author.toNat = i → b₁ = b₂) :
    ¬(enoughLeaderSupport dag decRound B = true ∧
      enoughLeaderBlame dag (roundInc B.block.round) B.slot = true) := by
  rintro ⟨hsup, hblame⟩
  obtain ⟨db, hdbMem, hcert⟩ := enoughLeaderSupport_exists_cert dag decRound B htotal hsup
  exact mysticeti_certificate_and_blame_impossible dag db B byz htotal hpos hByz hround
    (hdecAnc db hdbMem) hdagRef hdagAnc hAtRound hHonestUnique ⟨hcert, hblame⟩

/-- **CROWN JEWEL #3 — Mysticeti Certificate Uniqueness Safety Theorem**:
Under `< 1/3` Byzantine stake and honest non-equivocation at voting round `r + 1`,
NO two distinct equivocating leader blocks `B₁, B₂` at the same slot (`B₁.slot = B₂.slot`)
can BOTH possess valid certificates (`isCertificate`)! -/
theorem mysticeti_no_equivocating_certificates
    (dag : DagState) (cert₁ cert₂ B₁ B₂ : VerifiedBlock) (byz : Array Bool)
    (hslot : B₁.slot = B₂.slot)
    (htotal : dag.committee.totalStake.toNat = stakeSumAll dag.committee.authorities)
    (hpos : dag.committee.totalStake.toNat > 0)
    (hByz : subsetStake dag.committee.authorities byz < dag.committee.validityThreshold.toNat)
    (hround : B₁.block.round < maxRound)
    (hcert1Anc : ∀ anc ∈ cert₁.block.ancestors.toList, anc.round ≤ roundInc B₁.block.round)
    (hcert2Anc : ∀ anc ∈ cert₂.block.ancestors.toList, anc.round ≤ roundInc B₁.block.round)
    (hdagRef : ∀ ref b, dag.getBlock ref = some b → b.ref = ref)
    (hHonestUnique : ∀ i, i < dag.committee.authorities.size →
      (∀ hz : i < byz.size, byz[i] = false) →
      ∀ b₁ b₂, dag.getBlock b₁.ref = some b₁ → dag.getBlock b₂.ref = some b₂ →
        b₁.block.round = roundInc B₁.block.round → b₂.block.round = roundInc B₁.block.round →
        b₁.block.author.toNat = i → b₂.block.author.toNat = i → b₁ = b₂)
    (hc1 : isCertificate dag cert₁ B₁ = true)
    (hc2 : isCertificate dag cert₂ B₂ = true) :
    B₁.ref = B₂.ref := by
  have hEqRound : B₂.block.round = B₁.block.round := by
    have := congrArg Slot.round hslot; exact this.symm
  unfold isCertificate ConsensusCommittee.reachedQuorum at hc1 hc2
  have h1ge : (collectVoteTracker dag cert₁ B₁).stake.toNat ≥ dag.committee.quorumThreshold.toNat :=
    UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hc1).2)
  have h2ge : (collectVoteTracker dag cert₂ B₂).stake.toNat ≥ dag.committee.quorumThreshold.toNat :=
    UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hc2).2)
  have ⟨_, h1sum, h1wit⟩ := collectVoteTracker_spec dag cert₁ B₁ htotal
  have ⟨_, h2sum, h2wit⟩ := collectVoteTracker_spec dag cert₂ B₂ htotal
  obtain ⟨i, hi, h1i, h2i, h1t, h2t, hHon, _⟩ :=
    quorum_intersection_honest_validator dag.committee htotal hpos
      (collectVoteTracker dag cert₁ B₁).seen
      (collectVoteTracker dag cert₂ B₂).seen
      byz (h1sum ▸ h1ge) (h2sum ▸ h2ge) hByz
  obtain ⟨a1, ha1Mem, pv1, ha1Gt, ha1Auth, hget1, hv1⟩ := h1wit i hi h1i h1t
  obtain ⟨a2, ha2Mem, pv2, ha2Gt, ha2Auth, hget2, hv2⟩ := h2wit i hi h2i h2t
  have hincNat := roundInc_toNat_of_lt B₁.block.round hround
  have hpv1Ref := hdagRef a1 pv1 hget1
  have hpv2Ref := hdagRef a2 pv2 hget2
  have hpv1R : pv1.block.round = roundInc B₁.block.round := by
    have hr1 : a1.round = pv1.block.round := by rw [← hpv1Ref]; rfl
    have hgtN := UInt32.lt_iff_toNat_lt.mp ha1Gt
    have hleN := UInt32.le_iff_toNat_le.mp (hcert1Anc a1 ha1Mem)
    rw [← hr1]
    cases ha : a1.round with | ofBitVec av =>
    cases hb : roundInc B₁.block.round with | ofBitVec bv =>
    congr 1; apply BitVec.eq_of_toNat_eq
    have ha' : av.toNat = a1.round.toNat := by rw [ha]; rfl
    have hb' : bv.toNat = (roundInc B₁.block.round).toNat := by rw [hb]; rfl
    omega
  have hpv2R : pv2.block.round = roundInc B₁.block.round := by
    have hr2 : a2.round = pv2.block.round := by rw [← hpv2Ref]; rfl
    have hgtN := UInt32.lt_iff_toNat_lt.mp (hEqRound ▸ ha2Gt)
    have hleN := UInt32.le_iff_toNat_le.mp (hcert2Anc a2 ha2Mem)
    rw [← hr2]
    cases ha : a2.round with | ofBitVec av =>
    cases hb : roundInc B₁.block.round with | ofBitVec bv =>
    congr 1; apply BitVec.eq_of_toNat_eq
    have ha' : av.toNat = a2.round.toNat := by rw [ha]; rfl
    have hb' : bv.toNat = (roundInc B₁.block.round).toNat := by rw [hb]; rfl
    omega
  have hpv1A : pv1.block.author.toNat = i := by
    have hauth : pv1.block.author = a1.author := congrArg BlockRef.author hpv1Ref
    rw [hauth]; exact ha1Auth
  have hpv2A : pv2.block.author.toNat = i := by
    have hauth : pv2.block.author = a2.author := congrArg BlockRef.author hpv2Ref
    rw [hauth]; exact ha2Auth
  have heq : pv1 = pv2 :=
    hHonestUnique i hi hHon pv1 pv2 (by rw [hpv1Ref]; exact hget1) (by rw [hpv2Ref]; exact hget2)
      hpv1R hpv2R hpv1A hpv2A
  rw [← heq] at hv2
  exact isVote_unique_leader dag pv1 B₁ B₂ hslot hv1 hv2

/-- **CROWN JEWEL #4 — Mysticeti Direct-Commit Prevents Indirect-Skip Theorem**:
If `B` is directly committed at `decRound` (`enoughLeaderSupport`), then ANY causal ancestor
frontier `potential` (such as `dag.ancestorsAtRound anchor decRound`) covering a quorum of
`decRound` authors under `< 1/3` Byzantine stake and honest non-equivocation at `decRound`
MUST contain a certifying block `pc ∈ potential` satisfying `isCertificate dag pc B = true`! -/
theorem mysticeti_direct_commit_prevents_indirect_skip
    (dag : DagState) (decRound : Round) (B : VerifiedBlock)
    (potential : Array VerifiedBlock) (anchorMask byz : Array Bool)
    (htotal : dag.committee.totalStake.toNat = stakeSumAll dag.committee.authorities)
    (hpos : dag.committee.totalStake.toNat > 0)
    (hByz : subsetStake dag.committee.authorities byz < dag.committee.validityThreshold.toNat)
    (hsup : enoughLeaderSupport dag decRound B = true)
    (hAnchorQuorum : subsetStake dag.committee.authorities anchorMask ≥ dag.committee.quorumThreshold.toNat)
    (hAnchorWit : ∀ i, i < dag.committee.authorities.size → ∀ (hm : i < anchorMask.size),
      anchorMask[i]'hm = true →
        ∃ pc ∈ potential.toList, pc.block.author.toNat = i ∧ pc.block.round = decRound)
    (hDecRound : ∀ db ∈ (dag.blocksAtRound decRound).toList, db.block.round = decRound)
    (hHonestDecUnique : ∀ i, i < dag.committee.authorities.size →
      (∀ hz : i < byz.size, byz[i] = false) →
      ∀ db pc, db ∈ (dag.blocksAtRound decRound).toList → pc ∈ potential.toList →
        db.block.round = decRound → pc.block.round = decRound →
        db.block.author.toNat = i → pc.block.author.toNat = i → db = pc) :
    ∃ pc ∈ potential.toList, isCertificate dag pc B = true := by
  unfold enoughLeaderSupport ConsensusCommittee.reachedQuorum at hsup
  have hSge : (collectSupportTracker dag decRound B).stake.toNat ≥ dag.committee.quorumThreshold.toNat :=
    UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hsup).2)
  have ⟨_, hSsum, hSwit⟩ := collectSupportTracker_spec dag decRound B htotal
  obtain ⟨i, hi, hSi, hAi, hSt, hAt, hHon, _⟩ :=
    quorum_intersection_honest_validator dag.committee htotal hpos
      (collectSupportTracker dag decRound B).seen anchorMask byz
      (hSsum ▸ hSge) hAnchorQuorum hByz
  obtain ⟨db, hdbMem, hdbAuth, hcert⟩ := hSwit i hi hSi hSt
  obtain ⟨pc, hpcMem, hpcAuth, hpcRound⟩ := hAnchorWit i hi hAi hAt
  have heq : db = pc :=
    hHonestDecUnique i hi hHon db pc hdbMem hpcMem (hDecRound db hdbMem) hpcRound hdbAuth hpcAuth
  exact ⟨pc, hpcMem, heq ▸ hcert⟩

/-- **End-to-End `BaseCommitter.tryDirectDecide` Safety Corollary**:
Under `< 1/3` Byzantine stake and honest non-equivocation, if `B` has direct-commit support
at `decRound = bc.decisionRound (bc.waveNumber B.block.round)`, then `bc.tryDirectDecide dag B.slot`
CANNOT return `.skip B.slot` (and if `B` is in `dag.blocksAtSlot B.slot`, it MUST commit a block
whose `BlockRef` equals `B.ref`)! -/
theorem baseCommitter_tryDirectDecide_safe_of_support
    (bc : BaseCommitter) (dag : DagState) (B : VerifiedBlock) (byz : Array Bool)
    (htotal : dag.committee.totalStake.toNat = stakeSumAll dag.committee.authorities)
    (hpos : dag.committee.totalStake.toNat > 0)
    (hByz : subsetStake dag.committee.authorities byz < dag.committee.validityThreshold.toNat)
    (hround : B.block.round < maxRound)
    (hdecAnc : ∀ db ∈ (dag.blocksAtRound (bc.decisionRound (bc.waveNumber B.block.round))).toList,
      ∀ anc ∈ db.block.ancestors.toList, anc.round ≤ roundInc B.block.round)
    (hdagRef : ∀ ref b, dag.getBlock ref = some b → b.ref = ref)
    (hdagAnc : ∀ ref b, dag.getBlock ref = some b → ∀ a ∈ b.block.ancestors.toList, a.round < b.block.round)
    (hAtRound : ∀ vb ∈ (dag.blocksAtRound (roundInc B.block.round)).toList,
      dag.getBlock vb.ref = some vb ∧ vb.block.round = roundInc B.block.round)
    (hHonestUnique : ∀ i, i < dag.committee.authorities.size →
      (∀ hz : i < byz.size, byz[i] = false) →
      ∀ b₁ b₂, dag.getBlock b₁.ref = some b₁ → dag.getBlock b₂.ref = some b₂ →
        b₁.block.round = roundInc B.block.round → b₂.block.round = roundInc B.block.round →
        b₁.block.author.toNat = i → b₂.block.author.toNat = i → b₁ = b₂)
    (hsup : enoughLeaderSupport dag (bc.decisionRound (bc.waveNumber B.block.round)) B = true)
    (hBslot : B ∈ (dag.blocksAtSlot B.slot).toList)
    (hSlotAll : ∀ lb ∈ (dag.blocksAtSlot B.slot).toList, lb.slot = B.slot) :
    ∃ lb, bc.tryDirectDecide dag B.slot = .commit lb ∧ lb.ref = B.ref := by
  have hNoBlame : enoughLeaderBlame dag (roundInc B.block.round) B.slot = false := by
    cases hb : enoughLeaderBlame dag (roundInc B.block.round) B.slot
    · rfl
    · exfalso
      exact mysticeti_direct_commit_and_direct_skip_impossible dag
        (bc.decisionRound (bc.waveNumber B.block.round)) B byz
        htotal hpos hByz hround hdecAnc hdagRef hdagAnc hAtRound hHonestUnique ⟨hsup, hb⟩
  unfold BaseCommitter.tryDirectDecide
  change (Id.run do
    let votingRound := roundInc B.block.round
    if enoughLeaderBlame dag votingRound B.slot then
      return LeaderStatus.skip B.slot
    let wave := bc.waveNumber B.block.round
    let decRound := bc.decisionRound wave
    let leaderBlocks := dag.blocksAtSlot B.slot
    for lb in leaderBlocks do
      if enoughLeaderSupport dag decRound lb then
        return LeaderStatus.commit lb
    return LeaderStatus.undecided B.slot) |> fun st => ∃ lb, st = .commit lb ∧ lb.ref = B.ref
  simp only [Id.run, pure, Bind.bind, hNoBlame, Bool.false_eq_true, ↓reduceIte, array_forIn_eq_toList]
  let decRound := bc.decisionRound (bc.waveNumber B.block.round)
  have hinv := list_forIn_mem_inv (dag.blocksAtSlot B.slot).toList
    ((none : Option LeaderStatus), ())
    (fun lb _ =>
      if enoughLeaderSupport dag decRound lb = true then
        ForInStep.done (some (.commit lb), ())
      else ForInStep.yield (none, ()))
    (fun pref _ st => st.1 = none ∧ B ∉ pref)
    (fun st => ∃ lb, st.1 = some (.commit lb) ∧ lb ∈ (dag.blocksAtSlot B.slot).toList ∧
      enoughLeaderSupport dag decRound lb = true)
    ⟨rfl, List.not_mem_nil⟩
    (fun pref x xs st hsplit ⟨_, hBnot⟩ => by
      have hx : x ∈ (dag.blocksAtSlot B.slot).toList := by rw [← hsplit]; simp
      cases hs : enoughLeaderSupport dag decRound x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, fun hmem => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hp | rfl
        · exact hBnot hp
        · rw [hsup] at hs; cases hs
      · simp only [↓reduceIte]
        exact ⟨x, rfl, hx, hs⟩)
    (fun _ ⟨_, hBnot⟩ => False.elim (hBnot hBslot))
  obtain ⟨lb, hst, hlbMem, hlbSup⟩ := hinv
  rw [hst]
  refine ⟨lb, rfl, ?_⟩
  obtain ⟨db1, hdb1Mem, hcert1⟩ := enoughLeaderSupport_exists_cert dag decRound B htotal hsup
  obtain ⟨db2, hdb2Mem, hcert2⟩ := enoughLeaderSupport_exists_cert dag decRound lb htotal hlbSup
  have hEqRef := mysticeti_no_equivocating_certificates dag db1 db2 B lb byz
    (hSlotAll lb hlbMem).symm htotal hpos hByz hround
    (hdecAnc db1 hdb1Mem) (hdecAnc db2 hdb2Mem) hdagRef hHonestUnique hcert1 hcert2
  exact hEqRef.symm

-- ============================================================================
-- Section 5: Linearizer Determinism, Duplicate-Freedom, Causality & Monotonicity
-- ============================================================================

private theorem list_swap_adj_perm {α : Type} [Inhabited α] (l : List α) (k : Nat)
    (hk : k + 1 < l.length) :
    ((l.set (k + 1) l[k]!).set k l[k + 1]!).Perm l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero =>
      cases l with
      | nil => simp at hk
      | cons b t =>
        simp only [List.length_cons] at hk
        have h0 : (a :: b :: t)[0]! = a := rfl
        have h1 : (a :: b :: t)[1]! = b := rfl
        rw [h0, h1]
        simp only [List.set_cons_succ, List.set_cons_zero]
        exact List.Perm.swap a b t
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk1 : (a :: l)[k' + 1]! = l[k']! := by
        rw [getElem!_pos (a :: l) (k' + 1) (by simp; omega),
            getElem!_pos l k' (by omega)]; rfl
      have hk2 : (a :: l)[k' + 2]! = l[k' + 1]! := by
        rw [getElem!_pos (a :: l) (k' + 2) (by simp; omega),
            getElem!_pos l (k' + 1) (by omega)]; rfl
      rw [hk1, hk2]
      simp only [List.set_cons_succ]
      exact List.Perm.cons a (ih k' (by omega))

private theorem array_swap_adj_perm {α : Type} [Inhabited α] (a : Array α) (j : Nat)
    (hj0 : j > 0) (hj : j < a.size) :
    ((a.set! j a[j - 1]!).set! (j - 1) a[j]!).toList.Perm a.toList := by
  cases a with | mk l =>
  have hjl : j < l.length := hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h1 : ({ toList := l } : Array α)[k]! = l[k]! := by
    rw [getElem!_pos ({ toList := l } : Array α) k (by change k < l.length; omega),
        getElem!_pos l k (by omega)]; rfl
  have h2 : ({ toList := l } : Array α)[k + 1]! = l[k + 1]! := by
    rw [getElem!_pos ({ toList := l } : Array α) (k + 1) hjl,
        getElem!_pos l (k + 1) hjl]; rfl
  simp only [Nat.add_sub_cancel]
  rw [h1, h2]
  have hset1 : ({ toList := l } : Array α).set! (k + 1) l[k]! = ⟨l.set (k + 1) l[k]!⟩ := by
    simp [Array.set!, Array.setIfInBounds]; intro h; omega
  rw [hset1]
  have hklt : k < ({ toList := l.set (k + 1) l[k]! } : Array α).size := by
    change k < (l.set (k + 1) l[k]!).length; simp; omega
  have hset2 : ({ toList := l.set (k + 1) l[k]! } : Array α).set! k l[k + 1]! =
      ⟨(l.set (k + 1) l[k]!).set k l[k + 1]!⟩ := by
    simp [Array.set!, Array.setIfInBounds]; intro h; omega
  rw [hset2]
  exact list_swap_adj_perm l k hjl

/-- `sortVerifiedBlocks` is an exact permutation of its input (hence preserves exact membership and `Nodup`). -/
theorem sortVerifiedBlocks_perm (blocks : Array VerifiedBlock) :
    (sortVerifiedBlocks blocks).toList.Perm blocks.toList := by
  unfold sortVerifiedBlocks
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  apply list_forIn_inv
    (P := fun rem (out : Array VerifiedBlock) =>
      ∃ t m, rem = List.range' t m ∧ t + m = blocks.size ∧ out.size = t ∧
        out.toList.Perm (blocks.toList.take t))
    (Q := fun (out : Array VerifiedBlock) => out.toList.Perm blocks.toList)
  · exact ⟨0, blocks.size, rfl, Nat.zero_add _, by simp [Array.emptyWithCapacity], by simp [Array.emptyWithCapacity]⟩
  · intro x xs out ⟨t, m, hrem, htm, hsz, hperm⟩
    obtain ⟨hmpos, rfl, hxs⟩ := range'_eq_cons_iff hrem
    have hxlt : x < blocks.size := by omega
    have htake : blocks.toList.take (x + 1) = blocks.toList.take x ++ [blocks[x]!] := by
      rw [getElem!_pos blocks x hxlt]
      exact List.take_succ_eq_append_getElem (by simpa using hxlt)
    have hpushPerm : (out.push blocks[x]!).toList.Perm (blocks.toList.take (x + 1)) := by
      rw [Array.toList_push, htake]
      exact hperm.append_right [blocks[x]!]
    refine ⟨x + 1, m - 1, hxs, by omega, ?_, ?_⟩
    · apply list_forIn_inv
        (P := fun _ (st : Array VerifiedBlock × Nat) => st.1.size = x + 1)
        (Q := fun (st : Array VerifiedBlock × Nat) => st.1.size = x + 1)
      · simp [Array.size_push, hsz]
      · intro _ _ st hst
        cases h0 : (st.2 == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hlt : BlockRef.lt blocks[x]!.ref st.1[st.2 - 1]!.ref
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hst
          · simp only [↓reduceIte, Array.set!, Array.size_setIfInBounds, hst]
        · simp only [↓reduceIte]; exact hst
      · intro _ h; exact h
    · apply list_forIn_inv
        (P := fun _ (st : Array VerifiedBlock × Nat) =>
          st.1.size = x + 1 ∧ st.2 < st.1.size ∧ st.1[st.2]! = blocks[x]! ∧
          st.1.toList.Perm (blocks.toList.take (x + 1)))
        (Q := fun (st : Array VerifiedBlock × Nat) => st.1.toList.Perm (blocks.toList.take (x + 1)))
      · refine ⟨by simp [Array.size_push, hsz], by simp [Array.size_push, hsz], ?_, hpushPerm⟩
        have hidx : (out.push blocks[x]!).size - 1 = out.size := by simp [Array.size_push]
        rw [hidx, getElem!_pos (out.push blocks[x]!) out.size (by simp [Array.size_push])]
        exact Array.getElem_push_eq
      · intro _ _ st ⟨hssz, hsj, hitem, hp⟩
        cases h0 : (st.2 == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hjpos : st.2 > 0 := by
            have hne : st.2 ≠ 0 := fun h => by rw [h] at h0; simp at h0
            omega
          cases hlt : BlockRef.lt blocks[x]!.ref st.1[st.2 - 1]!.ref
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hp
          · simp only [↓reduceIte]
            have hswp := array_swap_adj_perm st.1 st.2 hjpos hsj
            rw [hitem] at hswp
            refine ⟨by simp [Array.set!, hssz], by simp [Array.set!]; omega, ?_, hswp.trans hp⟩
            rw [getElem!_pos _ (st.2 - 1) (by simp [Array.set!]; omega)]
            simp [Array.set!]
        · simp only [↓reduceIte]; exact hp
      · intro _ ⟨_, _, _, hp⟩; exact hp
  · intro out ⟨t, m, hrem, htm, _, hp⟩
    have hm0 := range'_eq_nil_iff hrem
    have ht : t = blocks.size := by omega
    subst ht
    have htakeAll : blocks.toList.take blocks.size = blocks.toList :=
      List.take_of_length_le (by simp)
    rw [htakeAll] at hp
    exact hp

/-- `sortVerifiedBlocks` preserves duplicate-freedom of block references. -/
theorem sortVerifiedBlocks_nodup_refs (blocks : Array VerifiedBlock)
    (hnd : (blocks.toList.map VerifiedBlock.ref).Nodup) :
    ((sortVerifiedBlocks blocks).toList.map VerifiedBlock.ref).Nodup :=
  ((sortVerifiedBlocks_perm blocks).map VerifiedBlock.ref).nodup_iff.mpr hnd

/-- Count of uncommitted entries currently in `dag.entries`. -/
def uncommittedCount (entries : List DagEntry) : Nat :=
  match entries with
  | [] => 0
  | e :: es => (if e.committed then 0 else 1) + uncommittedCount es

private theorem uncommittedCount_le_length (entries : List DagEntry) :
    uncommittedCount entries ≤ entries.length := by
  induction entries with
  | nil => simp [uncommittedCount]
  | cons e es ih =>
    simp only [uncommittedCount, List.length_cons]
    cases e.committed <;> simp <;> omega

private theorem uncommittedCount_set_true (l : List DagEntry) (i : Nat) (hi : i < l.length)
    (hfalse : l[i].committed = false) :
    uncommittedCount (l.set i ⟨l[i].block, true⟩) + 1 = uncommittedCount l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hfalse
      simp only [List.set_cons_zero, uncommittedCount, hfalse, ↓reduceIte, Bool.false_eq_true]
      omega
    | succ i' =>
      simp only [List.length_cons] at hi
      simp only [List.getElem_cons_succ] at hfalse ⊢
      simp only [List.set_cons_succ, uncommittedCount]
      have hsub := ih i' (by omega) hfalse
      omega

/-- Structural predicate: all non-genesis entries in `dag` have distinct `BlockRef`s. -/
def DagEntriesUnique (dag : DagState) : Prop :=
  ∀ i j (hi : i < dag.entries.size) (hj : j < dag.entries.size),
    dag.entries[i].block.ref = dag.entries[j].block.ref → i = j

private theorem isCommitted_iff_entry (dag : DagState) (ref : BlockRef)
    (hgtG : ref.round ≠ genesisRound) (hgtGc : ¬(ref.round ≤ dag.gcRound))
    (huniq : DagEntriesUnique dag) :
    dag.isCommitted ref = true ↔
      ∃ i, ∃ (hi : i < dag.entries.size), dag.entries[i].block.ref = ref ∧ dag.entries[i].committed = true := by
  unfold DagState.isCommitted
  have hcond : (ref.round == genesisRound || decide (ref.round ≤ dag.gcRound)) = false := by
    cases h1 : (ref.round == genesisRound)
    · simp [hgtGc]
    · exact False.elim (hgtG (beq_iff_eq.mp h1))
  simp only [Id.run, pure, Bind.bind, hcond, Bool.false_eq_true, ↓reduceIte, array_forIn_eq_toList]
  have hinv := list_forIn_mem_inv dag.entries.toList ((none : Option Bool), ())
    (fun e _ =>
      if BlockRef.beq e.block.ref ref = true then ForInStep.done (some e.committed, ())
      else ForInStep.yield (none, ()))
    (fun pref _ st => st.1 = none ∧ ∀ e ∈ pref, e.block.ref ≠ ref)
    (fun st =>
      match st.1 with
      | some c => ∃ e ∈ dag.entries.toList, e.block.ref = ref ∧ e.committed = c
      | none => ∀ e ∈ dag.entries.toList, e.block.ref ≠ ref)
    ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    (fun pref x xs st hsplit ⟨_, hpref⟩ => by
      have hx : x ∈ dag.entries.toList := by rw [← hsplit]; simp
      cases hb : BlockRef.beq x.block.ref ref
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, fun e he => ?_⟩
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with hp | rfl
        · exact hpref e hp
        · intro heq; rw [(blockRef_beq_iff _ _).mpr heq] at hb; cases hb
      · simp only [↓reduceIte]
        exact ⟨x, hx, (blockRef_beq_iff _ _).mp hb, rfl⟩)
    (fun _ ⟨hst, hall⟩ => by rw [hst]; exact hall)
  cases hres : (forIn (m := Id) dag.entries.toList ((none : Option Bool), ())
    (fun e _ =>
      if BlockRef.beq e.block.ref ref = true then ForInStep.done (some e.committed, ())
      else ForInStep.yield (none, ()))).1 with
  | none =>
    rw [hres] at hinv
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨i, hi, href, _⟩
    exact hinv (dag.entries[i]'hi) (Array.getElem_mem_toList hi) href
  | some c =>
    rw [hres] at hinv
    obtain ⟨e, heMem, href, hce⟩ := hinv
    constructor
    · intro hct; subst hct
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heMem
      exact ⟨i, hi, href, hce⟩
    · rintro ⟨j, hj, hjref, hjcomm⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heMem
      have hij : i = j := huniq i j hi hj (href.trans hjref.symm)
      subst hij
      rw [← hce]
      exact hjcomm

/-- Complete specification of `DagState.setCommitted` when returning `true`:
it transitions `ref` from uncommitted to committed, preserves all blocks & uniqueness,
never un-commits any block, and strictly decrements `uncommittedCount` by 1. -/
theorem dagState_setCommitted_true_spec (dag dag' : DagState) (ref : BlockRef)
    (huniq : DagEntriesUnique dag)
    (hgtG : ref.round ≠ genesisRound) (hgtGc : ¬(ref.round ≤ dag.gcRound))
    (hres : dag.setCommitted ref = (dag', true)) :
    dag'.gcRound = dag.gcRound ∧
    dag'.entries.size = dag.entries.size ∧
    DagEntriesUnique dag' ∧
    dag.isCommitted ref = false ∧
    dag'.isCommitted ref = true ∧
    (∀ r, dag.isCommitted r = true → dag'.isCommitted r = true) ∧
    (∀ r, dag'.getBlock r = dag.getBlock r) ∧
    uncommittedCount dag'.entries.toList + 1 = uncommittedCount dag.entries.toList := by
  unfold DagState.setCommitted at hres
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at hres
  -- Extract the exact index `idx` where `setCommitted` matched and flipped `committed` from false to true.
  have hfind : ∃ idx, ∃ (hidx : idx < dag.entries.size),
      dag.entries[idx].block.ref = ref ∧
      dag.entries[idx].committed = false ∧
      dag'.entries = dag.entries.set! idx ⟨dag.entries[idx].block, true⟩ ∧
      dag'.gcRound = dag.gcRound ∧
      dag'.genesis = dag.genesis := by
    have hinv := list_forIn_inv (List.range' 0 dag.entries.size)
      ((none : Option (DagState × Bool)), ())
      (fun i _ =>
        let e := dag.entries[i]!
        if BlockRef.beq e.block.ref ref = true then
          if e.committed = true then
            ForInStep.done (some (dag, false), ())
          else
            let entries' := dag.entries.set! i ⟨e.block, true⟩
            let aIdx := ref.author.toNat
            let lcr' :=
              if (decide (aIdx < dag.lastCommittedRounds.size) &&
                  decide (ref.round > dag.lastCommittedRounds[aIdx]!)) = true then
                dag.lastCommittedRounds.set! aIdx ref.round
              else dag.lastCommittedRounds
            ForInStep.done (some ({ dag with entries := entries', lastCommittedRounds := lcr' }, true), ())
        else ForInStep.yield (none, ()))
      (fun rem st => ∃ t m, rem = List.range' t m ∧ t + m = dag.entries.size ∧ st.1 = none)
      (fun st =>
        match st.1 with
        | some (d, true) =>
          ∃ idx, ∃ (hidx : idx < dag.entries.size),
            dag.entries[idx].block.ref = ref ∧
            dag.entries[idx].committed = false ∧
            d.entries = dag.entries.set! idx ⟨dag.entries[idx].block, true⟩ ∧
            d.gcRound = dag.gcRound ∧
            d.genesis = dag.genesis
        | _ => True)
      ⟨0, dag.entries.size, rfl, Nat.zero_add _, rfl⟩
      (fun x xs st ⟨t, m, hrem, htm, _⟩ => by
        obtain ⟨hmpos, rfl, hxs⟩ := range'_eq_cons_iff hrem
        have hxlt : x < dag.entries.size := by omega
        have hbang : dag.entries[x]! = dag.entries[x]'hxlt := getElem!_pos dag.entries x hxlt
        dsimp only; rw [hbang]
        cases hbeq : BlockRef.beq (dag.entries[x]'hxlt).block.ref ref
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨x + 1, m - 1, hxs, by omega, trivial⟩
        · simp only [↓reduceIte]
          cases hc : (dag.entries[x]'hxlt).committed
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨x, hxlt, (blockRef_beq_iff _ _).mp hbeq, hc, rfl, trivial, trivial⟩
          · simp only [↓reduceIte])
      (fun _ ⟨_, _, _, _, hst⟩ => by rw [hst]; trivial)
    cases hst : (forIn (m := Id) (List.range' 0 dag.entries.size) ((none : Option (DagState × Bool)), ()) _).1 with
    | none => rw [hst] at hres; simp at hres
    | some p =>
      rw [hst] at hres hinv
      have hp : p = (dag', true) := hres
      rw [hp] at hinv
      exact hinv
  obtain ⟨idx, hidx, hrefIdx, hfalseIdx, hentEq, hgcEq, hgenEq⟩ := hfind
  have hszEq : dag'.entries.size = dag.entries.size := by rw [hentEq]; simp [Array.set!]
  have hblkEq : ∀ j (hj : j < dag.entries.size),
      (dag'.entries[j]'(hszEq ▸ hj)).block = (dag.entries[j]'hj).block := by
    intro j hj
    have hbang : dag'.entries[j]'(hszEq ▸ hj) = dag'.entries[j]! := (getElem!_pos dag'.entries j (hszEq ▸ hj)).symm
    rw [hbang, hentEq, getElem!_pos _ j (by simp [Array.set!]; omega)]
    simp only [Array.set!, Array.setIfInBounds, hidx, ↓reduceDIte]
    by_cases hjeq : j = idx
    · subst hjeq; simp
    · rw [Array.getElem_set_ne (by omega) (by omega) (fun h => hjeq h.symm)]
  have huniq' : DagEntriesUnique dag' := by
    intro i j hi hj hEq
    have hi' : i < dag.entries.size := hszEq ▸ hi
    have hj' : j < dag.entries.size := hszEq ▸ hj
    have hb1 := hblkEq i hi'
    have hb2 := hblkEq j hj'
    rw [hb1, hb2] at hEq
    exact huniq i j hi' hj' hEq
  have hdagNotComm : dag.isCommitted ref = false := by
    cases hc : dag.isCommitted ref
    · rfl
    · exfalso
      obtain ⟨j, hj, hjref, hjcomm⟩ := (isCommitted_iff_entry dag ref hgtG hgtGc huniq).mp hc
      have hji : j = idx := huniq j idx hj hidx (hjref.trans hrefIdx.symm)
      subst hji; rw [hfalseIdx] at hjcomm; cases hjcomm
  have hdag'Comm : dag'.isCommitted ref = true := by
    rw [isCommitted_iff_entry dag' ref hgtG (hgcEq ▸ hgtGc) huniq']
    refine ⟨idx, hszEq ▸ hidx, ?_, ?_⟩
    · rw [hblkEq idx hidx]; exact hrefIdx
    · have hbang : dag'.entries[idx]'(hszEq ▸ hidx) = dag'.entries[idx]! :=
        (getElem!_pos dag'.entries idx (hszEq ▸ hidx)).symm
      rw [hbang, hentEq, getElem!_pos _ idx (by simp [Array.set!]; omega)]
      simp [Array.set!]
  have hmono : ∀ r, dag.isCommitted r = true → dag'.isCommitted r = true := by
    intro r hr
    by_cases hrg : r.round = genesisRound
    · unfold DagState.isCommitted; simp [Id.run, pure, hrg]
    · by_cases hrgc : r.round ≤ dag.gcRound
      · unfold DagState.isCommitted
        have hle' : decide (r.round ≤ dag'.gcRound) = true := decide_eq_true (hgcEq ▸ hrgc)
        simp [Id.run, pure, hle']
      · obtain ⟨j, hj, hjref, hjcomm⟩ := (isCommitted_iff_entry dag r hrg hrgc huniq).mp hr
        rw [isCommitted_iff_entry dag' r hrg (hgcEq ▸ hrgc) huniq']
        refine ⟨j, hszEq ▸ hj, by rw [hblkEq j hj]; exact hjref, ?_⟩
        have hbang : dag'.entries[j]'(hszEq ▸ hj) = dag'.entries[j]! :=
          (getElem!_pos dag'.entries j (hszEq ▸ hj)).symm
        rw [hbang, hentEq, getElem!_pos _ j (by simp [Array.set!]; omega)]
        simp only [Array.set!, Array.setIfInBounds, hidx, ↓reduceDIte]
        by_cases hjeq : j = idx
        · subst hjeq; simp
        · rw [Array.getElem_set_ne (by omega) (by omega) (fun h => hjeq h.symm)]; exact hjcomm
  have hgetEq : ∀ r, dag'.getBlock r = dag.getBlock r := by
    intro r
    unfold DagState.getBlock
    by_cases hrg : r.round == genesisRound
    · simp [Id.run, pure, hrg, hgenEq]
    · simp only [Id.run, pure, Bind.bind, hrg, Bool.false_eq_true, ↓reduceIte, array_forIn_eq_toList]
      -- Both lists have identical `e.block` at every position!
      have hmap : dag'.entries.toList.map DagEntry.block = dag.entries.toList.map DagEntry.block := by
        apply List.ext_getElem
        · simp [hszEq]
        · intro j hj1 hj2
          simp only [List.getElem_map]
          exact hblkEq j (by simpa using hj2)
      have hfold : ∀ (l1 l2 : List DagEntry),
          l1.map DagEntry.block = l2.map DagEntry.block →
          forIn (m := Id) l1 ((none : Option (Option VerifiedBlock)), ())
            (fun e _ => if BlockRef.beq e.block.ref r = true then ForInStep.done (some (some e.block), ()) else ForInStep.yield (none, ())) =
          forIn (m := Id) l2 ((none : Option (Option VerifiedBlock)), ())
            (fun e _ => if BlockRef.beq e.block.ref r = true then ForInStep.done (some (some e.block), ()) else ForInStep.yield (none, ())) := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 hm; cases l2 with | nil => rfl | cons _ _ => simp at hm
        | cons a as ih =>
          intro l2 hm
          cases l2 with
          | nil => simp at hm
          | cons b bs =>
            simp only [List.map_cons, List.cons.injEq] at hm
            rw [List.forIn_cons, List.forIn_cons, hm.1]
            cases BlockRef.beq b.block.ref r
            · exact ih bs hm.2
            · rfl
      rw [hfold dag'.entries.toList dag.entries.toList hmap]
  have hdec : uncommittedCount dag'.entries.toList + 1 = uncommittedCount dag.entries.toList := by
    rw [hentEq]
    simp only [Array.set!, Array.setIfInBounds, hidx, ↓reduceDIte, Array.toList_set]
    exact uncommittedCount_set_true dag.entries.toList idx hidx hfalseIdx
  exact ⟨hgcEq, hszEq, huniq', hdagNotComm, hdag'Comm, hmono, hgetEq, hdec⟩

/-- **CROWN JEWEL #5 — Linearizer Duplicate-Freedom & Causal Completeness Theorem**:
For any well-formed `dag0` with unique entry refs (and `getBlock` returning blocks matching their ref):
Let `(dag', blocks) := linearizeSubDag dag0 leader`. Then:
1. **Duplicate-freedom**: `(blocks.toList.map VerifiedBlock.ref).Nodup` — NO block is ever
   included twice in a committed sub-DAG;
2. **All emitted blocks committed**: every `b ∈ blocks.toList` satisfies `dag'.isCommitted b.ref = true`;
3. **Committed-set monotonicity**: every block previously committed in `dag0` stays committed in `dag'`;
4. **Causal Completeness**: for EVERY block `b ∈ blocks.toList` and EVERY ancestor `anc` of `b`
   with `anc.round > dag0.gcRound` present in `dag0`, `dag'.isCommitted anc = true` — meaning every
   causal ancestor of every committed block was committed BEFORE or WITH it! -/
theorem linearizeSubDag_nodup_and_causal_complete (dag0 : DagState) (leader : VerifiedBlock)
    (huniq0 : DagEntriesUnique dag0)
    (hgetRef : ∀ ref b, dag0.getBlock ref = some b → b.ref = ref) :
    let res := linearizeSubDag dag0 leader
    (res.2.toList.map VerifiedBlock.ref).Nodup ∧
    (∀ b ∈ res.2.toList, res.1.isCommitted b.ref = true) ∧
    (∀ r, dag0.isCommitted r = true → res.1.isCommitted r = true) ∧
    (∀ b ∈ res.2.toList, ∀ anc ∈ b.block.ancestors.toList,
      anc.round > dag0.gcRound → dag0.containsBlock anc = true →
      res.1.isCommitted anc = true) := by
  unfold linearizeSubDag
  by_cases hle : leader.block.round ≤ dag0.gcRound
  · simp only [Id.run, pure, hle, ↓reduceIte]
    exact ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => h, fun _ h => by simp at h⟩
  · simp only [Id.run, pure, Bind.bind, hle, ↓reduceIte]
    cases hml : dag0.setCommitted leader.ref with
    | mk dag1 ok1 =>
      cases ok1 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => h, fun _ h => by simp at h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
        have hgtG0 : leader.ref.round ≠ genesisRound := by
          intro hz
          have : leader.block.round = 0 := hz
          have h0le : (0 : Round) ≤ dag0.gcRound := UInt32.le_iff_toNat_le.mpr (Nat.zero_le _)
          exact hle (this ▸ h0le)
        have ⟨hgc1, hsz1, huniq1, _, hcommL1, hmono1, hget1, hdec1⟩ :=
          dagState_setCommitted_true_spec dag0 dag1 leader.ref huniq0 hgtG0 hle hml
        have huncLe0 := uncommittedCount_le_length dag0.entries.toList
        have hpot1 : 1 + uncommittedCount dag1.entries.toList ≤ dag0.entries.size := by
          have : dag0.entries.toList.length = dag0.entries.size := rfl
          omega
        -- Invariant maintained across all `dag0.entries.size + 1` iterations of the DFS worklist:
        -- `work.size + uncommittedCount dag.entries.toList ≤ m` (the remaining loop iterations)!
        -- When `m = 0`, this forces `work.size = 0`, guaranteeing EVERY block in `collected`
        -- was popped and had all its ancestors above `gcRound` committed!
        let Inv : List Nat → (DagState × Array VerifiedBlock × Array VerifiedBlock) → Prop :=
          fun rem st =>
            let d := st.1
            let work := st.2.1
            let coll := st.2.2
            d.gcRound = dag0.gcRound ∧
            DagEntriesUnique d ∧
            (∀ r, dag0.isCommitted r = true → d.isCommitted r = true) ∧
            (∀ r, d.getBlock r = dag0.getBlock r) ∧
            (coll.toList.map VerifiedBlock.ref).Nodup ∧
            (∀ b ∈ coll.toList, d.isCommitted b.ref = true) ∧
            (∀ b ∈ coll.toList, b ∈ work.toList ∨
              ∀ anc ∈ b.block.ancestors.toList, anc.round > dag0.gcRound →
                dag0.containsBlock anc = true → d.isCommitted anc = true) ∧
            work.size + uncommittedCount d.entries.toList < rem.length + 1
        let Post : (DagState × Array VerifiedBlock × Array VerifiedBlock) → Prop :=
          fun st =>
            let d := st.1
            let coll := sortVerifiedBlocks st.2.2
            (coll.toList.map VerifiedBlock.ref).Nodup ∧
            (∀ b ∈ coll.toList, d.isCommitted b.ref = true) ∧
            (∀ r, dag0.isCommitted r = true → d.isCommitted r = true) ∧
            (∀ b ∈ coll.toList, ∀ anc ∈ b.block.ancestors.toList,
              anc.round > dag0.gcRound → dag0.containsBlock anc = true →
              d.isCommitted anc = true)
        have toPost : ∀ (st : DagState × Array VerifiedBlock × Array VerifiedBlock),
            (st.2.2.toList.map VerifiedBlock.ref).Nodup →
            (∀ b ∈ st.2.2.toList, st.1.isCommitted b.ref = true) →
            (∀ r, dag0.isCommitted r = true → st.1.isCommitted r = true) →
            (∀ b ∈ st.2.2.toList, ∀ anc ∈ b.block.ancestors.toList,
              anc.round > dag0.gcRound → dag0.containsBlock anc = true →
              st.1.isCommitted anc = true) →
            Post st := by
          intro st hnd hcomm hmono hcausal
          have hperm := sortVerifiedBlocks_perm st.2.2
          exact ⟨(hperm.map VerifiedBlock.ref).nodup_iff.mpr hnd,
            fun b hb => hcomm b (hperm.mem_iff.mp hb),
            hmono,
            fun b hb => hcausal b (hperm.mem_iff.mp hb)⟩
        apply list_forIn_inv (P := Inv) (Q := Post)
        · refine ⟨hgc1, huniq1, hmono1, hget1, by simp, ?_, ?_, ?_⟩
          · intro b hb; simp at hb; subst hb; exact hcommL1
          · intro b hb; left; exact hb
          · simp only [Array.size_singleton, List.length_range']; omega
        · intro _ xs st ⟨hgc, huniq, hmono, hget, hnd, hcomm, hclosed, hpot⟩
          cases hw0 : (st.2.1.size == 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hwPos : st.2.1.size > 0 := by
              have hne : st.2.1.size ≠ 0 := fun h => by rw [h] at hw0; simp at hw0
              omega
            let cur := st.2.1[st.2.1.size - 1]!
            let workPop := st.2.1.pop
            have hpopSz : workPop.size + 1 = st.2.1.size := by
              simp only [workPop, Array.size_pop]; omega
            have hcurMem : ∀ b ∈ st.2.1.toList, b ∈ workPop.toList ∨ b = cur := by
              intro b hb
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
              by_cases hlast : k = st.2.1.size - 1
              · right
                have : st.2.1[k]! = st.2.1[k]'hk := getElem!_pos st.2.1 k hk
                simp only [cur, ← hlast, this]; rfl
              · left
                have hkSz : k < st.2.1.size := hk
                have hk' : k < workPop.size := by simp only [workPop, Array.size_pop]; omega
                have hgetP : workPop[k]'hk' = st.2.1[k]'hkSz := Array.getElem_pop hk'
                change st.2.1[k]'hkSz ∈ workPop.toList
                rw [← hgetP]; exact Array.getElem_mem_toList hk'
            rw [array_forIn_eq_toList]
            -- Inner loop over `cur.block.ancestors` preserves Inv (with decremented potential!)
            -- and commits every ancestor of `cur` above `dag0.gcRound` present in `dag0`.
            apply list_forIn_mem_inv
              (P := fun pref _ (ist : DagState × Array VerifiedBlock × Array VerifiedBlock) =>
                ist.1.gcRound = dag0.gcRound ∧
                DagEntriesUnique ist.1 ∧
                (∀ r, st.1.isCommitted r = true → ist.1.isCommitted r = true) ∧
                (∀ r, ist.1.getBlock r = dag0.getBlock r) ∧
                (ist.2.2.toList.map VerifiedBlock.ref).Nodup ∧
                (∀ b ∈ ist.2.2.toList, ist.1.isCommitted b.ref = true) ∧
                (∀ b ∈ workPop.toList, b ∈ ist.2.1.toList) ∧
                (∀ b ∈ ist.2.2.toList, b = cur ∨ b ∈ ist.2.1.toList ∨
                  ∀ anc ∈ b.block.ancestors.toList, anc.round > dag0.gcRound →
                    dag0.containsBlock anc = true → ist.1.isCommitted anc = true) ∧
                (∀ anc ∈ pref, anc.round > dag0.gcRound →
                  dag0.containsBlock anc = true → ist.1.isCommitted anc = true) ∧
                ist.2.1.size + uncommittedCount ist.1.entries.toList < xs.length + 1)
              (Q := fun (ist : DagState × Array VerifiedBlock × Array VerifiedBlock) => Inv xs ist)
            · refine ⟨hgc, huniq, fun _ h => h, hget, hnd, hcomm, fun _ h => h, ?_,
                fun _ h => False.elim (List.not_mem_nil h), ?_⟩
              · intro b hb
                rcases hclosed b hb with hbw | hbc
                · rcases hcurMem b hbw with hbp | hbe
                  · exact Or.inr (Or.inl hbp)
                  · exact Or.inl hbe
                · exact Or.inr (Or.inr hbc)
              · dsimp only
                simp only [List.length_cons] at hpot
                simp only [Array.size_pop]
                omega
            · intro pref anc _ ist _ ⟨igc, iuniq, imono, iget, ind, icomm, iwork, iclosed, ipref, ipot⟩
              by_cases hancLe : anc.round ≤ dag0.gcRound
              · simp only [hancLe, ↓reduceIte]
                refine ⟨igc, iuniq, imono, iget, ind, icomm, iwork, iclosed, ?_, ipot⟩
                intro a ha hgt hcont
                rw [List.mem_append, List.mem_singleton] at ha
                rcases ha with hp | rfl
                · exact ipref a hp hgt hcont
                · exfalso
                  have := UInt32.le_iff_toNat_le.mp hancLe
                  have := UInt32.lt_iff_toNat_lt.mp hgt
                  omega
              · simp only [hancLe, ↓reduceIte]
                cases hic : ist.1.isCommitted anc
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hgb : ist.1.getBlock anc with
                  | none =>
                    refine ⟨igc, iuniq, imono, iget, ind, icomm, iwork, iclosed, ?_, ipot⟩
                    intro a ha hgt hcont
                    rw [List.mem_append, List.mem_singleton] at ha
                    rcases ha with hp | rfl
                    · exact ipref a hp hgt hcont
                    · exfalso
                      unfold DagState.containsBlock at hcont
                      rw [← iget a, hgb] at hcont; simp at hcont
                  | some bAnc =>
                    cases hms : ist.1.setCommitted anc with
                    | mk d2 ok2 =>
                      cases ok2 with
                      | false =>
                        -- Impossible: `anc` is above `gcRound` (hence non-genesis), in `ist.1.entries`, and uncommitted!
                        exfalso
                        have hne0 : anc.round ≠ genesisRound := by
                          intro hz
                          have h0le : (0 : Round) ≤ dag0.gcRound := UInt32.le_iff_toNat_le.mpr (Nat.zero_le _)
                          exact hancLe (hz.symm ▸ h0le)
                        have hmemE : ∃ j, ∃ (hj : j < ist.1.entries.size),
                            ist.1.entries[j].block.ref = anc := by
                          have hgb' := hgb
                          unfold DagState.getBlock at hgb'
                          have hrgF : (anc.round == genesisRound) = false := by
                            cases h : (anc.round == genesisRound)
                            · rfl
                            · exact False.elim (hne0 (beq_iff_eq.mp h))
                          simp only [Id.run, pure, Bind.bind, hrgF, Bool.false_eq_true, ↓reduceIte,
                            array_forIn_eq_toList] at hgb'
                          have hf := list_forIn_mem_inv ist.1.entries.toList
                            ((none : Option (Option VerifiedBlock)), ())
                            (fun e _ =>
                              if BlockRef.beq e.block.ref anc = true then ForInStep.done (some (some e.block), ())
                              else ForInStep.yield (none, ()))
                            (fun _ _ s => s.1 = none)
                            (fun s => match s.1 with
                              | some (some _) => ∃ e ∈ ist.1.entries.toList, e.block.ref = anc
                              | _ => True)
                            rfl
                            (fun pref x xs _ hsp _ => by
                              cases hb : BlockRef.beq x.block.ref anc
                              · simp
                              · simp only [↓reduceIte]
                                exact ⟨x, by rw [← hsp]; simp, (blockRef_beq_iff _ _).mp hb⟩)
                            (fun _ h => by rw [h]; trivial)
                          cases hres' : (forIn (m := Id) ist.1.entries.toList ((none : Option (Option VerifiedBlock)), ()) _).1 with
                          | none => rw [hres'] at hgb'; simp at hgb'
                          | some ob =>
                            rw [hres'] at hgb' hf
                            cases ob with
                            | none => simp at hgb'
                            | some _ =>
                              obtain ⟨e, heMem, heRef⟩ := hf
                              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heMem
                              exact ⟨j, hj, heRef⟩
                        obtain ⟨j, hj, hjRef⟩ := hmemE
                        have hjFalse : ist.1.entries[j].committed = false := by
                          cases hc' : ist.1.entries[j].committed
                          · rfl
                          · exfalso
                            have htr := (isCommitted_iff_entry ist.1 anc hne0 (igc.symm ▸ hancLe) iuniq).mpr
                              ⟨j, hj, hjRef, hc'⟩
                            rw [hic] at htr; cases htr
                        unfold DagState.setCommitted at hms
                        simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
                          range_zero_size] at hms
                        have hsc := list_forIn_inv (List.range' 0 ist.1.entries.size)
                          ((none : Option (DagState × Bool)), ())
                          (fun i _ =>
                            let e := ist.1.entries[i]!
                            if BlockRef.beq e.block.ref anc = true then
                              if e.committed = true then ForInStep.done (some (ist.1, false), ())
                              else
                                let entries' := ist.1.entries.set! i ⟨e.block, true⟩
                                let aIdx := anc.author.toNat
                                let lcr' :=
                                  if (decide (aIdx < ist.1.lastCommittedRounds.size) &&
                                      decide (anc.round > ist.1.lastCommittedRounds[aIdx]!)) = true then
                                    ist.1.lastCommittedRounds.set! aIdx anc.round
                                  else ist.1.lastCommittedRounds
                                ForInStep.done (some ({ ist.1 with entries := entries', lastCommittedRounds := lcr' }, true), ())
                            else ForInStep.yield (none, ()))
                          (fun rem s => ∃ t m, rem = List.range' t m ∧ t + m = ist.1.entries.size ∧
                            s.1 = none ∧ t ≤ j)
                          (fun s => ∃ d', s.1 = some (d', true))
                          ⟨0, ist.1.entries.size, rfl, Nat.zero_add _, rfl, Nat.zero_le j⟩
                          (fun x xs s ⟨t, m, hrem, htm, _, htj⟩ => by
                            obtain ⟨hmpos, rfl, hxs⟩ := range'_eq_cons_iff hrem
                            have hxlt : x < ist.1.entries.size := by omega
                            have hbang : ist.1.entries[x]! = ist.1.entries[x]'hxlt := getElem!_pos _ x hxlt
                            dsimp only; rw [hbang]
                            cases hbeq : BlockRef.beq (ist.1.entries[x]'hxlt).block.ref anc
                            · simp only [Bool.false_eq_true, ↓reduceIte]
                              have hne : x ≠ j := fun h => by
                                subst h; rw [(blockRef_beq_iff _ _).mpr hjRef] at hbeq; cases hbeq
                              exact ⟨x + 1, m - 1, hxs, by omega, trivial, by omega⟩
                            · simp only [↓reduceIte]
                              have hxeq : x = j := iuniq x j hxlt hj (((blockRef_beq_iff _ _).mp hbeq).trans hjRef.symm)
                              subst hxeq
                              simp only [hjFalse, Bool.false_eq_true, ↓reduceIte]
                              exact ⟨_, rfl⟩)
                          (fun _ ⟨t, m, hrem, htm, _, htj⟩ => by
                            have hm0 := range'_eq_nil_iff hrem; omega)
                        obtain ⟨d', hd'⟩ := hsc
                        rw [hd'] at hms; simp at hms
                      | true =>
                        simp only [↓reduceIte]
                        have hne0 : anc.round ≠ genesisRound := by
                          intro hz
                          have h0le : (0 : Round) ≤ dag0.gcRound := UInt32.le_iff_toNat_le.mpr (Nat.zero_le _)
                          exact hancLe (hz.symm ▸ h0le)
                        have ⟨hgc2, _, huniq2, hnotC2, hcomm2, hmono2, hget2, hdec2⟩ :=
                          dagState_setCommitted_true_spec ist.1 d2 anc iuniq hne0 (igc.symm ▸ hancLe) hms
                        have hbAncRef : bAnc.ref = anc := hgetRef anc bAnc (iget anc ▸ hgb)
                        have hnotInColl : bAnc.ref ∉ ist.2.2.toList.map VerifiedBlock.ref := by
                          intro hmem
                          rw [List.mem_map] at hmem
                          obtain ⟨x, hxMem, hxRef⟩ := hmem
                          have hxC := icomm x hxMem
                          rw [hxRef, hbAncRef] at hxC
                          rw [hnotC2] at hxC; cases hxC
                        refine ⟨hgc2.trans igc, huniq2, fun r hr => hmono2 r (imono r hr),
                          fun r => (hget2 r).trans (iget r), ?_, ?_, ?_, ?_, ?_, ?_⟩
                        · rw [Array.toList_push, List.map_append, List.map_singleton, List.nodup_append]
                          refine ⟨ind, by simp [List.Nodup], fun a ha b hb => ?_⟩
                          rw [List.mem_singleton] at hb; subst hb
                          intro heq; subst heq; exact hnotInColl ha
                        · intro b hb
                          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
                          rcases hb with hp | rfl
                          · exact hmono2 b.ref (icomm b hp)
                          · rw [hbAncRef]; exact hcomm2
                        · intro b hb
                          rw [Array.toList_push]; exact List.mem_append_left _ (iwork b hb)
                        · intro b hb
                          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
                          rcases hb with hp | rfl
                          · rcases iclosed b hp with rfl | hbw | hbc
                            · exact Or.inl rfl
                            · exact Or.inr (Or.inl (by rw [Array.toList_push]; exact List.mem_append_left _ hbw))
                            · exact Or.inr (Or.inr (fun a ha hgt hcont => hmono2 a (hbc a ha hgt hcont)))
                          · exact Or.inr (Or.inl (by rw [Array.toList_push]; simp))
                        · intro a ha hgt hcont
                          rw [List.mem_append, List.mem_singleton] at ha
                          rcases ha with hp | rfl
                          · exact hmono2 a (ipref a hp hgt hcont)
                          · exact hcomm2
                        · rw [Array.size_push]; omega
                · simp only [↓reduceIte]
                  refine ⟨igc, iuniq, imono, iget, ind, icomm, iwork, iclosed, ?_, ipot⟩
                  intro a ha hgt hcont
                  rw [List.mem_append, List.mem_singleton] at ha
                  rcases ha with hp | rfl
                  · exact ipref a hp hgt hcont
                  · exact hic
            · intro ist ⟨igc, iuniq, imono, iget, ind, icomm, _, iclosed, ipref, ipot⟩
              refine ⟨igc, iuniq, fun r hr => imono r (hmono r hr), iget, ind, icomm, ?_, ipot⟩
              intro b hb
              rcases iclosed b hb with rfl | hbw | hbc
              · exact Or.inr ipref
              · exact Or.inl hbw
              · exact Or.inr hbc
          · simp only [↓reduceIte]
            have hwEmpty : st.2.1.size = 0 := beq_iff_eq.mp hw0
            apply toPost st hnd hcomm hmono
            intro b hb anc hanc hgt hcont
            rcases hclosed b hb with hbw | hbc
            · exfalso
              have : st.2.1.toList.length = 0 := hwEmpty
              have := List.eq_nil_of_length_eq_zero this
              rw [this] at hbw; simp at hbw
            · exact hbc anc hanc hgt hcont
        · intro st ⟨_, _, hmono, _, hnd, hcomm, hclosed, hpot⟩
          have hwEmpty : st.2.1.size = 0 := by
            simp only [List.length_nil, Nat.zero_add] at hpot
            omega
          apply toPost st hnd hcomm hmono
          intro b hb anc hanc hgt hcont
          rcases hclosed b hb with hbw | hbc
          · exfalso
            have : st.2.1.toList.length = 0 := hwEmpty
            have := List.eq_nil_of_length_eq_zero this
            rw [this] at hbw; simp at hbw
          · exact hbc anc hanc hgt hcont

/-- `sortVerifiedBlocks` preserves the exact number of blocks. -/
theorem sortVerifiedBlocks_size (blocks : Array VerifiedBlock) :
    (sortVerifiedBlocks blocks).size = blocks.size := by
  unfold sortVerifiedBlocks
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  apply list_forIn_inv
    (P := fun rem (out : Array VerifiedBlock) =>
      ∃ t m, rem = List.range' t m ∧ t + m = blocks.size ∧ out.size = t)
    (Q := fun (out : Array VerifiedBlock) => out.size = blocks.size)
  · exact ⟨0, blocks.size, rfl, Nat.zero_add _, by simp [Array.emptyWithCapacity]⟩
  · intro x xs out ⟨t, m, hrem, htm, hsz⟩
    obtain ⟨hmpos, rfl, hxs⟩ := range'_eq_cons_iff hrem
    refine ⟨x + 1, m - 1, hxs, by omega, ?_⟩
    apply list_forIn_inv
      (P := fun _ (st : Array VerifiedBlock × Nat) => st.1.size = x + 1)
      (Q := fun (st : Array VerifiedBlock × Nat) => st.1.size = x + 1)
    · simp [Array.size_push, hsz]
    · intro _ _ st hst
      cases h0 : (st.2 == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hlt : BlockRef.lt blocks[x]!.ref st.1[st.2 - 1]!.ref
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hst
        · simp only [↓reduceIte, Array.set!, Array.size_setIfInBounds, hst]
      · simp only [↓reduceIte]; exact hst
    · intro _ h; exact h
  · intro out ⟨t, m, hrem, htm, hsz⟩
    have hm0 := range'_eq_nil_iff hrem; omega

/-- `linearizeSubDag` is purely deterministic. -/
theorem linearizeSubDag_deterministic (dag₁ dag₂ : DagState) (l₁ l₂ : VerifiedBlock)
    (hd : dag₁ = dag₂) (hl : l₁ = l₂) :
    linearizeSubDag dag₁ l₁ = linearizeSubDag dag₂ l₂ := by
  rw [hd, hl]

/-- `linearizeSubDag` never commits blocks at or below `dag.gcRound`. -/
theorem linearizeSubDag_empty_below_gc (dag : DagState) (leader : VerifiedBlock)
    (hle : leader.block.round ≤ dag.gcRound) :
    linearizeSubDag dag leader = (dag, #[]) := by
  unfold linearizeSubDag
  simp [Id.run, pure, hle]

/-- `DagState.setCommitted` is idempotent: once `ref` is committed in `dag`, `setCommitted`
always returns `(dag, false)` — proving no block can ever be linearized twice. -/
theorem dagState_setCommitted_already_committed (dag : DagState) (ref : BlockRef)
    (hcomm : ∀ e ∈ dag.entries.toList, BlockRef.beq e.block.ref ref = true → e.committed = true) :
    dag.setCommitted ref = (dag, false) := by
  unfold DagState.setCommitted
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  have hinv := list_forIn_inv (List.range' 0 dag.entries.size)
    ((none : Option (DagState × Bool)), ())
    (fun i _ =>
      let e := dag.entries[i]!
      if BlockRef.beq e.block.ref ref = true then
        if e.committed = true then
          ForInStep.done (some (dag, false), ())
        else
          let entries' := dag.entries.set! i ⟨e.block, true⟩
          let aIdx := ref.author.toNat
          let lcr' :=
            if (decide (aIdx < dag.lastCommittedRounds.size) &&
                decide (ref.round > dag.lastCommittedRounds[aIdx]!)) = true then
              dag.lastCommittedRounds.set! aIdx ref.round
            else dag.lastCommittedRounds
          ForInStep.done (some ({ dag with entries := entries', lastCommittedRounds := lcr' }, true), ())
      else ForInStep.yield (none, ()))
    (fun rem st => ∃ t m, rem = List.range' t m ∧ t + m = dag.entries.size ∧ st.1 = none)
    (fun st => st.1 = none ∨ st.1 = some (dag, false))
    ⟨0, dag.entries.size, rfl, Nat.zero_add _, rfl⟩
    (fun x xs st ⟨t, m, hrem, htm, hst⟩ => by
      obtain ⟨hmpos, rfl, hxs⟩ := range'_eq_cons_iff hrem
      have hxlt : x < dag.entries.size := by omega
      have hbang : dag.entries[x]! = dag.entries[x]'hxlt := getElem!_pos dag.entries x hxlt
      have hmem : dag.entries[x]'hxlt ∈ dag.entries.toList := Array.getElem_mem_toList hxlt
      dsimp only
      rw [hbang]
      by_cases hbeq : BlockRef.beq (dag.entries[x]'hxlt).block.ref ref = true
      · simp only [hbeq, ↓reduceIte]
        have hc := hcomm (dag.entries[x]'hxlt) hmem hbeq
        simp only [hc, ↓reduceIte]
        exact Or.inr trivial
      · simp only [hbeq]
        exact ⟨x + 1, m - 1, hxs, by omega, rfl⟩)
    (fun st ⟨_, _, _, _, hst⟩ => Or.inl hst)
  rcases hinv with hnone | hsome
  · rw [hnone]
  · rw [hsome]

/-- **Commit Timestamp Monotonicity**: `calculateCommitTimestamp` NEVER decreases below `lastCommitTs`. -/
theorem calculateCommitTimestamp_ge_last (dag : DagState) (leader : VerifiedBlock)
    (lastTs : TimestampMs) :
    calculateCommitTimestamp dag leader lastTs ≥ lastTs := by
  unfold calculateCommitTimestamp
  by_cases hg : leader.block.round == genesisRound
  · simp [Id.run, pure, hg]
  · simp only [Id.run, pure, Bind.bind, hg, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · rename_i hgt; exact UInt64.le_of_lt hgt
      · exact UInt64.le_refl _
    · split
      · rename_i hgt; exact UInt64.le_of_lt hgt
      · exact UInt64.le_refl _

/-- **`linearizeCommit` Chain Invariant**: whenever a non-empty sub-DAG is linearized and
`lastCommitIndex < maxCommitIndex`, the commit index strictly increments, `previousCommitDigest`
links to `dag.lastCommitDigest`, and the new commit digest is 32 bytes. -/
theorem linearizeCommit_chain_spec (dag0 : DagState) (leader : VerifiedBlock)
    (dag2 : DagState) (sd : CommittedSubDag)
    (hres : linearizeCommit dag0 leader = (dag2, some sd))
    (hidx : (linearizeSubDag dag0 leader).1.lastCommitIndex < maxCommitIndex) :
    dag2.lastCommitIndex > (linearizeSubDag dag0 leader).1.lastCommitIndex ∧
    sd.commitRef.index = dag2.lastCommitIndex ∧
    sd.previousCommitDigest = (linearizeSubDag dag0 leader).1.lastCommitDigest ∧
    sd.commitRef.digest.size = 32 := by
  unfold linearizeCommit at hres
  simp only [Id.run, pure, Bind.bind] at hres
  split at hres
  · simp at hres
  · injection hres with hdag hopt
    injection hopt with hsd
    subst hdag; subst hsd
    exact ⟨commitInc_gt_of_lt _ hidx, rfl, rfl, computeCommitDigest_size _ _ _ _ _⟩

-- ============================================================================
-- Section 6: CommitFinalizer Partitioning & Strict Index Monotonicity
-- ============================================================================

/-- **Exact Per-Block Transaction Partition**: for every block `b`, `partitionBlockTxs` cleanly
partitions `[0, b.block.transactions.size)` into disjoint accepted & rejected index arrays whose
sizes sum to `b.block.transactions.size` and whose predicates are strictly complementary. -/
theorem partitionBlockTxs_spec (cf : CommitFinalizer) (b : VerifiedBlock) :
    let p := partitionBlockTxs cf b
    p.blockRef = b.ref ∧
    p.acceptedIndices.size + p.rejectedIndices.size = b.block.transactions.size ∧
    (∀ idx ∈ p.acceptedIndices.toList, cf.isTxRejected b.ref idx = false) ∧
    (∀ idx ∈ p.rejectedIndices.toList, cf.isTxRejected b.ref idx = true) ∧
    (∀ i < b.block.transactions.size,
      i.toUInt16 ∈ p.acceptedIndices.toList ∨ i.toUInt16 ∈ p.rejectedIndices.toList) := by
  unfold partitionBlockTxs
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  let n := b.block.transactions.size
  have hinv := list_forIn_inv (List.range' 0 n)
    ((#[] : Array TransactionIndex), (#[] : Array TransactionIndex))
    (fun i st =>
      let idx := i.toUInt16
      if cf.isTxRejected b.ref idx = true then
        ForInStep.yield (st.1, st.2.push idx)
      else
        ForInStep.yield (st.1.push idx, st.2))
    (fun rem st =>
      ∃ t m, rem = List.range' t m ∧ t + m = n ∧
        st.1.size + st.2.size = t ∧
        (∀ idx ∈ st.1.toList, cf.isTxRejected b.ref idx = false) ∧
        (∀ idx ∈ st.2.toList, cf.isTxRejected b.ref idx = true) ∧
        (∀ i < t, i.toUInt16 ∈ st.1.toList ∨ i.toUInt16 ∈ st.2.toList))
    (fun st =>
      st.1.size + st.2.size = n ∧
      (∀ idx ∈ st.1.toList, cf.isTxRejected b.ref idx = false) ∧
      (∀ idx ∈ st.2.toList, cf.isTxRejected b.ref idx = true) ∧
      (∀ i < n, i.toUInt16 ∈ st.1.toList ∨ i.toUInt16 ∈ st.2.toList))
    ⟨0, n, rfl, Nat.zero_add n, rfl,
      fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    (fun x xs st ⟨t, m, hrem, htm, hsz, hacc, hrej, hcov⟩ => by
      obtain ⟨hmpos, rfl, hxs⟩ := range'_eq_cons_iff hrem
      dsimp only
      cases hr : cf.isTxRejected b.ref x.toUInt16
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨x + 1, m - 1, hxs, by omega, by rw [Array.size_push]; omega, ?_, hrej, ?_⟩
        · intro idx hidx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hidx
          rcases hidx with hidx | rfl
          · exact hacc idx hidx
          · exact hr
        · intro i hi
          by_cases hieq : i = x
          · subst hieq; left; rw [Array.toList_push]; simp
          · rcases hcov i (by omega) with ha | hr'
            · left; rw [Array.toList_push]; exact List.mem_append_left _ ha
            · right; exact hr'
      · simp only [↓reduceIte]
        refine ⟨x + 1, m - 1, hxs, by omega, by rw [Array.size_push]; omega, hacc, ?_, ?_⟩
        · intro idx hidx
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hidx
          rcases hidx with hidx | rfl
          · exact hrej idx hidx
          · exact hr
        · intro i hi
          by_cases hieq : i = x
          · subst hieq; right; rw [Array.toList_push]; simp
          · rcases hcov i (by omega) with ha | hr'
            · left; exact ha
            · right; rw [Array.toList_push]; exact List.mem_append_left _ hr')
    (fun st ⟨t, m, hrem, htm, hsz, hacc, hrej, hcov⟩ => by
      have hm0 := range'_eq_nil_iff hrem
      have ht : t = n := by omega
      subst ht; exact ⟨hsz, hacc, hrej, hcov⟩)
  exact ⟨trivial, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩

/-- Accepted and rejected transaction sets in `partitionBlockTxs` are strictly disjoint. -/
theorem partitionBlockTxs_disjoint (cf : CommitFinalizer) (b : VerifiedBlock) :
    let p := partitionBlockTxs cf b
    ∀ x ∈ p.acceptedIndices.toList, ∀ y ∈ p.rejectedIndices.toList, x ≠ y := by
  dsimp only
  have ⟨_, _, hacc, hrej, _⟩ := partitionBlockTxs_spec cf b
  intro x hx y hy hxy
  subst hxy
  have h1 := hacc x hx
  have h2 := hrej x hy
  rw [h1] at h2; simp at h2

/-- **`CommitFinalizer.finalizeCommit` Strict Monotonicity & Transaction Conservation**:
1. `finalizedCount` strictly increments by 1 unconditionally;
2. `lastFinalizedIndex` strictly increases (whenever `< maxCommitIndex`);
3. `acceptedTxCount + rejectedTxCount` equals the exact total transaction count across `sd.blocks`. -/
theorem finalizeCommit_monotone_and_conserves_txs (cf0 : CommitFinalizer) (sd : CommittedSubDag) :
    let res := cf0.finalizeCommit sd
    res.1.finalizedCount = cf0.finalizedCount + 1 ∧
    (cf0.lastFinalizedIndex < maxCommitIndex → res.1.lastFinalizedIndex > cf0.lastFinalizedIndex) ∧
    res.2.subDag.commitRef.index = res.1.lastFinalizedIndex ∧
    res.2.subDag.acceptedTxCount + res.2.subDag.rejectedTxCount = countBlockTxs sd.blocks := by
  have hrec : ∀ (cf : CommitFinalizer) (v : AuthorityIndex) (r : BlockRef) (t : TransactionIndex),
      (cf.recordRejectVote v r t).lastFinalizedIndex = cf.lastFinalizedIndex ∧
      (cf.recordRejectVote v r t).finalizedCount = cf.finalizedCount := by
    intro cf v r t
    unfold CommitFinalizer.recordRejectVote
    simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
    have hinv := list_forIn_inv (List.range' 0 cf.rejectionTallies.size)
      ((none : Option CommitFinalizer), ())
      (fun i _ =>
        let entry := cf.rejectionTallies[i]!
        if (BlockRef.beq entry.blockRef r && entry.txIndex == t) = true then
          let tr' := StakeTracker.add entry.tracker cf.committee v
          ForInStep.done (some { cf with rejectionTallies := cf.rejectionTallies.set! i ⟨entry.blockRef, entry.txIndex, tr'⟩ }, ())
        else ForInStep.yield (none, ()))
      (fun _ st => st.1 = none)
      (fun st => match st.1 with
        | some cf' => cf'.lastFinalizedIndex = cf.lastFinalizedIndex ∧ cf'.finalizedCount = cf.finalizedCount
        | none => True)
      rfl
      (fun i _ _ _ => by
        cases hm : (BlockRef.beq cf.rejectionTallies[i]!.blockRef r && cf.rejectionTallies[i]!.txIndex == t)
        · simp [hm]
        · simp [hm])
      (fun _ h => by rw [h]; trivial)
    cases hst : (forIn (m := Id) (List.range' 0 cf.rejectionTallies.size) ((none : Option CommitFinalizer), ()) _).1 with
    | none => exact ⟨rfl, rfl⟩
    | some cf' => rw [hst] at hinv; exact hinv
  have habs : ∀ (cf : CommitFinalizer) (b : VerifiedBlock),
      (cf.absorbBlockVotes b).lastFinalizedIndex = cf.lastFinalizedIndex ∧
      (cf.absorbBlockVotes b).finalizedCount = cf.finalizedCount := by
    intro cf b
    unfold CommitFinalizer.absorbBlockVotes
    simp only [Id.run, pure, Bind.bind, array_forIn_eq_toList]
    exact list_forIn_inv b.block.txVotes.toList cf _
      (fun _ s => s.lastFinalizedIndex = cf.lastFinalizedIndex ∧ s.finalizedCount = cf.finalizedCount)
      (fun s => s.lastFinalizedIndex = cf.lastFinalizedIndex ∧ s.finalizedCount = cf.finalizedCount)
      ⟨rfl, rfl⟩
      (fun tv _ s ⟨hli, hfc⟩ => by
        dsimp only
        exact list_forIn_inv tv.rejects.toList s _
          (fun _ s' => s'.lastFinalizedIndex = cf.lastFinalizedIndex ∧ s'.finalizedCount = cf.finalizedCount)
          (fun s' => s'.lastFinalizedIndex = cf.lastFinalizedIndex ∧ s'.finalizedCount = cf.finalizedCount)
          ⟨hli, hfc⟩
          (fun idx _ s' ⟨hli', hfc'⟩ => by
            have ⟨h1, h2⟩ := hrec s' b.block.author tv.blockRef idx
            exact ⟨h1.trans hli', h2.trans hfc'⟩)
          (fun _ h => h))
      (fun _ h => h)
  have hfoldAbs :
      let cf1 := forIn (m := Id) sd.blocks.toList cf0 (fun b cf => ForInStep.yield (cf.absorbBlockVotes b))
      cf1.lastFinalizedIndex = cf0.lastFinalizedIndex ∧ cf1.finalizedCount = cf0.finalizedCount := by
    exact list_forIn_inv sd.blocks.toList cf0 _
      (fun _ s => s.lastFinalizedIndex = cf0.lastFinalizedIndex ∧ s.finalizedCount = cf0.finalizedCount)
      (fun s => s.lastFinalizedIndex = cf0.lastFinalizedIndex ∧ s.finalizedCount = cf0.finalizedCount)
      ⟨rfl, rfl⟩
      (fun b _ s ⟨hli, hfc⟩ => by
        have ⟨h1, h2⟩ := habs s b
        exact ⟨h1.trans hli, h2.trans hfc⟩)
      (fun _ h => h)
  have hsumEq : ∀ (cf1 : CommitFinalizer) (blks : List VerifiedBlock) (p0 : Array FinalizedTxPartition)
      (r0 : Array RejectedInBlock) (a0 j0 t0 : Nat),
      a0 + j0 = t0 →
      (let res := forIn (m := Id) blks (p0, r0, a0, j0) (fun b __s =>
        if (partitionBlockTxs cf1 b).rejectedIndices.size > 0 then
          ForInStep.yield (__s.1.push (partitionBlockTxs cf1 b),
            __s.2.1.push ⟨b.ref, (partitionBlockTxs cf1 b).rejectedIndices⟩,
            __s.2.2.1 + (partitionBlockTxs cf1 b).acceptedIndices.size,
            __s.2.2.2 + (partitionBlockTxs cf1 b).rejectedIndices.size)
        else
          ForInStep.yield (__s.1.push (partitionBlockTxs cf1 b),
            __s.2.1,
            __s.2.2.1 + (partitionBlockTxs cf1 b).acceptedIndices.size,
            __s.2.2.2 + (partitionBlockTxs cf1 b).rejectedIndices.size))
       res.2.2.1 + res.2.2.2) =
      forIn (m := Id) blks t0 (fun b tot => ForInStep.yield (tot + b.block.transactions.size)) := by
    intro cf1 blks
    induction blks with
    | nil => intro _ _ a0 j0 t0 h; exact h
    | cons b bs ih =>
      intro p0 r0 a0 j0 t0 h
      rw [List.forIn_cons, List.forIn_cons]
      have hpart := (partitionBlockTxs_spec cf1 b).2.1
      by_cases hgt : (partitionBlockTxs cf1 b).rejectedIndices.size > 0
      · simp only [hgt, ↓reduceIte]
        exact ih _ _ (a0 + (partitionBlockTxs cf1 b).acceptedIndices.size)
          (j0 + (partitionBlockTxs cf1 b).rejectedIndices.size)
          (t0 + b.block.transactions.size) (by omega)
      · simp only [hgt, ↓reduceIte]
        exact ih _ _ (a0 + (partitionBlockTxs cf1 b).acceptedIndices.size)
          (j0 + (partitionBlockTxs cf1 b).rejectedIndices.size)
          (t0 + b.block.transactions.size) (by omega)
  unfold CommitFinalizer.finalizeCommit countBlockTxs
  simp only [Id.run, pure, Bind.bind, array_forIn_eq_toList]
  refine ⟨?_, ?_, trivial, ?_⟩
  · exact congrArg (· + 1) hfoldAbs.2
  · intro hlt
    rw [hfoldAbs.1]
    split
    · rename_i hgt; exact hgt
    · exact commitInc_gt_of_lt cf0.lastFinalizedIndex hlt
  · exact hsumEq _ sd.blocks.toList _ #[] 0 0 0 rfl

-- ============================================================================
-- Section 7: ConsensusCore Block Validation Soundness & Watermark Equivocation Safety
-- ============================================================================

/-- `validateBlock` immediately rejects blocks from the wrong epoch. -/
theorem validateBlock_wrongEpoch (c : ConsensusCommittee) (dag : DagState) (b : Block)
    (cs re : Bool) (h : b.epoch ≠ c.epoch) :
    validateBlock c dag b cs re = .wrongEpoch := by
  unfold validateBlock
  have hne : (b.epoch != c.epoch) = true := bne_iff_ne.mpr h
  simp [Id.run, pure, hne]

/-- `validateBlock` immediately rejects round-0 genesis blocks. -/
theorem validateBlock_genesisBlock (c : ConsensusCommittee) (dag : DagState) (b : Block)
    (cs re : Bool) (he : b.epoch = c.epoch) (hr : b.round = genesisRound) :
    validateBlock c dag b cs re = .genesisBlock := by
  unfold validateBlock
  simp [Id.run, pure, he, hr]

/-- `validateBlock` immediately rejects blocks from out-of-bounds authors. -/
theorem validateBlock_invalidAuthor (c : ConsensusCommittee) (dag : DagState) (b : Block)
    (cs re : Bool) (he : b.epoch = c.epoch) (hr : b.round ≠ genesisRound)
    (ha : c.isValidIndex b.author = false) :
    validateBlock c dag b cs re = .invalidAuthor := by
  unfold validateBlock
  have hrF : (b.round == genesisRound) = false := by
    cases h : (b.round == genesisRound)
    · rfl
    · exact False.elim (hr (beq_iff_eq.mp h))
  simp [Id.run, pure, he, hrF, ha]

/-- `validateBlock` immediately rejects blocks with invalid Ed25519 signatures when `checkSig = true`. -/
theorem validateBlock_invalidSignature (c : ConsensusCommittee) (dag : DagState) (b : Block)
    (re : Bool) (he : b.epoch = c.epoch) (hr : b.round ≠ genesisRound)
    (ha : c.isValidIndex b.author = true) (hsig : verifyBlockSig c b = false) :
    validateBlock c dag b true re = .invalidSignature := by
  unfold validateBlock
  have hrF : (b.round == genesisRound) = false := by
    cases h : (b.round == genesisRound)
    · rfl
    · exact False.elim (hr (beq_iff_eq.mp h))
  simp [Id.run, pure, he, hrF, ha, hsig]

/-- `validateBlock` rejects blocks with empty ancestors. -/
theorem validateBlock_emptyAncestors (c : ConsensusCommittee) (dag : DagState) (b : Block)
    (re : Bool) (he : b.epoch = c.epoch) (hr : b.round ≠ genesisRound)
    (ha : c.isValidIndex b.author = true) (hanc : b.ancestors.size = 0) :
    validateBlock c dag b false re = .emptyAncestors := by
  unfold validateBlock
  have hrF : (b.round == genesisRound) = false := by
    cases h : (b.round == genesisRound)
    · rfl
    · exact False.elim (hr (beq_iff_eq.mp h))
  simp [Id.run, pure, he, hrF, ha, hanc]

/-- `validateBlock` rejects blocks with more ancestors than committee members. -/
theorem validateBlock_tooManyAncestors (c : ConsensusCommittee) (dag : DagState) (b : Block)
    (re : Bool) (he : b.epoch = c.epoch) (hr : b.round ≠ genesisRound)
    (ha : c.isValidIndex b.author = true) (hpos : b.ancestors.size > 0)
    (htoo : b.ancestors.size > c.size) :
    validateBlock c dag b false re = .tooManyAncestors := by
  unfold validateBlock
  have hrF : (b.round == genesisRound) = false := by
    cases h : (b.round == genesisRound)
    · rfl
    · exact False.elim (hr (beq_iff_eq.mp h))
  have hne0 : (b.ancestors.size == 0) = false := by
    cases h : (b.ancestors.size == 0)
    · rfl
    · have := beq_iff_eq.mp h; omega
  simp [Id.run, pure, he, hrF, ha, hne0, htoo]

/-- **Full Block Validation Soundness**: any block accepted by `validateBlock` strictly satisfies
epoch equality, non-genesis round, valid author, valid Ed25519 signature (when checked), and
bounded non-empty ancestors (`1 ≤ ancestors.size ≤ committee.size`). -/
theorem validateBlock_ok_sound (c : ConsensusCommittee) (dag : DagState) (b : Block)
    (checkSig rejectEquiv : Bool)
    (hok : validateBlock c dag b checkSig rejectEquiv = .ok) :
    b.epoch = c.epoch ∧
    b.round ≠ genesisRound ∧
    c.isValidIndex b.author = true ∧
    (checkSig = true → verifyBlockSig c b = true) ∧
    b.ancestors.size > 0 ∧
    b.ancestors.size ≤ c.size := by
  have he : b.epoch = c.epoch := by
    by_cases h : b.epoch = c.epoch
    · exact h
    · rw [validateBlock_wrongEpoch c dag b checkSig rejectEquiv h] at hok
      cases hok
  have hr : b.round ≠ genesisRound := by
    intro h
    rw [validateBlock_genesisBlock c dag b checkSig rejectEquiv he h] at hok
    cases hok
  have ha : c.isValidIndex b.author = true := by
    cases h : c.isValidIndex b.author
    · rw [validateBlock_invalidAuthor c dag b checkSig rejectEquiv he hr h] at hok
      cases hok
    · rfl
  have hsig : checkSig = true → verifyBlockSig c b = true := by
    intro hcs
    subst hcs
    cases h : verifyBlockSig c b
    · rw [validateBlock_invalidSignature c dag b rejectEquiv he hr ha h] at hok
      cases hok
    · rfl
  have hrF : (b.round == genesisRound) = false := by
    cases h : (b.round == genesisRound)
    · rfl
    · exact False.elim (hr (beq_iff_eq.mp h))
  have hpos : b.ancestors.size > 0 := by
    by_cases h0 : b.ancestors.size = 0
    · unfold validateBlock at hok
      cases checkSig with
      | false =>
        simp [Id.run, pure, he, hrF, ha, h0] at hok
      | true =>
        have hs := hsig rfl
        simp [Id.run, pure, he, hrF, ha, hs, h0] at hok
    · omega
  have hle : b.ancestors.size ≤ c.size := by
    by_cases hgt : b.ancestors.size > c.size
    · have hne0 : (b.ancestors.size == 0) = false := by
        cases h' : (b.ancestors.size == 0)
        · rfl
        · have := beq_iff_eq.mp h'; omega
      unfold validateBlock at hok
      cases checkSig with
      | false =>
        simp [Id.run, pure, he, hrF, ha, hne0, hgt] at hok
      | true =>
        have hs := hsig rfl
        simp [Id.run, pure, he, hrF, ha, hs, hne0, hgt] at hok
    · omega
  exact ⟨he, hr, ha, hsig, hpos, hle⟩

private theorem validateBlock_checkSig_false_of_ok (c : ConsensusCommittee) (dag : DagState) (b : Block)
    (checkSig rejectEquiv : Bool)
    (hok : validateBlock c dag b checkSig rejectEquiv = .ok) :
    validateBlock c dag b false rejectEquiv = .ok := by
  cases checkSig with
  | false => exact hok
  | true =>
    have ⟨he, hr, ha, hsig, _, _⟩ := validateBlock_ok_sound c dag b true rejectEquiv hok
    have hrF : (b.round == genesisRound) = false := by
      cases h : (b.round == genesisRound)
      · rfl
      · exact False.elim (hr (beq_iff_eq.mp h))
    have hs := hsig rfl
    unfold validateBlock at hok ⊢
    simpa [Id.run, pure, Bind.bind, he, hrF, ha, hs] using hok

private theorem validateBlock_postLoop_ok
    {ps : Stake} {mts : TimestampMs} {rest : BlockVerdict}
    {c : ConsensusCommittee} {b : Block}
    (h : (if (!c.reachedQuorum ps) = true then BlockVerdict.insufficientParentStake
          else if b.timestampMs < mts then BlockVerdict.nonMonotonicTimestamp
          else rest) = BlockVerdict.ok) :
    c.reachedQuorum ps = true ∧ mts ≤ b.timestampMs := by
  by_cases h1 : (!c.reachedQuorum ps) = true
  · simp [h1] at h
  · simp only [h1] at h
    have hq : c.reachedQuorum ps = true := by
      cases hc : c.reachedQuorum ps
      · exfalso; apply h1; simp [hc]
      · rfl
    by_cases h2 : b.timestampMs < mts
    · simp [h2] at h
    · exact ⟨hq, UInt64.le_iff_toNat_le.mpr (by
        have : ¬(b.timestampMs.toNat < mts.toNat) := fun hl => h2 (UInt64.lt_iff_toNat_lt.mpr hl)
        omega)⟩

/-- **Full Ancestor, Distinctness, Parent-Quorum, and Timestamp Validation Soundness**:
any block accepted by `validateBlock` strictly satisfies every per-ancestor check (valid author,
own ancestor at index 0 only, strictly smaller round, valid genesis ref, timestamp monotonicity
against every known ancestor), pairwise distinct ancestor authors, and round-`(r - 1)` parent
stake quorum. -/
theorem validateBlock_ok_ancestors_and_quorum (c : ConsensusCommittee) (dag : DagState) (b : Block)
    (checkSig rejectEquiv : Bool)
    (hok : validateBlock c dag b checkSig rejectEquiv = .ok) :
    (∀ i (hi : i < b.ancestors.size),
      c.isValidIndex b.ancestors[i].author = true ∧
      (i = 0 → b.ancestors[i].author = b.author) ∧
      (i > 0 → b.ancestors[i].author ≠ b.author) ∧
      b.ancestors[i].round < b.round ∧
      (b.ancestors[i].round = genesisRound → dag.containsBlock b.ancestors[i] = true) ∧
      (∀ pb, dag.getBlock b.ancestors[i] = some pb → pb.block.timestampMs ≤ b.timestampMs)) ∧
    (∀ i j (_hi : i < b.ancestors.size) (_hj : j < b.ancestors.size),
      i ≠ j → b.ancestors[i].author ≠ b.ancestors[j].author) ∧
    c.reachedQuorum ((List.range' 0 b.ancestors.size).foldl
      (fun acc i =>
        if b.ancestors[i]!.round == b.round - 1 then acc + c.stakeOf b.ancestors[i]!.author
        else acc) 0) = true := by
  have ⟨he, hr, ha, _, hpos, hle⟩ := validateBlock_ok_sound c dag b checkSig rejectEquiv hok
  have hokF := validateBlock_checkSig_false_of_ok c dag b checkSig rejectEquiv hok
  have hrF : (b.round == genesisRound) = false := by
    cases h : (b.round == genesisRound)
    · rfl
    · exact False.elim (hr (beq_iff_eq.mp h))
  have hne0 : (b.ancestors.size == 0) = false := by
    cases h : (b.ancestors.size == 0)
    · rfl
    · have := beq_iff_eq.mp h; omega
  have hnotGt : ¬(b.ancestors.size > c.size) := by omega
  unfold validateBlock at hokF
  simp only [Id.run, pure, Bind.bind, he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hrF, ha, Bool.not_true, hne0, hnotGt,
    Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at hokF
  -- Split on the outcome of the ancestor validation `forIn` loop.
  split at hokF
  · -- Early return `some v`: impossible because every early return in the loop is a fault ≠ `.ok`.
    rename_i v hEq
    subst hokF
    exfalso
    revert hEq
    apply list_forIn_inv
      (P := fun _ (st : Option BlockVerdict × Array Bool × Stake × TimestampMs) => st.1 = none)
      (Q := fun (st : Option BlockVerdict × Array Bool × Stake × TimestampMs) => st.1 = some .ok → False)
    · rfl
    · intro i xs st hst
      by_cases h1 : (!c.isValidIndex b.ancestors[i]!.author) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : ((i == 0 && b.ancestors[i]!.author != b.author) ||
            (decide (i > 0) && b.ancestors[i]!.author == b.author)) = true
        · simp [h2]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : b.ancestors[i]!.round ≥ b.round
          · simp [h3]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : (b.ancestors[i]!.round == genesisRound) = true
            · simp only [h4, ↓reduceIte]
              by_cases h4b : (!dag.containsBlock b.ancestors[i]!) = true
              · simp [h4b]
              · simp only [h4b, Bool.false_eq_true, ↓reduceIte]
                by_cases h5 : st.2.1[b.ancestors[i]!.author.toNat]! = true
                · simp [h5]
                · simp only [h5, Bool.false_eq_true, ↓reduceIte]
                  by_cases hpr : (b.ancestors[i]!.round == b.round - 1) = true <;>
                    cases dag.getBlock b.ancestors[i]! with
                    | none => simp [hpr]
                    | some pb =>
                      by_cases hts : pb.block.timestampMs > st.2.2.2 <;> simp [hpr, hts]
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              by_cases h5 : st.2.1[b.ancestors[i]!.author.toNat]! = true
              · simp [h5]
              · simp only [h5, Bool.false_eq_true, ↓reduceIte]
                by_cases hpr : (b.ancestors[i]!.round == b.round - 1) = true <;>
                  cases dag.getBlock b.ancestors[i]! with
                  | none => simp [hpr]
                  | some pb =>
                    by_cases hts : pb.block.timestampMs > st.2.2.2 <;> simp [hpr, hts]
    · intro st hst hcontra
      rw [hst] at hcontra
      cases hcontra
  · -- Loop completed with `st.1 = none`: extract post-loop quorum & timestamp guards too.
    rename_i hNone
    have ⟨hqTrue, hmtsLeB⟩ := validateBlock_postLoop_ok hokF
    revert hNone hqTrue hmtsLeB
    apply list_forIn_mem_inv
      (P := fun pref _ (st : Option BlockVerdict × Array Bool × Stake × TimestampMs) =>
        st.1 = none ∧
        st.2.1.size = c.size ∧
        (∀ k, k < c.size → (st.2.1[k]! = true ↔ ∃ j ∈ pref, b.ancestors[j]!.author.toNat = k)) ∧
        st.2.2.1 = pref.foldl
          (fun acc i =>
            if b.ancestors[i]!.round == b.round - 1 then acc + c.stakeOf b.ancestors[i]!.author
            else acc) 0 ∧
        (∀ j ∈ pref,
          c.isValidIndex b.ancestors[j]!.author = true ∧
          (j = 0 → b.ancestors[j]!.author = b.author) ∧
          (j > 0 → b.ancestors[j]!.author ≠ b.author) ∧
          b.ancestors[j]!.round < b.round ∧
          (b.ancestors[j]!.round = genesisRound → dag.containsBlock b.ancestors[j]! = true) ∧
          (∀ pb, dag.getBlock b.ancestors[j]! = some pb → pb.block.timestampMs ≤ st.2.2.2)) ∧
        (∀ j₁ ∈ pref, ∀ j₂ ∈ pref, j₁ ≠ j₂ → b.ancestors[j₁]!.author ≠ b.ancestors[j₂]!.author))
      (Q := fun (st : Option BlockVerdict × Array Bool × Stake × TimestampMs) =>
        st.1 = none →
        c.reachedQuorum st.2.2.1 = true →
        st.2.2.2 ≤ b.timestampMs →
        (∀ i (hi : i < b.ancestors.size),
          c.isValidIndex b.ancestors[i].author = true ∧
          (i = 0 → b.ancestors[i].author = b.author) ∧
          (i > 0 → b.ancestors[i].author ≠ b.author) ∧
          b.ancestors[i].round < b.round ∧
          (b.ancestors[i].round = genesisRound → dag.containsBlock b.ancestors[i] = true) ∧
          (∀ pb, dag.getBlock b.ancestors[i] = some pb → pb.block.timestampMs ≤ b.timestampMs)) ∧
        (∀ i j (_hi : i < b.ancestors.size) (_hj : j < b.ancestors.size),
          i ≠ j → b.ancestors[i].author ≠ b.ancestors[j].author) ∧
        c.reachedQuorum ((List.range' 0 b.ancestors.size).foldl
          (fun acc i =>
            if b.ancestors[i]!.round == b.round - 1 then acc + c.stakeOf b.ancestors[i]!.author
            else acc) 0) = true)
    · refine ⟨rfl, by simp, ?_, rfl, ?_, ?_⟩
      · intro k hk
        rw [getElem!_pos _ k (by simp [hk]), Array.getElem_replicate]
        simp
      · intro j hj; cases hj
      · intro j₁ hj₁; cases hj₁
    · intro pref i xs st _ ⟨hst1, hsz, hseen, hps, hanc, hdist⟩
      by_cases h1 : (!c.isValidIndex b.ancestors[i]!.author) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hvalidI : c.isValidIndex b.ancestors[i]!.author = true := by
          cases hv : c.isValidIndex b.ancestors[i]!.author
          · exfalso; apply h1; simp [hv]
          · rfl
        have hltC : b.ancestors[i]!.author.toNat < c.size := by
          unfold ConsensusCommittee.isValidIndex at hvalidI
          exact of_decide_eq_true hvalidI
        by_cases h2 : ((i == 0 && b.ancestors[i]!.author != b.author) ||
            (decide (i > 0) && b.ancestors[i]!.author == b.author)) = true
        · simp [h2]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          have hpos0 : i = 0 → b.ancestors[i]!.author = b.author := by
            intro hi0
            by_cases hne : b.ancestors[i]!.author = b.author
            · exact hne
            · exfalso; apply h2
              subst hi0
              simp [bne, hne]
          have hposGt : i > 0 → b.ancestors[i]!.author ≠ b.author := by
            intro higt heqA
            apply h2
            simp [higt, heqA]
          by_cases h3 : b.ancestors[i]!.round ≥ b.round
          · simp [h3]
          · simp only [h3, ↓reduceIte]
            have hltR : b.ancestors[i]!.round < b.round := by
              exact UInt32.lt_iff_toNat_lt.mpr (by
                have : ¬(b.round.toNat ≤ b.ancestors[i]!.round.toNat) :=
                  fun h => h3 (UInt32.le_iff_toNat_le.mpr h)
                omega)
            have hstepYield :
                (b.ancestors[i]!.round = genesisRound → dag.containsBlock b.ancestors[i]! = true) →
                st.2.1[b.ancestors[i]!.author.toNat]! = false →
                let seen' := st.2.1.set! b.ancestors[i]!.author.toNat true
                let ps' := if (b.ancestors[i]!.round == b.round - 1) = true then
                  st.2.2.1 + c.stakeOf b.ancestors[i]!.author else st.2.2.1
                let mts' := match dag.getBlock b.ancestors[i]! with
                  | some pb => if pb.block.timestampMs > st.2.2.2 then pb.block.timestampMs else st.2.2.2
                  | none => st.2.2.2
                (none : Option BlockVerdict) = none ∧
                seen'.size = c.size ∧
                (∀ k, k < c.size → (seen'[k]! = true ↔ ∃ j ∈ pref ++ [i], b.ancestors[j]!.author.toNat = k)) ∧
                ps' = (pref ++ [i]).foldl
                  (fun acc idx =>
                    if b.ancestors[idx]!.round == b.round - 1 then acc + c.stakeOf b.ancestors[idx]!.author
                    else acc) 0 ∧
                (∀ j ∈ pref ++ [i],
                  c.isValidIndex b.ancestors[j]!.author = true ∧
                  (j = 0 → b.ancestors[j]!.author = b.author) ∧
                  (j > 0 → b.ancestors[j]!.author ≠ b.author) ∧
                  b.ancestors[j]!.round < b.round ∧
                  (b.ancestors[j]!.round = genesisRound → dag.containsBlock b.ancestors[j]! = true) ∧
                  (∀ pb, dag.getBlock b.ancestors[j]! = some pb → pb.block.timestampMs ≤ mts')) ∧
                (∀ j₁ ∈ pref ++ [i], ∀ j₂ ∈ pref ++ [i], j₁ ≠ j₂ →
                  b.ancestors[j₁]!.author ≠ b.ancestors[j₂]!.author) := by
              intro hgenI hnotSeen
              dsimp only
              have hmtsGe : st.2.2.2 ≤ match dag.getBlock b.ancestors[i]! with
                  | some pb => if pb.block.timestampMs > st.2.2.2 then pb.block.timestampMs else st.2.2.2
                  | none => st.2.2.2 := by
                cases dag.getBlock b.ancestors[i]! with
                | none => exact UInt64.le_refl _
                | some pb =>
                  by_cases hgt : pb.block.timestampMs > st.2.2.2
                  · simp only [hgt, ↓reduceIte]
                    exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hgt))
                  · simp only [hgt, ↓reduceIte]; exact UInt64.le_refl _
              have hmtsI : ∀ pb, dag.getBlock b.ancestors[i]! = some pb →
                  pb.block.timestampMs ≤ match dag.getBlock b.ancestors[i]! with
                    | some pb => if pb.block.timestampMs > st.2.2.2 then pb.block.timestampMs else st.2.2.2
                    | none => st.2.2.2 := by
                intro pb hget
                rw [hget]
                by_cases hgt : pb.block.timestampMs > st.2.2.2
                · simp only [hgt, ↓reduceIte]; exact UInt64.le_refl _
                · simp only [hgt, ↓reduceIte]
                  exact UInt64.le_iff_toNat_le.mpr (by
                    have : ¬(st.2.2.2.toNat < pb.block.timestampMs.toNat) :=
                      fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
                    omega)
              have hnoPrevSame : ∀ j ∈ pref, b.ancestors[j]!.author ≠ b.ancestors[i]!.author := by
                intro j hj heqA
                have htrue : st.2.1[b.ancestors[i]!.author.toNat]! = true :=
                  (hseen _ hltC).mpr ⟨j, hj, congrArg UInt32.toNat heqA⟩
                rw [hnotSeen] at htrue
                cases htrue
              refine ⟨rfl, by simp [hsz], ?_, ?_, ?_, ?_⟩
              · intro k hk
                have hltSt : b.ancestors[i]!.author.toNat < st.2.1.size := by omega
                have hkSt : k < st.2.1.size := by omega
                rw [getElem!_pos _ k (by simp [Array.set!, hsz, hk])]
                simp only [Array.set!, Array.setIfInBounds, hltSt, ↓reduceDIte]
                by_cases heqK : b.ancestors[i]!.author.toNat = k
                · simp only [heqK, Array.getElem_set_self, true_iff]
                  exact ⟨i, by simp, heqK⟩
                · rw [Array.getElem_set_ne (by omega) (by omega) heqK]
                  rw [← getElem!_pos st.2.1 k hkSt, hseen k hk]
                  constructor
                  · rintro ⟨j, hj, hja⟩; exact ⟨j, by simp [hj], hja⟩
                  · rintro ⟨j, hj, hja⟩
                    simp only [List.mem_append, List.mem_singleton] at hj
                    rcases hj with hj | rfl
                    · exact ⟨j, hj, hja⟩
                    · exact False.elim (heqK hja)
              · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hps]
              · intro j hj
                simp only [List.mem_append, List.mem_singleton] at hj
                rcases hj with hj | rfl
                · have ⟨hv, h0, hgt, hrj, hgj, htsj⟩ := hanc j hj
                  exact ⟨hv, h0, hgt, hrj, hgj, fun pb hget =>
                    UInt64.le_trans (htsj pb hget) hmtsGe⟩
                · exact ⟨hvalidI, hpos0, hposGt, hltR, hgenI, hmtsI⟩
              · intro j₁ hj₁ j₂ hj₂ hne
                simp only [List.mem_append, List.mem_singleton] at hj₁ hj₂
                rcases hj₁ with hj₁ | rfl <;> rcases hj₂ with hj₂ | rfl
                · exact hdist j₁ hj₁ j₂ hj₂ hne
                · exact hnoPrevSame j₁ hj₁
                · exact Ne.symm (hnoPrevSame j₂ hj₂)
                · exact False.elim (hne rfl)
            by_cases h4 : (b.ancestors[i]!.round == genesisRound) = true
            · simp only [h4, ↓reduceIte]
              by_cases h4b : (!dag.containsBlock b.ancestors[i]!) = true
              · simp [h4b]
              · simp only [h4b, Bool.false_eq_true, ↓reduceIte]
                have hgenI : b.ancestors[i]!.round = genesisRound → dag.containsBlock b.ancestors[i]! = true := by
                  intro _
                  cases hc : dag.containsBlock b.ancestors[i]!
                  · exfalso; apply h4b; simp [hc]
                  · rfl
                cases h5 : st.2.1[b.ancestors[i]!.author.toNat]!
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have hy := hstepYield hgenI h5
                  by_cases hpr : (b.ancestors[i]!.round == b.round - 1) = true <;>
                    cases hgb : dag.getBlock b.ancestors[i]! with
                    | none => simpa [hpr, hgb] using hy
                    | some pb =>
                      by_cases hgt : pb.block.timestampMs > st.2.2.2 <;> simpa [hpr, hgb, hgt] using hy
                · simp
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              have hgenI : b.ancestors[i]!.round = genesisRound → dag.containsBlock b.ancestors[i]! = true := by
                intro heqG
                exfalso; apply h4; simp [heqG]
              cases h5 : st.2.1[b.ancestors[i]!.author.toNat]!
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hy := hstepYield hgenI h5
                by_cases hpr : (b.ancestors[i]!.round == b.round - 1) = true <;>
                  cases hgb : dag.getBlock b.ancestors[i]! with
                  | none => simpa [hpr, hgb] using hy
                  | some pb =>
                    by_cases hgt : pb.block.timestampMs > st.2.2.2 <;> simpa [hpr, hgb, hgt] using hy
              · simp
    · intro st ⟨_, _, _, hps, hanc, hdist⟩ _ hqTrue' hmtsLeB'
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have hmem : i ∈ List.range' 0 b.ancestors.size := List.mem_range'.mpr ⟨i, hi, by omega⟩
        have h := hanc i hmem
        rw [getElem!_pos b.ancestors i hi] at h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          fun pb hget => UInt64.le_trans (h.2.2.2.2.2 pb hget) hmtsLeB'⟩
      · intro i j hi hj hne
        have hmi : i ∈ List.range' 0 b.ancestors.size := List.mem_range'.mpr ⟨i, hi, by omega⟩
        have hmj : j ∈ List.range' 0 b.ancestors.size := List.mem_range'.mpr ⟨j, hj, by omega⟩
        have h := hdist i hmi j hmj hne
        rw [getElem!_pos b.ancestors i hi, getElem!_pos b.ancestors j hj] at h
        exact h
      · rw [← hps]
        exact hqTrue'

/-- All 15 `BlockVerdict` fault classifications have distinct canonical names. -/
theorem blockVerdict_name_injective (v₁ v₂ : BlockVerdict) (h : v₁.name = v₂.name) : v₁ = v₂ := by
  cases v₁ <;> cases v₂ <;> simp [BlockVerdict.name] at h ⊢

/-- **`ConsensusCore.tryPropose` Watermark Guard**: an honest core NEVER proposes at or below
its `lastProposedRound` watermark. -/
theorem consensusCore_tryPropose_watermark_blocked (core : ConsensusCore) (nowMs : TimestampMs)
    (h : core.dag.clock.round ≤ core.lastProposedRound) :
    core.tryPropose nowMs = (core, none) := by
  unfold ConsensusCore.tryPropose
  have hle : decide (core.dag.clock.round ≤ core.lastProposedRound) = true := decide_eq_true h
  simp [Id.run, pure, hle]

/-- **`ConsensusCore.tryPropose` Own-Equivocation Prevention Theorem**: whenever `tryPropose`
emits a block `vb`, its round is strictly greater than `core.lastProposedRound`, its author is
`core.ownIndex`, and the updated watermark `core'.lastProposedRound` advances to `vb.block.round`
— guaranteeing an honest validator can NEVER sign or propose two blocks at the same round. -/
theorem consensusCore_tryPropose_strictly_advances_watermark
    (core core' : ConsensusCore) (nowMs : TimestampMs) (vb : VerifiedBlock)
    (hres : core.tryPropose nowMs = (core', some vb)) :
    vb.block.round > core.lastProposedRound ∧
    vb.block.author = core.ownIndex ∧
    core'.lastProposedRound = vb.block.round ∧
    core'.dag.clock.round ≥ core.dag.clock.round := by
  unfold ConsensusCore.tryPropose at hres
  simp only [Id.run, pure] at hres
  by_cases h1 : (core.dag.clock.round == genesisRound || decide (core.dag.clock.round ≤ core.lastProposedRound)) = true
  · simp [h1] at hres
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hres
    have hgt : core.dag.clock.round > core.lastProposedRound := by
      have hnotLe : ¬(core.dag.clock.round ≤ core.lastProposedRound) := by
        intro hle
        apply h1
        simp [hle]
      exact UInt32.lt_iff_toNat_lt.mpr (by
        have : ¬(core.dag.clock.round.toNat ≤ core.lastProposedRound.toNat) :=
          fun h => hnotLe (UInt32.le_iff_toNat_le.mpr h)
        omega)
    split at hres
    · simp at hres
    · split at hres
      · simp at hres
      · cases hvs : core.verifySignatures <;> simp only [hvs, Bool.false_eq_true, ↓reduceIte] at hres <;>
        by_cases hts : nowMs ≥ (core.gatherAncestors core.dag.clock.round).2.1 <;>
          simp only [hts, ↓reduceIte] at hres <;>
        by_cases hcv : core.dag.lastCommitIndex > 0 <;>
          simp only [hcv, ↓reduceIte] at hres <;>
        (split at hres
         · simp at hres
         · injection hres with hc hvb; injection hvb with hvbEq; subst hc; subst hvbEq
           exact ⟨hgt, rfl, rfl, (dagState_acceptBlock_monotone _ _ _).2⟩)

/-- `subDagsEqual` is reflexive on every `CommittedSubDag`. -/
theorem subDagsEqual_refl (sd : CommittedSubDag) : subDagsEqual sd sd = true := by
  unfold subDagsEqual
  have hcr : CommitRef.beq sd.commitRef sd.commitRef = true := (commitRef_beq_iff _ _).mpr rfl
  have hld : BlockRef.beq sd.leader sd.leader = true := blockRef_beq_refl sd.leader
  simp only [Id.run, pure, Bind.bind, hcr, hld, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bne_self_eq_false, Bool.or_self, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  have hinv := list_forIn_inv (List.range' 0 sd.blocks.size) ((none : Option Bool), ())
    (fun i _ =>
      if (!BlockRef.beq sd.blocks[i]!.ref sd.blocks[i]!.ref) = true then
        ForInStep.done (some false, ())
      else ForInStep.yield (none, ()))
    (fun _ st => st.1 = none)
    (fun st => st.1 = none)
    rfl
    (fun _ _ _ _ => by simp [blockRef_beq_refl])
    (fun _ h => h)
  rw [hinv]

end Proofs.Zui.Consensus
