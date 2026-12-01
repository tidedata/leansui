import Proofs.Prelude
import Sui.Bitmap
import Sui.Committee

/-!
# Formal Verification of Sui Byzantine Quorum, Roaring Bitmaps & Committees

Kernel-checked Lean 4 proofs over `Sui.Bitmap` and `Sui.Committee`:
* Exact Sui BFT voting power arithmetic (`totalVotingPower = 10000`, `quorumThreshold = 6667`,
  `validityThreshold = 3334`)
* General & Sui-concrete **Byzantine Quorum Intersection Theorem**: any two certified quorums
  intersect in `≥ 3334` stake (`> 1/3` of total voting power), and under `< 1/3` Byzantine stake,
  honest validators can always form a quorum while any two quorums share an honest positive-stake
  validator
* **Roaring Bitmap Soundness (`Bitmap.validate`, `Bitmap.members`)**:
  - `validate` rejects inputs `< 4` bytes, bad cookies, and cardinality `> 150`
  - Every bitmap accepted by `Bitmap.validate` (both cookie `12346` and cookie `12347` with run
    and array containers) decodes via `Bitmap.members` into a **strictly ascending** (hence
    **duplicate-free**, `Nodup`) array of validator indices of exact length `card ≤ 150` bounded
    above by `max`, proving no validator's voting power can ever be double-counted
* **Committee Construction & Canonical Ordering (`Sui.bytesLess`, `Sui.Committee.new`,
  `Sui.Committee.ofSummary`, `Sui.Committee.ofGenesis`, `Sui.dynamicFieldId`)**:
  - `bytesLess` is a strict total order (irreflexive, asymmetric, transitive, trichotomous)
  - `Committee.new` preserves epoch, aligns `keys.size = stakes.size > 0`, enforces exact total
    voting power `10000` with at least one nonzero stake, and its deduplication pass maps any
    sorted key sequence to strictly ascending duplicate-free validator keys
  - `Committee.ofSummary` produces epoch `s.epoch + 1`; `Committee.ofGenesis` produces epoch `0`
  - `Sui.dynamicFieldId` always yields a 32-byte digest
-/

namespace Proofs.SuiVerify.QuorumCommittee

open Sui

-- ============================================================================
-- Helper lemmas for `List.forIn` (over `Id`), `Array.forIn`, and `Fast.push*`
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

private theorem list_forIn_lockstep {α β γ : Type}
    (l : List α) (s0 : β) (t0 : γ)
    (f : α → β → Id (ForInStep β))
    (g : α → γ → Id (ForInStep γ))
    (P : List α → β → γ → Prop) (Q : β → γ → Prop)
    (hinit : P l s0 t0)
    (hstep : ∀ x xs s t, P (x :: xs) s t →
      match (f x s : ForInStep β), (g x t : ForInStep γ) with
      | .yield s', .yield t' => P xs s' t'
      | .done s', _ => ∀ t'', Q s' t''
      | .yield _, .done _ => False)
    (hdone : ∀ s t, P [] s t → Q s t) :
    Q (forIn (m := Id) l s0 f) (forIn (m := Id) l t0 g) := by
  induction l generalizing s0 t0 with
  | nil => exact hdone s0 t0 hinit
  | cons x xs ih =>
    have h := hstep x xs s0 t0 hinit
    rw [List.forIn_cons, List.forIn_cons]
    change Q
      (match (f x s0 : ForInStep β) with | .done s' => s' | .yield s' => forIn (m := Id) xs s' f)
      (match (g x t0 : ForInStep γ) with | .done t' => t' | .yield t' => forIn (m := Id) xs t' g)
    cases hf : (f x s0 : ForInStep β) with
    | done s' =>
      rw [hf] at h
      cases hg : (g x t0 : ForInStep γ) with
      | done t' => exact h t'
      | yield t' => exact h _
    | yield s' =>
      rw [hf] at h
      cases hg : (g x t0 : ForInStep γ) with
      | done t' => rw [hg] at h; exact False.elim h
      | yield t' => rw [hg] at h; exact ih s' t' h

private theorem list_forIn_congr {α β : Type} (l : List α) (s0 : β)
    (f g : α → β → Id (ForInStep β)) (hfg : ∀ x s, f x s = g x s) :
    forIn (m := Id) l s0 f = forIn (m := Id) l s0 g := by
  induction l generalizing s0 with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons, hfg x s0]
    cases (g x s0 : ForInStep β) with
    | done s' => rfl
    | yield s' => exact ih s'

private theorem array_forIn_eq_toList {α β : Type} (arr : Array α) (s0 : β)
    (f : α → β → Id (ForInStep β)) :
    (forIn (m := Id) arr s0 f : β) = (forIn (m := Id) arr.toList s0 f : β) := by
  change (forIn (m := Id) arr s0 f) = (forIn (m := Id) arr.toList s0 f)
  simp [Array.forIn_toList]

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

private theorem range_zero_size (n : Nat) : [:n].size = n := by
  simp [Std.Legacy.Range.size]

private theorem range_one_size (n : Nat) : [1:n].size = n - 1 := by
  simp [Std.Legacy.Range.size]

private theorem range_interval_size (s len : Nat) : [s:s + len + 1].size = len + 1 := by
  simp [Std.Legacy.Range.size]; omega

-- ============================================================================
-- Section 1: Sui BFT Voting Power Arithmetic & Byzantine Quorum Intersection
-- ============================================================================

theorem totalVotingPower_val : totalVotingPower.toNat = 10000 := by decide
theorem quorumThreshold_val : quorumThreshold.toNat = 6667 := by decide
theorem validityThreshold_val : validityThreshold.toNat = 3334 := by decide

/-- Sui's quorum threshold strictly exceeds 2/3 of total voting power (`3 * 6667 > 2 * 10000`). -/
theorem quorumThreshold_gt_two_thirds :
    3 * quorumThreshold.toNat > 2 * totalVotingPower.toNat := by decide

/-- `quorumThreshold` is minimal: one unit less is strictly below 2/3 of total voting power. -/
theorem quorumThreshold_minimal :
    3 * (quorumThreshold.toNat - 1) < 2 * totalVotingPower.toNat := by decide

/-- Sui's validity threshold strictly exceeds 1/3 of total voting power (`3 * 3334 > 10000`). -/
theorem validityThreshold_gt_one_third :
    3 * validityThreshold.toNat > totalVotingPower.toNat := by decide

/-- `validityThreshold` is minimal: one unit less is strictly below 1/3 of total voting power. -/
theorem validityThreshold_minimal :
    3 * (validityThreshold.toNat - 1) < totalVotingPower.toNat := by decide

/-- Fundamental BFT identity: `quorum + validity = total + 1`. -/
theorem quorum_plus_validity :
    quorumThreshold.toNat + validityThreshold.toNat = totalVotingPower.toNat + 1 := by decide

/-- Fundamental quorum-overlap identity: `2 * quorum = total + validity`. -/
theorem two_quorum_eq_total_plus_validity :
    2 * quorumThreshold.toNat = totalVotingPower.toNat + validityThreshold.toNat := by decide

/-- Total stake of a predicate `S` over the first `n` validators of `stakes`. -/
def stakeSumPrefix (stakes : Array UInt64) (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => stakeSumPrefix stakes S n + if S n then stakes[n]!.toNat else 0

/-- Total stake of validator subset `S` in `stakes`. -/
def stakeSum (stakes : Array UInt64) (S : Nat → Bool) : Nat :=
  stakeSumPrefix stakes S stakes.size

/-- Total voting power of all validators in `stakes`. -/
def totalStake (stakes : Array UInt64) : Nat :=
  stakeSum stakes (fun _ => true)

/-- Monotonicity of prefix stake sums. -/
theorem stakeSumPrefix_mono (stakes : Array UInt64) (A B : Nat → Bool)
    (hsub : ∀ i, A i = true → B i = true) :
    ∀ n, stakeSumPrefix stakes A n ≤ stakeSumPrefix stakes B n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := stakeSumPrefix_mono stakes A B hsub n
    unfold stakeSumPrefix
    by_cases hA : A n = true
    · have hB := hsub n hA
      simp [hA, hB]; omega
    · simp [hA]; omega

/-- Stake sum monotonicity: `A ⊆ B → stakeSum A ≤ stakeSum B`. -/
theorem stakeSum_mono (stakes : Array UInt64) (A B : Nat → Bool)
    (hsub : ∀ i, A i = true → B i = true) :
    stakeSum stakes A ≤ stakeSum stakes B :=
  stakeSumPrefix_mono stakes A B hsub stakes.size

/-- Every subset's stake is bounded by the committee's total stake. -/
theorem stakeSum_le_total (stakes : Array UInt64) (A : Nat → Bool) :
    stakeSum stakes A ≤ totalStake stakes :=
  stakeSum_mono stakes A (fun _ => true) (fun _ _ => rfl)

/-- Inclusion-exclusion for prefix stake sums. -/
theorem stakeSumPrefix_union_inter (stakes : Array UInt64) (A B : Nat → Bool) :
    ∀ n, stakeSumPrefix stakes A n + stakeSumPrefix stakes B n =
         stakeSumPrefix stakes (fun i => A i || B i) n +
         stakeSumPrefix stakes (fun i => A i && B i) n
  | 0 => rfl
  | n + 1 => by
    have ih := stakeSumPrefix_union_inter stakes A B n
    unfold stakeSumPrefix
    by_cases hA : A n = true <;> by_cases hB : B n = true <;> simp [hA, hB] <;> omega

/-- Exact inclusion-exclusion for committee stake sums. -/
theorem stakeSum_union_inter (stakes : Array UInt64) (A B : Nat → Bool) :
    stakeSum stakes A + stakeSum stakes B =
      stakeSum stakes (fun i => A i || B i) + stakeSum stakes (fun i => A i && B i) :=
  stakeSumPrefix_union_inter stakes A B stakes.size

/-- Complement partition: `stake(A) + stake(¬A) = totalStake`. -/
theorem stakeSum_complement (stakes : Array UInt64) (A : Nat → Bool) :
    stakeSum stakes A + stakeSum stakes (fun i => !A i) = totalStake stakes := by
  have h := stakeSum_union_inter stakes A (fun i => !A i)
  have hu : stakeSum stakes (fun i => A i || !A i) = totalStake stakes := by
    unfold stakeSum totalStake
    have hEq : ∀ n, stakeSumPrefix stakes (fun i => A i || !A i) n =
        stakeSumPrefix stakes (fun _ => true) n := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        unfold stakeSumPrefix
        rw [ih, Bool.or_not_self]
    exact hEq stakes.size
  have hi : stakeSum stakes (fun i => A i && !A i) = 0 := by
    unfold stakeSum
    have hZero : ∀ n, stakeSumPrefix stakes (fun i => A i && !A i) n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        unfold stakeSumPrefix
        rw [ih, Bool.and_not_self]
        rfl
    exact hZero stakes.size
  omega

/-- Positive stake implies existence of a positive-stake member in the subset. -/
theorem exists_pos_member_of_stakeSum_pos (stakes : Array UInt64) (S : Nat → Bool)
    (hpos : 0 < stakeSum stakes S) :
    ∃ i, i < stakes.size ∧ S i = true ∧ 0 < stakes[i]!.toNat := by
  have haux : ∀ n, 0 < stakeSumPrefix stakes S n →
      ∃ i, i < n ∧ S i = true ∧ 0 < stakes[i]!.toNat := by
    intro n
    induction n with
    | zero => intro h; simp [stakeSumPrefix] at h
    | succ k ih =>
      intro h
      unfold stakeSumPrefix at h
      by_cases hk : 0 < stakeSumPrefix stakes S k
      · obtain ⟨i, hik, hSi, hst⟩ := ih hk
        exact ⟨i, by omega, hSi, hst⟩
      · have hzero : stakeSumPrefix stakes S k = 0 := by omega
        rw [hzero, Nat.zero_add] at h
        by_cases hSk : S k = true
        · simp [hSk] at h
          exact ⟨k, by omega, hSk, h⟩
        · simp [hSk] at h
  exact haux stakes.size hpos

/-- **Generalized Byzantine Quorum Intersection Theorem.**
For any committee with total stake `T` and any two signer subsets `A, B` each carrying stake
`≥ q` where `3 * q > 2 * T`, their intersection `A ∩ B` strictly exceeds `T / 3` voting power
(`3 * stake(A ∩ B) > T`). -/
theorem byzantine_quorum_intersection_general (stakes : Array UInt64) (A B : Nat → Bool)
    (q : Nat) (hq : 3 * q > 2 * totalStake stakes)
    (hA : q ≤ stakeSum stakes A) (hB : q ≤ stakeSum stakes B) :
    3 * stakeSum stakes (fun i => A i && B i) > totalStake stakes := by
  have hie := stakeSum_union_inter stakes A B
  have hle := stakeSum_le_total stakes (fun i => A i || B i)
  omega

/-- **Sui Concrete Byzantine Quorum Intersection Theorem.**
For any Sui committee `c` whose total voting power equals `totalVotingPower` (`10,000`),
any two certified quorums `A, B` (`stake ≥ 6,667`) MUST intersect in at least `validityThreshold`
(`3,334`) voting power — strictly more than `1/3` of the entire committee! -/
theorem sui_quorum_intersection (c : Committee) (hTot : totalStake c.stakes = totalVotingPower.toNat)
    (A B : Nat → Bool)
    (hA : quorumThreshold.toNat ≤ stakeSum c.stakes A)
    (hB : quorumThreshold.toNat ≤ stakeSum c.stakes B) :
    validityThreshold.toNat ≤ stakeSum c.stakes (fun i => A i && B i) ∧
    3 * stakeSum c.stakes (fun i => A i && B i) > totalVotingPower.toNat := by
  have hie := stakeSum_union_inter c.stakes A B
  have hle := stakeSum_le_total c.stakes (fun i => A i || B i)
  have hT : totalVotingPower.toNat = 10000 := totalVotingPower_val
  have hQ : quorumThreshold.toNat = 6667 := quorumThreshold_val
  have hV : validityThreshold.toNat = 3334 := validityThreshold_val
  omega

/-- **Byzantine Safety & Liveness under `< 1/3` Byzantine Stake.**
If the set `F` of Byzantine validators holds strictly less than `validityThreshold` (`≤ 3333`)
of a Sui committee's `10,000` voting power, then:
1. Byzantine validators alone CANNOT form a quorum (`stake(F) < 6,667`);
2. Honest validators CAN form a quorum (`stake(¬F) ≥ 6,667`);
3. Any two conflicting quorums `A, B` MUST intersect in at least one **honest** positive-stake
   validator! -/
theorem sui_bft_safety_and_liveness (c : Committee)
    (hTot : totalStake c.stakes = totalVotingPower.toNat)
    (F : Nat → Bool) (hByz : stakeSum c.stakes F < validityThreshold.toNat) :
    stakeSum c.stakes F < quorumThreshold.toNat ∧
    quorumThreshold.toNat ≤ stakeSum c.stakes (fun i => !F i) ∧
    (∀ A B : Nat → Bool,
      quorumThreshold.toNat ≤ stakeSum c.stakes A →
      quorumThreshold.toNat ≤ stakeSum c.stakes B →
      ∃ i, i < c.stakes.size ∧ A i = true ∧ B i = true ∧ F i = false ∧ 0 < c.stakes[i]!.toNat) := by
  have hComp := stakeSum_complement c.stakes F
  have hT : totalVotingPower.toNat = 10000 := totalVotingPower_val
  have hQ : quorumThreshold.toNat = 6667 := quorumThreshold_val
  have hV : validityThreshold.toNat = 3334 := validityThreshold_val
  refine ⟨by omega, by omega, ?_⟩
  intro A B hA hB
  have ⟨hInter, _⟩ := sui_quorum_intersection c hTot A B hA hB
  let AB : Nat → Bool := fun i => A i && B i
  let ABH : Nat → Bool := fun i => AB i && !F i
  let ABF : Nat → Bool := fun i => AB i && F i
  have hpart : ∀ n, stakeSumPrefix c.stakes AB n =
      stakeSumPrefix c.stakes ABH n + stakeSumPrefix c.stakes ABF n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold stakeSumPrefix
      rw [ih]
      simp only [ABH, ABF, AB]
      by_cases hAk : A k = true <;> by_cases hBk : B k = true <;> by_cases hFk : F k = true <;>
        simp [hAk, hBk, hFk] <;> omega
  have hABeq : stakeSum c.stakes AB = stakeSum c.stakes ABH + stakeSum c.stakes ABF :=
    hpart c.stakes.size
  have hABF_le_F : stakeSum c.stakes ABF ≤ stakeSum c.stakes F :=
    stakeSum_mono c.stakes ABF F (fun i hi => by
      simp only [ABF, Bool.and_eq_true] at hi
      exact hi.2)
  have hAB_ge : validityThreshold.toNat ≤ stakeSum c.stakes AB := hInter
  have hABH_pos : 0 < stakeSum c.stakes ABH := by omega
  obtain ⟨i, hi, hABHi, hst⟩ := exists_pos_member_of_stakeSum_pos c.stakes ABH hABH_pos
  simp only [ABH, AB, Bool.and_eq_true, Bool.not_eq_true'] at hABHi
  exact ⟨i, hi, hABHi.1.1, hABHi.1.2, hABHi.2, hst⟩

/-- Stake sum of a list of validator indices (matches sequential accumulation in `Sui.certify`). -/
def listStakeSum (stakes : Array UInt64) : List Nat → Nat
  | [] => 0
  | i :: rest => stakes[i]!.toNat + listStakeSum stakes rest

/-- Strictly sorted list of `Nat`s has no duplicates (`Nodup`) — no validator can be counted twice. -/
theorem nodup_of_strictly_sorted {L : List Nat} (hs : L.Pairwise (· < ·)) : L.Nodup :=
  hs.imp (fun h => Nat.ne_of_lt h)

/-- Helper: adding a fresh index `a` to a predicate increases `stakeSumPrefix` by `stakes[a]`. -/
private theorem stakeSumPrefix_insert_fresh (stakes : Array UInt64) (S : Nat → Bool) (a : Nat)
    (hfresh : S a = false) :
    ∀ n, stakeSumPrefix stakes (fun i => (i == a) || S i) n =
         stakeSumPrefix stakes S n + (if a < n then stakes[a]!.toNat else 0)
  | 0 => by simp [stakeSumPrefix]
  | n + 1 => by
    have ih := stakeSumPrefix_insert_fresh stakes S a hfresh n
    unfold stakeSumPrefix
    rw [ih]
    by_cases hna : n = a
    · subst hna
      simp [hfresh]
    · have hbeq : (n == a) = false := beq_false_of_ne hna
      simp only [hbeq, Bool.false_or]
      by_cases hlt : a < n
      · have hlt2 : a < n + 1 := by omega
        simp [hlt, hlt2]; omega
      · have hlt2 : ¬ a < n + 1 := by omega
        simp [hlt, hlt2]

/-- **No-Double-Counting Bridge Theorem.**
For any duplicate-free list `L` of valid committee indices (`∀ i ∈ L, i < stakes.size`),
summing stakes over `L` equals `stakeSum` of the membership predicate `(· ∈ L)`! -/
theorem listStakeSum_eq_stakeSum (stakes : Array UInt64) :
    ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, i < stakes.size) →
      listStakeSum stakes L = stakeSum stakes (fun i => L.contains i)
  | [], _, _ => by
    simp only [listStakeSum, stakeSum]
    have hZero : ∀ n, stakeSumPrefix stakes (fun i => [].contains i) n = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => unfold stakeSumPrefix; rw [ih]; rfl
    exact (hZero stakes.size).symm
  | a :: rest, hnd, hbd => by
    rw [List.nodup_cons] at hnd
    have ha_lt : a < stakes.size := hbd a (List.Mem.head rest)
    have hrest_bd : ∀ i ∈ rest, i < stakes.size := fun i hi => hbd i (List.Mem.tail a hi)
    have ih := listStakeSum_eq_stakeSum stakes rest hnd.2 hrest_bd
    have hfresh : rest.contains a = false := by
      cases h : rest.contains a
      · rfl
      · exfalso
        exact hnd.1 (List.elem_iff.mp h)
    have hpred : (fun i => (a :: rest).contains i) = (fun i => (i == a) || rest.contains i) := by
      funext i
      simp only [List.contains_cons]
    unfold listStakeSum stakeSum
    rw [hpred, stakeSumPrefix_insert_fresh stakes (fun i => rest.contains i) a hfresh stakes.size]
    simp only [ha_lt, ↓reduceIte]
    unfold stakeSum at ih
    omega

/-- **List-Based Sui Byzantine Quorum Intersection Theorem.**
For any two strictly ascending signer index lists `A, B` (as decoded from certified Roaring
Bitmaps) of valid indices into a Sui committee `c` with `totalStake = 10,000`, if both reach
`quorumThreshold` (`6,667`), their intersection holds `≥ 3,334` stake (`> 1/3` of total power)
and contains at least one positive-stake equivocating validator! -/
theorem sui_sorted_signer_quorum_intersection (c : Committee)
    (hTot : totalStake c.stakes = totalVotingPower.toNat)
    (A B : List Nat)
    (hAsort : A.Pairwise (· < ·)) (hBsort : B.Pairwise (· < ·))
    (hAbd : ∀ i ∈ A, i < c.stakes.size) (hBbd : ∀ i ∈ B, i < c.stakes.size)
    (hAq : quorumThreshold.toNat ≤ listStakeSum c.stakes A)
    (hBq : quorumThreshold.toNat ≤ listStakeSum c.stakes B) :
    validityThreshold.toNat ≤ stakeSum c.stakes (fun i => A.contains i && B.contains i) ∧
    ∃ i, i ∈ A ∧ i ∈ B ∧ i < c.stakes.size ∧ 0 < c.stakes[i]!.toNat := by
  have hAe := listStakeSum_eq_stakeSum c.stakes A (nodup_of_strictly_sorted hAsort) hAbd
  have hBe := listStakeSum_eq_stakeSum c.stakes B (nodup_of_strictly_sorted hBsort) hBbd
  rw [hAe] at hAq
  rw [hBe] at hBq
  have ⟨hInter, _⟩ := sui_quorum_intersection c hTot (fun i => A.contains i) (fun i => B.contains i) hAq hBq
  have hpos : 0 < stakeSum c.stakes (fun i => A.contains i && B.contains i) := by
    have : validityThreshold.toNat = 3334 := validityThreshold_val
    omega
  obtain ⟨i, hi, hmem, hst⟩ := exists_pos_member_of_stakeSum_pos c.stakes _ hpos
  simp only [Bool.and_eq_true] at hmem
  exact ⟨hInter, i, List.elem_iff.mp hmem.1, List.elem_iff.mp hmem.2, hi, hst⟩

-- ============================================================================
-- Section 2: Roaring Bitmap Validation & Strict Ascending Members Proof
-- ============================================================================

private theorem fast_byte_lt_256 (b : ByteArray) (o : Nat) : (Fast.byte b o).toNat < 256 := by
  unfold Fast.byte
  split
  · exact UInt8.toNat_lt _
  · decide

/-- `Bcs.u16At` is always strictly less than `65536`. -/
theorem u16At_lt_65536 (b : ByteArray) (o : Nat) : Bcs.u16At b o < 65536 := by
  unfold Bcs.u16At Fast.le16
  have h0 : (Fast.byte b o).toNat < 256 := fast_byte_lt_256 b o
  have h1 : (Fast.byte b (o + 1)).toNat < 256 := fast_byte_lt_256 b (o + 1)
  have h0lt : (Fast.byte b o).toNat < 2 ^ 16 := by omega
  have h1sh : (Fast.byte b (o + 1) <<< 8).toNat < 2 ^ 16 := by
    rw [UInt64.toNat_shiftLeft]
    have hmod : (8 : UInt64).toNat % 64 = 8 := by decide
    rw [hmod]
    have : (Fast.byte b (o + 1)).toNat * 2 ^ 8 < 2 ^ 16 := by omega
    rw [Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : (Fast.byte b (o + 1)).toNat * 2 ^ 8 < 2 ^ 64)]
    exact this
  rw [UInt64.toNat_or]
  exact Nat.or_lt_two_pow h0lt h1sh

/-- `Bitmap.validate` rejects any slice shorter than 4 bytes. -/
theorem bitmap_validate_short_false (b : ByteArray) (start stop : Nat) (h : stop - start < 4) :
    (Bitmap.validate b start stop).ok = false := by
  unfold Bitmap.validate
  simp [h, Bitmap.bad]

/-- `Bitmap.validate` rejects any slice whose 32-bit cookie is neither `12346` nor `12347 mod 65536`. -/
theorem bitmap_validate_bad_cookie_false (b : ByteArray) (start stop : Nat)
    (h1 : Bcs.u32At b start ≠ 12346) (h2 : Bcs.u32At b start % 65536 ≠ 12347) :
    (Bitmap.validate b start stop).ok = false := by
  unfold Bitmap.validate
  by_cases hs : stop - start < 4
  · simp [hs, Bitmap.bad]
  · simp [hs, h1, h2, Bitmap.bad]

/-- `Bitmap.validate` rejects cookie `12346` when fewer than 8 bytes remain. -/
theorem bitmap_validate_cookie12346_short_false (b : ByteArray) (start stop : Nat)
    (hc : Bcs.u32At b start = 12346) (h : stop - (start + 4) < 4) :
    (Bitmap.validate b start stop).ok = false := by
  unfold Bitmap.validate
  by_cases hs : stop - start < 4
  · simp [hs, Bitmap.bad]
  · simp [hs, hc, h, Bitmap.bad]

/-- Predicate: all elements of `a` are strictly ascending (`i < j → a[i] < a[j]`). -/
def StrictlyAscending (a : Array Nat) : Prop :=
  ∀ i j, (hij : i < j) → (hj : j < a.size) → a[i]'(Nat.lt_trans hij hj) < a[j]'hj

/-- Pushing an element strictly greater than all existing elements preserves `StrictlyAscending`. -/
private theorem strictlyAscending_push {a : Array Nat} {x : Nat}
    (ha : StrictlyAscending a)
    (hgt : ∀ k (hk : k < a.size), a[k]'hk < x) :
    StrictlyAscending (a.push x) := by
  intro i j hij hj
  rw [Array.size_push] at hj
  by_cases hjeq : j = a.size
  · subst hjeq
    have hi : i < a.size := hij
    simp only [Array.getElem_push_lt hi, Array.getElem_push_eq]
    exact hgt i hi
  · have hj' : j < a.size := by omega
    have hi' : i < a.size := Nat.lt_trans hij hj'
    simp only [Array.getElem_push_lt hi', Array.getElem_push_lt hj']
    exact ha i j hij hj'

/-- A `StrictlyAscending` array converts to a `List.Pairwise (· < ·)` list. -/
theorem strictlyAscending_toList_pairwise {a : Array Nat} (h : StrictlyAscending a) :
    a.toList.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hj' : j < a.size := by simpa using hj
  simpa using h i j hij hj'

/-- A `StrictlyAscending` array has no duplicate elements (`Nodup`). -/
theorem strictlyAscending_nodup {a : Array Nat} (h : StrictlyAscending a) :
    a.toList.Nodup :=
  nodup_of_strictly_sorted (strictlyAscending_toList_pairwise h)

/-- Helper: `forIn` pushing `key * 65536 + v` over `List.range' s (len + 1)` pushes `len + 1`
strictly ascending elements bounded above by `key * 65536 + s + len`. -/
private theorem forIn_push_run_interval (key s len : Nat) (out0 : Array Nat)
    (hasMax0 : Bool) (max0 : Nat)
    (hAsc0 : StrictlyAscending out0)
    (hMax0 : hasMax0 = true → ∀ k (hk : k < out0.size), out0[k]'hk ≤ max0)
    (hEmpty0 : hasMax0 = false → out0.size = 0)
    (hBound : hasMax0 = true → max0 < key * 65536 + s) :
    let out1 : Array Nat := forIn (m := Id) (List.range' s (len + 1)) out0
      (fun v out => ForInStep.yield (out.push (key * 65536 + v)))
    out1.size = out0.size + (len + 1) ∧
    StrictlyAscending out1 ∧
    (∀ k (hk : k < out1.size), out1[k]'hk ≤ key * 65536 + (s + len)) := by
  exact list_forIn_inv (List.range' s (len + 1)) out0
    (fun v out => ForInStep.yield (out.push (key * 65536 + v)))
    (fun rem out =>
      ∃ t m, rem = List.range' t m ∧ t + m = s + len + 1 ∧ s ≤ t ∧
      out.size = out0.size + (t - s) ∧
      StrictlyAscending out ∧
      (t = s → (hasMax0 = true → ∀ k (hk : k < out.size), out[k]'hk ≤ max0) ∧
               (hasMax0 = false → out.size = 0)) ∧
      (t > s → ∀ k (hk : k < out.size), out[k]'hk ≤ key * 65536 + (t - 1)))
    (fun out =>
      out.size = out0.size + (len + 1) ∧
      StrictlyAscending out ∧
      (∀ k (hk : k < out.size), out[k]'hk ≤ key * 65536 + (s + len)))
    ⟨s, len + 1, rfl, by omega, Nat.le_refl s, by omega, hAsc0, fun _ => ⟨hMax0, hEmpty0⟩, fun h => by omega⟩
    (fun v xs out ⟨t, m, hrem, hsum, hst, hsz, hasc, heq, hgt⟩ => by
      obtain ⟨hmpos, hv, hxs⟩ := range'_eq_cons_iff hrem
      subst hv
      have hltAll : ∀ k (hk : k < out.size), out[k]'hk < key * 65536 + v := by
        intro k hk
        by_cases hts : v = s
        · obtain ⟨hm, he⟩ := heq hts
          cases hhm : hasMax0
          · have := he hhm; omega
          · have hle := hm hhm k hk
            have hlt := hBound hhm
            omega
        · have hle := hgt (by omega) k hk
          omega
      refine ⟨v + 1, m - 1, hxs, by omega, by omega, ?_, strictlyAscending_push hasc hltAll, fun h => by omega, ?_⟩
      · rw [Array.size_push]; omega
      · intro _ k hk
        rw [Array.size_push] at hk
        by_cases hkeq : k = out.size
        · subst hkeq; simp only [Array.getElem_push_eq]; omega
        · have hk' : k < out.size := by omega
          simp only [Array.getElem_push_lt hk']
          have := hltAll k hk'
          omega)
    (fun out ⟨t, m, hnil, hsum, hst, hsz, hasc, _, hgt⟩ => by
      have hm0 := range'_eq_nil_iff hnil
      have ht : t = s + len + 1 := by omega
      refine ⟨by omega, hasc, ?_⟩
      intro k hk
      have := hgt (by omega) k hk
      omega)

/-- Lockstep invariant for a run container: validates `runs` intervals (`runs > 0`) in lockstep
with `Bitmap.members` pushing every interval `[s : s + len + 1]`. -/
private theorem run_container_lockstep (b : ByteArray) (stop key runs : Nat) (hruns : 0 < runs)
    (at0 total0 max0 : Nat) (hasMax0 : Bool) (out0 : Array Nat)
    (houtSz0 : out0.size = total0)
    (hAsc0 : StrictlyAscending out0)
    (hMax0 : hasMax0 = true → ∀ k (hk : k < out0.size), out0[k]'hk ≤ max0)
    (hEmpty0 : hasMax0 = false → out0.size = 0)
    (hPrevKey : hasMax0 = true → max0 < key * 65536) :
    let vres : Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat :=
      forIn (m := Id) (List.range' 0 runs)
        ((none : Option Bitmap.Info), at0, total0, hasMax0, max0, (0 : Nat))
        (fun r st =>
          if stop - st.2.1 < 4 then
            ForInStep.done (some Bitmap.bad, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2)
          else if Bcs.u16At b st.2.1 + Bcs.u16At b (st.2.1 + 2) > 65535 then
            ForInStep.done (some Bitmap.bad, st.2.1 + 4, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2)
          else if (decide (r > 0) && decide (Bcs.u16At b st.2.1 ≤ st.2.2.2.2.2 + 1)) = true then
            ForInStep.done (some Bitmap.bad, st.2.1 + 4, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2)
          else
            ForInStep.yield
              (none, st.2.1 + 4, st.2.2.1 + Bcs.u16At b (st.2.1 + 2) + 1, true,
               key * 65536 + (Bcs.u16At b st.2.1 + Bcs.u16At b (st.2.1 + 2)),
               Bcs.u16At b st.2.1 + Bcs.u16At b (st.2.1 + 2)))
    let mres : Array Nat × Nat :=
      forIn (m := Id) (List.range' 0 runs) (out0, at0)
        (fun _ st =>
          ForInStep.yield
            (forIn (m := Id) (List.range' (Bcs.u16At b st.2) (Bcs.u16At b (st.2 + 2) + 1)) st.1
              (fun v o => ForInStep.yield (o.push (key * 65536 + v))),
             st.2 + 4))
    (∀ e, vres.1 = some e → e = Bitmap.bad) ∧
    (vres.1 = none →
      vres.2.1 = mres.2 ∧
      total0 ≤ vres.2.2.1 ∧
      mres.1.size = vres.2.2.1 ∧
      StrictlyAscending mres.1 ∧
      vres.2.2.2.1 = true ∧
      vres.2.2.2.2.1 < (key + 1) * 65536 ∧
      (∀ k (hk : k < mres.1.size), mres.1[k]'hk ≤ vres.2.2.2.2.1)) := by
  exact list_forIn_lockstep (List.range' 0 runs)
    ((none : Option Bitmap.Info), at0, total0, hasMax0, max0, (0 : Nat))
    (out0, at0) _ _
    (fun rem vst mst =>
      let (ret, at_, total, hasMax, max, lastEnd) := vst
      let (out, mat) := mst
      ∃ t m, rem = List.range' t m ∧ t + m = runs ∧
      ret = none ∧
      at_ = mat ∧
      total0 ≤ total ∧
      out.size = total ∧
      StrictlyAscending out ∧
      (hasMax = false → out.size = 0) ∧
      (hasMax = true → ∀ k (hk : k < out.size), out[k]'hk ≤ max) ∧
      (t = 0 → hasMax = true → max < key * 65536) ∧
      (t > 0 → hasMax = true ∧ lastEnd ≤ 65535 ∧ max = key * 65536 + lastEnd))
    (fun vst mst =>
      (∀ e, vst.1 = some e → e = Bitmap.bad) ∧
      (vst.1 = none →
        vst.2.1 = mst.2 ∧
        total0 ≤ vst.2.2.1 ∧
        mst.1.size = vst.2.2.1 ∧
        StrictlyAscending mst.1 ∧
        vst.2.2.2.1 = true ∧
        vst.2.2.2.2.1 < (key + 1) * 65536 ∧
        (∀ k (hk : k < mst.1.size), mst.1[k]'hk ≤ vst.2.2.2.2.1)))
    ⟨0, runs, rfl, by omega, rfl, rfl, Nat.le_refl _, houtSz0, hAsc0, hEmpty0, hMax0,
      fun _ => hPrevKey, fun h => by omega⟩
    (fun r xs vst mst hP => by
      obtain ⟨ret, at_, total, hasMax, max, lastEnd⟩ := vst
      obtain ⟨out, mat⟩ := mst
      obtain ⟨t, m, hrem, hsum, rfl, rfl, htotLe, houtSz, hAsc, hEmp, hMax, ht0, htPos⟩ := hP
      obtain ⟨hmpos, hr, hxs⟩ := range'_eq_cons_iff hrem
      subst hr
      by_cases hlt4 : stop - at_ < 4
      · simp only [hlt4, ↓reduceIte]
        intro _; refine ⟨(fun e he => (Option.some.inj he).symm), (fun h => by cases h)⟩
      simp only [hlt4, ↓reduceIte]
      by_cases he : Bcs.u16At b at_ + Bcs.u16At b (at_ + 2) > 65535
      · simp only [he, ↓reduceIte]
        intro _; refine ⟨(fun e he => (Option.some.inj he).symm), (fun h => by cases h)⟩
      simp only [he, ↓reduceIte]
      by_cases hgap : (decide (r > 0) && decide (Bcs.u16At b at_ ≤ lastEnd + 1)) = true
      · simp only [hgap, ↓reduceIte]
        intro _; refine ⟨(fun e he => (Option.some.inj he).symm), (fun h => by cases h)⟩
      simp only [hgap, Bool.false_eq_true, ↓reduceIte]
      have hBound : hasMax = true → max < key * 65536 + Bcs.u16At b at_ := by
        intro hhm
        by_cases htzero : r = 0
        · exact Nat.lt_of_lt_of_le (ht0 htzero hhm) (Nat.le_add_right _ _)
        · obtain ⟨_, _, hmaxEq⟩ := htPos (by omega)
          have hgt : lastEnd + 1 < Bcs.u16At b at_ := by
            by_cases hle : Bcs.u16At b at_ ≤ lastEnd + 1
            · have hrpos : r > 0 := by omega
              exact False.elim (hgap (by simp [hrpos, hle]))
            · omega
          have hstep : key * 65536 + lastEnd < key * 65536 + Bcs.u16At b at_ :=
            Nat.add_lt_add_left (by omega) _
          rw [hmaxEq]; exact hstep
      have ⟨hsz1, hasc1, hmax1⟩ := forIn_push_run_interval key (Bcs.u16At b at_) (Bcs.u16At b (at_ + 2))
        out hasMax max hAsc hMax hEmp hBound
      refine ⟨r + 1, m - 1, hxs, by omega, trivial, trivial, by omega, by omega, hasc1,
        (fun h => by simp at h), (fun _ => hmax1), (fun h => by omega), ?_⟩
      intro _
      exact ⟨trivial, by omega, trivial⟩)
    (fun vst mst hP => by
      obtain ⟨ret, at_, total, hasMax, max, lastEnd⟩ := vst
      obtain ⟨out, mat⟩ := mst
      obtain ⟨t, m, hnil, hsum, rfl, rfl, htotLe, houtSz, hAsc, _, hMax, _, htPos⟩ := hP
      have hm0 := range'_eq_nil_iff hnil
      have ht : t = runs := by omega
      obtain ⟨hhasMax, hle65535, hmaxEq⟩ := htPos (by omega)
      refine ⟨(fun e he => by cases he), (fun _ => ?_)⟩
      exact ⟨rfl, htotLe, houtSz, hAsc, hhasMax, by simp only; omega, hMax hhasMax⟩)

/-- Helper: `forIn` pushing `key * 65536 + u16At b (at_ + 2 * k)` over `List.range' 0 card`
when `validate`'s array-container check succeeded. -/
private theorem array_container_lockstep (b : ByteArray) (at_ key card : Nat) (hcard : 0 < card)
    (out0 : Array Nat) (hasMax0 : Bool) (max0 : Nat)
    (hAsc0 : StrictlyAscending out0)
    (hMax0 : hasMax0 = true → ∀ k (hk : k < out0.size), out0[k]'hk ≤ max0)
    (hEmpty0 : hasMax0 = false → out0.size = 0)
    (hBound : hasMax0 = true → max0 < key * 65536)
    (hStrict : ∀ k, 1 ≤ k → k < card → Bcs.u16At b (at_ + 2 * (k - 1)) < Bcs.u16At b (at_ + 2 * k)) :
    let out1 : Array Nat := forIn (m := Id) (List.range' 0 card) out0
      (fun k out => ForInStep.yield (out.push (key * 65536 + Bcs.u16At b (at_ + 2 * k))))
    out1.size = out0.size + card ∧
    StrictlyAscending out1 ∧
    (∀ j (hj : j < out1.size), out1[j]'hj ≤ key * 65536 + Bcs.u16At b (at_ + 2 * (card - 1))) := by
  exact list_forIn_inv (List.range' 0 card) out0 _
    (fun rem out =>
      ∃ t m, rem = List.range' t m ∧ t + m = card ∧
      out.size = out0.size + t ∧
      StrictlyAscending out ∧
      (t = 0 → (hasMax0 = true → ∀ j (hj : j < out.size), out[j]'hj ≤ max0) ∧
               (hasMax0 = false → out.size = 0)) ∧
      (t > 0 → ∀ j (hj : j < out.size), out[j]'hj ≤ key * 65536 + Bcs.u16At b (at_ + 2 * (t - 1))))
    (fun out =>
      out.size = out0.size + card ∧
      StrictlyAscending out ∧
      (∀ j (hj : j < out.size), out[j]'hj ≤ key * 65536 + Bcs.u16At b (at_ + 2 * (card - 1))))
    ⟨0, card, rfl, by omega, by omega, hAsc0, fun _ => ⟨hMax0, hEmpty0⟩, fun h => by omega⟩
    (fun k xs out ⟨t, m, hrem, hsum, hsz, hasc, heq, hgt⟩ => by
      obtain ⟨hmpos, hk, hxs⟩ := range'_eq_cons_iff hrem
      subst hk
      have hltAll : ∀ j (hj : j < out.size), out[j]'hj < key * 65536 + Bcs.u16At b (at_ + 2 * k) := by
        intro j hj
        by_cases ht0 : k = 0
        · obtain ⟨hm, he⟩ := heq ht0
          cases hhm : hasMax0
          · have := he hhm; omega
          · have hle := hm hhm j hj
            have hlt := hBound hhm
            omega
        · have hle := hgt (by omega) j hj
          have hst := hStrict k (by omega) (by omega)
          omega
      refine ⟨k + 1, m - 1, hxs, by omega, ?_, strictlyAscending_push hasc hltAll, fun h => by omega, ?_⟩
      · rw [Array.size_push]; omega
      · intro _ j hj
        rw [Array.size_push] at hj
        simp only [Nat.add_sub_cancel]
        by_cases hjeq : j = out.size
        · subst hjeq; simp only [Array.getElem_push_eq]; omega
        · have hj' : j < out.size := by omega
          simp only [Array.getElem_push_lt hj']
          have := hltAll j hj'
          omega)
    (fun out ⟨t, m, hnil, hsum, hsz, hasc, _, hgt⟩ => by
      have hm0 := range'_eq_nil_iff hnil
      have ht : t = card := by omega
      refine ⟨by omega, hasc, ?_⟩
      intro j hj
      have := hgt (by omega) j hj
      simpa [ht] using this)

/-- Helper: if `validate`'s inner array-container loop `[1:card]` completes without early return,
then `u16At b (at_ + 2 * k)` is strictly increasing on `0 ≤ k < card` and the final `prev`
equals `u16At b (at_ + 2 * (card - 1))`. -/
private theorem validate_array_loop_sound (b : ByteArray) (at_ card : Nat) (hcard : 0 < card) :
    let res : Option Bitmap.Info × Nat :=
      forIn (m := Id) (List.range' 1 (card - 1)) ((none : Option Bitmap.Info), Bcs.u16At b at_)
        (fun k st =>
          if Bcs.u16At b (at_ + 2 * k) ≤ st.2 then ForInStep.done (some Bitmap.bad, st.2)
          else ForInStep.yield (none, Bcs.u16At b (at_ + 2 * k)))
    (∀ e, res.1 = some e → e = Bitmap.bad) ∧
    (res.1 = none →
      res.2 = Bcs.u16At b (at_ + 2 * (card - 1)) ∧
      (∀ k, 1 ≤ k → k < card → Bcs.u16At b (at_ + 2 * (k - 1)) < Bcs.u16At b (at_ + 2 * k))) := by
  exact list_forIn_inv (List.range' 1 (card - 1)) ((none : Option Bitmap.Info), Bcs.u16At b at_) _
    (fun rem st =>
      ∃ t m, rem = List.range' t m ∧ t + m = card ∧ 1 ≤ t ∧
      st.1 = none ∧
      st.2 = Bcs.u16At b (at_ + 2 * (t - 1)) ∧
      (∀ k, 1 ≤ k → k < t → Bcs.u16At b (at_ + 2 * (k - 1)) < Bcs.u16At b (at_ + 2 * k)))
    (fun st =>
      (∀ e, st.1 = some e → e = Bitmap.bad) ∧
      (st.1 = none →
        st.2 = Bcs.u16At b (at_ + 2 * (card - 1)) ∧
        (∀ k, 1 ≤ k → k < card → Bcs.u16At b (at_ + 2 * (k - 1)) < Bcs.u16At b (at_ + 2 * k))))
    ⟨1, card - 1, rfl, by omega, Nat.le_refl 1, rfl, rfl, fun k h1 h2 => by omega⟩
    (fun k xs st ⟨t, m, hrem, hsum, ht1, hst1, hprev, hstrict⟩ => by
      obtain ⟨hmpos, hk, hxs⟩ := range'_eq_cons_iff hrem
      subst hk
      by_cases hle : Bcs.u16At b (at_ + 2 * k) ≤ st.2
      · simp only [hle, ↓reduceIte]
        exact ⟨(fun e he => (Option.some.inj he).symm), (fun h => by cases h)⟩
      · simp only [hle, ↓reduceIte]
        refine ⟨k + 1, m - 1, hxs, by omega, by omega, trivial, by simp, ?_⟩
        intro j hj1 hjt
        by_cases hjeq : j = k
        · subst hjeq; omega
        · exact hstrict j hj1 (by omega))
    (fun st ⟨t, m, hnil, hsum, ht1, hst1, hprev, hstrict⟩ => by
      have hm0 := range'_eq_nil_iff hnil
      have ht : t = card := by omega
      subst ht
      exact ⟨(fun e he => by rw [hst1] at he; cases he), (fun _ => ⟨hprev, hstrict⟩)⟩)

/-- Helper: the bitmap-container (`card > 4096`) branch of `Bitmap.validate`, defined in `Type`
so all bindings remain zeta-reducible during unification. -/
private def bitmapContainerStep (b : ByteArray) (stop desc : Nat) (i : Nat)
    (st : Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) :
    ForInStep (Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) :=
  if stop - st.2.1 < 8192 then
    ForInStep.done (some Bitmap.bad, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
  else
    let popLoop : Nat × Nat × Bool :=
      forIn (m := Id) (List.range' 0 8192) (0, 0, false) fun k p =>
        let inner : Nat × Nat × Bool :=
          forIn (m := Id) (List.range' 0 8) (p.1, p.2.1, p.2.2) fun j a =>
            if ((Bcs.u8At b (st.2.1 + k) >>> j) % 2 == 1) = true then
              ForInStep.yield (a.1 + 1, 8 * k + j, true)
            else ForInStep.yield (a.1, a.2.1, a.2.2)
        ForInStep.yield (inner.1, inner.2.1, inner.2.2)
    if (popLoop.1 != Bcs.u16At b (desc + 4 * i + 2) + 1) = true then
      ForInStep.done (some Bitmap.bad, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
    else if popLoop.2.2 = true then
      ForInStep.yield
        (none, st.2.1 + 8192, st.2.2.1 + (Bcs.u16At b (desc + 4 * i + 2) + 1), true,
         Bcs.u16At b (desc + 4 * i) * 65536 + popLoop.2.1, Bcs.u16At b (desc + 4 * i))
    else
      ForInStep.yield
        (none, st.2.1 + 8192, st.2.2.1 + (Bcs.u16At b (desc + 4 * i + 2) + 1),
         st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))

private theorem bitmapContainerStep_spec (b : ByteArray) (stop desc : Nat) (i : Nat)
    (st : Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat)
    (hcard : Bcs.u16At b (desc + 4 * i + 2) + 1 > 4096) :
    match bitmapContainerStep b stop desc i st with
    | .done s' => s'.1 = some Bitmap.bad
    | .yield s' => s'.1 = none ∧ s'.2.2.1 > Bitmap.maxCardinality := by
  unfold bitmapContainerStep
  by_cases h1 : stop - st.2.1 < 8192
  · simp only [h1, ↓reduceIte]
  simp only [h1, ↓reduceIte]
  generalize hr : (forIn (m := Id) (List.range' 0 8192) (0, 0, false) _ : Nat × Nat × Bool) = r
  by_cases h2 : (r.1 != Bcs.u16At b (desc + 4 * i + 2) + 1) = true
  · simp only [h2, ↓reduceIte]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : r.2.2 = true
  · simp only [h3, ↓reduceIte]; exact ⟨trivial, by unfold Bitmap.maxCardinality; omega⟩
  · simp only [h3, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, by unfold Bitmap.maxCardinality; omega⟩

/-- One container step of `Bitmap.validate` (defined in `Type` for exact definitional equality). -/
private def validateContainerStep (b : ByteArray) (stop : Nat) (hasRun : Bool) (runAt desc : Nat)
    (i : Nat) (st : Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) :
    ForInStep (Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) :=
  if (decide (i > 0) && decide (Bcs.u16At b (desc + 4 * i) ≤ st.2.2.2.2.2)) = true then
    ForInStep.done (some Bitmap.bad, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2)
  else if (hasRun && (Bcs.u8At b (runAt + i / 8) >>> (i % 8)) % 2 == 1) = true then
    if stop - st.2.1 < 2 then
      ForInStep.done (some Bitmap.bad, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
    else if (Bcs.u16At b st.2.1 == 0) = true then
      ForInStep.done (some Bitmap.bad, st.2.1 + 2, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
    else
      let r : Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat :=
        forIn (m := Id) (List.range' 0 (Bcs.u16At b st.2.1))
          ((none : Option Bitmap.Info), st.2.1 + 2, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, (0 : Nat))
          (fun r p =>
            if stop - p.2.1 < 4 then
              ForInStep.done (some Bitmap.bad, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
            else if Bcs.u16At b p.2.1 + Bcs.u16At b (p.2.1 + 2) > 65535 then
              ForInStep.done (some Bitmap.bad, p.2.1 + 4, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
            else if (decide (r > 0) && decide (Bcs.u16At b p.2.1 ≤ p.2.2.2.2.2 + 1)) = true then
              ForInStep.done (some Bitmap.bad, p.2.1 + 4, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
            else
              ForInStep.yield
                (none, p.2.1 + 4, p.2.2.1 + Bcs.u16At b (p.2.1 + 2) + 1, true,
                 Bcs.u16At b (desc + 4 * i) * 65536 + (Bcs.u16At b p.2.1 + Bcs.u16At b (p.2.1 + 2)),
                 Bcs.u16At b p.2.1 + Bcs.u16At b (p.2.1 + 2)))
      match r.1 with
      | some ret => ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
      | none => ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
  else if Bcs.u16At b (desc + 4 * i + 2) + 1 ≤ 4096 then
    if stop - st.2.1 < 2 * (Bcs.u16At b (desc + 4 * i + 2) + 1) then
      ForInStep.done (some Bitmap.bad, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
    else
      let r : Option Bitmap.Info × Nat :=
        forIn (m := Id) (List.range' 1 (Bcs.u16At b (desc + 4 * i + 2) + 1 - 1)) ((none : Option Bitmap.Info), Bcs.u16At b st.2.1)
          (fun k p =>
            if Bcs.u16At b (st.2.1 + 2 * k) ≤ p.2 then ForInStep.done (some Bitmap.bad, p.2)
            else ForInStep.yield (none, Bcs.u16At b (st.2.1 + 2 * k)))
      match r.1 with
      | some ret => ForInStep.done (some ret, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
      | none => ForInStep.yield
          (none, st.2.1 + 2 * (Bcs.u16At b (desc + 4 * i + 2) + 1),
           st.2.2.1 + (Bcs.u16At b (desc + 4 * i + 2) + 1), true,
           Bcs.u16At b (desc + 4 * i) * 65536 + r.2, Bcs.u16At b (desc + 4 * i))
  else
    bitmapContainerStep b stop desc i st

/-- One container step of `Bitmap.members` (defined in `Type` for exact definitional equality). -/
private def membersContainerStep (b : ByteArray) (hasRun : Bool) (runAt desc : Nat)
    (i : Nat) (st : Array Nat × Nat) : ForInStep (Array Nat × Nat) :=
  if (hasRun && (Bcs.u8At b (runAt + i / 8) >>> (i % 8)) % 2 == 1) = true then
    ForInStep.yield
      (forIn (m := Id) (List.range' 0 (Bcs.u16At b st.2)) (st.1, st.2 + 2)
        (fun _ p =>
          ForInStep.yield
            (forIn (m := Id) (List.range' (Bcs.u16At b p.2) (Bcs.u16At b (p.2 + 2) + 1)) p.1
              (fun v o => ForInStep.yield (o.push (Bcs.u16At b (desc + 4 * i) * 65536 + v))),
             p.2 + 4)))
  else
    ForInStep.yield
      (forIn (m := Id) (List.range' 0 (Bcs.u16At b (desc + 4 * i + 2) + 1)) st.1
        (fun k o => ForInStep.yield (o.push (Bcs.u16At b (desc + 4 * i) * 65536 + Bcs.u16At b (st.2 + 2 * k)))),
       st.2 + 2 * (Bcs.u16At b (desc + 4 * i + 2) + 1))

/-- Unified lockstep proof for the outer container loop of `Bitmap.validate` and `Bitmap.members`,
covering BOTH cookie `12346` (`hasRun = false`) and cookie `12347` (`hasRun = true`), with
array containers, run containers, and bitmap containers (which always exceed `maxCardinality = 150`). -/
private theorem bitmap_containers_lockstep
    (b : ByteArray) (stop size : Nat) (hasRun : Bool) (runAt desc at0 : Nat) :
    let vloop : Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat :=
      forIn (m := Id) (List.range' 0 size)
        ((none : Option Bitmap.Info), at0, (0 : Nat), false, (0 : Nat), (0 : Nat))
        (validateContainerStep b stop hasRun runAt desc)
    let mloop : Array Nat × Nat :=
      forIn (m := Id) (List.range' 0 size) ((#[] : Array Nat), at0)
        (membersContainerStep b hasRun runAt desc)
    let info := match vloop.1 with
      | some r => r
      | none => if vloop.2.2.1 > Bitmap.maxCardinality then Bitmap.bad
                else ⟨true, vloop.2.2.1, vloop.2.2.2.1, vloop.2.2.2.2.1⟩
    info.ok = true →
      info.card ≤ Bitmap.maxCardinality ∧
      mloop.1.size = info.card ∧
      StrictlyAscending mloop.1 ∧
      mloop.1.toList.Nodup ∧
      (info.card > 0 → info.hasMax = true) ∧
      (∀ k (hk : k < mloop.1.size), mloop.1[k]'hk ≤ info.max) := by
  exact list_forIn_lockstep (List.range' 0 size)
    ((none : Option Bitmap.Info), at0, (0 : Nat), false, (0 : Nat), (0 : Nat))
    ((#[] : Array Nat), at0)
    (validateContainerStep b stop hasRun runAt desc)
    (membersContainerStep b hasRun runAt desc)
    (fun rem vst mst =>
      let (ret, at_, total, hasMax, max, lastKey) := vst
      let (out, mat) := mst
      ∃ t m, rem = List.range' t m ∧ t + m = size ∧
      ret = none ∧
      (total ≤ Bitmap.maxCardinality →
        at_ = mat ∧
        out.size = total ∧
        StrictlyAscending out ∧
        (total > 0 → hasMax = true) ∧
        (t = 0 → hasMax = false) ∧
        (hasMax = false → out.size = 0) ∧
        (hasMax = true → ∀ k (hk : k < out.size), out[k]'hk ≤ max) ∧
        (t > 0 → hasMax = true ∧ max < (lastKey + 1) * 65536)))
    (fun vst mst =>
      let (ret, _, total, hasMax, max, _) := vst
      let (out, _) := mst
      let info := match ret with
        | some r => r
        | none => if total > Bitmap.maxCardinality then Bitmap.bad else ⟨true, total, hasMax, max⟩
      info.ok = true →
        info.card ≤ Bitmap.maxCardinality ∧
        out.size = info.card ∧
        StrictlyAscending out ∧
        out.toList.Nodup ∧
        (info.card > 0 → info.hasMax = true) ∧
        (∀ k (hk : k < out.size), out[k]'hk ≤ info.max))
    ⟨0, size, rfl, by omega, rfl, fun _ => ⟨rfl, rfl, fun i j _ hj => by simp at hj,
      fun h => by omega, fun _ => rfl, fun _ => rfl, fun h => by simp at h, fun h => by omega⟩⟩
    (fun i xs vst mst hP => by
      obtain ⟨ret, at_, total, hasMax, max, lastKey⟩ := vst
      obtain ⟨out, mat⟩ := mst
      obtain ⟨t, m, hrem, hsum, rfl, hinv⟩ := hP
      obtain ⟨hmpos, hi, hxs⟩ := range'_eq_cons_iff hrem
      subst hi
      unfold validateContainerStep membersContainerStep
      by_cases hkey : (decide (i > 0) && decide (Bcs.u16At b (desc + 4 * i) ≤ lastKey)) = true
      · simp only [hkey, ↓reduceIte]
        intro _ hbad; simp [Bitmap.bad] at hbad
      simp only [hkey, Bool.false_eq_true, ↓reduceIte]
      let key := Bcs.u16At b (desc + 4 * i)
      let card := Bcs.u16At b (desc + 4 * i + 2) + 1
      by_cases hrun : (hasRun && (Bcs.u8At b (runAt + i / 8) >>> (i % 8)) % 2 == 1) = true
      · simp only [hrun, ↓reduceIte]
        by_cases hlt2 : stop - at_ < 2
        · simp only [hlt2, ↓reduceIte]
          intro _ hbad; simp [Bitmap.bad] at hbad
        simp only [hlt2, ↓reduceIte]
        by_cases hruns0 : (Bcs.u16At b at_ == 0) = true
        · simp only [hruns0, ↓reduceIte]
          intro _ hbad; simp [Bitmap.bad] at hbad
        simp only [hruns0, Bool.false_eq_true, ↓reduceIte]
        have hrunsPos : 0 < Bcs.u16At b at_ := by
          simp only [beq_iff_eq] at hruns0; omega
        by_cases htotNow : total ≤ Bitmap.maxCardinality
        · obtain ⟨hat, houtSz, houtAsc, _, ht0False, houtEmpty, houtMax, hPrevKey⟩ := hinv htotNow
          subst hat
          have hPrevLt : hasMax = true → max < key * 65536 := by
            intro hhm
            by_cases ht0 : i = 0
            · have := ht0False ht0; rw [this] at hhm; cases hhm
            · obtain ⟨_, hlt⟩ := hPrevKey (by omega)
              have hkeyGt : lastKey < key := by
                by_cases hle : key ≤ lastKey
                · have hipos : i > 0 := by omega
                  exact False.elim (hkey (by simp [key, hipos, hle]))
                · omega
              exact Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_right 65536 hkeyGt)
          have hRunLock := run_container_lockstep b stop key (Bcs.u16At b at_) hrunsPos
            (at_ + 2) total max hasMax out houtSz houtAsc houtMax houtEmpty hPrevLt
          dsimp only at hRunLock
          generalize hvr : (forIn (m := Id) (List.range' 0 (Bcs.u16At b at_))
            ((none : Option Bitmap.Info), at_ + 2, total, hasMax, max, (0 : Nat)) _ :
            Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) = vr at hRunLock ⊢
          generalize hmr : (forIn (m := Id) (List.range' 0 (Bcs.u16At b at_))
            (out, at_ + 2) _ : Array Nat × Nat) = mr at hRunLock ⊢
          cases hvr1 : vr.1 with
          | some errInfo =>
            simp only
            have herr := hRunLock.1 errInfo hvr1
            subst herr
            intro _ hbad; simp [Bitmap.bad] at hbad
          | none =>
            simp only
            obtain ⟨hatEq, _, hmrSz, hmrAsc, hhasMax', hmaxLt, hmrMax⟩ := hRunLock.2 hvr1
            refine ⟨i + 1, m - 1, hxs, by omega, trivial, ?_⟩
            intro _
            refine ⟨hatEq, hmrSz, hmrAsc, (fun _ => hhasMax'), (fun h => by omega),
              (fun h => by rw [hhasMax'] at h; cases h), (fun _ => hmrMax), (fun _ => ⟨hhasMax', hmaxLt⟩)⟩
        · have hRunMono := list_forIn_inv (List.range' 0 (Bcs.u16At b at_))
            ((none : Option Bitmap.Info), at_ + 2, total, hasMax, max, (0 : Nat))
            (fun r p =>
              if stop - p.2.1 < 4 then
                ForInStep.done (some Bitmap.bad, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
              else if Bcs.u16At b p.2.1 + Bcs.u16At b (p.2.1 + 2) > 65535 then
                ForInStep.done (some Bitmap.bad, p.2.1 + 4, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
              else if (decide (r > 0) && decide (Bcs.u16At b p.2.1 ≤ p.2.2.2.2.2 + 1)) = true then
                ForInStep.done (some Bitmap.bad, p.2.1 + 4, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
              else
                ForInStep.yield
                  (none, p.2.1 + 4, p.2.2.1 + Bcs.u16At b (p.2.1 + 2) + 1, true,
                   key * 65536 + (Bcs.u16At b p.2.1 + Bcs.u16At b (p.2.1 + 2)),
                   Bcs.u16At b p.2.1 + Bcs.u16At b (p.2.1 + 2)))
            (fun _ st => st.1 = none ∧ total ≤ st.2.2.1)
            (fun st => (∀ e, st.1 = some e → e = Bitmap.bad) ∧ (st.1 = none → total ≤ st.2.2.1))
            ⟨rfl, Nat.le_refl _⟩
            (fun r _ p ⟨hp1, hpTot⟩ => by
              obtain ⟨_, pat, ptot, phm, pmax, ple⟩ := p
              by_cases h1 : stop - pat < 4
              · simp only [h1, ↓reduceIte]; exact ⟨(fun e he => (Option.some.inj he).symm), (fun h => by cases h)⟩
              simp only [h1, ↓reduceIte]
              by_cases h2 : Bcs.u16At b pat + Bcs.u16At b (pat + 2) > 65535
              · simp only [h2, ↓reduceIte]; exact ⟨(fun e he => (Option.some.inj he).symm), (fun h => by cases h)⟩
              simp only [h2, ↓reduceIte]
              by_cases h3 : (decide (r > 0) && decide (Bcs.u16At b pat ≤ ple + 1)) = true
              · simp only [h3, ↓reduceIte]; exact ⟨(fun e he => (Option.some.inj he).symm), (fun h => by cases h)⟩
              simp only [h3, Bool.false_eq_true, ↓reduceIte]
              dsimp only at hpTot
              exact ⟨trivial, by omega⟩)
            (fun p ⟨hp1, hpTot⟩ => ⟨(fun e he => by rw [hp1] at he; cases he), (fun _ => hpTot)⟩)
          generalize hvr : (forIn (m := Id) (List.range' 0 (Bcs.u16At b at_))
            ((none : Option Bitmap.Info), at_ + 2, total, hasMax, max, (0 : Nat)) _ :
            Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) = vr at hRunMono ⊢
          cases hvr1 : vr.1 with
          | some errInfo =>
            simp only
            have herr := hRunMono.1 errInfo hvr1
            subst herr
            intro _ hbad; simp [Bitmap.bad] at hbad
          | none =>
            simp only
            have hle := hRunMono.2 hvr1
            refine ⟨i + 1, m - 1, hxs, by omega, trivial, fun hleMax => by omega⟩
      · simp only [hrun, Bool.false_eq_true, ↓reduceIte]
        by_cases hcard : card ≤ 4096
        · simp only [card, hcard, ↓reduceIte]
          by_cases hshort : stop - at_ < 2 * card
          · simp only [card, hshort, ↓reduceIte]
            intro _ hbad; simp [Bitmap.bad] at hbad
          simp only [card, hshort, ↓reduceIte]
          have hArrLoop := validate_array_loop_sound b at_ card (by omega)
          dsimp only at hArrLoop
          generalize hr : (forIn (m := Id) (List.range' 1 (card - 1)) ((none : Option Bitmap.Info), Bcs.u16At b at_) _ :
            Option Bitmap.Info × Nat) = r at hArrLoop ⊢
          cases hr1 : r.1 with
          | some errInfo =>
            simp only
            have herr := hArrLoop.1 errInfo hr1
            subst herr
            intro _ hbad; simp [Bitmap.bad] at hbad
          | none =>
            simp only
            refine ⟨i + 1, m - 1, hxs, by omega, trivial, ?_⟩
            intro htot'
            have htot : total ≤ Bitmap.maxCardinality := by omega
            obtain ⟨hat, houtSz, houtAsc, _, ht0False, houtEmpty, houtMax, hPrevKey⟩ := hinv htot
            subst hat
            obtain ⟨hr2, hStrict⟩ := hArrLoop.2 hr1
            have hBound : hasMax = true → max < key * 65536 := by
              intro hhm
              by_cases ht0 : i = 0
              · have := ht0False ht0; rw [this] at hhm; cases hhm
              · obtain ⟨_, hlt⟩ := hPrevKey (by omega)
                have hkeyGt : lastKey < key := by
                  by_cases hle : key ≤ lastKey
                  · have hipos : i > 0 := by omega
                    exact False.elim (hkey (by simp [key, hipos, hle]))
                  · omega
                exact Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_right 65536 hkeyGt)
            have ⟨hsz1, hasc1, hmax1⟩ := array_container_lockstep b at_ key card (by omega)
              out hasMax max houtAsc houtMax houtEmpty hBound hStrict
            dsimp only [key, card] at hsz1 hasc1 hmax1
            refine ⟨rfl, by omega, hasc1, (fun _ => trivial), (fun h => by omega), (fun h => by simp at h), ?_, ?_⟩
            · intro _ k hk
              rw [hr2]; exact hmax1 k hk
            · intro _
              refine ⟨trivial, ?_⟩
              have hu16 := u16At_lt_65536 b (at_ + 2 * (card - 1))
              rw [hr2]; omega
        · simp only [card, hcard, ↓reduceIte]
          have hbm := bitmapContainerStep_spec b stop desc i (none, at_, total, hasMax, max, lastKey) (by omega)
          cases hbs : bitmapContainerStep b stop desc i (none, at_, total, hasMax, max, lastKey) with
          | done s' =>
            rw [hbs] at hbm
            intro _ hinfoOk
            simp [hbm, Bitmap.bad] at hinfoOk
          | yield s' =>
            rw [hbs] at hbm
            obtain ⟨hs1, hsTot⟩ := hbm
            refine ⟨i + 1, m - 1, hxs, by omega, hs1, fun hleMax => absurd hleMax (Nat.not_le.mpr hsTot)⟩)
    (fun vst mst hP => by
      obtain ⟨ret, at_, total, hasMax, max, lastKey⟩ := vst
      obtain ⟨out, mat⟩ := mst
      obtain ⟨t, m, hnil, hsum, rfl, hinv⟩ := hP
      intro hinfoOk
      by_cases hgt : total > Bitmap.maxCardinality
      · simp [hgt, Bitmap.bad] at hinfoOk
      · simp only [hgt, ↓reduceIte] at hinfoOk ⊢
        have htot : total ≤ Bitmap.maxCardinality := Nat.not_lt.mp hgt
        obtain ⟨_, houtSz, houtAsc, hHasMax, _, houtEmpty, houtMax, _⟩ := hinv htot
        refine ⟨htot, houtSz, houtAsc, strictlyAscending_nodup houtAsc, hHasMax, ?_⟩
        intro k hk
        cases hhm : hasMax
        · have := houtEmpty hhm; omega
        · exact houtMax hhm k hk)

private def validateDoStep (b : ByteArray) (stop : Nat) (hasRun : Bool) (runAt desc : Nat)
    (i : Nat) (st : Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) :
    ForInStep (Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) :=
  if (decide (i > 0) && decide (Bcs.u16At b (desc + 4 * i) ≤ st.2.2.2.2.2)) = true then
    ForInStep.done (some Bitmap.bad, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2)
  else if (hasRun && (Bcs.u8At b (runAt + i / 8) >>> (i % 8)) % 2 == 1) = true then
    if stop - st.2.1 < 2 then
      ForInStep.done (some Bitmap.bad, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
    else if (Bcs.u16At b st.2.1 == 0) = true then
      ForInStep.done (some Bitmap.bad, st.2.1 + 2, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
    else
      let r := forIn (m := Id) (List.range' 0 (Bcs.u16At b st.2.1))
        ((none : Option Bitmap.Info), st.2.1 + 2, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, (0 : Nat))
        (fun r p =>
          if stop - p.2.1 < 4 then
            ForInStep.done (some Bitmap.bad, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
          else if Bcs.u16At b p.2.1 + Bcs.u16At b (p.2.1 + 2) > 65535 then
            ForInStep.done (some Bitmap.bad, p.2.1 + 4, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
          else if (decide (r > 0) && decide (Bcs.u16At b p.2.1 ≤ p.2.2.2.2.2 + 1)) = true then
            ForInStep.done (some Bitmap.bad, p.2.1 + 4, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)
          else
            ForInStep.yield
              (none, p.2.1 + 4, p.2.2.1 + Bcs.u16At b (p.2.1 + 2) + 1, true,
               Bcs.u16At b (desc + 4 * i) * 65536 + (Bcs.u16At b p.2.1 + Bcs.u16At b (p.2.1 + 2)),
               Bcs.u16At b p.2.1 + Bcs.u16At b (p.2.1 + 2)))
      Break.runK.match_1 (fun _ => Id _) r.1
        (fun ret => ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, Bcs.u16At b (desc + 4 * i)))
        (fun _ => ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, Bcs.u16At b (desc + 4 * i)))
  else if Bcs.u16At b (desc + 4 * i + 2) + 1 ≤ 4096 then
    if stop - st.2.1 < 2 * (Bcs.u16At b (desc + 4 * i + 2) + 1) then
      ForInStep.done (some Bitmap.bad, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i))
    else
      let r := forIn (m := Id) (List.range' 1 (Bcs.u16At b (desc + 4 * i + 2) + 1 - 1))
        ((none : Option Bitmap.Info), Bcs.u16At b st.2.1)
        (fun k p =>
          if Bcs.u16At b (st.2.1 + 2 * k) ≤ p.2 then ForInStep.done (some Bitmap.bad, p.2)
          else ForInStep.yield (none, Bcs.u16At b (st.2.1 + 2 * k)))
      Break.runK.match_1 (fun _ => Id _) r.1
        (fun ret => ForInStep.done (some ret, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, Bcs.u16At b (desc + 4 * i)))
        (fun _ => ForInStep.yield
          (none, st.2.1 + 2 * (Bcs.u16At b (desc + 4 * i + 2) + 1),
           st.2.2.1 + (Bcs.u16At b (desc + 4 * i + 2) + 1), true,
           Bcs.u16At b (desc + 4 * i) * 65536 + r.2, Bcs.u16At b (desc + 4 * i)))
  else
    bitmapContainerStep b stop desc i st

private theorem validate_loop_congr (b : ByteArray) (stop size : Nat) (hasRun : Bool)
    (runAt desc at0 : Nat) :
    forIn (m := Id) (List.range' 0 size)
      ((none : Option Bitmap.Info), at0, (0 : Nat), false, (0 : Nat), (0 : Nat))
      (validateContainerStep b stop hasRun runAt desc) =
    forIn (m := Id) (List.range' 0 size)
      ((none : Option Bitmap.Info), at0, (0 : Nat), false, (0 : Nat), (0 : Nat))
      (fun i st => validateDoStep b stop hasRun runAt desc i st) := by
  apply list_forIn_congr
  intro i st
  unfold validateContainerStep validateDoStep
  by_cases h1 : (decide (i > 0) && decide (Bcs.u16At b (desc + 4 * i) ≤ st.2.2.2.2.2)) = true
  · simp only [h1, ↓reduceIte]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (hasRun && (Bcs.u8At b (runAt + i / 8) >>> (i % 8)) % 2 == 1) = true
  · simp only [h2, ↓reduceIte]
    by_cases h3 : stop - st.2.1 < 2
    · simp only [h3, ↓reduceIte]
    simp only [h3, ↓reduceIte]
    by_cases h4 : (Bcs.u16At b st.2.1 == 0) = true
    · simp only [h4, ↓reduceIte]
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    cases (forIn (m := Id) (List.range' 0 (Bcs.u16At b st.2.1))
      ((none : Option Bitmap.Info), st.2.1 + 2, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, (0 : Nat)) _ :
      Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat).1 <;> rfl
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : Bcs.u16At b (desc + 4 * i + 2) + 1 ≤ 4096
  · simp only [h3, ↓reduceIte]
    by_cases h4 : stop - st.2.1 < 2 * (Bcs.u16At b (desc + 4 * i + 2) + 1)
    · simp only [h4, ↓reduceIte]
    simp only [h4, ↓reduceIte]
    cases (forIn (m := Id) (List.range' 1 (Bcs.u16At b (desc + 4 * i + 2) + 1 - 1))
      ((none : Option Bitmap.Info), Bcs.u16At b st.2.1) _ : Option Bitmap.Info × Nat).1 <;> rfl
  simp only [h3, ↓reduceIte]

/-- **Main Roaring Bitmap Soundness Theorem (`Bitmap.validate` + `Bitmap.members`).**
Whenever `Bitmap.validate b start stop` accepts (`info.ok = true`), for BOTH cookie `12346`
and cookie `12347` (array and run containers):
1. `info.card ≤ Bitmap.maxCardinality` (`≤ 150`);
2. `(Bitmap.members b start).size = info.card` (exact cardinality agreement);
3. `StrictlyAscending (Bitmap.members b start)` (and therefore **duplicate-free**, `Nodup`,
   guaranteeing no validator index can ever be counted twice in `Sui.certify`!);
4. Every decoded member `m` satisfies `m ≤ info.max`, and if `info.card > 0` then `info.hasMax = true`. -/
theorem bitmap_validate_ok_members_sound (b : ByteArray) (start stop : Nat)
    (hok : (Bitmap.validate b start stop).ok = true) :
    let info := Bitmap.validate b start stop
    let ms := Bitmap.members b start
    info.card ≤ Bitmap.maxCardinality ∧
    ms.size = info.card ∧
    StrictlyAscending ms ∧
    ms.toList.Nodup ∧
    (info.card > 0 → info.hasMax = true) ∧
    (∀ k (hk : k < ms.size), ms[k]'hk ≤ info.max) := by
  unfold Bitmap.validate at hok ⊢
  unfold Bitmap.members
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    range_zero_size, range_one_size, range_interval_size] at hok ⊢
  by_cases hlt4 : stop - start < 4
  · simp [hlt4, Bitmap.bad] at hok
  simp only [hlt4, ↓reduceIte] at hok ⊢
  by_cases hc1 : (Bcs.u32At b start == 12346) = true
  · simp only [hc1, ↓reduceIte] at hok ⊢
    by_cases hlt4b : stop - (start + 4) < 4
    · simp [hlt4b, Bitmap.bad] at hok
    simp only [hlt4b, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    let size := Bcs.u32At b (start + 4)
    let desc := start + 4 + 4
    by_cases hsz : size > 65536
    · simp [size, hsz, Bitmap.bad] at hok
    simp only [size, hsz, ↓reduceIte] at hok ⊢
    by_cases hdesc : stop - desc < size * 4
    · simp [desc, size, hdesc, Bitmap.bad] at hok
    simp only [desc, size, hdesc, ↓reduceIte] at hok ⊢
    by_cases hoff : stop - (desc + size * 4) < size * 4
    · simp [desc, size, hoff, Bitmap.bad] at hok
    simp only [desc, size, hoff, ↓reduceIte] at hok ⊢
    have hlock := bitmap_containers_lockstep b stop size false desc desc (desc + size * 4 + size * 4)
    dsimp only at hlock
    have hcongr := validate_loop_congr b stop size false desc desc (desc + size * 4 + size * 4)
    dsimp only [validateDoStep, bitmapContainerStep, size, desc] at hcongr
    rw [← hcongr] at hok ⊢
    generalize hvl : (forIn (m := Id) (List.range' 0 size)
      ((none : Option Bitmap.Info), desc + size * 4 + size * 4, (0 : Nat), false, (0 : Nat), (0 : Nat))
      (validateContainerStep b stop false desc desc) :
      Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) = vl at hlock hok ⊢
    cases hvl1 : vl.1 <;> (rw [hvl1] at hlock hok; exact hlock hok)
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hc2 : (Bcs.u32At b start % 65536 == 12347) = true
    · simp only [hc2, ↓reduceIte] at hok ⊢
      let size := Bcs.u32At b start / 65536 + 1
      let runAt := start + 4
      let runBytes := (size + 7) / 8
      by_cases hrunb : stop - runAt < runBytes
      · simp [size, runAt, runBytes, hrunb, Bitmap.bad] at hok
      simp only [size, runAt, runBytes, hrunb, ↓reduceIte] at hok ⊢
      let desc := runAt + runBytes
      by_cases hsz : size > 65536
      · simp [size, hsz, Bitmap.bad] at hok
      simp only [size, hsz, ↓reduceIte] at hok ⊢
      by_cases hdesc : stop - desc < size * 4
      · simp [desc, runAt, runBytes, size, hdesc, Bitmap.bad] at hok
      simp only [desc, runAt, runBytes, size, hdesc, ↓reduceIte] at hok ⊢
      by_cases hasOff : size ≥ 4
      · simp only [size, hasOff, decide_true, ↓reduceIte] at hok ⊢
        by_cases hoff : stop - (desc + size * 4) < size * 4
        · simp [desc, runAt, runBytes, size, hoff, Bitmap.bad] at hok
        simp only [desc, runAt, runBytes, size, hoff, ↓reduceIte] at hok ⊢
        have hlock := bitmap_containers_lockstep b stop size true runAt desc (desc + size * 4 + size * 4)
        dsimp only at hlock
        have hcongr := validate_loop_congr b stop size true runAt desc (desc + size * 4 + size * 4)
        dsimp only [validateDoStep, bitmapContainerStep, desc, runAt, runBytes, size] at hcongr
        rw [← hcongr] at hok ⊢
        generalize hvl : (forIn (m := Id) (List.range' 0 size)
          ((none : Option Bitmap.Info), desc + size * 4 + size * 4, (0 : Nat), false, (0 : Nat), (0 : Nat))
          (validateContainerStep b stop true runAt desc) :
          Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) = vl at hlock hok ⊢
        cases hvl1 : vl.1 <;> (rw [hvl1] at hlock hok; exact hlock hok)
      · simp only [size, hasOff, decide_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hlock := bitmap_containers_lockstep b stop size true runAt desc (desc + size * 4)
        dsimp only at hlock
        have hcongr := validate_loop_congr b stop size true runAt desc (desc + size * 4)
        dsimp only [validateDoStep, bitmapContainerStep, desc, runAt, runBytes, size] at hcongr
        rw [← hcongr] at hok ⊢
        generalize hvl : (forIn (m := Id) (List.range' 0 size)
          ((none : Option Bitmap.Info), desc + size * 4, (0 : Nat), false, (0 : Nat), (0 : Nat))
          (validateContainerStep b stop true runAt desc) :
          Option Bitmap.Info × Nat × Nat × Bool × Nat × Nat) = vl at hlock hok ⊢
        cases hvl1 : vl.1 <;> (rw [hvl1] at hlock hok; exact hlock hok)
    · simp [hc2, Bitmap.bad] at hok

/-- Corollary: `Bitmap.validate` never accepts a bitmap with cardinality `> Bitmap.maxCardinality` (`150`). -/
theorem bitmap_validate_ok_card_le_max (b : ByteArray) (start stop : Nat)
    (hok : (Bitmap.validate b start stop).ok = true) :
    (Bitmap.validate b start stop).card ≤ Bitmap.maxCardinality :=
  (bitmap_validate_ok_members_sound b start stop hok).1

/-- Corollary: every validated bitmap decodes via `Bitmap.members` into a duplicate-free array
of size at most `150`. -/
theorem bitmap_validate_ok_members_nodup (b : ByteArray) (start stop : Nat)
    (hok : (Bitmap.validate b start stop).ok = true) :
    (Bitmap.members b start).toList.Nodup ∧ (Bitmap.members b start).size ≤ Bitmap.maxCardinality := by
  have h := bitmap_validate_ok_members_sound b start stop hok
  exact ⟨h.2.2.2.1, by omega⟩

-- ============================================================================
-- Section 3: Committee Ordering (`bytesLess`), `Committee.new`, & Genesis/Summary
-- ============================================================================

/-- Exact characterization of `bytesLess a c = true`: either there is a first differing index
`i < min a.size c.size` with `a[i]! < c[i]!`, or `a` is a proper prefix of `c`. -/
theorem bytesLess_iff (a c : ByteArray) :
    bytesLess a c = true ↔
      (∃ i, i < min a.size c.size ∧ (∀ j < i, a[j]! = c[j]!) ∧ a[i]! < c[i]!) ∨
      ((∀ j < min a.size c.size, a[j]! = c[j]!) ∧ a.size < c.size) := by
  unfold bytesLess
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  have hmin : (if a.size < c.size then a.size else c.size) = min a.size c.size := by
    simp only [Nat.min_def]
    split <;> split <;> omega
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
      (match st.1 with | some r => r | none => decide (a.size < c.size)) = true ↔
        (∃ i, i < n ∧ (∀ j < i, a[j]! = c[j]!) ∧ a[i]! < c[i]!) ∨
        ((∀ j < n, a[j]! = c[j]!) ∧ a.size < c.size))
    ⟨0, n, rfl, by omega, rfl, fun j hj => by omega⟩
    (fun i xs st ⟨t, m, hrem, hsum, _, heq⟩ => by
      obtain ⟨hmpos, hi, hxs⟩ := range'_eq_cons_iff hrem
      subst hi
      by_cases hlt : a[i]! < c[i]!
      · simp only [hlt, ↓reduceIte]
        constructor
        · intro _; exact Or.inl ⟨i, by omega, heq, hlt⟩
        · intro _; trivial
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : a[i]! > c[i]!
        · simp only [hgt, ↓reduceIte]
          constructor
          · intro h; simp at h
          · intro h
            rcases h with ⟨k, hk, hkeq, hklt⟩ | ⟨hall, _⟩
            · by_cases hkt : k < i
              · have := heq k hkt; rw [this] at hklt; exact absurd hklt (UInt8.lt_irrefl _)
              · by_cases hkteq : k = i
                · subst hkteq; exact absurd hklt hlt
                · have := hkeq i (by omega)
                  rw [this] at hgt
                  exact absurd hgt (UInt8.lt_irrefl _)
            · have := hall i (by omega)
              rw [this] at hgt
              exact absurd hgt (UInt8.lt_irrefl _)
        · simp only [hgt, ↓reduceIte]
          have heqt : a[i]! = c[i]! := by
            apply UInt8.eq_of_toBitVec_eq
            apply BitVec.eq_of_toNat_eq
            have h1 : ¬ a[i]!.toBitVec.toNat < c[i]!.toBitVec.toNat := hlt
            have h2 : ¬ c[i]!.toBitVec.toNat < a[i]!.toBitVec.toNat := hgt
            omega
          refine ⟨i + 1, m - 1, hxs, by omega, trivial, ?_⟩
          intro j hj
          by_cases hjt : j < i
          · exact heq j hjt
          · have : j = i := by omega
            subst this; exact heqt)
    (fun st ⟨t, m, hnil, hsum, hnone, heq⟩ => by
      have hm0 := range'_eq_nil_iff hnil
      have ht : t = n := by omega
      subst ht
      rw [hnone]
      simp only [decide_eq_true_eq]
      constructor
      · intro hlt; exact Or.inr ⟨heq, hlt⟩
      · intro h
        rcases h with ⟨k, hk, _, hklt⟩ | ⟨_, hlt⟩
        · have := heq k hk; rw [this] at hklt; exact absurd hklt (UInt8.lt_irrefl _)
        · exact hlt)
  dsimp only [n] at hinv
  generalize hloop : (forIn (m := Id) (List.range' 0 (min a.size c.size)) ((none : Option Bool), ()) _ :
    Option Bool × Unit) = r at hinv ⊢
  cases hr1 : r.1 <;> (rw [hr1] at hinv; exact hinv)

/-- `bytesLess` is irreflexive. -/
theorem bytesLess_irrefl (a : ByteArray) : bytesLess a a = false := by
  cases h : bytesLess a a
  · rfl
  · exfalso
    rw [bytesLess_iff] at h
    rcases h with ⟨i, _, _, hlt⟩ | ⟨_, hlt⟩
    · exact UInt8.lt_irrefl _ hlt
    · exact Nat.lt_irrefl _ hlt

/-- `bytesLess` is asymmetric (`a < b → ¬(b < a)`). -/
theorem bytesLess_asymm {a c : ByteArray} (h : bytesLess a c = true) :
    bytesLess c a = false := by
  cases h2 : bytesLess c a
  · rfl
  · exfalso
    rw [bytesLess_iff] at h h2
    rcases h with ⟨i, hi, heq1, hlt1⟩ | ⟨hall1, hsz1⟩
    · rcases h2 with ⟨j, hj, heq2, hlt2⟩ | ⟨hall2, _⟩
      · by_cases hij : i < j
        · have := heq2 i hij; rw [this] at hlt1; exact UInt8.lt_irrefl _ hlt1
        · by_cases hji : j < i
          · have := heq1 j hji; rw [this] at hlt2; exact UInt8.lt_irrefl _ hlt2
          · have : i = j := by omega
            subst this
            exact Nat.lt_asymm hlt1 hlt2
      · have := hall2 i (by omega); rw [this] at hlt1; exact UInt8.lt_irrefl _ hlt1
    · rcases h2 with ⟨j, hj, _, hlt2⟩ | ⟨_, hsz2⟩
      · have := hall1 j (by omega); rw [this] at hlt2; exact UInt8.lt_irrefl _ hlt2
      · omega

/-- `bytesLess` is transitive (`a < b ∧ b < c → a < c`). -/
theorem bytesLess_trans {a b c : ByteArray}
    (hab : bytesLess a b = true) (hbc : bytesLess b c = true) :
    bytesLess a c = true := by
  rw [bytesLess_iff] at hab hbc ⊢
  rcases hab with ⟨i, hi, heq1, hlt1⟩ | ⟨hall1, hsz1⟩
  · rcases hbc with ⟨j, hj, heq2, hlt2⟩ | ⟨hall2, hsz2⟩
    · by_cases hij : i < j
      · left
        refine ⟨i, by omega, ?_, ?_⟩
        · intro k hk; rw [heq1 k hk, heq2 k (by omega)]
        · rw [← heq2 i hij]; exact hlt1
      · by_cases hji : j < i
        · left
          refine ⟨j, by omega, ?_, ?_⟩
          · intro k hk; rw [heq1 k (by omega), heq2 k hk]
          · rw [heq1 j hji]; exact hlt2
        · have : i = j := by omega
          subst this
          left
          refine ⟨i, by omega, ?_, ?_⟩
          · intro k hk; rw [heq1 k hk, heq2 k hk]
          · exact Nat.lt_trans hlt1 hlt2
    · left
      refine ⟨i, by omega, ?_, ?_⟩
      · intro k hk; rw [heq1 k hk, hall2 k (by omega)]
      · rw [← hall2 i (by omega)]; exact hlt1
  · rcases hbc with ⟨j, hj, heq2, hlt2⟩ | ⟨hall2, hsz2⟩
    · by_cases hja : j < a.size
      · left
        refine ⟨j, by omega, ?_, ?_⟩
        · intro k hk; rw [hall1 k (by omega), heq2 k hk]
        · rw [hall1 j (by omega)]; exact hlt2
      · right
        refine ⟨?_, by omega⟩
        intro k hk
        rw [hall1 k (by omega), heq2 k (by omega)]
    · right
      refine ⟨?_, by omega⟩
      intro k hk
      rw [hall1 k (by omega), hall2 k (by omega)]

/-- `bytesLess` is trichotomous: any two distinct `ByteArray`s are strictly comparable. -/
theorem bytesLess_trichotomy (a c : ByteArray) :
    bytesLess a c = true ∨ a = c ∨ bytesLess c a = true := by
  by_cases h1 : bytesLess a c = true
  · exact Or.inl h1
  by_cases h2 : bytesLess c a = true
  · exact Or.inr (Or.inr h2)
  right; left
  have hDiff : ∀ n, n ≤ min a.size c.size → ∀ j < n, a[j]! = c[j]! := by
    intro n
    induction n with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      by_cases hjk : j < k
      · exact ih (by omega) j hjk
      · have hjeq : j = k := by omega
        subst hjeq
        have hprev : ∀ i < j, a[i]! = c[i]! := ih (by omega)
        by_cases hlt : a[j]! < c[j]!
        · exact False.elim (h1 ((bytesLess_iff a c).mpr (Or.inl ⟨j, by omega, hprev, hlt⟩)))
        · by_cases hgt : c[j]! < a[j]!
          · exact False.elim (h2 ((bytesLess_iff c a).mpr (Or.inl ⟨j, by omega, fun i hi => (hprev i hi).symm, hgt⟩)))
          · apply UInt8.eq_of_toBitVec_eq
            apply BitVec.eq_of_toNat_eq
            have hn1 : ¬ a[j]!.toNat < c[j]!.toNat := hlt
            have hn2 : ¬ c[j]!.toNat < a[j]!.toNat := hgt
            change a[j]!.toNat = c[j]!.toNat
            omega
  have hall : ∀ j < min a.size c.size, a[j]! = c[j]! := hDiff (min a.size c.size) (Nat.le_refl _)
  have hsz : a.size = c.size := by
    by_cases hlt : a.size < c.size
    · exact False.elim (h1 ((bytesLess_iff a c).mpr (Or.inr ⟨hall, hlt⟩)))
    · by_cases hgt : c.size < a.size
      · exact False.elim (h2 ((bytesLess_iff c a).mpr (Or.inr ⟨fun j hj => (hall j (by omega)).symm, hgt⟩)))
      · omega
  apply Proofs.byteArray_ext
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have hiA : i < a.size := by rw [Proofs.byteArray_size_eq]; exact hi1
    have hiC : i < c.size := by rw [Proofs.byteArray_size_eq]; exact hi2
    have hiMin : i < min a.size c.size := by omega
    have hget := hall i hiMin
    rw [getElem!_pos a i hiA, getElem!_pos c i hiC] at hget
    simpa [ByteArray.getElem_eq_getElem_data] using hget

/-- `Committee.new` rejects an empty key array with `committeeEmpty`. -/
theorem committee_new_empty (epoch : UInt64) (stakes : Array UInt64) :
    (Committee.new epoch #[] stakes).err = committeeEmpty := by
  unfold Committee.new
  simp

/-- Helper: the deduplication + stake-validation phase of `Committee.new` preserves key/stake
length alignment, enforces total voting power `10000`, and requires at least one nonzero stake. -/
private theorem committee_new_tail_invariants (epoch : UInt64)
    (keys : Array ByteArray) (stakes : Array UInt64) (order : Array Nat) :
    let pair : Array ByteArray × Array UInt64 :=
      forIn (m := Id) (List.range' 0 order.size) ((#[] : Array ByteArray), (#[] : Array UInt64))
        (fun p acc =>
          if (decide (p + 1 < order.size) && (keys[order[p + 1]!]! == keys[order[p]!]!)) = true then
            ForInStep.yield (acc.1, acc.2)
          else ForInStep.yield (acc.1.push keys[order[p]!]!, acc.2.push stakes[order[p]!]!))
    let ks := pair.1
    let ss := pair.2
    let atRes : Bool × UInt64 :=
      forIn (m := Id) ss (false, (0 : UInt64))
        (fun s acc =>
          if (s != 0) = true then ForInStep.yield (true, acc.2 + s)
          else ForInStep.yield (acc.1, acc.2 + s))
    let res : NewCommittee :=
      if (!atRes.1) = true then ⟨committeeZeroStake, ⟨epoch, #[], #[]⟩⟩
      else if (atRes.2 != totalVotingPower) = true then ⟨committeeBadTotal, ⟨epoch, #[], #[]⟩⟩
      else ⟨0, ⟨epoch, ks, ss⟩⟩
    res.err = 0 →
      res.committee.epoch = epoch ∧
      res.committee.keys.size = res.committee.stakes.size ∧
      res.committee.keys.size > 0 ∧
      (∃ i, i < res.committee.stakes.size ∧ res.committee.stakes[i]! ≠ 0) ∧
      res.committee.stakes.toList.foldl (· + ·) 0 = totalVotingPower := by
  have hAlign : ((forIn (m := Id) (List.range' 0 order.size) ((#[] : Array ByteArray), (#[] : Array UInt64))
      (fun p acc =>
        if (decide (p + 1 < order.size) && (keys[order[p + 1]!]! == keys[order[p]!]!)) = true then
          ForInStep.yield (acc.1, acc.2)
        else ForInStep.yield (acc.1.push keys[order[p]!]!, acc.2.push stakes[order[p]!]!)) :
      Array ByteArray × Array UInt64)).1.size =
      ((forIn (m := Id) (List.range' 0 order.size) ((#[] : Array ByteArray), (#[] : Array UInt64))
      (fun p acc =>
        if (decide (p + 1 < order.size) && (keys[order[p + 1]!]! == keys[order[p]!]!)) = true then
          ForInStep.yield (acc.1, acc.2)
        else ForInStep.yield (acc.1.push keys[order[p]!]!, acc.2.push stakes[order[p]!]!)) :
      Array ByteArray × Array UInt64)).2.size := by
    exact list_forIn_inv (List.range' 0 order.size) ((#[] : Array ByteArray), (#[] : Array UInt64)) _
      (fun _ acc => acc.1.size = acc.2.size) (fun acc => acc.1.size = acc.2.size) rfl
      (fun p _ acc hacc => by
        by_cases h : (decide (p + 1 < order.size) && (keys[order[p + 1]!]! == keys[order[p]!]!)) = true
        · simp only [h, ↓reduceIte]; exact hacc
        · simp only [h, Bool.false_eq_true, ↓reduceIte, Array.size_push, hacc])
      (fun _ h => h)
  dsimp only
  generalize hpair : (forIn (m := Id) (List.range' 0 order.size) ((#[] : Array ByteArray), (#[] : Array UInt64)) _ :
    Array ByteArray × Array UInt64) = pair at hAlign ⊢
  obtain ⟨ks, ss⟩ := pair
  simp only at hAlign ⊢
  rw [array_forIn_eq_toList]
  have hAnyTotal : ∀ (l : List UInt64) (a0 : Bool) (t0 : UInt64),
      let r : Bool × UInt64 := forIn (m := Id) l (a0, t0) (fun s acc =>
        if (s != 0) = true then ForInStep.yield (true, acc.2 + s)
        else ForInStep.yield (acc.1, acc.2 + s))
      (r.1 = true → a0 = true ∨ ∃ s ∈ l, s ≠ 0) ∧
      r.2 = l.foldl (· + ·) t0 := by
    intro l
    induction l with
    | nil => intro a0 t0; exact ⟨fun h => Or.inl h, rfl⟩
    | cons x xs ih =>
      intro a0 t0
      dsimp only
      rw [List.forIn_cons]
      simp only [List.foldl_cons]
      by_cases hx : (x != 0) = true
      · simp only [hx, ↓reduceIte]
        have hsub := ih true (t0 + x)
        exact ⟨fun _ => Or.inr ⟨x, List.Mem.head xs, by simpa using hx⟩, hsub.2⟩
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        have hsub := ih a0 (t0 + x)
        refine ⟨?_, hsub.2⟩
        intro htrue
        rcases hsub.1 htrue with ha | ⟨s, hs, hne⟩
        · exact Or.inl ha
        · exact Or.inr ⟨s, List.Mem.tail x hs, hne⟩
  have hAT := hAnyTotal ss.toList false 0
  dsimp only at hAT
  generalize hres : (forIn (m := Id) ss.toList (false, (0 : UInt64)) _ : Bool × UInt64) = r at hAT ⊢
  intro herr
  by_cases hany : (!r.1) = true
  · simp [hany, committeeZeroStake] at herr
  simp only [hany, Bool.false_eq_true, ↓reduceIte] at herr ⊢
  by_cases htot : (r.2 != totalVotingPower) = true
  · simp [htot, committeeBadTotal] at herr
  simp only [htot, Bool.false_eq_true, ↓reduceIte] at herr ⊢
  have hr1 : r.1 = true := by cases h : r.1 <;> simp_all
  have hr2 : r.2 = totalVotingPower := by simpa using htot
  have ⟨s0, hs0Mem, hs0Ne⟩ : ∃ s ∈ ss.toList, s ≠ 0 := by
    rcases hAT.1 hr1 with h | h
    · cases h
    · exact h
  obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hs0Mem
  have hiSz : i < ss.size := by simpa using hi
  have hPos : ks.size > 0 := by omega
  have hElem : ss[i]! ≠ 0 := by
    rw [getElem!_pos ss i hiSz]
    simpa using hiEq ▸ hs0Ne
  exact ⟨trivial, hAlign, hPos, ⟨i, hiSz, hElem⟩, hAT.2.symm.trans hr2⟩

/-- **Committee Construction Soundness (`Committee.new`).**
Whenever `Committee.new epoch keys stakes` succeeds (`err = 0`):
1. `keys.size > 0`;
2. `committee.epoch = epoch`;
3. `committee.keys.size = committee.stakes.size` and `committee.keys.size > 0`;
4. At least one validator has strictly positive stake;
5. The wrapped `UInt64` sum of all validator stakes equals `totalVotingPower` (`10,000`). -/
theorem committee_new_ok_invariants (epoch : UInt64) (keys : Array ByteArray) (stakes : Array UInt64)
    (hok : (Committee.new epoch keys stakes).err = 0) :
    let c := (Committee.new epoch keys stakes).committee
    keys.size > 0 ∧
    c.epoch = epoch ∧
    c.keys.size = c.stakes.size ∧
    c.keys.size > 0 ∧
    (∃ i, i < c.stakes.size ∧ c.stakes[i]! ≠ 0) ∧
    c.stakes.toList.foldl (· + ·) 0 = totalVotingPower := by
  unfold Committee.new at hok ⊢
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at hok ⊢
  by_cases hempty : (keys.size == 0) = true
  · simp [hempty, committeeEmpty] at hok
  simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  have hpos : keys.size > 0 := by
    simp only [beq_iff_eq] at hempty; omega
  generalize hord : (forIn (m := Id) (List.range' 0 keys.size) (#[] : Array Nat) _ : Array Nat) = order at hok ⊢
  exact ⟨hpos, committee_new_tail_invariants epoch keys stakes order hok⟩

/-- **Committee Key Deduplication Theorem.**
Given any sorted index permutation `order` (where `keys[order[p]] ≤ keys[order[p+1]]` under
`bytesLess`), `Committee.new`'s deduplication pass produces a key array `ks` that is **strictly
ascending** under `bytesLess`, and hence **duplicate-free** (`ks.toList.Nodup`)! -/
theorem committee_dedup_strictly_ascending (keys : Array ByteArray) (stakes : Array UInt64)
    (order : Array Nat)
    (hSorted : ∀ p, p + 1 < order.size →
      bytesLess keys[order[p]!]! keys[order[p + 1]!]! = true ∨
      keys[order[p]!]! = keys[order[p + 1]!]!) :
    let ks := ((forIn (m := Id) (List.range' 0 order.size) ((#[] : Array ByteArray), (#[] : Array UInt64))
      (fun p acc =>
        if (decide (p + 1 < order.size) && (keys[order[p + 1]!]! == keys[order[p]!]!)) = true then
          ForInStep.yield acc
        else ForInStep.yield (acc.1.push keys[order[p]!]!, acc.2.push stakes[order[p]!]!)) :
      Array ByteArray × Array UInt64)).1
    (∀ i j, (hij : i < j) → (hj : j < ks.size) →
      bytesLess (ks[i]'(Nat.lt_trans hij hj)) (ks[j]'hj) = true) ∧
    ks.toList.Nodup := by
  have hinv := list_forIn_inv (List.range' 0 order.size) ((#[] : Array ByteArray), (#[] : Array UInt64))
    (fun p acc =>
      if (decide (p + 1 < order.size) && (keys[order[p + 1]!]! == keys[order[p]!]!)) = true then
        ForInStep.yield acc
      else ForInStep.yield (acc.1.push keys[order[p]!]!, acc.2.push stakes[order[p]!]!))
    (fun rem acc =>
      ∃ t m, rem = List.range' t m ∧ t + m = order.size ∧
      (∀ i j, (hij : i < j) → (hj : j < acc.1.size) →
        bytesLess (acc.1[i]'(Nat.lt_trans hij hj)) (acc.1[j]'hj) = true) ∧
      (∀ (_ : t < order.size) (j : Nat) (hj : j < acc.1.size),
        bytesLess (acc.1[j]'hj) keys[order[t]!]! = true))
    (fun acc =>
      ∀ i j, (hij : i < j) → (hj : j < acc.1.size) →
        bytesLess (acc.1[i]'(Nat.lt_trans hij hj)) (acc.1[j]'hj) = true)
    ⟨0, order.size, rfl, by omega,
      fun _ _ _ hj => by simp at hj,
      fun _ _ hj => by simp at hj⟩
    (fun p xs acc ⟨t, m, hrem, hsum, hStrict, hLtCur⟩ => by
      obtain ⟨hmpos, hp, hxs⟩ := range'_eq_cons_iff hrem
      subst hp
      by_cases hskip : (decide (p + 1 < order.size) && (keys[order[p + 1]!]! == keys[order[p]!]!)) = true
      · simp only [hskip, ↓reduceIte]
        have heqNext : keys[order[p + 1]!]! = keys[order[p]!]! := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hskip
          exact hskip.2
        refine ⟨p + 1, m - 1, hxs, by omega, hStrict, ?_⟩
        intro ht1 j hj
        rw [heqNext]
        exact hLtCur (by omega) j hj
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        have hStrict' : ∀ i j, (hij : i < j) → (hj : j < (acc.1.push keys[order[p]!]!).size) →
            bytesLess ((acc.1.push keys[order[p]!]!)[i]'(Nat.lt_trans hij hj))
                      ((acc.1.push keys[order[p]!]!)[j]'hj) = true := by
          intro i j hij hj
          rw [Array.size_push] at hj
          by_cases hjeq : j = acc.1.size
          · subst hjeq
            have hi : i < acc.1.size := hij
            simp only [Array.getElem_push_lt hi, Array.getElem_push_eq]
            exact hLtCur (by omega) i hi
          · have hj' : j < acc.1.size := by omega
            have hi' : i < acc.1.size := Nat.lt_trans hij hj'
            simp only [Array.getElem_push_lt hi', Array.getElem_push_lt hj']
            exact hStrict i j hij hj'
        refine ⟨p + 1, m - 1, hxs, by omega, hStrict', ?_⟩
        intro ht1 j hj
        have hNeNext : keys[order[p + 1]!]! ≠ keys[order[p]!]! := by
          intro heq
          apply hskip
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨ht1, heq⟩
        have hLtNext : bytesLess keys[order[p]!]! keys[order[p + 1]!]! = true := by
          rcases hSorted p ht1 with hlt | heq
          · exact hlt
          · exact absurd heq.symm hNeNext
        rw [Array.size_push] at hj
        by_cases hjeq : j = acc.1.size
        · subst hjeq; simp only [Array.getElem_push_eq]; exact hLtNext
        · have hj' : j < acc.1.size := by omega
          simp only [Array.getElem_push_lt hj']
          exact bytesLess_trans (hLtCur (by omega) j hj') hLtNext)
    (fun acc ⟨_, _, _, _, hStrict, _⟩ => hStrict)
  dsimp only
  generalize hks : ((forIn (m := Id) (List.range' 0 order.size) ((#[] : Array ByteArray), (#[] : Array UInt64)) _ :
    Array ByteArray × Array UInt64)).1 = ks at hinv ⊢
  refine ⟨hinv, ?_⟩
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have hj' : j < ks.size := by simpa using hj
  have hlt := hinv i j hij hj'
  have heqArr : ks[i]'(Nat.lt_trans hij hj') = ks[j]'hj' := by simpa using heq
  rw [heqArr, bytesLess_irrefl] at hlt
  cases hlt

/-- `Committee.ofSummary` always assigns epoch `s.epoch + 1` when it succeeds. -/
theorem committee_ofSummary_ok_epoch (b : ByteArray) (s : Summary)
    (hok : (Committee.ofSummary b s).err = 0) :
    (Committee.ofSummary b s).committee.epoch = s.epoch + 1 := by
  unfold Committee.ofSummary at hok ⊢
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at hok ⊢
  exact (committee_new_ok_invariants (s.epoch + 1) _ _ hok).2.1

/-- `Committee.ofGenesis` rejects a checkpoint index with zero transactions. -/
theorem committee_ofGenesis_empty_txs (b : ByteArray) (ix : Index) (h : ix.txs.size = 0) :
    (Committee.ofGenesis b ix).err = committeeEmpty := by
  unfold Committee.ofGenesis
  simp [h]

/-- `readValidators` always assigns `epoch` when it succeeds (`err = 0`). -/
theorem readValidators_ok_epoch (b : ByteArray) (s : Bcs.Span) (epoch : UInt64)
    (hok : (readValidators b s epoch).err = 0) :
    (readValidators b s epoch).committee.epoch = epoch := by
  unfold readValidators at hok ⊢
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at hok ⊢
  let n := Bcs.length b (Bcs.take b (Bcs.start s.off) (32 + 8 * 5))
  have hBadOrNone :
      ∀ e, (forIn (m := Id) (List.range' 0 n.val)
        ((none : Option NewCommittee), n.cur, (#[] : Array ByteArray), (#[] : Array UInt64))
        (fun _ st =>
          let c1 := Bcs.take b st.2.1 32
          let pk := Bcs.length b c1
          if (pk.val != 96) = true then
            ForInStep.done (some ⟨committeeEmpty, ⟨epoch, #[], #[]⟩⟩, c1, st.2.2.1, st.2.2.2)
          else
            let ks := st.2.2.1.push (b.extract pk.cur.pos (pk.cur.pos + 96))
            let c2 := Bcs.take b pk.cur 96
            let c3 : Bcs.Cur := forIn (m := Id) (List.range' 0 (3 + 8)) c2 (fun _ c => ForInStep.yield (skipBytes b c))
            let c4 : Bcs.Cur := forIn (m := Id) (List.range' 0 8) c3 (fun _ c => ForInStep.yield (skipOptBytes b c))
            let c5 := Bcs.take b c4 40
            let ss := st.2.2.2.push (Bcs.u64At b c5.pos)
            let c6 := Bcs.take b c5 (8 + 32 + 8)
            let c7 := Bcs.take b c6 32
            let c8 := optU64 b (optU64 b c7)
            let c9 := Bcs.take b c8 (24 + 40 + 24 + 40 + 32 + 40)
            if ((c9.err != 0) || decide (c9.pos > s.stop)) = true then
              ForInStep.done (some ⟨committeeEmpty, ⟨epoch, #[], #[]⟩⟩, c9, ks, ss)
            else ForInStep.yield (none, c9, ks, ss)) :
        Option NewCommittee × Bcs.Cur × Array ByteArray × Array UInt64).1 = some e →
      e.err = committeeEmpty := by
    exact list_forIn_inv (List.range' 0 n.val)
      ((none : Option NewCommittee), n.cur, (#[] : Array ByteArray), (#[] : Array UInt64)) _
      (fun _ st => st.1 = none)
      (fun st => ∀ e, st.1 = some e → e.err = committeeEmpty) rfl
      (fun _ _ st _ => by
        obtain ⟨_, c0, ks, ss⟩ := st
        by_cases h1 : ((Bcs.length b (Bcs.take b c0 32)).val != 96) = true
        · simp only [h1, ↓reduceIte]
          intro e he; cases Option.some.inj he; rfl
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          generalize hcond : (((Bcs.take b (optU64 b (optU64 b (Bcs.take b (Bcs.take b (Bcs.take b
            (forIn (m := Id) (List.range' 0 8)
              (forIn (m := Id) (List.range' 0 (3 + 8))
                (Bcs.take b (Bcs.length b (Bcs.take b c0 32)).cur 96)
                (fun _ c => ForInStep.yield (skipBytes b c)))
              (fun _ c => ForInStep.yield (skipOptBytes b c))) 40) (8 + 32 + 8)) 32)))
            (24 + 40 + 24 + 40 + 32 + 40)).err != 0) ||
            decide ((Bcs.take b (optU64 b (optU64 b (Bcs.take b (Bcs.take b (Bcs.take b
              (forIn (m := Id) (List.range' 0 8)
                (forIn (m := Id) (List.range' 0 (3 + 8))
                  (Bcs.take b (Bcs.length b (Bcs.take b c0 32)).cur 96)
                  (fun _ c => ForInStep.yield (skipBytes b c)))
                (fun _ c => ForInStep.yield (skipOptBytes b c))) 40) (8 + 32 + 8)) 32)))
              (24 + 40 + 24 + 40 + 32 + 40)).pos > s.stop)) = cond
          cases cond with
          | true =>
            simp only [↓reduceIte]
            intro e he; cases Option.some.inj he; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte])
      (fun st hst e he => by rw [hst] at he; cases he)
  dsimp only [n] at hBadOrNone
  generalize hloop : (forIn (m := Id) (List.range' 0 (Bcs.length b (Bcs.take b (Bcs.start s.off) (32 + 8 * 5))).val) _ _ :
    Option NewCommittee × Bcs.Cur × Array ByteArray × Array UInt64) = r at hBadOrNone hok ⊢
  cases hr1 : r.1 with
  | some ret =>
    rw [hr1] at hok
    have := hBadOrNone ret hr1
    simp [committeeEmpty] at this hok
    omega
  | none =>
    simp only [hr1] at hok ⊢
    exact (committee_new_ok_invariants epoch _ _ hok).2.1

/-- `Committee.ofGenesis` succeeds only on non-empty checkpoints and always yields epoch `0`. -/
theorem committee_ofGenesis_ok_epoch (b : ByteArray) (ix : Index)
    (hok : (Committee.ofGenesis b ix).err = 0) :
    ix.txs.size > 0 ∧ (Committee.ofGenesis b ix).committee.epoch = 0 := by
  have hpos : ix.txs.size > 0 := by
    by_cases h0 : ix.txs.size = 0
    · have := committee_ofGenesis_empty_txs b ix h0
      rw [this] at hok; cases hok
    · omega
  refine ⟨hpos, ?_⟩
  unfold Committee.ofGenesis at hok ⊢
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at hok ⊢
  have hne : (ix.txs.size == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  let objsVal : Array Bcs.Span := forIn (m := Id) (List.range' 0 ix.txs[0]!.outCount) (#[] : Array Bcs.Span)
    (fun k out => ForInStep.yield (out.push ix.objs[ix.txs[0]!.outFirst + k]!))
  let five : ByteArray := (forIn (m := Id) (List.range' 0 31) ByteArray.empty (fun _ x => ForInStep.yield (x.push 0)) : ByteArray).push 5
  have hbad1 : ∀ (arr : Array Bcs.Span) (e : NewCommittee),
      (forIn (m := Id) arr ((none : Option NewCommittee), ByteArray.empty, false)
        (fun o st =>
          let c := moveContents b o
          if (decide (c.len ≥ 40) && Fast.sameAt b c.off five 0 32) = true then
            let version := Bcs.u64At b (c.off + 32)
            if (version != 1 && version != 2) = true then
              ForInStep.done (some ⟨committeeEmpty, ⟨0, #[], #[]⟩⟩, st.2.1, st.2.2)
            else ForInStep.yield (none, dynamicFieldId five version, true)
          else ForInStep.yield (none, st.2.1, st.2.2)) : Option NewCommittee × ByteArray × Bool).1 = some e →
      e.err = committeeEmpty := by
    intro arr
    rw [array_forIn_eq_toList]
    exact list_forIn_inv arr.toList ((none : Option NewCommittee), ByteArray.empty, false) _
      (fun _ st => st.1 = none)
      (fun st => ∀ e, st.1 = some e → e.err = committeeEmpty) rfl
      (fun o _ st _ => by
        by_cases h1 : (decide ((moveContents b o).len ≥ 40) && Fast.sameAt b (moveContents b o).off five 0 32) = true
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (Bcs.u64At b ((moveContents b o).off + 32) != 1 && Bcs.u64At b ((moveContents b o).off + 32) != 2) = true
          · simp only [h2, ↓reduceIte]
            intro e he; cases Option.some.inj he; rfl
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte])
      (fun st hst e he => by rw [hst] at he; cases he)
  have hbad1' := hbad1 objsVal
  dsimp only [five] at hbad1'
  generalize hfind1 : (forIn (m := Id) objsVal ((none : Option NewCommittee), ByteArray.empty, false) _ :
    Option NewCommittee × ByteArray × Bool) = r1 at hbad1' hok ⊢
  cases hr1 : r1.1 with
  | some ret =>
    rw [hr1] at hok
    have := hbad1' ret hr1
    simp [committeeEmpty] at this hok
    omega
  | none =>
    rw [hr1] at hok
    by_cases hnf : (!r1.2.2) = true
    · simp [hnf, committeeEmpty] at hok
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hEpoch2 : ∀ (arr : Array Bcs.Span) (e : NewCommittee),
        (forIn (m := Id) arr ((none : Option NewCommittee), ())
          (fun o _ =>
            let c := moveContents b o
            if (decide (c.len ≥ 40) && Fast.sameAt b c.off r1.2.1 0 32) = true then
              ForInStep.done (some (readValidators b c 0), ())
            else ForInStep.yield (none, ())) : Option NewCommittee × Unit).1 = some e →
        e.err = 0 → e.committee.epoch = 0 := by
      intro arr
      rw [array_forIn_eq_toList]
      exact list_forIn_inv arr.toList ((none : Option NewCommittee), ()) _
        (fun _ st => st.1 = none)
        (fun st => ∀ e, st.1 = some e → e.err = 0 → e.committee.epoch = 0) rfl
        (fun o _ st _ => by
          by_cases h1 : (decide ((moveContents b o).len ≥ 40) && Fast.sameAt b (moveContents b o).off r1.2.1 0 32) = true
          · simp only [h1, ↓reduceIte]
            intro e he herr
            cases Option.some.inj he
            exact readValidators_ok_epoch b (moveContents b o) 0 herr
          · simp only [h1, Bool.false_eq_true, ↓reduceIte])
        (fun st hst e he => by rw [hst] at he; cases he)
    have hEpoch2' := hEpoch2 objsVal
    generalize hfind2 : (forIn (m := Id) objsVal ((none : Option NewCommittee), ()) _ :
      Option NewCommittee × Unit) = r2 at hEpoch2' hok ⊢
    cases hr2 : r2.1 with
    | some ret =>
      rw [hr2] at hok
      exact hEpoch2' ret hr2 hok
    | none =>
      rfl

/-- `Fast.push16` adds 2 bytes. -/
theorem push16_size (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16
  rw [ByteArray.size_push, ByteArray.size_push]

/-- `Fast.push32` adds 4 bytes. -/
theorem push32_size (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32
  rw [push16_size, push16_size]

/-- `Fast.push64` adds 8 bytes. -/
theorem push64_size (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64
  rw [push32_size, push32_size]

/-- `ByteArray.emptyWithCapacity` has size 0. -/
theorem emptyWithCapacity_size (n : Nat) : (ByteArray.emptyWithCapacity n).size = 0 := rfl

/-- `Blake2b.hash256` ALWAYS outputs exactly 32 bytes. -/
theorem blake2b_hash256_size (data : ByteArray) : (Blake2b.hash256 data).size = 32 := by
  unfold Blake2b.hash256 Blake2b.hash Fast.a64
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Blake2b.output
  simp only [Id.run, pure, ByteArray.size_extract, push64_size, emptyWithCapacity_size]
  omega

/-- `Sui.dynamicFieldId` always returns a 32-byte object ID. -/
theorem dynamicFieldId_size (parent : ByteArray) (key : UInt64) :
    (Sui.dynamicFieldId parent key).size = 32 := by
  unfold Sui.dynamicFieldId
  exact blake2b_hash256_size _

end Proofs.SuiVerify.QuorumCommittee
