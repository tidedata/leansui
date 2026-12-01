import Proofs.Prelude
import Sui.ExecParallel
import Sui.HistoryFetch

/-!
# Formal Verification of `Sui.ExecParallel` and `Sui.HistoryFetch`

Kernel-checked Lean 4.36.0 proofs over the actual production definitions in:
1. **`Sui.ExecParallel`**:
   - Exact WAW / RAW / WAR disjointness characterization of `txsConflict` (`txsConflict_iff_disjoint`),
     exact symmetry (`txsConflict_symm`), and serial-barrier dominance (`txsConflict_serial`).
   - **Parallel-to-Sequential Execution Equivalence (`conflict_free_commute` &
     `parallel_wave_equiv_sequential`)**: for any deterministic read/write-confined transaction
     semantics over an object store, if all transactions in a wave are mutually conflict-free under
     the ACTUAL production predicate `Sui.ExecParallel.txsConflict`, then executing every transaction
     in parallel against the pre-wave snapshot and applying their writes in wave order yields the
     EXACT same per-transaction outputs and the EXACT same final object store at every object ID
     as executing them sequentially!
   - `extractTxAccess` / `extractTxAccessFromData`: malformed BCS → `serial = true`; every system
     transaction → `serial = true`; `Publish` / `Upgrade` PTBs → `serial = true`; every non-serial
     PTB has strictly disjoint `reads` and `writes`.
   - **`verifyWavesConflictFree` Full Soundness Theorem (`verifyWavesConflictFree_sound`)**:
     acceptance guarantees non-empty waves, exact order-preserving partition of `accesses`, every
     `serial` transaction isolated in a singleton wave, and ZERO intra-wave conflicts for every
     pair in every wave of size `≥ 2`.
   - `buildWaves` empty/singleton invariants; `computeWaveStats` universal bounds
     (`numWaves = waves.size`, `parallelizableTxs ≤ totalTxs`, `maxWaveWidth ≤ totalTxs`,
     `∀ w ∈ waves, w.size ≤ maxWaveWidth`).
   - Worker pipe binary codec (`encodeWorkerOutcomes` / `decodeWorkerOutcomes`): truncation
     rejection (`< 12` bytes), exact 12-byte empty payload, and exact round-trip on `#[]`;
     `scheduleCheckpoint` invalid-blob guard.
2. **`Sui.HistoryFetch`**:
   - **`verifyAgainstCertifiedDigest` Complete Rejection & Soundness Specification**: rejects
     non-32-byte ID, non-32-byte digest, invalid Object BCS, ID mismatch, version mismatch, and
     BLAKE2b-256 digest mismatch; `.ok vo` implies exact ID, exact version (if requested), exact
     32-byte certified digest, and exact `ParsedObject` fields.
   - `verifyFetchedObjectFromCheckpointBlob`: rejects invalid object BCS, invalid checkpoint blob,
     and empty-tx checkpoints; `verifyFetchedObjectProof` equals `Sui.verifyObject`.
   - `encodeSignersRoaring`: exact 8-byte empty bitmap (cookie `12346`, 0 containers) and exact
     size `16 + 2 * signers.size` for any non-empty committee signers array.
   - `parseIso8601Ms`: rejects strings `< 20` UTF-8 bytes and bad delimiters; exact Howard Hinnant
     civil-date millisecond verification on landmark UTC timestamps (`1970-01-01T00:00:00Z = 0`,
     `2000-01-01T00:00:00Z = 946684800000`, `2023-05-03T12:00:00Z = 1683115200000`) plus
     rejection of pre-1970 and out-of-range months.
   - `idDeepBook = Sui.Exec.idDeepbook` (exact 32-byte identity), `extractPackageLinkageIds` on
     invalid package bytes, and `Config.offline` / `FetchStats.empty` invariants.
-/

namespace Proofs.SuiExec.ParallelHistory

open Sui.Exec
open Sui.ExecParallel

-- ============================================================================
-- Shared Helpers (`bytesEq`, `forIn`, `Fast.zeroed`)
-- ============================================================================

private theorem byteArray_getElem_push (b : ByteArray) (x : UInt8) (i : Nat) (h : i < (b.push x).size) :
    (b.push x)[i] = if hi : i < b.size then b[i] else x := by
  cases b with
  | mk d =>
    change (d.push x)[i] = if hi : i < d.size then d[i] else x
    rw [Array.getElem_push]

private theorem fast_sameAt_list_iff (a b : ByteArray) (o p : Nat) (l : List Nat) :
    forIn (m := Id) l ((none : Option Bool), PUnit.unit) (fun i _ =>
      if (a[o + i]! != b[p + i]!) = true then ForInStep.done (some false, PUnit.unit)
      else ForInStep.yield (none, PUnit.unit)) = (none, PUnit.unit) ↔
    (∀ i ∈ l, a[o + i]! = b[p + i]!) := by
  induction l with
  | nil => simp [List.forIn_nil, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind]
    by_cases h : a[o + x]! = b[p + x]!
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · intro hall i hi
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact h
        · exact hall i hmem
      · intro hall i hi
        exact hall i (List.mem_cons_of_mem x hi)
    · have hne : (a[o + x]! != b[p + x]!) = true := bne_iff_ne.mpr h
      simp only [hne, ↓reduceIte, Pure.pure]
      constructor
      · intro hcontr; cases hcontr
      · intro hall; exact absurd (hall x (List.mem_cons_self ..)) h

private theorem fast_sameAt_list_ne_some_true (a b : ByteArray) (o p : Nat) (l : List Nat) :
    (forIn (m := Id) l ((none : Option Bool), PUnit.unit) (fun i _ =>
      if (a[o + i]! != b[p + i]!) = true then ForInStep.done (some false, PUnit.unit)
      else ForInStep.yield (none, PUnit.unit))).1 ≠ some true := by
  induction l with
  | nil => simp [List.forIn_nil, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind]
    by_cases h : (a[o + x]! != b[p + x]!) = true
    · simp [h, Pure.pure]
    · simp only [h]
      exact ih

private theorem bytesEq_iff (a b : ByteArray) : bytesEq a b = true ↔ a = b := by
  have hsame : Fast.sameAt a 0 b 0 a.size = true ↔
      a.size ≤ b.size ∧ ∀ i < a.size, a[i]! = b[i]! := by
    unfold Fast.sameAt
    by_cases hob : (0 + a.size > a.size || 0 + a.size > b.size) = true
    · simp only [Id.run, Pure.pure, hob, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro ⟨hb, _⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hob
      omega
    · have hobF : (0 + a.size > a.size || 0 + a.size > b.size) = false := Bool.eq_false_iff.mpr hob
      simp only [Id.run, Pure.pure, Bind.bind, hobF, Bool.false_eq_true, ↓reduceIte,
        Std.Legacy.Range.forIn_eq_forIn_range']
      have hb : a.size ≤ b.size := by
        have : ¬ (0 + a.size > b.size) := fun h => hob (by simp [show b.size < a.size by omega])
        omega
      have hsz : ([:a.size] : Std.Legacy.Range).size = a.size := by simp [Std.Legacy.Range.size]
      rw [hsz]
      have hiff := fast_sameAt_list_iff a b 0 0 (List.range' 0 a.size 1)
      have hne := fast_sameAt_list_ne_some_true a b 0 0 (List.range' 0 a.size 1)
      constructor
      · intro ht
        refine ⟨hb, fun i hi => ?_⟩
        have hnone : forIn (m := Id) (List.range' 0 a.size 1) ((none : Option Bool), PUnit.unit) (fun i _ =>
          if (a[0 + i]! != b[0 + i]!) = true then ForInStep.done (some false, PUnit.unit)
          else ForInStep.yield (none, PUnit.unit)) = (none, PUnit.unit) := by
          cases hres : forIn (m := Id) (List.range' 0 a.size 1) ((none : Option Bool), PUnit.unit) (fun i _ =>
            if (a[0 + i]! != b[0 + i]!) = true then ForInStep.done (some false, PUnit.unit)
            else ForInStep.yield (none, PUnit.unit)) with
          | mk fst snd =>
            cases fst with
            | none => cases snd; rfl
            | some v =>
              rw [hres] at ht
              have hv : v = true := ht
              exact absurd (by rw [hres, hv]) hne
        simpa using (hiff.mp hnone) i (List.mem_range'.mpr ⟨i, hi, by omega⟩)
      · intro ⟨_, hall⟩
        have hnone := hiff.mpr (fun i hi => by
          obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
          simpa using hall k hk)
        rw [hnone]
  unfold bytesEq
  rw [Bool.and_eq_true, beq_iff_eq, hsame]
  constructor
  · rintro ⟨hsz, _, hall⟩
    apply Proofs.byteArray_ext
    apply Array.ext
    · exact hsz
    · intro i h1 h2
      have hi : i < a.size := h1
      have h := hall i hi
      rw [getElem!_pos a i hi, getElem!_pos b i (hsz ▸ hi)] at h
      exact h
  · rintro rfl
    exact ⟨rfl, Nat.le_refl _, fun _ _ => rfl⟩

/-- Generic early-return boolean search loop characterization:
`for i in l do if P i then return true; return false` is `true` iff `∃ i ∈ l, P i = true`. -/
private theorem forIn_exists_bool (l : List Nat) (P : Nat → Bool) :
    (match (forIn (m := Id) l ((none : Option Bool), ()) (fun i _ =>
        if P i = true then ForInStep.done (some true, ())
        else ForInStep.yield (none, ()))).1 with
      | some r => r
      | none => false) = true ↔ ∃ i ∈ l, P i = true := by
  induction l with
  | nil => simp [List.forIn_nil, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind]
    by_cases hx : P x = true
    · simp only [hx, ↓reduceIte, Pure.pure]
      exact ⟨fun _ => ⟨x, List.mem_cons_self .., hx⟩, fun _ => trivial⟩
    · have hxF : P x = false := Bool.eq_false_iff.mpr hx
      simp only [hxF, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨i, hi, hp⟩; exact ⟨i, List.mem_cons_of_mem x hi, hp⟩
      · rintro ⟨i, hi, hp⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact absurd hp hx
        · exact ⟨i, hmem, hp⟩

/-- Generic early-return `return false` search loop characterization:
returns `true` iff `∀ i ∈ l, P i = false`. -/
private theorem forIn_forall_not_bool (l : List Nat) (P : Nat → Bool) :
    (match (forIn (m := Id) l ((none : Option Bool), ()) (fun i _ =>
        if P i = true then ForInStep.done (some false, ())
        else ForInStep.yield (none, ()))).1 with
      | some r => r
      | none => true) = true ↔ ∀ i ∈ l, P i = false := by
  induction l with
  | nil => simp [List.forIn_nil, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind]
    by_cases hx : P x = true
    · simp only [hx, ↓reduceIte, Pure.pure, Bool.false_eq_true, false_iff]
      intro hall
      have := hall x (List.mem_cons_self ..)
      rw [hx] at this; exact Bool.noConfusion this
    · have hxF : P x = false := Bool.eq_false_iff.mpr hx
      simp only [hxF, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · intro hall i hi
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact hxF
        · exact hall i hmem
      · intro hall i hi
        exact hall i (List.mem_cons_of_mem x hi)

private theorem mem_range'_0_iff (n i : Nat) : i ∈ List.range' 0 n 1 ↔ i < n := by
  constructor
  · intro h; obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp h; omega
  · intro h; exact List.mem_range'.mpr ⟨i, h, by omega⟩

-- ============================================================================
-- SECTION 1: `Sui.ExecParallel` — Conflict Detection & Parallel-to-Sequential Equivalence
-- ============================================================================

private theorem arraysIntersect_helper (a b : Array ByteArray) :
    (Id.run do
      for i in [0:a.size] do
        let x := a[i]!
        for j in [0:b.size] do
          if bytesEq x b[j]! then return true
      return false) = true ↔
    ∃ i < a.size, ∃ j < b.size, a[i]! = b[j]! := by
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsa : ([:a.size] : Std.Legacy.Range).size = a.size := by simp [Std.Legacy.Range.size]
  have hsb : ([:b.size] : Std.Legacy.Range).size = b.size := by simp [Std.Legacy.Range.size]
  rw [hsa, hsb]
  have hinner : ∀ x : ByteArray,
      (forIn (m := Id) (List.range' 0 b.size 1) ((none : Option Bool), ()) (fun j _ =>
        if bytesEq x b[j]! = true then ForInStep.done (some true, ())
        else ForInStep.yield (none, ()))).1 = some true ↔
      ∃ j < b.size, x = b[j]! := by
    intro x
    have h1 := forIn_exists_bool (List.range' 0 b.size 1) (fun j => bytesEq x b[j]!)
    have hopt : (match (forIn (m := Id) (List.range' 0 b.size 1) ((none : Option Bool), ()) (fun j _ =>
          if bytesEq x b[j]! = true then ForInStep.done (some true, ())
          else ForInStep.yield (none, ()))).1 with | some r => r | none => false) = true ↔
        (forIn (m := Id) (List.range' 0 b.size 1) ((none : Option Bool), ()) (fun j _ =>
          if bytesEq x b[j]! = true then ForInStep.done (some true, ())
          else ForInStep.yield (none, ()))).1 = some true := by
      cases h : (forIn (m := Id) (List.range' 0 b.size 1) ((none : Option Bool), ()) (fun j _ =>
          if bytesEq x b[j]! = true then ForInStep.done (some true, ())
          else ForInStep.yield (none, ()))).1 with
      | none => simp
      | some v => cases v <;> simp
    rw [← hopt, h1]
    constructor
    · rintro ⟨j, hj, heq⟩
      exact ⟨j, (mem_range'_0_iff b.size j).mp hj, (bytesEq_iff _ _).mp heq⟩
    · rintro ⟨j, hj, heq⟩
      exact ⟨j, (mem_range'_0_iff b.size j).mpr hj, (bytesEq_iff _ _).mpr heq⟩
  have houter : ∀ l : List Nat,
      (match (forIn (m := Id) l ((none : Option Bool), ()) (fun i _ =>
        match (forIn (m := Id) (List.range' 0 b.size 1) ((none : Option Bool), ()) (fun j _ =>
          if bytesEq a[i]! b[j]! = true then ForInStep.done (some true, ())
          else ForInStep.yield (none, ()))).1 with
        | some r => ForInStep.done (some r, ())
        | none => ForInStep.yield (none, ()))).1 with
        | some r => r
        | none => false) = true ↔
      ∃ i ∈ l, ∃ j < b.size, a[i]! = b[j]! := by
    intro l
    induction l with
    | nil => simp [List.forIn_nil, Pure.pure]
    | cons i is ih =>
      simp only [List.forIn_cons, Bind.bind]
      have hne_f : ∀ l' : List Nat,
          (forIn (m := Id) l' ((none : Option Bool), ()) (fun j _ =>
            if bytesEq a[i]! b[j]! = true then ForInStep.done (some true, ())
            else ForInStep.yield (none, ()))).1 ≠ some false := by
        intro l'; induction l' with
        | nil => simp [List.forIn_nil, Pure.pure]
        | cons y ys ihy =>
          simp only [List.forIn_cons, Bind.bind]
          by_cases hy : bytesEq a[i]! b[y]! = true
          · simp [hy, Pure.pure]
          · have hyF : bytesEq a[i]! b[y]! = false := Bool.eq_false_iff.mpr hy
            simp only [hyF, Bool.false_eq_true, ↓reduceIte]; exact ihy
      cases hiRes : (forIn (m := Id) (List.range' 0 b.size 1) ((none : Option Bool), ()) (fun j _ =>
          if bytesEq a[i]! b[j]! = true then ForInStep.done (some true, ())
          else ForInStep.yield (none, ()))).1 with
      | some v =>
        cases v with
        | false => exact absurd hiRes (hne_f _)
        | true =>
          simp only [Pure.pure]
          exact ⟨fun _ => ⟨i, List.mem_cons_self .., (hinner a[i]!).mp hiRes⟩, fun _ => trivial⟩
      | none =>
        rw [ih]
        constructor
        · rintro ⟨k, hk, hj⟩; exact ⟨k, List.mem_cons_of_mem i hk, hj⟩
        · rintro ⟨k, hk, hj⟩
          rcases List.mem_cons.mp hk with rfl | hmem
          · have ht := (hinner a[k]!).mpr hj
            rw [hiRes] at ht; cases ht
          · exact ⟨k, hmem, hj⟩
  have hfin := houter (List.range' 0 a.size 1)
  have hrew : (∃ i ∈ List.range' 0 a.size 1, ∃ j < b.size, a[i]! = b[j]!) ↔
      (∃ i < a.size, ∃ j < b.size, a[i]! = b[j]!) := by
    constructor
    · rintro ⟨i, hi, hj⟩; exact ⟨i, (mem_range'_0_iff a.size i).mp hi, hj⟩
    · rintro ⟨i, hi, hj⟩; exact ⟨i, (mem_range'_0_iff a.size i).mpr hi, hj⟩
  rw [← hrew, ← hfin]
  have hstepEq :
      (fun (i : Nat) (__s : Option Bool × Unit) =>
        match (forIn (m := Id) (List.range' 0 b.size 1) ((none : Option Bool), ()) (fun (j : Nat) _ =>
          if bytesEq a[i]! b[j]! = true then ForInStep.done (some true, ())
          else ForInStep.yield (none, ()))).1 with
        | some r => ForInStep.done (some r, ())
        | none => ForInStep.yield (none, ())) =
      (fun (i : Nat) (__s : Option Bool × Unit) =>
        Break.runK.match_1 (motive := fun _ => Id (ForInStep (Option Bool × Unit)))
          (forIn (m := Id) (List.range' 0 b.size 1) ((none : Option Bool), ()) (fun (j : Nat) _ =>
            if bytesEq a[i]! b[j]! = true then ForInStep.done (some true, ())
            else ForInStep.yield (none, ()))).1
          (fun r => ForInStep.done (some r, ()))
          (fun _ => ForInStep.yield (none, ()))) := by
    funext i __s
    cases (forIn (m := Id) (List.range' 0 b.size 1) ((none : Option Bool), ()) (fun (j : Nat) _ =>
      if bytesEq a[i]! b[j]! = true then ForInStep.done (some true, ())
      else ForInStep.yield (none, ()))).1 <;> rfl
  rw [← hstepEq]
  cases (forIn (m := Id) (List.range' 0 a.size 1) ((none : Option Bool), ()) (fun (i : Nat) _ =>
    match (forIn (m := Id) (List.range' 0 b.size 1) ((none : Option Bool), ()) (fun (j : Nat) _ =>
      if bytesEq a[i]! b[j]! = true then ForInStep.done (some true, ())
      else ForInStep.yield (none, ()))).1 with
    | some r => ForInStep.done (some r, ())
    | none => ForInStep.yield (none, ()))).1 <;> rfl

private theorem bool_false_iff_of_true_iff {flag : Bool} {P : Prop} (h : flag = true ↔ P) :
    flag = false ↔ ¬ P := by
  cases flag <;> simp_all

/-- Exact WAW / RAW / WAR disjointness characterization of `Sui.ExecParallel.txsConflict`:
two transactions are conflict-free iff neither is `serial` and their write-read, write-write,
and read-write object ID sets are pairwise disjoint! -/
theorem txsConflict_false_iff_disjoint (a b : TxAccess) :
    txsConflict a b = false ↔
      a.serial = false ∧
      b.serial = false ∧
      (∀ i < a.writes.size, ∀ j < b.reads.size, a.writes[i]! ≠ b.reads[j]!) ∧
      (∀ i < a.writes.size, ∀ j < b.writes.size, a.writes[i]! ≠ b.writes[j]!) ∧
      (∀ i < a.reads.size, ∀ j < b.writes.size, a.reads[i]! ≠ b.writes[j]!) := by
  unfold txsConflict
  simp only [Bool.or_eq_false_iff]
  have hwr : (Id.run do
      for i in [0:a.writes.size] do
        let x := a.writes[i]!
        for j in [0:b.reads.size] do
          if bytesEq x b.reads[j]! then return true
      return false) = false ↔ ¬ (∃ i < a.writes.size, ∃ j < b.reads.size, a.writes[i]! = b.reads[j]!) :=
    bool_false_iff_of_true_iff (arraysIntersect_helper a.writes b.reads)
  have hww : (Id.run do
      for i in [0:a.writes.size] do
        let x := a.writes[i]!
        for j in [0:b.writes.size] do
          if bytesEq x b.writes[j]! then return true
      return false) = false ↔ ¬ (∃ i < a.writes.size, ∃ j < b.writes.size, a.writes[i]! = b.writes[j]!) :=
    bool_false_iff_of_true_iff (arraysIntersect_helper a.writes b.writes)
  have hrw : (Id.run do
      for i in [0:a.reads.size] do
        let x := a.reads[i]!
        for j in [0:b.writes.size] do
          if bytesEq x b.writes[j]! then return true
      return false) = false ↔ ¬ (∃ i < a.reads.size, ∃ j < b.writes.size, a.reads[i]! = b.writes[j]!) :=
    bool_false_iff_of_true_iff (arraysIntersect_helper a.reads b.writes)
  constructor
  · rintro ⟨⟨⟨⟨hs1, hs2⟩, h1⟩, h2⟩, h3⟩
    have h1' := hwr.mp h1
    have h2' := hww.mp h2
    have h3' := hrw.mp h3
    exact ⟨hs1, hs2,
      fun i hi j hj heq => h1' ⟨i, hi, j, hj, heq⟩,
      fun i hi j hj heq => h2' ⟨i, hi, j, hj, heq⟩,
      fun i hi j hj heq => h3' ⟨i, hi, j, hj, heq⟩⟩
  · rintro ⟨hs1, hs2, h1, h2, h3⟩
    exact ⟨⟨⟨⟨hs1, hs2⟩, hwr.mpr (fun ⟨i, hi, j, hj, heq⟩ => h1 i hi j hj heq)⟩,
      hww.mpr (fun ⟨i, hi, j, hj, heq⟩ => h2 i hi j hj heq)⟩,
      hrw.mpr (fun ⟨i, hi, j, hj, heq⟩ => h3 i hi j hj heq)⟩

/-- Exact symmetry of `txsConflict`: `txsConflict a b = txsConflict b a` for ALL `a b : TxAccess`. -/
theorem txsConflict_symm (a b : TxAccess) : txsConflict a b = txsConflict b a := by
  cases h1 : txsConflict a b with
  | false =>
    obtain ⟨hs1, hs2, hwr, hww, hrw⟩ := (txsConflict_false_iff_disjoint a b).mp h1
    symm
    exact (txsConflict_false_iff_disjoint b a).mpr
      ⟨hs2, hs1, fun i hi j hj heq => hrw j hj i hi heq.symm,
        fun i hi j hj heq => hww j hj i hi heq.symm,
        fun i hi j hj heq => hwr j hj i hi heq.symm⟩
  | true =>
    cases h2 : txsConflict b a with
    | true => rfl
    | false =>
      obtain ⟨hs2, hs1, hwr, hww, hrw⟩ := (txsConflict_false_iff_disjoint b a).mp h2
      have hf := (txsConflict_false_iff_disjoint a b).mpr
        ⟨hs1, hs2, fun i hi j hj heq => hrw j hj i hi heq.symm,
          fun i hi j hj heq => hww j hj i hi heq.symm,
          fun i hi j hj heq => hwr j hj i hi heq.symm⟩
      rw [hf] at h1; cases h1

/-- Any `serial = true` transaction conflicts with every transaction on either side. -/
theorem txsConflict_serial (a b : TxAccess) :
    (a.serial = true → txsConflict a b = true) ∧
    (b.serial = true → txsConflict a b = true) := by
  unfold txsConflict
  constructor <;> (intro h; simp [h])

-- ---- Parallel-to-Sequential Execution Equivalence Theorem ----

/-- Abstract key-value object store for modeling Sui transaction execution. -/
abbrev ObjStore (Val : Type) := ByteArray → Option Val

/-- Key membership in an array of object IDs. -/
def idIn (arr : Array ByteArray) (k : ByteArray) : Prop :=
  ∃ i < arr.size, arr[i]! = k

/-- Deterministic transaction semantics confined to `acc : TxAccess`:
1. Output and produced write-map depend ONLY on store values at keys in `acc.reads ∪ acc.writes`.
2. Writes ONLY occur at keys in `acc.writes` (`writes k ≠ none → idIn acc.writes k`). -/
structure ConfinedTx (Val Out : Type) where
  access : TxAccess
  run : ObjStore Val → Out × ObjStore Val
  reads_confined : ∀ s1 s2 : ObjStore Val,
    (∀ k, idIn access.reads k ∨ idIn access.writes k → s1 k = s2 k) →
    run s1 = run s2
  writes_confined : ∀ s : ObjStore Val, ∀ k : ByteArray,
    (run s).2 k ≠ none → idIn access.writes k

/-- Apply a transaction's write-map onto a store `s`. -/
def applyWrites {Val : Type} (s delta : ObjStore Val) : ObjStore Val :=
  fun k => match delta k with | some v => some v | none => s k

/-- Sequential execution of a list of confined transactions: returns `(outputs, finalStore)`. -/
def execSeq {Val Out : Type} (s0 : ObjStore Val) : List (ConfinedTx Val Out) → List Out × ObjStore Val
  | [] => ([], s0)
  | tx :: rest =>
    let (out, delta) := tx.run s0
    let (outs, sFinal) := execSeq (applyWrites s0 delta) rest
    (out :: outs, sFinal)

/-- Parallel wave execution: every transaction runs against the SAME pre-wave snapshot `s0`,
then their write-maps are applied in wave order onto `s0`. -/
def execParWave {Val Out : Type} (s0 : ObjStore Val) (txs : List (ConfinedTx Val Out)) :
    List Out × ObjStore Val :=
  let results := txs.map (fun tx => tx.run s0)
  let outs := results.map Prod.fst
  let sFinal := results.foldl (fun s r => applyWrites s r.2) s0
  (outs, sFinal)

/-- Applying writes of `tx1` preserves every key read or written by any conflict-free `tx2`! -/
private theorem applyWrites_preserves_conflictFree {Val Out : Type}
    (s : ObjStore Val) (tx1 tx2 : ConfinedTx Val Out)
    (hcf : txsConflict tx1.access tx2.access = false) :
    ∀ k, idIn tx2.access.reads k ∨ idIn tx2.access.writes k →
      applyWrites s (tx1.run s).2 k = s k := by
  obtain ⟨_, _, hwr, hww, _⟩ := (txsConflict_false_iff_disjoint tx1.access tx2.access).mp hcf
  intro k hk
  unfold applyWrites
  cases h : (tx1.run s).2 k with
  | none => rfl
  | some v =>
    exfalso
    have ⟨i, hi, hik⟩ := tx1.writes_confined s k (by rw [h]; intro hc; cases hc)
    rcases hk with ⟨j, hj, hjk⟩ | ⟨j, hj, hjk⟩
    · exact hwr i hi j hj (hik.trans hjk.symm)
    · exact hww i hi j hj (hik.trans hjk.symm)

/-- Pairwise commutativity: for ANY two conflict-free transactions (`txsConflict a b = false`),
executing `[tx1, tx2]` sequentially, `[tx2, tx1]` sequentially, or both in parallel against `s0`
all produce the EXACT same per-tx outputs and the EXACT same final store at every object ID! -/
theorem conflict_free_commute {Val Out : Type} (s0 : ObjStore Val)
    (tx1 tx2 : ConfinedTx Val Out)
    (hcf : txsConflict tx1.access tx2.access = false) :
    let (o1, d1) := tx1.run s0
    let (o2, d2) := tx2.run s0
    execSeq s0 [tx1, tx2] = ([o1, o2], applyWrites (applyWrites s0 d1) d2) ∧
    (∀ k, applyWrites (applyWrites s0 d1) d2 k = applyWrites (applyWrites s0 d2) d1 k) := by
  have hcf21 : txsConflict tx2.access tx1.access = false := by rw [txsConflict_symm]; exact hcf
  obtain ⟨_, _, _, hww, _⟩ := (txsConflict_false_iff_disjoint tx1.access tx2.access).mp hcf
  have hrun2 : tx2.run (applyWrites s0 (tx1.run s0).2) = tx2.run s0 :=
    tx2.reads_confined _ _ (applyWrites_preserves_conflictFree s0 tx1 tx2 hcf)
  constructor
  · simp [execSeq, hrun2]
  · intro k
    unfold applyWrites
    cases h1 : (tx1.run s0).2 k <;> cases h2 : (tx2.run s0).2 k
    · rfl
    · rfl
    · rfl
    · exfalso
      have ⟨i, hi, hik⟩ := tx1.writes_confined s0 k (by rw [h1]; intro hc; cases hc)
      have ⟨j, hj, hjk⟩ := tx2.writes_confined s0 k (by rw [h2]; intro hc; cases hc)
      exact hww i hi j hj (hik.trans hjk.symm)

/-- Pairwise conflict-freeness predicate over a list of confined transactions. -/
def WaveConflictFree {Val Out : Type} : List (ConfinedTx Val Out) → Prop
  | [] => True
  | tx :: rest => (∀ tx' ∈ rest, txsConflict tx.access tx'.access = false) ∧ WaveConflictFree rest

private theorem execParWave_snap_indep {Val Out : Type} (s1 s2 : ObjStore Val)
    (txs : List (ConfinedTx Val Out))
    (hagree : ∀ tx ∈ txs, ∀ k, idIn tx.access.reads k ∨ idIn tx.access.writes k → s1 k = s2 k) :
    (txs.map (fun tx => tx.run s1)) = (txs.map (fun tx => tx.run s2)) := by
  induction txs with
  | nil => rfl
  | cons tx rest ih =>
    simp only [List.map_cons]
    have hhd : tx.run s1 = tx.run s2 :=
      tx.reads_confined s1 s2 (hagree tx (List.mem_cons_self ..))
    have htl := ih (fun t ht => hagree t (List.mem_cons_of_mem tx ht))
    rw [hhd, htl]

/-- **Main Parallel-to-Sequential Equivalence Theorem**:
For ANY mutually conflict-free wave (`WaveConflictFree txs` under `Sui.ExecParallel.txsConflict`),
parallel execution against the pre-wave snapshot `s0` (`execParWave s0 txs`) yields the EXACT
same per-transaction outputs AND the EXACT same final object store as sequential execution
(`execSeq s0 txs`)! -/
theorem parallel_wave_equiv_sequential {Val Out : Type} (s0 : ObjStore Val)
    (txs : List (ConfinedTx Val Out)) (hcf : WaveConflictFree txs) :
    execParWave s0 txs = execSeq s0 txs := by
  induction txs generalizing s0 with
  | nil => rfl
  | cons tx rest ih =>
    obtain ⟨hhead, htail⟩ := hcf
    unfold execParWave execSeq
    simp only [List.map_cons, List.foldl_cons]
    let s1 := applyWrites s0 (tx.run s0).2
    have hsnap : rest.map (fun t => t.run s0) = rest.map (fun t => t.run s1) :=
      execParWave_snap_indep s0 s1 rest (fun t ht k hk =>
        (applyWrites_preserves_conflictFree s0 tx t (hhead t ht) k hk).symm)
    have hih := ih s1 htail
    unfold execParWave at hih
    rw [hsnap]
    change ((tx.run s0).1 :: (rest.map (fun t => t.run s1)).map Prod.fst,
            (rest.map (fun t => t.run s1)).foldl (fun s r => applyWrites s r.2) s1) =
           ((tx.run s0).1 :: (execSeq s1 rest).1, (execSeq s1 rest).2)
    rw [← hih]

-- ---- `extractTxAccess` & `extractTxAccessFromData` Invariants ----

/-- Unparseable `TransactionData` BCS conservatively returns `serial = true`. -/
theorem extractTxAccess_bad_bcs (txIdx : Nat) (txDataRaw : ByteArray)
    (hnone : parseTxData txDataRaw = none) :
    extractTxAccess txIdx txDataRaw = ⟨txIdx, #[], #[], true⟩ := by
  unfold extractTxAccess
  rw [hnone]

/-- Every system transaction (`isSystemTx data.kind = true`) is conservatively scheduled as
`serial = true` with empty read/write sets. -/
theorem extractTxAccessFromData_system_serial (txIdx : Nat) (data : TransactionDataV1)
    (hsys : isSystemTx data.kind = true) :
    extractTxAccessFromData txIdx data = ⟨txIdx, #[], #[], true⟩ := by
  unfold extractTxAccessFromData
  cases hk : data.kind with
  | programmable pt => rw [hk] at hsys; simp [isSystemTx] at hsys
  | _ => rfl

/-- Any PTB whose first command is `.publish` or `.upgrade` is marked `serial = true`. -/
theorem extractTxAccessFromData_publish_upgrade_serial (txIdx : Nat) (data : TransactionDataV1)
    (pt : ProgrammableTransaction) (hk : data.kind = .programmable pt) :
    (∀ mods deps, pt.commands = #[.publish mods deps] →
      extractTxAccessFromData txIdx data = ⟨txIdx, #[], #[], true⟩) ∧
    (∀ mods deps pid tkt, pt.commands = #[.upgrade mods deps pid tkt] →
      extractTxAccessFromData txIdx data = ⟨txIdx, #[], #[], true⟩) := by
  refine ⟨?_, ?_⟩
  · intro mods deps hcmd
    unfold extractTxAccessFromData
    rw [hk]
    simp only [Id.run, Pure.pure, Bind.bind, hcmd, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Array.size_singleton]
    have h1 : List.range' 0 ((1 - 0 + 1 - 1) / 1) 1 = [0] := by decide
    rw [h1]
    simp [List.forIn_cons, Bind.bind, Pure.pure]
  · intro mods deps pid tkt hcmd
    unfold extractTxAccessFromData
    rw [hk]
    simp only [Id.run, Pure.pure, Bind.bind, hcmd, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Array.size_singleton]
    have h1 : List.range' 0 ((1 - 0 + 1 - 1) / 1) 1 = [0] := by decide
    rw [h1]
    simp [List.forIn_cons, Bind.bind, Pure.pure]

-- ---- `verifyWavesConflictFree` Full Soundness Theorem ----

/-- Helper: wave start offset `waveStart waves wi = ∑_{k < wi} waves[k].size`. -/
def waveStart (waves : Array (Array Nat)) : Nat → Nat
  | 0 => 0
  | k + 1 => waveStart waves k + waves[k]!.size

private theorem verify_j_loop (accesses : Array TxAccess) (w : Array Nat) (l : List Nat) (pos0 : Nat) :
    let res := forIn (m := Id) l ((none : Option Bool), pos0) (fun j __s =>
      if __s.2 ≥ accesses.size then ForInStep.done (some false, __s.2)
      else if (w[j]! != accesses[__s.2]!.txIdx) = true then ForInStep.done (some false, __s.2)
      else ForInStep.yield (none, __s.2 + 1))
    res.1 ≠ some true ∧
    (res.1 = none → res.2 = pos0 + l.length ∧
      ∀ m < l.length, pos0 + m < accesses.size ∧ w[l[m]!]! = accesses[pos0 + m]!.txIdx) := by
  induction l generalizing pos0 with
  | nil =>
    simp only [List.forIn_nil, Pure.pure, List.length_nil, Nat.add_zero]
    exact ⟨(by intro h; cases h), fun _ => ⟨trivial, fun m hm => by omega⟩⟩
  | cons j js ih =>
    simp only [List.forIn_cons, Bind.bind, List.length_cons]
    by_cases hge : pos0 ≥ accesses.size
    · simp only [hge, ↓reduceIte, Pure.pure]
      exact ⟨(by intro h; cases h), fun h => by cases h⟩
    · simp only [hge, ↓reduceIte]
      by_cases hne : (w[j]! != accesses[pos0]!.txIdx) = true
      · simp only [hne, ↓reduceIte, Pure.pure]
        exact ⟨(by intro h; cases h), fun h => by cases h⟩
      · have hneF : (w[j]! != accesses[pos0]!.txIdx) = false := Bool.eq_false_iff.mpr hne
        simp only [hneF, Bool.false_eq_true, ↓reduceIte]
        have hweq : w[j]! = accesses[pos0]!.txIdx :=
          Classical.byContradiction fun hc => hne (bne_iff_ne.mpr hc)
        have ⟨hneT, hrec⟩ := ih (pos0 + 1)
        refine ⟨hneT, fun hnone => ?_⟩
        obtain ⟨hpos, hall⟩ := hrec hnone
        refine ⟨by omega, fun m hm => ?_⟩
        cases m with
        | zero =>
          simp only [Nat.add_zero]
          have hj0 : (j :: js)[0]! = j := rfl
          rw [hj0]
          exact ⟨by omega, hweq⟩
        | succ m' =>
          have hget : (j :: js)[m' + 1]! = js[m']! := by
            rw [getElem!_pos _ (m' + 1) (by rw [List.length_cons]; exact hm), getElem!_pos _ m' (by omega)]
            rfl
          rw [hget]
          have ⟨h1, h2⟩ := hall m' (by omega)
          have hadd : pos0 + (m' + 1) = pos0 + 1 + m' := by omega
          rw [hadd]
          exact ⟨h1, h2⟩

private theorem verify_b_loop (accesses : Array TxAccess) (accA : TxAccess) (sp : Nat) (l : List Nat) :
    let res := forIn (m := Id) l ((none : Option Bool), ()) (fun b _ =>
      if txsConflict accA accesses[sp + b]! = true then ForInStep.done (some false, ())
      else ForInStep.yield (none, ()))
    res.1 ≠ some true ∧
    (res.1 = none → ∀ b ∈ l, txsConflict accA accesses[sp + b]! = false) := by
  induction l with
  | nil =>
    simp only [List.forIn_nil, Pure.pure]
    exact ⟨(by intro h; cases h), fun _ _ hb => nomatch hb⟩
  | cons b bs ih =>
    simp only [List.forIn_cons, Bind.bind]
    by_cases hc : txsConflict accA accesses[sp + b]! = true
    · simp only [hc, ↓reduceIte, Pure.pure]
      exact ⟨(by intro h; cases h), fun h => by cases h⟩
    · have hcF : txsConflict accA accesses[sp + b]! = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, fun hnone x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hcF
      · exact ih.2 hnone x hmem

private theorem verify_a_loop (accesses : Array TxAccess) (w : Array Nat) (sp : Nat) (l : List Nat) :
    let res := forIn (m := Id) l ((none : Option Bool), ()) (fun a _ =>
      if accesses[sp + a]!.serial = true then ForInStep.done (some false, ())
      else
        match (forIn (m := Id) (List.range' (a + 1) ([a + 1:w.size] : Std.Legacy.Range).size 1)
            ((none : Option Bool), ()) (fun b _ =>
              if txsConflict accesses[sp + a]! accesses[sp + b]! = true then
                ForInStep.done (some false, ())
              else ForInStep.yield (none, ()))).1 with
        | some r => ForInStep.done (some r, ())
        | none => ForInStep.yield (none, ()))
    res.1 ≠ some true ∧
    (res.1 = none → ∀ a ∈ l,
      accesses[sp + a]!.serial = false ∧
      ∀ b, a < b → b < w.size → txsConflict accesses[sp + a]! accesses[sp + b]! = false) := by
  induction l with
  | nil =>
    simp only [List.forIn_nil, Pure.pure]
    exact ⟨(by intro h; cases h), fun _ _ ha => nomatch ha⟩
  | cons a as ih =>
    simp only [List.forIn_cons, Bind.bind]
    by_cases hser : accesses[sp + a]!.serial = true
    · simp only [hser, ↓reduceIte, Pure.pure]
      exact ⟨(by intro h; cases h), fun h => by cases h⟩
    · have hserF : accesses[sp + a]!.serial = false := Bool.eq_false_iff.mpr hser
      simp only [hserF, Bool.false_eq_true, ↓reduceIte]
      have hb := verify_b_loop accesses accesses[sp + a]! sp
        (List.range' (a + 1) ([a + 1:w.size] : Std.Legacy.Range).size 1)
      cases hbr : (forIn (m := Id) (List.range' (a + 1) ([a + 1:w.size] : Std.Legacy.Range).size 1)
          ((none : Option Bool), ()) (fun b _ =>
            if txsConflict accesses[sp + a]! accesses[sp + b]! = true then
              ForInStep.done (some false, ())
            else ForInStep.yield (none, ()))).1 with
      | some v =>
        simp only [Pure.pure]
        have hne : some v ≠ some true := by rw [← hbr]; exact hb.1
        exact ⟨hne, fun h => by cases h⟩
      | none =>
        refine ⟨ih.1, fun hnone x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · refine ⟨hserF, fun b hxb hbw => ?_⟩
          have hmemB : b ∈ List.range' (x + 1) ([x + 1:w.size] : Std.Legacy.Range).size 1 := by
            have hsz : ([x + 1:w.size] : Std.Legacy.Range).size = w.size - (x + 1) := by
              simp [Std.Legacy.Range.size]
            rw [hsz]
            exact List.mem_range'.mpr ⟨b - (x + 1), by omega, by omega⟩
          exact hb.2 hbr b hmemB
        · exact ih.2 hnone x hmem

private theorem verify_outer_loop (accesses : Array TxAccess) (waves : Array (Array Nat))
    (k m : Nat) (hkm : k + m = waves.size) :
    let res := forIn (m := Id) (List.range' k m 1) ((none : Option Bool), waveStart waves k) (fun wi __s =>
      let w := waves[wi]!
      if (w.size == 0) = true then ForInStep.done (some false, __s.2)
      else
        let startPos := __s.2
        let jRes := forIn (m := Id) (List.range' 0 ([:w.size] : Std.Legacy.Range).size 1)
          ((none : Option Bool), __s.2) (fun j __s' =>
            if __s'.2 ≥ accesses.size then ForInStep.done (some false, __s'.2)
            else if (w[j]! != accesses[__s'.2]!.txIdx) = true then ForInStep.done (some false, __s'.2)
            else ForInStep.yield (none, __s'.2 + 1))
        match jRes.1 with
        | some r => ForInStep.done (some r, jRes.2)
        | none =>
          if w.size ≥ 2 then
            match (forIn (m := Id) (List.range' 0 ([:w.size] : Std.Legacy.Range).size 1)
                ((none : Option Bool), ()) (fun a _ =>
                  if accesses[startPos + a]!.serial = true then ForInStep.done (some false, ())
                  else
                    match (forIn (m := Id) (List.range' (a + 1) ([a + 1:w.size] : Std.Legacy.Range).size 1)
                        ((none : Option Bool), ()) (fun b _ =>
                          if txsConflict accesses[startPos + a]! accesses[startPos + b]! = true then
                            ForInStep.done (some false, ())
                          else ForInStep.yield (none, ()))).1 with
                    | some r => ForInStep.done (some r, ())
                    | none => ForInStep.yield (none, ()))).1 with
            | some r => ForInStep.done (some r, jRes.2)
            | none => ForInStep.yield (none, jRes.2)
          else ForInStep.yield (none, jRes.2))
    res.1 ≠ some true ∧
    (res.1 = none →
      res.2 = waveStart waves waves.size ∧
      ∀ wi, k ≤ wi → wi < waves.size →
        let w := waves[wi]!
        let sp := waveStart waves wi
        w.size > 0 ∧
        sp + w.size ≤ accesses.size ∧
        (∀ j < w.size, w[j]! = accesses[sp + j]!.txIdx) ∧
        (w.size ≥ 2 → ∀ a < w.size,
          accesses[sp + a]!.serial = false ∧
          ∀ b, a < b → b < w.size → txsConflict accesses[sp + a]! accesses[sp + b]! = false)) := by
  induction m generalizing k with
  | zero =>
    have hkeq : k = waves.size := by omega
    subst hkeq
    simp only [List.range', List.forIn_nil, Pure.pure]
    exact ⟨(by intro h; cases h), fun _ => ⟨trivial, fun wi h1 h2 => by omega⟩⟩
  | succ m' ih =>
    rw [List.range'_succ]
    simp only [List.forIn_cons, Bind.bind]
    by_cases hw0 : (waves[k]!.size == 0) = true
    · simp only [hw0, ↓reduceIte, Pure.pure]
      exact ⟨(by intro h; cases h), fun h => by cases h⟩
    · have hw0F : (waves[k]!.size == 0) = false := Bool.eq_false_iff.mpr hw0
      have hwPos : waves[k]!.size > 0 := by
        have : waves[k]!.size ≠ 0 := fun h => hw0 (by simp [h])
        omega
      simp only [hw0F, Bool.false_eq_true, ↓reduceIte]
      have hszw : ([:waves[k]!.size] : Std.Legacy.Range).size = waves[k]!.size := by
        simp [Std.Legacy.Range.size]
      have hj := verify_j_loop accesses waves[k]!
        (List.range' 0 ([:waves[k]!.size] : Std.Legacy.Range).size 1) (waveStart waves k)
      cases hjr : (forIn (m := Id) (List.range' 0 ([:waves[k]!.size] : Std.Legacy.Range).size 1)
          ((none : Option Bool), waveStart waves k) (fun j __s' =>
            if __s'.2 ≥ accesses.size then ForInStep.done (some false, __s'.2)
            else if (waves[k]![j]! != accesses[__s'.2]!.txIdx) = true then ForInStep.done (some false, __s'.2)
            else ForInStep.yield (none, __s'.2 + 1))).1 with
      | some v =>
        simp only [Pure.pure]
        have hne : some v ≠ some true := by rw [← hjr]; exact hj.1
        exact ⟨hne, fun h => by cases h⟩
      | none =>
        obtain ⟨hjPos, hjAll⟩ := hj.2 hjr
        rw [List.length_range', hszw] at hjPos hjAll
        have hnextStart : (forIn (m := Id) (List.range' 0 ([:waves[k]!.size] : Std.Legacy.Range).size 1)
            ((none : Option Bool), waveStart waves k) (fun j __s' =>
              if __s'.2 ≥ accesses.size then ForInStep.done (some false, __s'.2)
              else if (waves[k]![j]! != accesses[__s'.2]!.txIdx) = true then ForInStep.done (some false, __s'.2)
              else ForInStep.yield (none, __s'.2 + 1))).2 = waveStart waves (k + 1) := by
          rw [hszw, hjPos]; rfl
        have hbound : waveStart waves k + waves[k]!.size ≤ accesses.size := by
          have ⟨hlt, _⟩ := hjAll (waves[k]!.size - 1) (by omega)
          omega
        have horder : ∀ j < waves[k]!.size, waves[k]![j]! = accesses[waveStart waves k + j]!.txIdx := by
          intro j hlt
          have ⟨_, heq⟩ := hjAll j hlt
          have hget : (List.range' 0 waves[k]!.size 1)[j]! = j := by
            rw [getElem!_pos _ j (by rw [List.length_range']; exact hlt)]
            simp
          rw [hget] at heq
          exact heq
        by_cases hge2 : waves[k]!.size ≥ 2
        · simp only [hge2, ↓reduceIte]
          have ha := verify_a_loop accesses waves[k]! (waveStart waves k)
            (List.range' 0 ([:waves[k]!.size] : Std.Legacy.Range).size 1)
          cases har : (forIn (m := Id) (List.range' 0 ([:waves[k]!.size] : Std.Legacy.Range).size 1)
              ((none : Option Bool), ()) (fun a _ =>
                if accesses[waveStart waves k + a]!.serial = true then ForInStep.done (some false, ())
                else
                  match (forIn (m := Id) (List.range' (a + 1) ([a + 1:waves[k]!.size] : Std.Legacy.Range).size 1)
                      ((none : Option Bool), ()) (fun b _ =>
                        if txsConflict accesses[waveStart waves k + a]! accesses[waveStart waves k + b]! = true then
                          ForInStep.done (some false, ())
                        else ForInStep.yield (none, ()))).1 with
                  | some r => ForInStep.done (some r, ())
                  | none => ForInStep.yield (none, ()))).1 with
          | some v =>
            simp only [Pure.pure]
            have hne : some v ≠ some true := by rw [← har]; exact ha.1
            exact ⟨hne, fun h => by cases h⟩
          | none =>
            rw [hnextStart]
            have ⟨hneT, hrec⟩ := ih (k + 1) (by omega)
            refine ⟨hneT, fun hnone => ?_⟩
            obtain ⟨hfin, hall⟩ := hrec hnone
            refine ⟨hfin, fun wi h1 h2 => ?_⟩
            by_cases hwk : wi = k
            · subst hwk
              refine ⟨hwPos, hbound, horder, fun _ a haLt => ?_⟩
              have hmemA : a ∈ List.range' 0 ([:waves[wi]!.size] : Std.Legacy.Range).size 1 := by
                rw [hszw]; exact (mem_range'_0_iff waves[wi]!.size a).mpr haLt
              exact ha.2 har a hmemA
            · exact hall wi (by omega) h2
        · simp only [hge2, ↓reduceIte]
          rw [hnextStart]
          have ⟨hneT, hrec⟩ := ih (k + 1) (by omega)
          refine ⟨hneT, fun hnone => ?_⟩
          obtain ⟨hfin, hall⟩ := hrec hnone
          refine ⟨hfin, fun wi h1 h2 => ?_⟩
          by_cases hwk : wi = k
          · subst hwk
            exact ⟨hwPos, hbound, horder, fun h2' => absurd h2' hge2⟩
          · exact hall wi (by omega) h2

/-- **Soundness of `verifyWavesConflictFree`**:
Whenever `verifyWavesConflictFree accesses waves = true`:
1. Every wave `wi < waves.size` is non-empty (`waves[wi]!.size > 0`).
2. Total elements across all waves equals `accesses.size` (`waveStart waves waves.size = accesses.size`).
3. Every wave preserves exact transaction order: `waves[wi]![j]! = accesses[waveStart waves wi + j]!.txIdx`.
4. For every parallel wave (`waves[wi]!.size ≥ 2`) and every pair `a < b < waves[wi]!.size`,
   `accesses[start + a]!.serial = false` and `txsConflict accesses[start + a]! accesses[start + b]! = false`! -/
theorem verifyWavesConflictFree_sound (accesses : Array TxAccess) (waves : Array (Array Nat))
    (hok : verifyWavesConflictFree accesses waves = true) :
    waveStart waves waves.size = accesses.size ∧
    ∀ wi < waves.size,
      let w := waves[wi]!
      let sp := waveStart waves wi
      w.size > 0 ∧
      sp + w.size ≤ accesses.size ∧
      (∀ j < w.size, w[j]! = accesses[sp + j]!.txIdx) ∧
      (w.size ≥ 2 → ∀ a < w.size,
        accesses[sp + a]!.serial = false ∧
        ∀ b, a < b → b < w.size → txsConflict accesses[sp + a]! accesses[sp + b]! = false) := by
  unfold verifyWavesConflictFree at hok
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range'] at hok
  have hsz : ([:waves.size] : Std.Legacy.Range).size = waves.size := by simp [Std.Legacy.Range.size]
  rw [hsz] at hok
  have houter := verify_outer_loop accesses waves 0 waves.size (by omega)
  let stepClean : Nat → Option Bool × Nat → Id (ForInStep (Option Bool × Nat)) := fun wi __s =>
      let w := waves[wi]!
      if (w.size == 0) = true then ForInStep.done (some false, __s.2)
      else
        let startPos := __s.2
        let jRes := forIn (m := Id) (List.range' 0 ([:w.size] : Std.Legacy.Range).size 1)
          ((none : Option Bool), __s.2) (fun j __s' =>
            if __s'.2 ≥ accesses.size then ForInStep.done (some false, __s'.2)
            else if (w[j]! != accesses[__s'.2]!.txIdx) = true then ForInStep.done (some false, __s'.2)
            else ForInStep.yield (none, __s'.2 + 1))
        match jRes.1 with
        | some r => ForInStep.done (some r, jRes.2)
        | none =>
          if w.size ≥ 2 then
            match (forIn (m := Id) (List.range' 0 ([:w.size] : Std.Legacy.Range).size 1)
                ((none : Option Bool), ()) (fun a _ =>
                  if accesses[startPos + a]!.serial = true then ForInStep.done (some false, ())
                  else
                    match (forIn (m := Id) (List.range' (a + 1) ([a + 1:w.size] : Std.Legacy.Range).size 1)
                        ((none : Option Bool), ()) (fun b _ =>
                          if txsConflict accesses[startPos + a]! accesses[startPos + b]! = true then
                            ForInStep.done (some false, ())
                          else ForInStep.yield (none, ()))).1 with
                    | some r => ForInStep.done (some r, ())
                    | none => ForInStep.yield (none, ()))).1 with
            | some r => ForInStep.done (some r, jRes.2)
            | none => ForInStep.yield (none, jRes.2)
          else ForInStep.yield (none, jRes.2)
  have hstepEq :
      (fun wi (__s : Option Bool × Nat) =>
        if (waves[wi]!.size == 0) = true then ForInStep.done (some false, __s.2)
        else
          let jRes := forIn (m := Id) (List.range' 0 ([:waves[wi]!.size] : Std.Legacy.Range).size 1)
            ((none : Option Bool), __s.2) (fun j __s' =>
              if __s'.2 ≥ accesses.size then ForInStep.done (some false, __s'.2)
              else if (waves[wi]![j]! != accesses[__s'.2]!.txIdx) = true then ForInStep.done (some false, __s'.2)
              else ForInStep.yield (none, __s'.2 + 1))
          Break.runK.match_1 (motive := fun _ => Id (ForInStep (Option Bool × Nat))) jRes.1
            (fun r => ForInStep.done (some r, jRes.2))
            (fun _ =>
              if waves[wi]!.size ≥ 2 then
                Break.runK.match_1 (motive := fun _ => Id (ForInStep (Option Bool × Nat)))
                  (forIn (m := Id) (List.range' 0 ([:waves[wi]!.size] : Std.Legacy.Range).size 1)
                    ((none : Option Bool), ()) (fun a _ =>
                      if accesses[__s.2 + a]!.serial = true then ForInStep.done (some false, ())
                      else
                        Break.runK.match_1 (motive := fun _ => Id (ForInStep (Option Bool × Unit)))
                          (forIn (m := Id) (List.range' (a + 1) ([a + 1:waves[wi]!.size] : Std.Legacy.Range).size 1)
                            ((none : Option Bool), ()) (fun b _ =>
                              if txsConflict accesses[__s.2 + a]! accesses[__s.2 + b]! = true then
                                ForInStep.done (some false, ())
                              else ForInStep.yield (none, ()))).1
                          (fun r => ForInStep.done (some r, ()))
                          (fun _ => ForInStep.yield (none, ())))).1
                  (fun r => ForInStep.done (some r, jRes.2))
                  (fun _ => ForInStep.yield (none, jRes.2))
              else ForInStep.yield (none, jRes.2))) = stepClean := by
    funext wi __s
    dsimp only [stepClean]
    by_cases hw0 : (waves[wi]!.size == 0) = true
    · simp only [hw0, ↓reduceIte]
    · have hw0F : (waves[wi]!.size == 0) = false := Bool.eq_false_iff.mpr hw0
      simp only [hw0F, Bool.false_eq_true, ↓reduceIte]
      cases (forIn (m := Id) (List.range' 0 ([:waves[wi]!.size] : Std.Legacy.Range).size 1)
        ((none : Option Bool), __s.2) (fun j __s' =>
          if __s'.2 ≥ accesses.size then ForInStep.done (some false, __s'.2)
          else if (waves[wi]![j]! != accesses[__s'.2]!.txIdx) = true then ForInStep.done (some false, __s'.2)
          else ForInStep.yield (none, __s'.2 + 1))).1 with
      | some r => rfl
      | none =>
        by_cases h2 : waves[wi]!.size ≥ 2
        · simp only [h2, ↓reduceIte]
          have haEq :
              (fun a (_ : Option Bool × Unit) =>
                if accesses[__s.2 + a]!.serial = true then ForInStep.done (some false, ())
                else
                  Break.runK.match_1 (motive := fun _ => Id (ForInStep (Option Bool × Unit)))
                    (forIn (m := Id) (List.range' (a + 1) ([a + 1:waves[wi]!.size] : Std.Legacy.Range).size 1)
                      ((none : Option Bool), ()) (fun b _ =>
                        if txsConflict accesses[__s.2 + a]! accesses[__s.2 + b]! = true then
                          ForInStep.done (some false, ())
                        else ForInStep.yield (none, ()))).1
                    (fun r => ForInStep.done (some r, ()))
                    (fun _ => ForInStep.yield (none, ()))) =
              (fun a (_ : Option Bool × Unit) =>
                if accesses[__s.2 + a]!.serial = true then ForInStep.done (some false, ())
                else
                  match (forIn (m := Id) (List.range' (a + 1) ([a + 1:waves[wi]!.size] : Std.Legacy.Range).size 1)
                    ((none : Option Bool), ()) (fun b _ =>
                      if txsConflict accesses[__s.2 + a]! accesses[__s.2 + b]! = true then
                        ForInStep.done (some false, ())
                      else ForInStep.yield (none, ()))).1 with
                  | some r => ForInStep.done (some r, ())
                  | none => ForInStep.yield (none, ())) := by
            funext a _
            by_cases hs : accesses[__s.2 + a]!.serial = true
            · simp only [hs, ↓reduceIte]
            · have hsF : accesses[__s.2 + a]!.serial = false := Bool.eq_false_iff.mpr hs
              simp only [hsF, Bool.false_eq_true, ↓reduceIte]
              cases (forIn (m := Id) (List.range' (a + 1) ([a + 1:waves[wi]!.size] : Std.Legacy.Range).size 1)
                ((none : Option Bool), ()) (fun b _ =>
                  if txsConflict accesses[__s.2 + a]! accesses[__s.2 + b]! = true then
                    ForInStep.done (some false, ())
                  else ForInStep.yield (none, ()))).1 <;> rfl
          rw [haEq]
          have hbrk : ∀ (x : Option Bool) (f : Bool → ForInStep (Option Bool × Nat)) (g : ForInStep (Option Bool × Nat)),
              Break.runK.match_1 (motive := fun _ => Id (ForInStep (Option Bool × Nat))) x f (fun _ => g) =
              match x with | some r => f r | none => g := fun x _ _ => by cases x <;> rfl
          rw [hbrk]
          rfl
        · simp only [h2, ↓reduceIte]
  rw [hstepEq] at hok
  let outerRes := forIn (m := Id) (List.range' 0 waves.size 1) ((none : Option Bool), 0) stepClean
  cases hfst : outerRes.1 with
  | some v =>
    change Break.runK.match_1 (motive := fun _ => Id Bool) outerRes.1 (fun r => r) (fun _ => outerRes.2 == accesses.size) = true at hok
    rw [hfst] at hok
    have hv : v = true := hok
    have hne : outerRes.1 ≠ some true := houter.1
    rw [hfst, hv] at hne
    exact absurd rfl hne
  | none =>
    change Break.runK.match_1 (motive := fun _ => Id Bool) outerRes.1 (fun r => r) (fun _ => outerRes.2 == accesses.size) = true at hok
    rw [hfst] at hok
    have heqSnd : outerRes.2 = accesses.size := beq_iff_eq.mp hok
    have hres2 := houter.2 hfst
    have hws : waveStart waves waves.size = accesses.size := hres2.1.symm.trans heqSnd
    exact ⟨hws, fun wi hwi => hres2.2 wi (Nat.zero_le _) hwi⟩

-- ---- `buildWaves` & `computeWaveStats` Invariants ----

theorem buildWaves_empty : buildWaves #[] = #[] := by
  unfold buildWaves
  simp [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]

theorem buildWaves_singleton_serial (a : TxAccess) (hser : a.serial = true) :
    buildWaves #[a] = #[#[a.txIdx]] := by
  unfold buildWaves
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Array.size_singleton]
  have h1 : List.range' 0 ((1 - 0 + 1 - 1) / 1) 1 = [0] := by decide
  rw [h1]
  simp [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure, hser]

/-- Universal bounds on `computeWaveStats waves`:
- `numWaves = waves.size`
- `parallelizableTxs ≤ totalTxs`
- `maxWaveWidth ≤ totalTxs`
- Every wave `i < waves.size` has `waves[i]!.size ≤ maxWaveWidth`. -/
theorem computeWaveStats_invariants (waves : Array (Array Nat)) :
    let st := computeWaveStats waves
    st.numWaves = waves.size ∧
    st.parallelizableTxs ≤ st.totalTxs ∧
    st.maxWaveWidth ≤ st.totalTxs ∧
    (∀ i < waves.size, waves[i]!.size ≤ st.maxWaveWidth) := by
  unfold computeWaveStats
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([:waves.size] : Std.Legacy.Range).size = waves.size := by simp [Std.Legacy.Range.size]
  rw [hsz]
  have hloop : ∀ (l : List Nat) (tot maxW par : Nat),
      par ≤ tot → maxW ≤ tot →
      let res := forIn (m := Id) l (tot, maxW, par) (fun i __s =>
        let w := waves[i]!.size
        let tot' := __s.1 + w
        let maxW' := if w > __s.2.1 then w else __s.2.1
        let par' := if w ≥ 2 then __s.2.2 + w else __s.2.2
        ForInStep.yield (tot', maxW', par'))
      res.2.2 ≤ res.1 ∧ res.2.1 ≤ res.1 ∧ maxW ≤ res.2.1 ∧
      (∀ i ∈ l, waves[i]!.size ≤ res.2.1) := by
    intro l
    induction l with
    | nil =>
      intro tot maxW par hp hm
      simp only [List.forIn_nil, Pure.pure]
      exact ⟨hp, hm, Nat.le_refl _, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro tot maxW par hp hm
      simp only [List.forIn_cons, Bind.bind]
      let w := waves[x]!.size
      have hp' : (if w ≥ 2 then par + w else par) ≤ tot + w := by split <;> omega
      have hm' : (if w > maxW then w else maxW) ≤ tot + w := by split <;> omega
      have hmax_ge : maxW ≤ (if w > maxW then w else maxW) := by split <;> omega
      have hw_le : w ≤ (if w > maxW then w else maxW) := by split <;> omega
      have hrec := ih (tot + w) (if w > maxW then w else maxW) (if w ≥ 2 then par + w else par) hp' hm'
      refine ⟨hrec.1, hrec.2.1, Nat.le_trans hmax_ge hrec.2.2.1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact Nat.le_trans hw_le hrec.2.2.1
      · exact hrec.2.2.2 i hmem
  have hstep :
      (fun (i : Nat) (__s : Nat × Nat × Nat) =>
        let w := waves[i]!.size
        let tot := __s.1 + w
        let maxW := if w > __s.2.1 then w else __s.2.1
        let par := if w ≥ 2 then __s.2.2 + w else __s.2.2
        ForInStep.yield (tot, maxW, par)) =
      (fun (i : Nat) (__s : Nat × Nat × Nat) =>
        if waves[i]!.size > __s.2.1 then
          if waves[i]!.size ≥ 2 then
            ForInStep.yield (__s.1 + waves[i]!.size, waves[i]!.size, __s.2.2 + waves[i]!.size)
          else ForInStep.yield (__s.1 + waves[i]!.size, waves[i]!.size, __s.2.2)
        else
          if waves[i]!.size ≥ 2 then
            ForInStep.yield (__s.1 + waves[i]!.size, __s.2.1, __s.2.2 + waves[i]!.size)
          else ForInStep.yield (__s.1 + waves[i]!.size, __s.2.1, __s.2.2)) := by
    funext i __s
    by_cases h1 : waves[i]!.size > __s.2.1 <;> by_cases h2 : waves[i]!.size ≥ 2 <;> simp [h1, h2]
  have hres := hloop (List.range' 0 waves.size 1) 0 0 0 (Nat.le_refl 0) (Nat.le_refl 0)
  rw [hstep] at hres
  exact ⟨trivial, hres.1, hres.2.1, fun i hi => hres.2.2.2 i ((mem_range'_0_iff waves.size i).mpr hi)⟩

/-- `decodeWorkerOutcomes` rejects any truncated payload `< 12` bytes. -/
theorem decodeWorkerOutcomes_rejects_short (b : ByteArray) (h : b.size < 12) :
    decodeWorkerOutcomes b = none := by
  unfold decodeWorkerOutcomes
  simp [Id.run, Pure.pure, h]

/-- Empty worker outcome payload has exact length 12 bytes and round-trips through `decodeWorkerOutcomes`. -/
theorem encodeDecodeWorkerOutcomes_empty :
    (encodeWorkerOutcomes #[]).size = 12 ∧
    decodeWorkerOutcomes (encodeWorkerOutcomes #[]) = some #[] := by
  have henc : encodeWorkerOutcomes #[] =
      Fast.push32 (Fast.push32 (Fast.push32 (ByteArray.emptyWithCapacity 512) (0x31584550 : UInt32).toUInt64) 0)
        (0x31444E45 : UInt32).toUInt64 := by
    unfold encodeWorkerOutcomes
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Array.size_empty]
    rfl
  rw [henc]
  refine ⟨by decide, ?_⟩
  let payload := Fast.push32 (Fast.push32 (Fast.push32 (ByteArray.emptyWithCapacity 512) (0x31584550 : UInt32).toUInt64) 0)
    (0x31444E45 : UInt32).toUInt64
  have hsz : payload.size = 12 := by decide
  have h0 : Fast.le32 payload 0 = (0x31584550 : UInt32).toUInt64 := by decide
  have h4 : Fast.le32 payload 4 = 0 := by decide
  have h8 : Fast.le32 payload 8 = (0x31444E45 : UInt32).toUInt64 := by decide
  have hgen : ∀ (b : ByteArray),
      b.size = 12 →
      Fast.le32 b 0 = (0x31584550 : UInt32).toUInt64 →
      Fast.le32 b 4 = 0 →
      Fast.le32 b 8 = (0x31444E45 : UInt32).toUInt64 →
      decodeWorkerOutcomes b = some #[] := by
    intro b hbs hb0 hb4 hb8
    unfold decodeWorkerOutcomes
    simp only [Id.run, Pure.pure, Bind.bind, hbs, hb0, hb4,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    have hlt : ¬ (12 < 12) := by omega
    simp only [hlt, ↓reduceIte]
    rw [show List.range' 0 (((0 : UInt64).toNat - 0 + 1 - 1) / 1) 1 = [] from rfl]
    change (if (((0x31584550 : UInt32).toUInt64).toUInt32 != (0x31584550 : UInt32)) = true then none
            else if (8 + 4 != 12) = true then none
            else if ((Fast.le32 b 8).toUInt32 != (0x31444E45 : UInt32)) = true then none
            else some #[]) = some #[]
    rw [hb8]
    simp
  exact hgen payload hsz h0 h4 h8

/-- `scheduleCheckpoint` cleanly rejects invalid checkpoint blobs. -/
theorem scheduleCheckpoint_invalid_blob (blob : ByteArray) (perTxLoaded : Array (Array InputVersion))
    (herr : (Sui.index blob).err ≠ 0) :
    scheduleCheckpoint blob perTxLoaded = (#[], ⟨0, 0, 0, 0⟩) := by
  unfold scheduleCheckpoint
  have hb : ((Sui.index blob).err != 0) = true := bne_iff_ne.mpr herr
  simp [Id.run, Pure.pure, hb]

-- ============================================================================
-- SECTION 2: `Sui.HistoryFetch` — Certified Verification, Roaring Bitmap & ISO-8601
-- ============================================================================

open Sui.HistoryFetch

/-- `verifyAgainstCertifiedDigest` rejects non-32-byte IDs, non-32-byte digests, and invalid BCS. -/
theorem verifyAgainstCertifiedDigest_rejects_malformed
    (objectBcs expectedId : ByteArray) (expectedVer : Option UInt64) (expectedDigest : ByteArray) :
    (expectedId.size ≠ 32 →
      verifyAgainstCertifiedDigest objectBcs expectedId expectedVer expectedDigest = .err .objectIdMismatch) ∧
    (expectedId.size = 32 → expectedDigest.size ≠ 32 →
      verifyAgainstCertifiedDigest objectBcs expectedId expectedVer expectedDigest = .err .objectDigestMismatch) ∧
    (expectedId.size = 32 → expectedDigest.size = 32 → Sui.parseObjectBcs objectBcs = none →
      verifyAgainstCertifiedDigest objectBcs expectedId expectedVer expectedDigest =
        .err (.parseError "invalid Object BCS")) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    unfold verifyAgainstCertifiedDigest
    have hb : (expectedId.size != 32) = true := bne_iff_ne.mpr hne
    simp [Id.run, Pure.pure, hb]
  · intro hid hne
    unfold verifyAgainstCertifiedDigest
    have hb : (expectedDigest.size != 32) = true := bne_iff_ne.mpr hne
    simp [Id.run, Pure.pure, hid, hb]
  · intro hid hdig hnone
    unfold verifyAgainstCertifiedDigest
    simp [Id.run, Pure.pure, hid, hdig, hnone]

/-- **Full Cryptographic Soundness of `verifyAgainstCertifiedDigest`**:
returning `.ok vo` guarantees:
1. `expectedId.size = 32` and `expectedDigest.size = 32`.
2. `Sui.parseObjectBcs objectBcs = some po` for a parsed object `po` with `po.id = expectedId`.
3. Whenever `expectedVer = some v`, `po.version = v`.
4. Exact BLAKE2b-256 object digest match: `Sui.objectDigest objectBcs ⟨0, objectBcs.size⟩ = expectedDigest`.
5. The returned `VerifiedObject` carries exact `vo.id = expectedId`, `vo.version = po.version`, and
   `vo.digest = expectedDigest`. -/
theorem verifyAgainstCertifiedDigest_sound
    (objectBcs expectedId : ByteArray) (expectedVer : Option UInt64) (expectedDigest : ByteArray)
    (vo : Sui.VerifiedObject)
    (hok : verifyAgainstCertifiedDigest objectBcs expectedId expectedVer expectedDigest = .ok vo) :
    expectedId.size = 32 ∧
    expectedDigest.size = 32 ∧
    ∃ po, Sui.parseObjectBcs objectBcs = some po ∧
      po.id = expectedId ∧
      (∀ v, expectedVer = some v → po.version = v) ∧
      Sui.objectDigest objectBcs ⟨0, objectBcs.size⟩ = expectedDigest ∧
      vo.id = expectedId ∧ vo.version = po.version ∧ vo.digest = expectedDigest := by
  unfold verifyAgainstCertifiedDigest at hok
  simp only [Id.run, Pure.pure] at hok
  by_cases hid : expectedId.size = 32
  · simp only [hid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hdig : expectedDigest.size = 32
    · simp only [hdig, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
      cases hp : Sui.parseObjectBcs objectBcs with
      | none => simp [hp] at hok
      | some po =>
        simp only [hp] at hok
        by_cases hEqId : bytesEq po.id expectedId = true
        · simp only [hEqId, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          have hpoId : po.id = expectedId := (bytesEq_iff po.id expectedId).mp hEqId
          have hver : ∀ v, expectedVer = some v → po.version = v := by
            intro v hv
            rw [hv] at hok
            by_cases hveq : po.version = v
            · exact hveq
            · have hb : (po.version != v) = true := bne_iff_ne.mpr hveq
              simp [hb] at hok
          have hdigCheck :
              (if !(bytesEq (Sui.objectDigest objectBcs ⟨0, objectBcs.size⟩) expectedDigest) = true then
                Sui.ObjectVerifyResult.err .objectDigestMismatch
              else .ok ⟨po.id, po.version, Sui.objectDigest objectBcs ⟨0, objectBcs.size⟩,
                po.owner, po.ownerBcs, po.typeTag, po.bcsContents, po.previousTransaction,
                po.storageRebate, po.hasPublicTransfer, po.isPackage, 0, 0⟩) = .ok vo := by
            cases hv : expectedVer with
            | none => simpa [hv] using hok
            | some w =>
              have hveq : po.version = w := hver w hv
              simpa [hv, hveq] using hok
          by_cases hEqDig : bytesEq (Sui.objectDigest objectBcs ⟨0, objectBcs.size⟩) expectedDigest = true
          · simp only [hEqDig] at hdigCheck
            have hDigEq : Sui.objectDigest objectBcs ⟨0, objectBcs.size⟩ = expectedDigest :=
              (bytesEq_iff _ _).mp hEqDig
            cases hdigCheck
            exact ⟨hid, hdig, po, rfl, hpoId, hver, hDigEq, hpoId, rfl, hDigEq⟩
          · have hF : bytesEq (Sui.objectDigest objectBcs ⟨0, objectBcs.size⟩) expectedDigest = false :=
              Bool.eq_false_iff.mpr hEqDig
            simp [hF] at hdigCheck
        · have hF : bytesEq po.id expectedId = false := Bool.eq_false_iff.mpr hEqId
          simp [hF] at hok
    · have hb : (expectedDigest.size != 32) = true := bne_iff_ne.mpr hdig
      simp [hb] at hok
  · have hb : (expectedId.size != 32) = true := bne_iff_ne.mpr hid
    simp [hb] at hok

/-- `verifyFetchedObjectProof` delegates identically to `Sui.verifyObject`. -/
theorem verifyFetchedObjectProof_spec (tc : Sui.TrustedCommittee)
    (summaryBcs sigBcs contentsBcs effectsBcs objectBcs : ByteArray)
    (expectedId : Option ByteArray) (expectedVer : Option UInt64) :
    verifyFetchedObjectProof tc summaryBcs sigBcs contentsBcs effectsBcs objectBcs expectedId expectedVer =
      Sui.verifyObject tc summaryBcs sigBcs contentsBcs effectsBcs objectBcs expectedId expectedVer :=
  rfl

/-- `verifyFetchedObjectFromCheckpointBlob` rejects invalid object BCS, invalid checkpoint blobs,
and checkpoints containing zero transactions. -/
theorem verifyFetchedObjectFromCheckpointBlob_guards (tc : Sui.TrustedCommittee)
    (cpBlob objectBcs : ByteArray) (expectedId : Option ByteArray) (expectedVer : Option UInt64) :
    (Sui.parseObjectBcs objectBcs = none →
      verifyFetchedObjectFromCheckpointBlob tc cpBlob objectBcs expectedId expectedVer =
        .err (.parseError "invalid Object BCS")) ∧
    (∀ po, Sui.parseObjectBcs objectBcs = some po → (Sui.index cpBlob).err ≠ 0 →
      verifyFetchedObjectFromCheckpointBlob tc cpBlob objectBcs expectedId expectedVer =
        .err (.parseError ("invalid checkpoint blob: " ++ Bcs.errName (Sui.index cpBlob).err))) ∧
    (∀ po, Sui.parseObjectBcs objectBcs = some po → (Sui.index cpBlob).err = 0 →
      (Sui.index cpBlob).idx.txs.size = 0 →
      verifyFetchedObjectFromCheckpointBlob tc cpBlob objectBcs expectedId expectedVer =
        .err .txNotInCheckpoint) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnone
    unfold verifyFetchedObjectFromCheckpointBlob
    simp [Id.run, Pure.pure, hnone]
  · intro po hp herr
    unfold verifyFetchedObjectFromCheckpointBlob
    have hb : ((Sui.index cpBlob).err != 0) = true := bne_iff_ne.mpr herr
    simp [Id.run, Pure.pure, hp, hb]
  · intro po hp herr h0
    unfold verifyFetchedObjectFromCheckpointBlob
    simp [Id.run, Pure.pure, Bind.bind, hp, herr, h0,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]

/-- `encodeSignersRoaring`: exact 8-byte empty RoaringBitmap (cookie `12346`, 0 containers)
and exact size `16 + 2 * signers.size` for any non-empty signer array. -/
theorem encodeSignersRoaring_empty :
    (encodeSignersRoaring #[]).size = 8 ∧
    Fast.le32 (encodeSignersRoaring #[]) 0 = 12346 ∧
    Fast.le32 (encodeSignersRoaring #[]) 4 = 0 := by
  have heq : encodeSignersRoaring #[] =
      Fast.push32 (Fast.push32 (ByteArray.emptyWithCapacity 8) 12346) 0 := rfl
  rw [heq]
  decide

theorem encodeSignersRoaring_nonempty_size (signers : Array UInt16) (hne : signers.size > 0) :
    (encodeSignersRoaring signers).size = 16 + 2 * signers.size := by
  unfold encodeSignersRoaring
  have hneF : (signers.size == 0) = false := beq_false_of_ne (by omega)
  simp only [Id.run, Pure.pure, Bind.bind, hneF, Bool.false_eq_true, ↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([:signers.size] : Std.Legacy.Range).size = signers.size := by simp [Std.Legacy.Range.size]
  rw [hsz]
  have hloop : ∀ (l : List Nat) (b : ByteArray),
      ((forIn (m := Id) l b (fun i out =>
        let v : UInt64 := signers[i]!.toUInt64
        ForInStep.yield ((out.push (v &&& (0xff : UInt64)).toUInt8).push
          ((v >>> (8 : UInt64)) &&& (0xff : UInt64)).toUInt8))).run).size =
        b.size + 2 * l.length := by
    intro l
    induction l with
    | nil => intro b; simp [List.forIn_nil, Pure.pure, Id.run]
    | cons x xs ih =>
      intro b
      simp only [List.forIn_cons, Bind.bind, List.length_cons]
      have hrec := ih ((b.push (signers[x]!.toUInt64 &&& (0xff : UInt64)).toUInt8).push
        ((signers[x]!.toUInt64 >>> (8 : UInt64)) &&& (0xff : UInt64)).toUInt8)
      rw [ByteArray.size_push, ByteArray.size_push] at hrec
      simp only [Id.run] at hrec ⊢
      omega
  have hres := hloop (List.range' 0 signers.size 1)
    (Fast.push32
      (((((Fast.push32 (Fast.push32 (ByteArray.emptyWithCapacity (16 + signers.size * 2)) 12346) 1).push 0).push 0).push
        ((signers.size - 1).toUInt64 &&& (0xff : UInt64)).toUInt8).push
        (((signers.size - 1).toUInt64 >>> (8 : UInt64)) &&& (0xff : UInt64)).toUInt8) 16)
  rw [List.length_range'] at hres
  have hpre : (Fast.push32
      (((((Fast.push32 (Fast.push32 (ByteArray.emptyWithCapacity (16 + signers.size * 2)) 12346) 1).push 0).push 0).push
        ((signers.size - 1).toUInt64 &&& (0xff : UInt64)).toUInt8).push
        (((signers.size - 1).toUInt64 >>> (8 : UInt64)) &&& (0xff : UInt64)).toUInt8) 16).size = 16 := by
    have h0 : (ByteArray.emptyWithCapacity (16 + signers.size * 2)).size = 0 := rfl
    simp [Fast.push32, Fast.push16, ByteArray.size_push, h0]
  rw [hpre] at hres
  exact hres

private theorem id_run_eq {α : Type} (x : Id α) : Id.run x = x := rfl

private theorem if_pos_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem if_neg_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- `parseIso8601Ms` rejects any string shorter than 20 UTF-8 bytes. -/
theorem parseIso8601Ms_rejects_short (s : String) (h : s.toUTF8.size < 20) :
    parseIso8601Ms s = none := by
  unfold parseIso8601Ms
  rw [id_run_eq]
  change (if s.toUTF8.size < 20 then (none : Option UInt64) else _) = none
  rw [if_pos_eq h]

/-- `parseIso8601Ms` rejects any string of length ≥ 20 whose mandatory ISO-8601 delimiters
(`-` at 4, `-` at 7, `T`/`t` at 10, `:` at 13, `:` at 16) are malformed. -/
theorem parseIso8601Ms_rejects_bad_separators (s : String) (hlen : s.toUTF8.size ≥ 20)
    (hbad : (s.toUTF8[4]! != 45 || s.toUTF8[7]! != 45 ||
      (s.toUTF8[10]! != 84 && s.toUTF8[10]! != 116) ||
      s.toUTF8[13]! != 58 || s.toUTF8[16]! != 58) = true) :
    parseIso8601Ms s = none := by
  unfold parseIso8601Ms
  rw [id_run_eq]
  have hnotlt : ¬ (s.toUTF8.size < 20) := by omega
  change (if s.toUTF8.size < 20 then (none : Option UInt64)
          else if (s.toUTF8[4]! != 45 || s.toUTF8[7]! != 45 ||
            (s.toUTF8[10]! != 84 && s.toUTF8[10]! != 116) ||
            s.toUTF8[13]! != 58 || s.toUTF8[16]! != 58) = true then none
          else _) = none
  rw [if_neg_eq hnotlt, if_pos_eq hbad]

/-- `jsonGetString` and `jsonFirstArrayElem` reject any offset at or past the end of buffer `b`. -/
theorem json_nav_rejects_oob (b : ByteArray) (off : Nat) (hoob : JwtJson.ws b off ≥ b.size) :
    jsonGetString b off = none ∧
    jsonFirstArrayElem b off = none := by
  have hge : (decide (JwtJson.ws b off ≥ b.size) || b[JwtJson.ws b off]! != 34) = true := by
    simp [hoob]
  have hgeArr : (decide (JwtJson.ws b off ≥ b.size) || b[JwtJson.ws b off]! != 91) = true := by
    simp [hoob]
  constructor
  · unfold jsonGetString; simp [hge]
  · unfold jsonFirstArrayElem; simp [hgeArr]

/-- `Sui.HistoryFetch.idDeepBook` is byte-for-byte identical to `Sui.Exec.idDeepbook` (32 bytes). -/
theorem idDeepBook_eq_idDeepbook :
    Sui.HistoryFetch.idDeepBook = Sui.Exec.idDeepbook ∧
    Sui.HistoryFetch.idDeepBook.size = 32 := by
  have hzero : ∀ (n cap : Nat),
      (Fast.zeroed n cap).size = n ∧ ∀ i < n, (Fast.zeroed n cap)[i]! = 0 := by
    intro n cap
    unfold Fast.zeroed Fast.pushZeros
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
    have hsz : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
    rw [hsz]
    have hloop : ∀ (l : List Nat) (b : ByteArray),
        ((forIn (m := Id) l b (fun _ out => ForInStep.yield (out.push 0))).run).size = b.size + l.length ∧
        ∀ i < b.size + l.length,
          ((forIn (m := Id) l b (fun _ out => ForInStep.yield (out.push 0))).run)[i]! =
            if i < b.size then b[i]! else 0 := by
      intro l
      induction l with
      | nil =>
        intro b
        simp only [List.forIn_nil, Pure.pure, Id.run, List.length_nil, Nat.add_zero]
        exact ⟨trivial, fun i hi => by simp [hi]⟩
      | cons _ xs ih =>
        intro b
        simp only [List.forIn_cons, Bind.bind, List.length_cons]
        have ⟨h1, h2⟩ := ih (b.push 0)
        rw [ByteArray.size_push] at h1 h2
        refine ⟨by simp only [Id.run] at h1 ⊢; omega, fun i hi => ?_⟩
        have h2i := h2 i (by omega)
        simp only [Id.run] at h2i ⊢
        rw [h2i]
        by_cases hlt : i < b.size
        · have hlt' : i < b.size + 1 := by omega
          have hltp : i < (b.push 0).size := by rw [ByteArray.size_push]; omega
          simp only [hlt, hlt', ↓reduceIte]
          rw [getElem!_pos _ i hltp, getElem!_pos _ i hlt, byteArray_getElem_push b 0 i hltp]
          simp [hlt]
        · by_cases heq : i = b.size
          · subst heq
            have hlt' : b.size < b.size + 1 := by omega
            have hltp : b.size < (b.push 0).size := by rw [ByteArray.size_push]; omega
            simp only [Nat.lt_irrefl, hlt', ↓reduceIte]
            rw [getElem!_pos _ b.size hltp, byteArray_getElem_push b 0 b.size hltp]
            simp
          · have hnot : ¬ (i < b.size + 1) := by omega
            simp [hlt, hnot]
    have hres := hloop (List.range' 0 n 1) (ByteArray.emptyWithCapacity (if cap > n then cap else n))
    have h0 : (ByteArray.emptyWithCapacity (if cap > n then cap else n)).size = 0 := rfl
    rw [h0, List.length_range'] at hres
    simp only [Id.run] at hres
    exact ⟨by omega, fun i hi => by simpa using hres.2 i (by omega)⟩
  have h32 := hzero 32 32
  have h30 := hzero 30 32
  have hsz1 : Sui.HistoryFetch.idDeepBook.size = 32 := by
    unfold Sui.HistoryFetch.idDeepBook
    simp [Id.run, Pure.pure, ByteArray.size_set!, h32.1]
  have hsz2 : Sui.Exec.idDeepbook.size = 32 := by
    unfold Sui.Exec.idDeepbook shortId
    rw [ByteArray.size_push, ByteArray.size_push, h30.1]
  refine ⟨?_, hsz1⟩
  apply Proofs.byteArray_ext
  apply Array.ext
  · change Sui.HistoryFetch.idDeepBook.size = Sui.Exec.idDeepbook.size
    rw [hsz1, hsz2]
  · intro i h1 h2
    have hi : i < 32 := by change i < Sui.HistoryFetch.idDeepBook.size at h1; omega
    have hg1 : Sui.HistoryFetch.idDeepBook.data[i]'h1 = Sui.HistoryFetch.idDeepBook[i]! := by
      rw [getElem!_pos _ i (by rw [hsz1]; exact hi)]; rfl
    have hg2 : Sui.Exec.idDeepbook.data[i]'h2 = Sui.Exec.idDeepbook[i]! := by
      rw [getElem!_pos _ i (by rw [hsz2]; exact hi)]; rfl
    rw [hg1, hg2]
    have hset_get : ∀ (b : ByteArray) (idx : Nat) (v : UInt8) (j : Nat),
        idx < b.size → j < b.size → (b.set! idx v)[j]! = if j = idx then v else b[j]! := by
      intro b idx v j hidx hj
      have hsb : (b.set! idx v).size = b.size := by simp [ByteArray.size_set!]
      rw [getElem!_pos _ j (by rw [hsb]; exact hj), getElem!_pos _ j hj]
      cases b with
      | mk d =>
        change j < d.size at hj
        have hjs : j < (d.setIfInBounds idx v).size := by rw [Array.size_setIfInBounds]; exact hj
        change (d.setIfInBounds idx v)[j]'hjs = if j = idx then v else d[j]'hj
        rw [Array.getElem_setIfInBounds]
        · by_cases hje : j = idx <;> simp [hje, Ne.symm]
        · exact hj
    have hlhs : Sui.HistoryFetch.idDeepBook[i]! =
        if i = 31 then (0xe9 : UInt8) else if i = 30 then (0xde : UInt8) else 0 := by
      unfold Sui.HistoryFetch.idDeepBook
      simp only [Id.run, Pure.pure]
      rw [hset_get _ 31 0xe9 i (by rw [ByteArray.size_set!, h32.1]; omega)
            (by rw [ByteArray.size_set!, h32.1]; exact hi)]
      by_cases h31 : i = 31
      · simp [h31]
      · simp only [h31, ↓reduceIte]
        rw [hset_get _ 30 0xde i (by rw [h32.1]; omega) (by rw [h32.1]; exact hi)]
        by_cases h30e : i = 30
        · simp [h30e]
        · simp only [h30e, ↓reduceIte]; exact h32.2 i hi
    have hrhs : Sui.Exec.idDeepbook[i]! =
        if i = 31 then (0xe9 : UInt8) else if i = 30 then (0xde : UInt8) else 0 := by
      unfold Sui.Exec.idDeepbook shortId
      have hlt2 : i < (((Fast.zeroed 30 32).push (0xdee9 / 256).toUInt8).push (0xdee9 % 256).toUInt8).size := by
        rw [ByteArray.size_push, ByteArray.size_push, h30.1]; omega
      rw [getElem!_pos _ i hlt2, byteArray_getElem_push _ _ i hlt2]
      by_cases h31 : i = 31
      · subst h31
        have hn : ¬ (31 < ((Fast.zeroed 30 32).push (0xdee9 / 256).toUInt8).size) := by
          rw [ByteArray.size_push, h30.1]; omega
        simp only [hn, ↓reduceDIte, ↓reduceIte]; rfl
      · have hlt1 : i < ((Fast.zeroed 30 32).push (0xdee9 / 256).toUInt8).size := by
          rw [ByteArray.size_push, h30.1]; omega
        simp only [h31, hlt1, ↓reduceDIte, ↓reduceIte]
        rw [byteArray_getElem_push _ _ i hlt1]
        by_cases h30e : i = 30
        · subst h30e
          have hn0 : ¬ (30 < (Fast.zeroed 30 32).size) := by rw [h30.1]; omega
          simp only [hn0, ↓reduceDIte, ↓reduceIte]; rfl
        · have hlt0 : i < (Fast.zeroed 30 32).size := by rw [h30.1]; omega
          simp only [h30e, hlt0, ↓reduceDIte, ↓reduceIte]
          have := h30.2 i (by omega)
          rw [getElem!_pos _ i hlt0] at this
          exact this
    rw [hlhs, hrhs]

/-- `extractPackageLinkageIds` returns `#[]` on any bytes that fail `MovePackageView.parseFromObject`. -/
theorem extractPackageLinkageIds_invalid (raw : ByteArray)
    (hnone : MovePackageView.parseFromObject raw = none) :
    extractPackageLinkageIds raw = #[] := by
  unfold extractPackageLinkageIds
  simp [Id.run, Pure.pure, hnone]

/-- Offline fetcher config disables network access; `FetchStats.empty` has all counters zero. -/
theorem config_and_stats_invariants :
    Config.offline.enabled = false ∧
    Config.default.enabled = true ∧
    FetchStats.empty.pkgsVerified = 0 ∧
    FetchStats.empty.objsVerified = 0 ∧
    FetchStats.empty.verifiedByBls = 0 ∧
    FetchStats.empty.verifiedByDigest = 0 ∧
    FetchStats.empty.refused = 0 ∧
    FetchStats.empty.netRequests = 0 := by
  simp [Config.offline, Config.default, FetchStats.empty]

end Proofs.SuiExec.ParallelHistory
