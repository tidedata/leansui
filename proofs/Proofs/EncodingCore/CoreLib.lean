import Proofs.Prelude
import Table
import Tally
import Fmt
import Ipc
import Cpu
import Sys
import Fast

/-!
# Formal Verification of Core Library Modules (`Table`, `Tally`, `Fmt`, `Ipc`, `Cpu`, `Sys`)

Proves non-trivial functional, structural, bounds, and wraparound-safety properties
directly on the production definitions in:
- `lib/Table.lean` (`Set64`: open-addressing empty/insert/contains soundness & count bounds)
- `lib/Tally.lean` (`Tally`: parallel array invariant, exact add specification & monotonicity, `order` index safety)
- `lib/Fmt.lean` (`Fmt`: exact lengths of `spaces`/`padLeft`/`padRight`/`bar`, `two`/`rate`/`thousands`/`clock`)
- `lib/Ipc.lean` (`Ipc`: power-of-two ring mask bounds, 64-bit wraparound slot disjointness, cache-line & metrics layout isolation)
- `lib/Cpu.lean` (`Cpu`: 14-bit CPUID feature mask disjointness, AVX-512F gating soundness, `mark`/`line` specs)
- `lib/Sys.lean` (`Sys`: Linux `-errno` bijection, `sockaddr_in` big-endian IPv4/port round-trip & zero padding, `int32` little-endian round-trip, signal bitmask, core-pinning guards)

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`, zero `unsafe`.
-/

namespace Proofs.EncodingCore.CoreLib

-- ============================================================================
-- Shared Loop & Bitwise Helpers
-- ============================================================================

private def stepPost {α : Type} (P Q : α → Prop) : ForInStep α → Prop
  | .done s' => Q s'
  | .yield s' => P s'

private theorem list_forIn_ind_pq {α β : Type} {P Q : β → Prop}
    (l : List α) (b : β) (f : α → β → Id (ForInStep β))
    (hb : P b) (hpq : ∀ s, P s → Q s)
    (hstep : ∀ a s, a ∈ l → P s → stepPost P Q (Id.run (f a s))) :
    Q (Id.run (forIn l b f)) := by
  induction l generalizing b with
  | nil => exact hpq b hb
  | cons x xs ih =>
    simp only [List.forIn_cons, Id.run_bind]
    have h := hstep x b List.mem_cons_self hb
    cases hf : Id.run (f x b) with
    | done s' => simp only [hf, stepPost] at h; exact h
    | yield s' =>
      simp only [hf, stepPost] at h
      exact ih s' h (fun a s ha hs => hstep a s (List.mem_cons_of_mem x ha) hs)

private theorem range_zero_eq_range' (n : Nat) :
    List.range' [:n].start [:n].size [:n].step = List.range' 0 n 1 := by
  simp [Std.Legacy.Range.size]

private theorem range_forIn_ind_pq {β : Type} {P Q : β → Prop}
    (b : Nat) (init : β) (f : Nat → β → Id (ForInStep β))
    (hinit : P init) (hpq : ∀ s, P s → Q s)
    (hstep : ∀ i s, i < b → P s → stepPost P Q (Id.run (f i s))) :
    Q (Id.run (forIn [0:b] init f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_zero_eq_range']
  apply list_forIn_ind_pq _ init f hinit hpq
  intro i s hi hs
  rw [List.mem_range'] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  exact hstep (0 + 1 * k) s (by omega) hs

private theorem id_bind_rule {α β : Type} (P : α → Prop) {Q : β → Prop}
    {m : Id α} {k : α → Id β} (hm : P m.run) (hk : ∀ a, P a → Q (k a).run) :
    Q (m >>= k).run := hk m.run hm

private theorem nat_and_pow_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < k <;> simp [hi]

private theorem nat_and_lt_of_pow (x k : Nat) : x &&& (2 ^ k - 1) < 2 ^ k := by
  rw [nat_and_pow_sub_one]
  exact Nat.mod_lt x (Nat.two_pow_pos k)

private theorem uint64_add_sub_cancel (a b : UInt64) : b + (a - b) = a := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (b + (a - b)).toNat = a.toNat
  rw [UInt64.toNat_add, UInt64.toNat_sub]
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  by_cases hle : b.toNat ≤ a.toNat
  · have h1 : (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
      rw [show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show b.toNat + (a.toNat - b.toNat) = a.toNat by omega, Nat.mod_eq_of_lt ha]
  · have h1 : (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - b.toNat + a.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, show b.toNat + (2 ^ 64 - b.toNat + a.toNat) = a.toNat + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem uint64_neg_neg (e : UInt64) : (0 : UInt64) - ((0 : UInt64) - e) = e := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change ((0 : UInt64) - ((0 : UInt64) - e)).toNat = e.toNat
  rw [UInt64.toNat_sub, UInt64.toNat_sub]
  have he : e.toNat < 2 ^ 64 := e.toBitVec.isLt
  simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]
  by_cases hz : e.toNat = 0
  · simp [hz]
  · have h1 : (2 ^ 64 - e.toNat) % 2 ^ 64 = 2 ^ 64 - e.toNat := Nat.mod_eq_of_lt (by omega)
    rw [h1, show 2 ^ 64 - (2 ^ 64 - e.toNat) = e.toNat by omega, Nat.mod_eq_of_lt he]

-- ============================================================================
-- Section 1: `Table` (`Set64`)
-- ============================================================================

/-- `Set64.create cap` allocates `cap` zero-initialized slots with `count = 0`. -/
theorem set64_create_spec (cap : Nat) :
    (Set64.create cap).slots.size = cap ∧
    (Set64.create cap).count = 0 ∧
    ∀ i, i < cap → (Set64.create cap).slots[i]! = 0 := by
  refine ⟨?_, rfl, ?_⟩
  · simp [Set64.create]
  · intro i hi
    simp only [Set64.create, getElem!_pos, Array.size_replicate, hi, Array.getElem_replicate]

/-- Looking up any non-zero key in an empty `Set64.create cap` always returns `false`. -/
theorem set64_contains_create_false (cap : Nat) (k : UInt64) (hk : k ≠ 0) :
    (Set64.create cap).contains k = false := by
  let Q := fun b : Bool => b = false
  let Qloop := fun st : Option Bool × Nat => st.1 = none ∨ st.1 = some false
  change Q ((Set64.create cap).contains k)
  unfold Set64.contains Set64.create
  dsimp only
  apply id_bind_rule (Q := Q) Qloop
  · apply range_forIn_ind_pq (P := fun st : Option Bool × Nat => st.1 = none) (Q := Qloop)
    · rfl
    · intro s hs; exact Or.inl hs
    · intro _ ⟨_, i⟩ _ _
      dsimp only
      have he0 : (Array.replicate cap (0 : UInt64))[i]! = 0 := by
        by_cases hi : i < cap
        · simp [hi]
        · rw [getElem!_neg _ _ (by simp [hi])]; rfl
      rw [he0]
      have hne : ((0 : UInt64) == k) = false := by
        rw [beq_eq_false_iff_ne]; exact hk.symm
      simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, stepPost, Id.run_pure, Qloop]
      exact Or.inr trivial
  · intro ⟨r, _⟩ hr
    rcases hr with rfl | rfl <;> rfl

/-- `Set64.insert` preserves the slot-array capacity and increases `count` by either `0` or `1`. -/
theorem set64_insert_preserves_size_and_count_bound (s : Set64) (k : UInt64) :
    (s.insert k).slots.size = s.slots.size ∧
    s.count ≤ (s.insert k).count ∧
    (s.insert k).count ≤ s.count + 1 := by
  rcases s with ⟨slots, count⟩
  unfold Set64.insert
  dsimp only
  let Q := fun res : Set64 =>
    res.slots.size = slots.size ∧ count ≤ res.count ∧ res.count ≤ count + 1
  change Q _
  apply id_bind_rule (Q := Q) (fun st : Option Set64 × Nat =>
    match st.1 with | some res => Q res | none => True)
  · apply range_forIn_ind_pq
      (P := fun st : Option Set64 × Nat => st.1 = none)
      (Q := fun st => match st.1 with | some res => Q res | none => True)
    · rfl
    · intro st hs; rw [hs]; trivial
    · intro _ ⟨_, i⟩ _ _
      dsimp only
      cases h1 : (slots[i]! == k)
      · cases h2 : (slots[i]! == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, stepPost, Id.run_pure]
        · simp only [Bool.false_eq_true, ↓reduceIte, stepPost, Id.run_pure]
          exact ⟨by simp [Array.size_setIfInBounds], Nat.le_succ _, Nat.le_refl _⟩
      · simp only [↓reduceIte, stepPost, Id.run_pure]
        exact ⟨rfl, Nat.le_refl _, Nat.le_succ _⟩
  · intro ⟨r, _⟩ hr
    cases r with
    | some res => exact hr
    | none => exact ⟨rfl, Nat.le_refl _, Nat.le_succ _⟩

/-- Inserting any non-zero key `k` into an empty power-of-two `Set64.create (2 ^ m)` yields:
1. `count = 1` and `slots.size = 2 ^ m`,
2. `contains k = true`, and
3. `contains k' = false` for every other non-zero key `k' ≠ k`. -/
theorem set64_insert_into_empty_sound (m : Nat) (k : UInt64) (hk : k ≠ 0) :
    let cap := 2 ^ m
    let s1 := (Set64.create cap).insert k
    s1.slots.size = cap ∧
    s1.count = 1 ∧
    s1.contains k = true ∧
    ∀ k' : UInt64, k' ≠ 0 → k' ≠ k → s1.contains k' = false := by
  intro cap s1
  have hcapPos : 0 < cap := Nat.two_pow_pos m
  have hi0Lt : k.toNat &&& (cap - 1) < cap := nat_and_lt_of_pow k.toNat m
  have hrange : List.range' 0 cap 1 = 0 :: List.range' 1 (cap - 1) 1 := by
    generalize hcap : cap = n at hcapPos ⊢
    cases n with
    | zero => omega
    | succ n => rfl
  have hs1Eq : s1 = ⟨(Array.replicate cap (0 : UInt64)).set! (k.toNat &&& (cap - 1)) k, 1⟩ := by
    change (Set64.create cap).insert k = _
    unfold Set64.insert Set64.create
    dsimp only
    rw [Array.size_replicate, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_eq_range',
      hrange, List.forIn_cons]
    have hget0 : (Array.replicate cap (0 : UInt64))[k.toNat &&& (cap - 1)]! = 0 := by
      simp [hi0Lt]
    have hne : ((0 : UInt64) == k) = false := by rw [beq_eq_false_iff_ne]; exact hk.symm
    simp only [hget0, hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Id.run_bind, Id.run_pure]
  have hslotsSz : s1.slots.size = cap := by
    rw [hs1Eq]; simp [Array.size_setIfInBounds]
  have hcount : s1.count = 1 := by rw [hs1Eq]
  have hslotAt : s1.slots[k.toNat &&& (cap - 1)]! = k := by
    rw [hs1Eq]
    simp [Array.set!, Array.setIfInBounds, hi0Lt]
  have hslotOther : ∀ j, j ≠ k.toNat &&& (cap - 1) → s1.slots[j]! = 0 := by
    intro j hj
    rw [hs1Eq]
    by_cases hlt : j < cap
    · simp only [Array.set!, Array.setIfInBounds, Array.size_replicate, hi0Lt, ↓reduceDIte]
      rw [getElem!_pos _ _ (by simp [hlt]), Array.getElem_set_ne (by simpa using hi0Lt) (by simpa using hlt) (Ne.symm hj)]
      simp
    · rw [getElem!_neg _ _ (by simp [Array.size_setIfInBounds, hlt])]; rfl
  have hcontainsSelf : s1.contains k = true := by
    unfold Set64.contains
    dsimp only
    rw [hslotsSz, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_eq_range', hrange, List.forIn_cons]
    simp only [hslotAt, beq_self_eq_true, ↓reduceIte, Id.run_bind, Id.run_pure]
  refine ⟨hslotsSz, hcount, hcontainsSelf, ?_⟩
  intro k' hk'0 hk'ne
  let Q := fun b : Bool => b = false
  let Qloop := fun st : Option Bool × Nat => st.1 = none ∨ st.1 = some false
  change Q (s1.contains k')
  unfold Set64.contains
  dsimp only
  rw [hslotsSz]
  apply id_bind_rule (Q := Q) Qloop
  · apply range_forIn_ind_pq (P := fun st : Option Bool × Nat => st.1 = none) (Q := Qloop)
    · rfl
    · intro st hs; exact Or.inl hs
    · intro _ ⟨_, i⟩ _ _
      dsimp only
      by_cases hi : i = k.toNat &&& (cap - 1)
      · rw [hi, hslotAt]
        have h1 : (k == k') = false := by rw [beq_eq_false_iff_ne]; exact hk'ne.symm
        have h2 : (k == 0) = false := by rw [beq_eq_false_iff_ne]; exact hk
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, stepPost, Id.run_pure]
      · rw [hslotOther i hi]
        have h1 : ((0 : UInt64) == k') = false := by rw [beq_eq_false_iff_ne]; exact hk'0.symm
        simp only [h1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, stepPost, Id.run_pure, Qloop]
        exact Or.inr trivial
  · intro ⟨r, _⟩ hr
    rcases hr with rfl | rfl <;> rfl

-- ============================================================================
-- Section 2: `Tally`
-- ============================================================================

/-- `Tally.create` produces empty parallel arrays. -/
theorem tally_create_spec (cap : Nat) :
    (Tally.create cap).keys.size = 0 ∧ (Tally.create cap).counts.size = 0 := by
  simp [Tally.create]

/-- Exact functional specification of `Tally.add`:
- If `k` is present in `t.keys`, `add` increments the first matching counter in place,
  preserving `keys` and all other counters.
- Otherwise `add` appends `k` to `keys` and `1` to `counts`. -/
theorem tally_add_exact_spec (t : Tally) (k : UInt64) :
    (∃ i, i < t.keys.size ∧ t.keys[i]! = k ∧
      (∀ j, j < i → t.keys[j]! ≠ k) ∧
      t.add k = ⟨t.keys, t.counts.set! i (t.counts[i]! + 1)⟩) ∨
    ((∀ i, i < t.keys.size → t.keys[i]! ≠ k) ∧
      t.add k = ⟨t.keys.push k, t.counts.push 1⟩) := by
  rcases t with ⟨keys, counts⟩
  unfold Tally.add
  dsimp only
  let Q := fun res : Tally =>
    (∃ i, i < keys.size ∧ keys[i]! = k ∧
      (∀ j, j < i → keys[j]! ≠ k) ∧
      res = (⟨keys, counts.set! i (counts[i]! + 1)⟩ : Tally)) ∨
    ((∀ i, i < keys.size → keys[i]! ≠ k) ∧
      res = (⟨keys.push k, counts.push 1⟩ : Tally))
  let P := fun st : Option Tally × PUnit =>
    match st.1 with
    | some res => ∃ i, i < keys.size ∧ keys[i]! = k ∧
        (∀ j, j < i → keys[j]! ≠ k) ∧
        res = (⟨keys, counts.set! i (counts[i]! + 1)⟩ : Tally)
    | none => ∀ i, i < keys.size → keys[i]! ≠ k
  change Q _
  apply id_bind_rule P (Q := Q)
  · rw [Std.Legacy.Range.forIn_eq_forIn_range', range_zero_eq_range']
    have hloop : ∀ len start, start + len = keys.size →
        (∀ j, j < start → keys[j]! ≠ k) →
        P (Id.run (forIn (List.range' start len 1) ((none : Option Tally), PUnit.unit) fun i _ =>
          if (keys[i]! == k) = true then
            pure (ForInStep.done (some (⟨keys, counts.set! i (counts[i]! + 1)⟩ : Tally), PUnit.unit))
          else pure (ForInStep.yield (none, PUnit.unit)))) := by
      intro len
      induction len with
      | zero =>
        intro start hsum hprev
        simp only [List.range'_zero, forIn, P]
        intro i hi; exact hprev i (by omega)
      | succ len ih =>
        intro start hsum hprev
        rw [List.range'_succ, List.forIn_cons, Id.run_bind]
        by_cases hmatch : keys[start]! = k
        · simp only [hmatch, beq_self_eq_true, ↓reduceIte, Id.run_pure, P]
          exact ⟨start, by omega, hmatch, hprev, rfl⟩
        · have hne : (keys[start]! == k) = false := by rw [beq_eq_false_iff_ne]; exact hmatch
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
          exact ih (start + 1) (by omega) (fun j hj => by
            by_cases hjs : j = start
            · subst hjs; exact hmatch
            · exact hprev j (by omega))
    exact hloop keys.size 0 (Nat.zero_add _) (fun _ h => by omega)
  · intro ⟨r, _⟩ hr
    cases r with
    | some res => exact Or.inl hr
    | none => exact Or.inr ⟨hr, rfl⟩

/-- `Tally.add` preserves the parallel-array invariant `keys.size = counts.size` and
grows the distinct-key count by `0` or `1`. -/
theorem tally_add_preserves_parallel_invariant (t : Tally) (k : UInt64)
    (hpar : t.keys.size = t.counts.size) :
    (t.add k).keys.size = (t.add k).counts.size ∧
    t.keys.size ≤ (t.add k).keys.size ∧
    (t.add k).keys.size ≤ t.keys.size + 1 := by
  rcases tally_add_exact_spec t k with ⟨i, _, _, _, heq⟩ | ⟨_, heq⟩
  · rw [heq]; simp [Array.size_setIfInBounds, hpar]
  · rw [heq]; simp [hpar]

/-- Adding to an empty `Tally.create cap` yields a single entry `(k, 1)`. -/
theorem tally_add_create (cap : Nat) (k : UInt64) :
    ((Tally.create cap).add k).keys = #[k] ∧
    ((Tally.create cap).add k).counts = #[1] := by
  rcases tally_add_exact_spec (Tally.create cap) k with ⟨i, hi, _, _, _⟩ | ⟨_, heq⟩
  · simp [Tally.create] at hi
  · rw [heq]; simp [Tally.create]

/-- `Tally.order` is always bounded by `t.counts.size` and every returned index is strictly
in-bounds (`< t.counts.size`). When `t.counts` is empty, `Tally.order` returns `#[]`. -/
theorem tally_order_bounds_and_valid_indices (t : Tally) :
    t.order.size ≤ t.counts.size ∧
    (∀ p, p < t.order.size → t.order[p]! < t.counts.size) ∧
    (t.counts.size = 0 → t.order = #[]) := by
  let N := t.counts.size
  let stepBody : Nat → Array UInt64 × Array Nat → Id (ForInStep (Array UInt64 × Array Nat)) :=
    fun _ st => do
      let s ← forIn [0:st.1.size] ((0 : Nat), (0 : UInt64)) fun j cur =>
        if st.1[j]! > cur.2 then pure (ForInStep.yield (j, st.1[j]!))
        else pure (ForInStep.yield cur)
      if s.2 == 0 then
        return ForInStep.done st
      else
        return ForInStep.yield (st.1.set! s.1 0, st.2.push s.1)
  have hordEq : t.order = (Id.run (forIn (List.range' 0 N 1) (t.counts, Array.emptyWithCapacity N) stepBody)).2 := by
    unfold Tally.order
    dsimp only
    rw [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_eq_range']
  let POut := fun (k : Nat) (st : Array UInt64 × Array Nat) =>
    st.1.size = N ∧ st.2.size ≤ k ∧ (∀ p, p < st.2.size → st.2[p]! < N)
  have hstep_body : ∀ (k : Nat) (st : Array UInt64 × Array Nat), POut k st →
      stepPost (POut (k + 1)) (POut (k + 1)) (Id.run (stepBody 0 st)) := by
    intro k ⟨left, out⟩ ⟨hleftSz, houtLe, houtValid⟩
    dsimp only [stepBody] at hleftSz houtLe houtValid ⊢
    let PIn := fun st : Nat × UInt64 => st.2 ≠ 0 → st.1 < left.size
    have hinner : PIn (Id.run (forIn [0:left.size] ((0 : Nat), (0 : UInt64)) fun j cur =>
        if left[j]! > cur.2 then pure (ForInStep.yield (j, left[j]!))
        else pure (ForInStep.yield cur))) := by
      apply range_forIn_ind_pq (P := PIn) (Q := PIn)
      · intro h; exact absurd rfl h
      · intro s hs; exact hs
      · intro j ⟨best, bestC⟩ hjLt hinv
        dsimp only [PIn] at hinv ⊢
        by_cases hgt : left[j]! > bestC
        · simp only [hgt, ↓reduceIte, stepPost, Id.run_pure]
          intro _; exact hjLt
        · simp only [hgt, ↓reduceIte, stepPost, Id.run_pure]
          exact hinv
    apply id_bind_rule PIn
    · exact hinner
    · intro ⟨best, bestC⟩ hbest
      dsimp only [PIn] at hbest
      cases hzero : (bestC == 0)
      · have hne : bestC ≠ 0 := by intro heq; subst heq; exact absurd hzero (by decide)
        have hbestLt : best < N := by rw [← hleftSz]; exact hbest hne
        simp only [Bool.false_eq_true, ↓reduceIte, stepPost, Id.run_pure]
        refine ⟨by simp [Array.size_setIfInBounds, hleftSz], by simp; omega, ?_⟩
        intro p hp
        simp only [Array.size_push] at hp
        by_cases hlast : p = out.size
        · subst hlast
          rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq]
          exact hbestLt
        · have hlt : p < out.size := by omega
          rw [getElem!_pos _ _ (by simp; omega), Array.getElem_push_lt hlt]
          have hval := houtValid p hlt
          rwa [getElem!_pos (c := out) p hlt] at hval
      · simp only [↓reduceIte, stepPost, Id.run_pure]
        exact ⟨hleftSz, Nat.le_trans houtLe (Nat.le_succ _), houtValid⟩
  have hgen : ∀ (l : List Nat) (m : Nat) (st : Array UInt64 × Array Nat), POut m st →
      POut (m + l.length) (Id.run (forIn l st stepBody)) := by
    intro l
    induction l with
    | nil => intro m st hst; simpa using hst
    | cons _ xs ih =>
      intro m st hst
      rw [List.forIn_cons, Id.run_bind, List.length_cons]
      have hst1 := hstep_body m st hst
      cases hres : Id.run (stepBody 0 st) with
      | done st' =>
        simp only [hres, stepPost, Id.run_pure] at hst1 ⊢
        exact ⟨hst1.1, Nat.le_trans hst1.2.1 (by omega), hst1.2.2⟩
      | yield st' =>
        simp only [hres, stepPost] at hst1 ⊢
        have := ih (m + 1) st' hst1
        simpa [Nat.add_assoc, Nat.add_comm 1 xs.length] using this
  have h0 : POut 0 (t.counts, Array.emptyWithCapacity N) :=
    ⟨rfl, Nat.le_refl _, fun p hp => by simp at hp⟩
  have hfinal := hgen (List.range' 0 N 1) 0 _ h0
  rw [List.length_range', Nat.zero_add] at hfinal
  rw [hordEq]
  refine ⟨hfinal.2.1, hfinal.2.2, ?_⟩
  intro hzero
  apply Array.eq_empty_of_size_eq_zero
  have := hfinal.2.1
  omega

-- ============================================================================
-- Section 3: `Fmt`
-- ============================================================================

private theorem list_forIn_push_char_length (l : List Nat) (init : String) (f : Nat → Char) :
    (Id.run (forIn l init fun i s => pure (ForInStep.yield (s.push (f i))))).length =
      init.length + l.length := by
  induction l generalizing init with
  | nil => simp [Id.run_pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Id.run_bind, Id.run_pure, ih, String.length_push, List.length_cons]
    omega

/-- `Fmt.spaces n` always has exact character length `n`. -/
theorem fmt_spaces_length (n : Nat) : (Fmt.spaces n).length = n := by
  have heq : Fmt.spaces n = Id.run (forIn (List.range' 0 n 1) "" fun _ s => pure (ForInStep.yield (s.push ' '))) := by
    unfold Fmt.spaces
    dsimp +zetaHave only
    rw [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_eq_range']
  rw [heq]
  have := list_forIn_push_char_length (List.range' 0 n 1) "" (fun _ => ' ')
  simpa [List.length_range'] using this

/-- `Fmt.padLeft s width` and `Fmt.padRight s width` both have exact length `max width s.length`. -/
theorem fmt_pad_lengths (s : String) (width : Nat) :
    (Fmt.padLeft s width).length = max width s.length ∧
    (Fmt.padRight s width).length = max width s.length := by
  unfold Fmt.padLeft Fmt.padRight
  simp only [String.length_append, fmt_spaces_length]
  omega

/-- `Fmt.bar value max width` always renders a bar of exact character width `width`,
and renders `Fmt.spaces width` whenever `max = 0`. -/
theorem fmt_bar_spec (value max : UInt64) (width : Nat) :
    (Fmt.bar value max width).length = width ∧
    Fmt.bar value 0 width = Fmt.spaces width := by
  let cellFn : Nat → Nat → Char := fun cells i =>
    let fill := if cells ≥ (i + 1) * 8 then 8 else if cells > i * 8 then cells - i * 8 else 0
    if (fill == 0) = true then ' ' else Char.ofNat (0x2590 - fill)
  have hbarEq : ∀ (mx : UInt64),
      let cells : Nat := if (mx == 0) = true then 0 else (value * width.toUInt64 * 8 / mx).toNat
      Fmt.bar value mx width = Id.run (forIn (List.range' 0 width 1) "" fun i s =>
        pure (ForInStep.yield (s.push (cellFn cells i)))) := by
    intro mx
    dsimp only
    unfold Fmt.bar
    dsimp +zetaHave only
    rw [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_eq_range']
    congr 1
    congr 1
    funext i (s : String)
    dsimp only [cellFn]
    by_cases h : ((if (if (mx == 0) = true then 0 else (value * width.toUInt64 * 8 / mx).toNat) ≥ (i + 1) * 8 then 8
        else if (if (mx == 0) = true then 0 else (value * width.toUInt64 * 8 / mx).toNat) > i * 8 then
          (if (mx == 0) = true then 0 else (value * width.toUInt64 * 8 / mx).toNat) - i * 8 else 0) == 0) = true
    · simp only [h, ↓reduceIte]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [hbarEq max]
    have := list_forIn_push_char_length (List.range' 0 width 1) ""
      (cellFn (if (max == 0) = true then 0 else (value * width.toUInt64 * 8 / max).toNat))
    simpa [List.length_range'] using this
  · rw [hbarEq 0]
    have hsp : Fmt.spaces width = Id.run (forIn (List.range' 0 width 1) "" fun _ s =>
        pure (ForInStep.yield (s.push ' '))) := by
      unfold Fmt.spaces
      dsimp +zetaHave only
      rw [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_eq_range']
    rw [hsp]
    simp only [beq_self_eq_true, ↓reduceIte]
    apply congrArg Id.run
    apply congrArg (forIn (List.range' 0 width 1) "")
    funext i (s : String)
    have hzero : cellFn 0 i = ' ' := by
      dsimp only [cellFn]
      have h1 : ¬ (0 ≥ (i + 1) * 8) := by omega
      have h2 : ¬ (0 > i * 8) := by omega
      simp only [h1, h2, ↓reduceIte, beq_self_eq_true]
    rw [hzero]

/-- `Fmt.rate` dispatches cleanly into the `MB/s`, `kB/s`, and `B/s` tiers. -/
theorem fmt_rate_tiers (v : UInt64) :
    (v ≥ 1000000 → Fmt.rate v = s!"{Fmt.tenths (v / 100000)} MB/s") ∧
    (v ≥ 1000 → v < 1000000 → Fmt.rate v = s!"{Fmt.tenths (v / 100)} kB/s") ∧
    (v < 1000 → Fmt.rate v = s!"{v} B/s") := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; unfold Fmt.rate; simp [h]
  · intro h1 h2
    unfold Fmt.rate
    have hn : ¬ v ≥ 1000000 := by
      change ¬ v.toNat ≥ 1000000
      have : v.toNat < 1000000 := h2
      omega
    simp [hn, h1]
  · intro h
    unfold Fmt.rate
    have hn1 : ¬ v ≥ 1000000 := by
      change ¬ v.toNat ≥ 1000000
      have : v.toNat < 1000 := h
      omega
    have hn2 : ¬ v ≥ 1000 := by
      change ¬ v.toNat ≥ 1000
      have : v.toNat < 1000 := h
      omega
    simp [hn1, hn2]

/-- `Fmt.two`, `Fmt.tenths`, `Fmt.clock`, and `Fmt.thousands` formatting specifications. -/
theorem fmt_two_thousands_clock_spec :
    (∀ n : UInt64, n < 10 → Fmt.two n = s!"0{n}") ∧
    (∀ n : UInt64, ¬ n < 10 → Fmt.two n = toString n) ∧
    Fmt.clock 0 = "00:00:00" ∧
    Fmt.clock 3661 = "01:01:01" ∧
    Fmt.clock 86399 = "23:59:59" ∧
    Fmt.tenths 123 = "12.3" ∧
    Fmt.thousands 0 = "0" ∧
    Fmt.thousands 999 = "999" ∧
    Fmt.thousands 1000 = "1,000" ∧
    Fmt.thousands 1234567 = "1,234,567" := by
  have hth : ∀ n s,
      (let digits := (toString n).toUTF8
       Id.run (forIn (List.range' 0 digits.size 1) (ByteArray.emptyWithCapacity (digits.size + digits.size / 3))
         fun i out => pure (ForInStep.yield (
           let out := if i > 0 && (digits.size - i) % 3 == 0 then out.push 44 else out
           out.push digits[i]!)))) = s.toUTF8 →
      Fmt.thousands n = s := by
    intro n s h
    unfold Fmt.thousands
    dsimp +zetaHave only
    rw [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_eq_range']
    have hrew : (Id.run (forIn (List.range' 0 (toString n).toUTF8.size 1)
        (ByteArray.emptyWithCapacity ((toString n).toUTF8.size + (toString n).toUTF8.size / 3))
        fun i out =>
          if (decide (i > 0) && ((toString n).toUTF8.size - i) % 3 == 0) = true then
            pure (ForInStep.yield ((out.push 44).push (toString n).toUTF8[i]!))
          else pure (ForInStep.yield (out.push (toString n).toUTF8[i]!)))) = s.toUTF8 := by
      rw [← h]
      congr 1
      congr 1
      funext i out
      by_cases hc : (decide (i > 0) && ((toString n).toUTF8.size - i) % 3 == 0) = true <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [hrew]
    simp [String.fromUTF8!, s.isValidUTF8]
  refine ⟨fun n hn => by unfold Fmt.two; simp [hn],
          fun n hn => by unfold Fmt.two; simp [hn],
          by decide, by decide, by decide, by decide,
          hth 0 "0" (by decide),
          hth 999 "999" (by decide),
          hth 1000 "1,000" (by decide),
          hth 1234567 "1,234,567" (by decide)⟩

-- ============================================================================
-- Section 4: `Ipc`
-- ============================================================================

private theorem uint64_shiftLeft_one_toNat (k : Nat) (hk : k < 64) :
    (((1 : UInt64) <<< k.toUInt64)).toNat = 2 ^ k := by
  rw [UInt64.toNat_shiftLeft]
  have hkToNat : k.toUInt64.toNat = k := by
    change k % 2 ^ 64 = k
    exact Nat.mod_eq_of_lt (by omega)
  rw [hkToNat, Nat.mod_eq_of_lt hk, show (1 : UInt64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

private theorem uint64_and_mask_eq_mod (x : UInt64) (k : Nat) (hk : k < 64) :
    (x &&& (((1 : UInt64) <<< k.toUInt64) - 1)).toNat = x.toNat % 2 ^ k := by
  have hs : ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := uint64_shiftLeft_one_toNat k hk
  have h1le : 1 ≤ ((1 : UInt64) <<< k.toUInt64).toNat := by rw [hs]; exact Nat.two_pow_pos k
  have hsub : (((1 : UInt64) <<< k.toUInt64) - 1).toNat = 2 ^ k - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ h1le, hs]; rfl
  rw [UInt64.toNat_and, hsub, nat_and_pow_sub_one]

/-- **IPC SPSC Ring Index Wrap-Around & Bounds Safety**:
For any power-of-two capacity `slots = 2 ^ k` (`1 ≤ k ≤ 63`) and `mask = slots - 1`
(as constructed by `Ipc.Ring.create` / `Ipc.Ring.createHuge`):
1. `(h &&& mask) < slots` for EVERY `h : UInt64` (including across 64-bit wraparound).
2. `((h + slots) &&& mask) = (h &&& mask)` for EVERY `h : UInt64` (exact wraparound periodicity). -/
theorem ipc_ring_mask_bounds_and_wraparound (k : Nat) (hk1 : 1 ≤ k) (hk63 : k ≤ 63) (h : UInt64) :
    let slots : UInt64 := (1 : UInt64) <<< k.toUInt64
    let mask : UInt64 := slots - 1
    (h &&& mask) < slots ∧ ((h + slots) &&& mask) = (h &&& mask) := by
  intro slots mask
  have hk64 : k < 64 := by omega
  have hslots : slots.toNat = 2 ^ k := uint64_shiftLeft_one_toNat k hk64
  refine ⟨?_, ?_⟩
  · change (h &&& mask).toNat < slots.toNat
    rw [uint64_and_mask_eq_mod h k hk64, hslots]
    exact Nat.mod_lt _ (Nat.two_pow_pos k)
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((h + slots) &&& mask).toNat = (h &&& mask).toNat
    rw [uint64_and_mask_eq_mod (h + slots) k hk64, uint64_and_mask_eq_mod h k hk64,
      UInt64.toNat_add, hslots]
    have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]

/-- **IPC SPSC Ring Capacity & Producer/Consumer Slot Disjointness (Wraparound-Safe)**:
For any power-of-two ring (`slots = 2 ^ k`, `1 ≤ k ≤ 63`, `mask = slots - 1`) and ANY 64-bit
producer/consumer counters `h t : UInt64` (even when `h` has wrapped past `2 ^ 64 - 1` while `t` has not!):
1. Passing `Ipc.Ring.push`'s occupancy guard `!(h - t > mask)` guarantees `h - t < slots`.
2. Whenever the ring is non-empty and not full (`0 < h - t` and `!(h - t > mask)`),
   the producer's next write slot `(h &&& mask)` is STRICTLY DIFFERENT from the consumer's
   next read slot `(t &&& mask)`! -/
theorem ipc_ring_occupancy_and_slot_disjoint (k : Nat) (hk1 : 1 ≤ k) (hk63 : k ≤ 63)
    (h t : UInt64) :
    let slots : UInt64 := (1 : UInt64) <<< k.toUInt64
    let mask : UInt64 := slots - 1
    (¬ (h - t > mask) → h - t < slots) ∧
    (0 < h - t → ¬ (h - t > mask) → (h &&& mask) ≠ (t &&& mask)) := by
  intro slots mask
  have hk64 : k < 64 := by omega
  have hslots : slots.toNat = 2 ^ k := uint64_shiftLeft_one_toNat k hk64
  have h1le : 1 ≤ slots.toNat := by rw [hslots]; exact Nat.two_pow_pos k
  have hmask : mask.toNat = 2 ^ k - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ h1le, hslots]; rfl
  refine ⟨?_, ?_⟩
  · intro hguard
    change (h - t).toNat < slots.toNat
    have hle : (h - t).toNat ≤ mask.toNat := Nat.le_of_not_lt hguard
    omega
  · intro hpos hguard heq
    have hlt : (h - t).toNat < 2 ^ k := by
      have hle : (h - t).toNat ≤ mask.toNat := Nat.le_of_not_lt hguard
      omega
    have hgt0 : 0 < (h - t).toNat := hpos
    have hmodEq : h.toNat % 2 ^ k = t.toNat % 2 ^ k := by
      have := congrArg UInt64.toNat heq
      rwa [uint64_and_mask_eq_mod h k hk64, uint64_and_mask_eq_mod t k hk64] at this
    have hadd : t + (h - t) = h := uint64_add_sub_cancel h t
    have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    have hsumMod : h.toNat % 2 ^ k = (t.toNat + (h - t).toNat) % 2 ^ k := by
      have := congrArg (fun x : UInt64 => x.toNat % 2 ^ k) hadd.symm
      simpa [UInt64.toNat_add, Nat.mod_mod_of_dvd _ hdvd] using this
    rw [hmodEq] at hsumMod
    have hzeroMod : (h - t).toNat % 2 ^ k = 0 := by
      have h1 : (t.toNat % 2 ^ k + (h - t).toNat % 2 ^ k) % 2 ^ k = t.toNat % 2 ^ k := by
        rw [← Nat.add_mod, ← hsumMod]
      have htLt : t.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hdLt : (h - t).toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      by_cases hsum : t.toNat % 2 ^ k + (h - t).toNat % 2 ^ k < 2 ^ k
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have h2 : (t.toNat % 2 ^ k + (h - t).toNat % 2 ^ k) % 2 ^ k =
            t.toNat % 2 ^ k + (h - t).toNat % 2 ^ k - 2 ^ k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2] at h1; omega
    rw [Nat.mod_eq_of_lt hlt] at hzeroMod
    omega

/-- **IPC Ring & Metrics Memory-Layout Isolation**:
1. Ring header words (`+0` head, `+64` tail, `+128` dropped) lie on disjoint 64-byte cache lines
   strictly below the slot area at `+4096`.
2. Distinct slots `i < j < slots` occupy disjoint `[4096 + idx * slotSize, 4096 + (idx + 1) * slotSize)`
   ranges within `4096 + slots * slotSize` bytes, and `!(n + 16 > slotSize)` ensures the
   `[len:8][tag:8][payload:n]` frame fits within `slotSize`.
3. Distinct `Ipc.Metrics` counters `mi < mj < 8192` occupy disjoint 8-byte aligned slots within the
   `65536`-byte `Metrics.create` mapping. -/
theorem ipc_ring_and_metrics_layout_disjoint
    (slots slotSize i j n : Nat)
    (hij : i < j) (hj : j < slots) (hpayload : ¬ (n + 16 > slotSize))
    (mi mj : Nat) (hmij : mi < mj) (hmj : mj < 8192) :
    (0 + 8 ≤ 64 ∧ 64 + 8 ≤ 128 ∧ 128 + 8 ≤ 4096) ∧
    (n + 16 ≤ slotSize) ∧
    (4096 + (i + 1) * slotSize ≤ 4096 + j * slotSize ∧
      4096 + (j + 1) * slotSize ≤ 4096 + slots * slotSize) ∧
    ((mi * 8) % 8 = 0 ∧ mi * 8 + 8 ≤ mj * 8 ∧ mj * 8 + 8 ≤ 65536) := by
  refine ⟨by omega, by omega, ⟨?_, ?_⟩, ⟨Nat.mul_mod_left _ _, by omega, by omega⟩⟩
  · have : (i + 1) * slotSize ≤ j * slotSize := Nat.mul_le_mul_right slotSize (by omega)
    omega
  · have : (j + 1) * slotSize ≤ slots * slotSize := Nat.mul_le_mul_right slotSize (by omega)
    omega

-- ============================================================================
-- Section 5: `Cpu`
-- ============================================================================

private theorem uint64_single_bit_disjoint (a b : Nat) (ha : a < 64) (hb : b < 64) (hne : a ≠ b) :
    (((1 : UInt64) <<< a.toUInt64) &&& ((1 : UInt64) <<< b.toUInt64)) = 0 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (((1 : UInt64) <<< a.toUInt64) &&& ((1 : UInt64) <<< b.toUInt64)).toNat = 0
  rw [UInt64.toNat_and, uint64_shiftLeft_one_toNat a ha, uint64_shiftLeft_one_toNat b hb]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hka : a = k
  · subst hka
    simp [hne.symm]
  · simp [hka]

/-- All 14 x86-64 CPUID leaf-7 feature bit indices used by `Cpu` are `< 64`, their single-bit
masks `(1 : UInt64) <<< b` are non-zero and pairwise disjoint, and the `ebx` feature bits (`< 32`)
are strictly separated from the `ecx` feature bits (`≥ 32`). -/
theorem cpu_x86_feature_bitmasks_disjoint :
    let bits : List Nat := [5, 8, 16, 17, 19, 21, 29, 30, 31, 33, 38, 40, 41, 42]
    bits.length = 14 ∧
    (∀ b ∈ bits, b < 64 ∧ ((1 : UInt64) <<< b.toUInt64) ≠ 0) ∧
    bits.Pairwise (fun a b => (((1 : UInt64) <<< a.toUInt64) &&& ((1 : UInt64) <<< b.toUInt64)) = 0) ∧
    (∀ b ∈ ([5, 8, 16, 17, 19, 21, 29, 30, 31] : List Nat), b < 32) ∧
    (∀ b ∈ ([33, 38, 40, 41, 42] : List Nat), 32 ≤ b ∧ b < 64) := by
  intro bits
  have hlt : ∀ b ∈ bits, b < 64 := by decide
  have hne : bits.Pairwise (· ≠ ·) := by decide
  refine ⟨rfl, ?_, ?_, by decide, by decide⟩
  · intro b hb
    have hb64 := hlt b hb
    refine ⟨hb64, ?_⟩
    intro h0
    have := congrArg UInt64.toNat h0
    rw [uint64_shiftLeft_one_toNat b hb64] at this
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    change 2 ^ b = 0 at this
    omega
  · have hpair : ∀ (l : List Nat), (∀ x ∈ l, x < 64) → l.Pairwise (· ≠ ·) →
        l.Pairwise (fun a b => (((1 : UInt64) <<< a.toUInt64) &&& ((1 : UInt64) <<< b.toUInt64)) = 0) := by
      intro l
      induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons x xs ih =>
        intro hl hp
        rcases List.pairwise_cons.mp hp with ⟨hhead, htail⟩
        refine List.pairwise_cons.mpr ⟨?_, ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) htail⟩
        intro y hy
        exact uint64_single_bit_disjoint x y (hl x List.mem_cons_self) (hl y (List.mem_cons_of_mem x hy)) (hhead y hy)
    exact hpair bits hlt hne

/-- **AVX-512F Gating Soundness**: `Cpu.avx512vbmi` and `Cpu.avx512vbmi2` live in `ecx` and are
explicitly gated by `Cpu.avx512f`, so neither can ever report `true` unless `Cpu.avx512f = true`.
Also verifies every `Cpu` feature flag's exact bit definition and AArch64 alias. -/
theorem cpu_avx512_gating_and_definitions :
    (Cpu.avx512vbmi = true → Cpu.avx512f = true) ∧
    (Cpu.avx512vbmi2 = true → Cpu.avx512f = true) ∧
    (Cpu.avx2 = Cpu.has 5 ∧ Cpu.bmi2 = Cpu.has 8 ∧ Cpu.adx = Cpu.has 19 ∧
     Cpu.avx512f = Cpu.has 16 ∧ Cpu.avx512dq = Cpu.has 17 ∧ Cpu.avx512ifma = Cpu.has 21 ∧
     Cpu.shaNi = Cpu.has 29 ∧ Cpu.avx512bw = Cpu.has 30 ∧ Cpu.avx512vl = Cpu.has 31 ∧
     Cpu.gfni = Cpu.has 40 ∧ Cpu.vaes = Cpu.has 41 ∧ Cpu.vpclmulqdq = Cpu.has 42) ∧
    (Cpu.neon = Fast.wide ∧ Cpu.featSha256 = Fast.sha ∧ Cpu.featSha512 = Fast.sha512 ∧
     Cpu.featCrc32 = Fast.crc32 ∧ Cpu.featAes = Fast.aes ∧ Cpu.featPmull = Fast.pmull) := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro h; unfold Cpu.avx512vbmi at h; exact ((Bool.and_eq_true _ _).mp h).1
  · intro h; unfold Cpu.avx512vbmi2 at h; exact ((Bool.and_eq_true _ _).mp h).1

/-- `Cpu.mark` is injective (`true ↦ "yes"`, `false ↦ "no"`) and `Cpu.line name b` has exact
character length `2 + max 12 name.length + (Cpu.mark b).length + 1`. -/
theorem cpu_mark_and_line_spec (a b : Bool) (name : String) :
    (Cpu.mark a = Cpu.mark b → a = b) ∧
    (Cpu.line name b).length = 2 + max 12 name.length + (Cpu.mark b).length + 1 := by
  refine ⟨?_, ?_⟩
  · cases a <;> cases b <;> simp [Cpu.mark]
  · unfold Cpu.line
    simp only [toString, String.length_append, (fmt_pad_lengths name 12).2]
    have h2 : ("  ").length = 2 := rfl
    have h1 : ("\n").length = 1 := rfl
    rw [h2, h1]

-- ============================================================================
-- Section 6: `Sys`
-- ============================================================================

/-- **Linux `-errno` Bijection**: `Sys.isErr r = true` holds if and only if `Sys.errno r`
lies in `[1, 4095]`, and `Sys.errno (0 - e) = e` for every `e : UInt64`. -/
theorem sys_isErr_iff_errno_range (r e : UInt64) :
    (Sys.isErr r = true ↔ 1 ≤ (Sys.errno r).toNat ∧ (Sys.errno r).toNat ≤ 4095) ∧
    Sys.errno (0 - e) = e ∧
    (1 ≤ e.toNat → e.toNat ≤ 4095 → Sys.isErr (0 - e) = true) ∧
    Sys.isErr 0 = false ∧
    Sys.isErr 0xFFFFFFFFFFFFF000 = false := by
  refine ⟨?_, uint64_neg_neg e, ?_, by decide, by decide⟩
  · unfold Sys.isErr Sys.errno
    constructor
    · intro h
      have hgt : 0xFFFFFFFFFFFFF000 < r.toNat := by
        simpa [UInt64.lt_iff_toNat_lt] using h
      have hlt : r.toNat < 2 ^ 64 := r.toBitVec.isLt
      have hsub : (0 - r).toNat = 2 ^ 64 - r.toNat := by
        rw [UInt64.toNat_sub]; simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsub]; omega
    · rintro ⟨h1, h4095⟩
      have hlt : r.toNat < 2 ^ 64 := r.toBitVec.isLt
      have hrne : r.toNat ≠ 0 := by
        intro hz
        have h0 : (0 - r).toNat = 0 := by
          rw [UInt64.toNat_sub]; simp [show (0 : UInt64).toNat = 0 from rfl, hz]
        omega
      have hsub : (0 - r).toNat = 2 ^ 64 - r.toNat := by
        rw [UInt64.toNat_sub]; simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsub] at h1 h4095
      change decide (0xFFFFFFFFFFFFF000 < r.toNat) = true
      rw [decide_eq_true_eq]; omega
  · intro h1 h4095
    unfold Sys.isErr
    have hlt : e.toNat < 2 ^ 64 := e.toBitVec.isLt
    have hsub : (0 - e).toNat = 2 ^ 64 - e.toNat := by
      rw [UInt64.toNat_sub]; simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    change decide (0xFFFFFFFFFFFFF000 < (0 - e).toNat) = true
    rw [hsub, decide_eq_true_eq]; omega

/-- **IPv4 `struct sockaddr_in` Serialization Soundness (`Sys.sockaddr`)**:
For EVERY `ip : UInt32` and `port : UInt16`, `sa := Sys.sockaddr ip port`:
1. Has exact length `16` bytes,
2. Encodes `AF_INET` (`[2, 0]`) in bytes `0..1`,
3. Round-trips the big-endian `port` in bytes `2..3`,
4. Round-trips the big-endian IPv4 address `ip` in bytes `4..7`, and
5. Zero-fills padding bytes `8..15`. -/
theorem sys_sockaddr_spec (ip : UInt32) (port : UInt16) :
    let sa := Sys.sockaddr ip port
    sa.size = 16 ∧
    sa[0]! = 2 ∧ sa[1]! = 0 ∧
    (((sa[2]!.toUInt16 <<< 8) ||| sa[3]!.toUInt16) = port) ∧
    ((((sa[4]!.toUInt32 <<< 24) ||| (sa[5]!.toUInt32 <<< 16) |||
       (sa[6]!.toUInt32 <<< 8) ||| sa[7]!.toUInt32)) = ip) ∧
    (∀ i, 8 ≤ i → i < 16 → sa[i]! = 0) := by
  have hsa : Sys.sockaddr ip port = ByteArray.mk #[
      2, 0, (port >>> 8).toUInt8, port.toUInt8,
      (ip >>> 24).toUInt8, (ip >>> 16).toUInt8, (ip >>> 8).toUInt8, ip.toUInt8,
      0, 0, 0, 0, 0, 0, 0, 0] := by
    unfold Sys.sockaddr
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  dsimp only
  rw [hsa]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (((port >>> 8).toUInt8.toUInt16 <<< 8) ||| port.toUInt8.toUInt16).toNat = port.toNat
    have hp : port.toNat < 65536 := port.toBitVec.isLt
    have hhi : (port >>> 8).toUInt8.toUInt16.toNat = port.toNat / 256 := by
      rw [UInt8.toNat_toUInt16, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
        show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    have hlo : port.toUInt8.toUInt16.toNat = port.toNat % 256 := by
      rw [UInt8.toNat_toUInt16, UInt16.toNat_toUInt8]
    rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, hhi, hlo,
      show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, Nat.testBit_mul_two_pow, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
    by_cases hk : k < 8
    · simp [hk, show ¬ 8 ≤ k by omega]
    · have hkge : 8 ≤ k := by omega
      have hdiv : (port.toNat / 2 ^ 8).testBit (k - 8) = port.toNat.testBit k := by
        rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hkge]
      simp [hk, hkge, hdiv]
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (((ip >>> 24).toUInt8.toUInt32 <<< 24) ||| ((ip >>> 16).toUInt8.toUInt32 <<< 16) |||
        ((ip >>> 8).toUInt8.toUInt32 <<< 8) ||| ip.toUInt8.toUInt32).toNat = ip.toNat
    have hip : ip.toNat < 2 ^ 32 := ip.toBitVec.isLt
    have hb3 : (ip >>> 24).toUInt8.toUInt32.toNat = (ip.toNat / 2 ^ 24) % 256 := by
      rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
        show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.shiftRight_eq_div_pow]
    have hb2 : (ip >>> 16).toUInt8.toUInt32.toNat = (ip.toNat / 2 ^ 16) % 256 := by
      rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
        show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftRight_eq_div_pow]
    have hb1 : (ip >>> 8).toUInt8.toUInt32.toNat = (ip.toNat / 2 ^ 8) % 256 := by
      rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
        show (8 : UInt32).toNat % 32 = 8 from rfl, Nat.shiftRight_eq_div_pow]
    have hb0 : ip.toUInt8.toUInt32.toNat = ip.toNat % 256 := by
      rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8]
    have hm3 : (ip.toNat / 2 ^ 24 % 256) * 2 ^ 24 < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
    have hm2 : (ip.toNat / 2 ^ 16 % 256) * 2 ^ 16 < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
    have hm1 : (ip.toNat / 2 ^ 8 % 256) * 2 ^ 8 < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
    rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
      UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft,
      hb3, hb2, hb1, hb0,
      show (24 : UInt32).toNat % 32 = 24 from rfl,
      show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (8 : UInt32).toNat % 32 = 8 from rfl,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hm3, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm1]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_or, Nat.testBit_mul_two_pow, show (256 : Nat) = 2 ^ 8 from rfl,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h8 : k < 8
    · have h16 : ¬ 16 ≤ k := by omega
      have h24 : ¬ 24 ≤ k := by omega
      have h8n : ¬ 8 ≤ k := by omega
      simp [h8, h8n, h16, h24]
    · by_cases h16 : k < 16
      · have h8ge : 8 ≤ k := by omega
        have h16n : ¬ 16 ≤ k := by omega
        have h24n : ¬ 24 ≤ k := by omega
        have hk8 : k - 8 < 8 := by omega
        simp [h8, h8ge, h16n, h24n, hk8, Nat.sub_add_cancel h8ge]
      · by_cases h24 : k < 24
        · have h16ge : 16 ≤ k := by omega
          have h24n : ¬ 24 ≤ k := by omega
          have hk8 : ¬ k - 8 < 8 := by omega
          have hk16 : k - 16 < 8 := by omega
          simp [h8, h16ge, h24n, hk8, hk16, Nat.sub_add_cancel h16ge]
        · by_cases h32 : k < 32
          · have h24ge : 24 ≤ k := by omega
            have hk8 : ¬ k - 8 < 8 := by omega
            have hk16 : ¬ k - 16 < 8 := by omega
            have hk24 : k - 24 < 8 := by omega
            simp [h8, h24ge, hk8, hk16, hk24, Nat.sub_add_cancel h24ge]
          · have hlt : ip.toNat < 2 ^ k := Nat.lt_of_lt_of_le hip (Nat.pow_le_pow_right (by decide) (by omega))
            have hk8 : ¬ k - 8 < 8 := by omega
            have hk16 : ¬ k - 16 < 8 := by omega
            have hk24 : ¬ k - 24 < 8 := by omega
            simp [h8, hk8, hk16, hk24, Nat.testBit_lt_two_pow hlt]
  · intro i hlo hhi
    have hi : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **`Sys.int32` Little-Endian Round-Trip**: For EVERY `v : UInt32`, `Sys.int32 v` has
exact length `4` and decodes back to `v` via `Fast.le32`. -/
theorem sys_int32_roundtrip (v : UInt32) :
    (Sys.int32 v).size = 4 ∧ (Fast.le32 (Sys.int32 v) 0).toUInt32 = v := by
  have hb : Sys.int32 v = ByteArray.mk #[
      v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8] := rfl
  rw [hb]
  refine ⟨rfl, ?_⟩
  unfold Fast.le32 Fast.byte
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (v.toUInt8.toUInt64 ||| ((v >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((v >>> 16).toUInt8.toUInt64 <<< 16) ||| ((v >>> 24).toUInt8.toUInt64 <<< 24)).toUInt32.toNat = v.toNat
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  have hb0 : v.toUInt8.toUInt64.toNat = v.toNat % 256 := by
    rw [UInt8.toNat_toUInt64, UInt32.toNat_toUInt8]
  have hb1 : (v >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 8) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
      show (8 : UInt32).toNat % 32 = 8 from rfl, Nat.shiftRight_eq_div_pow]
  have hb2 : (v >>> 16).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 16) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
      show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftRight_eq_div_pow]
  have hb3 : (v >>> 24).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 24) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
      show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.shiftRight_eq_div_pow]
  have hm1 : (v.toNat / 2 ^ 8 % 256) * 2 ^ 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  have hm2 : (v.toNat / 2 ^ 16 % 256) * 2 ^ 16 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  have hm3 : (v.toNat / 2 ^ 24 % 256) * 2 ^ 24 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  rw [UInt64.toNat_toUInt32, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft,
    hb0, hb1, hb2, hb3,
    show (8 : UInt64).toNat % 64 = 8 from rfl,
    show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (24 : UInt64).toNat % 64 = 24 from rfl,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_mul_two_pow,
    show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_div_two_pow]
  by_cases h32 : k < 32
  · by_cases h8 : k < 8
    · have h8n : ¬ 8 ≤ k := by omega
      have h16n : ¬ 16 ≤ k := by omega
      have h24n : ¬ 24 ≤ k := by omega
      simp [h32, h8, h8n, h16n, h24n]
    · by_cases h16 : k < 16
      · have h8ge : 8 ≤ k := by omega
        have h16n : ¬ 16 ≤ k := by omega
        have h24n : ¬ 24 ≤ k := by omega
        have hk8 : k - 8 < 8 := by omega
        simp [h32, h8, h8ge, h16n, h24n, hk8, Nat.sub_add_cancel h8ge]
      · by_cases h24 : k < 24
        · have h16ge : 16 ≤ k := by omega
          have h24n : ¬ 24 ≤ k := by omega
          have hk8 : ¬ k - 8 < 8 := by omega
          have hk16 : k - 16 < 8 := by omega
          simp [h32, h8, h16ge, h24n, hk8, hk16, Nat.sub_add_cancel h16ge]
        · have h24ge : 24 ≤ k := by omega
          have hk8 : ¬ k - 8 < 8 := by omega
          have hk16 : ¬ k - 16 < 8 := by omega
          have hk24 : k - 24 < 8 := by omega
          simp [h32, h8, h24ge, hk8, hk16, hk24, Nat.sub_add_cancel h24ge]
  · have hlt : v.toNat < 2 ^ k := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h32, Nat.testBit_lt_two_pow hlt]

/-- `Sys.stopSignals` is the exact bitmask of `SIGINT` (bit 1) and `SIGTERM` (bit 14),
`Sys.scratch n` starts empty, `Sys.pinToCore` rejects cores `≥ 1024` without issuing a syscall,
and `Sys.pinToNth` returns `false` on an empty CPU set. -/
theorem sys_signals_scratch_and_pin_guards (n core k : Nat) (hcore : core ≥ 1024) :
    Sys.stopSignals = (((1 : UInt64) <<< 1) ||| ((1 : UInt64) <<< 14)) ∧
    (Sys.stopSignals &&& ((1 : UInt64) <<< 1)) ≠ 0 ∧
    (Sys.stopSignals &&& ((1 : UInt64) <<< 14)) ≠ 0 ∧
    (Sys.scratch n).size = 0 ∧
    Sys.pinToCore core = pure false ∧
    Sys.pinToNth #[] k = pure false := by
  refine ⟨by decide, by decide, by decide, rfl, ?_, ?_⟩
  · unfold Sys.pinToCore; simp [hcore]
  · unfold Sys.pinToNth; simp

end Proofs.EncodingCore.CoreLib
