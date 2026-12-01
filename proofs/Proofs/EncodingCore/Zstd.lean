import Proofs.Prelude
import Encoding.Zstd

/-!
# Formal Verification of `Encoding.Zstd`

Proves real, kernel-checked properties directly on the production Zstandard decoder
definitions in `lib/Encoding/Zstd.lean`:

- Exact floor-`log2` specification of `Zstd.highBit` (`2 ^ highBit x ≤ x < 2 ^ (highBit x + 1)`).
- Backward bitstream (`Back.init`, `Back.peek`, `Back.skip`, `Back.refill`) bounds and `over`
  monotonicity.
- FSE `rleTable`, `chooseTable` (all 4 modes), RFC 8878 literal/match base & extra-bit tables,
  and XXH64 prime invariants.
- Decoder creation, sticky error invariant, bad-magic rejection, and reserved-bit rejection.
- **Universal zip-bomb / output-cap safety** for `Zstd.decompressAtMost` and `Zstd.decompress`
  (`≤ limit` / `≤ 1 GiB`) via well-founded loop induction over `Decoder.feed` and output
  monotonicity of `Decoder.block`.
- **Universal raw-block single-segment frame round-trip** for every payload `1 ≤ p.size < 256`.

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`.
-/

namespace Proofs.EncodingCore.Zstd

-- ============================================================================
-- Shared Lean 4.36 Core Loop, ByteArray, and Bitwise Helpers
-- ============================================================================

private def stepPost {α : Type} (P Q : α → Prop) : ForInStep α → Prop
  | .done s' => Q s'
  | .yield s' => P s'

private theorem while_ind {α : Type} {P Q : α → Prop} (m : α → Nat)
    {body : PUnit → α → Id (ForInStep α)}
    (hstep : ∀ s, P s → stepPost (fun s' => P s' ∧ m s' < m s) Q (Id.run (body () s)))
    (s : α) (hs : P s) :
    Q (Id.run (forIn Lean.Loop.mk s body)) := by
  suffices ∀ k s, m s ≤ k → P s → Q (Id.run (Lean.Loop.forIn Lean.Loop.mk s body)) from
    this (m s) s (Nat.le_refl _) hs
  intro k
  induction k with
  | zero =>
    intro s hm hp
    have h := hstep s hp
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [Id.run_bind]
    cases hres : Id.run (body () s) with
    | done s' => simp only [hres, stepPost] at h; exact h
    | yield s' => simp only [hres, stepPost] at h; omega
  | succ k ih =>
    intro s hm hp
    have h := hstep s hp
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [Id.run_bind]
    cases hres : Id.run (body () s) with
    | done s' => simp only [hres, stepPost] at h; exact h
    | yield s' => simp only [hres, stepPost] at h; exact ih s' (by omega) h.1

private theorem while_unroll {α : Type} (s : α) (body : PUnit → α → Id (ForInStep α)) :
    Id.run (forIn Lean.Loop.mk s body) =
      match Id.run (body () s) with
      | .done s' => s'
      | .yield s' => Id.run (forIn Lean.Loop.mk s' body) := by
  change Id.run (Lean.Loop.forIn Lean.Loop.mk s body) = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp only [Id.run_bind]
  cases Id.run (body () s) <;> rfl

private theorem while_step_post {α : Type} {P : α → Prop} {body : PUnit → α → Id (ForInStep α)}
    {s : α}
    (h : stepPost (fun s' => P (Id.run (forIn Lean.Loop.mk s' body))) P (Id.run (body () s))) :
    P (Id.run (forIn Lean.Loop.mk s body)) := by
  rw [while_unroll]
  cases hres : Id.run (body () s) with
  | done s' => simp only [hres, stepPost] at h; exact h
  | yield s' => simp only [hres, stepPost] at h; exact h

private theorem step_ite_pos {α : Type} {P Q : α → Prop} {c : Prop} [Decidable c]
    {a b : Id (ForInStep α)} (hc : c) (ha : stepPost P Q a.run) :
    stepPost P Q (if c then a else b).run := by
  simp only [hc, ↓reduceIte]; exact ha

private theorem step_ite_neg {α : Type} {P Q : α → Prop} {c : Prop} [Decidable c]
    {a b : Id (ForInStep α)} (hc : ¬ c) (hb : stepPost P Q b.run) :
    stepPost P Q (if c then a else b).run := by
  simp only [hc, ↓reduceIte]; exact hb

private theorem step_bind_eq {α β : Type} {P Q : β → Prop}
    {m : Id α} {v : α} {k : α → Id (ForInStep β)}
    (hm : m.run = v) (hk : stepPost P Q (k v).run) :
    stepPost P Q (m >>= k).run := by
  change stepPost P Q (k m.run).run
  rw [hm]; exact hk

private theorem forIn_state_congr {α : Type} {P : α → Prop} {body : PUnit → α → Id (ForInStep α)}
    {s1 s2 : α} (h : s1 = s2) (hp : P (Id.run (forIn Lean.Loop.mk s2 body))) :
    P (Id.run (forIn Lean.Loop.mk s1 body)) := by
  rw [h]; exact hp

private theorem forIn_feed_cap {P : Zstd.Decoder × ByteArray × ByteArray × Nat × Bool → Prop}
    {d : Zstd.Decoder} {cap : Nat} {w : ByteArray} {o : Nat} {wait : Bool}
    {body : PUnit → Zstd.Decoder × ByteArray × ByteArray × Nat × Bool →
      Id (ForInStep (Zstd.Decoder × ByteArray × ByteArray × Nat × Bool))}
    (h : ∀ c : Nat, P (Id.run (forIn Lean.Loop.mk (d, ByteArray.emptyWithCapacity c, w, o, wait) body))) :
    P (Id.run (forIn Lean.Loop.mk (d, ByteArray.emptyWithCapacity cap, w, o, wait) body)) :=
  h cap

private theorem id_bind_rule {α β : Type} (P : α → Prop) {Q : β → Prop}
    {m : Id α} {k : α → Id β} (hm : P m.run) (hk : ∀ a, P a → Q (k a).run) :
    Q (m >>= k).run := hk m.run hm

private theorem id_ite {α : Type} {Q : α → Prop} {c : Prop} [Decidable c]
    {a b : Id α} (ha : c → Q a.run) (hb : ¬ c → Q b.run) :
    Q (if c then a else b).run := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

private theorem step_ite {α : Type} {P Q : α → Prop} {c : Prop} [Decidable c]
    {a b : Id (ForInStep α)}
    (ha : c → stepPost P Q a.run)
    (hb : ¬ c → stepPost P Q b.run) :
    stepPost P Q (if c then a else b).run := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

private theorem step_bind {α β : Type} {P Q : β → Prop}
    {m : Id α} {k : α → Id (ForInStep β)}
    (hk : ∀ a, stepPost P Q (k a).run) :
    stepPost P Q (m >>= k).run :=
  hk m.run

private theorem list_forIn_ind_pq {α β : Type} {P Q : β → Prop}
    (l : List α) (b : β) (f : α → β → Id (ForInStep β))
    (hb : P b) (hpq : ∀ s, P s → Q s)
    (hstep : ∀ a s, P s → stepPost P Q (Id.run (f a s))) :
    Q (Id.run (forIn l b f)) := by
  induction l generalizing b with
  | nil => exact hpq b hb
  | cons x xs ih =>
    simp only [List.forIn_cons, Id.run_bind]
    have h := hstep x b hb
    cases hf : Id.run (f x b) with
    | done s' => simp only [hf, stepPost] at h; exact h
    | yield s' => simp only [hf, stepPost] at h; exact ih s' h

private theorem range_forIn_ind_pq {β : Type} {P Q : β → Prop}
    (a b : Nat) (init : β) (f : Nat → β → Id (ForInStep β))
    (hinit : P init) (hpq : ∀ s, P s → Q s)
    (hstep : ∀ i s, P s → stepPost P Q (Id.run (f i s))) :
    Q (Id.run (forIn [a:b] init f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_forIn_ind_pq _ init f hinit hpq hstep

private theorem range_forIn_push_size (n : Nat) (init : ByteArray) (g : Nat → ByteArray → UInt8) :
    (Id.run (forIn [0:n] init fun i o => pure (ForInStep.yield (o.push (g i o))))).size =
      init.size + n := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  suffices ∀ (start k : Nat) (acc : ByteArray),
      (Id.run (forIn (List.range' start k) acc fun i o =>
        pure (ForInStep.yield (o.push (g i o))))).size = acc.size + k from
    this 0 n init
  intro start k
  induction k generalizing start with
  | zero => intro acc; simp
  | succ k ih =>
    intro acc
    simp only [List.range'_succ, List.forIn_cons, Id.run_bind, Id.run_pure]
    rw [ih (start + 1) (acc.push (g start acc)), ByteArray.size_push]
    omega

private theorem ba_copySlice_size_at_end (src dest : ByteArray) (srcOff len : Nat) :
    (src.copySlice srcOff dest dest.size len).size =
      dest.size + min len (src.size - srcOff) := by
  unfold ByteArray.copySlice
  simp only [ByteArray.size, Array.size_append, Array.size_extract]
  omega

private theorem ba_copySlice_size_le (src dest : ByteArray) (srcOff len : Nat) :
    dest.size ≤ (src.copySlice srcOff dest dest.size len).size := by
  rw [ba_copySlice_size_at_end]
  omega

private theorem ba_copySlice_slice_into_empty (src : ByteArray) (srcOff len cap : Nat)
    (_hfit : srcOff + len ≤ src.size) :
    src.copySlice srcOff (ByteArray.emptyWithCapacity cap)
      (ByteArray.emptyWithCapacity cap).size len = src.extract srcOff (srcOff + len) := by
  apply Proofs.byteArray_ext
  unfold ByteArray.extract
  unfold ByteArray.copySlice
  have hempty : (ByteArray.emptyWithCapacity cap).data = #[] := rfl
  have hempty0 : ByteArray.empty.data = #[] := rfl
  simp only [ByteArray.size, hempty, hempty0, Array.size_empty, Array.extract_empty,
    Array.empty_append, Array.append_empty, Nat.add_sub_cancel_left]

private theorem ba_append_getElem!_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have hlt : i < (a ++ b).size := by rw [Proofs.byteArray_append_size]; omega
  rw [getElem!_pos (c := a ++ b) i hlt, getElem!_pos (c := a) i h]
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
  exact Array.getElem_append_left h

private theorem ba_append_getElem!_right (a b : ByteArray) (j : Nat) (h : j < b.size) :
    (a ++ b)[a.size + j]! = b[j]! := by
  have hlt : a.size + j < (a ++ b).size := by rw [Proofs.byteArray_append_size]; omega
  rw [getElem!_pos (c := a ++ b) (a.size + j) hlt, getElem!_pos (c := b) j h]
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
  have hle : a.data.size ≤ a.size + j := Nat.le_add_right _ _
  rw [Array.getElem_append_right hle]
  have hsub : a.size + j - a.data.size = j := Nat.add_sub_cancel_left _ _
  simp only [hsub]

private theorem ba_extract_size (b : ByteArray) (s e : Nat) (hse : s ≤ e) (he : e ≤ b.size) :
    (b.extract s e).size = e - s := by
  rw [ByteArray.size_extract]; omega

private theorem ba_extract_getElem! (b : ByteArray) (s e i : Nat) (hi : i < e - s) (he : e ≤ b.size) :
    (b.extract s e)[i]! = b[s + i]! := by
  have hsz : i < (b.extract s e).size := by rw [ByteArray.size_extract]; omega
  have hbi : s + i < b.size := by omega
  rw [getElem!_pos (c := b.extract s e) i hsz, getElem!_pos (c := b) (s + i) hbi]
  exact ByteArray.getElem_extract hsz

private theorem byteArray_eq_of_getElem! (a b : ByteArray) (hsz : a.size = b.size)
    (h : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have heq := h i hi1
    have h1 : a[i]! = a[i] := getElem!_pos a i hi1
    have h2 : b[i]! = b[i] := getElem!_pos b i hi2
    rw [h1, h2] at heq
    exact heq

private theorem nat_and_pow_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

private theorem nat_or_mul_two_pow (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  rw [← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ k ≤ i := by omega
    have hshift : (a + (b <<< k)).testBit i = a.testBit i := by
      rw [Nat.shiftLeft_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2 ^ i ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdvd
      have h2 : 2 ∣ c := by
        have : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.pow_succ] at this
        rw [hc] at this
        exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos i)).mp this
      obtain ⟨d, rfl⟩ := h2
      have hdiv : (a + b * (2 ^ i * (2 * d))) / 2 ^ i = a / 2 ^ i + b * (2 * d) := by
        rw [show b * (2 ^ i * (2 * d)) = 2 ^ i * (b * (2 * d)) by
          rw [← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc]]
        exact Nat.add_mul_div_left a (b * (2 * d)) (Nat.two_pow_pos i)
      rw [hc, hdiv]
      have hmul2 : b * (2 * d) = 2 * (b * d) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
      rw [hmul2, Nat.add_mul_mod_self_left]
    simp only [hge, decide_false, Bool.false_and, Bool.or_false, hshift]
  · have hge : k ≤ i := by omega
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    have hshift : (a + (b <<< k)).testBit i = b.testBit (i - k) := by
      rw [Nat.shiftLeft_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right a b (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    simp only [hge, decide_true, Bool.true_and, ha0, Bool.false_or, hshift]

private theorem uint8_toNat_toUInt8 (n : Nat) : n.toUInt8.toNat = n % 256 := rfl
private theorem uint64_toNat_toUInt64 (n : Nat) : n.toUInt64.toNat = n % 2 ^ 64 := rfl

-- ============================================================================
-- Encoding.Zstd Theorems
-- ============================================================================

/-- **Exact floor-`log2` specification of `Zstd.highBit`**:
`highBit 0 = 0`, and for every `x ≥ 1`, `2 ^ highBit x ≤ x < 2 ^ (highBit x + 1)`. -/
theorem zstd_highBit_spec (x : Nat) :
    (x = 0 → Zstd.highBit x = 0) ∧
    (x ≥ 1 → 2 ^ Zstd.highBit x ≤ x ∧ x < 2 ^ (Zstd.highBit x + 1)) := by
  constructor
  · intro hx; subst hx
    unfold Zstd.highBit
    simp only [Id.run_bind]
    rw [while_unroll]
    simp
  · intro hx
    unfold Zstd.highBit
    simp only [Id.run_bind]
    have hinv := while_ind
      (P := fun st : Nat × Nat => st.2 ≥ 1 ∧ st.2 * 2 ^ st.1 ≤ x ∧ x < (st.2 + 1) * 2 ^ st.1)
      (Q := fun st : Nat × Nat => 2 ^ st.1 ≤ x ∧ x < 2 ^ (st.1 + 1))
      (m := fun st => st.2)
      (body := fun _ st =>
        if st.2 > 1 then pure (ForInStep.yield (st.1 + 1, st.2 / 2))
        else pure (ForInStep.done st))
      (fun ⟨n, v⟩ ⟨hv1, hlo, hhi⟩ => by
        by_cases hgt : v > 1
        · simp only [hgt, ↓reduceIte, Id.run_pure, stepPost]
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
          have hdiv1 : (v / 2) * 2 ≤ v := by omega
          have hdiv2 : v + 1 ≤ (v / 2 + 1) * 2 := by omega
          refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
          · calc (v / 2) * 2 ^ (n + 1) = ((v / 2) * 2) * 2 ^ n := by rw [hpow, Nat.mul_assoc]
              _ ≤ v * 2 ^ n := Nat.mul_le_mul_right _ hdiv1
              _ ≤ x := hlo
          · calc x < (v + 1) * 2 ^ n := hhi
              _ ≤ ((v / 2 + 1) * 2) * 2 ^ n := Nat.mul_le_mul_right _ hdiv2
              _ = (v / 2 + 1) * 2 ^ (n + 1) := by rw [hpow, Nat.mul_assoc]
        · simp only [hgt, ↓reduceIte, Id.run_pure, stepPost]
          have hvEq : v = 1 := by omega
          subst hvEq
          rw [Nat.one_mul] at hlo
          rw [Nat.pow_succ, Nat.mul_comm]
          exact ⟨hlo, hhi⟩)
      (0, x) ⟨hx, by simp, by simp⟩
    simpa using hinv

/-- `Zstd.Back.init` marks any empty, out-of-bounds, or zero-terminated backward stream invalid
(`over = 1`, `finished = false`). -/
theorem zstd_back_init_invalid (b : ByteArray) (start stop : Nat)
    (hbad : stop ≤ start ∨ stop > b.size ∨ b[stop - 1]! = 0) :
    Zstd.Back.init b start stop = ⟨0, 0, start, start, 1⟩ ∧
    (Zstd.Back.init b start stop).finished = false := by
  have hcond : (decide (stop ≤ start) || decide (stop > b.size) || (b[stop - 1]! == 0)) = true := by
    rcases hbad with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  have heq : Zstd.Back.init b start stop = ⟨0, 0, start, start, 1⟩ := by
    unfold Zstd.Back.init
    simp [hcond]
  exact ⟨heq, by rw [heq]; simp [Zstd.Back.finished]⟩

/-- `Zstd.Back.peek` returns `0` for `n = 0` and stays strictly below `2 ^ n` for all `1 ≤ n ≤ 64`. -/
theorem zstd_back_peek_bounds (r : Zstd.Back) (n : Nat) :
    (n = 0 → r.peek n = 0) ∧
    (1 ≤ n → n ≤ 64 → (r.peek n).toNat < 2 ^ n) := by
  constructor
  · intro hn; subst hn; rfl
  · intro h1 h64
    unfold Zstd.Back.peek
    have hne : (n == 0) = false := by simp; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hsh : (64 - n).toUInt64.toNat % 64 = 64 - n := by
      have h1' : (64 - n).toUInt64.toNat = 64 - n := by
        change (64 - n) % 2 ^ 64 = 64 - n; exact Nat.mod_eq_of_lt (by omega)
      rw [h1', Nat.mod_eq_of_lt (by omega)]
    have htoNat : (r.hold >>> (64 - n).toUInt64).toNat = r.hold.toNat / 2 ^ (64 - n) := by
      rw [UInt64.toNat_shiftRight, hsh, Nat.shiftRight_eq_div_pow]
    rw [htoNat]
    have hlt64 : r.hold.toNat < 2 ^ 64 := r.hold.toBitVec.isLt
    have hpow : 2 ^ (64 - n) * 2 ^ n = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    exact Nat.div_lt_of_lt_mul (by rw [hpow]; exact hlt64)

/-- `Zstd.Back.refill` preserves `over`, and `Zstd.Back.skip` never decreases `over` (strictly
increasing it whenever more bits than `r.count` are skipped). -/
theorem zstd_back_skip_over_monotone (r : Zstd.Back) (b : ByteArray) (n : Nat) :
    (r.refill b).over = r.over ∧
    r.over ≤ (r.skip b n).over ∧
    (n > r.count → (r.skip b n).over = r.over + (n - r.count)) := by
  have href : ∀ r0 : Zstd.Back, (r0.refill b).over = r0.over := fun r0 => by
    unfold Zstd.Back.refill
    simp only [Id.run_bind]
    have _ : ∀ (st : UInt64 × Nat × Nat), (({ r0 with hold := st.1, count := st.2.1, at_ := st.2.2 } : Zstd.Back)).over = r0.over :=
      fun _ => rfl
    rfl
  refine ⟨href r, ?_, ?_⟩
  · unfold Zstd.Back.skip
    by_cases hle : n ≤ r.count
    · simp only [hle, ↓reduceIte]
      split
      · rw [href]; exact Nat.le_refl _
      · exact Nat.le_refl _
    · simp only [hle, ↓reduceIte]; omega
  · intro hgt
    unfold Zstd.Back.skip
    have hnot : ¬ n ≤ r.count := by omega
    simp [hnot]

/-- `Zstd.rleTable sym` constructs a valid 1-state FSE table (`log = 0`, symbol `sym`, 0 bits, base 0). -/
theorem zstd_rleTable_spec (sym : UInt8) :
    let t := Zstd.rleTable sym
    t.log = 0 ∧ t.symbol.size = 1 ∧ t.symbol[0]! = sym ∧
    t.bits.size = 1 ∧ t.bits[0]! = 0 ∧ t.base = #[0] := by
  dsimp only [Zstd.rleTable]
  refine ⟨rfl, by simp [ByteArray.size_push], ?_, by simp [ByteArray.size_push], ?_, rfl⟩
  · exact ByteArray.getElem!_push_eq ByteArray.empty sym
  · exact ByteArray.getElem!_push_eq ByteArray.empty 0

/-- Exact dispatch specification for all 4 sequence-table modes in `Zstd.chooseTable`:
`0` = standard table, `1` = RLE symbol (rejecting EOF), `2` = `readTable`, `3` = repeat
(rejecting an empty previous table). -/
theorem zstd_chooseTable_spec (b : ByteArray) (o stop maxLog maxSymbol : Nat)
    (std prev : Zstd.Table) :
    Zstd.chooseTable 0 b o stop std prev maxLog maxSymbol = (std, o) ∧
    (o < stop → Zstd.chooseTable 1 b o stop std prev maxLog maxSymbol = (Zstd.rleTable b[o]!, o + 1)) ∧
    (o ≥ stop → Zstd.chooseTable 1 b o stop std prev maxLog maxSymbol = (Zstd.noTable, Wire.bad)) ∧
    Zstd.chooseTable 2 b o stop std prev maxLog maxSymbol = Zstd.readTable b o stop maxLog maxSymbol ∧
    (prev.symbol.size = 0 → Zstd.chooseTable 3 b o stop std prev maxLog maxSymbol = (prev, Wire.bad)) ∧
    (prev.symbol.size > 0 → Zstd.chooseTable 3 b o stop std prev maxLog maxSymbol = (prev, o)) := by
  refine ⟨by rfl, fun h => by unfold Zstd.chooseTable; simp [h],
    fun h => by unfold Zstd.chooseTable; simp [Nat.not_lt.mpr h],
    by unfold Zstd.chooseTable; rfl,
    fun h => by unfold Zstd.chooseTable; simp [h],
    fun h => by
      unfold Zstd.chooseTable
      have hne : (prev.symbol.size == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      simp only [show ((3 : UInt64) == 0) = false by decide,
        show ((3 : UInt64) == 1) = false by decide,
        show ((3 : UInt64) == 2) = false by decide,
        hne, Bool.false_eq_true, ↓reduceIte]⟩

/-- Static RFC 8878 literal/match base & extra-bit tables, XXH64 prime constants (all 5 odd and
pairwise distinct), and the 1 GiB `Zstd.defaultLimit`. -/
theorem zstd_tables_and_xxh_invariants :
    Zstd.literalBase.size = 36 ∧
    Zstd.literalBits.size = 36 ∧
    (∀ i : Fin 36, Zstd.literalBits[i.val]! ≤ 16) ∧
    Zstd.matchBase.size = 53 ∧
    Zstd.matchBits.size = 53 ∧
    (∀ i : Fin 53, 3 ≤ Zstd.matchBase[i.val]! ∧ Zstd.matchBits[i.val]! ≤ 16) ∧
    Zstd.defaultLimit = 2 ^ 30 ∧
    (Zstd.xxP1 &&& 1 = 1 ∧ Zstd.xxP2 &&& 1 = 1 ∧ Zstd.xxP3 &&& 1 = 1 ∧
     Zstd.xxP4 &&& 1 = 1 ∧ Zstd.xxP5 &&& 1 = 1) ∧
    (Zstd.xxP1 ≠ Zstd.xxP2 ∧ Zstd.xxP1 ≠ Zstd.xxP3 ∧ Zstd.xxP1 ≠ Zstd.xxP4 ∧
     Zstd.xxP1 ≠ Zstd.xxP5 ∧ Zstd.xxP2 ≠ Zstd.xxP3 ∧ Zstd.xxP2 ≠ Zstd.xxP4 ∧
     Zstd.xxP2 ≠ Zstd.xxP5 ∧ Zstd.xxP3 ≠ Zstd.xxP4 ∧ Zstd.xxP3 ≠ Zstd.xxP5 ∧
     Zstd.xxP4 ≠ Zstd.xxP5) := by
  decide

/-- `Zstd.Decoder.create` and `Zstd.Decoder.createAtMost` initialize RFC 8878 repeat offsets
`(1, 4, 8)`, clean error/total state, and the requested output cap. -/
theorem zstd_decoder_create_spec (limit : Nat) :
    let d := Zstd.Decoder.createAtMost limit
    d.limit = limit ∧ d.error = "" ∧ d.total = 0 ∧ d.inFrame = false ∧
    d.atEnd = false ∧ d.rep1 = 1 ∧ d.rep2 = 4 ∧ d.rep3 = 8 ∧
    d.pending = ByteArray.empty ∧ d.window = ByteArray.empty := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Once `Zstd.Decoder.error` is non-empty, `Decoder.feed` is completely sticky and emits zero bytes. -/
theorem zstd_decoder_feed_sticky_error (d : Zstd.Decoder) (chunk : ByteArray)
    (herr : d.error ≠ "") :
    d.feed chunk = (d, ByteArray.empty) := by
  unfold Zstd.Decoder.feed
  have hne : (d.error != "") = true := by simp [herr]
  simp [hne]

/-- `Zstd.Decoder.feed` rejects any 4+ byte stream whose initial 32-bit magic is neither
Zstandard (`0xFD2FB528`) nor a skippable frame (`0x184D2A50..0x184D2A5F`). -/
theorem zstd_decoder_feed_rejects_bad_magic (limit : Nat) (b : ByteArray)
    (hlen : 4 ≤ b.size)
    (hnotSkip : (Wire.u32 b 0 &&& 0xFFFFFFF0) ≠ 0x184D2A50)
    (hnotZstd : Wire.u32 b 0 ≠ 0xFD2FB528) :
    ((Zstd.Decoder.createAtMost limit).feed b).1.error = "not a Zstandard stream" ∧
    ((Zstd.Decoder.createAtMost limit).feed b).2 = ByteArray.empty := by
  unfold Zstd.Decoder.feed
  simp only [Zstd.Decoder.createAtMost, Zstd.Decoder.create, Proofs.byteArray_empty_size,
    beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Id.run_bind]
  rw [while_unroll]
  have hskipF : ((Wire.u32 b 0 &&& 0xFFFFFFF0) == 0x184D2A50) = false := by simp [hnotSkip]
  have hzstdT : (Wire.u32 b 0 != 0xFD2FB528) = true := by simp [hnotZstd]
  simp only [Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    show ¬ (0 + 4 > b.size) by omega, hskipF, hzstdT, Bool.false_eq_true,
    Zstd.Decoder.fail, Id.run_pure]
  rw [while_unroll]
  simp only [show ("not a Zstandard stream" == "") = false by decide,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
  refine ⟨trivial, ?_⟩
  apply Proofs.byteArray_ext; rfl

/-- `Zstd.Decoder.feed` rejects any Zstandard frame header whose RFC 8878 reserved bit (`0x08`) is set. -/
theorem zstd_decoder_feed_rejects_reserved_bit (limit : Nat) (b : ByteArray)
    (hlen : 18 ≤ b.size)
    (hmagic : Wire.u32 b 0 = 0xFD2FB528)
    (hres : (b[4]!.toNat &&& 8) ≠ 0) :
    ((Zstd.Decoder.createAtMost limit).feed b).1.error = "reserved bit set in the frame header" ∧
    ((Zstd.Decoder.createAtMost limit).feed b).2 = ByteArray.empty := by
  have hdesc_le : b[4]!.toNat < 256 := b[4]!.toBitVec.isLt
  have hhdr_le :
      5 + (if ((b[4]!.toNat >>> 5) &&& 1 == 1) = true then 0 else 1) +
        (if (b[4]!.toNat &&& 3 == 3) = true then 4 else b[4]!.toNat &&& 3) +
        (if (b[4]!.toNat >>> 6 == 0) = true then
          if ((b[4]!.toNat >>> 5) &&& 1 == 1) = true then 1 else 0
        else if (b[4]!.toNat >>> 6 == 1) = true then 2
        else if (b[4]!.toNat >>> 6 == 2) = true then 4 else 8) ≤ 18 := by
    have ha3 : b[4]!.toNat &&& 3 ≤ 3 := by
      rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, nat_and_pow_sub_one]; omega
    have h1 : (if ((b[4]!.toNat >>> 5) &&& 1 == 1) = true then 0 else 1) ≤ 1 := by split <;> omega
    have h2 : (if (b[4]!.toNat &&& 3 == 3) = true then 4 else b[4]!.toNat &&& 3) ≤ 4 := by split <;> omega
    have h3 : (if (b[4]!.toNat >>> 6 == 0) = true then
          if ((b[4]!.toNat >>> 5) &&& 1 == 1) = true then 1 else 0
        else if (b[4]!.toNat >>> 6 == 1) = true then 2
        else if (b[4]!.toNat >>> 6 == 2) = true then 4 else 8) ≤ 8 := by
      split
      · split <;> omega
      · split
        · omega
        · split <;> omega
    omega
  unfold Zstd.Decoder.feed
  simp only [Zstd.Decoder.createAtMost, Zstd.Decoder.create, Proofs.byteArray_empty_size,
    beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Id.run_bind]
  rw [while_unroll]
  have hskipF : ((0xFD2FB528 : UInt64) &&& 0xFFFFFFF0 == 0x184D2A50) = false := by decide
  have hresT : ((b[4]!.toNat &&& 8) != 0) = true := by simp [hres]
  simp only [Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    show ¬ (0 + 4 > b.size) by omega, hmagic, hskipF, bne_self_eq_false, Bool.false_eq_true,
    show (decide (0 + 18 > b.size) && decide (0 + 6 > b.size)) = false by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega,
    Nat.zero_add, show ¬ (5 + (if ((b[4]!.toNat >>> 5) &&& 1 == 1) = true then 0 else 1) +
        (if (b[4]!.toNat &&& 3 == 3) = true then 4 else b[4]!.toNat &&& 3) +
        (if (b[4]!.toNat >>> 6 == 0) = true then
          if ((b[4]!.toNat >>> 5) &&& 1 == 1) = true then 1 else 0
        else if (b[4]!.toNat >>> 6 == 1) = true then 2
        else if (b[4]!.toNat >>> 6 == 2) = true then 4 else 8) > b.size) by omega,
    hresT, Zstd.Decoder.fail, Id.run_pure]
  rw [while_unroll]
  simp only [show ("reserved bit set in the frame header" == "") = false by decide,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
  refine ⟨trivial, ?_⟩
  apply Proofs.byteArray_ext; rfl

private theorem decoder_fail_ne (d : Zstd.Decoder) (msg : String) (h : msg ≠ "") :
    (d.fail msg).error ≠ "" := fun he => h he

private theorem while_pair_push {n : Nat} {s0 : ByteArray × Nat}
    {body : PUnit → ByteArray × Nat → Id (ForInStep (ByteArray × Nat))}
    {lim : Nat}
    (hstep : ∀ o k, n ≤ o.size →
      stepPost (fun st' => n ≤ st'.1.size ∧ lim - st'.2 < lim - k) (fun st' => n ≤ st'.1.size)
        (Id.run (body () (o, k))))
    (h0 : n ≤ s0.1.size) :
    n ≤ (Id.run (forIn Lean.Loop.mk s0 body)).1.size :=
  while_ind (P := fun st => n ≤ st.1.size) (Q := fun st => n ≤ st.1.size)
    (fun st => lim - st.2) (fun ⟨o, k⟩ ho => hstep o k ho) s0 h0

private theorem step_push_lt {n k lim : Nat} {o : ByteArray} {byte : UInt8} (ho : n ≤ o.size) :
    stepPost (fun st' : ByteArray × Nat => n ≤ st'.1.size ∧ lim - st'.2 < lim - k)
      (fun st' : ByteArray × Nat => n ≤ st'.1.size)
      (Id.run (if k < lim then pure (ForInStep.yield (o.push byte, k + 1)) else pure (ForInStep.done (o, k)))) := by
  apply step_ite
  · intro hlt
    dsimp only [stepPost, Id.run_pure]
    rw [ByteArray.size_push]
    exact ⟨by omega, by omega⟩
  · intro _; exact ho

private theorem zstd_seq_leaf_monotone
    (d0 d1 : Zstd.Decoder) (window lits out0 out : ByteArray)
    (used run length offset rep1' rep2' rep3' sl' so' sm' : Nat) (r' : Zstd.Back)
    (ll off ml : Zstd.Table)
    (hlim1 : d1.limit = d0.limit) (htot1 : d1.total = d0.total) (hout : out0.size ≤ out.size) :
    let Qblk := fun res : Zstd.Decoder × ByteArray =>
      out0.size ≤ res.2.size ∧ res.1.limit = d0.limit ∧ res.1.total = d0.total
    let PLoop := fun st : Option (Zstd.Decoder × ByteArray) × ByteArray × Nat ×
        Zstd.Back × Nat × Nat × Nat × Nat × Nat × Nat =>
      match st.1 with
      | some res => Qblk res
      | none => out0.size ≤ st.2.1.size
    let d := { d1 with literalLengths := ll, offsets := off, matchLengths := ml }
    stepPost (fun s' => s'.1 = none ∧ out0.size ≤ s'.2.1.size) PLoop
      (Id.run (do
        if r'.over != 0 then
          return ForInStep.done (some (d.fail "corrupt sequences", out), out, used, r', sl', so', sm', rep1', rep2', rep3')
        if used + run > lits.size then
          return ForInStep.done (some (d.fail "sequences use more literals than the block has", out), out, used, r', sl', so', sm', rep1', rep2', rep3')
        if out.size - out0.size + run + length > d.blockMax then
          return ForInStep.done (some (d.fail "a block's output is larger than the block maximum", out), out, used, r', sl', so', sm', rep1', rep2', rep3')
        let mut outM := lits.copySlice used out out.size run
        let usedM := used + run
        let here := outM.size - out0.size
        if offset == 0 || offset > d1.produced + here || offset > d.windowSize then
          return ForInStep.done (some (d.fail "a copy reaches before the start of the window", outM), outM, usedM, r', sl', so', sm', rep1', rep2', rep3')
        let mut k := 0
        if offset > here then
          let old := if offset - here < length then offset - here else length
          let from_ := d1.produced + here - offset
          while k < old do
            outM := outM.push window[(from_ + k) &&& d1.mask]!
            k := k + 1
        while k < length do
          outM := outM.push outM[outM.size - offset]!
          k := k + 1
        return ForInStep.yield (none, outM, usedM, r', sl', so', sm', rep1', rep2', rep3'))) := by
  intro Qblk PLoop d
  apply step_ite; · intro _; exact ⟨hout, hlim1, htot1⟩
  intro _; apply step_ite; · intro _; exact ⟨hout, hlim1, htot1⟩
  intro _; apply step_ite; · intro _; exact ⟨hout, hlim1, htot1⟩
  intro _
  have hout1 : out0.size ≤ (lits.copySlice used out out.size run).size :=
    Nat.le_trans hout (ba_copySlice_size_le _ _ _ _)
  apply step_ite; · intro _; exact ⟨hout1, hlim1, htot1⟩
  intro _
  apply step_ite
  · intro _
    apply id_bind_rule (fun st : ByteArray × Nat => out0.size ≤ st.1.size)
    · exact while_pair_push (fun _ _ ho => by dsimp +zetaHave only; exact step_push_lt ho) hout1
    · intro ⟨outW, kW⟩ houtW
      apply id_bind_rule (fun st : ByteArray × Nat => out0.size ≤ st.1.size)
      · exact while_pair_push (fun _ _ ho => by dsimp +zetaHave only; exact step_push_lt ho) houtW
      · intro ⟨outW2, _⟩ houtW2; exact ⟨rfl, houtW2⟩
  · intro _
    apply id_bind_rule (fun st : ByteArray × Nat => out0.size ≤ st.1.size)
    · exact while_pair_push (fun _ _ ho => by dsimp +zetaHave only; exact step_push_lt ho) hout1
    · intro ⟨outW2, _⟩ houtW2; exact ⟨rfl, houtW2⟩

local macro "zstd_solve_leaf" d0:ident d1:ident window:ident lits:ident out0:ident out:ident used:ident ll:ident off:ident ml:ident hlim1:ident htot1:ident hout:ident : tactic => `(tactic| (
  exact zstd_seq_leaf_monotone $d0 $d1 $window $lits $out0 $out $used _ _ _ _ _ _ _ _ _ _ $ll $off $ml $hlim1 $htot1 $hout
))

local macro "zstd_solve_iter" d0:ident d1:ident window:ident lits:ident out0:ident out:ident used:ident ll:ident off:ident ml:ident hlim1:ident htot1:ident hout:ident : tactic => `(tactic| (
  apply step_ite; · (intro _; exact ⟨$hout, $hlim1, $htot1⟩)
  intro _
  apply step_ite <;> (
    intro _
    apply step_ite
    · intro _; apply step_ite <;> (intro _; zstd_solve_leaf $d0 $d1 $window $lits $out0 $out $used $ll $off $ml $hlim1 $htot1 $hout)
    · intro _
      apply step_ite
      · intro _; apply step_ite <;> (intro _; zstd_solve_leaf $d0 $d1 $window $lits $out0 $out $used $ll $off $ml $hlim1 $htot1 $hout)
      · intro _; apply step_ite <;> (intro _; apply step_ite <;> (intro _; zstd_solve_leaf $d0 $d1 $window $lits $out0 $out $used $ll $off $ml $hlim1 $htot1 $hout))
  )
))

private def blockAfterCount (d1 : Zstd.Decoder) (window b : ByteArray) (stop : Nat) (out0 : ByteArray)
    (literals : ByteArray) (o0 count : Nat) : Zstd.Decoder × ByteArray := Id.run do
  let mut d := d1
  let mut out := out0
  let mut o := o0
  if count == 0 && o != stop then
    return (d.fail "bytes after a sequence count of zero", out)
  let mask := d.mask
  let blockStart := out.size
  let before := d.produced
  let mut used := 0
  if count != 0 then
    if o >= stop then
      return (d.fail "truncated sequences", out)
    let modes := b[o]!.toUInt64
    o := o + 1
    if modes &&& 3 != 0 then
      return (d.fail "reserved bits set in the sequence modes", out)
    let (ll, o1) := Zstd.chooseTable (modes >>> 6) b o stop Zstd.defaultLiteralLengths d.literalLengths 9 35
    if !(Wire.ok o1) then
      return (d.fail "invalid literal-length table", out)
    let (off, o2) := Zstd.chooseTable ((modes >>> 4) &&& 3) b o1 stop Zstd.defaultOffsets d.offsets 8 31
    if !(Wire.ok o2) then
      return (d.fail "invalid offset table", out)
    let (ml, o3) := Zstd.chooseTable ((modes >>> 2) &&& 3) b o2 stop Zstd.defaultMatchLengths d.matchLengths 9 52
    if !(Wire.ok o3) || o3 > stop then
      return (d.fail "invalid match-length table", out)
    d := { d with literalLengths := ll, offsets := off, matchLengths := ml }
    let mut r := Zstd.Back.init b o3 stop
    let mut sl := (r.peek ll.log).toNat
    r := r.skip b ll.log
    let mut so := (r.peek off.log).toNat
    r := r.skip b off.log
    let mut sm := (r.peek ml.log).toNat
    r := r.skip b ml.log
    let mut rep1 := d.rep1
    let mut rep2 := d.rep2
    let mut rep3 := d.rep3
    for i in [0:count] do
      let lcode := ll.symbol[sl]!.toNat
      let ocode := off.symbol[so]!.toNat
      let mcode := ml.symbol[sm]!.toNat
      if lcode > 35 || mcode > 52 || ocode > 31 then
        return (d.fail "corrupt sequences", out)
      let mut value := ((1 : UInt64) <<< ocode.toUInt64).toNat
      if ocode > 24 then
        value := value + ((r.peek (ocode - 24)).toNat <<< 24)
        r := r.skip b (ocode - 24)
        value := value + (r.peek 24).toNat
        r := r.skip b 24
      else
        value := value + (r.peek ocode).toNat
        r := r.skip b ocode
      let mbits := Zstd.matchBits[mcode]!.toNat
      let length := Zstd.matchBase[mcode]!.toNat + (r.peek mbits).toNat
      r := r.skip b mbits
      let lbits := Zstd.literalBits[lcode]!.toNat
      let run := Zstd.literalBase[lcode]!.toNat + (r.peek lbits).toNat
      r := r.skip b lbits
      let mut offset := 0
      if value > 3 then
        offset := value - 3
        rep3 := rep2
        rep2 := rep1
        rep1 := offset
      else
        let which := if run == 0 then value + 1 else value
        if which == 1 then
          offset := rep1
        else
          offset := if which == 2 then rep2 else if which == 3 then rep3 else rep1 - 1
          if which != 2 then
            rep3 := rep2
          rep2 := rep1
          rep1 := offset
      if i + 1 < count then
        let nl := ll.bits[sl]!.toNat
        sl := ll.base[sl]!.toNat + (r.peek nl).toNat
        r := r.skip b nl
        let nm := ml.bits[sm]!.toNat
        sm := ml.base[sm]!.toNat + (r.peek nm).toNat
        r := r.skip b nm
        let no := off.bits[so]!.toNat
        so := off.base[so]!.toNat + (r.peek no).toNat
        r := r.skip b no
      if r.over != 0 then
        return (d.fail "corrupt sequences", out)
      if used + run > literals.size then
        return (d.fail "sequences use more literals than the block has", out)
      if out.size - blockStart + run + length > d.blockMax then
        return (d.fail "a block's output is larger than the block maximum", out)
      out := literals.copySlice used out out.size run
      used := used + run
      let here := out.size - blockStart
      if offset == 0 || offset > before + here || offset > d.windowSize then
        return (d.fail "a copy reaches before the start of the window", out)
      let mut k := 0
      if offset > here then
        let old := if offset - here < length then offset - here else length
        let from_ := before + here - offset
        while k < old do
          out := out.push window[(from_ + k) &&& mask]!
          k := k + 1
      while k < length do
        out := out.push out[out.size - offset]!
        k := k + 1
    if !r.finished then
      return (d.fail "corrupt sequences", out)
    d := { d with rep1 := rep1, rep2 := rep2, rep3 := rep3 }
  if out.size - blockStart + (literals.size - used) > d.blockMax then
    return (d.fail "a block's output is larger than the block maximum", out)
  out := literals.copySlice used out out.size (literals.size - used)
  return (d, out)

private theorem blockAfterCount_monotone (d0 d1 : Zstd.Decoder) (window b : ByteArray) (stop : Nat)
    (out0 lits : ByteArray) (o1 cnt : Nat)
    (hlim1 : d1.limit = d0.limit) (htot1 : d1.total = d0.total) :
    let res := blockAfterCount d1 window b stop out0 lits o1 cnt
    out0.size ≤ res.2.size ∧ res.1.limit = d0.limit ∧ res.1.total = d0.total := by
  let Qblk := fun res : Zstd.Decoder × ByteArray =>
    out0.size ≤ res.2.size ∧ res.1.limit = d0.limit ∧ res.1.total = d0.total
  change Qblk (blockAfterCount d1 window b stop out0 lits o1 cnt)
  unfold blockAfterCount
  apply id_ite; · (intro _; exact ⟨Nat.le_refl _, hlim1, htot1⟩)
  intro _
  apply id_ite
  · intro _
    apply id_ite; · (intro _; exact ⟨Nat.le_refl _, hlim1, htot1⟩)
    intro _
    apply id_ite; · (intro _; exact ⟨Nat.le_refl _, hlim1, htot1⟩)
    intro _
    cases Zstd.chooseTable _ _ _ _ _ _ _ _ with | mk ll o1' =>
    apply id_ite; · (intro _; exact ⟨Nat.le_refl _, hlim1, htot1⟩)
    intro _
    cases Zstd.chooseTable _ _ _ _ _ _ _ _ with | mk off o2' =>
    apply id_ite; · (intro _; exact ⟨Nat.le_refl _, hlim1, htot1⟩)
    intro _
    cases Zstd.chooseTable _ _ _ _ _ _ _ _ with | mk ml o3' =>
    apply id_ite; · (intro _; exact ⟨Nat.le_refl _, hlim1, htot1⟩)
    intro _
    let PLoop := fun st : Option (Zstd.Decoder × ByteArray) × ByteArray × Nat ×
        Zstd.Back × Nat × Nat × Nat × Nat × Nat × Nat =>
      match st.1 with
      | some res => Qblk res
      | none => out0.size ≤ st.2.1.size
    apply id_bind_rule PLoop (Q := Qblk)
    · apply range_forIn_ind_pq (P := fun st => st.1 = none ∧ out0.size ≤ st.2.1.size) (Q := PLoop)
      · exact ⟨rfl, Nat.le_refl _⟩
      · intro st ⟨h1, h2⟩; dsimp only [PLoop]; rw [h1]; exact h2
      · intro i ⟨_, out, used, r, sl, so, sm, rep1, rep2, rep3⟩ ⟨_, hout⟩
        dsimp only at hout ⊢
        zstd_solve_iter d0 d1 window lits out0 out used ll off ml hlim1 htot1 hout
    · intro ⟨retL, outL, usedL, _, _, _, _, _, _, _⟩ hLoop
      cases retL with
      | some res => exact hLoop
      | none =>
        apply id_ite; · (intro _; exact ⟨hLoop, hlim1, htot1⟩)
        intro _
        apply id_ite; · (intro _; exact ⟨hLoop, hlim1, htot1⟩)
        intro _; exact ⟨Nat.le_trans hLoop (ba_copySlice_size_le _ _ _ _), hlim1, htot1⟩
  · intro _
    apply id_ite; · (intro _; exact ⟨Nat.le_refl _, hlim1, htot1⟩)
    intro _; exact ⟨ba_copySlice_size_le _ _ _ _, hlim1, htot1⟩

local macro "zstd_solve_seq" hcnt:ident dH:ident hlimH:ident htotH:ident : tactic => `(tactic| (
  apply id_ite
  · intro _; exact ⟨Nat.le_refl _, $hlimH, $htotH⟩
  · intro _
    apply id_ite
    · intro _
      apply id_ite
      · intro _
        apply id_ite
        · intro _; exact ⟨Nat.le_refl _, $hlimH, $htotH⟩
        · intro _; exact $hcnt $dH _ _ _ $hlimH $htotH
      · intro _
        apply id_ite
        · intro _; exact ⟨Nat.le_refl _, $hlimH, $htotH⟩
        · intro _; exact $hcnt $dH _ _ _ $hlimH $htotH
    · intro _; exact $hcnt $dH _ _ _ $hlimH $htotH
))

local macro "zstd_solve_raw" Qblk:ident d0:ident hcnt:ident hlim0:ident htot0:ident : tactic => `(tactic| (
  apply id_ite
  · intro _; exact ⟨Nat.le_refl _, $hlim0, $htot0⟩
  · intro _
    apply id_ite
    · intro _
      apply id_ite
      · intro _; exact ⟨Nat.le_refl _, $hlim0, $htot0⟩
      · intro _; zstd_solve_seq $hcnt $d0 $hlim0 $htot0
    · intro _
      apply id_ite
      · intro _; exact ⟨Nat.le_refl _, $hlim0, $htot0⟩
      · intro _
        apply id_bind_rule (fun _ : ByteArray => True) (Q := $Qblk)
        · trivial
        · intro _ _; zstd_solve_seq $hcnt $d0 $hlim0 $htot0
))

local macro "zstd_solve_huf_body" Qblk:ident hcnt:ident dH:ident hlimH:ident htotH:ident : tactic => `(tactic| (
  apply id_ite
  · intro _
    cases Zstd.huffmanStream _ _ _ _ _ _ with
    | none => exact ⟨Nat.le_refl _, $hlimH, $htotH⟩
    | some _ => zstd_solve_seq $hcnt $dH $hlimH $htotH
  · intro _
    apply id_ite; · (intro _; exact ⟨Nat.le_refl _, $hlimH, $htotH⟩)
    intro _
    apply id_ite; · (intro _; exact ⟨Nat.le_refl _, $hlimH, $htotH⟩)
    intro _
    apply id_ite; · (intro _; exact ⟨Nat.le_refl _, $hlimH, $htotH⟩)
    intro _
    let P4 := fun st : Option (Zstd.Decoder × ByteArray) × ByteArray =>
      match st.1 with | some res => $Qblk res | none => True
    apply id_bind_rule P4 (Q := $Qblk)
    · apply range_forIn_ind_pq (P := fun st => st.1 = none) (Q := P4)
      · rfl
      · intro s hs; dsimp only [P4]; rw [hs]; trivial
      · intro i ⟨_, litsI⟩ _
        dsimp +zetaHave only
        cases Zstd.huffmanStream _ _ _ _ _ _ with
        | none => dsimp only [stepPost, Id.run_pure]; exact ⟨Nat.le_refl _, $hlimH, $htotH⟩
        | some _ => dsimp only [stepPost, Id.run_pure]
    · intro ⟨ret4, _⟩ h4
      cases ret4 with
      | some res => exact h4
      | none => zstd_solve_seq $hcnt $dH $hlimH $htotH
))

local macro "zstd_solve_huf" Qblk:ident d0:ident hcnt:ident hlim0:ident htot0:ident : tactic => `(tactic| (
  apply id_ite
  · intro _; exact ⟨Nat.le_refl _, $hlim0, $htot0⟩
  · intro _
    apply id_ite
    · intro _
      cases Zstd.readHuffman _ _ _ with | mk h body =>
      apply id_ite
      · intro _; exact ⟨Nat.le_refl _, $hlim0, $htot0⟩
      · intro _
        generalize hdH : ({ $d0 with huffman := h } : Zstd.Decoder) = dH
        have hlimH : dH.limit = ($d0).limit := by rw [← hdH]
        have htotH : dH.total = ($d0).total := by rw [← hdH]
        zstd_solve_huf_body $Qblk $hcnt dH hlimH htotH
    · intro _
      apply id_ite
      · intro _; exact ⟨Nat.le_refl _, $hlim0, $htot0⟩
      · intro _; zstd_solve_huf_body $Qblk $hcnt $d0 $hlim0 $htot0
))

/-- Helper: `Zstd.Decoder.block` never shrinks `out` and preserves `d.limit` and `d.total`. -/
private theorem zstd_block_monotone (d0 : Zstd.Decoder) (window b : ByteArray)
    (start stop : Nat) (out0 : ByteArray) :
    let res := d0.block window b start stop out0
    out0.size ≤ res.2.size ∧ res.1.limit = d0.limit ∧ res.1.total = d0.total := by
  let Qblk := fun res : Zstd.Decoder × ByteArray =>
    out0.size ≤ res.2.size ∧ res.1.limit = d0.limit ∧ res.1.total = d0.total
  have hcnt : ∀ (d1 : Zstd.Decoder) (lits : ByteArray) (o1 cnt : Nat),
      d1.limit = d0.limit → d1.total = d0.total →
      Qblk (blockAfterCount d1 window b stop out0 lits o1 cnt) :=
    fun d1 lits o1 cnt hlim1 htot1 => blockAfterCount_monotone d0 d1 window b stop out0 lits o1 cnt hlim1 htot1
  have hlim0 : d0.limit = d0.limit := rfl
  have htot0 : d0.total = d0.total := rfl
  change Qblk (d0.block window b start stop out0)
  unfold Zstd.Decoder.block
  apply id_ite
  · intro _; exact ⟨Nat.le_refl _, rfl, rfl⟩
  · intro _
    apply id_ite
    · intro _
      apply id_ite
      · intro _; zstd_solve_raw Qblk d0 hcnt hlim0 htot0
      · intro _; apply id_ite <;> (intro _; zstd_solve_raw Qblk d0 hcnt hlim0 htot0)
    · intro _
      apply id_ite
      · intro _; zstd_solve_huf Qblk d0 hcnt hlim0 htot0
      · intro _; apply id_ite <;> (intro _; zstd_solve_huf Qblk d0 hcnt hlim0 htot0)

/-- **Universal Zstd Output-Cap / Zip-Bomb Safety (`Decoder.feed` invariant)**:
For any valid decoder `d0` (`d0.error = ""`, `d0.limit = 0 ∨ d0.total ≤ d0.limit`) and any
chunk `chunk : ByteArray`, `let (d', out) := d0.feed chunk` preserves `d'.limit = d0.limit`,
and whenever `d'.error = ""`, we have `d'.total = d0.total + out.size` and
`d0.limit ≠ 0 → d'.total ≤ d0.limit`. -/
theorem zstd_decoder_feed_limit_invariant (d0 : Zstd.Decoder) (chunk : ByteArray)
    (hok0 : d0.error = "") (hle0 : d0.limit ≠ 0 → d0.total ≤ d0.limit) :
    let res := d0.feed chunk
    res.1.limit = d0.limit ∧
    (res.1.error = "" →
      res.1.total = d0.total + res.2.size ∧
      (d0.limit ≠ 0 → res.1.total ≤ d0.limit)) := by
  let Qfeed := fun res : Zstd.Decoder × ByteArray =>
    res.1.limit = d0.limit ∧
    (res.1.error = "" → res.1.total = d0.total + res.2.size ∧ (d0.limit ≠ 0 → res.1.total ≤ d0.limit))
  change Qfeed (d0.feed chunk)
  unfold Zstd.Decoder.feed
  apply id_ite
  · intro herr; exact absurd (by simpa using herr) (by simp [hok0])
  intro _
  let b := if d0.pending.size == 0 then chunk else d0.pending ++ chunk
  let P := fun st : Zstd.Decoder × ByteArray × ByteArray × Nat × Bool =>
    st.1.limit = d0.limit ∧ st.2.2.2.1 ≤ b.size ∧
    (st.1.error = "" →
      st.1.total = d0.total + st.2.1.size ∧
      (d0.limit ≠ 0 → st.1.total ≤ d0.limit))
  let m := fun st : Zstd.Decoder × ByteArray × ByteArray × Nat × Bool =>
    if st.2.2.2.2 || (st.1.error != "") then 0 else (b.size - st.2.2.2.1) + 1
  apply id_bind_rule (P := P) (Q := Qfeed)
  · apply while_ind (P := P) (Q := P) (m := m)
    · intro ⟨d, out, window, o, waiting⟩ ⟨hlim, hoLe, herrInv⟩
      dsimp only [P] at hlim hoLe herrInv
      apply step_ite
      · intro hloopCond
        have hwF : waiting = false := by
          have := (Bool.and_eq_true _ _).mp hloopCond
          simpa using this.1
        have heEmpty : d.error = "" := by
          have := (Bool.and_eq_true _ _).mp hloopCond
          simpa using this.2
        have hmCur : m (d, out, window, o, waiting) = (b.size - o) + 1 := by
          dsimp only [m]; simp [hwF, heEmpty]
        obtain ⟨htotEq, htotLe⟩ := herrInv heEmpty
        apply step_ite
        · intro _
          apply step_ite
          · intro _
            dsimp only [stepPost, Id.run_pure]
            refine ⟨⟨hlim, hoLe, herrInv⟩, ?_⟩
            rw [hmCur]; dsimp only [m]; simp
          · intro _
            apply step_ite
            · intro _
              apply step_ite
              · intro _
                dsimp only [stepPost, Id.run_pure]
                refine ⟨⟨hlim, hoLe, herrInv⟩, ?_⟩
                rw [hmCur]; dsimp only [m]; simp
              · intro hskW
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hskW
                dsimp only [stepPost, Id.run_pure]
                refine ⟨⟨hlim, by dsimp only [b] at hoLe ⊢; omega, herrInv⟩, ?_⟩
                rw [hmCur]; dsimp only [m, b] at hoLe ⊢
                simp only [hwF, heEmpty, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; omega
            · intro _
              apply step_ite
              · intro _
                dsimp only [stepPost, Id.run_pure]
                refine ⟨⟨hlim, hoLe, fun h => absurd h (decoder_fail_ne _ _ (by decide))⟩, ?_⟩
                rw [hmCur]; dsimp only [m]; simp [hwF, Zstd.Decoder.fail]
              · intro _
                apply step_ite
                · intro _
                  dsimp only [stepPost, Id.run_pure]
                  refine ⟨⟨hlim, hoLe, herrInv⟩, ?_⟩
                  rw [hmCur]; dsimp only [m]; simp
                · intro _
                  apply step_ite
                  · intro _
                    dsimp only [stepPost, Id.run_pure]
                    refine ⟨⟨hlim, hoLe, herrInv⟩, ?_⟩
                    rw [hmCur]; dsimp only [m]; simp
                  · intro hwaitHdr
                    apply step_ite
                    · intro _
                      dsimp only [stepPost, Id.run_pure]
                      refine ⟨⟨hlim, hoLe, fun h => absurd h (decoder_fail_ne _ _ (by decide))⟩, ?_⟩
                      rw [hmCur]; dsimp only [m]; simp [hwF, Zstd.Decoder.fail]
                    · intro _
                      apply step_ite
                      · intro _
                        dsimp only [stepPost, Id.run_pure]
                        refine ⟨⟨hlim, hoLe, fun h => absurd h (decoder_fail_ne _ _ (by decide))⟩, ?_⟩
                        rw [hmCur]; dsimp only [m]; simp [hwF, Zstd.Decoder.fail]
                      · intro _
                        have hwin : ∀ (windowSize : Nat),
                            stepPost (fun st' => P st' ∧ m st' < m (d, out, window, o, waiting)) P
                              (Id.run (do
                                let descriptor := b[o + 4]!.toNat
                                let single := (descriptor >>> 5) &&& 1 == 1
                                let sizeFlag := descriptor >>> 6
                                let dictionary := descriptor &&& 3
                                let dictionaryBytes := if dictionary == 3 then 4 else dictionary
                                let sizeBytes := if sizeFlag == 0 then (if single then 1 else 0) else if sizeFlag == 1 then 2 else if sizeFlag == 2 then 4 else 8
                                let headerSize := 5 + (if single then 0 else 1) + dictionaryBytes + sizeBytes
                                let at_ := o + 5 + (if single then 0 else 1) + dictionaryBytes
                                let content := if sizeBytes == 1 then Wire.u8 b at_ else if sizeBytes == 2 then Wire.u16 b at_ + 256
                                  else if sizeBytes == 4 then Wire.u32 b at_ else if sizeBytes == 8 then Wire.u64 b at_ else 0
                                let declared := if content > 0x7FFFFFFFFFFF then 0x800000000000 else content.toNat
                                if windowSize > 0x8000000 then
                                  return ForInStep.yield (d.fail "the window is larger than 128 MiB", out, window, o, waiting)
                                else
                                  let mut ring := 1024
                                  while ring < windowSize do
                                    ring := ring * 2
                                  let reach := if windowSize == 0 then 1 else windowSize
                                  let checked := descriptor &&& 4 != 0
                                  let d1 := { d with mask := ring - 1, windowSize := reach, produced := 0, inFrame := true, checksum := checked }
                                  let d2 := { d1 with blockMax := if windowSize < 131072 then windowSize else 131072,
                                                      hasSize := sizeBytes != 0, contentSize := declared, xxh := Zstd.Xxh.start }
                                  let d3 := { d2 with rep1 := 1, rep2 := 4, rep3 := 8, atEnd := false }
                                  let d4 := { d3 with literalLengths := Zstd.noTable, offsets := Zstd.noTable, matchLengths := Zstd.noTable, huffman := Zstd.noHuffman }
                                  return ForInStep.yield (d4, out, window, o + headerSize, waiting))) := by
                          intro windowSize
                          apply step_ite
                          · intro _
                            dsimp only [stepPost, Id.run_pure]
                            refine ⟨⟨hlim, hoLe, fun h => absurd h (decoder_fail_ne _ _ (by decide))⟩, ?_⟩
                            rw [hmCur]; dsimp only [m]; simp [hwF, Zstd.Decoder.fail]
                          · intro _
                            apply step_bind; intro ring
                            dsimp only [stepPost, Id.run_pure]
                            dsimp only at hwaitHdr
                            refine ⟨⟨hlim, by dsimp only [b] at hoLe hwaitHdr ⊢; omega, fun _ => ⟨htotEq, htotLe⟩⟩, ?_⟩
                            rw [hmCur]; dsimp only [m, b] at hoLe hwaitHdr ⊢
                            simp only [hwF, heEmpty, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; omega
                        apply step_ite
                        · intro _; exact hwin _
                        · intro _; exact hwin _
        · intro _
          apply step_ite
          · intro _
            dsimp only [stepPost, Id.run_pure]
            refine ⟨⟨hlim, hoLe, herrInv⟩, ?_⟩
            rw [hmCur]; dsimp only [m]; simp
          · intro _
            apply step_ite
            · intro _
              dsimp only [stepPost, Id.run_pure]
              refine ⟨⟨hlim, hoLe, fun h => absurd h (decoder_fail_ne _ _ (by decide))⟩, ?_⟩
              rw [hmCur]; dsimp only [m]; simp [hwF, Zstd.Decoder.fail]
            · intro _
              apply step_ite
              · intro _
                dsimp only [stepPost, Id.run_pure]
                refine ⟨⟨hlim, hoLe, fun h => absurd h (decoder_fail_ne _ _ (by decide))⟩, ?_⟩
                rw [hmCur]; dsimp only [m]; simp [hwF, Zstd.Decoder.fail]
              · intro _
                apply step_ite
                · intro _
                  dsimp only [stepPost, Id.run_pure]
                  refine ⟨⟨hlim, hoLe, fun h => by dsimp only [Zstd.Decoder.fail] at h; simp at h⟩, ?_⟩
                  rw [hmCur]; dsimp only [m]; simp [hwF, Zstd.Decoder.fail]
                · intro _
                  apply step_ite
                  · intro _
                    dsimp only [stepPost, Id.run_pure]
                    refine ⟨⟨hlim, hoLe, herrInv⟩, ?_⟩
                    rw [hmCur]; dsimp only [m]; simp
                  · intro hwaitBlk
                    let header := (Wire.u32 b o &&& 0xFFFFFF).toNat
                    let last := header &&& 1 == 1
                    let kind := (header >>> 1) &&& 3
                    let size := header >>> 3
                    let stored := if kind == 1 then 1 else size
                    let trailer := if last && d.checksum then 4 else 0
                    have hpostBlk : ∀ (dB : Zstd.Decoder) (outB : ByteArray),
                        out.size ≤ outB.size → dB.limit = d0.limit → dB.total = d.total →
                        stepPost (fun st' => P st' ∧ m st' < m (d, out, window, o, waiting)) P
                          (Id.run (do
                            let mut dM := dB
                            let mut winM := window
                            let made := outB.size - out.size
                            if dM.checksum then
                              dM := { dM with xxh := dM.xxh.update outB out.size outB.size }
                            let ring := dM.mask + 1
                            let skipped := if made > ring then made - ring else 0
                            let at_ := (dM.produced + skipped) &&& dM.mask
                            let first := if made - skipped < ring - at_ then made - skipped else ring - at_
                            winM := outB.copySlice (out.size + skipped) winM at_ first
                            if first < made - skipped then
                              winM := outB.copySlice (out.size + skipped + first) winM 0 (made - skipped - first)
                            dM := { dM with total := dM.total + made, produced := dM.produced + made }
                            if dM.error == "" then
                              if dM.limit != 0 && dM.total > dM.limit then
                                dM := dM.fail s!"more than {dM.limit} bytes of output"
                              else if dM.hasSize && (dM.produced > dM.contentSize || (last && dM.produced != dM.contentSize)) then
                                dM := dM.fail "the frame's output is not the content size it declares"
                              else if last && dM.checksum && (dM.xxh.digest &&& 0xFFFFFFFF) != Wire.u32 b (o + 3 + stored) then
                                dM := dM.fail "the frame's content checksum does not match"
                            let oNext := o + 3 + stored + trailer
                            if last then
                              dM := { dM with inFrame := false, atEnd := true }
                            return ForInStep.yield (dM, outB, winM, oNext, waiting))) := by
                      intro dB outB houtLe hlimB htotB
                      have hfin : ∀ (dFin : Zstd.Decoder) (winF : ByteArray),
                          dFin.limit = d0.limit →
                          (dFin.error = "" → dFin.total = d0.total + outB.size ∧ (d0.limit ≠ 0 → dFin.total ≤ d0.limit)) →
                          stepPost (fun st' => P st' ∧ m st' < m (d, out, window, o, waiting)) P
                            (Id.run (do
                              let mut dM := dFin
                              if last then
                                dM := { dM with inFrame := false, atEnd := true }
                              return ForInStep.yield (dM, outB, winF, o + 3 + stored + trailer, waiting))) := by
                        intro dFin winF hf1 hf2
                        have hoNextLe : o + 3 + stored + trailer ≤ b.size := by
                          dsimp only [b, stored, trailer, header, last, kind, size] at hwaitBlk ⊢; omega
                        apply step_ite
                        · intro _
                          dsimp only [stepPost, Id.run_pure]
                          refine ⟨⟨hf1, hoNextLe, hf2⟩, ?_⟩
                          rw [hmCur]; dsimp only [m]; split <;> omega
                        · intro _
                          dsimp only [stepPost, Id.run_pure]
                          refine ⟨⟨hf1, hoNextLe, hf2⟩, ?_⟩
                          rw [hmCur]; dsimp only [m]; split <;> omega
                      have hwinPost : ∀ (dC : Zstd.Decoder) (winF : ByteArray),
                          dC.limit = d0.limit → dC.total = d.total →
                          stepPost (fun st' => P st' ∧ m st' < m (d, out, window, o, waiting)) P
                            (Id.run (do
                              let made := outB.size - out.size
                              let mut dM := { dC with total := dC.total + made, produced := dC.produced + made }
                              if dM.error == "" then
                                if dM.limit != 0 && dM.total > dM.limit then
                                  dM := dM.fail s!"more than {dM.limit} bytes of output"
                                else if dM.hasSize && (dM.produced > dM.contentSize || (last && dM.produced != dM.contentSize)) then
                                  dM := dM.fail "the frame's output is not the content size it declares"
                                else if last && dM.checksum && (dM.xxh.digest &&& 0xFFFFFFFF) != Wire.u32 b (o + 3 + stored) then
                                  dM := dM.fail "the frame's content checksum does not match"
                              if last then
                                dM := { dM with inFrame := false, atEnd := true }
                              return ForInStep.yield (dM, outB, winF, o + 3 + stored + trailer, waiting))) := by
                        intro dC winF hlimC htotC
                        apply step_ite
                        · intro _
                          apply step_ite
                          · intro _
                            exact hfin _ winF hlimC (fun h => by dsimp only [Zstd.Decoder.fail] at h; simp at h)
                          · intro hnotLim
                            apply step_ite
                            · intro _; exact hfin _ winF hlimC (fun h => absurd h (decoder_fail_ne _ _ (by decide)))
                            · intro _
                              apply step_ite
                              · intro _; exact hfin _ winF hlimC (fun h => absurd h (decoder_fail_ne _ _ (by decide)))
                              · intro _
                                refine hfin _ winF hlimC (fun _ => ⟨?_, fun hnz => ?_⟩)
                                · change dC.total + (outB.size - out.size) = d0.total + outB.size; omega
                                · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hnotLim
                                  have h1 := hnotLim (by change dC.limit ≠ 0; rw [hlimC]; exact hnz)
                                  change ¬ dC.total + (outB.size - out.size) > dC.limit at h1
                                  change dC.total + (outB.size - out.size) ≤ d0.limit
                                  rw [hlimC] at h1
                                  omega
                        · intro hneErr
                          exact hfin _ winF hlimC (fun h => absurd (by simpa using h) hneErr)
                      have hchkPost : ∀ (dC : Zstd.Decoder), dC.limit = d0.limit → dC.total = d.total →
                          stepPost (fun st' => P st' ∧ m st' < m (d, out, window, o, waiting)) P
                            (Id.run (do
                              let mut winM := window
                              let made := outB.size - out.size
                              let ring := dC.mask + 1
                              let skipped := if made > ring then made - ring else 0
                              let at_ := (dC.produced + skipped) &&& dC.mask
                              let first := if made - skipped < ring - at_ then made - skipped else ring - at_
                              winM := outB.copySlice (out.size + skipped) winM at_ first
                              if first < made - skipped then
                                winM := outB.copySlice (out.size + skipped + first) winM 0 (made - skipped - first)
                              let mut dM := { dC with total := dC.total + made, produced := dC.produced + made }
                              if dM.error == "" then
                                if dM.limit != 0 && dM.total > dM.limit then
                                  dM := dM.fail s!"more than {dM.limit} bytes of output"
                                else if dM.hasSize && (dM.produced > dM.contentSize || (last && dM.produced != dM.contentSize)) then
                                  dM := dM.fail "the frame's output is not the content size it declares"
                                else if last && dM.checksum && (dM.xxh.digest &&& 0xFFFFFFFF) != Wire.u32 b (o + 3 + stored) then
                                  dM := dM.fail "the frame's content checksum does not match"
                              if last then
                                dM := { dM with inFrame := false, atEnd := true }
                              return ForInStep.yield (dM, outB, winM, o + 3 + stored + trailer, waiting))) := by
                        intro dC hlimC htotC
                        apply step_ite
                        · intro _; exact hwinPost dC _ hlimC htotC
                        · intro _; exact hwinPost dC _ hlimC htotC
                      apply step_ite
                      · intro _; exact hchkPost _ hlimB htotB
                      · intro _; exact hchkPost _ hlimB htotB
                    apply step_ite
                    · intro _; exact hpostBlk d _ (ba_copySlice_size_le _ _ _ _) hlim rfl
                    · intro _
                      apply step_ite
                      · intro _
                        apply id_bind_rule (P := fun outR : ByteArray => out.size ≤ outR.size)
                          (Q := stepPost (fun st' => P st' ∧ m st' < m (d, out, window, o, waiting)) P)
                        · have hszRle := range_forIn_push_size size out (fun _ _ => b[o + 3]!)
                          dsimp only [b, size, header] at hszRle ⊢
                          omega
                        · intro outR houtR; exact hpostBlk d outR houtR hlim rfl
                      · intro _
                        split; rename_i next grown hblk
                        have ⟨h1, h2, h3⟩ := zstd_block_monotone d window b (o + 3) (o + 3 + size) out
                        dsimp only [b, size, header] at h1 h2 h3
                        rw [hblk] at h1 h2 h3
                        exact hpostBlk next grown h1 (by rw [h2, hlim]) h3
      · intro _; exact ⟨hlim, hoLe, herrInv⟩
    · refine ⟨rfl, Nat.zero_le _, fun _ => ⟨?_, hle0⟩⟩
      simp [ByteArray.emptyWithCapacity]
      rfl
  · intro ⟨dFin, outFin, winFin, oFin, waitFin⟩ ⟨hlimF, _, herrF⟩
    exact ⟨hlimF, herrF⟩

/-- **Universal Zstd Zip-Bomb / Output-Cap Safety (`Zstd.decompressAtMost` & `Zstd.decompress`)**:
For EVERY byte stream `b : ByteArray` and EVERY positive cap `limit > 0`, if
`Zstd.decompressAtMost b limit` succeeds (`err = ""`), then its output size is at most `limit`.
In particular, `Zstd.decompress b` never returns more than `Zstd.defaultLimit = 1 GiB` bytes. -/
theorem zstd_decompressAtMost_limit_safe (b : ByteArray) (limit : Nat) (hpos : 0 < limit)
    (hok : (Zstd.decompressAtMost b limit).2 = "") :
    (Zstd.decompressAtMost b limit).1.size ≤ limit := by
  unfold Zstd.decompressAtMost at hok ⊢
  dsimp only at hok ⊢
  have ⟨_, hinv⟩ := zstd_decoder_feed_limit_invariant (Zstd.Decoder.createAtMost limit) b rfl
    (fun _ => Nat.zero_le _)
  by_cases herr : (((Zstd.Decoder.createAtMost limit).feed b).1.error != "") = true
  · simp only [herr, ↓reduceIte] at hok
    have hne : ((Zstd.Decoder.createAtMost limit).feed b).1.error ≠ "" := by simpa using herr
    exact absurd hok hne
  simp only [herr, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases hearly : (!((Zstd.Decoder.createAtMost limit).feed b).1.atEnd) = true
  · simp only [hearly, ↓reduceIte] at hok
    exact absurd hok (by decide)
  simp only [hearly, Bool.false_eq_true, ↓reduceIte]
  have herr0 : ((Zstd.Decoder.createAtMost limit).feed b).1.error = "" := by simpa using herr
  have ⟨htot, hle⟩ := hinv herr0
  have htot0 : (Zstd.Decoder.createAtMost limit).total = 0 := rfl
  have hlim0 : (Zstd.Decoder.createAtMost limit).limit = limit := rfl
  rw [htot0, Nat.zero_add] at htot
  rw [hlim0] at hle
  have hle' := hle (by omega)
  omega

/-- Corollary: `Zstd.decompress` enforces the 1 GiB (`Zstd.defaultLimit`) output cap universally. -/
theorem zstd_decompress_defaultLimit_safe (b : ByteArray)
    (hok : (Zstd.decompress b).2 = "") :
    (Zstd.decompress b).1.size ≤ Zstd.defaultLimit :=
  zstd_decompressAtMost_limit_safe b Zstd.defaultLimit (by decide) hok

/-- **Universal Zstd Raw-Block Single-Segment Frame Round-Trip**:
For EVERY payload `p : ByteArray` with `1 ≤ p.size < 256` and ANY `limit` with
`limit = 0 ∨ p.size ≤ limit`, wrapping `p` in a minimal RFC 8878 Zstandard frame:
- 4-byte magic `28 B5 2F FD`
- 1-byte Frame_Header_Descriptor `0x20` (`Single_Segment_Flag = 1`, `FCS = 1 byte`, no checksum)
- 1-byte `Frame_Content_Size = p.size`
- 3-byte `Block_Header` (`Last_Block = 1`, `Block_Type = 0 (Raw)`, `Block_Size = p.size`)
- `p` verbatim
decodes via `Zstd.decompressAtMost frame limit` to `(p, "")`. -/
theorem zstd_raw_frame_roundtrip (p : ByteArray) (limit : Nat)
    (hne : 1 ≤ p.size) (hsmall : p.size < 256) (hcap : limit = 0 ∨ p.size ≤ limit) :
    let bh : Nat := 1 + p.size * 8
    let hdr := ByteArray.mk #[0x28, 0xB5, 0x2F, 0xFD, 0x20, p.size.toUInt8,
      (bh % 256).toUInt8, (bh / 256).toUInt8, 0x00]
    Zstd.decompressAtMost (hdr ++ p) limit = (p, "") := by
  intro bh hdr
  have hhdrSz : hdr.size = 9 := rfl
  have hframeSz : (hdr ++ p).size = 9 + p.size := by rw [Proofs.byteArray_append_size, hhdrSz]
  have hg : ∀ i, i < 9 → (hdr ++ p)[i]! = hdr[i]! := fun i hi =>
    ba_append_getElem!_left hdr p i (by rw [hhdrSz]; exact hi)
  have hmagic : Wire.u32 (hdr ++ p) 0 = 0xFD2FB528 := by
    unfold Wire.u32 Fast.le32 Fast.byte
    simp only [hframeSz, show (0 : Nat) < 9 + p.size by omega,
      show 0 + 1 < 9 + p.size by omega, show 0 + 2 < 9 + p.size by omega,
      show 0 + 3 < 9 + p.size by omega, ↓reduceIte]
    rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
    have h0 : hdr[0]! = 0x28 := rfl
    have h1 : hdr[1]! = 0xB5 := rfl
    have h2 : hdr[2]! = 0x2F := rfl
    have h3 : hdr[3]! = 0xFD := rfl
    rw [h0, h1, h2, h3]
    decide
  have hdesc : (hdr ++ p)[4]! = 0x20 := by rw [hg 4 (by decide)]; rfl
  have hfcs : Wire.u8 (hdr ++ p) 5 = p.size.toUInt64 := by
    unfold Wire.u8
    rw [hg 5 (by decide)]
    change p.size.toUInt8.toUInt64 = p.size.toUInt64
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change p.size.toUInt8.toUInt64.toNat = p.size.toUInt64.toNat
    rw [UInt8.toNat_toUInt64, uint8_toNat_toUInt8, uint64_toNat_toUInt64,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hbh32 : (Wire.u32 (hdr ++ p) 6 &&& 0xFFFFFF).toNat = bh := by
    unfold Wire.u32 Fast.le32 Fast.byte
    simp only [hframeSz, show (6 : Nat) < 9 + p.size by omega,
      show 6 + 1 < 9 + p.size by omega, show 6 + 2 < 9 + p.size by omega,
      show 6 + 3 < 9 + p.size by omega, ↓reduceIte]
    rw [hg 6 (by decide), hg 7 (by decide), hg 8 (by decide)]
    have hb6 : (hdr[6]!).toUInt64.toNat = bh % 256 := by
      change (bh % 256).toUInt8.toNat = bh % 256
      rw [uint8_toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
    have hb7 : (hdr[7]!).toUInt64.toNat = bh / 256 := by
      change (bh / 256).toUInt8.toNat = bh / 256
      rw [uint8_toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
    have hb8 : (hdr[8]!).toUInt64 = 0 := rfl
    rw [hb8]
    rw [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or,
      UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft]
    have hsh7 : ((hdr[7]!).toUInt64.toNat <<< ((8 : UInt64).toNat % 64)) % 2 ^ 64 = (bh / 256) * 256 := by
      rw [hb7, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hsh8 : ((0 : UInt64).toNat <<< ((16 : UInt64).toNat % 64)) % 2 ^ 64 = 0 := by decide
    rw [hb6, hsh7, hsh8, Nat.or_zero, show (0xFFFFFF : UInt64).toNat = 2 ^ 24 - 1 from rfl,
      nat_and_pow_sub_one]
    have hdisj : (bh % 256) ||| ((bh / 256) * 256) = bh := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, nat_or_mul_two_pow _ _ 8 (by omega)]
      omega
    rw [hdisj]
    have hhiMod : (((hdr ++ p)[6 + 3]!.toUInt64.toNat <<< ((24 : UInt64).toNat % 64)) % 2 ^ 64) % 2 ^ 24 = 0 := by
      have hx : (hdr ++ p)[6 + 3]!.toUInt64.toNat < 256 := by
        rw [UInt8.toNat_toUInt64]; exact (hdr ++ p)[6 + 3]!.toBitVec.isLt
      have hlt64 : ((hdr ++ p)[6 + 3]!.toUInt64.toNat * 2 ^ 24) % 2 ^ 64 =
          (hdr ++ p)[6 + 3]!.toUInt64.toNat * 2 ^ 24 := Nat.mod_eq_of_lt (by omega)
      rw [show (24 : UInt64).toNat % 64 = 24 from rfl, Nat.shiftLeft_eq, hlt64]
      exact Nat.mul_mod_left _ _
    have hbhLt : bh < 2 ^ 24 := by omega
    have hmodOr : ∀ x y : Nat, x < 2 ^ 24 → y % 2 ^ 24 = 0 → (x ||| y) % 2 ^ 24 = x := by
      intro x y hx hy
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_or]
      by_cases hi : i < 24
      · have hyi : y.testBit i = false := by
          have := congrArg (fun n => n.testBit i) hy
          rw [Nat.testBit_mod_two_pow] at this
          simpa [hi] using this
        simp [hi, hyi]
      · have hxi : x.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, hxi]
    exact hmodOr bh _ hbhLt hhiMod
  have hbh_last : (bh &&& 1) = 1 := by
    rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, nat_and_pow_sub_one]; omega
  have hbh_kind : ((bh >>> 1) &&& 3) = 0 := by
    rw [Nat.shiftRight_eq_div_pow, show (3 : Nat) = 2 ^ 2 - 1 from rfl, nat_and_pow_sub_one]; omega
  have hbh_size : bh >>> 3 = p.size := by
    dsimp only [bh]; rw [Nat.shiftRight_eq_div_pow]; omega
  have hpVal : p.size.toUInt64.toNat = p.size := by
    rw [uint64_toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
  have hpLeWin : ¬ p.size.toUInt64 > 0x8000000 := by
    change ¬ p.size.toUInt64.toNat > 0x8000000; rw [hpVal]; omega
  have hpLeDec : ¬ p.size.toUInt64 > 0x7FFFFFFFFFFF := by
    change ¬ p.size.toUInt64.toNat > 0x7FFFFFFFFFFF; rw [hpVal]; omega
  have hfeed :
      let res := (Zstd.Decoder.createAtMost limit).feed (hdr ++ p)
      res.1.error = "" ∧ res.1.atEnd = true ∧ res.2 = p := by
    have hcore : ∀ (b : ByteArray),
        b = hdr ++ p →
        let res := (Zstd.Decoder.createAtMost limit).feed b
        res.1.error = "" ∧ res.1.atEnd = true ∧ res.2 = p := by
      intro b hbEq
      have hbSz : b.size = 9 + p.size := by rw [hbEq, hframeSz]
      have hbMagic : Wire.u32 b 0 = 0xFD2FB528 := by rw [hbEq]; exact hmagic
      have hbDesc : b[4]! = 0x20 := by rw [hbEq]; exact hdesc
      have hbFcs : Wire.u8 b 5 = p.size.toUInt64 := by rw [hbEq]; exact hfcs
      have hbBh : (Wire.u32 b 6 &&& 0xFFFFFF).toNat = bh := by rw [hbEq]; exact hbh32
      have hcopy : ∀ cap, b.copySlice (6 + 3) (ByteArray.emptyWithCapacity cap) 0 p.size = p := fun cap => by
        have h0 : (0 : Nat) = (ByteArray.emptyWithCapacity cap).size := rfl
        rw [h0, ba_copySlice_slice_into_empty _ _ _ _ (by rw [hbSz]; omega)]
        apply byteArray_eq_of_getElem!
        · rw [ba_extract_size _ _ _ (by omega) (by rw [hbSz]; omega)]; omega
        · intro i hi
          rw [ba_extract_size _ _ _ (by omega) (by rw [hbSz]; omega)] at hi
          rw [ba_extract_getElem! _ _ _ i (by omega) (by rw [hbSz]; omega), hbEq]
          have heq : 6 + 3 + i = hdr.size + i := by rw [hhdrSz]
          rw [heq, ba_append_getElem!_right _ _ _ (by omega)]
      let Qrt := fun res : Zstd.Decoder × ByteArray =>
        res.1.error = "" ∧ res.1.atEnd = true ∧ res.2 = p
      let Pst := fun st : Zstd.Decoder × ByteArray × ByteArray × Nat × Bool =>
        st.1.error = "" ∧ st.1.atEnd = true ∧ st.1.inFrame = false ∧ st.2.1 = p ∧ st.2.2.2.1 = b.size
      change Qrt ((Zstd.Decoder.createAtMost limit).feed b)
      unfold Zstd.Decoder.feed
      apply id_ite
      · intro h; dsimp only [Zstd.Decoder.createAtMost, Zstd.Decoder.create] at h; exact absurd h (by decide)
      intro _
      have hbPending : (if ((Zstd.Decoder.createAtMost limit).pending.size == 0) = true then b
          else (Zstd.Decoder.createAtMost limit).pending ++ b) = b := rfl
      apply id_bind_rule Pst (Q := Qrt)
      · apply forIn_feed_cap (P := Pst)
        intro cap
        have hlimChk2 : ((limit != 0) && decide (p.size > limit)) = false := by
          rcases hcap with rfl | hle
          · simp
          · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
        have hemptySz : (ByteArray.emptyWithCapacity cap).size = 0 := rfl
        have hd_sing : ((b[0 + 4]!.toNat >>> 5) &&& 1 == 1) = true := by rw [Nat.zero_add, hbDesc]; decide
        have hd_fcs : b[0 + 4]!.toNat >>> 6 = 0 := by rw [Nat.zero_add, hbDesc]; decide
        have hd_dict : (b[0 + 4]!.toNat &&& 3) = 0 := by rw [Nat.zero_add, hbDesc]; decide
        have hd_res : (b[0 + 4]!.toNat &&& 8) = 0 := by rw [Nat.zero_add, hbDesc]; decide
        have hd_chk : (b[0 + 4]!.toNat &&& 4) = 0 := by rw [Nat.zero_add, hbDesc]; decide
        have hd_d0 : ((0 : Nat) == 3) = false := by decide
        have hd_s0 : (p.size == 0) = false := by rw [beq_eq_false_iff_ne]; omega
        -- Step 1: frame header via O(1) `step_ite_pos`/`step_ite_neg` (never traverses discarded branches)
        apply while_step_post
        apply step_ite_pos (by dsimp only [Zstd.Decoder.createAtMost, Zstd.Decoder.create]; decide)
        apply step_ite_pos (by dsimp only [Zstd.Decoder.createAtMost, Zstd.Decoder.create]; decide)
        apply step_ite_neg (by dsimp only; rw [hbPending, hbSz]; omega)
        apply step_ite_neg (by dsimp only; rw [hbPending, hbMagic]; decide)
        apply step_ite_neg (by dsimp only; rw [hbPending, hbMagic]; decide)
        apply step_ite_neg (by dsimp only; rw [hbPending, hbSz]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
        apply step_ite_neg (by dsimp only; rw [hbPending]; simp only [hd_fcs, hd_sing, hd_dict, hd_d0, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, hbSz]; omega)
        apply step_ite_neg (by dsimp only; rw [hbPending, hd_res]; decide)
        apply step_ite_neg (by dsimp only; rw [hbPending, hd_dict]; simp)
        apply step_ite_pos (by dsimp only; rw [hbPending]; exact hd_sing)
        apply step_ite_neg (by
          dsimp only; rw [hbPending]
          simp only [hd_fcs, hd_sing, hd_dict, hd_d0, beq_self_eq_true, Bool.false_eq_true,
            ↓reduceIte, Nat.zero_add, Nat.add_zero, hbFcs, hpLeWin, hpVal]
          omega)
        apply step_bind_eq (v := 1024)
        · rw [while_unroll]
          dsimp only; rw [hbPending]
          simp only [hd_fcs, hd_sing, hd_dict, hd_d0, beq_self_eq_true, Bool.false_eq_true,
            ↓reduceIte, Nat.zero_add, Nat.add_zero, hbFcs, hpLeWin, hpVal,
            show ¬ (1024 : Nat) < p.size by omega, Id.run_pure]
        dsimp only [stepPost, Id.run_pure]
        -- Simplify ONLY the post-Step-1 state tuple (never touches the loop body!)
        let d1 : Zstd.Decoder :=
          { pending := ByteArray.empty, window := ByteArray.empty, mask := 1023,
            windowSize := p.size, produced := 0, inFrame := true, checksum := false,
            rep1 := 1, rep2 := 4, rep3 := 8, literalLengths := Zstd.noTable,
            offsets := Zstd.noTable, matchLengths := Zstd.noTable, huffman := Zstd.noHuffman,
            total := 0, atEnd := false, error := "", blockMax := p.size,
            hasSize := true, contentSize := p.size, xxh := Zstd.Xxh.start, limit := limit }
        apply forIn_state_congr (s2 := (d1, ByteArray.emptyWithCapacity cap, ByteArray.empty, 6, false))
        · rw [hbPending]
          dsimp only [Zstd.Decoder.createAtMost, Zstd.Decoder.create]
          simp only [d1, hd_fcs, hd_sing, hd_dict, hd_chk, hd_d0, hd_s0,
            beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add, Nat.add_zero, hbFcs, hpLeDec, hpLeWin, hpVal,
            show p.size < 131072 by omega, show ((1 : Nat) != 0) = true by decide]
        -- Step 2: raw block (kind == 0, last == true) via O(1) `step_ite_pos`/`step_ite_neg`
        apply while_step_post
        apply step_ite_pos (by dsimp only [d1]; decide)
        apply step_ite_neg (by dsimp only [d1]; decide)
        apply step_ite_neg (by dsimp only; rw [hbPending, hbSz]; omega)
        apply step_ite_neg (by
          dsimp only; rw [hbPending, hbBh, hbh_size, hbh_kind]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          rintro (h | h)
          · omega
          · exact absurd h (by decide))
        apply step_ite_neg (by dsimp only [d1]; rw [hbPending, hbBh, hbh_size]; omega)
        apply step_ite_neg (by
          dsimp only [d1]; rw [hbPending, hbBh, hbh_size, hbh_kind, Nat.zero_add, hlimChk2]; simp)
        apply step_ite_neg (by
          dsimp only [d1]; rw [hbPending, hbBh, hbh_size, hbh_kind, hbSz]; simp)
        apply step_ite_pos (by dsimp only; rw [hbPending, hbBh, hbh_kind]; decide)
        apply step_ite_neg (by dsimp only [d1]; decide)
        apply step_ite_neg (by
          dsimp only [d1]; rw [hbPending, hbBh, hbh_size, hemptySz, hcopy cap]
          simp only [Nat.sub_zero, Nat.zero_add, show ¬ (p.size > 1023 + 1) by omega,
            ↓reduceIte, show (0 : Nat) &&& 1023 = 0 from rfl,
            show p.size < 1023 + 1 by omega]
          omega)
        apply step_ite_pos (by dsimp only [d1]; decide)
        apply step_ite_neg (by
          dsimp only [d1]; rw [hbPending, hbBh, hbh_size, hemptySz, hcopy cap, Nat.sub_zero, Nat.zero_add, hlimChk2]
          decide)
        apply step_ite_neg (by
          dsimp only [d1]; rw [hbPending, hbBh, hbh_size, hemptySz, hcopy cap, Nat.sub_zero, Nat.zero_add]
          simp)
        apply step_ite_neg (by dsimp only [d1]; simp)
        apply step_ite_pos (by dsimp only; rw [hbPending, hbBh, hbh_last]; decide)
        dsimp only [stepPost, Id.run_pure]
        -- Simplify ONLY the post-Step-2 state tuple
        let w2 := p.copySlice 0 ByteArray.empty 0 p.size
        let d2 : Zstd.Decoder :=
          { d1 with produced := p.size, total := p.size, inFrame := false, atEnd := true }
        apply forIn_state_congr (s2 := (d2, p, w2, 9 + p.size, false))
        · rw [hbPending]
          simp only [d2, d1, w2, hbBh, hbh_last, hbh_kind, hbh_size,
            hemptySz, hcopy cap, Nat.sub_zero, Nat.zero_add, Nat.add_zero,
            show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, Bool.and_false,
            ↓reduceIte, show ¬ (p.size > 1023 + 1) by omega,
            show (0 : Nat) &&& 1023 = 0 from rfl, show p.size < 1023 + 1 by omega]
        -- Step 3: end of buffer (`o = 9 + p.size = b.size`), sets `waiting := true`
        apply while_step_post
        apply step_ite_pos (by dsimp only [d2, d1]; decide)
        apply step_ite_pos (by dsimp only [d2, d1]; decide)
        apply step_ite_pos (by dsimp only; rw [hbPending, hbSz]; omega)
        dsimp only [stepPost, Id.run_pure]
        -- Step 4: loop terminates (`!waiting = false`)
        apply while_step_post
        apply step_ite_neg (by dsimp only [d2, d1]; decide)
        dsimp only [stepPost, Id.run_pure, Pst, d2, d1]
        exact ⟨rfl, rfl, rfl, rfl, hbSz.symm⟩
      · intro ⟨dF, outF, wF, oF, waitF⟩ ⟨he, ha, hf, ho, hpos⟩
        dsimp only [Qrt, Pst] at he ha hf ho hpos ⊢
        rw [hbPending]
        simp [he, ha, hf, ho, hpos]
    exact hcore (hdr ++ p) rfl
  unfold Zstd.decompressAtMost
  obtain ⟨he, ha, ho⟩ := hfeed
  simp [he, ha, ho]

end Proofs.EncodingCore.Zstd
