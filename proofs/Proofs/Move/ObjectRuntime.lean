import Proofs.Prelude
import Move.ObjectRuntime

/-!
# Formal Verification of `Move.ObjectRuntime`

Pure Lean 4 kernel-checked proofs (zero `sorry`, zero custom `axiom`, zero `native_decide`)
covering:
1. `Owner` BCS round-trip (`encodeBcs` / `decodeBcs` for all variants: `immutable`, `address`,
   `object`, `shared`, `consensus`), truncation rejection, and `Owner.sameAs` legality laws
   (immutable permanence, shared permanence, symmetry).
2. `idEq` exact `ByteArray` equality, `IdIndex` & `IdSet` invariants (empty, absent/present
   removal and insertion count laws).
3. Object lifecycle state machine:
   - `newId` / `deleteId` memory limit enforcement (`NEW_ID_COUNT`, `DELETED_ID_COUNT`),
     creation/deletion cancellation (transient objects and resurrection), fresh count updates.
   - `newIdFromHash` Lamport root-version provenance propagation.
   - `transfer` end-of-tx ownership invariance (**immutable objects can never change owner**,
     **shared objects can never be unshared**), new/same-owner classification, and transfer
     limit enforcement (`TRANSFER_ID_COUNT`).
4. Dynamic field child store (`addChild` limit & struct-tag enforcement, `markChildRemoved`,
   `childExists`, `childExistsWithType`), `borrowClock` (hit/missing/bad-size/40B-alloc),
   `emitEvent` limits, `recordSettlement`, `scratchAdd`/`scratchRemove`, `noteWrite` fast-path,
   `isFrameworkObject` length guard, `layoutVecKind`/`layoutPrimWidth`, and `finish`/`finishFor`
   empty-runtime soundness & error preservation.
-/

namespace Proofs.Move.ObjectRuntime

open _root_.Move.ObjectRuntime
open _root_.Move.Value

-- ============================================================================
-- Section 0: Self-Contained ByteArray / `Fast.le64` / `forIn` Helpers
-- ============================================================================

private theorem u64_lt (x : UInt64) : x.toNat < 2 ^ 64 := x.toNat_lt_size

private theorem nat_toUInt64_toNat (n : Nat) : n.toUInt64.toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

private theorem range_size_zero (n : Nat) : ([0:n] : Std.Legacy.Range).size = n := by
  simp [Std.Legacy.Range.size]

private theorem range_start_zero (n : Nat) : ([0:n] : Std.Legacy.Range).start = 0 := rfl

private theorem range_step_zero (n : Nat) : ([0:n] : Std.Legacy.Range).step = 1 := rfl

private theorem list_forIn_early_false {α : Type} (xs : List α) (P : α → Bool) :
    (forIn (m := Id) xs ((none : Option Bool), ()) fun a _ =>
      if P a = true then ForInStep.done (some false, ()) else ForInStep.yield (none, ())) = (none, ()) ↔
    ∀ a ∈ xs, P a = false := by
  induction xs with
  | nil => simp [pure]
  | cons x tl ih =>
    simp only [List.forIn_cons, bind]
    by_cases h : P x = true
    · simp only [h, ↓reduceIte, pure]
      constructor
      · intro heq; cases heq
      · intro hall
        have := hall x List.mem_cons_self
        rw [h] at this; cases this
    · have hfalse : P x = false := Bool.eq_false_iff.mpr h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun htl => ⟨trivial, ih.mp htl⟩, fun ⟨_, htl⟩ => ih.mpr htl⟩

private theorem list_forIn_early_false_only_false {α : Type} (xs : List α) (P : α → Bool) (v : Bool)
    (h : (forIn (m := Id) xs ((none : Option Bool), ()) fun a _ =>
      if P a = true then ForInStep.done (some false, ()) else ForInStep.yield (none, ())) = (some v, ())) :
    v = false := by
  induction xs with
  | nil => simp only [List.forIn_nil, pure] at h; cases h
  | cons x tl ih =>
    simp only [List.forIn_cons, bind] at h
    by_cases hx : P x = true
    · simp only [hx, ↓reduceIte, pure] at h; cases h; rfl
    · simp only [hx] at h; exact ih h

private theorem nat_lor_eq_add_of_shift {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have h0 : (b * 2 ^ k).testBit i = false := by
      rw [Nat.testBit_mul_two_pow]; simp [Nat.not_le.mpr hi]
    rw [h0, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
    have hmul : b * 2 ^ k = (b * 2 ^ (k - i)) * 2 ^ i := by
      rw [hpow, Nat.mul_assoc, Nat.mul_comm (2 ^ i), ← Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      have hsub : k - i = (k - i - 1) + 1 := by omega
      conv => lhs; rw [hsub, Nat.pow_succ, Nat.mul_comm]
    have heven : (b * 2 ^ (k - i)) % 2 = 0 := by
      rw [h2, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_mod_right]
    have hmod : (a / 2 ^ i + b * 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by
      rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    have h1 : ∀ x : Nat, (1 &&& x) = x % 2 := fun x => by rw [Nat.and_comm, Nat.and_one_is_mod]
    rw [h1, h1, hmod]
  · have hle : k ≤ i := Nat.le_of_not_lt hi
    have h0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hle))
    rw [h0, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos k)]

private theorem fast_byte_push_eq (b : ByteArray) (x : UInt8) :
    Fast.byte (b.push x) b.size = x.toUInt64 := by
  unfold Fast.byte
  have hlt : b.size < (b.push x).size := by rw [ByteArray.size_push]; omega
  simp only [hlt, ↓reduceIte]
  rw [getElem!_pos (b.push x) b.size hlt, ByteArray.getElem_eq_getElem_data]
  cases b with | mk d => exact congrArg UInt8.toUInt64 Array.getElem_push_eq

private theorem fast_byte_push_lt (b : ByteArray) (x : UInt8) {i : Nat} (hi : i < b.size) :
    Fast.byte (b.push x) i = Fast.byte b i := by
  cases b with
  | mk d =>
    unfold Fast.byte
    have hlt : i < (ByteArray.mk d |>.push x).size := by rw [ByteArray.size_push]; omega
    simp only [hlt, hi, ↓reduceIte]
    rw [getElem!_pos (ByteArray.mk d |>.push x) i hlt, getElem!_pos (ByteArray.mk d) i hi,
        ByteArray.getElem_eq_getElem_data, ByteArray.getElem_eq_getElem_data]
    exact congrArg UInt8.toUInt64 (Array.getElem_push_lt hi)

private theorem fast_le64_unfold (b : ByteArray) (off : Nat) :
    Fast.le64 b off =
      ((((((((0 : UInt64) ||| (Fast.byte b (off + 0) <<< 0)) |||
        (Fast.byte b (off + 1) <<< 8)) ||| (Fast.byte b (off + 2) <<< 16)) |||
        (Fast.byte b (off + 3) <<< 24)) ||| (Fast.byte b (off + 4) <<< 32)) |||
        (Fast.byte b (off + 5) <<< 40)) ||| (Fast.byte b (off + 6) <<< 48)) |||
        (Fast.byte b (off + 7) <<< 56) := by
  unfold Fast.le64
  simp [Id.run, pure, bind, List.range'_succ]

private theorem uint64_shift_shift (v : UInt64) (a b : Nat) (hab : a + b < 64) :
    (v >>> a.toUInt64) >>> b.toUInt64 = v >>> (a + b).toUInt64 := by
  rw [← UInt64.toNat_inj]
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight]
  have ha : a.toUInt64.toNat % 64 = a := by rw [nat_toUInt64_toNat]; omega
  have hb : b.toUInt64.toNat % 64 = b := by rw [nat_toUInt64_toNat]; omega
  have hc : (a + b).toUInt64.toNat % 64 = a + b := by rw [nat_toUInt64_toNat]; omega
  rw [ha, hb, hc, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem uint64_byte_extract (v : UInt64) (k : Nat) (hk : k < 8) :
    ((v >>> (8 * k).toUInt64).toUInt8).toUInt64.toNat = (v.toNat / 2 ^ (8 * k)) % 256 := by
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have h1 : (8 * k).toUInt64.toNat % 64 = 8 * k := by rw [nat_toUInt64_toNat]; omega
  rw [h1, Nat.shiftRight_eq_div_pow]

private theorem le64_push64 (b : ByteArray) (v : UInt64) :
    Fast.le64 (Fast.push64 b v) b.size = v := by
  rw [← UInt64.toNat_inj, fast_le64_unfold]
  unfold Fast.push64 Fast.push32 Fast.push16
  have sh24 : (v >>> 16) >>> 8 = v >>> 24 := uint64_shift_shift v 16 8 (by omega)
  have sh40 : (v >>> 32) >>> 8 = v >>> 40 := uint64_shift_shift v 32 8 (by omega)
  have sh48 : (v >>> 32) >>> 16 = v >>> 48 := uint64_shift_shift v 32 16 (by omega)
  have sh56 : (v >>> 48) >>> 8 = v >>> 56 := uint64_shift_shift v 48 8 (by omega)
  rw [sh24, sh40, sh48, sh56]
  let b0 := b.push v.toUInt8
  let b1 := b0.push (v >>> 8).toUInt8
  let b2 := b1.push (v >>> 16).toUInt8
  let b3 := b2.push (v >>> 24).toUInt8
  let b4 := b3.push (v >>> 32).toUInt8
  let b5 := b4.push (v >>> 40).toUInt8
  let b6 := b5.push (v >>> 48).toUInt8
  let b7 := b6.push (v >>> 56).toUInt8
  have s0 : b0.size = b.size + 1 := ByteArray.size_push
  have s1 : b1.size = b.size + 2 := by rw [ByteArray.size_push, s0]
  have s2 : b2.size = b.size + 3 := by rw [ByteArray.size_push, s1]
  have s3 : b3.size = b.size + 4 := by rw [ByteArray.size_push, s2]
  have s4 : b4.size = b.size + 5 := by rw [ByteArray.size_push, s3]
  have s5 : b5.size = b.size + 6 := by rw [ByteArray.size_push, s4]
  have s6 : b6.size = b.size + 7 := by rw [ByteArray.size_push, s5]
  have hf0 : Fast.byte b7 (b.size + 0) = v.toUInt8.toUInt64 := by
    rw [Nat.add_zero]
    rw [fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega),
        fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega),
        fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega),
        fast_byte_push_lt _ _ (by omega), fast_byte_push_eq]
  have hf1 : Fast.byte b7 (b.size + 1) = (v >>> 8).toUInt8.toUInt64 := by
    rw [fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega),
        fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega),
        fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega), ← s0, fast_byte_push_eq]
  have hf2 : Fast.byte b7 (b.size + 2) = (v >>> 16).toUInt8.toUInt64 := by
    rw [fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega),
        fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega),
        fast_byte_push_lt _ _ (by omega), ← s1, fast_byte_push_eq]
  have hf3 : Fast.byte b7 (b.size + 3) = (v >>> 24).toUInt8.toUInt64 := by
    rw [fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega),
        fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega), ← s2, fast_byte_push_eq]
  have hf4 : Fast.byte b7 (b.size + 4) = (v >>> 32).toUInt8.toUInt64 := by
    rw [fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega),
        fast_byte_push_lt _ _ (by omega), ← s3, fast_byte_push_eq]
  have hf5 : Fast.byte b7 (b.size + 5) = (v >>> 40).toUInt8.toUInt64 := by
    rw [fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega), ← s4, fast_byte_push_eq]
  have hf6 : Fast.byte b7 (b.size + 6) = (v >>> 48).toUInt8.toUInt64 := by
    rw [fast_byte_push_lt _ _ (by omega), ← s5, fast_byte_push_eq]
  have hf7 : Fast.byte b7 (b.size + 7) = (v >>> 56).toUInt8.toUInt64 := by
    rw [← s6, fast_byte_push_eq]
  change (((((((((0 : UInt64) ||| (Fast.byte b7 (b.size + 0) <<< 0)) |||
    (Fast.byte b7 (b.size + 1) <<< 8)) ||| (Fast.byte b7 (b.size + 2) <<< 16)) |||
    (Fast.byte b7 (b.size + 3) <<< 24)) ||| (Fast.byte b7 (b.size + 4) <<< 32)) |||
    (Fast.byte b7 (b.size + 5) <<< 40)) ||| (Fast.byte b7 (b.size + 6) <<< 48)) |||
    (Fast.byte b7 (b.size + 7) <<< 56)).toNat = v.toNat
  rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]
  have d0 : v.toUInt8.toUInt64.toNat = v.toNat % 256 := by rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  have d1 : (v >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 8) % 256 := by simpa using uint64_byte_extract v 1 (by omega)
  have d2 : (v >>> 16).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 16) % 256 := by simpa using uint64_byte_extract v 2 (by omega)
  have d3 : (v >>> 24).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 24) % 256 := by simpa using uint64_byte_extract v 3 (by omega)
  have d4 : (v >>> 32).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 32) % 256 := by simpa using uint64_byte_extract v 4 (by omega)
  have d5 : (v >>> 40).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 40) % 256 := by simpa using uint64_byte_extract v 5 (by omega)
  have d6 : (v >>> 48).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 48) % 256 := by simpa using uint64_byte_extract v 6 (by omega)
  have d7 : (v >>> 56).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 56) % 256 := by simpa using uint64_byte_extract v 7 (by omega)
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_zero, d0, d1, d2, d3, d4, d5, d6, d7]
  have m8 : (8 : UInt64).toNat % 64 = 8 := rfl
  have m16 : (16 : UInt64).toNat % 64 = 16 := rfl
  have m24 : (24 : UInt64).toNat % 64 = 24 := rfl
  have m32 : (32 : UInt64).toNat % 64 = 32 := rfl
  have m40 : (40 : UInt64).toNat % 64 = 40 := rfl
  have m48 : (48 : UInt64).toNat % 64 = 48 := rfl
  have m56 : (56 : UInt64).toNat % 64 = 56 := rfl
  rw [Nat.zero_mod, m8, m16, m24, m32, m40, m48, m56]
  simp only [Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one, Nat.zero_or]
  have b0lt : v.toNat % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  have b1lt : v.toNat / 2 ^ 8 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b2lt : v.toNat / 2 ^ 16 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b3lt : v.toNat / 2 ^ 24 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b4lt : v.toNat / 2 ^ 32 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b5lt : v.toNat / 2 ^ 40 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b6lt : v.toNat / 2 ^ 48 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b7lt : v.toNat / 2 ^ 56 % 256 < 256 := Nat.mod_lt _ (by decide)
  have l0 : v.toNat % 256 < 2 ^ 64 := Nat.lt_trans b0lt (by decide)
  have l1 : v.toNat / 2 ^ 8 % 256 * 2 ^ 8 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b1lt (by decide)) (by decide)
  have l2 : v.toNat / 2 ^ 16 % 256 * 2 ^ 16 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b2lt (by decide)) (by decide)
  have l3 : v.toNat / 2 ^ 24 % 256 * 2 ^ 24 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b3lt (by decide)) (by decide)
  have l4 : v.toNat / 2 ^ 32 % 256 * 2 ^ 32 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b4lt (by decide)) (by decide)
  have l5 : v.toNat / 2 ^ 40 % 256 * 2 ^ 40 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b5lt (by decide)) (by decide)
  have l6 : v.toNat / 2 ^ 48 % 256 * 2 ^ 48 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b6lt (by decide)) (by decide)
  have l7 : v.toNat / 2 ^ 56 % 256 * 2 ^ 56 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b7lt (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt l0, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2, Nat.mod_eq_of_lt l3,
      Nat.mod_eq_of_lt l4, Nat.mod_eq_of_lt l5, Nat.mod_eq_of_lt l6, Nat.mod_eq_of_lt l7]
  rw [nat_lor_eq_add_of_shift (k := 8) b0lt,
      nat_lor_eq_add_of_shift (k := 16) (by omega),
      nat_lor_eq_add_of_shift (k := 24) (by omega),
      nat_lor_eq_add_of_shift (k := 32) (by omega),
      nat_lor_eq_add_of_shift (k := 40) (by omega),
      nat_lor_eq_add_of_shift (k := 48) (by omega),
      nat_lor_eq_add_of_shift (k := 56) (by omega)]
  have hv := u64_lt v; omega

private theorem byteArray_append_get_left (a b : ByteArray) {i : Nat} (hi : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have hlt : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) i hlt, getElem!_pos a i hi, ByteArray.getElem_append_left hi]

private theorem byteArray_append_extract_right (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  apply ByteArray.ext
  have hsz : (ByteArray.mk da ++ ByteArray.mk db).size = da.size + db.size := ByteArray.size_append
  have hlen : ((ByteArray.mk da ++ ByteArray.mk db).extract da.size (da.size + db.size)).size = db.size := by
    rw [ByteArray.size_extract, hsz]; omega
  refine Array.ext hlen fun i hi1 hi2 => ?_
  have hi_ex : i < ((ByteArray.mk da ++ ByteArray.mk db).extract da.size (da.size + db.size)).size := hi1
  rw [← ByteArray.getElem_eq_getElem_data, ByteArray.getElem_extract,
      ByteArray.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, ByteArray.getElem_eq_getElem_data]

private theorem fast_byte_append_left (a b : ByteArray) {i : Nat} (hi : i < a.size) :
    Fast.byte (a ++ b) i = Fast.byte a i := by
  unfold Fast.byte
  have hlt : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [hlt, hi, ↓reduceIte, byteArray_append_get_left a b hi]

private theorem fast_le64_append_left (a b : ByteArray) {off : Nat} (hoff : off + 8 ≤ a.size) :
    Fast.le64 (a ++ b) off = Fast.le64 a off := by
  rw [fast_le64_unfold, fast_le64_unfold]
  rw [fast_byte_append_left a b (by omega), fast_byte_append_left a b (by omega),
      fast_byte_append_left a b (by omega), fast_byte_append_left a b (by omega),
      fast_byte_append_left a b (by omega), fast_byte_append_left a b (by omega),
      fast_byte_append_left a b (by omega), fast_byte_append_left a b (by omega)]

private theorem push64_size (b : ByteArray) (v : UInt64) :
    (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64 Fast.push32 Fast.push16
  simp [ByteArray.size_push]

-- ============================================================================
-- Section 1: `idEq`, `IdIndex`, and `IdSet` Invariants
-- ============================================================================

/-- `Move.ObjectRuntime.idEq` decides exact structural equality on `ByteArray` object IDs. -/
theorem idEq_iff (a b : ByteArray) :
    idEq a b = true ↔ a = b := by
  unfold idEq Fast.sameAt
  rw [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hsz, hsame⟩
    dsimp only [Id.run, pure, bind] at hsame
    have hnot : (decide (0 + a.size > a.size) || decide (0 + a.size > b.size)) = false := by
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hsame
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, range_start_zero, range_step_zero] at hsame
    have hnone :
        (forIn (m := Id) (List.range' 0 a.size) ((none : Option Bool), ()) fun i _ =>
          if (a[0 + i]! != b[0 + i]!) = true then ForInStep.done (some false, ())
          else ForInStep.yield (none, ())) = (none, ()) := by
      cases hf : (forIn (m := Id) (List.range' 0 a.size) ((none : Option Bool), ()) fun i _ =>
          if (a[0 + i]! != b[0 + i]!) = true then ForInStep.done (some false, ())
          else ForInStep.yield (none, ())) with
      | mk fst snd =>
        cases snd
        cases fst with
        | none => rfl
        | some v =>
          have hv := list_forIn_early_false_only_false (List.range' 0 a.size)
            (fun i => a[0 + i]! != b[0 + i]!) v hf
          subst hv; rw [hf] at hsame; cases hsame
    have hall := (list_forIn_early_false (List.range' 0 a.size) (fun i => a[0 + i]! != b[0 + i]!)).mp hnone
    cases a with | mk da =>
    cases b with | mk db =>
    have hdsz : da.size = db.size := hsz
    congr 1
    exact Array.ext hdsz fun i hi1 hi2 => by
      have hmem : i ∈ List.range' 0 da.size := by rw [List.mem_range']; exact ⟨by omega, by omega, by simp⟩
      have hfb := hall i hmem
      simp only [Nat.zero_add] at hfb
      have heq : (ByteArray.mk da)[i]! = (ByteArray.mk db)[i]! := by
        by_cases h : (ByteArray.mk da)[i]! = (ByteArray.mk db)[i]!
        · exact h
        · have : ((ByteArray.mk da)[i]! != (ByteArray.mk db)[i]!) = true := bne_iff_ne.mpr h
          rw [this] at hfb; cases hfb
      rw [getElem!_pos (ByteArray.mk da) i hi1, getElem!_pos (ByteArray.mk db) i hi2,
          ByteArray.getElem_eq_getElem_data, ByteArray.getElem_eq_getElem_data] at heq
      exact heq
  · intro heq; subst heq
    refine ⟨rfl, ?_⟩
    dsimp only [Id.run, pure, bind]
    have hnot : (decide (0 + a.size > a.size) || decide (0 + a.size > a.size)) = false := by
      rw [decide_eq_false (by omega)]; rfl
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, range_start_zero, range_step_zero]
    have hnone :
        (forIn (m := Id) (List.range' 0 a.size) ((none : Option Bool), ()) fun i _ =>
          if (a[0 + i]! != a[0 + i]!) = true then ForInStep.done (some false, ())
          else ForInStep.yield (none, ())) = (none, ()) :=
      (list_forIn_early_false (List.range' 0 a.size) (fun i => a[0 + i]! != a[0 + i]!)).mpr
        (fun i _ => bne_self_eq_false _)
    rw [hnone]

theorem idEq_refl (a : ByteArray) : idEq a a = true := (idEq_iff a a).mpr rfl

theorem idEq_symm (a b : ByteArray) : idEq a b = idEq b a := by
  cases h1 : idEq a b
  · cases h2 : idEq b a
    · rfl
    · have := (idEq_iff b a).mp h2; subst this; rw [idEq_refl] at h1; cases h1
  · have := (idEq_iff a b).mp h1; subst this; exact (idEq_refl a).symm

/-- Empty `IdIndex` never finds any key; empty `IdSet` has count 0 and contains nothing. -/
theorem IdSet.empty_spec (keys : Array ByteArray) (id : ByteArray) :
    IdIndex.empty.findWithKeys keys id = none ∧
    IdSet.empty.count = 0 ∧
    IdSet.empty.contains id = false ∧
    IdSet.empty.toArray = #[] := by
  simp [IdSet.empty, IdSet.contains, IdSet.toArray, IdIndex.empty, IdIndex.findWithKeys, Id.run, pure, bind]

/-- `IdSet.remove` on an absent ID leaves the set unchanged and returns `false`. -/
theorem IdSet.remove_absent (s : IdSet) (id : ByteArray) (h : s.contains id = false) :
    s.remove id = (s, false) := by
  unfold IdSet.contains at h
  unfold IdSet.remove
  cases hf : s.index.findWithKeys s.keys id with
  | none => rfl
  | some ei => rw [hf] at h; cases h

/-- `IdSet.remove` on a present ID returns `true` and decrements `count` by 1. -/
theorem IdSet.remove_present_count (s : IdSet) (id : ByteArray) (h : s.contains id = true) :
    (s.remove id).2 = true ∧ (s.remove id).1.count = s.count - 1 := by
  unfold IdSet.contains at h
  unfold IdSet.remove
  cases hf : s.index.findWithKeys s.keys id with
  | none => rw [hf] at h; cases h
  | some ei => exact ⟨rfl, rfl⟩

/-- `IdSet.insert` on an already-present ID with `moveToBack = false` is the identity. -/
theorem IdSet.insert_present_no_move (s : IdSet) (id : ByteArray) (h : s.contains id = true) :
    s.insert id false = s := by
  unfold IdSet.contains at h
  unfold IdSet.insert
  cases hf : s.index.findWithKeys s.keys id with
  | none => rw [hf] at h; cases h
  | some ei => simp

/-- `IdSet.insert` on an absent ID increments `count` by 1. -/
theorem IdSet.insert_absent_count (s : IdSet) (id : ByteArray) (mv : Bool) (h : s.contains id = false) :
    (s.insert id mv).count = s.count + 1 := by
  unfold IdSet.contains at h
  unfold IdSet.insert
  cases hf : s.index.findWithKeys s.keys id with
  | none => rfl
  | some ei => rw [hf] at h; cases h

-- ============================================================================
-- Section 2: `Owner` BCS Codec Round-Trip & Ownership Permanence Laws
-- ============================================================================

/-- Empty bytes never decode to a valid `Owner`. -/
theorem Owner.decodeBcs_empty : Owner.decodeBcs ByteArray.empty = none := by
  unfold Owner.decodeBcs Owner.decodeBcsAt
  rfl

/-- Exact BCS round-trip for `.immutable`. -/
theorem Owner.decodeBcs_immutable :
    Owner.decodeBcs (Owner.encodeBcs .immutable) = some .immutable := by
  rfl

/-- Exact BCS round-trip for `.address a` (for any 32-byte address). -/
theorem Owner.decodeBcs_address (a : ByteArray) (ha : a.size = 32) :
    Owner.decodeBcs (Owner.encodeBcs (.address a)) = some (.address a) := by
  unfold Owner.encodeBcs Owner.decodeBcs Owner.decodeBcsAt
  have hsz : ((ByteArray.empty.push 0) ++ a).size = 33 := by
    rw [ByteArray.size_append, ByteArray.size_push, ha]; rfl
  have h0 : ((ByteArray.empty.push 0) ++ a)[0]! = 0 := by
    rw [byteArray_append_get_left (ByteArray.empty.push 0) a (by rw [ByteArray.size_push]; omega)]
    rfl
  have hex : ((ByteArray.empty.push 0) ++ a).extract 1 33 = a := by
    have h1 : (ByteArray.empty.push 0).size = 1 := rfl
    have h2 : (ByteArray.empty.push 0).size + a.size = 33 := by omega
    rw [← h1, ← h2]
    exact byteArray_append_extract_right (ByteArray.empty.push 0) a
  simp only [hsz, h0, beq_self_eq_true, ↓reduceIte, hex,
             show ¬ (0 : Nat) ≥ 33 by decide,
             show ¬ (1 + 32 : Nat) > 33 by decide]

/-- Exact BCS round-trip for `.object a` (for any 32-byte object ID). -/
theorem Owner.decodeBcs_object (a : ByteArray) (ha : a.size = 32) :
    Owner.decodeBcs (Owner.encodeBcs (.object a)) = some (.object a) := by
  unfold Owner.encodeBcs Owner.decodeBcs Owner.decodeBcsAt
  have hsz : ((ByteArray.empty.push 1) ++ a).size = 33 := by
    rw [ByteArray.size_append, ByteArray.size_push, ha]; rfl
  have h0 : ((ByteArray.empty.push 1) ++ a)[0]! = 1 := by
    rw [byteArray_append_get_left (ByteArray.empty.push 1) a (by rw [ByteArray.size_push]; omega)]
    rfl
  have hex : ((ByteArray.empty.push 1) ++ a).extract 1 33 = a := by
    have h1 : (ByteArray.empty.push 1).size = 1 := rfl
    have h2 : (ByteArray.empty.push 1).size + a.size = 33 := by omega
    rw [← h1, ← h2]
    exact byteArray_append_extract_right (ByteArray.empty.push 1) a
  simp only [hsz, h0, beq_self_eq_true, ↓reduceIte, hex,
             show ((1 : UInt8) == 0) = false by decide, Bool.false_eq_true,
             show ¬ (0 : Nat) ≥ 33 by decide,
             show ¬ (1 + 32 : Nat) > 33 by decide]

/-- Exact BCS round-trip for `.shared v` (for any 64-bit initial shared version). -/
theorem Owner.decodeBcs_shared (v : UInt64) :
    Owner.decodeBcs (Owner.encodeBcs (.shared v)) = some (.shared v) := by
  unfold Owner.encodeBcs Owner.decodeBcs Owner.decodeBcsAt
  have hsz : (Fast.push64 (ByteArray.empty.push 2) v).size = 9 := by
    rw [push64_size]; rfl
  have h0 : (Fast.push64 (ByteArray.empty.push 2) v)[0]! = 2 := by
    have hb : Fast.byte (Fast.push64 (ByteArray.empty.push 2) v) 0 = (2 : UInt8).toUInt64 := by
      unfold Fast.push64 Fast.push32 Fast.push16
      rw [fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by rw [ByteArray.size_push]; omega)]
      rfl
    unfold Fast.byte at hb
    simp only [hsz, show (0 : Nat) < 9 by decide, ↓reduceIte] at hb
    have hnat : (Fast.push64 (ByteArray.empty.push 2) v)[0]!.toNat = 2 := by
      have := congrArg UInt64.toNat hb
      rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at this
      exact this
    exact UInt8.toNat_inj.mp hnat
  have hle : Fast.le64 (Fast.push64 (ByteArray.empty.push 2) v) 1 = v := by
    have hs1 : (ByteArray.empty.push 2).size = 1 := rfl
    rw [← hs1]; exact le64_push64 (ByteArray.empty.push 2) v
  simp only [hsz, h0, hle, beq_self_eq_true, ↓reduceIte,
             show ((2 : UInt8) == 0) = false by decide,
             show ((2 : UInt8) == 1) = false by decide, Bool.false_eq_true,
             show ¬ (0 : Nat) ≥ 9 by decide,
             show ¬ (1 + 8 : Nat) > 9 by decide]

/-- Exact BCS round-trip for `.consensus start a` (for any 64-bit start version & 32-byte owner). -/
theorem Owner.decodeBcs_consensus (start : UInt64) (a : ByteArray) (ha : a.size = 32) :
    Owner.decodeBcs (Owner.encodeBcs (.consensus start a)) = some (.consensus start a) := by
  unfold Owner.encodeBcs Owner.decodeBcs Owner.decodeBcsAt
  let pfx := Fast.push64 (ByteArray.empty.push 4) start
  have hpfx_sz : pfx.size = 9 := by dsimp only [pfx]; rw [push64_size]; rfl
  have hsz : (pfx ++ a).size = 41 := by rw [ByteArray.size_append, hpfx_sz, ha]
  have h0_pfx : pfx[0]! = 4 := by
    have hb : Fast.byte pfx 0 = (4 : UInt8).toUInt64 := by
      dsimp only [pfx]; unfold Fast.push64 Fast.push32 Fast.push16
      rw [fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega),
          fast_byte_push_lt _ _ (by rw [ByteArray.size_push]; omega)]
      rfl
    unfold Fast.byte at hb
    simp only [hpfx_sz, show (0 : Nat) < 9 by decide, ↓reduceIte] at hb
    have hnat : pfx[0]!.toNat = 4 := by
      have := congrArg UInt64.toNat hb
      rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at this
      exact this
    exact UInt8.toNat_inj.mp hnat
  have h0 : (pfx ++ a)[0]! = 4 := by
    rw [byteArray_append_get_left pfx a (by omega), h0_pfx]
  have hle : Fast.le64 (pfx ++ a) 1 = start := by
    rw [fast_le64_append_left pfx a (by omega)]
    dsimp only [pfx]
    have hs1 : (ByteArray.empty.push 4).size = 1 := rfl
    rw [← hs1]; exact le64_push64 (ByteArray.empty.push 4) start
  have hex : (pfx ++ a).extract 9 41 = a := by
    have h2 : pfx.size + a.size = 41 := by omega
    rw [← hpfx_sz, ← h2]
    exact byteArray_append_extract_right pfx a
  dsimp only [pfx] at hsz h0 hle hex
  simp only [hsz, h0, hle, hex, beq_self_eq_true, ↓reduceIte,
             show ((4 : UInt8) == 0) = false by decide,
             show ((4 : UInt8) == 1) = false by decide,
             show ((4 : UInt8) == 2) = false by decide,
             show ((4 : UInt8) == 3) = false by decide, Bool.false_eq_true,
             show ¬ (0 : Nat) ≥ 41 by decide,
             show ¬ (1 + 40 : Nat) > 41 by decide]

/-- **Immutability ownership law:** `newOwner.sameAs .immutable` holds iff `newOwner = .immutable`. -/
theorem Owner.sameAs_immutable_iff (newOwner : Owner) :
    newOwner.sameAs .immutable = true ↔ newOwner = .immutable := by
  cases newOwner <;> simp [Owner.sameAs]

/-- **Shared-object permanence law:** `newOwner.sameAs (.shared v)` holds iff `newOwner` is shared. -/
theorem Owner.sameAs_shared_iff (newOwner : Owner) (v : UInt64) :
    newOwner.sameAs (.shared v) = true ↔ newOwner.isShared = true := by
  cases newOwner <;> simp [Owner.sameAs, Owner.isShared]

/-- Address and object owners match under `sameAs` iff they have the exact same owner ID. -/
theorem Owner.sameAs_address_object_iff (o : Owner) (a : ByteArray) :
    (o.sameAs (.address a) = true ↔ o = .address a) ∧
    (o.sameAs (.object a) = true ↔ o = .object a) := by
  constructor <;> cases o <;> simp [Owner.sameAs, idEq_iff]

/-- `Owner.sameAs` is symmetric across all owner variants. -/
theorem Owner.sameAs_symm (o1 o2 : Owner) : o1.sameAs o2 = o2.sameAs o1 := by
  cases o1 <;> cases o2 <;> simp [Owner.sameAs, idEq_symm]

-- ============================================================================
-- Section 3: Object Lifecycle State Machine (`newId`, `deleteId`, `transfer`)
-- ============================================================================

/-- Metered `newId` strictly enforces `maxNumNewMoveObjectIds`, returning `NEW_ID_COUNT` and
leaving `ObjectRuntime` unchanged when the limit is reached. -/
theorem ObjectRuntime.newId_limit_exceeded (rt : ObjectRuntime) (pv : Nat) (id : ByteArray)
    (hm : rt.isMetered = true)
    (hlim : rt.newIds.count.toUInt64 ≥ (Sui.Protocol.execLimits pv).maxNumNewMoveObjectIds) :
    rt.newId pv id = (rt, some (RtError.mem Mem.NEW_ID_COUNT)) := by
  unfold ObjectRuntime.newId
  change (match (if rt.isMetered then some (Sui.Protocol.execLimits pv).maxNumNewMoveObjectIds
                 else (Sui.Protocol.execLimits pv).maxNumNewMoveObjectIdsSystemTx) with
          | some l => if rt.newIds.count.toUInt64 >= l then _ else _
          | none => _) = _
  simp only [hm, hlim, ↓reduceIte]

/-- Under the creation limit, calling `newId` on a previously deleted ID cancels the deletion
(decrements `deletedIds.count` by 1) and does not modify `newIds`. -/
theorem ObjectRuntime.newId_resurrects_deleted (rt : ObjectRuntime) (pv : Nat) (id : ByteArray)
    (hm : rt.isMetered = true)
    (hlim : ¬ rt.newIds.count.toUInt64 ≥ (Sui.Protocol.execLimits pv).maxNumNewMoveObjectIds)
    (hdel : rt.deletedIds.contains id = true) :
    let r := rt.newId pv id
    r.2 = none ∧ r.1.deletedIds.count = rt.deletedIds.count - 1 ∧ r.1.newIds = rt.newIds := by
  have ⟨hwas, hcnt⟩ := IdSet.remove_present_count rt.deletedIds id hdel
  unfold ObjectRuntime.newId
  change let r : ObjectRuntime × Option RtError :=
           match (if rt.isMetered then some (Sui.Protocol.execLimits pv).maxNumNewMoveObjectIds
                  else (Sui.Protocol.execLimits pv).maxNumNewMoveObjectIdsSystemTx) with
           | some l => if rt.newIds.count.toUInt64 >= l then _ else _
           | none => _
         r.2 = none ∧ r.1.deletedIds.count = rt.deletedIds.count - 1 ∧ r.1.newIds = rt.newIds
  simp only [hm, hlim, ↓reduceIte, hwas, hcnt, and_self]

/-- Under the creation limit, calling `newId` on a fresh ID (not deleted, not already new)
succeeds and increments `newIds.count` by 1. -/
theorem ObjectRuntime.newId_fresh_increments (rt : ObjectRuntime) (pv : Nat) (id : ByteArray)
    (hm : rt.isMetered = true)
    (hlim : ¬ rt.newIds.count.toUInt64 ≥ (Sui.Protocol.execLimits pv).maxNumNewMoveObjectIds)
    (hndel : rt.deletedIds.contains id = false)
    (hnnew : rt.newIds.contains id = false) :
    let r := rt.newId pv id
    r.2 = none ∧ r.1.newIds.count = rt.newIds.count + 1 := by
  have hrem := IdSet.remove_absent rt.deletedIds id hndel
  have hins := IdSet.insert_absent_count rt.newIds id (decide (execVer pv < 2)) hnnew
  unfold ObjectRuntime.newId
  change let r : ObjectRuntime × Option RtError :=
           match (if rt.isMetered then some (Sui.Protocol.execLimits pv).maxNumNewMoveObjectIds
                  else (Sui.Protocol.execLimits pv).maxNumNewMoveObjectIdsSystemTx) with
           | some l => if rt.newIds.count.toUInt64 >= l then _ else _
           | none => _
         r.2 = none ∧ r.1.newIds.count = rt.newIds.count + 1
  simp only [hm, hlim, ↓reduceIte, hrem, Bool.false_eq_true, hins, and_self]

/-- Metered `deleteId` strictly enforces `maxNumDeletedMoveObjectIds`, returning `DELETED_ID_COUNT`
and leaving `ObjectRuntime` unchanged when the limit is reached. -/
theorem ObjectRuntime.deleteId_limit_exceeded (rt : ObjectRuntime) (pv : Nat) (id : ByteArray)
    (hm : rt.isMetered = true)
    (hlim : rt.deletedIds.count.toUInt64 ≥ (Sui.Protocol.execLimits pv).maxNumDeletedMoveObjectIds) :
    rt.deleteId pv id = (rt, some (RtError.mem Mem.DELETED_ID_COUNT)) := by
  unfold ObjectRuntime.deleteId
  change (match (if rt.isMetered then some (Sui.Protocol.execLimits pv).maxNumDeletedMoveObjectIds
                 else (Sui.Protocol.execLimits pv).maxNumDeletedMoveObjectIdsSystemTx) with
          | some l => if rt.deletedIds.count.toUInt64 >= l then _ else _
          | none => _) = _
  simp only [hm, hlim, ↓reduceIte]

/-- Transient object cancellation: deleting a newly created ID (under the deletion limit) removes it
from `newIds` (`newIds.count' = newIds.count - 1`) without adding it to `deletedIds`. -/
theorem ObjectRuntime.deleteId_cancels_new (rt : ObjectRuntime) (pv : Nat) (id : ByteArray)
    (hm : rt.isMetered = true)
    (hlim : ¬ rt.deletedIds.count.toUInt64 ≥ (Sui.Protocol.execLimits pv).maxNumDeletedMoveObjectIds)
    (hnew : rt.newIds.contains id = true) :
    let r := rt.deleteId pv id
    r.2 = none ∧ r.1.newIds.count = rt.newIds.count - 1 ∧ r.1.deletedIds = rt.deletedIds := by
  have ⟨hwas, hcnt⟩ := IdSet.remove_present_count rt.newIds id hnew
  unfold ObjectRuntime.deleteId
  change let r : ObjectRuntime × Option RtError :=
           match (if rt.isMetered then some (Sui.Protocol.execLimits pv).maxNumDeletedMoveObjectIds
                  else (Sui.Protocol.execLimits pv).maxNumDeletedMoveObjectIdsSystemTx) with
           | some l => if rt.deletedIds.count.toUInt64 >= l then _ else _
           | none => _
         r.2 = none ∧ r.1.newIds.count = rt.newIds.count - 1 ∧ r.1.deletedIds = rt.deletedIds
  simp only [hm, hlim, ↓reduceIte, hwas, hcnt, and_self]

/-- Deleting an existing (non-new, non-deleted) object under the deletion limit increments
`deletedIds.count` by 1. -/
theorem ObjectRuntime.deleteId_existing_increments (rt : ObjectRuntime) (pv : Nat) (id : ByteArray)
    (hm : rt.isMetered = true)
    (hlim : ¬ rt.deletedIds.count.toUInt64 ≥ (Sui.Protocol.execLimits pv).maxNumDeletedMoveObjectIds)
    (hnnew : rt.newIds.contains id = false)
    (hndel : rt.deletedIds.contains id = false) :
    let r := rt.deleteId pv id
    r.2 = none ∧ r.1.deletedIds.count = rt.deletedIds.count + 1 := by
  have hrem := IdSet.remove_absent rt.newIds id hnnew
  have hins := IdSet.insert_absent_count rt.deletedIds id (decide (execVer pv < 2)) hndel
  unfold ObjectRuntime.deleteId
  change let r : ObjectRuntime × Option RtError :=
           match (if rt.isMetered then some (Sui.Protocol.execLimits pv).maxNumDeletedMoveObjectIds
                  else (Sui.Protocol.execLimits pv).maxNumDeletedMoveObjectIdsSystemTx) with
           | some l => if rt.deletedIds.count.toUInt64 >= l then _ else _
           | none => _
         r.2 = none ∧ r.1.deletedIds.count = rt.deletedIds.count + 1
  simp only [hm, hlim, ↓reduceIte, hrem, Bool.false_eq_true, hins, and_self]

/-- `newIdFromHash` propagates the parent's root version when `newId` succeeds and the child
has no root version yet (dynamic-field Lamport version provenance). -/
theorem ObjectRuntime.newIdFromHash_propagates_root_version (rt0 : ObjectRuntime) (pv : Nat)
    (parent id : ByteArray) (rt1 : ObjectRuntime) (rv : UInt64)
    (hnew : rt0.newId pv id = (rt1, none))
    (hpar : rt1.getRootVersion parent = some rv)
    (hchild : rt1.getRootVersion id = none) :
    rt0.newIdFromHash pv parent id = (rt1.putRootVersion id rv, none) := by
  unfold ObjectRuntime.newIdFromHash
  rw [hnew]
  dsimp only []
  rw [hpar, hchild]

/-- **Immutable Object Non-Mutation / Ownership Safety Theorem:**
At end-of-transaction (`endOfTx = true`), an existing immutable input object can NEVER be
transferred to any non-immutable owner: `ObjectRuntime.transfer` unconditionally rejects with
`RtError.invariant` and `TransferResult.ownerChanged`. -/
theorem ObjectRuntime.transfer_immutable_cannot_change_at_endOfTx (rt0 : ObjectRuntime) (pv : Nat)
    (newOwner : Owner) (id tyBcs bcs : ByteArray)
    (hnnew : rt0.newIds.contains id = false)
    (himm : rt0.inputOwner id = some .immutable)
    (hchg : newOwner ≠ .immutable) :
    let r := rt0.transfer pv newOwner id tyBcs bcs true
    r.err = some RtError.invariant ∧ r.result = .ownerChanged := by
  have hsame : newOwner.sameAs .immutable = false := by
    cases h : newOwner.sameAs .immutable
    · rfl
    · exact absurd ((Owner.sameAs_immutable_iff newOwner).mp h) hchg
  unfold ObjectRuntime.transfer
  simp only [Id.run, pure, hnnew, Bool.false_eq_true, ↓reduceIte, himm, hsame, and_self]

/-- **Shared Object Permanence Safety Theorem:**
At end-of-transaction (`endOfTx = true`), an existing shared input object can NEVER become
unshared: `ObjectRuntime.transfer` rejects any non-shared `newOwner` with `RtError.invariant`. -/
theorem ObjectRuntime.transfer_shared_cannot_unshare_at_endOfTx (rt0 : ObjectRuntime) (pv : Nat)
    (newOwner : Owner) (id tyBcs bcs : ByteArray) (v : UInt64)
    (hnnew : rt0.newIds.contains id = false)
    (hsh : rt0.inputOwner id = some (.shared v))
    (hnotsh : newOwner.isShared = false) :
    let r := rt0.transfer pv newOwner id tyBcs bcs true
    r.err = some RtError.invariant ∧ r.result = .ownerChanged := by
  have hsame : newOwner.sameAs (.shared v) = false := by
    cases h : newOwner.sameAs (.shared v)
    · rfl
    · have := (Owner.sameAs_shared_iff newOwner v).mp h; rw [this] at hnotsh; cases hnotsh
  unfold ObjectRuntime.transfer
  simp only [Id.run, pure, hnnew, Bool.false_eq_true, ↓reduceIte, hsh, hsame, and_self]

/-- Metered mid-transaction transfer of a non-framework object enforces
`maxNumTransferredMoveObjectIds` with `Mem.TRANSFER_ID_COUNT`. -/
theorem ObjectRuntime.transfer_limit_exceeded (rt0 : ObjectRuntime) (pv : Nat)
    (owner : Owner) (id tyBcs bcs : ByteArray)
    (hm : rt0.isMetered = true)
    (hnfw : isFrameworkObject id pv = false)
    (hlim : rt0.transferCount.toUInt64 ≥ (Sui.Protocol.execLimits pv).maxNumTransferredMoveObjectIds) :
    (rt0.transfer pv owner id tyBcs bcs false).err = some (RtError.mem Mem.TRANSFER_ID_COUNT) := by
  unfold ObjectRuntime.transfer
  simp only [Id.run, pure, hnfw, hm, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  cases hc : rt0.newIds.contains id
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases ho : rt0.inputOwner id with
    | none => simp only [hlim, ↓reduceIte]
    | some prev => simp only [hlim, ↓reduceIte]
  · simp only [↓reduceIte, hlim]

-- ============================================================================
-- Section 4: Child Store, Clock, Events, Settlement, Scratch, Framework & Finish
-- ============================================================================

/-- Metered `addChild` enforces `objectRuntimeMaxNumStoreEntries` (`Mem.STORE`) without
modifying the runtime or heap. -/
theorem ObjectRuntime.addChild_limit_exceeded (rt0 : ObjectRuntime) (h0 : Heap) (pv : Nat)
    (parent child tyBcs : ByteArray) (layout : MoveLayout) (v : Value)
    (hm : rt0.isMetered = true)
    (hlim : rt0.storeCount.toUInt64 ≥ (Sui.Protocol.execLimits pv).objectRuntimeMaxNumStoreEntries) :
    rt0.addChild h0 pv parent child tyBcs layout v = (rt0, h0, some (RtError.mem Mem.STORE)) := by
  unfold ObjectRuntime.addChild
  change (Id.run do
    match (if rt0.isMetered then some (Sui.Protocol.execLimits pv).objectRuntimeMaxNumStoreEntries
           else (Sui.Protocol.execLimits pv).objectRuntimeMaxNumStoreEntriesSystemTx) with
    | some l => if rt0.storeCount.toUInt64 >= l then return (rt0, h0, some (RtError.mem Mem.STORE))
    | none => ()
    _) = _
  simp only [Id.run, pure, hm, hlim, ↓reduceIte]

/-- `addChild` rejects any non-struct value (`tag ≠ container` or `kind ≠ struct_`) with
`RtError.invariant`, leaving runtime and heap untouched. -/
theorem ObjectRuntime.addChild_rejects_non_struct (rt0 : ObjectRuntime) (h0 : Heap) (pv : Nat)
    (parent child tyBcs : ByteArray) (layout : MoveLayout) (v : Value)
    (hm : rt0.isMetered = true)
    (hlim : ¬ rt0.storeCount.toUInt64 ≥ (Sui.Protocol.execLimits pv).objectRuntimeMaxNumStoreEntries)
    (hbad : v.tag ≠ ValueTag.container ∨ h0.containers[v.a.toNat]!.kind ≠ ContainerKind.struct_) :
    rt0.addChild h0 pv parent child tyBcs layout v = (rt0, h0, some RtError.invariant) := by
  have hcond : (v.tag != ValueTag.container || h0.containers[v.a.toNat]!.kind != ContainerKind.struct_) = true := by
    rcases hbad with h1 | h2
    · rw [bne_iff_ne.mpr h1, Bool.true_or]
    · rw [bne_iff_ne.mpr h2, Bool.or_true]
  unfold ObjectRuntime.addChild
  change (Id.run do
    match (if rt0.isMetered then some (Sui.Protocol.execLimits pv).objectRuntimeMaxNumStoreEntries
           else (Sui.Protocol.execLimits pv).objectRuntimeMaxNumStoreEntriesSystemTx) with
    | some l => if rt0.storeCount.toUInt64 >= l then return (rt0, h0, some (RtError.mem Mem.STORE))
    | none => ()
    let ev := execVer pv
    if v.tag != ValueTag.container || h0.containers[v.a.toNat]!.kind != ContainerKind.struct_ then
      return (rt0, h0, some RtError.invariant)
    _) = _
  simp only [Id.run, pure, hm, hlim, hcond, ↓reduceIte]

/-- `markChildRemoved` sets `exists_ := false` on the targeted store entry. -/
theorem ObjectRuntime.markChildRemoved_spec (rt : ObjectRuntime) (childIdx : Nat)
    (hi : childIdx < rt.storeEntries.size) :
    (rt.markChildRemoved childIdx).storeEntries[childIdx]!.exists_ = false := by
  unfold ObjectRuntime.markChildRemoved
  simp [Array.set!_eq_setIfInBounds, getElem!_pos, hi]

/-- Store-hit behavior of `childExists` and `childExistsWithType`: never accesses world storage. -/
theorem ObjectRuntime.childExists_store_hit (rt : ObjectRuntime) (pv : Nat) (parent child tyBcs : ByteArray)
    (ei : Nat) (h : rt.storeIndex.findWithKeys rt.storeKeys child = some ei) :
    rt.childExists pv parent child = ⟨rt, .cachedValue, rt.storeEntries[ei]!.exists_, none⟩ ∧
    rt.childExistsWithType pv parent child tyBcs =
      ⟨rt, .cachedValue, rt.storeEntries[ei]!.exists_ && idEq rt.storeEntries[ei]!.typeTagBcs tyBcs, none⟩ := by
  unfold ObjectRuntime.childExists ObjectRuntime.childExistsWithType
  rw [h]; exact ⟨rfl, rfl⟩

/-- Exact specification of `borrowClock`: cached hit, missing clock invariant error,
malformed length (`≠ 40`) deserialization error, and valid 40-byte allocation & caching. -/
theorem ObjectRuntime.borrowClock_spec (rt : ObjectRuntime) (h : Heap) :
    (∀ ri, rt.clockRootIdx = some ri → rt.borrowClock h = ⟨rt, h, ri, none⟩) ∧
    (rt.clockRootIdx = none → rt.clockBytes = none →
      rt.borrowClock h = ⟨rt, h, 0, some RtError.invariant⟩) ∧
    (∀ cb, rt.clockRootIdx = none → rt.clockBytes = some cb → cb.size ≠ 40 →
      rt.borrowClock h = ⟨rt, h, 0, some RtError.deserRes⟩) ∧
    (∀ cb, rt.clockRootIdx = none → rt.clockBytes = some cb → cb.size = 40 →
      (rt.borrowClock h).err = none ∧
      (rt.borrowClock h).rt.clockRootIdx = some (rt.borrowClock h).rootIdx) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ri hri; unfold ObjectRuntime.borrowClock; rw [hri]
  · intro hn hb; unfold ObjectRuntime.borrowClock; rw [hn, hb]
  · intro cb hn hb hne
    unfold ObjectRuntime.borrowClock
    rw [hn, hb]
    have hcond : (cb.size != 40) = true := bne_iff_ne.mpr hne
    simp only [hcond, ↓reduceIte]
  · intro cb hn hb h40
    unfold ObjectRuntime.borrowClock
    rw [hn, hb]
    have hcond : (cb.size != 40) = false := by simp [h40]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, and_self]

/-- Exact event emission limit check and counter increment for `emitEvent`. -/
theorem ObjectRuntime.emitEvent_spec (rt : ObjectRuntime) (pv : Nat) (tyBcs bcs : ByteArray) :
    (rt.events.size.toUInt64 ≥ (Sui.Protocol.execLimits pv).maxNumEventEmit →
      rt.emitEvent pv tyBcs bcs = (rt, some (RtError.mem Mem.EVENT_COUNT))) ∧
    (¬ rt.events.size.toUInt64 ≥ (Sui.Protocol.execLimits pv).maxNumEventEmit →
      (rt.emitEvent pv tyBcs bcs).2 = none ∧
      (rt.emitEvent pv tyBcs bcs).1.events.size = rt.events.size + 1 ∧
      (rt.emitEvent pv tyBcs bcs).1.totalEventsEmitted = rt.totalEventsEmitted + 1) := by
  unfold ObjectRuntime.emitEvent
  constructor
  · intro h; simp only [h, ↓reduceIte]
  · intro h; simp only [h, ↓reduceIte, Array.size_push, and_self]

/-- `recordSettlement` updates SUI settlement totals additively without mutating object tables. -/
theorem ObjectRuntime.recordSettlement_spec (rt : ObjectRuntime) (inp out : UInt64) :
    (rt.recordSettlement inp out).settlementInputSui = rt.settlementInputSui + inp ∧
    (rt.recordSettlement inp out).settlementOutputSui = rt.settlementOutputSui + out ∧
    (rt.recordSettlement inp out).newIds = rt.newIds ∧
    (rt.recordSettlement inp out).deletedIds = rt.deletedIds :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `scratchAdd` rejects duplicate keys without modifying the runtime; `scratchRemove` on an
empty runtime always returns `(rt, none)`. -/
theorem ObjectRuntime.scratch_laws (rt : ObjectRuntime) (pv : Nat) (key tag : ByteArray)
    (val : Value) (lay : MoveLayout) (hasLay : Bool) :
    (∀ ei, rt.scratchIndex.findWithKeys rt.scratchKeys key = some ei →
      rt.scratchAdd pv key tag val lay hasLay = (rt, .duplicate)) ∧
    ((ObjectRuntime.empty rt.epoch rt.isMetered).scratchRemove key =
      (ObjectRuntime.empty rt.epoch rt.isMetered, none)) := by
  constructor
  · intro ei h; unfold ObjectRuntime.scratchAdd; rw [h]
  · unfold ObjectRuntime.empty ObjectRuntime.scratchRemove IdIndex.empty IdIndex.findWithKeys
    simp [Id.run, pure]

/-- When no legacy dirty-watch roots are registered, `noteWrite` and `noteWriteContainer` are
exact identities on `ObjectRuntime`. -/
theorem ObjectRuntime.noteWrite_no_watchers (rt : ObjectRuntime) (r : Value) (cid : Nat)
    (h : rt.watchedRoots.size = 0) :
    rt.noteWrite r = rt ∧ rt.noteWriteContainer cid = rt := by
  unfold ObjectRuntime.noteWrite ObjectRuntime.noteWriteContainer
  simp [Id.run, pure, h]

/-- Any ID whose length is not 32 bytes is never recognized as a Sui framework object. -/
theorem isFrameworkObject_bad_len (id : ByteArray) (pv : Nat) (h : id.size ≠ 32) :
    isFrameworkObject id pv = false := by
  unfold isFrameworkObject
  have hne : (id.size != 32) = true := bne_iff_ne.mpr h
  simp only [Id.run, pure, hne, ↓reduceIte]

/-- Exact primitive byte widths (`layoutPrimWidth`) and vector-kind specialization (`layoutVecKind`). -/
theorem layout_prim_specs :
    layoutPrimWidth LTag.bool = some 1 ∧
    layoutPrimWidth LTag.u8 = some 1 ∧
    layoutPrimWidth LTag.u16 = some 2 ∧
    layoutPrimWidth LTag.u32 = some 4 ∧
    layoutPrimWidth LTag.u64 = some 8 ∧
    layoutPrimWidth LTag.u128 = some 16 ∧
    layoutPrimWidth LTag.u256 = some 32 ∧
    layoutPrimWidth LTag.address = some 32 ∧
    layoutPrimWidth LTag.struct_ = none ∧
    layoutPrimWidth LTag.vector = none ∧
    layoutPrimWidth LTag.enum_ = none := by
  decide

theorem layoutVecKind_always_isVector (tag : UInt8) :
    ContainerKind.isVector (layoutVecKind tag) = true := by
  unfold layoutVecKind
  repeat (first | decide | split)

/-- An empty `ObjectRuntime` always finishes cleanly with zero writes, events, created,
deleted, loaded, or wrapped objects, and zero settlement totals. -/
theorem ObjectRuntime.empty_finish_ok (epoch : UInt64) (metered : Bool) (h : Heap) :
    (ObjectRuntime.empty epoch metered).finish h =
      .ok ⟨#[], #[], #[], #[], #[], #[], #[], #[], 0, 0, #[]⟩ := by
  unfold ObjectRuntime.empty ObjectRuntime.finish IdSet.empty IdSet.toArray sortIds
  simp [Id.run, pure, bind]

/-- `finishFor` preserves every `finish` error (such as circular ownership or invariant error)
across all protocol versions. -/
theorem ObjectRuntime.finishFor_preserves_err (rt : ObjectRuntime) (h : Heap) (pv : Nat)
    (e : FinishError) (herr : rt.finish h = .err e) :
    rt.finishFor h pv = .err e := by
  unfold ObjectRuntime.finishFor
  rw [herr]

end Proofs.Move.ObjectRuntime
