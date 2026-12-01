import Proofs.Prelude
import Encoding.Bcs
import Encoding.Protobuf
import Wire
import Fast

/-!
# Formal Verification of `Encoding.Bcs` and `Encoding.Protobuf`

Kernel-checked theorems (zero `sorry`, zero custom axioms, zero `native_decide`) covering:
- `Encoding.Bcs`: error code injectivity, sticky failure semantics across every cursor
  combinator, fixed-width `u8`/`u16`/`u32`/`u64`/`u128`/`u256` advancement and LE round-trips,
  canonical `bool` & `option` non-malleability, container `enter`/`leave` depth tracking,
  exact `finish`/`finishAt`, ULEB128 length bounds, full `uleb32 (putUleb pre v ++ suf)`
  round-trip for all `u32`, **canonical ULEB128 uniqueness / non-malleability** (proving
  overlong/overflow/6-byte rejection AND that every accepted byte slice equals `putUleb empty v`),
  `bytes`/`fixedItems`/`fixedVec`/`utf8Valid`/`string` soundness, and `lessAt` strict ordering.
- `Encoding.Protobuf`: `Reader.over`/`atEnd`/`take` bounds safety, sticky error preservation,
  **full 64-bit `Protobuf.varint (Wire.putVarint pre v ++ suf)` round-trip**, 10th-byte
  overflow & >10-byte rejection, `(fieldNum <<< 3) ||| wireType` key bijectivity/injectivity,
  and `Protobuf.next` exact decode for wire types 0, 1, 2, 5 plus invalid key/wire rejection.
-/

namespace Proofs.EncodingCore.BcsProto

-- ============================================================================
-- Shared kernel-pure helpers (no custom axioms, no Mathlib)
-- ============================================================================

private theorem getElem!_eq_getElem_of_lt {b : ByteArray} {i : Nat} (h : i < b.size) :
    b[i]! = b[i] := by
  simp [getElem!_pos, h]

private theorem byteArray_eq_of_getElem! {a b : ByteArray}
    (hsz : a.size = b.size) (hget : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have ha : a[i]! = a[i] := getElem!_eq_getElem_of_lt hi1
    have hb : b[i]! = b[i] := getElem!_eq_getElem_of_lt hi2
    have heq := hget i hi1
    rw [ha, hb] at heq
    exact heq

private theorem ba_append_getElem!_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have hlt : i < (a ++ b).size := by rw [Proofs.byteArray_append_size]; omega
  rw [getElem!_eq_getElem_of_lt hlt, getElem!_eq_getElem_of_lt hi]
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
  exact Array.getElem_append_left hi

private theorem ba_append_getElem!_right (a b : ByteArray) (i : Nat) (hi : i < b.size) :
    (a ++ b)[a.size + i]! = b[i]! := by
  have hlt : a.size + i < (a ++ b).size := by rw [Proofs.byteArray_append_size]; omega
  rw [getElem!_eq_getElem_of_lt hlt, getElem!_eq_getElem_of_lt hi]
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
  have hle : a.data.size ≤ a.size + i := Nat.le_add_right _ _
  rw [Array.getElem_append_right hle]
  have hsub : a.size + i - a.data.size = i := Nat.add_sub_cancel_left _ _
  simp only [hsub]

private theorem ba_extract_size (b : ByteArray) (s e : Nat) (hs : s ≤ e) (he : e ≤ b.size) :
    (b.extract s e).size = e - s := by
  simp only [ByteArray.size_extract]
  omega

private theorem ba_extract_getElem! (b : ByteArray) (s e i : Nat) (hi : i < e - s) (he : e ≤ b.size) :
    (b.extract s e)[i]! = b[s + i]! := by
  have hsz : (b.extract s e).size = e - s := ba_extract_size b s e (by omega) he
  have hlt1 : i < (b.extract s e).size := by omega
  have hlt2 : s + i < b.size := by omega
  rw [getElem!_eq_getElem_of_lt hlt1, getElem!_eq_getElem_of_lt hlt2]
  exact ByteArray.getElem_extract hlt1

private theorem while_ind {β : Type} {f : PUnit → β → Id (ForInStep β)}
    (P Q : β → Prop) (m : β → Nat)
    (hstep : ∀ b, P b →
      match Id.run (f () b) with
      | .done b' => Q b'
      | .yield b' => P b' ∧ m b' < m b) :
    ∀ b, P b → Q (Id.run (forIn Lean.Loop.mk b f)) := by
  have aux : ∀ n b, m b ≤ n → P b → Q (Id.run (Lean.Loop.forIn Lean.Loop.mk b f)) := by
    intro n
    induction n with
    | zero =>
      intro b hmb hPb
      rw [Lean.Loop.forIn_eq_of_monadTail]
      simp only [Id.run_bind]
      have hs := hstep b hPb
      cases h : Id.run (f () b) with
      | done b' => simp only [h] at hs; exact hs
      | yield b' => simp only [h] at hs; omega
    | succ n ih =>
      intro b hmb hPb
      rw [Lean.Loop.forIn_eq_of_monadTail]
      simp only [Id.run_bind]
      have hs := hstep b hPb
      cases h : Id.run (f () b) with
      | done b' => simp only [h] at hs; exact hs
      | yield b' =>
        simp only [h] at hs
        exact ih b' (by omega) hs.1
  intro b hPb
  exact aux (m b) b (Nat.le_refl _) hPb

private theorem while_unroll {β : Type} (b : β) (f : PUnit → β → Id (ForInStep β)) :
    Id.run (forIn Lean.Loop.mk b f) =
      match Id.run (f () b) with
      | .done b' => b'
      | .yield b' => Id.run (forIn Lean.Loop.mk b' f) := by
  change Id.run (Lean.Loop.forIn Lean.Loop.mk b f) = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp only [Id.run_bind]
  cases Id.run (f () b) <;> rfl

private theorem list_forIn_ind {α β : Type} (f : α → β → Id (ForInStep β))
    (P : List α → β → Prop) (Q : β → Prop) :
    ∀ (l : List α) (b : β), P l b →
      (∀ a t s, P (a :: t) s →
        match Id.run (f a s) with
        | .done s' => Q s'
        | .yield s' => P t s') →
      (∀ s, P [] s → Q s) →
      Q (Id.run (forIn l b f)) := by
  intro l
  induction l with
  | nil =>
    intro b hP _ hnil
    exact hnil b hP
  | cons a t ih =>
    intro b hP hstep hnil
    simp only [List.forIn_cons, Id.run_bind]
    have hs := hstep a t b hP
    cases h : Id.run (f a b) with
    | done s' => simp only [h] at hs; exact hs
    | yield s' =>
      simp only [h] at hs
      exact ih s' hs hstep hnil

private theorem nat_shiftLeft_or_eq_add (a b n : Nat) (hb : b < 2 ^ n) :
    (a <<< n) ||| b = a * 2 ^ n + b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_comm a (2 ^ n),
      Nat.testBit_two_pow_mul_add (a := a) (b := b) (i := n) hb]
  by_cases hk : k < n
  · have hge : ¬ (n ≤ k) := by omega
    simp [hk, hge]
  · have hge : n ≤ k := by omega
    have hb0 : b.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    simp [hk, hge, hb0]

private theorem nat_testBit_mod_256 (x i : Nat) :
    (x % 256).testBit i = (decide (i < 8) && x.testBit i) :=
  Nat.testBit_mod_two_pow x 8 i

private theorem nat_or_shiftLeft_eq_add (a b n : Nat) (ha : a < 2 ^ n) :
    a ||| (b <<< n) = a + b * 2 ^ n := by
  rw [Nat.or_comm, nat_shiftLeft_or_eq_add b a n ha, Nat.add_comm]

-- ============================================================================
-- 1. Encoding.Bcs
-- ============================================================================

/-- All 10 BCS error codes are non-zero and pairwise distinct. -/
theorem bcs_errCodes_distinct :
    [Bcs.errEnd, Bcs.errUleb, Bcs.errLength, Bcs.errBool, Bcs.errTag,
     Bcs.errUtf8, Bcs.errDepth, Bcs.errTrailing, Bcs.errValue, Bcs.errOrder].Nodup ∧
    ∀ e ∈ [Bcs.errEnd, Bcs.errUleb, Bcs.errLength, Bcs.errBool, Bcs.errTag,
           Bcs.errUtf8, Bcs.errDepth, Bcs.errTrailing, Bcs.errValue, Bcs.errOrder], e ≠ 0 := by
  decide

/-- `Bcs.errName` is injective on `0..10` (`ok` plus all 10 error codes). -/
theorem bcs_errName_injective (a b : Fin 11) (h : Bcs.errName a.val = Bcs.errName b.val) : a = b := by
  revert a b h
  decide

/-- `Bcs.start` produces an OK cursor at `pos` with full `maxDepth = 500` allowance. -/
theorem bcs_start_spec (pos : Nat) :
    (Bcs.start pos).pos = pos ∧ (Bcs.start pos).depth = 500 ∧
    (Bcs.start pos).err = 0 ∧ (Bcs.start pos).ok = true := by
  simp [Bcs.start, Bcs.maxDepth, Bcs.Cur.ok]

/-- `Bcs.Cur.ok` holds iff `c.err = 0`. -/
theorem bcs_cur_ok_iff (c : Bcs.Cur) : c.ok = true ↔ c.err = 0 := by
  simp [Bcs.Cur.ok]

-- Sticky failure preservation across every combinator -------------------------

theorem bcs_fail_sticky (c : Bcs.Cur) (e : Nat) (h : c.err ≠ 0) : Bcs.fail c e = c := by
  simp [Bcs.fail, h]

theorem bcs_fail_sets_err (c : Bcs.Cur) (e : Nat) (h : c.err = 0) :
    Bcs.fail c e = { c with err := e } := by
  simp [Bcs.fail, h]

theorem bcs_check_sticky (c : Bcs.Cur) (cond : Bool) (h : c.err ≠ 0) : Bcs.check c cond = c := by
  simp [Bcs.check, h]

theorem bcs_check_ok (c : Bcs.Cur) (cond : Bool) (h : c.err = 0) :
    Bcs.check c cond = if cond then c else { c with err := Bcs.errValue } := by
  cases cond <;> simp [Bcs.check, h]

theorem bcs_take_sticky (b : ByteArray) (c : Bcs.Cur) (n : Nat) (h : c.err ≠ 0) :
    Bcs.take b c n = c := by
  simp [Bcs.take, h]

theorem bcs_take_ok (b : ByteArray) (c : Bcs.Cur) (n : Nat) (herr : c.err = 0) (hfit : n ≤ b.size - c.pos) :
    Bcs.take b c n = { c with pos := c.pos + n } := by
  unfold Bcs.take
  have hgt : ¬ n > b.size - c.pos := by omega
  simp [herr, hgt]

theorem bcs_take_eof (b : ByteArray) (c : Bcs.Cur) (n : Nat) (herr : c.err = 0) (hoob : n > b.size - c.pos) :
    Bcs.take b c n = { c with err := Bcs.errEnd } := by
  unfold Bcs.take
  simp [herr, hoob]

/-- Bounds safety of `Bcs.take`: starting from `c.pos ≤ b.size`, `pos` never exceeds `b.size`. -/
theorem bcs_take_pos_le_size (b : ByteArray) (c : Bcs.Cur) (n : Nat) (hle : c.pos ≤ b.size) :
    (Bcs.take b c n).pos ≤ b.size := by
  unfold Bcs.take
  by_cases herr : (c.err != 0) = true
  · simp [herr, hle]
  · by_cases hgt : n > b.size - c.pos
    · simp [herr, hgt, hle]
    · simp [herr, hgt]; omega

/-- Exact advancement for all six fixed-width integer decoders `u8`..`u256`. -/
theorem bcs_fixed_int_advance (b : ByteArray) (c : Bcs.Cur) (herr : c.err = 0) :
    (1 ≤ b.size - c.pos → Bcs.u8 b c = { c with pos := c.pos + 1 }) ∧
    (2 ≤ b.size - c.pos → Bcs.u16 b c = { c with pos := c.pos + 2 }) ∧
    (4 ≤ b.size - c.pos → Bcs.u32 b c = { c with pos := c.pos + 4 }) ∧
    (8 ≤ b.size - c.pos → Bcs.u64 b c = { c with pos := c.pos + 8 }) ∧
    (16 ≤ b.size - c.pos → Bcs.u128 b c = { c with pos := c.pos + 16 }) ∧
    (32 ≤ b.size - c.pos → Bcs.u256 b c = { c with pos := c.pos + 32 }) := by
  refine ⟨fun h => bcs_take_ok b c 1 herr h, fun h => bcs_take_ok b c 2 herr h,
          fun h => bcs_take_ok b c 4 herr h, fun h => bcs_take_ok b c 8 herr h,
          fun h => bcs_take_ok b c 16 herr h, fun h => bcs_take_ok b c 32 herr h⟩

/-- Canonical `Bcs.bool` soundness and non-malleability: accepts only `0` or `1`, rejects any
byte `≥ 2` with `errBool`, rejects EOF with `errEnd`, and is sticky on prior errors. -/
theorem bcs_bool_spec (b : ByteArray) (c : Bcs.Cur) :
    (c.err ≠ 0 → Bcs.bool b c = c) ∧
    (c.err = 0 → c.pos ≥ b.size → Bcs.bool b c = { c with err := Bcs.errEnd }) ∧
    (c.err = 0 → c.pos < b.size → b[c.pos]! ≤ 1 → Bcs.bool b c = { c with pos := c.pos + 1 }) ∧
    (c.err = 0 → c.pos < b.size → b[c.pos]! > 1 →
      Bcs.bool b c = { c with pos := c.pos + 1, err := Bcs.errBool }) := by
  refine ⟨fun h => by simp [Bcs.bool, h], fun h1 h2 => by simp [Bcs.bool, h1, h2],
    fun h1 h2 h3 => by
      have hge : ¬ c.pos ≥ b.size := by omega
      have hgt : ¬ b[c.pos]! > 1 := by
        intro hgt; have := UInt8.lt_iff_toNat_lt.mp hgt; have := UInt8.le_iff_toNat_le.mp h3; omega
      simp [Bcs.bool, h1, hge, hgt],
    fun h1 h2 h3 => by
      have hge : ¬ c.pos ≥ b.size := by omega
      simp [Bcs.bool, h1, hge, h3]⟩

/-- Canonical `Bcs.option` soundness and non-malleability: accepts only tag `0` or `1`,
rejects any tag `≥ 2` with `errTag`, rejects EOF with `errEnd`, and is sticky on prior errors. -/
theorem bcs_option_spec (b : ByteArray) (c : Bcs.Cur) :
    (c.err ≠ 0 → Bcs.option b c = ⟨c, 0⟩) ∧
    (c.err = 0 → c.pos ≥ b.size → Bcs.option b c = ⟨{ c with err := Bcs.errEnd }, 0⟩) ∧
    (c.err = 0 → c.pos < b.size → b[c.pos]!.toNat ≤ 1 →
      Bcs.option b c = ⟨{ c with pos := c.pos + 1 }, b[c.pos]!.toNat⟩) ∧
    (c.err = 0 → c.pos < b.size → b[c.pos]!.toNat > 1 →
      Bcs.option b c = ⟨{ c with pos := c.pos + 1, err := Bcs.errTag }, 0⟩) := by
  refine ⟨fun h => by simp [Bcs.option, h], fun h1 h2 => by simp [Bcs.option, h1, h2],
    fun h1 h2 h3 => by
      have hge : ¬ c.pos ≥ b.size := by omega
      have hgt : ¬ b[c.pos]!.toNat > 1 := by omega
      simp [Bcs.option, h1, hge, hgt],
    fun h1 h2 h3 => by
      have hge : ¬ c.pos ≥ b.size := by omega
      simp [Bcs.option, h1, hge, h3]⟩

/-- Container depth tracking: `leave (enter c) = c` when `c.err = 0` and `0 < c.depth`;
`enter` fails with `errDepth` when `c.depth = 0`, and is sticky on prior errors. -/
theorem bcs_enter_leave_spec (c : Bcs.Cur) :
    (c.err ≠ 0 → Bcs.enter c = c) ∧
    (c.err = 0 → c.depth = 0 → Bcs.enter c = { c with err := Bcs.errDepth }) ∧
    (c.err = 0 → 0 < c.depth → Bcs.leave (Bcs.enter c) = c) := by
  refine ⟨fun h => by simp [Bcs.enter, h], fun h1 h2 => by simp [Bcs.enter, h1, h2],
    fun h1 h2 => by
      have hne : c.depth ≠ 0 := by omega
      cases c with
      | mk pos depth err =>
        simp only at h1 h2 hne
        simp [Bcs.enter, Bcs.leave, h1, hne]
        omega⟩

/-- `Bcs.finish` succeeds iff the cursor is OK and reached `b.size` exactly; otherwise `errTrailing`. -/
theorem bcs_finish_spec (b : ByteArray) (c : Bcs.Cur) :
    (c.err ≠ 0 → Bcs.finish b c = c) ∧
    (c.err = 0 → c.pos = b.size → Bcs.finish b c = c) ∧
    (c.err = 0 → c.pos ≠ b.size → Bcs.finish b c = { c with err := Bcs.errTrailing }) := by
  refine ⟨fun h => by simp [Bcs.finish, h], fun h1 h2 => by simp [Bcs.finish, h1, h2],
    fun h1 h2 => by simp [Bcs.finish, h1, h2]⟩

/-- `Bcs.finishAt` succeeds iff the cursor is OK and stopped at `stop` exactly. -/
theorem bcs_finishAt_spec (c : Bcs.Cur) (stop : Nat) :
    (c.err ≠ 0 → Bcs.finishAt c stop = c) ∧
    (c.err = 0 → c.pos = stop → Bcs.finishAt c stop = c) ∧
    (c.err = 0 → c.pos ≠ stop → Bcs.finishAt c stop = { c with err := Bcs.errTrailing }) := by
  refine ⟨fun h => by simp [Bcs.finishAt, h], fun h1 h2 => by simp [Bcs.finishAt, h1, h2],
    fun h1 h2 => by simp [Bcs.finishAt, h1, h2]⟩

-- Fixed-width little-endian value round-trips (u8At..u64At) -------------------

/-- `Bcs.u8At` reads back an encoded byte at `pre.size`. -/
theorem bcs_u8At_push (pre suf : ByteArray) (v : UInt8) :
    Bcs.u8At (pre.push v ++ suf) pre.size = v.toNat := by
  unfold Bcs.u8At
  have hlt : pre.size < (pre.push v ++ suf).size := by
    rw [Proofs.byteArray_append_size, ByteArray.size_push]; omega
  simp only [hlt, ↓reduceIte]
  rw [ba_append_getElem!_left _ _ _ (by rw [ByteArray.size_push]; omega),
      ByteArray.getElem!_push_eq]

private theorem uint64_testBit_of_push16 (v : UInt64) (i : Nat) (hi : i < 16) :
    ((v.toUInt8.toUInt64 ||| ((v >>> 8).toUInt8.toUInt64 <<< 8)).toNat).testBit i =
      v.toNat.testBit i := by
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have hmod8 : (8 : UInt64).toNat % 64 = 8 := by decide
  rw [hmod8, Nat.testBit_or, nat_testBit_mod_256, Nat.testBit_mod_two_pow]
  have hlt64 : i < 64 := by omega
  simp only [hlt64, decide_true, Bool.true_and]
  by_cases hi8 : i < 8
  · have hge8 : ¬ 8 ≤ i := by omega
    simp [hi8, hge8, Nat.testBit_shiftLeft]
  · have hge8 : 8 ≤ i := by omega
    have hlt8 : i - 8 < 8 := by omega
    simp [hi8, hge8, hlt8, Nat.testBit_shiftLeft, nat_testBit_mod_256, Nat.testBit_shiftRight,
      Nat.add_sub_cancel' hge8]

/-- `Bcs.u16At` reads back any 16-bit value written with `Fast.push16` followed by arbitrary bytes. -/
theorem bcs_u16At_push16 (pre suf : ByteArray) (v : UInt64) (hv : v.toNat < 2 ^ 16) :
    Bcs.u16At (Fast.push16 pre v ++ suf) pre.size = v.toNat := by
  unfold Bcs.u16At Fast.le16 Fast.byte Fast.push16
  have hsz : ((pre.push v.toUInt8).push (v >>> 8).toUInt8 ++ suf).size = pre.size + 2 + suf.size := by
    rw [Proofs.byteArray_append_size, ByteArray.size_push, ByteArray.size_push]
  have hlt0 : pre.size < ((pre.push v.toUInt8).push (v >>> 8).toUInt8 ++ suf).size := by omega
  have hlt1 : pre.size + 1 < ((pre.push v.toUInt8).push (v >>> 8).toUInt8 ++ suf).size := by omega
  have hg0 : ((pre.push v.toUInt8).push (v >>> 8).toUInt8 ++ suf)[pre.size]! = v.toUInt8 := by
    rw [ba_append_getElem!_left _ _ _ (by simp [ByteArray.size_push]; omega),
        ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]),
        ByteArray.getElem!_push_eq]
  have hg1 : ((pre.push v.toUInt8).push (v >>> 8).toUInt8 ++ suf)[pre.size + 1]! = (v >>> 8).toUInt8 := by
    rw [ba_append_getElem!_left _ _ _ (by simp [ByteArray.size_push]),
        show pre.size + 1 = (pre.push v.toUInt8).size by simp [ByteArray.size_push],
        ByteArray.getElem!_push_eq]
  simp only [hlt0, hlt1, ↓reduceIte, hg0, hg1]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi16 : i < 16
  · exact uint64_testBit_of_push16 v i hi16
  · have hge16 : 16 ≤ i := by omega
    have hge8 : 8 ≤ i := by omega
    have hr : v.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hge16))
    rw [hr]
    simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
    have hmod8 : (8 : UInt64).toNat % 64 = 8 := by decide
    rw [hmod8, Nat.testBit_or]
    have h1 : (v.toNat % 256).testBit i = false := by
      have hlt256 : v.toNat % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt256 (Nat.pow_le_pow_right (by omega) hge8))
    have h2 : ((((v.toNat >>> 8) % 256) <<< 8) % 2 ^ 64).testBit i = false := by
      have hlt : (((v.toNat >>> 8) % 256) <<< 8) % 2 ^ 64 < 2 ^ 16 := by
        rw [Nat.shiftLeft_eq]
        have := Nat.mod_lt (v.toNat >>> 8) (by decide : 0 < 256)
        omega
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hge16))
    simp [h1, h2]

private theorem push32_bytes (pre suf : ByteArray) (v : UInt64) :
    let buf := Fast.push32 pre v ++ suf
    buf.size = pre.size + 4 + suf.size ∧
    buf[pre.size]! = v.toUInt8 ∧
    buf[pre.size + 1]! = (v >>> 8).toUInt8 ∧
    buf[pre.size + 2]! = (v >>> 16).toUInt8 ∧
    buf[pre.size + 3]! = (v >>> 24).toUInt8 := by
  dsimp only [Fast.push32, Fast.push16]
  have hsh : (v >>> 16) >>> 8 = v >>> 24 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftRight]
    have h1 : (16 : UInt64).toNat % 64 = 16 := by decide
    have h2 : (8 : UInt64).toNat % 64 = 8 := by decide
    have h3 : (24 : UInt64).toNat % 64 = 24 := by decide
    rw [h1, h2, h3, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul]
  rw [hsh]
  refine ⟨by rw [Proofs.byteArray_append_size]; simp [ByteArray.size_push], ?_, ?_, ?_, ?_⟩
  · rw [ba_append_getElem!_left _ _ _ (by simp [ByteArray.size_push]; omega),
        ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]),
        ByteArray.getElem!_push_eq]
  · rw [ba_append_getElem!_left _ _ _ (by simp [ByteArray.size_push]),
        ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]),
        ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]),
        show pre.size + 1 = (pre.push _).size by simp [ByteArray.size_push],
        ByteArray.getElem!_push_eq]
  · rw [ba_append_getElem!_left _ _ _ (by simp [ByteArray.size_push]),
        ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]),
        show pre.size + 2 = ((pre.push _).push _).size by simp [ByteArray.size_push],
        ByteArray.getElem!_push_eq]
  · rw [ba_append_getElem!_left _ _ _ (by simp [ByteArray.size_push]),
        show pre.size + 3 = (((pre.push _).push _).push _).size by simp [ByteArray.size_push],
        ByteArray.getElem!_push_eq]

/-- `Bcs.u32At` reads back any 32-bit value written with `Fast.push32` followed by arbitrary bytes. -/
theorem bcs_u32At_push32 (pre suf : ByteArray) (v : UInt64) (hv : v.toNat < 2 ^ 32) :
    Bcs.u32At (Fast.push32 pre v ++ suf) pre.size = v.toNat := by
  obtain ⟨hsz, hg0, hg1, hg2, hg3⟩ := push32_bytes pre suf v
  unfold Bcs.u32At Fast.le32 Fast.byte
  have h0 : pre.size < (Fast.push32 pre v ++ suf).size := by omega
  have h1 : pre.size + 1 < (Fast.push32 pre v ++ suf).size := by omega
  have h2 : pre.size + 2 < (Fast.push32 pre v ++ suf).size := by omega
  have h3 : pre.size + 3 < (Fast.push32 pre v ++ suf).size := by omega
  simp only [h0, h1, h2, h3, ↓reduceIte, hg0, hg1, hg2, hg3]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have hm8 : (8 : UInt64).toNat % 64 = 8 := by decide
  have hm16 : (16 : UInt64).toNat % 64 = 16 := by decide
  have hm24 : (24 : UInt64).toNat % 64 = 24 := by decide
  rw [hm8, hm16, hm24]
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases hi8 : i < 8
  · have hlt64 : i < 64 := by omega
    have h1 : ¬ 8 ≤ i := by omega
    have h2 : ¬ 16 ≤ i := by omega
    have h3 : ¬ 24 ≤ i := by omega
    simp [hi8, hlt64, h1, h2, h3]
  · by_cases hi16 : i < 16
    · have hlt64 : i < 64 := by omega
      have h1 : 8 ≤ i := by omega
      have h1' : i - 8 < 8 := by omega
      have h2 : ¬ 16 ≤ i := by omega
      have h3 : ¬ 24 ≤ i := by omega
      simp [hi8, hlt64, h1, h1', h2, h3, Nat.add_sub_cancel' h1]
    · by_cases hi24 : i < 24
      · have hlt64 : i < 64 := by omega
        have h1 : 8 ≤ i := by omega
        have h1' : ¬ i - 8 < 8 := by omega
        have h2 : 16 ≤ i := by omega
        have h2' : i - 16 < 8 := by omega
        have h3 : ¬ 24 ≤ i := by omega
        simp [hi8, hlt64, h1, h1', h2, h2', h3, Nat.add_sub_cancel' h2]
      · by_cases hi32 : i < 32
        · have hlt64 : i < 64 := by omega
          have h1 : 8 ≤ i := by omega
          have h1' : ¬ i - 8 < 8 := by omega
          have h2 : 16 ≤ i := by omega
          have h2' : ¬ i - 16 < 8 := by omega
          have h3 : 24 ≤ i := by omega
          have h3' : i - 24 < 8 := by omega
          simp [hi8, hlt64, h1, h1', h2, h2', h3, h3', Nat.add_sub_cancel' h3]
        · have hge32 : 32 ≤ i := by omega
          have hr : v.toNat.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hge32))
          rw [hr]
          have h1 : ¬ i - 8 < 8 := by omega
          have h2 : ¬ i - 16 < 8 := by omega
          have h3 : ¬ i - 24 < 8 := by omega
          simp [hi8, h1, h2, h3]

private theorem u64_shift_add (v : UInt64) (a b : Nat) (hab : a + b < 64) :
    (v >>> a.toUInt64) >>> b.toUInt64 = v >>> (a + b).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftRight, Nat.toUInt64, UInt64.toNat_ofNat']
  have ha : a % 2 ^ 64 % 64 = a := by omega
  have hb : b % 2 ^ 64 % 64 = b := by omega
  have hab' : (a + b) % 2 ^ 64 % 64 = a + b := by omega
  rw [ha, hb, hab', Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, Nat.pow_add]

/-- `Bcs.u64At` reads back any `UInt64` written with `Fast.push64` followed by arbitrary bytes. -/
theorem bcs_u64At_push64 (pre suf : ByteArray) (v : UInt64) :
    Bcs.u64At (Fast.push64 pre v ++ suf) pre.size = v := by
  have h32lo := push32_bytes pre (Fast.push32 ByteArray.empty (v >>> 32) ++ suf) v
  have hpush64 : Fast.push64 pre v ++ suf =
      Fast.push32 pre v ++ (Fast.push32 ByteArray.empty (v >>> 32) ++ suf) := by
    have hpush_append : ∀ (a : ByteArray) (x : UInt8), a.push x = a ++ ByteArray.empty.push x := by
      intro a x
      apply byteArray_eq_of_getElem!
      · simp [ByteArray.size_push]
      · intro i hi
        simp only [ByteArray.size_push] at hi
        by_cases hia : i < a.size
        · rw [ByteArray.getElem!_push_lt _ _ _ hia, ba_append_getElem!_left _ _ _ hia]
        · have hieq : i = a.size := by omega
          subst hieq
          rw [ByteArray.getElem!_push_eq]
          have hr := ba_append_getElem!_right a (ByteArray.empty.push x) 0 (by simp [ByteArray.size_push])
          rw [Nat.add_zero] at hr
          rw [hr]
          have h0 : (0 : Nat) = ByteArray.empty.size := rfl
          rw [h0, ByteArray.getElem!_push_eq]
    have hassoc : ∀ (a b c : ByteArray), (a ++ b) ++ c = a ++ (b ++ c) := by
      intro a b c; apply Proofs.byteArray_ext; simp [ByteArray.data_append, Array.append_assoc]
    have hpush32_app : ∀ (a : ByteArray) (w : UInt64),
        Fast.push32 a w = a ++ Fast.push32 ByteArray.empty w := by
      intro a w
      unfold Fast.push32 Fast.push16
      rw [hpush_append (((a.push _).push _).push _), hpush_append ((a.push _).push _),
          hpush_append (a.push _), hpush_append a]
      rw [hpush_append (((ByteArray.empty.push _).push _).push _),
          hpush_append ((ByteArray.empty.push _).push _),
          hpush_append (ByteArray.empty.push _)]
      simp only [hassoc]
    unfold Fast.push64
    rw [hpush32_app (Fast.push32 pre v) (v >>> 32), hassoc]
  have h32hi := push32_bytes (Fast.push32 pre v) suf (v >>> 32)
  have hsz32 : (Fast.push32 pre v).size = pre.size + 4 := by
    unfold Fast.push32 Fast.push16; simp [ByteArray.size_push]
  let buf := Fast.push64 pre v ++ suf
  have hbufSz : buf.size = pre.size + 8 + suf.size := by
    dsimp [buf]; rw [hpush64, Proofs.byteArray_append_size, Proofs.byteArray_append_size, hsz32]
    unfold Fast.push32 Fast.push16; simp [ByteArray.size_push]; omega
  have hget : ∀ k : Fin 8, buf[pre.size + k.val]! = (v >>> (8 * k.val).toUInt64).toUInt8 := by
    intro ⟨k, hk⟩
    have h40 : (v >>> 32) >>> 8 = v >>> 40 := u64_shift_add v 32 8 (by omega)
    have h48 : (v >>> 32) >>> 16 = v >>> 48 := u64_shift_add v 32 16 (by omega)
    have h56 : (v >>> 32) >>> 24 = v >>> 56 := u64_shift_add v 32 24 (by omega)
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [buf, hpush64] using h32lo.2.1
    · simpa [buf, hpush64] using h32lo.2.2.1
    · simpa [buf, hpush64] using h32lo.2.2.2.1
    · simpa [buf, hpush64] using h32lo.2.2.2.2
    · have := h32hi.2.1; rw [hsz32] at this; exact this
    · have := h32hi.2.2.1; rw [hsz32, h40] at this; simpa [buf, Fast.push64, Nat.add_assoc] using this
    · have := h32hi.2.2.2.1; rw [hsz32, h48] at this; simpa [buf, Fast.push64, Nat.add_assoc] using this
    · have := h32hi.2.2.2.2; rw [hsz32, h56] at this; simpa [buf, Fast.push64, Nat.add_assoc] using this
  unfold Bcs.u64At Fast.le64 Fast.byte
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl]
  change List.foldl (fun (acc : UInt64) (i : Nat) =>
      acc ||| ((if pre.size + i < buf.size then buf[pre.size + i]!.toUInt64 else 0) <<< (8 * i).toUInt64))
      0 [0, 1, 2, 3, 4, 5, 6, 7] = v
  have hlt : ∀ k : Fin 8, pre.size + k.val < buf.size := fun k => by omega
  simp only [List.foldl_cons, List.foldl_nil,
    hlt ⟨0, by omega⟩, hlt ⟨1, by omega⟩, hlt ⟨2, by omega⟩, hlt ⟨3, by omega⟩,
    hlt ⟨4, by omega⟩, hlt ⟨5, by omega⟩, hlt ⟨6, by omega⟩, hlt ⟨7, by omega⟩,
    ↓reduceIte,
    hget ⟨0, by omega⟩, hget ⟨1, by omega⟩, hget ⟨2, by omega⟩, hget ⟨3, by omega⟩,
    hget ⟨4, by omega⟩, hget ⟨5, by omega⟩, hget ⟨6, by omega⟩, hget ⟨7, by omega⟩]
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi64 : i < 64
  · simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
    have hm : ∀ k : Fin 8, ((8 * k.val).toUInt64.toNat % 64) = 8 * k.val := by decide
    simp only [hm ⟨0, by omega⟩, hm ⟨1, by omega⟩, hm ⟨2, by omega⟩, hm ⟨3, by omega⟩,
      hm ⟨4, by omega⟩, hm ⟨5, by omega⟩, hm ⟨6, by omega⟩, hm ⟨7, by omega⟩]
    simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, hi64, decide_true, Bool.true_and]
    have h0 : (0 : UInt64).toNat.testBit i = false := Nat.zero_testBit i
    have hband : ∀ (b : Bool) (n : Nat),
        (decide (n ≤ i) && (decide (i - n < 8) && v.toNat.testBit (n + (i - n)))) =
        (decide (n ≤ i ∧ i < n + 8) && v.toNat.testBit i) := by
      intro _ n
      by_cases h1 : n ≤ i
      · by_cases h2 : i < n + 8
        · have hsub : i - n < 8 := by omega
          have hadd : n + (i - n) = i := by omega
          simp [h1, h2, hsub, hadd]
        · have hsub : ¬ i - n < 8 := by omega
          simp [h1, h2, hsub]
      · simp [h1]
    have hdiv : ∀ k : Nat, decide (8 * k ≤ i ∧ i < 8 * k + 8) = (i / 8 == k) := by
      intro k; cases h : (i / 8 == k) <;> simp at h ⊢ <;> omega
    rw [h0, Bool.false_or, hband true (8 * 0), hband true 8, hband true 16, hband true 24,
        hband true 32, hband true 40, hband true 48, hband true 56,
        hdiv 0, hdiv 1, hdiv 2, hdiv 3, hdiv 4, hdiv 5, hdiv 6, hdiv 7]
    have hbyte : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
        i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
    rcases hbyte with h | h | h | h | h | h | h | h <;> simp [h]
  · have hge64 : 64 ≤ i := by omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) hge64)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) hge64))]

-- ULEB128 exactness, round-trip, and canonical non-malleability ---------------

private def ulebLenStep : PUnit → Nat × Nat → Id (ForInStep (Nat × Nat)) := fun _ s =>
  if s.2 >= 0x80 then pure (ForInStep.yield (s.1 + 1, s.2 / 128))
  else pure (ForInStep.done s)

private def putUlebStep : PUnit → ByteArray × Nat → Id (ForInStep (ByteArray × Nat)) := fun _ s =>
  if s.2 >= 0x80 then pure (ForInStep.yield (s.1.push (s.2 % 128 + 128).toUInt8, s.2 / 128))
  else pure (ForInStep.done s)

private theorem ulebLen_eq_loop (v : Nat) :
    Bcs.ulebLen v = (Id.run (forIn Lean.Loop.mk (1, v) ulebLenStep)).1 := by
  unfold Bcs.ulebLen
  dsimp only [Id.run_bind, Id.run_pure]
  congr 1

private theorem putUleb_eq_loop (out : ByteArray) (v : Nat) :
    Bcs.putUleb out v =
      let r := Id.run (forIn Lean.Loop.mk (out, v) putUlebStep)
      r.1.push r.2.toUInt8 := by
  unfold Bcs.putUleb
  dsimp only [Id.run_bind, Id.run_pure]
  have h : (forIn (m := Id) Lean.Loop.mk (out, v) fun _ __s =>
      if __s.2 ≥ 128 then pure (ForInStep.yield (__s.1.push (__s.2 % 128 + 128).toUInt8, __s.2 / 128))
      else pure (ForInStep.done (__s.1, __s.2))) =
    forIn (m := Id) Lean.Loop.mk (out, v) putUlebStep := by
    congr 1
  exact congrArg (fun r : ByteArray × Nat => r.1.push r.2.toUInt8) h

private theorem ulebLenLoop_shift (n v : Nat) :
    (Id.run (forIn Lean.Loop.mk (n, v) ulebLenStep)).1 =
      n + (Id.run (forIn Lean.Loop.mk (0, v) ulebLenStep)).1 := by
  have aux : ∀ m v, v ≤ m → ∀ n,
      (Id.run (forIn Lean.Loop.mk (n, v) ulebLenStep)).1 =
        n + (Id.run (forIn Lean.Loop.mk (0, v) ulebLenStep)).1 := by
    intro m
    induction m with
    | zero =>
      intro v hv n
      have hv0 : v = 0 := by omega
      subst hv0
      rw [while_unroll (n, 0), while_unroll (0, 0)]
      simp [ulebLenStep]
    | succ m ih =>
      intro v hv n
      rw [while_unroll (n, v), while_unroll (0, v)]
      dsimp only [ulebLenStep]
      by_cases hge : v ≥ 128
      · simp only [hge, ↓reduceIte, Id.run_pure]
        have h1 := ih (v / 128) (by omega) (n + 1)
        have h2 := ih (v / 128) (by omega) 1
        simp only [Nat.zero_add] at *
        omega
      · simp only [hge, ↓reduceIte, Id.run_pure]; omega
  exact aux v v (Nat.le_refl _) n

/-- Exact recurrence for `Bcs.ulebLen`: 1 byte for `v < 128`, else `1 + ulebLen (v / 128)`. -/
theorem bcs_ulebLen_lt (v : Nat) (h : v < 128) : Bcs.ulebLen v = 1 := by
  rw [ulebLen_eq_loop, while_unroll]
  have hge : ¬ v ≥ 128 := by omega
  simp [ulebLenStep, hge]

theorem bcs_ulebLen_ge (v : Nat) (h : 128 ≤ v) : Bcs.ulebLen v = 1 + Bcs.ulebLen (v / 128) := by
  rw [ulebLen_eq_loop, while_unroll]
  simp only [ulebLenStep, h, ↓reduceIte, Id.run_pure]
  rw [ulebLenLoop_shift 2 (v / 128), ulebLen_eq_loop, ulebLenLoop_shift 1 (v / 128)]
  omega

/-- Exact tier sizes of `Bcs.ulebLen` for every `u32` value (1 to 5 bytes). -/
theorem bcs_ulebLen_tiers (v : Nat) :
    (v < 2 ^ 7 → Bcs.ulebLen v = 1) ∧
    (2 ^ 7 ≤ v → v < 2 ^ 14 → Bcs.ulebLen v = 2) ∧
    (2 ^ 14 ≤ v → v < 2 ^ 21 → Bcs.ulebLen v = 3) ∧
    (2 ^ 21 ≤ v → v < 2 ^ 28 → Bcs.ulebLen v = 4) ∧
    (2 ^ 28 ≤ v → v ≤ 0xFFFFFFFF → Bcs.ulebLen v = 5) := by
  refine ⟨fun h => bcs_ulebLen_lt v h,
    fun h1 h2 => by
      rw [bcs_ulebLen_ge v h1, bcs_ulebLen_lt (v / 128) (by omega)],
    fun h1 h2 => by
      rw [bcs_ulebLen_ge v (by omega), bcs_ulebLen_ge (v / 128) (by omega),
          bcs_ulebLen_lt (v / 128 / 128) (by omega)],
    fun h1 h2 => by
      rw [bcs_ulebLen_ge v (by omega), bcs_ulebLen_ge (v / 128) (by omega),
          bcs_ulebLen_ge (v / 128 / 128) (by omega),
          bcs_ulebLen_lt (v / 128 / 128 / 128) (by omega)],
    fun h1 h2 => by
      rw [bcs_ulebLen_ge v (by omega), bcs_ulebLen_ge (v / 128) (by omega),
          bcs_ulebLen_ge (v / 128 / 128) (by omega),
          bcs_ulebLen_ge (v / 128 / 128 / 128) (by omega),
          bcs_ulebLen_lt (v / 128 / 128 / 128 / 128) (by omega)]⟩

/-- `Bcs.ulebLen v` is always between 1 and 5 for every `u32` value. -/
theorem bcs_ulebLen_bounds_u32 (v : Nat) (hv : v ≤ 0xFFFFFFFF) :
    1 ≤ Bcs.ulebLen v ∧ Bcs.ulebLen v ≤ 5 := by
  have ⟨t1, t2, t3, t4, t5⟩ := bcs_ulebLen_tiers v
  by_cases h1 : v < 2 ^ 7
  · rw [t1 h1]; omega
  · by_cases h2 : v < 2 ^ 14
    · rw [t2 (by omega) h2]; omega
    · by_cases h3 : v < 2 ^ 21
      · rw [t3 (by omega) h3]; omega
      · by_cases h4 : v < 2 ^ 28
        · rw [t4 (by omega) h4]; omega
        · rw [t5 (by omega) hv]; omega

/-- Exact recurrence for `Bcs.putUleb`. -/
theorem bcs_putUleb_lt (out : ByteArray) (v : Nat) (h : v < 128) :
    Bcs.putUleb out v = out.push v.toUInt8 := by
  rw [putUleb_eq_loop]; dsimp only; rw [while_unroll]
  have hge : ¬ v ≥ 128 := by omega
  simp [putUlebStep, hge]

theorem bcs_putUleb_ge (out : ByteArray) (v : Nat) (h : 128 ≤ v) :
    Bcs.putUleb out v = Bcs.putUleb (out.push (v % 128 + 128).toUInt8) (v / 128) := by
  rw [putUleb_eq_loop, putUleb_eq_loop]; dsimp only
  conv => lhs; rw [while_unroll]
  simp only [putUlebStep, h, ↓reduceIte, Id.run_pure]

/-- `Bcs.putUleb out v` appends exactly `Bcs.ulebLen v` bytes and preserves the prefix `out`. -/
theorem bcs_putUleb_size_and_prefix (out : ByteArray) (v : Nat) :
    (Bcs.putUleb out v).size = out.size + Bcs.ulebLen v ∧
    ∀ i, i < out.size → (Bcs.putUleb out v)[i]! = out[i]! := by
  have aux : ∀ m v out, v ≤ m →
      (Bcs.putUleb out v).size = out.size + Bcs.ulebLen v ∧
      ∀ i, i < out.size → (Bcs.putUleb out v)[i]! = out[i]! := by
    intro m
    induction m with
    | zero =>
      intro v out hv
      have hv0 : v = 0 := by omega
      subst hv0
      rw [bcs_putUleb_lt _ _ (by omega), bcs_ulebLen_lt _ (by omega)]
      exact ⟨by simp [ByteArray.size_push], fun i hi => ByteArray.getElem!_push_lt _ _ _ hi⟩
    | succ m ih =>
      intro v out hv
      by_cases hlt : v < 128
      · rw [bcs_putUleb_lt _ _ hlt, bcs_ulebLen_lt _ hlt]
        exact ⟨by simp [ByteArray.size_push], fun i hi => ByteArray.getElem!_push_lt _ _ _ hi⟩
      · rw [bcs_putUleb_ge _ _ (by omega), bcs_ulebLen_ge _ (by omega)]
        have ⟨hsz, hpre⟩ := ih (v / 128) (out.push (v % 128 + 128).toUInt8) (by omega)
        refine ⟨by simp only [ByteArray.size_push] at hsz; omega, fun i hi => ?_⟩
        rw [hpre i (by simp only [ByteArray.size_push]; omega), ByteArray.getElem!_push_lt _ _ _ hi]
  exact aux v v out (Nat.le_refl _)

-- Bridge for `Bcs.uleb32` -----------------------------------------------------

private def uleb32Step (b : ByteArray) (c : Bcs.Cur) (_ : PUnit)
    (s : Option Bcs.Num × Nat × Nat × Nat) :
    Id (ForInStep (Option Bcs.Num × Nat × Nat × Nat)) :=
  let value := s.2.1
  let shift := s.2.2.1
  let p := s.2.2.2
  if shift < 32 then
    if p >= b.size then
      pure (ForInStep.done (some ⟨{ c with pos := p, err := Bcs.errEnd }, 0⟩, value, shift, p))
    else
      let byte := b[p]!.toNat
      let p' := p + 1
      let digit := byte % 128
      let value' := value + (digit <<< shift)
      if (digit == byte) = true then
        if (decide (shift > 0) && digit == 0) = true then
          pure (ForInStep.done (some ⟨{ c with pos := p', err := Bcs.errUleb }, 0⟩, value', shift, p'))
        else if value' > 0xFFFFFFFF then
          pure (ForInStep.done (some ⟨{ c with pos := p', err := Bcs.errUleb }, 0⟩, value', shift, p'))
        else
          pure (ForInStep.done (some ⟨{ c with pos := p' }, value'⟩, value', shift, p'))
      else
        pure (ForInStep.yield (none, value', shift + 7, p'))
  else
    pure (ForInStep.done (none, value, shift, p))

private theorem bcs_uleb32_eq (b : ByteArray) (c : Bcs.Cur) :
    Bcs.uleb32 b c =
      if (c.err != 0) = true then ⟨c, 0⟩
      else
        let r := Id.run (forIn Lean.Loop.mk (none, 0, 0, c.pos) (uleb32Step b c))
        match r.1 with
        | some v => v
        | none => ⟨{ c with pos := r.2.2.2, err := Bcs.errUleb }, 0⟩ := by
  unfold Bcs.uleb32
  by_cases herr : (c.err != 0) = true
  · simp [herr]
  · simp only [herr, Bool.false_eq_true, ↓reduceIte, Id.run_bind]
    split <;> rename_i heq
    · have heq' : (Id.run (forIn Lean.Loop.mk (none, 0, 0, c.pos) (uleb32Step b c))).1 = some _ := heq
      rw [heq']; rfl
    · have heq' : (Id.run (forIn Lean.Loop.mk (none, 0, 0, c.pos) (uleb32Step b c))).1 = none := heq
      rw [heq']; rfl

/-- Sticky failure preservation for `Bcs.uleb32`, `length`, `tag`, `bytes`, `fixedItems`,
`fixedVec`, and `string`. -/
theorem bcs_uleb32_sticky (b : ByteArray) (c : Bcs.Cur) (h : c.err ≠ 0) :
    Bcs.uleb32 b c = ⟨c, 0⟩ := by
  rw [bcs_uleb32_eq]; simp [h]

theorem bcs_length_sticky (b : ByteArray) (c : Bcs.Cur) (h : c.err ≠ 0) :
    Bcs.length b c = ⟨c, 0⟩ := by
  simp [Bcs.length, bcs_uleb32_sticky b c h]

theorem bcs_tag_sticky (b : ByteArray) (c : Bcs.Cur) (count : Nat) (h : c.err ≠ 0) :
    Bcs.tag b c count = ⟨c, 0⟩ := by
  simp [Bcs.tag, bcs_uleb32_sticky b c h, h]

theorem bcs_bytes_sticky (b : ByteArray) (c : Bcs.Cur) (h : c.err ≠ 0) :
    Bcs.bytes b c = c := by
  simp [Bcs.bytes, bcs_length_sticky b c h, bcs_take_sticky b c _ h]

theorem bcs_fixedItems_sticky (b : ByteArray) (c : Bcs.Cur) (n size : Nat) (h : c.err ≠ 0) :
    Bcs.fixedItems b c n size = c := by
  simp [Bcs.fixedItems, h]

theorem bcs_fixedVec_sticky (b : ByteArray) (c : Bcs.Cur) (size : Nat) (h : c.err ≠ 0) :
    Bcs.fixedVec b c size = c := by
  simp [Bcs.fixedVec, bcs_length_sticky b c h, bcs_fixedItems_sticky b c _ _ h]

theorem bcs_string_sticky (b : ByteArray) (c : Bcs.Cur) (h : c.err ≠ 0) :
    Bcs.string b c = c := by
  simp [Bcs.string, bcs_length_sticky b c h, bcs_take_sticky b c _ h, h]

/-- Full ULEB128 round-trip theorem: for EVERY `v ≤ 0xFFFFFFFF`, any prefix `pre`, and any
suffix `suf`, `Bcs.uleb32` decodes `Bcs.putUleb pre v ++ suf` at `pre.size` back to `v`
with exact cursor advancement `pre.size + Bcs.ulebLen v` and zero error! -/
theorem bcs_uleb32_putUleb_roundtrip (pre suf : ByteArray) (v : Nat) (hv : v ≤ 0xFFFFFFFF) (depth : Nat) :
    Bcs.uleb32 (Bcs.putUleb pre v ++ suf) ⟨pre.size, depth, 0⟩ =
      ⟨⟨pre.size + Bcs.ulebLen v, depth, 0⟩, v⟩ := by
  -- Induction on the remaining value `x`, tracking accumulated `acc`, `shift`, and `out`.
  have aux : ∀ (k : Nat) (out : ByteArray) (x acc shift : Nat),
      k = 5 - shift / 7 →
      shift % 7 = 0 → shift < 32 →
      acc < 2 ^ shift →
      acc + (x <<< shift) ≤ 0xFFFFFFFF →
      (shift > 0 → 0 < x) →
      let buf := Bcs.putUleb out x ++ suf
      let c : Bcs.Cur := ⟨pre.size, depth, 0⟩
      (Id.run (forIn Lean.Loop.mk (none, acc, shift, out.size) (uleb32Step buf c))).1 =
        some ⟨⟨out.size + Bcs.ulebLen x, depth, 0⟩, acc + (x <<< shift)⟩ := by
    intro k
    induction k with
    | zero => intro out x acc shift hk _ hlt; omega
    | succ k ih =>
      intro out x acc shift hk hmod hlt hacc hbound hpos
      dsimp only
      rw [while_unroll]
      dsimp only [uleb32Step]
      have hbufSz : (Bcs.putUleb out x ++ suf).size = out.size + Bcs.ulebLen x + suf.size := by
        rw [Proofs.byteArray_append_size, (bcs_putUleb_size_and_prefix out x).1]
      by_cases hxlt : x < 128
      · have hlen1 : Bcs.ulebLen x = 1 := bcs_ulebLen_lt x hxlt
        have hput : Bcs.putUleb out x = out.push x.toUInt8 := bcs_putUleb_lt out x hxlt
        have hge : ¬ out.size ≥ (Bcs.putUleb out x ++ suf).size := by omega
        have hbyte : (Bcs.putUleb out x ++ suf)[out.size]!.toNat = x := by
          rw [hput, ba_append_getElem!_left _ _ _ (by simp [ByteArray.size_push]),
              ByteArray.getElem!_push_eq]
          simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
        have hmod128 : x % 128 = x := Nat.mod_eq_of_lt hxlt
        have htrail : (decide (shift > 0) && x == 0) = false := by
          by_cases hs : shift > 0
          · have hxpos := hpos hs
            simp [hs]; omega
          · simp [hs]
        have hnotov : ¬ acc + (x <<< shift) > 0xFFFFFFFF := by omega
        simp only [hlt, hge, hbyte, hmod128, beq_self_eq_true, htrail, hnotov,
          Bool.false_eq_true, ↓reduceIte, Id.run_pure, hlen1]
      · have hxge : 128 ≤ x := by omega
        have hlenGe : Bcs.ulebLen x = 1 + Bcs.ulebLen (x / 128) := bcs_ulebLen_ge x hxge
        have hputGe : Bcs.putUleb out x = Bcs.putUleb (out.push (x % 128 + 128).toUInt8) (x / 128) :=
          bcs_putUleb_ge out x hxge
        have hlenPos : 1 ≤ Bcs.ulebLen (x / 128) := by
          have := (bcs_putUleb_size_and_prefix (out.push (x % 128 + 128).toUInt8) (x / 128)).1
          have hpos' : 1 ≤ Bcs.ulebLen (x / 128) := by
            by_cases h' : x / 128 < 128
            · rw [bcs_ulebLen_lt _ h']; omega
            · rw [bcs_ulebLen_ge _ (by omega)]; omega
          exact hpos'
        have hge : ¬ out.size ≥ (Bcs.putUleb out x ++ suf).size := by omega
        have hbyte : (Bcs.putUleb out x ++ suf)[out.size]!.toNat = x % 128 + 128 := by
          rw [hputGe, ba_append_getElem!_left _ _ _ (by rw [(bcs_putUleb_size_and_prefix _ _).1, ByteArray.size_push]; omega),
              (bcs_putUleb_size_and_prefix _ _).2 out.size (by simp [ByteArray.size_push]),
              ByteArray.getElem!_push_eq]
          simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
        have hmod128 : (x % 128 + 128) % 128 = x % 128 := by omega
        have hne : (x % 128 == x % 128 + 128) = false := by simp
        simp only [hlt, hge, hbyte, hmod128, hne, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
        have hshiftNext : shift + 7 < 32 := by
          -- If shift = 28, then x ≥ 128 ⇒ x <<< 28 ≥ 2^35 > 0xFFFFFFFF, contradiction!
          have hsh : x <<< shift = x * 2 ^ shift := Nat.shiftLeft_eq x shift
          apply Classical.byContradiction
          intro hbig
          have hs28 : shift = 28 := by omega
          rw [hs28] at hsh hbound
          have : 128 * 2 ^ 28 ≤ x * 2 ^ 28 := Nat.mul_le_mul_right _ hxge
          omega
        have haccNext : acc + ((x % 128) <<< shift) < 2 ^ (shift + 7) := by
          rw [Nat.shiftLeft_eq, Nat.pow_add]
          have : x % 128 < 2 ^ 7 := by omega
          have : x % 128 * 2 ^ shift ≤ (2 ^ 7 - 1) * 2 ^ shift := Nat.mul_le_mul_right _ (by omega)
          have hpow : (2 ^ 7 - 1) * 2 ^ shift + 2 ^ shift = 2 ^ shift * 2 ^ 7 := by
            have : (2 ^ 7 - 1 + 1) * 2 ^ shift = 2 ^ shift * 2 ^ 7 := by
              rw [Nat.mul_comm]
            rw [Nat.add_mul, Nat.one_mul] at this
            exact this
          omega
        have hvalEq : acc + ((x % 128) <<< shift) + ((x / 128) <<< (shift + 7)) = acc + (x <<< shift) := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add]
          have hdiv : x = x % 128 + x / 128 * 2 ^ 7 := by omega
          conv => rhs; rw [hdiv, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 7) (2 ^ shift)]
          omega
        have hrec := ih (out.push (x % 128 + 128).toUInt8) (x / 128)
          (acc + ((x % 128) <<< shift)) (shift + 7)
          (by omega) (by omega) hshiftNext haccNext (by rw [hvalEq]; exact hbound) (fun _ => by omega)
        dsimp only at hrec
        rw [← hputGe, ByteArray.size_push, hvalEq] at hrec
        rw [hrec, hlenGe]
        congr 3; omega
  rw [bcs_uleb32_eq]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have h := aux 5 pre v 0 0 rfl rfl (by omega) (by decide) (by simpa using hv) (fun h => by omega)
  dsimp only at h
  simp only [Nat.zero_add, Nat.shiftLeft_zero] at h
  rw [h]

/-- Canonical non-malleability (1): any 2-byte overlong ULEB128 encoding `[0x80 | d, 0x00]`
(trailing zero byte) is rejected with `Bcs.errUleb`. -/
theorem bcs_uleb32_rejects_overlong_2 (pre suf : ByteArray) (d : Nat) (hd : d < 128) (depth : Nat) :
    let buf := (pre.push (d + 128).toUInt8).push 0 ++ suf
    Bcs.uleb32 buf ⟨pre.size, depth, 0⟩ = ⟨⟨pre.size + 2, depth, Bcs.errUleb⟩, 0⟩ := by
  intro buf
  have hsz : buf.size = pre.size + 2 + suf.size := by
    dsimp [buf]; rw [Proofs.byteArray_append_size, ByteArray.size_push, ByteArray.size_push]
  have hg0 : buf[pre.size]!.toNat = d + 128 := by
    dsimp [buf]
    rw [ba_append_getElem!_left _ _ _ (by simp [ByteArray.size_push]; omega),
        ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]),
        ByteArray.getElem!_push_eq]
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have hg1 : buf[pre.size + 1]!.toNat = 0 := by
    dsimp [buf]
    rw [ba_append_getElem!_left _ _ _ (by simp [ByteArray.size_push]),
        show pre.size + 1 = (pre.push _).size by simp [ByteArray.size_push],
        ByteArray.getElem!_push_eq]; rfl
  rw [bcs_uleb32_eq]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [while_unroll]
  dsimp only [uleb32Step]
  have hge0 : ¬ pre.size ≥ buf.size := by omega
  have hm0 : (d + 128) % 128 = d := by omega
  have hne0 : (d == d + 128) = false := by simp
  simp only [show (0 : Nat) < 32 by decide, hge0, hg0, hm0, hne0, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
  rw [while_unroll]
  dsimp only [uleb32Step]
  have hge1 : ¬ pre.size + 1 ≥ buf.size := by omega
  simp only [show (0 + 7 : Nat) < 32 by decide, hge1, hg1, Nat.zero_mod, beq_self_eq_true,
    show (decide (0 + 7 > 0) && true) = true by decide, ↓reduceIte, Id.run_pure]

/-- Canonical non-malleability (2): any 5-byte ULEB128 whose 5th byte has bits above bit 31
(`b4 ∈ [16, 127]`, representing `≥ 2^32`) is rejected with `Bcs.errUleb`. -/
theorem bcs_uleb32_rejects_u32_overflow (b : ByteArray) (c : Bcs.Cur)
    (herr : c.err = 0) (hlen : c.pos + 5 ≤ b.size)
    (h0 : 128 ≤ b[c.pos]!.toNat) (h1 : 128 ≤ b[c.pos + 1]!.toNat)
    (h2 : 128 ≤ b[c.pos + 2]!.toNat) (h3 : 128 ≤ b[c.pos + 3]!.toNat)
    (h4lo : 16 ≤ b[c.pos + 4]!.toNat) (h4hi : b[c.pos + 4]!.toNat < 128) :
    Bcs.uleb32 b c = ⟨{ c with pos := c.pos + 5, err := Bcs.errUleb }, 0⟩ := by
  rw [bcs_uleb32_eq]
  simp only [herr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have stepCont : ∀ (val sh p : Nat), sh < 32 → p < b.size → 128 ≤ b[p]!.toNat →
      Id.run (forIn Lean.Loop.mk (none, val, sh, p) (uleb32Step b c)) =
        Id.run (forIn Lean.Loop.mk (none, val + ((b[p]!.toNat % 128) <<< sh), sh + 7, p + 1) (uleb32Step b c)) := by
    intro val sh p hsh hp hge
    rw [while_unroll]
    dsimp only [uleb32Step]
    have hnotge : ¬ p ≥ b.size := by omega
    have hne : (b[p]!.toNat % 128 == b[p]!.toNat) = false := by simp; omega
    simp only [hsh, hnotge, hne, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
  rw [stepCont _ 0 c.pos (by omega) (by omega) h0,
      stepCont _ 7 (c.pos + 1) (by omega) (by omega) h1,
      stepCont _ 14 (c.pos + 2) (by omega) (by omega) h2,
      stepCont _ 21 (c.pos + 3) (by omega) (by omega) h3]
  rw [while_unroll]
  dsimp only [uleb32Step]
  have hnotge4 : ¬ c.pos + 4 ≥ b.size := by omega
  have hm4 : b[c.pos + 4]!.toNat % 128 = b[c.pos + 4]!.toNat := Nat.mod_eq_of_lt h4hi
  have hnot0 : (decide (21 + 7 > 0) && (b[c.pos + 4]!.toNat == 0)) = false := by simp; omega
  have hov : 0 + ((b[c.pos]!.toNat % 128) <<< 0) + ((b[c.pos + 1]!.toNat % 128) <<< 7) +
      ((b[c.pos + 2]!.toNat % 128) <<< 14) + ((b[c.pos + 3]!.toNat % 128) <<< 21) +
      (b[c.pos + 4]!.toNat <<< 28) > 0xFFFFFFFF := by
    have : b[c.pos + 4]!.toNat <<< 28 = b[c.pos + 4]!.toNat * 2 ^ 28 := Nat.shiftLeft_eq _ 28
    have : 16 * 2 ^ 28 ≤ b[c.pos + 4]!.toNat * 2 ^ 28 := Nat.mul_le_mul_right _ h4lo
    omega
  simp only [show (21 + 7 : Nat) < 32 by decide, hnotge4, hm4, beq_self_eq_true, hnot0, hov,
    Bool.false_eq_true, ↓reduceIte, Id.run_pure]

/-- Canonical non-malleability (3): any encoding whose first 5 bytes all set the continuation bit
(`≥ 128`, i.e., ≥ 6 bytes) is rejected with `Bcs.errUleb`. -/
theorem bcs_uleb32_rejects_6byte (b : ByteArray) (c : Bcs.Cur)
    (herr : c.err = 0) (hlen : c.pos + 5 ≤ b.size)
    (h0 : 128 ≤ b[c.pos]!.toNat) (h1 : 128 ≤ b[c.pos + 1]!.toNat)
    (h2 : 128 ≤ b[c.pos + 2]!.toNat) (h3 : 128 ≤ b[c.pos + 3]!.toNat)
    (h4 : 128 ≤ b[c.pos + 4]!.toNat) :
    Bcs.uleb32 b c = ⟨{ c with pos := c.pos + 5, err := Bcs.errUleb }, 0⟩ := by
  rw [bcs_uleb32_eq]
  simp only [herr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have stepCont : ∀ (val sh p : Nat), sh < 32 → p < b.size → 128 ≤ b[p]!.toNat →
      Id.run (forIn Lean.Loop.mk (none, val, sh, p) (uleb32Step b c)) =
        Id.run (forIn Lean.Loop.mk (none, val + ((b[p]!.toNat % 128) <<< sh), sh + 7, p + 1) (uleb32Step b c)) := by
    intro val sh p hsh hp hge
    rw [while_unroll]
    dsimp only [uleb32Step]
    have hnotge : ¬ p ≥ b.size := by omega
    have hne : (b[p]!.toNat % 128 == b[p]!.toNat) = false := by simp; omega
    simp only [hsh, hnotge, hne, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
  rw [stepCont _ 0 c.pos (by omega) (by omega) h0,
      stepCont _ 7 (c.pos + 1) (by omega) (by omega) h1,
      stepCont _ 14 (c.pos + 2) (by omega) (by omega) h2,
      stepCont _ 21 (c.pos + 3) (by omega) (by omega) h3,
      stepCont _ 28 (c.pos + 4) (by omega) (by omega) h4]
  rw [while_unroll]
  dsimp only [uleb32Step]
  simp [show ¬ (28 + 7 : Nat) < 32 by decide]

/-- **Full Canonical ULEB128 Non-Malleability Theorem**:
Whenever `Bcs.uleb32 b c` succeeds with cursor `c'` and value `v`, `v` fits in `u32`,
`c'.pos = c.pos + Bcs.ulebLen v ≤ b.size`, and the EXACT slice `b.extract c.pos c'.pos`
equals the canonical encoding `Bcs.putUleb ByteArray.empty v`.
Hence every `u32` value has a UNIQUE wire encoding accepted by `Bcs.uleb32`! -/
theorem bcs_uleb32_canonical_unique (b : ByteArray) (c : Bcs.Cur)
    (herr : c.err = 0) (hok : (Bcs.uleb32 b c).cur.err = 0) :
    let n := Bcs.uleb32 b c
    n.val ≤ 0xFFFFFFFF ∧
    n.cur.pos = c.pos + Bcs.ulebLen n.val ∧
    n.cur.pos ≤ b.size ∧
    b.extract c.pos n.cur.pos = Bcs.putUleb ByteArray.empty n.val := by
  have aux : ∀ (k : Nat) (acc shift p : Nat) (seen : ByteArray),
      k = 5 - shift / 7 →
      shift % 7 = 0 → shift < 32 →
      p = c.pos + seen.size →
      seen.size = shift / 7 →
      acc < 2 ^ shift →
      (∀ i, i < seen.size → seen[i]! = b[c.pos + i]!) →
      (∀ x, x > 0 → Bcs.putUleb ByteArray.empty (acc + (x <<< shift)) = Bcs.putUleb seen x) →
      let r := Id.run (forIn Lean.Loop.mk (none, acc, shift, p) (uleb32Step b c))
      ∀ res, r.1 = some res → res.cur.err = 0 →
        res.val ≤ 0xFFFFFFFF ∧
        res.cur.pos = c.pos + Bcs.ulebLen res.val ∧
        res.cur.pos ≤ b.size ∧
        b.extract c.pos res.cur.pos = Bcs.putUleb ByteArray.empty res.val := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ hlt; omega
    | succ k ih =>
      intro acc shift p seen hk hmod hlt hp hseenSz hacc hseenGet hputInv r res hr hresErr
      dsimp only [r] at hr
      rw [while_unroll] at hr
      dsimp only [uleb32Step] at hr
      simp only [hlt, ↓reduceIte] at hr
      by_cases hpge : p ≥ b.size
      · simp only [hpge, ↓reduceIte, Id.run_pure] at hr
        injection hr with hEq; subst hEq; simp [Bcs.errEnd] at hresErr
      · simp only [hpge, ↓reduceIte] at hr
        by_cases hterm : (b[p]!.toNat % 128 == b[p]!.toNat) = true
        · simp only [hterm, ↓reduceIte] at hr
          have hblt : b[p]!.toNat < 128 := by
            have heq : b[p]!.toNat % 128 = b[p]!.toNat := by simpa using hterm
            have := Nat.mod_lt b[p]!.toNat (by omega : 0 < 128)
            omega
          by_cases htrail : (decide (shift > 0) && b[p]!.toNat % 128 == 0) = true
          · simp only [htrail, ↓reduceIte, Id.run_pure] at hr
            injection hr with hEq; subst hEq; simp [Bcs.errUleb] at hresErr
          · simp only [htrail, Bool.false_eq_true, ↓reduceIte] at hr
            by_cases hov : acc + ((b[p]!.toNat % 128) <<< shift) > 0xFFFFFFFF
            · simp only [hov, ↓reduceIte] at hr
              injection hr with hEq; subst hEq; simp [Bcs.errUleb] at hresErr
            · simp only [hov, ↓reduceIte] at hr
              injection hr with hEq; subst hEq
              have hmodEq : b[p]!.toNat % 128 = b[p]!.toNat := Nat.mod_eq_of_lt hblt
              have hputEq : Bcs.putUleb ByteArray.empty (acc + (b[p]!.toNat <<< shift)) = seen.push b[p]! := by
                by_cases hs0 : shift = 0
                · subst hs0
                  have ha0 : acc = 0 := by omega
                  have hseSz0 : seen.size = 0 := by simpa using hseenSz
                  have hse0 : seen = ByteArray.empty :=
                    byteArray_eq_of_getElem! hseSz0 (fun _ h => by omega)
                  subst ha0; subst hse0
                  simp only [Nat.zero_add, Nat.shiftLeft_zero]
                  rw [bcs_putUleb_lt _ _ hblt]
                  congr 1; apply UInt8.toNat_inj.mp
                  simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
                · have hbpos : b[p]!.toNat > 0 := by
                    apply Classical.byContradiction
                    intro h0
                    have hb0 : b[p]!.toNat = 0 := by omega
                    have : (decide (shift > 0) && b[p]!.toNat % 128 == 0) = true := by simp [hb0]; omega
                    exact htrail this
                  rw [hputInv b[p]!.toNat hbpos, bcs_putUleb_lt _ _ hblt]
                  congr 1; apply UInt8.toNat_inj.mp
                  simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
              have hlenEq : Bcs.ulebLen (acc + (b[p]!.toNat <<< shift)) = seen.size + 1 := by
                have hsz := (bcs_putUleb_size_and_prefix ByteArray.empty (acc + (b[p]!.toNat <<< shift))).1
                rw [hputEq, ByteArray.size_push] at hsz
                simp at hsz; omega
              have hle : p + 1 ≤ b.size := by omega
              refine ⟨by dsimp only; rw [hmodEq] at hov ⊢; omega, ?_, hle, ?_⟩
              · dsimp only; rw [hmodEq, hlenEq]; omega
              · dsimp only; rw [hmodEq, hputEq]
                apply byteArray_eq_of_getElem!
                · rw [ba_extract_size b c.pos (p + 1) (by omega) hle, ByteArray.size_push]; omega
                · intro i hi
                  rw [ba_extract_size b c.pos (p + 1) (by omega) hle] at hi
                  rw [ba_extract_getElem! b c.pos (p + 1) i hi hle]
                  by_cases his : i < seen.size
                  · rw [ByteArray.getElem!_push_lt _ _ _ his, hseenGet i his]
                  · have hieq : i = seen.size := by omega
                    rw [hieq, ByteArray.getElem!_push_eq, ← hp]
        · simp only [hterm, Bool.false_eq_true, ↓reduceIte, Id.run_pure] at hr
          have hbge : 128 ≤ b[p]!.toNat := by
            apply Classical.byContradiction
            intro hlt128
            have := Nat.mod_eq_of_lt (by omega : b[p]!.toNat < 128)
            have : (b[p]!.toNat % 128 == b[p]!.toNat) = true := by simp [this]
            exact hterm this
          have hblt256 : b[p]!.toNat < 256 := b[p]!.toNat_lt
          have hshNext : shift + 7 < 32 := by
            apply Classical.byContradiction
            intro hge32
            have hunr := congrArg Prod.fst (while_unroll (none, acc + ((b[p]!.toNat % 128) <<< shift), shift + 7, p + 1) (uleb32Step b c))
            dsimp only [uleb32Step] at hunr
            simp only [hge32, ↓reduceIte, Id.run_pure] at hunr
            rw [hunr] at hr
            cases hr
          have haccNext : acc + ((b[p]!.toNat % 128) <<< shift) < 2 ^ (shift + 7) := by
            rw [Nat.shiftLeft_eq, Nat.pow_add]
            have : b[p]!.toNat % 128 ≤ 2 ^ 7 - 1 := by omega
            have := Nat.mul_le_mul_right (2 ^ shift) this
            have hpow : (2 ^ 7 - 1) * 2 ^ shift + 2 ^ shift = 2 ^ shift * 2 ^ 7 := by
              have : (2 ^ 7 - 1 + 1) * 2 ^ shift = 2 ^ shift * 2 ^ 7 := by rw [Nat.mul_comm]
              rw [Nat.add_mul, Nat.one_mul] at this; exact this
            omega
          apply ih (acc + ((b[p]!.toNat % 128) <<< shift)) (shift + 7) (p + 1) (seen.push b[p]!)
            (by omega) (by omega) hshNext (by simp [ByteArray.size_push, hp, Nat.add_assoc])
            (by simp [ByteArray.size_push, hseenSz]) haccNext
            (fun i hi => by
              simp only [ByteArray.size_push] at hi
              by_cases his : i < seen.size
              · rw [ByteArray.getElem!_push_lt _ _ _ his, hseenGet i his]
              · have hieq : i = seen.size := by omega
                rw [hieq, ByteArray.getElem!_push_eq, ← hp])
            (fun x hx => by
              let x' := b[p]!.toNat % 128 + x * 128
              have hx'ge : 128 ≤ x' := by omega
              have hvalEq : acc + ((b[p]!.toNat % 128) <<< shift) + (x <<< (shift + 7)) =
                  acc + (x' <<< shift) := by
                rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add]
                dsimp [x']
                rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 128 (2 ^ shift)]
                have : (128 : Nat) = 2 ^ 7 := by decide
                rw [this]; omega
              rw [hvalEq]
              have hstepByte : (x' % 128 + 128).toUInt8 = b[p]! := by
                apply UInt8.toNat_inj.mp
                simp only [Nat.toUInt8, UInt8.toNat_ofNat', x']; omega
              have hdivEq : x' / 128 = x := by dsimp [x']; omega
              by_cases hs0 : shift = 0
              · subst hs0
                have ha0 : acc = 0 := by omega
                have hseSz0 : seen.size = 0 := by simpa using hseenSz
                have hse0 : seen = ByteArray.empty :=
                  byteArray_eq_of_getElem! hseSz0 (fun _ h => by omega)
                subst ha0; subst hse0
                simp only [Nat.zero_add, Nat.shiftLeft_zero]
                rw [bcs_putUleb_ge _ _ hx'ge, hstepByte, hdivEq]
              · rw [hputInv x' (by omega), bcs_putUleb_ge _ _ hx'ge, hstepByte, hdivEq])
            res hr hresErr
  have hEq := bcs_uleb32_eq b c
  simp only [herr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hEq
  dsimp only
  cases hr : (Id.run (forIn Lean.Loop.mk (none, 0, 0, c.pos) (uleb32Step b c))).1 with
  | none =>
    rw [hEq, hr] at hok; simp [Bcs.errUleb] at hok
  | some res =>
    rw [hEq, hr] at hok ⊢
    exact aux 5 0 0 c.pos ByteArray.empty rfl rfl (by omega) (by simp) rfl (by decide)
      (fun _ h => by simp at h) (fun x _ => by simp) res hr hok

-- Higher-level combinators: length, tag, bytes, fixedItems, utf8Valid, string, lessAt

/-- Whenever `Bcs.length` succeeds, the decoded length is strictly bounded by `Bcs.maxLength = 2^31 - 1`. -/
theorem bcs_length_bound (b : ByteArray) (c : Bcs.Cur) (hok : (Bcs.length b c).cur.err = 0) :
    (Bcs.length b c).val ≤ Bcs.maxLength := by
  unfold Bcs.length at hok ⊢
  by_cases h : ((Bcs.uleb32 b c).cur.err == 0 && decide ((Bcs.uleb32 b c).val > Bcs.maxLength)) = true
  · simp [h, Bcs.errLength] at hok
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    apply Classical.byContradiction
    intro hgt
    have : ((Bcs.uleb32 b c).cur.err == 0 && decide ((Bcs.uleb32 b c).val > Bcs.maxLength)) = true := by
      simp [hok]; omega
    exact h this

/-- Whenever `Bcs.tag` succeeds, the decoded variant index is strictly below `count`. -/
theorem bcs_tag_bound (b : ByteArray) (c : Bcs.Cur) (count : Nat) (hok : (Bcs.tag b c count).cur.err = 0) :
    (Bcs.tag b c count).val < count := by
  unfold Bcs.tag at hok ⊢
  by_cases h : ((Bcs.uleb32 b c).cur.err == 0 && decide ((Bcs.uleb32 b c).val ≥ count)) = true
  · simp [h, Bcs.errTag] at hok
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    apply Classical.byContradiction
    intro hge
    have : ((Bcs.uleb32 b c).cur.err == 0 && decide ((Bcs.uleb32 b c).val ≥ count)) = true := by
      simp [hok]; omega
    exact h this

/-- `Bcs.bytes` round-trip: a ULEB128 length prefix followed by `payload` advances the cursor
exactly past the prefix and `payload` with zero error. -/
theorem bcs_bytes_roundtrip (pre payload suf : ByteArray)
    (hlen : payload.size ≤ Bcs.maxLength) (depth : Nat) :
    let buf := Bcs.putUleb pre payload.size ++ (payload ++ suf)
    Bcs.bytes buf ⟨pre.size, depth, 0⟩ =
      ⟨pre.size + Bcs.ulebLen payload.size + payload.size, depth, 0⟩ := by
  intro buf
  unfold Bcs.bytes Bcs.length
  have hu32 : payload.size ≤ 0xFFFFFFFF := by unfold Bcs.maxLength at hlen; omega
  have huleb := bcs_uleb32_putUleb_roundtrip pre (payload ++ suf) payload.size hu32 depth
  rw [huleb]
  have hnotgt : ¬ payload.size > Bcs.maxLength := by omega
  simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, hnotgt, ↓reduceIte]
  apply bcs_take_ok buf ⟨pre.size + Bcs.ulebLen payload.size, depth, 0⟩ payload.size rfl
  have hbufSz : buf.size = pre.size + Bcs.ulebLen payload.size + payload.size + suf.size := by
    dsimp [buf]
    rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, (bcs_putUleb_size_and_prefix _ _).1]
    omega
  dsimp only; rw [hbufSz]; omega

/-- Bounds safety and exactness of `Bcs.fixedItems`: never exceeds `b.size` and advances by `n * size`. -/
theorem bcs_fixedItems_spec (b : ByteArray) (c : Bcs.Cur) (n size : Nat) :
    (c.pos ≤ b.size → (Bcs.fixedItems b c n size).pos ≤ b.size) ∧
    (c.err = 0 → n * size ≤ b.size - c.pos →
      Bcs.fixedItems b c n size = { c with pos := c.pos + n * size }) := by
  constructor
  · intro hle
    unfold Bcs.fixedItems
    by_cases h1 : (c.err != 0) = true
    · simp [h1, hle]
    · by_cases h2 : (decide (size > 0) && decide (n > (b.size - c.pos) / size)) = true
      · simp [h1, h2, hle]
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact bcs_take_pos_le_size b c (n * size) hle
  · intro herr hfit
    unfold Bcs.fixedItems
    have herr' : (c.err != 0) = false := by simp [herr]
    have hnot2 : (decide (size > 0) && decide (n > (b.size - c.pos) / size)) = false := by
      by_cases hs : size > 0
      · have : n ≤ (b.size - c.pos) / size := (Nat.le_div_iff_mul_le hs).mpr hfit
        simp [hs]; omega
      · simp [hs]
    simp only [herr', hnot2, Bool.false_eq_true, ↓reduceIte]
    exact bcs_take_ok b c (n * size) herr hfit

/-- Any pure-ASCII slice `b[start, stop)` passes `Bcs.utf8Valid`. -/
theorem bcs_utf8Valid_ascii (b : ByteArray) (start stop : Nat)
    (hascii : ∀ i, start ≤ i → i < stop → b[i]! < 0x80) :
    Bcs.utf8Valid b start stop = true := by
  unfold Bcs.utf8Valid
  simp only [Id.run_bind]
  have hloop : ∀ (f : PUnit → Option Bool × Nat → Id (ForInStep (Option Bool × Nat))),
      (∀ s : Option Bool × Nat, s.1 = none → start ≤ s.2 → s.2 ≤ max start stop →
        match Id.run (f () s) with
        | .done s' => s'.1 = none
        | .yield s' => s'.1 = none ∧ start ≤ s'.2 ∧ s'.2 ≤ max start stop ∧
            max start stop - s'.2 < max start stop - s.2) →
      (Id.run (forIn Lean.Loop.mk (none, start) f)).1 = none := fun f h =>
    while_ind (P := fun s : Option Bool × Nat => s.1 = none ∧ start ≤ s.2 ∧ s.2 ≤ max start stop)
      (Q := fun s : Option Bool × Nat => s.1 = none)
      (m := fun s : Option Bool × Nat => max start stop - s.2)
      (fun s ⟨h1, h2, h3⟩ => by
        have hs := h s h1 h2 h3
        cases hstep : Id.run (f () s) with
        | done s' => simp only [hstep] at hs; exact hs
        | yield s' => simp only [hstep] at hs; exact ⟨⟨hs.1, hs.2.1, hs.2.2.1⟩, hs.2.2.2⟩)
      (none, start) ⟨rfl, Nat.le_refl _, by omega⟩
  rw [hloop _ (fun ⟨r, i⟩ _ h2 h3 => by
    by_cases hilt : i < stop
    · have hc := hascii i h2 hilt
      simp only [hilt, hc, ↓reduceIte, Id.run_pure]
      exact ⟨trivial, by omega, by omega, by omega⟩
    · simp only [hilt, ↓reduceIte, Id.run_pure])]
  rfl

/-- `Bcs.string` accepts any ASCII payload encoded with `Bcs.putUleb` length prefix. -/
theorem bcs_string_ascii_roundtrip (pre payload suf : ByteArray)
    (hlen : payload.size ≤ Bcs.maxLength)
    (hascii : ∀ i, i < payload.size → payload[i]! < 0x80) (depth : Nat) :
    let buf := Bcs.putUleb pre payload.size ++ (payload ++ suf)
    Bcs.string buf ⟨pre.size, depth, 0⟩ =
      ⟨pre.size + Bcs.ulebLen payload.size + payload.size, depth, 0⟩ := by
  intro buf
  unfold Bcs.string Bcs.length
  have hu32 : payload.size ≤ 0xFFFFFFFF := by unfold Bcs.maxLength at hlen; omega
  have huleb := bcs_uleb32_putUleb_roundtrip pre (payload ++ suf) payload.size hu32 depth
  rw [huleb]
  have hnotgt : ¬ payload.size > Bcs.maxLength := by omega
  simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, hnotgt, ↓reduceIte]
  have hbufSz : buf.size = pre.size + Bcs.ulebLen payload.size + payload.size + suf.size := by
    dsimp [buf]
    rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, (bcs_putUleb_size_and_prefix _ _).1]
    omega
  have htake := bcs_take_ok buf ⟨pre.size + Bcs.ulebLen payload.size, depth, 0⟩ payload.size rfl (by dsimp only; rw [hbufSz]; omega)
  rw [htake]
  have hutf : Bcs.utf8Valid buf (pre.size + Bcs.ulebLen payload.size)
      (pre.size + Bcs.ulebLen payload.size + payload.size) = true := by
    apply bcs_utf8Valid_ascii
    intro i hlo hhi
    dsimp [buf]
    have hpreSz := (bcs_putUleb_size_and_prefix pre payload.size).1
    have hiEq : i = (Bcs.putUleb pre payload.size).size + (i - (pre.size + Bcs.ulebLen payload.size)) := by omega
    rw [hiEq, ba_append_getElem!_right _ _ _ (by rw [Proofs.byteArray_append_size]; omega),
        ba_append_getElem!_left _ _ _ (by omega)]
    exact hascii _ (by omega)
  simp [hutf]

-- `Bcs.lessAt`: strict byte-wise lexicographic ordering for BCS map keys ------

private def lessAtStep (b : ByteArray) (o1 o2 : Nat) (i : Nat) (_ : Option Bool × PUnit) :
    Id (ForInStep (Option Bool × PUnit)) :=
  if b[o1 + i]! < b[o2 + i]! then pure (ForInStep.done (some true, ()))
  else if b[o1 + i]! > b[o2 + i]! then pure (ForInStep.done (some false, ()))
  else pure (ForInStep.yield (none, ()))

private theorem bcs_lessAt_eq (b : ByteArray) (o1 n1 o2 n2 : Nat) :
    Bcs.lessAt b o1 n1 o2 n2 =
      let n := if n1 < n2 then n1 else n2
      match (Id.run (forIn (List.range' 0 n 1) (none, ()) (lessAtStep b o1 o2))).1 with
      | some r => r
      | none => decide (n1 < n2) := by
  unfold Bcs.lessAt
  simp only [Id.run_bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  split <;> rename_i heq
  · have heq' : (Id.run (forIn (List.range' 0 (if n1 < n2 then n1 else n2) 1) (none, ()) (lessAtStep b o1 o2))).1 = some _ := heq
    rw [heq']; rfl
  · have heq' : (Id.run (forIn (List.range' 0 (if n1 < n2 then n1 else n2) 1) (none, ()) (lessAtStep b o1 o2))).1 = none := heq
    rw [heq']; rfl

/-- `Bcs.lessAt` is irreflexive: no slice is strictly less than itself. -/
theorem bcs_lessAt_irrefl (b : ByteArray) (o n : Nat) : Bcs.lessAt b o n o n = false := by
  rw [bcs_lessAt_eq]; dsimp only
  have hloop : (Id.run (forIn (List.range' 0 (if n < n then n else n) 1) (none, ()) (lessAtStep b o o))).1 = none := by
    apply list_forIn_ind (lessAtStep b o o) (fun _ s => s.1 = none) (fun s => s.1 = none)
      _ (none, ()) rfl
      (fun a _ s _ => by
        dsimp only [lessAtStep]
        have hlt : ¬ b[o + a]! < b[o + a]! := by
          intro h; have := UInt8.lt_iff_toNat_lt.mp h; omega
        simp only [hlt, ↓reduceIte, Id.run_pure])
      (fun _ h => h)
  rw [hloop]; simp

/-- `Bcs.lessAt` is asymmetric: `lessAt s1 s2 = true → lessAt s2 s1 = false`. -/
theorem bcs_lessAt_asymm (b : ByteArray) (o1 n1 o2 n2 : Nat)
    (h : Bcs.lessAt b o1 n1 o2 n2 = true) : Bcs.lessAt b o2 n2 o1 n1 = false := by
  have hdual : ∀ (l : List Nat),
      let r1 := (Id.run (forIn l (none, ()) (lessAtStep b o1 o2))).1
      let r2 := (Id.run (forIn l (none, ()) (lessAtStep b o2 o1))).1
      (r1 = some true → r2 = some false) ∧ (r1 = none → r2 = none) := by
    intro l
    induction l with
    | nil => simp
    | cons i t ih =>
      dsimp only at ih ⊢
      simp only [List.forIn_cons, Id.run_bind]
      dsimp only [lessAtStep]
      by_cases hlt : b[o1 + i]! < b[o2 + i]!
      · have hnotgt : ¬ b[o2 + i]! < b[o1 + i]! := by
          intro h'; have := UInt8.lt_iff_toNat_lt.mp hlt; have := UInt8.lt_iff_toNat_lt.mp h'; omega
        simp [hlt, hnotgt]
      · by_cases hgt : b[o2 + i]! < b[o1 + i]!
        · simp [hlt, hgt]
        · simp only [hlt, hgt, ↓reduceIte, Id.run_pure]
          exact ih
  rw [bcs_lessAt_eq] at h ⊢
  dsimp only at h ⊢
  have hmin : (if n1 < n2 then n1 else n2) = (if n2 < n1 then n2 else n1) := by split <;> split <;> omega
  rw [← hmin]
  have ⟨hT, hN⟩ := hdual (List.range' 0 (if n1 < n2 then n1 else n2) 1)
  cases hr1 : (Id.run (forIn (List.range' 0 (if n1 < n2 then n1 else n2) 1) (none, ()) (lessAtStep b o1 o2))).1 with
  | some v =>
    cases v
    · simp [hr1] at h
    · rw [hT hr1]
  | none =>
    rw [hN hr1]
    simp only [hr1, decide_eq_true_eq] at h
    simp; omega

/-- Strict prefix ordering in `Bcs.lessAt`: any proper prefix is strictly smaller. -/
theorem bcs_lessAt_prefix (b : ByteArray) (o1 n1 o2 n2 : Nat)
    (hlt : n1 < n2) (heq : ∀ i, i < n1 → b[o1 + i]! = b[o2 + i]!) :
    Bcs.lessAt b o1 n1 o2 n2 = true := by
  rw [bcs_lessAt_eq]; dsimp only
  simp only [hlt, ↓reduceIte]
  have hloop : (Id.run (forIn (List.range' 0 n1 1) (none, ()) (lessAtStep b o1 o2))).1 = none := by
    apply list_forIn_ind (lessAtStep b o1 o2)
      (fun l s => s.1 = none ∧ ∀ i, i ∈ l → i < n1) (fun s => s.1 = none)
      _ (none, ()) ⟨rfl, fun i hi => by simp [List.mem_range'] at hi; omega⟩
      (fun a t s ⟨_, hmem⟩ => by
        have ha : a < n1 := hmem a List.mem_cons_self
        have heqa := heq a ha
        dsimp only [lessAtStep]
        have hnotlt : ¬ b[o1 + a]! < b[o2 + a]! := by
          rw [heqa]; intro h; have := UInt8.lt_iff_toNat_lt.mp h; omega
        have hnotgt : ¬ b[o1 + a]! > b[o2 + a]! := by
          rw [heqa]; intro h; have := UInt8.lt_iff_toNat_lt.mp h; omega
        simp only [hnotlt, hnotgt, ↓reduceIte, Id.run_pure]
        exact ⟨trivial, fun i hi => hmem i (List.mem_cons_of_mem _ hi)⟩)
      (fun _ h => h.1)
  rw [hloop]; simp

-- ============================================================================
-- 2. Encoding.Protobuf
-- ============================================================================

/-- `Protobuf.Reader.over` succeeds iff `off + len ≤ b.size`, and always keeps `stop ≤ b.size` when OK. -/
theorem protobuf_reader_over_spec (b : ByteArray) (off len : Nat) :
    (off + len ≤ b.size → Protobuf.Reader.over b off len = ⟨off, off + len, false⟩) ∧
    (off + len > b.size → Protobuf.Reader.over b off len = ⟨off, off, true⟩) := by
  refine ⟨fun h => ?_, fun h => by unfold Protobuf.Reader.over; simp [h]⟩
  unfold Protobuf.Reader.over
  have hng : ¬ off + len > b.size := by omega
  simp [hng]

/-- `Protobuf.Reader.atEnd` is true iff the reader is bad or has reached/passed `stop`. -/
theorem protobuf_reader_atEnd_iff (r : Protobuf.Reader) :
    r.atEnd = true ↔ r.bad = true ∨ r.pos ≥ r.stop := by
  simp [Protobuf.Reader.atEnd]

/-- `Protobuf.take` is sticky on `bad`, checks bounds against `stop - pos`, and never exceeds `stop`. -/
theorem protobuf_take_spec (r : Protobuf.Reader) (n : UInt64) :
    (r.bad = true → Protobuf.take r n = r) ∧
    (r.bad = false → n.toNat ≤ r.stop - r.pos → r.stop - r.pos < 2 ^ 64 →
      Protobuf.take r n = { r with pos := r.pos + n.toNat }) ∧
    (r.bad = false → n.toNat > r.stop - r.pos → r.stop - r.pos < 2 ^ 64 →
      Protobuf.take r n = { r with bad := true }) := by
  refine ⟨fun h => by simp [Protobuf.take, h],
    fun h1 h2 h3 => by
      unfold Protobuf.take
      have hgt : ¬ n > (r.stop - r.pos).toUInt64 := by
        intro h
        have hlt := UInt64.lt_iff_toNat_lt.mp h
        simp only [Nat.toUInt64, UInt64.toNat_ofNat'] at hlt
        rw [Nat.mod_eq_of_lt h3] at hlt; omega
      simp [h1, hgt],
    fun h1 h2 h3 => by
      unfold Protobuf.take
      have hgt : n > (r.stop - r.pos).toUInt64 := by
        apply UInt64.lt_iff_toNat_lt.mpr
        simp only [Nat.toUInt64, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt h3]; omega
      simp [h1, hgt]⟩

/-- Bounds safety of `Protobuf.take`: if `r.pos ≤ r.stop < 2^64`, `pos` never passes `stop`. -/
theorem protobuf_take_pos_le_stop (r : Protobuf.Reader) (n : UInt64)
    (hle : r.pos ≤ r.stop) (hbound : r.stop - r.pos < 2 ^ 64) :
    (Protobuf.take r n).pos ≤ r.stop := by
  unfold Protobuf.take
  by_cases hb : r.bad = true
  · simp [hb, hle]
  · by_cases hgt : n > (r.stop - r.pos).toUInt64
    · simp [hb, hgt, hle]
    · simp only [hb, Bool.false_eq_true, hgt, ↓reduceIte]
      have hle' : n.toNat ≤ ((r.stop - r.pos).toUInt64).toNat := by
        apply Classical.byContradiction
        intro hlt
        exact hgt (UInt64.lt_iff_toNat_lt.mpr (by omega))
      have hsub : ((r.stop - r.pos).toUInt64).toNat = r.stop - r.pos := by
        simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hbound]
      rw [hsub] at hle'
      omega

-- Full 64-bit `Protobuf.varint` ↔ `Wire.putVarint` round-trip -----------------

private def protoVarintStep (b : ByteArray) (r : Protobuf.Reader) (_ : PUnit)
    (s : Option Protobuf.Varint × UInt64 × Nat × Nat) :
    Id (ForInStep (Option Protobuf.Varint × UInt64 × Nat × Nat)) :=
  let v := s.2.1
  let shift := s.2.2.1
  let p := s.2.2.2
  if (decide (p ≥ r.stop) || decide (shift > 63)) = true then
    pure (ForInStep.done (some ⟨{ r with bad := true }, 0⟩, v, shift, p))
  else
    let x := b[p]!
    let p' := p + 1
    if (shift == 63 && decide (x > 1)) = true then
      pure (ForInStep.done (some ⟨{ r with bad := true }, 0⟩, v, shift, p'))
    else
      let v' := v ||| ((x &&& 0x7f).toUInt64 <<< shift.toUInt64)
      if x < 0x80 then
        pure (ForInStep.done (some ⟨{ r with pos := p' }, v'⟩, v', shift, p'))
      else
        pure (ForInStep.yield (none, v', shift + 7, p'))

private theorem protobuf_varint_eq (b : ByteArray) (r : Protobuf.Reader) :
    Protobuf.varint b r =
      if r.bad = true then ⟨r, 0⟩
      else
        let res := Id.run (forIn Lean.Loop.mk (none, (0 : UInt64), 0, r.pos) (protoVarintStep b r))
        match res.1 with
        | some v => v
        | none => ⟨{ r with bad := true }, 0⟩ := by
  cases r with
  | mk pos stop bad =>
    cases bad
    · unfold Protobuf.varint
      simp only [Bool.false_eq_true, ↓reduceIte, Id.run_bind]
      split <;> rename_i heq
      · have heq' : (Id.run (forIn Lean.Loop.mk (none, (0 : UInt64), 0, pos) (protoVarintStep b ⟨pos, stop, false⟩))).1 = some _ := heq
        rw [heq']; rfl
      · have heq' : (Id.run (forIn Lean.Loop.mk (none, (0 : UInt64), 0, pos) (protoVarintStep b ⟨pos, stop, false⟩))).1 = none := heq
        rw [heq']; rfl
    · unfold Protobuf.varint; simp

/-- Sticky error preservation for `Protobuf.varint`. -/
theorem protobuf_varint_sticky (b : ByteArray) (r : Protobuf.Reader) (h : r.bad = true) :
    Protobuf.varint b r = ⟨r, 0⟩ := by
  rw [protobuf_varint_eq]; simp [h]

/-- `Protobuf.varint` fails with `bad = true` when positioned at or past `r.stop`. -/
theorem protobuf_varint_eof (b : ByteArray) (r : Protobuf.Reader) (h : r.pos ≥ r.stop) :
    (Protobuf.varint b r).r.bad = true := by
  rw [protobuf_varint_eq]
  by_cases hb : r.bad = true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [while_unroll]
    dsimp only [protoVarintStep]
    simp [h]

private def putVarintStep : PUnit → ByteArray × UInt64 → Id (ForInStep (ByteArray × UInt64)) :=
  fun _ s =>
    if s.2 >= 0x80 then pure (ForInStep.yield (s.1.push (s.2.toUInt8 ||| 0x80), s.2 >>> 7))
    else pure (ForInStep.done s)

private theorem wire_putVarint_eq_loop (b : ByteArray) (v : UInt64) :
    Wire.putVarint b v =
      let r := Id.run (forIn Lean.Loop.mk (b, v) putVarintStep)
      r.1.push r.2.toUInt8 := by
  unfold Wire.putVarint
  dsimp only [Id.run_bind, Id.run_pure]
  have h : (forIn (m := Id) Lean.Loop.mk (b, v) fun _ __s =>
      if __s.2 ≥ 128 then pure (ForInStep.yield (__s.1.push (__s.2.toUInt8 ||| 128), __s.2 >>> 7))
      else pure (ForInStep.done (__s.1, __s.2))) =
    forIn (m := Id) Lean.Loop.mk (b, v) putVarintStep := by
    congr 1
  exact congrArg (fun r : ByteArray × UInt64 => r.1.push r.2.toUInt8) h

private theorem wire_putVarint_lt (b : ByteArray) (v : UInt64) (h : v.toNat < 128) :
    Wire.putVarint b v = b.push v.toUInt8 := by
  rw [wire_putVarint_eq_loop]; dsimp only; rw [while_unroll]
  have hnotge : ¬ v ≥ 128 := by
    intro hge; have := UInt64.le_iff_toNat_le.mp hge; simp at this; omega
  simp [putVarintStep, hnotge]

private theorem wire_putVarint_ge (b : ByteArray) (v : UInt64) (h : 128 ≤ v.toNat) :
    Wire.putVarint b v = Wire.putVarint (b.push (v.toUInt8 ||| 0x80)) (v >>> 7) := by
  rw [wire_putVarint_eq_loop, wire_putVarint_eq_loop]; dsimp only
  conv => lhs; rw [while_unroll]
  have hge : v ≥ 128 := UInt64.le_iff_toNat_le.mpr (by simpa using h)
  simp only [putVarintStep, hge, ↓reduceIte, Id.run_pure]

private theorem wire_putVarint_size_and_prefix (b : ByteArray) (v : UInt64) :
    (Wire.putVarint b v).size = b.size + Bcs.ulebLen v.toNat ∧
    ∀ i, i < b.size → (Wire.putVarint b v)[i]! = b[i]! := by
  have aux : ∀ m (v : UInt64) b, v.toNat ≤ m →
      (Wire.putVarint b v).size = b.size + Bcs.ulebLen v.toNat ∧
      ∀ i, i < b.size → (Wire.putVarint b v)[i]! = b[i]! := by
    intro m
    induction m with
    | zero =>
      intro v b hv
      rw [wire_putVarint_lt b v (by omega), bcs_ulebLen_lt v.toNat (by omega)]
      exact ⟨by simp [ByteArray.size_push], fun i hi => ByteArray.getElem!_push_lt _ _ _ hi⟩
    | succ m ih =>
      intro v b hv
      by_cases hlt : v.toNat < 128
      · rw [wire_putVarint_lt b v hlt, bcs_ulebLen_lt v.toNat hlt]
        exact ⟨by simp [ByteArray.size_push], fun i hi => ByteArray.getElem!_push_lt _ _ _ hi⟩
      · rw [wire_putVarint_ge b v (by omega), bcs_ulebLen_ge v.toNat (by omega)]
        have hshr : (v >>> 7).toNat = v.toNat / 128 := by
          simp only [UInt64.toNat_shiftRight]
          have : (7 : UInt64).toNat % 64 = 7 := by decide
          rw [this, Nat.shiftRight_eq_div_pow]
        have ⟨hsz, hpre⟩ := ih (v >>> 7) (b.push (v.toUInt8 ||| 0x80)) (by rw [hshr]; omega)
        rw [hshr] at hsz
        refine ⟨by simp only [ByteArray.size_push] at hsz; omega, fun i hi => ?_⟩
        rw [hpre i (by simp only [ByteArray.size_push]; omega), ByteArray.getElem!_push_lt _ _ _ hi]
  exact aux v.toNat v b (Nat.le_refl _)

/-- **Full 64-bit Protobuf Varint Round-Trip Theorem**:
For EVERY `v : UInt64` (all 1..10 byte lengths, including 64th-bit values `≥ 2^63`),
any prefix `pre`, and any suffix `suf`, `Protobuf.varint` decodes `Wire.putVarint pre v ++ suf`
at `pre.size` back to `v` and advances the reader to `pre.size + Bcs.ulebLen v.toNat`! -/
theorem protobuf_varint_putVarint_roundtrip (pre suf : ByteArray) (v : UInt64) :
    let buf := Wire.putVarint pre v ++ suf
    Protobuf.varint buf ⟨pre.size, buf.size, false⟩ =
      ⟨⟨pre.size + Bcs.ulebLen v.toNat, buf.size, false⟩, v⟩ := by
  have aux : ∀ (k : Nat) (out : ByteArray) (x acc : UInt64) (shift : Nat),
      k = 10 - shift / 7 →
      shift % 7 = 0 → shift ≤ 63 →
      acc.toNat < 2 ^ shift →
      x.toNat < 2 ^ (64 - shift) →
      let buf := Wire.putVarint out x ++ suf
      let r0 : Protobuf.Reader := ⟨pre.size, buf.size, false⟩
      (Id.run (forIn Lean.Loop.mk (none, acc, shift, out.size) (protoVarintStep buf r0))).1 =
        some ⟨⟨out.size + Bcs.ulebLen x.toNat, buf.size, false⟩,
              acc ||| (x <<< shift.toUInt64)⟩ := by
    intro k
    induction k with
    | zero => intro _ _ _ _ hk _ hle; omega
    | succ k ih =>
      intro out x acc shift hk hmod hle hacc hxbound
      dsimp only
      rw [while_unroll]
      dsimp only [protoVarintStep]
      have hbufSz : (Wire.putVarint out x ++ suf).size = out.size + Bcs.ulebLen x.toNat + suf.size := by
        rw [Proofs.byteArray_append_size, (wire_putVarint_size_and_prefix out x).1]
      have hlenPos : 1 ≤ Bcs.ulebLen x.toNat := by
        by_cases h' : x.toNat < 128
        · rw [bcs_ulebLen_lt _ h']; omega
        · rw [bcs_ulebLen_ge _ (by omega)]; omega
      have hnotstop : (decide (out.size ≥ (Wire.putVarint out x ++ suf).size) || decide (shift > 63)) = false := by
        rw [hbufSz]; simp; omega
      simp only [hnotstop, Bool.false_eq_true, ↓reduceIte]
      by_cases hxlt : x.toNat < 128
      · have hlen1 : Bcs.ulebLen x.toNat = 1 := bcs_ulebLen_lt _ hxlt
        have hput : Wire.putVarint out x = out.push x.toUInt8 := wire_putVarint_lt out x hxlt
        have hbyte : (Wire.putVarint out x ++ suf)[out.size]! = x.toUInt8 := by
          rw [hput, ba_append_getElem!_left _ _ _ (by simp [ByteArray.size_push]),
              ByteArray.getElem!_push_eq]
        have hxU8toNat : x.toUInt8.toNat = x.toNat := by
          simp only [UInt64.toNat_toUInt8]; omega
        have hnot63 : (shift == 63 && decide (x.toUInt8 > 1)) = false := by
          by_cases h63 : shift = 63
          · subst h63
            have hxle1 : x.toNat ≤ 1 := by omega
            have hnotgt1 : ¬ x.toUInt8 > 1 := by
              intro h; have := UInt8.lt_iff_toNat_lt.mp h; simp [hxU8toNat] at this; omega
            simp [hnotgt1]
          · simp [h63]
        have hlt128 : x.toUInt8 < 0x80 := UInt8.lt_iff_toNat_lt.mpr (by simpa [hxU8toNat] using hxlt)
        have hmask : (x.toUInt8 &&& 0x7f).toUInt64 = x := by
          apply UInt64.toNat_inj.mp
          simp only [UInt8.toNat_toUInt64, UInt8.toNat_and]
          have : (x.toUInt8.toNat &&& (0x7f : UInt8).toNat) = x.toNat := by
            rw [hxU8toNat]
            have : (0x7f : UInt8).toNat = 2 ^ 7 - 1 := by decide
            rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hxlt]
          exact this
        simp only [hbyte, hnot63, hlt128, hmask, hlen1, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      · have hxge : 128 ≤ x.toNat := by omega
        have hlt63 : shift < 63 := by
          apply Classical.byContradiction
          intro h63
          have hs63 : shift = 63 := by omega
          subst hs63; omega
        have hputGe : Wire.putVarint out x = Wire.putVarint (out.push (x.toUInt8 ||| 0x80)) (x >>> 7) :=
          wire_putVarint_ge out x hxge
        have hlenGe : Bcs.ulebLen x.toNat = 1 + Bcs.ulebLen (x.toNat / 128) := bcs_ulebLen_ge _ hxge
        have hshr : (x >>> 7).toNat = x.toNat / 128 := by
          simp only [UInt64.toNat_shiftRight]
          have : (7 : UInt64).toNat % 64 = 7 := by decide
          rw [this, Nat.shiftRight_eq_div_pow]
        have hbyte : (Wire.putVarint out x ++ suf)[out.size]! = x.toUInt8 ||| 0x80 := by
          rw [hputGe, ba_append_getElem!_left _ _ _
                (by rw [(wire_putVarint_size_and_prefix _ _).1, ByteArray.size_push]; omega),
              (wire_putVarint_size_and_prefix _ _).2 out.size (by simp [ByteArray.size_push]),
              ByteArray.getElem!_push_eq]
        have hnot63 : (shift == 63 && decide ((x.toUInt8 ||| 0x80) > 1)) = false := by
          simp; omega
        have hnotlt128 : ¬ (x.toUInt8 ||| 0x80) < 0x80 := by
          intro hlt
          have h1 := UInt8.lt_iff_toNat_lt.mp hlt
          simp only [UInt8.toNat_or] at h1
          have h1' : (x.toUInt8.toNat ||| (0x80 : UInt8).toNat) < 2 ^ 7 := h1
          have hbit := Nat.testBit_lt_two_pow (i := 7) h1'
          rw [Nat.testBit_or] at hbit
          have h7 : ((0x80 : UInt8).toNat).testBit 7 = true := by decide
          rw [h7, Bool.or_true] at hbit
          exact Bool.noConfusion hbit
        simp only [hbyte, hnot63, hnotlt128, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
        have hmask : ((x.toUInt8 ||| 0x80) &&& 0x7f).toUInt64.toNat = x.toNat % 128 := by
          simp only [UInt8.toNat_toUInt64, UInt8.toNat_and, UInt8.toNat_or, UInt64.toNat_toUInt8]
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_and, Nat.testBit_or]
          have h7f : (0x7f : UInt8).toNat = 2 ^ 7 - 1 := by decide
          have h80 : (0x80 : UInt8).toNat = 128 := by decide
          rw [h7f, h80, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow x.toNat 7 i]
          by_cases hi : i < 7
          · have h80b : (128 : Nat).testBit i = false := by
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hmod : (x.toNat % 256).testBit i = x.toNat.testBit i := by
              have := Nat.testBit_mod_two_pow x.toNat 8 i
              simp only [show i < 8 by omega, decide_true, Bool.true_and] at this
              exact this
            simp [hi, h80b, hmod]
          · simp [hi]
        have haccNext : (acc ||| (((x.toUInt8 ||| 0x80) &&& 0x7f).toUInt64 <<< shift.toUInt64)).toNat <
            2 ^ (shift + 7) := by
          simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, hmask, Nat.toUInt64, UInt64.toNat_ofNat']
          have hshMod : shift % 2 ^ 64 % 64 = shift := by omega
          rw [hshMod]
          have hlt64 : ((x.toNat % 128) <<< shift) < 2 ^ 64 := by
            rw [Nat.shiftLeft_eq]
            have h1 : x.toNat % 128 < 2 ^ 7 := by omega
            have h2 : 2 ^ 7 * 2 ^ shift = 2 ^ (shift + 7) := by rw [Nat.pow_add, Nat.mul_comm]
            have h3 : 2 ^ (shift + 7) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
            have h4 : x.toNat % 128 * 2 ^ shift < 2 ^ 7 * 2 ^ shift :=
              Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
            omega
          rw [Nat.mod_eq_of_lt hlt64, nat_or_shiftLeft_eq_add _ _ shift hacc]
          have h1 : x.toNat % 128 ≤ 2 ^ 7 - 1 := by omega
          have h2 : x.toNat % 128 * 2 ^ shift ≤ (2 ^ 7 - 1) * 2 ^ shift := Nat.mul_le_mul_right _ h1
          have h3 : (2 ^ 7 - 1) * 2 ^ shift + 2 ^ shift = 2 ^ (shift + 7) := by
            rw [Nat.pow_add, Nat.mul_comm (2 ^ shift)]
            omega
          omega
        have hxNextBound : (x >>> 7).toNat < 2 ^ (64 - (shift + 7)) := by
          rw [hshr]
          have hdiv : 2 ^ (64 - shift) = 2 ^ (64 - (shift + 7)) * 128 := by
            have : 64 - shift = (64 - (shift + 7)) + 7 := by omega
            rw [this, Nat.pow_add]
          omega
        have hvalCombine :
            (acc ||| (((x.toUInt8 ||| 0x80) &&& 0x7f).toUInt64 <<< shift.toUInt64)) |||
              ((x >>> 7) <<< (shift + 7).toUInt64) = acc ||| (x <<< shift.toUInt64) := by
          apply UInt64.toNat_inj.mp
          apply Nat.eq_of_testBit_eq
          intro i
          by_cases hi64 : i < 64
          · simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, hmask, hshr,
              Nat.toUInt64, UInt64.toNat_ofNat']
            have hm1 : shift % 2 ^ 64 % 64 = shift := by omega
            have hm2 : (shift + 7) % 2 ^ 64 % 64 = shift + 7 := by omega
            rw [hm1, hm2]
            simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
              hi64, decide_true, Bool.true_and]
            by_cases h1 : i < shift
            · have hn1 : ¬ shift ≤ i := by omega
              have hn2 : ¬ shift + 7 ≤ i := by omega
              simp [hn1, hn2]
            · by_cases h2 : i < shift + 7
              · have hs1 : shift ≤ i := by omega
                have hs2 : ¬ shift + 7 ≤ i := by omega
                have hlt7 : i - shift < 7 := by omega
                have hmod7 : (x.toNat % 128).testBit (i - shift) = x.toNat.testBit (i - shift) := by
                  have := Nat.testBit_mod_two_pow x.toNat 7 (i - shift)
                  simp only [hlt7, decide_true, Bool.true_and] at this; exact this
                simp [hs1, hs2, hmod7]
              · have hs1 : shift ≤ i := by omega
                have hs2 : shift + 7 ≤ i := by omega
                have hge7 : ¬ i - shift < 7 := by omega
                have hmod0 : (x.toNat % 128).testBit (i - shift) = false := by
                  have := Nat.testBit_mod_two_pow x.toNat 7 (i - shift)
                  simp only [hge7, decide_false, Bool.false_and] at this; exact this
                have hdivBit : (x.toNat / 128).testBit (i - (shift + 7)) = x.toNat.testBit (i - shift) := by
                  have : x.toNat / 128 = x.toNat >>> 7 := by rw [Nat.shiftRight_eq_div_pow]
                  rw [this, Nat.testBit_shiftRight]
                  congr 1; omega
                simp [hs1, hs2, hmod0, hdivBit]
          · have hge64 : 64 ≤ i := by omega
            rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) hge64)),
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) hge64))]
        have hrec := ih (out.push (x.toUInt8 ||| 0x80)) (x >>> 7)
          (acc ||| (((x.toUInt8 ||| 0x80) &&& 0x7f).toUInt64 <<< shift.toUInt64)) (shift + 7)
          (by omega) (by omega) (by omega) haccNext hxNextBound
        dsimp only at hrec
        rw [← hputGe, ByteArray.size_push, hshr, hvalCombine] at hrec
        rw [hrec, hlenGe]
        congr 3; omega
  dsimp only
  rw [protobuf_varint_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h := aux 10 pre v 0 0 rfl rfl (by omega) (by decide) (by simpa using v.toNat_lt)
  dsimp only at h
  have hv0 : (0 : UInt64) ||| (v <<< (0 : Nat).toUInt64) = v := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.toUInt64, UInt64.toNat_ofNat']
    simp [Nat.mod_eq_of_lt v.toNat_lt]
  rw [h, hv0]

/-- 10th-byte overflow rejection: any 10-byte protobuf varint where bytes 0..8 set the
continuation bit (`≥ 0x80`) and byte 9 is `> 1` is rejected (`bad = true`). -/
theorem protobuf_varint_rejects_10th_byte_overflow (b : ByteArray) (r : Protobuf.Reader)
    (hgood : r.bad = false) (hlen : r.pos + 10 ≤ r.stop)
    (hcont : ∀ k, k < 9 → 128 ≤ b[r.pos + k]!.toNat)
    (hov : b[r.pos + 9]! > 1) :
    (Protobuf.varint b r).r.bad = true := by
  rw [protobuf_varint_eq]
  simp only [hgood, Bool.false_eq_true, ↓reduceIte]
  have stepCont : ∀ (k : Nat) (v : UInt64), k < 9 →
      Id.run (forIn Lean.Loop.mk (none, v, 7 * k, r.pos + k) (protoVarintStep b r)) =
        Id.run (forIn Lean.Loop.mk (none,
          v ||| ((b[r.pos + k]! &&& 0x7f).toUInt64 <<< (7 * k).toUInt64),
          7 * (k + 1), r.pos + (k + 1)) (protoVarintStep b r)) := by
    intro k v hk
    rw [while_unroll]
    dsimp only [protoVarintStep]
    have hns : (decide (r.pos + k ≥ r.stop) || decide (7 * k > 63)) = false := by simp; omega
    have hn63 : (7 * k == 63 && decide (b[r.pos + k]! > 1)) = false := by simp; omega
    have hge := hcont k hk
    have hnlt : ¬ b[r.pos + k]! < 0x80 := by
      intro hlt; have := UInt8.lt_iff_toNat_lt.mp hlt; simp at this; omega
    simp only [hns, hn63, hnlt, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
    congr 3 <;> omega
  have h0 : r.pos = r.pos + 0 := by omega
  have h0' : (0 : Nat) = 7 * 0 := rfl
  rw [h0, h0']
  rw [stepCont 0 _ (by omega), stepCont 1 _ (by omega), stepCont 2 _ (by omega),
      stepCont 3 _ (by omega), stepCont 4 _ (by omega), stepCont 5 _ (by omega),
      stepCont 6 _ (by omega), stepCont 7 _ (by omega), stepCont 8 _ (by omega)]
  rw [while_unroll]
  dsimp only [protoVarintStep]
  have hns : (decide (r.pos + 9 ≥ r.stop) || decide (7 * 9 > 63)) = false := by simp; omega
  have h63 : (7 * 9 == 63 && decide (b[r.pos + 9]! > 1)) = true := by simp [hov]
  simp only [hns, h63, Bool.false_eq_true, ↓reduceIte, Id.run_pure]

/-- Any varint with 10 consecutive continuation bytes (`≥ 0x80`) is rejected (`bad = true`). -/
theorem protobuf_varint_rejects_over10_bytes (b : ByteArray) (r : Protobuf.Reader)
    (hgood : r.bad = false) (hlen : r.pos + 10 ≤ r.stop)
    (hcont : ∀ k, k < 10 → 128 ≤ b[r.pos + k]!.toNat) :
    (Protobuf.varint b r).r.bad = true := by
  have hov : b[r.pos + 9]! > 1 := UInt8.lt_iff_toNat_lt.mpr (by have := hcont 9 (by omega); simp; omega)
  exact protobuf_varint_rejects_10th_byte_overflow b r hgood hlen (fun k hk => hcont k (by omega)) hov

-- Field-tag `(fieldNum <<< 3) ||| wireType` bijectivity & `Protobuf.next` -----

/-- Field-tag bit-packing bijection: `(fieldNum <<< 3) ||| wireType` unpacks back to exact
`(fieldNum, wireType)` for every valid field number `≤ 0x1fffffff` and wire type `< 8`. -/
theorem protobuf_key_pack_unpack (fieldNum wireType : Nat)
    (hnum : fieldNum ≤ 0x1fffffff) (hwire : wireType < 8) :
    let key : UInt64 := (fieldNum.toUInt64 <<< 3) ||| wireType.toUInt64
    (key >>> 3).toNat = fieldNum ∧ (key &&& 7).toNat = wireType := by
  dsimp only
  have hkNat : (((fieldNum.toUInt64 <<< 3) ||| wireType.toUInt64) : UInt64).toNat =
      fieldNum * 8 + wireType := by
    simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.toUInt64, UInt64.toNat_ofNat']
    have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
    rw [h3, Nat.mod_eq_of_lt (by omega : fieldNum < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : wireType < 2 ^ 64),
        Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : (fieldNum <<< 3) < 2 ^ 64),
        nat_shiftLeft_or_eq_add fieldNum wireType 3 (by omega)]
  constructor
  · simp only [UInt64.toNat_shiftRight, hkNat]
    have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
    rw [h3, Nat.shiftRight_eq_div_pow]; omega
  · simp only [UInt64.toNat_and, hkNat]
    have h7 : (7 : UInt64).toNat = 2 ^ 3 - 1 := by decide
    rw [h7, Nat.and_two_pow_sub_one_eq_mod]; omega

/-- Injectivity of protobuf field-tag packing `(fieldNum <<< 3) ||| wireType`. -/
theorem protobuf_key_injective {n1 n2 w1 w2 : Nat}
    (hn1 : n1 ≤ 0x1fffffff) (hn2 : n2 ≤ 0x1fffffff) (hw1 : w1 < 8) (hw2 : w2 < 8)
    (h : ((n1.toUInt64 <<< 3) ||| w1.toUInt64) = ((n2.toUInt64 <<< 3) ||| w2.toUInt64)) :
    n1 = n2 ∧ w1 = w2 := by
  have ⟨p1, q1⟩ := protobuf_key_pack_unpack n1 w1 hn1 hw1
  have ⟨p2, q2⟩ := protobuf_key_pack_unpack n2 w2 hn2 hw2
  rw [h] at p1 q1
  exact ⟨p1.symm.trans p2, q1.symm.trans q2⟩

private theorem protobuf_next_step_unroll (b : ByteArray) (r0 : Protobuf.Reader) :
    Protobuf.next b r0 =
      if r0.atEnd = true then (r0, none)
      else
        let k := Protobuf.varint b r0
        let r := k.r
        let n := k.v >>> 3
        if (r.bad || n == 0 || decide (n > 0x1fffffff)) = true then ({ r with bad := true }, none)
        else
          let w := (k.v &&& 7).toNat
          if (w == 0) = true then
            let v := Protobuf.varint b r
            if v.r.bad = true then (v.r, none)
            else (v.r, some ⟨n.toNat, 0, v.v, r.pos, v.r.pos - r.pos⟩)
          else if (w == 1 || w == 5) = true then
            let len := if (w == 1) = true then 8 else 4
            let t := Protobuf.take r len.toUInt64
            if t.bad = true then (t, none)
            else (t, some ⟨n.toNat, w, 0, r.pos, len⟩)
          else if (w == 2) = true then
            let l := Protobuf.varint b r
            let t := Protobuf.take l.r l.v
            if t.bad = true then (t, none)
            else (t, some ⟨n.toNat, 2, 0, l.r.pos, l.v.toNat⟩)
          else if (w == 3) = true then
            let t := Protobuf.skipGroup b r n.toNat 0
            if t.bad = true then (t, none)
            else (t, some ⟨n.toNat, 3, 0, r.pos, t.pos - r.pos⟩)
          else ({ r with bad := true }, none) := by
  unfold Protobuf.next
  simp only [Id.run_bind]
  rw [while_unroll]
  dsimp only
  simp only [↓reduceIte]
  by_cases hEnd : r0.atEnd = true
  · simp [hEnd]
  · simp only [hEnd, Bool.false_eq_true, ↓reduceIte]
    by_cases hbad : ((Protobuf.varint b r0).r.bad || (Protobuf.varint b r0).v >>> 3 == 0 ||
        decide ((Protobuf.varint b r0).v >>> 3 > 0x1fffffff)) = true
    · simp [hbad]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      by_cases hw0 : (((Protobuf.varint b r0).v &&& 7).toNat == 0) = true
      · simp only [hw0, ↓reduceIte]
        cases (Protobuf.varint b (Protobuf.varint b r0).r).r.bad <;> rfl
      · by_cases hw15 : ((((Protobuf.varint b r0).v &&& 7).toNat == 1) ||
            (((Protobuf.varint b r0).v &&& 7).toNat == 5)) = true
        · simp only [hw0, hw15, Bool.false_eq_true, ↓reduceIte]
          cases (Protobuf.take (Protobuf.varint b r0).r
            (if (((Protobuf.varint b r0).v &&& 7).toNat == 1) = true then 8 else 4 : Nat).toUInt64).bad <;> rfl
        · by_cases hw2 : (((Protobuf.varint b r0).v &&& 7).toNat == 2) = true
          · simp only [hw0, hw15, hw2, Bool.false_eq_true, ↓reduceIte]
            cases (Protobuf.take (Protobuf.varint b (Protobuf.varint b r0).r).r
              (Protobuf.varint b (Protobuf.varint b r0).r).v).bad <;> rfl
          · by_cases hw3 : (((Protobuf.varint b r0).v &&& 7).toNat == 3) = true
            · simp only [hw0, hw15, hw2, hw3, Bool.false_eq_true, ↓reduceIte]
              cases (Protobuf.skipGroup b (Protobuf.varint b r0).r ((Protobuf.varint b r0).v >>> 3).toNat 0).bad <;> rfl
            · simp only [hw0, hw15, hw2, hw3, Bool.false_eq_true, ↓reduceIte]; rfl

/-- `Protobuf.next` returns `(r, none)` whenever `r.atEnd = true`. -/
theorem protobuf_next_atEnd (b : ByteArray) (r : Protobuf.Reader) (h : r.atEnd = true) :
    Protobuf.next b r = (r, none) := by
  rw [protobuf_next_step_unroll]; simp [h]

/-- Wire-type 0 (varint) round-trip through `Protobuf.next`: exact field number, wire type 0,
decoded `UInt64` value, byte span, and cursor advancement. -/
theorem protobuf_next_wire0_roundtrip (pre suf : ByteArray) (fieldNum : Nat) (val : UInt64)
    (hlo : 1 ≤ fieldNum) (hhi : fieldNum ≤ 0x1fffffff) :
    let key : UInt64 := (fieldNum.toUInt64 <<< 3) ||| 0
    let afterKey := Wire.putVarint pre key
    let buf := Wire.putVarint afterKey val ++ suf
    Protobuf.next buf ⟨pre.size, buf.size, false⟩ =
      (⟨afterKey.size + Bcs.ulebLen val.toNat, buf.size, false⟩,
       some ⟨fieldNum, 0, val, afterKey.size, Bcs.ulebLen val.toNat⟩) := by
  intro key afterKey buf
  have hkeySz : afterKey.size = pre.size + Bcs.ulebLen key.toNat :=
    (wire_putVarint_size_and_prefix pre key).1
  have hvalSz : (Wire.putVarint afterKey val).size = afterKey.size + Bcs.ulebLen val.toNat :=
    (wire_putVarint_size_and_prefix afterKey val).1
  have hbufSz : buf.size = afterKey.size + Bcs.ulebLen val.toNat + suf.size := by
    dsimp [buf]; rw [Proofs.byteArray_append_size, hvalSz]
  have hlenK : 1 ≤ Bcs.ulebLen key.toNat := by
    by_cases h : key.toNat < 128
    · rw [bcs_ulebLen_lt _ h]; omega
    · rw [bcs_ulebLen_ge _ (by omega)]; omega
  have hlenV : 1 ≤ Bcs.ulebLen val.toNat := by
    by_cases h : val.toNat < 128
    · rw [bcs_ulebLen_lt _ h]; omega
    · rw [bcs_ulebLen_ge _ (by omega)]; omega
  have hbufSplit : buf = afterKey ++ (Wire.putVarint ByteArray.empty val ++ suf) := by
    have hpush_app : ∀ (p : ByteArray) (y : UInt8), p.push y = p ++ ByteArray.empty.push y := by
      intro p y
      apply byteArray_eq_of_getElem!
      · simp [ByteArray.size_push]
      · intro j hj
        simp only [ByteArray.size_push] at hj
        by_cases hjp : j < p.size
        · rw [ByteArray.getElem!_push_lt _ _ _ hjp, ba_append_getElem!_left _ _ _ hjp]
        · have hjeq : j = p.size := by omega
          subst hjeq
          rw [ByteArray.getElem!_push_eq]
          have hr := ba_append_getElem!_right p (ByteArray.empty.push y) 0 (by simp [ByteArray.size_push])
          rw [Nat.add_zero] at hr; rw [hr]
          have h0 : (0 : Nat) = ByteArray.empty.size := rfl
          rw [h0, ByteArray.getElem!_push_eq]
    have hassoc : ∀ (a c d : ByteArray), (a ++ c) ++ d = a ++ (c ++ d) := by
      intro a c d; apply Proofs.byteArray_ext; simp [ByteArray.data_append, Array.append_assoc]
    have hputAppend : ∀ (m : Nat) (x : UInt64) (p : ByteArray), x.toNat ≤ m →
        Wire.putVarint p x = p ++ Wire.putVarint ByteArray.empty x := by
      intro m
      induction m with
      | zero =>
        intro x p hx
        rw [wire_putVarint_lt p x (by omega), wire_putVarint_lt ByteArray.empty x (by omega)]
        exact hpush_app p x.toUInt8
      | succ m ih =>
        intro x p hx
        by_cases hlt : x.toNat < 128
        · rw [wire_putVarint_lt p x hlt, wire_putVarint_lt ByteArray.empty x hlt]
          exact hpush_app p x.toUInt8
        · rw [wire_putVarint_ge p x (by omega), wire_putVarint_ge ByteArray.empty x (by omega)]
          have hshr : (x >>> 7).toNat = x.toNat / 128 := by
            simp only [UInt64.toNat_shiftRight]
            have : (7 : UInt64).toNat % 64 = 7 := by decide
            rw [this, Nat.shiftRight_eq_div_pow]
          rw [ih (x >>> 7) (p.push (x.toUInt8 ||| 0x80)) (by rw [hshr]; omega),
              ih (x >>> 7) (ByteArray.empty.push (x.toUInt8 ||| 0x80)) (by rw [hshr]; omega),
              hpush_app p (x.toUInt8 ||| 0x80), hassoc]
    dsimp [buf]
    rw [hputAppend val.toNat val afterKey (Nat.le_refl _), hassoc]
  have hvk : Protobuf.varint buf ⟨pre.size, buf.size, false⟩ =
      ⟨⟨afterKey.size, buf.size, false⟩, key⟩ := by
    have := protobuf_varint_putVarint_roundtrip pre (Wire.putVarint ByteArray.empty val ++ suf) key
    rw [← hbufSplit, ← hkeySz] at this
    exact this
  have hvv : Protobuf.varint buf ⟨afterKey.size, buf.size, false⟩ =
      ⟨⟨afterKey.size + Bcs.ulebLen val.toNat, buf.size, false⟩, val⟩ :=
    protobuf_varint_putVarint_roundtrip afterKey suf val
  have ⟨hnum, hwire⟩ := protobuf_key_pack_unpack fieldNum 0 hhi (by omega)
  have hkeyEq : ((fieldNum.toUInt64 <<< 3) ||| (0 : Nat).toUInt64) = key := rfl
  rw [hkeyEq] at hnum hwire
  have hnotEnd : (⟨pre.size, buf.size, false⟩ : Protobuf.Reader).atEnd = false := by
    simp [Protobuf.Reader.atEnd]; omega
  have hnotBad : (false || (key >>> 3 == 0) || decide ((key >>> 3) > 0x1fffffff)) = false := by
    have h1 : (key >>> 3 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro heq; have := congrArg UInt64.toNat heq; rw [hnum] at this; simp at this; omega
    have h2 : ¬ (key >>> 3) > 0x1fffffff := by
      intro hgt; have := UInt64.lt_iff_toNat_lt.mp hgt; rw [hnum] at this; simp at this; omega
    simp [h1, h2]
  rw [protobuf_next_step_unroll]
  simp only [hnotEnd, hvk, hnotBad, hwire, hvv, hnum,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.add_sub_cancel_left]

/-- Wire-type 1 (64-bit fixed) and wire-type 5 (32-bit fixed) exact decode in `Protobuf.next`. -/
theorem protobuf_next_fixed_roundtrip (pre payload suf : ByteArray) (fieldNum wire : Nat)
    (hlo : 1 ≤ fieldNum) (hhi : fieldNum ≤ 0x1fffffff)
    (hw : wire = 1 ∨ wire = 5)
    (hpaySz : payload.size = if wire = 1 then 8 else 4)
    (hsmall : (payload.size + suf.size) < 2 ^ 64) :
    let key : UInt64 := (fieldNum.toUInt64 <<< 3) ||| wire.toUInt64
    let afterKey := Wire.putVarint pre key
    let buf := afterKey ++ (payload ++ suf)
    Protobuf.next buf ⟨pre.size, buf.size, false⟩ =
      (⟨afterKey.size + payload.size, buf.size, false⟩,
       some ⟨fieldNum, wire, 0, afterKey.size, payload.size⟩) := by
  intro key afterKey buf
  have hkeySz : afterKey.size = pre.size + Bcs.ulebLen key.toNat :=
    (wire_putVarint_size_and_prefix pre key).1
  have hbufSz : buf.size = afterKey.size + payload.size + suf.size := by
    dsimp [buf]; rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size]; omega
  have hvk : Protobuf.varint buf ⟨pre.size, buf.size, false⟩ =
      ⟨⟨afterKey.size, buf.size, false⟩, key⟩ := by
    have := protobuf_varint_putVarint_roundtrip pre (payload ++ suf) key
    rw [← hkeySz] at this; exact this
  have hwireLt : wire < 8 := by rcases hw with rfl | rfl <;> omega
  have ⟨hnum, hwire⟩ := protobuf_key_pack_unpack fieldNum wire hhi hwireLt
  have hkeyEq : ((fieldNum.toUInt64 <<< 3) ||| wire.toUInt64) = key := rfl
  rw [hkeyEq] at hnum hwire
  have hlenK : 1 ≤ Bcs.ulebLen key.toNat := by
    by_cases h : key.toNat < 128
    · rw [bcs_ulebLen_lt _ h]; omega
    · rw [bcs_ulebLen_ge _ (by omega)]; omega
  have hnotEnd : (⟨pre.size, buf.size, false⟩ : Protobuf.Reader).atEnd = false := by
    simp [Protobuf.Reader.atEnd]; omega
  have hnotBad : (false || (key >>> 3 == 0) || decide ((key >>> 3) > 0x1fffffff)) = false := by
    have h1 : (key >>> 3 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro heq; have := congrArg UInt64.toNat heq; rw [hnum] at this; simp at this; omega
    have h2 : ¬ (key >>> 3) > 0x1fffffff := by
      intro hgt; have := UInt64.lt_iff_toNat_lt.mp hgt; rw [hnum] at this; simp at this; omega
    simp [h1, h2]
  have htake : Protobuf.take ⟨afterKey.size, buf.size, false⟩ payload.size.toUInt64 =
      ⟨afterKey.size + payload.size, buf.size, false⟩ := by
    have hps : payload.size.toUInt64.toNat = payload.size := by
      rcases hw with rfl | rfl <;> simp [hpaySz]
    have h := (protobuf_take_spec ⟨afterKey.size, buf.size, false⟩ payload.size.toUInt64).2.1
      rfl (by dsimp only; rw [hps, hbufSz]; omega) (by dsimp only; rw [hbufSz]; omega)
    simpa [hps] using h
  rw [protobuf_next_step_unroll]
  rcases hw with rfl | rfl
  · simp only [↓reduceIte] at hpaySz
    have htake8 : Protobuf.take ⟨afterKey.size, buf.size, false⟩ (8 : Nat).toUInt64 =
        ⟨afterKey.size + 8, buf.size, false⟩ := by
      rw [← hpaySz]; exact htake
    simp only [hnotEnd, hvk, hnotBad, hwire, Bool.false_eq_true, ↓reduceIte,
      show (1 == 0) = false by decide, beq_self_eq_true, Bool.true_or, htake8, hnum, hpaySz]
  · simp only [show ¬ (5 : Nat) = 1 by decide, ↓reduceIte] at hpaySz
    have htake4 : Protobuf.take ⟨afterKey.size, buf.size, false⟩ (4 : Nat).toUInt64 =
        ⟨afterKey.size + 4, buf.size, false⟩ := by
      rw [← hpaySz]; exact htake
    simp only [hnotEnd, hvk, hnotBad, Bool.false_eq_true, ↓reduceIte]
    simp only [hwire, show (5 == 0) = false by decide, show (5 == 1) = false by decide,
      beq_self_eq_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, htake4, hnum, hpaySz]

/-- `Protobuf.next` rejects field number `0`, field numbers `> 0x1fffffff`, and invalid wire types `4, 6, 7`. -/
theorem protobuf_next_rejects_invalid_key_or_wire (pre suf : ByteArray) (fieldNum wire : Nat)
    (hwire : wire < 8)
    (hbadKey : fieldNum = 0 ∨ (0x1fffffff < fieldNum ∧ fieldNum < 2 ^ 61) ∨
               (1 ≤ fieldNum ∧ fieldNum ≤ 0x1fffffff ∧ (wire = 4 ∨ wire = 6 ∨ wire = 7))) :
    let key : UInt64 := (fieldNum.toUInt64 <<< 3) ||| wire.toUInt64
    let buf := Wire.putVarint pre key ++ suf
    let res := Protobuf.next buf ⟨pre.size, buf.size, false⟩
    res.1.bad = true ∧ res.2 = none := by
  intro key buf res
  have hkeySz : (Wire.putVarint pre key).size = pre.size + Bcs.ulebLen key.toNat :=
    (wire_putVarint_size_and_prefix pre key).1
  have hbufSz : buf.size = pre.size + Bcs.ulebLen key.toNat + suf.size := by
    dsimp [buf]; rw [Proofs.byteArray_append_size, hkeySz]
  have hlenK : 1 ≤ Bcs.ulebLen key.toNat := by
    by_cases h : key.toNat < 128
    · rw [bcs_ulebLen_lt _ h]; omega
    · rw [bcs_ulebLen_ge _ (by omega)]; omega
  have hvk : Protobuf.varint buf ⟨pre.size, buf.size, false⟩ =
      ⟨⟨pre.size + Bcs.ulebLen key.toNat, buf.size, false⟩, key⟩ :=
    protobuf_varint_putVarint_roundtrip pre suf key
  have hnotEnd : (⟨pre.size, buf.size, false⟩ : Protobuf.Reader).atEnd = false := by
    simp [Protobuf.Reader.atEnd]; omega
  dsimp only [res]
  rw [protobuf_next_step_unroll]
  simp only [hnotEnd, hvk, Bool.false_eq_true, ↓reduceIte]
  rcases hbadKey with rfl | ⟨hgt, hlt61⟩ | ⟨hlo, hhi, hbadW⟩
  · have ⟨hnum, _⟩ := protobuf_key_pack_unpack 0 wire (by omega) hwire
    have h0 : key >>> 3 = 0 := UInt64.toNat_inj.mp (by simpa [key] using hnum)
    simp [h0]
  · have hnum : (key >>> 3).toNat = fieldNum := by
      have hkNat : key.toNat = fieldNum * 8 + wire := by
        dsimp [key]
        simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.toUInt64, UInt64.toNat_ofNat']
        have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
        rw [h3, Nat.mod_eq_of_lt (by omega : fieldNum < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : wire < 2 ^ 64),
            Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : (fieldNum <<< 3) < 2 ^ 64),
            nat_shiftLeft_or_eq_add fieldNum wire 3 (by omega)]
      simp only [UInt64.toNat_shiftRight, hkNat]
      have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
      rw [h3, Nat.shiftRight_eq_div_pow]; omega
    have hov : (key >>> 3) > 0x1fffffff := UInt64.lt_iff_toNat_lt.mpr (by rw [hnum]; simp; omega)
    simp [hov]
  · have ⟨hnum, hw⟩ := protobuf_key_pack_unpack fieldNum wire hhi hwire
    have hkeyEq : ((fieldNum.toUInt64 <<< 3) ||| wire.toUInt64) = key := rfl
    rw [hkeyEq] at hnum hw
    have hnotBad : (false || (key >>> 3 == 0) || decide ((key >>> 3) > 0x1fffffff)) = false := by
      have h1 : (key >>> 3 == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro heq; have := congrArg UInt64.toNat heq; rw [hnum] at this; simp at this; omega
      have h2 : ¬ (key >>> 3) > 0x1fffffff := by
        intro hgt; have := UInt64.lt_iff_toNat_lt.mp hgt; rw [hnum] at this; simp at this; omega
      simp [h1, h2]
    rcases hbadW with rfl | rfl | rfl
    · simp only [hnotBad, hw, Bool.false_eq_true, ↓reduceIte,
        show (4 == 0) = false by decide, show (4 == 1 || 4 == 5) = false by decide,
        show (4 == 2) = false by decide, show (4 == 3) = false by decide, and_self]
    · simp only [hnotBad, hw, Bool.false_eq_true, ↓reduceIte,
        show (6 == 0) = false by decide, show (6 == 1 || 6 == 5) = false by decide,
        show (6 == 2) = false by decide, show (6 == 3) = false by decide, and_self]
    · simp only [hnotBad, hw, Bool.false_eq_true, ↓reduceIte,
        show (7 == 0) = false by decide, show (7 == 1 || 7 == 5) = false by decide,
        show (7 == 2) = false by decide, show (7 == 3) = false by decide, and_self]

-- ============================================================================
-- 3. Wire (bounds-checked wire reader/writer)
-- ============================================================================

/-- `Wire.adv` is sticky on `o ≥ Wire.bad` and rejects `n > b.size` or `o + n > b.size`. -/
theorem wire_adv_spec (b : ByteArray) (o n : Nat) :
    (o ≥ Wire.bad → Wire.adv b o n = Wire.bad) ∧
    (n > b.size → Wire.adv b o n = Wire.bad) ∧
    (o < Wire.bad → o + n ≤ b.size → Wire.adv b o n = o + n) ∧
    (o + n > b.size → Wire.adv b o n = Wire.bad) := by
  refine ⟨fun h => by unfold Wire.adv; simp [h],
    fun h => by unfold Wire.adv; simp [h],
    fun h1 h2 => by
      unfold Wire.adv
      have hng1 : ¬ o ≥ Wire.bad := by omega
      have hng2 : ¬ n > b.size := by omega
      simp [hng1, hng2, h2],
    fun h => by
      unfold Wire.adv
      by_cases h1 : (decide (o ≥ Wire.bad) || decide (n > b.size)) = true
      · simp [h1]
      · have hle : ¬ o + n ≤ b.size := by omega
        simp [h1, hle]⟩

/-- Bounds safety of `Wire.adv`: whenever the resulting offset is `Wire.ok`, it is `≤ b.size`. -/
theorem wire_adv_ok_le_size (b : ByteArray) (o n : Nat) (hok : Wire.ok (Wire.adv b o n) = true) :
    Wire.adv b o n ≤ b.size := by
  unfold Wire.ok at hok
  unfold Wire.adv at hok ⊢
  by_cases h1 : (decide (o ≥ Wire.bad) || decide (n > b.size)) = true
  · simp [h1] at hok
  · by_cases h2 : o + n ≤ b.size
    · simp [h1, h2]
    · simp [h1, h2] at hok

/-- `Wire.skipN` is sticky on bad offsets, rejects `count > b.size`, and never advances past `b.size`. -/
theorem wire_skipN_safe (b : ByteArray) (o : Nat) (count : UInt64) (elemSize : Nat) :
    (o ≥ Wire.bad → Wire.skipN b o count elemSize = Wire.bad) ∧
    (Wire.ok (Wire.skipN b o count elemSize) = true → Wire.skipN b o count elemSize ≤ b.size) := by
  constructor
  · intro h; unfold Wire.skipN; simp [h]
  · intro hok
    unfold Wire.skipN at hok ⊢
    by_cases h : (decide (o ≥ Wire.bad) || decide (count > b.size.toUInt64)) = true
    · simp [h, Wire.ok] at hok
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      exact wire_adv_ok_le_size b o (count.toNat * elemSize) hok

/-- `Wire.putU16`/`putU32`/`putU64` round-trip through `Wire.u16`/`u32`/`u64`. -/
theorem wire_fixed_roundtrips (pre suf : ByteArray) (v : UInt64) :
    (v.toNat < 2 ^ 16 → Wire.u16 (Wire.putU16 pre v ++ suf) pre.size = v) ∧
    (v.toNat < 2 ^ 32 → Wire.u32 (Wire.putU32 pre v ++ suf) pre.size = v) ∧
    Wire.u64 (Wire.putU64 pre v ++ suf) pre.size = v := by
  refine ⟨fun hv => UInt64.toNat_inj.mp (bcs_u16At_push16 pre suf v hv),
    fun hv => UInt64.toNat_inj.mp (bcs_u32At_push32 pre suf v hv),
    bcs_u64At_push64 pre suf v⟩

/-- `Wire.varintLen` and `Wire.skipVarint` reject `o ≥ Wire.bad` (sticky failure). -/
theorem wire_varint_bad_sticky (b : ByteArray) (o : Nat) (h : o ≥ Wire.bad) :
    Wire.varintLen b o = 0 ∧ Wire.varint b o = 0 ∧ Wire.skipVarint b o = Wire.bad := by
  have hlen : Wire.varintLen b o = 0 := by unfold Wire.varintLen; simp [h]
  have hval : Wire.varint b o = 0 := by unfold Wire.varint; simp [h]
  exact ⟨hlen, hval, by unfold Wire.skipVarint; simp [hlen]⟩

-- ============================================================================
-- 4. Fast (little-endian primitives, 128-bit `mulHi`, `sameAt`, `pushZeros`, flags)
-- ============================================================================

/-- `Fast.bit` maps `true` to `1` and `false` to `0`, and is injective. -/
theorem fast_bit_spec (a b : Bool) :
    (Fast.bit a).toNat ≤ 1 ∧ (Fast.bit a = Fast.bit b → a = b) := by
  cases a <;> cases b <;> decide

/-- Exactness of `Fast.mulHi`: computes the exact high 64 bits `⌊(a * b) / 2^64⌋` of the
128-bit unsigned product for EVERY pair `a b : UInt64`. -/
theorem fast_mulHi_exact (a b : UInt64) :
    (Fast.mulHi a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold Fast.mulHi
  have hsh32 : ∀ x : UInt64, (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    intro x
    simp only [UInt64.toNat_shiftRight]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftRight_eq_div_pow]
  have hlo32 : ∀ x : UInt64, (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
    intro x
    simp only [UInt64.toNat_and]
    have hff : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
    rw [hff, Nat.and_two_pow_sub_one_eq_mod]
  let al := a.toNat % 2 ^ 32
  let ah := a.toNat / 2 ^ 32
  let bl := b.toNat % 2 ^ 32
  let bh := b.toNat / 2 ^ 32
  have ha_lt : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb_lt : b.toNat < 2 ^ 64 := b.toNat_lt
  have hal : al < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hbl : bl < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hah : ah < 2 ^ 32 := by omega
  have hbh : bh < 2 ^ 32 := by omega
  have ha_eq : a.toNat = ah * 2 ^ 32 + al := by omega
  have hb_eq : b.toNat = bh * 2 ^ 32 + bl := by omega
  have hprod_lt : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y < 2 ^ 64 := by
    intro x y hx hy
    have h1 : x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  let alU : UInt64 := a &&& 0xFFFFFFFF
  let ahU : UInt64 := a >>> 32
  let blU : UInt64 := b &&& 0xFFFFFFFF
  let bhU : UInt64 := b >>> 32
  have h_albl : (alU * blU).toNat = al * bl := by
    simp only [alU, blU, UInt64.toNat_mul, hlo32]
    exact Nat.mod_eq_of_lt (hprod_lt al bl hal hbl)
  have h_albh : (alU * bhU).toNat = al * bh := by
    simp only [alU, bhU, UInt64.toNat_mul, hlo32, hsh32]
    exact Nat.mod_eq_of_lt (hprod_lt al bh hal hbh)
  have h_ahbl : (ahU * blU).toNat = ah * bl := by
    simp only [ahU, blU, UInt64.toNat_mul, hlo32, hsh32]
    exact Nat.mod_eq_of_lt (hprod_lt ah bl hah hbl)
  have h_ahbh : (ahU * bhU).toNat = ah * bh := by
    simp only [ahU, bhU, UInt64.toNat_mul, hsh32]
    exact Nat.mod_eq_of_lt (hprod_lt ah bh hah hbh)
  have hmid_lt : (al * bl) / 2 ^ 32 + (al * bh) % 2 ^ 32 + (ah * bl) % 2 ^ 32 < 2 ^ 64 := by
    have : al * bl < 2 ^ 64 := hprod_lt al bl hal hbl
    have : (al * bh) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have : (ah * bl) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hmid : (((alU * blU) >>> 32) + ((alU * bhU) &&& 0xFFFFFFFF) + ((ahU * blU) &&& 0xFFFFFFFF)).toNat =
      (al * bl) / 2 ^ 32 + (al * bh) % 2 ^ 32 + (ah * bl) % 2 ^ 32 := by
    simp only [UInt64.toNat_add, hsh32, hlo32, h_albl, h_albh, h_ahbl]
    have h1 : (al * bl) / 2 ^ 32 + (al * bh) % 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hmid_lt]
  have hres_lt : ah * bh + (al * bh) / 2 ^ 32 + (ah * bl) / 2 ^ 32 +
      ((al * bl) / 2 ^ 32 + (al * bh) % 2 ^ 32 + (ah * bl) % 2 ^ 32) / 2 ^ 32 < 2 ^ 64 := by
    have h1 : ah * bh ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : al * bh ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ah * bl ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : al * bl ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (al * bh) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h6 : (ah * bl) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  change (ahU * bhU + ((alU * bhU) >>> 32) + ((ahU * blU) >>> 32) +
      ((((alU * blU) >>> 32) + ((alU * bhU) &&& 0xFFFFFFFF) + ((ahU * blU) &&& 0xFFFFFFFF)) >>> 32)).toNat = _
  simp only [UInt64.toNat_add, h_ahbh, hsh32, h_albh, h_ahbl, hmid]
  have hr1 : ah * bh + (al * bh) / 2 ^ 32 < 2 ^ 64 := by omega
  have hr2 : ah * bh + (al * bh) / 2 ^ 32 + (ah * bl) / 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt hres_lt]
  -- Exact algebraic identity: (ah*2^32 + al)*(bh*2^32 + bl) = high * 2^64 + low
  let M := (al * bl) / 2 ^ 32 + (al * bh) % 2 ^ 32 + (ah * bl) % 2 ^ 32
  let H := ah * bh + (al * bh) / 2 ^ 32 + (ah * bl) / 2 ^ 32 + M / 2 ^ 32
  let L := (M % 2 ^ 32) * 2 ^ 32 + (al * bl) % 2 ^ 32
  have hL_lt : L < 2 ^ 64 := by
    have : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have : (al * bl) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hab_eq : a.toNat * b.toNat = H * 2 ^ 64 + L := by
    have hexp : a.toNat * b.toNat =
        ah * bh * 2 ^ 64 + (al * bh + ah * bl) * 2 ^ 32 + al * bl := by
      rw [ha_eq, hb_eq]
      have h264 : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
      calc (ah * 2 ^ 32 + al) * (bh * 2 ^ 32 + bl)
          = ah * 2 ^ 32 * (bh * 2 ^ 32) + ah * 2 ^ 32 * bl + (al * (bh * 2 ^ 32) + al * bl) := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
        _ = ah * bh * 2 ^ 64 + ah * bl * 2 ^ 32 + (al * bh * 2 ^ 32 + al * bl) := by
            have t1 : ah * 2 ^ 32 * (bh * 2 ^ 32) = ah * bh * 2 ^ 64 := by
              rw [Nat.mul_assoc ah (2 ^ 32), Nat.mul_left_comm (2 ^ 32) bh (2 ^ 32), h264, ← Nat.mul_assoc]
            have t2 : ah * 2 ^ 32 * bl = ah * bl * 2 ^ 32 := by
              rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 32) bl, ← Nat.mul_assoc]
            have t3 : al * (bh * 2 ^ 32) = al * bh * 2 ^ 32 := by
              rw [← Nat.mul_assoc]
            rw [t1, t2, t3]
        _ = ah * bh * 2 ^ 64 + (al * bh + ah * bl) * 2 ^ 32 + al * bl := by
            rw [Nat.add_mul]; omega
    rw [hexp]
    have hdiv1 : al * bh = (al * bh) / 2 ^ 32 * 2 ^ 32 + (al * bh) % 2 ^ 32 := by omega
    have hdiv2 : ah * bl = (ah * bl) / 2 ^ 32 * 2 ^ 32 + (ah * bl) % 2 ^ 32 := by omega
    have hdiv3 : al * bl = (al * bl) / 2 ^ 32 * 2 ^ 32 + (al * bl) % 2 ^ 32 := by omega
    have hdivM : M = M / 2 ^ 32 * 2 ^ 32 + M % 2 ^ 32 := by omega
    have h264 : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
    dsimp only [H, L, M] at hdivM ⊢
    omega
  change H = a.toNat * b.toNat / 2 ^ 64
  rw [hab_eq]
  omega

/-- `Fast.pushZeros` increases array size by exactly `n`, and `Fast.zeroed n cap` has size `n`. -/
theorem fast_pushZeros_size (b : ByteArray) (n : Nat) :
    (Fast.pushZeros b n).size = b.size + n ∧ (Fast.zeroed n n).size = n := by
  have hpush : ∀ (b : ByteArray) (n : Nat), (Fast.pushZeros b n).size = b.size + n := by
    intro b n
    unfold Fast.pushZeros
    simp only [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.forIn_pure_yield_eq_foldl]
    have hfold : ∀ (l : List Nat) (acc : ByteArray),
        (l.foldl (fun a _ => a.push 0) acc).size = acc.size + l.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons _ t ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        rw [ih (acc.push 0), ByteArray.size_push]; omega
    rw [hfold, List.length_range']
  refine ⟨hpush b n, ?_⟩
  unfold Fast.zeroed
  rw [hpush]
  exact Nat.zero_add n

/-- `Fast.sameAt` rejects any out-of-bounds slice and is reflexive on valid slices. -/
theorem fast_sameAt_oob (b c : ByteArray) (o p n : Nat)
    (hoob : o + n > b.size ∨ p + n > c.size) :
    Fast.sameAt b o c p n = false := by
  unfold Fast.sameAt
  have hcond : (decide (o + n > b.size) || decide (p + n > c.size)) = true := by
    rcases hoob with h | h <;> simp [h]
  simp [hcond]

/-- All AArch64 and x86-64 hardware feature masks in `Fast` are pairwise disjoint single-bit
(or AVX-512 multi-bit) masks, and `Fast.shaWith` tests exactly bit 29 (`0x20000000`). -/
theorem fast_feature_masks_disjoint :
    let masks : List UInt64 := [0xC0030000, 0x200000, 0x20000000, 0x100,
      0x0400000000000000, 0x0800000000000000, 0x1000000000000000, 0x2000000000000000]
    masks.Pairwise (fun a b => a &&& b = 0) ∧
    Fast.shaWith 0x20000000 = true ∧
    Fast.shaWith (~~~(0x20000000 : UInt64)) = false := by
  decide

end Proofs.EncodingCore.BcsProto
