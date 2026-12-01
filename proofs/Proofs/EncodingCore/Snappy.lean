import Proofs.Prelude
import Encoding.Snappy

/-!
# Formal Verification of `Encoding.Snappy`

Proves real, kernel-checked properties directly on the production Snappy compression and
decompression definitions in `lib/Encoding/Snappy.lean`:

- Exact 10-byte framed stream identifier (`\xff\x06\x00\x00sNaPpY`).
- `maxCompressedLen` lower bound (`≥ 32 + n`), monotonicity, and exact match with
  `maxCompressBlockSize = 76490` at `maxBlockSize = 65536`.
- Varint EOF rejection (`readVarintSlice`) and universal 1- and 2-byte `pushVarint` →
  `readVarintSlice` round-trip (`v < 16384`).
- `blockLenSlice` 32-bit uncompressed length bound (`≤ 0xFFFFFFFF`).
- **Universal zip-bomb / output-cap safety** for BOTH raw blocks
  (`snappy_decompressBlockSlice_maxOut_safe`) and framed streams
  (`snappy_decompressFrame_maxOut_safe`).
- Empty and universal short-block (`1 ≤ src.size < 17`) `compressBlock` → `decompressBlock`
  round-trip, plus empty framed stream round-trip.

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`.
-/

namespace Proofs.EncodingCore.Snappy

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

private theorem id_bind_rule {α β : Type} (P : α → Prop) {Q : β → Prop}
    {m : Id α} {k : α → Id β} (hm : P m.run) (hk : ∀ a, P a → Q (k a).run) :
    Q (m >>= k).run := hk m.run hm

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

private theorem ba_copySlice_size_at_end (src dest : ByteArray) (srcOff len : Nat) :
    (src.copySlice srcOff dest dest.size len).size =
      dest.size + min len (src.size - srcOff) := by
  unfold ByteArray.copySlice
  simp only [ByteArray.size, Array.size_append, Array.size_extract]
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

private theorem nat_or_two_pow_ge (x k : Nat) : 2 ^ k ≤ (x ||| 2 ^ k) := by
  have hbit : (x ||| 2 ^ k).testBit k = true := by
    rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
  have hmod : (x ||| 2 ^ k) / 2 ^ k % 2 = 1 := by simpa using hbit
  have hdiv : 1 ≤ (x ||| 2 ^ k) / 2 ^ k := by
    cases h : (x ||| 2 ^ k) / 2 ^ k with
    | zero => simp [h] at hmod
    | succ _ => omega
  calc 2 ^ k = 2 ^ k * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ k * ((x ||| 2 ^ k) / 2 ^ k) := Nat.mul_le_mul_left _ hdiv
    _ ≤ (x ||| 2 ^ k) := Nat.mul_div_le _ _

private theorem nat_or_pow_and_mask (x k : Nat) :
    ((x ||| 2 ^ k) &&& (2 ^ k - 1)) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases hi : i < k
  · have hne : k ≠ i := by omega
    simp only [hi, hne, decide_true, decide_false, Bool.or_false, Bool.and_true, Bool.true_and]
  · simp only [hi, decide_false, Bool.and_false, Bool.false_and]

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
-- Encoding.Snappy Theorems
-- ============================================================================

/-- `Snappy.streamIdentifier` is the exact 10-byte framed stream magic `\xff\x06\x00\x00sNaPpY`. -/
theorem snappy_streamIdentifier_spec :
    Snappy.streamIdentifier.size = 10 ∧
    Snappy.streamIdentifier =
      ByteArray.mk #[0xFF, 0x06, 0x00, 0x00, 0x73, 0x4E, 0x61, 0x50, 0x70, 0x59] := by
  decide

/-- `Snappy.maxCompressedLen` bounds uncompressed length (`≥ 32 + n`), is monotone, and matches
`Snappy.maxCompressBlockSize = 76490` at `Snappy.maxBlockSize = 65536`. -/
theorem snappy_maxCompressedLen_bounds (n m : Nat) (h : n ≤ m) :
    32 + n ≤ Snappy.maxCompressedLen n ∧
    Snappy.maxCompressedLen n ≤ Snappy.maxCompressedLen m ∧
    Snappy.maxCompressedLen Snappy.maxBlockSize = Snappy.maxCompressBlockSize := by
  unfold Snappy.maxCompressedLen Snappy.maxBlockSize Snappy.maxCompressBlockSize
  omega

/-- `Snappy.readVarintSlice` fails on any empty or inverted slice `stop ≤ off`. -/
theorem snappy_readVarintSlice_eof (b : ByteArray) (off stop : Nat) (h : stop ≤ off) :
    Snappy.readVarintSlice b off stop = ⟨0, off, false⟩ := by
  unfold Snappy.readVarintSlice
  simp only [Id.run_bind]
  rw [while_unroll]
  have hnot : ¬ off < stop := by omega
  simp [hnot]

/-- `Snappy.pushVarint` writes 1 byte for `v < 0x80` and `readVarintSlice` recovers `v` exactly. -/
theorem snappy_varint_roundtrip_1byte (pre suf : ByteArray) (v : UInt64) (hv : v < 0x80) :
    let enc := Snappy.pushVarint pre v
    enc = pre.push v.toUInt8 ∧
    Snappy.readVarintSlice (enc ++ suf) pre.size (enc ++ suf).size = ⟨v, pre.size + 1, true⟩ := by
  have henc : Snappy.pushVarint pre v = pre.push v.toUInt8 := by
    unfold Snappy.pushVarint
    simp only [Id.run_bind]
    rw [while_unroll]
    have hnot : ¬ v ≥ 0x80 := UInt64.not_le.mpr hv
    simp [hnot]
  refine ⟨henc, ?_⟩
  rw [henc]
  have hvNat : v.toNat < 128 := hv
  have hbyte_eq : (pre.push v.toUInt8 ++ suf)[pre.size]! = v.toUInt8 := by
    rw [ba_append_getElem!_left _ _ _ (by rw [ByteArray.size_push]; omega), ByteArray.getElem!_push_eq]
  have hbyte_lt : v.toUInt8 < 0x80 := by
    change v.toUInt8.toNat < 128
    rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
    exact hvNat
  have hval_eq : (0 : UInt64) ||| ((v.toUInt8 &&& 0x7F).toUInt64 <<< 0) = v := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((0 : UInt64) ||| ((v.toUInt8 &&& 0x7F).toUInt64 <<< 0)).toNat = v.toNat
    have hv256 : v.toNat % 256 = v.toNat := Nat.mod_eq_of_lt (by omega)
    have hv64 : v.toNat % 2 ^ 64 = v.toNat := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt8.toNat_and,
      UInt64.toNat_toUInt8, show (0 : UInt64).toNat = 0 from rfl,
      show (0x7F : UInt8).toNat = 2 ^ 7 - 1 from rfl,
      show (2 ^ 8 : Nat) = 256 from rfl, hv256,
      nat_and_pow_sub_one, show (2 ^ 7 : Nat) = 128 from rfl, Nat.mod_eq_of_lt hvNat,
      show (0 : Nat) % 64 = 0 from rfl, Nat.shiftLeft_zero, hv64, Nat.zero_or]
  unfold Snappy.readVarintSlice
  simp only [Id.run_bind]
  rw [while_unroll]
  have hltSz : pre.size < (pre.push v.toUInt8 ++ suf).size := by
    rw [Proofs.byteArray_append_size, ByteArray.size_push]; omega
  simp only [hltSz, ↓reduceIte, show ¬ (0 : Nat) ≥ 10 by decide, hbyte_eq, hbyte_lt,
    hval_eq, Id.run_pure]

/-- `Snappy.pushVarint` and `Snappy.readVarintSlice` round-trip for ALL 1- and 2-byte varints
(`v < 16384`), covering all Snappy payloads up to 16 KiB (including all short blocks). -/
theorem snappy_varint_roundtrip_u14 (pre suf : ByteArray) (v : UInt64) (hv : v < 16384) :
    let enc := Snappy.pushVarint pre v
    Snappy.readVarintSlice (enc ++ suf) pre.size (enc ++ suf).size = ⟨v, enc.size, true⟩ := by
  by_cases h1 : v < 0x80
  · have ⟨henc, hrt⟩ := snappy_varint_roundtrip_1byte pre suf v h1
    dsimp only
    rw [henc, ByteArray.size_push]
    rw [← henc]
    exact hrt
  · have hge : v ≥ 0x80 := UInt64.not_lt.mp h1
    have hvNat : 128 ≤ v.toNat ∧ v.toNat < 16384 := ⟨hge, hv⟩
    have hvShift_nat : (v >>> 7).toNat = v.toNat / 128 := by
      rw [UInt64.toNat_shiftRight, show (7 : UInt64).toNat % 64 = 7 from rfl, Nat.shiftRight_eq_div_pow]
    have hvShift_lt : v >>> 7 < 0x80 := by
      change (v >>> 7).toNat < 128; rw [hvShift_nat]; omega
    have hvShift_not_ge : ¬ (v >>> 7) ≥ 0x80 := UInt64.not_le.mpr hvShift_lt
    have henc : Snappy.pushVarint pre v = (pre.push (v.toUInt8 ||| 0x80)).push (v >>> 7).toUInt8 := by
      unfold Snappy.pushVarint
      simp only [Id.run_bind]
      rw [while_unroll]
      simp only [hge, ↓reduceIte, Id.run_pure]
      rw [while_unroll]
      simp only [hvShift_not_ge, ↓reduceIte, Id.run_pure]
    dsimp only
    rw [henc]
    have hb0_ge : ¬ (v.toUInt8 ||| 0x80) < 0x80 := by
      have : (v.toUInt8 ||| 0x80).toNat ≥ 128 := by
        rw [UInt8.toNat_or, show (0x80 : UInt8).toNat = 2 ^ 7 from rfl]
        exact nat_or_two_pow_ge v.toUInt8.toNat 7
      exact UInt8.not_lt.mpr this
    have hb1_lt : (v >>> 7).toUInt8 < 0x80 := by
      change (v >>> 7).toUInt8.toNat < 128
      rw [UInt64.toNat_toUInt8, hvShift_nat, Nat.mod_eq_of_lt (by omega)]; omega
    have hget0 : ((pre.push (v.toUInt8 ||| 0x80)).push (v >>> 7).toUInt8 ++ suf)[pre.size]! =
        (v.toUInt8 ||| 0x80) := by
      rw [ba_append_getElem!_left _ _ _ (by rw [ByteArray.size_push, ByteArray.size_push]; omega),
          ByteArray.getElem!_push_lt _ _ _ (by rw [ByteArray.size_push]; omega),
          ByteArray.getElem!_push_eq]
    have hget1 : ((pre.push (v.toUInt8 ||| 0x80)).push (v >>> 7).toUInt8 ++ suf)[pre.size + 1]! =
        (v >>> 7).toUInt8 := by
      rw [ba_append_getElem!_left _ _ _ (by rw [ByteArray.size_push, ByteArray.size_push]; omega),
          show pre.size + 1 = (pre.push (v.toUInt8 ||| 0x80)).size by rw [ByteArray.size_push],
          ByteArray.getElem!_push_eq]
    have hreconstruct :
        ((0 : UInt64) ||| (((v.toUInt8 ||| 0x80) &&& 0x7F).toUInt64 <<< 0)) |||
        (((v >>> 7).toUInt8 &&& 0x7F).toUInt64 <<< (0 + 7)) = v := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (((0 : UInt64) ||| (((v.toUInt8 ||| 0x80) &&& 0x7F).toUInt64 <<< 0)) |||
        (((v >>> 7).toUInt8 &&& 0x7F).toUInt64 <<< (0 + 7))).toNat = v.toNat
      have hlo : (((v.toUInt8 ||| 0x80) &&& 0x7F)).toNat = v.toNat % 128 := by
        rw [UInt8.toNat_and, UInt8.toNat_or, UInt64.toNat_toUInt8,
          show (0x80 : UInt8).toNat = 2 ^ 7 from rfl, show (0x7F : UInt8).toNat = 2 ^ 7 - 1 from rfl,
          nat_or_pow_and_mask, show (2 ^ 8 : Nat) = 256 from rfl, show (2 ^ 7 : Nat) = 128 from rfl]
        exact Nat.mod_mod_of_dvd _ (by decide)
      have hhi : ((v >>> 7).toUInt8 &&& 0x7F).toNat = v.toNat / 128 := by
        rw [UInt8.toNat_and, UInt64.toNat_toUInt8, hvShift_nat,
          show (2 ^ 8 : Nat) = 256 from rfl, Nat.mod_eq_of_lt (by omega),
          show (0x7F : UInt8).toNat = 2 ^ 7 - 1 from rfl, nat_and_pow_sub_one,
          show (2 ^ 7 : Nat) = 128 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hlo64 : (v.toNat % 128) % 2 ^ 64 = v.toNat % 128 := Nat.mod_eq_of_lt (by omega)
      have hhi64 : (v.toNat / 128 * 2 ^ 7) % 2 ^ 64 = v.toNat / 128 * 2 ^ 7 := Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft,
        UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, hlo, hhi,
        show (0 : UInt64).toNat = 0 from rfl, show (0 : Nat) % 64 = 0 from rfl,
        show ((0 : UInt64) + 7).toNat % 64 = 7 from rfl, Nat.shiftLeft_zero,
        hlo64, Nat.zero_or, Nat.shiftLeft_eq, hhi64]
      rw [nat_or_mul_two_pow _ _ 7 (by omega)]
      omega
    unfold Snappy.readVarintSlice
    simp only [Id.run_bind]
    rw [while_unroll]
    have hsz0 : pre.size < ((pre.push (v.toUInt8 ||| 0x80)).push (v >>> 7).toUInt8 ++ suf).size := by
      rw [Proofs.byteArray_append_size, ByteArray.size_push, ByteArray.size_push]; omega
    have hsz1 : pre.size + 1 < ((pre.push (v.toUInt8 ||| 0x80)).push (v >>> 7).toUInt8 ++ suf).size := by
      rw [Proofs.byteArray_append_size, ByteArray.size_push, ByteArray.size_push]; omega
    simp only [hsz0, ↓reduceIte, show ¬ (0 : Nat) ≥ 10 by decide, hget0, hb0_ge, Id.run_pure]
    rw [while_unroll]
    simp only [hsz1, ↓reduceIte, show ¬ (1 : Nat) ≥ 10 by decide, hget1, hb1_lt,
      hreconstruct, ByteArray.size_push, Id.run_pure]

/-- `Snappy.blockLenSlice` never declares an uncompressed length exceeding `0xFFFFFFFF`. -/
theorem snappy_blockLenSlice_bound (b : ByteArray) (off len n : Nat)
    (h : Snappy.blockLenSlice b off len = some n) :
    n ≤ 0xFFFFFFFF := by
  unfold Snappy.blockLenSlice at h
  dsimp only at h
  generalize hr : Snappy.readVarintSlice b off (if off + len ≤ b.size then off + len else b.size) = r at h
  by_cases hbad : (!r.ok || decide (r.val > 0xFFFFFFFF)) = true
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hbad
    have heq := Option.some.inj h
    subst heq
    exact UInt64.not_lt.mp hbad.2

/-- **Universal Snappy Raw-Block Zip-Bomb / Output-Cap Safety**:
For EVERY input buffer `b`, EVERY slice `(off, len)`, and EVERY output cap `maxOut`,
if `Snappy.decompressBlockSlice b off len maxOut` succeeds (`err = ""`), then its output size
satisfies `data.size ≤ maxOut` AND `data.size ≤ 0xFFFFFFFF`. -/
theorem snappy_decompressBlockSlice_maxOut_safe (b : ByteArray) (off len maxOut : Nat)
    (hok : (Snappy.decompressBlockSlice b off len maxOut).err = "") :
    (Snappy.decompressBlockSlice b off len maxOut).data.size ≤ maxOut ∧
    (Snappy.decompressBlockSlice b off len maxOut).data.size ≤ 0xFFFFFFFF := by
  unfold Snappy.decompressBlockSlice at hok ⊢
  by_cases hbounds : (decide (off > b.size) || decide (len > b.size - off)) = true
  · simp [hbounds, Snappy.Result.fail] at hok
  simp only [hbounds, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hhdrEq : Snappy.readVarintSlice b off (off + len) = hdr at hok ⊢
  by_cases hhdr : (!hdr.ok) = true
  · simp only [hhdr, ↓reduceIte, Id.run_pure, Snappy.Result.fail] at hok
    exact absurd hok (by decide)
  simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases hbig : hdr.val > 0xFFFFFFFF
  · simp only [hbig, ↓reduceIte, Id.run_pure, Snappy.Result.fail] at hok
    exact absurd hok (by decide)
  simp only [hbig, ↓reduceIte] at hok ⊢
  have hle32 : hdr.val.toNat ≤ 0xFFFFFFFF := UInt64.not_lt.mp hbig
  by_cases hcap : hdr.val.toNat > maxOut
  · simp only [hcap, ↓reduceIte, Id.run_pure, Snappy.Result.fail] at hok
    exact absurd hok (by decide)
  simp only [hcap, ↓reduceIte] at hok ⊢
  revert hok
  apply id_bind_rule
    (P := fun st : Option Snappy.Result × ByteArray × Nat => ∀ r, st.1 = some r → r.err ≠ "")
    (Q := fun res : Snappy.Result => res.err = "" → res.data.size ≤ maxOut ∧ res.data.size ≤ 0xFFFFFFFF)
  · apply while_ind
      (P := fun st : Option Snappy.Result × ByteArray × Nat => st.1 = none)
      (Q := fun st : Option Snappy.Result × ByteArray × Nat => ∀ r, st.1 = some r → r.err ≠ "")
      (m := fun st => off + len - st.2.2)
    · intro ⟨_, out, s⟩ _
      dsimp only
      apply step_ite
      · intro hs
        apply step_ite
        · intro _
          apply step_ite
          · intro _
            apply step_ite
            · intro _; intro r hr; cases hr; decide
            · intro _; dsimp only [stepPost, Id.run_pure]; exact ⟨rfl, by omega⟩
          · intro _
            apply step_ite
            · intro _; intro r hr; cases hr; decide
            · intro _; apply step_bind; intro _
              apply step_ite
              · intro _; intro r hr; cases hr; decide
              · intro _; dsimp only [stepPost, Id.run_pure]; exact ⟨rfl, by omega⟩
        · intro _
          apply step_ite
          · intro _
            apply step_ite
            · intro _; intro r hr; cases hr; decide
            · intro _
              apply step_ite
              · intro _; intro r hr; cases hr; decide
              · intro _
                apply step_ite
                · intro _; dsimp only [stepPost, Id.run_pure]; exact ⟨rfl, by omega⟩
                · intro _; apply step_bind; intro _; dsimp only [stepPost, Id.run_pure]; exact ⟨rfl, by omega⟩
          · intro _
            apply step_ite
            · intro _
              apply step_ite
              · intro _; intro r hr; cases hr; decide
              · intro _
                apply step_ite
                · intro _; intro r hr; cases hr; decide
                · intro _
                  apply step_ite
                  · intro _; dsimp only [stepPost, Id.run_pure]; exact ⟨rfl, by omega⟩
                  · intro _; apply step_bind; intro _; dsimp only [stepPost, Id.run_pure]; exact ⟨rfl, by omega⟩
            · intro _
              apply step_ite
              · intro _; intro r hr; cases hr; decide
              · intro _
                apply step_ite
                · intro _; intro r hr; cases hr; decide
                · intro _
                  apply step_ite
                  · intro _; dsimp only [stepPost, Id.run_pure]; exact ⟨rfl, by omega⟩
                  · intro _; apply step_bind; intro _; dsimp only [stepPost, Id.run_pure]; exact ⟨rfl, by omega⟩
      · intro _; intro r hr; cases hr
    · rfl
  · intro ⟨ret, out, s⟩ hne
    cases ret with
    | some r =>
      intro hr
      exact absurd hr (hne r rfl)
    | none =>
      by_cases hsz : (out.size != hdr.val.toNat) = true
      · simp only [hsz, ↓reduceIte, Id.run_pure, Snappy.Result.fail]
        intro hbad; exact absurd hbad (by decide)
      · simp only [hsz, Bool.false_eq_true, ↓reduceIte, Id.run_pure, Snappy.Result.ok]
        intro _
        have heq : out.size = hdr.val.toNat := by simpa using hsz
        omega

/-- Empty-input raw Snappy block round-trip (`compressBlock` → `decompressBlock`). -/
theorem snappy_compressBlock_empty_roundtrip (maxOut : Nat) :
    Snappy.compressBlock ByteArray.empty = ByteArray.mk #[0] ∧
    Snappy.decompressBlock (Snappy.compressBlock ByteArray.empty) maxOut =
      Snappy.Result.ok ByteArray.empty := by
  have hc : Snappy.compressBlock ByteArray.empty = ByteArray.mk #[0] := by
    unfold Snappy.compressBlock Snappy.compressBlockSlice
    simp only [Proofs.byteArray_empty_size, beq_self_eq_true, ↓reduceIte, Id.run_pure]
    apply Proofs.byteArray_ext; rfl
  refine ⟨hc, ?_⟩
  rw [hc]
  unfold Snappy.decompressBlock Snappy.decompressBlockSlice
  have hvar : Snappy.readVarintSlice (ByteArray.mk #[0]) 0 1 = ⟨0, 1, true⟩ := by
    have ⟨h1, h2⟩ := snappy_varint_roundtrip_1byte ByteArray.empty ByteArray.empty 0 (by decide)
    rw [h1] at h2
    simpa [show ByteArray.empty.push 0 ++ ByteArray.empty = ByteArray.mk #[0] by decide,
           show (ByteArray.mk #[0]).size = 1 by rfl] using h2
  simp only [show (ByteArray.mk #[0]).size = 1 by rfl, Nat.zero_add, hvar,
    show (0 : UInt64).toNat = 0 from rfl,
    show (decide (0 > 1) || decide (1 > 1 - 0)) = false by decide,
    Bool.false_eq_true, Bool.not_true, ↓reduceIte,
    show ¬ (0 : UInt64) > 0xFFFFFFFF by decide,
    show ¬ (0 : Nat) > maxOut by omega, Id.run_bind]
  rw [while_unroll]
  simp only [show ¬ (1 : Nat) < 1 by omega, ↓reduceIte, Id.run_pure,
    show (ByteArray.emptyWithCapacity (min 0 (1 * 64 + 64))).size = 0 by rfl,
    bne_self_eq_false, Bool.false_eq_true]
  rfl

/-- **Universal Short-Block Snappy Round-Trip**:
For EVERY `src : ByteArray` with `1 ≤ src.size < 17` (`minNonLiteralBlockSize`) and
`src.size ≤ maxOut`, `Snappy.decompressBlock (Snappy.compressBlock src) maxOut = Result.ok src`. -/
theorem snappy_compressBlock_short_roundtrip (src : ByteArray) (maxOut : Nat)
    (hne : 1 ≤ src.size) (hshort : src.size < Snappy.minNonLiteralBlockSize)
    (hcap : src.size ≤ maxOut) :
    Snappy.decompressBlock (Snappy.compressBlock src) maxOut = Snappy.Result.ok src := by
  have hlt17 : src.size < 17 := by unfold Snappy.minNonLiteralBlockSize at hshort; exact hshort
  have htag_le : src.size - 1 ≤ 59 := by omega
  have hv_lt : src.size.toUInt64 < 0x80 := by
    change src.size.toUInt64.toNat < 128
    rw [uint64_toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]; omega
  have hv8 : src.size.toUInt64.toUInt8 = src.size.toUInt8 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change src.size.toUInt64.toUInt8.toNat = src.size.toUInt8.toNat
    rw [UInt64.toNat_toUInt8, uint64_toNat_toUInt64, uint8_toNat_toUInt8,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcomp_eq :
      Snappy.compressBlock src =
        ByteArray.mk #[src.size.toUInt8, ((src.size - 1) <<< 2).toUInt8] ++ src := by
    unfold Snappy.compressBlock Snappy.compressBlockSlice
    have hne0 : (src.size == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, Id.run_bind]
    have hpv := (snappy_varint_roundtrip_1byte
      (ByteArray.emptyWithCapacity (Snappy.maxCompressedLen src.size)) ByteArray.empty
      src.size.toUInt64 hv_lt).1
    rw [hpv]
    rw [while_unroll]
    have hlt0 : 0 < src.size := by omega
    have hltmax : src.size < Snappy.maxBlockSize := by unfold Snappy.maxBlockSize; omega
    simp only [Nat.zero_add, Nat.sub_zero, hlt0, hltmax, ↓reduceIte, Id.run_pure]
    rw [while_unroll]
    simp only [show ¬ src.size < src.size by omega, ↓reduceIte, Id.run_pure]
    unfold Snappy.compressChunk Snappy.emitLiteral
    simp only [hshort, ↓reduceIte, Nat.zero_add, Nat.sub_zero, htag_le, Id.run_pure]
    apply Proofs.byteArray_ext
    unfold ByteArray.copySlice
    have he1 : (ByteArray.emptyWithCapacity (Snappy.maxCompressedLen src.size)).data = #[] := rfl
    rw [hv8]
    have hsz_e : (((ByteArray.emptyWithCapacity (Snappy.maxCompressedLen src.size)).push
        src.size.toUInt8).push ((src.size - 1) <<< 2).toUInt8).size = 2 := by
      rw [ByteArray.size_push, ByteArray.size_push]; rfl
    rw [hsz_e]
    simp only [ByteArray.data_append, ByteArray.data_push, he1]
    have harr : (#[].push src.size.toUInt8).push ((src.size - 1) <<< 2).toUInt8 =
        #[src.size.toUInt8, ((src.size - 1) <<< 2).toUInt8] := rfl
    rw [harr]
    have hsrc_ex : src.data.extract 0 (0 + src.size) = src.data := by
      rw [Nat.zero_add]
      exact Array.extract_eq_self_of_le (Nat.le_refl _)
    have hpre_ex : #[src.size.toUInt8, ((src.size - 1) <<< 2).toUInt8].extract 0 2 =
        #[src.size.toUInt8, ((src.size - 1) <<< 2).toUInt8] := rfl
    have htrail : #[src.size.toUInt8, ((src.size - 1) <<< 2).toUInt8].extract
        (2 + min src.size (src.data.size - 0)) = #[] := by
      rw [Array.extract_eq_empty_iff]
      change 2 ≤ 2 + min src.size (src.data.size - 0)
      omega
    rw [hpre_ex, hsrc_ex, htrail, Array.append_empty]
  rw [hcomp_eq]
  let hdr2 := ByteArray.mk #[src.size.toUInt8, ((src.size - 1) <<< 2).toUInt8]
  change Snappy.decompressBlock (hdr2 ++ src) maxOut = Snappy.Result.ok src
  have hhdr2_sz : hdr2.size = 2 := rfl
  have htot_sz : (hdr2 ++ src).size = 2 + src.size := by rw [Proofs.byteArray_append_size, hhdr2_sz]
  have hvar : Snappy.readVarintSlice (hdr2 ++ src) 0 (2 + src.size) = ⟨src.size.toUInt64, 1, true⟩ := by
    have ⟨h1, h2⟩ := snappy_varint_roundtrip_1byte ByteArray.empty
      (ByteArray.mk #[((src.size - 1) <<< 2).toUInt8] ++ src) src.size.toUInt64 hv_lt
    have hsplit : hdr2 ++ src =
        Snappy.pushVarint ByteArray.empty src.size.toUInt64 ++
          (ByteArray.mk #[((src.size - 1) <<< 2).toUInt8] ++ src) := by
      rw [h1]
      apply Proofs.byteArray_ext
      rw [hv8]
      simp only [hdr2, ByteArray.data_append, ByteArray.data_push]
      rw [← Array.append_assoc]; rfl
    rw [← hsplit, htot_sz] at h2
    simpa [Proofs.byteArray_empty_size] using h2
  have hvalNat : src.size.toUInt64.toNat = src.size := by
    rw [uint64_toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
  have htag_byte : (hdr2 ++ src)[1]! = ((src.size - 1) <<< 2).toUInt8 := by
    rw [ba_append_getElem!_left _ _ _ (by omega)]; rfl
  have htag_nat : ((src.size - 1) <<< 2).toUInt8.toNat = (src.size - 1) * 4 := by
    rw [uint8_toNat_toUInt8, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hkind0 : (((src.size - 1) * 4) &&& 3) = 0 := by
    rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, nat_and_pow_sub_one]; omega
  have hlit_div : ((src.size - 1) * 4) >>> 2 = src.size - 1 := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  unfold Snappy.decompressBlock Snappy.decompressBlockSlice
  simp only [htot_sz, Nat.zero_add, hvar, hvalNat,
    show (decide (0 > 2 + src.size) || decide (2 + src.size > 2 + src.size - 0)) = false by
      simp [Nat.sub_zero],
    Bool.false_eq_true, Bool.not_true, ↓reduceIte,
    show ¬ src.size.toUInt64 > 0xFFFFFFFF by
      change ¬ src.size.toUInt64.toNat > 0xFFFFFFFF
      rw [uint64_toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]; omega,
    show ¬ src.size > maxOut by omega, Id.run_bind]
  rw [while_unroll]
  simp only [show (1 : Nat) < 2 + src.size by omega, ↓reduceIte, htag_byte, htag_nat,
    hkind0, beq_self_eq_true, hlit_div, show src.size - 1 < 60 by omega,
    show src.size - 1 + 1 = src.size by omega,
    show (ByteArray.emptyWithCapacity (min src.size ((2 + src.size) * 64 + 64))).size = 0 by rfl,
    show (decide (src.size > 2 + src.size - (1 + 1)) || decide (src.size > src.size - 0)) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
    Bool.false_eq_true, Id.run_pure]
  rw [while_unroll]
  simp only [show ¬ (1 + 1 + src.size < 2 + src.size) by omega, ↓reduceIte, Id.run_pure]
  have hcopy : (hdr2 ++ src).copySlice (1 + 1)
      (ByteArray.emptyWithCapacity (min src.size ((2 + src.size) * 64 + 64)))
      0 src.size = src := by
    have h0 : (0 : Nat) = (ByteArray.emptyWithCapacity (min src.size ((2 + src.size) * 64 + 64))).size := rfl
    rw [h0, ba_copySlice_slice_into_empty _ _ _ _ (by rw [htot_sz]; omega)]
    apply byteArray_eq_of_getElem!
    · rw [ba_extract_size _ _ _ (by omega) (by rw [htot_sz]; omega)]; omega
    · intro i hi
      rw [ba_extract_size _ _ _ (by omega) (by rw [htot_sz]; omega)] at hi
      rw [ba_extract_getElem! _ _ _ i (by omega) (by rw [htot_sz]; omega)]
      have heq : 1 + 1 + i = hdr2.size + i := by rw [hhdr2_sz]
      rw [heq, ba_append_getElem!_right _ _ _ (by omega)]
  rw [hcopy]
  simp [Snappy.Result.ok]

/-- Empty-input Snappy framed stream round-trip (`compressFrame` → `decompressFrame`). -/
theorem snappy_frame_empty_roundtrip (maxOut : Nat) :
    Snappy.compressFrame ByteArray.empty = ByteArray.empty ∧
    Snappy.decompressFrame ByteArray.empty maxOut = Snappy.Result.ok ByteArray.empty := by
  constructor
  · unfold Snappy.compressFrame; simp
  · unfold Snappy.decompressFrame
    simp only [Proofs.byteArray_empty_size, Id.run_bind]
    rw [while_unroll]
    simp only [show ¬ (0 : Nat) < 0 by omega, ↓reduceIte, Id.run_pure, Snappy.Result.ok]
    rfl

/-- **Universal Snappy Framed-Stream Zip-Bomb / Output-Cap Safety**:
For EVERY framed input `input : ByteArray` and EVERY `maxOut : Nat`, if
`Snappy.decompressFrame input maxOut` succeeds (`err = ""`), then its output size satisfies
`data.size ≤ maxOut`. -/
theorem snappy_decompressFrame_maxOut_safe (input : ByteArray) (maxOut : Nat)
    (hok : (Snappy.decompressFrame input maxOut).err = "") :
    (Snappy.decompressFrame input maxOut).data.size ≤ maxOut := by
  unfold Snappy.decompressFrame at hok ⊢
  revert hok
  apply id_bind_rule
    (P := fun st : Option Snappy.Result × ByteArray × Nat × Bool =>
      (∀ r, st.1 = some r → r.err ≠ "") ∧ (st.1 = none → st.2.1.size ≤ maxOut))
    (Q := fun res : Snappy.Result => res.err = "" → res.data.size ≤ maxOut)
  · apply while_ind
      (P := fun st : Option Snappy.Result × ByteArray × Nat × Bool =>
        st.1 = none ∧ st.2.1.size ≤ maxOut)
      (Q := fun st => (∀ r, st.1 = some r → r.err ≠ "") ∧ (st.1 = none → st.2.1.size ≤ maxOut))
      (m := fun st => input.size - st.2.2.1)
    · intro ⟨_, out, p, seenIdent⟩ ⟨_, houtLe⟩
      dsimp only at houtLe ⊢
      apply step_ite
      · intro hp
        apply step_ite
        · intro _; exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
        · intro hnot4
          have hbody : ∀ (seen' : Bool),
              let ty := input[p]!.toNat
              let len := input[p + 1]!.toNat ||| (input[p + 2]!.toNat <<< 8) ||| (input[p + 3]!.toNat <<< 16)
              stepPost
                (fun s' => (s'.1 = none ∧ s'.2.1.size ≤ maxOut) ∧ input.size - s'.2.2.1 < input.size - p)
                (fun s' => (∀ r, s'.1 = some r → r.err ≠ "") ∧ (s'.1 = none → s'.2.1.size ≤ maxOut))
                (Id.run (do
                  if len > Snappy.maxCompressBlockSize then
                    return ForInStep.done (some (Snappy.Result.fail "unsupported chunk"), out, p, seen')
                  let p1 := p + 4
                  if input.size - p1 < len then
                    return ForInStep.done (some (Snappy.Result.fail "corrupt"), out, p1, seen')
                  let bodyOff := p1
                  let p2 := p1 + len
                  if ty == 0xFF then
                    if len != 6 || !Fast.sameAt input bodyOff Snappy.streamIdentifier 4 6 then
                      return ForInStep.done (some (Snappy.Result.fail "stream header"), out, p2, seen')
                    return ForInStep.yield (none, out, p2, seen')
                  else if ty >= 0x02 && ty <= 0x7F then
                    return ForInStep.done (some (Snappy.Result.fail "unsupported chunk"), out, p2, seen')
                  else if ty >= 0x80 && ty <= 0xFE then
                    return ForInStep.yield (none, out, p2, seen')
                  else if ty == 0x01 then
                    if len < 4 then
                      return ForInStep.done (some (Snappy.Result.fail "unsupported chunk"), out, p2, seen')
                    let n := len - 4
                    if n > Snappy.maxBlockSize then
                      return ForInStep.done (some (Snappy.Result.fail "unsupported chunk"), out, p2, seen')
                    let expect := (Fast.le32 input bodyOff).toUInt32
                    if Snappy.crc32cMasked input (bodyOff + 4) n != expect then
                      return ForInStep.done (some (Snappy.Result.fail "checksum"), out, p2, seen')
                    if n > maxOut - out.size then
                      return ForInStep.done (some (Snappy.Result.fail "too large"), out, p2, seen')
                    let out' := input.copySlice (bodyOff + 4) out out.size n
                    return ForInStep.yield (none, out', p2, seen')
                  else
                    if len < 4 then
                      return ForInStep.done (some (Snappy.Result.fail "unsupported chunk"), out, p2, seen')
                    let expect := (Fast.le32 input bodyOff).toUInt32
                    let blkOff := bodyOff + 4
                    let blkLen := len - 4
                    match Snappy.blockLenSlice input blkOff blkLen with
                    | none =>
                      return ForInStep.done (some (Snappy.Result.fail "corrupt"), out, p2, seen')
                    | some dn =>
                      if dn > Snappy.maxBlockSize then
                        return ForInStep.done (some (Snappy.Result.fail "unsupported chunk"), out, p2, seen')
                      if dn > maxOut - out.size then
                        return ForInStep.done (some (Snappy.Result.fail "too large"), out, p2, seen')
                      let r := Snappy.decompressBlockSlice input blkOff blkLen dn
                      if r.err != "" then
                        return ForInStep.done (some r, out, p2, seen')
                      if Snappy.crc32cMasked r.data 0 r.data.size != expect then
                        return ForInStep.done (some (Snappy.Result.fail "checksum"), out, p2, seen')
                      let out' := r.data.copySlice 0 out out.size r.data.size
                      return ForInStep.yield (none, out', p2, seen'))) := by
            intro seen'
            dsimp only
            apply step_ite
            · intro _; exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
            · intro _
              apply step_ite
              · intro _; exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
              · intro _
                apply step_ite
                · intro _
                  apply step_ite
                  · intro _; exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                  · intro _; dsimp only [stepPost, Id.run_pure]; exact ⟨⟨rfl, houtLe⟩, by omega⟩
                · intro _
                  apply step_ite
                  · intro _; exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                  · intro _
                    apply step_ite
                    · intro _; dsimp only [stepPost, Id.run_pure]; exact ⟨⟨rfl, houtLe⟩, by omega⟩
                    · intro _
                      apply step_ite
                      · intro _
                        apply step_ite
                        · intro _; exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                        · intro _
                          apply step_ite
                          · intro _; exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                          · intro _
                            split
                            · exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                            · split
                              · exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                              · rename_i hnotOver
                                dsimp only [stepPost, Id.run_pure]
                                refine ⟨⟨rfl, ?_⟩, by omega⟩
                                rw [ba_copySlice_size_at_end]; omega
                      · intro _
                        apply step_ite
                        · intro _; exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                        · intro _
                          split
                          · exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                          · rename_i dn _
                            split
                            · exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                            · split
                              · exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                              · rename_i hdnCap
                                split
                                · rename_i herr
                                  refine ⟨fun r hr => ?_, fun h => by cases h⟩
                                  cases hr
                                  simpa using herr
                                · rename_i hokBlk
                                  split
                                  · exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
                                  · dsimp only [stepPost, Id.run_pure]
                                    refine ⟨⟨rfl, ?_⟩, by omega⟩
                                    let blen := (input[p + 1]!.toNat ||| input[p + 2]!.toNat <<< 8 ||| input[p + 3]!.toNat <<< 16) - 4
                                    have hokBlk' : (Snappy.decompressBlockSlice input (p + 4 + 4) blen dn).err = "" := by
                                      simpa using hokBlk
                                    have hszBlk := (snappy_decompressBlockSlice_maxOut_safe input (p + 4 + 4) blen dn hokBlk').1
                                    dsimp only [blen] at hszBlk
                                    rw [ba_copySlice_size_at_end]; omega
          apply step_ite
          · intro _
            apply step_ite
            · intro _; exact ⟨fun r hr => by cases hr; decide, fun h => by cases h⟩
            · intro _; exact hbody true
          · intro _; exact hbody seenIdent
      · intro _; exact ⟨(fun r hr => by cases hr), fun _ => houtLe⟩
    · exact ⟨rfl, by simp [ByteArray.emptyWithCapacity]; exact Nat.zero_le _⟩
  · intro ⟨ret, out, p, seen⟩ ⟨hne, hle⟩
    cases ret with
    | some r => intro hr; exact absurd hr (hne r rfl)
    | none => intro _; exact hle rfl

end Proofs.EncodingCore.Snappy
