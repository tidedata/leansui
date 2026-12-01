import Proofs.Prelude
import Move.Gas
import Move.Value

/-!
# Formal Verification of `Move.Gas` and `Move.Value`

Pure Lean 4 kernel-checked proofs (zero `sorry`, zero custom `axiom`, zero `native_decide`)
covering:
1. Exact 128-bit multiplication split (`Fast.mulHi`) and little-endian byte serialization
   round-trips (`Fast.push16/32/64` vs `Fast.le16/32/64`).
2. `Move.Gas`: saturating `UInt64` arithmetic exact specs, `GasMeter` initialization,
   `deductGas` conservation / monotonicity / OOG / additivity, stack & instruction counter
   high-water marks and overflow checks, and full `GasMeter.charge` gas conservation and
   monotonicity.
3. `Move.Value`: integer width bounds (`u8..u256`), tag discrimination, arena heap allocation
   monotonicity and box/slot/field reference round-trips, vector length invariants, exact
   128-bit and 256-bit checked arithmetic (`Add`/`Sub`/`Mul`/`Shl`/`Shr`/`DivMod`/`Cmp`),
   and exact narrowing/widening cast range checks (`u256ToInt` / `intToU256`).
-/

namespace Proofs.Move.GasValue

open Move.Gas
open Move.Value

-- ============================================================================
-- Section 1: Pure Kernel Foundations (`Fast.mulHi`, LE byte round-trips)
-- ============================================================================

private theorem u64_lt (x : UInt64) : x.toNat < 2 ^ 64 := x.toNat_lt_size

private theorem u64_le_refl (x : UInt64) : x ≤ x :=
  UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)

private theorem u64_le_trans {a b c : UInt64} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp h1) (UInt64.le_iff_toNat_le.mp h2))

private theorem nat_toUInt64_toNat (n : Nat) : n.toUInt64.toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

private theorem nat_lor_eq_add_of_shift {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have h0 : (b * 2 ^ k).testBit i = false := by
      rw [Nat.testBit_mul_two_pow]
      simp [Nat.not_le.mpr hi]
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
    have h1 : ∀ x : Nat, (1 &&& x) = x % 2 := by
      intro x; rw [Nat.and_comm, Nat.and_one_is_mod]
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

private theorem nat_lor_shift_comm {a b k : Nat} (ha : a < 2 ^ k) :
    (b * 2 ^ k) ||| a = b * 2 ^ k + a := by
  rw [Nat.or_comm, nat_lor_eq_add_of_shift ha, Nat.add_comm]

/-- Exact 128-bit product identity for `Fast.mulHi`:
`(Fast.mulHi a b).toNat * 2^64 + (a * b).toNat = a.toNat * b.toNat`. -/
theorem mulHi_exact (a b : UInt64) :
    (Fast.mulHi a b).toNat * 2 ^ 64 + (a * b).toNat = a.toNat * b.toNat := by
  unfold Fast.mulHi
  have ha : a.toNat < 2 ^ 64 := u64_lt a
  have hb : b.toNat < 2 ^ 64 := u64_lt b
  let al := a.toNat % 2 ^ 32
  let ah := a.toNat / 2 ^ 32
  let bl := b.toNat % 2 ^ 32
  let bh := b.toNat / 2 ^ 32
  have hal : al < 2 ^ 32 := Nat.mod_lt _ (by omega)
  have hah : ah < 2 ^ 32 := by omega
  have hbl : bl < 2 ^ 32 := Nat.mod_lt _ (by omega)
  have hbh : bh < 2 ^ 32 := by omega
  have ha_eq : a.toNat = ah * 2 ^ 32 + al := by omega
  have hb_eq : b.toNat = bh * 2 ^ 32 + bl := by omega
  let ual : UInt64 := a &&& 0xFFFFFFFF
  let uah : UInt64 := a >>> 32
  let ubl : UInt64 := b &&& 0xFFFFFFFF
  let ubh : UInt64 := b >>> 32
  have h_al : ual.toNat = al := by
    dsimp only [ual]; rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 32
  have h_ah : uah.toNat = ah := by
    dsimp only [uah]; rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow a.toNat 32
  have h_bl : ubl.toNat = bl := by
    dsimp only [ubl]; rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 32
  have h_bh : ubh.toNat = bh := by
    dsimp only [ubh]; rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow b.toNat 32
  have hp_ll_lt : al * bl < 2 ^ 64 := by
    have : al * bl ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp_lh_lt : al * bh < 2 ^ 64 := by
    have : al * bh ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp_hl_lt : ah * bl < 2 ^ 64 := by
    have : ah * bl ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp_hh_lt : ah * bh < 2 ^ 64 := by
    have : ah * bh ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h_ll : (ual * ubl).toNat = al * bl := by
    rw [UInt64.toNat_mul, h_al, h_bl, Nat.mod_eq_of_lt hp_ll_lt]
  have h_lh : (ual * ubh).toNat = al * bh := by
    rw [UInt64.toNat_mul, h_al, h_bh, Nat.mod_eq_of_lt hp_lh_lt]
  have h_hl : (uah * ubl).toNat = ah * bl := by
    rw [UInt64.toNat_mul, h_ah, h_bl, Nat.mod_eq_of_lt hp_hl_lt]
  have h_hh : (uah * ubh).toNat = ah * bh := by
    rw [UInt64.toNat_mul, h_ah, h_bh, Nat.mod_eq_of_lt hp_hh_lt]
  have h_ll_hi : ((ual * ubl) >>> 32).toNat = (al * bl) / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, h_ll]; exact Nat.shiftRight_eq_div_pow _ 32
  have h_lh_lo : ((ual * ubh) &&& 0xFFFFFFFF).toNat = (al * bh) % 2 ^ 32 := by
    rw [UInt64.toNat_and, h_lh]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have h_hl_lo : ((uah * ubl) &&& 0xFFFFFFFF).toNat = (ah * bl) % 2 ^ 32 := by
    rw [UInt64.toNat_and, h_hl]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have h_lh_hi : ((ual * ubh) >>> 32).toNat = (al * bh) / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, h_lh]; exact Nat.shiftRight_eq_div_pow _ 32
  have h_hl_hi : ((uah * ubl) >>> 32).toNat = (ah * bl) / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, h_hl]; exact Nat.shiftRight_eq_div_pow _ 32
  let umid : UInt64 := ((ual * ubl) >>> 32) + ((ual * ubh) &&& 0xFFFFFFFF) + ((uah * ubl) &&& 0xFFFFFFFF)
  have hmid_val : umid.toNat = (al * bl) / 2 ^ 32 + (al * bh) % 2 ^ 32 + (ah * bl) % 2 ^ 32 := by
    dsimp only [umid]
    rw [UInt64.toNat_add, UInt64.toNat_add, h_ll_hi, h_lh_lo, h_hl_lo]
    have h1 : (al * bl) / 2 ^ 32 < 2 ^ 32 := by omega
    have h2 : (al * bh) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by omega)
    have h3 : (ah * bl) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmid_hi : (umid >>> 32).toNat =
      ((al * bl) / 2 ^ 32 + (al * bh) % 2 ^ 32 + (ah * bl) % 2 ^ 32) / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, hmid_val]; exact Nat.shiftRight_eq_div_pow _ 32
  have h_hi_lt :
      ah * bh + (al * bh) / 2 ^ 32 + (ah * bl) / 2 ^ 32 +
        ((al * bl) / 2 ^ 32 + (al * bh) % 2 ^ 32 + (ah * bl) % 2 ^ 32) / 2 ^ 32 < 2 ^ 64 := by
    have h1 : ah * bh ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (al * bh) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
      have : al * bh ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h3 : (ah * bl) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
      have : ah * bl ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h4 : (al * bl) / 2 ^ 32 < 2 ^ 32 := by omega
    have h5 : (al * bh) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by omega)
    have h6 : (ah * bl) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by omega)
    omega
  have h_res_hi :
      (uah * ubh + ((ual * ubh) >>> 32) + ((uah * ubl) >>> 32) + (umid >>> 32)).toNat =
      ah * bh + (al * bh) / 2 ^ 32 + (ah * bl) / 2 ^ 32 +
        ((al * bl) / 2 ^ 32 + (al * bh) % 2 ^ 32 + (ah * bl) % 2 ^ 32) / 2 ^ 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, h_hh, h_lh_hi, h_hl_hi, hmid_hi]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  change (uah * ubh + ((ual * ubh) >>> 32) + ((uah * ubl) >>> 32) + (umid >>> 32)).toNat * 2 ^ 64 +
      (a * b).toNat = a.toNat * b.toNat
  rw [h_res_hi, UInt64.toNat_mul]
  have hprod : a.toNat * b.toNat =
      (ah * bh) * 2 ^ 64 + (al * bh + ah * bl) * 2 ^ 32 + al * bl := by
    rw [ha_eq, hb_eq]
    have e1 : (ah * 2 ^ 32 + al) * (bh * 2 ^ 32 + bl) =
        ah * 2 ^ 32 * (bh * 2 ^ 32) + ah * 2 ^ 32 * bl + al * (bh * 2 ^ 32) + al * bl := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [e1]
    have e2 : ah * 2 ^ 32 * (bh * 2 ^ 32) = ah * bh * 2 ^ 64 := by
      have : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      rw [← this]; ac_rfl
    have e3 : ah * 2 ^ 32 * bl = ah * bl * 2 ^ 32 := by ac_rfl
    have e4 : al * (bh * 2 ^ 32) = al * bh * 2 ^ 32 := by ac_rfl
    rw [e2, e3, e4]
    omega
  let M := (al * bl) / 2 ^ 32 + (al * bh) % 2 ^ 32 + (ah * bl) % 2 ^ 32
  let H := ah * bh + (al * bh) / 2 ^ 32 + (ah * bl) / 2 ^ 32 + M / 2 ^ 32
  let L := (M % 2 ^ 32) * 2 ^ 32 + (al * bl) % 2 ^ 32
  have hL_lt : L < 2 ^ 64 := by
    have h1 : M % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by omega)
    have h2 : (al * bl) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by omega)
    omega
  have h_decomp : a.toNat * b.toNat = H * 2 ^ 64 + L := by
    rw [hprod]
    have h_albl : al * bl = ((al * bl) / 2 ^ 32) * 2 ^ 32 + (al * bl) % 2 ^ 32 := by omega
    have h_albh : al * bh = ((al * bh) / 2 ^ 32) * 2 ^ 32 + (al * bh) % 2 ^ 32 := by omega
    have h_ahbl : ah * bl = ((ah * bl) / 2 ^ 32) * 2 ^ 32 + (ah * bl) % 2 ^ 32 := by omega
    have h_M : M = (M / 2 ^ 32) * 2 ^ 32 + M % 2 ^ 32 := by omega
    omega
  have h_mod : a.toNat * b.toNat % 2 ^ 64 = L := by
    rw [h_decomp, Nat.mul_comm H (2 ^ 64), Nat.mul_add_mod, Nat.mod_eq_of_lt hL_lt]
  rw [h_mod, h_decomp]

/-- `Fast.mulHi a b = 0` iff the exact product `a * b` fits in `UInt64` (`< 2^64`). -/
theorem mulHi_eq_zero_iff (a b : UInt64) :
    Fast.mulHi a b = 0 ↔ a.toNat * b.toNat < 2 ^ 64 := by
  have hex := mulHi_exact a b
  have hlo : (a * b).toNat < 2 ^ 64 := u64_lt (a * b)
  constructor
  · intro h
    rw [h] at hex
    simp at hex
    omega
  · intro hlt
    rw [← UInt64.toNat_inj]
    simp only [UInt64.toNat_zero]
    omega

/-- `Fast.push16` appends exactly 2 bytes. -/
theorem push16_size (b : ByteArray) (v : UInt64) :
    (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16
  simp [ByteArray.size_push]

/-- `Fast.push32` appends exactly 4 bytes. -/
theorem push32_size (b : ByteArray) (v : UInt64) :
    (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32
  simp [push16_size]

/-- `Fast.push64` appends exactly 8 bytes. -/
theorem push64_size (b : ByteArray) (v : UInt64) :
    (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64
  simp [push32_size]

private theorem fast_byte_push_eq (b : ByteArray) (x : UInt8) :
    Fast.byte (b.push x) b.size = x.toUInt64 := by
  unfold Fast.byte
  have hlt : b.size < (b.push x).size := by rw [ByteArray.size_push]; omega
  simp only [hlt, ↓reduceIte]
  rw [getElem!_pos (b.push x) b.size hlt, ByteArray.getElem_eq_getElem_data]
  have h : (b.push x).data[b.size]'(by rw [ByteArray.data_push, Array.size_push]; exact Nat.lt_succ_self _) = x := by
    cases b with | mk d => exact Array.getElem_push_eq
  rw [h]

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

private theorem uint64_byte_extract (v : UInt64) (k : Nat) (hk : k < 8) :
    ((v >>> (8 * k).toUInt64).toUInt8).toUInt64.toNat = (v.toNat / 2 ^ (8 * k)) % 256 := by
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have h1 : (8 * k).toUInt64.toNat % 64 = 8 * k := by
    rw [nat_toUInt64_toNat]; omega
  rw [h1, Nat.shiftRight_eq_div_pow]

private theorem uint64_shift_shift (v : UInt64) (a b : Nat) (hab : a + b < 64) :
    (v >>> a.toUInt64) >>> b.toUInt64 = v >>> (a + b).toUInt64 := by
  rw [← UInt64.toNat_inj]
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight]
  have ha : a.toUInt64.toNat % 64 = a := by rw [nat_toUInt64_toNat]; omega
  have hb : b.toUInt64.toNat % 64 = b := by rw [nat_toUInt64_toNat]; omega
  have hc : (a + b).toUInt64.toNat % 64 = a + b := by rw [nat_toUInt64_toNat]; omega
  rw [ha, hb, hc, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Little-endian 16-bit serialization round-trip: `Fast.le16 (Fast.push16 b v) b.size = v &&& 0xFFFF`. -/
theorem le16_push16 (b : ByteArray) (v : UInt64) :
    Fast.le16 (Fast.push16 b v) b.size = v &&& 0xFFFF := by
  rw [← UInt64.toNat_inj]
  unfold Fast.le16 Fast.push16
  have hb0 : Fast.byte ((b.push v.toUInt8).push (v >>> 8).toUInt8) b.size = v.toUInt8.toUInt64 := by
    rw [fast_byte_push_lt _ _ (by rw [ByteArray.size_push]; omega), fast_byte_push_eq]
  have hb1 : Fast.byte ((b.push v.toUInt8).push (v >>> 8).toUInt8) (b.size + 1) = (v >>> 8).toUInt8.toUInt64 := by
    have hsz : (b.push v.toUInt8).size = b.size + 1 := ByteArray.size_push
    rw [← hsz, fast_byte_push_eq]
  rw [hb0, hb1, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and]
  have h0 : v.toUInt8.toUInt64.toNat = v.toNat % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  have h1 : (v >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 256) % 256 := by
    simpa using uint64_byte_extract v 1 (by omega)
  rw [h0, h1]
  have hs : (8 : UInt64).toNat % 64 = 8 := by decide
  rw [hs, Nat.shiftLeft_eq]
  have hlt1 : v.toNat / 256 % 256 * 2 ^ 8 < 2 ^ 64 := by
    have : v.toNat / 256 % 256 < 256 := Nat.mod_lt _ (by omega)
    omega
  rw [Nat.mod_eq_of_lt hlt1, nat_lor_eq_add_of_shift (k := 8) (Nat.mod_lt _ (by omega))]
  have hmask : v.toNat &&& (0xFFFF : UInt64).toNat = v.toNat % 2 ^ 16 :=
    Nat.and_two_pow_sub_one_eq_mod v.toNat 16
  rw [hmask]
  omega

/-- Little-endian 32-bit serialization round-trip: `Fast.le32 (Fast.push32 b v) b.size = v &&& 0xFFFFFFFF`. -/
theorem le32_push32 (b : ByteArray) (v : UInt64) :
    Fast.le32 (Fast.push32 b v) b.size = v &&& 0xFFFFFFFF := by
  rw [← UInt64.toNat_inj]
  unfold Fast.le32 Fast.push32 Fast.push16
  let b0 := b.push v.toUInt8
  let b1 := b0.push (v >>> 8).toUInt8
  let b2 := b1.push (v >>> 16).toUInt8
  let b3 := b2.push ((v >>> 16) >>> 8).toUInt8
  have s0 : b0.size = b.size + 1 := ByteArray.size_push
  have s1 : b1.size = b.size + 2 := by rw [ByteArray.size_push, s0]
  have s2 : b2.size = b.size + 3 := by rw [ByteArray.size_push, s1]
  have hsh : (v >>> 16) >>> 8 = v >>> 24 := uint64_shift_shift v 16 8 (by omega)
  have hf0 : Fast.byte b3 b.size = v.toUInt8.toUInt64 := by
    rw [fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega),
        fast_byte_push_lt _ _ (by omega), fast_byte_push_eq]
  have hf1 : Fast.byte b3 (b.size + 1) = (v >>> 8).toUInt8.toUInt64 := by
    rw [fast_byte_push_lt _ _ (by omega), fast_byte_push_lt _ _ (by omega), ← s0, fast_byte_push_eq]
  have hf2 : Fast.byte b3 (b.size + 2) = (v >>> 16).toUInt8.toUInt64 := by
    rw [fast_byte_push_lt _ _ (by omega), ← s1, fast_byte_push_eq]
  have hf3 : Fast.byte b3 (b.size + 3) = (v >>> 24).toUInt8.toUInt64 := by
    rw [← s2, fast_byte_push_eq, hsh]
  change (Fast.byte b3 b.size ||| Fast.byte b3 (b.size + 1) <<< 8 |||
          Fast.byte b3 (b.size + 2) <<< 16 ||| Fast.byte b3 (b.size + 3) <<< 24).toNat =
         (v &&& 0xFFFFFFFF).toNat
  rw [hf0, hf1, hf2, hf3]
  have d0 : v.toUInt8.toUInt64.toNat = v.toNat % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  have d1 : (v >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 8) % 256 := by
    simpa using uint64_byte_extract v 1 (by omega)
  have d2 : (v >>> 16).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 16) % 256 := by
    simpa using uint64_byte_extract v 2 (by omega)
  have d3 : (v >>> 24).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 24) % 256 := by
    simpa using uint64_byte_extract v 3 (by omega)
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, d0, d1, d2, d3]
  have m8 : (8 : UInt64).toNat % 64 = 8 := by decide
  have m16 : (16 : UInt64).toNat % 64 = 16 := by decide
  have m24 : (24 : UInt64).toNat % 64 = 24 := by decide
  rw [m8, m16, m24, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have b1lt : v.toNat / 2 ^ 8 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b2lt : v.toNat / 2 ^ 16 % 256 < 256 := Nat.mod_lt _ (by decide)
  have b3lt : v.toNat / 2 ^ 24 % 256 < 256 := Nat.mod_lt _ (by decide)
  have l1 : v.toNat / 2 ^ 8 % 256 * 2 ^ 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b1lt (by decide)) (by decide)
  have l2 : v.toNat / 2 ^ 16 % 256 * 2 ^ 16 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b2lt (by decide)) (by decide)
  have l3 : v.toNat / 2 ^ 24 % 256 * 2 ^ 24 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b3lt (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2, Nat.mod_eq_of_lt l3]
  have h8lt : v.toNat % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  rw [nat_lor_eq_add_of_shift (k := 8) h8lt]
  have lt16 : v.toNat % 256 + v.toNat / 2 ^ 8 % 256 * 2 ^ 8 < 2 ^ 16 := by omega
  rw [nat_lor_eq_add_of_shift (k := 16) lt16]
  have lt24 : v.toNat % 256 + v.toNat / 2 ^ 8 % 256 * 2 ^ 8 + v.toNat / 2 ^ 16 % 256 * 2 ^ 16 < 2 ^ 24 := by omega
  rw [nat_lor_eq_add_of_shift (k := 24) lt24]
  have hmask : v.toNat &&& (0xFFFFFFFF : UInt64).toNat = v.toNat % 2 ^ 32 :=
    Nat.and_two_pow_sub_one_eq_mod v.toNat 32
  rw [hmask]
  omega

private theorem fast_le64_unfold (b : ByteArray) (off : Nat) :
    Fast.le64 b off =
      ((((((((0 : UInt64) ||| (Fast.byte b (off + 0) <<< 0)) |||
        (Fast.byte b (off + 1) <<< 8)) ||| (Fast.byte b (off + 2) <<< 16)) |||
        (Fast.byte b (off + 3) <<< 24)) ||| (Fast.byte b (off + 4) <<< 32)) |||
        (Fast.byte b (off + 5) <<< 40)) ||| (Fast.byte b (off + 6) <<< 48)) |||
        (Fast.byte b (off + 7) <<< 56) := by
  unfold Fast.le64
  simp [Id.run, pure, bind, List.range'_succ]

/-- Little-endian 64-bit serialization round-trip: `Fast.le64 (Fast.push64 b v) b.size = v`. -/
theorem le64_push64 (b : ByteArray) (v : UInt64) :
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
  have d0 : v.toUInt8.toUInt64.toNat = v.toNat % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  have d1 : (v >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 8) % 256 := by
    simpa using uint64_byte_extract v 1 (by omega)
  have d2 : (v >>> 16).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 16) % 256 := by
    simpa using uint64_byte_extract v 2 (by omega)
  have d3 : (v >>> 24).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 24) % 256 := by
    simpa using uint64_byte_extract v 3 (by omega)
  have d4 : (v >>> 32).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 32) % 256 := by
    simpa using uint64_byte_extract v 4 (by omega)
  have d5 : (v >>> 40).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 40) % 256 := by
    simpa using uint64_byte_extract v 5 (by omega)
  have d6 : (v >>> 48).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 48) % 256 := by
    simpa using uint64_byte_extract v 6 (by omega)
  have d7 : (v >>> 56).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 56) % 256 := by
    simpa using uint64_byte_extract v 7 (by omega)
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_zero, d0, d1, d2, d3, d4, d5, d6, d7]
  have m8 : (8 : UInt64).toNat % 64 = 8 := by decide
  have m16 : (16 : UInt64).toNat % 64 = 16 := by decide
  have m24 : (24 : UInt64).toNat % 64 = 24 := by decide
  have m32 : (32 : UInt64).toNat % 64 = 32 := by decide
  have m40 : (40 : UInt64).toNat % 64 = 40 := by decide
  have m48 : (48 : UInt64).toNat % 64 = 48 := by decide
  have m56 : (56 : UInt64).toNat % 64 = 56 := by decide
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
  have l1 : v.toNat / 2 ^ 8 % 256 * 2 ^ 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b1lt (by decide)) (by decide)
  have l2 : v.toNat / 2 ^ 16 % 256 * 2 ^ 16 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b2lt (by decide)) (by decide)
  have l3 : v.toNat / 2 ^ 24 % 256 * 2 ^ 24 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b3lt (by decide)) (by decide)
  have l4 : v.toNat / 2 ^ 32 % 256 * 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b4lt (by decide)) (by decide)
  have l5 : v.toNat / 2 ^ 40 % 256 * 2 ^ 40 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b5lt (by decide)) (by decide)
  have l6 : v.toNat / 2 ^ 48 % 256 * 2 ^ 48 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b6lt (by decide)) (by decide)
  have l7 : v.toNat / 2 ^ 56 % 256 * 2 ^ 56 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b7lt (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt l0, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2, Nat.mod_eq_of_lt l3,
      Nat.mod_eq_of_lt l4, Nat.mod_eq_of_lt l5, Nat.mod_eq_of_lt l6, Nat.mod_eq_of_lt l7]
  rw [nat_lor_eq_add_of_shift (k := 8) b0lt]
  rw [nat_lor_eq_add_of_shift (k := 16) (by omega)]
  rw [nat_lor_eq_add_of_shift (k := 24) (by omega)]
  rw [nat_lor_eq_add_of_shift (k := 32) (by omega)]
  rw [nat_lor_eq_add_of_shift (k := 40) (by omega)]
  rw [nat_lor_eq_add_of_shift (k := 48) (by omega)]
  rw [nat_lor_eq_add_of_shift (k := 56) (by omega)]
  have hv : v.toNat < 2 ^ 64 := u64_lt v
  omega

-- ============================================================================
-- Section 2: `Move.Gas` — Saturating Arithmetic & Gas Meter Soundness
-- ============================================================================

/-- Exact mathematical specification of `u64AddSat`: saturates at `2^64 - 1`. -/
theorem u64AddSat_spec (a b : UInt64) :
    (u64AddSat a b).toNat = min (a.toNat + b.toNat) (2 ^ 64 - 1) := by
  unfold u64AddSat MAX_U64
  have ha : a.toNat < 2 ^ 64 := u64_lt a
  have hb : b.toNat < 2 ^ 64 := u64_lt b
  dsimp only []
  by_cases h : a + b < a
  · simp only [h, ↓reduceIte]
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
    have : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
    rw [this]; omega
  · simp only [h, ↓reduceIte]
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
    rw [UInt64.toNat_add]; omega

theorem u64AddSat_comm (a b : UInt64) : u64AddSat a b = u64AddSat b a := by
  rw [← UInt64.toNat_inj, u64AddSat_spec, u64AddSat_spec, Nat.add_comm]

theorem u64AddSat_zero_right (a : UInt64) : u64AddSat a 0 = a := by
  rw [← UInt64.toNat_inj, u64AddSat_spec]
  have := u64_lt a
  simp; omega

theorem u64AddSat_ge_left (a b : UInt64) : a ≤ u64AddSat a b := by
  rw [UInt64.le_iff_toNat_le, u64AddSat_spec]
  have := u64_lt a; omega

theorem u64AddSat_ge_right (a b : UInt64) : b ≤ u64AddSat a b := by
  rw [u64AddSat_comm]; exact u64AddSat_ge_left b a

/-- Exact mathematical specification of `u64SubSat`: saturating natural subtraction. -/
theorem u64SubSat_spec (a b : UInt64) :
    (u64SubSat a b).toNat = a.toNat - b.toNat := by
  unfold u64SubSat
  by_cases h : a < b
  · simp only [h, ↓reduceIte]
    rw [UInt64.lt_iff_toNat_lt] at h
    simp; omega
  · simp only [h, ↓reduceIte]
    rw [UInt64.lt_iff_toNat_lt] at h
    have hle : b ≤ a := UInt64.le_iff_toNat_le.mpr (by omega)
    exact UInt64.toNat_sub_of_le a b hle

theorem u64SubSat_zero_right (a : UInt64) : u64SubSat a 0 = a := by
  rw [← UInt64.toNat_inj, u64SubSat_spec]; simp

theorem u64SubSat_self (a : UInt64) : u64SubSat a a = 0 := by
  rw [← UInt64.toNat_inj, u64SubSat_spec]; simp

theorem u64SubSat_le_left (a b : UInt64) : u64SubSat a b ≤ a := by
  rw [UInt64.le_iff_toNat_le, u64SubSat_spec]; omega

theorem u64SubSat_eq_zero_iff (a b : UInt64) : u64SubSat a b = 0 ↔ a ≤ b := by
  rw [← UInt64.toNat_inj, u64SubSat_spec, UInt64.le_iff_toNat_le]
  simp; omega

/-- Exact mathematical specification of `u64MulSat`: saturates at `2^64 - 1`. -/
theorem u64MulSat_spec (a b : UInt64) :
    (u64MulSat a b).toNat = min (a.toNat * b.toNat) (2 ^ 64 - 1) := by
  unfold u64MulSat MAX_U64
  have hm := mulHi_eq_zero_iff a b
  by_cases h : (Fast.mulHi a b != 0) = true
  · simp only [h, ↓reduceIte]
    have hne : Fast.mulHi a b ≠ 0 := by simpa using h
    have hge : ¬ a.toNat * b.toNat < 2 ^ 64 := fun hlt => hne (hm.mpr hlt)
    have hmax : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
    rw [hmax]; omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have heq : Fast.mulHi a b = 0 := by simpa using h
    have hlt : a.toNat * b.toNat < 2 ^ 64 := hm.mp heq
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hlt]; omega

theorem u64MulSat_comm (a b : UInt64) : u64MulSat a b = u64MulSat b a := by
  rw [← UInt64.toNat_inj, u64MulSat_spec, u64MulSat_spec, Nat.mul_comm]

theorem u64MulSat_zero_left (b : UInt64) : u64MulSat 0 b = 0 := by
  rw [← UInt64.toNat_inj, u64MulSat_spec]; simp

theorem u64MulSat_zero_right (a : UInt64) : u64MulSat a 0 = 0 := by
  rw [u64MulSat_comm]; exact u64MulSat_zero_left a

theorem u64MulSat_one_right (a : UInt64) : u64MulSat a 1 = a := by
  rw [← UInt64.toNat_inj, u64MulSat_spec]
  have := u64_lt a
  simp; omega

/-- `sizeConfig` for legacy gas models (`gm ≤ 7`) disables reference traversal, vector size, and fine-grained sizing. -/
theorem sizeConfig_legacy (gm : UInt64) (traverse : Bool) (h : gm ≤ 7) :
    sizeConfig gm traverse = ⟨false, false, false⟩ := by
  unfold sizeConfig Sui.Protocol.useLegacyAbstractSize
  have h1 : decide (gm ≤ 7) = true := decide_eq_true h
  simp [h1]

/-- `sizeConfig` for modern gas models (`gm > 10`) enables vector size and fine-grained sizing,
and reference traversal iff `traverse = true`. -/
theorem sizeConfig_modern (gm : UInt64) (traverse : Bool) (h : gm > 10) :
    sizeConfig gm traverse = ⟨traverse, true, true⟩ := by
  unfold sizeConfig Sui.Protocol.useLegacyAbstractSize
  have hlt : (10 : UInt64) < gm := h
  rw [UInt64.lt_iff_toNat_lt] at hlt
  have h10 : (10 : UInt64).toNat = 10 := rfl
  have h7 : (7 : UInt64).toNat = 7 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have hnot7 : ¬ gm ≤ 7 := by rw [UInt64.le_iff_toNat_le, h7]; omega
  have hgt9 : gm > 9 := UInt64.lt_iff_toNat_lt.mpr (by rw [h9]; omega)
  have hgt10 : gm > 10 := UInt64.lt_iff_toNat_lt.mpr (by rw [h10]; omega)
  cases traverse <;> simp [hnot7, hgt9, hgt10]

/-- Newly initialized `GasMeter` is always in `EXECUTED` (ok) state. -/
theorem GasMeter.init_ok (gm budget gp : UInt64) :
    (GasMeter.init gm budget gp).ok = true := by
  unfold GasMeter.init GasMeter.ok
  simp

/-- `GasMeter.init` clamps a zero gas price to 1, preventing division by zero. -/
theorem GasMeter.init_gasPrice_pos (gm budget gp : UInt64) :
    1 ≤ (GasMeter.init gm budget gp).gasPrice := by
  unfold GasMeter.init
  dsimp only []
  by_cases h : (gp == 0) = true
  · simp only [h, ↓reduceIte]; exact u64_le_refl 1
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [UInt64.le_iff_toNat_le]
    have hne : gp ≠ 0 := by simpa using h
    have hpos : gp.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp hz)
    simp; omega

/-- `GasMeter.init` starts with `gasLeft = initialBudget` and `gasUsedPreGasPrice = 0`. -/
theorem GasMeter.init_budget_and_used (gm budget gp : UInt64) :
    (GasMeter.init gm budget gp).gasLeft = (GasMeter.init gm budget gp).initialBudget ∧
    (GasMeter.init gm budget gp).gasUsedPreGasPrice = 0 := by
  unfold GasMeter.init GasMeter.gasUsedPreGasPrice
  simp

/-- `GasMeter.unmetered` is ok, has `chargeEnabled = false`, and reports `remainingGas = MAX_U64`. -/
theorem GasMeter.unmetered_spec :
    GasMeter.unmetered.ok = true ∧
    GasMeter.unmetered.chargeEnabled = false ∧
    GasMeter.unmetered.remainingGas = MAX_U64 := by
  unfold GasMeter.unmetered GasMeter.ok GasMeter.remainingGas
  simp

theorem GasMeter.remainingGas_enabled (m : GasMeter) (h : m.chargeEnabled = true) :
    m.remainingGas = m.gasLeft := by
  unfold GasMeter.remainingGas; simp [h]

/-- Unmetered `deductGas` is the identity. -/
theorem GasMeter.deductGas_disabled (m : GasMeter) (amt : UInt64) (h : m.chargeEnabled = false) :
    m.deductGas amt = m := by
  unfold GasMeter.deductGas; simp [h]

/-- Zero-cost `deductGas` is always the identity (both metered and unmetered). -/
theorem GasMeter.deductGas_zero (m : GasMeter) :
    m.deductGas 0 = m := by
  cases m with
  | mk gm tbl gl gp ib ce shH shC shN shM ssH ssC ssN ssM ie iN iM nnc err pl tr =>
    unfold GasMeter.deductGas
    cases ce
    · simp
    · have hge : gl ≥ 0 := UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
      simp [hge]

/-- Exact gas deduction precondition: when metered and ok, `deductGas` stays ok iff `amt ≤ m.gasLeft`. -/
theorem GasMeter.deductGas_ok_iff (m : GasMeter) (amt : UInt64)
    (hc : m.chargeEnabled = true) (hok : m.ok = true) :
    (m.deductGas amt).ok = true ↔ amt ≤ m.gasLeft := by
  unfold GasMeter.deductGas GasMeter.ok at *
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hge : m.gasLeft ≥ amt
  · simp [hge, hok]
  · have hne : Move.Format.StatusCode.OUT_OF_GAS ≠ Move.Format.StatusCode.EXECUTED := by decide
    simp [hge, hne]

/-- Exact gas conservation on successful `deductGas`: `gasLeft' + amt = gasLeft` in both `Nat` and `UInt64`. -/
theorem GasMeter.deductGas_conservation (m : GasMeter) (amt : UInt64)
    (hc : m.chargeEnabled = true) (hle : amt ≤ m.gasLeft) :
    (m.deductGas amt).gasLeft.toNat + amt.toNat = m.gasLeft.toNat ∧
    (m.deductGas amt).gasLeft + amt = m.gasLeft ∧
    (m.deductGas amt).err = m.err := by
  unfold GasMeter.deductGas
  have hge : m.gasLeft ≥ amt := hle
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hge]
  have hsub := UInt64.toNat_sub_of_le m.gasLeft amt hle
  have hnat : amt.toNat ≤ m.gasLeft.toNat := UInt64.le_iff_toNat_le.mp hle
  refine ⟨by omega, ?_, trivial⟩
  rw [← UInt64.toNat_inj, UInt64.toNat_add, hsub]
  have := u64_lt m.gasLeft
  rw [Nat.sub_add_cancel hnat, Nat.mod_eq_of_lt this]

/-- Gas monotonicity: `deductGas` NEVER increases `gasLeft`, even on out-of-gas. -/
theorem GasMeter.deductGas_monotone (m : GasMeter) (amt : UInt64) :
    (m.deductGas amt).gasLeft ≤ m.gasLeft := by
  unfold GasMeter.deductGas
  cases m.chargeEnabled
  · exact u64_le_refl _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : m.gasLeft ≥ amt
    · simp only [hle, ↓reduceIte]
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hle]; omega
    · simp only [hle, ↓reduceIte]
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)

/-- Out-of-gas failure zeroes `gasLeft` and sets `err = OUT_OF_GAS`. -/
theorem GasMeter.deductGas_oog (m : GasMeter) (amt : UInt64)
    (hc : m.chargeEnabled = true) (hlt : m.gasLeft < amt) :
    (m.deductGas amt).gasLeft = 0 ∧
    (m.deductGas amt).err = Move.Format.StatusCode.OUT_OF_GAS ∧
    (m.deductGas amt).ok = false := by
  unfold GasMeter.deductGas GasMeter.ok
  have hnot : ¬ m.gasLeft ≥ amt := by
    rw [UInt64.lt_iff_toNat_lt] at hlt; rw [ge_iff_le, UInt64.le_iff_toNat_le]; omega
  simp [hc, hnot, Move.Format.StatusCode.OUT_OF_GAS, Move.Format.StatusCode.EXECUTED]

/-- Sequential gas deductions compose additively when total cost fits in `gasLeft`. -/
theorem GasMeter.deductGas_additive (m : GasMeter) (a b : UInt64)
    (hc : m.chargeEnabled = true) (hle : a.toNat + b.toNat ≤ m.gasLeft.toNat) :
    (m.deductGas a).deductGas b = m.deductGas (a + b) := by
  have hm := u64_lt m.gasLeft
  have ha : m.gasLeft ≥ a := UInt64.le_iff_toNat_le.mpr (by omega)
  have hab_lt : a.toNat + b.toNat < 2 ^ 64 := by omega
  have hab_toNat : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hab_lt]
  have hab_le : m.gasLeft ≥ a + b := UInt64.le_iff_toNat_le.mpr (by omega)
  have hb_le : m.gasLeft - a ≥ b := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ ha]; omega
  unfold GasMeter.deductGas
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha, hb_le, hab_le]
  congr 1
  rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ hb_le,
      UInt64.toNat_sub_of_le _ _ ha, UInt64.toNat_sub_of_le _ _ hab_le, hab_toNat]
  omega

/-- `gasUsedPreGasPrice` is monotone non-decreasing under `deductGas` whenever `gasLeft ≤ initialBudget`. -/
theorem GasMeter.gasUsedPreGasPrice_monotone (m : GasMeter) (amt : UInt64)
    (hinv : m.gasLeft ≤ m.initialBudget) :
    m.gasUsedPreGasPrice ≤ (m.deductGas amt).gasUsedPreGasPrice := by
  have hmono := GasMeter.deductGas_monotone m amt
  have hpres : (m.deductGas amt).initialBudget = m.initialBudget := by
    unfold GasMeter.deductGas
    cases m.chargeEnabled
    · rfl
    · by_cases hge : m.gasLeft ≥ amt <;> simp [hge]
  have hinv' : (m.deductGas amt).gasLeft ≤ m.initialBudget := u64_le_trans hmono hinv
  unfold GasMeter.gasUsedPreGasPrice
  rw [UInt64.le_iff_toNat_le]
  have hge1 : m.initialBudget ≥ m.gasLeft := hinv
  have hge2 : m.initialBudget ≥ (m.deductGas amt).gasLeft := hinv'
  simp only [hpres, hge1, hge2, ↓reduceIte, UInt64.toNat_div]
  rw [UInt64.toNat_sub_of_le _ _ hinv, UInt64.toNat_sub_of_le _ _ hinv']
  have hleNat : (m.deductGas amt).gasLeft.toNat ≤ m.gasLeft.toNat := UInt64.le_iff_toNat_le.mp hmono
  exact Nat.div_le_div_right (by omega)

/-- `pushStack` overflows with `ARITHMETIC_OVERFLOW` iff `stackHeightCurrent + pushes ≥ 2^64`;
otherwise it preserves `gasLeft` and maintains `stackHeightHwm ≥ max oldHwm newHeight`. -/
theorem GasMeter.pushStack_spec (m : GasMeter) (pushes : UInt64) :
    (m.pushStack pushes).gasLeft = m.gasLeft ∧
    m.stackHeightHwm ≤ (m.pushStack pushes).stackHeightHwm ∧
    (m.stackHeightCurrent.toNat + pushes.toNat ≥ 2 ^ 64 →
      (m.pushStack pushes).err = Status.ARITHMETIC_OVERFLOW) ∧
    (m.stackHeightCurrent.toNat + pushes.toNat < 2 ^ 64 →
      (m.pushStack pushes).stackHeightCurrent = m.stackHeightCurrent + pushes ∧
      (m.pushStack pushes).stackHeightCurrent ≤ (m.pushStack pushes).stackHeightHwm) := by
  unfold GasMeter.pushStack GasMeter.fail
  have hc := u64_lt m.stackHeightCurrent
  have hp := u64_lt pushes
  dsimp only []
  by_cases hov : m.stackHeightCurrent + pushes < m.stackHeightCurrent
  · have hge : m.stackHeightCurrent.toNat + pushes.toNat ≥ 2 ^ 64 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hov; omega
    simp only [hov, ↓reduceIte]
    exact ⟨trivial, u64_le_refl _, fun _ => trivial, fun hlt => by omega⟩
  · have hlt : m.stackHeightCurrent.toNat + pushes.toNat < 2 ^ 64 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hov; omega
    simp only [hov, ↓reduceIte]
    have hhwm_le : m.stackHeightHwm ≤
        if m.stackHeightCurrent + pushes > m.stackHeightHwm then m.stackHeightCurrent + pushes else m.stackHeightHwm := by
      by_cases h : m.stackHeightCurrent + pushes > m.stackHeightHwm
      · simp only [h, ↓reduceIte]
        have hlt' : m.stackHeightHwm < m.stackHeightCurrent + pushes := h
        rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hlt'; omega
      · simp only [h, ↓reduceIte]; exact u64_le_refl _
    have hcur_le : m.stackHeightCurrent + pushes ≤
        if m.stackHeightCurrent + pushes > m.stackHeightHwm then m.stackHeightCurrent + pushes else m.stackHeightHwm := by
      by_cases h : m.stackHeightCurrent + pushes > m.stackHeightHwm
      · simp only [h, ↓reduceIte]; exact u64_le_refl _
      · simp only [h, ↓reduceIte]
        have hnot : ¬ m.stackHeightHwm < m.stackHeightCurrent + pushes := h
        rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hnot; omega
    cases m.stackHeightNextTierStart with
    | none => exact ⟨rfl, hhwm_le, fun h => by omega, fun _ => ⟨rfl, hcur_le⟩⟩
    | some nxt =>
      dsimp only []
      by_cases htier : m.stackHeightCurrent + pushes > nxt
      · simp only [htier, ↓reduceIte]; exact ⟨trivial, hhwm_le, fun h => by omega, fun _ => ⟨trivial, hcur_le⟩⟩
      · simp only [htier, ↓reduceIte]; exact ⟨trivial, hhwm_le, fun h => by omega, fun _ => ⟨trivial, hcur_le⟩⟩

/-- `popStack` monotonically decreases `stackHeightCurrent` and preserves `gasLeft`, `err`, and `stackHeightHwm`. -/
theorem GasMeter.popStack_spec (m : GasMeter) (pops : UInt64) :
    (m.popStack pops).stackHeightCurrent ≤ m.stackHeightCurrent ∧
    (m.popStack pops).gasLeft = m.gasLeft ∧
    (m.popStack pops).err = m.err ∧
    (m.popStack pops).stackHeightHwm = m.stackHeightHwm := by
  unfold GasMeter.popStack
  exact ⟨u64SubSat_le_left _ _, rfl, rfl, rfl⟩

/-- `increaseInstructionCount` overflows with `PC_OVERFLOW` iff `instructionsExecuted + amount ≥ 2^64`,
and otherwise monotonically increments `instructionsExecuted` while preserving `gasLeft`. -/
theorem GasMeter.increaseInstructionCount_spec (m : GasMeter) (amount : UInt64) :
    (m.increaseInstructionCount amount).gasLeft = m.gasLeft ∧
    m.instructionsExecuted ≤ (m.increaseInstructionCount amount).instructionsExecuted ∧
    (m.instructionsExecuted.toNat + amount.toNat ≥ 2 ^ 64 →
      (m.increaseInstructionCount amount).err = Move.Format.StatusCode.PC_OVERFLOW) := by
  unfold GasMeter.increaseInstructionCount GasMeter.fail
  have hi := u64_lt m.instructionsExecuted
  have ha := u64_lt amount
  dsimp only []
  by_cases hov : m.instructionsExecuted + amount < m.instructionsExecuted
  · simp only [hov, ↓reduceIte]
    exact ⟨trivial, u64_le_refl _, fun _ => trivial⟩
  · have hlt : m.instructionsExecuted.toNat + amount.toNat < 2 ^ 64 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hov; omega
    have hmono : m.instructionsExecuted ≤ m.instructionsExecuted + amount := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt hlt]; omega
    simp only [hov, ↓reduceIte]
    cases m.instructionsNextTierStart with
    | none => exact ⟨rfl, hmono, fun h => by omega⟩
    | some nxt =>
      dsimp only []
      by_cases ht : m.instructionsExecuted + amount > nxt
      · simp only [ht, ↓reduceIte]; exact ⟨trivial, hmono, fun h => by omega⟩
      · simp only [ht, ↓reduceIte]; exact ⟨trivial, hmono, fun h => by omega⟩

/-- `increaseStackSize` maintains HWM monotonicity and detects overflow with `ARITHMETIC_OVERFLOW`. -/
theorem GasMeter.increaseStackSize_spec (m : GasMeter) (amount : UInt64) :
    (m.increaseStackSize amount).gasLeft = m.gasLeft ∧
    m.stackSizeHwm ≤ (m.increaseStackSize amount).stackSizeHwm ∧
    (m.stackSizeCurrent.toNat + amount.toNat ≥ 2 ^ 64 →
      (m.increaseStackSize amount).err = Status.ARITHMETIC_OVERFLOW) := by
  unfold GasMeter.increaseStackSize GasMeter.fail
  have hs := u64_lt m.stackSizeCurrent
  have ha := u64_lt amount
  dsimp only []
  by_cases hov : m.stackSizeCurrent + amount < m.stackSizeCurrent
  · simp only [hov, ↓reduceIte]
    exact ⟨trivial, u64_le_refl _, fun _ => trivial⟩
  · have hlt : m.stackSizeCurrent.toNat + amount.toNat < 2 ^ 64 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hov; omega
    simp only [hov, ↓reduceIte]
    have hhwm : m.stackSizeHwm ≤
        if m.stackSizeCurrent + amount > m.stackSizeHwm then m.stackSizeCurrent + amount else m.stackSizeHwm := by
      by_cases h : m.stackSizeCurrent + amount > m.stackSizeHwm
      · simp only [h, ↓reduceIte]
        have hlt' : m.stackSizeHwm < m.stackSizeCurrent + amount := h
        rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hlt'; omega
      · simp only [h, ↓reduceIte]; exact u64_le_refl _
    cases m.stackSizeNextTierStart with
    | none => exact ⟨rfl, hhwm, fun h => by omega⟩
    | some nxt =>
      dsimp only []
      by_cases ht : m.stackSizeCurrent + amount > nxt
      · simp only [ht, ↓reduceIte]; exact ⟨trivial, hhwm, fun h => by omega⟩
      · simp only [ht, ↓reduceIte]; exact ⟨trivial, hhwm, fun h => by omega⟩

-- Helper: abstract the 3 tier-update steps inside `GasMeter.charge` so proofs avoid 8x blowup.
private def tierStep (tbl : UInt64 → Sui.Protocol.TierLookup) (cur mult : UInt64) (nxtOpt : Option UInt64) :
    UInt64 × Option UInt64 :=
  match nxtOpt with
  | some nxt => if cur > nxt then let t := tbl cur; (t.mult, t.next) else (mult, nxtOpt)
  | none => (mult, none)

private def chargeTail (m : GasMeter) (ni pushes pops incrSize nh hHwm hMult ni' iMult ns sHwm sMult : UInt64)
    (hNext iNext sNext : Option UInt64) : GasMeter :=
  if Fast.mulHi iMult ni != 0 || Fast.mulHi sMult incrSize != 0 || Fast.mulHi hMult pushes != 0 then
    { m with
      stackHeightCurrent := nh, stackHeightHwm := hHwm,
      stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
      instructionsExecuted := ni', instructionsCurrentTierMult := iMult, instructionsNextTierStart := iNext,
      stackSizeCurrent := ns, stackSizeHwm := sHwm,
      stackSizeCurrentTierMult := sMult, stackSizeNextTierStart := sNext,
      err := Status.ARITHMETIC_OVERFLOW }
  else
    let p1 := iMult * ni
    let p2 := sMult * incrSize
    let p3 := hMult * pushes
    let s1 := p1 + p2
    let amount := s1 + p3
    if s1 < p1 || amount < s1 then
      { m with
        stackHeightCurrent := nh, stackHeightHwm := hHwm,
        stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
        instructionsExecuted := ni', instructionsCurrentTierMult := iMult, instructionsNextTierStart := iNext,
        stackSizeCurrent := ns, stackSizeHwm := sHwm,
        stackSizeCurrentTierMult := sMult, stackSizeNextTierStart := sNext,
        err := Status.ARITHMETIC_OVERFLOW }
    else
      if m.chargeEnabled then
        if m.gasLeft >= amount then
          { m with
            gasLeft := m.gasLeft - amount,
            stackHeightCurrent := u64SubSat nh pops, stackHeightHwm := hHwm,
            stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
            instructionsExecuted := ni', instructionsCurrentTierMult := iMult, instructionsNextTierStart := iNext,
            stackSizeCurrent := ns, stackSizeHwm := sHwm,
            stackSizeCurrentTierMult := sMult, stackSizeNextTierStart := sNext }
        else
          { m with
            gasLeft := 0,
            stackHeightCurrent := nh, stackHeightHwm := hHwm,
            stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
            instructionsExecuted := ni', instructionsCurrentTierMult := iMult, instructionsNextTierStart := iNext,
            stackSizeCurrent := ns, stackSizeHwm := sHwm,
            stackSizeCurrentTierMult := sMult, stackSizeNextTierStart := sNext,
            err := Move.Format.StatusCode.OUT_OF_GAS }
      else
        { m with
          gasLeft := m.gasLeft,
          stackHeightCurrent := u64SubSat nh pops, stackHeightHwm := hHwm,
          stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
          instructionsExecuted := ni', instructionsCurrentTierMult := iMult, instructionsNextTierStart := iNext,
          stackSizeCurrent := ns, stackSizeHwm := sHwm,
          stackSizeCurrentTierMult := sMult, stackSizeNextTierStart := sNext }

private theorem charge_eq_factored (m : GasMeter) (ni pushes pops incrSize : UInt64) :
    m.charge ni pushes pops incrSize =
      let nh := m.stackHeightCurrent + pushes
      if nh < m.stackHeightCurrent then
        { m with err := Status.ARITHMETIC_OVERFLOW }
      else
        let hHwm := if nh > m.stackHeightHwm then nh else m.stackHeightHwm
        let ht := tierStep m.table.stackHeightTier nh m.stackHeightCurrentTierMult m.stackHeightNextTierStart
        let ni' := m.instructionsExecuted + ni
        if ni' < m.instructionsExecuted then
          { m with
            stackHeightCurrent := nh, stackHeightHwm := hHwm,
            stackHeightCurrentTierMult := ht.1, stackHeightNextTierStart := ht.2,
            err := Move.Format.StatusCode.PC_OVERFLOW }
        else
          let it := tierStep m.table.instructionTier ni' m.instructionsCurrentTierMult m.instructionsNextTierStart
          let ns := m.stackSizeCurrent + incrSize
          if ns < m.stackSizeCurrent then
            { m with
              stackHeightCurrent := nh, stackHeightHwm := hHwm,
              stackHeightCurrentTierMult := ht.1, stackHeightNextTierStart := ht.2,
              instructionsExecuted := ni', instructionsCurrentTierMult := it.1, instructionsNextTierStart := it.2,
              err := Status.ARITHMETIC_OVERFLOW }
          else
            let sHwm := if ns > m.stackSizeHwm then ns else m.stackSizeHwm
            let st := tierStep m.table.stackSizeTier ns m.stackSizeCurrentTierMult m.stackSizeNextTierStart
            chargeTail m ni pushes pops incrSize nh hHwm ht.1 ni' it.1 ns sHwm st.1 ht.2 it.2 st.2 := by
  unfold GasMeter.charge tierStep chargeTail
  dsimp only [Id.run, pure, bind]
  by_cases h1 : m.stackHeightCurrent + pushes < m.stackHeightCurrent
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    cases m.stackHeightNextTierStart with
    | none =>
      dsimp only []
      by_cases h2 : m.instructionsExecuted + ni < m.instructionsExecuted
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        cases m.instructionsNextTierStart with
        | none =>
          dsimp only []
          by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
          · simp [h3]
          · simp only [h3, ↓reduceIte]
            cases m.stackSizeNextTierStart with
            | none => cases m.chargeEnabled <;> simp
            | some sn => by_cases hs : m.stackSizeCurrent + incrSize > sn <;> cases m.chargeEnabled <;> simp [hs]
        | some inx =>
          dsimp only []
          by_cases hi : m.instructionsExecuted + ni > inx
          · simp only [hi, ↓reduceIte]
            by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
            · simp [h3]
            · simp only [h3, ↓reduceIte]
              cases m.stackSizeNextTierStart with
              | none => cases m.chargeEnabled <;> simp
              | some sn => by_cases hs : m.stackSizeCurrent + incrSize > sn <;> cases m.chargeEnabled <;> simp [hs]
          · simp only [hi, ↓reduceIte]
            by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
            · simp [h3]
            · simp only [h3, ↓reduceIte]
              cases m.stackSizeNextTierStart with
              | none => cases m.chargeEnabled <;> simp
              | some sn => by_cases hs : m.stackSizeCurrent + incrSize > sn <;> cases m.chargeEnabled <;> simp [hs]
    | some hnx =>
      dsimp only []
      by_cases hh : m.stackHeightCurrent + pushes > hnx
      · simp only [hh, ↓reduceIte]
        by_cases h2 : m.instructionsExecuted + ni < m.instructionsExecuted
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          cases m.instructionsNextTierStart with
          | none =>
            dsimp only []
            by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
            · simp [h3]
            · simp only [h3, ↓reduceIte]
              cases m.stackSizeNextTierStart with
              | none => cases m.chargeEnabled <;> simp
              | some sn => by_cases hs : m.stackSizeCurrent + incrSize > sn <;> cases m.chargeEnabled <;> simp [hs]
          | some inx =>
            dsimp only []
            by_cases hi : m.instructionsExecuted + ni > inx
            · simp only [hi, ↓reduceIte]
              by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
              · simp [h3]
              · simp only [h3, ↓reduceIte]
                cases m.stackSizeNextTierStart with
                | none => cases m.chargeEnabled <;> simp
                | some sn => by_cases hs : m.stackSizeCurrent + incrSize > sn <;> cases m.chargeEnabled <;> simp [hs]
            · simp only [hi, ↓reduceIte]
              by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
              · simp [h3]
              · simp only [h3, ↓reduceIte]
                cases m.stackSizeNextTierStart with
                | none => cases m.chargeEnabled <;> simp
                | some sn => by_cases hs : m.stackSizeCurrent + incrSize > sn <;> cases m.chargeEnabled <;> simp [hs]
      · simp only [hh, ↓reduceIte]
        by_cases h2 : m.instructionsExecuted + ni < m.instructionsExecuted
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          cases m.instructionsNextTierStart with
          | none =>
            dsimp only []
            by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
            · simp [h3]
            · simp only [h3, ↓reduceIte]
              cases m.stackSizeNextTierStart with
              | none => cases m.chargeEnabled <;> simp
              | some sn => by_cases hs : m.stackSizeCurrent + incrSize > sn <;> cases m.chargeEnabled <;> simp [hs]
          | some inx =>
            dsimp only []
            by_cases hi : m.instructionsExecuted + ni > inx
            · simp only [hi, ↓reduceIte]
              by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
              · simp [h3]
              · simp only [h3, ↓reduceIte]
                cases m.stackSizeNextTierStart with
                | none => cases m.chargeEnabled <;> simp
                | some sn => by_cases hs : m.stackSizeCurrent + incrSize > sn <;> cases m.chargeEnabled <;> simp [hs]
            · simp only [hi, ↓reduceIte]
              by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
              · simp [h3]
              · simp only [h3, ↓reduceIte]
                cases m.stackSizeNextTierStart with
                | none => cases m.chargeEnabled <;> simp
                | some sn => by_cases hs : m.stackSizeCurrent + incrSize > sn <;> cases m.chargeEnabled <;> simp [hs]

/-- Global gas monotonicity of `GasMeter.charge`: `gasLeft` can NEVER increase for any arguments or meter state. -/
theorem GasMeter.charge_gasLeft_le (m : GasMeter) (ni pushes pops incrSize : UInt64) :
    (m.charge ni pushes pops incrSize).gasLeft ≤ m.gasLeft := by
  rw [charge_eq_factored]
  dsimp only []
  by_cases h1 : m.stackHeightCurrent + pushes < m.stackHeightCurrent
  · simp only [h1, ↓reduceIte]; exact u64_le_refl _
  · simp only [h1, ↓reduceIte]
    by_cases h2 : m.instructionsExecuted + ni < m.instructionsExecuted
    · simp only [h2, ↓reduceIte]; exact u64_le_refl _
    · simp only [h2, ↓reduceIte]
      by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
      · simp only [h3, ↓reduceIte]; exact u64_le_refl _
      · simp only [h3, ↓reduceIte]
        unfold chargeTail
        dsimp only []
        split
        · exact u64_le_refl _
        · split
          · exact u64_le_refl _
          · split
            · split
              · rename_i hge
                rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hge]; omega
              · exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
            · exact u64_le_refl _

/-- When `chargeEnabled = false`, `GasMeter.charge` never modifies `gasLeft`. -/
theorem GasMeter.charge_disabled_preserves_gasLeft (m : GasMeter) (ni pushes pops incrSize : UInt64)
    (h : m.chargeEnabled = false) :
    (m.charge ni pushes pops incrSize).gasLeft = m.gasLeft := by
  rw [charge_eq_factored]
  dsimp only []
  by_cases h1 : m.stackHeightCurrent + pushes < m.stackHeightCurrent
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : m.instructionsExecuted + ni < m.instructionsExecuted
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : m.stackSizeCurrent + incrSize < m.stackSizeCurrent
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        unfold chargeTail
        dsimp only []
        split
        · rfl
        · split
          · rfl
          · simp [h]

/-- Zero-operation `GasMeter.charge 0 0 0 0` preserves `gasLeft`, `err`, `instructionsExecuted`,
`stackHeightCurrent`, and `stackSizeCurrent`. -/
theorem GasMeter.charge_zero_preserves_gas_and_counters (m : GasMeter) :
    (m.charge 0 0 0 0).gasLeft = m.gasLeft ∧
    (m.charge 0 0 0 0).err = m.err ∧
    (m.charge 0 0 0 0).instructionsExecuted = m.instructionsExecuted ∧
    (m.charge 0 0 0 0).stackHeightCurrent = m.stackHeightCurrent ∧
    (m.charge 0 0 0 0).stackSizeCurrent = m.stackSizeCurrent := by
  rw [charge_eq_factored]
  have hmul0 : ∀ x : UInt64, Fast.mulHi x 0 = 0 := fun x =>
    (mulHi_eq_zero_iff x 0).mpr (by simp)
  have hge0 : m.gasLeft ≥ 0 := UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  unfold chargeTail
  cases m.chargeEnabled <;> simp [hmul0, hge0, u64SubSat_zero_right]

/-- Exact gas conservation for `GasMeter.charge` in the single-tier / no-overflow regime:
when `m.chargeEnabled = true`, counters do not overflow, tier multipliers do not overflow, and
`cost ≤ m.gasLeft`, `charge` succeeds with exact gas conservation `gasLeft' + cost = gasLeft`
and updates every counter (`instructionsExecuted`, `stackSizeCurrent`, `stackHeightCurrent`)
to its exact formula. -/
theorem GasMeter.charge_conservation_same_tier (m : GasMeter) (ni pushes pops incrSize : UInt64)
    (hc : m.chargeEnabled = true)
    (h_nh : m.stackHeightCurrent.toNat + pushes.toNat < 2 ^ 64)
    (h_ni : m.instructionsExecuted.toNat + ni.toNat < 2 ^ 64)
    (h_ns : m.stackSizeCurrent.toNat + incrSize.toNat < 2 ^ 64)
    (h_ht : ∀ nxt, m.stackHeightNextTierStart = some nxt → ¬ (m.stackHeightCurrent + pushes > nxt))
    (h_it : ∀ nxt, m.instructionsNextTierStart = some nxt → ¬ (m.instructionsExecuted + ni > nxt))
    (h_st : ∀ nxt, m.stackSizeNextTierStart = some nxt → ¬ (m.stackSizeCurrent + incrSize > nxt))
    (h_p1 : m.instructionsCurrentTierMult.toNat * ni.toNat < 2 ^ 64)
    (h_p2 : m.stackSizeCurrentTierMult.toNat * incrSize.toNat < 2 ^ 64)
    (h_p3 : m.stackHeightCurrentTierMult.toNat * pushes.toNat < 2 ^ 64)
    (h_sum : m.instructionsCurrentTierMult.toNat * ni.toNat +
             m.stackSizeCurrentTierMult.toNat * incrSize.toNat +
             m.stackHeightCurrentTierMult.toNat * pushes.toNat ≤ m.gasLeft.toNat) :
    let m' := m.charge ni pushes pops incrSize
    let cost := m.instructionsCurrentTierMult.toNat * ni.toNat +
                m.stackSizeCurrentTierMult.toNat * incrSize.toNat +
                m.stackHeightCurrentTierMult.toNat * pushes.toNat
    m'.err = m.err ∧
    m'.gasLeft.toNat + cost = m.gasLeft.toNat ∧
    m'.instructionsExecuted = m.instructionsExecuted + ni ∧
    m'.stackSizeCurrent = m.stackSizeCurrent + incrSize ∧
    m'.stackHeightCurrent = u64SubSat (m.stackHeightCurrent + pushes) pops := by
  have hm_lt := u64_lt m.gasLeft
  have h1 : ¬ m.stackHeightCurrent + pushes < m.stackHeightCurrent := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt h_nh]; omega
  have h2 : ¬ m.instructionsExecuted + ni < m.instructionsExecuted := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt h_ni]; omega
  have h3 : ¬ m.stackSizeCurrent + incrSize < m.stackSizeCurrent := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt h_ns]; omega
  have hts1 : tierStep m.table.stackHeightTier (m.stackHeightCurrent + pushes)
      m.stackHeightCurrentTierMult m.stackHeightNextTierStart =
      (m.stackHeightCurrentTierMult, m.stackHeightNextTierStart) := by
    unfold tierStep
    cases hopt : m.stackHeightNextTierStart with
    | none => rfl
    | some nxt => simp [h_ht nxt hopt]
  have hts2 : tierStep m.table.instructionTier (m.instructionsExecuted + ni)
      m.instructionsCurrentTierMult m.instructionsNextTierStart =
      (m.instructionsCurrentTierMult, m.instructionsNextTierStart) := by
    unfold tierStep
    cases hopt : m.instructionsNextTierStart with
    | none => rfl
    | some nxt => simp [h_it nxt hopt]
  have hts3 : tierStep m.table.stackSizeTier (m.stackSizeCurrent + incrSize)
      m.stackSizeCurrentTierMult m.stackSizeNextTierStart =
      (m.stackSizeCurrentTierMult, m.stackSizeNextTierStart) := by
    unfold tierStep
    cases hopt : m.stackSizeNextTierStart with
    | none => rfl
    | some nxt => simp [h_st nxt hopt]
  have hm1 : Fast.mulHi m.instructionsCurrentTierMult ni = 0 := (mulHi_eq_zero_iff _ _).mpr h_p1
  have hm2 : Fast.mulHi m.stackSizeCurrentTierMult incrSize = 0 := (mulHi_eq_zero_iff _ _).mpr h_p2
  have hm3 : Fast.mulHi m.stackHeightCurrentTierMult pushes = 0 := (mulHi_eq_zero_iff _ _).mpr h_p3
  let p1 := m.instructionsCurrentTierMult * ni
  let p2 := m.stackSizeCurrentTierMult * incrSize
  let p3 := m.stackHeightCurrentTierMult * pushes
  have hp1_nat : p1.toNat = m.instructionsCurrentTierMult.toNat * ni.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h_p1]
  have hp2_nat : p2.toNat = m.stackSizeCurrentTierMult.toNat * incrSize.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h_p2]
  have hp3_nat : p3.toNat = m.stackHeightCurrentTierMult.toNat * pushes.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h_p3]
  have hs1_nat : (p1 + p2).toNat = p1.toNat + p2.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hamt_nat : (p1 + p2 + p3).toNat = p1.toNat + p2.toNat + p3.toNat := by
    rw [UInt64.toNat_add, hs1_nat, Nat.mod_eq_of_lt (by omega)]
  have hno_ov1 : decide (p1 + p2 < p1) = false := decide_eq_false (by
    rw [UInt64.lt_iff_toNat_lt, hs1_nat]; omega)
  have hno_ov2 : decide (p1 + p2 + p3 < p1 + p2) = false := decide_eq_false (by
    rw [UInt64.lt_iff_toNat_lt, hamt_nat, hs1_nat]; omega)
  have hge_gas : m.gasLeft ≥ p1 + p2 + p3 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, hamt_nat]; omega
  dsimp only [p1, p2, p3] at hno_ov1 hno_ov2 hge_gas
  dsimp only []
  rw [charge_eq_factored]
  dsimp only []
  simp only [h1, h2, h3, hts1, hts2, hts3, ↓reduceIte]
  unfold chargeTail
  dsimp only []
  simp only [hm1, hm2, hm3, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
             hno_ov1, hno_ov2, hc, hge_gas]
  refine ⟨trivial, ?_, trivial, trivial, trivial⟩
  rw [UInt64.toNat_sub_of_le _ _ hge_gas]
  change (m.gasLeft.toNat - (p1 + p2 + p3).toNat) + _ = _
  rw [hamt_nat, hp1_nat, hp2_nat, hp3_nat]; omega

/-- Out-of-gas in `GasMeter.charge` zeroes `gasLeft`, sets `OUT_OF_GAS`, and does NOT apply `pops`. -/
theorem GasMeter.charge_oog_zeroes_gas_and_no_pop (m : GasMeter) (ni pushes pops incrSize : UInt64)
    (hc : m.chargeEnabled = true)
    (h_nh : m.stackHeightCurrent.toNat + pushes.toNat < 2 ^ 64)
    (h_ni : m.instructionsExecuted.toNat + ni.toNat < 2 ^ 64)
    (h_ns : m.stackSizeCurrent.toNat + incrSize.toNat < 2 ^ 64)
    (h_ht : ∀ nxt, m.stackHeightNextTierStart = some nxt → ¬ (m.stackHeightCurrent + pushes > nxt))
    (h_it : ∀ nxt, m.instructionsNextTierStart = some nxt → ¬ (m.instructionsExecuted + ni > nxt))
    (h_st : ∀ nxt, m.stackSizeNextTierStart = some nxt → ¬ (m.stackSizeCurrent + incrSize > nxt))
    (h_p1 : m.instructionsCurrentTierMult.toNat * ni.toNat < 2 ^ 64)
    (h_p2 : m.stackSizeCurrentTierMult.toNat * incrSize.toNat < 2 ^ 64)
    (h_p3 : m.stackHeightCurrentTierMult.toNat * pushes.toNat < 2 ^ 64)
    (h_fit : m.instructionsCurrentTierMult.toNat * ni.toNat +
             m.stackSizeCurrentTierMult.toNat * incrSize.toNat +
             m.stackHeightCurrentTierMult.toNat * pushes.toNat < 2 ^ 64)
    (h_oog : m.gasLeft.toNat < m.instructionsCurrentTierMult.toNat * ni.toNat +
             m.stackSizeCurrentTierMult.toNat * incrSize.toNat +
             m.stackHeightCurrentTierMult.toNat * pushes.toNat) :
    let m' := m.charge ni pushes pops incrSize
    m'.gasLeft = 0 ∧
    m'.err = Move.Format.StatusCode.OUT_OF_GAS ∧
    m'.stackHeightCurrent = m.stackHeightCurrent + pushes := by
  have h1 : ¬ m.stackHeightCurrent + pushes < m.stackHeightCurrent := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt h_nh]; omega
  have h2 : ¬ m.instructionsExecuted + ni < m.instructionsExecuted := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt h_ni]; omega
  have h3 : ¬ m.stackSizeCurrent + incrSize < m.stackSizeCurrent := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt h_ns]; omega
  have hts1 : tierStep m.table.stackHeightTier (m.stackHeightCurrent + pushes)
      m.stackHeightCurrentTierMult m.stackHeightNextTierStart =
      (m.stackHeightCurrentTierMult, m.stackHeightNextTierStart) := by
    unfold tierStep; cases hopt : m.stackHeightNextTierStart with | none => rfl | some nxt => simp [h_ht nxt hopt]
  have hts2 : tierStep m.table.instructionTier (m.instructionsExecuted + ni)
      m.instructionsCurrentTierMult m.instructionsNextTierStart =
      (m.instructionsCurrentTierMult, m.instructionsNextTierStart) := by
    unfold tierStep; cases hopt : m.instructionsNextTierStart with | none => rfl | some nxt => simp [h_it nxt hopt]
  have hts3 : tierStep m.table.stackSizeTier (m.stackSizeCurrent + incrSize)
      m.stackSizeCurrentTierMult m.stackSizeNextTierStart =
      (m.stackSizeCurrentTierMult, m.stackSizeNextTierStart) := by
    unfold tierStep; cases hopt : m.stackSizeNextTierStart with | none => rfl | some nxt => simp [h_st nxt hopt]
  have hm1 : Fast.mulHi m.instructionsCurrentTierMult ni = 0 := (mulHi_eq_zero_iff _ _).mpr h_p1
  have hm2 : Fast.mulHi m.stackSizeCurrentTierMult incrSize = 0 := (mulHi_eq_zero_iff _ _).mpr h_p2
  have hm3 : Fast.mulHi m.stackHeightCurrentTierMult pushes = 0 := (mulHi_eq_zero_iff _ _).mpr h_p3
  let p1 := m.instructionsCurrentTierMult * ni
  let p2 := m.stackSizeCurrentTierMult * incrSize
  let p3 := m.stackHeightCurrentTierMult * pushes
  have hp1_nat : p1.toNat = m.instructionsCurrentTierMult.toNat * ni.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h_p1]
  have hp2_nat : p2.toNat = m.stackSizeCurrentTierMult.toNat * incrSize.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h_p2]
  have hp3_nat : p3.toNat = m.stackHeightCurrentTierMult.toNat * pushes.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h_p3]
  have hs1_nat : (p1 + p2).toNat = p1.toNat + p2.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hamt_nat : (p1 + p2 + p3).toNat = p1.toNat + p2.toNat + p3.toNat := by
    rw [UInt64.toNat_add, hs1_nat, Nat.mod_eq_of_lt (by omega)]
  have hno_ov1 : decide (p1 + p2 < p1) = false := decide_eq_false (by rw [UInt64.lt_iff_toNat_lt, hs1_nat]; omega)
  have hno_ov2 : decide (p1 + p2 + p3 < p1 + p2) = false := decide_eq_false (by rw [UInt64.lt_iff_toNat_lt, hamt_nat, hs1_nat]; omega)
  have hnot_ge : ¬ m.gasLeft ≥ p1 + p2 + p3 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, hamt_nat]; omega
  dsimp only [p1, p2, p3] at hno_ov1 hno_ov2 hnot_ge
  dsimp only []
  rw [charge_eq_factored]
  dsimp only []
  simp only [h1, h2, h3, hts1, hts2, hts3, ↓reduceIte]
  unfold chargeTail
  dsimp only []
  simp only [hm1, hm2, hm3, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
             hno_ov1, hno_ov2, hc, hnot_ge]
  exact ⟨trivial, trivial, trivial⟩

/-- `chargeBytes` monotonically never increases `gasLeft`. -/
theorem GasMeter.chargeBytes_gasLeft_le (m : GasMeter) (size costPerByte : UInt64) :
    (m.chargeBytes size costPerByte).gasLeft ≤ m.gasLeft := by
  unfold GasMeter.chargeBytes
  by_cases hmem : Sui.Protocol.chargeInputAsMemory m.gasModelVersion = true
  · simp only [hmem, ↓reduceIte]
    by_cases hok : (!(m.increaseStackSize size).ok) = true
    · simp only [hok, ↓reduceIte]
      rw [(GasMeter.increaseStackSize_spec m size).1]; exact u64_le_refl _
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      exact u64_le_trans (GasMeter.deductGas_monotone _ _)
        (by rw [(GasMeter.increaseStackSize_spec m size).1]; exact u64_le_refl _)
  · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
    exact GasMeter.deductGas_monotone m _

/-- `chargeNativeFunction` monotonically never increases `gasLeft`. -/
theorem GasMeter.chargeNativeFunction_gasLeft_le (m : GasMeter) (amount retCount retSize : UInt64) :
    (m.chargeNativeFunction amount retCount retSize).gasLeft ≤ m.gasLeft := by
  unfold GasMeter.chargeNativeFunction
  dsimp only []
  by_cases hth : Sui.Protocol.nativeFunctionThresholdExceeded m.gasModelVersion (u64AddSat m.numNativeCalls 1) = true
  · simp only [hth, ↓reduceIte]
    exact GasMeter.charge_gasLeft_le { m with numNativeCalls := u64AddSat m.numNativeCalls 1 } amount retCount 0 retSize
  · simp only [hth, Bool.false_eq_true, ↓reduceIte]
    by_cases hok : (!({ m with numNativeCalls := u64AddSat m.numNativeCalls 1 }.charge 0 retCount 0 retSize).ok) = true
    · simp only [hok, ↓reduceIte]
      exact GasMeter.charge_gasLeft_le { m with numNativeCalls := u64AddSat m.numNativeCalls 1 } 0 retCount 0 retSize
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      exact u64_le_trans (GasMeter.deductGas_monotone _ _)
        (GasMeter.charge_gasLeft_le { m with numNativeCalls := u64AddSat m.numNativeCalls 1 } 0 retCount 0 retSize)

-- ============================================================================
-- Section 3: `Move.Value` — Tags, Integer Width Bounds, Heap & Vector Invariants
-- ============================================================================

theorem Value.mkU8_bound (x : UInt64) :
    (Value.mkU8 x).tag = ValueTag.u8 ∧ (Value.mkU8 x).a.toNat < 2 ^ 8 := by
  unfold Value.mkU8
  refine ⟨rfl, ?_⟩
  rw [UInt64.toNat_and]
  have h : x.toNat &&& (0xff : UInt64).toNat = x.toNat % 2 ^ 8 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  rw [h]
  exact Nat.mod_lt _ (by decide)

theorem Value.mkU16_bound (x : UInt64) :
    (Value.mkU16 x).tag = ValueTag.u16 ∧ (Value.mkU16 x).a.toNat < 2 ^ 16 := by
  unfold Value.mkU16
  refine ⟨rfl, ?_⟩
  rw [UInt64.toNat_and]
  have h : x.toNat &&& (0xffff : UInt64).toNat = x.toNat % 2 ^ 16 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 16
  rw [h]
  exact Nat.mod_lt _ (by decide)

theorem Value.mkU32_bound (x : UInt64) :
    (Value.mkU32 x).tag = ValueTag.u32 ∧ (Value.mkU32 x).a.toNat < 2 ^ 32 := by
  unfold Value.mkU32
  refine ⟨rfl, ?_⟩
  rw [UInt64.toNat_and]
  have h : x.toNat &&& (0xffffffff : UInt64).toNat = x.toNat % 2 ^ 32 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  rw [h]
  exact Nat.mod_lt _ (by decide)

theorem Value.mkU64_bound (x : UInt64) :
    (Value.mkU64 x).tag = ValueTag.u64 ∧ (Value.mkU64 x).a.toNat < 2 ^ 64 :=
  ⟨rfl, u64_lt x⟩

theorem Value.mkBool_spec (b : Bool) :
    (Value.mkBool b).tag = ValueTag.bool ∧
    (Value.mkBool b).a.toNat ≤ 1 ∧
    ((Value.mkBool b).a = 1 ↔ b = true) := by
  cases b <;> unfold Value.mkBool <;> decide

/-- Every slot reference is a reference. -/
theorem Value.isSlotRef_implies_isRef (v : Value) (h : v.isSlotRef = true) :
    v.isRef = true := by
  unfold Value.isSlotRef Value.isRef at *
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · left; left; left; exact h
  · left; left; right; exact h
  · right; exact h

/-- Non-reference constructors never satisfy `Value.isRef`. -/
theorem Value.scalars_not_ref (x lo hi : UInt64) (b : Bool) :
    (Value.mkU8 x).isRef = false ∧ (Value.mkU16 x).isRef = false ∧
    (Value.mkU32 x).isRef = false ∧ (Value.mkU64 x).isRef = false ∧
    (Value.mkU128 lo hi).isRef = false ∧ (Value.mkU256 x).isRef = false ∧
    (Value.mkBool b).isRef = false ∧ (Value.mkAddress x).isRef = false ∧
    (Value.mkContainer x).isRef = false := by
  unfold Value.isRef Value.mkU8 Value.mkU16 Value.mkU32 Value.mkU64 Value.mkU128
         Value.mkU256 Value.mkBool Value.mkAddress Value.mkContainer
         ValueTag.u8 ValueTag.u16 ValueTag.u32 ValueTag.u64 ValueTag.u128
         ValueTag.u256 ValueTag.bool ValueTag.address ValueTag.container
         ValueTag.refLocal ValueTag.refField ValueTag.refPrimElem ValueTag.refRoot
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem ContainerKind.isPrimVec_implies_isVector (k : UInt8) (h : ContainerKind.isPrimVec k = true) :
    ContainerKind.isVector k = true := by
  unfold ContainerKind.isPrimVec ContainerKind.isVector ContainerKind.vecU8 ContainerKind.vec at *
  simp only [decide_eq_true_eq, ge_iff_le] at h ⊢
  rw [UInt8.le_iff_toNat_le] at h ⊢
  have h3 : (3 : UInt8).toNat = 3 := rfl
  have h2 : (2 : UInt8).toNat = 2 := rfl
  rw [h3] at h; rw [h2]; omega

/-- Every primitive vector kind (`3..10`) has exact element byte width. -/
theorem ContainerKind.primVec_width_and_tag :
    ContainerKind.elemWidth ContainerKind.vecU8 = 1 ∧
    ContainerKind.elemWidth ContainerKind.vecBool = 1 ∧
    ContainerKind.elemWidth ContainerKind.vecU16 = 2 ∧
    ContainerKind.elemWidth ContainerKind.vecU32 = 4 ∧
    ContainerKind.elemWidth ContainerKind.vecU64 = 8 ∧
    ContainerKind.elemWidth ContainerKind.vecU128 = 16 ∧
    ContainerKind.elemWidth ContainerKind.vecU256 = 32 ∧
    ContainerKind.elemWidth ContainerKind.vecAddress = 32 ∧
    ContainerKind.elemWidth ContainerKind.vec = 0 := by
  decide

/-- Container allocation monotonically increments `containers.size` by 1 and stores `c` at the returned handle. -/
theorem Heap.allocContainer_spec (h : Heap) (c : Container) (hb : h.containers.size < 2 ^ 64) :
    let r := h.allocContainer c
    r.heap.containers.size = h.containers.size + 1 ∧
    r.idx.toNat = h.containers.size ∧
    r.heap.containers[r.idx.toNat]! = c := by
  cases h with
  | mk containers boxes roots locals =>
    unfold Heap.allocContainer
    dsimp only [] at hb ⊢
    have hidx : containers.size.toUInt64.toNat = containers.size := by
      rw [nat_toUInt64_toNat, Nat.mod_eq_of_lt hb]
    refine ⟨Array.size_push c, hidx, ?_⟩
    rw [hidx, getElem!_pos _ _ (by rw [Array.size_push]; exact Nat.lt_succ_self _)]
    exact Array.getElem_push_eq

/-- Root allocation monotonically increments `roots.size` by 1 and `readSlotRef` immediately retrieves `v`. -/
theorem Heap.allocRoot_spec (h : Heap) (v : Value) (hb : h.roots.size < 2 ^ 64) :
    let r := h.allocRoot v
    r.heap.roots.size = h.roots.size + 1 ∧
    r.idx.toNat = h.roots.size ∧
    r.heap.readSlotRef (Value.mkRefRoot r.idx) = some v := by
  cases h with
  | mk containers boxes roots locals =>
    unfold Heap.allocRoot Heap.readSlotRef Value.mkRefRoot
    dsimp only [] at hb ⊢
    have hidx : roots.size.toUInt64.toNat = roots.size := by
      rw [nat_toUInt64_toNat, Nat.mod_eq_of_lt hb]
    refine ⟨Array.size_push v, hidx, ?_⟩
    simp only [ValueTag.refRoot, ValueTag.refLocal, ValueTag.refField,
               beq_self_eq_true, ↓reduceIte,
               show ((13 : UInt8) == 10) = false by decide,
               show ((13 : UInt8) == 11) = false by decide, Bool.false_eq_true]
    rw [hidx, getElem!_pos _ _ (by rw [Array.size_push]; exact Nat.lt_succ_self _), Array.getElem_push_eq]

/-- `allocBoxU256` grows `boxes` by 32 bytes and `readU256` reads back the exact 4 limbs `(w0, w1, w2, w3)`. -/
theorem Heap.allocBoxU256_roundtrip (h : Heap) (w0 w1 w2 w3 : UInt64)
    (halign : h.boxes.size % 32 = 0) (hb : h.boxes.size / 32 < 2 ^ 64) :
    let r := h.allocBoxU256 w0 w1 w2 w3
    r.heap.boxes.size = h.boxes.size + 32 ∧
    r.heap.readU256 r.idx = ⟨w0, w1, w2, w3⟩ := by
  cases h with
  | mk containers boxes roots locals =>
    unfold Heap.allocBoxU256 Heap.readU256
    dsimp only [] at halign hb ⊢
    let b1 := Fast.push64 boxes w0
    let b2 := Fast.push64 b1 w1
    let b3 := Fast.push64 b2 w2
    let b4 := Fast.push64 b3 w3
    have s1 : b1.size = boxes.size + 8 := push64_size boxes w0
    have s2 : b2.size = boxes.size + 16 := by rw [push64_size, s1]
    have s3 : b3.size = boxes.size + 24 := by rw [push64_size, s2]
    have s4 : b4.size = boxes.size + 32 := by rw [push64_size, s3]
    have hidx : (boxes.size / 32).toUInt64.toNat * 32 = boxes.size := by
      rw [nat_toUInt64_toNat, Nat.mod_eq_of_lt hb]
      omega
    have le64_push64_pres : ∀ (arr : ByteArray) (w : UInt64) (off : Nat),
        off + 8 ≤ arr.size → Fast.le64 (Fast.push64 arr w) off = Fast.le64 arr off := by
      intro arr w off hoff
      have hbyte : ∀ (i : Nat), i < 8 →
          Fast.byte (Fast.push64 arr w) (off + i) = Fast.byte arr (off + i) := by
        intro i hi
        unfold Fast.push64 Fast.push32 Fast.push16
        rw [fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
        rw [fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
        rw [fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
        rw [fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
        rw [fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
        rw [fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
        rw [fast_byte_push_lt _ _ (by simp only [ByteArray.size_push]; omega)]
        rw [fast_byte_push_lt _ _ (by omega)]
      rw [fast_le64_unfold, fast_le64_unfold]
      rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
          hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]
    refine ⟨s4, ?_⟩
    rw [hidx]
    have r0 : Fast.le64 b4 boxes.size = w0 := by
      rw [le64_push64_pres b3 w3 _ (by omega), le64_push64_pres b2 w2 _ (by omega),
          le64_push64_pres b1 w1 _ (by omega), le64_push64]
    have r1 : Fast.le64 b4 (boxes.size + 8) = w1 := by
      rw [le64_push64_pres b3 w3 _ (by omega), le64_push64_pres b2 w2 _ (by omega), ← s1, le64_push64]
    have r2 : Fast.le64 b4 (boxes.size + 16) = w2 := by
      rw [le64_push64_pres b3 w3 _ (by omega), ← s2, le64_push64]
    have r3 : Fast.le64 b4 (boxes.size + 24) = w3 := by
      rw [← s3, le64_push64]
    change U256.mk (Fast.le64 b4 boxes.size) (Fast.le64 b4 (boxes.size + 8))
                   (Fast.le64 b4 (boxes.size + 16)) (Fast.le64 b4 (boxes.size + 24)) = ⟨w0, w1, w2, w3⟩
    rw [r0, r1, r2, r3]

private theorem array_getBang_setBang_eq {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  simp [Array.set!_eq_setIfInBounds, getElem!_pos, hi]

/-- Writing through a valid `refLocal` and reading back returns the exact written value. -/
theorem Heap.writeRef_readSlotRef_local (h : Heap) (slotIdx : UInt64) (v : Value)
    (hi : slotIdx.toNat < h.locals.size) :
    (h.writeRef (Value.mkRefLocal slotIdx) v).readSlotRef (Value.mkRefLocal slotIdx) = some v := by
  cases h with
  | mk containers boxes roots locals =>
    unfold Heap.writeRef Heap.setLocal Heap.readSlotRef Value.mkRefLocal
    simp only [ValueTag.refLocal, beq_self_eq_true, ↓reduceIte]
    rw [array_getBang_setBang_eq _ _ _ hi]

/-- Writing through a valid `refRoot` and reading back returns the exact written value. -/
theorem Heap.writeRef_readSlotRef_root (h : Heap) (rootIdx : UInt64) (v : Value)
    (hi : rootIdx.toNat < h.roots.size) :
    (h.writeRef (Value.mkRefRoot rootIdx) v).readSlotRef (Value.mkRefRoot rootIdx) = some v := by
  cases h with
  | mk containers boxes roots locals =>
    unfold Heap.writeRef Heap.readSlotRef Value.mkRefRoot
    simp only [ValueTag.refRoot, ValueTag.refLocal, ValueTag.refField,
               beq_self_eq_true, ↓reduceIte,
               show ((13 : UInt8) == 10) = false by decide,
               show ((13 : UInt8) == 11) = false by decide, Bool.false_eq_true]
    rw [array_getBang_setBang_eq _ _ _ hi]

/-- Writing through a valid `refField` and reading back returns the exact written value. -/
theorem Heap.writeRef_readSlotRef_field (h : Heap) (cid fieldIdx : UInt64) (v : Value)
    (hc : cid.toNat < h.containers.size)
    (hf : fieldIdx.toNat < h.containers[cid.toNat]!.vals.size) :
    (h.writeRef (Value.mkRefField cid fieldIdx) v).readSlotRef (Value.mkRefField cid fieldIdx) = some v := by
  cases h with
  | mk containers boxes roots locals =>
    unfold Heap.writeRef Heap.readSlotRef Value.mkRefField
    have hc' : cid.toNat < (containers.set! cid.toNat emptyContainer).size := by
      rw [Array.size_set!]; exact hc
    simp only [ValueTag.refField, ValueTag.refLocal, ValueTag.refRoot,
               beq_self_eq_true, ↓reduceIte,
               show ((11 : UInt8) == 10) = false by decide,
               show ((11 : UInt8) == 13) = false by decide, Bool.false_eq_true]
    rw [array_getBang_setBang_eq _ _ _ hc']
    dsimp only []
    rw [array_getBang_setBang_eq _ _ _ hf]

/-- `vecPushBack` preserves container count and increments container `cid`'s length by 1. -/
theorem Heap.vecPushBack_len (h : Heap) (cid : Nat) (v : Value) (hc : cid < h.containers.size) :
    (h.vecPushBack cid v).containers.size = h.containers.size ∧
    (h.vecPushBack cid v).containers[cid]!.len = h.containers[cid]!.len + 1 := by
  cases h with
  | mk containers boxes roots locals =>
    unfold Heap.vecPushBack
    have hc' : cid < (containers.set! cid emptyContainer).size := by rw [Array.size_set!]; exact hc
    dsimp only []
    split
    · refine ⟨by rw [Array.size_set!, Array.size_set!], ?_⟩
      rw [array_getBang_setBang_eq _ _ _ hc']
    · refine ⟨by rw [Array.size_set!, Array.size_set!], ?_⟩
      rw [array_getBang_setBang_eq _ _ _ hc']

/-- `vecPopBack` on an empty vector leaves the heap unchanged and returns `Value.invalid`. -/
theorem Heap.vecPopBack_empty (h : Heap) (cid : Nat) (hempty : h.containers[cid]!.len = 0) :
    h.vecPopBack cid = ⟨h, Value.invalid⟩ := by
  cases h with
  | mk containers boxes roots locals =>
    unfold Heap.vecPopBack
    simp [hempty]

/-- `vecPopBack` on a non-empty vector decrements container `cid`'s length by 1. -/
theorem Heap.vecPopBack_nonempty_len (h : Heap) (cid : Nat)
    (hc : cid < h.containers.size) (hne : h.containers[cid]!.len ≠ 0) :
    (h.vecPopBack cid).heap.containers[cid]!.len = h.containers[cid]!.len - 1 := by
  cases h with
  | mk containers boxes roots locals =>
    unfold Heap.vecPopBack
    have hc' : cid < (containers.set! cid emptyContainer).size := by rw [Array.size_set!]; exact hc
    dsimp only []
    simp only [beq_iff_eq, hne, ↓reduceIte]
    by_cases hp : ContainerKind.isPrimVec containers[cid]!.kind = true
    · simp only [hp, ↓reduceIte]
      have hbox : ∀ (h1 : Heap) (bs : ByteArray) (off : Nat),
          (h1.allocBox32At bs off).heap.containers = h1.containers := by
        intro h1 bs off; cases h1; unfold Heap.allocBox32At; rfl
      repeat (first | (try rw [hbox]); exact congrArg Container.len (array_getBang_setBang_eq _ _ _ hc') | split)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact congrArg Container.len (array_getBang_setBang_eq _ _ _ hc')

/-- Swapping an element with itself is the identity on `Heap`. -/
theorem Heap.vecSwap_self (h : Heap) (cid i : Nat) :
    h.vecSwap cid i i = h := by
  unfold Heap.vecSwap
  simp [Id.run, pure]

-- ============================================================================
-- Section 4: Exact 128-bit Arithmetic Soundness (`Move.Value.u128*`)
-- ============================================================================

/-- Mathematical `Nat` interpretation of a 128-bit unsigned integer `(lo, hi)`. -/
def u128Val (lo hi : UInt64) : Nat := lo.toNat + hi.toNat * 2 ^ 64

theorem u128Val_lt (lo hi : UInt64) : u128Val lo hi < 2 ^ 128 := by
  unfold u128Val
  have h1 := u64_lt lo
  have h2 := u64_lt hi
  omega

/-- Exact trichotomy of `u128Cmp` against mathematical `u128Val`. -/
theorem u128Cmp_spec (aLo aHi bLo bHi : UInt64) :
    (u128Cmp aLo aHi bLo bHi = 0 ↔ u128Val aLo aHi < u128Val bLo bHi) ∧
    (u128Cmp aLo aHi bLo bHi = 1 ↔ u128Val aLo aHi = u128Val bLo bHi) ∧
    (u128Cmp aLo aHi bLo bHi = 2 ↔ u128Val aLo aHi > u128Val bLo bHi) := by
  unfold u128Cmp u128Val
  have ha0 := u64_lt aLo; have ha1 := u64_lt aHi
  have hb0 := u64_lt bLo; have hb1 := u64_lt bHi
  by_cases h1 : aHi < bHi
  · simp only [h1, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at h1; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : bHi < aHi
    · have h2' : aHi > bHi := h2
      simp only [h2', ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at h2; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
    · have h2' : ¬ aHi > bHi := h2
      simp only [h2', ↓reduceIte]
      rw [UInt64.lt_iff_toNat_lt] at h1 h2
      by_cases h3 : aLo < bLo
      · simp only [h3, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at h3; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
      · simp only [h3, ↓reduceIte]
        by_cases h4 : bLo < aLo
        · have h4' : aLo > bLo := h4
          simp only [h4', ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at h4; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
        · have h4' : ¬ aLo > bLo := h4
          simp only [h4', ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at h3 h4; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

private theorem add_with_carry_spec (x y cIn : UInt64) (hc : cIn.toNat ≤ 1) :
    let t := x + y
    let ca : UInt64 := if t < x then 1 else 0
    let s := t + cIn
    let cb : UInt64 := if s < t then 1 else 0
    (ca + cb).toNat ≤ 1 ∧
    s.toNat + (ca + cb).toNat * 2 ^ 64 = x.toNat + y.toNat + cIn.toNat := by
  have hx := u64_lt x; have hy := u64_lt y
  have ht_mod : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 64 := UInt64.toNat_add x y
  by_cases hxy : x.toNat + y.toNat < 2 ^ 64
  · have ht : (x + y).toNat = x.toNat + y.toNat := by rw [ht_mod, Nat.mod_eq_of_lt hxy]
    have hca : ¬ x + y < x := by rw [UInt64.lt_iff_toNat_lt, ht]; omega
    simp only [hca, ↓reduceIte]
    have hs_mod : (x + y + cIn).toNat = (x.toNat + y.toNat + cIn.toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_add, ht]
    by_cases hs : x.toNat + y.toNat + cIn.toNat < 2 ^ 64
    · have hs_eq : (x + y + cIn).toNat = x.toNat + y.toNat + cIn.toNat := by
        rw [hs_mod, Nat.mod_eq_of_lt hs]
      have hcb : ¬ x + y + cIn < x + y := by rw [UInt64.lt_iff_toNat_lt, hs_eq, ht]; omega
      simp only [hcb, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_zero]; omega
    · have hs_eq : (x + y + cIn).toNat = x.toNat + y.toNat + cIn.toNat - 2 ^ 64 := by
        rw [hs_mod]; omega
      have hcb : x + y + cIn < x + y := by rw [UInt64.lt_iff_toNat_lt, hs_eq, ht]; omega
      simp only [hcb, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_zero, UInt64.toNat_one]; omega
  · have ht : (x + y).toNat = x.toNat + y.toNat - 2 ^ 64 := by rw [ht_mod]; omega
    have hca : x + y < x := by rw [UInt64.lt_iff_toNat_lt, ht]; omega
    simp only [hca, ↓reduceIte]
    have hlt_s : (x + y).toNat + cIn.toNat < 2 ^ 64 := by omega
    have hs_eq : (x + y + cIn).toNat = (x + y).toNat + cIn.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt_s]
    have hcb : ¬ x + y + cIn < x + y := by rw [UInt64.lt_iff_toNat_lt, hs_eq]; omega
    simp only [hcb, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_zero, UInt64.toNat_one]; omega

/-- **Exact Move 128-bit Addition Abort Soundness:**
`u128Add` succeeds iff the exact mathematical sum is `< 2^128`, and on success returns that exact sum. -/
theorem u128Add_spec (aLo aHi bLo bHi : UInt64) :
    let r := u128Add aLo aHi bLo bHi
    (r.ok = true ↔ u128Val aLo aHi + u128Val bLo bHi < 2 ^ 128) ∧
    (r.ok = true → u128Val r.lo r.hi = u128Val aLo aHi + u128Val bLo bHi) := by
  unfold u128Add u128Val
  have ha0 := u64_lt aLo; have hb0 := u64_lt bLo
  let lo := aLo + bLo
  let c1 : UInt64 := if lo < aLo then 1 else 0
  have hc1_le : c1.toNat ≤ 1 := by dsimp only [c1]; split <;> simp
  have hlo_eq : lo.toNat + c1.toNat * 2 ^ 64 = aLo.toNat + bLo.toNat := by
    have hlo : lo.toNat = (aLo.toNat + bLo.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
    dsimp only [c1]
    by_cases h : lo < aLo
    · simp only [h, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt, hlo] at h; simp; omega
    · simp only [h, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt, hlo] at h; simp; omega
  have ⟨hhi_c, hhi_eq⟩ := add_with_carry_spec aHi bHi c1 hc1_le
  let hi1 := aHi + bHi
  let c2 : UInt64 := if hi1 < aHi then 1 else 0
  let hi := hi1 + c1
  let c3 : UInt64 := if hi < hi1 then 1 else 0
  have hlo_lt := u64_lt lo; have hhi_lt := u64_lt hi
  have htotal : lo.toNat + hi.toNat * 2 ^ 64 + (c2 + c3).toNat * 2 ^ 128 =
      (aLo.toNat + aHi.toNat * 2 ^ 64) + (bLo.toNat + bHi.toNat * 2 ^ 64) := by
    change lo.toNat + hi.toNat * 2 ^ 64 + (c2 + c3).toNat * 2 ^ 128 = _
    have hhi_eq' : hi.toNat + (c2 + c3).toNat * 2 ^ 64 = aHi.toNat + bHi.toNat + c1.toNat := hhi_eq
    omega
  change let r : U128Res := if c2 + c3 != 0 then ⟨false, 0, 0⟩ else ⟨true, lo, hi⟩
         (r.ok = true ↔ aLo.toNat + aHi.toNat * 2 ^ 64 + (bLo.toNat + bHi.toNat * 2 ^ 64) < 2 ^ 128) ∧
         (r.ok = true → r.lo.toNat + r.hi.toNat * 2 ^ 64 = aLo.toNat + aHi.toNat * 2 ^ 64 + (bLo.toNat + bHi.toNat * 2 ^ 64))
  dsimp only []
  by_cases hcf : (c2 + c3 != 0) = true
  · simp only [hcf, ↓reduceIte, Bool.false_eq_true, false_iff, false_implies, and_true]
    have hpos : (c2 + c3).toNat ≥ 1 := by
      have : c2 + c3 ≠ 0 := by simpa using hcf
      have : (c2 + c3).toNat ≠ 0 := fun hz => this (UInt64.toNat_inj.mp hz)
      omega
    omega
  · simp only [hcf, Bool.false_eq_true, ↓reduceIte, true_iff, true_implies]
    have hzero : (c2 + c3).toNat = 0 := by
      have : c2 + c3 = 0 := by simpa using hcf
      rw [this]; rfl
    rw [hzero, Nat.zero_mul, Nat.add_zero] at htotal
    exact ⟨by omega, htotal⟩

/-- **Exact Move 128-bit Subtraction Abort Soundness:**
`u128Sub` succeeds iff `b ≤ a`, and on success satisfies `r + b = a`. -/
theorem u128Sub_spec (aLo aHi bLo bHi : UInt64) :
    let r := u128Sub aLo aHi bLo bHi
    (r.ok = true ↔ u128Val bLo bHi ≤ u128Val aLo aHi) ∧
    (r.ok = true → u128Val r.lo r.hi + u128Val bLo bHi = u128Val aLo aHi) := by
  unfold u128Sub u128Val
  have ha0 := u64_lt aLo; have ha1 := u64_lt aHi
  have hb0 := u64_lt bLo; have hb1 := u64_lt bHi
  by_cases hunder : (aHi < bHi || (aHi == bHi && aLo < bLo)) = true
  · simp only [hunder, ↓reduceIte, Bool.false_eq_true, false_iff, false_implies, and_true]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
               UInt64.lt_iff_toNat_lt] at hunder
    rcases hunder with h | ⟨heq, h⟩
    · omega
    · subst heq; omega
  · simp only [hunder, Bool.false_eq_true, ↓reduceIte, true_iff, true_implies]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
               UInt64.lt_iff_toNat_lt, not_or, not_and] at hunder
    have hge_hi : bHi.toNat ≤ aHi.toNat := by omega
    by_cases hbw : aLo < bLo
    · have hbw_nat : aLo.toNat < bLo.toNat := UInt64.lt_iff_toNat_lt.mp hbw
      have hgt_hi : bHi.toNat < aHi.toNat := by
        have hne : aHi ≠ bHi := fun heq => hunder.2 heq hbw_nat
        have : aHi.toNat ≠ bHi.toNat := fun h => hne (UInt64.toNat_inj.mp h)
        omega
      simp only [hbw, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      have hlo : (aLo - bLo).toNat = 2 ^ 64 - bLo.toNat + aLo.toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      have hhi1 : (aHi - bHi).toNat = aHi.toNat - bHi.toNat :=
        UInt64.toNat_sub_of_le aHi bHi (UInt64.le_iff_toNat_le.mpr (by omega))
      have hhi2 : (aHi - bHi - 1).toNat = (aHi - bHi).toNat - 1 :=
        UInt64.toNat_sub_of_le (aHi - bHi) 1 (UInt64.le_iff_toNat_le.mpr (by rw [hhi1]; simp; omega))
      rw [hlo, hhi2, hhi1]; omega
    · have hge_lo : bLo.toNat ≤ aLo.toNat := by
        rw [UInt64.lt_iff_toNat_lt] at hbw; omega
      simp only [hbw, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      have hlo : (aLo - bLo).toNat = aLo.toNat - bLo.toNat :=
        UInt64.toNat_sub_of_le aLo bLo (UInt64.le_iff_toNat_le.mpr hge_lo)
      have hhi1 : (aHi - bHi).toNat = aHi.toNat - bHi.toNat :=
        UInt64.toNat_sub_of_le aHi bHi (UInt64.le_iff_toNat_le.mpr hge_hi)
      have hhi2 : (aHi - bHi - 0).toNat = (aHi - bHi).toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))]; simp
      rw [hlo, hhi2, hhi1]; omega

/-- **Exact Move 128-bit Multiplication Abort Soundness:**
`u128Mul` succeeds iff the exact product is `< 2^128`, and on success returns that exact product. -/
theorem u128Mul_spec (aLo aHi bLo bHi : UInt64) :
    let r := u128Mul aLo aHi bLo bHi
    (r.ok = true ↔ u128Val aLo aHi * u128Val bLo bHi < 2 ^ 128) ∧
    (r.ok = true → u128Val r.lo r.hi = u128Val aLo aHi * u128Val bLo bHi) := by
  unfold u128Mul u128Val
  have ha0 := u64_lt aLo; have ha1 := u64_lt aHi
  have hb0 := u64_lt bLo; have hb1 := u64_lt bHi
  have hprod : (aLo.toNat + aHi.toNat * 2 ^ 64) * (bLo.toNat + bHi.toNat * 2 ^ 64) =
      aLo.toNat * bLo.toNat + (aLo.toNat * bHi.toNat + aHi.toNat * bLo.toNat) * 2 ^ 64 +
      (aHi.toNat * bHi.toNat) * 2 ^ 128 := by
    have e1 : (aLo.toNat + aHi.toNat * 2 ^ 64) * (bLo.toNat + bHi.toNat * 2 ^ 64) =
        aLo.toNat * bLo.toNat + aLo.toNat * (bHi.toNat * 2 ^ 64) +
        (aHi.toNat * 2 ^ 64) * bLo.toNat + (aHi.toNat * 2 ^ 64) * (bHi.toNat * 2 ^ 64) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [e1]
    have e2 : (aHi.toNat * 2 ^ 64) * (bHi.toNat * 2 ^ 64) = aHi.toNat * bHi.toNat * 2 ^ 128 := by
      have : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
      rw [← this]; ac_rfl
    have e3 : aLo.toNat * (bHi.toNat * 2 ^ 64) = aLo.toNat * bHi.toNat * 2 ^ 64 := by ac_rfl
    have e4 : aHi.toNat * 2 ^ 64 * bLo.toNat = aHi.toNat * bLo.toNat * 2 ^ 64 := by ac_rfl
    rw [e2, e3, e4]
    omega
  by_cases hhh : (aHi != 0 && bHi != 0) = true
  · simp only [hhh, ↓reduceIte, Bool.false_eq_true, false_iff, false_implies, and_true]
    simp only [Bool.and_eq_true, bne_iff_ne] at hhh
    have h1 : aHi.toNat ≥ 1 := by
      have : aHi.toNat ≠ 0 := fun hz => hhh.1 (UInt64.toNat_inj.mp hz); omega
    have h2 : bHi.toNat ≥ 1 := by
      have : bHi.toNat ≠ 0 := fun hz => hhh.2 (UInt64.toNat_inj.mp hz); omega
    have h3 : aHi.toNat * bHi.toNat ≥ 1 := Nat.mul_pos h1 h2
    rw [hprod]; omega
  · simp only [hhh, Bool.false_eq_true, ↓reduceIte]
    have hhi_zero : aHi.toNat * bHi.toNat = 0 := by
      by_cases ha : aHi = 0
      · simp [ha]
      · by_cases hb : bHi = 0
        · simp [hb]
        · exfalso; apply hhh; simp [ha, hb]
    rw [hhi_zero, Nat.zero_mul, Nat.add_zero] at hprod
    have h0ex := mulHi_exact aLo bLo
    have h1iff := mulHi_eq_zero_iff aLo bHi
    have h2iff := mulHi_eq_zero_iff aHi bLo
    by_cases hmid : (Fast.mulHi aLo bHi != 0 || Fast.mulHi aHi bLo != 0) = true
    · simp only [hmid, ↓reduceIte, Bool.false_eq_true, false_iff, false_implies, and_true]
      simp only [Bool.or_eq_true, bne_iff_ne] at hmid
      rcases hmid with h | h
      · have : ¬ aLo.toNat * bHi.toNat < 2 ^ 64 := fun hlt => h (h1iff.mpr hlt)
        rw [hprod]; omega
      · have : ¬ aHi.toNat * bLo.toNat < 2 ^ 64 := fun hlt => h (h2iff.mpr hlt)
        rw [hprod]; omega
    · simp only [hmid, Bool.false_eq_true, ↓reduceIte]
      have hm1z : Fast.mulHi aLo bHi = 0 := by
        by_cases h : Fast.mulHi aLo bHi = 0
        · exact h
        · exfalso; apply hmid; simp [h]
      have hm2z : Fast.mulHi aHi bLo = 0 := by
        by_cases h : Fast.mulHi aHi bLo = 0
        · exact h
        · exfalso; apply hmid; simp [h]
      have hp1_lt : aLo.toNat * bHi.toNat < 2 ^ 64 := h1iff.mp hm1z
      have hp2_lt : aHi.toNat * bLo.toNat < 2 ^ 64 := h2iff.mp hm2z
      have hp1 : (aLo * bHi).toNat = aLo.toNat * bHi.toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hp1_lt]
      have hp2 : (aHi * bLo).toNat = aHi.toNat * bLo.toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hp2_lt]
      have hp0hi_lt := u64_lt (Fast.mulHi aLo bLo)
      have hp0lo_lt := u64_lt (aLo * bLo)
      have htotal : aLo.toNat * bLo.toNat + (aLo.toNat * bHi.toNat + aHi.toNat * bLo.toNat) * 2 ^ 64 =
          (aLo * bLo).toNat + ((Fast.mulHi aLo bLo).toNat + (aLo * bHi).toNat + (aHi * bLo).toNat) * 2 ^ 64 := by
        rw [← h0ex, ← hp1, ← hp2, Nat.add_mul, Nat.add_mul, Nat.add_mul]
        ac_rfl
      by_cases hov1 : Fast.mulHi aLo bLo + aLo * bHi < Fast.mulHi aLo bLo
      · simp only [hov1, ↓reduceIte, Bool.false_eq_true, false_iff, false_implies, and_true]
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hov1
        rw [hprod, htotal]; omega
      · simp only [hov1, ↓reduceIte]
        have hs1_lt : (Fast.mulHi aLo bLo).toNat + (aLo * bHi).toNat < 2 ^ 64 := by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hov1; omega
        have hs1 : (Fast.mulHi aLo bLo + aLo * bHi).toNat = (Fast.mulHi aLo bLo).toNat + (aLo * bHi).toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt hs1_lt]
        by_cases hov2 : Fast.mulHi aLo bLo + aLo * bHi + aHi * bLo < Fast.mulHi aLo bLo + aLo * bHi
        · simp only [hov2, ↓reduceIte, Bool.false_eq_true, false_iff, false_implies, and_true]
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hs1] at hov2
          rw [hprod, htotal]; omega
        · simp only [hov2, ↓reduceIte, true_iff, true_implies]
          have hs2_lt : (Fast.mulHi aLo bLo).toNat + (aLo * bHi).toNat + (aHi * bLo).toNat < 2 ^ 64 := by
            rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hs1] at hov2; omega
          have hs2 : (Fast.mulHi aLo bLo + aLo * bHi + aHi * bLo).toNat =
              (Fast.mulHi aLo bLo).toNat + (aLo * bHi).toNat + (aHi * bLo).toNat := by
            rw [UInt64.toNat_add, hs1, Nat.mod_eq_of_lt hs2_lt]
          rw [hprod, htotal, hs2]
          exact ⟨by omega, rfl⟩

/-- **Exact Move 128-bit Shift Left Soundness:**
`u128Shl` succeeds iff `sh < 128`, and on success returns `(a * 2^sh) % 2^128`. -/
theorem u128Shl_spec (lo hi : UInt64) (sh : Nat) :
    let r := u128Shl lo hi sh
    (r.ok = true ↔ sh < 128) ∧
    (r.ok = true → u128Val r.lo r.hi = (u128Val lo hi * 2 ^ sh) % 2 ^ 128) := by
  unfold u128Shl u128Val
  have hlo := u64_lt lo
  have hhi := u64_lt hi
  by_cases hge : sh ≥ 128
  · simp [hge]
  · simp only [hge, ↓reduceIte]
    by_cases hz : sh = 0
    · subst hz
      simp only [beq_self_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one, true_iff, true_implies]
      exact ⟨by omega, (Nat.mod_eq_of_lt (by omega)).symm⟩
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      by_cases h64 : sh ≥ 64
      · simp only [h64, ↓reduceIte, true_iff, true_implies, UInt64.toNat_zero, Nat.zero_add]
        refine ⟨by omega, ?_⟩
        rw [UInt64.toNat_shiftLeft]
        have hs : (sh - 64).toUInt64.toNat % 64 = sh - 64 := by rw [nat_toUInt64_toNat]; omega
        rw [hs, Nat.shiftLeft_eq]
        have hpow : 2 ^ sh = 2 ^ (sh - 64) * 2 ^ 64 := by
          rw [← Nat.pow_add, Nat.sub_add_cancel h64]
        rw [hpow]
        have h2128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
        have h_hi_mul : hi.toNat * 2 ^ 64 * (2 ^ (sh - 64) * 2 ^ 64) =
            hi.toNat * 2 ^ (sh - 64) * 2 ^ 128 := by
          rw [h2128]; ac_rfl
        rw [Nat.add_mul, h_hi_mul, Nat.add_mul_mod_self_right, ← Nat.mul_assoc,
            h2128, Nat.mul_mod_mul_right]
      · simp only [h64, ↓reduceIte, true_iff, true_implies]
        refine ⟨by omega, ?_⟩
        rw [UInt64.toNat_shiftLeft, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]
        have hs : sh.toUInt64.toNat % 64 = sh := by rw [nat_toUInt64_toNat]; omega
        have hr : (64 - sh).toUInt64.toNat % 64 = 64 - sh := by rw [nat_toUInt64_toNat]; omega
        rw [hs, hr, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        have hpow64 : 2 ^ 64 = 2 ^ (64 - sh) * 2 ^ sh := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        have hq_lt : lo.toNat / 2 ^ (64 - sh) < 2 ^ sh := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow64]; exact hlo
        have hmod_sh : hi.toNat * 2 ^ sh % 2 ^ 64 = (hi.toNat % 2 ^ (64 - sh)) * 2 ^ sh := by
          rw [hpow64, Nat.mul_mod_mul_right]
        rw [hmod_sh, nat_lor_shift_comm hq_lt]
        have hlo_div : lo.toNat * 2 ^ sh = (lo.toNat / 2 ^ (64 - sh)) * 2 ^ 64 + lo.toNat * 2 ^ sh % 2 ^ 64 := by
          have hd : lo.toNat * 2 ^ sh / 2 ^ 64 = lo.toNat / 2 ^ (64 - sh) := by
            rw [hpow64, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
          have hrem := Nat.div_add_mod (lo.toNat * 2 ^ sh) (2 ^ 64)
          rw [hd, Nat.mul_comm (2 ^ 64)] at hrem
          omega
        have h2128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
        have hhi_decomp : hi.toNat * 2 ^ 64 * 2 ^ sh =
            (hi.toNat / 2 ^ (64 - sh)) * 2 ^ 128 + (hi.toNat % 2 ^ (64 - sh)) * 2 ^ sh * 2 ^ 64 := by
          have h1 := Nat.div_add_mod hi.toNat (2 ^ (64 - sh))
          calc hi.toNat * 2 ^ 64 * 2 ^ sh
              = (2 ^ (64 - sh) * (hi.toNat / 2 ^ (64 - sh)) + hi.toNat % 2 ^ (64 - sh)) * 2 ^ 64 * 2 ^ sh := by rw [h1]
            _ = 2 ^ (64 - sh) * (hi.toNat / 2 ^ (64 - sh)) * 2 ^ 64 * 2 ^ sh +
                (hi.toNat % 2 ^ (64 - sh)) * 2 ^ 64 * 2 ^ sh := by rw [Nat.add_mul, Nat.add_mul]
            _ = (hi.toNat / 2 ^ (64 - sh)) * 2 ^ 128 + (hi.toNat % 2 ^ (64 - sh)) * 2 ^ sh * 2 ^ 64 := by
                have ea : 2 ^ (64 - sh) * (hi.toNat / 2 ^ (64 - sh)) * 2 ^ 64 * 2 ^ sh =
                    (hi.toNat / 2 ^ (64 - sh)) * 2 ^ 128 := by
                  calc 2 ^ (64 - sh) * (hi.toNat / 2 ^ (64 - sh)) * 2 ^ 64 * 2 ^ sh
                      = (hi.toNat / 2 ^ (64 - sh)) * ((2 ^ (64 - sh) * 2 ^ sh) * 2 ^ 64) := by ac_rfl
                    _ = (hi.toNat / 2 ^ (64 - sh)) * 2 ^ 128 := by rw [← hpow64, ← h2128]
                have eb : (hi.toNat % 2 ^ (64 - sh)) * 2 ^ 64 * 2 ^ sh =
                    (hi.toNat % 2 ^ (64 - sh)) * 2 ^ sh * 2 ^ 64 := by ac_rfl
                rw [ea, eb]
        have hlt128 : lo.toNat * 2 ^ sh % 2 ^ 64 +
            ((hi.toNat % 2 ^ (64 - sh)) * 2 ^ sh + lo.toNat / 2 ^ (64 - sh)) * 2 ^ 64 < 2 ^ 128 := by
          have hm1 : hi.toNat % 2 ^ (64 - sh) < 2 ^ (64 - sh) := Nat.mod_lt _ (Nat.two_pow_pos _)
          have htop : (hi.toNat % 2 ^ (64 - sh)) * 2 ^ sh + lo.toNat / 2 ^ (64 - sh) < 2 ^ 64 := by
            have hstep : (hi.toNat % 2 ^ (64 - sh) + 1) * 2 ^ sh ≤ 2 ^ (64 - sh) * 2 ^ sh :=
              Nat.mul_le_mul_right _ hm1
            rw [Nat.add_mul, Nat.one_mul, ← hpow64] at hstep
            omega
          have hbot : lo.toNat * 2 ^ sh % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
          omega
        have hsum_eq : (lo.toNat + hi.toNat * 2 ^ 64) * 2 ^ sh =
            (hi.toNat / 2 ^ (64 - sh)) * 2 ^ 128 +
            (lo.toNat * 2 ^ sh % 2 ^ 64 +
              ((hi.toNat % 2 ^ (64 - sh)) * 2 ^ sh + lo.toNat / 2 ^ (64 - sh)) * 2 ^ 64) := by
          rw [Nat.add_mul, hlo_div, hhi_decomp, Nat.add_mul]
          omega
        rw [hsum_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt128]

/-- **Exact Move 128-bit Shift Right Soundness:**
`u128Shr` succeeds iff `sh < 128`, and on success returns `a / 2^sh`. -/
theorem u128Shr_spec (lo hi : UInt64) (sh : Nat) :
    let r := u128Shr lo hi sh
    (r.ok = true ↔ sh < 128) ∧
    (r.ok = true → u128Val r.lo r.hi = u128Val lo hi / 2 ^ sh) := by
  unfold u128Shr u128Val
  have hlo := u64_lt lo
  have hhi := u64_lt hi
  by_cases hge : sh ≥ 128
  · simp [hge]
  · simp only [hge, ↓reduceIte]
    by_cases hz : sh = 0
    · subst hz
      simp only [beq_self_eq_true, ↓reduceIte, Nat.pow_zero, Nat.div_one, true_iff, true_implies]
      exact ⟨by omega, trivial⟩
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      by_cases h64 : sh ≥ 64
      · simp only [h64, ↓reduceIte, true_iff, true_implies, UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero]
        refine ⟨by omega, ?_⟩
        rw [UInt64.toNat_shiftRight]
        have hs : (sh - 64).toUInt64.toNat % 64 = sh - 64 := by rw [nat_toUInt64_toNat]; omega
        rw [hs, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ sh = 2 ^ 64 * 2 ^ (sh - 64) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le h64]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hdiv64 : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ 64 = hi.toNat := by
          rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]
        rw [hdiv64]
      · simp only [h64, ↓reduceIte, true_iff, true_implies]
        refine ⟨by omega, ?_⟩
        rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]
        have hs : sh.toUInt64.toNat % 64 = sh := by rw [nat_toUInt64_toNat]; omega
        have hr : (64 - sh).toUInt64.toNat % 64 = 64 - sh := by rw [nat_toUInt64_toNat]; omega
        rw [hs, hr, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have hpow64 : 2 ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hlo_lt : lo.toNat / 2 ^ sh < 2 ^ (64 - sh) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow64]; exact hlo
        have hmod_r : hi.toNat * 2 ^ (64 - sh) % 2 ^ 64 = (hi.toNat % 2 ^ sh) * 2 ^ (64 - sh) := by
          rw [hpow64, Nat.mul_mod_mul_right]
        rw [hmod_r, nat_lor_eq_add_of_shift hlo_lt]
        have hdiv : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ sh =
            lo.toNat / 2 ^ sh + hi.toNat * 2 ^ (64 - sh) := by
          have : hi.toNat * 2 ^ 64 = (hi.toNat * 2 ^ (64 - sh)) * 2 ^ sh := by
            rw [hpow64]; ac_rfl
          rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
        rw [hdiv]
        have hhi_decomp : hi.toNat = (hi.toNat / 2 ^ sh) * 2 ^ sh + hi.toNat % 2 ^ sh := by
          have := Nat.div_add_mod hi.toNat (2 ^ sh); rw [Nat.mul_comm] at this; omega
        have hmul_decomp : hi.toNat * 2 ^ (64 - sh) =
            (hi.toNat / 2 ^ sh) * 2 ^ 64 + (hi.toNat % 2 ^ sh) * 2 ^ (64 - sh) := by
          calc hi.toNat * 2 ^ (64 - sh)
              = ((hi.toNat / 2 ^ sh) * 2 ^ sh + hi.toNat % 2 ^ sh) * 2 ^ (64 - sh) := by rw [← hhi_decomp]
            _ = (hi.toNat / 2 ^ sh) * (2 ^ sh * 2 ^ (64 - sh)) + (hi.toNat % 2 ^ sh) * 2 ^ (64 - sh) := by
                rw [Nat.add_mul, Nat.mul_assoc]
            _ = (hi.toNat / 2 ^ sh) * 2 ^ 64 + (hi.toNat % 2 ^ sh) * 2 ^ (64 - sh) := by rw [← hpow64]
        omega

/-- **128-bit Division/Modulo Abort Soundness:** `u128DivMod` succeeds iff divisor ≠ 0. -/
theorem u128DivMod_ok_iff (aLo aHi bLo bHi : UInt64) :
    (u128DivMod aLo aHi bLo bHi).ok = true ↔ u128Val bLo bHi ≠ 0 := by
  unfold u128DivMod u128Val
  dsimp only [Id.run, pure, bind]
  by_cases hbz : (bLo == 0 && bHi == 0) = true
  · simp only [hbz, ↓reduceIte, Bool.false_eq_true, false_iff, Decidable.not_not]
    simp only [Bool.and_eq_true, beq_iff_eq] at hbz
    rw [hbz.1, hbz.2]; simp
  · simp only [hbz, Bool.false_eq_true, ↓reduceIte]
    have hne : bLo.toNat + bHi.toNat * 2 ^ 64 ≠ 0 := by
      intro hz
      apply hbz
      have h1 : bLo = 0 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)
      have h2 : bHi = 0 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)
      simp [h1, h2]
    by_cases hsm : (aHi == 0 && bHi == 0) = true
    · simp only [hsm, ↓reduceIte]; exact iff_of_true trivial hne
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : (u128Cmp aLo aHi bLo bHi == 0) = true
      · simp only [hlt, ↓reduceIte]; exact iff_of_true trivial hne
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact iff_of_true trivial hne

/-- Exact 128-bit division/modulo when `a < b` (`b ≠ 0`): quotient is `0` and remainder is `a`. -/
theorem u128DivMod_lt (aLo aHi bLo bHi : UInt64)
    (hb : u128Val bLo bHi ≠ 0) (hlt : u128Val aLo aHi < u128Val bLo bHi) :
    let r := u128DivMod aLo aHi bLo bHi
    r.ok = true ∧ u128Val r.qLo r.qHi = 0 ∧ u128Val r.rLo r.rHi = u128Val aLo aHi := by
  unfold u128DivMod
  dsimp only [Id.run, pure, bind]
  have hbz : (bLo == 0 && bHi == 0) = false := by
    cases hb1 : (bLo == 0) <;> cases hb2 : (bHi == 0) <;> try rfl
    simp only [beq_iff_eq] at hb1 hb2
    exfalso; apply hb; unfold u128Val; rw [hb1, hb2]; simp
  have hcmp : u128Cmp aLo aHi bLo bHi = 0 := (u128Cmp_spec aLo aHi bLo bHi).1.mpr hlt
  simp only [hbz, Bool.false_eq_true, ↓reduceIte]
  by_cases hsmall : (aHi == 0 && bHi == 0) = true
  · simp only [hsmall, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hsmall
    unfold u128Val at hlt ⊢
    rcases hsmall with ⟨ha0, hb0⟩
    rw [ha0, hb0] at hlt
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at hlt
    rw [ha0]
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, UInt64.toNat_div, UInt64.toNat_mod]
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    exact ⟨trivial, rfl, rfl⟩
  · simp only [hsmall, Bool.false_eq_true, ↓reduceIte, hcmp, beq_self_eq_true]
    exact ⟨trivial, by unfold u128Val; simp, trivial⟩

-- ============================================================================
-- Section 5: Exact 256-bit Arithmetic & Cast Soundness (`Move.Value.u256*`)
-- ============================================================================

/-- Mathematical `Nat` interpretation of a 256-bit unsigned integer `U256`. -/
def u256Val (x : U256) : Nat :=
  x.w0.toNat + x.w1.toNat * 2 ^ 64 + x.w2.toNat * 2 ^ 128 + x.w3.toNat * 2 ^ 192

theorem u256Val_lt (x : U256) : u256Val x < 2 ^ 256 := by
  unfold u256Val
  have h0 := u64_lt x.w0; have h1 := u64_lt x.w1
  have h2 := u64_lt x.w2; have h3 := u64_lt x.w3
  omega

theorem u256IsZero_iff (x : U256) : u256IsZero x = true ↔ u256Val x = 0 := by
  unfold u256IsZero u256Val
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; rw [h0, h1, h2, h3]; simp
  · intro hz
    refine ⟨⟨⟨UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega),
              UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)⟩,
             UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)⟩,
            UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega)⟩

/-- Exact trichotomy of `u256Cmp` against mathematical `u256Val`. -/
theorem u256Cmp_spec (a b : U256) :
    (u256Cmp a b = 0 ↔ u256Val a < u256Val b) ∧
    (u256Cmp a b = 1 ↔ u256Val a = u256Val b) ∧
    (u256Cmp a b = 2 ↔ u256Val a > u256Val b) := by
  unfold u256Cmp u256Val
  have a0 := u64_lt a.w0; have a1 := u64_lt a.w1
  have a2 := u64_lt a.w2; have a3 := u64_lt a.w3
  have b0 := u64_lt b.w0; have b1 := u64_lt b.w1
  have b2 := u64_lt b.w2; have b3 := u64_lt b.w3
  by_cases h3 : (a.w3 != b.w3) = true
  · have hn3 : a.w3.toNat ≠ b.w3.toNat := fun heq => by
      have : a.w3 = b.w3 := UInt64.toNat_inj.mp heq; simp [this] at h3
    simp only [h3, ↓reduceIte]
    by_cases hl : a.w3 < b.w3
    · simp only [hl, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at hl; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
    · simp only [hl, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at hl; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
  · have he3 : a.w3.toNat = b.w3.toNat := by
      have : a.w3 = b.w3 := by simpa using h3
      rw [this]
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (a.w2 != b.w2) = true
    · have hn2 : a.w2.toNat ≠ b.w2.toNat := fun heq => by
        have : a.w2 = b.w2 := UInt64.toNat_inj.mp heq; simp [this] at h2
      simp only [h2, ↓reduceIte]
      by_cases hl : a.w2 < b.w2
      · simp only [hl, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at hl; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
      · simp only [hl, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at hl; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
    · have he2 : a.w2.toNat = b.w2.toNat := by
        have : a.w2 = b.w2 := by simpa using h2
        rw [this]
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (a.w1 != b.w1) = true
      · have hn1 : a.w1.toNat ≠ b.w1.toNat := fun heq => by
          have : a.w1 = b.w1 := UInt64.toNat_inj.mp heq; simp [this] at h1
        simp only [h1, ↓reduceIte]
        by_cases hl : a.w1 < b.w1
        · simp only [hl, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at hl; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
        · simp only [hl, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at hl; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
      · have he1 : a.w1.toNat = b.w1.toNat := by
          have : a.w1 = b.w1 := by simpa using h1
          rw [this]
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : (a.w0 != b.w0) = true
        · have hn0 : a.w0.toNat ≠ b.w0.toNat := fun heq => by
            have : a.w0 = b.w0 := UInt64.toNat_inj.mp heq; simp [this] at h0
          simp only [h0, ↓reduceIte]
          by_cases hl : a.w0 < b.w0
          · simp only [hl, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at hl; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
          · simp only [hl, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at hl; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
        · have he0 : a.w0.toNat = b.w0.toNat := by
            have : a.w0 = b.w0 := by simpa using h0
            rw [this]
          simp only [h0, Bool.false_eq_true, ↓reduceIte]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega

/-- **Exact Move 256-bit Addition Abort Soundness:**
`u256Add` succeeds iff `u256Val a + u256Val b < 2^256`, and on success returns the exact sum. -/
theorem u256Add_spec (a b : U256) :
    let r := u256Add a b
    (r.ok = true ↔ u256Val a + u256Val b < 2 ^ 256) ∧
    (r.ok = true → u256Val r.val = u256Val a + u256Val b) := by
  unfold u256Add u256Val
  have ha0 := u64_lt a.w0; have hb0 := u64_lt b.w0
  let s0 := a.w0 + b.w0
  let c0 : UInt64 := if s0 < a.w0 then 1 else 0
  have h0_c : c0.toNat ≤ 1 := by dsimp only [c0]; split <;> simp
  have h0_eq : s0.toNat + c0.toNat * 2 ^ 64 = a.w0.toNat + b.w0.toNat := by
    have hs0 : s0.toNat = (a.w0.toNat + b.w0.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
    dsimp only [c0]
    by_cases h : s0 < a.w0
    · simp only [h, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt, hs0] at h; simp; omega
    · simp only [h, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt, hs0] at h; simp; omega
  have ⟨h1_c, h1_eq⟩ := add_with_carry_spec a.w1 b.w1 c0 h0_c
  let t1 := a.w1 + b.w1
  let c1a : UInt64 := if t1 < a.w1 then 1 else 0
  let s1 := t1 + c0
  let c1b : UInt64 := if s1 < t1 then 1 else 0
  let c1 := c1a + c1b
  have ⟨h2_c, h2_eq⟩ := add_with_carry_spec a.w2 b.w2 c1 h1_c
  let t2 := a.w2 + b.w2
  let c2a : UInt64 := if t2 < a.w2 then 1 else 0
  let s2 := t2 + c1
  let c2b : UInt64 := if s2 < t2 then 1 else 0
  let c2 := c2a + c2b
  have ⟨h3_c, h3_eq⟩ := add_with_carry_spec a.w3 b.w3 c2 h2_c
  let t3 := a.w3 + b.w3
  let c3a : UInt64 := if t3 < a.w3 then 1 else 0
  let s3 := t3 + c2
  let c3b : UInt64 := if s3 < t3 then 1 else 0
  have h1_eq' : s1.toNat + c1.toNat * 2 ^ 64 = a.w1.toNat + b.w1.toNat + c0.toNat := h1_eq
  have h2_eq' : s2.toNat + c2.toNat * 2 ^ 64 = a.w2.toNat + b.w2.toNat + c1.toNat := h2_eq
  have h3_eq' : s3.toNat + (c3a + c3b).toNat * 2 ^ 64 = a.w3.toNat + b.w3.toNat + c2.toNat := h3_eq
  have hs0_lt := u64_lt s0; have hs1_lt := u64_lt s1
  have hs2_lt := u64_lt s2; have hs3_lt := u64_lt s3
  have htotal : s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 + s3.toNat * 2 ^ 192 +
      (c3a + c3b).toNat * 2 ^ 256 =
      (a.w0.toNat + a.w1.toNat * 2 ^ 64 + a.w2.toNat * 2 ^ 128 + a.w3.toNat * 2 ^ 192) +
      (b.w0.toNat + b.w1.toNat * 2 ^ 64 + b.w2.toNat * 2 ^ 128 + b.w3.toNat * 2 ^ 192) := by
    omega
  change let r : U256Res := if c3a + c3b != 0 then ⟨false, u256Zero⟩ else ⟨true, ⟨s0, s1, s2, s3⟩⟩
         (r.ok = true ↔
           (a.w0.toNat + a.w1.toNat * 2 ^ 64 + a.w2.toNat * 2 ^ 128 + a.w3.toNat * 2 ^ 192) +
           (b.w0.toNat + b.w1.toNat * 2 ^ 64 + b.w2.toNat * 2 ^ 128 + b.w3.toNat * 2 ^ 192) < 2 ^ 256) ∧
         (r.ok = true →
           r.val.w0.toNat + r.val.w1.toNat * 2 ^ 64 + r.val.w2.toNat * 2 ^ 128 + r.val.w3.toNat * 2 ^ 192 =
           (a.w0.toNat + a.w1.toNat * 2 ^ 64 + a.w2.toNat * 2 ^ 128 + a.w3.toNat * 2 ^ 192) +
           (b.w0.toNat + b.w1.toNat * 2 ^ 64 + b.w2.toNat * 2 ^ 128 + b.w3.toNat * 2 ^ 192))
  dsimp only []
  by_cases hcf : (c3a + c3b != 0) = true
  · simp only [hcf, ↓reduceIte, Bool.false_eq_true, false_iff, false_implies, and_true]
    have hpos : (c3a + c3b).toNat ≥ 1 := by
      have : c3a + c3b ≠ 0 := by simpa using hcf
      have : (c3a + c3b).toNat ≠ 0 := fun hz => this (UInt64.toNat_inj.mp hz)
      omega
    omega
  · simp only [hcf, Bool.false_eq_true, ↓reduceIte, true_iff, true_implies]
    have hzero : (c3a + c3b).toNat = 0 := by
      have : c3a + c3b = 0 := by simpa using hcf
      rw [this]; rfl
    rw [hzero, Nat.zero_mul, Nat.add_zero] at htotal
    exact ⟨by omega, htotal⟩

private theorem sub_with_borrow_spec (x y bwIn : UInt64) (hbw : bwIn.toNat ≤ 1) :
    let t := x - y
    let ba : UInt64 := if x < y then 1 else 0
    let d := t - bwIn
    let bb : UInt64 := if t < bwIn then 1 else 0
    (ba + bb).toNat ≤ 1 ∧
    d.toNat + y.toNat + bwIn.toNat = x.toNat + (ba + bb).toNat * 2 ^ 64 := by
  have hx := u64_lt x; have hy := u64_lt y
  have ht_mod : (x - y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 := UInt64.toNat_sub x y
  by_cases hxy : x.toNat < y.toNat
  · have hba : x < y := UInt64.lt_iff_toNat_lt.mpr hxy
    have ht : (x - y).toNat = 2 ^ 64 - y.toNat + x.toNat := by rw [ht_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hba, ↓reduceIte]
    have hge_bw : bwIn.toNat ≤ (x - y).toNat := by omega
    have hbb : ¬ x - y < bwIn := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hd : (x - y - bwIn).toNat = (x - y).toNat - bwIn.toNat :=
      UInt64.toNat_sub_of_le (x - y) bwIn (UInt64.le_iff_toNat_le.mpr hge_bw)
    simp only [hbb, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_zero, UInt64.toNat_one]; omega
  · have hba : ¬ x < y := by rw [UInt64.lt_iff_toNat_lt]; omega
    have ht : (x - y).toNat = x.toNat - y.toNat :=
      UInt64.toNat_sub_of_le x y (UInt64.le_iff_toNat_le.mpr (by omega))
    simp only [hba, ↓reduceIte]
    by_cases htbw : (x - y).toNat < bwIn.toNat
    · have hbb : x - y < bwIn := UInt64.lt_iff_toNat_lt.mpr htbw
      have hd : (x - y - bwIn).toNat = 2 ^ 64 - bwIn.toNat + (x - y).toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      simp only [hbb, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_zero, UInt64.toNat_one]; omega
    · have hbb : ¬ x - y < bwIn := by rw [UInt64.lt_iff_toNat_lt]; omega
      have hd : (x - y - bwIn).toNat = (x - y).toNat - bwIn.toNat :=
        UInt64.toNat_sub_of_le (x - y) bwIn (UInt64.le_iff_toNat_le.mpr (by omega))
      simp only [hbb, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_zero]; omega

/-- **Exact Move 256-bit Subtraction Abort Soundness:**
`u256Sub` succeeds iff `u256Val b ≤ u256Val a`, and on success satisfies `u256Val r + u256Val b = u256Val a`. -/
theorem u256Sub_spec (a b : U256) :
    let r := u256Sub a b
    (r.ok = true ↔ u256Val b ≤ u256Val a) ∧
    (r.ok = true → u256Val r.val + u256Val b = u256Val a) := by
  unfold u256Sub
  have hcmp := (u256Cmp_spec a b).1
  by_cases hlt : (u256Cmp a b == 0) = true
  · have hlt' : u256Val a < u256Val b := hcmp.mp (by simpa using hlt)
    simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff, false_implies, and_true]; omega
  · have hge : u256Val b ≤ u256Val a := by
      have hne : u256Cmp a b ≠ 0 := by simpa using hlt
      have : ¬ u256Val a < u256Val b := fun h => hne (hcmp.mpr h)
      omega
    simp only [hlt, Bool.false_eq_true, ↓reduceIte, true_iff, true_implies]
    refine ⟨hge, ?_⟩
    unfold u256Val at hge ⊢
    have ha0 := u64_lt a.w0; have hb0 := u64_lt b.w0
    have ha3 := u64_lt a.w3; have hb3 := u64_lt b.w3
    let d0 := a.w0 - b.w0
    let bw0 : UInt64 := if a.w0 < b.w0 then 1 else 0
    have h0_bw : bw0.toNat ≤ 1 := by dsimp only [bw0]; split <;> simp
    have h0_eq : d0.toNat + b.w0.toNat = a.w0.toNat + bw0.toNat * 2 ^ 64 := by
      have hd0 : d0.toNat = (2 ^ 64 - b.w0.toNat + a.w0.toNat) % 2 ^ 64 := UInt64.toNat_sub _ _
      dsimp only [bw0]
      by_cases h : a.w0 < b.w0
      · simp only [h, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at h; simp; omega
      · simp only [h, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt] at h; simp; omega
    have ⟨h1_bw, h1_eq⟩ := sub_with_borrow_spec a.w1 b.w1 bw0 h0_bw
    let t1 := a.w1 - b.w1
    let bw1a : UInt64 := if a.w1 < b.w1 then 1 else 0
    let d1 := t1 - bw0
    let bw1b : UInt64 := if t1 < bw0 then 1 else 0
    let bw1 := bw1a + bw1b
    have ⟨h2_bw, h2_eq⟩ := sub_with_borrow_spec a.w2 b.w2 bw1 h1_bw
    let t2 := a.w2 - b.w2
    let bw2a : UInt64 := if a.w2 < b.w2 then 1 else 0
    let d2 := t2 - bw1
    let bw2b : UInt64 := if t2 < bw1 then 1 else 0
    let bw2 := bw2a + bw2b
    have h1_eq' : d1.toNat + b.w1.toNat + bw0.toNat = a.w1.toNat + bw1.toNat * 2 ^ 64 := h1_eq
    have h2_eq' : d2.toNat + b.w2.toNat + bw1.toNat = a.w2.toNat + bw2.toNat * 2 ^ 64 := h2_eq
    have hd0_lt := u64_lt d0; have hd1_lt := u64_lt d1; have hd2_lt := u64_lt d2
    have h3_ge : b.w3.toNat + bw2.toNat ≤ a.w3.toNat := by omega
    have h3a : (a.w3 - b.w3).toNat = a.w3.toNat - b.w3.toNat :=
      UInt64.toNat_sub_of_le a.w3 b.w3 (UInt64.le_iff_toNat_le.mpr (by omega))
    have h3b : (a.w3 - b.w3 - bw2).toNat = (a.w3 - b.w3).toNat - bw2.toNat :=
      UInt64.toNat_sub_of_le (a.w3 - b.w3) bw2 (UInt64.le_iff_toNat_le.mpr (by rw [h3a]; omega))
    change d0.toNat + d1.toNat * 2 ^ 64 + d2.toNat * 2 ^ 128 + (a.w3 - b.w3 - bw2).toNat * 2 ^ 192 +
      (b.w0.toNat + b.w1.toNat * 2 ^ 64 + b.w2.toNat * 2 ^ 128 + b.w3.toNat * 2 ^ 192) =
      a.w0.toNat + a.w1.toNat * 2 ^ 64 + a.w2.toNat * 2 ^ 128 + a.w3.toNat * 2 ^ 192
    rw [h3b, h3a]; omega

/-- 256-bit bitwise algebraic laws. -/
theorem u256Bit_laws (a b : U256) :
    u256BitOr a b = u256BitOr b a ∧
    u256BitAnd a b = u256BitAnd b a ∧
    u256BitXor a b = u256BitXor b a ∧
    u256BitXor a a = u256Zero := by
  unfold u256BitOr u256BitAnd u256BitXor u256Zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1 <;> exact UInt64.or_comm _ _
  · congr 1 <;> exact UInt64.and_comm _ _
  · congr 1 <;> exact UInt64.xor_comm _ _
  · congr 1 <;> exact UInt64.xor_self

/-- 256-bit shift-left abort precondition (`sh < 256`) and zero-shift identity. -/
theorem u256Shl_ok_iff (a : U256) (sh : Nat) :
    (u256Shl a sh).ok = true ↔ sh < 256 := by
  unfold u256Shl
  dsimp only [Id.run, pure, bind]
  by_cases hge : sh ≥ 256
  · simp only [hge, ↓reduceIte, Bool.false_eq_true, false_iff]; omega
  · simp only [hge, ↓reduceIte]
    by_cases hz : (sh == 0) = true
    · simp only [hz, ↓reduceIte]; exact iff_of_true trivial (by omega)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact iff_of_true trivial (by omega)

theorem u256Shl_zero (a : U256) : u256Shl a 0 = ⟨true, a⟩ := by
  unfold u256Shl; simp only [Id.run, pure, show ¬(0 : Nat) ≥ 256 by decide, beq_self_eq_true, ↓reduceIte]

/-- 256-bit shift-right abort precondition (`sh < 256`) and zero-shift identity. -/
theorem u256Shr_ok_iff (a : U256) (sh : Nat) :
    (u256Shr a sh).ok = true ↔ sh < 256 := by
  unfold u256Shr
  dsimp only [Id.run, pure, bind]
  by_cases hge : sh ≥ 256
  · simp only [hge, ↓reduceIte, Bool.false_eq_true, false_iff]; omega
  · simp only [hge, ↓reduceIte]
    by_cases hz : (sh == 0) = true
    · simp only [hz, ↓reduceIte]; exact iff_of_true trivial (by omega)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact iff_of_true trivial (by omega)

theorem u256Shr_zero (a : U256) : u256Shr a 0 = ⟨true, a⟩ := by
  unfold u256Shr; simp only [Id.run, pure, show ¬(0 : Nat) ≥ 256 by decide, beq_self_eq_true, ↓reduceIte]

/-- **256-bit Division/Modulo Abort Soundness:** `u256DivMod` succeeds iff divisor ≠ 0. -/
theorem u256DivMod_ok_iff (a b : U256) :
    (u256DivMod a b).ok = true ↔ u256Val b ≠ 0 := by
  unfold u256DivMod
  dsimp only [Id.run, pure, bind]
  by_cases hz : u256IsZero b = true
  · rw [hz]; simp [(u256IsZero_iff b).mp hz]
  · have hne : u256Val b ≠ 0 := fun h => hz ((u256IsZero_iff b).mpr h)
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hsm : (a.w1 == 0 && a.w2 == 0 && a.w3 == 0 && b.w1 == 0 && b.w2 == 0 && b.w3 == 0) = true
    · simp only [hsm, ↓reduceIte]; exact iff_of_true trivial hne
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : (u256Cmp a b == 0) = true
      · simp only [hlt, ↓reduceIte]; exact iff_of_true trivial hne
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact iff_of_true trivial hne

/-- Exact 256-bit division/modulo when `a < b` (`b ≠ 0`): quotient is `0` and remainder is `a`. -/
theorem u256DivMod_lt (a b : U256) (hb : u256Val b ≠ 0) (hlt : u256Val a < u256Val b) :
    let r := u256DivMod a b
    r.ok = true ∧ r.q = u256Zero ∧ r.r = a := by
  unfold u256DivMod
  dsimp only [Id.run, pure, bind]
  have hbz : u256IsZero b = false := by
    cases h : u256IsZero b
    · rfl
    · exfalso; exact hb ((u256IsZero_iff b).mp h)
  have hcmp : u256Cmp a b = 0 := (u256Cmp_spec a b).1.mpr hlt
  simp only [hbz, Bool.false_eq_true, ↓reduceIte]
  by_cases hsmall : (a.w1 == 0 && a.w2 == 0 && a.w3 == 0 && b.w1 == 0 && b.w2 == 0 && b.w3 == 0) = true
  · simp only [hsmall, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hsmall
    rcases hsmall with ⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, hb1⟩, hb2⟩, hb3⟩
    unfold u256Val at hlt
    rw [ha1, ha2, ha3, hb1, hb2, hb3] at hlt
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at hlt
    have hq : a.w0 / b.w0 = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_div, Nat.div_eq_of_lt hlt]; rfl
    have hr : a.w0 % b.w0 = a.w0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, Nat.mod_eq_of_lt hlt]
    cases a; dsimp only [] at ha1 ha2 ha3 hq hr ⊢
    unfold u256Zero
    rw [hq, hr, ha1, ha2, ha3]
    exact ⟨trivial, rfl, rfl⟩
  · simp only [hsmall, Bool.false_eq_true, ↓reduceIte, hcmp, beq_self_eq_true]
    exact ⟨trivial, trivial, trivial⟩

-- ============================================================================
-- Section 6: Exact Narrowing / Widening Casts (`u256ToInt` / `intToU256`)
-- ============================================================================

/-- **Exact Cast Range Soundness for ALL 6 Move Integer Widths (`U8..U256`):**
`Heap.u256ToInt` succeeds iff the mathematical value fits in the target width. -/
theorem Heap.u256ToInt_range_iff (h : Heap) (x : U256) :
    ((h.u256ToInt ValueTag.u8 x).isSome ↔ u256Val x < 2 ^ 8) ∧
    ((h.u256ToInt ValueTag.u16 x).isSome ↔ u256Val x < 2 ^ 16) ∧
    ((h.u256ToInt ValueTag.u32 x).isSome ↔ u256Val x < 2 ^ 32) ∧
    ((h.u256ToInt ValueTag.u64 x).isSome ↔ u256Val x < 2 ^ 64) ∧
    ((h.u256ToInt ValueTag.u128 x).isSome ↔ u256Val x < 2 ^ 128) ∧
    ((h.u256ToInt ValueTag.u256 x).isSome = true) := by
  have h0 := u64_lt x.w0; have h1 := u64_lt x.w1
  have h2 := u64_lt x.w2; have h3 := u64_lt x.w3
  have hz0 : ∀ w : UInt64, w.toNat = 0 → w = 0 := fun w hw => UInt64.toNat_inj.mp hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Heap.u256ToInt u256Val
    have ht : (ValueTag.u8 == ValueTag.u8) = true := rfl
    simp only [ht, ↓reduceIte]
    by_cases hc : (x.w1 == 0 && x.w2 == 0 && x.w3 == 0 && decide (x.w0 ≤ 0xff)) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hc
      rcases hc with ⟨⟨⟨e1, e2⟩, e3⟩, e0⟩
      rw [e1, e2, e3]; have hm : (0xff : UInt64).toNat = 255 := rfl; rw [hm] at e0
      simp only [UInt64.toNat_zero]; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
      intro hlt; apply hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      have hm : (0xff : UInt64).toNat = 255 := rfl; rw [hm]
      exact ⟨⟨⟨hz0 _ (by omega), hz0 _ (by omega)⟩, hz0 _ (by omega)⟩, by omega⟩
  · unfold Heap.u256ToInt u256Val
    have hf1 : (ValueTag.u16 == ValueTag.u8) = false := rfl
    have ht : (ValueTag.u16 == ValueTag.u16) = true := rfl
    simp only [hf1, ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (x.w1 == 0 && x.w2 == 0 && x.w3 == 0 && decide (x.w0 ≤ 0xffff)) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hc
      rcases hc with ⟨⟨⟨e1, e2⟩, e3⟩, e0⟩
      rw [e1, e2, e3]; have hm : (0xffff : UInt64).toNat = 65535 := rfl; rw [hm] at e0
      simp only [UInt64.toNat_zero]; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
      intro hlt; apply hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      have hm : (0xffff : UInt64).toNat = 65535 := rfl; rw [hm]
      exact ⟨⟨⟨hz0 _ (by omega), hz0 _ (by omega)⟩, hz0 _ (by omega)⟩, by omega⟩
  · unfold Heap.u256ToInt u256Val
    have hf1 : (ValueTag.u32 == ValueTag.u8) = false := rfl
    have hf2 : (ValueTag.u32 == ValueTag.u16) = false := rfl
    have ht : (ValueTag.u32 == ValueTag.u32) = true := rfl
    simp only [hf1, hf2, ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (x.w1 == 0 && x.w2 == 0 && x.w3 == 0 && decide (x.w0 ≤ 0xffffffff)) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hc
      rcases hc with ⟨⟨⟨e1, e2⟩, e3⟩, e0⟩
      rw [e1, e2, e3]; have hm : (0xffffffff : UInt64).toNat = 4294967295 := rfl; rw [hm] at e0
      simp only [UInt64.toNat_zero]; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
      intro hlt; apply hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      have hm : (0xffffffff : UInt64).toNat = 4294967295 := rfl; rw [hm]
      exact ⟨⟨⟨hz0 _ (by omega), hz0 _ (by omega)⟩, hz0 _ (by omega)⟩, by omega⟩
  · unfold Heap.u256ToInt u256Val
    have hf1 : (ValueTag.u64 == ValueTag.u8) = false := rfl
    have hf2 : (ValueTag.u64 == ValueTag.u16) = false := rfl
    have hf3 : (ValueTag.u64 == ValueTag.u32) = false := rfl
    have ht : (ValueTag.u64 == ValueTag.u64) = true := rfl
    simp only [hf1, hf2, hf3, ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (x.w1 == 0 && x.w2 == 0 && x.w3 == 0) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨e1, e2⟩, e3⟩
      rw [e1, e2, e3]; simp only [UInt64.toNat_zero]; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
      intro hlt; apply hc
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨hz0 _ (by omega), hz0 _ (by omega)⟩, hz0 _ (by omega)⟩
  · unfold Heap.u256ToInt u256Val
    have hf1 : (ValueTag.u128 == ValueTag.u8) = false := rfl
    have hf2 : (ValueTag.u128 == ValueTag.u16) = false := rfl
    have hf3 : (ValueTag.u128 == ValueTag.u32) = false := rfl
    have hf4 : (ValueTag.u128 == ValueTag.u64) = false := rfl
    have ht : (ValueTag.u128 == ValueTag.u128) = true := rfl
    simp only [hf1, hf2, hf3, hf4, ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (x.w2 == 0 && x.w3 == 0) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1, hc.2]; simp only [UInt64.toNat_zero]; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
      intro hlt; apply hc
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hz0 _ (by omega), hz0 _ (by omega)⟩
  · unfold Heap.u256ToInt
    have hf1 : (ValueTag.u256 == ValueTag.u8) = false := rfl
    have hf2 : (ValueTag.u256 == ValueTag.u16) = false := rfl
    have hf3 : (ValueTag.u256 == ValueTag.u32) = false := rfl
    have hf4 : (ValueTag.u256 == ValueTag.u64) = false := rfl
    have hf5 : (ValueTag.u256 == ValueTag.u128) = false := rfl
    have ht : (ValueTag.u256 == ValueTag.u256) = true := rfl
    simp only [hf1, hf2, hf3, hf4, hf5, ht, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]

/-- Value preservation across widening/narrowing casts: whenever `u256ToInt` succeeds for any
valid integer tag (`u8..u256`, with aligned heap boxes for `u256`), converting back via `intToU256`
recovers the exact original `U256`. -/
theorem Heap.intToU256_u256ToInt_roundtrip (h : Heap) (tag : UInt8) (x : U256) (hv : HeapVal)
    (halign : h.boxes.size % 32 = 0) (hb : h.boxes.size / 32 < 2 ^ 64)
    (hcast : h.u256ToInt tag x = some hv) :
    intToU256 hv.heap hv.val = x := by
  unfold Heap.u256ToInt at hcast
  by_cases h1 : (tag == ValueTag.u8) = true
  · simp only [h1, ↓reduceIte] at hcast
    split at hcast
    · rename_i hc; cases hcast
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hc
      rcases hc with ⟨⟨⟨e1, e2⟩, e3⟩, e0⟩
      unfold intToU256 Value.mkU8
      simp only [ValueTag.u8, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      have hmask : x.w0 &&& 0xff = x.w0 := by
        have hm : (0xff : UInt64).toNat = 2 ^ 8 - 1 := rfl
        rw [← UInt64.toNat_inj, UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
        have : (0xff : UInt64).toNat = 255 := rfl
        exact Nat.mod_eq_of_lt (by omega)
      cases x; dsimp only [] at hmask e1 e2 e3 ⊢; rw [hmask, e1, e2, e3]
    · cases hcast
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcast
    by_cases h2 : (tag == ValueTag.u16) = true
    · simp only [h2, ↓reduceIte] at hcast
      split at hcast
      · rename_i hc; cases hcast
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hc
        rcases hc with ⟨⟨⟨e1, e2⟩, e3⟩, e0⟩
        unfold intToU256 Value.mkU16
        simp only [ValueTag.u16, ValueTag.u8, beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]
        have hmask : x.w0 &&& 0xffff = x.w0 := by
          have hm : (0xffff : UInt64).toNat = 2 ^ 16 - 1 := rfl
          rw [← UInt64.toNat_inj, UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
          have : (0xffff : UInt64).toNat = 65535 := rfl
          exact Nat.mod_eq_of_lt (by omega)
        cases x; dsimp only [] at hmask e1 e2 e3 ⊢; rw [hmask, e1, e2, e3]
      · cases hcast
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcast
      by_cases h3 : (tag == ValueTag.u32) = true
      · simp only [h3, ↓reduceIte] at hcast
        split at hcast
        · rename_i hc; cases hcast
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hc
          rcases hc with ⟨⟨⟨e1, e2⟩, e3⟩, e0⟩
          unfold intToU256 Value.mkU32
          simp only [ValueTag.u32, ValueTag.u16, ValueTag.u8, beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]
          have hmask : x.w0 &&& 0xffffffff = x.w0 := by
            have hm : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := rfl
            rw [← UInt64.toNat_inj, UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
            have : (0xffffffff : UInt64).toNat = 4294967295 := rfl
            exact Nat.mod_eq_of_lt (by omega)
          cases x; dsimp only [] at hmask e1 e2 e3 ⊢; rw [hmask, e1, e2, e3]
        · cases hcast
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hcast
        by_cases h4 : (tag == ValueTag.u64) = true
        · simp only [h4, ↓reduceIte] at hcast
          split at hcast
          · rename_i hc; cases hcast
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            rcases hc with ⟨⟨e1, e2⟩, e3⟩
            unfold intToU256 Value.mkU64
            simp only [ValueTag.u64, ValueTag.u32, ValueTag.u16, ValueTag.u8,
                       beq_self_eq_true, Bool.or_true, ↓reduceIte]
            cases x; dsimp only [] at e1 e2 e3 ⊢; rw [e1, e2, e3]
          · cases hcast
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hcast
          by_cases h5 : (tag == ValueTag.u128) = true
          · simp only [h5, ↓reduceIte] at hcast
            split at hcast
            · rename_i hc; cases hcast
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              unfold intToU256 Value.mkU128
              simp only [ValueTag.u128, ValueTag.u64, ValueTag.u32, ValueTag.u16, ValueTag.u8,
                         beq_self_eq_true, ↓reduceIte,
                         show ((5 : UInt8) == 1) = false by decide,
                         show ((5 : UInt8) == 2) = false by decide,
                         show ((5 : UInt8) == 3) = false by decide,
                         show ((5 : UInt8) == 4) = false by decide, Bool.or_self, Bool.false_eq_true]
              cases x; dsimp only [] at hc ⊢; rw [hc.1, hc.2]
            · cases hcast
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hcast
            by_cases h6 : (tag == ValueTag.u256) = true
            · simp only [h6, ↓reduceIte] at hcast
              cases hcast
              unfold Heap.allocU256 intToU256 Value.mkU256
              simp only [ValueTag.u256, ValueTag.u128, ValueTag.u64, ValueTag.u32, ValueTag.u16, ValueTag.u8,
                         beq_self_eq_true, ↓reduceIte,
                         show ((6 : UInt8) == 1) = false by decide,
                         show ((6 : UInt8) == 2) = false by decide,
                         show ((6 : UInt8) == 3) = false by decide,
                         show ((6 : UInt8) == 4) = false by decide,
                         show ((6 : UInt8) == 5) = false by decide, Bool.or_self, Bool.false_eq_true]
              exact (Heap.allocBoxU256_roundtrip h x.w0 x.w1 x.w2 x.w3 halign hb).2
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hcast
              cases hcast

/-- `primSize` exact characterization in legacy vs fine-grained modes. -/
theorem primSize_spec (cfg : Move.Gas.SizeCfg) :
    (cfg.fineGrained = false →
      primSize ValueTag.address cfg = ADDRESS_SIZE ∧
      primSize ValueTag.u8 cfg = LEGACY_CONST_SIZE ∧
      primSize ValueTag.u64 cfg = LEGACY_CONST_SIZE ∧
      primSize ValueTag.u256 cfg = LEGACY_CONST_SIZE) ∧
    (cfg.fineGrained = true →
      primSize ValueTag.u8 cfg = PRIMITIVE_SIZE ∧
      primSize ValueTag.u16 cfg = PRIMITIVE_SIZE ∧
      primSize ValueTag.u32 cfg = PRIMITIVE_SIZE ∧
      primSize ValueTag.u64 cfg = PRIMITIVE_SIZE ∧
      primSize ValueTag.bool cfg = PRIMITIVE_SIZE ∧
      primSize ValueTag.u128 cfg = U128_SIZE ∧
      primSize ValueTag.u256 cfg = U256_SIZE ∧
      primSize ValueTag.address cfg = ADDRESS_SIZE) := by
  cases cfg with
  | mk tr iv fg =>
    cases fg <;> unfold primSize <;> simp [ValueTag.u8, ValueTag.u16, ValueTag.u32, ValueTag.u64,
      ValueTag.u128, ValueTag.u256, ValueTag.bool, ValueTag.address]

end Proofs.Move.GasValue
