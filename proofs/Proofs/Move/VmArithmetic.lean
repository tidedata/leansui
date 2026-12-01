import Proofs.Prelude
import Fast
import Move.Format
import Move.Gas
import Move.Value
import Move.Loader
import Move.Vm

/-!
# Formal Verification of `Move.Vm` — Arithmetic, Shift, Bitwise, Comparison & Cast Soundness

Kernel-checked Lean 4.36.0 proofs over the real production definitions in `Fast`, `Move.Value`,
and `Move.Vm`:
1. Exact 128-bit high-word specification of `Fast.mulHi`:
   `(Fast.mulHi a b).toNat = (a.toNat * b.toNat) / 2^64`, and `Fast.mulHi a b = 0 ↔ a * b < 2^64`.
2. Exact mathematical specifications and overflow/underflow/div-zero/shift-range laws for
   `Move.Value`'s `U128` (`u128Add/Sub/Mul/DivMod/Shl/Shr/Cmp`) and `U256`
   (`u256Add/Sub/DivMod/Shl/Shr/Cmp`, `intToU256`, `Heap.u256ToInt`).
3. End-to-end **Move arithmetic abort soundness** directly on `Move.Vm.Session.run`:
   - Stack underflow (`EMPTY_VALUE_STACK`) and type-mismatch (`INTERNAL_TYPE_ERROR`) rejection.
   - `U64` exact `Add`/`Sub`/`Mul`/`Div`/`Mod`/`BitOr`/`BitAnd`/`Xor`/`Lt`/`Gt`/`Le`/`Ge`/`Shl`/`Shr`
     and boolean `And`/`Or`/`Not` soundness for all `a b : UInt64`, `sh : UInt8`, `p q : Bool`.
   - `U8`, `U16`, `U32`, `U128`, `U256` exact overflow, underflow, div-by-zero, and shift-range
     soundness (including that `U256` shift by any `U8` never aborts).
   - Narrowing & widening casts (`castU8`, `castU16`, `castU32`, `castU64`, `castU128`, `castU256`).
-/

open _root_.Move.Format
open _root_.Move.Gas
open _root_.Move.Value
open _root_.Move.Loader
open _root_.Move.Vm

namespace Proofs.Move.VmArithmetic

-- ============================================================================
-- Section 1: Exact `Fast.mulHi` & `UInt64` Wraparound Specifications
-- ============================================================================

private theorem mul_lt_2_64 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x * y < 2 ^ 64 := by
  have h := Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)
  have hmax : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
  exact Nat.lt_of_le_of_lt h hmax

private theorem mul_le_max32_sq {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
  Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)

private theorem mul_div32_le {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (x * y) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
  have hsq := mul_le_max32_sq hx hy
  omega

private theorem u64_and_mask32 (x : UInt64) : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  show x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem u64_shr32 (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]
  have h : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h, Nat.shiftRight_eq_div_pow]

/-- Exact 128-bit high-word specification of `Fast.mulHi`:
`(Fast.mulHi a b).toNat = (a.toNat * b.toNat) / 2^64` for all `a b : UInt64`. -/
theorem fast_mulHi_toNat (a b : UInt64) :
    (Fast.mulHi a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold Fast.mulHi
  dsimp only []
  let al := a &&& 0xFFFFFFFF
  let ah := a >>> 32
  let bl := b &&& 0xFFFFFFFF
  let bh := b >>> 32
  have hal : al.toNat = a.toNat % 2 ^ 32 := u64_and_mask32 a
  have hah : ah.toNat = a.toNat / 2 ^ 32 := u64_shr32 a
  have hbl : bl.toNat = b.toNat % 2 ^ 32 := u64_and_mask32 b
  have hbh : bh.toNat = b.toNat / 2 ^ 32 := u64_shr32 b
  have ha_lt : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb_lt : b.toNat < 2 ^ 64 := b.toNat_lt
  have hal_lt : al.toNat < 2 ^ 32 := by rw [hal]; exact Nat.mod_lt _ (by decide)
  have hbl_lt : bl.toNat < 2 ^ 32 := by rw [hbl]; exact Nat.mod_lt _ (by decide)
  have hah_lt : ah.toNat < 2 ^ 32 := by rw [hah]; omega
  have hbh_lt : bh.toNat < 2 ^ 32 := by rw [hbh]; omega
  have h_albl : (al * bl).toNat = al.toNat * bl.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (mul_lt_2_64 hal_lt hbl_lt)
  have h_albh : (al * bh).toNat = al.toNat * bh.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (mul_lt_2_64 hal_lt hbh_lt)
  have h_ahbl : (ah * bl).toNat = ah.toNat * bl.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (mul_lt_2_64 hah_lt hbl_lt)
  have h_ahbh : (ah * bh).toNat = ah.toNat * bh.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (mul_lt_2_64 hah_lt hbh_lt)
  have h_p0 : ((al * bl) >>> 32).toNat = (al.toNat * bl.toNat) / 2 ^ 32 := by
    rw [u64_shr32, h_albl]
  have h_p1l : ((al * bh) &&& 0xFFFFFFFF).toNat = (al.toNat * bh.toNat) % 2 ^ 32 := by
    rw [u64_and_mask32, h_albh]
  have h_p2l : ((ah * bl) &&& 0xFFFFFFFF).toNat = (ah.toNat * bl.toNat) % 2 ^ 32 := by
    rw [u64_and_mask32, h_ahbl]
  have h_p1h : ((al * bh) >>> 32).toNat = (al.toNat * bh.toNat) / 2 ^ 32 := by
    rw [u64_shr32, h_albh]
  have h_p2h : ((ah * bl) >>> 32).toNat = (ah.toNat * bl.toNat) / 2 ^ 32 := by
    rw [u64_shr32, h_ahbl]
  have h_p0_lt : (al.toNat * bl.toNat) / 2 ^ 32 ≤ 2 ^ 32 - 2 := mul_div32_le hal_lt hbl_lt
  have h_p1h_lt : (al.toNat * bh.toNat) / 2 ^ 32 ≤ 2 ^ 32 - 2 := mul_div32_le hal_lt hbh_lt
  have h_p2h_lt : (ah.toNat * bl.toNat) / 2 ^ 32 ≤ 2 ^ 32 - 2 := mul_div32_le hah_lt hbl_lt
  have h_p1l_lt : (al.toNat * bh.toNat) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h_p2l_lt : (ah.toNat * bl.toNat) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h_mid : (((al * bl) >>> 32) + ((al * bh) &&& 0xFFFFFFFF) + ((ah * bl) &&& 0xFFFFFFFF)).toNat =
      (al.toNat * bl.toNat) / 2 ^ 32 + (al.toNat * bh.toNat) % 2 ^ 32 + (ah.toNat * bl.toNat) % 2 ^ 32 := by
    have h1 : (((al * bl) >>> 32) + ((al * bh) &&& 0xFFFFFFFF)).toNat =
        (al.toNat * bl.toNat) / 2 ^ 32 + (al.toNat * bh.toNat) % 2 ^ 32 := by
      rw [UInt64.toNat_add, h_p0, h_p1l]
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, h1, h_p2l]
    exact Nat.mod_eq_of_lt (by omega)
  let mid := ((al * bl) >>> 32) + ((al * bh) &&& 0xFFFFFFFF) + ((ah * bl) &&& 0xFFFFFFFF)
  have h_midh : (mid >>> 32).toNat =
      ((al.toNat * bl.toNat) / 2 ^ 32 + (al.toNat * bh.toNat) % 2 ^ 32 + (ah.toNat * bl.toNat) % 2 ^ 32) / 2 ^ 32 := by
    rw [u64_shr32, h_mid]
  have h_midh_le : (mid >>> 32).toNat ≤ 2 := by
    rw [h_midh]; omega
  have h_sum_lt :
      ah.toNat * bh.toNat + (al.toNat * bh.toNat) / 2 ^ 32 +
      (ah.toNat * bl.toNat) / 2 ^ 32 + (mid >>> 32).toNat < 2 ^ 64 := by
    have hsq := mul_le_max32_sq hah_lt hbh_lt
    omega
  have h_lhs :
      (ah * bh + ((al * bh) >>> 32) + ((ah * bl) >>> 32) + (mid >>> 32)).toNat =
      ah.toNat * bh.toNat + (al.toNat * bh.toNat) / 2 ^ 32 +
      (ah.toNat * bl.toNat) / 2 ^ 32 + (mid >>> 32).toNat := by
    have h1 : (ah * bh + ((al * bh) >>> 32)).toNat = ah.toNat * bh.toNat + (al.toNat * bh.toNat) / 2 ^ 32 := by
      rw [UInt64.toNat_add, h_ahbh, h_p1h]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (ah * bh + ((al * bh) >>> 32) + ((ah * bl) >>> 32)).toNat =
        ah.toNat * bh.toNat + (al.toNat * bh.toNat) / 2 ^ 32 + (ah.toNat * bl.toNat) / 2 ^ 32 := by
      rw [UInt64.toNat_add, h1, h_p2h]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, h2]; exact Nat.mod_eq_of_lt (by omega)
  change (ah * bh + ((al * bh) >>> 32) + ((ah * bl) >>> 32) + (mid >>> 32)).toNat = _
  rw [h_lhs, h_midh]
  have ha_eq : a.toNat = ah.toNat * 2 ^ 32 + al.toNat := by
    rw [hah, hal]; have := Nat.div_add_mod a.toNat (2 ^ 32); omega
  have hb_eq : b.toNat = bh.toNat * 2 ^ 32 + bl.toNat := by
    rw [hbh, hbl]; have := Nat.div_add_mod b.toNat (2 ^ 32); omega
  have h_prod : a.toNat * b.toNat =
      ah.toNat * bh.toNat * 2 ^ 64 +
      (al.toNat * bh.toNat + ah.toNat * bl.toNat) * 2 ^ 32 +
      al.toNat * bl.toNat := by
    rw [ha_eq, hb_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have ht1 : ah.toNat * 2 ^ 32 * (bh.toNat * 2 ^ 32) = ah.toNat * bh.toNat * 2 ^ 64 := by
      calc ah.toNat * 2 ^ 32 * (bh.toNat * 2 ^ 32)
          = ah.toNat * (2 ^ 32 * bh.toNat) * 2 ^ 32 := by simp [Nat.mul_assoc]
        _ = ah.toNat * (bh.toNat * 2 ^ 32) * 2 ^ 32 := by rw [Nat.mul_comm (2 ^ 32) bh.toNat]
        _ = ah.toNat * bh.toNat * (2 ^ 32 * 2 ^ 32) := by simp [Nat.mul_assoc]
        _ = ah.toNat * bh.toNat * 2 ^ 64 := by rfl
    have ht2 : ah.toNat * 2 ^ 32 * bl.toNat = ah.toNat * bl.toNat * 2 ^ 32 := by
      calc ah.toNat * 2 ^ 32 * bl.toNat
          = ah.toNat * (2 ^ 32 * bl.toNat) := Nat.mul_assoc _ _ _
        _ = ah.toNat * (bl.toNat * 2 ^ 32) := by rw [Nat.mul_comm (2 ^ 32) bl.toNat]
        _ = ah.toNat * bl.toNat * 2 ^ 32 := (Nat.mul_assoc _ _ _).symm
    have ht3 : al.toNat * (bh.toNat * 2 ^ 32) = al.toNat * bh.toNat * 2 ^ 32 :=
      (Nat.mul_assoc _ _ _).symm
    rw [ht1, ht2, ht3, Nat.add_mul]
    omega
  rw [h_prod]
  have h1 := Nat.div_add_mod (al.toNat * bh.toNat) (2 ^ 32)
  have h2 := Nat.div_add_mod (ah.toNat * bl.toNat) (2 ^ 32)
  have h3 := Nat.div_add_mod (al.toNat * bl.toNat) (2 ^ 32)
  let S := (al.toNat * bl.toNat) / 2 ^ 32 + (al.toNat * bh.toNat) % 2 ^ 32 + (ah.toNat * bl.toNat) % 2 ^ 32
  have hS := Nat.div_add_mod S (2 ^ 32)
  have hrem_lt : (S % 2 ^ 32) * 2 ^ 32 + (al.toNat * bl.toNat) % 2 ^ 32 < 2 ^ 64 := by
    have : S % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have : (al.toNat * bl.toNat) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  let Q := ah.toNat * bh.toNat + (al.toNat * bh.toNat) / 2 ^ 32 + (ah.toNat * bl.toNat) / 2 ^ 32 + S / 2 ^ 32
  let R := (S % 2 ^ 32) * 2 ^ 32 + (al.toNat * bl.toNat) % 2 ^ 32
  have hdecomp :
      ah.toNat * bh.toNat * 2 ^ 64 +
      (al.toNat * bh.toNat + ah.toNat * bl.toNat) * 2 ^ 32 +
      al.toNat * bl.toNat = R + 2 ^ 64 * Q := by
    dsimp only [R, Q, S] at hS ⊢
    omega
  rw [hdecomp, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]

theorem fast_mulHi_eq_zero_iff (a b : UInt64) :
    Fast.mulHi a b = 0 ↔ a.toNat * b.toNat < 2 ^ 64 := by
  constructor
  · intro h
    have h0 : (Fast.mulHi a b).toNat = 0 := by rw [h]; rfl
    rw [fast_mulHi_toNat] at h0
    cases Nat.lt_or_ge (a.toNat * b.toNat) (2 ^ 64) with
    | inl hlt => exact hlt
    | inr hge =>
      have h1 : 1 ≤ (a.toNat * b.toNat) / 2 ^ 64 := Nat.div_pos hge (by decide)
      omega
  · intro hlt
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    show (Fast.mulHi a b).toNat = 0
    rw [fast_mulHi_toNat]
    exact Nat.div_eq_of_lt hlt

theorem u64_add_wrap_iff (a b : UInt64) :
    a + b < a ↔ a.toNat + b.toNat ≥ 2 ^ 64 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

theorem u64_add_no_wrap_toNat (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

-- ============================================================================
-- Section 2: `U128` & `U256` Exact Arithmetic, Shift, Compare & Cast Laws
-- ============================================================================

def u128Val (lo hi : UInt64) : Nat := lo.toNat + hi.toNat * 2 ^ 64

def u256Val (x : U256) : Nat :=
  x.w0.toNat + x.w1.toNat * 2 ^ 64 + x.w2.toNat * 2 ^ 128 + x.w3.toNat * 2 ^ 192

theorem u128Cmp_spec (aLo aHi bLo bHi : UInt64) :
    (u128Cmp aLo aHi bLo bHi = 0 ↔ u128Val aLo aHi < u128Val bLo bHi) ∧
    (u128Cmp aLo aHi bLo bHi = 1 ↔ u128Val aLo aHi = u128Val bLo bHi) ∧
    (u128Cmp aLo aHi bLo bHi = 2 ↔ u128Val aLo aHi > u128Val bLo bHi) := by
  unfold u128Cmp u128Val
  have := aLo.toNat_lt; have := aHi.toNat_lt; have := bLo.toNat_lt; have := bHi.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt]
  by_cases h1 : aHi.toNat < bHi.toNat
  · simp only [h1, ↓reduceIte]
    exact ⟨⟨fun _ => by omega, fun _ => trivial⟩,
           ⟨fun h => absurd h (by decide), fun h => by omega⟩,
           ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
  · by_cases h2 : bHi.toNat < aHi.toNat
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
             ⟨fun h => absurd h (by decide), fun h => by omega⟩,
             ⟨fun _ => by omega, fun _ => trivial⟩⟩
    · by_cases h3 : aLo.toNat < bLo.toNat
      · simp only [h1, h2, h3, ↓reduceIte]
        exact ⟨⟨fun _ => by omega, fun _ => trivial⟩,
               ⟨fun h => absurd h (by decide), fun h => by omega⟩,
               ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
      · by_cases h4 : bLo.toNat < aLo.toNat
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
                 ⟨fun h => absurd h (by decide), fun h => by omega⟩,
                 ⟨fun _ => by omega, fun _ => trivial⟩⟩
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
                 ⟨fun _ => by omega, fun _ => trivial⟩,
                 ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩

theorem u128Add_spec (aLo aHi bLo bHi : UInt64) :
    ((u128Add aLo aHi bLo bHi).ok = true ↔ u128Val aLo aHi + u128Val bLo bHi < 2 ^ 128) ∧
    ((u128Add aLo aHi bLo bHi).ok = true →
      u128Val (u128Add aLo aHi bLo bHi).lo (u128Add aLo aHi bLo bHi).hi =
        u128Val aLo aHi + u128Val bLo bHi) := by
  unfold u128Add u128Val
  have hal := aLo.toNat_lt; have hah := aHi.toNat_lt
  have hbl := bLo.toNat_lt; have hbh := bHi.toNat_lt
  have hw1 := u64_add_wrap_iff aLo bLo
  have hw2 := u64_add_wrap_iff aHi bHi
  by_cases h1 : aLo + bLo < aLo <;> by_cases h2 : aHi + bHi < aHi
  · have hc1 : aLo.toNat + bLo.toNat ≥ 2 ^ 64 := hw1.mp h1
    have hc2 : aHi.toNat + bHi.toNat ≥ 2 ^ 64 := hw2.mp h2
    have hhi1 : (aHi + bHi).toNat = aHi.toNat + bHi.toNat - 2 ^ 64 := by
      rw [UInt64.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hw3 : ¬(aHi + bHi + 1 < aHi + bHi) := by
      rw [u64_add_wrap_iff]; simp; omega
    simp only [h1, h2, hw3, ↓reduceIte]
    exact ⟨⟨fun h => (by cases h), fun h => by omega⟩, fun h => by cases h⟩
  · have hc1 : aLo.toNat + bLo.toNat ≥ 2 ^ 64 := hw1.mp h1
    have hc2 : aHi.toNat + bHi.toNat < 2 ^ 64 := by
      cases Nat.lt_or_ge (aHi.toNat + bHi.toNat) (2 ^ 64) with
      | inl hlt => exact hlt | inr hge => exact absurd (hw2.mpr hge) h2
    have hlo : (aLo + bLo).toNat = aLo.toNat + bLo.toNat - 2 ^ 64 := by
      rw [UInt64.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hhi1 : (aHi + bHi).toNat = aHi.toNat + bHi.toNat := u64_add_no_wrap_toNat _ _ hc2
    by_cases h3 : aHi + bHi + 1 < aHi + bHi
    · have hc3 : (aHi + bHi).toNat + 1 ≥ 2 ^ 64 := by
        have := (u64_add_wrap_iff (aHi + bHi) 1).mp h3; simpa using this
      simp only [h1, h2, h3, ↓reduceIte]
      exact ⟨⟨fun h => (by cases h), fun h => by omega⟩, fun h => by cases h⟩
    · have hc3 : (aHi + bHi).toNat + 1 < 2 ^ 64 := by
        cases Nat.lt_or_ge ((aHi + bHi).toNat + 1) (2 ^ 64) with
        | inl hlt => exact hlt
        | inr hge => exact absurd ((u64_add_wrap_iff (aHi + bHi) 1).mpr (by simpa using hge)) h3
      have hhi : (aHi + bHi + 1).toNat = aHi.toNat + bHi.toNat + 1 := by
        rw [u64_add_no_wrap_toNat (aHi + bHi) 1 (by simpa using hc3), hhi1]; rfl
      have hz : ((0 : UInt64) + 0 != 0) = false := by decide
      simp only [h1, h2, h3, hz, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨fun _ => by omega, fun _ => trivial⟩, fun _ => ?_⟩
      rw [hlo, hhi]; omega
  · have hc1 : aLo.toNat + bLo.toNat < 2 ^ 64 := by
      cases Nat.lt_or_ge (aLo.toNat + bLo.toNat) (2 ^ 64) with
      | inl hlt => exact hlt | inr hge => exact absurd (hw1.mpr hge) h1
    have hc2 : aHi.toNat + bHi.toNat ≥ 2 ^ 64 := hw2.mp h2
    have hw3 : ¬(aHi + bHi + 0 < aHi + bHi) := by
      rw [u64_add_wrap_iff]; simp; exact (aHi + bHi).toNat_lt
    simp only [h1, h2, hw3, ↓reduceIte]
    exact ⟨⟨fun h => (by cases h), fun h => by omega⟩, fun h => by cases h⟩
  · have hc1 : aLo.toNat + bLo.toNat < 2 ^ 64 := by
      cases Nat.lt_or_ge (aLo.toNat + bLo.toNat) (2 ^ 64) with
      | inl hlt => exact hlt | inr hge => exact absurd (hw1.mpr hge) h1
    have hc2 : aHi.toNat + bHi.toNat < 2 ^ 64 := by
      cases Nat.lt_or_ge (aHi.toNat + bHi.toNat) (2 ^ 64) with
      | inl hlt => exact hlt | inr hge => exact absurd (hw2.mpr hge) h2
    have hw3 : ¬(aHi + bHi + 0 < aHi + bHi) := by
      rw [u64_add_wrap_iff]; simp; exact (aHi + bHi).toNat_lt
    have hlo : (aLo + bLo).toNat = aLo.toNat + bLo.toNat := u64_add_no_wrap_toNat _ _ hc1
    have hhi : (aHi + bHi + 0).toNat = aHi.toNat + bHi.toNat := by
      simpa using u64_add_no_wrap_toNat aHi bHi hc2
    have hz : ((0 : UInt64) + 0 != 0) = false := by decide
    simp only [h1, h2, hw3, hz, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨fun _ => by omega, fun _ => trivial⟩, fun _ => ?_⟩
    rw [hlo, hhi]; omega

theorem u128Sub_spec (aLo aHi bLo bHi : UInt64) :
    ((u128Sub aLo aHi bLo bHi).ok = true ↔ u128Val bLo bHi ≤ u128Val aLo aHi) ∧
    ((u128Sub aLo aHi bLo bHi).ok = true →
      u128Val (u128Sub aLo aHi bLo bHi).lo (u128Sub aLo aHi bLo bHi).hi =
        u128Val aLo aHi - u128Val bLo bHi) := by
  unfold u128Sub u128Val
  have hal := aLo.toNat_lt; have hah := aHi.toNat_lt
  have hbl := bLo.toNat_lt; have hbh := bHi.toNat_lt
  by_cases hlt : (decide (aHi < bHi) || (aHi == bHi && decide (aLo < bLo))) = true
  · have hlt' : aLo.toNat + aHi.toNat * 2 ^ 64 < bLo.toNat + bHi.toNat * 2 ^ 64 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                 UInt64.lt_iff_toNat_lt] at hlt
      rcases hlt with h | ⟨heq, h⟩
      · omega
      · rw [heq]; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨⟨fun h => (by cases h), fun h => by omega⟩, fun h => by cases h⟩
  · have hge : bLo.toNat + bHi.toNat * 2 ^ 64 ≤ aLo.toNat + aHi.toNat * 2 ^ 64 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                 UInt64.lt_iff_toNat_lt, not_or, not_and] at hlt
      rcases hlt with ⟨h1, h2⟩
      by_cases heq : aHi = bHi
      · subst heq; have := h2 rfl; omega
      · have hne : aHi.toNat ≠ bHi.toNat := fun h => heq (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        omega
    have hltf : (decide (aHi < bHi) || (aHi == bHi && decide (aLo < bLo))) = false :=
      Bool.eq_false_iff.mpr hlt
    simp only [hltf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨fun _ => hge, fun _ => trivial⟩, fun _ => ?_⟩
    by_cases hlo : aLo < bLo
    · have hlo' : aLo.toNat < bLo.toNat := UInt64.lt_iff_toNat_lt.mp hlo
      have hhi' : bHi.toNat < aHi.toNat := by omega
      simp only [hlo, ↓reduceIte]
      have hd0 : (aLo - bLo).toNat = 2 ^ 64 + aLo.toNat - bLo.toNat := by
        rw [UInt64.toNat_sub]; omega
      have hd1 : (aHi - bHi - 1).toNat = aHi.toNat - bHi.toNat - 1 := by
        have hsub1 : (aHi - bHi).toNat = aHi.toNat - bHi.toNat :=
          UInt64.toNat_sub_of_le aHi bHi (UInt64.le_iff_toNat_le.mpr (by omega))
        rw [UInt64.toNat_sub_of_le (aHi - bHi) 1 (UInt64.le_iff_toNat_le.mpr (by rw [hsub1]; simp; omega)), hsub1]
        rfl
      rw [hd0, hd1]; omega
    · have hlo' : bLo.toNat ≤ aLo.toNat := by
        rw [UInt64.lt_iff_toNat_lt] at hlo; omega
      have hhi' : bHi.toNat ≤ aHi.toNat := by omega
      simp only [hlo, ↓reduceIte]
      have hd0 : (aLo - bLo).toNat = aLo.toNat - bLo.toNat :=
        UInt64.toNat_sub_of_le aLo bLo (UInt64.le_iff_toNat_le.mpr hlo')
      have hd1 : (aHi - bHi - 0).toNat = aHi.toNat - bHi.toNat := by
        have hsub1 : (aHi - bHi).toNat = aHi.toNat - bHi.toNat :=
          UInt64.toNat_sub_of_le aHi bHi (UInt64.le_iff_toNat_le.mpr hhi')
        simpa using hsub1
      rw [hd0, hd1]; omega

theorem u128Mul_spec (aLo aHi bLo bHi : UInt64) :
    ((u128Mul aLo aHi bLo bHi).ok = true ↔ u128Val aLo aHi * u128Val bLo bHi < 2 ^ 128) ∧
    ((u128Mul aLo aHi bLo bHi).ok = true →
      u128Val (u128Mul aLo aHi bLo bHi).lo (u128Mul aLo aHi bLo bHi).hi =
        u128Val aLo aHi * u128Val bLo bHi) := by
  unfold u128Mul u128Val
  have hal := aLo.toNat_lt; have hah := aHi.toNat_lt
  have hbl := bLo.toNat_lt; have hbh := bHi.toNat_lt
  have h_eq : (aLo.toNat + aHi.toNat * 2 ^ 64) * (bLo.toNat + bHi.toNat * 2 ^ 64) =
      aLo.toNat * bLo.toNat +
      (aLo.toNat * bHi.toNat + aHi.toNat * bLo.toNat) * 2 ^ 64 +
      aHi.toNat * bHi.toNat * 2 ^ 128 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have ht1 : aHi.toNat * 2 ^ 64 * (bHi.toNat * 2 ^ 64) = aHi.toNat * bHi.toNat * 2 ^ 128 := by
      calc aHi.toNat * 2 ^ 64 * (bHi.toNat * 2 ^ 64)
          = aHi.toNat * (2 ^ 64 * bHi.toNat) * 2 ^ 64 := by simp [Nat.mul_assoc]
        _ = aHi.toNat * (bHi.toNat * 2 ^ 64) * 2 ^ 64 := by rw [Nat.mul_comm (2 ^ 64) bHi.toNat]
        _ = aHi.toNat * bHi.toNat * (2 ^ 64 * 2 ^ 64) := by simp [Nat.mul_assoc]
        _ = aHi.toNat * bHi.toNat * 2 ^ 128 := by rfl
    have ht2 : aHi.toNat * 2 ^ 64 * bLo.toNat = aHi.toNat * bLo.toNat * 2 ^ 64 := by
      calc aHi.toNat * 2 ^ 64 * bLo.toNat
          = aHi.toNat * (2 ^ 64 * bLo.toNat) := Nat.mul_assoc _ _ _
        _ = aHi.toNat * (bLo.toNat * 2 ^ 64) := by rw [Nat.mul_comm (2 ^ 64) bLo.toNat]
        _ = aHi.toNat * bLo.toNat * 2 ^ 64 := (Nat.mul_assoc _ _ _).symm
    have ht3 : aLo.toNat * (bHi.toNat * 2 ^ 64) = aLo.toNat * bHi.toNat * 2 ^ 64 :=
      (Nat.mul_assoc _ _ _).symm
    rw [ht1, ht2, ht3, Nat.add_mul]
    omega
  by_cases hhi : (aHi != 0 && bHi != 0) = true
  · have ha1 : aHi.toNat ≥ 1 := by
      simp only [Bool.and_eq_true, bne_iff_ne] at hhi
      have hne : aHi.toNat ≠ 0 := fun h => hhi.1 (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      omega
    have hb1 : bHi.toNat ≥ 1 := by
      simp only [Bool.and_eq_true, bne_iff_ne] at hhi
      have hne : bHi.toNat ≠ 0 := fun h => hhi.2 (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      omega
    simp only [hhi, ↓reduceIte]
    have h1 : 1 ≤ aHi.toNat * bHi.toNat := Nat.mul_le_mul ha1 hb1
    have hge : aHi.toNat * bHi.toNat * 2 ^ 128 ≥ 2 ^ 128 := by
      have := Nat.mul_le_mul_right (2 ^ 128) h1; simpa using this
    exact ⟨⟨fun h => (by cases h), fun h => by omega⟩, fun h => by cases h⟩
  · have hhif : (aHi != 0 && bHi != 0) = false := Bool.eq_false_iff.mpr hhi
    simp only [hhif, Bool.false_eq_true, ↓reduceIte]
    have h_ab0 : aHi.toNat * bHi.toNat = 0 := by
      simp only [Bool.and_eq_true, bne_iff_ne] at hhi
      by_cases ha0 : aHi = 0
      · simp [ha0]
      · by_cases hb0 : bHi = 0
        · simp [hb0]
        · exact absurd ⟨ha0, hb0⟩ hhi
    have hp0_eq : aLo.toNat * bLo.toNat = (aLo * bLo).toNat + (Fast.mulHi aLo bLo).toNat * 2 ^ 64 := by
      rw [UInt64.toNat_mul, fast_mulHi_toNat]; have := Nat.div_add_mod (aLo.toNat * bLo.toNat) (2 ^ 64); omega
    by_cases h12 : (Fast.mulHi aLo bHi != 0 || Fast.mulHi aHi bLo != 0) = true
    · simp only [h12, ↓reduceIte]
      have hge : aLo.toNat * bHi.toNat + aHi.toNat * bLo.toNat ≥ 2 ^ 64 := by
        simp only [Bool.or_eq_true, bne_iff_ne] at h12
        rcases h12 with h | h
        · have : ¬(aLo.toNat * bHi.toNat < 2 ^ 64) := fun hlt => h ((fast_mulHi_eq_zero_iff aLo bHi).mpr hlt)
          omega
        · have : ¬(aHi.toNat * bLo.toNat < 2 ^ 64) := fun hlt => h ((fast_mulHi_eq_zero_iff aHi bLo).mpr hlt)
          omega
      exact ⟨⟨fun h => (by cases h), fun h => by omega⟩, fun h => by cases h⟩
    · have h12f : (Fast.mulHi aLo bHi != 0 || Fast.mulHi aHi bLo != 0) = false := Bool.eq_false_iff.mpr h12
      simp only [h12f, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, bne_iff_ne, not_or] at h12
      have hm10 : Fast.mulHi aLo bHi = 0 := Classical.byContradiction h12.1
      have hm20 : Fast.mulHi aHi bLo = 0 := Classical.byContradiction h12.2
      have h1lt : aLo.toNat * bHi.toNat < 2 ^ 64 := (fast_mulHi_eq_zero_iff aLo bHi).mp hm10
      have h2lt : aHi.toNat * bLo.toNat < 2 ^ 64 := (fast_mulHi_eq_zero_iff aHi bLo).mp hm20
      have hp1 : (aLo * bHi).toNat = aLo.toNat * bHi.toNat := by
        rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h1lt
      have hp2 : (aHi * bLo).toNat = aHi.toNat * bLo.toNat := by
        rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h2lt
      by_cases hw1 : Fast.mulHi aLo bLo + aLo * bHi < Fast.mulHi aLo bLo
      · simp only [hw1, ↓reduceIte]
        have hge : (Fast.mulHi aLo bLo).toNat + (aLo * bHi).toNat ≥ 2 ^ 64 := (u64_add_wrap_iff _ _).mp hw1
        exact ⟨⟨fun h => (by cases h), fun h => by omega⟩, fun h => by cases h⟩
      · simp only [hw1, ↓reduceIte]
        have hlt1 : (Fast.mulHi aLo bLo).toNat + (aLo * bHi).toNat < 2 ^ 64 := by
          cases Nat.lt_or_ge ((Fast.mulHi aLo bLo).toNat + (aLo * bHi).toNat) (2 ^ 64) with
          | inl hlt => exact hlt
          | inr hge => exact absurd ((u64_add_wrap_iff _ _).mpr hge) hw1
        have hh1 : (Fast.mulHi aLo bLo + aLo * bHi).toNat = (Fast.mulHi aLo bLo).toNat + (aLo * bHi).toNat :=
          u64_add_no_wrap_toNat _ _ hlt1
        by_cases hw2 : Fast.mulHi aLo bLo + aLo * bHi + aHi * bLo < Fast.mulHi aLo bLo + aLo * bHi
        · simp only [hw2, ↓reduceIte]
          have hge : (Fast.mulHi aLo bLo + aLo * bHi).toNat + (aHi * bLo).toNat ≥ 2 ^ 64 :=
            (u64_add_wrap_iff _ _).mp hw2
          exact ⟨⟨fun h => (by cases h), fun h => by omega⟩, fun h => by cases h⟩
        · simp only [hw2, ↓reduceIte]
          have hlt2 : (Fast.mulHi aLo bLo + aLo * bHi).toNat + (aHi * bLo).toNat < 2 ^ 64 := by
            cases Nat.lt_or_ge ((Fast.mulHi aLo bLo + aLo * bHi).toNat + (aHi * bLo).toNat) (2 ^ 64) with
            | inl hlt => exact hlt
            | inr hge => exact absurd ((u64_add_wrap_iff _ _).mpr hge) hw2
          have hh2 : (Fast.mulHi aLo bLo + aLo * bHi + aHi * bLo).toNat =
              (Fast.mulHi aLo bLo).toNat + (aLo * bHi).toNat + (aHi * bLo).toNat := by
            rw [u64_add_no_wrap_toNat _ _ hlt2, hh1]
          have hlo_lt := (aLo * bLo).toNat_lt
          refine ⟨⟨fun _ => by omega, fun _ => trivial⟩, fun _ => ?_⟩
          rw [hh2]; omega

theorem u128DivMod_zero (aLo aHi : UInt64) :
    (u128DivMod aLo aHi 0 0).ok = false := by
  unfold u128DivMod; rfl

theorem u128DivMod_lt (aLo aHi bLo bHi : UInt64) (h : u128Val aLo aHi < u128Val bLo bHi) :
    u128DivMod aLo aHi bLo bHi = ⟨true, 0, 0, aLo, aHi⟩ := by
  have hbz : (bLo == 0 && bHi == 0) = false := by
    cases hb : (bLo == 0 && bHi == 0)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb
      rw [hb.1, hb.2] at h; unfold u128Val at h; simp at h
  have hcmp : u128Cmp aLo aHi bLo bHi = 0 := (u128Cmp_spec aLo aHi bLo bHi).1.mpr h
  unfold u128DivMod
  simp only [Id.run, Bind.bind, pure, Pure.pure, hbz, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : (aHi == 0 && bHi == 0) = true
  · simp only [h0, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨ha0, hb0⟩; subst ha0; subst hb0
    unfold u128Val at h; simp at h
    have hq : aLo / bLo = 0 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      show (aLo / bLo).toNat = 0; rw [UInt64.toNat_div]; exact Nat.div_eq_of_lt h
    have hr : aLo % bLo = aLo := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      show (aLo % bLo).toNat = aLo.toNat; rw [UInt64.toNat_mod]; exact Nat.mod_eq_of_lt h
    simp [hq, hr]
  · simp only [h0, ↓reduceIte, hcmp, beq_self_eq_true]; rfl

theorem u128Shl_range_ok (lo hi : UInt64) (sh : Nat) :
    (u128Shl lo hi sh).ok = decide (sh < 128) := by
  unfold u128Shl
  by_cases h1 : sh ≥ 128
  · have hlt : ¬(sh < 128) := by omega
    simp [h1, hlt]
  · have hlt : sh < 128 := by omega
    simp only [h1, ↓reduceIte, hlt, decide_true]
    by_cases h0 : (sh == 0) = true
    · simp [h0]
    · have h0f : (sh == 0) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      by_cases h64 : sh ≥ 64 <;> simp [h64]

theorem u128Shr_range_ok (lo hi : UInt64) (sh : Nat) :
    (u128Shr lo hi sh).ok = decide (sh < 128) := by
  unfold u128Shr
  by_cases h1 : sh ≥ 128
  · have hlt : ¬(sh < 128) := by omega
    simp [h1, hlt]
  · have hlt : sh < 128 := by omega
    simp only [h1, ↓reduceIte, hlt, decide_true]
    by_cases h0 : (sh == 0) = true
    · simp [h0]
    · have h0f : (sh == 0) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      by_cases h64 : sh ≥ 64 <;> simp [h64]

theorem u256Cmp_spec (a b : U256) :
    (u256Cmp a b = 0 ↔ u256Val a < u256Val b) ∧
    (u256Cmp a b = 1 ↔ u256Val a = u256Val b) ∧
    (u256Cmp a b = 2 ↔ u256Val a > u256Val b) := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  unfold u256Cmp u256Val
  have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have hne : ∀ x y : UInt64, x ≠ y → x.toNat ≠ y.toNat := fun x y h hnat =>
    h (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat))
  simp only [bne_iff_ne, UInt64.lt_iff_toNat_lt]
  by_cases h3 : a3 ≠ b3
  · have h3n := hne _ _ h3
    by_cases h3l : a3.toNat < b3.toNat
    · simp only [h3, h3l, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨⟨fun _ => by omega, fun _ => by decide⟩,
             ⟨fun h => absurd h (by decide), fun h => by omega⟩,
             ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
    · simp only [h3, h3l, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
             ⟨fun h => absurd h (by decide), fun h => by omega⟩,
             ⟨fun _ => by omega, fun _ => by decide⟩⟩
  · have h3e : a3 = b3 := Classical.byContradiction h3; subst h3e
    by_cases h2 : a2 ≠ b2
    · have h2n := hne _ _ h2
      by_cases h2l : a2.toNat < b2.toNat
      · simp only [h2, h2l, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        exact ⟨⟨fun _ => by omega, fun _ => by decide⟩,
               ⟨fun h => absurd h (by decide), fun h => by omega⟩,
               ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
      · simp only [h2, h2l, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
               ⟨fun h => absurd h (by decide), fun h => by omega⟩,
               ⟨fun _ => by omega, fun _ => by decide⟩⟩
    · have h2e : a2 = b2 := Classical.byContradiction h2; subst h2e
      by_cases h1 : a1 ≠ b1
      · have h1n := hne _ _ h1
        by_cases h1l : a1.toNat < b1.toNat
        · simp only [h1, h1l, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          exact ⟨⟨fun _ => by omega, fun _ => by decide⟩,
                 ⟨fun h => absurd h (by decide), fun h => by omega⟩,
                 ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
        · simp only [h1, h1l, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
                 ⟨fun h => absurd h (by decide), fun h => by omega⟩,
                 ⟨fun _ => by omega, fun _ => by decide⟩⟩
      · have h1e : a1 = b1 := Classical.byContradiction h1; subst h1e
        by_cases h0 : a0 ≠ b0
        · have h0n := hne _ _ h0
          by_cases h0l : a0.toNat < b0.toNat
          · simp only [h0, h0l, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
            exact ⟨⟨fun _ => by omega, fun _ => by decide⟩,
                   ⟨fun h => absurd h (by decide), fun h => by omega⟩,
                   ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
          · simp only [h0, h0l, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
            exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
                   ⟨fun h => absurd h (by decide), fun h => by omega⟩,
                   ⟨fun _ => by omega, fun _ => by decide⟩⟩
        · have h0e : a0 = b0 := Classical.byContradiction h0; subst h0e
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
                 by simp,
                 ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩

theorem u256DivMod_zero (a : U256) :
    (u256DivMod a u256Zero).ok = false := by
  unfold u256DivMod u256IsZero u256Zero; rfl

theorem u256DivMod_lt (a b : U256) (h : u256Val a < u256Val b) :
    u256DivMod a b = ⟨true, u256Zero, a⟩ := by
  have hbz : u256IsZero b = false := by
    rcases b with ⟨b0, b1, b2, b3⟩
    unfold u256IsZero
    cases hb : (b0 == 0 && b1 == 0 && b2 == 0 && b3 == 0)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; subst h0; subst h1; subst h2; subst h3
      unfold u256Val at h; simp at h
  have hcmp : u256Cmp a b = 0 := (u256Cmp_spec a b).1.mpr h
  unfold u256DivMod
  simp only [Id.run, Bind.bind, pure, Pure.pure, hbz, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : (a.w1 == 0 && a.w2 == 0 && a.w3 == 0 && b.w1 == 0 && b.w2 == 0 && b.w3 == 0) = true
  · simp only [h0, ↓reduceIte]
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, hb1⟩, hb2⟩, hb3⟩
    subst ha1; subst ha2; subst ha3; subst hb1; subst hb2; subst hb3
    unfold u256Val at h; simp at h
    have hq : a0 / b0 = 0 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      show (a0 / b0).toNat = 0; rw [UInt64.toNat_div]; exact Nat.div_eq_of_lt h
    have hr : a0 % b0 = a0 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      show (a0 % b0).toNat = a0.toNat; rw [UInt64.toNat_mod]; exact Nat.mod_eq_of_lt h
    simp [hq, hr, u256Zero]
  · simp only [h0, ↓reduceIte, hcmp, beq_self_eq_true]; rfl

theorem u256Shl_range_ok (a : U256) (sh : Nat) :
    (u256Shl a sh).ok = decide (sh < 256) := by
  unfold u256Shl
  simp only [Id.run, Bind.bind, pure, Pure.pure]
  by_cases h1 : sh ≥ 256
  · have hlt : ¬(sh < 256) := by omega
    simp [h1, hlt]
  · have hlt : sh < 256 := by omega
    simp only [h1, ↓reduceIte, hlt, decide_true]
    by_cases h0 : (sh == 0) = true
    · simp [h0]
    · have h0f : (sh == 0) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]

theorem u256Shr_range_ok (a : U256) (sh : Nat) :
    (u256Shr a sh).ok = decide (sh < 256) := by
  unfold u256Shr
  simp only [Id.run, Bind.bind, pure, Pure.pure]
  by_cases h1 : sh ≥ 256
  · have hlt : ¬(sh < 256) := by omega
    simp [h1, hlt]
  · have hlt : sh < 256 := by omega
    simp only [h1, ↓reduceIte, hlt, decide_true]
    by_cases h0 : (sh == 0) = true
    · simp [h0]
    · have h0f : (sh == 0) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]

theorem u256Add_overflow_max : (u256Add ⟨MAX_U64, MAX_U64, MAX_U64, MAX_U64⟩ ⟨1, 0, 0, 0⟩).ok = false := by
  decide

theorem u256Sub_underflow_iff (a b : U256) :
    (u256Sub a b).ok = true ↔ u256Val b ≤ u256Val a := by
  unfold u256Sub
  have hcmp := (u256Cmp_spec a b).1
  by_cases h0 : u256Cmp a b = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    have hlt := hcmp.mp h0
    exact ⟨fun h => (by cases h), fun h => by omega⟩
  · have hne : (u256Cmp a b == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hge : ¬(u256Val a < u256Val b) := fun hlt => h0 (hcmp.mpr hlt)
    exact ⟨fun _ => by omega, fun _ => trivial⟩

theorem u256ToInt_bounds (h : Heap) (x : U256) :
    ((h.u256ToInt ValueTag.u8 x).isSome = true ↔ u256Val x < 2 ^ 8) ∧
    ((h.u256ToInt ValueTag.u16 x).isSome = true ↔ u256Val x < 2 ^ 16) ∧
    ((h.u256ToInt ValueTag.u32 x).isSome = true ↔ u256Val x < 2 ^ 32) ∧
    ((h.u256ToInt ValueTag.u64 x).isSome = true ↔ u256Val x < 2 ^ 64) ∧
    ((h.u256ToInt ValueTag.u128 x).isSome = true ↔ u256Val x < 2 ^ 128) ∧
    ((h.u256ToInt ValueTag.u256 x).isSome = true) := by
  rcases x with ⟨w0, w1, w2, w3⟩
  have h0 := w0.toNat_lt; have h1 := w1.toNat_lt; have h2 := w2.toNat_lt; have h3 := w3.toNat_lt
  have hz : ∀ w : UInt64, w = 0 ↔ w.toNat = 0 := fun w =>
    ⟨fun hw => by rw [hw]; rfl, fun hw => UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hw)⟩
  unfold Heap.u256ToInt u256Val
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ValueTag.u8, beq_self_eq_true, ↓reduceIte]
    by_cases hc : (w1 == 0 && w2 == 0 && w3 == 0 && decide (w0 ≤ 0xff)) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, hz] at hc
      rcases hc with ⟨⟨⟨e1, e2⟩, e3⟩, e0⟩; change w0.toNat ≤ 255 at e0; omega
    · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, hz] at hc
      intro hlt; apply hc; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by change w0.toNat ≤ 255; omega⟩
  · simp only [ValueTag.u16, ValueTag.u8, beq_self_eq_true, ↓reduceIte]
    change (if (w1 == 0 && w2 == 0 && w3 == 0 && decide (w0 ≤ 0xffff)) = true then some _ else none).isSome = true ↔ _
    by_cases hc : (w1 == 0 && w2 == 0 && w3 == 0 && decide (w0 ≤ 0xffff)) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, hz] at hc
      rcases hc with ⟨⟨⟨e1, e2⟩, e3⟩, e0⟩; change w0.toNat ≤ 65535 at e0; omega
    · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, hz] at hc
      intro hlt; apply hc; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by change w0.toNat ≤ 65535; omega⟩
  · simp only [ValueTag.u32, ValueTag.u16, ValueTag.u8, beq_self_eq_true, ↓reduceIte]
    change (if (w1 == 0 && w2 == 0 && w3 == 0 && decide (w0 ≤ 0xffffffff)) = true then some _ else none).isSome = true ↔ _
    by_cases hc : (w1 == 0 && w2 == 0 && w3 == 0 && decide (w0 ≤ 0xffffffff)) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, hz] at hc
      rcases hc with ⟨⟨⟨e1, e2⟩, e3⟩, e0⟩; change w0.toNat ≤ 4294967295 at e0; omega
    · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, hz] at hc
      intro hlt; apply hc; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by change w0.toNat ≤ 4294967295; omega⟩
  · simp only [ValueTag.u64, ValueTag.u32, ValueTag.u16, ValueTag.u8, beq_self_eq_true, ↓reduceIte]
    change (if (w1 == 0 && w2 == 0 && w3 == 0) = true then some _ else none).isSome = true ↔ _
    by_cases hc : (w1 == 0 && w2 == 0 && w3 == 0) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, hz] at hc; rcases hc with ⟨⟨e1, e2⟩, e3⟩; omega
    · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, hz] at hc
      intro hlt; apply hc; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · simp only [ValueTag.u128, ValueTag.u64, ValueTag.u32, ValueTag.u16, ValueTag.u8, beq_self_eq_true, ↓reduceIte]
    change (if (w2 == 0 && w3 == 0) = true then some _ else none).isSome = true ↔ _
    by_cases hc : (w2 == 0 && w3 == 0) = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, hz] at hc; rcases hc with ⟨e2, e3⟩; omega
    · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, hz] at hc
      intro hlt; apply hc; exact ⟨by omega, by omega⟩
  · simp [ValueTag.u256, ValueTag.u128, ValueTag.u64, ValueTag.u32, ValueTag.u16, ValueTag.u8]

-- ============================================================================
-- Section 3: Compact Kernel Stepping Harness for `Move.Vm.Session.run`
-- ============================================================================

private theorem forIn_loop_done {β : Type} {b b' : β} {f : Unit → β → Id (ForInStep β)}
    (h : f () b = ForInStep.done b') :
    forIn (m := Id) Lean.Loop.mk b f = b' := by
  change Lean.Loop.forIn Lean.Loop.mk b f = b'
  rw [Lean.Loop.forIn_eq_of_monadTail]
  show (match f () b with | ForInStep.done r => pure (f := Id) r | ForInStep.yield r => forIn (m := Id) Lean.Loop.mk r f) = b'
  rw [h]; rfl

private theorem forIn_loop_yield {β : Type} {b b' : β} {f : Unit → β → Id (ForInStep β)}
    (h : f () b = ForInStep.yield b') :
    forIn (m := Id) Lean.Loop.mk b f = forIn (m := Id) Lean.Loop.mk b' f := by
  change Lean.Loop.forIn Lean.Loop.mk b f = Lean.Loop.forIn Lean.Loop.mk b' f
  rw [Lean.Loop.forIn_eq_of_monadTail]
  show (match f () b with | ForInStep.done r => pure (f := Id) r | ForInStep.yield r => forIn (m := Id) Lean.Loop.mk r f) = _
  rw [h]; rfl

private theorem forIn_loop_init {β : Type} {b1 b2 : β} {f : Unit → β → Id (ForInStep β)}
    (hb : b1 = b2) :
    forIn (m := Id) Lean.Loop.mk b1 f = forIn (m := Id) Lean.Loop.mk b2 f := by
  rw [hb]

private theorem ite_false' {c : Prop} [Decidable c] {α : Type _} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

private theorem bool_rec_true {P : Prop} {α : Type} {b : Bool} {hr : b.Reflects P}
    {f0 : false.Reflects P → α} {f1 : true.Reflects P → α} {y : α}
    (hb : b = true) (hy : ∀ h, f1 h = y) :
    @Bool.rec (fun x => x.Reflects P → α) f0 f1 b hr = y := by
  subst hb; exact hy hr

private theorem bool_rec_false {P : Prop} {α : Type} {b : Bool} {hr : b.Reflects P}
    {f0 : false.Reflects P → α} {f1 : true.Reflects P → α} {y : α}
    (hb : b = false) (hy : ∀ h, f0 h = y) :
    @Bool.rec (fun x => x.Reflects P → α) f0 f1 b hr = y := by
  subst hb; exact hy hr

private theorem bool_rec_eq_true {P : Prop} {α : Type} {b : Bool} {hr : b.Reflects P}
    {f0 : false.Reflects P → α} {f1 : true.Reflects P → α} (hb : b = true) :
    @Bool.rec (fun x => x.Reflects P → α) f0 f1 b hr = f1 (hb ▸ hr) := by
  subst hb; rfl

private theorem bool_rec_eq_false {P : Prop} {α : Type} {b : Bool} {hr : b.Reflects P}
    {f0 : false.Reflects P → α} {f1 : true.Reflects P → α} (hb : b = false) :
    @Bool.rec (fun x => x.Reflects P → α) f0 f1 b hr = f0 (hb ▸ hr) := by
  subst hb; rfl

private theorem bind_range_empty {β γ : Type} {a b : Nat} (hab : a = b)
    (init : β) (f : Nat → β → Id (ForInStep β)) (k : β → Id γ) :
    Bind.bind (forIn (m := Id) ([a:b] : Std.Legacy.Range) init f) k = k init := by
  subst hab; show k (forIn (m := Id) ([a:a] : Std.Legacy.Range) init f) = k init
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; simp; rfl

private abbrev mkLoopState (r : Option RunResult) (hLocals : Array Value) (heap : Heap)
    (env : Move.Natives.NativeEnv) (stack : Array Value) (frames : Array Frame)
    (depthCache : Array (Option DepthFormula)) (pc localsBase : Nat)
    (curFn : LoadedFunction) (curCode : Array Bytecode) (codeLen : Nat)
    (curMod : LoadedModule) (curCm : CompiledModule)
    (curTyArgs : Array RuntimeType) (curTyNodes : Array UInt64) (curTyNodesSum : UInt64)
    (meter : GasMeter) (gasLeft insExec shCur shHwm ssCur ssHwm
     shNext shMult ssNext ssMult insNext insMult : UInt64) :=
  (r, hLocals, heap, env, stack, frames, depthCache, pc, localsBase, curFn, curCode, codeLen,
   curMod, curCm, curTyArgs, curTyNodes, curTyNodesSum, meter, gasLeft, insExec,
   shCur, shHwm, ssCur, ssHwm, shNext, shMult, ssNext, ssMult, insNext, insMult)

private def addr99 : ByteArray := ByteArray.mk (Array.replicate 31 0 |>.push 0x99)
private def freeCfg : ExecConfig := ⟨1024, none, 256, false, LATEST_EXECUTION_VERSION, false⟩
private def freeMeter : GasMeter :=
  ⟨15, default, 1000000000, 1, 1000000000, false,
   0, 0, none, 0, 0, 0, none, 0, 0, none, 0, 0,
   StatusCode.EXECUTED, ⟨false, true, true⟩, ⟨true, true, true⟩⟩

private def mkCmWide (wide : Array ByteArray := #[]) : CompiledModule :=
  { CompiledModule.empty 6 true 0 with wide := wide }

private def mkFn0 (code : Array Bytecode) : LoadedFunction :=
  ⟨0, 0, "f", false, code, #[], #[], #[], #[], 0, 0⟩

private def mkSessW (code : Array Bytecode) (wide : Array ByteArray := #[]) : Session :=
  let cm := mkCmWide wide
  let pkg : LoadedPackage := ⟨addr99, addr99, 1, #[], #[], #[0], RefusalStage.none, none⟩
  let mod : LoadedModule := ⟨0, "m", cm, #[0], #[], #[], #[], #[], #[]⟩
  let loader : Loader := ⟨BinaryConfig.default, false, false, Heap.empty, #[pkg], #[mod], #[], #[mkFn0 code]⟩
  Session.init loader 0 freeCfg freeMeter Heap.empty default

private abbrev mkSt (code : Array Bytecode) (wide : Array ByteArray)
    (h : Heap) (stk : Array Value) (pc : Nat) (ins sh shH ss ssH : UInt64) :=
  mkLoopState none #[] h default stk #[⟨0, 0, 0, 0, #[], #[], 0⟩] #[] pc 0
    (mkFn0 code) code code.size
    ⟨0, "m", mkCmWide wide, #[0], #[], #[], #[], #[], #[]⟩ (mkCmWide wide)
    #[] #[] 0 freeMeter 1000000000 ins sh shH ss ssH MAX_U64 0 MAX_U64 0 MAX_U64 0

private theorem mulHi_zero_left (b : UInt64) : Fast.mulHi 0 b = 0 := by
  unfold Fast.mulHi; simp
private theorem u64_sub_3_2 : (3 : UInt64) - 2 = 1 := by decide
private theorem u64_sub_2_1 : (2 : UInt64) - 1 = 1 := by decide
private theorem u64_sub_1_1 : (1 : UInt64) - 1 = 0 := by decide

private theorem u8_val_eq (x : UInt8) : x.toUInt64 &&& 0xff = x.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show (x.toUInt64 &&& 0xff).toNat = x.toUInt64.toNat
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
  show x.toNat &&& (2 ^ 8 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt]

private theorem u16_val_eq (x : UInt16) : x.toUInt64 &&& 0xffff = x.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show (x.toUInt64 &&& 0xffff).toNat = x.toUInt64.toNat
  rw [UInt64.toNat_and, UInt16.toNat_toUInt64]
  show x.toNat &&& (2 ^ 16 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt]

private theorem u32_val_eq (x : UInt32) : x.toUInt64 &&& 0xffffffff = x.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show (x.toUInt64 &&& 0xffffffff).toNat = x.toUInt64.toNat
  rw [UInt64.toNat_and, UInt32.toNat_toUInt64]
  show x.toNat &&& (2 ^ 32 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt]

local macro "enter_vm" : tactic =>
  `(tactic| (
    unfold Session.run; dsimp only [Id.run]
    rw [ite_false' (by simp [mkSessW, Session.init, mkFn0])]
    rw [ite_false' (by simp [mkSessW, Session.init, mkFn0])]
    rw [bind_range_empty (by rfl)]
    rw [bind_range_empty (by simp [mkSessW, Session.init, mkFn0])]
    dsimp only [mkSessW, Session.init, mkFn0, freeCfg, freeMeter]
  ))

local macro "set_st " t:term : tactic =>
  `(tactic| (rw [forIn_loop_init (b2 := $t)]; rotate_left; rfl))

local macro "step_st " t:term : tactic =>
  `(tactic| (
    rw [forIn_loop_yield (b' := $t)]; rotate_left
    · conv => lhs; whnf
      all_goals try (
        apply bool_rec_true (hb := by
          simp [mkSt, mkLoopState, freeMeter, Value.mkU64, Value.mkU8, Value.mkU16, Value.mkU32,
                Value.mkU128, Value.mkU256, Value.mkBool, PRIMITIVE_SIZE, U128_SIZE,
                LEGACY_CONST_SIZE, MAX_U64, mulHi_zero_left])
        intro _; conv => lhs; whnf)
      all_goals try (
        apply bool_rec_false (hb := by
          simp [mkSt, mkLoopState, freeMeter, Value.mkU64, Value.mkU8, Value.mkU16, Value.mkU32,
                Value.mkU128, Value.mkU256, Value.mkBool, PRIMITIVE_SIZE, U128_SIZE,
                LEGACY_CONST_SIZE, MAX_U64, mulHi_zero_left])
        intro _; conv => lhs; whnf)
      all_goals try (simp only [mkSt, mkLoopState, u64_sub_3_2, u64_sub_2_1, u64_sub_1_1]; rfl)
  ))

local macro "done_st" : tactic =>
  `(tactic| (
    rw [forIn_loop_done]; rotate_left
    · conv => lhs; whnf
      all_goals try (
        apply bool_rec_true (hb := by
          simp [mkSt, mkLoopState, freeMeter, Value.mkU64, Value.mkU8, Value.mkU16, Value.mkU32,
                Value.mkU128, Value.mkU256, Value.mkBool, PRIMITIVE_SIZE, U128_SIZE,
                LEGACY_CONST_SIZE, MAX_U64, mulHi_zero_left])
        intro _; conv => lhs; whnf)
      all_goals try (
        apply bool_rec_false (hb := by
          simp [mkSt, mkLoopState, freeMeter, Value.mkU64, Value.mkU8, Value.mkU16, Value.mkU32,
                Value.mkU128, Value.mkU256, Value.mkBool, PRIMITIVE_SIZE, U128_SIZE,
                LEGACY_CONST_SIZE, MAX_U64, mulHi_zero_left])
        intro _; conv => lhs; whnf)
      all_goals try (simp only [mkSt, mkLoopState, u64_sub_3_2, u64_sub_2_1, u64_sub_1_1]; rfl)
    all_goals try rfl
  ))

-- ============================================================================
-- Section 4: Underflow & Type-Mismatch Rejection on `Session.run`
-- ============================================================================

theorem vm_add_underflow :
    (Session.run (mkSessW #[⟨Opcode.add, 0, 0⟩]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  enter_vm; done_st

theorem vm_shl_underflow :
    (Session.run (mkSessW #[⟨Opcode.shl, 0, 0⟩]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  enter_vm; done_st

theorem vm_lt_underflow :
    (Session.run (mkSessW #[⟨Opcode.lt, 0, 0⟩]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  enter_vm; done_st

theorem vm_or_underflow :
    (Session.run (mkSessW #[⟨Opcode.or, 0, 0⟩]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  enter_vm; done_st

theorem vm_not_underflow :
    (Session.run (mkSessW #[⟨Opcode.not, 0, 0⟩]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  enter_vm; done_st

theorem vm_castU8_underflow :
    (Session.run (mkSessW #[⟨Opcode.castU8, 0, 0⟩]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  enter_vm; done_st

theorem vm_add_type_mismatch_u8_u64 (a : UInt8) (b : UInt64) :
    let code : Array Bytecode := #[⟨Opcode.ldU8, 0, a.toUInt64⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.add, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.INTERNAL_TYPE_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64, Value.mkU64 b] 2 2 2 2 2 2
  done_st

theorem vm_shl_rhs_not_u8_type_error (a b : UInt64) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.shl, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.INTERNAL_TYPE_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  done_st

theorem vm_not_non_bool_type_error (x : UInt64) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.not, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.INTERNAL_TYPE_ERROR, false, 0, some 0, true, 0, 1⟩ := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 x] 1 1 1 1 1 1
  done_st

-- ============================================================================
-- Section 5: Exact `U64` Arithmetic, Bitwise, Comparison, Logic & Shift Soundness
-- ============================================================================

theorem vm_u64_add_ok (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.add, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (a + b)] := by
  intro code; enter_vm
  have hnow : decide (a + b < a) = false := by
    rw [decide_eq_false_iff_not, u64_add_wrap_iff]; omega
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  rw [forIn_loop_yield (b' := mkSt code #[] Heap.empty #[Value.mkU64 (a + b)] 3 3 1 3 3 3)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_false (hb := hnow); intro _
    simp only [mkSt, mkLoopState]; rfl
  done_st

theorem vm_u64_add_overflow_abort (a b : UInt64) (h : a.toNat + b.toNat ≥ 2 ^ 64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.add, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have hw : decide (a + b < a) = true := decide_eq_true ((u64_add_wrap_iff a b).mpr h)
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := hw); intro _; rfl
  rfl

theorem vm_u64_sub_ok (a b : UInt64) (h : b ≤ a) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.sub, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (a - b)] := by
  intro code; enter_vm
  have hge : decide (a < b) = false := by
    rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
    have := UInt64.le_iff_toNat_le.mp h; omega
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  rw [forIn_loop_yield (b' := mkSt code #[] Heap.empty #[Value.mkU64 (a - b)] 3 3 1 3 3 3)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_false (hb := hge); intro _
    simp only [mkSt, mkLoopState]; rfl
  done_st

theorem vm_u64_sub_underflow_abort (a b : UInt64) (h : a < b) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.sub, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have hlt : decide (a < b) = true := decide_eq_true h
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := hlt); intro _; rfl
  rfl

theorem vm_u64_mul_ok (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.mul, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (a * b)] := by
  intro code; enter_vm
  have hhi : decide ((Fast.mulHi a b != 0) = true) = false := by
    have := (fast_mulHi_eq_zero_iff a b).mpr h; simp [this]
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  rw [forIn_loop_yield (b' := mkSt code #[] Heap.empty #[Value.mkU64 (a * b)] 3 3 1 3 3 3)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_false (hb := hhi); intro _
    simp only [mkSt, mkLoopState]; rfl
  done_st

theorem vm_u64_mul_overflow_abort (a b : UInt64) (h : a.toNat * b.toNat ≥ 2 ^ 64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.mul, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have hhi : decide ((Fast.mulHi a b != 0) = true) = true := by
    have hne : Fast.mulHi a b ≠ 0 := fun hz =>
      Nat.not_lt_of_ge h ((fast_mulHi_eq_zero_iff a b).mp hz)
    simp [hne]
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := hhi); intro _; rfl
  rfl

theorem vm_u64_div_zero_abort (a : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, 0⟩, ⟨Opcode.div, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 0] 2 2 2 2 2 2
  done_st

theorem vm_u64_div_ok (a b : UInt64) (hb : b ≠ 0) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.div, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (a / b)] := by
  intro code; enter_vm
  have hnz : decide ((b == 0) = true) = false := by simp [hb]
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  rw [forIn_loop_yield (b' := mkSt code #[] Heap.empty #[Value.mkU64 (a / b)] 3 3 1 3 3 3)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_false (hb := hnz); intro _
    simp only [mkSt, mkLoopState]; rfl
  done_st

theorem vm_u64_mod_zero_abort (a : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, 0⟩, ⟨Opcode.mod, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 0] 2 2 2 2 2 2
  done_st

theorem vm_u64_mod_ok (a b : UInt64) (hb : b ≠ 0) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.mod, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (a % b)] := by
  intro code; enter_vm
  have hnz : decide ((b == 0) = true) = false := by simp [hb]
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  rw [forIn_loop_yield (b' := mkSt code #[] Heap.empty #[Value.mkU64 (a % b)] 3 3 1 3 3 3)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_false (hb := hnz); intro _
    simp only [mkSt, mkLoopState]; rfl
  done_st

theorem vm_u64_bitOr (a b : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.bitOr, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (a ||| b)] := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  step_st mkSt code #[] Heap.empty #[Value.mkU64 (a ||| b)] 3 3 1 3 3 3
  done_st

theorem vm_u64_bitAnd (a b : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.bitAnd, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (a &&& b)] := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  step_st mkSt code #[] Heap.empty #[Value.mkU64 (a &&& b)] 3 3 1 3 3 3
  done_st

theorem vm_u64_xor (a b : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.xor, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (a ^^^ b)] := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  step_st mkSt code #[] Heap.empty #[Value.mkU64 (a ^^^ b)] 3 3 1 3 3 3
  done_st

theorem vm_u64_lt (a b : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.lt, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkBool (decide (a < b))] := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  step_st mkSt code #[] Heap.empty #[Value.mkBool (decide (a < b))] 3 3 1 3 3 3
  done_st

theorem vm_u64_gt (a b : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.gt, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkBool (decide (a > b))] := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  step_st mkSt code #[] Heap.empty #[Value.mkBool (decide (a > b))] 3 3 1 3 3 3
  done_st

theorem vm_u64_le (a b : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.le, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkBool (decide (a ≤ b))] := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  step_st mkSt code #[] Heap.empty #[Value.mkBool (decide (a ≤ b))] 3 3 1 3 3 3
  done_st

theorem vm_u64_ge (a b : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.ge, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkBool (decide (a ≥ b))] := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 2 2 2 2 2
  step_st mkSt code #[] Heap.empty #[Value.mkBool (decide (a ≥ b))] 3 3 1 3 3 3
  done_st

theorem vm_bool_and (p q : Bool) :
    let code : Array Bytecode :=
      #[⟨if p then Opcode.ldTrue else Opcode.ldFalse, 0, 0⟩,
        ⟨if q then Opcode.ldTrue else Opcode.ldFalse, 0, 0⟩,
        ⟨Opcode.and, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkBool (p && q)] := by
  intro code
  cases p <;> cases q
  · enter_vm; set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
    step_st mkSt code #[] Heap.empty #[Value.mkBool false] 1 1 1 1 1 1
    step_st mkSt code #[] Heap.empty #[Value.mkBool false, Value.mkBool false] 2 2 2 2 2 2
    step_st mkSt code #[] Heap.empty #[Value.mkBool false] 3 3 1 3 3 3; done_st
  · enter_vm; set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
    step_st mkSt code #[] Heap.empty #[Value.mkBool false] 1 1 1 1 1 1
    step_st mkSt code #[] Heap.empty #[Value.mkBool false, Value.mkBool true] 2 2 2 2 2 2
    step_st mkSt code #[] Heap.empty #[Value.mkBool false] 3 3 1 3 3 3; done_st
  · enter_vm; set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
    step_st mkSt code #[] Heap.empty #[Value.mkBool true] 1 1 1 1 1 1
    step_st mkSt code #[] Heap.empty #[Value.mkBool true, Value.mkBool false] 2 2 2 2 2 2
    step_st mkSt code #[] Heap.empty #[Value.mkBool false] 3 3 1 3 3 3; done_st
  · enter_vm; set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
    step_st mkSt code #[] Heap.empty #[Value.mkBool true] 1 1 1 1 1 1
    step_st mkSt code #[] Heap.empty #[Value.mkBool true, Value.mkBool true] 2 2 2 2 2 2
    step_st mkSt code #[] Heap.empty #[Value.mkBool true] 3 3 1 3 3 3; done_st

theorem vm_bool_or (p q : Bool) :
    let code : Array Bytecode :=
      #[⟨if p then Opcode.ldTrue else Opcode.ldFalse, 0, 0⟩,
        ⟨if q then Opcode.ldTrue else Opcode.ldFalse, 0, 0⟩,
        ⟨Opcode.or, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkBool (p || q)] := by
  intro code
  cases p <;> cases q
  · enter_vm; set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
    step_st mkSt code #[] Heap.empty #[Value.mkBool false] 1 1 1 1 1 1
    step_st mkSt code #[] Heap.empty #[Value.mkBool false, Value.mkBool false] 2 2 2 2 2 2
    step_st mkSt code #[] Heap.empty #[Value.mkBool false] 3 3 1 3 3 3; done_st
  · enter_vm; set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
    step_st mkSt code #[] Heap.empty #[Value.mkBool false] 1 1 1 1 1 1
    step_st mkSt code #[] Heap.empty #[Value.mkBool false, Value.mkBool true] 2 2 2 2 2 2
    step_st mkSt code #[] Heap.empty #[Value.mkBool true] 3 3 1 3 3 3; done_st
  · enter_vm; set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
    step_st mkSt code #[] Heap.empty #[Value.mkBool true] 1 1 1 1 1 1
    step_st mkSt code #[] Heap.empty #[Value.mkBool true, Value.mkBool false] 2 2 2 2 2 2
    step_st mkSt code #[] Heap.empty #[Value.mkBool true] 3 3 1 3 3 3; done_st
  · enter_vm; set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
    step_st mkSt code #[] Heap.empty #[Value.mkBool true] 1 1 1 1 1 1
    step_st mkSt code #[] Heap.empty #[Value.mkBool true, Value.mkBool true] 2 2 2 2 2 2
    step_st mkSt code #[] Heap.empty #[Value.mkBool true] 3 3 1 3 3 3; done_st

theorem vm_bool_not (p : Bool) :
    let code : Array Bytecode :=
      #[⟨if p then Opcode.ldTrue else Opcode.ldFalse, 0, 0⟩,
        ⟨Opcode.not, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkBool (!p)] := by
  intro code
  cases p
  · enter_vm; set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
    step_st mkSt code #[] Heap.empty #[Value.mkBool false] 1 1 1 1 1 1
    step_st mkSt code #[] Heap.empty #[Value.mkBool true] 2 2 1 2 2 2; done_st
  · enter_vm; set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
    step_st mkSt code #[] Heap.empty #[Value.mkBool true] 1 1 1 1 1 1
    step_st mkSt code #[] Heap.empty #[Value.mkBool false] 2 2 1 2 2 2; done_st

/-- Terminate `Session.run` when `execArith` / `execShift` aborts via a single `Bool.rec` condition `hb = true`. -/
local macro "done_op_true " hb:term : tactic =>
  `(tactic| (
    rw [forIn_loop_done]; rotate_left
    · conv => lhs; whnf
      apply bool_rec_true (hb := by
        conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
        erw [bool_rec_eq_true (hb := $hb)]; rfl)
      intro _; rfl
    conv => lhs; whnf
    conv => lhs; arg 1; arg 3; arg 1; arg 1; whnf
    erw [bool_rec_eq_true (hb := $hb)]; rfl
  ))

theorem vm_u64_shl_ok (a : UInt64) (sh : UInt8) (h : sh.toNat < 64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU8, 0, sh.toUInt64⟩, ⟨Opcode.shl, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (a <<< sh.toUInt64)] := by
  intro code; enter_vm
  have hsh : (sh.toUInt64 &&& 0xff).toNat = sh.toNat := by rw [u8_val_eq, UInt8.toNat_toUInt64]
  have hge : decide ((sh.toUInt64 &&& 0xff).toNat ≥ 64) = false := by
    rw [hsh, decide_eq_false_iff_not]; omega
  have hto : (sh.toUInt64 &&& 0xff).toNat.toUInt64 = sh.toUInt64 := by
    rw [hsh]; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp [Nat.toUInt64]
  have hmax : (a <<< sh.toUInt64) &&& 0xFFFFFFFFFFFFFFFF = a <<< sh.toUInt64 := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    show ((a <<< sh.toUInt64) &&& 0xFFFFFFFFFFFFFFFF).toNat = (a <<< sh.toUInt64).toNat
    rw [UInt64.toNat_and]
    show (a <<< sh.toUInt64).toNat &&& (2 ^ 64 - 1) = (a <<< sh.toUInt64).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (a <<< sh.toUInt64).toNat_lt]
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU8 sh.toUInt64] 2 2 2 2 2 2
  rw [forIn_loop_yield (b' := mkSt code #[] Heap.empty #[Value.mkU64 (a <<< sh.toUInt64)] 3 3 1 3 3 3)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_false (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [bool_rec_eq_false (hb := hge)]; rfl)
    intro _; conv => lhs; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 1; arg 1; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 2; arg 2; arg 1; arg 2; arg 1; whnf
    erw [bool_rec_eq_false (hb := hge)]
    dsimp only [mkSt, mkLoopState]
    conv => lhs; arg 1; arg 2; arg 2; arg 2; arg 2; arg 1; arg 2; whnf
    erw [hto, hmax]; rfl
  done_st

theorem vm_u64_shl_oob_abort (a : UInt64) (sh : UInt8) (h : sh.toNat ≥ 64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU8, 0, sh.toUInt64⟩, ⟨Opcode.shl, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have hsh : (sh.toUInt64 &&& 0xff).toNat = sh.toNat := by rw [u8_val_eq, UInt8.toNat_toUInt64]
  have hge : decide ((sh.toUInt64 &&& 0xff).toNat ≥ 64) = true := by rw [hsh]; exact decide_eq_true h
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU8 sh.toUInt64] 2 2 2 2 2 2
  done_op_true hge

theorem vm_u64_shr_ok (a : UInt64) (sh : UInt8) (h : sh.toNat < 64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU8, 0, sh.toUInt64⟩, ⟨Opcode.shr, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (a >>> sh.toUInt64)] := by
  intro code; enter_vm
  have hsh : (sh.toUInt64 &&& 0xff).toNat = sh.toNat := by rw [u8_val_eq, UInt8.toNat_toUInt64]
  have hge : decide ((sh.toUInt64 &&& 0xff).toNat ≥ 64) = false := by
    rw [hsh, decide_eq_false_iff_not]; omega
  have hto : (sh.toUInt64 &&& 0xff).toNat.toUInt64 = sh.toUInt64 := by
    rw [hsh]; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp [Nat.toUInt64]
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU8 sh.toUInt64] 2 2 2 2 2 2
  rw [forIn_loop_yield (b' := mkSt code #[] Heap.empty #[Value.mkU64 (a >>> sh.toUInt64)] 3 3 1 3 3 3)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_false (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [bool_rec_eq_false (hb := hge)]; rfl)
    intro _; conv => lhs; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 1; arg 1; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 2; arg 2; arg 1; arg 2; arg 1; whnf
    erw [bool_rec_eq_false (hb := hge)]
    dsimp only [mkSt, mkLoopState]
    conv => lhs; arg 1; arg 2; arg 2; arg 2; arg 2; arg 1; arg 2; whnf
    erw [hto]; rfl
  done_st

theorem vm_u64_shr_oob_abort (a : UInt64) (sh : UInt8) (h : sh.toNat ≥ 64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU8, 0, sh.toUInt64⟩, ⟨Opcode.shr, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have hsh : (sh.toUInt64 &&& 0xff).toNat = sh.toNat := by rw [u8_val_eq, UInt8.toNat_toUInt64]
  have hge : decide ((sh.toUInt64 &&& 0xff).toNat ≥ 64) = true := by rw [hsh]; exact decide_eq_true h
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU64 a, Value.mkU8 sh.toUInt64] 2 2 2 2 2 2
  done_op_true hge

-- ============================================================================
-- Section 6: `U8`, `U16`, `U32`, `U128`, `U256` Abort Soundness on `Session.run`
-- ============================================================================

theorem vm_u8_add_ok (a b : UInt8) (h : a.toNat + b.toNat < 256) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU8, 0, a.toUInt64⟩, ⟨Opcode.ldU8, 0, b.toUInt64⟩, ⟨Opcode.add, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[⟨ValueTag.u8, a.toUInt64 + b.toUInt64, 0⟩] := by
  intro code; enter_vm
  have ha := u8_val_eq a; have hb := u8_val_eq b
  have hlt64 : a.toUInt64.toNat + b.toUInt64.toNat < 2 ^ 64 := by
    rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]; omega
  have hsum : (a.toUInt64 + b.toUInt64).toNat = a.toNat + b.toNat := by
    rw [u64_add_no_wrap_toNat _ _ hlt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
  have hcond : decide (((decide ((a.toUInt64 &&& 0xff) + (b.toUInt64 &&& 0xff) < (a.toUInt64 &&& 0xff)) ||
                         decide ((a.toUInt64 &&& 0xff) + (b.toUInt64 &&& 0xff) > (0xFF : UInt64)))) = true) = false := by
    rw [ha, hb, decide_eq_false_iff_not]
    simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hsum, UInt8.toNat_toUInt64, not_or]
    exact ⟨by omega, by change ¬(255 < a.toNat + b.toNat); omega⟩
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64, Value.mkU8 b.toUInt64] 2 2 2 2 2 2
  rw [forIn_loop_yield (b' := mkSt code #[] Heap.empty #[⟨ValueTag.u8, a.toUInt64 + b.toUInt64, 0⟩] 3 3 1 3 3 3)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_false (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [bool_rec_eq_false (hb := hcond)]; rfl)
    intro _; conv => lhs; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 1; arg 1; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 2; arg 2; arg 1; arg 2; arg 1; whnf
    erw [bool_rec_eq_false (hb := hcond)]
    dsimp only [mkSt, mkLoopState]
    conv => lhs; arg 1; arg 2; arg 2; arg 2; arg 2; arg 1; arg 2; whnf
    have ha' : (#[Value.mkU8 a.toUInt64, Value.mkU8 b.toUInt64][#[Value.mkU8 a.toUInt64, Value.mkU8 b.toUInt64].size - 2]!).a = a.toUInt64 := ha
    have hb' : (#[Value.mkU8 a.toUInt64, Value.mkU8 b.toUInt64][#[Value.mkU8 a.toUInt64, Value.mkU8 b.toUInt64].size - 1]!).a = b.toUInt64 := hb
    rw [ha', hb']; rfl
  done_st

theorem vm_u8_add_overflow_abort (a b : UInt8) (h : a.toNat + b.toNat ≥ 256) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU8, 0, a.toUInt64⟩, ⟨Opcode.ldU8, 0, b.toUInt64⟩, ⟨Opcode.add, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have ha := u8_val_eq a; have hb := u8_val_eq b
  have hlt64 : a.toUInt64.toNat + b.toUInt64.toNat < 2 ^ 64 := by
    rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]; have := a.toNat_lt; have := b.toNat_lt; omega
  have hsum : (a.toUInt64 + b.toUInt64).toNat = a.toNat + b.toNat := by
    rw [u64_add_no_wrap_toNat _ _ hlt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
  have hcond : decide (((decide ((a.toUInt64 &&& 0xff) + (b.toUInt64 &&& 0xff) < (a.toUInt64 &&& 0xff)) ||
                         decide ((a.toUInt64 &&& 0xff) + (b.toUInt64 &&& 0xff) > (0xFF : UInt64)))) = true) = true := by
    rw [ha, hb, decide_eq_true_eq]
    simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hsum]
    right; change 255 < a.toNat + b.toNat; omega
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64, Value.mkU8 b.toUInt64] 2 2 2 2 2 2
  done_op_true hcond

theorem vm_u8_sub_underflow_abort (a b : UInt8) (h : a < b) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU8, 0, a.toUInt64⟩, ⟨Opcode.ldU8, 0, b.toUInt64⟩, ⟨Opcode.sub, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have ha := u8_val_eq a; have hb := u8_val_eq b
  have hlt : decide ((a.toUInt64 &&& 0xff) < (b.toUInt64 &&& 0xff)) = true := by
    rw [ha, hb, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
    exact UInt8.lt_iff_toNat_lt.mp h
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64, Value.mkU8 b.toUInt64] 2 2 2 2 2 2
  done_op_true hlt

theorem vm_u8_mul_overflow_abort (a b : UInt8) (h : a.toNat * b.toNat ≥ 256) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU8, 0, a.toUInt64⟩, ⟨Opcode.ldU8, 0, b.toUInt64⟩, ⟨Opcode.mul, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have ha := u8_val_eq a; have hb := u8_val_eq b
  have hlt64 : a.toUInt64.toNat * b.toUInt64.toNat < 2 ^ 64 := by
    rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
    exact mul_lt_2_64 (Nat.lt_trans a.toNat_lt (by decide)) (Nat.lt_trans b.toNat_lt (by decide))
  have hhi0 : decide ((Fast.mulHi (a.toUInt64 &&& 0xff) (b.toUInt64 &&& 0xff) != 0) = true) = false := by
    rw [ha, hb, (fast_mulHi_eq_zero_iff _ _).mpr hlt64]; decide
  have hprod : (a.toUInt64 * b.toUInt64).toNat = a.toNat * b.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hlt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
  have hgt : decide ((a.toUInt64 &&& 0xff) * (b.toUInt64 &&& 0xff) > (0xFF : UInt64)) = true := by
    rw [ha, hb, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, hprod]; change 255 < a.toNat * b.toNat; omega
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64, Value.mkU8 b.toUInt64] 2 2 2 2 2 2
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [bool_rec_eq_false (hb := hhi0)]
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [bool_rec_eq_true (hb := hgt)]; rfl)
    intro _; rfl
  conv => lhs; whnf
  conv => lhs; arg 1; arg 3; arg 1; arg 1; whnf
  erw [bool_rec_eq_false (hb := hhi0)]
  conv => lhs; arg 1; arg 3; arg 1; arg 1; whnf
  erw [bool_rec_eq_true (hb := hgt)]; rfl

theorem vm_u8_shl_oob_abort (a sh : UInt8) (h : sh.toNat ≥ 8) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU8, 0, a.toUInt64⟩, ⟨Opcode.ldU8, 0, sh.toUInt64⟩, ⟨Opcode.shl, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have hsh : (sh.toUInt64 &&& 0xff).toNat = sh.toNat := by rw [u8_val_eq, UInt8.toNat_toUInt64]
  have hge : decide ((sh.toUInt64 &&& 0xff).toNat ≥ 8) = true := by rw [hsh]; exact decide_eq_true h
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU8 a.toUInt64, Value.mkU8 sh.toUInt64] 2 2 2 2 2 2
  done_op_true hge

theorem vm_u16_shl_oob_abort (a : UInt16) (sh : UInt8) (h : sh.toNat ≥ 16) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU16, 0, a.toUInt64⟩, ⟨Opcode.ldU8, 0, sh.toUInt64⟩, ⟨Opcode.shl, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have hsh : (sh.toUInt64 &&& 0xff).toNat = sh.toNat := by rw [u8_val_eq, UInt8.toNat_toUInt64]
  have hge : decide ((sh.toUInt64 &&& 0xff).toNat ≥ 16) = true := by rw [hsh]; exact decide_eq_true h
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU16 a.toUInt64] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU16 a.toUInt64, Value.mkU8 sh.toUInt64] 2 2 2 2 2 2
  done_op_true hge

theorem vm_u32_shl_oob_abort (a : UInt32) (sh : UInt8) (h : sh.toNat ≥ 32) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU32, 0, a.toUInt64⟩, ⟨Opcode.ldU8, 0, sh.toUInt64⟩, ⟨Opcode.shl, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have hsh : (sh.toUInt64 &&& 0xff).toNat = sh.toNat := by rw [u8_val_eq, UInt8.toNat_toUInt64]
  have hge : decide ((sh.toUInt64 &&& 0xff).toNat ≥ 32) = true := by rw [hsh]; exact decide_eq_true h
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU32 a.toUInt64] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU32 a.toUInt64, Value.mkU8 sh.toUInt64] 2 2 2 2 2 2
  done_op_true hge

theorem vm_u16_add_overflow_abort (a b : UInt16) (h : a.toNat + b.toNat ≥ 2 ^ 16) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU16, 0, a.toUInt64⟩, ⟨Opcode.ldU16, 0, b.toUInt64⟩, ⟨Opcode.add, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have ha := u16_val_eq a; have hb := u16_val_eq b
  have hlt64 : a.toUInt64.toNat + b.toUInt64.toNat < 2 ^ 64 := by
    rw [UInt16.toNat_toUInt64, UInt16.toNat_toUInt64]; have := a.toNat_lt; have := b.toNat_lt; omega
  have hsum : (a.toUInt64 + b.toUInt64).toNat = a.toNat + b.toNat := by
    rw [u64_add_no_wrap_toNat _ _ hlt64, UInt16.toNat_toUInt64, UInt16.toNat_toUInt64]
  have hcond : decide (((decide ((a.toUInt64 &&& 0xffff) + (b.toUInt64 &&& 0xffff) < (a.toUInt64 &&& 0xffff)) ||
                         decide ((a.toUInt64 &&& 0xffff) + (b.toUInt64 &&& 0xffff) > (0xFFFF : UInt64)))) = true) = true := by
    rw [ha, hb, decide_eq_true_eq]
    simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hsum]
    right; change 65535 < a.toNat + b.toNat; omega
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU16 a.toUInt64] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU16 a.toUInt64, Value.mkU16 b.toUInt64] 2 2 2 2 2 2
  done_op_true hcond

theorem vm_u32_add_overflow_abort (a b : UInt32) (h : a.toNat + b.toNat ≥ 2 ^ 32) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU32, 0, a.toUInt64⟩, ⟨Opcode.ldU32, 0, b.toUInt64⟩, ⟨Opcode.add, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro code; enter_vm
  have ha := u32_val_eq a; have hb := u32_val_eq b
  have hlt64 : a.toUInt64.toNat + b.toUInt64.toNat < 2 ^ 64 := by
    rw [UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]; have := a.toNat_lt; have := b.toNat_lt; omega
  have hsum : (a.toUInt64 + b.toUInt64).toNat = a.toNat + b.toNat := by
    rw [u64_add_no_wrap_toNat _ _ hlt64, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  have hcond : decide (((decide ((a.toUInt64 &&& 0xffffffff) + (b.toUInt64 &&& 0xffffffff) < (a.toUInt64 &&& 0xffffffff)) ||
                         decide ((a.toUInt64 &&& 0xffffffff) + (b.toUInt64 &&& 0xffffffff) > (0xFFFFFFFF : UInt64)))) = true) = true := by
    rw [ha, hb, decide_eq_true_eq]
    simp only [Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hsum]
    right; change 4294967295 < a.toNat + b.toNat; omega
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU32 a.toUInt64] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU32 a.toUInt64, Value.mkU32 b.toUInt64] 2 2 2 2 2 2
  done_op_true hcond

private def wideU128Max : ByteArray := ByteArray.mk (Array.replicate 16 0xFF)
private def wideU128One : ByteArray := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def wideU128Zero : ByteArray := ByteArray.mk (Array.replicate 16 0)
private def wideU256Max : ByteArray := ByteArray.mk (Array.replicate 32 0xFF)
private def wideU256One : ByteArray := ByteArray.mk
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def wideU256Zero : ByteArray := ByteArray.mk (Array.replicate 32 0)

private theorem le64_u128Max_0 : Fast.le64 wideU128Max 0 = MAX_U64 := by
  unfold Fast.le64 wideU128Max
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']; decide
private theorem le64_u128Max_8 : Fast.le64 wideU128Max 8 = MAX_U64 := by
  unfold Fast.le64 wideU128Max
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']; decide
private theorem le64_u128One_0 : Fast.le64 wideU128One 0 = 1 := by
  unfold Fast.le64 wideU128One
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']; decide
private theorem le64_u128One_8 : Fast.le64 wideU128One 8 = 0 := by
  unfold Fast.le64 wideU128One
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']; decide
private theorem le64_u128Zero_0 : Fast.le64 wideU128Zero 0 = 0 := by
  unfold Fast.le64 wideU128Zero
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']; decide
private theorem le64_u128Zero_8 : Fast.le64 wideU128Zero 8 = 0 := by
  unfold Fast.le64 wideU128Zero
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']; decide

private def boxesMaxOne : ByteArray := ByteArray.mk
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,
    1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def boxesOneZero : ByteArray := ByteArray.mk
  #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def hU256Max : Heap := { Heap.empty with boxes := wideU256Max }
private def hU256One : Heap := { Heap.empty with boxes := wideU256One }
private def hMaxOne : Heap := { Heap.empty with boxes := boxesMaxOne }
private def hOneZero : Heap := { Heap.empty with boxes := boxesOneZero }

private theorem pushBox32At_u256Max : Heap.empty.pushBox32At wideU256Max 0 = hU256Max := by
  unfold Heap.pushBox32At hU256Max Heap.empty wideU256Max
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']; congr 1

private theorem pushBox32At_u256One : Heap.empty.pushBox32At wideU256One 0 = hU256One := by
  unfold Heap.pushBox32At hU256One Heap.empty wideU256One
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']; congr 1

private theorem pushBox32At_max_one : hU256Max.pushBox32At wideU256One 0 = hMaxOne := by
  unfold Heap.pushBox32At hU256Max hMaxOne Heap.empty wideU256Max wideU256One boxesMaxOne
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']; congr 1

private theorem pushBox32At_one_zero : hU256One.pushBox32At wideU256Zero 0 = hOneZero := by
  unfold Heap.pushBox32At hU256One hOneZero Heap.empty wideU256One wideU256Zero boxesOneZero
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']; congr 1

private theorem readU256_maxOne_0 : hMaxOne.readU256 0 = ⟨MAX_U64, MAX_U64, MAX_U64, MAX_U64⟩ := by
  unfold Heap.readU256 Fast.le64 hMaxOne boxesMaxOne
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1 <;> decide

private theorem readU256_maxOne_1 : hMaxOne.readU256 1 = ⟨1, 0, 0, 0⟩ := by
  unfold Heap.readU256 Fast.le64 hMaxOne boxesMaxOne
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1 <;> decide

private theorem readU256_oneZero_0 : hOneZero.readU256 0 = ⟨1, 0, 0, 0⟩ := by
  unfold Heap.readU256 Fast.le64 hOneZero boxesOneZero
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1 <;> decide

private theorem readU256_oneZero_1 : hOneZero.readU256 1 = u256Zero := by
  unfold Heap.readU256 Fast.le64 hOneZero boxesOneZero u256Zero
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1 <;> decide

private theorem readU256_one_0 : hU256One.readU256 0 = ⟨1, 0, 0, 0⟩ := by
  unfold Heap.readU256 Fast.le64 hU256One wideU256One
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1 <;> decide

private theorem u128Add_max_one_false : (u128Add MAX_U64 MAX_U64 1 0).ok = false := by decide

theorem vm_u128_add_overflow_abort :
    let wide : Array ByteArray := #[wideU128Max, wideU128One]
    let code : Array Bytecode := #[⟨Opcode.ldU128, 0, 0⟩, ⟨Opcode.ldU128, 0, 1⟩, ⟨Opcode.add, 0, 0⟩]
    (Session.run (mkSessW code wide) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro wide code; enter_vm
  let v1 := Value.mkU128 (Fast.le64 wideU128Max 0) (Fast.le64 wideU128Max 8)
  let v2 := Value.mkU128 (Fast.le64 wideU128One 0) (Fast.le64 wideU128One 8)
  set_st mkSt code wide Heap.empty #[] 0 0 0 0 0 0
  rw [forIn_loop_yield (b' := mkSt code wide Heap.empty #[v1] 1 1 1 1 1 1)]; rotate_left
  · conv => lhs; whnf
    rfl
  rw [forIn_loop_yield (b' := mkSt code wide Heap.empty #[v1, v2] 2 2 2 2 2 2)]; rotate_left
  · conv => lhs; whnf
    rfl
  have h1a : (#[v1, v2][#[v1, v2].size - 2]!).a = MAX_U64 := le64_u128Max_0
  have h1b : (#[v1, v2][#[v1, v2].size - 2]!).b = MAX_U64 := le64_u128Max_8
  have h2a : (#[v1, v2][#[v1, v2].size - 1]!).a = 1 := le64_u128One_0
  have h2b : (#[v1, v2][#[v1, v2].size - 1]!).b = 0 := le64_u128One_8
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      dsimp only [mkSt, mkLoopState]
      rw [h1a, h1b, h2a, h2b, u128Add_max_one_false]; rfl)
    intro _; rfl
  conv => lhs; whnf
  conv => lhs; arg 1; arg 3; arg 1; arg 1; whnf
  dsimp only [mkSt, mkLoopState]
  rw [h1a, h1b, h2a, h2b, u128Add_max_one_false]; rfl

theorem vm_u128_div_zero_abort :
    let wide : Array ByteArray := #[wideU128One, wideU128Zero]
    let code : Array Bytecode := #[⟨Opcode.ldU128, 0, 0⟩, ⟨Opcode.ldU128, 0, 1⟩, ⟨Opcode.div, 0, 0⟩]
    (Session.run (mkSessW code wide) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro wide code; enter_vm
  set_st mkSt code wide Heap.empty #[] 0 0 0 0 0 0
  rw [forIn_loop_yield (b' := mkSt code wide Heap.empty #[Value.mkU128 1 0] 1 1 1 1 1 1)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState]; erw [le64_u128One_0, le64_u128One_8]; rfl
  rw [forIn_loop_yield (b' := mkSt code wide Heap.empty #[Value.mkU128 1 0, Value.mkU128 0 0] 2 2 2 2 2 2)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState]; erw [le64_u128Zero_0, le64_u128Zero_8]; rfl
  done_st

theorem vm_u128_shl_oob_abort (sh : UInt8) (h : sh.toNat ≥ 128) :
    let wide : Array ByteArray := #[wideU128One]
    let code : Array Bytecode :=
      #[⟨Opcode.ldU128, 0, 0⟩, ⟨Opcode.ldU8, 0, sh.toUInt64⟩, ⟨Opcode.shl, 0, 0⟩]
    (Session.run (mkSessW code wide) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro wide code; enter_vm
  have hsh : (sh.toUInt64 &&& 0xff).toNat = sh.toNat := by rw [u8_val_eq, UInt8.toNat_toUInt64]
  have hge : decide ((sh.toUInt64 &&& 0xff).toNat ≥ 128) = true := by rw [hsh]; exact decide_eq_true h
  set_st mkSt code wide Heap.empty #[] 0 0 0 0 0 0
  rw [forIn_loop_yield (b' := mkSt code wide Heap.empty #[Value.mkU128 1 0] 1 1 1 1 1 1)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState]; erw [le64_u128One_0, le64_u128One_8]; rfl
  step_st mkSt code wide Heap.empty #[Value.mkU128 1 0, Value.mkU8 sh.toUInt64] 2 2 2 2 2 2
  done_op_true hge

theorem vm_u256_add_overflow_abort :
    let wide : Array ByteArray := #[wideU256Max, wideU256One]
    let code : Array Bytecode := #[⟨Opcode.ldU256, 0, 0⟩, ⟨Opcode.ldU256, 0, 1⟩, ⟨Opcode.add, 0, 0⟩]
    (Session.run (mkSessW code wide) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro wide code; enter_vm
  set_st mkSt code wide Heap.empty #[] 0 0 0 0 0 0
  rw [forIn_loop_yield (b' := mkSt code wide hU256Max #[Value.mkU256 0] 1 1 1 1 1 1)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState]; erw [pushBox32At_u256Max]; rfl
  rw [forIn_loop_yield (b' := mkSt code wide hMaxOne #[Value.mkU256 0, Value.mkU256 1] 2 2 2 2 2 2)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState]; erw [pushBox32At_max_one]; rfl
  have ha0 : (#[Value.mkU256 0, Value.mkU256 1][#[Value.mkU256 0, Value.mkU256 1].size - 2]!).a = 0 := rfl
  have ha1 : (#[Value.mkU256 0, Value.mkU256 1][#[Value.mkU256 0, Value.mkU256 1].size - 1]!).a = 1 := rfl
  have hok : decide ((!(u256Add
      (hMaxOne.readU256 (#[Value.mkU256 0, Value.mkU256 1][#[Value.mkU256 0, Value.mkU256 1].size - 2]!).a)
      (hMaxOne.readU256 (#[Value.mkU256 0, Value.mkU256 1][#[Value.mkU256 0, Value.mkU256 1].size - 1]!).a)).ok) = true) = true := by
    rw [ha0, ha1, readU256_maxOne_0, readU256_maxOne_1, u256Add_overflow_max]; rfl
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      dsimp only [mkSt, mkLoopState]
      rw [bool_rec_eq_true (hb := hok)]; rfl)
    intro _; rfl
  conv => lhs; whnf
  conv => lhs; arg 1; arg 3; arg 1; arg 1; whnf
  dsimp only [mkSt, mkLoopState]
  rw [bool_rec_eq_true (hb := hok)]; rfl

theorem vm_u256_div_zero_abort :
    let wide : Array ByteArray := #[wideU256One, wideU256Zero]
    let code : Array Bytecode := #[⟨Opcode.ldU256, 0, 0⟩, ⟨Opcode.ldU256, 0, 1⟩, ⟨Opcode.div, 0, 0⟩]
    (Session.run (mkSessW code wide) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 2⟩ := by
  intro wide code; enter_vm
  set_st mkSt code wide Heap.empty #[] 0 0 0 0 0 0
  rw [forIn_loop_yield (b' := mkSt code wide hU256One #[Value.mkU256 0] 1 1 1 1 1 1)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState]; erw [pushBox32At_u256One]; rfl
  rw [forIn_loop_yield (b' := mkSt code wide hOneZero #[Value.mkU256 0, Value.mkU256 1] 2 2 2 2 2 2)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState]; erw [pushBox32At_one_zero]; rfl
  have ha0 : (#[Value.mkU256 0, Value.mkU256 1][#[Value.mkU256 0, Value.mkU256 1].size - 2]!).a = 0 := rfl
  have ha1 : (#[Value.mkU256 0, Value.mkU256 1][#[Value.mkU256 0, Value.mkU256 1].size - 1]!).a = 1 := rfl
  have hok : decide ((!(u256DivMod
      (hOneZero.readU256 (#[Value.mkU256 0, Value.mkU256 1][#[Value.mkU256 0, Value.mkU256 1].size - 2]!).a)
      (hOneZero.readU256 (#[Value.mkU256 0, Value.mkU256 1][#[Value.mkU256 0, Value.mkU256 1].size - 1]!).a)).ok) = true) = true := by
    rw [ha0, ha1, readU256_oneZero_0, readU256_oneZero_1, u256DivMod_zero]; rfl
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      dsimp only [mkSt, mkLoopState]
      rw [bool_rec_eq_true (hb := hok)]; rfl)
    intro _; rfl
  conv => lhs; whnf
  conv => lhs; arg 1; arg 3; arg 1; arg 1; whnf
  dsimp only [mkSt, mkLoopState]
  rw [bool_rec_eq_true (hb := hok)]; rfl

/-- Because a Move shift amount has type `U8` (`0..255`), shifting a `U256` by any `U8` NEVER
triggers a shift-range `ARITHMETIC_ERROR` abort on `Move.Vm.Session.run`. -/
theorem vm_u256_shl_never_aborts (sh : UInt8) :
    let wide : Array ByteArray := #[wideU256One]
    let code : Array Bytecode :=
      #[⟨Opcode.ldU256, 0, 0⟩, ⟨Opcode.ldU8, 0, sh.toUInt64⟩, ⟨Opcode.shl, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code wide) 0 #[] #[]).outcome = .ok #[Value.mkU256 1] := by
  intro wide code; enter_vm
  have hsh : (sh.toUInt64 &&& 0xff).toNat = sh.toNat := by rw [u8_val_eq, UInt8.toNat_toUInt64]
  have hge : decide ((sh.toUInt64 &&& 0xff).toNat ≥ 256) = false := by
    rw [hsh, decide_eq_false_iff_not]; have := sh.toNat_lt; omega
  have hnotok : decide ((!(u256Shl (hU256One.readU256 0) (sh.toUInt64 &&& 0xff).toNat).ok) = true) = false := by
    rw [hsh, u256Shl_range_ok]; simp [sh.toNat_lt]
  let r := u256Shl (hU256One.readU256 0) (sh.toUInt64 &&& 0xff).toNat
  let h2 := (hU256One.allocU256 r.val.w0 r.val.w1 r.val.w2 r.val.w3).heap
  set_st mkSt code wide Heap.empty #[] 0 0 0 0 0 0
  rw [forIn_loop_yield (b' := mkSt code wide hU256One #[Value.mkU256 0] 1 1 1 1 1 1)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState]; erw [pushBox32At_u256One]; rfl
  step_st mkSt code wide hU256One #[Value.mkU256 0, Value.mkU8 sh.toUInt64] 2 2 2 2 2 2
  rw [forIn_loop_yield (b' := mkSt code wide h2 #[Value.mkU256 1] 3 3 1 3 3 3)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_false (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [bool_rec_eq_false (hb := hge)]
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [bool_rec_eq_false (hb := hnotok)]; rfl)
    intro _; conv => lhs; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 1; arg 1; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 2; arg 2; arg 1; arg 2; arg 1; whnf
    erw [bool_rec_eq_false (hb := hge)]
    conv => lhs; arg 1; arg 2; arg 2; arg 1; arg 1; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 2; arg 2; arg 1; arg 2; arg 1; whnf
    erw [bool_rec_eq_false (hb := hnotok)]
    dsimp only [mkSt, mkLoopState]; rfl
  done_st

-- ============================================================================
-- Section 7: Widening & Narrowing Casts (`castU8..castU256`) on `Session.run`
-- ============================================================================

private theorem intToU256_u8_w0 (x : UInt8) :
    (intToU256 Heap.empty (Value.mkU8 x.toUInt64)).w0 = x.toUInt64 := by
  unfold intToU256 Value.mkU8; simp [ValueTag.u8, u8_val_eq]

private theorem cast_u64_u8_ok_eq (x : UInt64) (h : x ≤ 0xFF) :
    Heap.empty.u256ToInt ValueTag.u8 (intToU256 Heap.empty (Value.mkU64 x)) =
      some ⟨Heap.empty, Value.mkU8 x⟩ := by
  unfold Heap.u256ToInt intToU256 Value.mkU64
  simp [ValueTag.u8, ValueTag.u16, ValueTag.u32, ValueTag.u64, h]

private theorem cast_u64_u8_none (x : UInt64) (h : x > 0xFF) :
    Heap.empty.u256ToInt ValueTag.u8 (intToU256 Heap.empty (Value.mkU64 x)) = none := by
  have hle : ¬(x ≤ 0xFF) := by
    rw [UInt64.le_iff_toNat_le]; have := UInt64.lt_iff_toNat_lt.mp h; omega
  unfold Heap.u256ToInt intToU256 Value.mkU64
  simp [ValueTag.u8, ValueTag.u16, ValueTag.u32, ValueTag.u64, hle]

private theorem cast_u64_u16_none (x : UInt64) (h : x > 0xFFFF) :
    Heap.empty.u256ToInt ValueTag.u16 (intToU256 Heap.empty (Value.mkU64 x)) = none := by
  have hle : ¬(x ≤ 0xFFFF) := by
    rw [UInt64.le_iff_toNat_le]; have := UInt64.lt_iff_toNat_lt.mp h; omega
  unfold Heap.u256ToInt intToU256 Value.mkU64
  simp [ValueTag.u8, ValueTag.u16, ValueTag.u32, ValueTag.u64, hle]

private theorem cast_u64_u32_none (x : UInt64) (h : x > 0xFFFFFFFF) :
    Heap.empty.u256ToInt ValueTag.u32 (intToU256 Heap.empty (Value.mkU64 x)) = none := by
  have hle : ¬(x ≤ 0xFFFFFFFF) := by
    rw [UInt64.le_iff_toNat_le]; have := UInt64.lt_iff_toNat_lt.mp h; omega
  unfold Heap.u256ToInt intToU256 Value.mkU64
  simp [ValueTag.u8, ValueTag.u16, ValueTag.u32, ValueTag.u64, hle]

theorem vm_cast_u8_to_u64_widening (x : UInt8) :
    let code : Array Bytecode := #[⟨Opcode.ldU8, 0, x.toUInt64⟩, ⟨Opcode.castU64, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU64 x.toUInt64] := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU8 x.toUInt64] 1 1 1 1 1 1
  rw [forIn_loop_yield (b' := mkSt code #[] Heap.empty #[Value.mkU64 x.toUInt64] 2 2 1 2 2 2)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState]
    conv => lhs; arg 1; arg 2; arg 2; arg 2; arg 2; arg 1; arg 2; whnf
    erw [intToU256_u8_w0 x]; rfl
  done_st

theorem vm_cast_u64_to_u128_widening (x : UInt64) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.castU128, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU128 x 0] := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 x] 1 1 1 1 1 1
  step_st mkSt code #[] Heap.empty #[Value.mkU128 x 0] 2 2 1 2 2 2
  done_st

theorem vm_cast_u64_to_u256_widening (x : UInt64) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.castU256, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU256 0] := by
  intro code; enter_vm
  let h1 := (Heap.empty.allocU256 x 0 0 0).heap
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 x] 1 1 1 1 1 1
  step_st mkSt code #[] h1 #[Value.mkU256 0] 2 2 1 2 2 2
  done_st

theorem vm_cast_u64_to_u8_ok (x : UInt64) (h : x ≤ 0xFF) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.castU8, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome = .ok #[Value.mkU8 x] := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 x] 1 1 1 1 1 1
  rw [forIn_loop_yield (b' := mkSt code #[] Heap.empty #[Value.mkU8 x] 2 2 1 2 2 2)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_false (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [cast_u64_u8_ok_eq x h]; rfl)
    intro _; conv => lhs; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 1; arg 1; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 2; arg 2; arg 1; arg 2; arg 1; whnf
    erw [cast_u64_u8_ok_eq x h]
    dsimp only [mkSt, mkLoopState]; rfl
  done_st

theorem vm_cast_u64_to_u8_overflow_abort (x : UInt64) (h : x > 0xFF) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.castU8, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 1⟩ := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 x] 1 1 1 1 1 1
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [cast_u64_u8_none x h]; rfl)
    intro _; rfl
  conv => lhs; whnf
  conv => lhs; arg 1; arg 3; arg 1; arg 1; whnf
  erw [cast_u64_u8_none x h]; rfl

theorem vm_cast_u64_to_u16_overflow_abort (x : UInt64) (h : x > 0xFFFF) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.castU16, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 1⟩ := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 x] 1 1 1 1 1 1
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [cast_u64_u16_none x h]; rfl)
    intro _; rfl
  conv => lhs; whnf
  conv => lhs; arg 1; arg 3; arg 1; arg 1; whnf
  erw [cast_u64_u16_none x h]; rfl

theorem vm_cast_u64_to_u32_overflow_abort (x : UInt64) (h : x > 0xFFFFFFFF) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.castU32, 0, 0⟩]
    (Session.run (mkSessW code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 1⟩ := by
  intro code; enter_vm
  set_st mkSt code #[] Heap.empty #[] 0 0 0 0 0 0
  step_st mkSt code #[] Heap.empty #[Value.mkU64 x] 1 1 1 1 1 1
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := by
      conv => lhs; whnf; arg 3; arg 1; arg 1; whnf
      erw [cast_u64_u32_none x h]; rfl)
    intro _; rfl
  conv => lhs; whnf
  conv => lhs; arg 1; arg 3; arg 1; arg 1; whnf
  erw [cast_u64_u32_none x h]; rfl

theorem vm_cast_u128_to_u64_overflow_abort :
    let wide : Array ByteArray := #[wideU128Max]
    let code : Array Bytecode := #[⟨Opcode.ldU128, 0, 0⟩, ⟨Opcode.castU64, 0, 0⟩]
    (Session.run (mkSessW code wide) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ARITHMETIC_ERROR, false, 0, some 0, true, 0, 1⟩ := by
  intro wide code; enter_vm
  set_st mkSt code wide Heap.empty #[] 0 0 0 0 0 0
  rw [forIn_loop_yield (b' := mkSt code wide Heap.empty #[Value.mkU128 MAX_U64 MAX_U64] 1 1 1 1 1 1)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState]; erw [le64_u128Max_0, le64_u128Max_8]; rfl
  done_st

end Proofs.Move.VmArithmetic
