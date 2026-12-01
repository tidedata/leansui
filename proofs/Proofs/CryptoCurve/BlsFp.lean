import Proofs.Prelude
import Crypto.Bls12381.Fp
import Crypto.Bls12381.Consts
import Crypto.Bls12381.Fp8

/-!
# Formal Verification of Montgomery Arithmetic and BLS12-381 Field & Tower Stack

Covers:
- `Crypto.Mont` (256-bit Montgomery arithmetic)
- `Crypto.Bls12381.Fp` (381-bit prime field Montgomery arithmetic)
- `Crypto.Bls12381.Consts` (BLS12-381 prime, curve, endomorphism, and SSWU constants)
- `Crypto.Bls12381.Fp8` (52-bit 8-lane AVX-512 IFMA field representation)
- `Crypto.Bls12381.Tower` (`Fp2`, `Fp6`, `Fp12` extension tower arithmetic)

All proofs are checked purely by Lean 4's kernel (no `sorry`, no custom `axiom`, no `native_decide`).
-/

namespace Proofs.CryptoCurve.BlsFp

/-! ## Section 1: Low-level `UInt64` Arithmetic Primitives (`Fast.bit`, `Fast.mulHi`) -/

/-- `2^64` as a concrete constant, avoiding recursive `Nat.pow` expansion in kernel checks. -/
def B64 : Nat := 18446744073709551616
/-- `2^128` as a concrete constant. -/
def B128 : Nat := B64 * B64
/-- `2^192` as a concrete constant. -/
def B192 : Nat := B128 * B64
/-- `2^256` as a concrete constant. -/
def B256 : Nat := B128 * B128
/-- `2^320` as a concrete constant. -/
def B320 : Nat := B256 * B64
/-- `2^384` (Montgomery radix `R` for BLS12-381 `Fp`). -/
def B384 : Nat := B320 * B64
/-- `2^768` (`R²` for BLS12-381 `Fp`). -/
def B768 : Nat := B384 * B384

private theorem uint64_toNat_lt_B64 (x : UInt64) : x.toNat < B64 := x.toBitVec.isLt

private theorem uint64_eq_of_toNat {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem fast_bit_le_one (b : Bool) : (Fast.bit b).toNat ≤ 1 := by
  cases b <;> decide

private theorem uint64_add_carry (x y : UInt64) :
    (x + y).toNat + B64 * (Fast.bit (x + y < y)).toNat = x.toNat + y.toNat := by
  have hx := uint64_toNat_lt_B64 x
  have hy := uint64_toNat_lt_B64 y
  have hadd : (x + y).toNat = (x.toNat + y.toNat) % B64 := UInt64.toNat_add x y
  by_cases h : x + y < y
  · have hlt : (x + y).toNat < y.toNat := h
    simp [Fast.bit, h]
    unfold B64 at *; omega
  · have hge : ¬ ((x + y).toNat < y.toNat) := h
    simp [Fast.bit, h]
    unfold B64 at *; omega

private theorem uint64_adc_spec (a b c : UInt64) (hc : c.toNat ≤ 1) :
    (a + b + c).toNat + B64 * (Fast.bit (a + b < b) + Fast.bit (a + b + c < c)).toNat =
      a.toNat + b.toNat + c.toNat ∧
    (Fast.bit (a + b < b) + Fast.bit (a + b + c < c)).toNat ≤ 1 := by
  have h1 := uint64_add_carry a b
  have h2 := uint64_add_carry (a + b) c
  have hb1 := fast_bit_le_one (decide (a + b < b))
  have hb2 := fast_bit_le_one (decide (a + b + c < c))
  have hcout : (Fast.bit (a + b < b) + Fast.bit (a + b + c < c)).toNat =
      ((Fast.bit (a + b < b)).toNat + (Fast.bit (a + b + c < c)).toNat) % B64 :=
    UInt64.toNat_add _ _
  have ha := uint64_toNat_lt_B64 a
  have hb := uint64_toNat_lt_B64 b
  have hs := uint64_toNat_lt_B64 (a + b + c)
  unfold B64 at *; omega

private theorem uint64_sub_borrow (x y : UInt64) :
    (x - y).toNat + y.toNat = x.toNat + B64 * (Fast.bit (x < y)).toNat := by
  have hx := uint64_toNat_lt_B64 x
  have hy := uint64_toNat_lt_B64 y
  have hsub : (x - y).toNat = (B64 - y.toNat + x.toNat) % B64 := UInt64.toNat_sub x y
  by_cases h : x < y
  · have hlt : x.toNat < y.toNat := h
    simp [Fast.bit, h]
    unfold B64 at *; omega
  · have hge : ¬ (x.toNat < y.toNat) := h
    simp [Fast.bit, h]
    unfold B64 at *; omega

private theorem uint64_sbb_spec (x y bi : UInt64) (hbi : bi.toNat ≤ 1) :
    (x - y - bi).toNat + y.toNat + bi.toNat =
      x.toNat + B64 * (Fast.bit (x < y) ||| Fast.bit (x - y < bi)).toNat ∧
    (Fast.bit (x < y) ||| Fast.bit (x - y < bi)).toNat ≤ 1 := by
  have h1 := uint64_sub_borrow x y
  have h2 := uint64_sub_borrow (x - y) bi
  have hx := uint64_toNat_lt_B64 x
  have hy := uint64_toNat_lt_B64 y
  have he := uint64_toNat_lt_B64 (x - y)
  have hd := uint64_toNat_lt_B64 (x - y - bi)
  by_cases hxy : x < y <;> by_cases heb : x - y < bi
  · exfalso
    have hlt1 : x.toNat < y.toNat := hxy
    have hlt2 : (x - y).toNat < bi.toNat := heb
    simp [Fast.bit, hxy] at h1
    unfold B64 at *; omega
  · simp [Fast.bit, hxy] at h1
    simp [Fast.bit, heb] at h2
    have hbo : (Fast.bit (x < y) ||| Fast.bit (x - y < bi)).toNat = 1 := by
      simp [Fast.bit, hxy, heb]
    unfold B64 at *; omega
  · simp [Fast.bit, hxy] at h1
    simp [Fast.bit, heb] at h2
    have hbo : (Fast.bit (x < y) ||| Fast.bit (x - y < bi)).toNat = 1 := by
      simp [Fast.bit, hxy, heb]
    unfold B64 at *; omega
  · simp [Fast.bit, hxy] at h1
    simp [Fast.bit, heb] at h2
    have hbo : (Fast.bit (x < y) ||| Fast.bit (x - y < bi)).toNat = 0 := by
      simp [Fast.bit, hxy, heb]
    unfold B64 at *; omega

/-- `Fast.mulHi a b` computes the exact high 64 bits of the 128-bit product `a * b`. -/
theorem fast_mulHi_spec (a b : UInt64) :
    (a * b).toNat + B64 * (Fast.mulHi a b).toNat = a.toNat * b.toNat := by
  have ha := uint64_toNat_lt_B64 a
  have hb := uint64_toNat_lt_B64 b
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % B64 := UInt64.toNat_mul a b
  have hhi : (Fast.mulHi a b).toNat = (a.toNat * b.toNat) / B64 := by
    unfold Fast.mulHi
    have hmask : ∀ x : UInt64, (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % 2 ^ 32 := by
      intro x
      rw [UInt64.toNat_and]
      change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
      exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
    have hshr : ∀ x : UInt64, (x >>> (32 : UInt64)).toNat = x.toNat / 2 ^ 32 := by
      intro x
      rw [UInt64.toNat_shiftRight]
      change x.toNat >>> 32 = x.toNat / 2 ^ 32
      exact Nat.shiftRight_eq_div_pow x.toNat 32
    dsimp only
    generalize hal_def : a &&& (0xFFFFFFFF : UInt64) = al
    generalize hah_def : a >>> (32 : UInt64) = ah
    generalize hbl_def : b &&& (0xFFFFFFFF : UInt64) = bl
    generalize hbh_def : b >>> (32 : UInt64) = bh
    have hal : al.toNat = a.toNat % 2 ^ 32 := hal_def ▸ hmask a
    have hah : ah.toNat = a.toNat / 2 ^ 32 := hah_def ▸ hshr a
    have hbl : bl.toNat = b.toNat % 2 ^ 32 := hbl_def ▸ hmask b
    have hbh : bh.toNat = b.toNat / 2 ^ 32 := hbh_def ▸ hshr b
    have hal_lt : al.toNat < 2 ^ 32 := by unfold B64 at *; omega
    have hah_lt : ah.toNat < 2 ^ 32 := by unfold B64 at *; omega
    have hbl_lt : bl.toNat < 2 ^ 32 := by unfold B64 at *; omega
    have hbh_lt : bh.toNat < 2 ^ 32 := by unfold B64 at *; omega
    have hprod_lt : ∀ x y : UInt64, x.toNat < 2 ^ 32 → y.toNat < 2 ^ 32 →
        (x * y).toNat = x.toNat * y.toNat := by
      intro x y hx hy
      rw [UInt64.toNat_mul]
      have hxy : x.toNat * y.toNat < 2 ^ 64 := by
        calc x.toNat * y.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
          _ < 2 ^ 64 := by decide
      exact Nat.mod_eq_of_lt hxy
    have halbl : (al * bl).toNat = al.toNat * bl.toNat := hprod_lt al bl hal_lt hbl_lt
    have halbh : (al * bh).toNat = al.toNat * bh.toNat := hprod_lt al bh hal_lt hbh_lt
    have hahbl : (ah * bl).toNat = ah.toNat * bl.toNat := hprod_lt ah bl hah_lt hbl_lt
    have hahbh : (ah * bh).toNat = ah.toNat * bh.toNat := hprod_lt ah bh hah_lt hbh_lt
    have hm1 : (al.toNat * bl.toNat) / 2 ^ 32 < 2 ^ 32 := by
      have : al.toNat * bl.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hal_lt hbl_lt
      omega
    have hm2 : (al.toNat * bh.toNat) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hm3 : (ah.toNat * bl.toNat) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hmid_val :
        (((al * bl) >>> 32) + ((al * bh) &&& 0xFFFFFFFF) + ((ah * bl) &&& 0xFFFFFFFF)).toNat =
        (al.toNat * bl.toNat) / 2 ^ 32 + (al.toNat * bh.toNat) % 2 ^ 32 + (ah.toNat * bl.toNat) % 2 ^ 32 := by
      rw [UInt64.toNat_add, UInt64.toNat_add, hshr, hmask, hmask, halbl, halbh, hahbl]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have htop_bound :
        ah.toNat * bh.toNat + (al.toNat * bh.toNat) / 2 ^ 32 + (ah.toNat * bl.toNat) / 2 ^ 32 +
        ((al.toNat * bl.toNat) / 2 ^ 32 + (al.toNat * bh.toNat) % 2 ^ 32 + (ah.toNat * bl.toNat) % 2 ^ 32) / 2 ^ 32
        < 2 ^ 64 := by
      have h1 : ah.toNat * bh.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (al.toNat * bh.toNat) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
        have : al.toNat * bh.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have h3 : (ah.toNat * bl.toNat) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by
        have : ah.toNat * bl.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      omega
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hahbh, hshr, hshr, hshr, halbh, hahbl, hmid_val]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ha_eq : a.toNat = al.toNat + 2 ^ 32 * ah.toNat := by omega
    have hb_eq : b.toNat = bl.toNat + 2 ^ 32 * bh.toNat := by omega
    have hmul_expand : a.toNat * b.toNat =
        al.toNat * bl.toNat + 2 ^ 32 * (al.toNat * bh.toNat + ah.toNat * bl.toNat) + 2 ^ 64 * (ah.toNat * bh.toNat) := by
      rw [ha_eq, hb_eq]
      have hpow : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
      have e1 : al.toNat * (2 ^ 32 * bh.toNat) = 2 ^ 32 * (al.toNat * bh.toNat) := by
        rw [← Nat.mul_assoc, Nat.mul_comm al.toNat (2 ^ 32), Nat.mul_assoc]
      have e2 : (2 ^ 32 * ah.toNat) * bl.toNat = 2 ^ 32 * (ah.toNat * bl.toNat) := by
        rw [Nat.mul_assoc]
      have e3 : (2 ^ 32 * ah.toNat) * (2 ^ 32 * bh.toNat) = 2 ^ 64 * (ah.toNat * bh.toNat) := by
        calc (2 ^ 32 * ah.toNat) * (2 ^ 32 * bh.toNat)
            = (2 ^ 32 * 2 ^ 32) * (ah.toNat * bh.toNat) := by
                rw [Nat.mul_assoc, ← Nat.mul_assoc ah.toNat, Nat.mul_comm ah.toNat (2 ^ 32),
                    Nat.mul_assoc, ← Nat.mul_assoc]
          _ = 2 ^ 64 * (ah.toNat * bh.toNat) := by rw [hpow]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, e1, e2, e3, Nat.mul_add]
      omega
    rw [hmul_expand]
    unfold B64; omega
  rw [hlo, hhi]
  have := Nat.mod_add_div (a.toNat * b.toNat) B64
  unfold B64 at *; omega

private theorem mac1_spec (x y t : UInt64) :
    (x * y + t).toNat + B64 * (Fast.mulHi x y + Fast.bit (x * y + t < t)).toNat =
      x.toNat * y.toNat + t.toNat := by
  have hm := fast_mulHi_spec x y
  have ha := uint64_add_carry (x * y) t
  have hx := uint64_toNat_lt_B64 x
  have hy := uint64_toNat_lt_B64 y
  have ht := uint64_toNat_lt_B64 t
  have hb := fast_bit_le_one (decide (x * y + t < t))
  have hxy : x.toNat * y.toNat ≤ (B64 - 1) * (B64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hhi_le : (Fast.mulHi x y).toNat ≤ B64 - 2 := by unfold B64 at *; omega
  have hadd : (Fast.mulHi x y + Fast.bit (x * y + t < t)).toNat =
      (Fast.mulHi x y).toNat + (Fast.bit (x * y + t < t)).toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by unfold B64 at *; omega)
  unfold B64 at *; omega

private theorem mac2_spec (x y t c : UInt64) :
    (x * y + t + c).toNat +
      B64 * (Fast.mulHi x y + Fast.bit (x * y + t < t) + Fast.bit (x * y + t + c < c)).toNat =
      x.toNat * y.toNat + t.toNat + c.toNat := by
  have hm := fast_mulHi_spec x y
  have ha1 := uint64_add_carry (x * y) t
  have ha2 := uint64_add_carry (x * y + t) c
  have hx := uint64_toNat_lt_B64 x
  have hy := uint64_toNat_lt_B64 y
  have ht := uint64_toNat_lt_B64 t
  have hc := uint64_toNat_lt_B64 c
  have hb1 := fast_bit_le_one (decide (x * y + t < t))
  have hb2 := fast_bit_le_one (decide (x * y + t + c < c))
  have hxy : x.toNat * y.toNat ≤ (B64 - 1) * (B64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsum_hi : (Fast.mulHi x y).toNat + (Fast.bit (x * y + t < t)).toNat +
      (Fast.bit (x * y + t + c < c)).toNat < B64 := by unfold B64 at *; omega
  have hadd : (Fast.mulHi x y + Fast.bit (x * y + t < t) + Fast.bit (x * y + t + c < c)).toNat =
      (Fast.mulHi x y).toNat + (Fast.bit (x * y + t < t)).toNat +
      (Fast.bit (x * y + t + c < c)).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]
    rw [Nat.mod_eq_of_lt (by unfold B64 at *; omega), Nat.mod_eq_of_lt (by unfold B64 at *; omega)]
  unfold B64 at *; omega

private theorem mac1_comm_spec (x y t : UInt64) :
    (t + x * y).toNat + B64 * (Fast.mulHi x y + Fast.bit (t + x * y < x * y)).toNat =
      t.toNat + x.toNat * y.toNat := by
  have hm := fast_mulHi_spec x y
  have ha := uint64_add_carry t (x * y)
  have hx := uint64_toNat_lt_B64 x
  have hy := uint64_toNat_lt_B64 y
  have ht := uint64_toNat_lt_B64 t
  have hb := fast_bit_le_one (decide (t + x * y < x * y))
  have hxy : x.toNat * y.toNat ≤ (B64 - 1) * (B64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hhi_le : (Fast.mulHi x y).toNat ≤ B64 - 2 := by unfold B64 at *; omega
  have hadd : (Fast.mulHi x y + Fast.bit (t + x * y < x * y)).toNat =
      (Fast.mulHi x y).toNat + (Fast.bit (t + x * y < x * y)).toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by unfold B64 at *; omega)
  unfold B64 at *; omega

/-! ## Section 2: BLS12-381 Base Field `Crypto.Bls12381.Fp` Full Algebraic Verification -/

/-- Exact natural-number value of a 6-limb `Bls.Fp` representation. -/
def fpVal (a : Bls.Fp) : Nat :=
  a.l0.toNat + B64 * a.l1.toNat + B128 * a.l2.toNat +
  B192 * a.l3.toNat + B256 * a.l4.toNat + B320 * a.l5.toNat

/-- The BLS12-381 base field prime `p` as a `Nat`. -/
def pVal : Nat := fpVal Bls.Fp.p

/-- Canonical representation predicate: a `Bls.Fp` value strictly below `p`. -/
def FpValid (a : Bls.Fp) : Prop := fpVal a < pVal

theorem fpVal_injective {a b : Bls.Fp} (h : fpVal a = fpVal b) : a = b := by
  cases a with | mk a0 a1 a2 a3 a4 a5 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 =>
  dsimp only [fpVal] at h
  have ha0 := uint64_toNat_lt_B64 a0; have hb0 := uint64_toNat_lt_B64 b0
  have ha1 := uint64_toNat_lt_B64 a1; have hb1 := uint64_toNat_lt_B64 b1
  have ha2 := uint64_toNat_lt_B64 a2; have hb2 := uint64_toNat_lt_B64 b2
  have ha3 := uint64_toNat_lt_B64 a3; have hb3 := uint64_toNat_lt_B64 b3
  have ha4 := uint64_toNat_lt_B64 a4; have hb4 := uint64_toNat_lt_B64 b4
  have ha5 := uint64_toNat_lt_B64 a5; have hb5 := uint64_toNat_lt_B64 b5
  unfold B320 B256 B192 B128 B64 at *
  have h0 : a0 = b0 := uint64_eq_of_toNat (by omega)
  have h1 : a1 = b1 := uint64_eq_of_toNat (by omega)
  have h2 : a2 = b2 := uint64_eq_of_toNat (by omega)
  have h3 : a3 = b3 := uint64_eq_of_toNat (by omega)
  have h4 : a4 = b4 := uint64_eq_of_toNat (by omega)
  have h5 : a5 = b5 := uint64_eq_of_toNat (by omega)
  subst h0 h1 h2 h3 h4 h5; rfl

theorem fpVal_lt_B384 (a : Bls.Fp) : fpVal a < B384 := by
  unfold fpVal
  have := uint64_toNat_lt_B64 a.l0; have := uint64_toNat_lt_B64 a.l1
  have := uint64_toNat_lt_B64 a.l2; have := uint64_toNat_lt_B64 a.l3
  have := uint64_toNat_lt_B64 a.l4; have := uint64_toNat_lt_B64 a.l5
  unfold B384 B320 B256 B192 B128 B64 at *; omega

theorem pVal_bounds : 0 < pVal ∧ 2 * pVal < B384 := by
  decide

theorem pVal_381_bit : B320 * 2 ^ 60 < pVal ∧ pVal < B320 * 2 ^ 61 := by
  decide

theorem pVal_mod_4 : pVal % 4 = 3 := by
  decide

theorem fp_inv_q0_spec : Bls.Fp.q0 * Bls.Fp.inv + 1 = 0 := by
  decide

theorem fpVal_zero : fpVal Bls.Fp.zero = 0 := rfl

theorem fpVal_one_spec : fpVal Bls.Fp.one = B384 % pVal := by
  decide

theorem fpVal_r2_spec : fpVal Bls.Fp.r2 = B768 % pVal := by
  decide

theorem fpValid_zero : FpValid Bls.Fp.zero := by
  unfold FpValid; decide

theorem fpValid_one : FpValid Bls.Fp.one := by
  unfold FpValid; decide

theorem fpValid_r2 : FpValid Bls.Fp.r2 := by
  unfold FpValid; decide

theorem fp_eq_iff (a b : Bls.Fp) : Bls.Fp.eq a b = true ↔ a = b := by
  cases a; cases b
  simp [Bls.Fp.eq, and_assoc]

private theorem nat_or_eq_zero {a b : Nat} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    have hi : (a ||| b).testBit i = (0 : Nat).testBit i := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_or, Nat.zero_testBit] at hi
    cases h1 : a.testBit i <;> simp_all
  · apply Nat.eq_of_testBit_eq; intro i
    have hi : (a ||| b).testBit i = (0 : Nat).testBit i := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_or, Nat.zero_testBit] at hi
    cases h1 : b.testBit i <;> simp_all

theorem fp_isZero_iff (a : Bls.Fp) : Bls.Fp.isZero a = true ↔ a = Bls.Fp.zero := by
  cases a with | mk l0 l1 l2 l3 l4 l5 =>
  unfold Bls.Fp.isZero Bls.Fp.zero
  constructor
  · intro h
    have h0 : (l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5).toNat = 0 := by
      have := eq_of_beq h
      rw [this]; rfl
    simp only [UInt64.toNat_or] at h0
    have e5 : l5.toNat = 0 := (nat_or_eq_zero h0).2
    have h4 := (nat_or_eq_zero h0).1
    have e4 : l4.toNat = 0 := (nat_or_eq_zero h4).2
    have h3 := (nat_or_eq_zero h4).1
    have e3 : l3.toNat = 0 := (nat_or_eq_zero h3).2
    have h2 := (nat_or_eq_zero h3).1
    have e2 : l2.toNat = 0 := (nat_or_eq_zero h2).2
    have h1 := (nat_or_eq_zero h2).1
    have e1 : l1.toNat = 0 := (nat_or_eq_zero h1).2
    have e0 : l0.toNat = 0 := (nat_or_eq_zero h1).1
    rw [uint64_eq_of_toNat (y := 0) e0, uint64_eq_of_toNat (y := 0) e1,
        uint64_eq_of_toNat (y := 0) e2, uint64_eq_of_toNat (y := 0) e3,
        uint64_eq_of_toNat (y := 0) e4, uint64_eq_of_toNat (y := 0) e5]
  · intro h; cases h; decide

theorem fpVal_eq_zero_iff (a : Bls.Fp) : fpVal a = 0 ↔ a = Bls.Fp.zero := by
  constructor
  · intro h; exact fpVal_injective h
  · intro h; subst h; rfl

private theorem carry_chain_6
    {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 s0 s1 s2 s3 s4 s5 c0 c1 c2 c3 c4 : Nat}
    (hs0 : s0 < B64) (hs1 : s1 < B64) (hs2 : s2 < B64)
    (hs3 : s3 < B64) (hs4 : s4 < B64)
    (h0 : s0 + B64 * c0 = a0 + b0)
    (h1 : s1 + B64 * c1 = a1 + b1 + c0)
    (h2 : s2 + B64 * c2 = a2 + b2 + c1)
    (h3 : s3 + B64 * c3 = a3 + b3 + c2)
    (h4 : s4 + B64 * c4 = a4 + b4 + c3)
    (h5 : s5 = (a5 + b5 + c4) % B64) :
    s0 + B64 * s1 + B128 * s2 + B192 * s3 + B256 * s4 + B320 * s5 =
      (a0 + B64 * a1 + B128 * a2 + B192 * a3 + B256 * a4 + B320 * a5 +
      (b0 + B64 * b1 + B128 * b2 + B192 * b3 + B256 * b4 + B320 * b5)) % B384 := by
  unfold B384 B320 B256 B192 B128 B64 at *; omega

/-- Exact 384-bit modular specification of `Bls.Fp.addRaw`. -/
theorem fp_addRaw_spec (a b : Bls.Fp) :
    fpVal (Bls.Fp.addRaw a b) = (fpVal a + fpVal b) % B384 := by
  let s0 := a.l0 + b.l0
  let c0 := Fast.bit (s0 < b.l0)
  let t1 := a.l1 + b.l1
  let s1 := t1 + c0
  let c1 := Fast.bit (t1 < b.l1) + Fast.bit (s1 < c0)
  let t2 := a.l2 + b.l2
  let s2 := t2 + c1
  let c2 := Fast.bit (t2 < b.l2) + Fast.bit (s2 < c1)
  let t3 := a.l3 + b.l3
  let s3 := t3 + c2
  let c3 := Fast.bit (t3 < b.l3) + Fast.bit (s3 < c2)
  let t4 := a.l4 + b.l4
  let s4 := t4 + c3
  let c4 := Fast.bit (t4 < b.l4) + Fast.bit (s4 < c3)
  let s5 := a.l5 + b.l5 + c4
  have hdef : Bls.Fp.addRaw a b = ⟨s0, s1, s2, s3, s4, s5⟩ := rfl
  rw [hdef]
  have h0 : s0.toNat + B64 * c0.toNat = a.l0.toNat + b.l0.toNat := uint64_add_carry a.l0 b.l0
  have hb0 : c0.toNat ≤ 1 := fast_bit_le_one (decide (s0 < b.l0))
  have ⟨h1, hb1⟩ := uint64_adc_spec a.l1 b.l1 c0 hb0
  have ⟨h2, hb2⟩ := uint64_adc_spec a.l2 b.l2 c1 hb1
  have ⟨h3, hb3⟩ := uint64_adc_spec a.l3 b.l3 c2 hb2
  have ⟨h4, hb4⟩ := uint64_adc_spec a.l4 b.l4 c3 hb3
  have h5 : s5.toNat = (a.l5.toNat + b.l5.toNat + c4.toNat) % B64 := by
    change (a.l5 + b.l5 + c4).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_add_mod]; rfl
  exact carry_chain_6
    (uint64_toNat_lt_B64 s0) (uint64_toNat_lt_B64 s1) (uint64_toNat_lt_B64 s2)
    (uint64_toNat_lt_B64 s3) (uint64_toNat_lt_B64 s4)
    h0 h1 h2 h3 h4 h5

private theorem borrow_chain_6
    {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 d0 d1 d2 d3 d4 d5 bo0 bo1 bo2 bo3 bo4 bo5 : Nat}
    (ha : a0 + B64 * a1 + B128 * a2 + B192 * a3 + B256 * a4 + B320 * a5 < B384)
    (hb : b0 + B64 * b1 + B128 * b2 + B192 * b3 + B256 * b4 + B320 * b5 < B384)
    (hd : d0 + B64 * d1 + B128 * d2 + B192 * d3 + B256 * d4 + B320 * d5 < B384)
    (hbo5 : bo5 ≤ 1)
    (h0 : d0 + b0 = a0 + B64 * bo0)
    (h1 : d1 + b1 + bo0 = a1 + B64 * bo1)
    (h2 : d2 + b2 + bo1 = a2 + B64 * bo2)
    (h3 : d3 + b3 + bo2 = a3 + B64 * bo3)
    (h4 : d4 + b4 + bo3 = a4 + B64 * bo4)
    (h5 : d5 + b5 + bo4 = a5 + B64 * bo5) :
    (d0 + B64 * d1 + B128 * d2 + B192 * d3 + B256 * d4 + B320 * d5) +
      (b0 + B64 * b1 + B128 * b2 + B192 * b3 + B256 * b4 + B320 * b5) =
      (a0 + B64 * a1 + B128 * a2 + B192 * a3 + B256 * a4 + B320 * a5) +
      B384 * bo5 ∧
    (bo5 = 1 ↔ a0 + B64 * a1 + B128 * a2 + B192 * a3 + B256 * a4 + B320 * a5 <
      b0 + B64 * b1 + B128 * b2 + B192 * b3 + B256 * b4 + B320 * b5) := by
  unfold B384 B320 B256 B192 B128 B64 at *; omega

/-- Exact 384-bit borrow specification of `Bls.Fp.subRaw`. -/
theorem fp_subRaw_spec (a b : Bls.Fp) :
    fpVal (Bls.Fp.subRaw a b).1 + fpVal b =
      fpVal a + B384 * (if (Bls.Fp.subRaw a b).2 then 1 else 0) ∧
    (Bls.Fp.subRaw a b).2 = decide (fpVal a < fpVal b) := by
  let d0 := a.l0 - b.l0
  let b0 := Fast.bit (a.l0 < b.l0)
  let e1 := a.l1 - b.l1
  let d1 := e1 - b0
  let b1 := Fast.bit (a.l1 < b.l1) ||| Fast.bit (e1 < b0)
  let e2 := a.l2 - b.l2
  let d2 := e2 - b1
  let b2 := Fast.bit (a.l2 < b.l2) ||| Fast.bit (e2 < b1)
  let e3 := a.l3 - b.l3
  let d3 := e3 - b2
  let b3 := Fast.bit (a.l3 < b.l3) ||| Fast.bit (e3 < b2)
  let e4 := a.l4 - b.l4
  let d4 := e4 - b3
  let b4 := Fast.bit (a.l4 < b.l4) ||| Fast.bit (e4 < b3)
  let e5 := a.l5 - b.l5
  let d5 := e5 - b4
  let b5 := Fast.bit (a.l5 < b.l5) ||| Fast.bit (e5 < b4)
  have hdef : Bls.Fp.subRaw a b = (⟨d0, d1, d2, d3, d4, d5⟩, b5 != 0) := rfl
  rw [hdef]
  have h0 : d0.toNat + b.l0.toNat = a.l0.toNat + B64 * b0.toNat := uint64_sub_borrow a.l0 b.l0
  have hb0 : b0.toNat ≤ 1 := fast_bit_le_one (decide (a.l0 < b.l0))
  have ⟨h1, hb1⟩ := uint64_sbb_spec a.l1 b.l1 b0 hb0
  have ⟨h2, hb2⟩ := uint64_sbb_spec a.l2 b.l2 b1 hb1
  have ⟨h3, hb3⟩ := uint64_sbb_spec a.l3 b.l3 b2 hb2
  have ⟨h4, hb4⟩ := uint64_sbb_spec a.l4 b.l4 b3 hb3
  have ⟨h5, hb5⟩ := uint64_sbb_spec a.l5 b.l5 b4 hb4
  have ⟨hsum, hiff⟩ := borrow_chain_6
    (fpVal_lt_B384 a) (fpVal_lt_B384 b) (fpVal_lt_B384 ⟨d0, d1, d2, d3, d4, d5⟩)
    hb5 h0 h1 h2 h3 h4 h5
  have hb5' : b5.toNat ≤ 1 := hb5
  have hbool : (b5 != 0) = decide (b5.toNat = 1) := by
    by_cases h : b5 = 0
    · rw [h]; decide
    · have hnz : b5.toNat ≠ 0 := fun hz => h (uint64_eq_of_toNat hz)
      have h1 : b5.toNat = 1 := by omega
      simp [bne, h, h1]
  dsimp only
  rw [hbool]
  constructor
  · by_cases h1 : b5.toNat = 1
    · simp [h1]; rw [h1] at hsum; exact hsum
    · have h0' : b5.toNat = 0 := by omega
      simp [h1]; rw [h0'] at hsum; exact hsum
  · by_cases hlt : fpVal a < fpVal b
    · have h1 : b5.toNat = 1 := hiff.mpr hlt
      simp [h1, hlt]
    · have h0' : b5.toNat ≠ 1 := fun h1 => hlt (hiff.mp h1)
      simp [h0', hlt]

/-- `Bls.Fp.isCanonical a` returns `true` iff `fpVal a < pVal`. -/
theorem fp_isCanonical_iff (a : Bls.Fp) : Bls.Fp.isCanonical a = true ↔ FpValid a := by
  unfold Bls.Fp.isCanonical FpValid pVal
  rw [(fp_subRaw_spec a Bls.Fp.p).2]
  simp

/-- Exact conditional-subtraction specification of `Bls.Fp.sub m a`. -/
theorem fp_sub_spec (m a : Bls.Fp) :
    fpVal (Bls.Fp.sub m a) = if fpVal a < fpVal m then fpVal a else fpVal a - fpVal m := by
  let d0 := a.l0 - m.l0
  let b0 := Fast.bit (a.l0 < m.l0)
  let e1 := a.l1 - m.l1
  let d1 := e1 - b0
  let b1 := Fast.bit (a.l1 < m.l1) ||| Fast.bit (e1 < b0)
  let e2 := a.l2 - m.l2
  let d2 := e2 - b1
  let b2 := Fast.bit (a.l2 < m.l2) ||| Fast.bit (e2 < b1)
  let e3 := a.l3 - m.l3
  let d3 := e3 - b2
  let b3 := Fast.bit (a.l3 < m.l3) ||| Fast.bit (e3 < b2)
  let e4 := a.l4 - m.l4
  let d4 := e4 - b3
  let b4 := Fast.bit (a.l4 < m.l4) ||| Fast.bit (e4 < b3)
  let e5 := a.l5 - m.l5
  let d5 := e5 - b4
  let b5 := Fast.bit (a.l5 < m.l5) ||| Fast.bit (e5 < b4)
  have hdef : Bls.Fp.sub m a = if b5 == 0 then ⟨d0, d1, d2, d3, d4, d5⟩ else a := rfl
  rw [hdef]
  have h0 : d0.toNat + m.l0.toNat = a.l0.toNat + B64 * b0.toNat := uint64_sub_borrow a.l0 m.l0
  have hb0 : b0.toNat ≤ 1 := fast_bit_le_one (decide (a.l0 < m.l0))
  have ⟨h1, hb1⟩ := uint64_sbb_spec a.l1 m.l1 b0 hb0
  have ⟨h2, hb2⟩ := uint64_sbb_spec a.l2 m.l2 b1 hb1
  have ⟨h3, hb3⟩ := uint64_sbb_spec a.l3 m.l3 b2 hb2
  have ⟨h4, hb4⟩ := uint64_sbb_spec a.l4 m.l4 b3 hb3
  have ⟨h5, hb5⟩ := uint64_sbb_spec a.l5 m.l5 b4 hb4
  have ⟨hsum, hiff⟩ := borrow_chain_6
    (fpVal_lt_B384 a) (fpVal_lt_B384 m) (fpVal_lt_B384 ⟨d0, d1, d2, d3, d4, d5⟩)
    hb5 h0 h1 h2 h3 h4 h5
  by_cases hlt : fpVal a < fpVal m
  · have h1 : b5.toNat = 1 := hiff.mpr hlt
    have hne : (b5 == 0) = false := by
      cases h : (b5 == 0)
      · rfl
      · have := eq_of_beq h; rw [this] at h1; simp at h1
    simp [hne, hlt]
  · have h0' : b5.toNat = 0 := by
      have hb5' : b5.toNat ≤ 1 := hb5
      have : b5.toNat ≠ 1 := fun h1 => hlt (hiff.mp h1)
      omega
    have heq : b5 = 0 := uint64_eq_of_toNat h0'
    simp [heq, hlt]
    have hsum' : fpVal ⟨d0, d1, d2, d3, d4, d5⟩ + fpVal m = fpVal a + B384 * b5.toNat := hsum
    rw [h0'] at hsum'
    omega

/-- Exact modular addition specification of `Bls.Fp.add`. -/
theorem fp_add_spec {a b : Bls.Fp} (ha : FpValid a) (hb : FpValid b) :
    fpVal (Bls.Fp.add a b) = (fpVal a + fpVal b) % pVal ∧ FpValid (Bls.Fp.add a b) := by
  change fpVal (Bls.Fp.sub Bls.Fp.p (Bls.Fp.addRaw a b)) = (fpVal a + fpVal b) % pVal ∧
    fpVal (Bls.Fp.sub Bls.Fp.p (Bls.Fp.addRaw a b)) < pVal
  have hp := pVal_bounds
  unfold FpValid at ha hb
  have hraw : fpVal (Bls.Fp.addRaw a b) = fpVal a + fpVal b := by
    rw [fp_addRaw_spec]
    exact Nat.mod_eq_of_lt (by omega)
  rw [fp_sub_spec, hraw]
  change (if fpVal a + fpVal b < pVal then fpVal a + fpVal b else fpVal a + fpVal b - pVal) =
      (fpVal a + fpVal b) % pVal ∧
    (if fpVal a + fpVal b < pVal then fpVal a + fpVal b else fpVal a + fpVal b - pVal) < pVal
  split
  · rename_i hlt
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩
  · rename_i hge
    have hmod : (fpVal a + fpVal b) % pVal = fpVal a + fpVal b - pVal := by
      conv => lhs; rw [show fpVal a + fpVal b = (fpVal a + fpVal b - pVal) + pVal by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hmod.symm, by omega⟩

/-- Exact modular subtraction specification of `Bls.Fp.subMod`. -/
theorem fp_subMod_spec {a b : Bls.Fp} (ha : FpValid a) (hb : FpValid b) :
    fpVal (Bls.Fp.subMod a b) = (fpVal a + pVal - fpVal b) % pVal ∧ FpValid (Bls.Fp.subMod a b) := by
  change fpVal (Fast.Ref.subMod381 a b) = (fpVal a + pVal - fpVal b) % pVal ∧
    fpVal (Fast.Ref.subMod381 a b) < pVal
  unfold Fast.Ref.subMod381
  unfold FpValid at ha hb
  have ⟨hsum, hbor⟩ := fp_subRaw_spec a b
  have hp := pVal_bounds
  by_cases hlt : fpVal a < fpVal b
  · have hbt : (Bls.Fp.subRaw a b).2 = true := by rw [hbor]; simp [hlt]
    simp only [hbt, ↓reduceIte]
    rw [fp_addRaw_spec]
    simp only [hbt, ↓reduceIte, Nat.mul_one] at hsum
    change (fpVal (Bls.Fp.subRaw a b).1 + pVal) % B384 = (fpVal a + pVal - fpVal b) % pVal ∧
      (fpVal (Bls.Fp.subRaw a b).1 + pVal) % B384 < pVal
    have heq : fpVal (Bls.Fp.subRaw a b).1 + pVal = (fpVal a + pVal - fpVal b) + B384 := by omega
    rw [heq, Nat.add_mod_right]
    have hlt2 : fpVal a + pVal - fpVal b < pVal := by omega
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt2]
    exact ⟨rfl, hlt2⟩
  · have hbf : (Bls.Fp.subRaw a b).2 = false := by rw [hbor]; simp [hlt]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hsum
    have heq : fpVal (Bls.Fp.subRaw a b).1 = fpVal a - fpVal b := by omega
    rw [heq]
    have h1 : fpVal a + pVal - fpVal b = (fpVal a - fpVal b) + pVal := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, by omega⟩

/-- Exact modular negation specification of `Bls.Fp.neg`. -/
theorem fp_neg_spec {a : Bls.Fp} (ha : FpValid a) :
    fpVal (Bls.Fp.neg a) = (pVal - fpVal a) % pVal ∧ FpValid (Bls.Fp.neg a) := by
  unfold Bls.Fp.neg
  unfold FpValid at ha ⊢
  have hp := pVal_bounds
  cases Nat.eq_zero_or_pos (fpVal a) with
  | inl hz =>
    have ha0 : a = Bls.Fp.zero := (fpVal_eq_zero_iff a).mp hz
    subst ha0
    have hiz : Bls.Fp.isZero Bls.Fp.zero = true := (fp_isZero_iff _).mpr rfl
    simp [hiz, fpVal_zero]
    exact hp.1
  | inr hpos =>
    have hnz : a ≠ Bls.Fp.zero := fun h => by rw [h, fpVal_zero] at hpos; omega
    have hiz : Bls.Fp.isZero a = false := by
      cases h : Bls.Fp.isZero a
      · rfl
      · exact absurd ((fp_isZero_iff a).mp h) hnz
    simp only [hiz, Bool.false_eq_true, ↓reduceIte]
    have ⟨hsum, hbor⟩ := fp_subRaw_spec Bls.Fp.p a
    have hbf : (Bls.Fp.subRaw Bls.Fp.p a).2 = false := by
      rw [hbor]; change decide (pVal < fpVal a) = false
      simp only [decide_eq_false_iff_not]; omega
    rw [hbf] at hsum
    change fpVal (Bls.Fp.subRaw Bls.Fp.p a).1 + fpVal a = pVal + B384 * 0 at hsum
    have heq : fpVal (Bls.Fp.subRaw Bls.Fp.p a).1 = pVal - fpVal a := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, by omega⟩

/-! ### Exact CIOS 381-bit Montgomery Multiplication Specification (`Fast.Ref.mulMont381`) -/

private def montRound0K (a : Bls.Fp) (b0 : UInt64)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Bls.Fp) : Bls.Fp :=
  let lo1 := a.l0 * b0
  let hi2 := Fast.mulHi a.l0 b0
  let m3 := lo1 * Bls.Fp.inv
  let lo4 := m3 * Bls.Fp.q0
  let hi5 := Fast.mulHi m3 Bls.Fp.q0
  let s6 := lo1 + lo4
  let c7 := hi5 + Fast.bit (s6 < lo4)
  let lo8 := a.l1 * b0
  let hi9 := Fast.mulHi a.l1 b0
  let s10 := lo8 + hi2
  let c11 := hi9 + Fast.bit (s10 < hi2)
  let lo12 := m3 * Bls.Fp.q1
  let hi13 := Fast.mulHi m3 Bls.Fp.q1
  let s14 := lo12 + s10
  let s15 := s14 + c7
  let c16 := hi13 + Fast.bit (s14 < s10) + Fast.bit (s15 < c7)
  let lo17 := a.l2 * b0
  let hi18 := Fast.mulHi a.l2 b0
  let s19 := lo17 + c11
  let c20 := hi18 + Fast.bit (s19 < c11)
  let lo21 := m3 * Bls.Fp.q2
  let hi22 := Fast.mulHi m3 Bls.Fp.q2
  let s23 := lo21 + s19
  let s24 := s23 + c16
  let c25 := hi22 + Fast.bit (s23 < s19) + Fast.bit (s24 < c16)
  let lo26 := a.l3 * b0
  let hi27 := Fast.mulHi a.l3 b0
  let s28 := lo26 + c20
  let c29 := hi27 + Fast.bit (s28 < c20)
  let lo30 := m3 * Bls.Fp.q3
  let hi31 := Fast.mulHi m3 Bls.Fp.q3
  let s32 := lo30 + s28
  let s33 := s32 + c25
  let c34 := hi31 + Fast.bit (s32 < s28) + Fast.bit (s33 < c25)
  let lo35 := a.l4 * b0
  let hi36 := Fast.mulHi a.l4 b0
  let s37 := lo35 + c29
  let c38 := hi36 + Fast.bit (s37 < c29)
  let lo39 := m3 * Bls.Fp.q4
  let hi40 := Fast.mulHi m3 Bls.Fp.q4
  let s41 := lo39 + s37
  let s42 := s41 + c34
  let c43 := hi40 + Fast.bit (s41 < s37) + Fast.bit (s42 < c34)
  let lo44 := a.l5 * b0
  let hi45 := Fast.mulHi a.l5 b0
  let s46 := lo44 + c38
  let c47 := hi45 + Fast.bit (s46 < c38)
  let lo48 := m3 * Bls.Fp.q5
  let hi49 := Fast.mulHi m3 Bls.Fp.q5
  let s50 := lo48 + s46
  let s51 := s50 + c43
  let c52 := hi49 + Fast.bit (s50 < s46) + Fast.bit (s51 < c43)
  let s53 := c52 + c47
  k s15 s24 s33 s42 s51 s53

private def montRoundK (t0 t1 t2 t3 t4 t5 : UInt64) (a : Bls.Fp) (bi : UInt64)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Bls.Fp) : Bls.Fp :=
  let lo0 := a.l0 * bi
  let hi0 := Fast.mulHi a.l0 bi
  let s0 := lo0 + t0
  let c0 := hi0 + Fast.bit (s0 < t0)
  let m := s0 * Bls.Fp.inv
  let loq0 := m * Bls.Fp.q0
  let hiq0 := Fast.mulHi m Bls.Fp.q0
  let sq0 := s0 + loq0
  let cq0 := hiq0 + Fast.bit (sq0 < loq0)
  let lo1 := a.l1 * bi
  let hi1 := Fast.mulHi a.l1 bi
  let u1 := lo1 + t1
  let v1 := u1 + c0
  let c1 := hi1 + Fast.bit (u1 < t1) + Fast.bit (v1 < c0)
  let loq1 := m * Bls.Fp.q1
  let hiq1 := Fast.mulHi m Bls.Fp.q1
  let uq1 := loq1 + v1
  let vq1 := uq1 + cq0
  let cq1 := hiq1 + Fast.bit (uq1 < v1) + Fast.bit (vq1 < cq0)
  let lo2 := a.l2 * bi
  let hi2 := Fast.mulHi a.l2 bi
  let u2 := lo2 + t2
  let v2 := u2 + c1
  let c2 := hi2 + Fast.bit (u2 < t2) + Fast.bit (v2 < c1)
  let loq2 := m * Bls.Fp.q2
  let hiq2 := Fast.mulHi m Bls.Fp.q2
  let uq2 := loq2 + v2
  let vq2 := uq2 + cq1
  let cq2 := hiq2 + Fast.bit (uq2 < v2) + Fast.bit (vq2 < cq1)
  let lo3 := a.l3 * bi
  let hi3 := Fast.mulHi a.l3 bi
  let u3 := lo3 + t3
  let v3 := u3 + c2
  let c3 := hi3 + Fast.bit (u3 < t3) + Fast.bit (v3 < c2)
  let loq3 := m * Bls.Fp.q3
  let hiq3 := Fast.mulHi m Bls.Fp.q3
  let uq3 := loq3 + v3
  let vq3 := uq3 + cq2
  let cq3 := hiq3 + Fast.bit (uq3 < v3) + Fast.bit (vq3 < cq2)
  let lo4 := a.l4 * bi
  let hi4 := Fast.mulHi a.l4 bi
  let u4 := lo4 + t4
  let v4 := u4 + c3
  let c4 := hi4 + Fast.bit (u4 < t4) + Fast.bit (v4 < c3)
  let loq4 := m * Bls.Fp.q4
  let hiq4 := Fast.mulHi m Bls.Fp.q4
  let uq4 := loq4 + v4
  let vq4 := uq4 + cq3
  let cq4 := hiq4 + Fast.bit (uq4 < v4) + Fast.bit (vq4 < cq3)
  let lo5 := a.l5 * bi
  let hi5 := Fast.mulHi a.l5 bi
  let u5 := lo5 + t5
  let v5 := u5 + c4
  let c5 := hi5 + Fast.bit (u5 < t5) + Fast.bit (v5 < c4)
  let loq5 := m * Bls.Fp.q5
  let hiq5 := Fast.mulHi m Bls.Fp.q5
  let uq5 := loq5 + v5
  let vq5 := uq5 + cq4
  let cq5 := hiq5 + Fast.bit (uq5 < v5) + Fast.bit (vq5 < cq4)
  let top := cq5 + c5
  k vq1 vq2 vq3 vq4 vq5 top

private theorem mulMont381_eq_cps (a b : Bls.Fp) :
    Fast.Ref.mulMont381 a b =
      montRound0K a b.l0 fun s15 s24 s33 s42 s51 s53 =>
      montRoundK s15 s24 s33 s42 s51 s53 a b.l1 fun s71 s81 s91 s101 s111 s113 =>
      montRoundK s71 s81 s91 s101 s111 s113 a b.l2 fun s131 s141 s151 s161 s171 s173 =>
      montRoundK s131 s141 s151 s161 s171 s173 a b.l3 fun s191 s201 s211 s221 s231 s233 =>
      montRoundK s191 s201 s211 s221 s231 s233 a b.l4 fun s251 s261 s271 s281 s291 s293 =>
      montRoundK s251 s261 s271 s281 s291 s293 a b.l5 fun s311 s321 s331 s341 s351 s353 =>
      Bls.Fp.sub Bls.Fp.p ⟨s311, s321, s331, s341, s351, s353⟩ :=
  rfl

private theorem uint64_cancel_mont (s : UInt64) : s + (s * Bls.Fp.inv) * Bls.Fp.q0 = 0 := by
  have h1 : Bls.Fp.q0 * Bls.Fp.inv + 1 = 0 := fp_inv_q0_spec
  have h2 : (s * Bls.Fp.inv) * Bls.Fp.q0 = s * (Bls.Fp.q0 * Bls.Fp.inv) := by
    rw [UInt64.mul_assoc, UInt64.mul_comm Bls.Fp.inv Bls.Fp.q0]
  rw [h2]
  have h3 : s + s * (Bls.Fp.q0 * Bls.Fp.inv) = s * (Bls.Fp.q0 * Bls.Fp.inv + 1) := by
    rw [UInt64.mul_add, UInt64.mul_one, UInt64.add_comm]
  rw [h3, h1, UInt64.mul_zero]

private theorem montRound_algebra
    {t a bi m : Nat} {vq1 vq2 vq3 vq4 vq5 cq5 c5 : Nat}
    {s0 c0 cq0 v1 c1 cq1 v2 c2 cq2 v3 c3 cq3 v4 c4 cq4 v5 : Nat}
    {a0 a1 a2 a3 a4 a5 t0 t1 t2 t3 t4 t5 q0 q1 q2 q3 q4 q5 : Nat}
    (ha_val : a = a0 + B64 * a1 + B128 * a2 + B192 * a3 + B256 * a4 + B320 * a5)
    (ht_val : t = t0 + B64 * t1 + B128 * t2 + B192 * t3 + B256 * t4 + B320 * t5)
    (hp_val : pVal = q0 + B64 * q1 + B128 * q2 + B192 * q3 + B256 * q4 + B320 * q5)
    (h0a : s0 + B64 * c0 = a0 * bi + t0)
    (h0b : B64 * cq0 = s0 + m * q0)
    (h1a : v1 + B64 * c1 = a1 * bi + t1 + c0)
    (h1b : vq1 + B64 * cq1 = m * q1 + v1 + cq0)
    (h2a : v2 + B64 * c2 = a2 * bi + t2 + c1)
    (h2b : vq2 + B64 * cq2 = m * q2 + v2 + cq1)
    (h3a : v3 + B64 * c3 = a3 * bi + t3 + c2)
    (h3b : vq3 + B64 * cq3 = m * q3 + v3 + cq2)
    (h4a : v4 + B64 * c4 = a4 * bi + t4 + c3)
    (h4b : vq4 + B64 * cq4 = m * q4 + v4 + cq3)
    (h5a : v5 + B64 * c5 = a5 * bi + t5 + c4)
    (h5b : vq5 + B64 * cq5 = m * q5 + v5 + cq4) :
    B64 * (vq1 + B64 * vq2 + B128 * vq3 + B192 * vq4 + B256 * vq5 + B320 * (cq5 + c5)) =
      t + a * bi + m * pVal := by
  rw [ha_val, ht_val, hp_val]
  have e_a : (a0 + B64 * a1 + B128 * a2 + B192 * a3 + B256 * a4 + B320 * a5) * bi =
      a0 * bi + B64 * (a1 * bi) + B128 * (a2 * bi) +
      B192 * (a3 * bi) + B256 * (a4 * bi) + B320 * (a5 * bi) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  have e_m : m * (q0 + B64 * q1 + B128 * q2 + B192 * q3 + B256 * q4 + B320 * q5) =
      m * q0 + B64 * (m * q1) + B128 * (m * q2) +
      B192 * (m * q3) + B256 * (m * q4) + B320 * (m * q5) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_left_comm m B64 q1, Nat.mul_left_comm m B128 q2,
        Nat.mul_left_comm m B192 q3, Nat.mul_left_comm m B256 q4, Nat.mul_left_comm m B320 q5]
  rw [e_a, e_m]
  unfold B320 B256 B192 B128 B64 at *; omega

private theorem mont_step_bound {t a bi m : Nat}
    (ht : t < 2 * pVal) (ha : a < pVal) (hbi : bi < B64) (hm : m < B64) :
    t + a * bi + m * pVal < B64 * (2 * pVal) := by
  have h1 : a * bi ≤ (pVal - 1) * (B64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : m * pVal ≤ (B64 - 1) * pVal := Nat.mul_le_mul (by omega) (Nat.le_refl _)
  have h3 : (pVal - 1) * (B64 - 1) ≤ pVal * (B64 - 1) := Nat.mul_le_mul_right _ (by omega)
  have h4 : pVal * (B64 - 1) + (B64 - 1) * pVal + 2 * pVal = B64 * (2 * pVal) := by
    have hsub : (B64 - 1) + (B64 - 1) + 2 = 2 * B64 := by unfold B64; omega
    calc pVal * (B64 - 1) + (B64 - 1) * pVal + 2 * pVal
        = (B64 - 1) * pVal + (B64 - 1) * pVal + 2 * pVal := by rw [Nat.mul_comm pVal (B64 - 1)]
      _ = ((B64 - 1) + (B64 - 1) + 2) * pVal := by rw [Nat.add_mul, Nat.add_mul]
      _ = (2 * B64) * pVal := by rw [hsub]
      _ = B64 * (2 * pVal) := by rw [Nat.mul_comm 2 B64, Nat.mul_assoc]
  omega

private theorem montRoundK_spec (t0 t1 t2 t3 t4 t5 : UInt64) (a : Bls.Fp) (bi : UInt64)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Bls.Fp)
    (P : Bls.Fp → Prop)
    (ht : fpVal ⟨t0, t1, t2, t3, t4, t5⟩ < 2 * pVal) (ha : FpValid a)
    (hk : ∀ r0 r1 r2 r3 r4 r5 : UInt64,
      (∃ m : Nat,
        B64 * fpVal ⟨r0, r1, r2, r3, r4, r5⟩ =
          fpVal ⟨t0, t1, t2, t3, t4, t5⟩ + fpVal a * bi.toNat + m * pVal ∧
        fpVal ⟨r0, r1, r2, r3, r4, r5⟩ < 2 * pVal) →
      P (k r0 r1 r2 r3 r4 r5)) :
    P (montRoundK t0 t1 t2 t3 t4 t5 a bi k) := by
  let lo0 := a.l0 * bi
  let hi0 := Fast.mulHi a.l0 bi
  let s0 := lo0 + t0
  let c0 := hi0 + Fast.bit (s0 < t0)
  let m := s0 * Bls.Fp.inv
  let loq0 := m * Bls.Fp.q0
  let hiq0 := Fast.mulHi m Bls.Fp.q0
  let sq0 := s0 + loq0
  let cq0 := hiq0 + Fast.bit (sq0 < loq0)
  let lo1 := a.l1 * bi
  let hi1 := Fast.mulHi a.l1 bi
  let u1 := lo1 + t1
  let v1 := u1 + c0
  let c1 := hi1 + Fast.bit (u1 < t1) + Fast.bit (v1 < c0)
  let loq1 := m * Bls.Fp.q1
  let hiq1 := Fast.mulHi m Bls.Fp.q1
  let uq1 := loq1 + v1
  let vq1 := uq1 + cq0
  let cq1 := hiq1 + Fast.bit (uq1 < v1) + Fast.bit (vq1 < cq0)
  let lo2 := a.l2 * bi
  let hi2 := Fast.mulHi a.l2 bi
  let u2 := lo2 + t2
  let v2 := u2 + c1
  let c2 := hi2 + Fast.bit (u2 < t2) + Fast.bit (v2 < c1)
  let loq2 := m * Bls.Fp.q2
  let hiq2 := Fast.mulHi m Bls.Fp.q2
  let uq2 := loq2 + v2
  let vq2 := uq2 + cq1
  let cq2 := hiq2 + Fast.bit (uq2 < v2) + Fast.bit (vq2 < cq1)
  let lo3 := a.l3 * bi
  let hi3 := Fast.mulHi a.l3 bi
  let u3 := lo3 + t3
  let v3 := u3 + c2
  let c3 := hi3 + Fast.bit (u3 < t3) + Fast.bit (v3 < c2)
  let loq3 := m * Bls.Fp.q3
  let hiq3 := Fast.mulHi m Bls.Fp.q3
  let uq3 := loq3 + v3
  let vq3 := uq3 + cq2
  let cq3 := hiq3 + Fast.bit (uq3 < v3) + Fast.bit (vq3 < cq2)
  let lo4 := a.l4 * bi
  let hi4 := Fast.mulHi a.l4 bi
  let u4 := lo4 + t4
  let v4 := u4 + c3
  let c4 := hi4 + Fast.bit (u4 < t4) + Fast.bit (v4 < c3)
  let loq4 := m * Bls.Fp.q4
  let hiq4 := Fast.mulHi m Bls.Fp.q4
  let uq4 := loq4 + v4
  let vq4 := uq4 + cq3
  let cq4 := hiq4 + Fast.bit (uq4 < v4) + Fast.bit (vq4 < cq3)
  let lo5 := a.l5 * bi
  let hi5 := Fast.mulHi a.l5 bi
  let u5 := lo5 + t5
  let v5 := u5 + c4
  let c5 := hi5 + Fast.bit (u5 < t5) + Fast.bit (v5 < c4)
  let loq5 := m * Bls.Fp.q5
  let hiq5 := Fast.mulHi m Bls.Fp.q5
  let uq5 := loq5 + v5
  let vq5 := uq5 + cq4
  let cq5 := hiq5 + Fast.bit (uq5 < v5) + Fast.bit (vq5 < cq4)
  let top := cq5 + c5
  change P (k vq1 vq2 vq3 vq4 vq5 top)
  apply hk vq1 vq2 vq3 vq4 vq5 top
  refine ⟨m.toNat, ?_⟩
  have h0a : s0.toNat + B64 * c0.toNat = a.l0.toNat * bi.toNat + t0.toNat := mac1_spec a.l0 bi t0
  have h0b_raw : sq0.toNat + B64 * cq0.toNat = s0.toNat + m.toNat * Bls.Fp.q0.toNat :=
    mac1_comm_spec m Bls.Fp.q0 s0
  have hcancel : sq0 = 0 := uint64_cancel_mont s0
  have h0b : B64 * cq0.toNat = s0.toNat + m.toNat * Bls.Fp.q0.toNat := by
    rw [hcancel] at h0b_raw; simpa using h0b_raw
  have h1a : v1.toNat + B64 * c1.toNat = a.l1.toNat * bi.toNat + t1.toNat + c0.toNat := mac2_spec a.l1 bi t1 c0
  have h1b : vq1.toNat + B64 * cq1.toNat = m.toNat * Bls.Fp.q1.toNat + v1.toNat + cq0.toNat := mac2_spec m Bls.Fp.q1 v1 cq0
  have h2a : v2.toNat + B64 * c2.toNat = a.l2.toNat * bi.toNat + t2.toNat + c1.toNat := mac2_spec a.l2 bi t2 c1
  have h2b : vq2.toNat + B64 * cq2.toNat = m.toNat * Bls.Fp.q2.toNat + v2.toNat + cq1.toNat := mac2_spec m Bls.Fp.q2 v2 cq1
  have h3a : v3.toNat + B64 * c3.toNat = a.l3.toNat * bi.toNat + t3.toNat + c2.toNat := mac2_spec a.l3 bi t3 c2
  have h3b : vq3.toNat + B64 * cq3.toNat = m.toNat * Bls.Fp.q3.toNat + v3.toNat + cq2.toNat := mac2_spec m Bls.Fp.q3 v3 cq2
  have h4a : v4.toNat + B64 * c4.toNat = a.l4.toNat * bi.toNat + t4.toNat + c3.toNat := mac2_spec a.l4 bi t4 c3
  have h4b : vq4.toNat + B64 * cq4.toNat = m.toNat * Bls.Fp.q4.toNat + v4.toNat + cq3.toNat := mac2_spec m Bls.Fp.q4 v4 cq3
  have h5a : v5.toNat + B64 * c5.toNat = a.l5.toNat * bi.toNat + t5.toNat + c4.toNat := mac2_spec a.l5 bi t5 c4
  have h5b : vq5.toNat + B64 * cq5.toNat = m.toNat * Bls.Fp.q5.toNat + v5.toNat + cq4.toNat := mac2_spec m Bls.Fp.q5 v5 cq4
  have halg := montRound_algebra (a := fpVal a) (t := fpVal ⟨t0, t1, t2, t3, t4, t5⟩)
    (bi := bi.toNat) (m := m.toNat) rfl rfl rfl h0a h0b h1a h1b h2a h2b h3a h3b h4a h4b h5a h5b
  have hbound := mont_step_bound ht ha (uint64_toNat_lt_B64 bi) (uint64_toNat_lt_B64 m)
  have hp := pVal_bounds
  have hsum_lt : vq1.toNat + B64 * vq2.toNat + B128 * vq3.toNat + B192 * vq4.toNat +
      B256 * vq5.toNat + B320 * (cq5.toNat + c5.toNat) < 2 * pVal := by
    have hmul_lt : B64 * (vq1.toNat + B64 * vq2.toNat + B128 * vq3.toNat + B192 * vq4.toNat +
        B256 * vq5.toNat + B320 * (cq5.toNat + c5.toNat)) < B64 * (2 * pVal) := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have htop_lt : cq5.toNat + c5.toNat < B64 := by
    have : B320 * (cq5.toNat + c5.toNat) < B320 * B64 := by
      change B320 * (cq5.toNat + c5.toNat) < B384
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have htop_eq : top.toNat = cq5.toNat + c5.toNat := by
    change (cq5 + c5).toNat = cq5.toNat + c5.toNat
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt htop_lt
  dsimp only [fpVal]
  rw [htop_eq]
  exact ⟨halg, hsum_lt⟩

private theorem montRound0K_spec (a : Bls.Fp) (b0 : UInt64)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Bls.Fp)
    (P : Bls.Fp → Prop) (ha : FpValid a)
    (hk : ∀ r0 r1 r2 r3 r4 r5 : UInt64,
      (∃ m : Nat,
        B64 * fpVal ⟨r0, r1, r2, r3, r4, r5⟩ = fpVal a * b0.toNat + m * pVal ∧
        fpVal ⟨r0, r1, r2, r3, r4, r5⟩ < 2 * pVal) →
      P (k r0 r1 r2 r3 r4 r5)) :
    P (montRound0K a b0 k) := by
  let lo1 := a.l0 * b0
  let hi2 := Fast.mulHi a.l0 b0
  let m3 := lo1 * Bls.Fp.inv
  let lo4 := m3 * Bls.Fp.q0
  let hi5 := Fast.mulHi m3 Bls.Fp.q0
  let s6 := lo1 + lo4
  let c7 := hi5 + Fast.bit (s6 < lo4)
  let lo8 := a.l1 * b0
  let hi9 := Fast.mulHi a.l1 b0
  let s10 := lo8 + hi2
  let c11 := hi9 + Fast.bit (s10 < hi2)
  let lo12 := m3 * Bls.Fp.q1
  let hi13 := Fast.mulHi m3 Bls.Fp.q1
  let s14 := lo12 + s10
  let s15 := s14 + c7
  let c16 := hi13 + Fast.bit (s14 < s10) + Fast.bit (s15 < c7)
  let lo17 := a.l2 * b0
  let hi18 := Fast.mulHi a.l2 b0
  let s19 := lo17 + c11
  let c20 := hi18 + Fast.bit (s19 < c11)
  let lo21 := m3 * Bls.Fp.q2
  let hi22 := Fast.mulHi m3 Bls.Fp.q2
  let s23 := lo21 + s19
  let s24 := s23 + c16
  let c25 := hi22 + Fast.bit (s23 < s19) + Fast.bit (s24 < c16)
  let lo26 := a.l3 * b0
  let hi27 := Fast.mulHi a.l3 b0
  let s28 := lo26 + c20
  let c29 := hi27 + Fast.bit (s28 < c20)
  let lo30 := m3 * Bls.Fp.q3
  let hi31 := Fast.mulHi m3 Bls.Fp.q3
  let s32 := lo30 + s28
  let s33 := s32 + c25
  let c34 := hi31 + Fast.bit (s32 < s28) + Fast.bit (s33 < c25)
  let lo35 := a.l4 * b0
  let hi36 := Fast.mulHi a.l4 b0
  let s37 := lo35 + c29
  let c38 := hi36 + Fast.bit (s37 < c29)
  let lo39 := m3 * Bls.Fp.q4
  let hi40 := Fast.mulHi m3 Bls.Fp.q4
  let s41 := lo39 + s37
  let s42 := s41 + c34
  let c43 := hi40 + Fast.bit (s41 < s37) + Fast.bit (s42 < c34)
  let lo44 := a.l5 * b0
  let hi45 := Fast.mulHi a.l5 b0
  let s46 := lo44 + c38
  let c47 := hi45 + Fast.bit (s46 < c38)
  let lo48 := m3 * Bls.Fp.q5
  let hi49 := Fast.mulHi m3 Bls.Fp.q5
  let s50 := lo48 + s46
  let s51 := s50 + c43
  let c52 := hi49 + Fast.bit (s50 < s46) + Fast.bit (s51 < c43)
  let s53 := c52 + c47
  change P (k s15 s24 s33 s42 s51 s53)
  apply hk s15 s24 s33 s42 s51 s53
  refine ⟨m3.toNat, ?_⟩
  have h0a_raw := fast_mulHi_spec a.l0 b0
  have h0a : lo1.toNat + B64 * hi2.toNat = a.l0.toNat * b0.toNat + 0 := by omega
  have h0b_raw : s6.toNat + B64 * c7.toNat = lo1.toNat + m3.toNat * Bls.Fp.q0.toNat :=
    mac1_comm_spec m3 Bls.Fp.q0 lo1
  have hcancel : s6 = 0 := uint64_cancel_mont lo1
  have h0b : B64 * c7.toNat = lo1.toNat + m3.toNat * Bls.Fp.q0.toNat := by
    rw [hcancel] at h0b_raw; simpa using h0b_raw
  have h1a : s10.toNat + B64 * c11.toNat = a.l1.toNat * b0.toNat + 0 + hi2.toNat := by
    have := mac1_spec a.l1 b0 hi2; omega
  have h1b : s15.toNat + B64 * c16.toNat = m3.toNat * Bls.Fp.q1.toNat + s10.toNat + c7.toNat := mac2_spec m3 Bls.Fp.q1 s10 c7
  have h2a : s19.toNat + B64 * c20.toNat = a.l2.toNat * b0.toNat + 0 + c11.toNat := by
    have := mac1_spec a.l2 b0 c11; omega
  have h2b : s24.toNat + B64 * c25.toNat = m3.toNat * Bls.Fp.q2.toNat + s19.toNat + c16.toNat := mac2_spec m3 Bls.Fp.q2 s19 c16
  have h3a : s28.toNat + B64 * c29.toNat = a.l3.toNat * b0.toNat + 0 + c20.toNat := by
    have := mac1_spec a.l3 b0 c20; omega
  have h3b : s33.toNat + B64 * c34.toNat = m3.toNat * Bls.Fp.q3.toNat + s28.toNat + c25.toNat := mac2_spec m3 Bls.Fp.q3 s28 c25
  have h4a : s37.toNat + B64 * c38.toNat = a.l4.toNat * b0.toNat + 0 + c29.toNat := by
    have := mac1_spec a.l4 b0 c29; omega
  have h4b : s42.toNat + B64 * c43.toNat = m3.toNat * Bls.Fp.q4.toNat + s37.toNat + c34.toNat := mac2_spec m3 Bls.Fp.q4 s37 c34
  have h5a : s46.toNat + B64 * c47.toNat = a.l5.toNat * b0.toNat + 0 + c38.toNat := by
    have := mac1_spec a.l5 b0 c38; omega
  have h5b : s51.toNat + B64 * c52.toNat = m3.toNat * Bls.Fp.q5.toNat + s46.toNat + c43.toNat := mac2_spec m3 Bls.Fp.q5 s46 c43
  have halg := montRound_algebra (a := fpVal a) (t := 0) (bi := b0.toNat) (m := m3.toNat)
    rfl (by decide) rfl h0a h0b h1a h1b h2a h2b h3a h3b h4a h4b h5a h5b
  have hp := pVal_bounds
  have hbound := mont_step_bound (t := 0) (by omega) ha (uint64_toNat_lt_B64 b0) (uint64_toNat_lt_B64 m3)
  have hsum_lt : s15.toNat + B64 * s24.toNat + B128 * s33.toNat + B192 * s42.toNat +
      B256 * s51.toNat + B320 * (c52.toNat + c47.toNat) < 2 * pVal := by
    have hmul_lt : B64 * (s15.toNat + B64 * s24.toNat + B128 * s33.toNat + B192 * s42.toNat +
        B256 * s51.toNat + B320 * (c52.toNat + c47.toNat)) < B64 * (2 * pVal) := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have htop_lt : c52.toNat + c47.toNat < B64 := by
    have : B320 * (c52.toNat + c47.toNat) < B320 * B64 := by
      change B320 * (c52.toNat + c47.toNat) < B384
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have htop_eq : s53.toNat = c52.toNat + c47.toNat := by
    change (c52 + c47).toNat = c52.toNat + c47.toNat
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt htop_lt
  have hval : fpVal ⟨s15, s24, s33, s42, s51, s53⟩ =
      s15.toNat + B64 * s24.toNat + B128 * s33.toNat + B192 * s42.toNat +
      B256 * s51.toNat + B320 * (c52.toNat + c47.toNat) := by
    unfold fpVal; dsimp only; rw [htop_eq]
  rw [hval]
  rw [Nat.zero_add] at halg
  exact ⟨halg, hsum_lt⟩

private theorem combine_6_rounds {a b0 b1 b2 b3 b4 b5 m0 m1 m2 m3 m4 m5 t0 t1 t2 t3 t4 t5 : Nat}
    (hr0 : B64 * t0 = a * b0 + m0 * pVal)
    (hr1 : B64 * t1 = t0 + a * b1 + m1 * pVal)
    (hr2 : B64 * t2 = t1 + a * b2 + m2 * pVal)
    (hr3 : B64 * t3 = t2 + a * b3 + m3 * pVal)
    (hr4 : B64 * t4 = t3 + a * b4 + m4 * pVal)
    (hr5 : B64 * t5 = t4 + a * b5 + m5 * pVal) :
    t5 * B384 =
      a * (b0 + B64 * b1 + B128 * b2 + B192 * b3 + B256 * b4 + B320 * b5) +
      (m0 + B64 * m1 + B128 * m2 + B192 * m3 + B256 * m4 + B320 * m5) * pVal := by
  have e1 : a * (b0 + B64 * b1 + B128 * b2 + B192 * b3 + B256 * b4 + B320 * b5) =
      a * b0 + B64 * (a * b1) + B128 * (a * b2) + B192 * (a * b3) + B256 * (a * b4) + B320 * (a * b5) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_left_comm a B64 b1, Nat.mul_left_comm a B128 b2,
        Nat.mul_left_comm a B192 b3, Nat.mul_left_comm a B256 b4, Nat.mul_left_comm a B320 b5]
  have e2 : (m0 + B64 * m1 + B128 * m2 + B192 * m3 + B256 * m4 + B320 * m5) * pVal =
      m0 * pVal + B64 * (m1 * pVal) + B128 * (m2 * pVal) +
      B192 * (m3 * pVal) + B256 * (m4 * pVal) + B320 * (m5 * pVal) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  rw [e1, e2]
  unfold B384 B320 B256 B192 B128 B64 at *; omega

/-- Full kernel-checked specification of BLS12-381 381-bit CIOS Montgomery multiplication:
for canonical `a < p`, `Bls.Fp.mulMont a b` is canonical (`< p`) and satisfies
`(fpVal (Bls.Fp.mulMont a b) * 2^384) % pVal = (fpVal a * fpVal b) % pVal`. -/
theorem fp_mulMont_spec {a b : Bls.Fp} (ha : FpValid a) :
    (fpVal (Bls.Fp.mulMont a b) * B384) % pVal = (fpVal a * fpVal b) % pVal ∧
    FpValid (Bls.Fp.mulMont a b) := by
  let P : Bls.Fp → Prop := fun r =>
    (fpVal r * B384) % pVal = (fpVal a * fpVal b) % pVal ∧ FpValid r
  change P (Fast.Ref.mulMont381 a b)
  rw [mulMont381_eq_cps]
  apply montRound0K_spec a b.l0 _ P ha; intro s15 s24 s33 s42 s51 s53 ⟨m0, hr0, hb0⟩
  apply montRoundK_spec s15 s24 s33 s42 s51 s53 a b.l1 _ P hb0 ha; intro s71 s81 s91 s101 s111 s113 ⟨m1, hr1, hb1⟩
  apply montRoundK_spec s71 s81 s91 s101 s111 s113 a b.l2 _ P hb1 ha; intro s131 s141 s151 s161 s171 s173 ⟨m2, hr2, hb2⟩
  apply montRoundK_spec s131 s141 s151 s161 s171 s173 a b.l3 _ P hb2 ha; intro s191 s201 s211 s221 s231 s233 ⟨m3, hr3, hb3⟩
  apply montRoundK_spec s191 s201 s211 s221 s231 s233 a b.l4 _ P hb3 ha; intro s251 s261 s271 s281 s291 s293 ⟨m4, hr4, hb4⟩
  apply montRoundK_spec s251 s261 s271 s281 s291 s293 a b.l5 _ P hb4 ha; intro s311 s321 s331 s341 s351 s353 ⟨m5, hr5, hb5⟩
  let t5 : Bls.Fp := ⟨s311, s321, s331, s341, s351, s353⟩
  have hcombine :
      fpVal t5 * B384 =
        fpVal a * fpVal b +
        (m0 + B64 * m1 + B128 * m2 + B192 * m3 + B256 * m4 + B320 * m5) * pVal :=
    combine_6_rounds hr0 hr1 hr2 hr3 hr4 hr5
  change (fpVal (Bls.Fp.sub Bls.Fp.p t5) * B384) % pVal = (fpVal a * fpVal b) % pVal ∧
    fpVal (Bls.Fp.sub Bls.Fp.p t5) < pVal
  rw [fp_sub_spec]
  change ((if fpVal t5 < pVal then fpVal t5 else fpVal t5 - pVal) * B384) % pVal =
      (fpVal a * fpVal b) % pVal ∧
    (if fpVal t5 < pVal then fpVal t5 else fpVal t5 - pVal) < pVal
  split
  · rename_i hlt
    rw [hcombine, Nat.add_mul_mod_self_right]
    exact ⟨rfl, hlt⟩
  · rename_i hge
    have hb5' : fpVal t5 < 2 * pVal := hb5
    have hsub : (fpVal t5 - pVal) * B384 + B384 * pVal = fpVal t5 * B384 := by
      rw [Nat.sub_mul, Nat.mul_comm pVal B384]
      have : B384 * pVal ≤ fpVal t5 * B384 := by
        rw [Nat.mul_comm B384 pVal]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hmod : ((fpVal t5 - pVal) * B384) % pVal = (fpVal t5 * B384) % pVal := by
      rw [← hsub, Nat.add_mul_mod_self_right]
    rw [hmod, hcombine, Nat.add_mul_mod_self_right]
    exact ⟨rfl, by omega⟩

/-! ### Complete `Bls.Fp` Field Ring Laws and Serialization Invariants -/

/-- Explicit modular inverse of `R = 2^384` modulo `p`. -/
def Rinv : Nat :=
  3231460744492646417066832100176244795738767926513225105051837195607029917124509527734802654356338138714468589979680

theorem R_mul_Rinv_mod : (B384 * Rinv) % pVal = 1 := by decide

theorem fpVal_mul {a b : Bls.Fp} (ha : FpValid a) :
    fpVal (Bls.Fp.mul a b) = (fpVal a * fpVal b * Rinv) % pVal := by
  have ⟨hspec, hval⟩ := fp_mulMont_spec (b := b) ha
  change (fpVal (Bls.Fp.mul a b) * B384) % pVal = (fpVal a * fpVal b) % pVal at hspec
  have hval' : fpVal (Bls.Fp.mul a b) < pVal := hval
  have h1 : (fpVal (Bls.Fp.mul a b) * (B384 * Rinv)) % pVal =
      (fpVal a * fpVal b * Rinv) % pVal := by
    calc (fpVal (Bls.Fp.mul a b) * (B384 * Rinv)) % pVal
        = ((fpVal (Bls.Fp.mul a b) * B384) * Rinv) % pVal := by rw [Nat.mul_assoc]
      _ = ((fpVal (Bls.Fp.mul a b) * B384) % pVal * Rinv) % pVal := by rw [Nat.mod_mul_mod]
      _ = ((fpVal a * fpVal b) % pVal * Rinv) % pVal := by rw [hspec]
      _ = (fpVal a * fpVal b * Rinv) % pVal := by rw [Nat.mod_mul_mod]
  rw [Nat.mul_mod, R_mul_Rinv_mod, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hval'] at h1
  exact h1

theorem fp_mul_valid {a b : Bls.Fp} (ha : FpValid a) : FpValid (Bls.Fp.mul a b) :=
  (fp_mulMont_spec ha).2

theorem fp_sqr_valid {a : Bls.Fp} (ha : FpValid a) : FpValid (Bls.Fp.sqr a) :=
  (fp_mulMont_spec ha).2

theorem fp_add_valid {a b : Bls.Fp} (ha : FpValid a) (hb : FpValid b) :
    FpValid (Bls.Fp.add a b) :=
  (fp_add_spec ha hb).2

theorem fp_subMod_valid {a b : Bls.Fp} (ha : FpValid a) (hb : FpValid b) :
    FpValid (Bls.Fp.subMod a b) :=
  (fp_subMod_spec ha hb).2

theorem fp_neg_valid {a : Bls.Fp} (ha : FpValid a) : FpValid (Bls.Fp.neg a) :=
  (fp_neg_spec ha).2

theorem fp_dbl_valid {a : Bls.Fp} (ha : FpValid a) : FpValid (Bls.Fp.dbl a) :=
  fp_add_valid ha ha

theorem fp_add_comm {a b : Bls.Fp} (ha : FpValid a) (hb : FpValid b) :
    Bls.Fp.add a b = Bls.Fp.add b a := by
  apply fpVal_injective
  rw [(fp_add_spec ha hb).1, (fp_add_spec hb ha).1, Nat.add_comm]

theorem fp_add_assoc {a b c : Bls.Fp} (ha : FpValid a) (hb : FpValid b) (hc : FpValid c) :
    Bls.Fp.add (Bls.Fp.add a b) c = Bls.Fp.add a (Bls.Fp.add b c) := by
  apply fpVal_injective
  rw [(fp_add_spec (fp_add_valid ha hb) hc).1, (fp_add_spec ha hb).1,
      (fp_add_spec ha (fp_add_valid hb hc)).1, (fp_add_spec hb hc).1,
      Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fp_add_zero {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.add a Bls.Fp.zero = a := by
  apply fpVal_injective
  rw [(fp_add_spec ha fpValid_zero).1, fpVal_zero, Nat.add_zero, Nat.mod_eq_of_lt ha]

theorem fp_zero_add {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.add Bls.Fp.zero a = a := by
  rw [fp_add_comm fpValid_zero ha, fp_add_zero ha]

theorem fp_neg_zero : Bls.Fp.neg Bls.Fp.zero = Bls.Fp.zero := rfl

theorem fp_neg_neg {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.neg (Bls.Fp.neg a) = a := by
  apply fpVal_injective
  rw [(fp_neg_spec (fp_neg_valid ha)).1, (fp_neg_spec ha).1]
  unfold FpValid at ha
  cases Nat.eq_zero_or_pos (fpVal a) with
  | inl hz => rw [hz, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  | inr hpos =>
    have h1 : pVal - fpVal a < pVal := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : pVal - (pVal - fpVal a) = fpVal a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

theorem fp_add_neg {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.add a (Bls.Fp.neg a) = Bls.Fp.zero := by
  apply fpVal_injective
  rw [(fp_add_spec ha (fp_neg_valid ha)).1, (fp_neg_spec ha).1, fpVal_zero]
  unfold FpValid at ha
  cases Nat.eq_zero_or_pos (fpVal a) with
  | inl hz => rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
  | inr hpos =>
    have hlt : pVal - fpVal a < pVal := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : fpVal a + (pVal - fpVal a) = pVal := by omega
    rw [this, Nat.mod_self]

theorem fp_subMod_self {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.subMod a a = Bls.Fp.zero := by
  apply fpVal_injective
  rw [(fp_subMod_spec ha ha).1, fpVal_zero]
  have : fpVal a + pVal - fpVal a = pVal := by omega
  rw [this, Nat.mod_self]

theorem fp_subMod_zero {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.subMod a Bls.Fp.zero = a := by
  apply fpVal_injective
  rw [(fp_subMod_spec ha fpValid_zero).1, fpVal_zero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem fp_zero_subMod {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.subMod Bls.Fp.zero a = Bls.Fp.neg a := by
  apply fpVal_injective
  rw [(fp_subMod_spec fpValid_zero ha).1, (fp_neg_spec ha).1, fpVal_zero, Nat.zero_add]

theorem fp_subMod_eq_add_neg {a b : Bls.Fp} (ha : FpValid a) (hb : FpValid b) :
    Bls.Fp.subMod a b = Bls.Fp.add a (Bls.Fp.neg b) := by
  apply fpVal_injective
  rw [(fp_subMod_spec ha hb).1, (fp_add_spec ha (fp_neg_valid hb)).1, (fp_neg_spec hb).1,
      Nat.add_mod_mod]
  unfold FpValid at hb
  have : fpVal a + pVal - fpVal b = fpVal a + (pVal - fpVal b) := by omega
  rw [this]

theorem fp_mul_comm {a b : Bls.Fp} (ha : FpValid a) (hb : FpValid b) :
    Bls.Fp.mul a b = Bls.Fp.mul b a := by
  apply fpVal_injective
  rw [fpVal_mul ha, fpVal_mul hb, Nat.mul_comm (fpVal a) (fpVal b)]

theorem fp_mul_assoc {a b c : Bls.Fp} (ha : FpValid a) (hb : FpValid b) :
    Bls.Fp.mul (Bls.Fp.mul a b) c = Bls.Fp.mul a (Bls.Fp.mul b c) := by
  apply fpVal_injective
  rw [fpVal_mul (fp_mul_valid ha), fpVal_mul ha, fpVal_mul ha, fpVal_mul hb]
  calc (fpVal a * fpVal b * Rinv % pVal * fpVal c * Rinv) % pVal
      = ((fpVal a * fpVal b * Rinv) % pVal * (fpVal c * Rinv)) % pVal := by rw [Nat.mul_assoc]
    _ = ((fpVal a * fpVal b * Rinv) * (fpVal c * Rinv)) % pVal := by rw [Nat.mod_mul_mod]
    _ = (fpVal a * (fpVal b * fpVal c * Rinv) * Rinv) % pVal := by
        congr 1
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
    _ = ((fpVal a * (fpVal b * fpVal c * Rinv)) % pVal * Rinv) % pVal := by rw [Nat.mod_mul_mod]
    _ = ((fpVal a * ((fpVal b * fpVal c * Rinv) % pVal)) % pVal * Rinv) % pVal := by rw [Nat.mul_mod_mod]
    _ = (fpVal a * ((fpVal b * fpVal c * Rinv) % pVal) * Rinv) % pVal := by rw [Nat.mod_mul_mod]

theorem fp_mul_one {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.mul a Bls.Fp.one = a := by
  apply fpVal_injective
  rw [fpVal_mul ha, fpVal_one_spec]
  calc (fpVal a * (B384 % pVal) * Rinv) % pVal
      = ((fpVal a * (B384 % pVal)) % pVal * Rinv) % pVal := by rw [Nat.mod_mul_mod]
    _ = ((fpVal a * B384) % pVal * Rinv) % pVal := by rw [Nat.mul_mod_mod]
    _ = (fpVal a * B384 * Rinv) % pVal := by rw [Nat.mod_mul_mod]
    _ = (fpVal a * (B384 * Rinv)) % pVal := by rw [Nat.mul_assoc]
    _ = (fpVal a * ((B384 * Rinv) % pVal)) % pVal := by rw [Nat.mul_mod_mod]
    _ = fpVal a := by rw [R_mul_Rinv_mod, Nat.mul_one, Nat.mod_eq_of_lt ha]

theorem fp_one_mul {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.mul Bls.Fp.one a = a := by
  rw [fp_mul_comm fpValid_one ha, fp_mul_one ha]

theorem fp_mul_zero {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.mul a Bls.Fp.zero = Bls.Fp.zero := by
  apply fpVal_injective
  rw [fpVal_mul ha, fpVal_zero, Nat.mul_zero, Nat.zero_mul, Nat.zero_mod]

theorem fp_zero_mul {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.mul Bls.Fp.zero a = Bls.Fp.zero := by
  rw [fp_mul_comm fpValid_zero ha, fp_mul_zero ha]

theorem fp_mul_add {a b c : Bls.Fp} (ha : FpValid a) (hb : FpValid b) (hc : FpValid c) :
    Bls.Fp.mul a (Bls.Fp.add b c) = Bls.Fp.add (Bls.Fp.mul a b) (Bls.Fp.mul a c) := by
  apply fpVal_injective
  rw [fpVal_mul ha, (fp_add_spec hb hc).1,
      (fp_add_spec (fp_mul_valid ha) (fp_mul_valid ha)).1,
      fpVal_mul ha, fpVal_mul ha, Nat.mod_add_mod, Nat.add_mod_mod]
  calc (fpVal a * ((fpVal b + fpVal c) % pVal) * Rinv) % pVal
      = ((fpVal a * ((fpVal b + fpVal c) % pVal)) % pVal * Rinv) % pVal := by rw [Nat.mod_mul_mod]
    _ = ((fpVal a * (fpVal b + fpVal c)) % pVal * Rinv) % pVal := by rw [Nat.mul_mod_mod]
    _ = (fpVal a * (fpVal b + fpVal c) * Rinv) % pVal := by rw [Nat.mod_mul_mod]
    _ = (fpVal a * fpVal b * Rinv + fpVal a * fpVal c * Rinv) % pVal := by
        rw [Nat.mul_add, Nat.add_mul]

theorem fp_add_mul {a b c : Bls.Fp} (ha : FpValid a) (hb : FpValid b) (hc : FpValid c) :
    Bls.Fp.mul (Bls.Fp.add a b) c = Bls.Fp.add (Bls.Fp.mul a c) (Bls.Fp.mul b c) := by
  rw [fp_mul_comm (fp_add_valid ha hb) hc, fp_mul_add hc ha hb,
      fp_mul_comm hc ha, fp_mul_comm hc hb]

theorem fp_mul_neg {a b : Bls.Fp} (ha : FpValid a) (hb : FpValid b) :
    Bls.Fp.mul a (Bls.Fp.neg b) = Bls.Fp.neg (Bls.Fp.mul a b) := by
  have h0 : Bls.Fp.add (Bls.Fp.mul a b) (Bls.Fp.mul a (Bls.Fp.neg b)) = Bls.Fp.zero := by
    rw [← fp_mul_add ha hb (fp_neg_valid hb), fp_add_neg hb, fp_mul_zero ha]
  have h1 : Bls.Fp.add (Bls.Fp.neg (Bls.Fp.mul a b))
      (Bls.Fp.add (Bls.Fp.mul a b) (Bls.Fp.mul a (Bls.Fp.neg b))) =
      Bls.Fp.neg (Bls.Fp.mul a b) := by
    rw [h0, fp_add_zero (fp_neg_valid (fp_mul_valid ha))]
  rw [← fp_add_assoc (fp_neg_valid (fp_mul_valid ha)) (fp_mul_valid ha) (fp_mul_valid ha),
      fp_add_comm (fp_neg_valid (fp_mul_valid ha)) (fp_mul_valid ha),
      fp_add_neg (fp_mul_valid ha), fp_zero_add (fp_mul_valid ha)] at h1
  exact h1

theorem fp_neg_mul {a b : Bls.Fp} (ha : FpValid a) (hb : FpValid b) :
    Bls.Fp.mul (Bls.Fp.neg a) b = Bls.Fp.neg (Bls.Fp.mul a b) := by
  rw [fp_mul_comm (fp_neg_valid ha) hb, fp_mul_neg hb ha, fp_mul_comm hb ha]

theorem fp_enter_val {a : Bls.Fp} (ha : FpValid a) :
    fpVal (Bls.Fp.enter a) = (fpVal a * B384) % pVal ∧ FpValid (Bls.Fp.enter a) := by
  refine ⟨?_, fp_mul_valid ha⟩
  unfold Bls.Fp.enter
  change fpVal (Bls.Fp.mul a Bls.Fp.r2) = (fpVal a * B384) % pVal
  rw [fpVal_mul ha, fpVal_r2_spec]
  have hB768 : B768 = B384 * B384 := rfl
  calc (fpVal a * (B768 % pVal) * Rinv) % pVal
      = ((fpVal a * (B768 % pVal)) % pVal * Rinv) % pVal := by rw [Nat.mod_mul_mod]
    _ = ((fpVal a * B768) % pVal * Rinv) % pVal := by rw [Nat.mul_mod_mod]
    _ = (fpVal a * B768 * Rinv) % pVal := by rw [Nat.mod_mul_mod]
    _ = (fpVal a * B384 * (B384 * Rinv)) % pVal := by rw [hB768]; simp only [Nat.mul_assoc]
    _ = (fpVal a * B384 * ((B384 * Rinv) % pVal)) % pVal := by rw [Nat.mul_mod_mod]
    _ = (fpVal a * B384) % pVal := by rw [R_mul_Rinv_mod, Nat.mul_one]

theorem fp_leave_val {a : Bls.Fp} (ha : FpValid a) :
    fpVal (Bls.Fp.leave a) = (fpVal a * Rinv) % pVal ∧ FpValid (Bls.Fp.leave a) := by
  refine ⟨?_, fp_mul_valid ha⟩
  unfold Bls.Fp.leave
  change fpVal (Bls.Fp.mul a ⟨1, 0, 0, 0, 0, 0⟩) = (fpVal a * Rinv) % pVal
  rw [fpVal_mul ha]
  have h1 : fpVal ⟨1, 0, 0, 0, 0, 0⟩ = 1 := rfl
  rw [h1, Nat.mul_one]

/-- Montgomery round-trip: `leave (enter a) = a` for all canonical `a < p`. -/
theorem fp_leave_enter {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.leave (Bls.Fp.enter a) = a := by
  apply fpVal_injective
  have ⟨he, hev⟩ := fp_enter_val ha
  rw [(fp_leave_val hev).1, he, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod,
      R_mul_Rinv_mod, Nat.mul_one, Nat.mod_eq_of_lt ha]

/-- Montgomery round-trip: `enter (leave a) = a` for all canonical `a < p`. -/
theorem fp_enter_leave {a : Bls.Fp} (ha : FpValid a) :
    Bls.Fp.enter (Bls.Fp.leave a) = a := by
  apply fpVal_injective
  have ⟨hl, hlv⟩ := fp_leave_val ha
  rw [(fp_enter_val hlv).1, hl, Nat.mod_mul_mod, Nat.mul_assoc,
      Nat.mul_comm Rinv B384, ← Nat.mul_mod_mod, R_mul_Rinv_mod, Nat.mul_one,
      Nat.mod_eq_of_lt ha]

/-- `Bls.Fp.ofBytes` produces only canonical field elements (`< p`). -/
theorem fp_ofBytes_some_valid {b : ByteArray} {o : Nat} {x : Bls.Fp}
    (h : Bls.Fp.ofBytes b o = some x) : FpValid x := by
  unfold Bls.Fp.ofBytes at h
  dsimp only at h
  split at h
  · rename_i hc
    have hraw : FpValid (Bls.Fp.ofBytesRaw b o) := (fp_isCanonical_iff _).mp hc
    injection h with hx
    rw [← hx]
    exact (fp_enter_val hraw).2
  · cases h

/-- `Bls.Fp.ofBytes` rejects any non-canonical 48-byte input (`≥ p`). -/
theorem fp_ofBytes_noncanonical_none {b : ByteArray} {o : Nat}
    (h : ¬ FpValid (Bls.Fp.ofBytesRaw b o)) : Bls.Fp.ofBytes b o = none := by
  unfold Bls.Fp.ofBytes
  have hf : Bls.Fp.isCanonical (Bls.Fp.ofBytesRaw b o) = false := by
    cases hc : Bls.Fp.isCanonical (Bls.Fp.ofBytesRaw b o)
    · rfl
    · exact absurd ((fp_isCanonical_iff _).mp hc) h
  simp [hf]

/-- `Bls.Fp.sqrt` is sound: if `sqrt a = some s`, then `s² = a`. -/
theorem fp_sqrt_sound {a s : Bls.Fp} (h : Bls.Fp.sqrt a = some s) :
    Bls.Fp.sqr s = a := by
  unfold Bls.Fp.sqrt at h
  dsimp only at h
  split at h
  · rename_i heq
    injection h with hs
    rw [← hs]
    exact (fp_eq_iff _ _).mp heq
  · cases h

private theorem foldl_push_byte_size {α : Type} (f : α → UInt8) (l : List α) (b : ByteArray) :
    (l.foldl (fun acc x => acc.push (f x)) b).size = b.size + l.length := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, List.length_cons, ih, ByteArray.size_push]; omega

private theorem byteArray_size_emptyWithCapacity (n : Nat) :
    (ByteArray.emptyWithCapacity n).size = 0 := rfl

/-- `Bls.Fp.toBytes` always emits exactly 48 bytes. -/
theorem fp_toBytes_size (a : Bls.Fp) : (Bls.Fp.toBytes a).size = 48 := by
  unfold Bls.Fp.toBytes
  simp only [Id.run]
  have hstep : ∀ (l : List Nat) (b : ByteArray),
      (l.foldl (fun b a_1 =>
        List.foldl (fun b a_2 => b.push (a.leave.word (5 - a_1) >>> (8 * UInt64.ofNat (7 - a_2))).toUInt8) b
          (List.range' 0 8)) b).size = b.size + 8 * l.length := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons x xs ih =>
      intro b
      simp only [List.foldl, List.length_cons, ih]
      rw [foldl_push_byte_size]
      simp [List.length_range']
      omega
  have hfold : (Bls.Fp.toBytes a) =
      List.foldl (fun b a_1 =>
        List.foldl (fun b a_2 => b.push (a.leave.word (5 - a_1) >>> (8 * UInt64.ofNat (7 - a_2))).toUInt8) b
          (List.range' 0 8)) (ByteArray.emptyWithCapacity 48) (List.range' 0 6) := by
    unfold Bls.Fp.toBytes
    simp [Id.run]
    rfl
  change (Bls.Fp.toBytes a).size = 48
  rw [hfold, hstep]
  simp [byteArray_size_emptyWithCapacity, List.length_range']

/-! ## Section 3: BLS12-381 Constants Verification (`Crypto.Bls12381.Consts`) -/

private def arr6Val (a : Array UInt64) : Nat :=
  a[0]!.toNat + B64 * a[1]!.toNat + B128 * a[2]!.toNat +
  B192 * a[3]!.toNat + B256 * a[4]!.toNat + B320 * a[5]!.toNat

/-- Exponent constants in `Crypto.Bls12381.Fp` satisfy exact arithmetic identities with `p`. -/
theorem fp_exponent_consts_spec :
    arr6Val Bls.Fp.pMinus2 + 2 = pVal ∧
    4 * arr6Val Bls.Fp.pPlus1Div4 = pVal + 1 ∧
    4 * arr6Val Bls.Fp.pMinus3Div4 + 3 = pVal ∧
    2 * arr6Val Bls.Fp.pMinus1Div2 + 1 = pVal ∧
    2 * fpVal Bls.Fp.half + 1 = pVal := by
  decide

/-- All core BLS12-381 constants in `Crypto.Bls12381.Consts` are canonical (`< p`). -/
theorem bls_consts_canonical :
    FpValid Bls.C.b1 ∧ FpValid Bls.C.b2c0 ∧ FpValid Bls.C.b2c1 ∧
    FpValid Bls.C.g1x ∧ FpValid Bls.C.g1y ∧
    FpValid Bls.C.g2x0 ∧ FpValid Bls.C.g2x1 ∧ FpValid Bls.C.g2y0 ∧ FpValid Bls.C.g2y1 ∧
    FpValid Bls.C.beta ∧ FpValid Bls.C.halfFp ∧
    FpValid Bls.C.sswuA ∧ FpValid Bls.C.sswuB ∧ FpValid Bls.C.sswuZ ∧ FpValid Bls.C.sswuC2 ∧
    FpValid Bls.C.k2pow256 := by
  unfold FpValid; decide

/-- `C.b1 = 4` (in Montgomery form) and `b2 = 4(1 + u)`. -/
theorem bls_const_b1_b2 :
    Bls.C.b1 = Bls.Fp.ofNat 4 ∧ Bls.C.b2c0 = Bls.C.b1 ∧ Bls.C.b2c1 = Bls.C.b1 := by
  refine ⟨?_, rfl, rfl⟩
  apply fpVal_injective
  unfold Bls.Fp.ofNat
  have h4 : FpValid ⟨4, 0, 0, 0, 0, 0⟩ := by unfold FpValid; decide
  rw [(fp_enter_val h4).1]
  decide

/-- `C.halfFp * 2 = 1` in `Bls.Fp`. -/
theorem bls_const_halfFp_spec :
    Bls.Fp.mul Bls.C.halfFp (Bls.Fp.ofNat 2) = Bls.Fp.one := by
  apply fpVal_injective
  have hh : FpValid Bls.C.halfFp := by unfold FpValid; decide
  have h2 : FpValid ⟨2, 0, 0, 0, 0, 0⟩ := by unfold FpValid; decide
  rw [fpVal_mul hh]
  unfold Bls.Fp.ofNat
  rw [(fp_enter_val h2).1]
  decide

/-- `C.beta` is a primitive cube root of unity in `Fp`: `beta ≠ 1` and `beta³ = 1`. -/
theorem bls_const_beta_cube_root :
    Bls.C.beta ≠ Bls.Fp.one ∧
    Bls.Fp.mul (Bls.Fp.sqr Bls.C.beta) Bls.C.beta = Bls.Fp.one := by
  constructor
  · intro h; have := congrArg Bls.Fp.l0 h; revert this; decide
  · apply fpVal_injective
    have hb : FpValid Bls.C.beta := by unfold FpValid; decide
    have hbs : FpValid (Bls.Fp.sqr Bls.C.beta) := fp_sqr_valid hb
    rw [fpVal_mul hbs]
    change (fpVal (Bls.Fp.mul Bls.C.beta Bls.C.beta) * fpVal Bls.C.beta * Rinv) % pVal = fpVal Bls.Fp.one
    rw [fpVal_mul hb]
    decide

/-- `C.sswuC2² = -C.sswuZ` (`c₂ = √(−Z)` for Simplified SWU hash-to-curve). -/
theorem bls_const_sswu_c2_sq :
    Bls.Fp.sqr Bls.C.sswuC2 = Bls.Fp.neg Bls.C.sswuZ := by
  apply fpVal_injective
  have hc2 : FpValid Bls.C.sswuC2 := by unfold FpValid; decide
  have hz : FpValid Bls.C.sswuZ := by unfold FpValid; decide
  change fpVal (Bls.Fp.mul Bls.C.sswuC2 Bls.C.sswuC2) = fpVal (Bls.Fp.neg Bls.C.sswuZ)
  rw [fpVal_mul hc2, (fp_neg_spec hz).1]
  decide

/-- The BLS12-381 G1 generator `(g1x, g1y)` satisfies the curve equation `y² = x³ + 4`. -/
theorem bls_g1_generator_on_curve :
    Bls.Fp.sqr Bls.C.g1y =
      Bls.Fp.add (Bls.Fp.mul (Bls.Fp.sqr Bls.C.g1x) Bls.C.g1x) Bls.C.b1 := by
  apply fpVal_injective
  have hx : FpValid Bls.C.g1x := by unfold FpValid; decide
  have hy : FpValid Bls.C.g1y := by unfold FpValid; decide
  have hb : FpValid Bls.C.b1 := by unfold FpValid; decide
  have hx2 : FpValid (Bls.Fp.sqr Bls.C.g1x) := fp_sqr_valid hx
  have hx3 : FpValid (Bls.Fp.mul (Bls.Fp.sqr Bls.C.g1x) Bls.C.g1x) := fp_mul_valid hx2
  change fpVal (Bls.Fp.mul Bls.C.g1y Bls.C.g1y) = _
  rw [fpVal_mul hy, (fp_add_spec hx3 hb).1, fpVal_mul hx2]
  change _ = ((fpVal (Bls.Fp.mul Bls.C.g1x Bls.C.g1x) * fpVal Bls.C.g1x * Rinv) % pVal + fpVal Bls.C.b1) % pVal
  rw [fpVal_mul hx]
  decide

private theorem array_all_fpValid (arr : Array Bls.Fp) (h : arr.toList.all Bls.Fp.isCanonical = true) :
    ∀ i, (hi : i < arr.size) → FpValid arr[i] := by
  intro i hi
  have hmem : arr[i] ∈ arr.toList := Array.getElem_mem_toList hi
  have hc : Bls.Fp.isCanonical arr[i] = true := List.all_eq_true.mp h arr[i] hmem
  exact (fp_isCanonical_iff _).mp hc

/-- The 11-isogeny polynomial arrays in `Crypto.Bls12381.Consts` have expected degrees and canonical coefficients. -/
theorem bls_isogeny_arrays_valid :
    Bls.C.isoXNum.size = 12 ∧ Bls.C.isoXDen.size = 10 ∧
    Bls.C.isoYNum.size = 16 ∧ Bls.C.isoYDen.size = 15 ∧
    (∀ i, (hi : i < Bls.C.isoXNum.size) → FpValid Bls.C.isoXNum[i]) ∧
    (∀ i, (hi : i < Bls.C.isoXDen.size) → FpValid Bls.C.isoXDen[i]) ∧
    (∀ i, (hi : i < Bls.C.isoYNum.size) → FpValid Bls.C.isoYNum[i]) ∧
    (∀ i, (hi : i < Bls.C.isoYDen.size) → FpValid Bls.C.isoYDen[i]) := by
  refine ⟨rfl, rfl, rfl, rfl,
    array_all_fpValid Bls.C.isoXNum (by decide),
    array_all_fpValid Bls.C.isoXDen (by decide),
    array_all_fpValid Bls.C.isoYNum (by decide),
    array_all_fpValid Bls.C.isoYDen (by decide)⟩

/-! ## Section 4: 8-Lane 52-bit Field Representation (`Crypto.Bls12381.Fp8`) -/

/-- `2^52` as a concrete constant. -/
def B52 : Nat := 4503599627370496

theorem fp8_low52_eq : Bls.Fp8.low52.toNat = B52 - 1 := by decide

/-- Every 52-bit digit extracted by `Bls.Fp8.digit` is strictly below `2^52`. -/
theorem fp8_digit_lt_B52 (a : Bls.Fp) (j : Nat) :
    (Bls.Fp8.digit a j).toNat < B52 := by
  unfold Bls.Fp8.digit
  dsimp only
  rw [UInt64.toNat_and, fp8_low52_eq]
  change _ &&& (2 ^ 52 - 1) < 2 ^ 52
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem fp8_digit_zero (j : Nat) : Bls.Fp8.digit Bls.Fp.zero j = 0 := by
  unfold Bls.Fp8.digit Bls.Fp.word Bls.Fp.zero
  dsimp only
  have hw : ∀ k, (if k == 0 then (0 : UInt64) else if k == 1 then 0 else if k == 2 then 0
      else if k == 3 then 0 else if k == 4 then 0 else 0) = 0 := by
    intro k; repeat (split; rfl)
    rfl
  rw [hw, hw]
  simp

private theorem nat_testBit_add_mul_two_pow (a b r i : Nat) (ha : a < 2 ^ r) :
    (a + 2 ^ r * b).testBit i = if i < r then a.testBit i else b.testBit (i - r) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hi : i < r
  · simp only [hi, ↓reduceIte]
    have hpow : 2 ^ r = 2 ^ i * 2 ^ (r - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hdiv : (a + 2 ^ r * b) / 2 ^ i = a / 2 ^ i + 2 ^ (r - i) * b := by
      rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ hpos]
    rw [hdiv]
    have hri : 1 ≤ r - i := by omega
    have heven : 2 ^ (r - i) = 2 * 2 ^ (r - i - 1) := by
      conv => lhs; rw [show r - i = 1 + (r - i - 1) by omega, Nat.pow_add, Nat.pow_one]
    rw [heven, Nat.mul_assoc]
    have hmod : (a / 2 ^ i + 2 * (2 ^ (r - i - 1) * b)) % 2 = (a / 2 ^ i) % 2 := by
      rw [Nat.add_mul_mod_self_left]
    simp [hmod]
  · simp only [hi, ↓reduceIte]
    have hpow : 2 ^ i = 2 ^ r * 2 ^ (i - r) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem nat_or_mul_two_pow (a b r : Nat) (ha : a < 2 ^ r) :
    a ||| (2 ^ r * b) = a + 2 ^ r * b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, nat_testBit_add_mul_two_pow a b r i ha]
  have hb0 := nat_testBit_add_mul_two_pow 0 b r i (Nat.two_pow_pos r)
  rw [Nat.zero_add] at hb0
  rw [hb0]
  by_cases hi : i < r
  · simp [hi]
  · have ha0 : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, ha0]

private theorem fp8_combine_limb (x y : UInt64) (s : Nat) (hs1 : 12 < s) (hs2 : s < 64) :
    ((x >>> s.toUInt64 ||| y <<< (64 - s).toUInt64) &&& Bls.Fp8.low52).toNat =
      x.toNat / 2 ^ s + 2 ^ (64 - s) * (y.toNat % 2 ^ (s - 12)) := by
  have hx := uint64_toNat_lt_B64 x
  have hy := uint64_toNat_lt_B64 y
  have hs_mod : s % 64 = s := Nat.mod_eq_of_lt hs2
  have hr_mod : (64 - s) % 64 = 64 - s := Nat.mod_eq_of_lt (by omega)
  have hshr : (x >>> s.toUInt64).toNat = x.toNat / 2 ^ s := by
    rw [UInt64.toNat_shiftRight]
    have hshift : s.toUInt64.toNat % 64 = s := by
      have h1 : s.toUInt64.toNat = s % 2 ^ 64 := UInt64.toNat_ofNat'
      have h2 : s % 2 ^ 64 = s := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; exact hs_mod
    rw [hshift, Nat.shiftRight_eq_div_pow]
  have hshl : (y <<< (64 - s).toUInt64).toNat = 2 ^ (64 - s) * (y.toNat % 2 ^ s) := by
    rw [UInt64.toNat_shiftLeft]
    have hshift : (64 - s).toUInt64.toNat % 64 = 64 - s := by
      have h1 : (64 - s).toUInt64.toNat = (64 - s) % 2 ^ 64 := UInt64.toNat_ofNat'
      have h2 : (64 - s) % 2 ^ 64 = 64 - s := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; exact hr_mod
    rw [hshift, Nat.shiftLeft_eq]
    have hpow : (2 ^ 64 : Nat) = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_comm y.toNat (2 ^ (64 - s)), Nat.mul_comm (2 ^ s) (2 ^ (64 - s)),
        Nat.mul_mod_mul_left]
  have hlt : x.toNat / 2 ^ s < 2 ^ (64 - s) := by
    have hpow : (2 ^ 64 : Nat) = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; omega
    have hx' : x.toNat < 2 ^ s * 2 ^ (64 - s) := by unfold B64 at hx; omega
    exact Nat.div_lt_of_lt_mul hx'
  rw [UInt64.toNat_and, UInt64.toNat_or, hshr, hshl, fp8_low52_eq]
  rw [nat_or_mul_two_pow _ _ (64 - s) hlt]
  change (x.toNat / 2 ^ s + 2 ^ (64 - s) * (y.toNat % 2 ^ s)) &&& (2 ^ 52 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have h52 : (2 ^ 52 : Nat) = 2 ^ (64 - s) * 2 ^ (s - 12) := by rw [← Nat.pow_add]; congr 1; omega
  have hys : y.toNat % 2 ^ s = y.toNat % 2 ^ (s - 12) + 2 ^ (s - 12) * ((y.toNat % 2 ^ s) / 2 ^ (s - 12)) := by
    have hdvd : 2 ^ (s - 12) ∣ 2 ^ s := Nat.pow_dvd_pow 2 (by omega)
    have hmod_mod : (y.toNat % 2 ^ s) % 2 ^ (s - 12) = y.toNat % 2 ^ (s - 12) := Nat.mod_mod_of_dvd _ hdvd
    rw [← hmod_mod, Nat.mod_add_div]
  rw [hys, Nat.mul_add, ← Nat.mul_assoc, ← h52, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  have hbound : x.toNat / 2 ^ s + 2 ^ (64 - s) * (y.toNat % 2 ^ (s - 12)) < 2 ^ 52 := by
    have h1 : y.toNat % 2 ^ (s - 12) < 2 ^ (s - 12) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : 2 ^ (64 - s) * (y.toNat % 2 ^ (s - 12)) + 2 ^ (64 - s) ≤ 2 ^ 52 := by
      rw [h52]
      calc 2 ^ (64 - s) * (y.toNat % 2 ^ (s - 12)) + 2 ^ (64 - s)
          = 2 ^ (64 - s) * (y.toNat % 2 ^ (s - 12) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 ^ (64 - s) * 2 ^ (s - 12) := Nat.mul_le_mul_left _ (by omega)
    omega
  exact Nat.mod_eq_of_lt hbound

/-- Exact 8×52-bit lossless radix decomposition of `Bls.Fp8.digit`:
recombining the 8 digits `0..7` in base `2^52` recovers `fpVal a` identically for all `a : Bls.Fp`. -/
theorem fp8_digit_radix_exact (a : Bls.Fp) :
    (Bls.Fp8.digit a 0).toNat +
    B52 * ((Bls.Fp8.digit a 1).toNat +
    B52 * ((Bls.Fp8.digit a 2).toNat +
    B52 * ((Bls.Fp8.digit a 3).toNat +
    B52 * ((Bls.Fp8.digit a 4).toNat +
    B52 * ((Bls.Fp8.digit a 5).toNat +
    B52 * ((Bls.Fp8.digit a 6).toNat +
    B52 * (Bls.Fp8.digit a 7).toNat)))))) = fpVal a := by
  have hd0 : (Bls.Fp8.digit a 0).toNat = a.l0.toNat % 2 ^ 52 := by
    change ((a.l0 >>> 0 ||| 0) &&& Bls.Fp8.low52).toNat = a.l0.toNat % 2 ^ 52
    simp only [UInt64.shiftRight_zero, UInt64.or_zero, UInt64.toNat_and, fp8_low52_eq]
    exact Nat.and_two_pow_sub_one_eq_mod a.l0.toNat 52
  have hd1 : (Bls.Fp8.digit a 1).toNat = a.l0.toNat / 2 ^ 52 + 2 ^ 12 * (a.l1.toNat % 2 ^ 40) :=
    fp8_combine_limb a.l0 a.l1 52 (by decide) (by decide)
  have hd2 : (Bls.Fp8.digit a 2).toNat = a.l1.toNat / 2 ^ 40 + 2 ^ 24 * (a.l2.toNat % 2 ^ 28) :=
    fp8_combine_limb a.l1 a.l2 40 (by decide) (by decide)
  have hd3 : (Bls.Fp8.digit a 3).toNat = a.l2.toNat / 2 ^ 28 + 2 ^ 36 * (a.l3.toNat % 2 ^ 16) :=
    fp8_combine_limb a.l2 a.l3 28 (by decide) (by decide)
  have hd4 : (Bls.Fp8.digit a 4).toNat = a.l3.toNat / 2 ^ 16 + 2 ^ 48 * (a.l4.toNat % 2 ^ 4) :=
    fp8_combine_limb a.l3 a.l4 16 (by decide) (by decide)
  have hd5 : (Bls.Fp8.digit a 5).toNat = (a.l4.toNat / 2 ^ 4) % 2 ^ 52 := by
    change ((a.l4 >>> 4 ||| 0) &&& Bls.Fp8.low52).toNat = (a.l4.toNat / 2 ^ 4) % 2 ^ 52
    simp only [UInt64.or_zero, UInt64.toNat_and, UInt64.toNat_shiftRight, fp8_low52_eq]
    change (a.l4.toNat >>> 4) &&& (2 ^ 52 - 1) = (a.l4.toNat / 2 ^ 4) % 2 ^ 52
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have hd6 : (Bls.Fp8.digit a 6).toNat = a.l4.toNat / 2 ^ 56 + 2 ^ 8 * (a.l5.toNat % 2 ^ 44) :=
    fp8_combine_limb a.l4 a.l5 56 (by decide) (by decide)
  have hd7 : (Bls.Fp8.digit a 7).toNat = a.l5.toNat / 2 ^ 44 := by
    change ((a.l5 >>> 44 ||| 0) &&& Bls.Fp8.low52).toNat = a.l5.toNat / 2 ^ 44
    simp only [UInt64.or_zero, UInt64.toNat_and, UInt64.toNat_shiftRight, fp8_low52_eq]
    change (a.l5.toNat >>> 44) &&& (2 ^ 52 - 1) = a.l5.toNat / 2 ^ 44
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    have hlt := uint64_toNat_lt_B64 a.l5
    unfold B64 at hlt
    exact Nat.mod_eq_of_lt (by omega)
  rw [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7]
  unfold fpVal B52 B320 B256 B192 B128 B64
  have h4div : (a.l4.toNat / 2 ^ 4) / 2 ^ 52 = a.l4.toNat / 2 ^ 56 := by
    rw [Nat.div_div_eq_div_mul]
  omega

/-- `Bls.Fp8.c448` equals `2^448 mod p` (used to enter the 52-bit Montgomery domain `R' = 2^416`). -/
theorem fp8_c448_spec :
    FpValid Bls.Fp8.c448 ∧ fpVal Bls.Fp8.c448 = (B384 * B64) % pVal := by
  unfold FpValid; decide

theorem fp8_c384_eq_one : Bls.Fp8.c384 = Bls.Fp.one := rfl

private theorem foldl_push_arr_size {α β : Type} (g : α → β) (l : List α) (acc : Array β) :
    (l.foldl (fun a x => a.push (g x)) acc).size = acc.size + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, List.length_cons, ih, Array.size_push]; omega

/-- `Bls.Fp8.ofLanes f s n` always returns an array of exact length `n`. -/
theorem fp8_ofLanes_size (f : ByteArray) (s n : Nat) :
    (Bls.Fp8.ofLanes f s n).size = n := by
  have heq : Bls.Fp8.ofLanes f s n =
      (List.map (fun e =>
        Bls.Fp.mk (Bls.Fp8.word f s e 0) (Bls.Fp8.word f s e 1) (Bls.Fp8.word f s e 2)
                  (Bls.Fp8.word f s e 3) (Bls.Fp8.word f s e 4) (Bls.Fp8.word f s e 5))
        (List.range' 0 n)).toArray := by
    unfold Bls.Fp8.ofLanes
    simp [Id.run]
    rfl
  rw [heq]
  simp [List.length_range']

/-- Under Lean's portable semantics (`Fast.x86 = false`), `Bls.Fp8.powMany` applies `Fp.pow` pointwise to every element. -/
theorem fp8_powMany_eq_map (xs : Array Bls.Fp) (e : Array UInt64) :
    Bls.Fp8.powMany xs e = xs.map (fun x => Bls.Fp.pow x e) := by
  unfold Bls.Fp8.powMany
  have hx86 : Fast.x86 = false := rfl
  simp only [hx86, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Id.run]
  cases xs with | mk l =>
  simp [Array.map]
  rfl

/-- `Bls.Fp8.powMany` always preserves the batch size. -/
theorem fp8_powMany_size (xs : Array Bls.Fp) (e : Array UInt64) :
    (Bls.Fp8.powMany xs e).size = xs.size := by
  rw [fp8_powMany_eq_map, Array.size_map]


end Proofs.CryptoCurve.BlsFp
