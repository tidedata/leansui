import Proofs.Prelude
import Sui.ExecGas

/-!
# Formal Verification of `Sui.ExecGas` — Gas Accounting, Conservation & Bounds

Kernel-checked Lean 4.36.0 proofs over the actual production definitions in `Sui.ExecGas`:
- Exact 128-bit `Fast.mulHi` specification (`(Fast.mulHi a b).toNat = a.toNat * b.toNat / 2^64`)
  and saturating arithmetic bounds (`u64SubSat`, `u64MulSat`).
- Exact 128-bit restoring division correctness for `senderRebate` and `packageReadInternalGas`,
  yielding universal bounds `senderRebate r rate ≤ r` for all `rate ≤ 10000` and exact
  storage-rebate conservation `summary.storageRebate + summary.nonRefundableStorageFee = totalStorageRebate`.
- `StorageGas.trackMutation` overflow rejection & exact cost/rebate conservation in both
  metered and unmetered modes.
- `GasCostSummary.netGasSigned` exact signed integer formula.
- `TxGasStatus` invariants: `deductInternal` monotonicity & OOG exhaustion,
  `derivedComputationCost ≤ gasBudget`, `bucketizeComputation` budget bound & aborted-tx
  RGP cap, `chargeStorageAndRebate` net gas ≤ budget soundness, `adjustComputationOnOutOfGas`
  exact summary, and `initWithBudget` / `initUnmetered` initial invariants.
- Gas bucket clamping monotonicity and bounds (`computationBucket`, `bucketCost`).
- Coin-reservation digest round-trip (`makeCoinReservationDigest`, `isCoinReservationDigest`,
  `coinReservationAmount`) and XOR unmasking involution (`unmaskCoinReservationId`).
- `bytesEq` equivalence, universal `isSystemPackage (shortId n)` classification,
  and `MissingDeps` invariants.
-/

namespace Proofs.SuiExec.Gas

open Sui.Exec

-- ============================================================================
-- 1. 64-Bit Arithmetic & `Fast.mulHi` Exactness
-- ============================================================================

private theorem u64_toNat_lt (x : UInt64) : x.toNat < 2 ^ 64 := x.toBitVec.isLt

private theorem u64_ext {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.toNat_inj.mp h

private theorem nat_toUInt64_toNat (n : Nat) : n.toUInt64.toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat

private theorem u64_le_refl (a : UInt64) : a ≤ a := UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
private theorem u64_le_trans {a b c : UInt64} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp h1) (UInt64.le_iff_toNat_le.mp h2))
private theorem u64_le_of_lt {a b : UInt64} (h : a < b) : a ≤ b :=
  UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h))
private theorem u64_lt_of_not_le {a b : UInt64} (h : ¬ b ≤ a) : a < b :=
  UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le (fun hle => h (UInt64.le_iff_toNat_le.mpr hle)))
private theorem u64_le_of_not_lt {a b : UInt64} (h : ¬ a < b) : b ≤ a :=
  UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)))

private theorem list_forIn_yield_foldl {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun a b => ForInStep.yield (f a b)) =
      l.foldl (fun b a => f a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons, List.foldl_cons, Bind.bind]
    exact ih (f a init)

theorem fast_mulHi_toNat (a b : UInt64) :
    (Fast.mulHi a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold Fast.mulHi
  have ha : a.toNat < 2 ^ 64 := u64_toNat_lt a
  have hb : b.toNat < 2 ^ 64 := u64_toNat_lt b
  have hmask : ∀ x : UInt64, (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % 2 ^ 32 := by
    intro x
    have h1 : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
    rw [UInt64.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod]
  have hshr : ∀ x : UInt64, (x >>> (32 : UInt64)).toNat = x.toNat / 2 ^ 32 := by
    intro x
    rw [UInt64.toNat_shiftRight]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftRight_eq_div_pow]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, hmask, hshr]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hsq : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have ha0 : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : a.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hb0 : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hmul_le : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    intro x y hx hy
    exact Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)
  have hmax32sq : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
  have hmax32div : (2 ^ 32 - 1) * (2 ^ 32 - 1) / 2 ^ 32 = 2 ^ 32 - 2 := by decide
  have h00_le := hmul_le _ _ ha0 hb0
  have h01_le := hmul_le _ _ ha0 hb1
  have h10_le := hmul_le _ _ ha1 hb0
  have h11_le := hmul_le _ _ ha1 hb1
  have h00 : a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) < 2 ^ 64 := by omega
  have h01 : a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) < 2 ^ 64 := by omega
  have h10 : a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) < 2 ^ 64 := by omega
  have h11 : a.toNat / 2 ^ 32 * (b.toNat / 2 ^ 32) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h00, Nat.mod_eq_of_lt h01, Nat.mod_eq_of_lt h10, Nat.mod_eq_of_lt h11]
  have h00d : a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) / 2 ^ 32 ≤ 2 ^ 32 - 2 :=
    Nat.le_trans (Nat.div_le_div_right h00_le) (by omega)
  have h01d : a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) / 2 ^ 32 ≤ 2 ^ 32 - 2 :=
    Nat.le_trans (Nat.div_le_div_right h01_le) (by omega)
  have h10d : a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) / 2 ^ 32 ≤ 2 ^ 32 - 2 :=
    Nat.le_trans (Nat.div_le_div_right h10_le) (by omega)
  have h01m : a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h10m : a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmid1 : a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) / 2 ^ 32 +
      a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) % 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hmid1]
  have hmid2 : a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) / 2 ^ 32 +
      a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) % 2 ^ 32 +
      a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) % 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hmid2]
  have ea := Nat.div_add_mod a.toNat (2 ^ 32)
  have eb := Nat.div_add_mod b.toNat (2 ^ 32)
  have e00 := Nat.div_add_mod (a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32)) (2 ^ 32)
  have e01 := Nat.div_add_mod (a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32)) (2 ^ 32)
  have e10 := Nat.div_add_mod (a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32)) (2 ^ 32)
  generalize hmid_def :
    a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) / 2 ^ 32 +
    a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) % 2 ^ 32 +
    a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) % 2 ^ 32 = mid
  have em := Nat.div_add_mod mid (2 ^ 32)
  have hmid_div : mid / 2 ^ 32 ≤ 2 := by omega
  have hconst : (2 ^ 32 - 1) * (2 ^ 32 - 1) + (2 ^ 32 - 2) + (2 ^ 32 - 2) + 2 < 2 ^ 64 := by decide
  have hs1 : a.toNat / 2 ^ 32 * (b.toNat / 2 ^ 32) +
      a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) / 2 ^ 32 < 2 ^ 64 := by omega
  have hs2 : a.toNat / 2 ^ 32 * (b.toNat / 2 ^ 32) +
      a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) / 2 ^ 32 +
      a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) / 2 ^ 32 < 2 ^ 64 := by omega
  have hs3 : a.toNat / 2 ^ 32 * (b.toNat / 2 ^ 32) +
      a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) / 2 ^ 32 +
      a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) / 2 ^ 32 + mid / 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2, Nat.mod_eq_of_lt hs3]
  have hr0 : a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hrm : mid % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hlo : mid % 2 ^ 32 * 2 ^ 32 + a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) % 2 ^ 32 < 2 ^ 64 := by
    have h1 : mid % 2 ^ 32 * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hrm)
    have h2 : (2 ^ 32 - 1) * 2 ^ 32 + 2 ^ 32 = 2 ^ 64 := by decide
    exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_of_le_of_lt h1 hr0) h2
  have halg : ∀ B a1 a0 b1 b0 q00 r00 q01 r01 q10 r10 m qm rm' : Nat,
      B * q00 + r00 = a0 * b0 →
      B * q01 + r01 = a0 * b1 →
      B * q10 + r10 = a1 * b0 →
      q00 + r01 + r10 = m →
      B * qm + rm' = m →
      (B * a1 + a0) * (B * b1 + b0) = (B * B) * (a1 * b1 + q01 + q10 + qm) + (rm' * B + r00) := by
    intro B a1 a0 b1 b0 q00 r00 q01 r01 q10 r10 m qm rm' h0 h1 h2 h3 h4
    grind
  have hsplit := halg (2 ^ 32) (a.toNat / 2 ^ 32) (a.toNat % 2 ^ 32) (b.toNat / 2 ^ 32) (b.toNat % 2 ^ 32)
    (a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) / 2 ^ 32) (a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32) % 2 ^ 32)
    (a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) / 2 ^ 32) (a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32) % 2 ^ 32)
    (a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) / 2 ^ 32) (a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32) % 2 ^ 32)
    mid (mid / 2 ^ 32) (mid % 2 ^ 32) e00 e01 e10 hmid_def em
  rw [ea, eb, hsq] at hsplit
  rw [hsplit, Nat.mul_add_div (by decide : 0 < 2 ^ 64), Nat.div_eq_of_lt hlo, Nat.add_zero]

theorem fast_mulHi_eq_zero_iff (a b : UInt64) :
    Fast.mulHi a b = 0 ↔ a.toNat * b.toNat < 2 ^ 64 := by
  constructor
  · intro h
    have h0 : (Fast.mulHi a b).toNat = 0 := by rw [h]; rfl
    rw [fast_mulHi_toNat] at h0
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    omega
  · intro h
    apply u64_ext
    change (Fast.mulHi a b).toNat = (0 : UInt64).toNat
    rw [fast_mulHi_toNat, Nat.div_eq_of_lt h]
    rfl

theorem u64SubSat_toNat (a b : UInt64) :
    (Move.Gas.u64SubSat a b).toNat = a.toNat - b.toNat := by
  unfold Move.Gas.u64SubSat
  split
  · rename_i h
    have hlt : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp h
    have : a.toNat - b.toNat = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    rw [this]; rfl
  · rename_i h
    have hge : b ≤ a := u64_le_of_not_lt h
    exact UInt64.toNat_sub_of_le a b hge

theorem u64SubSat_le (a b : UInt64) : Move.Gas.u64SubSat a b ≤ a := by
  rw [UInt64.le_iff_toNat_le, u64SubSat_toNat]
  exact Nat.sub_le _ _

theorem u64MulSat_toNat (a b : UInt64) :
    (Move.Gas.u64MulSat a b).toNat = min (a.toNat * b.toNat) (2 ^ 64 - 1) := by
  unfold Move.Gas.u64MulSat
  by_cases h : Fast.mulHi a b = 0
  · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : a.toNat * b.toNat < 2 ^ 64 := (fast_mulHi_eq_zero_iff a b).mp h
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hlt]
    omega
  · have hne : (Fast.mulHi a b != 0) = true := bne_iff_ne.mpr h
    simp only [hne, ↓reduceIte]
    have hge : ¬ a.toNat * b.toNat < 2 ^ 64 := fun hlt => h ((fast_mulHi_eq_zero_iff a b).mpr hlt)
    have hmax : Move.Gas.MAX_U64.toNat = 2 ^ 64 - 1 := by decide
    rw [hmax]
    omega

theorem u64MulSat_mono {a1 a2 b1 b2 : UInt64} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    Move.Gas.u64MulSat a1 b1 ≤ Move.Gas.u64MulSat a2 b2 := by
  rw [UInt64.le_iff_toNat_le, u64MulSat_toNat, u64MulSat_toNat]
  have hmul : a1.toNat * b1.toNat ≤ a2.toNat * b2.toNat :=
    Nat.mul_le_mul (UInt64.le_iff_toNat_le.mp ha) (UInt64.le_iff_toNat_le.mp hb)
  omega

-- ============================================================================
-- 2. Exact 128-bit Restoring Division (`senderRebate`, `packageReadInternalGas`)
-- ============================================================================

private def divStep (divisor lo : UInt64) (i : Nat) (st : UInt64 × UInt64) : UInt64 × UInt64 :=
  let (rem, q) := st
  let bit := (lo >>> (63 - i).toUInt64) &&& 1
  let carry := (rem >>> 63) &&& 1
  let rem1 := (rem <<< 1) ||| bit
  let q1 := q <<< 1
  if carry != 0 || rem1 >= divisor then (rem1 - divisor, q1 ||| 1)
  else (rem1, q1)

private theorem nat_or_bit_of_even (x b : Nat) (hx : x % 2 = 0) (hb : b < 2) :
    (x ||| b) = x + b := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with rfl | rfl
  · simp
  · have hdiv := Nat.div_add_mod (x ||| 1) 2
    have hd2 : (x ||| 1) / 2 = x / 2 := by
      have : (x ||| 1) / 2 = (x ||| 1) >>> 1 := by rw [Nat.shiftRight_eq_div_pow]
      rw [this, Nat.shiftRight_or_distrib]
      have h1 : (1 : Nat) >>> 1 = 0 := rfl
      rw [h1, Nat.or_zero, Nat.shiftRight_eq_div_pow]
    have hm2 : (x ||| 1) % 2 = 1 := by
      have : (x ||| 1) % 2 = (x ||| 1) &&& 1 := (Nat.and_one_is_mod _).symm
      rw [this, Nat.and_or_distrib_right]
      have hx0 : x &&& 1 = 0 := by rw [Nat.and_one_is_mod]; omega
      rw [hx0]; decide
    omega

private theorem divStep_invariant (divisor lo : UInt64) (hd : divisor.toNat > 0)
    (i : Nat) (hi_lt : i < 64) (rem q : UInt64)
    (hrem : rem.toNat < divisor.toNat) (hq : q.toNat < 2 ^ i) :
    let (rem', q') := divStep divisor lo i (rem, q)
    let bit := (lo.toNat / 2 ^ (63 - i)) % 2
    rem'.toNat < divisor.toNat ∧
    q'.toNat < 2 ^ (i + 1) ∧
    (rem'.toNat = (2 * rem.toNat + bit) % divisor.toNat) ∧
    (q'.toNat = 2 * q.toNat + (2 * rem.toNat + bit) / divisor.toNat) := by
  have hd_lt : divisor.toNat < 2 ^ 64 := u64_toNat_lt divisor
  have hrem_lt : rem.toNat < 2 ^ 64 := u64_toNat_lt rem
  have hbit_toNat : ((lo >>> (63 - i).toUInt64) &&& (1 : UInt64)).toNat = (lo.toNat / 2 ^ (63 - i)) % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    have h1 : (1 : UInt64).toNat = 2 ^ 1 - 1 := by decide
    have hsh : ((63 - i).toUInt64).toNat % 64 = 63 - i := by
      rw [nat_toUInt64_toNat, Nat.mod_eq_of_lt (by omega : 63 - i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.and_two_pow_sub_one_eq_mod, hsh, Nat.shiftRight_eq_div_pow]
  have hbit_lt : (lo.toNat / 2 ^ (63 - i)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcarry_toNat : ((rem >>> (63 : UInt64)) &&& (1 : UInt64)).toNat = rem.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    have h1 : (1 : UInt64).toNat = 2 ^ 1 - 1 := by decide
    have hsh : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h1, Nat.and_two_pow_sub_one_eq_mod, hsh, Nat.shiftRight_eq_div_pow]
    have : rem.toNat / 2 ^ 63 < 2 := by
      have : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      omega
    exact Nat.mod_eq_of_lt this
  have hrem1_toNat : ((rem <<< (1 : UInt64)) ||| ((lo >>> (63 - i).toUInt64) &&& (1 : UInt64))).toNat =
      (2 * rem.toNat + (lo.toNat / 2 ^ (63 - i)) % 2) % 2 ^ 64 := by
    have hl : (rem <<< (1 : UInt64)).toNat = (2 * rem.toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_shiftLeft]
      have : (1 : UInt64).toNat % 64 = 1 := by decide
      rw [this, Nat.shiftLeft_eq]
      simp [Nat.mul_comm]
    rw [UInt64.toNat_or, hl, hbit_toNat]
    have heven : (2 * rem.toNat) % 2 ^ 64 % 2 = 0 := by
      have : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      omega
    rw [nat_or_bit_of_even _ _ heven hbit_lt]
    have : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    omega
  have hq1_toNat : (q <<< (1 : UInt64)).toNat = 2 * q.toNat := by
    rw [UInt64.toNat_shiftLeft]
    have h1 : (1 : UInt64).toNat % 64 = 1 := by decide
    rw [h1, Nat.shiftLeft_eq]
    have hpow : 2 ^ (i + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : q.toNat * 2 ^ 1 < 2 ^ 64 := by
      have : q.toNat * 2 < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
      omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  have hq1_or_1 : ((q <<< (1 : UInt64)) ||| (1 : UInt64)).toNat = 2 * q.toNat + 1 := by
    rw [UInt64.toNat_or, hq1_toNat]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1]
    exact nat_or_bit_of_even (2 * q.toNat) 1 (by omega) (by decide)
  unfold divStep
  dsimp only
  have hcarry_iff : (((rem >>> (63 : UInt64)) &&& (1 : UInt64)) != 0) = true ↔ rem.toNat ≥ 2 ^ 63 := by
    rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, hcarry_toNat]
    change rem.toNat / 2 ^ 63 ≠ 0 ↔ rem.toNat ≥ 2 ^ 63
    have : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
    omega
  have hcond_iff : ((((rem >>> (63 : UInt64)) &&& (1 : UInt64)) != 0) ||
      (((rem <<< (1 : UInt64)) ||| ((lo >>> (63 - i).toUInt64) &&& (1 : UInt64))) ≥ divisor)) = true ↔
      2 * rem.toNat + (lo.toNat / 2 ^ (63 - i)) % 2 ≥ divisor.toNat := by
    simp only [Bool.or_eq_true, hcarry_iff, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, hrem1_toNat]
    have h64_2 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    constructor
    · rintro (hc | hge)
      · omega
      · have : (2 * rem.toNat + (lo.toNat / 2 ^ (63 - i)) % 2) % 2 ^ 64 ≤
            2 * rem.toNat + (lo.toNat / 2 ^ (63 - i)) % 2 := Nat.mod_le _ _
        omega
    · intro hge
      by_cases hc : rem.toNat ≥ 2 ^ 63
      · exact Or.inl hc
      · right
        have hlt64 : 2 * rem.toNat + (lo.toNat / 2 ^ (63 - i)) % 2 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt64]
        omega
  generalize hB : (lo.toNat / 2 ^ (63 - i)) % 2 = bit at hbit_lt hrem1_toNat hcond_iff ⊢
  have h2rem_lt : 2 * rem.toNat + bit < 2 * divisor.toNat := by omega
  by_cases hge : 2 * rem.toNat + bit ≥ divisor.toNat
  · have hcond : ((((rem >>> (63 : UInt64)) &&& (1 : UInt64)) != 0) ||
        (((rem <<< (1 : UInt64)) ||| ((lo >>> (63 - i).toUInt64) &&& (1 : UInt64))) ≥ divisor)) = true :=
      hcond_iff.mpr hge
    simp only [hcond, ↓reduceIte]
    have hsub_toNat : (((rem <<< (1 : UInt64)) ||| ((lo >>> (63 - i).toUInt64) &&& (1 : UInt64))) - divisor).toNat =
        2 * rem.toNat + bit - divisor.toNat := by
      rw [UInt64.toNat_sub, hrem1_toNat]
      have h64_2 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
      by_cases hlt64 : 2 * rem.toNat + bit < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hlt64]
        omega
      · have hmod : (2 * rem.toNat + bit) % 2 ^ 64 = 2 * rem.toNat + bit - 2 ^ 64 := by omega
        rw [hmod]
        omega
    rw [hsub_toNat, hq1_or_1]
    have heq_split : 2 * rem.toNat + bit = divisor.toNat * 1 + (2 * rem.toNat + bit - divisor.toNat) := by omega
    have hlt_sub : 2 * rem.toNat + bit - divisor.toNat < divisor.toNat := by omega
    have hdiv1 : (2 * rem.toNat + bit) / divisor.toNat = 1 := by
      have h := Nat.mul_add_div hd 1 (2 * rem.toNat + bit - divisor.toNat)
      rw [← heq_split, Nat.div_eq_of_lt hlt_sub] at h
      omega
    have hmod1 : (2 * rem.toNat + bit) % divisor.toNat = 2 * rem.toNat + bit - divisor.toNat := by
      have h := Nat.mul_add_mod divisor.toNat 1 (2 * rem.toNat + bit - divisor.toNat)
      rw [← heq_split, Nat.mod_eq_of_lt hlt_sub] at h
      exact h
    rw [hdiv1, hmod1, Nat.pow_succ]
    omega
  · have hcond : ((((rem >>> (63 : UInt64)) &&& (1 : UInt64)) != 0) ||
        (((rem <<< (1 : UInt64)) ||| ((lo >>> (63 - i).toUInt64) &&& (1 : UInt64))) ≥ divisor)) = false := by
      cases h : ((((rem >>> (63 : UInt64)) &&& (1 : UInt64)) != 0) ||
        (((rem <<< (1 : UInt64)) ||| ((lo >>> (63 - i).toUInt64) &&& (1 : UInt64))) ≥ divisor))
      · rfl
      · exact absurd (hcond_iff.mp h) hge
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hlt64 : 2 * rem.toNat + bit < 2 ^ 64 := by omega
    rw [hrem1_toNat, Nat.mod_eq_of_lt hlt64, hq1_toNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), Nat.pow_succ]
    omega

private theorem divLoop_range'_spec (divisor lo hi : UInt64) (hd : divisor.toNat > 0)
    (hhi : hi.toNat < divisor.toNat) :
    ∀ k ≤ 64,
      let (rem, q) := (List.range' 0 k 1).foldl (fun st i => divStep divisor lo i st) (hi, 0)
      rem.toNat < divisor.toNat ∧
      q.toNat < 2 ^ k ∧
      rem.toNat = (hi.toNat * 2 ^ k + lo.toNat / 2 ^ (64 - k)) % divisor.toNat ∧
      q.toNat = (hi.toNat * 2 ^ k + lo.toNat / 2 ^ (64 - k)) / divisor.toNat := by
  intro k hk
  induction k with
  | zero =>
    simp only [List.range', List.foldl_nil]
    have hlo : lo.toNat < 2 ^ 64 := u64_toNat_lt lo
    have hdiv0 : lo.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlo
    simp [hdiv0, Nat.mod_eq_of_lt hhi, Nat.div_eq_of_lt hhi, hhi]
  | succ k' ih =>
    obtain ⟨hrem, hq, hrem_eq, hq_eq⟩ := ih (by omega)
    have hrange : List.range' 0 (k' + 1) 1 = List.range' 0 k' 1 ++ [k'] := by
      have := List.range'_append (s := 0) (m := k') (n := 1) (step := 1)
      simpa using this.symm
    rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hr', hq', hr'_eq, hq'_eq⟩ :=
      divStep_invariant divisor lo hd k' (by omega)
        ((List.range' 0 k' 1).foldl (fun st i => divStep divisor lo i st) (hi, 0)).1
        ((List.range' 0 k' 1).foldl (fun st i => divStep divisor lo i st) (hi, 0)).2 hrem hq
    have hdiv_step : 2 * (lo.toNat / 2 ^ (64 - k')) + (lo.toNat / 2 ^ (63 - k')) % 2 =
        lo.toNat / 2 ^ (64 - (k' + 1)) := by
      have h1 : 64 - k' = (63 - k') + 1 := by omega
      have h2 : 64 - (k' + 1) = 63 - k' := by omega
      rw [h1, h2, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have := Nat.div_add_mod (lo.toNat / 2 ^ (63 - k')) 2
      omega
    have hV_next : hi.toNat * 2 ^ (k' + 1) + lo.toNat / 2 ^ (64 - (k' + 1)) =
        2 * (hi.toNat * 2 ^ k' + lo.toNat / 2 ^ (64 - k')) + (lo.toNat / 2 ^ (63 - k')) % 2 := by
      have hp : hi.toNat * 2 ^ (k' + 1) = 2 * (hi.toNat * 2 ^ k') := by
        rw [Nat.pow_succ]; grind
      omega
    generalize hV : hi.toNat * 2 ^ k' + lo.toNat / 2 ^ (64 - k') = V at hrem_eq hq_eq hV_next
    generalize hb : (lo.toNat / 2 ^ (63 - k')) % 2 = b at hr'_eq hq'_eq hV_next
    have eV := Nat.div_add_mod V divisor.toNat
    have h2V : 2 * V + b = divisor.toNat * (2 * (V / divisor.toNat)) + (2 * (V % divisor.toNat) + b) := by
      have : 2 * (divisor.toNat * (V / divisor.toNat) + V % divisor.toNat) =
          divisor.toNat * (2 * (V / divisor.toNat)) + 2 * (V % divisor.toNat) := by grind
      omega
    refine ⟨hr', hq', ?_, ?_⟩
    · rw [hr'_eq, hrem_eq, hV_next, h2V, Nat.mul_add_mod]
    · rw [hq'_eq, hq_eq, hrem_eq, hV_next, h2V, Nat.mul_add_div hd]

private theorem divLoop_forIn_eq_foldl (divisor lo : UInt64) (l : List Nat) (init : UInt64 × UInt64) :
    forIn (m := Id) l init (fun i __s =>
      if (__s.fst >>> 63 &&& 1 != 0 || decide (__s.fst <<< 1 ||| lo >>> (63 - i).toUInt64 &&& 1 ≥ divisor)) = true then
        ForInStep.yield ((__s.fst <<< 1 ||| lo >>> (63 - i).toUInt64 &&& 1) - divisor, __s.snd <<< 1 ||| 1)
      else
        ForInStep.yield (__s.fst <<< 1 ||| lo >>> (63 - i).toUInt64 &&& 1, __s.snd <<< 1)) =
    l.foldl (fun st i => divStep divisor lo i st) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.forIn_cons, List.foldl_cons, Bind.bind]
    have hstep :
        (if (init.fst >>> 63 &&& 1 != 0 ||
            decide (init.fst <<< 1 ||| lo >>> (63 - a).toUInt64 &&& 1 ≥ divisor)) = true then
          ForInStep.yield ((init.fst <<< 1 ||| lo >>> (63 - a).toUInt64 &&& 1) - divisor, init.snd <<< 1 ||| 1)
        else
          ForInStep.yield (init.fst <<< 1 ||| lo >>> (63 - a).toUInt64 &&& 1, init.snd <<< 1)) =
        ForInStep.yield (divStep divisor lo a init) := by
      unfold divStep
      dsimp only
      exact (apply_ite ForInStep.yield _ _ _).symm
    rw [hstep]
    exact ih (divStep divisor lo a init)

/-- Master theorem for the 128-bit restoring division `((a * b) + addend) / divisor`
(saturating to `MAX_U64`) used by `senderRebate` and `packageReadInternalGas`. -/
private theorem mulAddDiv_spec (a b addend divisor : UInt64) (hd : divisor.toNat > 0) :
    (let lo0 := a * b
     let hi0 := Fast.mulHi a b
     let lo := lo0 + addend
     let hi := hi0 + (if lo < lo0 then 1 else 0)
     if hi >= divisor then Move.Gas.MAX_U64
     else Id.run do
       let mut rem : UInt64 := hi
       let mut q : UInt64 := 0
       for i in [0:64] do
         let bit := (lo >>> (63 - i).toUInt64) &&& 1
         let carry := (rem >>> 63) &&& 1
         rem := (rem <<< 1) ||| bit
         q := q <<< 1
         if carry != 0 || rem >= divisor then
           rem := rem - divisor
           q := q ||| 1
       return q).toNat =
      min ((a.toNat * b.toNat + addend.toNat) / divisor.toNat) (2 ^ 64 - 1) := by
  dsimp only
  generalize hlo0_def : a * b = lo0
  generalize hhi0_def : Fast.mulHi a b = hi0
  generalize hlo_def : lo0 + addend = lo
  generalize hhi_def : hi0 + (if lo < lo0 then (1 : UInt64) else 0) = hi
  have hprod : a.toNat * b.toNat = hi0.toNat * 2 ^ 64 + lo0.toNat := by
    have hhi0 : hi0.toNat = a.toNat * b.toNat / 2 ^ 64 := by rw [← hhi0_def]; exact fast_mulHi_toNat _ _
    have hlo0 : lo0.toNat = a.toNat * b.toNat % 2 ^ 64 := by rw [← hlo0_def]; exact UInt64.toNat_mul _ _
    rw [hhi0, hlo0, Nat.mul_comm _ (2 ^ 64)]
    exact (Nat.div_add_mod _ _).symm
  have hhi0_lt : hi0.toNat < 2 ^ 64 - 1 := by
    have ha := u64_toNat_lt a
    have hb := u64_toNat_lt b
    have hhi0 : hi0.toNat = a.toNat * b.toNat / 2 ^ 64 := by rw [← hhi0_def]; exact fast_mulHi_toNat _ _
    have h1 : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
    have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) < (2 ^ 64 - 1) * 2 ^ 64 :=
      Nat.mul_lt_mul_of_pos_left (by decide) (by decide)
    have h2' : (2 ^ 64 - 1) * (2 ^ 64 - 1) / 2 ^ 64 < 2 ^ 64 - 1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
    have h3 := Nat.div_le_div_right (c := 2 ^ 64) h1
    omega
  have hlo0_lt := u64_toNat_lt lo0
  have hadd_lt := u64_toNat_lt addend
  have hsum : a.toNat * b.toNat + addend.toNat = hi.toNat * 2 ^ 64 + lo.toNat := by
    rw [hprod]
    by_cases hwrap : lo0.toNat + addend.toNat < 2 ^ 64
    · have hlo_eq : lo.toNat = lo0.toNat + addend.toNat := by
        rw [← hlo_def, UInt64.toNat_add, Nat.mod_eq_of_lt hwrap]
      have hnotlt : ¬ (lo < lo0) := fun h => by
        have := UInt64.lt_iff_toNat_lt.mp h; omega
      have hhi_eq : hi.toNat = hi0.toNat := by
        rw [← hhi_def]
        simp only [hnotlt, ↓reduceIte, UInt64.add_zero]
      rw [hlo_eq, hhi_eq]; omega
    · have hlo_eq : lo.toNat = lo0.toNat + addend.toNat - 2 ^ 64 := by
        rw [← hlo_def, UInt64.toNat_add]; omega
      have hlt : lo < lo0 := UInt64.lt_iff_toNat_lt.mpr (by omega)
      have hhi_eq : hi.toNat = hi0.toNat + 1 := by
        rw [← hhi_def]
        simp only [hlt, ↓reduceIte]
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hlo_eq, hhi_eq]
      have : (hi0.toNat + 1) * 2 ^ 64 = hi0.toNat * 2 ^ 64 + 2 ^ 64 := by grind
      omega
  split
  · rename_i hsat
    have hge : hi.toNat ≥ divisor.toNat := UInt64.le_iff_toNat_le.mp hsat
    have hmax : Move.Gas.MAX_U64.toNat = 2 ^ 64 - 1 := by decide
    rw [hmax, hsum]
    have : (hi.toNat * 2 ^ 64 + lo.toNat) / divisor.toNat ≥ 2 ^ 64 := by
      have h1 : divisor.toNat * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 + lo.toNat :=
        Nat.le_trans (Nat.mul_le_mul_right (2 ^ 64) hge) (Nat.le_add_right _ _)
      have h2 : (divisor.toNat * 2 ^ 64) / divisor.toNat = 2 ^ 64 := Nat.mul_div_cancel_left _ hd
      have h3 := Nat.div_le_div_right (c := divisor.toNat) h1
      rw [h2] at h3
      exact h3
    omega
  · rename_i hsat
    have hhi_lt : hi.toNat < divisor.toNat :=
      UInt64.lt_iff_toNat_lt.mp (u64_lt_of_not_le hsat)
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
    rw [divLoop_forIn_eq_foldl]
    have hsz : ([:64] : Std.Legacy.Range).size = 64 := by decide
    rw [hsz]
    have hspec := divLoop_range'_spec divisor lo hi hd hhi_lt 64 (Nat.le_refl 64)
    dsimp only at hspec
    obtain ⟨_, hq_lt, _, hq_eq⟩ := hspec
    rw [hq_eq] at hq_lt ⊢
    rw [hsum]
    simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hq_lt ⊢
    exact (Nat.min_eq_left (Nat.le_sub_one_of_lt hq_lt)).symm

/-- Exact 128-bit specification of `senderRebate`:
`senderRebate r rate = min ((r * rate + 5000) / 10000) (2^64 - 1)`. -/
theorem senderRebate_toNat (storageRebate rate : UInt64) :
    (senderRebate storageRebate rate).toNat =
      min ((storageRebate.toNat * rate.toNat + 5000) / 10000) (2 ^ 64 - 1) :=
  mulAddDiv_spec storageRebate rate 5000 10000 (by decide)

/-- Universal bound: for ANY `storageRebate : UInt64` and ANY `rate ≤ 10000` (e.g. Sui mainnet 9900 bps),
`senderRebate storageRebate rate ≤ storageRebate`. Zero overflow and zero over-refund! -/
theorem senderRebate_le_storageRebate (storageRebate rate : UInt64) (hrate : rate ≤ 10000) :
    senderRebate storageRebate rate ≤ storageRebate := by
  rw [UInt64.le_iff_toNat_le, senderRebate_toNat]
  have hr : rate.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp hrate
  have hmul : storageRebate.toNat * rate.toNat ≤ storageRebate.toNat * 10000 :=
    Nat.mul_le_mul_left _ hr
  have hdiv : (storageRebate.toNat * rate.toNat + 5000) / 10000 ≤ storageRebate.toNat := by
    have : (storageRebate.toNat * 10000 + 5000) / 10000 = storageRebate.toNat := by omega
    have hle := Nat.div_le_div_right (c := 10000)
      (by omega : storageRebate.toNat * rate.toNat + 5000 ≤ storageRebate.toNat * 10000 + 5000)
    omega
  omega

/-- `senderRebate` is monotonically non-decreasing in both `storageRebate` and `rate`. -/
theorem senderRebate_mono {r1 r2 rate1 rate2 : UInt64} (hr : r1 ≤ r2) (hrate : rate1 ≤ rate2) :
    senderRebate r1 rate1 ≤ senderRebate r2 rate2 := by
  rw [UInt64.le_iff_toNat_le, senderRebate_toNat, senderRebate_toNat]
  have h1 : r1.toNat * rate1.toNat ≤ r2.toNat * rate2.toNat :=
    Nat.mul_le_mul (UInt64.le_iff_toNat_le.mp hr) (UInt64.le_iff_toNat_le.mp hrate)
  have h2 := Nat.div_le_div_right (c := 10000)
    (by omega : r1.toNat * rate1.toNat + 5000 ≤ r2.toNat * rate2.toNat + 5000)
  omega

/-- At zero storage rebate, `senderRebate 0 rate = 0` for any rate. -/
theorem senderRebate_zero (rate : UInt64) : senderRebate 0 rate = 0 := by
  apply u64_ext
  change (senderRebate 0 rate).toNat = (0 : UInt64).toNat
  rw [senderRebate_toNat]
  simp

/-- At 100% rate (`10000` bps), `senderRebate` returns the full `storageRebate` exactly. -/
theorem senderRebate_full_rate (storageRebate : UInt64) :
    senderRebate storageRebate 10000 = storageRebate := by
  apply u64_ext
  change (senderRebate storageRebate 10000).toNat = storageRebate.toNat
  rw [senderRebate_toNat]
  have hlt := u64_toNat_lt storageRebate
  have h10000 : (10000 : UInt64).toNat = 10000 := rfl
  rw [h10000]
  omega

/-- Exact 128-bit ceiling-division specification of `packageReadInternalGas`:
`packageReadInternalGas size costPerKb = min ((size * costPerKb + 1023) / 1024) (2^64 - 1)`. -/
theorem packageReadInternalGas_toNat (size costPerKb : UInt64) :
    (packageReadInternalGas size costPerKb).toNat =
      min ((size.toNat * costPerKb.toNat + 1023) / 1024) (2 ^ 64 - 1) :=
  mulAddDiv_spec size costPerKb 1023 1024 (by decide)

theorem packageReadInternalGas_zero (costPerKb : UInt64) :
    packageReadInternalGas 0 costPerKb = 0 := by
  apply u64_ext
  change (packageReadInternalGas 0 costPerKb).toNat = (0 : UInt64).toNat
  rw [packageReadInternalGas_toNat]
  simp

theorem packageReadInternalGas_mono {s1 s2 c1 c2 : UInt64} (hs : s1 ≤ s2) (hc : c1 ≤ c2) :
    packageReadInternalGas s1 c1 ≤ packageReadInternalGas s2 c2 := by
  rw [UInt64.le_iff_toNat_le, packageReadInternalGas_toNat, packageReadInternalGas_toNat]
  have h1 : s1.toNat * c1.toNat ≤ s2.toNat * c2.toNat :=
    Nat.mul_le_mul (UInt64.le_iff_toNat_le.mp hs) (UInt64.le_iff_toNat_le.mp hc)
  have h2 := Nat.div_le_div_right (c := 1024)
    (by omega : s1.toNat * c1.toNat + 1023 ≤ s2.toNat * c2.toNat + 1023)
  omega

-- ============================================================================
-- 3. `StorageGas` Conservation & Overflow Safety
-- ============================================================================

theorem storageGas_reset_preserves_prices (s : StorageGas) :
    s.reset.perObject = #[] ∧
    s.reset.totalStorageCost = 0 ∧
    s.reset.totalStorageRebate = 0 ∧
    s.reset.unmeteredStorageRebate = 0 ∧
    s.reset.storageGasPrice = s.storageGasPrice ∧
    s.reset.storagePerByteCost = s.storagePerByteCost := by
  simp [StorageGas.reset]

/-- Unmetered `StorageGas.trackMutation`: rejects overflow leaving state unchanged,
otherwise returns `some 0` and conserves exact `unmeteredStorageRebate` addition. -/
theorem storageGas_trackMutation_unmetered (s : StorageGas) (id : ByteArray)
    (newSize storageRebate : UInt64) :
    match s.trackMutation id newSize storageRebate true with
    | (s', none) =>
      s' = s ∧ s.unmeteredStorageRebate.toNat + storageRebate.toNat ≥ 2 ^ 64
    | (s', some cost) =>
      cost = 0 ∧
      s'.unmeteredStorageRebate.toNat = s.unmeteredStorageRebate.toNat + storageRebate.toNat ∧
      s'.totalStorageCost = s.totalStorageCost ∧
      s'.totalStorageRebate = s.totalStorageRebate ∧
      s'.perObject = s.perObject := by
  unfold StorageGas.trackMutation
  simp only [↓reduceIte]
  have ha := u64_toNat_lt s.unmeteredStorageRebate
  have hb := u64_toNat_lt storageRebate
  by_cases h : s.unmeteredStorageRebate + storageRebate < s.unmeteredStorageRebate
  · simp only [h, ↓reduceIte, true_and]
    have hlt : (s.unmeteredStorageRebate + storageRebate).toNat < s.unmeteredStorageRebate.toNat :=
      UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_add] at hlt
    omega
  · simp only [h, ↓reduceIte, true_and, and_true]
    have hge : s.unmeteredStorageRebate.toNat ≤ (s.unmeteredStorageRebate + storageRebate).toNat :=
      UInt64.le_iff_toNat_le.mp (u64_le_of_not_lt h)
    rw [UInt64.toNat_add] at hge
    have hno : s.unmeteredStorageRebate.toNat + storageRebate.toNat < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hno]

/-- Metered `StorageGas.trackMutation`: on failure leaves `s` untouched; on success
computes exact non-overflowing `cost = newSize * storagePerByteCost * storageGasPrice`,
strictly conserves `totalStorageCost` and `totalStorageRebate`, and appends the object record. -/
theorem storageGas_trackMutation_metered (s : StorageGas) (id : ByteArray)
    (newSize storageRebate : UInt64) :
    match s.trackMutation id newSize storageRebate false with
    | (s', none) => s' = s
    | (s', some cost) =>
      cost.toNat = newSize.toNat * s.storagePerByteCost.toNat * s.storageGasPrice.toNat ∧
      s'.totalStorageCost.toNat = s.totalStorageCost.toNat + cost.toNat ∧
      s'.totalStorageRebate.toNat = s.totalStorageRebate.toNat + storageRebate.toNat ∧
      s'.perObject = s.perObject.push ⟨id, cost, storageRebate, newSize⟩ := by
  unfold StorageGas.trackMutation
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : Fast.mulHi newSize s.storagePerByteCost != 0
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hm1 : Fast.mulHi newSize s.storagePerByteCost = 0 := by
      simpa [bne_iff_ne] using h1
    have hlt1 : newSize.toNat * s.storagePerByteCost.toNat < 2 ^ 64 :=
      (fast_mulHi_eq_zero_iff _ _).mp hm1
    have ha_eq : (newSize * s.storagePerByteCost).toNat = newSize.toNat * s.storagePerByteCost.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hlt1]
    by_cases h2 : Fast.mulHi (newSize * s.storagePerByteCost) s.storageGasPrice != 0
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hm2 : Fast.mulHi (newSize * s.storagePerByteCost) s.storageGasPrice = 0 := by
        simpa [bne_iff_ne] using h2
      have hlt2 : (newSize * s.storagePerByteCost).toNat * s.storageGasPrice.toNat < 2 ^ 64 :=
        (fast_mulHi_eq_zero_iff _ _).mp hm2
      have hcost_eq : (newSize * s.storagePerByteCost * s.storageGasPrice).toNat =
          newSize.toNat * s.storagePerByteCost.toNat * s.storageGasPrice.toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hlt2, ha_eq]
      let cost := newSize * s.storagePerByteCost * s.storageGasPrice
      by_cases h3 : s.totalStorageCost + cost < s.totalStorageCost
      · simp [cost, h3]
      · simp only [cost, h3, ↓reduceIte]
        by_cases h4 : s.totalStorageRebate + storageRebate < s.totalStorageRebate
        · simp only [h4, ↓reduceIte]
        · simp only [h4, ↓reduceIte, and_true]
          have htc_ge : s.totalStorageCost.toNat ≤ (s.totalStorageCost + cost).toNat :=
            UInt64.le_iff_toNat_le.mp (u64_le_of_not_lt h3)
          have htr_ge : s.totalStorageRebate.toNat ≤ (s.totalStorageRebate + storageRebate).toNat :=
            UInt64.le_iff_toNat_le.mp (u64_le_of_not_lt h4)
          have htc_lt := u64_toNat_lt s.totalStorageCost
          have hcost_lt := u64_toNat_lt cost
          have htr_lt := u64_toNat_lt s.totalStorageRebate
          have hreb_lt := u64_toNat_lt storageRebate
          rw [UInt64.toNat_add] at htc_ge htr_ge
          have htc_no : s.totalStorageCost.toNat + cost.toNat < 2 ^ 64 := by omega
          have htr_no : s.totalStorageRebate.toNat + storageRebate.toNat < 2 ^ 64 := by omega
          refine ⟨hcost_eq, ?_, ?_⟩
          · rw [UInt64.toNat_add, Nat.mod_eq_of_lt htc_no]
          · rw [UInt64.toNat_add, Nat.mod_eq_of_lt htr_no]

-- ============================================================================
-- 4. `GasCostSummary` Exactness & `TxGasStatus` Conservation / Budget Bounds
-- ============================================================================

/-- Exact signed net-gas conservation formula whenever `computationCost + storageCost < 2^64`. -/
theorem netGasSigned_exact (g : GasCostSummary)
    (hnoWrap : g.computationCost.toNat + g.storageCost.toNat < 2 ^ 64) :
    let (isNeg, mag) := g.netGasSigned
    (if isNeg then -(mag.toNat : Int) else (mag.toNat : Int)) =
      (g.computationCost.toNat + g.storageCost.toNat : Int) - (g.storageRebate.toNat : Int) := by
  unfold GasCostSummary.netGasSigned
  have hused : (g.computationCost + g.storageCost).toNat =
      g.computationCost.toNat + g.storageCost.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hnoWrap]
  by_cases h : g.computationCost + g.storageCost ≥ g.storageRebate
  · simp only [h, ↓reduceIte]
    have hge : g.storageRebate ≤ g.computationCost + g.storageCost := h
    rw [UInt64.toNat_sub_of_le _ _ hge, hused]
    have hgeNat : g.storageRebate.toNat ≤ g.computationCost.toNat + g.storageCost.toNat := by
      have := UInt64.le_iff_toNat_le.mp hge; omega
    rw [Int.ofNat_sub hgeNat, Int.natCast_add]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have hlt : g.computationCost + g.storageCost < g.storageRebate := u64_lt_of_not_le h
    rw [UInt64.toNat_sub_of_le _ _ (u64_le_of_lt hlt), hused]
    have hltNat : g.computationCost.toNat + g.storageCost.toNat < g.storageRebate.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    rw [Int.ofNat_sub (Nat.le_of_lt hltNat), Int.natCast_add]
    omega

theorem gasCostSummary_zero_netGasSigned :
    GasCostSummary.zero.netGasSigned = (false, 0) := rfl

theorem gasCostSummary_encodeBcs_size (g : GasCostSummary) :
    g.encodeBcs.size = 32 := by
  unfold GasCostSummary.encodeBcs
  simp [Fast.push64, Fast.push32, Fast.push16, ByteArray.size_push]
  rfl

/-- Exact storage rebate conservation in `TxGasStatus.summary`:
for any `rebateRate ≤ 10000`, `summary.storageRebate + summary.nonRefundableStorageFee = totalStorageRebate`
with ZERO underflow and `summary.storageRebate ≤ totalStorageRebate`. -/
theorem txGasStatus_summary_rebate_conservation (s : TxGasStatus) (hrate : s.rebateRate ≤ 10000) :
    let g := s.summary
    g.storageRebate ≤ s.storage.totalStorageRebate ∧
    g.storageRebate.toNat + g.nonRefundableStorageFee.toNat = s.storage.totalStorageRebate.toNat := by
  unfold TxGasStatus.summary
  dsimp only
  have hle : senderRebate s.storage.totalStorageRebate s.rebateRate ≤ s.storage.totalStorageRebate :=
    senderRebate_le_storageRebate s.storage.totalStorageRebate s.rebateRate hrate
  refine ⟨hle, ?_⟩
  rw [UInt64.toNat_sub_of_le _ _ hle]
  have hleNat : (senderRebate s.storage.totalStorageRebate s.rebateRate).toNat ≤
      s.storage.totalStorageRebate.toNat := UInt64.le_iff_toNat_le.mp hle
  omega

/-- `derivedComputationCost` NEVER exceeds `gasBudget`! -/
theorem derivedComputationCost_le_gasBudget (s : TxGasStatus) :
    s.derivedComputationCost ≤ s.gasBudget := by
  unfold TxGasStatus.derivedComputationCost
  dsimp only
  have hcap : Move.Gas.u64SubSat s.gasBudget
      (Move.Gas.u64SubSat s.storage.totalStorageCost
        (senderRebate s.storage.totalStorageRebate s.rebateRate)) ≤ s.gasBudget :=
    u64SubSat_le _ _
  split
  · rename_i h
    exact u64_le_trans (u64_le_of_lt h) hcap
  · exact hcap

/-- In V3, `derivedComputationCost + netStorage ≤ gasBudget` whenever `netStorage ≤ gasBudget`! -/
theorem derivedComputationCost_plus_netStorage_le_budget (s : TxGasStatus)
    (hnet : Move.Gas.u64SubSat s.storage.totalStorageCost
      (senderRebate s.storage.totalStorageRebate s.rebateRate) ≤ s.gasBudget) :
    s.derivedComputationCost.toNat +
      (Move.Gas.u64SubSat s.storage.totalStorageCost
        (senderRebate s.storage.totalStorageRebate s.rebateRate)).toNat ≤ s.gasBudget.toNat := by
  unfold TxGasStatus.derivedComputationCost
  dsimp only
  have hnetNat : (Move.Gas.u64SubSat s.storage.totalStorageCost
      (senderRebate s.storage.totalStorageRebate s.rebateRate)).toNat ≤ s.gasBudget.toNat :=
    UInt64.le_iff_toNat_le.mp hnet
  have hcapNat : (Move.Gas.u64SubSat s.gasBudget
      (Move.Gas.u64SubSat s.storage.totalStorageCost
        (senderRebate s.storage.totalStorageRebate s.rebateRate))).toNat =
      s.gasBudget.toNat - (Move.Gas.u64SubSat s.storage.totalStorageCost
        (senderRebate s.storage.totalStorageRebate s.rebateRate)).toNat :=
    u64SubSat_toNat _ _
  split
  · rename_i h
    have hlt : s.uncappedComputationCost.toNat < (Move.Gas.u64SubSat s.gasBudget
      (Move.Gas.u64SubSat s.storage.totalStorageCost
        (senderRebate s.storage.totalStorageRebate s.rebateRate))).toNat :=
      UInt64.lt_iff_toNat_lt.mp h
    omega
  · omega

/-- `TxGasStatus.deductInternal`: monotonically decreases `gasLeft`, preserves state when unmetered,
and exhausts `gasLeft = 0` with `OUT_OF_GAS` iff `gasLeft < units` when metered. -/
theorem deductInternal_spec (s : TxGasStatus) (units : UInt64) :
    (s.deductInternal units).1.meter.gasLeft ≤ s.meter.gasLeft ∧
    (s.deductInternal units).1.meter.initialBudget = s.meter.initialBudget ∧
    (s.meter.chargeEnabled = false → (s.deductInternal units).2 = true ∧ (s.deductInternal units).1 = s) ∧
    (s.meter.chargeEnabled = true →
      if s.meter.gasLeft < units then
        (s.deductInternal units).2 = false ∧
        (s.deductInternal units).1.meter.gasLeft = 0 ∧
        (s.deductInternal units).1.meter.err = Move.Format.StatusCode.OUT_OF_GAS
      else
        (s.deductInternal units).2 = true ∧
        (s.deductInternal units).1.meter.gasLeft = s.meter.gasLeft - units) := by
  unfold TxGasStatus.deductInternal
  by_cases hch : s.meter.chargeEnabled = false
  · simp only [hch, Bool.not_false, ↓reduceIte, true_and, and_true]
    exact ⟨u64_le_refl _, fun _ => trivial, fun ht => Bool.noConfusion ht⟩
  · have hchT : s.meter.chargeEnabled = true := by cases h : s.meter.chargeEnabled <;> simp_all
    simp only [hchT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : s.meter.gasLeft < units
    · simp only [hlt, ↓reduceIte, true_and, and_true]
      exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.zero_le _), fun h => Bool.noConfusion h, fun _ => trivial⟩
    · simp only [hlt, ↓reduceIte, true_and, and_true]
      have hle : units ≤ s.meter.gasLeft := u64_le_of_not_lt hlt
      have hsub : s.meter.gasLeft - units ≤ s.meter.gasLeft := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hle]
        exact Nat.sub_le _ _
      exact ⟨hsub, fun h => Bool.noConfusion h, fun _ => trivial⟩

/-- `deductInternal` causes `gasUsedPreGasPrice` to be monotonically non-decreasing
whenever `gasLeft ≤ initialBudget`. -/
theorem deductInternal_gasUsed_mono (s : TxGasStatus) (units : UInt64)
    (hinv : s.meter.gasLeft ≤ s.meter.initialBudget) :
    s.gasUsedPreGasPrice ≤ (s.deductInternal units).1.gasUsedPreGasPrice := by
  have ⟨hle, hinit, _, _⟩ := deductInternal_spec s units
  unfold TxGasStatus.gasUsedPreGasPrice
  rw [hinit]
  have hinv' : (s.deductInternal units).1.meter.gasLeft ≤ s.meter.initialBudget := u64_le_trans hle hinv
  have hge1 : s.meter.initialBudget ≥ s.meter.gasLeft := hinv
  have hge2 : s.meter.initialBudget ≥ (s.deductInternal units).1.meter.gasLeft := hinv'
  simp only [hge1, hge2, ↓reduceIte]
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_div,
      UInt64.toNat_sub_of_le _ _ hinv, UInt64.toNat_sub_of_le _ _ hinv']
  apply Nat.div_le_div_right
  have : (s.deductInternal units).1.meter.gasLeft.toNat ≤ s.meter.gasLeft.toNat :=
    UInt64.le_iff_toNat_le.mp hle
  omega

private theorem v2_budget_ite (s : TxGasStatus) (comp : UInt64) :
    let p := if comp ≥ s.gasBudget then ({ s with computationCost := s.gasBudget }, false)
             else ({ s with computationCost := comp }, true)
    p.1.computationCost ≤ s.gasBudget ∧
    (p.2 = true → p.1.computationCost < s.gasBudget) ∧
    (p.2 = false → p.1.computationCost = s.gasBudget) := by
  by_cases h : comp ≥ s.gasBudget
  · simp only [h, ↓reduceIte]
    exact ⟨u64_le_refl _, fun hok => Bool.noConfusion hok, fun _ => trivial⟩
  · simp only [h, ↓reduceIte]
    have hlt : comp < s.gasBudget := u64_lt_of_not_le h
    exact ⟨u64_le_of_lt hlt, fun _ => hlt, fun hok => Bool.noConfusion hok⟩

/-- In V2 (`v3 = false`, `charge = true`), `bucketizeComputation` ALWAYS caps `computationCost ≤ gasBudget`,
sets `computationCost < gasBudget` on `ok = true`, and sets `computationCost = gasBudget` on `ok = false`. -/
theorem bucketizeComputation_v2_budget_bound (s : TxGasStatus) (aborted : Bool)
    (hch : s.charge = true) (hv2 : s.v3 = false) :
    let (s', ok) := s.bucketizeComputation aborted
    s'.computationCost ≤ s.gasBudget ∧
    (ok = true → s'.computationCost < s.gasBudget) ∧
    (ok = false → s'.computationCost = s.gasBudget) := by
  unfold TxGasStatus.bucketizeComputation
  simp only [hch, Bool.not_true, Bool.false_eq_true, hv2, ↓reduceIte]
  exact v2_budget_ite { s with v3 := false, charge := true } _

private theorem v3_price_ite_noCap (s : TxGasStatus) (effPrice : UInt64)
    (hle : effPrice ≤ s.userGasPrice) :
    let s1 : TxGasStatus := { s with effectiveGasPrice := effPrice, executionSettled := true }
    let comp := Move.Gas.u64MulSat (Sui.Protocol.halfDigitsRounding s1.gasUsedPreGasPrice) effPrice
    let p := if comp ≥ Move.Gas.u64SubSat s1.gasBudget s1.preExecution then
               ({ s1 with forceComputationToBudget := true }, false)
             else (s1, true)
    p.1.effectiveGasPrice ≤ s.userGasPrice ∧
    (p.2 = true → s.forceComputationToBudget = false → p.1.uncappedComputationCost < s.gasBudget) := by
  dsimp only
  let s1 : TxGasStatus := { s with effectiveGasPrice := effPrice, executionSettled := true }
  let comp := Move.Gas.u64MulSat (Sui.Protocol.halfDigitsRounding s1.gasUsedPreGasPrice) effPrice
  by_cases h : comp ≥ Move.Gas.u64SubSat s.gasBudget s.preExecution
  · simp only [s1, comp, h, ↓reduceIte]
    exact ⟨hle, fun hok _ => Bool.noConfusion hok⟩
  · simp only [s1, comp, h, ↓reduceIte]
    refine ⟨hle, fun _ hforce => ?_⟩
    have hlt : comp < Move.Gas.u64SubSat s.gasBudget s.preExecution := u64_lt_of_not_le h
    have hltNat : comp.toNat < (Move.Gas.u64SubSat s.gasBudget s.preExecution).toNat :=
      UInt64.lt_iff_toNat_lt.mp hlt
    rw [u64SubSat_toNat] at hltNat
    have hsumLt : s.preExecution.toNat + comp.toNat < s.gasBudget.toNat := by omega
    have hbound : s.preExecution.toNat + comp.toNat < 2 ^ 64 := by
      have hg := s.gasBudget.toBitVec.isLt
      change s.gasBudget.toNat < 2 ^ 64 at hg
      omega
    unfold TxGasStatus.uncappedComputationCost
    simp only [hforce, Bool.false_eq_true, ↓reduceIte, Bool.true_or]
    unfold Move.Gas.u64AddSat
    have haddNat : (s.preExecution + comp).toNat = s.preExecution.toNat + comp.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hbound]
    have hnoWrap : ¬ (s.preExecution + comp < s.preExecution) := by
      intro hw
      have := UInt64.lt_iff_toNat_lt.mp hw
      omega
    change (if s.preExecution + comp < s.preExecution then Move.Gas.MAX_U64 else s.preExecution + comp) < s.gasBudget
    simp only [hnoWrap, ↓reduceIte]
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)

private theorem v3_price_ite (s : TxGasStatus) (effPrice : UInt64)
    (hle : effPrice ≤ s.userGasPrice)
    (hcap : ∀ f, s.maxGasPriceRgpFactorForAborted = some f → effPrice ≤ Move.Gas.u64MulSat f s.referenceGasPrice) :
    let s1 : TxGasStatus := { s with effectiveGasPrice := effPrice, executionSettled := true }
    let comp := Move.Gas.u64MulSat (Sui.Protocol.halfDigitsRounding s1.gasUsedPreGasPrice) effPrice
    let p := if comp ≥ Move.Gas.u64SubSat s1.gasBudget s1.preExecution then
               ({ s1 with forceComputationToBudget := true }, false)
             else (s1, true)
    p.1.effectiveGasPrice ≤ s.userGasPrice ∧
    (∀ f, s.maxGasPriceRgpFactorForAborted = some f →
      p.1.effectiveGasPrice ≤ Move.Gas.u64MulSat f s.referenceGasPrice) ∧
    (p.2 = true → s.forceComputationToBudget = false → p.1.uncappedComputationCost < s.gasBudget) := by
  have hnc := v3_price_ite_noCap s effPrice hle
  refine ⟨hnc.1, ?_, hnc.2⟩
  intro f hf
  dsimp only
  split <;> exact hcap f hf

/-- In V3 (`v3 = true`, `charge = true`), `bucketizeComputation` NEVER raises `effectiveGasPrice`
above `userGasPrice`, when aborted with an RGP factor `some f` caps `effectiveGasPrice ≤ u64MulSat f rgp`,
and when `ok = true` (with `forceComputationToBudget = false`) guarantees `uncappedComputationCost < gasBudget`. -/
theorem bucketizeComputation_v3_price_cap (s : TxGasStatus) (aborted : Bool)
    (hch : s.charge = true) (hv3 : s.v3 = true) :
    let (s', ok) := s.bucketizeComputation aborted
    s'.effectiveGasPrice ≤ s.userGasPrice ∧
    (∀ f, aborted = true → s.maxGasPriceRgpFactorForAborted = some f →
      s'.effectiveGasPrice ≤ Move.Gas.u64MulSat f s.referenceGasPrice) ∧
    (ok = true → s.forceComputationToBudget = false → s'.uncappedComputationCost < s.gasBudget) := by
  unfold TxGasStatus.bucketizeComputation
  simp only [hch, Bool.not_true, Bool.false_eq_true, hv3, ↓reduceIte]
  cases hm : s.maxGasPriceRgpFactorForAborted with
  | none =>
    have hres := v3_price_ite_noCap { s with v3 := true, charge := true, maxGasPriceRgpFactorForAborted := none }
      s.userGasPrice (u64_le_refl _)
    exact ⟨hres.1, (fun _ _ h => by cases h), hres.2⟩
  | some f0 =>
    cases aborted
    · have hres := v3_price_ite_noCap { s with v3 := true, charge := true, maxGasPriceRgpFactorForAborted := some f0 }
        s.userGasPrice (u64_le_refl _)
      exact ⟨hres.1, fun _ h _ => Bool.noConfusion h, hres.2⟩
    · dsimp only
      by_cases hlt : s.userGasPrice < Move.Gas.u64MulSat f0 s.referenceGasPrice
      · simp only [hlt, ↓reduceIte]
        have hres := v3_price_ite { s with v3 := true, charge := true, maxGasPriceRgpFactorForAborted := some f0 }
          s.userGasPrice (u64_le_refl _) (fun f hf => by cases hf; exact u64_le_of_lt hlt)
        exact ⟨hres.1, fun f _ hf => hres.2.1 f hf, hres.2.2⟩
      · simp only [hlt, ↓reduceIte]
        have hle : Move.Gas.u64MulSat f0 s.referenceGasPrice ≤ s.userGasPrice := u64_le_of_not_lt hlt
        have hres := v3_price_ite { s with v3 := true, charge := true, maxGasPriceRgpFactorForAborted := some f0 }
          (Move.Gas.u64MulSat f0 s.referenceGasPrice) hle (fun f hf => by cases hf; exact u64_le_refl _)
        exact ⟨hres.1, fun f _ hf => hres.2.1 f hf, hres.2.2⟩

/-- **Protocol 143 (`package_publish_charge`) Pre-Execution Budget Safety:**
1. When metered and `mist ≥ s.gasBudget`, `settlePreExecution` returns `ok = false`,
   sets `forceComputationToBudget = true`, and pins `uncappedComputationCost = s.gasBudget`.
2. When metered and `mist < s.gasBudget`, `settlePreExecution` returns `ok = true`,
   records `preExecution = mist`, and preserves `forceComputationToBudget`. -/
theorem settlePreExecution_spec (s : TxGasStatus) (mist : UInt64) (hch : s.charge = true) :
    (mist ≥ s.gasBudget →
      let (s', ok) := s.settlePreExecution mist
      ok = false ∧ s'.forceComputationToBudget = true ∧ s'.uncappedComputationCost = s.gasBudget) ∧
    (mist < s.gasBudget →
      let (s', ok) := s.settlePreExecution mist
      ok = true ∧ s'.preExecution = mist ∧ s'.forceComputationToBudget = s.forceComputationToBudget) := by
  have hunm : s.isUnmetered = false := by unfold TxGasStatus.isUnmetered; simp [hch]
  constructor
  · intro hge
    unfold TxGasStatus.settlePreExecution
    simp only [TxGasStatus.isUnmetered, hch, Bool.not_true, Bool.not_false, Bool.true_and,
      hge, decide_true, ↓reduceIte]
    exact ⟨trivial, trivial, by unfold TxGasStatus.uncappedComputationCost; simp⟩
  · intro hlt
    have hnotge : ¬ (mist ≥ s.gasBudget) := fun h =>
      Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp h) (UInt64.lt_iff_toNat_lt.mp hlt)
    unfold TxGasStatus.settlePreExecution
    simp only [TxGasStatus.isUnmetered, hch, Bool.not_true, Bool.not_false, Bool.true_and,
      hnotge, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : mist > 0
    · simp only [hpos, decide_true, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩

/-- Pre-execution publish charge is strictly zero for all protocol versions `< 143`. -/
theorem computePublishPreCharge_zero_before_143 (pv : Nat) (cmds : Array Command) (h : pv < 143) :
    computePublishPreCharge pv cmds = 0 := by
  unfold computePublishPreCharge Sui.Protocol.packagePublishChargeEnabled
  have hf : decide (pv ≥ 143) = false := decide_eq_false (by omega)
  simp [hf]

/-- `ExecutionErrorKind.transactionExpired` (Sui 1.85.1) encodes canonically as tag byte `42`. -/
theorem executionErrorKind_transactionExpired_encode :
    ExecutionErrorKind.transactionExpired.encodeBcs = ByteArray.empty.push 42 := rfl

/-- `chargeStorageAndRebate = true` (metered) guarantees net charged gas never exceeds `gasBudget`:
in V3: `uncappedComputationCost + max(0, storageCost - senderRebate) ≤ gasBudget` (provided `uncapped ≤ gasBudget`);
in V2: `computationCost + max(0, storageCost - senderRebate) ≤ gasBudget` (provided `comp ≤ gasBudget`). -/
theorem chargeStorageAndRebate_budget_sound (s : TxGasStatus)
    (hch : s.charge = true) (hok : s.chargeStorageAndRebate = true) :
    let sender := senderRebate s.storage.totalStorageRebate s.rebateRate
    let netStorage := s.storage.totalStorageCost.toNat - sender.toNat
    (s.v3 = true → s.uncappedComputationCost ≤ s.gasBudget →
      s.uncappedComputationCost.toNat + netStorage ≤ s.gasBudget.toNat) ∧
    (s.v3 = false → s.computationCost ≤ s.gasBudget →
      s.computationCost.toNat + netStorage ≤ s.gasBudget.toNat) := by
  unfold TxGasStatus.chargeStorageAndRebate at hok
  simp only [hch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  dsimp only at hok ⊢
  constructor
  · intro hv3 hcomp
    simp only [hv3, ↓reduceIte] at hok
    have hle : (Move.Gas.u64SubSat s.storage.totalStorageCost
          (senderRebate s.storage.totalStorageRebate s.rebateRate)).toNat ≤
        (Move.Gas.u64SubSat s.gasBudget s.uncappedComputationCost).toNat :=
      UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hok)
    rw [u64SubSat_toNat, u64SubSat_toNat] at hle
    have hc : s.uncappedComputationCost.toNat ≤ s.gasBudget.toNat := UInt64.le_iff_toNat_le.mp hcomp
    omega
  · intro hv2 hcomp
    simp only [hv2, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hreb : senderRebate s.storage.totalStorageRebate s.rebateRate ≥ s.storage.totalStorageCost
    · have hge : s.storage.totalStorageCost.toNat ≤
          (senderRebate s.storage.totalStorageRebate s.rebateRate).toNat :=
        UInt64.le_iff_toNat_le.mp hreb
      have hc : s.computationCost.toNat ≤ s.gasBudget.toNat := UInt64.le_iff_toNat_le.mp hcomp
      omega
    · simp only [hreb, ↓reduceIte] at hok
      have hlt : senderRebate s.storage.totalStorageRebate s.rebateRate < s.storage.totalStorageCost :=
        u64_lt_of_not_le hreb
      have hge : (s.storage.totalStorageCost - senderRebate s.storage.totalStorageRebate s.rebateRate).toNat ≤
          (Move.Gas.u64SubSat s.gasBudget s.computationCost).toNat :=
        UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hok)
      rw [UInt64.toNat_sub_of_le _ _ (u64_le_of_lt hlt), u64SubSat_toNat] at hge
      have hc : s.computationCost.toNat ≤ s.gasBudget.toNat := UInt64.le_iff_toNat_le.mp hcomp
      omega

/-- Out-of-gas adjustment resets all storage costs/rebates to 0 and charges exact `gasBudget`
as computation cost in BOTH Gas Model V2 and V3! -/
theorem adjustComputationOnOutOfGas_summary (s : TxGasStatus) :
    s.adjustComputationOnOutOfGas.summary = ⟨s.gasBudget, 0, 0, 0⟩ := by
  unfold TxGasStatus.adjustComputationOnOutOfGas TxGasStatus.summary
  cases hv3 : s.v3
  · simp [StorageGas.reset, senderRebate_zero]
  · simp only [↓reduceIte, StorageGas.reset, senderRebate_zero]
    unfold TxGasStatus.derivedComputationCost TxGasStatus.uncappedComputationCost
    simp [senderRebate_zero, Move.Gas.u64SubSat]

theorem initUnmetered_invariants (pv : Nat) :
    (TxGasStatus.initUnmetered pv).isUnmetered = true ∧
    (TxGasStatus.initUnmetered pv).chargeStorageAndRebate = true ∧
    (TxGasStatus.initUnmetered pv).summary = GasCostSummary.zero ∧
    (TxGasStatus.initUnmetered pv).gasUsedPreGasPrice = 0 := by
  unfold TxGasStatus.initUnmetered TxGasStatus.isUnmetered TxGasStatus.chargeStorageAndRebate
    TxGasStatus.summary TxGasStatus.derivedComputationCost TxGasStatus.uncappedComputationCost
    TxGasStatus.gasUsedPreGasPrice GasCostSummary.zero
  cases Sui.Protocol.bumpOnlyEnabled (Sui.Protocol.gasConfig pv).gasModelVersion <;>
    simp [senderRebate_zero, Move.Gas.u64SubSat, Move.Gas.u64MulSat, Move.Gas.GasMeter.unmetered]

theorem initWithBudget_invariants (pv : Nat) (budget price rgp : UInt64) :
    let s := TxGasStatus.initWithBudget pv budget price rgp
    s.charge = true ∧
    s.isUnmetered = false ∧
    s.gasBudget = budget ∧
    s.userGasPrice = price ∧
    s.effectiveGasPrice = price ∧
    s.referenceGasPrice = rgp ∧
    s.gasUsedPreGasPrice = 0 ∧
    (price ≥ rgp → s.effectiveGasPrice ≥ s.referenceGasPrice) := by
  unfold TxGasStatus.initWithBudget TxGasStatus.isUnmetered TxGasStatus.gasUsedPreGasPrice
    Move.Gas.GasMeter.init
  simp

-- ============================================================================
-- 5. Gas Bucket Clamping Monotonicity & Bounds
-- ============================================================================

private theorem bucketCost_computationBucket_eq (maxBucketCost c : UInt64) :
    Sui.Protocol.bucketCost (Sui.Protocol.computationBucket maxBucketCost) c =
      if c ≤ 1000 then 1000
      else if c ≤ 5000 then 5000
      else if c ≤ 10000 then 10000
      else if c ≤ 20000 then 20000
      else if c ≤ 50000 then 50000
      else if c ≤ 200000 then 200000
      else if c ≤ 1000000 then 1000000
      else maxBucketCost := by
  unfold Sui.Protocol.bucketCost Sui.Protocol.computationBucket
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : (#[⟨0, 1000, 1000⟩, ⟨1000, 5000, 5000⟩, ⟨5000, 10000, 10000⟩, ⟨10000, 20000, 20000⟩,
    ⟨20000, 50000, 50000⟩, ⟨50000, 200000, 200000⟩, ⟨200000, 1000000, 1000000⟩,
    ⟨1000000, maxBucketCost, maxBucketCost⟩] : Array Sui.Protocol.ComputationBucket).size = 8 := rfl
  rw [hsz]
  have hrange : List.range' 0 ([:8] : Std.Legacy.Range).size 1 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hrange]
  simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure, ge_iff_le]
  by_cases h1 : c ≤ 1000
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c ≤ 5000
    · simp [h1, h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : c ≤ 10000
      · simp [h1, h2, h3]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : c ≤ 20000
        · simp [h1, h2, h3, h4]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : c ≤ 50000
          · simp [h1, h2, h3, h4, h5]
          · simp only [h5, ↓reduceIte]
            by_cases h6 : c ≤ 200000
            · simp [h1, h2, h3, h4, h5, h6]
            · simp only [h6, ↓reduceIte]
              by_cases h7 : c ≤ 1000000
              · simp [h1, h2, h3, h4, h5, h6, h7]
              · simp only [h7, ↓reduceIte]
                by_cases h8 : c ≤ maxBucketCost <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]

/-- Gas bucket clamping is monotonically non-decreasing for any `maxBucketCost ≥ 1000000`. -/
theorem bucketCost_monotone (maxBucketCost : UInt64) (hmax : maxBucketCost ≥ 1000000)
    {a b : UInt64} (hab : a ≤ b) :
    Sui.Protocol.bucketCost (Sui.Protocol.computationBucket maxBucketCost) a ≤
    Sui.Protocol.bucketCost (Sui.Protocol.computationBucket maxBucketCost) b := by
  rw [bucketCost_computationBucket_eq, bucketCost_computationBucket_eq]
  have hm : (1000000 : UInt64) ≤ maxBucketCost := hmax
  by_cases ha1 : a ≤ 1000 <;> simp only [ha1, ↓reduceIte]
  · by_cases hb1 : b ≤ 1000 <;> simp only [hb1, ↓reduceIte]
    · exact u64_le_refl _
    · by_cases hb2 : b ≤ 5000 <;> simp only [hb2, ↓reduceIte]
      · decide
      · by_cases hb3 : b ≤ 10000 <;> simp only [hb3, ↓reduceIte]
        · decide
        · by_cases hb4 : b ≤ 20000 <;> simp only [hb4, ↓reduceIte]
          · decide
          · by_cases hb5 : b ≤ 50000 <;> simp only [hb5, ↓reduceIte]
            · decide
            · by_cases hb6 : b ≤ 200000 <;> simp only [hb6, ↓reduceIte]
              · decide
              · by_cases hb7 : b ≤ 1000000 <;> simp only [hb7, ↓reduceIte]
                · decide
                · exact u64_le_trans (by decide) hm
  · have hb1 : ¬ b ≤ 1000 := fun h => ha1 (u64_le_trans hab h)
    simp only [hb1, ↓reduceIte]
    by_cases ha2 : a ≤ 5000 <;> simp only [ha2, ↓reduceIte]
    · by_cases hb2 : b ≤ 5000 <;> simp only [hb2, ↓reduceIte]
      · exact u64_le_refl _
      · by_cases hb3 : b ≤ 10000 <;> simp only [hb3, ↓reduceIte]
        · decide
        · by_cases hb4 : b ≤ 20000 <;> simp only [hb4, ↓reduceIte]
          · decide
          · by_cases hb5 : b ≤ 50000 <;> simp only [hb5, ↓reduceIte]
            · decide
            · by_cases hb6 : b ≤ 200000 <;> simp only [hb6, ↓reduceIte]
              · decide
              · by_cases hb7 : b ≤ 1000000 <;> simp only [hb7, ↓reduceIte]
                · decide
                · exact u64_le_trans (by decide) hm
    · have hb2 : ¬ b ≤ 5000 := fun h => ha2 (u64_le_trans hab h)
      simp only [hb2, ↓reduceIte]
      by_cases ha3 : a ≤ 10000 <;> simp only [ha3, ↓reduceIte]
      · by_cases hb3 : b ≤ 10000 <;> simp only [hb3, ↓reduceIte]
        · exact u64_le_refl _
        · by_cases hb4 : b ≤ 20000 <;> simp only [hb4, ↓reduceIte]
          · decide
          · by_cases hb5 : b ≤ 50000 <;> simp only [hb5, ↓reduceIte]
            · decide
            · by_cases hb6 : b ≤ 200000 <;> simp only [hb6, ↓reduceIte]
              · decide
              · by_cases hb7 : b ≤ 1000000 <;> simp only [hb7, ↓reduceIte]
                · decide
                · exact u64_le_trans (by decide) hm
      · have hb3 : ¬ b ≤ 10000 := fun h => ha3 (u64_le_trans hab h)
        simp only [hb3, ↓reduceIte]
        by_cases ha4 : a ≤ 20000 <;> simp only [ha4, ↓reduceIte]
        · by_cases hb4 : b ≤ 20000 <;> simp only [hb4, ↓reduceIte]
          · exact u64_le_refl _
          · by_cases hb5 : b ≤ 50000 <;> simp only [hb5, ↓reduceIte]
            · decide
            · by_cases hb6 : b ≤ 200000 <;> simp only [hb6, ↓reduceIte]
              · decide
              · by_cases hb7 : b ≤ 1000000 <;> simp only [hb7, ↓reduceIte]
                · decide
                · exact u64_le_trans (by decide) hm
        · have hb4 : ¬ b ≤ 20000 := fun h => ha4 (u64_le_trans hab h)
          simp only [hb4, ↓reduceIte]
          by_cases ha5 : a ≤ 50000 <;> simp only [ha5, ↓reduceIte]
          · by_cases hb5 : b ≤ 50000 <;> simp only [hb5, ↓reduceIte]
            · exact u64_le_refl _
            · by_cases hb6 : b ≤ 200000 <;> simp only [hb6, ↓reduceIte]
              · decide
              · by_cases hb7 : b ≤ 1000000 <;> simp only [hb7, ↓reduceIte]
                · decide
                · exact u64_le_trans (by decide) hm
          · have hb5 : ¬ b ≤ 50000 := fun h => ha5 (u64_le_trans hab h)
            simp only [hb5, ↓reduceIte]
            by_cases ha6 : a ≤ 200000 <;> simp only [ha6, ↓reduceIte]
            · by_cases hb6 : b ≤ 200000 <;> simp only [hb6, ↓reduceIte]
              · exact u64_le_refl _
              · by_cases hb7 : b ≤ 1000000 <;> simp only [hb7, ↓reduceIte]
                · decide
                · exact u64_le_trans (by decide) hm
            · have hb6 : ¬ b ≤ 200000 := fun h => ha6 (u64_le_trans hab h)
              simp only [hb6, ↓reduceIte]
              by_cases ha7 : a ≤ 1000000 <;> simp only [ha7, ↓reduceIte]
              · by_cases hb7 : b ≤ 1000000 <;> simp only [hb7, ↓reduceIte]
                · exact u64_le_refl _
                · exact hm
              · have hb7 : ¬ b ≤ 1000000 := fun h => ha7 (u64_le_trans hab h)
                simp only [hb7, ↓reduceIte]
                exact u64_le_refl _

/-- Gas bucket clamping bounds: always in `[1000, maxBucketCost]`, and `c ≤ bucketCost c`
whenever `c ≤ maxBucketCost`. -/
theorem bucketCost_bounds (maxBucketCost c : UInt64) (hmax : maxBucketCost ≥ 1000000) :
    1000 ≤ Sui.Protocol.bucketCost (Sui.Protocol.computationBucket maxBucketCost) c ∧
    Sui.Protocol.bucketCost (Sui.Protocol.computationBucket maxBucketCost) c ≤ maxBucketCost ∧
    (c ≤ maxBucketCost → c ≤ Sui.Protocol.bucketCost (Sui.Protocol.computationBucket maxBucketCost) c) := by
  rw [bucketCost_computationBucket_eq]
  have hm : (1000000 : UInt64) ≤ maxBucketCost := hmax
  by_cases h1 : c ≤ 1000
  · simp only [h1, ↓reduceIte]
    exact ⟨u64_le_refl _, u64_le_trans (by decide) hm, fun _ => trivial⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c ≤ 5000
    · simp only [h2, ↓reduceIte]
      exact ⟨by decide, u64_le_trans (by decide) hm, fun _ => trivial⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : c ≤ 10000
      · simp only [h3, ↓reduceIte]
        exact ⟨by decide, u64_le_trans (by decide) hm, fun _ => trivial⟩
      · simp only [h3, ↓reduceIte]
        by_cases h4 : c ≤ 20000
        · simp only [h4, ↓reduceIte]
          exact ⟨by decide, u64_le_trans (by decide) hm, fun _ => trivial⟩
        · simp only [h4, ↓reduceIte]
          by_cases h5 : c ≤ 50000
          · simp only [h5, ↓reduceIte]
            exact ⟨by decide, u64_le_trans (by decide) hm, fun _ => trivial⟩
          · simp only [h5, ↓reduceIte]
            by_cases h6 : c ≤ 200000
            · simp only [h6, ↓reduceIte]
              exact ⟨by decide, u64_le_trans (by decide) hm, fun _ => trivial⟩
            · simp only [h6, ↓reduceIte]
              by_cases h7 : c ≤ 1000000
              · simp only [h7, ↓reduceIte]
                exact ⟨by decide, hm, fun _ => trivial⟩
              · simp only [h7, ↓reduceIte]
                exact ⟨u64_le_trans (by decide) hm, u64_le_refl _, fun h => h⟩

-- ============================================================================
-- 6. Coin-Reservation Digests & XOR Unmasking Involution
-- ============================================================================

private theorem byteArray_getElem_push (b : ByteArray) (x : UInt8) (i : Nat) (h : i < (b.push x).size) :
    (b.push x)[i] = if hi : i < b.size then b[i] else x := by
  cases b with
  | mk d =>
    change (d.push x)[i] = if hi : i < d.size then d[i] else x
    rw [Array.getElem_push]

private theorem push64_size (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  simp [Fast.push64, Fast.push32, Fast.push16, ByteArray.size_push]

private theorem push32_size (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  simp [Fast.push32, Fast.push16, ByteArray.size_push]

private theorem push16_size (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  simp [Fast.push16, ByteArray.size_push]

private theorem byte_push_eq (b : ByteArray) (x : UInt8) (i : Nat) :
    Fast.byte (b.push x) i =
      if i < b.size then Fast.byte b i else if i = b.size then x.toUInt64 else 0 := by
  unfold Fast.byte
  by_cases h1 : i < b.size
  · have h2 : i < (b.push x).size := by rw [ByteArray.size_push]; omega
    simp only [h1, h2, ↓reduceIte]
    rw [getElem!_pos _ i h2, getElem!_pos _ i h1, byteArray_getElem_push b x i h2]
    simp [h1]
  · by_cases h2 : i = b.size
    · subst h2
      have hlt : b.size < (b.push x).size := by rw [ByteArray.size_push]; omega
      simp only [Nat.lt_irrefl, hlt, ↓reduceIte]
      rw [getElem!_pos _ b.size hlt, byteArray_getElem_push b x b.size hlt]
      simp
    · have hnot' : ¬ (i < b.size + 1) := by omega
      simp [h1, h2, ByteArray.size_push, hnot']

private theorem byte_push_prefix (b : ByteArray) (x : UInt8) (i : Nat) (hi : i < b.size) :
    Fast.byte (b.push x) i = Fast.byte b i := by
  rw [byte_push_eq, if_pos_eq hi]
where
  if_pos_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by
    simp [h]

private theorem byte_push16_prefix (b : ByteArray) (v : UInt64) (i : Nat) (hi : i < b.size) :
    Fast.byte (Fast.push16 b v) i = Fast.byte b i := by
  unfold Fast.push16
  rw [byte_push_prefix _ _ _ (by rw [ByteArray.size_push]; omega), byte_push_prefix _ _ _ hi]

private theorem byte_push32_prefix (b : ByteArray) (v : UInt64) (i : Nat) (hi : i < b.size) :
    Fast.byte (Fast.push32 b v) i = Fast.byte b i := by
  unfold Fast.push32
  rw [byte_push16_prefix _ _ _ (by rw [push16_size]; omega), byte_push16_prefix _ _ _ hi]

private theorem push_repeat_list_size (x : UInt8) (l : List Nat) (b : ByteArray) :
    (l.foldl (fun out _ => out.push x) b).size = b.size + l.length := by
  induction l generalizing b with
  | nil => simp
  | cons _ t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ByteArray.size_push]; omega

private theorem push_repeat_list_get (x : UInt8) (l : List Nat) (b : ByteArray) (i : Nat)
    (hi : i < b.size + l.length) :
    (l.foldl (fun out _ => out.push x) b)[i]! = if i < b.size then b[i]! else x := by
  induction l generalizing b with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero] at hi ⊢
    simp [hi]
  | cons _ t ih =>
    simp only [List.foldl_cons, List.length_cons] at hi ⊢
    rw [ih (b.push x) (by rw [ByteArray.size_push]; omega)]
    by_cases h1 : i < b.size
    · have h2 : i < (b.push x).size := by rw [ByteArray.size_push]; omega
      have h2' : i < b.size + 1 := by omega
      simp only [h1, ByteArray.size_push, h2', ↓reduceIte]
      rw [getElem!_pos _ i h2, getElem!_pos _ i h1, byteArray_getElem_push b x i h2]
      simp [h1]
    · by_cases h2 : i = b.size
      · subst h2
        have hlt : b.size < (b.push x).size := by rw [ByteArray.size_push]; omega
        have hlt' : b.size < b.size + 1 := by omega
        simp only [Nat.lt_irrefl, ByteArray.size_push, hlt', ↓reduceIte]
        rw [getElem!_pos _ b.size hlt, byteArray_getElem_push b x b.size hlt]
        simp
      · have hnot' : ¬ (i < b.size + 1) := by omega
        simp [h1, ByteArray.size_push, hnot']

private theorem makeCoinReservationDigest_eq_foldl (amount : UInt64) (epoch : UInt32) :
    makeCoinReservationDigest amount epoch =
      (List.range' 0 20 1).foldl (fun out _ => out.push 0xac)
        (Fast.push32 (Fast.push64 (ByteArray.emptyWithCapacity 32) amount) epoch.toUInt64) := by
  unfold makeCoinReservationDigest
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([:20] : Std.Legacy.Range).size = 20 := by decide
  rw [hsz]
  exact list_forIn_yield_foldl (List.range' 0 20 1) _ (fun (_ : Nat) (out : ByteArray) => out.push 0xac)

/-- Every `makeCoinReservationDigest amount epoch` has exact length 32 bytes. -/
theorem makeCoinReservationDigest_size (amount : UInt64) (epoch : UInt32) :
    (makeCoinReservationDigest amount epoch).size = 32 := by
  rw [makeCoinReservationDigest_eq_foldl, push_repeat_list_size, push32_size, push64_size]
  rfl

/-- Every `makeCoinReservationDigest amount epoch` is recognized by `isCoinReservationDigest`. -/
theorem isCoinReservationDigest_make (amount : UInt64) (epoch : UInt32) :
    isCoinReservationDigest (makeCoinReservationDigest amount epoch) = true := by
  unfold isCoinReservationDigest
  have hsz := makeCoinReservationDigest_size amount epoch
  simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hbyte : ∀ i, 12 ≤ i → i < 32 → (makeCoinReservationDigest amount epoch)[i]! = 0xac := by
    intro i hlo hhi
    rw [makeCoinReservationDigest_eq_foldl]
    have h0 : (Fast.push32 (Fast.push64 (ByteArray.emptyWithCapacity 32) amount) epoch.toUInt64).size = 12 := by
      rw [push32_size, push64_size]; rfl
    have hg := push_repeat_list_get 0xac (List.range' 0 20 1)
      (Fast.push32 (Fast.push64 (ByteArray.emptyWithCapacity 32) amount) epoch.toUInt64) i
      (by rw [h0, List.length_range']; omega)
    rw [h0] at hg
    have hnot : ¬ (i < 12) := by omega
    simpa [hnot] using hg
  have hall : ∀ l : List Nat, (∀ i ∈ l, 12 ≤ i ∧ i < 32) →
      forIn (m := Id) l ((none : Option Bool), PUnit.unit) (fun i _ =>
        if ((makeCoinReservationDigest amount epoch)[i]! != 0xac) = true then
          ForInStep.done (some false, PUnit.unit)
        else ForInStep.yield (none, PUnit.unit)) = (none, PUnit.unit) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hmem
      have ⟨h1, h2⟩ := hmem a (List.mem_cons_self ..)
      simp only [List.forIn_cons, Bind.bind, hbyte a h1 h2,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun i hi => hmem i (List.mem_cons_of_mem a hi))
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hszr : ([12:32] : Std.Legacy.Range).size = 20 := by decide
  rw [hszr]
  have hres := hall (List.range' 12 20 1) (fun i hi => by
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi; omega)
  rw [hres]

private theorem nat_or_mul_pow2 (x z k : Nat) (hx : x < 2 ^ k) :
    (x ||| (z * 2 ^ k)) = x + z * 2 ^ k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ k ih =>
    have hdiv := Nat.div_add_mod (x ||| (z * 2 ^ (k + 1))) 2
    have hpow : z * 2 ^ (k + 1) = (z * 2 ^ k) * 2 := by rw [Nat.pow_succ, ← Nat.mul_assoc]
    have hdiv2 : (x ||| (z * 2 ^ (k + 1))) / 2 = x / 2 ||| (z * 2 ^ k) := by
      have : ∀ n, n / 2 = n >>> 1 := fun n => by rw [Nat.shiftRight_eq_div_pow]
      rw [this, Nat.shiftRight_or_distrib, ← this, ← this, hpow, Nat.mul_div_cancel _ (by decide)]
    have hmod2 : (x ||| (z * 2 ^ (k + 1))) % 2 = x % 2 := by
      have : ∀ n, n % 2 = n &&& 1 := fun n => (Nat.and_one_is_mod n).symm
      rw [this, Nat.and_or_distrib_right, ← this, ← this, hpow, Nat.mul_mod_left, Nat.or_zero]
    have hih := ih (x / 2) (by rw [Nat.pow_succ] at hx; omega)
    rw [hdiv2, hih, hmod2] at hdiv
    omega

private theorem u64_byte_reassemble (a : UInt64) :
    (0 : UInt64)
    ||| (a >>> 0).toUInt8.toUInt64 <<< 0
    ||| (a >>> 8).toUInt8.toUInt64 <<< 8
    ||| (a >>> 16).toUInt8.toUInt64 <<< 16
    ||| (a >>> 24).toUInt8.toUInt64 <<< 24
    ||| (a >>> 32).toUInt8.toUInt64 <<< 32
    ||| (a >>> 40).toUInt8.toUInt64 <<< 40
    ||| (a >>> 48).toUInt8.toUInt64 <<< 48
    ||| (a >>> 56).toUInt8.toUInt64 <<< 56 = a := by
  have hbyte : ∀ s : UInt64, s.toNat ≤ 56 →
      ((a >>> s).toUInt8.toUInt64 <<< s).toNat =
        ((a.toNat / 2 ^ s.toNat) % 256) * 2 ^ s.toNat := by
    intro s hs
    have hs64 : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_shiftLeft, hs64, Nat.shiftLeft_eq,
        UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs64,
        Nat.shiftRight_eq_div_pow]
    have hlt256 : a.toNat / 2 ^ s.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
    have hpow : 256 * 2 ^ s.toNat ≤ 2 ^ 64 := by
      have h1 : 2 ^ (s.toNat + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 256 * 2 ^ s.toNat = 2 ^ (s.toNat + 8) := by rw [Nat.pow_add]; grind
      omega
    have hlt64 : (a.toNat / 2 ^ s.toNat % 256) * 2 ^ s.toNat < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_pos_right hlt256 (Nat.pow_pos (by decide : 0 < 2) (n := s.toNat))
      omega
    exact Nat.mod_eq_of_lt hlt64
  apply u64_ext
  have ha : a.toNat < 2 ^ 64 := u64_toNat_lt a
  simp only [UInt64.toNat_or, UInt64.toNat_zero, Nat.zero_or]
  rw [hbyte 0 (by decide), hbyte 8 (by decide), hbyte 16 (by decide),
      hbyte 24 (by decide), hbyte 32 (by decide), hbyte 40 (by decide),
      hbyte 48 (by decide), hbyte 56 (by decide)]
  change (((((((a.toNat / 2 ^ 0 % 256 * 2 ^ 0 ||| a.toNat / 2 ^ 8 % 256 * 2 ^ 8)
    ||| a.toNat / 2 ^ 16 % 256 * 2 ^ 16) ||| a.toNat / 2 ^ 24 % 256 * 2 ^ 24)
    ||| a.toNat / 2 ^ 32 % 256 * 2 ^ 32) ||| a.toNat / 2 ^ 40 % 256 * 2 ^ 40)
    ||| a.toNat / 2 ^ 48 % 256 * 2 ^ 48) ||| a.toNat / 2 ^ 56 % 256 * 2 ^ 56) = a.toNat
  rw [nat_or_mul_pow2 _ _ 8 (by omega)]
  rw [nat_or_mul_pow2 _ _ 16 (by omega)]
  rw [nat_or_mul_pow2 _ _ 24 (by omega)]
  rw [nat_or_mul_pow2 _ _ 32 (by omega)]
  rw [nat_or_mul_pow2 _ _ 40 (by omega)]
  rw [nat_or_mul_pow2 _ _ 48 (by omega)]
  rw [nat_or_mul_pow2 _ _ 56 (by omega)]
  omega

/-- Exact round-trip: `coinReservationAmount (makeCoinReservationDigest amount epoch) = amount`
for ALL `amount : UInt64` and `epoch : UInt32`. -/
theorem coinReservationAmount_make (amount : UInt64) (epoch : UInt32) :
    coinReservationAmount (makeCoinReservationDigest amount epoch) = amount := by
  unfold coinReservationAmount
  have hsz := makeCoinReservationDigest_size amount epoch
  simp only [hsz, show (32 : Nat) ≥ 8 by decide, ↓reduceIte]
  let pre := Fast.push64 (ByteArray.emptyWithCapacity 32) amount
  have hpre_sz : pre.size = 8 := by rw [push64_size]; rfl
  have hbyte_eq : ∀ i < 8,
      Fast.byte (makeCoinReservationDigest amount epoch) i = (amount >>> (8 * i).toUInt64).toUInt8.toUInt64 := by
    intro i hi
    have h1 : (makeCoinReservationDigest amount epoch)[i]! = pre[i]! := by
      rw [makeCoinReservationDigest_eq_foldl]
      have h12 : (Fast.push32 pre epoch.toUInt64).size = 12 := by rw [push32_size, hpre_sz]
      have hg := push_repeat_list_get 0xac (List.range' 0 20 1) (Fast.push32 pre epoch.toUInt64) i
        (by rw [h12, List.length_range']; omega)
      rw [h12] at hg
      have hlt12 : i < 12 := by omega
      simp only [hlt12, ↓reduceIte] at hg
      have hstep : Fast.byte (Fast.push32 pre epoch.toUInt64) i = Fast.byte pre i :=
        byte_push32_prefix pre epoch.toUInt64 i (by omega)
      unfold Fast.byte at hstep
      simp only [h12, hlt12, hpre_sz, hi, ↓reduceIte] at hstep
      have hB : (Fast.push32 pre epoch.toUInt64)[i]! = pre[i]! := by
        apply UInt8.toNat_inj.mp
        have := congrArg UInt64.toNat hstep
        simpa [UInt8.toNat_toUInt64] using this
      rw [hg, hB]
    have hfb : Fast.byte (makeCoinReservationDigest amount epoch) i = Fast.byte pre i := by
      unfold Fast.byte
      simp only [hsz, show i < 32 by omega, hpre_sz, hi, ↓reduceIte, h1]
    rw [hfb]
    have hshr_add : ∀ (a b : UInt64), a.toNat < 64 → b.toNat < 64 → a.toNat + b.toNat < 64 →
        (amount >>> a) >>> b = amount >>> (a + b) := by
      intro a b ha hb hab
      apply u64_ext
      rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
          UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hsz0 : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
    have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [pre, Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push, hsz0]
      simp
    · simp only [pre, Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push, hsz0]
      rfl
    · simp only [pre, Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push, hsz0]
      rfl
    · simp only [pre, Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push, hsz0]
      simp only [show ¬(3 < 0 + 1 + 1 + 1) by decide, show (3 : Nat) < 0 + 1 + 1 + 1 + 1 by decide,
        show (3 : Nat) < 0 + 1 + 1 + 1 + 1 + 1 by decide, show (3 : Nat) < 0 + 1 + 1 + 1 + 1 + 1 + 1 by decide,
        show (3 : Nat) < 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide, ↓reduceIte]
      rw [hshr_add 16 8 (by decide) (by decide) (by decide)]; rfl
    · simp only [pre, Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push, hsz0]
      rfl
    · simp only [pre, Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push, hsz0]
      simp only [show ¬(5 < 0 + 1 + 1 + 1 + 1 + 1) by decide,
        show (5 : Nat) < 0 + 1 + 1 + 1 + 1 + 1 + 1 by decide,
        show (5 : Nat) < 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide, ↓reduceIte]
      rw [hshr_add 32 8 (by decide) (by decide) (by decide)]; rfl
    · simp only [pre, Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push, hsz0]
      simp only [show ¬(6 < 0 + 1 + 1 + 1 + 1 + 1 + 1) by decide,
        show (6 : Nat) < 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by decide, ↓reduceIte]
      rw [hshr_add 32 16 (by decide) (by decide) (by decide)]; rfl
    · simp only [pre, Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push, hsz0]
      simp only [show ¬(7 < 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by decide, ↓reduceIte]
      rw [hshr_add 32 16 (by decide) (by decide) (by decide),
          show (32 : UInt64) + 16 = 48 from rfl,
          hshr_add 48 8 (by decide) (by decide) (by decide)]; rfl
  unfold Fast.le64
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hr8 : List.range' 0 ([:8] : Std.Legacy.Range).size 1 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr8]
  simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure, Nat.zero_add]
  rw [hbyte_eq 0 (by decide), hbyte_eq 1 (by decide), hbyte_eq 2 (by decide), hbyte_eq 3 (by decide),
      hbyte_eq 4 (by decide), hbyte_eq 5 (by decide), hbyte_eq 6 (by decide), hbyte_eq 7 (by decide)]
  exact u64_byte_reassemble amount

private theorem unmask_foldl_spec (a b : ByteArray) (k : Nat) (acc : ByteArray)
    (hacc : acc.size = k) (hk : k ≤ 32) :
    let res := (List.range' k (32 - k) 1).foldl (fun out i => out.push (a[i]! ^^^ b[i]!)) acc
    res.size = 32 ∧
    ∀ j < 32, res[j]! = if j < k then acc[j]! else (a[j]! ^^^ b[j]!) := by
  generalize hm : 32 - k = m
  induction m generalizing k acc with
  | zero =>
    have hk32 : k = 32 := by omega
    subst hk32
    simp only [List.range', List.foldl_nil]
    refine ⟨hacc, fun j hj => ?_⟩
    simp [hj]
  | succ m' ih =>
    rw [List.range'_succ, List.foldl_cons]
    have hstep := ih (k + 1) (acc.push (a[k]! ^^^ b[k]!))
      (by rw [ByteArray.size_push, hacc]) (by omega) (by omega)
    refine ⟨hstep.1, fun j hj => ?_⟩
    rw [hstep.2 j hj]
    by_cases hlt : j < k
    · have hlt2 : j < k + 1 := by omega
      have hlt3 : j < (acc.push (a[k]! ^^^ b[k]!)).size := by rw [ByteArray.size_push, hacc]; omega
      simp only [hlt, hlt2, ↓reduceIte]
      rw [getElem!_pos _ j hlt3, byteArray_getElem_push _ _ j hlt3]
      have hlt_acc : j < acc.size := by rw [hacc]; exact hlt
      simp only [hlt_acc, ↓reduceDIte]
      rw [getElem!_pos acc j hlt_acc]
    · by_cases heq : j = k
      · subst heq
        have hlt2 : j < j + 1 := by omega
        have hlt3 : j < (acc.push (a[j]! ^^^ b[j]!)).size := by rw [ByteArray.size_push, hacc]; omega
        simp only [Nat.lt_irrefl, hlt2, ↓reduceIte]
        rw [getElem!_pos _ j hlt3, byteArray_getElem_push _ _ j hlt3]
        simp [hacc]
      · have hnot2 : ¬ (j < k + 1) := by omega
        simp [hlt, hnot2]

/-- `unmaskCoinReservationId` preserves 32-byte length and is an exact XOR involution:
unmasking twice with the same 32-byte `chainId` recovers the original 32-byte `id`! -/
theorem unmaskCoinReservationId_involutive (id chainId : ByteArray)
    (hid : id.size = 32) (hch : chainId.size = 32) :
    unmaskCoinReservationId (unmaskCoinReservationId id chainId) chainId = id := by
  have hspec : ∀ x : ByteArray, x.size = 32 →
      (unmaskCoinReservationId x chainId).size = 32 ∧
      ∀ j < 32, (unmaskCoinReservationId x chainId)[j]! = (x[j]! ^^^ chainId[j]!) := by
    intro x hx
    unfold unmaskCoinReservationId
    simp only [hx, hch, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have heq : (Id.run do
        let mut out := ByteArray.emptyWithCapacity 32
        for i in [0:32] do
          out := out.push (x[i]! ^^^ chainId[i]!)
        return out) = (List.range' 0 32 1).foldl (fun out i => out.push (x[i]! ^^^ chainId[i]!))
          (ByteArray.emptyWithCapacity 32) := by
      simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
      have hsz : ([:32] : Std.Legacy.Range).size = 32 := by decide
      rw [hsz]
      exact list_forIn_yield_foldl (List.range' 0 32 1) _ (fun (i : Nat) (out : ByteArray) => out.push (x[i]! ^^^ chainId[i]!))
    rw [heq]
    have hsp := unmask_foldl_spec x chainId 0 (ByteArray.emptyWithCapacity 32) rfl (by decide)
    exact ⟨hsp.1, fun j hj => by simpa using hsp.2 j hj⟩
  have h1 := hspec id hid
  have h2 := hspec (unmaskCoinReservationId id chainId) h1.1
  apply Proofs.byteArray_ext
  apply Array.ext
  · change (unmaskCoinReservationId (unmaskCoinReservationId id chainId) chainId).size = id.size
    rw [h2.1, hid]
  · intro j hlt1 hlt2
    have hj : j < 32 := by
      have : j < id.size := hlt2
      omega
    have hget1 : (unmaskCoinReservationId (unmaskCoinReservationId id chainId) chainId).data[j]'hlt1 =
        (unmaskCoinReservationId (unmaskCoinReservationId id chainId) chainId)[j]! := by
      rw [getElem!_pos _ j (by rw [h2.1]; exact hj)]; rfl
    have hget2 : id.data[j]'hlt2 = id[j]! := by
      rw [getElem!_pos _ j (by rw [hid]; exact hj)]; rfl
    rw [hget1, hget2, h2.2 j hj, h1.2 j hj]
    apply UInt8.eq_of_toBitVec_eq
    simp [UInt8.toBitVec_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

-- ============================================================================
-- 7. `bytesEq`, System Package Classification & `MissingDeps`
-- ============================================================================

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

/-- `Fast.sameAt a o b p n = true` iff both slices are in bounds and agree at every index `< n`. -/
theorem fast_sameAt_iff (a : ByteArray) (o : Nat) (b : ByteArray) (p n : Nat) :
    Fast.sameAt a o b p n = true ↔
      o + n ≤ a.size ∧ p + n ≤ b.size ∧ ∀ i < n, a[o + i]! = b[p + i]! := by
  unfold Fast.sameAt
  by_cases hob : (o + n > a.size || p + n > b.size) = true
  · simp only [Id.run, Pure.pure, hob, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro ⟨ha, hb, _⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hob
    omega
  · have hobF : (o + n > a.size || p + n > b.size) = false := Bool.eq_false_iff.mpr hob
    simp only [Id.run, Pure.pure, Bind.bind, hobF, Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range']
    have ha : o + n ≤ a.size := by
      have : ¬ (o + n > a.size) := fun h => hob (by simp [h])
      omega
    have hb : p + n ≤ b.size := by
      have : ¬ (p + n > b.size) := fun h => hob (by simp [h])
      omega
    have hsz : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
    rw [hsz]
    have hiff := fast_sameAt_list_iff a b o p (List.range' 0 n 1)
    have hne := fast_sameAt_list_ne_some_true a b o p (List.range' 0 n 1)
    constructor
    · intro ht
      refine ⟨ha, hb, fun i hi => ?_⟩
      have hnone : forIn (m := Id) (List.range' 0 n 1) ((none : Option Bool), PUnit.unit) (fun i _ =>
        if (a[o + i]! != b[p + i]!) = true then ForInStep.done (some false, PUnit.unit)
        else ForInStep.yield (none, PUnit.unit)) = (none, PUnit.unit) := by
        cases hres : forIn (m := Id) (List.range' 0 n 1) ((none : Option Bool), PUnit.unit) (fun i _ =>
          if (a[o + i]! != b[p + i]!) = true then ForInStep.done (some false, PUnit.unit)
          else ForInStep.yield (none, PUnit.unit)) with
        | mk fst snd =>
          cases fst with
          | none => cases snd; rfl
          | some v =>
            rw [hres] at ht
            have hv : v = true := ht
            exact absurd (by rw [hres, hv]) hne
      exact (hiff.mp hnone) i (List.mem_range'.mpr ⟨i, hi, by omega⟩)
    · intro ⟨_, _, hall⟩
      have hnone := hiff.mpr (fun i hi => by
        obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
        simpa using hall k hk)
      rw [hnone]

/-- `bytesEq a b = true` if and only if `a = b`! -/
theorem bytesEq_iff (a b : ByteArray) : bytesEq a b = true ↔ a = b := by
  unfold bytesEq
  rw [Bool.and_eq_true, beq_iff_eq, fast_sameAt_iff]
  constructor
  · rintro ⟨hsz, _, _, hall⟩
    apply Proofs.byteArray_ext
    apply Array.ext
    · exact hsz
    · intro i h1 h2
      have hi : i < a.size := h1
      have h := hall i hi
      simp only [Nat.zero_add] at h
      rw [getElem!_pos a i hi, getElem!_pos b i (hsz ▸ hi)] at h
      exact h
  · rintro rfl
    exact ⟨rfl, by omega, by omega, fun _ _ => rfl⟩

theorem bytesEq_refl (a : ByteArray) : bytesEq a a = true :=
  (bytesEq_iff a a).mpr rfl

theorem bytesEq_symm (a b : ByteArray) : bytesEq a b = bytesEq b a := by
  cases h1 : bytesEq a b <;> cases h2 : bytesEq b a
  · rfl
  · exfalso; have := (bytesEq_iff b a).mp h2; subst this; rw [bytesEq_refl] at h1; exact Bool.noConfusion h1
  · exfalso; have := (bytesEq_iff a b).mp h1; subst this; rw [bytesEq_refl] at h2; exact Bool.noConfusion h2
  · rfl

private theorem fast_zeroed_spec (n cap : Nat) :
    (Fast.zeroed n cap).size = n ∧ ∀ i < n, (Fast.zeroed n cap)[i]! = 0 := by
  unfold Fast.zeroed Fast.pushZeros
  have heq : (Id.run do
      let mut out := ByteArray.emptyWithCapacity (if cap > n then cap else n)
      for _ in [0:n] do
        out := out.push 0
      return out) = (List.range' 0 n 1).foldl (fun out _ => out.push 0)
        (ByteArray.emptyWithCapacity (if cap > n then cap else n)) := by
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
    have hsz : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
    rw [hsz]
    exact list_forIn_yield_foldl (List.range' 0 n 1) _ (fun (_ : Nat) (out : ByteArray) => out.push 0)
  rw [heq]
  have h0 : (ByteArray.emptyWithCapacity (if cap > n then cap else n)).size = 0 := rfl
  refine ⟨by rw [push_repeat_list_size, h0, List.length_range']; omega, fun i hi => ?_⟩
  have hg := push_repeat_list_get 0 (List.range' 0 n 1)
    (ByteArray.emptyWithCapacity (if cap > n then cap else n)) i (by rw [h0, List.length_range']; omega)
  rw [h0] at hg
  simpa using hg

theorem zero32_size : zero32.size = 32 := (fast_zeroed_spec 32 32).1

/-- Universal classification of `shortId n` (`n < 65536`) under `isSystemPackage`:
true iff `n ∈ {0x1, 0x2, 0x3, 0xb, 0xdee9}`. -/
theorem isSystemPackage_shortId (n : Nat) (hn : n < 65536) :
    isSystemPackage (shortId n) =
      (n == 0x1 || n == 0x2 || n == 0x3 || n == 0xb || n == 0xdee9) := by
  have hz := fast_zeroed_spec 30 32
  have hsz : (shortId n).size = 32 := by
    unfold shortId
    rw [ByteArray.size_push, ByteArray.size_push, hz.1]
  have hpre : ∀ i < 30, (shortId n)[i]! = 0 := by
    intro i hi
    unfold shortId
    have hi1 : i < ((Fast.zeroed 30 32).push (n / 256).toUInt8).size := by
      rw [ByteArray.size_push, hz.1]; omega
    have hi2 : i < (((Fast.zeroed 30 32).push (n / 256).toUInt8).push (n % 256).toUInt8).size := by
      rw [ByteArray.size_push]; omega
    rw [getElem!_pos _ i hi2, byteArray_getElem_push _ _ i hi2]
    simp only [hi1, ↓reduceDIte]
    rw [byteArray_getElem_push _ _ i hi1]
    have hi0 : i < (Fast.zeroed 30 32).size := by rw [hz.1]; exact hi
    simp only [hi0, ↓reduceDIte]
    have := hz.2 i hi
    rw [getElem!_pos _ i hi0] at this
    exact this
  have h30 : (shortId n)[30]! = (n / 256).toUInt8 := by
    unfold shortId
    have hlt2 : 30 < (((Fast.zeroed 30 32).push (n / 256).toUInt8).push (n % 256).toUInt8).size := by
      rw [ByteArray.size_push, ByteArray.size_push, hz.1]; omega
    have hlt1 : 30 < ((Fast.zeroed 30 32).push (n / 256).toUInt8).size := by
      rw [ByteArray.size_push, hz.1]; omega
    rw [getElem!_pos _ 30 hlt2, byteArray_getElem_push _ _ 30 hlt2]
    simp only [hlt1, ↓reduceDIte]
    rw [byteArray_getElem_push _ _ 30 hlt1]
    simp [hz.1]
  have h31 : (shortId n)[31]! = (n % 256).toUInt8 := by
    unfold shortId
    have hlt2 : 31 < (((Fast.zeroed 30 32).push (n / 256).toUInt8).push (n % 256).toUInt8).size := by
      rw [ByteArray.size_push, ByteArray.size_push, hz.1]; omega
    have hnot1 : ¬ (31 < (Fast.zeroed 30 32).size + 1) := by rw [hz.1]; omega
    rw [getElem!_pos _ 31 hlt2, byteArray_getElem_push _ _ 31 hlt2]
    simp [ByteArray.size_push, hnot1]
  have htail : (shortId n)[30]!.toNat * 256 + (shortId n)[31]!.toNat = n := by
    rw [h30, h31]
    have hd : (n / 256).toUInt8.toNat = n / 256 := by
      simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n / 256 < 256)]
    have hm : (n % 256).toUInt8.toNat = n % 256 := by
      simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt n (by decide : 0 < 256))]
    rw [hd, hm]; omega
  unfold isSystemPackage
  simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz30 : ([:30] : Std.Legacy.Range).size = 30 := by decide
  rw [hsz30]
  have hloop : ∀ l : List Nat, (∀ i ∈ l, i < 30) →
      forIn (m := Id) l ((none : Option Bool), PUnit.unit) (fun i _ =>
        if ((shortId n)[i]! != 0) = true then ForInStep.done (some false, PUnit.unit)
        else ForInStep.yield (none, PUnit.unit)) = (none, PUnit.unit) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hmem
      have hx := hmem x (List.mem_cons_self ..)
      simp only [List.forIn_cons, Bind.bind, hpre x hx,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun i hi => hmem i (List.mem_cons_of_mem x hi))
  rw [hloop (List.range' 0 30 1) (fun i hi => by obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi; omega)]
  simp only [htail]

/-- All 5 well-known Sui system packages are accepted by `isSystemPackage`, while non-package
system objects (`0x5`, `0x6`, `0x7`, `0x8`, `0xacc`) are rejected. -/
theorem isSystemPackage_known :
    isSystemPackage idMoveStdlib = true ∧
    isSystemPackage idSuiFramework = true ∧
    isSystemPackage idSuiSystem = true ∧
    isSystemPackage idBridgePkg = true ∧
    isSystemPackage idDeepbook = true ∧
    isSystemPackage idSystemState = false ∧
    isSystemPackage idClock = false ∧
    isSystemPackage idAuthenticatorState = false ∧
    isSystemPackage idRandomnessState = false ∧
    isSystemPackage idAccumulatorRoot = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first
      | exact (isSystemPackage_shortId 0x1 (by decide)).trans rfl
      | exact (isSystemPackage_shortId 0x2 (by decide)).trans rfl
      | exact (isSystemPackage_shortId 0x3 (by decide)).trans rfl
      | exact (isSystemPackage_shortId 0xb (by decide)).trans rfl
      | exact (isSystemPackage_shortId 0xdee9 (by decide)).trans rfl
      | exact (isSystemPackage_shortId 0x5 (by decide)).trans rfl
      | exact (isSystemPackage_shortId 0x6 (by decide)).trans rfl
      | exact (isSystemPackage_shortId 0x7 (by decide)).trans rfl
      | exact (isSystemPackage_shortId 0x8 (by decide)).trans rfl
      | exact (isSystemPackage_shortId 0xacc (by decide)).trans rfl)

theorem isSystemPackage_rejects_wrong_size (id : ByteArray) (h : id.size ≠ 32) :
    isSystemPackage id = false := by
  unfold isSystemPackage
  have hne : (id.size != 32) = true := bne_iff_ne.mpr h
  simp [hne]

/-- `MissingDeps.empty` is empty, and adding a package makes `isEmpty = false`. -/
theorem missingDeps_empty_isEmpty : MissingDeps.empty.isEmpty = true := rfl

theorem missingDeps_addPackage_not_empty (m : MissingDeps) (pid : ByteArray) :
    (m.addPackage pid).isEmpty = false := by
  unfold MissingDeps.addPackage MissingDeps.isEmpty
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([:m.packages.size] : Std.Legacy.Range).size = m.packages.size := by
    simp [Std.Legacy.Range.size]
  rw [hsz]
  have hcases : ∀ l : List Nat, (∀ i ∈ l, i < m.packages.size) →
      ((forIn (m := Id) l ((none : Option MissingDeps), PUnit.unit) (fun i _ =>
        if bytesEq m.packages[i]! pid = true then ForInStep.done (some m, PUnit.unit)
        else ForInStep.yield (none, PUnit.unit))).1 = some m ∧ m.packages.size > 0) ∨
      (forIn (m := Id) l ((none : Option MissingDeps), PUnit.unit) (fun i _ =>
        if bytesEq m.packages[i]! pid = true then ForInStep.done (some m, PUnit.unit)
        else ForInStep.yield (none, PUnit.unit))).1 = none := by
    intro l
    induction l with
    | nil => intro _; right; rfl
    | cons x xs ih =>
      intro hmem
      have hxlt : x < m.packages.size := hmem x (List.mem_cons_self ..)
      by_cases hx : bytesEq m.packages[x]! pid = true
      · left
        exact ⟨by simp [List.forIn_cons, Bind.bind, Pure.pure, hx], by omega⟩
      · simp only [List.forIn_cons, Bind.bind, hx, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun i hi => hmem i (List.mem_cons_of_mem x hi))
  have hres := hcases (List.range' 0 m.packages.size 1) (fun i hi => by
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi; omega)
  rcases hres with ⟨hsome, hpos⟩ | hnone
  · rw [hsome]
    have hne0 : (m.packages.size == 0) = false := beq_false_of_ne (by omega)
    simp [hne0]
  · rw [hnone]
    simp

end Proofs.SuiExec.Gas
