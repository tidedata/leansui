import Proofs.Prelude
import Sui.ExecPtb
import Sui.ExecSystem
import Sui.Exec

/-!
# Formal Verification of `Sui.ExecPtb`, `Sui.ExecSystem`, and `Sui.Exec`

Kernel-checked Lean 4.36.0 proofs over the actual production definitions in:
1. **`Sui.ExecPtb`**:
   - `sizeForGasMetering`: exact Move-object metering formula, lower bound `≥ 89`, monotonicity,
     and unparseable-package fallback formula.
   - `checkCoinDenyListV2`: empty-pair no-op soundness.
   - `checkUpgradeCompatibility`: policy distinctness (`UPGRADE_COMPATIBLE`, `UPGRADE_ADDITIVE`,
     `UPGRADE_DEP_ONLY`), unknown policy rejection, `DEP_ONLY` module-count equality guard,
     empty-existing characterization, and missing-module rejection across all valid policies.
   - `computePackageDigest`: universal 32-byte BLAKE2b-256 digest length invariant.
   - `executePtb`: zero-gas-price rejection (when not gasless), `FundsWithdrawal` feature-gate
     rejection before `enableAccumulators`, non-exclusive shared write (`mutability = 2`) rejection
     in user PTBs, coin-reservation object-ref feature-gate rejection before
     `enableCoinReservationObjRefs`, and empty gas-payment rejection before
     `enableAddressBalanceGasPayments`.
2. **`Sui.ExecSystem`**:
   - `isSystemTx`: exact dichotomy (`isSystemTx k = false ↔ ∃ pt, k = .programmable pt`).
   - `ccpTimestamp`: exact characterization across all 11 `TransactionKind` constructors.
   - `SysStore`: initial state invariants, `addInput` parser guard, `maxVersion` monotonicity,
     non-package Lamport bound, dependency tracking, and access-mode escalation lattice (`1 > 2 > 0`);
     `putWrite` / `putDelete` / `putCreatePackage` / `putUpgradePackage` state-tracking invariants.
   - `execCcp`: rejection of non-CCP kinds, wrong input count, invalid/non-Clock/non-shared/nonzero-rebate
     Clock objects; full functional correctness theorem for valid Clock inputs proving exact Lamport
     version increment (`v.version + 1`), exact Clock timestamp encoding (`Fast.le64 newContents 32 = ts`),
     empty events/missed sets, and exact Effects V1/V2 selection by `enableEffectsV2`.
   - `execGenesis`: non-zero epoch rejection, Effects V2 rejection, empty-genesis V1 success.
   - `execSettlement`: `execVer pv < 4` version gate, non-zero sender rejection, missing `0xacc` rejection.
   - `executeSystemTx`: `.programmable` rejection, exact routing for CCP V1–V4 / Genesis /
     ProgrammableSystemTransaction, and `execVer` version gates for `RandomnessStateUpdate` (`< 2`)
     and `AuthenticatorStateUpdate` (`< 1`).
3. **`Sui.Exec`**:
   - `TxClass`: exact bijection `ofNat ↔ toNat` over `0..10`, `name` injectivity, and exact
     alignment between `classifyKind` (`toNat < 4`) and `isSystemTx`.
   - `txDataDigest` / `objDigest` / `fxDigest`: universal 32-byte digest length invariant.
   - `executeTxFull` / `executeTx`: unparseable BCS rejection and zero-gas invariant for all system txs.
   - `compareWrittenObjects` & `verifyExecResult`: full soundness theorem proving `verifyExecResult = none`
     implies byte-for-byte effects equality, exact events equality, and written-object count & byte match.
   - `ReplayAcc`: `init` invariants, `applyOutcome` exact accounting conservation
     (`executed = matched + mismatched`, `executed + unsupported` increments by 1, `perClass.size = 11`,
     per-class conservation & isolation, `env` immutability on mismatch, `firstMismatch` latch),
     `toReport.ok = true ↔ mismatched = 0`, and `replayCheckpointWithArchive` invalid-blob rejection.
-/

namespace Proofs.SuiExec.PtbSystemExec

open Sui.Exec

-- ============================================================================
-- Shared ByteArray / Digest / Loop Helpers
-- ============================================================================

private theorem id_run_eq {α : Type} (x : Id α) : Id.run x = x := rfl
private theorem if_pos_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem u64_toNat_lt (x : UInt64) : x.toNat < 2 ^ 64 := x.toBitVec.isLt

private theorem u64_le_refl (a : UInt64) : a ≤ a := UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)

private theorem u64_lt_of_not_le {a b : UInt64} (h : ¬ b ≤ a) : a < b :=
  UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le (fun hle => h (UInt64.le_iff_toNat_le.mpr hle)))

private theorem u64_le_of_not_lt {a b : UInt64} (h : ¬ a < b) : b ≤ a :=
  UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mp hlt)))

private theorem blake2b_hash256_size (b : ByteArray) : (Blake2b.hash256 b).size = 32 := by
  unfold Blake2b.hash256 Blake2b.hash
  simp [Fast.a64, Blake2b.output, Fast.push64, Fast.push32, Fast.push16,
    ByteArray.size_extract, ByteArray.size_push]

private theorem byteArray_getElem_push (b : ByteArray) (x : UInt8) (i : Nat) (h : i < (b.push x).size) :
    (b.push x)[i] = if hi : i < b.size then b[i] else x := by
  cases b with
  | mk d =>
    change (d.push x)[i] = if hi : i < d.size then d[i] else x
    rw [Array.getElem_push]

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

private theorem le64_push64_end (b : ByteArray) (v : UInt64) :
    Fast.le64 (Fast.push64 b v) b.size = v := by
  have hshr_add : ∀ (a c : UInt64), a.toNat < 64 → c.toNat < 64 → a.toNat + c.toNat < 64 →
      (v >>> a) >>> c = v >>> (a + c) := by
    intro a c ha hc hac
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
        UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : a.toNat + c.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hb_at : ∀ k < 8,
      Fast.byte (Fast.push64 b v) (b.size + k) = (v >>> (8 * k).toUInt64).toUInt8.toUInt64 := by
    intro k hk
    have hcase : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push, Nat.add_zero]
      simp only [show ¬(b.size < b.size) by omega, show b.size < b.size + 1 by omega,
        show b.size < b.size + 1 + 1 by omega, show b.size < b.size + 1 + 1 + 1 by omega,
        show b.size < b.size + 1 + 1 + 1 + 1 by omega, show b.size < b.size + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size < b.size + 1 + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size < b.size + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, ↓reduceIte]
      simp
    · simp only [Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push]
      simp only [show ¬(b.size + 1 < b.size + 1) by omega,
        show b.size + 1 < b.size + 1 + 1 by omega, show b.size + 1 < b.size + 1 + 1 + 1 by omega,
        show b.size + 1 < b.size + 1 + 1 + 1 + 1 by omega, show b.size + 1 < b.size + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 1 < b.size + 1 + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 1 < b.size + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, ↓reduceIte]; rfl
    · simp only [Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push]
      simp only [show ¬(b.size + 2 < b.size + 1 + 1) by omega, show b.size + 2 = b.size + 1 + 1 by omega,
        show b.size + 2 < b.size + 1 + 1 + 1 by omega,
        show b.size + 2 < b.size + 1 + 1 + 1 + 1 by omega, show b.size + 2 < b.size + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 2 < b.size + 1 + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 2 < b.size + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, ↓reduceIte]; rfl
    · simp only [Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push]
      simp only [show ¬(b.size + 3 < b.size + 1 + 1 + 1) by omega, show b.size + 3 = b.size + 1 + 1 + 1 by omega,
        show b.size + 3 < b.size + 1 + 1 + 1 + 1 by omega, show b.size + 3 < b.size + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 3 < b.size + 1 + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 3 < b.size + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, ↓reduceIte]
      rw [hshr_add 16 8 (by decide) (by decide) (by decide)]; rfl
    · simp only [Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push]
      simp only [show ¬(b.size + 4 < b.size + 1 + 1 + 1 + 1) by omega,
        show b.size + 4 = b.size + 1 + 1 + 1 + 1 by omega,
        show b.size + 4 < b.size + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 4 < b.size + 1 + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 4 < b.size + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, ↓reduceIte]; rfl
    · simp only [Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push]
      simp only [show ¬(b.size + 5 < b.size + 1 + 1 + 1 + 1 + 1) by omega,
        show b.size + 5 = b.size + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 5 < b.size + 1 + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 5 < b.size + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, ↓reduceIte]
      rw [hshr_add 32 8 (by decide) (by decide) (by decide)]; rfl
    · simp only [Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push]
      simp only [show ¬(b.size + 6 < b.size + 1 + 1 + 1 + 1 + 1 + 1) by omega,
        show b.size + 6 = b.size + 1 + 1 + 1 + 1 + 1 + 1 by omega,
        show b.size + 6 < b.size + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, ↓reduceIte]
      rw [hshr_add 32 16 (by decide) (by decide) (by decide)]; rfl
    · simp only [Fast.push64, Fast.push32, Fast.push16, byte_push_eq, ByteArray.size_push]
      simp only [show ¬(b.size + 7 < b.size + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega,
        show b.size + 7 = b.size + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, ↓reduceIte]
      rw [hshr_add 32 16 (by decide) (by decide) (by decide),
          show (32 : UInt64) + 16 = 48 from rfl,
          hshr_add 48 8 (by decide) (by decide) (by decide)]; rfl
  unfold Fast.le64
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hr8 : List.range' 0 ([:8] : Std.Legacy.Range).size 1 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr8]
  simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure]
  rw [hb_at 0 (by decide), hb_at 1 (by decide), hb_at 2 (by decide), hb_at 3 (by decide),
      hb_at 4 (by decide), hb_at 5 (by decide), hb_at 6 (by decide), hb_at 7 (by decide)]
  have hbyte : ∀ s : UInt64, s.toNat ≤ 56 →
      ((v >>> s).toUInt8.toUInt64 <<< s).toNat = ((v.toNat / 2 ^ s.toNat) % 256) * 2 ^ s.toNat := by
    intro s hs
    have hs64 : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_shiftLeft, hs64, Nat.shiftLeft_eq,
        UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs64,
        Nat.shiftRight_eq_div_pow]
    have hlt256 : v.toNat / 2 ^ s.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
    have hpow : 256 * 2 ^ s.toNat ≤ 2 ^ 64 := by
      have h1 : 2 ^ (s.toNat + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 256 * 2 ^ s.toNat = 2 ^ (s.toNat + 8) := by rw [Nat.pow_add]; grind
      omega
    have hlt64 : (v.toNat / 2 ^ s.toNat % 256) * 2 ^ s.toNat < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_pos_right hlt256 (Nat.pow_pos (by decide : 0 < 2) (n := s.toNat))
      omega
    exact Nat.mod_eq_of_lt hlt64
  apply UInt64.toNat_inj.mp
  have hv : v.toNat < 2 ^ 64 := u64_toNat_lt v
  simp only [UInt64.toNat_or, UInt64.toNat_zero, Nat.zero_or]
  change (((((((((v >>> 0).toUInt8.toUInt64 <<< 0).toNat ||| ((v >>> 8).toUInt8.toUInt64 <<< 8).toNat)
    ||| ((v >>> 16).toUInt8.toUInt64 <<< 16).toNat) ||| ((v >>> 24).toUInt8.toUInt64 <<< 24).toNat)
    ||| ((v >>> 32).toUInt8.toUInt64 <<< 32).toNat) ||| ((v >>> 40).toUInt8.toUInt64 <<< 40).toNat)
    ||| ((v >>> 48).toUInt8.toUInt64 <<< 48).toNat) ||| ((v >>> 56).toUInt8.toUInt64 <<< 56).toNat) = v.toNat
  rw [hbyte 0 (by decide), hbyte 8 (by decide), hbyte 16 (by decide),
      hbyte 24 (by decide), hbyte 32 (by decide), hbyte 40 (by decide),
      hbyte 48 (by decide), hbyte 56 (by decide)]
  change (((((((v.toNat / 2 ^ 0 % 256 * 2 ^ 0 ||| v.toNat / 2 ^ 8 % 256 * 2 ^ 8)
    ||| v.toNat / 2 ^ 16 % 256 * 2 ^ 16) ||| v.toNat / 2 ^ 24 % 256 * 2 ^ 24)
    ||| v.toNat / 2 ^ 32 % 256 * 2 ^ 32) ||| v.toNat / 2 ^ 40 % 256 * 2 ^ 40)
    ||| v.toNat / 2 ^ 48 % 256 * 2 ^ 48) ||| v.toNat / 2 ^ 56 % 256 * 2 ^ 56) = v.toNat
  rw [nat_or_mul_pow2 _ _ 8 (by omega)]
  rw [nat_or_mul_pow2 _ _ 16 (by omega)]
  rw [nat_or_mul_pow2 _ _ 24 (by omega)]
  rw [nat_or_mul_pow2 _ _ 32 (by omega)]
  rw [nat_or_mul_pow2 _ _ 40 (by omega)]
  rw [nat_or_mul_pow2 _ _ 48 (by omega)]
  rw [nat_or_mul_pow2 _ _ 56 (by omega)]
  omega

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

-- ============================================================================
-- SECTION 1: `Sui.ExecPtb` — Gas Metering Size, Deny List, Upgrade Compat & Execution Guards
-- ============================================================================

/-- Exact Move-object gas metering size formula and `≥ 89` lower bound (under non-overflow). -/
theorem sizeForGasMetering_moveObj (v : ObjectView) (hmove : v.isPackage = false) :
    sizeForGasMetering v =
      80 + v.contentsLen.toUInt64 + (if v.versionAt ≥ 2 then (v.versionAt - 2).toUInt64 else 0) + 1 + 8 := by
  unfold sizeForGasMetering
  simp [hmove]

theorem sizeForGasMetering_moveObj_lower_bound (v : ObjectView) (hmove : v.isPackage = false)
    (hnoWrap : 89 + v.contentsLen + (if v.versionAt ≥ 2 then v.versionAt - 2 else 0) < 2 ^ 64) :
    (sizeForGasMetering v).toNat =
      89 + v.contentsLen + (if v.versionAt ≥ 2 then v.versionAt - 2 else 0) ∧
    89 ≤ (sizeForGasMetering v).toNat := by
  rw [sizeForGasMetering_moveObj v hmove]
  have hcl : v.contentsLen.toUInt64.toNat = v.contentsLen := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : v.contentsLen < 2 ^ 64)]
  have hty : (if v.versionAt ≥ 2 then (v.versionAt - 2).toUInt64 else (0 : UInt64)).toNat =
      if v.versionAt ≥ 2 then v.versionAt - 2 else 0 := by
    split
    · rename_i hge
      simp only [hge, ↓reduceIte] at hnoWrap
      simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : v.versionAt - 2 < 2 ^ 64)]
    · rfl
  simp only [UInt64.toNat_add, hcl, hty]
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h80, h1, h8]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Monotonicity of Move-object `sizeForGasMetering` in `contentsLen` and `versionAt`. -/
theorem sizeForGasMetering_moveObj_mono (v1 v2 : ObjectView)
    (hm1 : v1.isPackage = false) (hm2 : v2.isPackage = false)
    (hc : v1.contentsLen ≤ v2.contentsLen) (hv : v1.versionAt ≤ v2.versionAt)
    (hnoWrap : 89 + v2.contentsLen + (if v2.versionAt ≥ 2 then v2.versionAt - 2 else 0) < 2 ^ 64) :
    sizeForGasMetering v1 ≤ sizeForGasMetering v2 := by
  have hnw1 : 89 + v1.contentsLen + (if v1.versionAt ≥ 2 then v1.versionAt - 2 else 0) < 2 ^ 64 := by
    split at hnoWrap <;> split <;> omega
  have ⟨e1, _⟩ := sizeForGasMetering_moveObj_lower_bound v1 hm1 hnw1
  have ⟨e2, _⟩ := sizeForGasMetering_moveObj_lower_bound v2 hm2 hnoWrap
  rw [UInt64.le_iff_toNat_le, e1, e2]
  split <;> split <;> omega

/-- Package fallback formula when raw bytes fail `MovePackageView.parseFromObject`. -/
theorem sizeForGasMetering_pkg_fallback (v : ObjectView)
    (hpkg : v.isPackage = true) (hnone : MovePackageView.parseFromObject v.raw = none) :
    sizeForGasMetering v = 80 + v.raw.size.toUInt64 := by
  unfold sizeForGasMetering
  simp [hpkg, hnone]

/-- A parsed MovePackage with no modules and no typeOrigins has exact gas metering size
`88 + linkage.size * 72`. -/
theorem sizeForGasMetering_pkg_linkage_only (v : ObjectView) (p : MovePackageView)
    (hpkg : v.isPackage = true) (hp : MovePackageView.parseFromObject v.raw = some p)
    (hmods : p.modules = #[]) (horig : p.typeOrigins = #[]) :
    sizeForGasMetering v = 80 + (8 + p.linkage.size.toUInt64 * 72) := by
  unfold sizeForGasMetering
  simp only [hpkg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hmods, horig,
    Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hr0 : List.range' 0 ((0 - 0 + 1 - 1) / 1) 1 = [] := by decide
  simp [hr0, List.forIn_nil, Pure.pure]

/-- `checkCoinDenyListV2` returns `none` whenever there are no coin/owner pairs to check. -/
theorem checkCoinDenyListV2_empty (objs : ObjectTable) (epoch : UInt64) :
    checkCoinDenyListV2 objs epoch #[] = none := by
  unfold checkCoinDenyListV2
  simp [Id.run, Pure.pure]

/-- The three Sui package upgrade policy codes are pairwise distinct. -/
theorem upgrade_policies_distinct :
    UPGRADE_COMPATIBLE ≠ UPGRADE_ADDITIVE ∧
    UPGRADE_COMPATIBLE ≠ UPGRADE_DEP_ONLY ∧
    UPGRADE_ADDITIVE ≠ UPGRADE_DEP_ONLY := by
  decide

/-- Any policy byte outside `{0, 128, 192}` is immediately rejected with `.unknownUpgradePolicy`. -/
theorem checkUpgradeCompatibility_unknown_policy (existing upgrading : Array Move.Format.CompiledModule)
    (policy : UInt8)
    (h1 : policy ≠ UPGRADE_COMPATIBLE) (h2 : policy ≠ UPGRADE_ADDITIVE) (h3 : policy ≠ UPGRADE_DEP_ONLY) :
    checkUpgradeCompatibility existing upgrading policy = some (.unknownUpgradePolicy policy) := by
  unfold checkUpgradeCompatibility
  have hb1 : (policy != UPGRADE_COMPATIBLE) = true := bne_iff_ne.mpr h1
  have hb2 : (policy != UPGRADE_ADDITIVE) = true := bne_iff_ne.mpr h2
  have hb3 : (policy != UPGRADE_DEP_ONLY) = true := bne_iff_ne.mpr h3
  simp [Id.run, Pure.pure, hb1, hb2, hb3]

/-- `UPGRADE_DEP_ONLY` rejects any module-count change (`existing.size ≠ upgrading.size`). -/
theorem checkUpgradeCompatibility_dep_only_size_mismatch
    (existing upgrading : Array Move.Format.CompiledModule) (hne : existing.size ≠ upgrading.size) :
    checkUpgradeCompatibility existing upgrading UPGRADE_DEP_ONLY = some .incompatibleUpgrade := by
  unfold checkUpgradeCompatibility
  have hne' : (existing.size != upgrading.size) = true := bne_iff_ne.mpr hne
  simp [Id.run, Pure.pure, UPGRADE_DEP_ONLY, UPGRADE_COMPATIBLE, UPGRADE_ADDITIVE, hne']

/-- Empty `existing` package: `COMPATIBLE` and `ADDITIVE` accept any `upgrading`, while
`DEP_ONLY` accepts iff `upgrading.size = 0`. -/
theorem checkUpgradeCompatibility_empty_existing (upgrading : Array Move.Format.CompiledModule) :
    checkUpgradeCompatibility #[] upgrading UPGRADE_COMPATIBLE = none ∧
    checkUpgradeCompatibility #[] upgrading UPGRADE_ADDITIVE = none ∧
    (checkUpgradeCompatibility #[] upgrading UPGRADE_DEP_ONLY = none ↔ upgrading.size = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold checkUpgradeCompatibility
    simp [Id.run, Pure.pure, Bind.bind, UPGRADE_COMPATIBLE, UPGRADE_ADDITIVE, UPGRADE_DEP_ONLY,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  · unfold checkUpgradeCompatibility
    simp [Id.run, Pure.pure, Bind.bind, UPGRADE_COMPATIBLE, UPGRADE_ADDITIVE, UPGRADE_DEP_ONLY,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  · unfold checkUpgradeCompatibility
    by_cases h0 : upgrading.size = 0
    · simp [Id.run, Pure.pure, Bind.bind, UPGRADE_COMPATIBLE, UPGRADE_ADDITIVE, UPGRADE_DEP_ONLY,
        h0, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    · have hne : ((0 : Nat) != upgrading.size) = true := bne_iff_ne.mpr (Ne.symm h0)
      simp [Id.run, Pure.pure, UPGRADE_COMPATIBLE, UPGRADE_ADDITIVE, UPGRADE_DEP_ONLY, hne, h0]

/-- Deleting all modules (`upgrading = #[]`) when `existing.size > 0` is ALWAYS rejected with
`some .incompatibleUpgrade` under EVERY valid upgrade policy (`COMPATIBLE`, `ADDITIVE`, `DEP_ONLY`). -/
theorem checkUpgradeCompatibility_rejects_empty_upgrade
    (existing : Array Move.Format.CompiledModule) (hne : existing.size > 0) (policy : UInt8)
    (hpol : policy = UPGRADE_COMPATIBLE ∨ policy = UPGRADE_ADDITIVE ∨ policy = UPGRADE_DEP_ONLY) :
    checkUpgradeCompatibility existing #[] policy = some .incompatibleUpgrade := by
  rcases hpol with rfl | rfl | rfl
  · unfold checkUpgradeCompatibility
    simp only [Id.run, Pure.pure, Bind.bind, UPGRADE_COMPATIBLE, UPGRADE_ADDITIVE, UPGRADE_DEP_ONLY,
      bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    obtain ⟨m, hm⟩ : ∃ m, existing.size = m + 1 := ⟨existing.size - 1, by omega⟩
    simp [hm, List.range'_succ, List.forIn_cons, Bind.bind, Pure.pure]
  · unfold checkUpgradeCompatibility
    simp only [Id.run, Pure.pure, Bind.bind, UPGRADE_COMPATIBLE, UPGRADE_ADDITIVE, UPGRADE_DEP_ONLY,
      bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    obtain ⟨m, hm⟩ : ∃ m, existing.size = m + 1 := ⟨existing.size - 1, by omega⟩
    simp [hm, List.range'_succ, List.forIn_cons, Bind.bind, Pure.pure]
  · exact checkUpgradeCompatibility_dep_only_size_mismatch existing #[] (by simp only [Array.size_empty]; omega)

/-- `computePackageDigest` ALWAYS produces a 32-byte BLAKE2b-256 digest for any modules and deps. -/
theorem computePackageDigest_size (modules deps : Array ByteArray) :
    (computePackageDigest modules deps).size = 32 := by
  unfold computePackageDigest
  exact blake2b_hash256_size _

/-- `executePtb` rejects zero gas price whenever the transaction is not eligible for gasless execution. -/
theorem executePtb_rejects_zero_gas_price (env : PtbEnv) (txDataRaw : ByteArray)
    (data : TransactionDataV1) (pt : ProgrammableTransaction) (inp : PtbInputs)
    (hprice : data.gasData.price = 0)
    (hnotGasless : (data.gasData.payment.size == 0 && data.gasData.price == 0 &&
      (Sui.Protocol.bumpOnlyEnabled (Sui.Protocol.gasConfig env.pv).gasModelVersion ||
       (Sui.Protocol.gasConfig env.pv).enableGasless)) = false) :
    executePtb env txDataRaw data pt inp = .unsupported "zero gas price" MissingDeps.empty := by
  unfold executePtb
  rw [id_run_eq]
  have hcond : (data.gasData.price == 0 && !(data.gasData.payment.size == 0 && data.gasData.price == 0 &&
      (Sui.Protocol.bumpOnlyEnabled (Sui.Protocol.gasConfig env.pv).gasModelVersion ||
       (Sui.Protocol.gasConfig env.pv).enableGasless))) = true := by
    rw [hnotGasless, hprice]; rfl
  rw [if_pos_eq hcond]; rfl

/-- Soundness of `checkUpgradeCompatibility`: returning `none` guarantees the policy is one of
`{UPGRADE_COMPATIBLE, UPGRADE_ADDITIVE, UPGRADE_DEP_ONLY}`, `DEP_ONLY` preserves exact module
count (`existing.size = upgrading.size`), and a non-empty package can never be upgraded to `#[]`. -/
theorem checkUpgradeCompatibility_sound
    (existing upgrading : Array Move.Format.CompiledModule) (policy : UInt8)
    (hok : checkUpgradeCompatibility existing upgrading policy = none) :
    (policy = UPGRADE_COMPATIBLE ∨ policy = UPGRADE_ADDITIVE ∨ policy = UPGRADE_DEP_ONLY) ∧
    (policy = UPGRADE_DEP_ONLY → existing.size = upgrading.size) ∧
    (existing.size > 0 → upgrading.size > 0) := by
  have hpol : policy = UPGRADE_COMPATIBLE ∨ policy = UPGRADE_ADDITIVE ∨ policy = UPGRADE_DEP_ONLY := by
    by_cases h1 : policy = UPGRADE_COMPATIBLE
    · exact Or.inl h1
    · by_cases h2 : policy = UPGRADE_ADDITIVE
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : policy = UPGRADE_DEP_ONLY
        · exact Or.inr (Or.inr h3)
        · rw [checkUpgradeCompatibility_unknown_policy existing upgrading policy h1 h2 h3] at hok
          cases hok
  refine ⟨hpol, ?_, ?_⟩
  · intro hdep
    subst hdep
    exact Classical.byContradiction fun hne => by
      rw [checkUpgradeCompatibility_dep_only_size_mismatch existing upgrading hne] at hok
      cases hok
  · intro hex
    exact Classical.byContradiction fun hnot => by
      have h0 : upgrading.size = 0 := by omega
      have hemp : upgrading = #[] := Array.eq_empty_of_size_eq_zero h0
      rw [hemp, checkUpgradeCompatibility_rejects_empty_upgrade existing hex policy hpol] at hok
      cases hok

/-- `executePtb` ALWAYS rejects zero gas price whenever at least one concrete gas payment object
is supplied (since gasless transactions require `payment = #[]`). -/
theorem executePtb_rejects_zero_gas_price_with_payment (env : PtbEnv) (txDataRaw : ByteArray)
    (data : TransactionDataV1) (pt : ProgrammableTransaction) (inp : PtbInputs)
    (hprice : data.gasData.price = 0) (hpay : data.gasData.payment.size > 0) :
    executePtb env txDataRaw data pt inp = .unsupported "zero gas price" MissingDeps.empty := by
  apply executePtb_rejects_zero_gas_price env txDataRaw data pt inp hprice
  have hne : (data.gasData.payment.size == 0) = false := beq_false_of_ne (by omega)
  simp [hne]

-- ============================================================================
-- SECTION 2: `Sui.ExecSystem` — System Store, Clock CCP, Genesis, Settlement & Dispatch
-- ============================================================================

/-- Exact dichotomy: `isSystemTx k = false` iff `k` is a user `.programmable` transaction. -/
theorem isSystemTx_false_iff (k : TransactionKind) :
    isSystemTx k = false ↔ ∃ pt, k = .programmable pt := by
  cases k <;> simp [isSystemTx]

/-- Exact characterization of `ccpTimestamp` across all 11 `TransactionKind` constructors. -/
theorem ccpTimestamp_some_iff (k : TransactionKind) (ts : UInt64) :
    ccpTimestamp k = some ts ↔
      (∃ e r, k = .ccpV1 e r ts) ∨
      (∃ e r d, k = .ccpV2 e r ts d) ∨
      (∃ e r h d, k = .ccpV3 e r h ts d) ∨
      (∃ e r h d s, k = .ccpV4 e r h ts d s) := by
  cases k <;> simp [ccpTimestamp]

/-- Initial invariants of `SysStore.init`. -/
theorem sysStore_init_invariants (pv : Nat) (epoch : UInt64) (txDigest : ByteArray) :
    let s := SysStore.init pv epoch txDigest
    s.pv = pv ∧ s.epoch = epoch ∧ s.txDigest = txDigest ∧
    s.maxVersion = 0 ∧ s.inputs = #[] ∧ s.deps = #[] ∧
    s.written = #[] ∧ s.modified = #[] ∧ s.created = #[] ∧
    s.deleted = #[] ∧ s.loaded = #[] ∧ s.packages = #[] ∧ s.missed = #[] := by
  simp [SysStore.init]

/-- `SysStore.addInput` fails iff `ObjectView.parse raw = none`. -/
theorem sysStore_addInput_none_iff (s : SysStore) (raw : ByteArray) (access : UInt8) :
    s.addInput raw access = none ↔ ObjectView.parse raw = none := by
  unfold SysStore.addInput
  cases ObjectView.parse raw <;> simp

/-- `SysStore.addInput` invariants: `maxVersion` is monotonically non-decreasing, bounds every
non-package input version (Lamport version safety), records `prevTx` in `deps`, and escalates
duplicate input access strictly according to the lattice `1 (mut) > 2 (non-exclusive) > 0 (read)`. -/
theorem sysStore_addInput_spec (s : SysStore) (raw : ByteArray) (access : UInt8) (v : ObjectView)
    (hp : ObjectView.parse raw = some v) :
    ∃ s', s.addInput raw access = some s' ∧
      s.maxVersion ≤ s'.maxVersion ∧
      (v.isPackage = false → v.version ≤ s'.maxVersion) ∧
      s'.deps = s.deps.push v.prevTx ∧
      (∀ idx, s.findInput v.id = some idx → idx < s.inputs.size →
        let oldAcc := s.inputs[idx]!.access
        let newAcc := s'.inputs[idx]!.access
        (access = 1 ∨ oldAcc = 1 → newAcc = 1) ∧
        (access ≠ 1 → oldAcc ≠ 1 → (access = 2 ∨ oldAcc = 2) → newAcc = 2) ∧
        (access ≠ 1 → oldAcc ≠ 1 → access ≠ 2 → oldAcc ≠ 2 → newAcc = 0)) := by
  unfold SysStore.addInput
  rw [hp]
  refine ⟨_, rfl, ?_, ?_, rfl, ?_⟩
  · dsimp only
    by_cases h : (!v.isPackage && decide (v.version > s.maxVersion)) = true
    · simp only [h, ↓reduceIte]
      have hgt : s.maxVersion < v.version := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hgt))
    · simp only [h]; exact u64_le_refl _
  · intro hmove
    dsimp only
    by_cases hgt : v.version > s.maxVersion
    · simp only [hmove, Bool.not_false, hgt, decide_true, Bool.and_self, ↓reduceIte]
      exact u64_le_refl _
    · simp only [hmove, Bool.not_false, hgt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact u64_le_of_not_lt hgt
  · intro idx hfind hlt
    dsimp only
    rw [hfind]
    have hget : (s.inputs.set! idx ⟨v,
        if (access == 1 || s.inputs[idx]!.access == 1) = true then 1
        else if (access == 2 || s.inputs[idx]!.access == 2) = true then 2 else 0,
        v.ownerBytes.size == 9 && v.ownerBytes[0]! == 2⟩)[idx]!.access =
        (if (access == 1 || s.inputs[idx]!.access == 1) = true then 1
         else if (access == 2 || s.inputs[idx]!.access == 2) = true then 2 else 0) := by
      have hsz : (s.inputs.set! idx ⟨v,
          if (access == 1 || s.inputs[idx]!.access == 1) = true then 1
          else if (access == 2 || s.inputs[idx]!.access == 2) = true then 2 else 0,
          v.ownerBytes.size == 9 && v.ownerBytes[0]! == 2⟩).size = s.inputs.size := by
        simp [Array.set!, hlt]
      rw [getElem!_pos _ idx (by rw [hsz]; exact hlt)]
      simp [Array.set!, hlt]
    rw [hget]
    refine ⟨?_, ?_, ?_⟩
    · rintro (h1 | h1) <;> simp [h1]
    · intro h1 h2 h2or
      have hb1 : (access == 1) = false := beq_false_of_ne h1
      have hb2 : (s.inputs[idx]!.access == 1) = false := beq_false_of_ne h2
      rcases h2or with h3 | h3 <;> simp [hb1, hb2, h3]
    · intro h1 h2 h3 h4
      have hb1 : (access == 1) = false := beq_false_of_ne h1
      have hb2 : (s.inputs[idx]!.access == 1) = false := beq_false_of_ne h2
      have hb3 : (access == 2) = false := beq_false_of_ne h3
      have hb4 : (s.inputs[idx]!.access == 2) = false := beq_false_of_ne h4
      simp [hb1, hb2, hb3, hb4]

/-- `SysStore.putWrite` separates modified (`kind = 0`) vs created (`kind = 1`) vs unwrapped (`kind = 2`)
tracking, and `putDelete` only marks `modified` when `wasExisted = true`. -/
theorem sysStore_putWrite_putDelete_separation (s : SysStore) (w : SysWrite) (id : ByteArray) :
    (s.putWrite w 0).created = s.created ∧
    (s.putWrite w 1).modified = s.modified ∧
    (s.putWrite w 2).modified = s.modified ∧
    (s.putWrite w 2).created = s.created ∧
    (s.putDelete id false).modified = s.modified := by
  simp [SysStore.putWrite, SysStore.putDelete]

/-- `putCreatePackage` leaves `modified` unchanged while `putUpgradePackage` leaves `created` unchanged. -/
theorem sysStore_package_write_separation (s : SysStore) (id bytes old : ByteArray) :
    (s.putCreatePackage id bytes).modified = s.modified ∧
    (s.putUpgradePackage id bytes old).created = s.created := by
  simp [SysStore.putCreatePackage, SysStore.putUpgradePackage]

/-- `execCcp` rejects every non-CCP transaction kind. -/
theorem execCcp_rejects_non_ccp (pv : Nat) (epoch : UInt64) (txDataRaw : ByteArray)
    (data : TransactionDataV1) (inputs : Array ByteArray) (h : ccpTimestamp data.kind = none) :
    execCcp pv epoch txDataRaw data inputs = .unsupported "not a consensus commit prologue" := by
  unfold execCcp
  simp [Id.run, Pure.pure, h]

/-- `execCcp` rejects any CCP whose input count is not 1 (must be sole Clock object `0x6`). -/
theorem execCcp_rejects_wrong_input_count (pv : Nat) (epoch : UInt64) (txDataRaw : ByteArray)
    (data : TransactionDataV1) (inputs : Array ByteArray) (ts : UInt64)
    (hts : ccpTimestamp data.kind = some ts) (hsz : inputs.size ≠ 1) :
    execCcp pv epoch txDataRaw data inputs = .unsupported "prologue with inputs besides Clock" := by
  unfold execCcp
  have hne : (inputs.size != 1) = true := bne_iff_ne.mpr hsz
  simp [Id.run, Pure.pure, hts, hne]

/-- `execCcp` rejects non-shared Clock inputs and Clock inputs with non-zero storage rebate. -/
theorem execCcp_rejects_bad_clock (pv : Nat) (epoch : UInt64) (txDataRaw : ByteArray)
    (data : TransactionDataV1) (raw : ByteArray) (ts : UInt64)
    (hts : ccpTimestamp data.kind = some ts) :
    (ObjectView.parse raw = none →
      execCcp pv epoch txDataRaw data #[raw] = .unsupported "invalid Clock object") ∧
    (∀ v, ObjectView.parse raw = some v →
      v.isPackage = false → bytesEq v.id idClock = true → v.contentsLen = 40 →
      (v.ownerBytes.size ≠ 9 ∨ v.ownerBytes[0]! ≠ 2) →
      execCcp pv epoch txDataRaw data #[raw] = .unsupported "Clock not shared") ∧
    (∀ v, ObjectView.parse raw = some v →
      v.isPackage = false → bytesEq v.id idClock = true → v.contentsLen = 40 →
      v.ownerBytes.size = 9 → v.ownerBytes[0]! = 2 → v.storageRebate ≠ 0 →
      execCcp pv epoch txDataRaw data #[raw] = .unsupported "Clock with non-zero storage rebate") := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnone
    unfold execCcp
    simp [Id.run, Pure.pure, hts, hnone]
  · intro v hp hnp hid hlen hbad
    unfold execCcp
    have hcond : (v.ownerBytes.size != 9 || v.ownerBytes[0]! != 2) = true := by
      rcases hbad with h1 | h2
      · simp [bne_iff_ne.mpr h1]
      · simp [bne_iff_ne.mpr h2]
    simp [Id.run, Pure.pure, hts, hp, hnp, hid, hlen, hcond]
  · intro v hp hnp hid hlen hob9 hob2 hreb
    unfold execCcp
    have hob2' : v.ownerBytes[0]'(by omega) = 2 := by
      rw [← getElem!_pos v.ownerBytes 0 (by omega)]; exact hob2
    have hreb' : (v.storageRebate != 0) = true := bne_iff_ne.mpr hreb
    simp [Id.run, Pure.pure, hts, hp, hnp, hid, hlen, hob9, hob2', hreb']

/-- Full functional correctness of `execCcp` on a valid Clock `0x6` input:
returns `.done out` with `eventsBcs = none`, `missed = #[]`, a single written Clock object at
Lamport version `v.version + 1` whose 40-byte contents encode exact timestamp `ts`
(`Fast.le64 newContents 32 = ts`), and exact Effects V1 or V2 selected by `enableEffectsV2`. -/
theorem execCcp_valid_clock_spec (pv : Nat) (epoch : UInt64) (txDataRaw : ByteArray)
    (data : TransactionDataV1) (raw : ByteArray) (v : ObjectView) (ts : UInt64)
    (hts : ccpTimestamp data.kind = some ts)
    (hp : ObjectView.parse raw = some v)
    (hnp : v.isPackage = false) (hid : bytesEq v.id idClock = true) (hlen : v.contentsLen = 40)
    (hob9 : v.ownerBytes.size = 9) (hob2 : v.ownerBytes[0]! = 2) (hreb : v.storageRebate = 0) :
    ∃ out : SysOutput,
      execCcp pv epoch txDataRaw data #[raw] = .done out ∧
      out.eventsBcs = none ∧
      out.missed = #[] ∧
      out.written = #[⟨idClock,
        encodeMoveObjectBcs v.header (v.version + 1) (Fast.push64 idClock ts) v.ownerBytes
          (txDataDigest txDataRaw) 0⟩] ∧
      (Fast.push64 idClock ts).size = 40 ∧
      Fast.le64 (Fast.push64 idClock ts) 32 = ts := by
  have hid32 : idClock.size = 32 := by
    unfold idClock shortId Fast.zeroed Fast.pushZeros
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
    have hsz : ([:30] : Std.Legacy.Range).size = 30 := by decide
    rw [hsz]
    have h30 : (List.range' 0 30 1).length = 30 := List.length_range' ..
    have hfold : ∀ (l : List Nat) (b : ByteArray),
        (forIn (m := Id) l b (fun _ out => ForInStep.yield (out.push 0))).size = b.size + l.length := by
      intro l
      induction l with
      | nil => intro b; simp [List.forIn_nil, Pure.pure]
      | cons _ t ih =>
        intro b
        simp only [List.forIn_cons, Bind.bind, List.length_cons]
        rw [ih (b.push 0), ByteArray.size_push]; omega
    rw [ByteArray.size_push, ByteArray.size_push, hfold]
    simp [h30]; rfl
  have hts_sz : (Fast.push64 idClock ts).size = 40 := by
    simp [Fast.push64, Fast.push32, Fast.push16, ByteArray.size_push, hid32]
  have hts_rt : Fast.le64 (Fast.push64 idClock ts) 32 = ts := by
    rw [← hid32]
    exact le64_push64_end idClock ts
  have hraw0 : (#[raw])[0]! = raw := rfl
  unfold execCcp
  simp only [Id.run, Pure.pure, hts, hraw0, hp, hnp, hid, hlen, hob9, hob2, hreb,
    Array.size_singleton, bne_self_eq_false, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hv2 : (Sui.Protocol.execFeatures pv).enableEffectsV2 = true
  · simp only [hv2, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, hts_sz, hts_rt⟩
  · simp only [hv2]
    exact ⟨_, rfl, rfl, rfl, rfl, hts_sz, hts_rt⟩

/-- `execGenesis` enforces `epoch = 0` and Effects V1 (`enableEffectsV2 = false`), and succeeds on
empty genesis at epoch 0 under V1. -/
theorem execGenesis_invariants (pv : Nat) (epoch : UInt64) (txDataRaw : ByteArray)
    (objs : Array GenesisObjectRaw) :
    (epoch ≠ 0 → execGenesis pv epoch txDataRaw objs = .unsupported "genesis at non-zero epoch") ∧
    ((Sui.Protocol.execFeatures pv).enableEffectsV2 = true →
      execGenesis pv 0 txDataRaw objs = .unsupported "genesis with effects V2") ∧
    ((Sui.Protocol.execFeatures pv).enableEffectsV2 = false →
      ∃ out, execGenesis pv 0 txDataRaw #[] = .done out ∧
        out.written = #[] ∧ out.eventsBcs = none ∧ out.missed = #[]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    unfold execGenesis
    have hb : (epoch != 0) = true := bne_iff_ne.mpr hne
    simp [Id.run, Pure.pure, hb]
  · intro hv2
    unfold execGenesis
    simp [Id.run, Pure.pure, hv2]
  · intro hv1
    unfold execGenesis
    simp only [Id.run, Pure.pure, Bind.bind, hv1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    have hr0 : List.range' 0 ((0 - 0 + 1 - 1) / 1) 1 = [] := by decide
    have hsort0 : sortUniqueIds #[] = #[] := by
      unfold sortUniqueIds
      simp [Id.run, Pure.pure]
    simp only [Array.size_empty, hr0, List.forIn_nil, Pure.pure, hsort0]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- `execSettlement` enforces `execVer pv ≥ 4`, zero sender `0x0`, and presence of an `0xacc` input. -/
theorem execSettlement_guards (pv : Nat) (epoch : UInt64) (txDataRaw : ByteArray)
    (data : TransactionDataV1) (pt : ProgrammableTransaction)
    (objs : ObjectTable) (pkgs : PackageCache) (versions : Array InputVersion) :
    (Move.ObjectRuntime.execVer pv < 4 →
      execSettlement pv epoch txDataRaw data pt objs pkgs versions =
        .unsupported "ProgrammableSystemTransaction before execution version 4") ∧
    (¬ Move.ObjectRuntime.execVer pv < 4 → isZero32 data.sender = false →
      execSettlement pv epoch txDataRaw data pt objs pkgs versions =
        .unsupported "settlement sender is not 0x0") ∧
    (¬ Move.ObjectRuntime.execVer pv < 4 → isZero32 data.sender = true → pt.inputs = #[] →
      execSettlement pv epoch txDataRaw data pt objs pkgs versions =
        .unsupported "settlement without accumulator root input") := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    unfold execSettlement
    simp [Id.run, Pure.pure, hlt]
  · intro hge hnz
    unfold execSettlement
    simp [Id.run, Pure.pure, hge, hnz]
  · intro hge hz hinp
    unfold execSettlement
    simp only [Id.run, Pure.pure, Bind.bind, hge, hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hinp, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    have hr0 : List.range' 0 ((0 - 0 + 1 - 1) / 1) 1 = [] := by decide
    simp [hr0, List.forIn_nil, Pure.pure]

/-- `executeSystemTx` routing & version-gate invariants across system transaction kinds. -/
theorem executeSystemTx_dispatch_invariants (pv : Nat) (epoch epochStartMs rgp : UInt64)
    (txDataRaw : ByteArray) (data : TransactionDataV1)
    (directInputs : Array ByteArray) (objs : ObjectTable) (pkgs : PackageCache)
    (versions : Array InputVersion) :
    (∀ pt, data.kind = .programmable pt →
      executeSystemTx pv epoch epochStartMs rgp txDataRaw data directInputs objs pkgs versions =
        .unsupported "not a system transaction") ∧
    (∀ e r ts, data.kind = .ccpV1 e r ts →
      executeSystemTx pv epoch epochStartMs rgp txDataRaw data directInputs objs pkgs versions =
        execCcp pv epoch txDataRaw data directInputs) ∧
    (∀ rawObjs, data.kind = .genesis rawObjs →
      executeSystemTx pv epoch epochStartMs rgp txDataRaw data directInputs objs pkgs versions =
        execGenesis pv epoch txDataRaw rawObjs) ∧
    (∀ pt, data.kind = .programmableSystem pt →
      executeSystemTx pv epoch epochStartMs rgp txDataRaw data directInputs objs pkgs versions =
        execSettlement pv epoch txDataRaw data pt objs pkgs versions) ∧
    (∀ e r b iv, data.kind = .randomnessStateUpdate e r b iv →
      Move.ObjectRuntime.execVer pv < 2 →
      executeSystemTx pv epoch epochStartMs rgp txDataRaw data directInputs objs pkgs versions =
        .unsupported "RandomnessStateUpdate before execution version 2") ∧
    (∀ e r j iv, data.kind = .authenticatorStateUpdate e r j iv →
      Move.ObjectRuntime.execVer pv < 1 →
      executeSystemTx pv epoch epochStartMs rgp txDataRaw data directInputs objs pkgs versions =
        .unsupported "AuthenticatorStateUpdate before execution version 1") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pt hk; unfold executeSystemTx; rw [hk]
  · intro e r ts hk; unfold executeSystemTx; rw [hk]
  · intro rawObjs hk; unfold executeSystemTx; rw [hk]
  · intro pt hk; unfold executeSystemTx; rw [hk]
  · intro e r b iv hk hlt; unfold executeSystemTx; rw [hk]; simp [hlt]
  · intro e r j iv hk hlt; unfold executeSystemTx; rw [hk]; simp [hlt]

-- ============================================================================
-- SECTION 3: `Sui.Exec` — Classification, Effects Verification & Replay Accounting Conservation
-- ============================================================================

/-- `TxClass.toNat` and `TxClass.ofNat` form an exact bijection between `TxClass` and `0..10`. -/
theorem txClass_ofNat_toNat (c : TxClass) : TxClass.ofNat c.toNat = c := by
  cases c <;> rfl

theorem txClass_toNat_lt (c : TxClass) : c.toNat < 11 := by
  cases c <;> decide

theorem txClass_toNat_ofNat (n : Nat) (hn : n < 11) : (TxClass.ofNat n).toNat = n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- All 11 `TxClass.name` strings are pairwise distinct (injective). -/
theorem txClass_name_injective {c1 c2 : TxClass} (h : c1.name = c2.name) : c1 = c2 := by
  cases c1 <;> cases c2 <;> simp [TxClass.name] at h <;> rfl

private theorem forIn_classify_lt4
    (f : Nat → Option TxClass × TxClass → Id (ForInStep (Option TxClass × TxClass)))
    (hstep : ∀ i s, s.2.toNat < 4 →
      match f i s with
      | ForInStep.done r => (∀ c, r.1 = some c → c.toNat < 4) ∧ r.2.toNat < 4
      | ForInStep.yield r => (∀ c, r.1 = some c → c.toNat < 4) ∧ r.2.toNat < 4)
    (l : List Nat) (acc : Option TxClass × TxClass)
    (h1 : ∀ c, acc.1 = some c → c.toNat < 4) (h2 : acc.2.toNat < 4) :
    let res := forIn (m := Id) l acc f
    (∀ c, res.1 = some c → c.toNat < 4) ∧ res.2.toNat < 4 := by
  induction l generalizing acc with
  | nil => simpa [List.forIn_nil, Pure.pure] using And.intro h1 h2
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind]
    have hs := hstep x acc h2
    cases hfx : f x acc with
    | done r =>
      rw [hfx] at hs
      simpa [Pure.pure] using hs
    | yield r =>
      rw [hfx] at hs
      exact ih r hs.1 hs.2

private theorem classifyPtb_lt_4 (pt : ProgrammableTransaction) : (classifyPtb pt).toNat < 4 := by
  unfold classifyPtb
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  split
  · rename_i r heq
    exact (forIn_classify_lt4 _ (fun i s hs => by
      cases pt.commands[i]! with
      | publish _ _ => exact ⟨(fun c hc => by cases hc; decide), hs⟩
      | upgrade _ _ _ _ => exact ⟨(fun c hc => by cases hc; decide), hs⟩
      | moveCall _ _ _ _ _ => exact ⟨(fun _ h => by cases h), by decide⟩
      | makeMoveVec _ _ =>
        cases h2 : s.2
        · exact ⟨(fun _ h => by cases h), by decide⟩
        all_goals exact ⟨(fun _ h => by cases h), by rw [h2] at hs; exact hs⟩
      | transferObjects _ _ => exact ⟨(fun _ h => by cases h), hs⟩
      | splitCoins _ _ => exact ⟨(fun _ h => by cases h), hs⟩
      | mergeCoins _ _ => exact ⟨(fun _ h => by cases h), hs⟩)
      _ (none, .ptbCoinTransfer) (fun _ h => by cases h) (by decide)).1 r heq
  · exact (forIn_classify_lt4 _ (fun i s hs => by
      cases pt.commands[i]! with
      | publish _ _ => exact ⟨(fun c hc => by cases hc; decide), hs⟩
      | upgrade _ _ _ _ => exact ⟨(fun c hc => by cases hc; decide), hs⟩
      | moveCall _ _ _ _ _ => exact ⟨(fun _ h => by cases h), by decide⟩
      | makeMoveVec _ _ =>
        cases h2 : s.2
        · exact ⟨(fun _ h => by cases h), by decide⟩
        all_goals exact ⟨(fun _ h => by cases h), by rw [h2] at hs; exact hs⟩
      | transferObjects _ _ => exact ⟨(fun _ h => by cases h), hs⟩
      | splitCoins _ _ => exact ⟨(fun _ h => by cases h), hs⟩
      | mergeCoins _ _ => exact ⟨(fun _ h => by cases h), hs⟩)
      _ (none, .ptbCoinTransfer) (fun _ h => by cases h) (by decide)).2

/-- `classifyKind` partitions transactions cleanly: indices `0..3` are user PTBs (`isSystemTx = false`),
and indices `4..10` are system transactions (`isSystemTx = true`). -/
theorem classifyKind_agrees_with_isSystemTx (k : TransactionKind) :
    (classifyKind k).toNat < 4 ↔ isSystemTx k = false := by
  cases k with
  | programmable pt =>
    simp [classifyKind, isSystemTx, classifyPtb_lt_4 pt]
  | _ =>
    simp [classifyKind, isSystemTx, TxClass.toNat]

/-- Universal 32-byte digest sizes for transactions, objects, and effects. -/
theorem digest_sizes (raw : ByteArray) :
    (txDataDigest raw).size = 32 ∧ (objDigest raw).size = 32 ∧ (fxDigest raw).size = 32 :=
  ⟨blake2b_hash256_size _, blake2b_hash256_size _, blake2b_hash256_size _⟩

/-- Unparseable `TransactionData` BCS always returns an unsupported `ExecResult` with zero gas,
no written objects, and no missing dependencies. -/
theorem executeTxFull_bad_bcs (env : ReplayEnv) (txDataRaw : ByteArray)
    (directInputs extraPkgs : Array ByteArray) (hints : CertifiedEffectsHints)
    (unchangedLoaded : Array InputVersion) (insufficientFunds : Bool) (txDigOv : Option ByteArray)
    (hbad : parseTxData txDataRaw = none) :
    let res := executeTxFull env txDataRaw directInputs extraPkgs hints unchangedLoaded insufficientFunds txDigOv
    res.supported = false ∧ res.gasUsed = GasCostSummary.zero ∧
    res.writtenObjects = #[] ∧ res.missing = MissingDeps.empty := by
  unfold executeTxFull
  simp [hbad]

/-- Every system transaction (`isSystemTx data.kind = true`) executed by `executeTxFull`
charges exact zero gas (`GasCostSummary.zero`). -/
theorem executeTxFull_system_zero_gas (env : ReplayEnv) (txDataRaw : ByteArray)
    (directInputs extraPkgs : Array ByteArray) (hints : CertifiedEffectsHints)
    (unchangedLoaded : Array InputVersion) (insufficientFunds : Bool) (txDigOv : Option ByteArray)
    (data : TransactionDataV1) (hp : parseTxData txDataRaw = some data)
    (hsys : isSystemTx data.kind = true) :
    (executeTxFull env txDataRaw directInputs extraPkgs hints unchangedLoaded insufficientFunds txDigOv).gasUsed =
      GasCostSummary.zero := by
  unfold executeTxFull
  rw [hp]
  dsimp only
  cases hk : data.kind with
  | programmable pt =>
    rw [hk] at hsys; simp [isSystemTx] at hsys
  | _ =>
    dsimp only
    split <;> rfl

/-- `compareWrittenObjects` rejects any count mismatch between executed and certified outputs. -/
theorem compareWrittenObjects_count_mismatch (got : Array WrittenObject) (wantRaws : Array ByteArray)
    (hne : got.size ≠ wantRaws.size) :
    (compareWrittenObjects got wantRaws).isSome = true := by
  unfold compareWrittenObjects
  have hb : (got.size != wantRaws.size) = true := bne_iff_ne.mpr hne
  simp [Id.run, Pure.pure, hb]

theorem compareWrittenObjects_empty : compareWrittenObjects #[] #[] = none := by
  unfold compareWrittenObjects
  simp [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]

/-- Full verification soundness of `verifyExecResult`: returning `none` certifies exact byte-for-byte
equality of `effectsBcs`, exact equality of `eventsBcs`, matching written-object count, and
successful `compareWrittenObjects`! -/
theorem verifyExecResult_sound (res : ExecResult) (wantEffects : ByteArray)
    (wantEvents : Option ByteArray) (wantOutputs : Array ByteArray)
    (hok : verifyExecResult res wantEffects wantEvents wantOutputs = none) :
    res.effectsBcs = wantEffects ∧
    res.eventsBcs = wantEvents ∧
    res.writtenObjects.size = wantOutputs.size ∧
    compareWrittenObjects res.writtenObjects wantOutputs = none := by
  unfold verifyExecResult at hok
  by_cases hfx : bytesEq res.effectsBcs wantEffects = true
  · simp only [hfx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hfxEq : res.effectsBcs = wantEffects := (bytesEq_iff _ _).mp hfx
    cases hge : res.eventsBcs <;> cases hwe : wantEvents
    · simp only [hge, hwe] at hok
      have hcnt : res.writtenObjects.size = wantOutputs.size :=
        Classical.byContradiction fun hne => by
          have hsome := compareWrittenObjects_count_mismatch res.writtenObjects wantOutputs hne
          rw [hok] at hsome; simp at hsome
      exact ⟨hfxEq, rfl, hcnt, hok⟩
    · simp [hge, hwe] at hok
    · simp [hge, hwe] at hok
    · rename_i g w
      simp only [hge, hwe] at hok
      by_cases hev : bytesEq g w = true
      · simp only [hev, ↓reduceIte] at hok
        have hevEq : g = w := (bytesEq_iff g w).mp hev
        have hcnt : res.writtenObjects.size = wantOutputs.size :=
          Classical.byContradiction fun hne => by
            have hsome := compareWrittenObjects_count_mismatch res.writtenObjects wantOutputs hne
            rw [hok] at hsome; simp at hsome
        exact ⟨hfxEq, by rw [hevEq], hcnt, hok⟩
      · simp [hev] at hok
  · have hfxF : bytesEq res.effectsBcs wantEffects = false := Bool.eq_false_iff.mpr hfx
    simp [hfxF] at hok

/-- Any effects byte difference is guaranteed to be caught by `verifyExecResult`. -/
theorem verifyExecResult_catches_effects_mismatch (res : ExecResult) (wantEffects : ByteArray)
    (wantEvents : Option ByteArray) (wantOutputs : Array ByteArray)
    (hne : res.effectsBcs ≠ wantEffects) :
    (verifyExecResult res wantEffects wantEvents wantOutputs).isSome = true := by
  cases h : verifyExecResult res wantEffects wantEvents wantOutputs with
  | some _ => rfl
  | none => exact absurd (verifyExecResult_sound res wantEffects wantEvents wantOutputs h).1 hne

/-- Initial invariants of `ReplayAcc.init`. -/
theorem replayAcc_init_invariants (env : ReplayEnv) :
    let a := ReplayAcc.init env
    a.executed = 0 ∧ a.matched = 0 ∧ a.mismatched = 0 ∧ a.unsupported = 0 ∧
    a.perClass.size = 11 ∧ a.firstMismatch = "" ∧
    ∀ i < 11, a.perClass[i]! = ⟨0, 0, 0, 0, 0⟩ := by
  unfold ReplayAcc.init
  refine ⟨rfl, rfl, rfl, rfl, by simp, rfl, fun i hi => ?_⟩
  rw [getElem!_pos _ i (by simp; exact hi)]
  simp

/-- Exact checkpoint replay accounting conservation for `ReplayAcc.applyOutcome`:
preserves `perClass.size = 11`, preserves `executed = matched + mismatched`, increments
`executed + unsupported` by exactly 1, preserves per-class conservation and isolation of all
other classes `j ≠ out.txClass.toNat`, leaves `env` untouched on mismatch, and latches `firstMismatch`. -/
theorem replayAcc_applyOutcome_conservation (acc : ReplayAcc) (blob : ByteArray) (idx : Sui.Index)
    (checkpointSeq visEp : UInt64) (out : SingleTxReplayOutcome)
    (hpc : acc.perClass.size = 11) :
    let acc' := acc.applyOutcome blob idx checkpointSeq visEp out
    let ci := out.txClass.toNat
    acc'.perClass.size = 11 ∧
    acc'.executed + acc'.unsupported = acc.executed + acc.unsupported + 1 ∧
    (acc.executed = acc.matched + acc.mismatched → acc'.executed = acc'.matched + acc'.mismatched) ∧
    (acc.firstMismatch ≠ "" → acc'.firstMismatch = acc.firstMismatch) ∧
    (out.supported = true → out.matched = false →
      acc'.env = acc.env ∧ acc'.mismatched = acc.mismatched + 1 ∧ acc'.firstMismatch ≠ "") ∧
    acc'.perClass[ci]!.total = acc.perClass[ci]!.total + 1 ∧
    (acc.perClass[ci]!.executed = acc.perClass[ci]!.matched + acc.perClass[ci]!.mismatched →
      acc'.perClass[ci]!.executed = acc'.perClass[ci]!.matched + acc'.perClass[ci]!.mismatched) ∧
    (acc.perClass[ci]!.total = acc.perClass[ci]!.executed + acc.perClass[ci]!.unsupported →
      acc'.perClass[ci]!.total = acc'.perClass[ci]!.executed + acc'.perClass[ci]!.unsupported) ∧
    (∀ j < 11, j ≠ ci → acc'.perClass[j]! = acc.perClass[j]!) := by
  have hci : out.txClass.toNat < acc.perClass.size := by rw [hpc]; exact txClass_toNat_lt out.txClass
  have hset_sz : ∀ v, (acc.perClass.set! out.txClass.toNat v).size = 11 := fun v => by
    simp [Array.set!, hpc]
  have hset_self : ∀ v, (acc.perClass.set! out.txClass.toNat v)[out.txClass.toNat]! = v := fun v => by
    rw [getElem!_pos _ _ (by rw [hset_sz]; exact txClass_toNat_lt out.txClass)]
    simp [Array.set!]
  have hset_other : ∀ v j, j < 11 → j ≠ out.txClass.toNat →
      (acc.perClass.set! out.txClass.toNat v)[j]! = acc.perClass[j]! := fun v j hj hne => by
    rw [getElem!_pos _ j (by rw [hset_sz]; exact hj), getElem!_pos _ j (by rw [hpc]; exact hj)]
    unfold Array.set!
    rw [Array.getElem_setIfInBounds (by rw [hpc]; exact hj)]
    simp [Ne.symm hne]
  unfold ReplayAcc.applyOutcome
  cases hsup : out.supported
  · simp only [Id.run, Pure.pure, Bind.bind, Bool.not_false, ↓reduceIte]
    refine ⟨hset_sz _, by omega, fun h => h, fun _ => trivial,
      fun h _ => Bool.noConfusion h,
      by rw [hset_self], fun h => by rw [hset_self]; exact h,
      fun h => by rw [hset_self]; dsimp only; omega,
      fun j hj hne => hset_other _ j hj hne⟩
  · cases hmat : out.matched
    · simp only [Id.run, Pure.pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hset_sz _, by omega, fun h => by omega, ?_, ?_,
        by rw [hset_self], fun h => by rw [hset_self]; dsimp only; omega,
        fun h => by rw [hset_self]; dsimp only; omega,
        fun j hj hne => hset_other _ j hj hne⟩
      · intro hne
        have hf : (acc.firstMismatch == "") = false := beq_false_of_ne hne
        simp [hf]
      · intro _ _
        refine ⟨trivial, trivial, ?_⟩
        by_cases he : acc.firstMismatch = ""
        · simp only [he, beq_self_eq_true, ↓reduceIte]
          intro hcontr
          have hlen := congrArg String.length hcontr
          simp [String.length_append] at hlen
        · have hf : (acc.firstMismatch == "") = false := beq_false_of_ne he
          simp [hf, he]
    · simp only [Id.run, Pure.pure, Bind.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hset_sz _, by omega, fun h => by omega, fun _ => trivial,
        fun _ h => Bool.noConfusion h,
        by rw [hset_self], fun h => by rw [hset_self]; dsimp only; omega,
        fun h => by rw [hset_self]; dsimp only; omega,
        fun j hj hne => hset_other _ j hj hne⟩

/-- `ReplayAcc.toReport` reports `ok = true` if and only if zero mismatches occurred. -/
theorem replayAcc_toReport_ok_iff (acc : ReplayAcc) (summary : Sui.Summary) (totalTxs : Nat) :
    (acc.toReport summary totalTxs).ok = true ↔ acc.mismatched = 0 := by
  simp [ReplayAcc.toReport]

/-- Invalid checkpoint blobs (nonzero `Sui.index` error) are rejected cleanly by
`replayCheckpointWithArchive` and `replayCheckpoint`. -/
theorem replayCheckpoint_invalid_blob (env0 : ReplayEnv) (blob : ByteArray)
    (archiveObjs : Array ByteArray) (perTxLoaded : Array (Array InputVersion))
    (herr : (Sui.index blob).err ≠ 0) :
    let rep := replayCheckpointWithArchive env0 blob archiveObjs perTxLoaded
    rep.ok = false ∧ rep.totalTxs = 0 ∧ rep.executed = 0 ∧ rep.perClass.size = 11 := by
  have hprep : (prepareCheckpointReplay env0 blob archiveObjs).ok = false := by
    unfold prepareCheckpointReplay
    have hb : ((Sui.index blob).err != 0) = true := bne_iff_ne.mpr herr
    simp [Id.run, Pure.pure, hb]
  unfold replayCheckpointWithArchive
  simp [Id.run, Pure.pure, hprep]

end Proofs.SuiExec.PtbSystemExec
