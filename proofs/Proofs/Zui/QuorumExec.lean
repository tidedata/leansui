import Proofs.Prelude
import Sui.QuorumDriver
import Sui.RpcExec

/-!
# Formal Verification of the Sui Quorum Driver, Deny List v2, Congestion Control & RPC Execution Engine

100% Lean 4.36.0 kernel-checked proofs covering BOTH Wave 2 modules:
`Sui.QuorumDriver` and `Sui.RpcExec`.

Zero `sorry`, zero custom `axiom`, zero `admit`, zero `native_decide`, zero `bv_decide`,
zero `unsafe`, zero `implemented_by`, and zero warnings.

## Verified Security & Protocol Guarantees
1. **Deny List v2 & Pre-flight Soundness (`Sui.QuorumDriver`)**:
   - Exact characterizations of `isPackageDenied`, `isObjectDenied`, `isAddressDenied`,
     `isCoinGloballyPaused`, and `isAddressDeniedForCoin`.
   - Any transaction referencing a denied sender/gasOwner, denied package ID, denied object ID,
     globally paused regulated coin, or coin-denied address is strictly rejected by `checkDenyList`
     AND strictly rejected by `precheckTx`.
   - `precheckTx` strictly enforces epoch match, `gasPrice ≥ referenceGasPrice`, and
     `minGasBudget ≤ gasBudget ≤ maxGasBudget`.
2. **Shared-Object Congestion Control Budget Bound (`Sui.QuorumDriver`)**:
   - Overflow-safe exact `Nat` characterization of `wouldExceed` (`costOf + txCost ≤ perCommitMaxCost`).
   - `checkCongestion` strictly rejects any transaction whose shared object would exceed
     `perCommitMaxCost` and accepts only when EVERY shared object stays within budget.
   - Inductive invariant `CongestionBudgetInv`: preserved by `init`, `addObjectCost`,
     `recordExecution`, and `resetCommit` — guaranteeing accumulated cost per shared object
     **NEVER** exceeds `perCommitMaxCost` within a commit!
   - `resetCommit` zeroes every object's accumulated cost at commit boundaries.
3. **Stake-Weighted Validator Quorum Driver Soundness & Early-Abort Safety (`Sui.QuorumDriver`)**:
   - **Quorum Impossibility on Early Abort**: `nonRetriableStake ≥ 3334` (`validityThreshold`)
     mathematically implies `totalVotingPower - nonRetriableStake < 6667` (`quorumThreshold`).
   - Full inductive invariant `QuorumDriverInv` preserved by `init`, `onErrorReply`, and `onVoteReply`:
     in-bounds, duplicate-free (`Nodup`) signer indices, exact non-double-counted stake accounting,
     and certified certificate validity (`≥ 6667` stake, distinct in-bounds signers).
   - **No Duplicate Stake Double-Counting**: duplicate validator votes are strictly ignored,
     leaving `validStake`, `validSigners`, and `voteSeen` completely unchanged.
   - **Byzantine Isolation**: invalid BLS signatures (`verifyTxVote = false`) NEVER contribute to
     `validStake`, `validSigners`, or `voteSeen`; invalid effects signatures NEVER modify
     `effectsBuckets`.
   - **Early-Abort Trigger**: reaching `nonRetriableStake ≥ 3334` immediately returns
     `.abortedNonRetriable` with `aborted = true`.
   - **Effects Quorum Soundness**: `.effectsCertified ce` strictly implies `ce.totalStake ≥ 6667`.
4. **Automatic Gas-Coin Selection Soundness (`Sui.RpcExec`)**:
   - `insertCoinSorted` and `sortCoinsDesc` preserve exact membership.
   - **Complete `selectGasCoins` Soundness Theorem**: returning `.ok sel` guarantees:
     - `sel.coins.size ≤ maxGasPaymentObjects` and `sel.coins.size ≤ 256` (hard cap),
     - every selected coin comes from `ownedCoins` and belongs to `sender`,
     - every selected coin is disjoint from `excludedIds`,
     - no coin ID is ever selected twice (`(sel.coins.toList.map (·.objectId)).Nodup`),
     - `sel.totalBalance ≥ gasBudget` AND exact mathematical `Nat` sum `≥ gasBudget.toNat`!
5. **Read-Only Store Immutability & Gas Estimation Bounds (`Sui.RpcExec`)**:
   - `estimateGasBudget` ALWAYS satisfies `minGasBudget ≤ est ≤ maxGasBudget`.
   - `simulateOnStore` and `devInspectOnStore` leave the committed `StoreSnapshot` (all objects,
     owned coins, packages, deny list, and congestion state) bit-for-bit unchanged.
   - `devInspect` with empty gas payment unconditionally uses the virtual sponsor gas coin.
-/

namespace Proofs.Zui.QuorumExec

open Sui
open Sui.ValidatorKeys
open Sui.ValidatorAuthority
open Sui.QuorumDriver
open Sui.Exec
open Sui.RpcExec

-- ============================================================================
-- Section 0: Shared Loop, Arithmetic & List Helpers
-- ============================================================================

private theorem array_forIn_eq_toList {α β : Type} (arr : Array α) (s0 : β)
    (f : α → β → Id (ForInStep β)) :
    (forIn (m := Id) arr s0 f : β) = (forIn (m := Id) arr.toList s0 f : β) := by
  simp [Array.forIn_toList]

private theorem uint64_toNat_le_max (x : UInt64) :
    x.toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat := by
  have hlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  rw [hmax]
  exact Nat.le_sub_one_of_lt hlt

private theorem uint64_sub_from_max_toNat (b : UInt64) :
    (0xFFFFFFFFFFFFFFFF - b).toNat = (0xFFFFFFFFFFFFFFFF : UInt64).toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (uint64_toNat_le_max b))

/-- `satAdd64` never exceeds the exact mathematical `Nat` sum `a.toNat + b.toNat`. -/
theorem satAdd64_toNat_le_add (a b : UInt64) :
    (satAdd64 a b).toNat ≤ a.toNat + b.toNat := by
  unfold satAdd64
  by_cases h : a > 0xFFFFFFFFFFFFFFFF - b
  · simp only [h, ↓reduceIte]
    have hgt : a.toNat > (0xFFFFFFFFFFFFFFFF - b).toNat := UInt64.lt_iff_toNat_lt.mp h
    rw [uint64_sub_from_max_toNat] at hgt
    have hb := uint64_toNat_le_max b
    omega
  · simp only [h, ↓reduceIte]
    have hnotgt : ¬ (a.toNat > (0xFFFFFFFFFFFFFFFF - b).toNat) :=
      fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)
    rw [uint64_sub_from_max_toNat] at hnotgt
    have hb := uint64_toNat_le_max b
    have hleM : a.toNat + b.toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat := by omega
    have hsum : a.toNat + b.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hleM (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.isLt
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum]
    exact Nat.le_refl _

/-- `satAdd64` is non-decreasing in its left argument. -/
theorem satAdd64_ge_left (a b : UInt64) : a ≤ satAdd64 a b := by
  unfold satAdd64
  by_cases h : a > 0xFFFFFFFFFFFFFFFF - b
  · simp only [h, ↓reduceIte]
    exact UInt64.le_iff_toNat_le.mpr (uint64_toNat_le_max a)
  · simp only [h, ↓reduceIte]
    rw [UInt64.le_iff_toNat_le]
    have hnotgt : ¬ (a.toNat > (0xFFFFFFFFFFFFFFFF - b).toNat) :=
      fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)
    rw [uint64_sub_from_max_toNat] at hnotgt
    have hb := uint64_toNat_le_max b
    have hleM : a.toNat + b.toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat := by omega
    have hsum : a.toNat + b.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hleM (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.isLt
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum]
    exact Nat.le_add_right a.toNat b.toNat

/-- `containsId arr id = true` iff `id` occurs in `arr.toList`. -/
theorem containsId_iff_mem (arr : Array ByteArray) (id : ByteArray) :
    containsId arr id = true ↔ id ∈ arr.toList := by
  unfold containsId
  simp only [Id.run, pure, Bind.bind]
  rw [array_forIn_eq_toList]
  induction arr.toList with
  | nil => simp
  | cons a rest ih =>
    rw [List.forIn_cons]
    by_cases he : (a == id) = true
    · simp only [he, ↓reduceIte, pure, Bind.bind, List.mem_cons]
      have hae : a = id := beq_iff_eq.mp he
      subst hae
      simp
    · have hef : (a == id) = false := Bool.eq_false_iff.mpr he
      simp only [hef, Bool.false_eq_true, ↓reduceIte, Bind.bind, List.mem_cons]
      rw [ih]
      constructor
      · intro hr; exact Or.inr hr
      · rintro (rfl | hr)
        · exact absurd (beq_iff_eq.mpr rfl) he
        · exact hr

/-- `containsCoinId coins id = true` iff some coin in `coins` has `objectId = id`. -/
theorem containsCoinId_iff_mem (coins : Array OwnedGasCoin) (id : ByteArray) :
    containsCoinId coins id = true ↔ id ∈ coins.toList.map (·.objectId) := by
  unfold containsCoinId
  simp only [Id.run, pure, Bind.bind]
  rw [array_forIn_eq_toList]
  induction coins.toList with
  | nil => simp
  | cons c rest ih =>
    rw [List.forIn_cons]
    by_cases he : (c.objectId == id) = true
    · simp only [he, ↓reduceIte, pure, Bind.bind, List.map_cons, List.mem_cons]
      have hce : c.objectId = id := beq_iff_eq.mp he
      rw [hce]; simp
    · have hef : (c.objectId == id) = false := Bool.eq_false_iff.mpr he
      simp only [hef, Bool.false_eq_true, ↓reduceIte, Bind.bind, List.map_cons, List.mem_cons]
      rw [ih]
      constructor
      · intro hr; exact Or.inr hr
      · rintro (heq | hr)
        · exact absurd (beq_iff_eq.mpr heq.symm) he
        · exact hr

private theorem dedupIds_step_mem (ids : List ByteArray) (acc : Array ByteArray) (x : ByteArray) :
    x ∈ (forIn (m := Id) ids acc fun id out =>
      if (!containsId out id) = true then ForInStep.yield (out.push id)
      else ForInStep.yield out).toList ↔
    x ∈ acc.toList ∨ x ∈ ids := by
  induction ids generalizing acc with
  | nil => simp [pure]
  | cons a rest ih =>
    rw [List.forIn_cons]
    simp only [Bind.bind, List.mem_cons]
    by_cases hc : containsId acc a = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih acc]
      have ha : a ∈ acc.toList := (containsId_iff_mem acc a).mp hc
      constructor
      · rintro (hacc | hrest)
        · exact Or.inl hacc
        · exact Or.inr (Or.inr hrest)
      · rintro (hacc | rfl | hrest)
        · exact Or.inl hacc
        · exact Or.inl ha
        · exact Or.inr hrest
    · have hcf : containsId acc a = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.not_false, ↓reduceIte]
      rw [ih (acc.push a)]
      simp only [Array.toList_push, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((hacc | rfl) | hrest)
        · exact Or.inl hacc
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hrest)
      · rintro (hacc | rfl | hrest)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hrest

/-- `dedupIds` preserves exact set membership. -/
theorem dedupIds_mem_iff (ids : Array ByteArray) (x : ByteArray) :
    x ∈ (dedupIds ids).toList ↔ x ∈ ids.toList := by
  unfold dedupIds
  simp only [Id.run, pure, Bind.bind]
  rw [array_forIn_eq_toList]
  have h := dedupIds_step_mem ids.toList (Array.emptyWithCapacity ids.size) x
  have hem : (Array.emptyWithCapacity ids.size : Array ByteArray).toList = [] := rfl
  rw [hem] at h
  simpa using h

-- ============================================================================
-- Section 1: Deny List v2 & Pre-flight Soundness (`Sui.QuorumDriver`)
-- ============================================================================

theorem denyList_isPackageDenied_iff (dl : DenyList) (pkg : ByteArray) :
    dl.isPackageDenied pkg = true ↔ pkg ∈ dl.deniedPackages.toList :=
  containsId_iff_mem dl.deniedPackages pkg

theorem denyList_isObjectDenied_iff (dl : DenyList) (obj : ByteArray) :
    dl.isObjectDenied obj = true ↔ obj ∈ dl.deniedObjects.toList :=
  containsId_iff_mem dl.deniedObjects obj

theorem denyList_isAddressDenied_iff (dl : DenyList) (addr : ByteArray) :
    dl.isAddressDenied addr = true ↔ addr ∈ dl.deniedAddresses.toList :=
  containsId_iff_mem dl.deniedAddresses addr

theorem denyList_isCoinGloballyPaused_iff (dl : DenyList) (ct : String) :
    dl.isCoinGloballyPaused ct = true ↔
    ∃ r ∈ dl.coinRules.toList, r.coinType = ct ∧ r.globalPause = true := by
  unfold DenyList.isCoinGloballyPaused
  simp only [Id.run, pure, Bind.bind]
  rw [array_forIn_eq_toList]
  induction dl.coinRules.toList with
  | nil => simp
  | cons r rest ih =>
    rw [List.forIn_cons]
    by_cases hc : (r.coinType == ct && r.globalPause) = true
    · simp only [hc, ↓reduceIte, Bind.bind, List.mem_cons]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      constructor
      · intro _; exact ⟨r, Or.inl rfl, hc.1, hc.2⟩
      · intro _; trivial
    · have hcf : (r.coinType == ct && r.globalPause) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Bind.bind, List.mem_cons]
      rw [ih]
      constructor
      · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, Or.inr hx, h1, h2⟩
      · rintro ⟨x, rfl | hx, h1, h2⟩
        · exact absurd (by simp [h1, h2]) hc
        · exact ⟨x, hx, h1, h2⟩

theorem denyList_isAddressDeniedForCoin_iff (dl : DenyList) (ct : String) (addr : ByteArray) :
    dl.isAddressDeniedForCoin ct addr = true ↔
    ∃ r ∈ dl.coinRules.toList, r.coinType = ct ∧ addr ∈ r.deniedAddresses.toList := by
  unfold DenyList.isAddressDeniedForCoin
  simp only [Id.run, pure, Bind.bind]
  rw [array_forIn_eq_toList]
  induction dl.coinRules.toList with
  | nil => simp
  | cons r rest ih =>
    rw [List.forIn_cons]
    by_cases hc : (r.coinType == ct && containsId r.deniedAddresses addr) = true
    · simp only [hc, ↓reduceIte, Bind.bind, List.mem_cons]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      constructor
      · intro _; exact ⟨r, Or.inl rfl, hc.1, (containsId_iff_mem r.deniedAddresses addr).mp hc.2⟩
      · intro _; trivial
    · have hcf : (r.coinType == ct && containsId r.deniedAddresses addr) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Bind.bind, List.mem_cons]
      rw [ih]
      constructor
      · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, Or.inr hx, h1, h2⟩
      · rintro ⟨x, rfl | hx, h1, h2⟩
        · exact absurd (by simp [h1, (containsId_iff_mem x.deniedAddresses addr).mpr h2]) hc
        · exact ⟨x, hx, h1, h2⟩

private def checkPkgList (dl : DenyList) (pkgs : List ByteArray) : Option DenyViolation :=
  match pkgs with
  | [] => none
  | p :: rest => if dl.isPackageDenied p then some (.deniedPackage p) else checkPkgList dl rest

private def checkObjList (dl : DenyList) (objs : List ByteArray) : Option DenyViolation :=
  match objs with
  | [] => none
  | o :: rest => if dl.isObjectDenied o then some (.deniedObject o) else checkObjList dl rest

private def checkCoinList (dl : DenyList) (pairs : List CoinTransferPair) : Option DenyViolation :=
  match pairs with
  | [] => none
  | pair :: rest =>
    if dl.isCoinGloballyPaused pair.coinType then some (.coinGloballyPaused pair.coinType)
    else if dl.isAddressDeniedForCoin pair.coinType pair.address then
      some (.coinAddressDenied pair.coinType pair.address)
    else checkCoinList dl rest

private theorem checkPkgList_none_implies (dl : DenyList) (pkgs : List ByteArray)
    (h : checkPkgList dl pkgs = none) :
    ∀ p ∈ pkgs, dl.isPackageDenied p = false := by
  induction pkgs with
  | nil => intro _ hp; cases hp
  | cons p rest ih =>
    unfold checkPkgList at h
    by_cases hp : dl.isPackageDenied p = true
    · simp only [hp, ↓reduceIte] at h; cases h
    · have hpf : dl.isPackageDenied p = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hr
      · exact hpf
      · exact ih h x hr

private theorem checkObjList_none_implies (dl : DenyList) (objs : List ByteArray)
    (h : checkObjList dl objs = none) :
    ∀ o ∈ objs, dl.isObjectDenied o = false := by
  induction objs with
  | nil => intro _ ho; cases ho
  | cons o rest ih =>
    unfold checkObjList at h
    by_cases ho : dl.isObjectDenied o = true
    · simp only [ho, ↓reduceIte] at h; cases h
    · have hof : dl.isObjectDenied o = false := Bool.eq_false_iff.mpr ho
      simp only [hof, Bool.false_eq_true, ↓reduceIte] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hr
      · exact hof
      · exact ih h x hr

private theorem checkCoinList_none_implies (dl : DenyList) (pairs : List CoinTransferPair)
    (h : checkCoinList dl pairs = none) :
    ∀ pair ∈ pairs, dl.isCoinGloballyPaused pair.coinType = false ∧
                    dl.isAddressDeniedForCoin pair.coinType pair.address = false := by
  induction pairs with
  | nil => intro _ hp; cases hp
  | cons pair rest ih =>
    unfold checkCoinList at h
    by_cases hgp : dl.isCoinGloballyPaused pair.coinType = true
    · simp only [hgp, ↓reduceIte] at h; cases h
    · have hgpf : dl.isCoinGloballyPaused pair.coinType = false := Bool.eq_false_iff.mpr hgp
      simp only [hgpf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases had : dl.isAddressDeniedForCoin pair.coinType pair.address = true
      · simp only [had, ↓reduceIte] at h; cases h
      · have hadf : dl.isAddressDeniedForCoin pair.coinType pair.address = false := Bool.eq_false_iff.mpr had
        simp only [hadf, Bool.false_eq_true, ↓reduceIte] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hr
        · exact ⟨hgpf, hadf⟩
        · exact ih h x hr

private theorem forIn_pkgs_eq (dl : DenyList) (pkgs : List ByteArray) :
    (forIn (m := Id) pkgs (none, ()) fun pkgId _ =>
      if dl.isPackageDenied pkgId = true then ForInStep.done (some (some (.deniedPackage pkgId)), ())
      else ForInStep.yield (none, ())).1 =
    match checkPkgList dl pkgs with
    | some v => some (some v)
    | none => none := by
  induction pkgs with
  | nil => rfl
  | cons p rest ih =>
    rw [List.forIn_cons]
    unfold checkPkgList
    by_cases hp : dl.isPackageDenied p = true
    · simp only [hp, ↓reduceIte, pure, Bind.bind]
    · have hpf : dl.isPackageDenied p = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Bind.bind]
      exact ih

private theorem forIn_objs_eq (dl : DenyList) (objs : List ByteArray) :
    (forIn (m := Id) objs (none, ()) fun objId _ =>
      if dl.isObjectDenied objId = true then ForInStep.done (some (some (.deniedObject objId)), ())
      else ForInStep.yield (none, ())).1 =
    match checkObjList dl objs with
    | some v => some (some v)
    | none => none := by
  induction objs with
  | nil => rfl
  | cons o rest ih =>
    rw [List.forIn_cons]
    unfold checkObjList
    by_cases ho : dl.isObjectDenied o = true
    · simp only [ho, ↓reduceIte, pure, Bind.bind]
    · have hof : dl.isObjectDenied o = false := Bool.eq_false_iff.mpr ho
      simp only [hof, Bool.false_eq_true, ↓reduceIte, Bind.bind]
      exact ih

private theorem forIn_coins_eq (dl : DenyList) (pairs : List CoinTransferPair) :
    (forIn (m := Id) pairs (none, ()) fun pair _ =>
      if dl.isCoinGloballyPaused pair.coinType = true then
        ForInStep.done (some (some (.coinGloballyPaused pair.coinType)), ())
      else if dl.isAddressDeniedForCoin pair.coinType pair.address = true then
        ForInStep.done (some (some (.coinAddressDenied pair.coinType pair.address)), ())
      else ForInStep.yield (none, ())).1 =
    match checkCoinList dl pairs with
    | some v => some (some v)
    | none => none := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    rw [List.forIn_cons]
    unfold checkCoinList
    by_cases hgp : dl.isCoinGloballyPaused pair.coinType = true
    · simp only [hgp, ↓reduceIte, pure, Bind.bind]
    · have hgpf : dl.isCoinGloballyPaused pair.coinType = false := Bool.eq_false_iff.mpr hgp
      simp only [hgpf, Bool.false_eq_true, ↓reduceIte]
      by_cases had : dl.isAddressDeniedForCoin pair.coinType pair.address = true
      · simp only [had, ↓reduceIte, pure, Bind.bind]
      · have hadf : dl.isAddressDeniedForCoin pair.coinType pair.address = false := Bool.eq_false_iff.mpr had
        simp only [hadf, Bool.false_eq_true, ↓reduceIte, Bind.bind]
        exact ih

/-- **Master Deny List v2 Characterization**: `checkDenyList dl inp = none` implies ALL deny flags,
sender/gasOwner checks, package checks, object checks, and Coin Deny List v2 pause/address checks pass. -/
theorem checkDenyList_none_implies_all_clear (dl : DenyList) (inp : DenyCheckInput)
    (hnone : checkDenyList dl inp = none) :
    dl.userTransactionsDisabled = false ∧
    (dl.packagePublishDisabled && inp.hasPublish) = false ∧
    (dl.packageUpgradeDisabled && inp.hasUpgrade) = false ∧
    (dl.sharedObjectsDisabled && inp.hasSharedObject) = false ∧
    inp.sender ∉ dl.deniedAddresses.toList ∧
    inp.gasOwner ∉ dl.deniedAddresses.toList ∧
    (∀ pkg ∈ inp.packageIds.toList, pkg ∉ dl.deniedPackages.toList) ∧
    (∀ obj ∈ inp.objectIds.toList, obj ∉ dl.deniedObjects.toList) ∧
    (∀ pair ∈ inp.coinPairs.toList,
      (∀ r ∈ dl.coinRules.toList, r.coinType = pair.coinType → r.globalPause = false) ∧
      (∀ r ∈ dl.coinRules.toList, r.coinType = pair.coinType → pair.address ∉ r.deniedAddresses.toList)) := by
  unfold checkDenyList at hnone
  simp only [Id.run, pure, Bind.bind] at hnone
  split at hnone; · cases hnone
  rename_i h1
  split at hnone; · cases hnone
  rename_i h2
  split at hnone; · cases hnone
  rename_i h3
  split at hnone; · cases hnone
  rename_i h4
  split at hnone; · cases hnone
  rename_i h5
  split at hnone; · cases hnone
  rename_i h6
  rw [array_forIn_eq_toList inp.packageIds, forIn_pkgs_eq] at hnone
  cases hpkg : checkPkgList dl inp.packageIds.toList with
  | some v => rw [hpkg] at hnone; cases hnone
  | none =>
    rw [hpkg] at hnone; dsimp only at hnone
    rw [array_forIn_eq_toList inp.objectIds, forIn_objs_eq] at hnone
    cases hobj : checkObjList dl inp.objectIds.toList with
    | some v => rw [hobj] at hnone; cases hnone
    | none =>
      rw [hobj] at hnone; dsimp only at hnone
      rw [array_forIn_eq_toList inp.coinPairs, forIn_coins_eq] at hnone
      cases hcoin : checkCoinList dl inp.coinPairs.toList with
      | some v => rw [hcoin] at hnone; cases hnone
      | none =>
        have hpkgAll := checkPkgList_none_implies dl inp.packageIds.toList hpkg
        have hobjAll := checkObjList_none_implies dl inp.objectIds.toList hobj
        have hcoinAll := checkCoinList_none_implies dl inp.coinPairs.toList hcoin
        refine ⟨Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3,
          Bool.eq_false_iff.mpr h4, ?_, ?_, ?_, ?_, ?_⟩
        · intro hm; exact h5 ((denyList_isAddressDenied_iff dl inp.sender).mpr hm)
        · intro hm; exact h6 ((denyList_isAddressDenied_iff dl inp.gasOwner).mpr hm)
        · intro pkg hp hm
          have hf := hpkgAll pkg hp
          rw [(denyList_isPackageDenied_iff dl pkg).mpr hm] at hf; cases hf
        · intro obj ho hm
          have hf := hobjAll obj ho
          rw [(denyList_isObjectDenied_iff dl obj).mpr hm] at hf; cases hf
        · intro pair hp
          have ⟨hgp, had⟩ := hcoinAll pair hp
          constructor
          · intro r hr hct
            cases hrgp : r.globalPause with
            | false => rfl
            | true =>
              have ht := (denyList_isCoinGloballyPaused_iff dl pair.coinType).mpr ⟨r, hr, hct, hrgp⟩
              rw [ht] at hgp; cases hgp
          · intro r hr hct hm
            have ht := (denyList_isAddressDeniedForCoin_iff dl pair.coinType pair.address).mpr ⟨r, hr, hct, hm⟩
            rw [ht] at had; cases had

/-- **Deny List Soundness (Denied Package)**: any tx referencing a denied package is strictly rejected. -/
theorem checkDenyList_rejects_denied_package (dl : DenyList) (inp : DenyCheckInput)
    (pkg : ByteArray) (href : pkg ∈ inp.packageIds.toList) (hden : pkg ∈ dl.deniedPackages.toList) :
    (checkDenyList dl inp).isSome = true := by
  cases h : checkDenyList dl inp with
  | some _ => rfl
  | none =>
    have hclear := (checkDenyList_none_implies_all_clear dl inp h).2.2.2.2.2.2.1
    exact absurd hden (hclear pkg href)

/-- **Deny List Soundness (Denied Object)**: any tx referencing a denied object is strictly rejected. -/
theorem checkDenyList_rejects_denied_object (dl : DenyList) (inp : DenyCheckInput)
    (obj : ByteArray) (href : obj ∈ inp.objectIds.toList) (hden : obj ∈ dl.deniedObjects.toList) :
    (checkDenyList dl inp).isSome = true := by
  cases h : checkDenyList dl inp with
  | some _ => rfl
  | none =>
    have hclear := (checkDenyList_none_implies_all_clear dl inp h).2.2.2.2.2.2.2.1
    exact absurd hden (hclear obj href)

/-- **Deny List Soundness (Globally Paused Coin)**: any tx touching a globally paused coin is strictly rejected. -/
theorem checkDenyList_rejects_paused_coin (dl : DenyList) (inp : DenyCheckInput)
    (pair : CoinTransferPair) (href : pair ∈ inp.coinPairs.toList)
    (r : CoinDenyRule) (hr : r ∈ dl.coinRules.toList)
    (hct : r.coinType = pair.coinType) (hpause : r.globalPause = true) :
    (checkDenyList dl inp).isSome = true := by
  cases h : checkDenyList dl inp with
  | some _ => rfl
  | none =>
    have hclear := (checkDenyList_none_implies_all_clear dl inp h).2.2.2.2.2.2.2.2 pair href
    have hf := hclear.1 r hr hct
    rw [hpause] at hf; cases hf

/-- **Deny List Soundness (Denied Coin Address)**: any tx touching a coin with a denied address is strictly rejected. -/
theorem checkDenyList_rejects_denied_coin_address (dl : DenyList) (inp : DenyCheckInput)
    (pair : CoinTransferPair) (href : pair ∈ inp.coinPairs.toList)
    (r : CoinDenyRule) (hr : r ∈ dl.coinRules.toList)
    (hct : r.coinType = pair.coinType) (hden : pair.address ∈ r.deniedAddresses.toList) :
    (checkDenyList dl inp).isSome = true := by
  cases h : checkDenyList dl inp with
  | some _ => rfl
  | none =>
    have hclear := (checkDenyList_none_implies_all_clear dl inp h).2.2.2.2.2.2.2.2 pair href
    exact absurd hden (hclear.2 r hr hct)

/-- **Deny List Soundness (Denied Sender)**: any tx from a denied sender is strictly rejected. -/
theorem checkDenyList_rejects_denied_sender (dl : DenyList) (inp : DenyCheckInput)
    (hden : inp.sender ∈ dl.deniedAddresses.toList) :
    (checkDenyList dl inp).isSome = true := by
  cases h : checkDenyList dl inp with
  | some _ => rfl
  | none =>
    exact absurd hden (checkDenyList_none_implies_all_clear dl inp h).2.2.2.2.1

/-- `precheckTx` strictly rejects wrong-epoch transactions. -/
theorem precheckTx_rejects_wrong_epoch (cfg : PrecheckConfig) (objs : Array InputObjectState)
    (cong : CongestionTracker) (req : PrecheckTxRequest) (h : req.epoch ≠ cfg.epoch) :
    precheckTx cfg objs cong req = .err (.epochMismatch cfg.epoch req.epoch) := by
  unfold precheckTx
  simp [h]

/-- `precheckTx` strictly rejects gas prices below the reference gas price. -/
theorem precheckTx_rejects_low_gas_price (cfg : PrecheckConfig) (objs : Array InputObjectState)
    (cong : CongestionTracker) (req : PrecheckTxRequest)
    (he : req.epoch = cfg.epoch) (hp : req.gasPrice < cfg.referenceGasPrice) :
    precheckTx cfg objs cong req = .err (.gasPriceUnderRgp cfg.referenceGasPrice req.gasPrice) := by
  unfold precheckTx
  simp [he, hp]

/-- `precheckTx` strictly rejects ANY transaction rejected by `checkDenyList` (never returns `.ok`). -/
theorem precheckTx_rejects_any_deny_violation (cfg : PrecheckConfig) (objs : Array InputObjectState)
    (cong : CongestionTracker) (req : PrecheckTxRequest)
    (hden : (checkDenyList cfg.denyList req.denyInput).isSome = true) :
    (precheckTx cfg objs cong req).isOk = false := by
  unfold precheckTx
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · cases hcd : checkDenyList cfg.denyList req.denyInput with
          | none => rw [hcd] at hden; cases hden
          | some _ => rfl

/-- End-to-end corollary: `precheckTx` strictly rejects transactions touching a denied package. -/
theorem precheckTx_rejects_denied_package (cfg : PrecheckConfig) (objs : Array InputObjectState)
    (cong : CongestionTracker) (req : PrecheckTxRequest)
    (pkg : ByteArray) (href : pkg ∈ req.denyInput.packageIds.toList)
    (hden : pkg ∈ cfg.denyList.deniedPackages.toList) :
    (precheckTx cfg objs cong req).isOk = false :=
  precheckTx_rejects_any_deny_violation cfg objs cong req
    (checkDenyList_rejects_denied_package cfg.denyList req.denyInput pkg href hden)

/-- End-to-end corollary: `precheckTx` strictly rejects transactions touching a denied object. -/
theorem precheckTx_rejects_denied_object (cfg : PrecheckConfig) (objs : Array InputObjectState)
    (cong : CongestionTracker) (req : PrecheckTxRequest)
    (obj : ByteArray) (href : obj ∈ req.denyInput.objectIds.toList)
    (hden : obj ∈ cfg.denyList.deniedObjects.toList) :
    (precheckTx cfg objs cong req).isOk = false :=
  precheckTx_rejects_any_deny_violation cfg objs cong req
    (checkDenyList_rejects_denied_object cfg.denyList req.denyInput obj href hden)

/-- End-to-end corollary: `precheckTx` strictly rejects transactions touching a globally paused
or address-denied regulated coin. -/
theorem precheckTx_rejects_paused_or_denied_coin (cfg : PrecheckConfig) (objs : Array InputObjectState)
    (cong : CongestionTracker) (req : PrecheckTxRequest)
    (pair : CoinTransferPair) (href : pair ∈ req.denyInput.coinPairs.toList)
    (r : CoinDenyRule) (hr : r ∈ cfg.denyList.coinRules.toList)
    (hct : r.coinType = pair.coinType)
    (hbad : r.globalPause = true ∨ pair.address ∈ r.deniedAddresses.toList) :
    (precheckTx cfg objs cong req).isOk = false := by
  rcases hbad with hp | ha
  · exact precheckTx_rejects_any_deny_violation cfg objs cong req
      (checkDenyList_rejects_paused_coin cfg.denyList req.denyInput pair href r hr hct hp)
  · exact precheckTx_rejects_any_deny_violation cfg objs cong req
      (checkDenyList_rejects_denied_coin_address cfg.denyList req.denyInput pair href r hr hct ha)

-- ============================================================================
-- Section 2: Shared-Object Congestion Control Budget Bound (`Sui.QuorumDriver`)
-- ============================================================================

private def costOfList (es : List ObjCommitCost) (oid : ByteArray) : UInt64 :=
  match es with
  | [] => 0
  | e :: rest => if e.objectId == oid then e.cost else costOfList rest oid

private theorem costOf_eq_list (t : CongestionTracker) (oid : ByteArray) :
    t.costOf oid = costOfList t.commitCosts.toList oid := by
  unfold CongestionTracker.costOf
  simp only [Id.run, pure, Bind.bind]
  rw [array_forIn_eq_toList]
  induction t.commitCosts.toList with
  | nil => rfl
  | cons e rest ih =>
    rw [List.forIn_cons]
    unfold costOfList
    by_cases he : (e.objectId == oid) = true
    · simp only [he, ↓reduceIte, pure, Bind.bind]
    · have hef : (e.objectId == oid) = false := Bool.eq_false_iff.mpr he
      simp only [hef, Bool.false_eq_true, ↓reduceIte, Bind.bind]
      exact ih

/-- Exact overflow-free mathematical characterization of `wouldExceed = false`:
`costOf oid + txCost ≤ perCommitMaxCost` in exact `Nat` arithmetic. -/
theorem wouldExceed_false_iff (t : CongestionTracker) (oid : ByteArray) (txCost : UInt64) :
    t.wouldExceed oid txCost = false ↔
    (t.costOf oid).toNat + txCost.toNat ≤ t.perCommitMaxCost.toNat := by
  unfold CongestionTracker.wouldExceed
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    have hle : t.costOf oid ≤ t.perCommitMaxCost := UInt64.not_lt.mp h1
    have hleNat : (t.costOf oid).toNat ≤ t.perCommitMaxCost.toNat := UInt64.le_iff_toNat_le.mp hle
    have hle2 : txCost ≤ t.perCommitMaxCost - t.costOf oid := UInt64.not_lt.mp h2
    have hle2Nat : txCost.toNat ≤ (t.perCommitMaxCost - t.costOf oid).toNat := UInt64.le_iff_toNat_le.mp hle2
    rw [UInt64.toNat_sub_of_le _ _ hle] at hle2Nat
    omega
  · intro hsum
    have hle : t.costOf oid ≤ t.perCommitMaxCost := UInt64.le_iff_toNat_le.mpr (by omega)
    constructor
    · exact UInt64.not_lt.mpr hle
    · apply UInt64.not_lt.mpr
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hle]
      omega

/-- Exact overflow-free mathematical characterization of `wouldExceed = true`. -/
theorem wouldExceed_true_iff (t : CongestionTracker) (oid : ByteArray) (txCost : UInt64) :
    t.wouldExceed oid txCost = true ↔
    (t.costOf oid).toNat + txCost.toNat > t.perCommitMaxCost.toNat := by
  have h := wouldExceed_false_iff t oid txCost
  cases hw : t.wouldExceed oid txCost with
  | true =>
    constructor
    · intro _
      cases Nat.lt_or_ge t.perCommitMaxCost.toNat ((t.costOf oid).toNat + txCost.toNat) with
      | inl hgt => exact hgt
      | inr hle =>
        have hfalse := h.mpr hle
        rw [hw] at hfalse; cases hfalse
    · intro _; rfl
  | false =>
    constructor
    · intro hc; cases hc
    · intro hgt
      have hle := h.mp hw
      omega

/-- Inductive congestion budget invariant: EVERY tracked object's accumulated commit cost
is at most `perCommitMaxCost`. -/
def CongestionBudgetInv (t : CongestionTracker) : Prop :=
  ∀ e ∈ t.commitCosts.toList, e.cost ≤ t.perCommitMaxCost

/-- `CongestionTracker.init` trivially satisfies `CongestionBudgetInv`. -/
theorem congestion_init_inv (seq maxCost : UInt64) :
    CongestionBudgetInv (CongestionTracker.init seq maxCost) := by
  intro e he
  simp [CongestionTracker.init] at he

/-- Under `CongestionBudgetInv`, `t.costOf oid ≤ t.perCommitMaxCost` holds for EVERY object ID. -/
theorem congestion_costOf_le_max (t : CongestionTracker) (hinv : CongestionBudgetInv t)
    (oid : ByteArray) : t.costOf oid ≤ t.perCommitMaxCost := by
  rw [costOf_eq_list]
  have aux : ∀ es : List ObjCommitCost,
      (∀ e ∈ es, e.cost ≤ t.perCommitMaxCost) → costOfList es oid ≤ t.perCommitMaxCost := by
    intro es hes
    induction es with
    | nil =>
      unfold costOfList
      exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
    | cons e rest ih =>
      unfold costOfList
      split
      · exact hes e (List.mem_cons_self ..)
      · exact ih (fun x hx => hes x (List.mem_cons_of_mem e hx))
  exact aux t.commitCosts.toList hinv

private theorem checkCongestion_bad_size (t : CongestionTracker) (oids : List ByteArray)
    (txCost : UInt64) (acc : Array ByteArray) :
    (forIn (m := Id) oids acc fun oid bad =>
      if t.wouldExceed oid txCost = true then ForInStep.yield (bad.push oid)
      else ForInStep.yield bad).size = 0 ↔
    acc.size = 0 ∧ ∀ oid ∈ oids, t.wouldExceed oid txCost = false := by
  induction oids generalizing acc with
  | nil => simp [pure]
  | cons a rest ih =>
    rw [List.forIn_cons]
    simp only [Bind.bind]
    by_cases hw : t.wouldExceed a txCost = true
    · simp only [hw, ↓reduceIte]
      rw [ih (acc.push a)]
      constructor
      · intro ⟨hsz, _⟩
        rw [Array.size_push] at hsz; omega
      · intro ⟨_, hall⟩
        have hf := hall a (List.mem_cons_self ..)
        rw [hw] at hf; cases hf
    · have hwf : t.wouldExceed a txCost = false := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.false_eq_true, ↓reduceIte]
      rw [ih acc]
      constructor
      · rintro ⟨hacc, hall⟩
        refine ⟨hacc, fun oid hoid => ?_⟩
        rcases List.mem_cons.mp hoid with rfl | hr
        · exact hwf
        · exact hall oid hr
      · rintro ⟨hacc, hall⟩
        exact ⟨hacc, fun oid hoid => hall oid (List.mem_cons_of_mem a hoid)⟩

/-- **Congestion Check Soundness (Allowed)**: `checkCongestion = .allowed` implies EVERY
referenced shared object has `costOf oid + txCost ≤ perCommitMaxCost` (in exact `Nat`). -/
theorem congestion_check_allowed_implies_within_budget (t : CongestionTracker)
    (sharedObjs : Array ByteArray) (txCost : UInt64)
    (hallow : checkCongestion t sharedObjs txCost = .allowed) :
    ∀ oid ∈ sharedObjs.toList, (t.costOf oid).toNat + txCost.toNat ≤ t.perCommitMaxCost.toNat := by
  unfold checkCongestion at hallow
  simp only [Id.run, pure, Bind.bind] at hallow
  rw [array_forIn_eq_toList (dedupIds sharedObjs)] at hallow
  split at hallow
  · cases hallow
  · rename_i hnotGt
    have hzero : (forIn (m := Id) (dedupIds sharedObjs).toList (#[] : Array ByteArray) fun oid bad =>
        if t.wouldExceed oid txCost = true then ForInStep.yield (bad.push oid)
        else ForInStep.yield bad).size = 0 := by
      omega
    have hall := ((checkCongestion_bad_size t (dedupIds sharedObjs).toList txCost #[]).mp hzero).2
    intro oid hoid
    have huniq : oid ∈ (dedupIds sharedObjs).toList := (dedupIds_mem_iff sharedObjs oid).mpr hoid
    exact (wouldExceed_false_iff t oid txCost).mp (hall oid huniq)

/-- **Congestion Check Soundness (Rejects Over Budget)**: if ANY shared object would exceed
`perCommitMaxCost`, `checkCongestion` strictly rejects (`.congested`). -/
theorem congestion_check_rejects_over_budget (t : CongestionTracker)
    (sharedObjs : Array ByteArray) (txCost : UInt64)
    (oid : ByteArray) (hmem : oid ∈ sharedObjs.toList)
    (hover : (t.costOf oid).toNat + txCost.toNat > t.perCommitMaxCost.toNat) :
    (checkCongestion t sharedObjs txCost).isAllowed = false := by
  cases hc : checkCongestion t sharedObjs txCost with
  | congested _ => rfl
  | allowed =>
    have hle := congestion_check_allowed_implies_within_budget t sharedObjs txCost hc oid hmem
    omega

private theorem addObjectCost_loop_preserves (maxCost txCost : UInt64) (objId : ByteArray)
    (es : List ObjCommitCost) (found : Bool) (out : Array ObjCommitCost)
    (hout : ∀ e ∈ out.toList, e.cost ≤ maxCost)
    (hes : ∀ e ∈ es, e.cost ≤ maxCost) :
    ∀ e ∈ (forIn (m := Id) es (found, out) fun e st =>
      if (!st.1 && e.objectId == objId) = true then
        let nextCost := if (decide (e.cost ≤ maxCost) && decide (txCost ≤ maxCost - e.cost)) = true
                        then e.cost + txCost
                        else e.cost
        ForInStep.yield (true, st.2.push ⟨e.objectId, nextCost⟩)
      else
        ForInStep.yield (st.1, st.2.push e)).2.toList,
      e.cost ≤ maxCost := by
  induction es generalizing found out with
  | nil => exact hout
  | cons x rest ih =>
    rw [List.forIn_cons]
    simp only [Bind.bind]
    have hxLe : x.cost ≤ maxCost := hes x (List.mem_cons_self ..)
    have hrestLe : ∀ e ∈ rest, e.cost ≤ maxCost := fun e he => hes e (List.mem_cons_of_mem x he)
    by_cases hcond : (!found && x.objectId == objId) = true
    · simp only [hcond, ↓reduceIte]
      apply ih
      · intro e he
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with hOld | rfl
        · exact hout e hOld
        · dsimp only
          by_cases hfit : (decide (x.cost ≤ maxCost) && decide (txCost ≤ maxCost - x.cost)) = true
          · simp only [hfit, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
            have h1 : x.cost.toNat ≤ maxCost.toNat := UInt64.le_iff_toNat_le.mp hfit.1
            have h2 : txCost.toNat ≤ (maxCost - x.cost).toNat := UInt64.le_iff_toNat_le.mp hfit.2
            rw [UInt64.toNat_sub_of_le _ _ hfit.1] at h2
            have hmaxLt : maxCost.toNat < 2 ^ 64 := maxCost.toBitVec.isLt
            have hsum : x.cost.toNat + txCost.toNat < 2 ^ 64 := by omega
            rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt hsum]
            omega
          · have hfitf : (decide (x.cost ≤ maxCost) && decide (txCost ≤ maxCost - x.cost)) = false :=
              Bool.eq_false_iff.mpr hfit
            simp only [hfitf, Bool.false_eq_true, ↓reduceIte]
            exact hxLe
      · exact hrestLe
    · have hcondf : (!found && x.objectId == objId) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcondf, Bool.false_eq_true, ↓reduceIte]
      apply ih
      · intro e he
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with hOld | rfl
        · exact hout e hOld
        · exact hxLe
      · exact hrestLe

/-- `addObjectCost` unconditionally preserves `CongestionBudgetInv` and `perCommitMaxCost`. -/
theorem congestion_addObjectCost_preserves_inv (t : CongestionTracker) (oid : ByteArray)
    (txCost : UInt64) (hinv : CongestionBudgetInv t) :
    CongestionBudgetInv (t.addObjectCost oid txCost) ∧
    (t.addObjectCost oid txCost).perCommitMaxCost = t.perCommitMaxCost := by
  unfold CongestionTracker.addObjectCost
  by_cases hw : t.wouldExceed oid txCost = true
  · simp [hw, hinv]
  · have hwf : t.wouldExceed oid txCost = false := Bool.eq_false_iff.mpr hw
    have htxLe : txCost ≤ t.perCommitMaxCost := by
      have hsum := (wouldExceed_false_iff t oid txCost).mp hwf
      exact UInt64.le_iff_toNat_le.mpr (by omega)
    simp only [hwf, Bool.false_eq_true, ↓reduceIte, Id.run, pure, Bind.bind]
    rw [array_forIn_eq_toList t.commitCosts]
    have hloop := addObjectCost_loop_preserves t.perCommitMaxCost txCost oid
      t.commitCosts.toList false (Array.emptyWithCapacity (t.commitCosts.size + 1))
      (by intro e he; have hem : (Array.emptyWithCapacity (t.commitCosts.size + 1) : Array ObjCommitCost).toList = [] := rfl; rw [hem] at he; cases he)
      hinv
    constructor
    · intro e he
      split
      · rename_i hf
        simp only [hf, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with hOld | rfl
        · exact hloop e hOld
        · exact htxLe
      · rename_i hf
        simp only [hf] at he
        exact hloop e he
    · split <;> rfl

private theorem recordExecution_loop_preserves (oids : List ByteArray) (txCost : UInt64)
    (cur : CongestionTracker) (hinv : CongestionBudgetInv cur) :
    CongestionBudgetInv (forIn (m := Id) oids cur fun oid acc =>
      ForInStep.yield (acc.addObjectCost oid txCost)) ∧
    (forIn (m := Id) oids cur fun oid acc =>
      ForInStep.yield (acc.addObjectCost oid txCost)).perCommitMaxCost = cur.perCommitMaxCost := by
  induction oids generalizing cur with
  | nil => exact ⟨hinv, rfl⟩
  | cons a rest ih =>
    rw [List.forIn_cons]
    simp only [Bind.bind]
    have ⟨hinv1, hmax1⟩ := congestion_addObjectCost_preserves_inv cur a txCost hinv
    have ⟨hinv2, hmax2⟩ := ih (cur.addObjectCost a txCost) hinv1
    exact ⟨hinv2, hmax2.trans hmax1⟩

/-- **Congestion Control Budget Bound Theorem**: `recordExecution` ALWAYS preserves
`CongestionBudgetInv` and `perCommitMaxCost`, guaranteeing NO shared object's accumulated
cost can EVER exceed `perCommitMaxCost` within a commit! -/
theorem congestion_recordExecution_preserves_inv (t : CongestionTracker)
    (sharedObjs : Array ByteArray) (txCost gasPrice : UInt64)
    (hinv : CongestionBudgetInv t) :
    CongestionBudgetInv (recordExecution t sharedObjs txCost gasPrice).2 ∧
    (recordExecution t sharedObjs txCost gasPrice).2.perCommitMaxCost = t.perCommitMaxCost := by
  unfold recordExecution
  dsimp only
  cases hc : checkCongestion t (dedupIds sharedObjs) txCost with
  | congested bad =>
    exact ⟨hinv, rfl⟩
  | allowed =>
    simp only [Id.run, pure, Bind.bind]
    rw [array_forIn_eq_toList (dedupIds sharedObjs) t]
    exact recordExecution_loop_preserves (dedupIds sharedObjs).toList txCost t hinv

/-- Direct corollary: after ANY `recordExecution`, every shared object's accumulated cost
remains strictly `≤ perCommitMaxCost`. -/
theorem congestion_recordExecution_never_exceeds_max (t : CongestionTracker)
    (sharedObjs : Array ByteArray) (txCost gasPrice : UInt64)
    (hinv : CongestionBudgetInv t) (oid : ByteArray) :
    (recordExecution t sharedObjs txCost gasPrice).2.costOf oid ≤ t.perCommitMaxCost := by
  have ⟨hinv', hmax'⟩ := congestion_recordExecution_preserves_inv t sharedObjs txCost gasPrice hinv
  rw [← hmax']
  exact congestion_costOf_le_max _ hinv' oid

/-- **Commit Reset Soundness**: `resetCommit` zeroes every object's accumulated commit cost
and preserves `CongestionBudgetInv`. -/
theorem congestion_resetCommit_clears_and_preserves_inv (t : CongestionTracker) (nextSeq : UInt64) :
    (∀ oid, (t.resetCommit nextSeq).costOf oid = 0) ∧
    CongestionBudgetInv (t.resetCommit nextSeq) ∧
    (t.resetCommit nextSeq).commitSeq = nextSeq := by
  refine ⟨?_, ?_, rfl⟩
  · intro oid
    rw [costOf_eq_list]
    rfl
  · intro e he
    simp [CongestionTracker.resetCommit] at he

-- ============================================================================
-- Section 3: Stake-Weighted Quorum Driver Soundness & Early-Abort Safety
-- ============================================================================

/-- **Early-Abort Mathematical Impossibility (UInt64)**: once `nonRetriableStake ≥ 3334`
(`validityThreshold`), the remaining stake `10000 - nonRetriableStake` is strictly `< 6667`
(`quorumThreshold`), so 2/3 quorum is provably unreachable! -/
theorem early_abort_quorum_unreachable_u64 (nr : UInt64)
    (hge : nr ≥ validityThreshold) (hle : nr ≤ totalVotingPower) :
    totalVotingPower - nr < quorumThreshold := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hle]
  have hgeNat : validityThreshold.toNat ≤ nr.toNat := UInt64.le_iff_toNat_le.mp hge
  have hv : validityThreshold.toNat = 3334 := rfl
  have ht : totalVotingPower.toNat = 10000 := rfl
  have hq : quorumThreshold.toNat = 6667 := rfl
  omega

/-- **Early-Abort Mathematical Impossibility (Nat)**: `nr ≥ 3334 → 10000 - nr < 6667`. -/
theorem early_abort_quorum_unreachable_nat (nr : Nat)
    (hge : nr ≥ validityThreshold.toNat) :
    totalVotingPower.toNat - nr < quorumThreshold.toNat := by
  have hv : validityThreshold.toNat = 3334 := rfl
  have ht : totalVotingPower.toNat = 10000 := rfl
  have hq : quorumThreshold.toNat = 6667 := rfl
  omega

/-- Exact saturating stake sum over a list of distinct validator indices. -/
def sumDriverStakeSat (stakes : Array UInt64) (signers : List Nat) : UInt64 :=
  signers.foldl (fun acc i => satAdd64 acc stakes[i]!) 0

-- ---- Total ascending sort (`insertNatAsc`, `sortNatsAsc`) preserves membership & Nodup ----

private theorem insertNatAsc_loop_mem_nodup (v : Nat) (xs : List Nat)
    (out : Array Nat) (ins : Bool)
    (hnodup : out.toList.Nodup)
    (hdisj : ∀ x ∈ xs, x ∉ out.toList)
    (hxsNodup : xs.Nodup)
    (hvNotInOut : ins = false → v ∉ out.toList)
    (hvNotInXs : v ∉ xs) :
    let res := forIn (m := Id) xs (out, ins) fun x st =>
      if (!st.2 && decide (v < x)) = true then
        ForInStep.yield ((st.1.push v).push x, true)
      else
        ForInStep.yield (st.1.push x, st.2)
    (∀ y, y ∈ res.1.toList ↔ (res.2 = true ∧ ins = false ∧ y = v) ∨ y ∈ out.toList ∨ y ∈ xs) ∧
    (res.2 = false → ins = false ∧ v ∉ res.1.toList) ∧
    res.1.toList.Nodup := by
  induction xs generalizing out ins with
  | nil =>
    refine ⟨?_, ?_, hnodup⟩
    · intro y
      simp only [List.forIn_nil, pure, List.not_mem_nil, or_false]
      constructor
      · intro hy; exact Or.inr hy
      · rintro (⟨h1, h2, _⟩ | hy)
        · rw [h2] at h1; cases h1
        · exact hy
    · intro hf
      exact ⟨hf, hvNotInOut hf⟩
  | cons a rest ih =>
    dsimp only
    rw [List.forIn_cons]
    have haNotInOut : a ∉ out.toList := hdisj a (List.mem_cons_self ..)
    have hrestNodup : rest.Nodup := (List.nodup_cons.mp hxsNodup).2
    have haNotInRest : a ∉ rest := (List.nodup_cons.mp hxsNodup).1
    have hvNeA : v ≠ a := fun h => hvNotInXs (h ▸ List.mem_cons_self ..)
    have hvNotInRest : v ∉ rest := fun h => hvNotInXs (List.mem_cons_of_mem a h)
    by_cases hcond : (!ins && decide (v < a)) = true
    · simp only [hcond, ↓reduceIte, Bind.bind]
      have hinsF : ins = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; exact hcond.1
      have hvNotOut : v ∉ out.toList := hvNotInOut hinsF
      have hnodup1 : ((out.push v).push a).toList.Nodup := by
        rw [Array.toList_push, Array.toList_push]
        have h1 : (out.toList ++ [v]).Nodup :=
          List.nodup_append.mpr ⟨hnodup, by simp, fun x hx y hy hxy => by
            simp at hy; subst hy; subst hxy; exact hvNotOut hx⟩
        exact List.nodup_append.mpr ⟨h1, by simp, fun x hx y hy hxy => by
          simp at hy; subst hy; subst hxy
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with ho | rfl
          · exact haNotInOut ho
          · exact hvNeA rfl⟩
      have hdisj1 : ∀ x ∈ rest, x ∉ ((out.push v).push a).toList := by
        intro x hx hm
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with (ho | rfl) | rfl
        · exact hdisj x (List.mem_cons_of_mem a hx) ho
        · exact hvNotInRest hx
        · exact haNotInRest hx
      have hrec := ih ((out.push v).push a) true hnodup1 hdisj1 hrestNodup
        (fun hc => by cases hc) hvNotInRest
      dsimp only at hrec
      refine ⟨?_, ?_, hrec.2.2⟩
      · intro y
        have hresTrue : (forIn (m := Id) rest ((out.push v).push a, true) fun x st =>
            if (!st.2 && decide (v < x)) = true then ForInStep.yield ((st.1.push v).push x, true)
            else ForInStep.yield (st.1.push x, st.2)).2 = true := by
          cases h1 : (forIn (m := Id) rest ((out.push v).push a, true) fun x st =>
            if (!st.2 && decide (v < x)) = true then ForInStep.yield ((st.1.push v).push x, true)
            else ForInStep.yield (st.1.push x, st.2)).2 with
          | true => rfl
          | false => exact absurd (hrec.2.1 h1).1 (by decide)
        rw [hrec.1 y, hresTrue, hinsF]
        simp only [Bool.true_eq_false, false_and, and_false, false_or, true_and,
          Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (((ho | rfl) | rfl) | hr)
          · exact Or.inr (Or.inl ho)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr hr))
        · rintro (rfl | ho | rfl | hr)
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inl (Or.inl ho))
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hr
      · intro hf
        exact absurd (hrec.2.1 hf).1 (by decide)
    · have hcondf : (!ins && decide (v < a)) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcondf, Bool.false_eq_true, ↓reduceIte, Bind.bind]
      have hnodup1 : (out.push a).toList.Nodup := by
        rw [Array.toList_push]
        exact List.nodup_append.mpr ⟨hnodup, by simp, fun x hx y hy hxy => by
          simp at hy; subst hy; subst hxy; exact haNotInOut hx⟩
      have hdisj1 : ∀ x ∈ rest, x ∉ (out.push a).toList := by
        intro x hx hm
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with ho | rfl
        · exact hdisj x (List.mem_cons_of_mem a hx) ho
        · exact haNotInRest hx
      have hvNotOut1 : ins = false → v ∉ (out.push a).toList := by
        intro hf hm
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with ho | rfl
        · exact hvNotInOut hf ho
        · exact hvNeA rfl
      have hrec := ih (out.push a) ins hnodup1 hdisj1 hrestNodup hvNotOut1 hvNotInRest
      dsimp only at hrec
      refine ⟨?_, hrec.2.1, hrec.2.2⟩
      intro y
      rw [hrec.1 y]
      simp only [Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (hv | (ho | rfl) | hr)
        · exact Or.inl hv
        · exact Or.inr (Or.inl ho)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr hr))
      · rintro (hv | ho | rfl | hr)
        · exact Or.inl hv
        · exact Or.inr (Or.inl (Or.inl ho))
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inr hr)

private theorem insertNatAsc_mem_and_nodup (arr : Array Nat) (v : Nat)
    (hnodup : arr.toList.Nodup) (hnot : v ∉ arr.toList) :
    (∀ y, y ∈ (insertNatAsc arr v).toList ↔ y = v ∨ y ∈ arr.toList) ∧
    (insertNatAsc arr v).toList.Nodup := by
  unfold insertNatAsc
  simp only [Id.run, pure, Bind.bind]
  rw [array_forIn_eq_toList arr]
  have hem : (Array.emptyWithCapacity (arr.size + 1) : Array Nat).toList = [] := rfl
  have hrec := insertNatAsc_loop_mem_nodup v arr.toList (Array.emptyWithCapacity (arr.size + 1)) false
    (by rw [hem]; exact List.nodup_nil)
    (by intro x _ hm; rw [hem] at hm; cases hm) hnodup
    (by intro _ hm; rw [hem] at hm; cases hm) hnot
  dsimp only at hrec
  generalize hresDef :
    (forIn (m := Id) arr.toList (Array.emptyWithCapacity (arr.size + 1), false) fun x st =>
      if (!st.2 && decide (v < x)) = true then ForInStep.yield ((st.1.push v).push x, true)
      else ForInStep.yield (st.1.push x, st.2)) = res at hrec ⊢
  cases hres2 : res.2 with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun y => ?_, hrec.2.2⟩
    have hy := hrec.1 y
    rw [hres2, hem] at hy
    simp only [true_and, List.not_mem_nil, false_or] at hy
    exact hy
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hvNotRes : v ∉ res.1.toList := (hrec.2.1 hres2).2
    constructor
    · intro y
      simp only [Array.toList_push, List.mem_append, List.mem_singleton]
      have hy := hrec.1 y
      rw [hres2, hem] at hy
      simp only [Bool.false_eq_true, false_and, List.not_mem_nil, false_or] at hy
      rw [hy]
      exact or_comm
    · rw [Array.toList_push]
      exact List.nodup_append.mpr ⟨hrec.2.2, by simp, fun x hx y hy hxy => by
        simp at hy; subst hy; subst hxy; exact hvNotRes hx⟩

private theorem sortNatsAsc_loop_mem_nodup (xs : List Nat) (acc : Array Nat)
    (haccNodup : acc.toList.Nodup) (hxsNodup : xs.Nodup)
    (hdisj : ∀ x ∈ xs, x ∉ acc.toList) :
    (∀ y, y ∈ (forIn (m := Id) xs acc fun x out =>
      ForInStep.yield (insertNatAsc out x)).toList ↔ y ∈ acc.toList ∨ y ∈ xs) ∧
    (forIn (m := Id) xs acc fun x out =>
      ForInStep.yield (insertNatAsc out x)).toList.Nodup := by
  induction xs generalizing acc with
  | nil => simp [pure, haccNodup]
  | cons a rest ih =>
    rw [List.forIn_cons]
    simp only [Bind.bind, List.mem_cons]
    have haNotAcc : a ∉ acc.toList := hdisj a (List.mem_cons_self ..)
    have hrestNodup : rest.Nodup := (List.nodup_cons.mp hxsNodup).2
    have haNotRest : a ∉ rest := (List.nodup_cons.mp hxsNodup).1
    have ⟨hinsMem, hinsNodup⟩ := insertNatAsc_mem_and_nodup acc a haccNodup haNotAcc
    have hdisj1 : ∀ x ∈ rest, x ∉ (insertNatAsc acc a).toList := by
      intro x hx hm
      rcases (hinsMem x).mp hm with rfl | ho
      · exact haNotRest hx
      · exact hdisj x (List.mem_cons_of_mem a hx) ho
    have hrec := ih (insertNatAsc acc a) hinsNodup hrestNodup hdisj1
    refine ⟨fun y => ?_, hrec.2⟩
    rw [hrec.1 y, hinsMem y]
    constructor
    · rintro ((rfl | ho) | hr)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ho
      · exact Or.inr (Or.inr hr)
    · rintro (ho | rfl | hr)
      · exact Or.inl (Or.inr ho)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hr

/-- `sortNatsAsc` preserves exact membership and duplicate-freedom (`Nodup`). -/
theorem sortNatsAsc_preserves_mem_and_nodup (arr : Array Nat) (hnodup : arr.toList.Nodup) :
    (∀ y, y ∈ (sortNatsAsc arr).toList ↔ y ∈ arr.toList) ∧
    (sortNatsAsc arr).toList.Nodup := by
  unfold sortNatsAsc
  simp only [Id.run, pure, Bind.bind]
  rw [array_forIn_eq_toList arr]
  have hem : (Array.emptyWithCapacity arr.size : Array Nat).toList = [] := rfl
  have h := sortNatsAsc_loop_mem_nodup arr.toList (Array.emptyWithCapacity arr.size)
    (by rw [hem]; exact List.nodup_nil) hnodup (by intro x _ hm; rw [hem] at hm; cases hm)
  refine ⟨fun y => ?_, h.2⟩
  have hy := h.1 y
  rw [hem] at hy
  simpa using hy

-- ---- QuorumDriverState Inductive Invariant ----

/-- Inductive security invariant for `QuorumDriverState`:
1. All per-validator seen bitmaps match `committee.stakes.size`.
2. Every recorded valid signer index is strictly in bounds (`< committee.stakes.size`).
3. `validSigners` is strictly duplicate-free (`Nodup`).
4. `voteSeen[i] = true ↔ i ∈ validSigners` (no validator can ever be counted twice).
5. `validStake` equals the exact sum of distinct valid signers' stakes.
6. Any stored `cert` carries `≥ 6667` stake, matching `(epoch, txDigest)`, and pairwise-distinct
   in-bounds signer indices.
7. Any stored `certifiedEffects` carries `≥ 6667` stake and matching `(epoch, txDigest)`. -/
structure QuorumDriverInv (st : QuorumDriverState) : Prop where
  voteSeenSize : st.voteSeen.size = st.committee.stakes.size
  nonRetSeenSize : st.nonRetriableSeen.size = st.committee.stakes.size
  retSeenSize : st.retriableSeen.size = st.committee.stakes.size
  byzSeenSize : st.byzantineSeen.size = st.committee.stakes.size
  signersInBounds : ∀ i ∈ st.validSigners.toList, i < st.committee.stakes.size
  signersNodup : st.validSigners.toList.Nodup
  seenIffMem : ∀ i (hi : i < st.voteSeen.size), st.voteSeen[i] = true ↔ i ∈ st.validSigners.toList
  stakeExact : st.validStake = sumDriverStakeSat st.committee.stakes st.validSigners.toList
  certValid : ∀ c, st.cert = some c →
    c.totalStake ≥ quorumThreshold ∧
    c.epoch = st.epoch ∧
    c.txDigest = st.txDigest ∧
    (∀ i ∈ c.signerIndices.toList, i < st.committee.stakes.size) ∧
    c.signerIndices.toList.Nodup
  effCertValid : ∀ ce, st.certifiedEffects = some ce →
    ce.totalStake ≥ quorumThreshold ∧
    ce.epoch = st.epoch ∧
    ce.txDigest = st.txDigest

/-- `QuorumDriverState.init` satisfies `QuorumDriverInv`. -/
theorem quorumDriver_init_inv (c : Committee) (txBcs : ByteArray) :
    QuorumDriverInv (QuorumDriverState.init c txBcs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [QuorumDriverState.init]
  · simp [QuorumDriverState.init]
  · simp [QuorumDriverState.init]
  · simp [QuorumDriverState.init]
  · intro i hi; simp [QuorumDriverState.init] at hi
  · simp [QuorumDriverState.init]
  · intro i hi; simp [QuorumDriverState.init]
  · simp [QuorumDriverState.init, sumDriverStakeSat]
  · intro cert hcert; simp [QuorumDriverState.init] at hcert
  · intro ce hce; simp [QuorumDriverState.init] at hce

/-- `onErrorReply` NEVER modifies `validStake`, `validSigners`, `voteSeen`, `cert`, `certifiedEffects`,
`epoch`, `txDigest`, or `committee`. -/
theorem quorumDriver_onErrorReply_preserves_valid_votes (st : QuorumDriverState)
    (idx : Nat) (err : ValidatorError) :
    (onErrorReply st idx err).2.validStake = st.validStake ∧
    (onErrorReply st idx err).2.validSigners = st.validSigners ∧
    (onErrorReply st idx err).2.voteSeen = st.voteSeen ∧
    (onErrorReply st idx err).2.cert = st.cert ∧
    (onErrorReply st idx err).2.certifiedEffects = st.certifiedEffects ∧
    (onErrorReply st idx err).2.epoch = st.epoch ∧
    (onErrorReply st idx err).2.txDigest = st.txDigest ∧
    (onErrorReply st idx err).2.committee = st.committee := by
  unfold onErrorReply
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only
    cases err.classify with
    | nonRetriable =>
      dsimp only
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | retriable =>
      dsimp only
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | byzantine =>
      dsimp only
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `onErrorReply` unconditionally preserves `QuorumDriverInv`. -/
theorem quorumDriver_onErrorReply_preserves_inv (st : QuorumDriverState)
    (idx : Nat) (err : ValidatorError) (hinv : QuorumDriverInv st) :
    QuorumDriverInv (onErrorReply st idx err).2 := by
  unfold onErrorReply
  split
  · exact hinv
  · dsimp only
    cases err.classify with
    | nonRetriable =>
      dsimp only
      split
      · exact hinv
      · split <;> exact ⟨hinv.voteSeenSize, by rw [Array.size_set!, hinv.nonRetSeenSize],
          hinv.retSeenSize, hinv.byzSeenSize, hinv.signersInBounds, hinv.signersNodup,
          hinv.seenIffMem, hinv.stakeExact, hinv.certValid, hinv.effCertValid⟩
    | retriable =>
      dsimp only
      split
      · exact hinv
      · exact ⟨hinv.voteSeenSize, hinv.nonRetSeenSize, by rw [Array.size_set!, hinv.retSeenSize],
          hinv.byzSeenSize, hinv.signersInBounds, hinv.signersNodup,
          hinv.seenIffMem, hinv.stakeExact, hinv.certValid, hinv.effCertValid⟩
    | byzantine =>
      dsimp only
      split
      · exact hinv
      · exact ⟨hinv.voteSeenSize, hinv.nonRetSeenSize, hinv.retSeenSize,
          by rw [Array.size_set!, hinv.byzSeenSize], hinv.signersInBounds, hinv.signersNodup,
          hinv.seenIffMem, hinv.stakeExact, hinv.certValid, hinv.effCertValid⟩

/-- **Early-Abort Trigger Soundness**: when a distinct non-retriable validator error pushes
`nonRetriableStake ≥ 3334` (`validityThreshold`), `onErrorReply` immediately aborts with
`.abortedNonRetriable` and sets `aborted = true`. -/
theorem quorumDriver_early_abort_at_validity_threshold (st : QuorumDriverState)
    (idx : Nat) (err : ValidatorError)
    (hbound : idx < st.committee.stakes.size)
    (hseenBound : idx < st.nonRetriableSeen.size)
    (hnotSeen : st.nonRetriableSeen[idx]'hseenBound = false)
    (hcls : err.classify = .nonRetriable)
    (hthresh : satAdd64 st.nonRetriableStake st.committee.stakes[idx]! ≥ validityThreshold) :
    let (res, st') := onErrorReply st idx err
    st'.aborted = true ∧
    st'.nonRetriableStake ≥ validityThreshold ∧
    res = .abortedNonRetriable st'.nonRetriableStake st'.errors := by
  unfold onErrorReply
  have hnotGe1 : ¬ (idx ≥ st.committee.stakes.size) := by omega
  have hnotGe2 : ¬ (idx ≥ st.nonRetriableSeen.size) := by omega
  have hseenBang : st.nonRetriableSeen[idx]! = false := by
    rw [show st.nonRetriableSeen[idx]! = st.nonRetriableSeen[idx]'hseenBound by simp [getElem!_pos, hseenBound]]
    exact hnotSeen
  simp [hnotGe1, hcls, hnotGe2, hseenBang, hthresh]

/-- **Quorum Driver Inductive Soundness**: EVERY call to `onVoteReply` preserves `QuorumDriverInv`
(distinct in-bounds signers, exact non-double-counted stake, certified `≥ 6667` quorum). -/
theorem quorumDriver_onVoteReply_preserves_inv (st : QuorumDriverState) (vote : TxVote)
    (verifySig : Bool) (hinv : QuorumDriverInv st) :
    QuorumDriverInv (onVoteReply st vote verifySig).2 := by
  unfold onVoteReply
  split; · exact hinv
  split; · exact hinv
  split; · exact hinv
  rename_i _ _ hnotOob
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hnotOob
  have hltSt : vote.validatorIndex < st.committee.stakes.size := hnotOob.1
  have hltSeen : vote.validatorIndex < st.voteSeen.size := hnotOob.2
  split; · exact hinv
  rename_i hnotSeen
  have hseenFalse : st.voteSeen[vote.validatorIndex]'hltSeen = false := by
    have h1 : st.voteSeen[vote.validatorIndex]! = st.voteSeen[vote.validatorIndex]'hltSeen := by
      simp [getElem!_pos, hltSeen]
    rw [h1] at hnotSeen
    exact Bool.eq_false_iff.mpr hnotSeen
  have hnotMem : vote.validatorIndex ∉ st.validSigners.toList := by
    intro hmem
    have ht := (hinv.seenIffMem vote.validatorIndex hltSeen).mpr hmem
    rw [hseenFalse] at ht; cases ht
  dsimp only
  by_cases hst0 : (st.committee.stakes[vote.validatorIndex]! == 0) = true
  · simp [hst0]; exact hinv
  · have hfst0 : (st.committee.stakes[vote.validatorIndex]! == 0) = false := Bool.eq_false_iff.mpr hst0
    simp only [hfst0, Bool.false_eq_true, ↓reduceIte]
    by_cases hsig : (verifySig && !verifyTxVote st.committee st.txDataBcs vote) = true
    · simp only [hsig, ↓reduceIte]
      exact quorumDriver_onErrorReply_preserves_inv st vote.validatorIndex .malformedBlsSignature hinv
    · have hfsig : (verifySig && !verifyTxVote st.committee st.txDataBcs vote) = false := Bool.eq_false_iff.mpr hsig
      simp only [hfsig, Bool.false_eq_true, ↓reduceIte]
      have hnewInBounds : ∀ i ∈ (st.validSigners.push vote.validatorIndex).toList,
          i < st.committee.stakes.size := by
        intro i hi
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hi
        rcases hi with hOld | rfl
        · exact hinv.signersInBounds i hOld
        · exact hltSt
      have hnewNodup : (st.validSigners.push vote.validatorIndex).toList.Nodup := by
        rw [Array.toList_push]
        exact List.nodup_append.mpr ⟨hinv.signersNodup, by simp, fun a ha b hb hab => by
          simp at hb; subst hb; subst hab; exact hnotMem ha⟩
      have hnewSeenIff : ∀ i (hi : i < (st.voteSeen.set! vote.validatorIndex true).size),
          (st.voteSeen.set! vote.validatorIndex true)[i] = true ↔
          i ∈ (st.validSigners.push vote.validatorIndex).toList := by
        intro i hi
        have hiOld : i < st.voteSeen.size := by rw [Array.size_set!] at hi; exact hi
        simp only [Array.toList_push, List.mem_append, List.mem_singleton]
        by_cases heq : i = vote.validatorIndex
        · subst heq
          have hset : (st.voteSeen.set! vote.validatorIndex true)[vote.validatorIndex]'hi = true := by
            simp [Array.set!, Array.setIfInBounds, hltSeen]
          rw [hset]; simp
        · have hset : (st.voteSeen.set! vote.validatorIndex true)[i]'hi = st.voteSeen[i]'hiOld := by
            simp only [Array.set!, Array.setIfInBounds, hltSeen, ↓reduceDIte]
            exact Array.getElem_set_ne hltSeen hiOld (Ne.symm heq)
          rw [hset]
          constructor
          · intro ht; exact Or.inl ((hinv.seenIffMem i hiOld).mp ht)
          · rintro (hOld | rfl)
            · exact (hinv.seenIffMem i hiOld).mpr hOld
            · exact absurd rfl heq
      have hnewStake : satAdd64 st.validStake st.committee.stakes[vote.validatorIndex]! =
          sumDriverStakeSat st.committee.stakes (st.validSigners.push vote.validatorIndex).toList := by
        rw [hinv.stakeExact]
        unfold sumDriverStakeSat
        rw [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hq : satAdd64 st.validStake st.committee.stakes[vote.validatorIndex]! ≥ quorumThreshold
      · simp only [hq, ↓reduceIte]
        cases hagg : blsAggregateSigs (st.validSigs.push vote.signature) with
        | none =>
          refine ⟨by rw [Array.size_set!, hinv.voteSeenSize], hinv.nonRetSeenSize, hinv.retSeenSize,
            hinv.byzSeenSize, hnewInBounds, hnewNodup, hnewSeenIff, hnewStake, hinv.certValid, hinv.effCertValid⟩
        | some aggSig =>
          have ⟨hsortMem, hsortNodup⟩ := sortNatsAsc_preserves_mem_and_nodup
            (st.validSigners.push vote.validatorIndex) hnewNodup
          refine ⟨by rw [Array.size_set!, hinv.voteSeenSize], hinv.nonRetSeenSize, hinv.retSeenSize,
            hinv.byzSeenSize, hnewInBounds, hnewNodup, hnewSeenIff, hnewStake, ?_, hinv.effCertValid⟩
          intro c hc
          injection hc with hceq
          subst hceq
          refine ⟨hq, rfl, rfl, fun i hi => hnewInBounds i ((hsortMem i).mp hi), hsortNodup⟩
      · simp only [hq, ↓reduceIte]
        refine ⟨by rw [Array.size_set!, hinv.voteSeenSize], hinv.nonRetSeenSize, hinv.retSeenSize,
          hinv.byzSeenSize, hnewInBounds, hnewNodup, hnewSeenIff, hnewStake, hinv.certValid, hinv.effCertValid⟩

/-- **Strict Duplicate Validator Vote Rejection**: under `QuorumDriverInv`, any validator
already in `st.validSigners` is strictly ignored — `validStake`, `validSigners`, and `voteSeen`
are completely unchanged (zero double-counting!). -/
theorem quorumDriver_duplicate_vote_no_double_count (st : QuorumDriverState) (vote : TxVote)
    (verifySig : Bool) (hinv : QuorumDriverInv st)
    (hmem : vote.validatorIndex ∈ st.validSigners.toList) :
    onVoteReply st vote verifySig = (evaluateStatus st, st) := by
  have hltSt : vote.validatorIndex < st.committee.stakes.size := hinv.signersInBounds _ hmem
  have hltSeen : vote.validatorIndex < st.voteSeen.size := by rw [hinv.voteSeenSize]; exact hltSt
  have hseenTrue : st.voteSeen[vote.validatorIndex]'hltSeen = true :=
    (hinv.seenIffMem vote.validatorIndex hltSeen).mpr hmem
  have hseenBang : st.voteSeen[vote.validatorIndex]! = true := by
    rw [show st.voteSeen[vote.validatorIndex]! = st.voteSeen[vote.validatorIndex]'hltSeen by simp [getElem!_pos, hltSeen]]
    exact hseenTrue
  unfold onVoteReply
  by_cases hep : (vote.epoch != st.epoch) = true
  · simp [hep]
  · simp only [hep, Bool.false_eq_true, ↓reduceIte]
    by_cases hdig : (vote.txDigest != st.txDigest) = true
    · simp [hdig]
    · simp only [hdig, Bool.false_eq_true, ↓reduceIte]
      have hnotGe1 : ¬ (vote.validatorIndex ≥ st.committee.stakes.size) := by omega
      have hnotGe2 : ¬ (vote.validatorIndex ≥ st.voteSeen.size) := by omega
      simp [hnotGe1, hnotGe2, hseenBang]

/-- **Byzantine Invalid Signature Isolation**: when `verifySig = true` and `verifyTxVote` fails,
`onVoteReply` NEVER increments `validStake` and leaves `validSigners` and `voteSeen` untouched! -/
theorem quorumDriver_byzantine_sig_never_contributes_validStake (st : QuorumDriverState)
    (vote : TxVote) (hbad : verifyTxVote st.committee st.txDataBcs vote = false) :
    (onVoteReply st vote true).2.validStake = st.validStake ∧
    (onVoteReply st vote true).2.validSigners = st.validSigners ∧
    (onVoteReply st vote true).2.voteSeen = st.voteSeen := by
  unfold onVoteReply
  split; · exact ⟨rfl, rfl, rfl⟩
  split; · exact ⟨rfl, rfl, rfl⟩
  split; · exact ⟨rfl, rfl, rfl⟩
  split; · exact ⟨rfl, rfl, rfl⟩
  dsimp only
  split; · exact ⟨rfl, rfl, rfl⟩
  have hcond : (true && !verifyTxVote st.committee st.txDataBcs vote) = true := by
    rw [hbad]; rfl
  simp only [hcond, ↓reduceIte]
  have h := quorumDriver_onErrorReply_preserves_valid_votes st vote.validatorIndex .malformedBlsSignature
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem evaluateStatus_certified_implies_some (s : QuorumDriverState) (cert : TxCertResult)
    (hev : evaluateStatus s = .certified cert) : s.cert = some cert := by
  unfold evaluateStatus at hev
  cases hce : s.certifiedEffects with
  | some _ => rw [hce] at hev; cases hev
  | none =>
    rw [hce] at hev; dsimp only at hev
    cases hc : s.cert with
    | some c =>
      rw [hc] at hev; injection hev with heq; subst heq; rfl
    | none =>
      rw [hc] at hev; dsimp only at hev
      split at hev; · cases hev
      split at hev
      · split at hev <;> cases hev
      · cases hev

private theorem evaluateStatus_effects_implies_some (s : QuorumDriverState) (ce : CertifiedEffectsResult)
    (hev : evaluateStatus s = .effectsCertified ce) : s.certifiedEffects = some ce := by
  unfold evaluateStatus at hev
  cases hce : s.certifiedEffects with
  | some c => rw [hce] at hev; injection hev with heq; subst heq; rfl
  | none =>
    rw [hce] at hev; dsimp only at hev
    cases hc : s.cert with
    | some _ => rw [hc] at hev; cases hev
    | none =>
      rw [hc] at hev; dsimp only at hev
      split at hev; · cases hev
      split at hev
      · split at hev <;> cases hev
      · cases hev

private theorem onVoteReply_preserves_meta (st : QuorumDriverState) (vote : TxVote) (verifySig : Bool) :
    (onVoteReply st vote verifySig).2.epoch = st.epoch ∧
    (onVoteReply st vote verifySig).2.txDigest = st.txDigest ∧
    (onVoteReply st vote verifySig).2.committee = st.committee := by
  unfold onVoteReply
  split; · exact ⟨rfl, rfl, rfl⟩
  split; · exact ⟨rfl, rfl, rfl⟩
  split; · exact ⟨rfl, rfl, rfl⟩
  split; · exact ⟨rfl, rfl, rfl⟩
  dsimp only
  split; · exact ⟨rfl, rfl, rfl⟩
  split
  · have h := quorumDriver_onErrorReply_preserves_valid_votes st vote.validatorIndex .malformedBlsSignature
    exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · split
    · cases blsAggregateSigs (st.validSigs.push vote.signature) <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

private theorem onErrorReply_byzantine_certified_sets_cert (st : QuorumDriverState)
    (idx : Nat) (err : ValidatorError) (cert : TxCertResult)
    (hcls : err.classify = .byzantine)
    (hcert : (onErrorReply st idx err).1 = .certified cert) :
    (onErrorReply st idx err).2.cert = some cert := by
  unfold onErrorReply at hcert ⊢
  by_cases hoob : idx ≥ st.committee.stakes.size
  · simp only [hoob, ↓reduceIte] at hcert ⊢
    exact evaluateStatus_certified_implies_some st cert hcert
  · simp only [hoob, ↓reduceIte, hcls] at hcert ⊢
    by_cases hseen : (decide (idx ≥ st.byzantineSeen.size) || st.byzantineSeen[idx]!) = true
    · simp only [hseen, ↓reduceIte] at hcert ⊢
      exact evaluateStatus_certified_implies_some st cert hcert
    · simp only [hseen] at hcert ⊢
      exact evaluateStatus_certified_implies_some _ cert hcert

private theorem onVoteReply_certified_sets_cert (st : QuorumDriverState) (vote : TxVote)
    (verifySig : Bool) (cert : TxCertResult)
    (hcert : (onVoteReply st vote verifySig).1 = .certified cert) :
    (onVoteReply st vote verifySig).2.cert = some cert := by
  unfold onVoteReply at hcert ⊢
  by_cases h1 : (vote.epoch != st.epoch) = true
  · simp only [h1, ↓reduceIte] at hcert ⊢
    exact evaluateStatus_certified_implies_some st cert hcert
  · simp only [h1] at hcert ⊢
    by_cases h2 : (vote.txDigest != st.txDigest) = true
    · simp only [h2, ↓reduceIte] at hcert ⊢
      exact evaluateStatus_certified_implies_some st cert hcert
    · simp only [h2] at hcert ⊢
      by_cases h3 : (decide (vote.validatorIndex ≥ st.committee.stakes.size) ||
                     decide (vote.validatorIndex ≥ st.voteSeen.size)) = true
      · simp only [h3, ↓reduceIte] at hcert ⊢
        exact evaluateStatus_certified_implies_some st cert hcert
      · simp only [h3] at hcert ⊢
        by_cases h4 : st.voteSeen[vote.validatorIndex]! = true
        · simp only [h4, ↓reduceIte] at hcert ⊢
          exact evaluateStatus_certified_implies_some st cert hcert
        · simp only [h4] at hcert ⊢
          by_cases h5 : (st.committee.stakes[vote.validatorIndex]! == 0) = true
          · simp only [h5, ↓reduceIte] at hcert ⊢
            exact evaluateStatus_certified_implies_some st cert hcert
          · simp only [h5] at hcert ⊢
            by_cases h6 : (verifySig && !verifyTxVote st.committee st.txDataBcs vote) = true
            · simp only [h6, ↓reduceIte] at hcert ⊢
              exact onErrorReply_byzantine_certified_sets_cert st vote.validatorIndex
                .malformedBlsSignature cert rfl hcert
            · simp only [h6] at hcert ⊢
              by_cases hq : satAdd64 st.validStake st.committee.stakes[vote.validatorIndex]! ≥ quorumThreshold
              · simp only [hq, ↓reduceIte] at hcert ⊢
                cases hagg : blsAggregateSigs (st.validSigs.push vote.signature) with
                | none =>
                  rw [hagg] at hcert; dsimp only at hcert
                  exact evaluateStatus_certified_implies_some _ cert hcert
                | some aggSig =>
                  rw [hagg] at hcert; dsimp only at hcert
                  injection hcert with hceq; subst hceq; rfl
              · simp only [hq, ↓reduceIte] at hcert ⊢
                exact evaluateStatus_certified_implies_some _ cert hcert

/-- **Certified Result Quorum & Distinctness Theorem**: under `QuorumDriverInv`, whenever
`onVoteReply` produces `.certified cert`, `cert.totalStake ≥ 6667`, `cert.epoch = st.epoch`,
`cert.txDigest = st.txDigest`, and EVERY signer index in `cert.signerIndices` is strictly
in bounds and pairwise distinct (`Nodup`)! -/
theorem quorumDriver_certified_implies_quorum_and_distinct (st : QuorumDriverState)
    (vote : TxVote) (verifySig : Bool) (cert : TxCertResult)
    (hinv : QuorumDriverInv st)
    (hcert : (onVoteReply st vote verifySig).1 = .certified cert) :
    cert.totalStake ≥ quorumThreshold ∧
    cert.epoch = st.epoch ∧
    cert.txDigest = st.txDigest ∧
    (∀ i ∈ cert.signerIndices.toList, i < st.committee.stakes.size) ∧
    cert.signerIndices.toList.Nodup := by
  have hinv' := quorumDriver_onVoteReply_preserves_inv st vote verifySig hinv
  have hsome := onVoteReply_certified_sets_cert st vote verifySig cert hcert
  have hmeta := onVoteReply_preserves_meta st vote verifySig
  have hv := hinv'.certValid cert hsome
  rw [hmeta.1, hmeta.2.1, hmeta.2.2] at hv
  exact hv

/-- **Byzantine Effects Signature Isolation**: an invalid effects BLS signature or mismatched
effects digest NEVER modifies `effectsBuckets`. -/
theorem quorumDriver_byzantine_effects_never_modifies_buckets (st : QuorumDriverState)
    (idx : Nat) (ep : UInt64) (txDig effDig effBcs sig : ByteArray)
    (hbad : verifyEffectsVote st.committee idx ep effDig effBcs sig = false) :
    (onEffectsReply st idx ep txDig effDig effBcs sig true).2.effectsBuckets = st.effectsBuckets := by
  unfold onEffectsReply
  split; · rfl
  split; · rfl
  dsimp only
  split; · rfl
  have hcond : (true && !verifyEffectsVote st.committee idx ep effDig effBcs sig) = true := by
    rw [hbad]; rfl
  simp only [hcond, ↓reduceIte]
  unfold onErrorReply
  by_cases hoob : idx ≥ st.committee.stakes.size
  · simp [hoob]
  · simp only [hoob, ↓reduceIte, ValidatorError.classify]
    by_cases hseen : (decide (idx ≥ st.byzantineSeen.size) || st.byzantineSeen[idx]!) = true
    · simp [hseen]
    · simp [hseen]

private theorem onErrorReply_byzantine_effects_implies_st_eff (st : QuorumDriverState)
    (idx : Nat) (err : ValidatorError) (ce : CertifiedEffectsResult)
    (hcls : err.classify = .byzantine)
    (hce : (onErrorReply st idx err).1 = .effectsCertified ce) :
    st.certifiedEffects = some ce := by
  unfold onErrorReply at hce
  by_cases hoob : idx ≥ st.committee.stakes.size
  · simp only [hoob, ↓reduceIte] at hce
    exact evaluateStatus_effects_implies_some st ce hce
  · simp only [hoob, ↓reduceIte, hcls] at hce
    by_cases hseen : (decide (idx ≥ st.byzantineSeen.size) || st.byzantineSeen[idx]!) = true
    · simp only [hseen, ↓reduceIte] at hce
      exact evaluateStatus_effects_implies_some st ce hce
    · have hseenf : (decide (idx ≥ st.byzantineSeen.size) || st.byzantineSeen[idx]!) = false :=
        Bool.eq_false_iff.mpr hseen
      simp only [hseenf, Bool.false_eq_true, ↓reduceIte] at hce
      have h := evaluateStatus_effects_implies_some _ ce hce
      exact h

/-- **Effects Quorum Soundness**: whenever `onEffectsReply` produces `.effectsCertified ce`
(under `QuorumDriverInv`), `ce.totalStake ≥ 6667`, `ce.epoch = st.epoch`, and `ce.txDigest = st.txDigest`. -/
theorem quorumDriver_effectsCertified_implies_quorum (st : QuorumDriverState)
    (idx : Nat) (ep : UInt64) (txDig effDig effBcs sig : ByteArray) (verifySig : Bool)
    (ce : CertifiedEffectsResult) (hinv : QuorumDriverInv st)
    (hce : (onEffectsReply st idx ep txDig effDig effBcs sig verifySig).1 = .effectsCertified ce) :
    ce.totalStake ≥ quorumThreshold ∧ ce.epoch = st.epoch ∧ ce.txDigest = st.txDigest := by
  unfold onEffectsReply at hce
  split at hce; · exact hinv.effCertValid ce (evaluateStatus_effects_implies_some st ce hce)
  split at hce; · exact hinv.effCertValid ce (evaluateStatus_effects_implies_some st ce hce)
  dsimp only at hce
  split at hce; · exact hinv.effCertValid ce (evaluateStatus_effects_implies_some st ce hce)
  split at hce
  · exact hinv.effCertValid ce (onErrorReply_byzantine_effects_implies_st_eff st idx .forgedEffectsDigest ce rfl hce)
  · simp only [Id.run, pure, Bind.bind] at hce
    cases hfound : (forIn (m := Id) [0:st.effectsBuckets.size] (none : Option Nat) fun i foundIdx =>
        if (st.effectsBuckets[i]!.effectsDigest == effDig) = true then
          ForInStep.done (some i)
        else ForInStep.yield foundIdx) with
    | some bi =>
      rw [hfound] at hce; dsimp only at hce
      split at hce
      · exact hinv.effCertValid ce (evaluateStatus_effects_implies_some st ce hce)
      · split at hce
        · rename_i _ hq
          cases hagg : blsAggregateSigs (st.effectsBuckets[bi]!.sigs.push sig) with
          | none =>
            rw [hagg] at hce; dsimp only at hce
            exact hinv.effCertValid ce (evaluateStatus_effects_implies_some _ ce hce)
          | some aggSig =>
            rw [hagg] at hce; dsimp only at hce
            injection hce with hceq; subst hceq
            exact ⟨hq, rfl, rfl⟩
        · exact hinv.effCertValid ce (evaluateStatus_effects_implies_some _ ce hce)
    | none =>
      rw [hfound] at hce; dsimp only at hce
      split at hce
      · rename_i hq
        cases hagg : blsAggregateSigs #[sig] with
        | none =>
          rw [hagg] at hce; dsimp only at hce
          exact hinv.effCertValid ce (evaluateStatus_effects_implies_some _ ce hce)
        | some aggSig =>
          rw [hagg] at hce; dsimp only at hce
          injection hce with hceq; subst hceq
          exact ⟨hq, rfl, rfl⟩
      · exact hinv.effCertValid ce (evaluateStatus_effects_implies_some _ ce hce)

-- ============================================================================
-- Section 4: Automatic Gas-Coin Selection Soundness (`Sui.RpcExec`)
-- ============================================================================

/-- Exact saturating `UInt64` sum of selected coin balances. -/
def sumCoinsSat (coins : List OwnedGasCoin) : UInt64 :=
  coins.foldl (fun acc c => satAdd64 acc c.balance) 0

/-- Exact mathematical `Nat` sum of selected coin balances (unbounded, overflow-free). -/
def sumCoinsNat (coins : List OwnedGasCoin) : Nat :=
  coins.foldl (fun acc c => acc + c.balance.toNat) 0

private theorem foldl_sat_le_nat (coins : List OwnedGasCoin) (sU : UInt64) (sN : Nat)
    (h : sU.toNat ≤ sN) :
    (coins.foldl (fun acc c => satAdd64 acc c.balance) sU).toNat ≤
    coins.foldl (fun acc c => acc + c.balance.toNat) sN := by
  induction coins generalizing sU sN with
  | nil => exact h
  | cons c rest ih =>
    simp only [List.foldl_cons]
    apply ih
    have hstep := satAdd64_toNat_le_add sU c.balance
    omega

/-- The saturating `UInt64` coin sum is always `≤` the exact mathematical `Nat` sum. -/
theorem sumCoinsSat_toNat_le_sumCoinsNat (coins : List OwnedGasCoin) :
    (sumCoinsSat coins).toNat ≤ sumCoinsNat coins :=
  foldl_sat_le_nat coins 0 0 (Nat.le_refl 0)

-- ---- Membership preservation of `insertCoinSorted` and `sortCoinsDesc` ----

private theorem insertCoinSorted_loop_mem (c : OwnedGasCoin) (xs : List OwnedGasCoin)
    (out : Array OwnedGasCoin) (ins : Bool) :
    ∀ y ∈ (forIn (m := Id) xs (out, ins) fun x st =>
      if (!st.2 && coinPrefersBefore c x) = true then
        ForInStep.yield ((st.1.push c).push x, true)
      else
        ForInStep.yield (st.1.push x, st.2)).1.toList,
    y = c ∨ y ∈ out.toList ∨ y ∈ xs := by
  induction xs generalizing out ins with
  | nil =>
    intro y hy
    exact Or.inr (Or.inl hy)
  | cons a rest ih =>
    intro y hy
    rw [List.forIn_cons] at hy
    by_cases hcond : (!ins && coinPrefersBefore c a) = true
    · simp only [hcond, ↓reduceIte, Bind.bind] at hy
      have hrec := ih ((out.push c).push a) true y hy
      simp only [Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrec ⊢
      rcases hrec with rfl | ((ho | rfl) | rfl) | hr
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ho)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hr))
    · have hcondf : (!ins && coinPrefersBefore c a) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcondf, Bool.false_eq_true, ↓reduceIte, Bind.bind] at hy
      have hrec := ih (out.push a) ins y hy
      simp only [Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrec ⊢
      rcases hrec with rfl | (ho | rfl) | hr
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hr))

theorem insertCoinSorted_mem (arr : Array OwnedGasCoin) (c y : OwnedGasCoin)
    (hy : y ∈ (insertCoinSorted arr c).toList) :
    y = c ∨ y ∈ arr.toList := by
  unfold insertCoinSorted at hy
  simp only [Id.run, pure, Bind.bind] at hy
  rw [array_forIn_eq_toList arr] at hy
  have hem : (Array.emptyWithCapacity (arr.size + 1) : Array OwnedGasCoin).toList = [] := rfl
  have hloop := insertCoinSorted_loop_mem c arr.toList (Array.emptyWithCapacity (arr.size + 1)) false
  split at hy
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hres | rfl
    · rcases hloop y hres with rfl | ho | ha
      · exact Or.inl rfl
      · rw [hem] at ho; cases ho
      · exact Or.inr ha
    · exact Or.inl rfl
  · rcases hloop y hy with rfl | ho | ha
    · exact Or.inl rfl
    · rw [hem] at ho; cases ho
    · exact Or.inr ha

private theorem sortCoinsDesc_loop_mem (xs : List OwnedGasCoin) (acc : Array OwnedGasCoin) :
    ∀ y ∈ (forIn (m := Id) xs acc fun c out =>
      ForInStep.yield (insertCoinSorted out c)).toList,
      y ∈ acc.toList ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil =>
    intro y hy
    exact Or.inl hy
  | cons a rest ih =>
    intro y hy
    rw [List.forIn_cons] at hy
    simp only [Bind.bind] at hy
    rcases ih (insertCoinSorted acc a) y hy with h1 | h2
    · rcases insertCoinSorted_mem acc a y h1 with rfl | hacc
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl hacc
    · exact Or.inr (List.mem_cons_of_mem a h2)

/-- Every coin returned by `sortCoinsDesc` originates from the input array `arr`. -/
theorem sortCoinsDesc_mem (arr : Array OwnedGasCoin) (y : OwnedGasCoin)
    (hy : y ∈ (sortCoinsDesc arr).toList) : y ∈ arr.toList := by
  unfold sortCoinsDesc at hy
  simp only [Id.run, pure, Bind.bind] at hy
  rw [array_forIn_eq_toList arr] at hy
  have hem : (Array.emptyWithCapacity arr.size : Array OwnedGasCoin).toList = [] := rfl
  rcases sortCoinsDesc_loop_mem arr.toList (Array.emptyWithCapacity arr.size) y hy with he | ha
  · rw [hem] at he; cases he
  · exact ha

-- ---- Inductive Loop Invariant for `selectGasCoins` ----

private structure SelectLoopInv (sender : ByteArray) (src : Array OwnedGasCoin)
    (excludedIds : Array ByteArray) (cap : Nat)
    (selected : Array OwnedGasCoin) (total : UInt64) : Prop where
  sizeLeCap : selected.size ≤ cap
  fromSource : ∀ c ∈ selected.toList, c ∈ src.toList
  ownedBySender : ∀ c ∈ selected.toList, c.owner = sender
  disjointExcluded : ∀ c ∈ selected.toList, c.objectId ∉ excludedIds.toList
  positiveBal : ∀ c ∈ selected.toList, c.balance > 0
  idsNodup : (selected.toList.map (·.objectId)).Nodup
  totalExact : total = sumCoinsSat selected.toList

private theorem selectGasCoins_loop_preserves (sender : ByteArray) (src : Array OwnedGasCoin)
    (excludedIds : Array ByteArray) (gasBudget : UInt64) (cap : Nat)
    (cs : List OwnedGasCoin) (hcsSrc : ∀ c ∈ cs, c ∈ src.toList)
    (selected : Array OwnedGasCoin) (seenElig : Array ByteArray)
    (total eligTotal : UInt64) (eligCount : Nat)
    (hinv : SelectLoopInv sender src excludedIds cap selected total) :
    let res := forIn (m := Id) cs (selected, seenElig, total, eligTotal, eligCount) fun c st =>
      if (c.owner == sender && decide (c.balance > 0) && !(containsId excludedIds c.objectId) &&
         !(containsId st.2.1 c.objectId)) = true then
        let seen' := st.2.1.push c.objectId
        let ec' := st.2.2.2.2 + 1
        let et' := satAdd64 st.2.2.2.1 c.balance
        if (decide (st.2.2.1 < gasBudget) && decide (st.1.size < cap) &&
            !(containsCoinId st.1 c.objectId)) = true then
          ForInStep.yield (st.1.push c, seen', satAdd64 st.2.2.1 c.balance, et', ec')
        else
          ForInStep.yield (st.1, seen', st.2.2.1, et', ec')
      else
        ForInStep.yield st
    SelectLoopInv sender src excludedIds cap res.1 res.2.2.1 := by
  induction cs generalizing selected seenElig total eligTotal eligCount with
  | nil => exact hinv
  | cons c rest ih =>
    dsimp only
    rw [List.forIn_cons]
    have hcSrc : c ∈ src.toList := hcsSrc c (List.mem_cons_self ..)
    have hrestSrc : ∀ x ∈ rest, x ∈ src.toList := fun x hx => hcsSrc x (List.mem_cons_of_mem c hx)
    by_cases hcond1 : (c.owner == sender && decide (c.balance > 0) &&
        !(containsId excludedIds c.objectId) && !(containsId seenElig c.objectId)) = true
    · simp only [hcond1, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond1
      have hown : c.owner = sender := hcond1.1.1.1
      have hpos : c.balance > 0 := hcond1.1.1.2
      have hnotExcl : c.objectId ∉ excludedIds.toList := fun hm => by
        have ht := (containsId_iff_mem excludedIds c.objectId).mpr hm
        rw [hcond1.1.2] at ht; cases ht
      by_cases hcond2 : (decide (total < gasBudget) && decide (selected.size < cap) &&
          !(containsCoinId selected c.objectId)) = true
      · simp only [hcond2, ↓reduceIte, Bind.bind]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond2
        have hszLt : selected.size < cap := hcond2.1.2
        have hnotDup : c.objectId ∉ selected.toList.map (·.objectId) := fun hm => by
          have ht := (containsCoinId_iff_mem selected c.objectId).mpr hm
          rw [hcond2.2] at ht; cases ht
        apply ih hrestSrc
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Array.size_push]; omega
        · intro x hx
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with ho | rfl
          · exact hinv.fromSource x ho
          · exact hcSrc
        · intro x hx
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with ho | rfl
          · exact hinv.ownedBySender x ho
          · exact hown
        · intro x hx
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with ho | rfl
          · exact hinv.disjointExcluded x ho
          · exact hnotExcl
        · intro x hx
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with ho | rfl
          · exact hinv.positiveBal x ho
          · exact hpos
        · rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
          exact List.nodup_append.mpr ⟨hinv.idsNodup, by simp, fun a ha b hb hab => by
            simp at hb; subst hb; subst hab; exact hnotDup ha⟩
        · rw [hinv.totalExact]
          unfold sumCoinsSat
          rw [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
      · have hcond2f : (decide (total < gasBudget) && decide (selected.size < cap) &&
            !(containsCoinId selected c.objectId)) = false := Bool.eq_false_iff.mpr hcond2
        simp only [hcond2f, Bool.false_eq_true, ↓reduceIte, Bind.bind]
        exact ih hrestSrc selected (seenElig.push c.objectId) total (satAdd64 eligTotal c.balance)
          (eligCount + 1) hinv
    · have hcond1f : (c.owner == sender && decide (c.balance > 0) &&
          !(containsId excludedIds c.objectId) && !(containsId seenElig c.objectId)) = false :=
        Bool.eq_false_iff.mpr hcond1
      simp only [hcond1f, Bool.false_eq_true, ↓reduceIte, Bind.bind]
      exact ih hrestSrc selected seenElig total eligTotal eligCount hinv

/-- **Gas-Coin Selection Complete Soundness Theorem**:
Whenever `selectGasCoins sender ownedCoins excludedIds gasBudget maxGasPaymentObjects = .ok sel`,
ALL TEN protocol safety invariants hold simultaneously:
1. `sel.coins.size ≤ maxGasPaymentObjects`
2. `sel.coins.size ≤ 256` (`maxGasPaymentObjectsHardCap`)
3. every selected coin originates from `ownedCoins`
4. every selected coin belongs to `sender` (`c.owner = sender`)
5. every selected coin is disjoint from `excludedIds`
6. every selected coin has strictly positive balance
7. no coin ID is ever selected twice (`Nodup`)
8. `sel.totalBalance = sumCoinsSat sel.coins.toList`
9. `sel.totalBalance ≥ gasBudget`
10. exact unbounded mathematical sum `sumCoinsNat sel.coins.toList ≥ gasBudget.toNat`! -/
theorem selectGasCoins_sound (sender : ByteArray) (ownedCoins : Array OwnedGasCoin)
    (excludedIds : Array ByteArray) (gasBudget : UInt64) (maxGasPaymentObjects : Nat)
    (sel : GasSelection)
    (hok : selectGasCoins sender ownedCoins excludedIds gasBudget maxGasPaymentObjects = .ok sel) :
    sel.coins.size ≤ maxGasPaymentObjects ∧
    sel.coins.size ≤ maxGasPaymentObjectsHardCap ∧
    (∀ c ∈ sel.coins.toList, c ∈ ownedCoins.toList) ∧
    (∀ c ∈ sel.coins.toList, c.owner = sender) ∧
    (∀ c ∈ sel.coins.toList, c.objectId ∉ excludedIds.toList) ∧
    (∀ c ∈ sel.coins.toList, c.balance > 0) ∧
    (sel.coins.toList.map (·.objectId)).Nodup ∧
    sel.totalBalance = sumCoinsSat sel.coins.toList ∧
    sel.totalBalance ≥ gasBudget ∧
    sumCoinsNat sel.coins.toList ≥ gasBudget.toNat := by
  unfold selectGasCoins at hok
  simp only [Id.run, pure, Bind.bind] at hok
  have hcapLeMax : (if maxGasPaymentObjects < maxGasPaymentObjectsHardCap
      then maxGasPaymentObjects else maxGasPaymentObjectsHardCap) ≤ maxGasPaymentObjects := by
    split <;> omega
  have hcapLeHard : (if maxGasPaymentObjects < maxGasPaymentObjectsHardCap
      then maxGasPaymentObjects else maxGasPaymentObjectsHardCap) ≤ maxGasPaymentObjectsHardCap := by
    split <;> omega
  by_cases hgb0 : (gasBudget == 0) = true
  · simp only [hgb0, ↓reduceIte] at hok
    injection hok with hsel
    subst hsel
    have hgbEq : gasBudget = 0 := beq_iff_eq.mp hgb0
    subst hgbEq
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, rfl, UInt64.le_refl _, Nat.zero_le _⟩
    · intro c hc; simp at hc
    · intro c hc; simp at hc
    · intro c hc; simp at hc
    · intro c hc; simp at hc
    · simp
  · have hgb0f : (gasBudget == 0) = false := Bool.eq_false_iff.mpr hgb0
    simp only [hgb0f, Bool.false_eq_true, ↓reduceIte] at hok
    let cap := if maxGasPaymentObjects < maxGasPaymentObjectsHardCap
               then maxGasPaymentObjects else maxGasPaymentObjectsHardCap
    change (if (cap == 0) = true then GasSelectResult.err GasSelectError.invalidMaxCoins else _) = .ok sel at hok
    by_cases hcap0 : (cap == 0) = true
    · simp only [hcap0, ↓reduceIte] at hok; cases hok
    · have hcap0f : (cap == 0) = false := Bool.eq_false_iff.mpr hcap0
      simp only [hcap0f, Bool.false_eq_true, ↓reduceIte] at hok
      rw [array_forIn_eq_toList (sortCoinsDesc ownedCoins)] at hok
      have hinitInv : SelectLoopInv sender ownedCoins excludedIds cap #[] 0 :=
        ⟨Nat.zero_le _, fun _ hc => by simp at hc, fun _ hc => by simp at hc,
         fun _ hc => by simp at hc, fun _ hc => by simp at hc, by simp, rfl⟩
      have hsortedSrc : ∀ c ∈ (sortCoinsDesc ownedCoins).toList, c ∈ ownedCoins.toList :=
        fun c hc => sortCoinsDesc_mem ownedCoins c hc
      have hloopInv := selectGasCoins_loop_preserves sender ownedCoins excludedIds gasBudget cap
        (sortCoinsDesc ownedCoins).toList hsortedSrc #[] #[] 0 0 0 hinitInv
      dsimp only at hloopInv
      generalize hresDef :
        (forIn (m := Id) (sortCoinsDesc ownedCoins).toList (#[], #[], 0, 0, 0) fun c st =>
          if (c.owner == sender && decide (c.balance > 0) && !(containsId excludedIds c.objectId) &&
             !(containsId st.2.1 c.objectId)) = true then
            if (decide (st.2.2.1 < gasBudget) && decide (st.1.size < cap) &&
                !(containsCoinId st.1 c.objectId)) = true then
              ForInStep.yield (st.1.push c, st.2.1.push c.objectId, satAdd64 st.2.2.1 c.balance,
                satAdd64 st.2.2.2.1 c.balance, st.2.2.2.2 + 1)
            else
              ForInStep.yield (st.1, st.2.1.push c.objectId, st.2.2.1,
                satAdd64 st.2.2.2.1 c.balance, st.2.2.2.2 + 1)
          else ForInStep.yield st) = res at hloopInv hok
      by_cases htotGe : res.2.2.1 ≥ gasBudget
      · simp only [htotGe, ↓reduceIte] at hok
        injection hok with hsel
        subst hsel
        have hnatGe : sumCoinsNat res.1.toList ≥ gasBudget.toNat := by
          have h1 : gasBudget.toNat ≤ res.2.2.1.toNat := UInt64.le_iff_toNat_le.mp htotGe
          have h2 := sumCoinsSat_toNat_le_sumCoinsNat res.1.toList
          rw [← hloopInv.totalExact] at h2
          omega
        exact ⟨Nat.le_trans hloopInv.sizeLeCap hcapLeMax,
               Nat.le_trans hloopInv.sizeLeCap hcapLeHard,
               hloopInv.fromSource,
               hloopInv.ownedBySender,
               hloopInv.disjointExcluded,
               hloopInv.positiveBal,
               hloopInv.idsNodup,
               hloopInv.totalExact,
               htotGe,
               hnatGe⟩
      · simp only [htotGe, ↓reduceIte] at hok
        by_cases he0 : (res.2.2.2.2 == 0) = true
        · simp only [he0, ↓reduceIte] at hok; cases hok
        · have he0f : (res.2.2.2.2 == 0) = false := Bool.eq_false_iff.mpr he0
          simp only [he0f, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases het : res.2.2.2.1 ≥ gasBudget
          · simp only [het, ↓reduceIte] at hok; cases hok
          · simp only [het, ↓reduceIte] at hok; cases hok

/-- Requesting a positive gas budget with `maxGasPaymentObjects = 0` is strictly rejected. -/
theorem selectGasCoins_zero_cap_rejects (sender : ByteArray) (ownedCoins : Array OwnedGasCoin)
    (excludedIds : Array ByteArray) (gasBudget : UInt64) (hpos : gasBudget ≠ 0) :
    selectGasCoins sender ownedCoins excludedIds gasBudget 0 = .err .invalidMaxCoins := by
  unfold selectGasCoins
  have hne : (gasBudget == 0) = false := beq_false_of_ne hpos
  simp [hne, maxGasPaymentObjectsHardCap]

-- ============================================================================
-- Section 5: Gas Estimation Bounds & Read-Only Store Immutability (`Sui.RpcExec`)
-- ============================================================================

/-- **Gas Budget Estimation Clamping Theorem**: whenever `cfg.minGasBudget ≤ cfg.maxGasBudget`,
`estimateGasBudget` ALWAYS satisfies `cfg.minGasBudget ≤ est ≤ cfg.maxGasBudget`! -/
theorem estimateGasBudget_bounds (cfg : GasEstimateConfig) (gasUsed : Sui.Exec.GasCostSummary)
    (extraGasObjects : UInt64) (hvalid : cfg.minGasBudget ≤ cfg.maxGasBudget) :
    cfg.minGasBudget ≤ estimateGasBudget cfg gasUsed extraGasObjects ∧
    estimateGasBudget cfg gasUsed extraGasObjects ≤ cfg.maxGasBudget := by
  unfold estimateGasBudget
  dsimp only
  generalize satAdd64
    (satAdd64
      (if gasUsed.computationCost ≥ (if satAdd64 gasUsed.computationCost gasUsed.storageCost ≥ gasUsed.storageRebate
          then satAdd64 gasUsed.computationCost gasUsed.storageCost - gasUsed.storageRebate else 0)
       then gasUsed.computationCost
       else (if satAdd64 gasUsed.computationCost gasUsed.storageCost ≥ gasUsed.storageRebate
          then satAdd64 gasUsed.computationCost gasUsed.storageCost - gasUsed.storageRebate else 0))
      (Move.Gas.u64MulSat cfg.safetyOverheadUnits cfg.referenceGasPrice))
    (Move.Gas.u64MulSat extraGasObjects cfg.perExtraGasObjCost) = raw
  by_cases hlt : raw < cfg.minGasBudget
  · simp only [hlt, ↓reduceIte]
    have hnotGt : ¬ (cfg.minGasBudget > cfg.maxGasBudget) := UInt64.not_lt.mpr hvalid
    simp only [hnotGt, ↓reduceIte]
    exact ⟨UInt64.le_refl _, hvalid⟩
  · simp only [hlt, ↓reduceIte]
    have hgeMin : cfg.minGasBudget ≤ raw := UInt64.not_lt.mp hlt
    by_cases hgt : raw > cfg.maxGasBudget
    · simp only [hgt, ↓reduceIte]
      exact ⟨hvalid, UInt64.le_refl _⟩
    · simp only [hgt, ↓reduceIte]
      exact ⟨hgeMin, UInt64.not_lt.mp hgt⟩

/-- `defaultGasEstimateConfig` ALWAYS produces a valid range `minGasBudget ≤ maxGasBudget`. -/
theorem defaultGasEstimateConfig_valid (rgp minB maxB : UInt64) :
    (defaultGasEstimateConfig rgp minB maxB).minGasBudget ≤
    (defaultGasEstimateConfig rgp minB maxB).maxGasBudget := by
  unfold defaultGasEstimateConfig
  dsimp only
  by_cases h : minB > maxB
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact UInt64.not_lt.mp h

/-- Unconditional bounds corollary for `estimateGasBudget` under `defaultGasEstimateConfig`. -/
theorem estimateGasBudget_default_bounds (rgp minB maxB : UInt64)
    (gasUsed : Sui.Exec.GasCostSummary) (extraGasObjects : UInt64) :
    let cfg := defaultGasEstimateConfig rgp minB maxB
    cfg.minGasBudget ≤ estimateGasBudget cfg gasUsed extraGasObjects ∧
    estimateGasBudget cfg gasUsed extraGasObjects ≤ cfg.maxGasBudget :=
  estimateGasBudget_bounds _ gasUsed extraGasObjects (defaultGasEstimateConfig_valid rgp minB maxB)

/-- **Read-Only Immutability (`SimulateTransaction`)**: `simulateOnStore` NEVER mutates the
committed `StoreSnapshot` (`committedState' = committedState`). -/
theorem simulateOnStore_preserves_committed_store (snap : StoreSnapshot) (req : SimulateRequest) :
    (simulateOnStore snap req).2 = snap := rfl

/-- `simulateOnStore` leaves every object version, latest object, owned coin, deny list,
and congestion tracker in the committed store bit-for-bit identical. -/
theorem simulateOnStore_preserves_all_state (snap : StoreSnapshot) (req : SimulateRequest)
    (id : ByteArray) (ver : UInt64) :
    (simulateOnStore snap req).2.objs.get id ver = snap.objs.get id ver ∧
    (simulateOnStore snap req).2.objs.getLatest id = snap.objs.getLatest id ∧
    (simulateOnStore snap req).2.ownedCoins = snap.ownedCoins ∧
    (simulateOnStore snap req).2.denyList = snap.denyList ∧
    (simulateOnStore snap req).2.congestion = snap.congestion :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Read-Only Immutability (`DevInspectTransactionBlock`)**: `devInspectOnStore` NEVER mutates
the committed `StoreSnapshot` (`committedState' = committedState`). -/
theorem devInspectOnStore_preserves_committed_store (snap : StoreSnapshot) (req : DevInspectRequest) :
    (devInspectOnStore snap req).2 = snap := rfl

/-- `devInspectOnStore` leaves every object version, latest object, owned coin, deny list,
and congestion tracker in the committed store bit-for-bit identical. -/
theorem devInspectOnStore_preserves_all_state (snap : StoreSnapshot) (req : DevInspectRequest)
    (id : ByteArray) (ver : UInt64) :
    (devInspectOnStore snap req).2.objs.get id ver = snap.objs.get id ver ∧
    (devInspectOnStore snap req).2.objs.getLatest id = snap.objs.getLatest id ∧
    (devInspectOnStore snap req).2.ownedCoins = snap.ownedCoins ∧
    (devInspectOnStore snap req).2.denyList = snap.denyList ∧
    (devInspectOnStore snap req).2.congestion = snap.congestion :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ite_usedVirtual (c : Bool) (a b : DevInspectResult)
    (ha : a.usedVirtualGasCoin = true) (hb : b.usedVirtualGasCoin = true) :
    (if c = true then a else b).usedVirtualGasCoin = true := by
  cases c with
  | true => exact ha
  | false => exact hb

/-- `devInspect` with empty `gasPayment` unconditionally synthesizes the virtual sponsor gas coin
(`usedVirtualGasCoin = true`), regardless of whether execution succeeds or fails. -/
theorem devInspect_empty_payment_uses_virtual_gas_coin (snap : StoreSnapshot)
    (req : DevInspectRequest) (hempty : req.gasPayment.size = 0) :
    (devInspect snap req).usedVirtualGasCoin = true := by
  have hnotFunded : hasValidFundedGasPayment snap.objs req.gasPayment = false := by
    unfold hasValidFundedGasPayment
    simp [hempty]
  unfold devInspect
  simp only [Id.run, pure, hnotFunded, Bool.not_false, ↓reduceIte]
  split
  · rfl
  · exact ite_usedVirtual _ _ _ rfl rfl

/-- `encodeGasCoinObjectBcs` always produces exact 126-byte canonical Sui `GasCoin` BCS when given
32-byte `coinId`, `owner`, and `prevTx`. -/
theorem encodeGasCoinObjectBcs_size (coinId owner prevTx : ByteArray) (ver bal reb : UInt64)
    (h1 : coinId.size = 32) (h2 : owner.size = 32) (h3 : prevTx.size = 32) :
    (encodeGasCoinObjectBcs coinId owner ver bal reb prevTx).size = 126 := by
  unfold encodeGasCoinObjectBcs Fast.push64 Fast.push32 Fast.push16
  have h0 : (ByteArray.emptyWithCapacity 126).size = 0 := rfl
  simp [ByteArray.size_push, ByteArray.size_append, h0, h1, h2, h3]

-- ============================================================================
-- Sui 1.85.1 RPC Shared Object Mutability Precedence & `TransferObjects`
-- ============================================================================

/-- **Sui 1.85.1 `statedSharedMutability` Enum Precedence (PR #28721):**
protobuf `mutability` enum values `1` (`Immutable`), `2` (`Mutable`), and `3` (`NonExclusiveWrite`)
strictly override any legacy `mutable : Option Bool` field; when unset (`none`), falls back to
the legacy bool. -/
theorem statedSharedMutability_precedence (legacy : Option Bool) :
    statedSharedMutability (some 1) legacy = some 0 ∧
    statedSharedMutability (some 2) legacy = some 1 ∧
    statedSharedMutability (some 3) legacy = some 2 ∧
    statedSharedMutability none (some true) = some 1 ∧
    statedSharedMutability none (some false) = some 0 ∧
    statedSharedMutability none none = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Whenever `statedSharedMutability` is explicitly supplied (`some m`), `resolveSharedMutability`
returns `m` directly without scanning commands. -/
theorem resolveSharedMutability_stated_wins (cmds : Array Sui.Exec.Command) (idx : Nat) (m : UInt8) :
    resolveSharedMutability cmds idx (some m) = m := rfl

/-- In `TransferObjects [input 0] (input 1)`, the transferred object (`input 0`) is inferred
`Mutable (1)` while the recipient address (`input 1`) remains `Immutable (0)`. -/
theorem resolveSharedMutability_transferObjects_exact :
    let cmds : Array Sui.Exec.Command := #[.transferObjects #[.input 0] (.input 1)]
    resolveSharedMutability cmds 0 none = 1 ∧
    resolveSharedMutability cmds 1 none = 0 := by
  decide +kernel

end Proofs.Zui.QuorumExec
