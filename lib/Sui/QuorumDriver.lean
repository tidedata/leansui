import Fast
import Crypto.Blake2b
import Sui.Committee
import Sui.UserSig
import Sui.ValidatorKeys
import Sui.ValidatorAuthority
import Sui.ExecGas

/-!
# Sui Transaction Quorum Driver, Deny List v2 & Shared-Object Congestion Control

Pure-Lean 4 implementation matching `zui/src/rpc_exec/` (`checks.zig`, `deny.zig`, `txdeny.zig`,
`congestion.zig`, and `driver/{driver,committee,errors,sui_error}.zig`):

* **Deny List v2 Engine (`DenyList`, `checkDenyList`)**: enforces transaction-level deny rules
  (disabled user txs / publish / upgrade / shared objects, denied addresses, denied package IDs,
  denied object IDs) AND Coin Deny List v2 rules (global coin-type pause and per-address coin deny)
  strictly before any transaction is forwarded to validators.
* **Shared-Object Congestion Control (`CongestionTracker`, `checkCongestion`, `recordExecution`)**:
  tracks per-commit accumulated execution cost per shared object against `perCommitMaxCost`
  (`maxAccumulatedTxnCostPerObjectInCommit`), strictly rejecting/deferring transactions whose
  shared objects would exceed the budget, tracking clearing prices (`suggestedGasPrice`), and
  cleanly resetting per-commit costs at commit boundaries.
* **Pre-flight Validation (`precheckTx`)**: validates epoch match, gas price ≥ RGP, gas budget in
  `[minGasBudget, maxGasBudget]`, deny list compliance, gas payment presence / balance (including
  address-balance gas & coin reservations), real `Sui.UserSig` signature verification, input object
  version/digest freshness, and shared-object congestion.
* **Stake-Weighted Validator Quorum Driver (`QuorumDriverState`, `QuorumResult`, `ValidatorReply`,
  `ErrorClass`)**: classifies validator errors into `nonRetriable`, `retriable`, and `byzantine`;
  tracks distinct per-validator replies with no stake double-counting; aggregates BLS12-381 G1
  signatures into a certified `TxCertResult` at `validStake ≥ 6667`; early-aborts at
  `nonRetriableStake ≥ 3334` (> 1/3 stake); triggers stake-weighted failover when
  `validStake + inFlightRemainingStake < 6667`; and certifies `TransactionEffects` at quorum stake.
-/

namespace Sui
namespace QuorumDriver

open Sui
open Sui.ValidatorKeys
open Sui.ValidatorAuthority

-- ============================================================================
-- ByteArray / ID Set Helpers
-- ============================================================================

/-- Exact `ByteArray` equality helper (identical across `leanc` and Lean 4.36.0). -/
@[inline] def idEq (a b : ByteArray) : Bool :=
  a == b

/-- Checks whether `id` occurs in `arr`. -/
def containsId (arr : Array ByteArray) (id : ByteArray) : Bool := Id.run do
  for x in arr do
    if x == id then
      return true
  return false

/-- Deduplicates an array of object/package IDs while preserving first-occurrence order. -/
def dedupIds (ids : Array ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity ids.size
  for id in ids do
    if !(containsId out id) then
      out := out.push id
  return out

/-- Inserts `v` into an ascending `Array Nat` (total, `while`-free, preserving exact membership & `Nodup`). -/
def insertNatAsc (arr : Array Nat) (v : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity (arr.size + 1)
  let mut inserted := false
  for x in arr do
    if !inserted && v < x then
      out := out.push v
      inserted := true
    out := out.push x
  if !inserted then
    out := out.push v
  return out

/-- Sorts an `Array Nat` in ascending order (total, `while`-free). -/
def sortNatsAsc (arr : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity arr.size
  for x in arr do
    out := insertNatAsc out x
  return out

/-- Sums all stakes in a committee using saturating `UInt64` arithmetic. -/
def committeeTotalStake (c : Committee) : UInt64 := Id.run do
  let mut total : UInt64 := 0
  for s in c.stakes do
    total := satAdd64 total s
  return total

-- ============================================================================
-- Deny List v2 & Transaction Deny Rules (`zui/src/rpc_exec/{deny,txdeny}.zig`)
-- ============================================================================

/-- Per-coin-type Coin Deny List v2 rule (matching `0x403` regulated coin deny list). -/
structure CoinDenyRule where
  /-- Canonical coin type string (e.g. `0000...0002::usdc::USDC`). -/
  coinType : String
  /-- Global pause flag halting all regulated transfers of `coinType`. -/
  globalPause : Bool
  /-- Addresses denied from sending/receiving `coinType`. -/
  deniedAddresses : Array ByteArray
  deriving Inhabited

/-- Combined Transaction Deny Config (`transaction-deny-config`) and Coin Deny List v2 state. -/
structure DenyList where
  userTransactionsDisabled : Bool
  packagePublishDisabled : Bool
  packageUpgradeDisabled : Bool
  sharedObjectsDisabled : Bool
  deniedPackages : Array ByteArray
  deniedObjects : Array ByteArray
  deniedAddresses : Array ByteArray
  coinRules : Array CoinDenyRule
  deriving Inhabited

def DenyList.empty : DenyList :=
  ⟨false, false, false, false, #[], #[], #[], #[]⟩

def DenyList.addPackage (dl : DenyList) (pkgId : ByteArray) : DenyList :=
  { dl with deniedPackages := dl.deniedPackages.push pkgId }

def DenyList.addObject (dl : DenyList) (objId : ByteArray) : DenyList :=
  { dl with deniedObjects := dl.deniedObjects.push objId }

def DenyList.addAddress (dl : DenyList) (addr : ByteArray) : DenyList :=
  { dl with deniedAddresses := dl.deniedAddresses.push addr }

def DenyList.addCoinRule (dl : DenyList) (rule : CoinDenyRule) : DenyList :=
  { dl with coinRules := dl.coinRules.push rule }

def DenyList.isPackageDenied (dl : DenyList) (pkgId : ByteArray) : Bool :=
  containsId dl.deniedPackages pkgId

def DenyList.isObjectDenied (dl : DenyList) (objId : ByteArray) : Bool :=
  containsId dl.deniedObjects objId

def DenyList.isAddressDenied (dl : DenyList) (addr : ByteArray) : Bool :=
  containsId dl.deniedAddresses addr

/-- True iff any `CoinDenyRule` for `coinType` has `globalPause = true`. -/
def DenyList.isCoinGloballyPaused (dl : DenyList) (coinType : String) : Bool := Id.run do
  for r in dl.coinRules do
    if r.coinType == coinType && r.globalPause then
      return true
  return false

/-- True iff any `CoinDenyRule` for `coinType` denies `addr`. -/
def DenyList.isAddressDeniedForCoin (dl : DenyList) (coinType : String) (addr : ByteArray) : Bool := Id.run do
  for r in dl.coinRules do
    if r.coinType == coinType && containsId r.deniedAddresses addr then
      return true
  return false

/-- One `(coinType, address)` regulated-coin touch in a transaction. -/
structure CoinTransferPair where
  coinType : String
  address : ByteArray
  deriving Inhabited

/-- Transaction features inspected by `checkDenyList`. -/
structure DenyCheckInput where
  sender : ByteArray
  gasOwner : ByteArray
  packageIds : Array ByteArray
  objectIds : Array ByteArray
  coinPairs : Array CoinTransferPair
  hasPublish : Bool
  hasUpgrade : Bool
  hasSharedObject : Bool
  deriving Inhabited

def DenyCheckInput.empty (sender : ByteArray) : DenyCheckInput :=
  ⟨sender, sender, #[], #[], #[], false, false, false⟩

/-- Specific deny-list violation detected before forwarding to validators. -/
inductive DenyViolation where
  | userTransactionsDisabled
  | packagePublishDisabled
  | packageUpgradeDisabled
  | sharedObjectsDisabled
  | deniedAddress (addr : ByteArray)
  | deniedPackage (pkgId : ByteArray)
  | deniedObject (objId : ByteArray)
  | coinGloballyPaused (coinType : String)
  | coinAddressDenied (coinType : String) (addr : ByteArray)
  deriving Inhabited

/-- Checks all deny-list rules (flags, signer addresses, package IDs, object IDs, and
Coin Deny List v2 global pause & per-address deny) in canonical Sui order.
Returns `some violation` on the first violated rule, or `none` if allowed. -/
def checkDenyList (dl : DenyList) (inp : DenyCheckInput) : Option DenyViolation := Id.run do
  if dl.userTransactionsDisabled then
    return some .userTransactionsDisabled
  if dl.packagePublishDisabled && inp.hasPublish then
    return some .packagePublishDisabled
  if dl.packageUpgradeDisabled && inp.hasUpgrade then
    return some .packageUpgradeDisabled
  if dl.sharedObjectsDisabled && inp.hasSharedObject then
    return some .sharedObjectsDisabled
  if dl.isAddressDenied inp.sender then
    return some (.deniedAddress inp.sender)
  if dl.isAddressDenied inp.gasOwner then
    return some (.deniedAddress inp.gasOwner)
  for pkgId in inp.packageIds do
    if dl.isPackageDenied pkgId then
      return some (.deniedPackage pkgId)
  for objId in inp.objectIds do
    if dl.isObjectDenied objId then
      return some (.deniedObject objId)
  for pair in inp.coinPairs do
    if dl.isCoinGloballyPaused pair.coinType then
      return some (.coinGloballyPaused pair.coinType)
    if dl.isAddressDeniedForCoin pair.coinType pair.address then
      return some (.coinAddressDenied pair.coinType pair.address)
  return none

/-- Extracts `DenyCheckInput` from a decoded `Sui.Exec.TransactionDataV1` plus any
regulated coin transfer pairs. -/
def extractDenyCheckInput (td : Sui.Exec.TransactionDataV1)
    (coinPairs : Array CoinTransferPair) : DenyCheckInput := Id.run do
  let mut pkgIds : Array ByteArray := #[]
  let mut objIds : Array ByteArray := #[]
  let mut hasPub := false
  let mut hasUpg := false
  let mut hasShared := false
  for gp in td.gasData.payment do
    if !(Sui.Exec.isCoinReservationDigest gp.digest) then
      objIds := objIds.push gp.id
  match td.kind with
  | .programmable pt =>
    for inp in pt.inputs do
      match inp with
      | .object (.immOrOwned ref) =>
        if !(Sui.Exec.isCoinReservationDigest ref.digest) then
          objIds := objIds.push ref.id
      | .object (.shared id _ _) =>
        hasShared := true
        objIds := objIds.push id
      | .object (.receiving ref) =>
        objIds := objIds.push ref.id
      | _ => pure ()
    for cmd in pt.commands do
      match cmd with
      | .moveCall pkg _ _ _ _ =>
        pkgIds := pkgIds.push pkg
      | .publish _ deps =>
        hasPub := true
        for d in deps do
          pkgIds := pkgIds.push d
      | .upgrade _ deps pkg _ =>
        hasUpg := true
        pkgIds := pkgIds.push pkg
        for d in deps do
          pkgIds := pkgIds.push d
      | _ => pure ()
  | _ => pure ()
  return ⟨td.sender, td.gasData.owner, pkgIds, objIds, coinPairs, hasPub, hasUpg, hasShared⟩

-- ============================================================================
-- Shared-Object Congestion Control (`zui/src/rpc_exec/congestion.zig`)
-- ============================================================================

/-- Default `maxAccumulatedTxnCostPerObjectInCommit` (10,000,000 gas units). -/
def defaultPerCommitMaxCost : UInt64 := 10000000

/-- Per-object accumulated execution cost within the current commit. -/
structure ObjCommitCost where
  objectId : ByteArray
  cost : UInt64
  deriving Inhabited

/-- Historical congestion clearing-price info per shared object across commits
(matching `sui-core` `congestion_tracker.rs`). -/
structure CongestionClearingInfo where
  objectId : ByteArray
  lastCancellationCommit : UInt64
  highestCancelledGasPrice : UInt64
  lastSuccessCommit : Option UInt64
  lowestExecutedGasPrice : Option UInt64
  deriving Inhabited

/-- Shared-object congestion tracker enforcing `accumulatedCost ≤ perCommitMaxCost` per
shared object within each commit, while tracking clearing gas prices across commits. -/
structure CongestionTracker where
  commitSeq : UInt64
  perCommitMaxCost : UInt64
  commitCosts : Array ObjCommitCost
  clearingPrices : Array CongestionClearingInfo
  deriving Inhabited

def CongestionTracker.init (commitSeq perCommitMaxCost : UInt64) : CongestionTracker :=
  ⟨commitSeq, perCommitMaxCost, #[], #[]⟩

/-- Current accumulated execution cost of `objId` in this commit (`0` if untouched). -/
def CongestionTracker.costOf (t : CongestionTracker) (objId : ByteArray) : UInt64 := Id.run do
  for e in t.commitCosts do
    if e.objectId == objId then
      return e.cost
  return 0

/-- Overflow-safe check whether adding `txCost` to `objId`'s accumulated cost would exceed
`t.perCommitMaxCost` (`costOf objId + txCost > perCommitMaxCost` in exact `Nat` arithmetic). -/
def CongestionTracker.wouldExceed (t : CongestionTracker) (objId : ByteArray) (txCost : UInt64) : Bool :=
  let cur := t.costOf objId
  cur > t.perCommitMaxCost || txCost > t.perCommitMaxCost - cur

/-- Verdict of checking a transaction's shared objects against the per-commit congestion cap. -/
inductive CongestionVerdict where
  | allowed
  | congested (congestedObjects : Array ByteArray)
  deriving Inhabited

def CongestionVerdict.isAllowed (v : CongestionVerdict) : Bool :=
  match v with
  | .allowed => true
  | .congested _ => false

/-- Checks whether executing a transaction with `txCost` on `sharedObjects` fits within
`t.perCommitMaxCost` for every referenced shared object. -/
def checkCongestion (t : CongestionTracker) (sharedObjects : Array ByteArray)
    (txCost : UInt64) : CongestionVerdict := Id.run do
  let uniq := dedupIds sharedObjects
  let mut bad : Array ByteArray := #[]
  for oid in uniq do
    if t.wouldExceed oid txCost then
      bad := bad.push oid
  if bad.size > 0 then
    return .congested bad
  else
    return .allowed

/-- Updates or inserts one shared object's accumulated cost for the current commit,
clamping/refusing any update that would exceed `perCommitMaxCost`. -/
def CongestionTracker.addObjectCost (t : CongestionTracker) (objId : ByteArray)
    (txCost : UInt64) : CongestionTracker :=
  if t.wouldExceed objId txCost then t
  else Id.run do
    let mut found := false
    let mut out : Array ObjCommitCost := Array.emptyWithCapacity (t.commitCosts.size + 1)
    for e in t.commitCosts do
      if !found && e.objectId == objId then
        let nextCost := if e.cost <= t.perCommitMaxCost && txCost <= t.perCommitMaxCost - e.cost
                        then e.cost + txCost
                        else e.cost
        out := out.push ⟨e.objectId, nextCost⟩
        found := true
      else
        out := out.push e
    if !found then
      out := out.push ⟨objId, txCost⟩
    return { t with commitCosts := out }

private def recordCancelledPrice (prices : Array CongestionClearingInfo) (commitSeq : UInt64)
    (objId : ByteArray) (gasPrice : UInt64) : Array CongestionClearingInfo := Id.run do
  let mut out : Array CongestionClearingInfo := Array.emptyWithCapacity (prices.size + 1)
  let mut found := false
  for info in prices do
    if !found && info.objectId == objId then
      let nextHigh :=
        if commitSeq > info.lastCancellationCommit then gasPrice
        else if gasPrice > info.highestCancelledGasPrice then gasPrice
        else info.highestCancelledGasPrice
      out := out.push { info with
        lastCancellationCommit := if commitSeq > info.lastCancellationCommit then commitSeq else info.lastCancellationCommit,
        highestCancelledGasPrice := nextHigh }
      found := true
    else
      out := out.push info
  if !found then
    out := out.push ⟨objId, commitSeq, gasPrice, none, none⟩
  return out

private def recordExecutedPrice (prices : Array CongestionClearingInfo) (commitSeq : UInt64)
    (objId : ByteArray) (gasPrice : UInt64) : Array CongestionClearingInfo := Id.run do
  let mut out : Array CongestionClearingInfo := Array.emptyWithCapacity prices.size
  for info in prices do
    if info.objectId == objId then
      let nextLow : UInt64 :=
        match info.lastSuccessCommit, info.lowestExecutedGasPrice with
        | some lc, some lp =>
          if commitSeq > lc then gasPrice
          else if gasPrice < lp then gasPrice else lp
        | _, _ => gasPrice
      let nextCommit : UInt64 :=
        match info.lastSuccessCommit with
        | some lc => if commitSeq > lc then commitSeq else lc
        | none => commitSeq
      out := out.push { info with lastSuccessCommit := some nextCommit, lowestExecutedGasPrice := some nextLow }
    else
      out := out.push info
  return out

/-- Checks congestion for `sharedObjects` at cost `txCost` and records either:
* `.allowed`: adds `txCost` to each distinct shared object's accumulated commit cost (guaranteed
  never to exceed `perCommitMaxCost`) and updates clearing-price success bids;
* `.congested objs`: leaves ALL accumulated commit costs unchanged and records the cancelled
  gas-price bid for `suggestedGasPrice`. -/
def recordExecution (t : CongestionTracker) (sharedObjects : Array ByteArray)
    (txCost gasPrice : UInt64) : CongestionVerdict × CongestionTracker :=
  let uniq := dedupIds sharedObjects
  match checkCongestion t uniq txCost with
  | .congested bad =>
    let nextPrices := Id.run do
      let mut ps := t.clearingPrices
      for oid in bad do
        ps := recordCancelledPrice ps t.commitSeq oid gasPrice
      return ps
    (.congested bad, { t with clearingPrices := nextPrices })
  | .allowed =>
    let nextTracker := Id.run do
      let mut cur := t
      for oid in uniq do
        cur := cur.addObjectCost oid txCost
      let mut ps := cur.clearingPrices
      for oid in uniq do
        ps := recordExecutedPrice ps cur.commitSeq oid gasPrice
      return { cur with clearingPrices := ps }
    (.allowed, nextTracker)

/-- Resets all per-commit accumulated shared-object costs at a commit boundary while retaining
historical clearing-price hints for `suggestedGasPrice`. -/
def CongestionTracker.resetCommit (t : CongestionTracker) (nextCommitSeq : UInt64) : CongestionTracker :=
  ⟨nextCommitSeq, t.perCommitMaxCost, #[], t.clearingPrices⟩

/-- Computes Sui's `get_suggested_gas_price_for_objects` over a transaction's mutable shared inputs. -/
def CongestionTracker.suggestedGasPrice (t : CongestionTracker) (sharedObjects : Array ByteArray) : Option UInt64 := Id.run do
  let mut best : Option UInt64 := none
  for oid in sharedObjects do
    for info in t.clearingPrices do
      if info.objectId == oid then
        let forObj : Option UInt64 :=
          match info.lastSuccessCommit with
          | some sc =>
            if sc > info.lastCancellationCommit then none
            else if info.lastCancellationCommit > sc then some info.highestCancelledGasPrice
            else info.lowestExecutedGasPrice
          | none => some info.highestCancelledGasPrice
        match forObj with
        | some p =>
          best := match best with
            | some q => some (if p > q then p else q)
            | none => some p
        | none => pure ()
  return best

-- ============================================================================
-- Pre-flight Transaction Validation (`precheckTx`)
-- ============================================================================

/-- Protocol & node configuration for pre-flight transaction validation. -/
structure PrecheckConfig where
  epoch : UInt64
  referenceGasPrice : UInt64
  minGasBudget : UInt64
  maxGasBudget : UInt64
  maxGasPaymentObjects : Nat
  allowAddressBalanceGas : Bool
  denyList : DenyList
  sigEnv : Sui.UserSig.Env
  deriving Inhabited

def PrecheckConfig.defaultFor (epoch rgp : UInt64) : PrecheckConfig :=
  ⟨epoch, rgp, 2000, 50000000000, 256, true, DenyList.empty, defaultSigEnv epoch⟩

/-- Snapshot of a known on-chain object used during pre-flight version & balance verification. -/
structure InputObjectState where
  objectId : ByteArray
  currentVersion : UInt64
  currentDigest : ByteArray
  /-- `some mist` if this object is a `Coin<SUI>` gas coin, `none` otherwise. -/
  balance : Option UInt64
  isShared : Bool
  deriving Inhabited

/-- Pre-flight transaction check request. -/
structure PrecheckTxRequest where
  epoch : UInt64
  txDataBcs : ByteArray
  userSignatures : Array ByteArray
  sender : ByteArray
  gasOwner : ByteArray
  gasPrice : UInt64
  gasBudget : UInt64
  gasPayment : Array Sui.Exec.ObjRef
  addressBalanceGasAvailable : UInt64
  ownedInputs : Array Sui.Exec.ObjRef
  sharedInputs : Array ByteArray
  denyInput : DenyCheckInput
  estimatedTxCost : UInt64
  verifyUserSig : Bool
  deriving Inhabited

/-- Pre-flight validation failure reasons. -/
inductive PrecheckError where
  | epochMismatch (expected got : UInt64)
  | gasPriceUnderRgp (rgp got : UInt64)
  | gasBudgetTooLow (minBudget got : UInt64)
  | gasBudgetTooHigh (maxBudget got : UInt64)
  | emptyGasPayment
  | tooManyGasObjects (maxAllowed got : Nat)
  | gasObjectMissing (objectId : ByteArray)
  | gasObjectVersionMismatch (objectId : ByteArray) (expected got : UInt64)
  | insufficientGasBalance (required available : UInt64)
  | invalidUserSignature (verdict : Nat)
  | inputObjectMissing (objectId : ByteArray)
  | inputObjectStaleVersion (objectId : ByteArray) (expected got : UInt64)
  | inputObjectDigestMismatch (objectId : ByteArray)
  | denied (violation : DenyViolation)
  | congested (objects : Array ByteArray)
  deriving Inhabited

inductive PrecheckResult where
  | ok (txDigest : ByteArray) (totalGasBalance : UInt64)
  | err (error : PrecheckError)
  deriving Inhabited

def PrecheckResult.isOk (r : PrecheckResult) : Bool :=
  match r with
  | .ok _ _ => true
  | .err _ => false

def lookupInputObject (objs : Array InputObjectState) (objId : ByteArray) : Option InputObjectState := Id.run do
  for o in objs do
    if o.objectId == objId then
      return some o
  return none

/-- Validates gas payment coins (or address-balance reservation) against `gasBudget`. -/
def checkGasPayment (cfg : PrecheckConfig) (knownObjects : Array InputObjectState)
    (gasPayment : Array Sui.Exec.ObjRef) (gasBudget addressBalanceAvailable : UInt64) :
    PrecheckResult := Id.run do
  if gasPayment.size == 0 then
    if !cfg.allowAddressBalanceGas then
      return .err .emptyGasPayment
    else if addressBalanceAvailable < gasBudget then
      return .err (.insufficientGasBalance gasBudget addressBalanceAvailable)
    else
      return .ok ByteArray.empty addressBalanceAvailable
  if gasPayment.size > cfg.maxGasPaymentObjects then
    return .err (.tooManyGasObjects cfg.maxGasPaymentObjects gasPayment.size)
  let mut totalBal : UInt64 := 0
  for gp in gasPayment do
    if Sui.Exec.isCoinReservationDigest gp.digest then
      totalBal := satAdd64 totalBal (Sui.Exec.coinReservationAmount gp.digest)
    else
      match lookupInputObject knownObjects gp.id with
      | none => return .err (.gasObjectMissing gp.id)
      | some obj =>
        if obj.currentVersion != gp.version then
          return .err (.gasObjectVersionMismatch gp.id obj.currentVersion gp.version)
        match obj.balance with
        | none => return .err (.insufficientGasBalance gasBudget totalBal)
        | some bal => totalBal := satAdd64 totalBal bal
  if totalBal < gasBudget then
    return .err (.insufficientGasBalance gasBudget totalBal)
  return .ok ByteArray.empty totalBal

/-- Validates owned input object version and digest freshness against `knownObjects`. -/
def checkInputFreshness (knownObjects : Array InputObjectState)
    (ownedInputs : Array Sui.Exec.ObjRef) : Option PrecheckError := Id.run do
  for ref in ownedInputs do
    if !(Sui.Exec.isCoinReservationDigest ref.digest) then
      match lookupInputObject knownObjects ref.id with
      | none => return some (.inputObjectMissing ref.id)
      | some obj =>
        if obj.currentVersion != ref.version then
          return some (.inputObjectStaleVersion ref.id obj.currentVersion ref.version)
        if ref.digest.size == 32 && obj.currentDigest.size == 32 && ref.digest != obj.currentDigest then
          return some (.inputObjectDigestMismatch ref.id)
  return none

/-- Complete pre-flight validation executed BEFORE contacting any validator:
1. Epoch match (`req.epoch == cfg.epoch`)
2. Gas price ≥ reference gas price (`req.gasPrice ≥ cfg.referenceGasPrice`)
3. Gas budget within `[minGasBudget, maxGasBudget]`
4. Deny List v2 & transaction deny rules (`checkDenyList`)
5. Gas payment objects (non-empty or address-balance gas, count cap, fresh version, balance ≥ budget)
6. User signature verification via `Sui.UserSig.verifyTransaction`
7. Input object version & digest freshness
8. Shared-object congestion control (`checkCongestion`) -/
def precheckTx (cfg : PrecheckConfig) (knownObjects : Array InputObjectState)
    (congestion : CongestionTracker) (req : PrecheckTxRequest) : PrecheckResult :=
  if req.epoch != cfg.epoch then
    .err (.epochMismatch cfg.epoch req.epoch)
  else if req.gasPrice < cfg.referenceGasPrice then
    .err (.gasPriceUnderRgp cfg.referenceGasPrice req.gasPrice)
  else if req.gasBudget < cfg.minGasBudget then
    .err (.gasBudgetTooLow cfg.minGasBudget req.gasBudget)
  else if req.gasBudget > cfg.maxGasBudget then
    .err (.gasBudgetTooHigh cfg.maxGasBudget req.gasBudget)
  else
    match checkDenyList cfg.denyList req.denyInput with
    | some v => .err (.denied v)
    | none =>
      match checkGasPayment cfg knownObjects req.gasPayment req.gasBudget req.addressBalanceGasAvailable with
      | .err e => .err e
      | .ok _ totalBal =>
        if req.verifyUserSig then
          let intentMsg := intentMessage (Intent.suiApp .transactionData) req.txDataBcs
          let sigRes := Sui.UserSig.verifyTransaction cfg.sigEnv intentMsg 0 intentMsg.size req.userSignatures #[]
          if sigRes.verdict != Sui.UserSig.valid then
            .err (.invalidUserSignature sigRes.verdict)
          else
            match checkInputFreshness knownObjects req.ownedInputs with
            | some e => .err e
            | none =>
              match checkCongestion congestion req.sharedInputs req.estimatedTxCost with
              | .congested bad => .err (.congested bad)
              | .allowed => .ok (txDataDigest req.txDataBcs) totalBal
        else
          match checkInputFreshness knownObjects req.ownedInputs with
          | some e => .err e
          | none =>
            match checkCongestion congestion req.sharedInputs req.estimatedTxCost with
            | .congested bad => .err (.congested bad)
            | .allowed => .ok (txDataDigest req.txDataBcs) totalBal

-- ============================================================================
-- Stake-Weighted Validator Quorum Driver (`zui/src/rpc_exec/driver/`)
-- ============================================================================

/-- Classification of validator errors for quorum aggregation & retry policy. -/
inductive ErrorClass where
  | nonRetriable
  | retriable
  | byzantine
  deriving Inhabited

def ErrorClass.eq (a b : ErrorClass) : Bool :=
  match a, b with
  | .nonRetriable, .nonRetriable => true
  | .retriable, .retriable => true
  | .byzantine, .byzantine => true
  | _, _ => false

/-- Concrete error returned by (or detected from) a single validator. -/
inductive ValidatorError where
  | invalidUserSignature
  | objectLocked (objectId : ByteArray) (existingTx : ByteArray)
  | expiredEpoch (expected got : UInt64)
  | transactionDenied (reason : String)
  | invalidTransaction (reason : String)
  | timeout
  | connectionError (detail : String)
  | congested (objects : Array ByteArray)
  | missingDependency (dep : ByteArray)
  | validatorOverloaded
  | malformedBlsSignature
  | forgedEffectsDigest
  deriving Inhabited

/-- Classifies a validator error into `nonRetriable`, `retriable`, or `byzantine`. -/
def ValidatorError.classify (e : ValidatorError) : ErrorClass :=
  match e with
  | .invalidUserSignature => .nonRetriable
  | .objectLocked _ _ => .nonRetriable
  | .expiredEpoch _ _ => .nonRetriable
  | .transactionDenied _ => .nonRetriable
  | .invalidTransaction _ => .nonRetriable
  | .timeout => .retriable
  | .connectionError _ => .retriable
  | .congested _ => .retriable
  | .missingDependency _ => .retriable
  | .validatorOverloaded => .retriable
  | .malformedBlsSignature => .byzantine
  | .forgedEffectsDigest => .byzantine

/-- One reply delivered to the quorum driver from a committee validator. -/
inductive ValidatorReply where
  | vote (vote : TxVote)
  | effects (validatorIndex : Nat) (epoch : UInt64) (txDigest effectsDigest effectsBcs signature : ByteArray)
  | error (validatorIndex : Nat) (err : ValidatorError)
  deriving Inhabited

/-- Certified transaction produced once `validStake ≥ 6667` with aggregated BLS12-381 signature. -/
structure TxCertResult where
  epoch : UInt64
  txDigest : ByteArray
  /-- Strictly ascending distinct committee indices of valid signers. -/
  signerIndices : Array Nat
  totalStake : UInt64
  /-- 48-byte aggregated BLS12-381 G1 signature. -/
  aggregateSig : ByteArray
  deriving Inhabited

/-- Converts a `TxCertResult` into `Sui.ValidatorAuthority.TxCertificate` for direct BLS verification. -/
def TxCertResult.toTxCertificate (c : TxCertResult) : TxCertificate :=
  ⟨c.epoch, c.txDigest, c.signerIndices, c.totalStake, c.aggregateSig⟩

/-- Certified transaction effects produced once `≥ 6667` stake agree on one `effectsDigest`. -/
structure CertifiedEffectsResult where
  epoch : UInt64
  txDigest : ByteArray
  effectsDigest : ByteArray
  effectsBcs : ByteArray
  signerIndices : Array Nat
  totalStake : UInt64
  aggregateSig : ByteArray
  deriving Inhabited

/-- Per-validator error entry recorded for stake-weighted error aggregation. -/
structure AggregatedErrorEntry where
  errorClass : ErrorClass
  validatorIndex : Nat
  stake : UInt64
  error : ValidatorError
  deriving Inhabited

/-- Outcome returned by every quorum driver transition. -/
inductive QuorumResult where
  | pending
  | certified (cert : TxCertResult)
  | effectsCertified (eff : CertifiedEffectsResult)
  | abortedNonRetriable (nonRetriableStake : UInt64) (errors : Array AggregatedErrorEntry)
  | needsFailover (validStake inFlightRemainingStake : UInt64) (nextValidators : Array Nat)
  | exhausted (validStake nonRetriableStake retriableStake byzantineStake : UInt64)
      (errors : Array AggregatedErrorEntry)
  deriving Inhabited

/-- Per-effects-digest quorum bucket tracking distinct validators endorsing that effects digest. -/
structure EffectsDigestBucket where
  effectsDigest : ByteArray
  effectsBcs : ByteArray
  seen : Array Bool
  signers : Array Nat
  sigs : Array ByteArray
  stake : UInt64
  deriving Inhabited

/-- Sans-I/O stake-weighted validator quorum driver state machine for one `(txDigest, epoch)`. -/
structure QuorumDriverState where
  epoch : UInt64
  txDigest : ByteArray
  txDataBcs : ByteArray
  committee : Committee
  totalCommitteeStake : UInt64
  /-- Validators to whom a request has already been dispatched. -/
  queried : Array Bool
  /-- Per-validator bitmap: valid transaction vote already counted. -/
  voteSeen : Array Bool
  /-- Per-validator bitmap: non-retriable error already counted. -/
  nonRetriableSeen : Array Bool
  /-- Per-validator bitmap: retriable error already counted. -/
  retriableSeen : Array Bool
  /-- Per-validator bitmap: Byzantine fault already counted. -/
  byzantineSeen : Array Bool
  /-- Distinct valid signer indices in arrival order. -/
  validSigners : Array Nat
  /-- Corresponding 48-byte BLS12-381 G1 signatures. -/
  validSigs : Array ByteArray
  validStake : UInt64
  nonRetriableStake : UInt64
  retriableStake : UInt64
  byzantineStake : UInt64
  errors : Array AggregatedErrorEntry
  effectsBuckets : Array EffectsDigestBucket
  cert : Option TxCertResult
  certifiedEffects : Option CertifiedEffectsResult
  aborted : Bool
  deriving Inhabited

/-- Initializes a fresh `QuorumDriverState` for `(committee, txDataBcs)`. -/
def QuorumDriverState.init (committee : Committee) (txDataBcs : ByteArray) : QuorumDriverState :=
  let n := committee.stakes.size
  let falses := Array.replicate n false
  ⟨committee.epoch, txDataDigest txDataBcs, txDataBcs, committee, committeeTotalStake committee,
   falses, falses, falses, falses, falses, #[], #[], 0, 0, 0, 0, #[], #[], none, none, false⟩

/-- Total failed stake across non-retriable, retriable, and Byzantine replies. -/
def QuorumDriverState.failedStake (st : QuorumDriverState) : UInt64 :=
  satAdd64 (satAdd64 st.nonRetriableStake st.retriableStake) st.byzantineStake

/-- Stake of validators that were queried and have not yet produced any terminal reply
(vote, non-retriable error, retriable error, or Byzantine fault). -/
def QuorumDriverState.inFlightRemainingStake (st : QuorumDriverState) : UInt64 := Id.run do
  let n := st.committee.stakes.size
  let mut rem : UInt64 := 0
  for i in [0:n] do
    if i < st.queried.size && st.queried[i]! &&
       i < st.voteSeen.size && !(st.voteSeen[i]!) &&
       i < st.nonRetriableSeen.size && !(st.nonRetriableSeen[i]!) &&
       i < st.retriableSeen.size && !(st.retriableSeen[i]!) &&
       i < st.byzantineSeen.size && !(st.byzantineSeen[i]!) then
      rem := satAdd64 rem st.committee.stakes[i]!
  return rem

/-- Stake of committee validators not yet queried. -/
def QuorumDriverState.unqueriedStake (st : QuorumDriverState) : UInt64 := Id.run do
  let n := st.committee.stakes.size
  let mut rem : UInt64 := 0
  for i in [0:n] do
    if i < st.queried.size && !(st.queried[i]!) then
      rem := satAdd64 rem st.committee.stakes[i]!
  return rem

/-- Selects up to `count` unqueried committee validators with non-zero stake, ordered by
descending stake (tie-broken by ascending validator index) for stake-weighted priority selection. -/
def selectNextValidators (st : QuorumDriverState) (count : Nat) : Array Nat := Id.run do
  let n := st.committee.stakes.size
  let mut candidates : Array Nat := #[]
  for i in [0:n] do
    if i < st.queried.size && !(st.queried[i]!) && st.committee.stakes[i]! > 0 then
      -- Insert into candidates sorted by (descending stake, ascending index)
      let mut out : Array Nat := Array.emptyWithCapacity (candidates.size + 1)
      let mut inserted := false
      let stI := st.committee.stakes[i]!
      for c in candidates do
        let stC := st.committee.stakes[c]!
        if !inserted && (stI > stC || (stI == stC && i < c)) then
          out := out.push i
          inserted := true
        out := out.push c
      if !inserted then
        out := out.push i
      candidates := out
  let takeN := if count < candidates.size then count else candidates.size
  let mut picked : Array Nat := Array.emptyWithCapacity takeN
  for k in [0:takeN] do
    picked := picked.push candidates[k]!
  return picked

/-- Dispatches a batch of up to `batchSize` stake-prioritized unqueried validators and marks them
as queried in the driver state. -/
def submit (st : QuorumDriverState) (batchSize : Nat) : Array Nat × QuorumDriverState := Id.run do
  let targets := selectNextValidators st batchSize
  let mut q := st.queried
  for idx in targets do
    if idx < q.size then
      q := q.set! idx true
  return (targets, { st with queried := q })

/-- Evaluates the current driver status after an error or non-certifying update. -/
def evaluateStatus (st : QuorumDriverState) : QuorumResult :=
  match st.certifiedEffects with
  | some ce => .effectsCertified ce
  | none =>
    match st.cert with
    | some c => .certified c
    | none =>
      if st.aborted || st.nonRetriableStake >= validityThreshold then
        .abortedNonRetriable st.nonRetriableStake st.errors
      else
        let inFlight := st.inFlightRemainingStake
        if satAdd64 st.validStake inFlight < quorumThreshold then
          let nextVals := selectNextValidators st st.committee.stakes.size
          if nextVals.size > 0 then
            .needsFailover st.validStake inFlight nextVals
          else
            .exhausted st.validStake st.nonRetriableStake st.retriableStake st.byzantineStake st.errors
        else
          .pending

/-- Records a validator error (classified as `nonRetriable`, `retriable`, or `byzantine`) without
ever double-counting a validator's stake within an error class, immediately aborting once
`nonRetriableStake ≥ 3334` (`validityThreshold`), or triggering failover when
`validStake + inFlightRemainingStake < 6667`. -/
def onErrorReply (st : QuorumDriverState) (validatorIndex : Nat) (err : ValidatorError) :
    QuorumResult × QuorumDriverState :=
  if validatorIndex >= st.committee.stakes.size then
    (evaluateStatus st, st)
  else
    let stake := st.committee.stakes[validatorIndex]!
    let cls := err.classify
    match cls with
    | .nonRetriable =>
      if validatorIndex >= st.nonRetriableSeen.size || st.nonRetriableSeen[validatorIndex]! then
        (evaluateStatus st, st)
      else
        let newSeen := st.nonRetriableSeen.set! validatorIndex true
        let newStake := satAdd64 st.nonRetriableStake stake
        let newErrs := st.errors.push ⟨.nonRetriable, validatorIndex, stake, err⟩
        let isAborted := st.aborted || newStake >= validityThreshold
        let nextSt : QuorumDriverState :=
          { st with
            nonRetriableSeen := newSeen,
            nonRetriableStake := newStake,
            errors := newErrs,
            aborted := isAborted }
        if isAborted then
          (.abortedNonRetriable newStake newErrs, nextSt)
        else
          (evaluateStatus nextSt, nextSt)
    | .retriable =>
      if validatorIndex >= st.retriableSeen.size || st.retriableSeen[validatorIndex]! then
        (evaluateStatus st, st)
      else
        let newSeen := st.retriableSeen.set! validatorIndex true
        let newStake := satAdd64 st.retriableStake stake
        let newErrs := st.errors.push ⟨.retriable, validatorIndex, stake, err⟩
        let nextSt : QuorumDriverState :=
          { st with
            retriableSeen := newSeen,
            retriableStake := newStake,
            errors := newErrs }
        (evaluateStatus nextSt, nextSt)
    | .byzantine =>
      if validatorIndex >= st.byzantineSeen.size || st.byzantineSeen[validatorIndex]! then
        (evaluateStatus st, st)
      else
        let newSeen := st.byzantineSeen.set! validatorIndex true
        let newStake := satAdd64 st.byzantineStake stake
        let newErrs := st.errors.push ⟨.byzantine, validatorIndex, stake, err⟩
        let nextSt : QuorumDriverState :=
          { st with
            byzantineSeen := newSeen,
            byzantineStake := newStake,
            errors := newErrs }
        (evaluateStatus nextSt, nextSt)

/-- Processes one validator transaction vote (`TxVote`):
* Rejects wrong epoch, wrong digest, out-of-bounds validator, zero-stake validator, and duplicate
  validator votes (strictly preserving `validStake`, `voteSeen`, and `validSigners`).
* When `verifySig = true`, verifies the validator's BLS12-381 signature via `verifyTxVote`; an
  invalid signature is classified as `.byzantine` (`malformedBlsSignature`) and NEVER contributes
  to `validStake`!
* Once `validStake ≥ 6667`, aggregates all distinct valid BLS12-381 signatures via
  `blsAggregateSigs` and produces `.certified TxCertResult`. -/
def onVoteReply (st : QuorumDriverState) (vote : TxVote) (verifySig : Bool) :
    QuorumResult × QuorumDriverState :=
  if vote.epoch != st.epoch then
    (evaluateStatus st, st)
  else if vote.txDigest != st.txDigest then
    (evaluateStatus st, st)
  else if vote.validatorIndex >= st.committee.stakes.size || vote.validatorIndex >= st.voteSeen.size then
    (evaluateStatus st, st)
  else if st.voteSeen[vote.validatorIndex]! then
    -- Duplicate validator vote: strictly ignored without double-counting stake!
    (evaluateStatus st, st)
  else
    let stake := st.committee.stakes[vote.validatorIndex]!
    if stake == 0 then
      (evaluateStatus st, st)
    else if verifySig && !(verifyTxVote st.committee st.txDataBcs vote) then
      -- Byzantine invalid BLS signature: record Byzantine fault, NEVER touch validStake!
      onErrorReply st vote.validatorIndex .malformedBlsSignature
    else
      let newSeen := st.voteSeen.set! vote.validatorIndex true
      let newSigners := st.validSigners.push vote.validatorIndex
      let newSigs := st.validSigs.push vote.signature
      let newStake := satAdd64 st.validStake stake
      let baseNext : QuorumDriverState :=
        { st with
          voteSeen := newSeen,
          validSigners := newSigners,
          validSigs := newSigs,
          validStake := newStake }
      if newStake >= quorumThreshold then
        match blsAggregateSigs newSigs with
        | some aggSig =>
          let cert : TxCertResult :=
            ⟨st.epoch, st.txDigest, sortNatsAsc newSigners, newStake, aggSig⟩
          (.certified cert, { baseNext with cert := some cert })
        | none =>
          -- Signature bytes failed to decode as G1 point during aggregation; do not certify
          (evaluateStatus baseNext, baseNext)
      else
        (evaluateStatus baseNext, baseNext)

/-- Verifies a validator's BLS12-381 signature over `TransactionEffects` for `epoch`. -/
def verifyEffectsVote (c : Committee) (validatorIndex : Nat) (epoch : UInt64)
    (effectsDigest effectsBcs signature : ByteArray) : Bool :=
  if epoch != c.epoch || validatorIndex >= c.keys.size then false
  else if Blake2b.hash256 ("TransactionEffects::".toUTF8 ++ effectsBcs) != effectsDigest then false
  else blsVerifyG1 c.keys[validatorIndex]! (authoritySigningMessage .transactionEffects effectsBcs epoch) signature

/-- Processes one validator's `WaitForEffects` / effects-signature reply:
* Rejects wrong epoch, wrong `txDigest`, out-of-bounds or zero-stake validator.
* When `verifySig = true`, checks both `Blake2b256("TransactionEffects::" ++ effectsBcs) == effectsDigest`
  and BLS12-381 signature validity; invalid proofs are recorded as `.byzantine` (`forgedEffectsDigest`).
* Deduplicates validator votes per `effectsDigest` bucket so no validator is double-counted.
* Produces `.effectsCertified CertifiedEffectsResult` once one `effectsDigest` reaches `≥ 6667` stake! -/
def onEffectsReply (st : QuorumDriverState) (validatorIndex : Nat) (epoch : UInt64)
    (txDigest effectsDigest effectsBcs signature : ByteArray) (verifySig : Bool) :
    QuorumResult × QuorumDriverState :=
  if epoch != st.epoch || txDigest != st.txDigest then
    (evaluateStatus st, st)
  else if validatorIndex >= st.committee.stakes.size then
    (evaluateStatus st, st)
  else
    let stake := st.committee.stakes[validatorIndex]!
    if stake == 0 then
      (evaluateStatus st, st)
    else if verifySig && !(verifyEffectsVote st.committee validatorIndex epoch effectsDigest effectsBcs signature) then
      onErrorReply st validatorIndex .forgedEffectsDigest
    else Id.run do
      let mut foundIdx : Option Nat := none
      for i in [0:st.effectsBuckets.size] do
        if st.effectsBuckets[i]!.effectsDigest == effectsDigest then
          foundIdx := some i
          break
      match foundIdx with
      | some bi =>
        let b := st.effectsBuckets[bi]!
        if validatorIndex >= b.seen.size || b.seen[validatorIndex]! then
          return (evaluateStatus st, st)
        let bNext : EffectsDigestBucket :=
          { b with
            seen := b.seen.set! validatorIndex true,
            signers := b.signers.push validatorIndex,
            sigs := b.sigs.push signature,
            stake := satAdd64 b.stake stake }
        let bucketsNext := st.effectsBuckets.set! bi bNext
        let stNext := { st with effectsBuckets := bucketsNext }
        if bNext.stake >= quorumThreshold then
          match blsAggregateSigs bNext.sigs with
          | some aggSig =>
            let ce : CertifiedEffectsResult :=
              ⟨st.epoch, st.txDigest, effectsDigest, bNext.effectsBcs,
               sortNatsAsc bNext.signers, bNext.stake, aggSig⟩
            return (.effectsCertified ce, { stNext with certifiedEffects := some ce })
          | none =>
            return (evaluateStatus stNext, stNext)
        else
          return (evaluateStatus stNext, stNext)
      | none =>
        let seen0 := (Array.replicate st.committee.stakes.size false).set! validatorIndex true
        let bNew : EffectsDigestBucket :=
          ⟨effectsDigest, effectsBcs, seen0, #[validatorIndex], #[signature], stake⟩
        let stNext := { st with effectsBuckets := st.effectsBuckets.push bNew }
        if stake >= quorumThreshold then
          match blsAggregateSigs bNew.sigs with
          | some aggSig =>
            let ce : CertifiedEffectsResult :=
              ⟨st.epoch, st.txDigest, effectsDigest, effectsBcs,
               #[validatorIndex], stake, aggSig⟩
            return (.effectsCertified ce, { stNext with certifiedEffects := some ce })
          | none =>
            return (evaluateStatus stNext, stNext)
        else
          return (evaluateStatus stNext, stNext)

/-- Unified dispatch for any `ValidatorReply` (vote, effects, or error). -/
def onReply (st : QuorumDriverState) (reply : ValidatorReply) (verifySig : Bool) :
    QuorumResult × QuorumDriverState :=
  match reply with
  | .vote v => onVoteReply st v verifySig
  | .effects idx ep txDig effDig effBcs sig =>
    onEffectsReply st idx ep txDig effDig effBcs sig verifySig
  | .error idx err => onErrorReply st idx err

-- ============================================================================
-- In-Process Multi-Validator End-to-End Quorum Driver Runner
-- ============================================================================

/-- Outcome of an end-to-end in-process multi-validator quorum submission. -/
structure InProcessSubmissionOutcome where
  ok : Bool
  errMsg : String
  cert : Option TxCertResult
  certifiedEffects : Option CertifiedEffectsResult
  certBlsVerified : Bool
  effectsBlsVerified : Bool
  validStake : UInt64
  byzantineStake : UInt64
  retriableStake : UInt64
  deriving Inhabited

/-- Runs an end-to-end in-process quorum submission against an array of `AuthorityGate` validators
(driving `submit`, vote collection with full BLS12-381 verification, failover on retriable fault,
and effects certification). -/
def runInProcessQuorumSubmission (committee : Committee) (gates : Array AuthorityGate)
    (sub : TxSubmission) (effectsBcs : ByteArray)
    (failoverValidator : Option Nat) (byzantineValidator : Option Nat) :
    InProcessSubmissionOutcome := Id.run do
  let mut drv := QuorumDriverState.init committee sub.txDataBcs
  let (batch1, drv1) := submit drv 3
  drv := drv1
  let mut certOpt : Option TxCertResult := none
  -- Deliver replies for batch 1
  for idx in batch1 do
    let isTimeout := match failoverValidator with | some t => t == idx | none => false
    let isByz := match byzantineValidator with | some b => b == idx | none => false
    if isTimeout then
      let (res, drvNext) := onErrorReply drv idx .timeout
      drv := drvNext
      match res with
      | .needsFailover _ _ _ =>
        let (batch2, drv2) := submit drv 1
        drv := drv2
        for fIdx in batch2 do
          if fIdx < gates.size then
            match (gates[fIdx]!).submitTx sub with
            | .voted v _ _ =>
              let (r2, drv3) := onVoteReply drv v true
              drv := drv3
              match r2 with
              | .certified c => certOpt := some c
              | _ => pure ()
            | .rejected _ _ => pure ()
      | _ => pure ()
    else if idx < gates.size then
      match (gates[idx]!).submitTx sub with
      | .voted v _ _ =>
        let voteToSend :=
          if isByz && v.signature.size > 0 then
            { v with signature := v.signature.set! 0 (v.signature[0]! ^^^ 0xFF) }
          else v
        let (res, drvNext) := onVoteReply drv voteToSend true
        drv := drvNext
        match res with
        | .certified c => certOpt := some c
        | .needsFailover _ _ _ =>
          let (batch2, drv2) := submit drv 1
          drv := drv2
          for fIdx in batch2 do
            if fIdx < gates.size then
              match (gates[fIdx]!).submitTx sub with
              | .voted v2 _ _ =>
                let (r2, drv3) := onVoteReply drv v2 true
                drv := drv3
                match r2 with
                | .certified c => certOpt := some c
                | _ => pure ()
              | .rejected _ _ => pure ()
        | _ => pure ()
      | .rejected _ _ => pure ()
  match certOpt with
  | none =>
    return ⟨false, "quorum not reached", none, none, false, false, drv.validStake, drv.byzantineStake, drv.retriableStake⟩
  | some cert =>
    let certOk := verifyTxCertificate committee sub.txDataBcs cert.toTxCertificate
    -- Collect effects signatures from certified signers
    let effDig := Blake2b.hash256 ("TransactionEffects::".toUTF8 ++ effectsBcs)
    let mut ceOpt : Option CertifiedEffectsResult := none
    for idx in cert.signerIndices do
      if idx < gates.size then
        let sig := (gates[idx]!).keys.signEffects effectsBcs committee.epoch
        let (rEff, drvEff) := onEffectsReply drv idx committee.epoch drv.txDigest effDig effectsBcs sig true
        drv := drvEff
        match rEff with
        | .effectsCertified ce => ceOpt := some ce
        | _ => pure ()
    let effOk := match ceOpt with
      | none => false
      | some ce => Id.run do
        let mut pks : Array ByteArray := Array.emptyWithCapacity ce.signerIndices.size
        for idx in ce.signerIndices do
          if idx < committee.keys.size then
            pks := pks.push committee.keys[idx]!
        return ce.totalStake >= quorumThreshold &&
               blsVerifyAggregate pks (authoritySigningMessage .transactionEffects effectsBcs committee.epoch) ce.aggregateSig
    return ⟨certOk && effOk, if certOk && effOk then "" else "BLS certificate verification failed",
            some cert, ceOpt, certOk, effOk, drv.validStake, drv.byzantineStake, drv.retriableStake⟩

end QuorumDriver
end Sui
