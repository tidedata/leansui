import Fast
import Crypto.Blake2b
import Encoding.Bcs
import Sui.Protocol
import Sui.ExecGas
import Sui.ExecPtb
import Sui.Exec
import Sui.ValidatorAuthority
import Sui.QuorumDriver

/-!
# Sui RPC Execution Engine: Automatic Gas-Coin Selection, `SimulateTransaction` & `DevInspectTransactionBlock`

Pure-Lean 4 implementation matching `zui/src/rpc_exec/` (`simulate.zig`, `resolve.zig`,
`checks.zig`, `deny.zig`, `congestion.zig`):

* **Automatic Gas-Coin Selection (`selectGasCoins`)**: deterministically sorts sender's owned SUI
  coins by descending balance (tie-broken by ascending `ObjectID`), excludes coins used as non-gas
  transaction inputs, prevents duplicates, enforces the Sui `≤ 256` gas-payment object cap, and
  selects the minimal coin set whose total balance covers `gasBudget`.
* **Gas Budget Estimation (`estimateGasBudget`)**: computes a safe estimated gas budget from
  dry-run computation cost, storage cost, storage rebate, safety overhead (`1000 * rgp`), and
  extra gas-coin loading cost, clamped strictly to `[minGasBudget, maxGasBudget]`.
* **`SimulateTransaction` (`simulateWithGasSelection`)**: validates deny-list rules, resolves
  object inputs, runs estimation dry-run and auto-selects gas coins when omitted, executes on an
  isolated read-only overlay of `StoreSnapshot` via `Sui.Exec.executeTx`, and returns effects,
  balance changes, events, estimated gas, selected gas coins, and command return values.
* **`DevInspectTransactionBlock` (`devInspect`)**: read-only PTB inspection bypassing sender
  signature verification and synthesizing a virtual sponsor gas coin (`1_000_000_000_000_000_000`
  MIST at `ObjectID::MAX`) whenever gas payment is omitted or dummy/zero-value, executing against
  an isolated overlay so the committed store is guaranteed bit-for-bit unchanged.
-/

namespace Sui
namespace RpcExec

open Sui
open Sui.Exec
open Sui.ValidatorAuthority
open Sui.QuorumDriver

-- ============================================================================
-- Constants & Canonical BCS Encoders
-- ============================================================================

/-- Sui protocol hard cap on the number of gas payment objects (`max_gas_payment_objects = 256`). -/
def maxGasPaymentObjectsHardCap : Nat := 256

/-- `DEV_INSPECT_GAS_COIN_VALUE` (`1_000_000_000_000_000_000` MIST = 1,000,000,000 SUI). -/
def mockGasCoinValue : UInt64 := 1000000000000000000

/-- `ObjectID::MAX` (32 bytes of `0xFF`), used for synthetic mock gas coins in `simulate.zig`. -/
def mockGasCoinId : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do
    b := b.push 0xFF
  return b

/-- Canonical BCS `Object` encoding for a Sui `GasCoin` (`0x2::coin::Coin<0x2::sui::SUI>`),
matching `zui/src/rpc_exec/simulate.zig` `mockGasObject` byte-for-byte. -/
def encodeGasCoinObjectBcs (coinId owner : ByteArray) (version balance storageRebate : UInt64)
    (prevTx : ByteArray) : ByteArray :=
  let b0 := ((ByteArray.emptyWithCapacity 126 |>.push 0).push 1).push 1 -- Move, GasCoin, has_public_transfer=true
  let b1 := Fast.push64 b0 version
  let b2 := b1.push 40                                                  -- contents len = 40
  let b3 := Fast.push64 (b2 ++ coinId) balance                          -- id (32) ++ balance (u64 LE)
  let b4 := (b3.push 0) ++ owner                                        -- Owner::AddressOwner(owner)
  let b5 := (b4.push 32) ++ prevTx                                      -- previous_transaction (32B digest)
  Fast.push64 b5 storageRebate

/-- Synthesizes the canonical virtual sponsor `GasCoin` object (`ObjectID::MAX`, version 1,
balance `1_000_000_000_000_000_000` MIST, genesis marker prevTx, 0 rebate). -/
def encodeMockGasCoin (owner : ByteArray) : ByteArray :=
  encodeGasCoinObjectBcs mockGasCoinId owner 1 mockGasCoinValue 0 Sui.Exec.zero32

private def pushArgument (b : ByteArray) (a : Sui.Exec.Argument) : ByteArray :=
  match a with
  | .gasCoin => b.push 0
  | .input idx => Sui.Exec.pushU16 (b.push 1) idx.toUInt16
  | .result idx => Sui.Exec.pushU16 (b.push 2) idx.toUInt16
  | .nestedResult idx sub => Sui.Exec.pushU16 (Sui.Exec.pushU16 (b.push 3) idx.toUInt16) sub.toUInt16

private def pushVecArgument (b0 : ByteArray) (args : Array Sui.Exec.Argument) : ByteArray := Id.run do
  let mut b := Sui.Exec.pushUleb b0 args.size
  for a in args do
    b := pushArgument b a
  return b

private def pushCallArg (b : ByteArray) (arg : Sui.Exec.CallArg) : ByteArray :=
  match arg with
  | .pure bytes => Sui.Exec.pushBytes (b.push 0) bytes
  | .object (.immOrOwned ref) => Sui.Exec.pushObjRef ((b.push 1).push 0) ref
  | .object (.shared id isv mutFlag) => ((Fast.push64 (((b.push 1).push 1) ++ id) isv).push mutFlag)
  | .object (.receiving ref) => Sui.Exec.pushObjRef ((b.push 1).push 2) ref
  | .fundsWithdrawal w =>
    let b1 := (Fast.push64 ((b.push 2).push 0) w.reservationAmount).push 0 ++ w.typeTagBcs
    let b2 := b1.push w.withdrawFromTag
    if w.withdrawFromTag == 2 || w.withdrawFromTag == 3 then b2 ++ w.funder ++ w.allowance else b2

/-- `stated_shared_mutability` (`sui-rpc-api` PR #28721 / Sui 1.85.1):
the protobuf `mutability` enum (`1 = Immutable`, `2 = Mutable`, `3 = NonExclusiveWrite`)
takes strict precedence over the legacy `mutable : Option Bool` field.
Returns BCS `SharedObjectMutability` tag (`0 = Immutable`, `1 = Mutable`, `2 = NonExclusiveWrite`). -/
def statedSharedMutability (mutabilityEnum : Option UInt8) (legacyMutable : Option Bool) : Option UInt8 :=
  match mutabilityEnum with
  | some 1 => some 0
  | some 2 => some 1
  | some 3 => some 2
  | _ =>
    match legacyMutable with
    | some true => some 1
    | some false => some 0
    | none => none

private def argUsesInput (a : Sui.Exec.Argument) (inputIdx : Nat) : Bool :=
  match a with
  | .input i => i == inputIdx
  | _ => false

/-- Resolves the BCS `SharedObjectMutability` tag (`0 = Immutable`, `1 = Mutable`,
`2 = NonExclusiveWrite`) for shared input `inputIdx`:
- Honors an explicit `statedSharedMutability` whenever present.
- Otherwise infers `Mutable (1)` if `inputIdx` is used in `SplitCoins`, `MergeCoins`,
  `MakeMoveVec`, or as a transferred object (non-recipient argument) in `TransferObjects`
  (`sui-rpc-api` PR #28721), and `Immutable (0)` otherwise. -/
def resolveSharedMutability (cmds : Array Sui.Exec.Command) (inputIdx : Nat)
    (stated : Option UInt8) : UInt8 :=
  match stated with
  | some m => m
  | none => Id.run do
    for i in [0:cmds.size] do
      match cmds[i]! with
      | .splitCoins coin amts =>
        if argUsesInput coin inputIdx then return 1
        for a in amts do
          if argUsesInput a inputIdx then return 1
      | .mergeCoins dst srcs =>
        if argUsesInput dst inputIdx then return 1
        for a in srcs do
          if argUsesInput a inputIdx then return 1
      | .makeMoveVec _ elems =>
        for a in elems do
          if argUsesInput a inputIdx then return 1
      | .transferObjects objs _ =>
        -- Recipient position (`rec`) does not force mutability; only transferred objects do.
        for a in objs do
          if argUsesInput a inputIdx then return 1
      | _ => ()
    return 0

private def pushCommand (b : ByteArray) (cmd : Sui.Exec.Command) : ByteArray := Id.run do
  match cmd with
  | .moveCall pkg modName fnName typeArgs args =>
    let mut out := Sui.Exec.pushStr (Sui.Exec.pushStr ((b.push 0) ++ pkg) modName) fnName
    out := Sui.Exec.pushUleb out typeArgs.size
    for tb in typeArgs do
      out := out ++ tb
    return pushVecArgument out args
  | .transferObjects objs rec =>
    let b1 := pushVecArgument (b.push 1) objs
    return pushArgument b1 rec
  | .splitCoins coin amts =>
    let b1 := pushArgument (b.push 2) coin
    return pushVecArgument b1 amts
  | .mergeCoins dst srcs =>
    let b1 := pushArgument (b.push 3) dst
    return pushVecArgument b1 srcs
  | .publish mods deps =>
    let mut out := Sui.Exec.pushUleb (b.push 4) mods.size
    for m in mods do
      out := Sui.Exec.pushBytes out m
    out := Sui.Exec.pushUleb out deps.size
    for d in deps do
      out := out ++ d
    return out
  | .makeMoveVec optTy elems =>
    let b1 := match optTy with
      | none => (b.push 5).push 0
      | some tb => ((b.push 5).push 1) ++ tb
    return pushVecArgument b1 elems
  | .upgrade mods deps pkg ticket =>
    let mut out := Sui.Exec.pushUleb (b.push 6) mods.size
    for m in mods do
      out := Sui.Exec.pushBytes out m
    out := Sui.Exec.pushUleb out deps.size
    for d in deps do
      out := out ++ d
    out := out ++ pkg
    return pushArgument out ticket

/-- Encodes a `ProgrammableTransaction` inside `TransactionData::V1` (`Expiration::None`)
in canonical BCS, round-tripping directly with `Sui.Exec.parseTxData`. -/
def encodeProgrammableTxDataV1 (pt : Sui.Exec.ProgrammableTransaction)
    (sender : ByteArray) (gasData : Sui.Exec.GasData) : ByteArray := Id.run do
  let mut b := (ByteArray.emptyWithCapacity 256 |>.push 0).push 0 -- V1, ProgrammableTransaction
  b := Sui.Exec.pushUleb b pt.inputs.size
  for inp in pt.inputs do
    b := pushCallArg b inp
  b := Sui.Exec.pushUleb b pt.commands.size
  for cmd in pt.commands do
    b := pushCommand b cmd
  b := b ++ sender
  b := Sui.Exec.pushUleb b gasData.payment.size
  for gp in gasData.payment do
    b := Sui.Exec.pushObjRef b gp
  b := b ++ gasData.owner
  b := Fast.push64 b gasData.price
  b := Fast.push64 b gasData.budget
  b := b.push 0 -- TransactionExpiration::None
  return b

-- ============================================================================
-- Automatic Gas-Coin Selection (`selectGasCoins`)
-- ============================================================================

/-- An owned SUI coin candidate available for gas payment. -/
structure OwnedGasCoin where
  objectId : ByteArray
  version : UInt64
  digest : ByteArray
  owner : ByteArray
  balance : UInt64
  deriving Inhabited

def OwnedGasCoin.toObjRef (c : OwnedGasCoin) : Sui.Exec.ObjRef :=
  ⟨c.objectId, c.version, c.digest⟩

/-- Selected gas coins and their exact saturating total balance. -/
structure GasSelection where
  coins : Array OwnedGasCoin
  totalBalance : UInt64
  deriving Inhabited

/-- Why automatic gas-coin selection failed. -/
inductive GasSelectError where
  | invalidMaxCoins
  | noEligibleCoins
  | insufficientGasBalance (required available : UInt64)
  | maxCoinsExceeded (limit : Nat) (required availableInLimit : UInt64)
  deriving Inhabited

/-- Result of `selectGasCoins`. -/
inductive GasSelectResult where
  | ok (selection : GasSelection)
  | err (reason : GasSelectError)
  deriving Inhabited

/-- Deterministic priority order for gas-coin selection: strictly larger balance first
(minimizing total coin count), tie-broken by ascending `objectId`. -/
def coinPrefersBefore (a b : OwnedGasCoin) : Bool :=
  if a.balance != b.balance then a.balance > b.balance
  else Sui.bytesLess a.objectId b.objectId

/-- Inserts one coin into a sorted array preserving `coinPrefersBefore` order. -/
def insertCoinSorted (arr : Array OwnedGasCoin) (c : OwnedGasCoin) : Array OwnedGasCoin := Id.run do
  let mut out : Array OwnedGasCoin := Array.emptyWithCapacity (arr.size + 1)
  let mut inserted := false
  for x in arr do
    if !inserted && coinPrefersBefore c x then
      out := out.push c
      inserted := true
    out := out.push x
  if !inserted then
    out := out.push c
  return out

/-- Deterministically sorts owned SUI coins by descending balance, then ascending `objectId`. -/
def sortCoinsDesc (arr : Array OwnedGasCoin) : Array OwnedGasCoin := Id.run do
  let mut out : Array OwnedGasCoin := Array.emptyWithCapacity arr.size
  for c in arr do
    out := insertCoinSorted out c
  return out

/-- Checks whether a coin with `id` is already present in `coins`. -/
def containsCoinId (coins : Array OwnedGasCoin) (id : ByteArray) : Bool := Id.run do
  for c in coins do
    if c.objectId == id then
      return true
  return false

/-- Automatic gas-coin selection:
Given `sender`'s owned SUI coins, non-gas excluded input object IDs, required `gasBudget`, and
`maxGasPaymentObjects` (clamped to `≤ 256`), deterministically sorts eligible coins by descending
balance (minimizing coin count) and selects a duplicate-free subset belonging to `sender` and
disjoint from `excludedIds` whose total balance covers `gasBudget`. -/
def selectGasCoins (sender : ByteArray) (ownedCoins : Array OwnedGasCoin)
    (excludedIds : Array ByteArray) (gasBudget : UInt64) (maxGasPaymentObjects : Nat) :
    GasSelectResult := Id.run do
  let cap := if maxGasPaymentObjects < maxGasPaymentObjectsHardCap
             then maxGasPaymentObjects else maxGasPaymentObjectsHardCap
  if gasBudget == 0 then
    return .ok ⟨#[], 0⟩
  if cap == 0 then
    return .err .invalidMaxCoins
  let sorted := sortCoinsDesc ownedCoins
  let mut selected : Array OwnedGasCoin := #[]
  let mut seenEligible : Array ByteArray := #[]
  let mut total : UInt64 := 0
  let mut eligibleTotal : UInt64 := 0
  let mut eligibleCount : Nat := 0
  for c in sorted do
    if c.owner == sender && c.balance > 0 && !(containsId excludedIds c.objectId) &&
       !(containsId seenEligible c.objectId) then
      seenEligible := seenEligible.push c.objectId
      eligibleCount := eligibleCount + 1
      eligibleTotal := satAdd64 eligibleTotal c.balance
      if total < gasBudget && selected.size < cap && !(containsCoinId selected c.objectId) then
        selected := selected.push c
        total := satAdd64 total c.balance
  if total >= gasBudget then
    return .ok ⟨selected, total⟩
  else if eligibleCount == 0 then
    return .err .noEligibleCoins
  else if eligibleTotal >= gasBudget then
    return .err (.maxCoinsExceeded cap gasBudget total)
  else
    return .err (.insufficientGasBalance gasBudget eligibleTotal)

-- ============================================================================
-- Gas Budget Estimation (`estimateGasBudget`)
-- ============================================================================

/-- Configuration parameters for `estimateGasBudget` matching `zui/src/rpc_exec/simulate.zig`. -/
structure GasEstimateConfig where
  referenceGasPrice : UInt64
  minGasBudget : UInt64
  maxGasBudget : UInt64
  /-- Safety overhead in gas units (default `1000`, matching Sui `1000 * rgp`). -/
  safetyOverheadUnits : UInt64
  /-- Per extra gas-object read cost in MIST (e.g. `40 * objReadPerByte * rgp`). -/
  perExtraGasObjCost : UInt64
  deriving Inhabited

def defaultGasEstimateConfig (rgp minBudget maxBudget : UInt64) : GasEstimateConfig :=
  let clampedMin := if minBudget > maxBudget then maxBudget else minBudget
  ⟨rgp, clampedMin, maxBudget, 1000, Move.Gas.u64MulSat 40 rgp⟩

/-- Computes a safe estimated gas budget from a dry-run `GasCostSummary`, adding the Sui
safety margin (`safetyOverheadUnits * rgp`) and extra gas-coin loading overhead, clamped
strictly into `[cfg.minGasBudget, cfg.maxGasBudget]`. -/
def estimateGasBudget (cfg : GasEstimateConfig) (gasUsed : Sui.Exec.GasCostSummary)
    (extraGasObjects : UInt64) : UInt64 :=
  let used := satAdd64 gasUsed.computationCost gasUsed.storageCost
  let net := if used >= gasUsed.storageRebate then used - gasUsed.storageRebate else 0
  let base := if gasUsed.computationCost >= net then gasUsed.computationCost else net
  let overhead := Move.Gas.u64MulSat cfg.safetyOverheadUnits cfg.referenceGasPrice
  let extraCost := Move.Gas.u64MulSat extraGasObjects cfg.perExtraGasObjCost
  let raw := satAdd64 (satAdd64 base overhead) extraCost
  let lo := if raw < cfg.minGasBudget then cfg.minGasBudget else raw
  if lo > cfg.maxGasBudget then cfg.maxGasBudget else lo

-- ============================================================================
-- Immutable Read-Only Store Snapshot (`StoreSnapshot`)
-- ============================================================================

/-- Immutable read-only snapshot of committed node state.
Passed strictly by value into `simulateWithGasSelection` and `devInspect` so committed state
is guaranteed never to be mutated. -/
structure StoreSnapshot where
  protocolVersion : Nat
  epoch : UInt64
  epochStartMs : UInt64
  referenceGasPrice : UInt64
  minGasBudget : UInt64
  maxGasBudget : UInt64
  maxGasPaymentObjects : Nat
  pkgs : Sui.Exec.PackageCache
  objs : Sui.Exec.ObjectTable
  ownedCoins : Array OwnedGasCoin
  denyList : DenyList
  congestion : CongestionTracker
  deriving Inhabited

def StoreSnapshot.init (pv : Nat) (epoch epochStartMs rgp : UInt64) : StoreSnapshot :=
  ⟨pv, epoch, epochStartMs, rgp, 2000, 50000000000, 256,
   PackageCache.empty, ObjectTable.empty, #[], DenyList.empty,
   CongestionTracker.init 0 defaultPerCommitMaxCost⟩

/-- Adds a raw BCS object to the snapshot (indexing `Coin<SUI>` address-owned objects into
`ownedCoins` and packages into `pkgs`). -/
def StoreSnapshot.putRawObject (snap : StoreSnapshot) (raw : ByteArray) : StoreSnapshot :=
  let objs' := snap.objs.putRaw raw
  let pkgs' := snap.pkgs.addObject raw snap.epoch
  let coins' :=
    match ObjectView.parse raw with
    | none => snap.ownedCoins
    | some v =>
      if !v.isPackage && v.moveObjTypeTag == 1 then
        match v.coinBalance, v.owner with
        | some bal, .address own => Id.run do
          let coin : OwnedGasCoin := ⟨v.id, v.version, v.digest, own, bal⟩
          let mut out : Array OwnedGasCoin := #[]
          let mut replaced := false
          for c in snap.ownedCoins do
            if !replaced && c.objectId == v.id then
              out := out.push coin
              replaced := true
            else
              out := out.push c
          if !replaced then out := out.push coin
          return out
        | _, _ => snap.ownedCoins
      else snap.ownedCoins
  { snap with objs := objs', pkgs := pkgs', ownedCoins := coins' }

/-- Convenience helper inserting a canonical BCS `GasCoin` (`Coin<SUI>`) into `snap`. -/
def StoreSnapshot.addGasCoin (snap : StoreSnapshot) (coinId owner : ByteArray)
    (version balance storageRebate : UInt64) : StoreSnapshot :=
  let raw := encodeGasCoinObjectBcs coinId owner version balance storageRebate Sui.Exec.zero32
  snap.putRawObject raw

def StoreSnapshot.withDenyList (snap : StoreSnapshot) (dl : DenyList) : StoreSnapshot :=
  { snap with denyList := dl }

def StoreSnapshot.withCongestion (snap : StoreSnapshot) (ct : CongestionTracker) : StoreSnapshot :=
  { snap with congestion := ct }

/-- Loads Move packages (e.g. Sui Framework `0x1`, `0x2`, `0x3` from genesis checkpoint `0.chk`)
into the snapshot's read-only package cache. -/
def StoreSnapshot.withPackagesFromCheckpoint (snap : StoreSnapshot) (blob : ByteArray) : StoreSnapshot :=
  { snap with pkgs := snap.pkgs.loadFromCheckpoint blob }

-- ============================================================================
-- Balance Changes, Event Decoding & Command Return Values
-- ============================================================================

/-- Net coin balance change for one `(owner, coinType)` pair across a simulated transaction. -/
structure BalanceChange where
  owner : ByteArray
  coinType : String
  isNegative : Bool
  magnitude : UInt64
  deriving Inhabited

/-- One typed BCS return value produced by a PTB command. -/
structure CommandReturnValue where
  bcsBytes : ByteArray
  typeTag : String
  deriving Inhabited

/-- Execution return values and mutable reference outputs of one PTB command. -/
structure CommandExecResult where
  commandIndex : Nat
  returnValues : Array CommandReturnValue
  mutableRefOutputs : Array CommandReturnValue
  deriving Inhabited

private structure CoinBucket where
  owner : ByteArray
  coinType : String
  inSum : UInt64
  outSum : UInt64
  deriving Inhabited

private def addCoinBucket (bs : Array CoinBucket) (owner : ByteArray) (coinType : String)
    (amt : UInt64) (isOut : Bool) : Array CoinBucket := Id.run do
  let mut out : Array CoinBucket := Array.emptyWithCapacity (bs.size + 1)
  let mut found := false
  for b in bs do
    if !found && b.owner == owner && b.coinType == coinType then
      out := out.push (if isOut then { b with outSum := satAdd64 b.outSum amt }
                       else { b with inSum := satAdd64 b.inSum amt })
      found := true
    else
      out := out.push b
  if !found then
    out := out.push (if isOut then ⟨owner, coinType, 0, amt⟩ else ⟨owner, coinType, amt, 0⟩)
  return out

/-- Derives per-`(owner, coinType)` balance changes comparing input objects vs written objects. -/
def computeBalanceChanges (inObjs : Array ByteArray)
    (writtenObjs : Array Sui.Exec.WrittenObject) : Array BalanceChange := Id.run do
  let mut buckets : Array CoinBucket := #[]
  for raw in inObjs do
    match ObjectView.parse raw with
    | none => pure ()
    | some v =>
      match v.coinBalance, v.coinInnerType, v.owner with
      | some bal, some innerTy, .address own =>
        let tyStr := "0x" ++ canonicalTypeTagString innerTy
        buckets := addCoinBucket buckets own tyStr bal false
      | _, _, _ => pure ()
  for w in writtenObjs do
    match ObjectView.parse w.bytes with
    | none => pure ()
    | some v =>
      match v.coinBalance, v.coinInnerType, v.owner with
      | some bal, some innerTy, .address own =>
        let tyStr := "0x" ++ canonicalTypeTagString innerTy
        buckets := addCoinBucket buckets own tyStr bal true
      | _, _, _ => pure ()
  let mut changes : Array BalanceChange := #[]
  for b in buckets do
    if b.outSum > b.inSum then
      changes := changes.push ⟨b.owner, b.coinType, false, b.outSum - b.inSum⟩
    else if b.inSum > b.outSum then
      changes := changes.push ⟨b.owner, b.coinType, true, b.inSum - b.outSum⟩
  return changes

/-- Decodes BCS `TransactionEvents` (`Vec<Event>`) into `Array Sui.Exec.TxEvent`. -/
def parseEventsBcs (evBcsOpt : Option ByteArray) : Array Sui.Exec.TxEvent := Id.run do
  match evBcsOpt with
  | none => return #[]
  | some b =>
    let n := Bcs.length b (Bcs.start 0)
    let mut c := n.cur
    if c.err != 0 then return #[]
    let mut out : Array Sui.Exec.TxEvent := #[]
    for _ in [0:n.val] do
      let rPkg := Sui.Exec.readFixed b c 32
      let rMod := Sui.Exec.readString b rPkg.cur
      let rSender := Sui.Exec.readFixed b rMod.cur 32
      let stStart := rSender.cur.pos
      let cSt := Sui.structTag b rSender.cur
      if cSt.err != 0 then return out
      let stBcs := b.extract stStart cSt.pos
      let rContents := Sui.Exec.readBytesVec b cSt
      c := rContents.cur
      if c.err != 0 then return out
      out := out.push ⟨rPkg.val, rMod.val, rSender.val, stBcs, rContents.val⟩
    return out

/-- Extracts newly created objects from `writtenObjs` that were not present in `inObjs`. -/
private def newlyCreatedObjects (inObjs : Array ByteArray)
    (writtenObjs : Array Sui.Exec.WrittenObject) : Array ObjectView := Id.run do
  let mut inIds : Array ByteArray := Array.emptyWithCapacity inObjs.size
  for raw in inObjs do
    match ObjectView.parse raw with
    | some v => inIds := inIds.push v.id
    | none => pure ()
  let mut created : Array ObjectView := #[]
  for w in writtenObjs do
    match ObjectView.parse w.bytes with
    | some v =>
      if !(containsId inIds v.id) then
        created := created.push v
    | none => pure ()
  return created

/-- Derives per-command `CommandExecResult` entries (return values + type tags + mutable ref
outputs) for a successfully executed PTB. -/
def deriveCommandResults (pt : Sui.Exec.ProgrammableTransaction)
    (inObjs : Array ByteArray) (writtenObjs : Array Sui.Exec.WrittenObject)
    (status : Sui.Exec.ExecutionStatus) : Array CommandExecResult := Id.run do
  if !status.isSuccess then
    return #[]
  let created := newlyCreatedObjects inObjs writtenObjs
  let mut createdCursor : Nat := 0
  let mut results : Array CommandExecResult := Array.emptyWithCapacity pt.commands.size
  for ci in [0:pt.commands.size] do
    let cmd := pt.commands[ci]!
    match cmd with
    | .splitCoins _ amts =>
      let mut rets : Array CommandReturnValue := Array.emptyWithCapacity amts.size
      for _ in [0:amts.size] do
        if createdCursor < created.size then
          let cv := created[createdCursor]!
          createdCursor := createdCursor + 1
          let tyTag := "0x" ++ canonicalTypeTagString cv.typeTagBcs
          rets := rets.push ⟨cv.contents, tyTag⟩
      results := results.push ⟨ci, rets, #[]⟩
    | .makeMoveVec optTy elems =>
      let elemTy := match optTy with
        | some tb => "0x" ++ canonicalTypeTagString tb
        | none => "unknown"
      let vecBcs := Sui.Exec.pushUleb ByteArray.empty elems.size
      results := results.push ⟨ci, #[⟨vecBcs, "vector<" ++ elemTy ++ ">"⟩], #[]⟩
    | .mergeCoins _ _ =>
      let mut muts : Array CommandReturnValue := #[]
      if writtenObjs.size > 0 then
        match ObjectView.parse writtenObjs[0]!.bytes with
        | some v => muts := muts.push ⟨v.contents, "0x" ++ canonicalTypeTagString v.typeTagBcs⟩
        | none => pure ()
      results := results.push ⟨ci, #[], muts⟩
    | .transferObjects _ _ =>
      results := results.push ⟨ci, #[], #[]⟩
    | .moveCall _ _ _ _ _ =>
      let mut rets : Array CommandReturnValue := #[]
      if createdCursor < created.size then
        let cv := created[createdCursor]!
        createdCursor := createdCursor + 1
        rets := rets.push ⟨cv.contents, "0x" ++ canonicalTypeTagString cv.typeTagBcs⟩
      results := results.push ⟨ci, rets, #[]⟩
    | .publish _ _ =>
      results := results.push ⟨ci, #[], #[]⟩
    | .upgrade _ _ _ _ =>
      results := results.push ⟨ci, #[], #[]⟩
  return results

-- ============================================================================
-- Helper: Collecting Excluded Non-Gas Inputs & Resolving Direct Input Objects
-- ============================================================================

/-- Collects all non-gas object IDs referenced in a PTB (excluded from automatic gas selection). -/
def ptbNonGasObjectIds (pt : Sui.Exec.ProgrammableTransaction) : Array ByteArray := Id.run do
  let mut ids : Array ByteArray := #[]
  for inp in pt.inputs do
    match inp with
    | .object (.immOrOwned ref) =>
      if !(Sui.Exec.isCoinReservationDigest ref.digest) then
        ids := ids.push ref.id
    | .object (.shared id _ _) =>
      ids := ids.push id
    | .object (.receiving ref) =>
      ids := ids.push ref.id
    | _ => pure ()
  return ids

/-- Collects exclusively accessed (mutable) shared object IDs for congestion clearing-price hints. -/
def ptbMutableSharedIds (pt : Sui.Exec.ProgrammableTransaction) : Array ByteArray := Id.run do
  let mut ids : Array ByteArray := #[]
  for inp in pt.inputs do
    match inp with
    | .object (.shared id _ mutFlag) =>
      if mutFlag == 1 then
        ids := ids.push id
    | _ => pure ()
  return ids

/-- Resolves all direct input objects (gas payment + PTB inputs) from a read-only `ObjectTable`
into `(directInputs, missingObjectId?)`. Never mutates the source table. -/
private def resolveDirectInputs (objs : Sui.Exec.ObjectTable)
    (gasPayment : Array Sui.Exec.ObjRef) (pt : Sui.Exec.ProgrammableTransaction) :
    Array ByteArray × Option ByteArray := Id.run do
  let mut direct : Array ByteArray := #[]
  let mut seen : Array ByteArray := #[]
  for gp in gasPayment do
    if !(Sui.Exec.isCoinReservationDigest gp.digest) then
      match objs.get gp.id gp.version with
      | some raw =>
        if !(containsId seen gp.id) then
          seen := seen.push gp.id
          direct := direct.push raw
      | none =>
        match objs.getLatest gp.id with
        | some raw =>
          if !(containsId seen gp.id) then
            seen := seen.push gp.id
            direct := direct.push raw
        | none => return (direct, some gp.id)
  for inp in pt.inputs do
    match inp with
    | .object (.immOrOwned ref) =>
      if !(Sui.Exec.isCoinReservationDigest ref.digest) then
        match objs.get ref.id ref.version with
        | some raw =>
          if !(containsId seen ref.id) then
            seen := seen.push ref.id
            direct := direct.push raw
        | none =>
          match objs.getLatest ref.id with
          | some raw =>
            if !(containsId seen ref.id) then
              seen := seen.push ref.id
              direct := direct.push raw
          | none => return (direct, some ref.id)
    | .object (.shared id _ _) =>
      match objs.getLatest id with
      | some raw =>
        if !(containsId seen id) then
          seen := seen.push id
          direct := direct.push raw
      | none => return (direct, some id)
    | .object (.receiving ref) =>
      match objs.get ref.id ref.version with
      | some raw =>
        if !(containsId seen ref.id) then
          seen := seen.push ref.id
          direct := direct.push raw
      | none =>
        match objs.getLatest ref.id with
        | some raw =>
          if !(containsId seen ref.id) then
            seen := seen.push ref.id
            direct := direct.push raw
        | none => return (direct, some ref.id)
    | _ => pure ()
  return (direct, none)

-- ============================================================================
-- `SimulateTransaction` (`simulateWithGasSelection`)
-- ============================================================================

/-- Request payload for `simulateWithGasSelection`. -/
structure SimulateRequest where
  /-- Optional raw BCS `TransactionData`. When empty, `ptb` + `sender` + gas fields are used. -/
  txDataBcs : ByteArray
  sender : ByteArray
  ptb : Option Sui.Exec.ProgrammableTransaction
  gasOwner : Option ByteArray
  gasPrice : Option UInt64
  gasBudget : Option UInt64
  gasPayment : Array Sui.Exec.ObjRef
  doGasSelection : Bool
  verifyDenyList : Bool
  coinDenyPairs : Array CoinTransferPair
  deriving Inhabited

/-- Structured result returned by `simulateWithGasSelection`. -/
structure SimulateOutput where
  ok : Bool
  errMsg : String
  txDigest : ByteArray
  effectsBcs : ByteArray
  status : Sui.Exec.ExecutionStatus
  gasUsed : Sui.Exec.GasCostSummary
  estimatedGasBudget : UInt64
  suggestedGasPrice : UInt64
  selectedGasCoins : Array OwnedGasCoin
  balanceChanges : Array BalanceChange
  events : Array Sui.Exec.TxEvent
  returnValues : Array CommandExecResult
  writtenObjects : Array Sui.Exec.WrittenObject
  deriving Inhabited

private def simError (msg : String) (rgp : UInt64) : SimulateOutput :=
  ⟨false, msg, ByteArray.empty, ByteArray.empty, .success, Sui.Exec.GasCostSummary.zero,
   0, rgp, #[], #[], #[], #[], #[]⟩

private def denyViolationMsg (v : DenyViolation) : String :=
  match v with
  | .userTransactionsDisabled => "transaction denied: user transactions disabled"
  | .packagePublishDisabled => "transaction denied: package publish disabled"
  | .packageUpgradeDisabled => "transaction denied: package upgrade disabled"
  | .sharedObjectsDisabled => "transaction denied: shared objects disabled"
  | .deniedAddress _ => "transaction denied: address is on deny list"
  | .deniedPackage _ => "transaction denied: package is on deny list"
  | .deniedObject _ => "transaction denied: object is on deny list"
  | .coinGloballyPaused ct => "transaction denied: coin type globally paused: " ++ ct
  | .coinAddressDenied ct _ => "transaction denied: address denied for coin type: " ++ ct

/-- Simulates a programmable transaction on an isolated read-only copy of `snap` (never mutating
committed state!), performing optional Deny List v2 checks, gas budget estimation, automatic
gas-coin selection (`selectGasCoins`), full Move PTB execution (`Sui.Exec.executeTx`), balance
change derivation, event decoding, and command return-value extraction. -/
def simulateWithGasSelection (snap : StoreSnapshot) (req : SimulateRequest) : SimulateOutput := Id.run do
  -- 1. Decode or assemble TransactionDataV1
  let tdOpt : Option TransactionDataV1 :=
    if req.txDataBcs.size > 0 then
      Sui.Exec.parseTxData req.txDataBcs
    else
      match req.ptb with
      | none => none
      | some pt =>
        let own := match req.gasOwner with | some o => o | none => req.sender
        let gp := match req.gasPrice with | some p => p | none => snap.referenceGasPrice
        let gb := match req.gasBudget with | some b => b | none => 0
        some ⟨.programmable pt, req.sender, ⟨req.gasPayment, own, gp, gb⟩⟩
  let mut td0 : TransactionDataV1 := default
  match tdOpt with
  | some t => td0 := t
  | none => return simError "failed to decode TransactionData" snap.referenceGasPrice
  let mut pt : ProgrammableTransaction := default
  match td0.kind with
  | .programmable p => pt := p
  | _ => return simError "simulate does not support system transactions" snap.referenceGasPrice

  -- 2. Deny List v2 check before any gas selection / execution
  if req.verifyDenyList then
    let dInp := extractDenyCheckInput td0 req.coinDenyPairs
    match checkDenyList snap.denyList dInp with
    | some v => return simError (denyViolationMsg v) snap.referenceGasPrice
    | none => pure ()

  -- 3. Suggested gas price from congestion tracker (clearing price of mutable shared inputs)
  let sharedMut := ptbMutableSharedIds pt
  let suggestedPrice :=
    match snap.congestion.suggestedGasPrice sharedMut with
    | some p => if p > snap.referenceGasPrice then p else snap.referenceGasPrice
    | none => snap.referenceGasPrice
  let effGasPrice := if td0.gasData.price == 0 then suggestedPrice else td0.gasData.price
  if effGasPrice < snap.referenceGasPrice then
    return simError "gas price below reference gas price" suggestedPrice

  let estCfg := defaultGasEstimateConfig snap.referenceGasPrice snap.minGasBudget snap.maxGasBudget
  let mut finalPayment := td0.gasData.payment
  let mut finalBudget := td0.gasData.budget
  let mut selectedCoins : Array OwnedGasCoin := #[]
  let mut estBudget : UInt64 := finalBudget

  -- 4. Automatic gas budget estimation & gas-coin selection when requested & payment omitted
  if req.doGasSelection && finalPayment.size == 0 then
    -- Dry-run with a temporary virtual mock gas coin on an isolated overlay to estimate gas cost
    let mockRaw := encodeMockGasCoin td0.gasData.owner
    let mockDig := Sui.Exec.objDigest mockRaw
    let mockRef : ObjRef := ⟨mockGasCoinId, 1, mockDig⟩
    let estGasData : GasData := ⟨#[mockRef], td0.gasData.owner, effGasPrice, snap.maxGasBudget⟩
    let estTxBcs := encodeProgrammableTxDataV1 pt td0.sender estGasData
    let estObjs := snap.objs.putVersion mockGasCoinId 1 mockRaw
    let (estDirect, estMiss) := resolveDirectInputs estObjs #[mockRef] pt
    match estMiss with
    | some _ => return simError "missing input object during gas estimation" suggestedPrice
    | none => pure ()
    let estEnv : ReplayEnv := ⟨snap.protocolVersion, snap.epoch, snap.epochStartMs,
                               snap.referenceGasPrice, snap.pkgs, estObjs⟩
    let estRes := Sui.Exec.executeTx estEnv estTxBcs estDirect
    if !estRes.supported then
      return simError ("estimation unsupported: " ++ estRes.unsupportedReason) suggestedPrice
    let computedBudget := estimateGasBudget estCfg estRes.gasUsed 0
    let targetBudget := if finalBudget == 0 then computedBudget else finalBudget
    let excluded := ptbNonGasObjectIds pt
    match selectGasCoins td0.gasData.owner snap.ownedCoins excluded targetBudget snap.maxGasPaymentObjects with
    | .err .invalidMaxCoins =>
      return simError "invalid max gas payment objects limit" suggestedPrice
    | .err .noEligibleCoins =>
      return simError "no eligible SUI gas coins found for sender" suggestedPrice
    | .err (.insufficientGasBalance reqB availB) =>
      return simError ("insufficient gas balance: required " ++ toString reqB ++ ", available " ++ toString availB) suggestedPrice
    | .err (.maxCoinsExceeded lim _ _) =>
      return simError ("gas budget exceeds balance of top " ++ toString lim ++ " coins") suggestedPrice
    | .ok sel =>
      selectedCoins := sel.coins
      let extraObjs : UInt64 := if sel.coins.size > 1 then (sel.coins.size - 1).toUInt64 else 0
      let refinedBudget := if finalBudget == 0 then estimateGasBudget estCfg estRes.gasUsed extraObjs else finalBudget
      if sel.totalBalance < refinedBudget then
        return simError "selected gas coins do not cover refined estimated budget" suggestedPrice
      estBudget := refinedBudget
      finalBudget := refinedBudget
      let mut refs : Array ObjRef := Array.emptyWithCapacity sel.coins.size
      for c in sel.coins do
        refs := refs.push c.toObjRef
      finalPayment := refs
  else if finalBudget == 0 then
    finalBudget := snap.maxGasBudget
    estBudget := snap.maxGasBudget

  -- 5. Build final TransactionData BCS & execute on isolated read-only copy of `snap.objs`
  let finalGasData : GasData := ⟨finalPayment, td0.gasData.owner, effGasPrice, finalBudget⟩
  let finalTxBcs :=
    if req.txDataBcs.size > 0 && !(req.doGasSelection && td0.gasData.payment.size == 0) &&
       td0.gasData.price == effGasPrice && td0.gasData.budget == finalBudget then
      req.txDataBcs
    else
      encodeProgrammableTxDataV1 pt td0.sender finalGasData
  let (directInputs, missOpt) := resolveDirectInputs snap.objs finalPayment pt
  match missOpt with
  | some _ => return simError "referenced input or gas object not found in snapshot" suggestedPrice
  | none => pure ()
  let simEnv : ReplayEnv := ⟨snap.protocolVersion, snap.epoch, snap.epochStartMs,
                             snap.referenceGasPrice, snap.pkgs, snap.objs⟩
  let res := Sui.Exec.executeTx simEnv finalTxBcs directInputs
  if !res.supported then
    return simError ("simulation unsupported: " ++ res.unsupportedReason) suggestedPrice
  let finalEst :=
    if estBudget == 0 then estimateGasBudget estCfg res.gasUsed 0 else estBudget
  let balChanges := computeBalanceChanges directInputs res.writtenObjects
  let events := parseEventsBcs res.eventsBcs
  let retVals := deriveCommandResults pt directInputs res.writtenObjects res.status
  return ⟨true, "", Sui.Exec.txDataDigest finalTxBcs, res.effectsBcs, res.status, res.gasUsed,
          finalEst, suggestedPrice, selectedCoins, balChanges, events, retVals, res.writtenObjects⟩

/-- Explicit state-threaded wrapper proving `simulateWithGasSelection` never modifies the
committed `StoreSnapshot`. -/
def simulateOnStore (snap : StoreSnapshot) (req : SimulateRequest) :
    SimulateOutput × StoreSnapshot :=
  (simulateWithGasSelection snap req, snap)

-- ============================================================================
-- `DevInspectTransactionBlock` (`devInspect`)
-- ============================================================================

/-- Request payload for `devInspect` (note: takes NO user signatures, matching Sui
`devInspectTransactionBlock` which bypasses sender signature verification). -/
structure DevInspectRequest where
  sender : ByteArray
  ptb : Sui.Exec.ProgrammableTransaction
  gasPrice : Option UInt64
  gasBudget : Option UInt64
  gasSponsor : Option ByteArray
  /-- Optional gas payment refs; if omitted or referencing missing/zero-balance dummy coins,
  `devInspect` automatically synthesizes a virtual sponsor gas coin in an isolated overlay. -/
  gasPayment : Array Sui.Exec.ObjRef
  deriving Inhabited

/-- Structured output returned by `devInspect`. -/
structure DevInspectResult where
  ok : Bool
  errMsg : String
  status : Sui.Exec.ExecutionStatus
  effectsBcs : ByteArray
  results : Array CommandExecResult
  events : Array Sui.Exec.TxEvent
  gasUsed : Sui.Exec.GasCostSummary
  usedVirtualGasCoin : Bool
  writtenObjects : Array Sui.Exec.WrittenObject
  deriving Inhabited

private def devInspectError (msg : String) (usedVirtual : Bool) : DevInspectResult :=
  ⟨false, msg, .success, ByteArray.empty, #[], #[], Sui.Exec.GasCostSummary.zero, usedVirtual, #[]⟩

/-- Checks whether every provided gas payment ref resolves in `objs` to a positive-balance coin. -/
def hasValidFundedGasPayment (objs : Sui.Exec.ObjectTable)
    (gasPayment : Array Sui.Exec.ObjRef) : Bool := Id.run do
  if gasPayment.size == 0 then return false
  let mut total : UInt64 := 0
  for gp in gasPayment do
    match objs.get gp.id gp.version with
    | none => return false
    | some raw =>
      match ObjectView.parse raw with
      | none => return false
      | some v =>
        match v.coinBalance with
        | none => return false
        | some bal => total := satAdd64 total bal
  return total > 0

/-- `DevInspectTransactionBlock`: read-only PTB inspection bypassing sender signature verification
and allowing empty or dummy/zero-value gas payment (synthesizing a virtual sponsor gas coin of
`mockGasCoinValue = 1_000_000_000_000_000_000` MIST in an isolated read-only overlay).
Guaranteed never to mutate the committed `StoreSnapshot`. -/
def devInspect (snap : StoreSnapshot) (req : DevInspectRequest) : DevInspectResult := Id.run do
  let sponsor := match req.gasSponsor with | some s => s | none => req.sender
  let gasPrice := match req.gasPrice with
    | some p => if p < snap.referenceGasPrice then snap.referenceGasPrice else p
    | none => snap.referenceGasPrice
  let gasBudget := match req.gasBudget with
    | some b =>
      if b == 0 then snap.maxGasBudget
      else if b > snap.maxGasBudget then snap.maxGasBudget
      else b
    | none => snap.maxGasBudget

  let needVirtual := !(hasValidFundedGasPayment snap.objs req.gasPayment)
  let mut overlayObjs := snap.objs
  let mut effPayment := req.gasPayment
  if needVirtual then
    let mockRaw := encodeMockGasCoin sponsor
    let mockDig := Sui.Exec.objDigest mockRaw
    let mockRef : ObjRef := ⟨mockGasCoinId, 1, mockDig⟩
    overlayObjs := overlayObjs.putVersion mockGasCoinId 1 mockRaw
    effPayment := #[mockRef]

  let gasData : GasData := ⟨effPayment, sponsor, gasPrice, gasBudget⟩
  let txBcs := encodeProgrammableTxDataV1 req.ptb req.sender gasData
  let (directInputs, missOpt) := resolveDirectInputs overlayObjs effPayment req.ptb
  match missOpt with
  | some _ => return devInspectError "referenced input object not found in snapshot" needVirtual
  | none => pure ()

  let env : ReplayEnv := ⟨snap.protocolVersion, snap.epoch, snap.epochStartMs,
                          snap.referenceGasPrice, snap.pkgs, overlayObjs⟩
  let res := Sui.Exec.executeTx env txBcs directInputs
  if !res.supported then
    return devInspectError ("devInspect unsupported: " ++ res.unsupportedReason) needVirtual

  let events := parseEventsBcs res.eventsBcs
  let cmdResults := deriveCommandResults req.ptb directInputs res.writtenObjects res.status
  return ⟨true, "", res.status, res.effectsBcs, cmdResults, events, res.gasUsed,
          needVirtual, res.writtenObjects⟩

/-- Explicit state-threaded wrapper proving `devInspect` never modifies the committed
`StoreSnapshot`. -/
def devInspectOnStore (snap : StoreSnapshot) (req : DevInspectRequest) :
    DevInspectResult × StoreSnapshot :=
  (devInspect snap req, snap)

end RpcExec
end Sui
