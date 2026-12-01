import Fast
import Encoding.Bcs
import Crypto.Blake2b
import Sui.Types
import Sui.Protocol
import Sui.ExecGas
import Move.Format
import Move.Gas
import Move.Value
import Move.Loader
import Move.ObjectRuntime
import Move.Natives
import Move.Vm

/-!
# Sui System Transaction Executor

Exact port of `zui/src/exec/{ccp.zig, system/{root,store,genesis,settlement,movecall,epoch}.zig}`:
* `ConsensusCommitPrologue` (V1, V2, V3, V4) — Effects V1 & V2
* `Genesis` — raw object creation at lamport version 1, Effects V1
* `ProgrammableSystemTransaction` — native accumulator settlement (`settlement_prologue`,
  `settle_u128`, `settle_events`, `record_accumulator_object_changes`)
* `RandomnessStateUpdate` & `AuthenticatorStateUpdate` — unmetered Move VM calls into `0x2`
* `EndOfEpochTransaction` & `ChangeEpoch` — system PTB (`advance_epoch`, `expire_jwks`,
  `store_execution_time_estimates[_v2]`, `write_accumulator_storage_cost`, `*::create`,
  `bridge::*`, system package upgrades, unmetered storage rebate conservation into `0x5`)
-/

namespace Sui
namespace Exec

open Move.Format
open Move.Value
open Move.Loader
open Move.ObjectRuntime
open Move.Natives
open Move.Vm

-- ============================================================================
-- System Execution Outcome
-- ============================================================================

structure SysOutput where
  effectsBcs : ByteArray
  eventsBcs : Option ByteArray
  written : Array WrittenObject
  missed : Array Move.ObjectRuntime.MissedObject
  deriving Inhabited

inductive SysOutcome where
  | done (out : SysOutput)
  | unsupported (reason : String)
  deriving Inhabited

-- ============================================================================
-- Shared System Store (`zui/src/exec/system/store.zig`)
-- ============================================================================

structure SysWrite where
  id : ByteArray
  header : ByteArray
  contents : ByteArray
  ownerBcs : ByteArray
  rebate : UInt64
  bytes : ByteArray
  deriving Inhabited

structure SysMeta where
  id : ByteArray
  version : UInt64
  raw : ByteArray
  ownerBcs : ByteArray
  rebate : UInt64
  prevTx : ByteArray
  deriving Inhabited

def SysMeta.ofView (v : ObjectView) : SysMeta :=
  ⟨v.id, v.version, v.raw, v.ownerBytes, v.storageRebate, v.prevTx⟩

structure SysPkgWrite where
  id : ByteArray
  bytes : ByteArray
  old : Option ByteArray
  deriving Inhabited

/-- Input access mode: `0 = read`, `1 = mutable`, `2 = nonExclusive`. -/
structure SysInput where
  view : ObjectView
  access : UInt8
  shared : Bool
  deriving Inhabited

structure SysStore where
  pv : Nat
  epoch : UInt64
  txDigest : ByteArray
  inputs : Array SysInput
  deps : Array ByteArray
  maxVersion : UInt64
  written : Array SysWrite
  modified : Array ByteArray
  created : Array ByteArray
  deleted : Array ByteArray
  loaded : Array SysMeta
  packages : Array SysPkgWrite
  missed : Array Move.ObjectRuntime.MissedObject
  deriving Inhabited

def SysStore.init (pv : Nat) (epoch : UInt64) (txDigest : ByteArray) : SysStore :=
  ⟨pv, epoch, txDigest, #[], #[], 0, #[], #[], #[], #[], #[], #[], #[]⟩

private def idInArray (arr : Array ByteArray) (id : ByteArray) : Bool := Id.run do
  for i in [0:arr.size] do
    if bytesEq arr[i]! id then return true
  return false

private def addIdUnique (arr : Array ByteArray) (id : ByteArray) : Array ByteArray :=
  if idInArray arr id then arr else arr.push id

private def removeIdFrom (arr : Array ByteArray) (id : ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity arr.size
  for i in [0:arr.size] do
    if !(bytesEq arr[i]! id) then out := out.push arr[i]!
  return out

def SysStore.findInput (s : SysStore) (id : ByteArray) : Option Nat := Id.run do
  for i in [0:s.inputs.size] do
    if bytesEq s.inputs[i]!.view.id id then return some i
  return none

def SysStore.findWritten (s : SysStore) (id : ByteArray) : Option Nat := Id.run do
  for i in [0:s.written.size] do
    if bytesEq s.written[i]!.id id then return some i
  return none

def SysStore.findLoaded (s : SysStore) (id : ByteArray) : Option Nat := Id.run do
  for i in [0:s.loaded.size] do
    if bytesEq s.loaded[i]!.id id then return some i
  return none

def SysStore.findPkgWrite (s : SysStore) (id : ByteArray) : Option Nat := Id.run do
  for i in [0:s.packages.size] do
    if bytesEq s.packages[i]!.id id then return some i
  return none

def SysStore.addInput (s : SysStore) (raw : ByteArray) (access : UInt8) : Option SysStore :=
  match ObjectView.parse raw with
  | none => none
  | some v =>
    let ob := v.ownerBytes
    let isShared := ob.size == 9 && ob[0]! == 2
    let mv := if !v.isPackage && v.version > s.maxVersion then v.version else s.maxVersion
    let deps1 := s.deps.push v.prevTx
    let inputs1 :=
      match s.findInput v.id with
      | some idx =>
        let old := s.inputs[idx]!
        let acc : UInt8 := if access == 1 || old.access == 1 then 1 else if access == 2 || old.access == 2 then 2 else 0
        s.inputs.set! idx ⟨v, acc, isShared⟩
      | none => s.inputs.push ⟨v, access, isShared⟩
    some { s with inputs := inputs1, deps := deps1, maxVersion := mv }

def SysStore.addPackageDep (s : SysStore) (raw : ByteArray) : SysStore :=
  match ObjectView.parse raw with
  | none => s
  | some v => { s with deps := s.deps.push v.prevTx }

def SysStore.addLoadedChild (s : SysStore) (raw : ByteArray) : SysStore :=
  match ObjectView.parse raw with
  | none => s
  | some v =>
    let m := SysMeta.ofView v
    let loaded1 :=
      match s.findLoaded v.id with
      | some idx => s.loaded.set! idx m
      | none => s.loaded.push m
    { s with loaded := loaded1 }

/-- `kind`: 0 = modified, 1 = created, 2 = unwrapped. -/
def SysStore.putWrite (s : SysStore) (w : SysWrite) (kind : UInt8) : SysStore :=
  let ws :=
    match s.findWritten w.id with
    | some idx => s.written.set! idx w
    | none => s.written.push w
  let mod1 := if kind == 0 then addIdUnique s.modified w.id else s.modified
  let cr1 := if kind == 1 then addIdUnique s.created w.id else s.created
  { s with written := ws, modified := mod1, created := cr1 }

def SysStore.putDelete (s : SysStore) (id : ByteArray) (wasExisted : Bool) : SysStore :=
  let mod1 := if wasExisted then addIdUnique s.modified id else s.modified
  let del1 := addIdUnique s.deleted id
  { s with modified := mod1, deleted := del1 }

def SysStore.putUpgradePackage (s : SysStore) (id bytes old : ByteArray) : SysStore :=
  let ps :=
    match s.findPkgWrite id with
    | some idx => s.packages.set! idx ⟨id, bytes, some old⟩
    | none => s.packages.push ⟨id, bytes, some old⟩
  { s with packages := ps, modified := addIdUnique s.modified id }

def SysStore.putCreatePackage (s : SysStore) (id bytes : ByteArray) : SysStore :=
  let ps :=
    match s.findPkgWrite id with
    | some idx => s.packages.set! idx ⟨id, bytes, none⟩
    | none => s.packages.push ⟨id, bytes, none⟩
  { s with packages := ps, created := addIdUnique s.created id }

def SysStore.inputAsWrite (v : ObjectView) : SysWrite :=
  ⟨v.id, v.header, v.contents, v.ownerBytes, 0, ByteArray.empty⟩

def SysStore.modifiedAt (s : SysStore) (id : ByteArray) : Option SysMeta :=
  if !(idInArray s.modified id) then none
  else
    match s.findInput id with
    | some idx =>
      if s.inputs[idx]!.access == 1 then some (SysMeta.ofView s.inputs[idx]!.view)
      else
        match s.findLoaded id with
        | some li => some s.loaded[li]!
        | none => none
    | none =>
      match s.findLoaded id with
      | some li => some s.loaded[li]!
      | none =>
        match s.findPkgWrite id with
        | some pi =>
          match s.packages[pi]!.old with
          | some oldRaw =>
            match ObjectView.parse oldRaw with
            | some ov => some (SysMeta.ofView ov)
            | none => none
          | none => none
        | none => none

private def flagBool (pv : Nat) (name : String) : Bool :=
  match Sui.Protocol.lookupFeature pv name with
  | some b => b
  | none => false

private def deletedDigest32 : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do b := b.push 99
  return b

private def wrappedDigest32 : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do b := b.push 88
  return b

def SysStore.intoEffectsWith (s0 : SysStore) (eventsBcs : Option ByteArray) (status : ExecutionStatus) : SysOutcome := Id.run do
  let mut s := s0
  -- 1. Non-exclusive write inputs must be unchanged; drop their writes
  for i in [0:s.inputs.size] do
    let inp := s.inputs[i]!
    if inp.access == 2 then
      match s.findWritten inp.view.id with
      | none => return .unsupported "non-exclusive write input deleted"
      | some wi =>
        let w := s.written[wi]!
        if !(bytesEq w.header inp.view.header && bytesEq w.contents inp.view.contents && bytesEq w.ownerBcs inp.view.ownerBytes) then
          return .unsupported "non-exclusive write input modified"
        let mut ws1 : Array SysWrite := Array.emptyWithCapacity (s.written.size - 1)
        for j in [0:s.written.size] do
          if j != wi then ws1 := ws1.push s.written[j]!
        s := { s with written := ws1, modified := removeIdFrom s.modified inp.view.id }

  -- 2. ensure_active_inputs_mutated
  for i in [0:s.inputs.size] do
    let inp := s.inputs[i]!
    if inp.access == 1 && !(idInArray s.modified inp.view.id) then
      s := s.putWrite (SysStore.inputAsWrite inp.view) 0

  -- 3. collect_storage_and_rebate (unmetered)
  let mut unmetered : UInt64 := 0
  let mut wsNew : Array SysWrite := Array.emptyWithCapacity s.written.size
  for i in [0:s.written.size] do
    let w := s.written[i]!
    let oldReb : UInt64 := match s.modifiedAt w.id with | some m => m.rebate | none => 0
    unmetered := unmetered + oldReb
    wsNew := wsNew.push { w with rebate := 0 }
  s := { s with written := wsNew }
  for i in [0:s.packages.size] do
    match s.packages[i]!.old with
    | some oldRaw =>
      match ObjectView.parse oldRaw with
      | some ov => unmetered := unmetered + ov.storageRebate
      | none => ()
    | none => ()
  for i in [0:s.modified.size] do
    let id := s.modified[i]!
    if (s.findWritten id).isNone && (s.findPkgWrite id).isNone then
      match s.modifiedAt id with
      | some m => unmetered := unmetered + m.rebate
      | none => ()

  -- 4. conserve_unmetered_storage_rebate into 0x5
  if unmetered != 0 then
    match s.findWritten idSystemState with
    | some wi =>
      let w := s.written[wi]!
      s := { s with written := s.written.set! wi { w with rebate := unmetered }, modified := addIdUnique s.modified idSystemState }
    | none =>
      match s.findInput idSystemState with
      | none => return .unsupported "unmetered storage rebate without 0x5 among inputs"
      | some ii =>
        let w0 := SysStore.inputAsWrite s.inputs[ii]!.view
        s := s.putWrite { w0 with rebate := unmetered } 0

  -- 5. update_version_and_previous_tx
  let lamport : UInt64 := s.maxVersion + 1
  let reshareSame := flagBool s.pv "reshare_at_same_initial_version"
  let mut wsFinal : Array SysWrite := Array.emptyWithCapacity s.written.size
  for i in [0:s.written.size] do
    let mut w := s.written[i]!
    if w.ownerBcs.size == 9 && w.ownerBcs[0]! == 2 then
      if idInArray s.created w.id then
        w := { w with ownerBcs := Fast.push64 (ByteArray.empty.push 2) lamport }
      else if reshareSame then
        match s.findInput w.id with
        | some ii =>
          let io := s.inputs[ii]!.view.ownerBytes
          if io.size == 9 && io[0]! == 2 then
            w := { w with ownerBcs := io }
        | none => ()
    let rawObj := encodeMoveObjectBcs w.header lamport w.contents w.ownerBcs s.txDigest w.rebate
    wsFinal := wsFinal.push { w with bytes := rawObj }
  s := { s with written := wsFinal }

  -- 6. Dependencies
  let disableDeps := flagBool s.pv "disable_effects_tx_dependencies"
  let mut deps : Array ByteArray := #[]
  if !disableDeps then
    let mut rawDeps : Array ByteArray := Array.emptyWithCapacity s.deps.size
    for i in [0:s.deps.size] do
      if !(isZero32 s.deps[i]!) then rawDeps := rawDeps.push s.deps[i]!
    deps := sortUniqueIds rawDeps

  let evDigOpt : Option ByteArray := match eventsBcs with | some e => some (evDigest e) | none => none

  -- Collect written objects output array
  let mut outWritten : Array WrittenObject := Array.emptyWithCapacity (s.written.size + s.packages.size)
  for i in [0:s.written.size] do
    outWritten := outWritten.push ⟨s.written[i]!.id, s.written[i]!.bytes⟩
  for i in [0:s.packages.size] do
    outWritten := outWritten.push ⟨s.packages[i]!.id, s.packages[i]!.bytes⟩

  let useV2 := (Sui.Protocol.execFeatures s.pv).enableEffectsV2
  if !useV2 then
    -- Effects V1
    let mut wIdsRaw : Array ByteArray := Array.emptyWithCapacity (s.written.size + s.packages.size)
    for i in [0:s.written.size] do wIdsRaw := wIdsRaw.push s.written[i]!.id
    for i in [0:s.packages.size] do wIdsRaw := wIdsRaw.push s.packages[i]!.id
    let wIds := sortUniqueIds wIdsRaw

    let mut dIdsRaw : Array ByteArray := #[]
    for i in [0:s.modified.size] do
      let id := s.modified[i]!
      if (s.findWritten id).isNone && (s.findPkgWrite id).isNone then dIdsRaw := dIdsRaw.push id
    for i in [0:s.deleted.size] do
      let id := s.deleted[i]!
      if !(idInArray s.modified id) then dIdsRaw := dIdsRaw.push id
    let dIds := sortUniqueIds dIdsRaw

    let mut mav : Array (ByteArray × UInt64) := #[]
    let mut createdArr : Array RefOwner := #[]
    let mut mutatedArr : Array RefOwner := #[]
    let mut unwrappedArr : Array RefOwner := #[]
    for i in [0:wIds.size] do
      let id := wIds[i]!
      let (objBytes, ownerBytes, ver) : ByteArray × ByteArray × UInt64 :=
        match s.findWritten id with
        | some wi => (s.written[wi]!.bytes, s.written[wi]!.ownerBcs, lamport)
        | none =>
          let pi := match s.findPkgWrite id with | some x => x | none => 0
          let pb := s.packages[pi]!.bytes
          (pb, ByteArray.empty.push 3, Bcs.u64At pb 33)
      let ro : RefOwner := ⟨⟨id, ver, objDigest objBytes⟩, ownerBytes⟩
      if idInArray s.modified id then
        match s.modifiedAt id with
        | some m => mav := mav.push (id, m.version)
        | none => ()
        mutatedArr := mutatedArr.push ro
      else if idInArray s.created id then
        createdArr := createdArr.push ro
      else
        unwrappedArr := unwrappedArr.push ro

    let mut deletedArr : Array ObjRef := #[]
    let mut unwrappedDelArr : Array ObjRef := #[]
    let mut wrappedArr : Array ObjRef := #[]
    for i in [0:dIds.size] do
      let id := dIds[i]!
      if idInArray s.modified id then
        match s.modifiedAt id with
        | some m => mav := mav.push (id, m.version)
        | none => ()
        if idInArray s.deleted id then
          deletedArr := deletedArr.push ⟨id, lamport, deletedDigest32⟩
        else
          wrappedArr := wrappedArr.push ⟨id, lamport, wrappedDigest32⟩
      else
        unwrappedDelArr := unwrappedDelArr.push ⟨id, lamport, deletedDigest32⟩

    let mut sharedArr : Array ObjRef := #[]
    for i in [0:s.inputs.size] do
      let inp := s.inputs[i]!
      if inp.shared then
        sharedArr := sharedArr.push ⟨inp.view.id, inp.view.version, inp.view.digest⟩

    let fx1 : EffectsV1 := ⟨status, s.epoch, GasCostSummary.zero, mav, sharedArr, s.txDigest,
      createdArr, mutatedArr, unwrappedArr, deletedArr, unwrappedDelArr, wrappedArr,
      zeroGasObjectV1, evDigOpt, deps⟩
    return .done ⟨fx1.encodeBcs, eventsBcs, outWritten, s.missed⟩

  -- Effects V2
  let mut allIdsRaw : Array ByteArray := #[]
  for i in [0:s.created.size] do allIdsRaw := allIdsRaw.push s.created[i]!
  for i in [0:s.deleted.size] do allIdsRaw := allIdsRaw.push s.deleted[i]!
  for i in [0:s.modified.size] do allIdsRaw := allIdsRaw.push s.modified[i]!
  for i in [0:s.written.size] do allIdsRaw := allIdsRaw.push s.written[i]!.id
  for i in [0:s.packages.size] do allIdsRaw := allIdsRaw.push s.packages[i]!.id
  let allIds := sortUniqueIds allIdsRaw

  let mut changes : Array ChangedObjectV2 := Array.emptyWithCapacity allIds.size
  for i in [0:allIds.size] do
    let id := allIds[i]!
    let inSt : ObjectIn :=
      match s.modifiedAt id with
      | some m => .exist m.version (objDigest m.raw) m.ownerBcs
      | none => .notExist
    let outSt : ObjectOut :=
      match s.findWritten id with
      | some wi =>
        let w := s.written[wi]!
        .objectWrite (objDigest w.bytes) w.ownerBcs
      | none =>
        match s.findPkgWrite id with
        | some pi =>
          let pb := s.packages[pi]!.bytes
          .packageWrite (Bcs.u64At pb 33) (objDigest pb)
        | none => .notExist
    let idOp : UInt8 :=
      if idInArray s.created id then 1
      else if idInArray s.deleted id then 2
      else 0
    changes := changes.push ⟨id, inSt, outSt, idOp⟩

  let mut unchanged : Array UnchangedConsensusEntry := #[]
  for i in [0:s.inputs.size] do
    let inp := s.inputs[i]!
    if inp.shared && !(idInArray allIds inp.view.id) then
      unchanged := unchanged.push ⟨inp.view.id, .readOnlyRoot inp.view.version inp.view.digest⟩

  let fx2 : EffectsV2 := ⟨status, s.epoch, GasCostSummary.zero, s.txDigest, none, evDigOpt,
    deps, lamport, changes, unchanged, none⟩
  return .done ⟨fx2.encodeBcs, eventsBcs, outWritten, s.missed⟩

def SysStore.intoFailure (s : SysStore) (status : ExecutionStatus) : SysOutcome :=
  let s1 := { s with written := #[], modified := #[], created := #[], deleted := #[], loaded := #[], packages := #[] }
  s1.intoEffectsWith none status

-- ============================================================================
-- 1. ConsensusCommitPrologue (V1, V2, V3, V4) — `zui/src/exec/ccp.zig`
-- ============================================================================

def ccpTimestamp (k : TransactionKind) : Option UInt64 :=
  match k with
  | .ccpV1 _ _ ts => some ts
  | .ccpV2 _ _ ts _ => some ts
  | .ccpV3 _ _ _ ts _ => some ts
  | .ccpV4 _ _ _ ts _ _ => some ts
  | _ => none

def execCcp (pv : Nat) (epoch : UInt64) (txDataRaw : ByteArray) (data : TransactionDataV1)
    (inputs : Array ByteArray) : SysOutcome := Id.run do
  let mut ts : UInt64 := 0
  match ccpTimestamp data.kind with
  | some t => ts := t
  | none => return .unsupported "not a consensus commit prologue"
  if inputs.size != 1 then
    return .unsupported "prologue with inputs besides Clock"
  let raw := inputs[0]!
  let mut v : ObjectView := default
  match ObjectView.parse raw with
  | some x => v := x
  | none => return .unsupported "invalid Clock object"
  if v.isPackage || !(bytesEq v.id idClock) || v.contentsLen != 40 then
    return .unsupported "Clock layout"
  let ob := v.ownerBytes
  if ob.size != 9 || ob[0]! != 2 then
    return .unsupported "Clock not shared"
  if v.storageRebate != 0 then
    return .unsupported "Clock with non-zero storage rebate"
  let txDig := txDataDigest txDataRaw
  let lamport := v.version + 1
  let newContents := Fast.push64 idClock ts
  let outBytes := encodeMoveObjectBcs v.header lamport newContents ob txDig 0
  let oldDig := v.digest
  let newDig := objDigest outBytes
  let disableDeps := flagBool pv "disable_effects_tx_dependencies"
  let prev := v.prevTx
  let deps : Array ByteArray := if disableDeps || isZero32 prev then #[] else #[prev]
  let written : Array WrittenObject := #[⟨idClock, outBytes⟩]
  if (Sui.Protocol.execFeatures pv).enableEffectsV2 then
    let ch : ChangedObjectV2 := ⟨idClock, .exist v.version oldDig ob, .objectWrite newDig ob, 0⟩
    let fx2 : EffectsV2 := ⟨.success, epoch, GasCostSummary.zero, txDig, none, none, deps, lamport, #[ch], #[], none⟩
    return .done ⟨fx2.encodeBcs, none, written, #[]⟩
  else
    let fx1 : EffectsV1 := ⟨.success, epoch, GasCostSummary.zero,
      #[(idClock, v.version)], #[⟨idClock, v.version, oldDig⟩], txDig,
      #[], #[⟨⟨idClock, lamport, newDig⟩, ob⟩], #[], #[], #[], #[],
      zeroGasObjectV1, none, deps⟩
    return .done ⟨fx1.encodeBcs, none, written, #[]⟩

-- ============================================================================
-- 2. Genesis — `zui/src/exec/system/genesis.zig`
-- ============================================================================

/-- Rewrite MoveObject version in raw `Data::Move` bytes to `lamport`. -/
private def patchGenesisMoveVersion (dataBcs : ByteArray) (lamport : UInt64) : Option (ByteArray × ByteArray) := Id.run do
  -- Parse Data::Move header to find version offset and contents id
  let t := Bcs.tag dataBcs (Bcs.start 0) 2
  if t.cur.err != 0 || t.val != 0 then return none
  let k := Bcs.tag dataBcs t.cur 6
  let mut c := k.cur
  if k.val == 0 then c := Sui.structTag dataBcs c
  else if k.val == 3 || k.val == 5 then c := Sui.typeTag dataBcs c
  c := Bcs.bool dataBcs c
  if c.err != 0 then return none
  let verAt := c.pos
  c := Bcs.u64 dataBcs c
  let nl := Bcs.length dataBcs c
  if nl.cur.err != 0 || nl.val < 32 || nl.cur.pos + nl.val > dataBcs.size then return none
  let id := dataBcs.extract nl.cur.pos (nl.cur.pos + 32)
  let out := (Fast.push64 (dataBcs.extract 0 verAt) lamport) ++ (dataBcs.extract (verAt + 8) dataBcs.size)
  return some (id, out)

def execGenesis (pv : Nat) (epoch : UInt64) (txDataRaw : ByteArray) (objs : Array GenesisObjectRaw) : SysOutcome := Id.run do
  if epoch != 0 then return .unsupported "genesis at non-zero epoch"
  if (Sui.Protocol.execFeatures pv).enableEffectsV2 then return .unsupported "genesis with effects V2"
  let txDig := txDataDigest txDataRaw
  let lamport : UInt64 := 1
  -- Deduplicate by id (last wins, matching Rust BTreeMap)
  let mut ids : Array ByteArray := #[]
  let mut raws : Array ByteArray := #[]
  let mut vers : Array UInt64 := #[]
  let mut owners : Array ByteArray := #[]
  let mut idx := IdIndex.empty
  for i in [0:objs.size] do
    let go := objs[i]!
    let mut ownerBcs := go.ownerBcs
    if ownerBcs.size == 9 && ownerBcs[0]! == 2 then
      ownerBcs := Fast.push64 (ByteArray.empty.push 2) lamport
    let mut id := zero32
    let mut dataPatched := ByteArray.empty
    let mut ver : UInt64 := 0
    if go.isPackage then
      if go.dataBcs.size < 41 then return .unsupported "short genesis package"
      id := go.dataBcs.extract 1 33
      dataPatched := go.dataBcs
      ver := Bcs.u64At go.dataBcs 33
    else
      match patchGenesisMoveVersion go.dataBcs lamport with
      | some (oid, d1) =>
        id := oid; dataPatched := d1; ver := lamport
      | none => return .unsupported "bad genesis Move object"
    let objBytes := Fast.push64 (pushDigest (dataPatched ++ ownerBcs) txDig) 0
    match idx.findWithKeys ids id with
    | some ei =>
      raws := raws.set! ei objBytes
      vers := vers.set! ei ver
      owners := owners.set! ei ownerBcs
    | none =>
      let ei := ids.size
      ids := ids.push id
      raws := raws.push objBytes
      vers := vers.push ver
      owners := owners.push ownerBcs
      idx := idx.putAllAlive ids id ei
  let sortedIds := sortUniqueIds ids
  let mut created : Array RefOwner := Array.emptyWithCapacity sortedIds.size
  let mut written : Array WrittenObject := Array.emptyWithCapacity sortedIds.size
  for i in [0:sortedIds.size] do
    let id := sortedIds[i]!
    let ei := match idx.findWithKeys ids id with | some x => x | none => 0
    let ob := raws[ei]!
    created := created.push ⟨⟨id, vers[ei]!, objDigest ob⟩, owners[ei]!⟩
    written := written.push ⟨id, ob⟩
  let fx1 : EffectsV1 := ⟨.success, 0, GasCostSummary.zero, #[], #[], txDig,
    created, #[], #[], #[], #[], #[], zeroGasObjectV1, none, #[]⟩
  return .done ⟨fx1.encodeBcs, none, written, #[]⟩

-- ============================================================================
-- 3. ProgrammableSystemTransaction — Accumulator Settlement (`settlement.zig`)
-- ============================================================================

private def accU128TypeBcs : ByteArray := structTagBcs idSuiFramework "accumulator" "U128" #[]
private def accEventHeadTypeBcs : ByteArray := structTagBcs idSuiFramework "accumulator_settlement" "EventStreamHead" #[]
private def accCountKeyTypeBcs : ByteArray := structTagBcs idSuiFramework "accumulator_metadata" "AccumulatorObjectCountKey" #[]
private def accKeyTypeBcs (inner : ByteArray) : ByteArray := structTagBcs idSuiFramework "accumulator" "Key" #[inner]

private def deriveDynamicFieldId (parent key keyTypeBcs : ByteArray) : ByteArray :=
  let pre := Fast.push64 ((ByteArray.empty.push 0xf0) ++ parent) key.size.toUInt64
  Blake2b.hash256 (pre ++ key ++ keyTypeBcs)

private def settlementFieldHeader (keyTypeBcs valTypeBcs : ByteArray) : ByteArray :=
  let fieldTag := structTagBcs idSuiFramework "dynamic_field" "Field" #[keyTypeBcs, valTypeBcs]
  moveObjectHeader fieldTag false

private structure SettleChild where
  id : ByteArray
  original : Option ObjectView
  curHeader : ByteArray
  curContents : ByteArray
  present : Bool
  deriving Inhabited

private def settleFindChild (cs : Array SettleChild) (id : ByteArray) : Option Nat := Id.run do
  for i in [0:cs.size] do
    if bytesEq cs[i]!.id id then return some i
  return none

private def settlePureArg (pt : ProgrammableTransaction) (arg : Argument) (needLen : Nat) : Option ByteArray :=
  match arg with
  | .input idx =>
    if idx >= pt.inputs.size then none
    else
      match pt.inputs[idx]! with
      | .pure b => if b.size == needLen then some b else none
      | _ => none
  | _ => none

private def u128AddCheck (aLo aHi bLo bHi : UInt64) : Option (UInt64 × UInt64) :=
  let lo := aLo + bLo
  let carry : UInt64 := if lo < aLo then 1 else 0
  let hi0 := aHi + bHi
  if hi0 < aHi then none
  else
    let hi := hi0 + carry
    if hi < hi0 then none
    else some (lo, hi)

private def u128SubCheck (aLo aHi bLo bHi : UInt64) : Option (UInt64 × UInt64) :=
  if aHi < bHi || (aHi == bHi && aLo < bLo) then none
  else
    let borrow : UInt64 := if aLo < bLo then 1 else 0
    some (aLo - bLo, aHi - bHi - borrow)

private partial def collectSettleTypePkgs (b : ByteArray) (acc : Array ByteArray) : Array ByteArray := Id.run do
  if b.size == 0 then return acc
  let tag := b[0]!
  if tag == 6 then
    return collectSettleTypePkgs (b.extract 1 b.size) acc
  else if tag == 7 then
    let p := parseStructTypeTag b
    if !p.ok then return acc
    let mut out := addIdUnique acc p.addr
    for i in [0:p.typeArgs.size] do
      out := collectSettleTypePkgs p.typeArgs[i]! out
    return out
  else return acc

def execSettlement (pv : Nat) (epoch : UInt64) (txDataRaw : ByteArray) (data : TransactionDataV1)
    (pt : ProgrammableTransaction) (objs : ObjectTable) (pkgs : PackageCache)
    (versions : Array InputVersion) : SysOutcome := Id.run do
  let ev := Move.ObjectRuntime.execVer pv
  if ev < 4 then return .unsupported "ProgrammableSystemTransaction before execution version 4"
  if !(isZero32 data.sender) then return .unsupported "settlement sender is not 0x0"
  let txDig := txDataDigest txDataRaw
  let mut s := SysStore.init pv epoch txDig

  -- Load shared inputs & identify root_arg
  let mut rootArgOpt : Option Nat := none
  for i in [0:pt.inputs.size] do
    match pt.inputs[i]! with
    | .pure _ => ()
    | .object oa =>
      match oa with
      | .shared sid _ mutab =>
        if mutab == 0 then return .unsupported "unexpected immutable settlement input"
        if !(bytesEq sid idAccumulatorRoot) then return .unsupported "settlement shared input is not 0xacc"
        if rootArgOpt.isSome then return .unsupported "two accumulator root inputs"
        rootArgOpt := some i
        -- Lookup shared input version
        let mut verOpt : Option UInt64 := none
        for j in [0:versions.size] do
          if bytesEq versions[j]!.id sid then verOpt := some versions[j]!.version; break
        let rawOpt := match verOpt with
          | some v => objs.get sid v
          | none => objs.getLatest sid
        match rawOpt with
        | none => return .unsupported "accumulator root input not available"
        | some raw =>
          let acc : UInt8 := if mutab == 1 then 1 else if mutab == 2 then 2 else 0
          match s.addInput raw acc with
          | none => return .unsupported "invalid accumulator root object"
          | some s1 => s := s1
      | _ => return .unsupported "settlement with non-shared object input"
    | .fundsWithdrawal _ => return .unsupported "settlement with funds withdrawal"

  let mut rootArg : Nat := 0
  match rootArgOpt with
  | some idx => rootArg := idx
  | none => return .unsupported "settlement without accumulator root input"
  let mut rootView : ObjectView := default
  match s.findInput idAccumulatorRoot with
  | some ii => rootView := s.inputs[ii]!.view
  | none => return .unsupported "accumulator root missing"

  -- Collect command package dependencies
  let mut pkgIds : Array ByteArray := #[]
  for i in [0:pt.commands.size] do
    match pt.commands[i]! with
    | .moveCall pkg _ _ tyArgs _ =>
      pkgIds := addIdUnique pkgIds pkg
      for j in [0:tyArgs.size] do
        pkgIds := collectSettleTypePkgs tyArgs[j]! pkgIds
    | _ => ()
  for i in [0:pkgIds.size] do
    match pkgs.get pkgIds[i]! epoch with
    | some praw => s := s.addPackageDep praw
    | none => return .unsupported "settlement command package not available"

  if pt.commands.size == 0 then return .unsupported "settlement without prologue"

  let mut children : Array SettleChild := #[]
  for ci in [0:pt.commands.size] do
    let cmd := pt.commands[ci]!
    match cmd with
    | .moveCall pkg modName fnName tyArgs args =>
      if !(bytesEq pkg idSuiFramework) then return .unsupported "unexpected settlement package"
      if modName == "accumulator_settlement" && fnName == "settlement_prologue" then
        if ci != 0 || tyArgs.size != 0 || args.size != 6 then return .unsupported "bad settlement_prologue"
        match args[0]! with
        | .input idx => if idx != rootArg then return .unsupported "bad root arg"
        | _ => return .unsupported "bad root arg"
        for k in [1:6] do
          if (settlePureArg pt args[k]! 8).isNone then return .unsupported "bad prologue u64 arg"
      else if modName == "accumulator_settlement" && fnName == "settle_u128" then
        if ci == 0 || tyArgs.size != 1 || args.size != 4 then return .unsupported "bad settle_u128"
        match args[0]! with
        | .input idx => if idx != rootArg then return .unsupported "bad root arg"
        | _ => return .unsupported "bad root arg"
        let mut ownerBytes := ByteArray.empty
        match settlePureArg pt args[1]! 32 with | some b => ownerBytes := b | none => return .unsupported "bad owner"
        let mut mergeB := ByteArray.empty
        match settlePureArg pt args[2]! 16 with | some b => mergeB := b | none => return .unsupported "bad merge"
        let mut splitB := ByteArray.empty
        match settlePureArg pt args[3]! 16 with | some b => splitB := b | none => return .unsupported "bad split"
        let mLo := Fast.le64 mergeB 0; let mHi := Fast.le64 mergeB 8
        let sLo := Fast.le64 splitB 0; let sHi := Fast.le64 splitB 8
        let keyTy := accKeyTypeBcs tyArgs[0]!
        let hdr := settlementFieldHeader keyTy accU128TypeBcs
        let fid := deriveDynamicFieldId idAccumulatorRoot ownerBytes keyTy
        let mut chIdx : Nat := 0
        match settleFindChild children fid with
        | some idx => chIdx := idx
        | none =>
          let origOpt : Option ObjectView :=
            match objs.getAtOrBelow fid rootView.version with
            | some raw => ObjectView.parse raw
            | none => none
          if origOpt.isNone then
            s := { s with missed := s.missed.push ⟨fid, rootView.version, false⟩ }
          let ch0 : SettleChild := match origOpt with
            | some o => ⟨fid, some o, o.header, o.contents, true⟩
            | none => ⟨fid, none, ByteArray.empty, ByteArray.empty, false⟩
          children := children.push ch0
          chIdx := children.size - 1
        let ch := children[chIdx]!
        let mut prevLo : UInt64 := 0
        let mut prevHi : UInt64 := 0
        if ch.present then
          let prefixLen := 32 + ownerBytes.size
          if ch.curContents.size != prefixLen + 16 then return .unsupported "bad u128 field contents"
          prevLo := Fast.le64 ch.curContents prefixLen
          prevHi := Fast.le64 ch.curContents (prefixLen + 8)
        if !ch.present && (sLo != 0 || sHi != 0) then return .unsupported "split on missing accumulator"
        let mut newLo : UInt64 := 0
        let mut newHi : UInt64 := 0
        if mLo == 0 && mHi == 0 && sLo == 0 && sHi == 0 then return .unsupported "zero merge and split"
        else if sLo == 0 && sHi == 0 then
          match u128AddCheck prevLo prevHi mLo mHi with
          | some (lo, hi) => newLo := lo; newHi := hi
          | none => return .unsupported "u128 overflow"
        else if mLo == 0 && mHi == 0 then
          match u128SubCheck prevLo prevHi sLo sHi with
          | some (lo, hi) => newLo := lo; newHi := hi
          | none => return .unsupported "u128 underflow"
        else return .unsupported "both merge and split"
        if newLo == 0 && newHi == 0 then
          children := children.set! chIdx { ch with present := false }
        else
          let newC := Fast.push64 (Fast.push64 (fid ++ ownerBytes) newLo) newHi
          children := children.set! chIdx { ch with curHeader := hdr, curContents := newC, present := true }
      else if modName == "accumulator_settlement" && fnName == "settle_events" then
        if ci == 0 || tyArgs.size != 0 || args.size != 5 then return .unsupported "bad settle_events"
        match args[0]! with
        | .input idx => if idx != rootArg then return .unsupported "bad root arg"
        | _ => return .unsupported "bad root arg"
        let mut stream := ByteArray.empty
        match settlePureArg pt args[1]! 32 with | some b => stream := b | none => return .unsupported "bad stream"
        let mut newRoot := ByteArray.empty
        match settlePureArg pt args[2]! 32 with | some b => newRoot := b | none => return .unsupported "bad new_root"
        let mut countB := ByteArray.empty
        match settlePureArg pt args[3]! 8 with | some b => countB := b | none => return .unsupported "bad count"
        let mut cpB := ByteArray.empty
        match settlePureArg pt args[4]! 8 with | some b => cpB := b | none => return .unsupported "bad checkpoint"
        let count := Fast.le64 countB 0
        let cpSeq := Fast.le64 cpB 0
        let keyTy := accKeyTypeBcs accEventHeadTypeBcs
        let hdr := settlementFieldHeader keyTy accEventHeadTypeBcs
        let fid := deriveDynamicFieldId idAccumulatorRoot stream keyTy
        let mut chIdx : Nat := 0
        match settleFindChild children fid with
        | some idx => chIdx := idx
        | none =>
          let origOpt : Option ObjectView :=
            match objs.getAtOrBelow fid rootView.version with
            | some raw => ObjectView.parse raw
            | none => none
          if origOpt.isNone then
            s := { s with missed := s.missed.push ⟨fid, rootView.version, false⟩ }
          let ch0 : SettleChild := match origOpt with
            | some o => ⟨fid, some o, o.header, o.contents, true⟩
            | none => ⟨fid, none, ByteArray.empty, ByteArray.empty, false⟩
          children := children.push ch0
          chIdx := children.size - 1
        let ch := children[chIdx]!
        let mut mmr : Array ByteArray := #[]
        let mut numEvents : UInt64 := 0
        if ch.present then
          let pref := 32 + 32
          if ch.curContents.size < pref then return .unsupported "bad event head contents"
          let valB := ch.curContents.extract pref ch.curContents.size
          let rn := Bcs.length valB (Bcs.start 0)
          let mut c := rn.cur
          if c.err != 0 then return .unsupported "bad mmr len"
          for _ in [0:rn.val] do
            let rp := readFixed valB c 32
            c := rp.cur
            if c.err != 0 then return .unsupported "bad mmr peak"
            mmr := mmr.push rp.val
          let rCp := readU64 valB c
          let rNe := readU64 valB rCp.cur
          if rNe.cur.err != 0 || rNe.cur.pos != valB.size then return .unsupported "bad event head tail"
          numEvents := rNe.val
        -- add_to_mmr
        let mut cur := newRoot
        let mut placed := false
        for pi in [0:mmr.size] do
          if isZero32 mmr[pi]! then
            mmr := mmr.set! pi cur
            placed := true
            break
          cur := Blake2b.hash256 (mmr[pi]! ++ cur)
          mmr := mmr.set! pi zero32
        if !placed then mmr := mmr.push cur
        numEvents := numEvents + count
        let mut valOut := pushUleb (ByteArray.emptyWithCapacity (mmr.size * 32 + 20)) mmr.size
        for pi in [0:mmr.size] do valOut := valOut ++ mmr[pi]!
        valOut := Fast.push64 (Fast.push64 valOut cpSeq) numEvents
        let newC := fid ++ stream ++ valOut
        children := children.set! chIdx { ch with curHeader := hdr, curContents := newC, present := true }
      else if modName == "accumulator_metadata" && fnName == "record_accumulator_object_changes" then
        if ci == 0 || ci != pt.commands.size - 1 || tyArgs.size != 0 || args.size != 3 then
          return .unsupported "bad record_accumulator_object_changes"
        match args[0]! with
        | .input idx => if idx != rootArg then return .unsupported "bad root arg"
        | _ => return .unsupported "bad root arg"
        let mut crB := ByteArray.empty
        match settlePureArg pt args[1]! 8 with | some b => crB := b | none => return .unsupported "bad created"
        let mut deB := ByteArray.empty
        match settlePureArg pt args[2]! 8 with | some b => deB := b | none => return .unsupported "bad destroyed"
        let cr := Fast.le64 crB 0
        let de := Fast.le64 deB 0
        let hdr := settlementFieldHeader accCountKeyTypeBcs (ByteArray.empty.push 2)
        let key := ByteArray.empty.push 0
        let fid := deriveDynamicFieldId idAccumulatorRoot key accCountKeyTypeBcs
        let mut chIdx : Nat := 0
        match settleFindChild children fid with
        | some idx => chIdx := idx
        | none =>
          let origOpt : Option ObjectView :=
            match objs.getAtOrBelow fid rootView.version with
            | some raw => ObjectView.parse raw
            | none => none
          if origOpt.isNone then
            s := { s with missed := s.missed.push ⟨fid, rootView.version, false⟩ }
          let ch0 : SettleChild := match origOpt with
            | some o => ⟨fid, some o, o.header, o.contents, true⟩
            | none => ⟨fid, none, ByteArray.empty, ByteArray.empty, false⟩
          children := children.push ch0
          chIdx := children.size - 1
        let ch := children[chIdx]!
        let mut prevCount : UInt64 := 0
        if ch.present then
          if ch.curContents.size != 33 + 8 then return .unsupported "bad count contents"
          prevCount := Fast.le64 ch.curContents 33
        let newCount := prevCount + cr - de
        let newC := Fast.push64 (fid ++ key) newCount
        children := children.set! chIdx { ch with curHeader := hdr, curContents := newC, present := true }
      else
        return .unsupported ("unexpected settlement call: " ++ modName ++ "::" ++ fnName)
    | _ => return .unsupported "non-MoveCall settlement command"

  -- Commit writes to SysStore
  s := s.putWrite (SysStore.inputAsWrite rootView) 0
  let childOwner := (ByteArray.empty.push 1) ++ idAccumulatorRoot
  for i in [0:children.size] do
    let ch := children[i]!
    match ch.original with
    | some o =>
      s := s.addLoadedChild o.raw
      if ch.present then
        if !(bytesEq ch.curHeader o.header && bytesEq ch.curContents o.contents) then
          s := s.putWrite ⟨ch.id, ch.curHeader, ch.curContents, childOwner, 0, ByteArray.empty⟩ 0
      else
        s := s.putDelete ch.id true
    | none =>
      if ch.present then
        s := s.putWrite ⟨ch.id, ch.curHeader, ch.curContents, childOwner, 0, ByteArray.empty⟩ 1

  return s.intoEffectsWith none .success

-- ============================================================================
-- 4. System MoveCall Runner (`movecall.zig` + `epoch.zig`)
-- ============================================================================

inductive SysArg where
  | object (id : ByteArray)
  | pure (bytes : ByteArray)
  deriving Inhabited

inductive SysPArg where
  | input (idx : Nat)
  | result (idx : Nat)
  | nested (idx : Nat) (sub : Nat)
  deriving Inhabited

structure SysCommand where
  pkg : ByteArray
  modName : String
  fnName : String
  typeArgsBcs : Array ByteArray
  args : Array SysPArg
  deriving Inhabited

structure SysPtb where
  inputs : Array SysArg
  commands : Array SysCommand
  deriving Inhabited

private def isTxContextType (l : Loader) (t : RuntimeType) : Bool :=
  let inner := rtStripRef t
  if inner.size == 0 || inner[0]!.tag != RTTag.datatype then false
  else
    let dt := l.datatypes[inner[0]!.idx]!
    let m := l.modules[dt.modId]!
    let p := l.packages[m.pkgId]!
    bytesEq p.originalId idSuiFramework && m.name == "tx_context" && dt.name == "TxContext"

private def vmErrToAbortStatus (l : Loader) (err : VmError) (cmdIdx : Nat) : Option ExecutionStatus :=
  if err.major != StatusCode.ABORTED || !err.hasSub || !err.hasOff then none
  else
    match err.modId with
    | none => none
    | some mid =>
      let m := l.modules[mid]!
      let cm := m.cm
      let mh := cm.moduleHandles[cm.selfModuleHandleIdx]!
      let mAddr := cm.addressIdentifiers[mh.address]!
      let mName := String.fromUTF8! cm.identifiers[mh.name]!
      let fdef := cm.functionDefs[err.offFdef]!
      let fh := cm.functionHandles[fdef.function]!
      let fName := String.fromUTF8! cm.identifiers[fh.name]!
      let loc : MoveLocation := ⟨mAddr, mName, err.offFdef.toUInt16, err.offPc.toUInt16, some fName⟩
      some (.failure (.moveAbort loc err.sub) (some cmdIdx.toUInt64))

private structure SysObjSlot where
  hasSlot : Bool
  rootIdx : Nat
  ty : RuntimeType
  mutable : Bool
  deriving Inhabited

private structure SysCmdResult where
  vals : Array Value
  tys : Array RuntimeType
  slots : Array (Option Nat)
  deriving Inhabited

private inductive SysExecRes where
  | ok (store : SysStore) (eventsBcs : Option ByteArray)
  | aborted (store : SysStore) (status : ExecutionStatus)
  | unsupported (reason : String)
  deriving Inhabited

/-- Run a `SysPtb` unmetered through `Move.Vm` + `Move.ObjectRuntime` + `Move.Natives`. -/
private def runSysPtb (pv : Nat) (epoch epochStartMs rgp : UInt64)
    (s0 : SysStore) (sender : ByteArray) (gas : GasData)
    (ptb : SysPtb) (objs : ObjectTable) (pkgs : PackageCache)
    (extraPkgs : Array ByteArray) : SysExecRes := Id.run do
  let ev := Move.ObjectRuntime.execVer pv
  let binCfg := Sui.Protocol.binaryConfig pv none
  -- Collect root packages referenced by commands and type args
  let mut roots : Array ByteArray := #[idSuiFramework, idSuiSystem]
  for i in [0:ptb.commands.size] do
    let c := ptb.commands[i]!
    roots := addIdUnique roots c.pkg
    for j in [0:c.typeArgsBcs.size] do
      let p := parseStructTypeTag c.typeArgsBcs[j]!
      if p.ok then roots := addIdUnique roots p.addr
  let (loader, pkgOk) := loadPackageClosure (Loader.init binCfg false false) pkgs epoch roots extraPkgs
  if !pkgOk then return .unsupported "system package closure not available"

  let mut s := s0
  let mut heap := Heap.empty
  let mut rt := ObjectRuntime.empty epoch false
  -- Populate world objects from ObjectTable (latest first, then exact <= maxVersion overrides)
  if objs.latestVals.size <= 4096 then
    for i in [0:objs.latestVals.size] do
      match ObjectView.parse objs.latestVals[i]! with
      | some ov => if !ov.isPackage then rt := rt.addWorldObject ov.toStoredObject
      | none => ()
  for i in [0:objs.idKeys.size] do
    let kid := objs.idKeys[i]!
    match objs.getAtOrBelow kid (if s.maxVersion == 0 then SEQUENCE_NUMBER_MAX else s.maxVersion) with
    | some raw =>
      match ObjectView.parse raw with
      | some ov => if !ov.isPackage then rt := rt.addWorldObject ov.toStoredObject
      | none => ()
    | none => ()
  -- Add world packages (for package_at)
  for i in [0:loader.packages.size] do
    let lp := loader.packages[i]!
    rt := rt.addWorldPackage ⟨lp.versionId, lp.version, lp.originalId, 0⟩

  let mut env := (NativeEnv.fromProtocol pv).withTxContext sender s.txDigest epoch epochStartMs rgp gas.price gas.budget none 0
  env := env.withRuntime rt
  let ecfg := ExecConfig.fromProtocol pv

  let mut objSlots : Array SysObjSlot := Array.replicate ptb.inputs.size ⟨false, 0, #[], false⟩
  let mut ctxSlotOpt : Option Nat := none
  let mut results : Array SysCmdResult := #[]
  let mut allEvents : Array TxEvent := #[]
  let mut eventsTaken : Nat := 0

  for ci in [0:ptb.commands.size] do
    let cmd := ptb.commands[ci]!
    let mut rootPid : Nat := 0
    match loader.findValidPackageId cmd.pkg with
    | some p => rootPid := p
    | none => return .unsupported "system command package not loaded"
    let mut fnId : Nat := 0
    match loader.resolveFunction rootPid cmd.pkg cmd.modName cmd.fnName with
    | some f => fnId := f
    | none => return .unsupported ("system function not found: " ++ cmd.modName ++ "::" ++ cmd.fnName)
    let fn := loader.functions[fnId]!
    -- Decode type arguments
    let mut tyArgs : Array RuntimeType := Array.emptyWithCapacity cmd.typeArgsBcs.size
    for ti in [0:cmd.typeArgsBcs.size] do
      match parseTypeTagBytes loader cmd.typeArgsBcs[ti]! with
      | some rtTy => tyArgs := tyArgs.push rtTy
      | none => return .unsupported "system type arg not loaded"
    -- Instantiate parameter types
    let mut paramTys : Array RuntimeType := Array.emptyWithCapacity fn.params.size
    for pi in [0:fn.params.size] do
      match instantiateToken loader fn.modId fn.params[pi]! tyArgs with
      | some pt => paramTys := paramTys.push pt
      | none => return .unsupported "failed to instantiate system param type"
    -- Build arguments
    let mut callArgs : Array Value := Array.emptyWithCapacity paramTys.size
    let mut ai : Nat := 0
    for pi in [0:paramTys.size] do
      let pt := paramTys[pi]!
      let inner := rtStripRef pt
      if isTxContextType loader pt then
        let mut cRoot : Nat := 0
        match ctxSlotOpt with
        | some r => cRoot := r
        | none =>
          -- Build TxContext BCS bytes
          let ctxSender := if ev >= 4 then zero32 else sender
          let ctxEpoch : UInt64 := if ev >= 4 then 0 else epoch
          let ctxTs : UInt64 := if ev >= 4 then 0 else epochStartMs
          let ctxBcs := Fast.push64 (Fast.push64 (Fast.push64 (pushDigest ctxSender s.txDigest) ctxEpoch) ctxTs) 0
          match deserializeArg loader heap inner ctxBcs with
          | none => return .unsupported "failed to build TxContext"
          | some hv =>
            let rr := hv.heap.allocRoot hv.val
            heap := rr.heap
            ctxSlotOpt := some rr.idx.toNat
            cRoot := rr.idx.toNat
        callArgs := callArgs.push (Value.mkRefRoot cRoot.toUInt64)
        continue
      if ai >= cmd.args.size then return .unsupported "system call arg count mismatch"
      let pa := cmd.args[ai]!
      ai := ai + 1
      match pa with
      | .input ii =>
        match ptb.inputs[ii]! with
        | .pure bytes =>
          match deserializeArg loader heap inner bytes with
          | none => return .unsupported "failed to deserialize system pure arg"
          | some hv =>
            heap := hv.heap
            if rtIsRef pt then
              let rr := heap.allocRoot hv.val
              heap := rr.heap
              callArgs := callArgs.push (Value.mkRefRoot rr.idx)
            else
              callArgs := callArgs.push hv.val
        | .object oid =>
          if !(rtIsRef pt) then return .unsupported "system call takes object by value"
          if !objSlots[ii]!.hasSlot then
            let mut inpIdx : Nat := 0
            match s.findInput oid with
            | some idx => inpIdx := idx
            | none => return .unsupported "system input object missing"
            let view := s.inputs[inpIdx]!.view
            match deserializeArg loader heap inner view.contents with
            | none => return .unsupported "failed to deserialize system object input"
            | some hv =>
              heap := hv.heap
              let mut lay : MoveLayout := #[]
              match buildLayoutFromRT loader inner with
              | some ml => lay := ml
              | none => return .unsupported "failed to build system object layout"
              let uids := layoutAllUids heap lay hv.val
              env := env.withRuntime (env.rt.addInput ⟨oid, view.version, view.owner, uids⟩)
              let rr := heap.allocRoot hv.val
              heap := rr.heap
              objSlots := objSlots.set! ii ⟨true, rr.idx.toNat, inner, false⟩
          if rtIsMutRef pt then
            objSlots := objSlots.set! ii { objSlots[ii]! with mutable := true }
          callArgs := callArgs.push (Value.mkRefRoot objSlots[ii]!.rootIdx.toUInt64)
      | .result rci =>
        if rci >= results.size || results[rci]!.vals.size != 1 then return .unsupported "bad system result ref"
        let r := results[rci]!
        if !(rtIsRef pt) then
          callArgs := callArgs.push r.vals[0]!
        else
          let mut rIdx : Nat := 0
          match r.slots[0]! with
          | some sIdx => rIdx := sIdx
          | none =>
            let rr := heap.allocRoot r.vals[0]!
            heap := rr.heap
            results := results.set! rci { r with slots := r.slots.set! 0 (some rr.idx.toNat) }
            rIdx := rr.idx.toNat
          callArgs := callArgs.push (Value.mkRefRoot rIdx.toUInt64)
      | .nested rci sub =>
        if rci >= results.size || sub >= results[rci]!.vals.size then return .unsupported "bad system nested ref"
        let r := results[rci]!
        if !(rtIsRef pt) then
          callArgs := callArgs.push r.vals[sub]!
        else
          let mut rIdx : Nat := 0
          match r.slots[sub]! with
          | some sIdx => rIdx := sIdx
          | none =>
            let rr := heap.allocRoot r.vals[sub]!
            heap := rr.heap
            results := results.set! rci { r with slots := r.slots.set! sub (some rr.idx.toNat) }
            rIdx := rr.idx.toNat
          callArgs := callArgs.push (Value.mkRefRoot rIdx.toUInt64)

    if ai != cmd.args.size then return .unsupported "extra system call args"
    let sess0 := Session.init loader rootPid ecfg Move.Gas.GasMeter.unmetered heap env
    let rr := sess0.run fnId tyArgs callArgs
    heap := rr.session.heap
    env := rr.session.env
    match rr.outcome with
    | .ok vals =>
      -- Collect events emitted by this command
      let newEvCount := env.rt.events.size
      while eventsTaken < newEvCount do
        let evItem := env.rt.events[eventsTaken]!
        let stBcs := if evItem.typeTagBcs.size > 1 && evItem.typeTagBcs[0]! == 7 then
          evItem.typeTagBcs.extract 1 evItem.typeTagBcs.size else evItem.typeTagBcs
        allEvents := allEvents.push ⟨cmd.pkg, cmd.modName, sender, stBcs, evItem.bcs⟩
        eventsTaken := eventsTaken + 1
      let mut retTys : Array RuntimeType := Array.emptyWithCapacity fn.returns.size
      for ri in [0:fn.returns.size] do
        match instantiateToken loader fn.modId fn.returns[ri]! tyArgs with
        | some rtTy => retTys := retTys.push rtTy
        | none => return .unsupported "failed to instantiate system return type"
      results := results.push ⟨vals, retTys, Array.replicate vals.size none⟩
    | .err vmErr =>
      s := { s with missed := env.rt.missedObjects }
      match vmErrToAbortStatus loader vmErr ci with
      | some st => return .aborted s st
      | none => return .unsupported ("system VM error code " ++ toString vmErr.major)
    | .unimplementedNative _ mn fnm =>
      return .unsupported ("unimplemented native: " ++ mn ++ "::" ++ fnm)

  -- Write back mutable input objects
  for i in [0:ptb.inputs.size] do
    let sl := objSlots[i]!
    if sl.hasSlot && sl.mutable then
      match ptb.inputs[i]! with
      | .object oid =>
        match serializeValue loader heap sl.ty heap.roots[sl.rootIdx]! with
        | none => return .unsupported "failed to serialize system mutated object"
        | some bytes =>
          match s.findInput oid with
          | some ii =>
            let w0 := SysStore.inputAsWrite s.inputs[ii]!.view
            s := s.putWrite { w0 with contents := bytes } 0
          | none => ()
      | _ => ()

  -- Finish ObjectRuntime
  match env.rt.finishFor heap pv with
  | .err _ => return .unsupported "ObjectRuntime finish error"
  | .ok fr =>
    -- Record loaded runtime objects
    for i in [0:fr.loaded.size] do
      let lc := fr.loaded[i]!
      match objs.get lc.id lc.version with
      | some raw => s := s.addLoadedChild raw
      | none =>
        match objs.getAtOrBelow lc.id (if s.maxVersion == 0 then SEQUENCE_NUMBER_MAX else s.maxVersion) with
        | some raw => s := s.addLoadedChild raw
        | none => ()
    -- Record writes from ObjectRuntime (transfers + child writes)
    for i in [0:fr.writes.size] do
      let tr := fr.writes[i]!
      let mut tyRT : RuntimeType := #[]
      match parseTypeTagBytes loader tr.typeTagBcs with
      | some t => tyRT := t
      | none => return .unsupported "system written type not loaded"
      let hdr := moveObjectHeader tr.typeTagBcs (rtHasStore loader tyRT)
      let isCr := idInArray fr.created tr.id
      let isMod := (s.findInput tr.id).isSome || (s.findLoaded tr.id).isSome
      let kind : UInt8 := if isCr then 1 else if isMod then 0 else 2
      s := s.putWrite ⟨tr.id, hdr, tr.bcs, tr.owner.encodeBcs, 0, ByteArray.empty⟩ kind
    -- Record all created IDs (including objects created and then wrapped without a top-level write)
    for k in [0:fr.created.size] do
      s := { s with created := addIdUnique s.created fr.created[k]! }
    -- Record deletions
    for i in [0:fr.deleted.size] do
      let did := fr.deleted[i]!
      let existed := (s.findInput did).isSome || (s.findLoaded did).isSome
      s := s.putDelete did existed
    -- Record v0 wrapped children
    for i in [0:fr.v0WrappedChildren.size] do
      let wid := fr.v0WrappedChildren[i]!
      s := { s with modified := addIdUnique s.modified wid }

  s := { s with missed := env.rt.missedObjects }
  let evBcsOpt : Option ByteArray :=
    if allEvents.size == 0 then none else some (encodeTransactionEvents allEvents)
  return .ok s evBcsOpt

-- ============================================================================
-- 5. System Package Upgrade Helper (`epoch.zig`)
-- ============================================================================

private def buildSystemPackageObject (binCfg : BinaryConfig) (sp : SystemPackageUpgrade)
    (txDigest : ByteArray) : Option (ByteArray × ByteArray) := Id.run do
  if sp.modules.size == 0 then return none
  let mut mods : Array NamedModule := Array.emptyWithCapacity sp.modules.size
  let mut origins : Array Move.Loader.TypeOrigin := #[]
  let mut storageId := zero32
  for i in [0:sp.modules.size] do
    let mBytes := sp.modules[i]!
    match Move.Format.deserialize mBytes binCfg with
    | .err _ => return none
    | .ok cm =>
      let mh := cm.moduleHandles[cm.selfModuleHandleIdx]!
      let mAddr := cm.addressIdentifiers[mh.address]!
      let mName := String.fromUTF8! cm.identifiers[mh.name]!
      if i == 0 then storageId := mAddr
      for si in [0:cm.structDefs.size] do
        let sh := cm.datatypeHandles[cm.structDefs[si]!.structHandle]!
        origins := origins.push ⟨mName, String.fromUTF8! cm.identifiers[sh.name]!, mAddr⟩
      for ei in [0:cm.enumDefs.size] do
        let eh := cm.datatypeHandles[cm.enumDefs[ei]!.enumHandle]!
        origins := origins.push ⟨mName, String.fromUTF8! cm.identifiers[eh.name]!, mAddr⟩
      mods := mods.push ⟨mName, mBytes⟩
  let mut links : Array LinkageItem := Array.emptyWithCapacity sp.deps.size
  for i in [0:sp.deps.size] do
    let d := sp.deps[i]!
    links := links.push ⟨d, ⟨d, 0⟩⟩
  let mpv : MovePackageView := ⟨storageId, sp.version, mods, origins, links⟩
  return some (storageId, mpv.encodeObjectBcs txDigest 0)

-- ============================================================================
-- 6. EndOfEpochTransaction & ChangeEpoch (`epoch.zig`)
-- ============================================================================

private def encodeActiveJwksBcs (jwks : Array ActiveJwkData) : ByteArray := Id.run do
  let mut out := pushUleb (ByteArray.emptyWithCapacity (jwks.size * 128)) jwks.size
  for i in [0:jwks.size] do
    let j := jwks[i]!
    out := pushStr out j.iss
    out := pushStr out j.kid
    out := pushStr out j.kty
    out := pushStr out j.e
    out := pushStr out j.n
    out := pushStr out j.alg
    out := Fast.push64 out j.epoch
  return out

private def lookupShared (objs : ObjectTable) (versions : Array InputVersion) (id : ByteArray) : Option ByteArray := Id.run do
  for i in [0:versions.size] do
    if bytesEq versions[i]!.id id then
      return objs.get id versions[i]!.version
  return objs.getLatest id

/-- Chunk `StoredExecutionTimeObservations::V1` raw BCS into `Vec<Vec<u8>>` for `store_execution_time_estimates_v2`. -/
private def chunkExecutionTimeObs (rawBcs : ByteArray) (chunkSize : Nat) : Option (Array ByteArray) := Id.run do
  if rawBcs.size < 2 || rawBcs[0]! != 0 then return none
  let n := Bcs.length rawBcs (Bcs.start 1)
  let mut c := n.cur
  if c.err != 0 then return none
  let mut itemSlices : Array ByteArray := Array.emptyWithCapacity n.val
  for _ in [0:n.val] do
    let itemStart := c.pos
    let k := Bcs.tag rawBcs c 7
    c := k.cur
    if k.val == 0 then
      c := Sui.vecTypeInput rawBcs (Bcs.string rawBcs (Bcs.string rawBcs (Sui.objectId rawBcs c)))
    let m := Bcs.length rawBcs c
    c := m.cur
    for _ in [0:m.val] do
      c := Sui.duration rawBcs (Sui.fixedBytes rawBcs c 96)
      if c.err != 0 then break
    if c.err != 0 then return none
    itemSlices := itemSlices.push (rawBcs.extract itemStart c.pos)
  if chunkSize == 0 then return some #[]
  let mut chunks : Array ByteArray := #[]
  let mut at_ : Nat := 0
  while at_ < itemSlices.size do
    let stop := if at_ + chunkSize < itemSlices.size then at_ + chunkSize else itemSlices.size
    let mut cb := pushUleb (ByteArray.empty.push 0) (stop - at_)
    for i in [at_:stop] do cb := cb ++ itemSlices[i]!
    chunks := chunks.push cb
    at_ := stop
  return some chunks

private def encodeVecBytesBcs (xs : Array ByteArray) : ByteArray := Id.run do
  let mut out := pushUleb (ByteArray.emptyWithCapacity 256) xs.size
  for i in [0:xs.size] do out := pushBytes out xs[i]!
  return out

private def execEndOfEpoch (pv : Nat) (epoch epochStartMs rgp : UInt64)
    (s0 : SysStore) (data : TransactionDataV1) (kinds : Array EndOfEpochKind)
    (objs : ObjectTable) (pkgs : PackageCache) (versions : Array InputVersion) : SysOutcome := Id.run do
  let mut s := s0
  -- Deduplicate shared inputs needed by kinds
  let mut sharedIds : Array ByteArray := #[]
  for i in [0:kinds.size] do
    match kinds[i]! with
    | .changeEpoch _ => sharedIds := addIdUnique sharedIds idSystemState
    | .storeExecutionTimeObservations _ => sharedIds := addIdUnique sharedIds idSystemState
    | .writeAccumulatorStorageCost _ => sharedIds := addIdUnique sharedIds idSystemState
    | .authenticatorStateExpire _ _ => sharedIds := addIdUnique sharedIds idAuthenticatorState
    | .bridgeCommitteeInit _ =>
      sharedIds := addIdUnique sharedIds idBridge
      sharedIds := addIdUnique sharedIds idSystemState
    | _ => ()
  for i in [0:sharedIds.size] do
    match lookupShared objs versions sharedIds[i]! with
    | none => return .unsupported "end-of-epoch shared input not available"
    | some raw =>
      match s.addInput raw 1 with
      | none => return .unsupported "invalid end-of-epoch shared input"
      | some s1 => s := s1

  let gc := Sui.Protocol.gasConfig pv
  let mut inputs : Array SysArg := #[]
  let mut cmds : Array SysCommand := #[]
  let mut changeEpochOpt : Option ChangeEpochData := none

  -- Helper to add input or reuse existing object input
  for i in [0:kinds.size] do
    match kinds[i]! with
    | .changeEpoch ce =>
      changeEpochOpt := some ce
      let scIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty ce.storageCharge))
      let srCmd := cmds.size
      cmds := cmds.push ⟨idSuiFramework, "balance", "create_staking_rewards", #[suiCoinTypeTagBcs], #[.input scIdx]⟩
      let ccIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty ce.computationCharge))
      let crCmd := cmds.size
      cmds := cmds.push ⟨idSuiFramework, "balance", "create_staking_rewards", #[suiCoinTypeTagBcs], #[.input ccIdx]⟩
      let stIdx := inputs.size; inputs := inputs.push (.object idSystemState)
      let epIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty ce.epoch))
      let pvIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty ce.protocolVersion))
      let rebIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty ce.storageRebate))
      let nrIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty ce.nonRefundableStorageFee))
      let reinvIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty gc.storageFundReinvestRate))
      let slashIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty gc.rewardSlashingRate))
      let tsIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty ce.epochStartTimestampMs))
      let advCmd := cmds.size
      cmds := cmds.push ⟨idSuiSystem, "sui_system", "advance_epoch", #[],
        #[.result srCmd, .result crCmd, .input stIdx, .input epIdx, .input pvIdx,
          .input rebIdx, .input nrIdx, .input reinvIdx, .input slashIdx, .input tsIdx]⟩
      cmds := cmds.push ⟨idSuiFramework, "balance", "destroy_storage_rebates", #[suiCoinTypeTagBcs], #[.result advCmd]⟩
    | .authenticatorStateCreate =>
      cmds := cmds.push ⟨idSuiFramework, "authenticator_state", "create", #[], #[]⟩
    | .authenticatorStateExpire minEp _ =>
      let stIdx := inputs.size; inputs := inputs.push (.object idAuthenticatorState)
      let meIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty minEp))
      cmds := cmds.push ⟨idSuiFramework, "authenticator_state", "expire_jwks", #[], #[.input stIdx, .input meIdx]⟩
    | .randomnessStateCreate =>
      cmds := cmds.push ⟨idSuiFramework, "random", "create", #[], #[]⟩
    | .denyListStateCreate =>
      cmds := cmds.push ⟨idSuiFramework, "deny_list", "create", #[], #[]⟩
    | .accumulatorRootCreate =>
      cmds := cmds.push ⟨idSuiFramework, "accumulator", "create", #[], #[]⟩
    | .coinRegistryCreate =>
      cmds := cmds.push ⟨idSuiFramework, "coin_registry", "create", #[], #[]⟩
    | .displayRegistryCreate =>
      cmds := cmds.push ⟨idSuiFramework, "display_registry", "create", #[], #[]⟩
    | .addressAliasStateCreate =>
      cmds := cmds.push ⟨idSuiFramework, "address_alias", "create", #[], #[]⟩
    | .forwardingAddressRegistryCreate =>
      cmds := cmds.push ⟨idSuiFramework, "forwarding_address", "create", #[], #[]⟩
    | .freezeListCreate =>
      cmds := cmds.push ⟨idSuiFramework, "freeze_list", "create", #[], #[]⟩
    | .writeAccumulatorStorageCost cost =>
      let stIdx := inputs.size; inputs := inputs.push (.object idSystemState)
      let cIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty cost))
      cmds := cmds.push ⟨idSuiSystem, "sui_system", "write_accumulator_storage_cost", #[], #[.input stIdx, .input cIdx]⟩
    | .storeExecutionTimeObservations rawBcs =>
      -- ExecutionTimeEstimate mode is active from pv >= 64; v2 chunking (size 18) from pv >= 102
      if pv >= 64 then
        let stIdx := inputs.size; inputs := inputs.push (.object idSystemState)
        if pv >= 102 then
          match chunkExecutionTimeObs rawBcs 18 with
          | none => return .unsupported "bad execution time observations"
          | some chunks =>
            let argIdx := inputs.size; inputs := inputs.push (.pure (encodeVecBytesBcs chunks))
            cmds := cmds.push ⟨idSuiSystem, "sui_system", "store_execution_time_estimates_v2", #[], #[.input stIdx, .input argIdx]⟩
        else
          let argIdx := inputs.size; inputs := inputs.push (.pure (pushBytes ByteArray.empty rawBcs))
          cmds := cmds.push ⟨idSuiSystem, "sui_system", "store_execution_time_estimates", #[], #[.input stIdx, .input argIdx]⟩
    | .bridgeStateCreate chainId =>
      let uidIdx := inputs.size; inputs := inputs.push (.pure idBridge)
      -- Mainnet chain id = 0
      let _ := chainId
      let cidIdx := inputs.size; inputs := inputs.push (.pure (ByteArray.empty.push 0))
      cmds := cmds.push ⟨idBridgePkg, "bridge", "create", #[], #[.input uidIdx, .input cidIdx]⟩
    | .bridgeCommitteeInit _ =>
      let brIdx := inputs.size; inputs := inputs.push (.object idBridge)
      let stIdx := inputs.size; inputs := inputs.push (.object idSystemState)
      let pCmd := cmds.size
      cmds := cmds.push ⟨idSuiSystem, "sui_system", "validator_voting_powers", #[], #[.input stIdx]⟩
      let minIdx := inputs.size; inputs := inputs.push (.pure (Fast.push64 ByteArray.empty 7500))
      cmds := cmds.push ⟨idBridgePkg, "bridge", "init_bridge_committee", #[], #[.input brIdx, .result pCmd, .input minIdx]⟩

  let ptb : SysPtb := ⟨inputs, cmds⟩
  match runSysPtb pv epoch epochStartMs rgp s data.sender data.gasData ptb objs pkgs #[] with
  | .unsupported why => return .unsupported why
  | .aborted s1 st =>
    return ({ s with missed := s1.missed }).intoFailure st
  | .ok s1 evB =>
    let mut sCur := s1
    match changeEpochOpt with
    | some ce =>
      if ce.systemPackages.size > 0 then
        let binCfg := Sui.Protocol.binaryConfig pv none
        for pi in [0:ce.systemPackages.size] do
          let sp := ce.systemPackages[pi]!
          match buildSystemPackageObject binCfg sp sCur.txDigest with
          | none => return .unsupported "invalid system package upgrade"
          | some (pkgId, newObj) =>
            if sp.version == 1 then
              sCur := sCur.putCreatePackage pkgId newObj
            else
              match pkgs.get pkgId epoch with
              | none => return .unsupported "old system package not available for upgrade"
              | some oldObj => sCur := sCur.putUpgradePackage pkgId newObj oldObj
    | none => ()
    return sCur.intoEffectsWith evB .success

-- ============================================================================
-- Top-Level System Transaction Entry Point
-- ============================================================================

def isSystemTx (k : TransactionKind) : Bool :=
  match k with
  | .programmable _ => false
  | _ => true

def executeSystemTx (pv : Nat) (epoch epochStartMs rgp : UInt64)
    (txDataRaw : ByteArray) (data : TransactionDataV1)
    (directInputs : Array ByteArray) (objs : ObjectTable) (pkgs : PackageCache)
    (versions : Array InputVersion) : SysOutcome :=
  match data.kind with
  | .ccpV1 _ _ _ | .ccpV2 _ _ _ _ | .ccpV3 _ _ _ _ _ | .ccpV4 _ _ _ _ _ _ =>
    execCcp pv epoch txDataRaw data directInputs
  | .genesis rawObjs =>
    execGenesis pv epoch txDataRaw rawObjs
  | .programmableSystem pt =>
    execSettlement pv epoch txDataRaw data pt objs pkgs versions
  | .randomnessStateUpdate _ round randBytes _ =>
    let ev := Move.ObjectRuntime.execVer pv
    if ev < 2 then .unsupported "RandomnessStateUpdate before execution version 2"
    else
      let txDig := txDataDigest txDataRaw
      let s0 := SysStore.init pv epoch txDig
      match lookupShared objs versions idRandomnessState with
      | none => .unsupported "RandomnessState 0x8 not available"
      | some raw =>
        match s0.addInput raw 1 with
        | none => .unsupported "invalid RandomnessState 0x8"
        | some s1 =>
          let ptb : SysPtb := ⟨
            #[.object idRandomnessState, .pure (Fast.push64 ByteArray.empty round), .pure (pushBytes ByteArray.empty randBytes)],
            #[⟨idSuiFramework, "random", "update_randomness_state", #[], #[.input 0, .input 1, .input 2]⟩]
          ⟩
          match runSysPtb pv epoch epochStartMs rgp s1 data.sender data.gasData ptb objs pkgs #[] with
          | .ok s2 evB => s2.intoEffectsWith evB .success
          | .aborted s2 st => s2.intoFailure st
          | .unsupported why => .unsupported why
  | .authenticatorStateUpdate _ _ jwks _ =>
    let ev := Move.ObjectRuntime.execVer pv
    if ev < 1 then .unsupported "AuthenticatorStateUpdate before execution version 1"
    else
      let txDig := txDataDigest txDataRaw
      let s0 := SysStore.init pv epoch txDig
      match lookupShared objs versions idAuthenticatorState with
      | none => .unsupported "AuthenticatorState 0x7 not available"
      | some raw =>
        match s0.addInput raw 1 with
        | none => .unsupported "invalid AuthenticatorState 0x7"
        | some s1 =>
          let ptb : SysPtb := ⟨
            #[.object idAuthenticatorState, .pure (encodeActiveJwksBcs jwks)],
            #[⟨idSuiFramework, "authenticator_state", "update_authenticator_state", #[], #[.input 0, .input 1]⟩]
          ⟩
          match runSysPtb pv epoch epochStartMs rgp s1 data.sender data.gasData ptb objs pkgs #[] with
          | .ok s2 evB => s2.intoEffectsWith evB .success
          | .aborted s2 st => s2.intoFailure st
          | .unsupported why => .unsupported why
  | .endOfEpoch kinds =>
    let txDig := txDataDigest txDataRaw
    let s0 := SysStore.init pv epoch txDig
    execEndOfEpoch pv epoch epochStartMs rgp s0 data kinds objs pkgs versions
  | .changeEpoch ce =>
    let txDig := txDataDigest txDataRaw
    let s0 := SysStore.init pv epoch txDig
    execEndOfEpoch pv epoch epochStartMs rgp s0 data #[.changeEpoch ce] objs pkgs versions
  | .programmable _ => .unsupported "not a system transaction"

end Exec
end Sui
