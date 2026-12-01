import Fast
import Encoding.Bcs
import Encoding.Hex
import Sui.Types
import Sui.Checkpoint
import Sui.Digest
import Sui.Protocol
import Sui.ExecGas
import Sui.ExecSystem
import Sui.ExecPtb

/-!
# Sui Transaction Execution & Full Checkpoint Replay Engine (`Sui.Exec`)

Top-level public API combining:
* `Sui.ExecGas` (TransactionData codec, ObjectView/MovePackageView, TxGasStatus V2/V3,
  Effects V1/V2 & Events codec, PackageCache, ObjectTable)
* `Sui.ExecSystem` (`ConsensusCommitPrologue` V1–V4, `Genesis`, `ProgrammableSystemTransaction`
  accumulator settlement, `RandomnessStateUpdate`, `AuthenticatorStateUpdate`,
  `EndOfEpochTransaction`, `ChangeEpoch`)
* `Sui.ExecPtb` (full Move VM PTB executor with gas smashing, translation/loading/typing/VM gas,
  all 7 PTB commands including `Publish`/`Upgrade` & upgrade compatibility, coin deny list v2,
  storage rebates, and error rollback)

Provides:
* `ReplayEnv` — epoch/protocol metadata, `PackageCache`, and `ObjectTable`
* `executeTx` — execute a single raw BCS `TransactionData`
* `replayCheckpoint` — validate, index, and replay every transaction in a `CheckpointData` blob
  (`0x01 ++ BCS`), verifying byte-for-byte equality of `TransactionEffects`, `TransactionEvents`,
  and every output `Object` (`id`, `version`, `digest`, and exact BCS bytes!).
-/

namespace Sui
namespace Exec

-- ============================================================================
-- Top-Level Execution Types
-- ============================================================================

structure ReplayEnv where
  protocolVersion : Nat
  epoch : UInt64
  epochStartMs : UInt64
  rgp : UInt64
  pkgs : PackageCache
  objs : ObjectTable
  deriving Inhabited

def ReplayEnv.init (pv : Nat) (epoch epochStartMs rgp : UInt64) : ReplayEnv :=
  ⟨pv, epoch, epochStartMs, rgp, PackageCache.empty, ObjectTable.empty⟩

/-- Load all package objects written in a `CheckpointData` blob into `PackageCache`.
For genesis (epoch 0), system packages are visible from epoch 0; for an end-of-epoch
checkpoint in epoch `E`, upgraded system packages are visible from `E + 1`. -/
def PackageCache.loadFromCheckpoint (pc0 : PackageCache) (blob : ByteArray) : PackageCache := Id.run do
  let idxRes := Sui.index blob
  if idxRes.err != 0 then return pc0
  let idx := idxRes.idx
  let summary := Sui.Summary.parse blob idx.summary
  let visEpoch : UInt64 := if summary.endOfEpoch then summary.epoch + 1 else summary.epoch
  let mut pc := pc0
  for ti in [0:idx.txs.size] do
    let tx := idx.txs[ti]!
    for oi in [0:tx.outCount] do
      let sp := idx.objs[tx.outFirst + oi]!
      let raw := sp.bytes blob
      pc := pc.addObject raw visEpoch
  return pc

def ReplayEnv.withPackagesFromCheckpoint (env : ReplayEnv) (blob : ByteArray) : ReplayEnv :=
  { env with pkgs := env.pkgs.loadFromCheckpoint blob }

structure ExecResult where
  supported : Bool
  unsupportedReason : String
  txClass : TxClass
  effectsBcs : ByteArray
  eventsBcs : Option ByteArray
  writtenObjects : Array WrittenObject
  status : ExecutionStatus
  gasUsed : GasCostSummary
  missing : MissingDeps
  deriving Inhabited

/-- Collect missing packages / objects for a system transaction (`RandomnessStateUpdate`,
`AuthenticatorStateUpdate`, `ProgrammableSystemTransaction`, `EndOfEpochTransaction`, `ChangeEpoch`)
so `Sui.HistoryFetch` can fetch and verify them on demand. -/
private partial def collectTypeTagPkgsExec (b : ByteArray) (pos : Nat) (acc0 : Array ByteArray) : Array ByteArray × Nat := Id.run do
  if pos >= b.size then return (acc0, pos)
  let t := b[pos]!.toNat
  let p := pos + 1
  if t == 6 then
    return collectTypeTagPkgsExec b p acc0
  else if t == 7 then
    if p + 32 > b.size then return (acc0, b.size)
    let addr := b.extract p (p + 32)
    let mut acc := acc0
    let mut seen := false
    for i in [0:acc.size] do if bytesEq acc[i]! addr then seen := true; break
    if !seen then acc := acc.push addr
    let rMod := readString b (Bcs.start (p + 32))
    let rName := readString b rMod.cur
    let n := Bcs.length b rName.cur
    let mut curPos := n.cur.pos
    for _ in [0:n.val] do
      let (a1, nxt) := collectTypeTagPkgsExec b curPos acc
      acc := a1
      curPos := nxt
    return (acc, curPos)
  else
    return (acc0, p)

def diagnoseSystemMissing (env : ReplayEnv) (data : TransactionDataV1)
    (objs : ObjectTable) (hints : CertifiedEffectsHints) : MissingDeps := Id.run do
  let mut m := MissingDeps.empty
  let mut needPkgs : Array ByteArray := #[]
  let mut needObjs : Array ByteArray := #[]
  match data.kind with
  | .programmableSystem pt =>
    needPkgs := #[idMoveStdlib, idSuiFramework]
    needObjs := #[idAccumulatorRoot]
    for ci in [0:pt.commands.size] do
      match pt.commands[ci]! with
      | .moveCall pkg _ _ tyArgs _ =>
        needPkgs := needPkgs.push pkg
        for ti in [0:tyArgs.size] do
          needPkgs := (collectTypeTagPkgsExec tyArgs[ti]! 0 needPkgs).1
      | _ => ()
  | .randomnessStateUpdate _ _ _ _ =>
    needPkgs := #[idMoveStdlib, idSuiFramework, idSuiSystem]
    needObjs := #[idRandomnessState]
  | .authenticatorStateUpdate _ _ _ _ =>
    needPkgs := #[idMoveStdlib, idSuiFramework, idSuiSystem]
    needObjs := #[idAuthenticatorState]
  | .endOfEpoch kinds =>
    needPkgs := #[idMoveStdlib, idSuiFramework, idSuiSystem]
    for ki in [0:kinds.size] do
      match kinds[ki]! with
      | .changeEpoch ce =>
        needObjs := needObjs.push idSystemState
        for pi in [0:ce.systemPackages.size] do
          for di in [0:ce.systemPackages[pi]!.deps.size] do
            needPkgs := needPkgs.push ce.systemPackages[pi]!.deps[di]!
      | .storeExecutionTimeObservations _ | .writeAccumulatorStorageCost _ =>
        needObjs := needObjs.push idSystemState
      | .authenticatorStateExpire _ _ =>
        needObjs := needObjs.push idAuthenticatorState
      | .bridgeStateCreate _ | .bridgeCommitteeInit _ =>
        needPkgs := needPkgs.push idBridgePkg
        needObjs := needObjs.push idBridge
        needObjs := needObjs.push idSystemState
      | _ => ()
  | .changeEpoch ce =>
    needPkgs := #[idMoveStdlib, idSuiFramework, idSuiSystem]
    needObjs := #[idSystemState]
    for pi in [0:ce.systemPackages.size] do
      for di in [0:ce.systemPackages[pi]!.deps.size] do
        needPkgs := needPkgs.push ce.systemPackages[pi]!.deps[di]!
  | _ => ()
  for i in [0:needPkgs.size] do
    let pid := needPkgs[i]!
    if (env.pkgs.get pid env.epoch).isNone then
      m := m.addPackage pid
  for i in [0:needObjs.size] do
    let oid := needObjs[i]!
    match hints.findInputDigest oid none with
    | some ref =>
      if (objs.get oid ref.version).isNone then
        m := m.addObject ⟨oid, some ref.version, ref.version, some ref.digest⟩
    | none =>
      if (objs.getLatest oid).isNone then
        m := m.addObject ⟨oid, none, Move.ObjectRuntime.SEQUENCE_NUMBER_MAX, none⟩
  -- Also add any certified pre-execution mutated/read-only objects not yet in `objs` (e.g., 0xacc / 0x5 children!)
  for i in [0:hints.inputDigests.size] do
    let ref := hints.inputDigests[i]!
    if (objs.get ref.id ref.version).isNone then
      m := m.addObject ⟨ref.id, some ref.version, ref.version, some ref.digest⟩
  return m

-- ============================================================================
-- Single Transaction Execution (`executeTx`)
-- ============================================================================

private def addMissingInputDigests (m0 : MissingDeps) (objs : ObjectTable)
    (hints : CertifiedEffectsHints) : MissingDeps := Id.run do
  let mut m := m0
  for i in [0:hints.inputDigests.size] do
    let ref := hints.inputDigests[i]!
    if (objs.get ref.id ref.version).isNone then
      m := m.addObject ⟨ref.id, some ref.version, ref.version, some ref.digest⟩
  return m

/-- Execute a single `TransactionData` BCS blob against `env`, direct input objects,
extra local packages, certified effects hints, and unchanged loaded runtime objects. -/
def executeTxFull (env : ReplayEnv) (txDataRaw : ByteArray)
    (directInputs : Array ByteArray)
    (extraPkgs : Array ByteArray)
    (hints : CertifiedEffectsHints)
    (unchangedLoaded : Array InputVersion)
    (insufficientFunds : Bool)
    (txDigestOverride : Option ByteArray) : ExecResult :=
  match parseTxData txDataRaw with
  | none =>
    ⟨false, "failed to decode TransactionData", .ptbCoinTransfer, ByteArray.empty, none, #[], .success, GasCostSummary.zero, MissingDeps.empty⟩
  | some data =>
    let cls := classifyKind data.kind
    -- Build merged ObjectTable with directInputs on top of env.objs
    let objs := Id.run do
      let mut t := env.objs
      for i in [0:directInputs.size] do
        t := t.putRaw directInputs[i]!
      return t
    match data.kind with
    | .programmable pt =>
      let pEnv : PtbEnv := ⟨env.protocolVersion, env.epoch, env.epochStartMs, env.rgp, env.pkgs⟩
      let pIn : PtbInputs := ⟨objs, extraPkgs, hints, unchangedLoaded, insufficientFunds, txDigestOverride⟩
      match executePtb pEnv txDataRaw data pt pIn with
      | .unsupported why miss =>
        let m := addMissingInputDigests miss objs hints
        ⟨false, why, cls, ByteArray.empty, none, #[], .success, GasCostSummary.zero, m⟩
      | .done out =>
        let m := addMissingInputDigests out.missing objs hints
        ⟨true, "", cls, out.effectsBcs, out.eventsBcs, out.written, out.status, out.gasUsed, m⟩
    | _ =>
      match executeSystemTx env.protocolVersion env.epoch env.epochStartMs env.rgp
              txDataRaw data directInputs objs env.pkgs hints.inputVersions with
      | .unsupported why =>
        let m := diagnoseSystemMissing env data objs hints
        ⟨false, why, cls, ByteArray.empty, none, #[], .success, GasCostSummary.zero, m⟩
      | .done out =>
        let m0 := diagnoseSystemMissing env data objs hints
        let m := Id.run do
          let mut cur := m0
          for mi in [0:out.missed.size] do
            let mo := out.missed[mi]!
            let expV := if mo.exactVersion then some mo.versionBound else none
            let digOpt := match hints.findInputDigest mo.id expV with | some r => some r.digest | none => none
            cur := cur.addObject ⟨mo.id, expV, mo.versionBound, digOpt⟩
          return cur
        ⟨true, "", cls, out.effectsBcs, out.eventsBcs, out.written, .success, GasCostSummary.zero, m⟩

/-- Execute a single `TransactionData` BCS blob against `env` and its direct input objects. -/
def executeTx (env : ReplayEnv) (txDataRaw : ByteArray) (directInputs : Array ByteArray) : ExecResult :=
  executeTxFull env txDataRaw directInputs #[] CertifiedEffectsHints.empty #[] false none

-- ============================================================================
-- Checkpoint Replay & Byte-Exact Verification (`replayCheckpoint`)
-- ============================================================================

structure ClassCounts where
  total : Nat
  executed : Nat
  matched : Nat
  mismatched : Nat
  unsupported : Nat
  deriving Inhabited

structure CheckpointReplayReport where
  ok : Bool
  checkpointSeq : UInt64
  epoch : UInt64
  totalTxs : Nat
  executed : Nat
  matched : Nat
  mismatched : Nat
  unsupported : Nat
  /-- Indexed by `TxClass.toNat` (`0..10`). -/
  perClass : Array ClassCounts
  firstMismatch : String
  deriving Inhabited

/-- Compare two sets of output objects byte-for-byte by `(id, version, digest, exact BCS bytes)`. -/
def compareWrittenObjects (got : Array WrittenObject) (wantRaws : Array ByteArray) : Option String := Id.run do
  if got.size != wantRaws.size then
    return some ("written count mismatch: got " ++ toString got.size ++ ", want " ++ toString wantRaws.size)
  for wi in [0:wantRaws.size] do
    let wRaw := wantRaws[wi]!
    match ObjectView.parse wRaw with
    | none => return some "certified output object failed to parse"
    | some wv =>
      let mut foundIdx : Option Nat := none
      for gi in [0:got.size] do
        if bytesEq got[gi]!.id wv.id then foundIdx := some gi; break
      match foundIdx with
      | none => return some ("missing written object " ++ Hex.encode wv.id)
      | some gi =>
        let gRaw := got[gi]!.bytes
        if !(bytesEq gRaw wRaw) then
          let gDig := Hex.encode (objDigest gRaw)
          let wDig := Hex.encode (objDigest wRaw)
          return some ("object " ++ Hex.encode wv.id ++ " bytes differ (got len=" ++
            toString gRaw.size ++ " dig=" ++ gDig ++ ", want len=" ++ toString wRaw.size ++ " dig=" ++ wDig ++ ")")
  return none

/-- Compare a single execution result byte-for-byte against certified `(effects, events, outputs)`. -/
def verifyExecResult (res : ExecResult) (wantEffects : ByteArray)
    (wantEvents : Option ByteArray) (wantOutputs : Array ByteArray) : Option String :=
  if !(bytesEq res.effectsBcs wantEffects) then
    some ("effects mismatch: got len=" ++ toString res.effectsBcs.size ++
      " dig=" ++ Hex.encode (fxDigest res.effectsBcs) ++
      ", want len=" ++ toString wantEffects.size ++
      " dig=" ++ Hex.encode (fxDigest wantEffects))
  else
    let evDiff : Option String :=
      match res.eventsBcs, wantEvents with
      | none, none => none
      | some _, none => some "events mismatch: got events, want none"
      | none, some _ => some "events mismatch: got none, want events"
      | some g, some w =>
        if bytesEq g w then none
        else some ("events mismatch: got len=" ++ toString g.size ++ ", want len=" ++ toString w.size)
    match evDiff with
    | some msg => some msg
    | none => compareWrittenObjects res.writtenObjects wantOutputs

/-- Convert a `TxClass.toNat` index (`0..10`) back to `TxClass`. -/
def TxClass.ofNat (n : Nat) : TxClass :=
  if n == 0 then .ptbCoinTransfer
  else if n == 1 then .ptbMakeVec
  else if n == 2 then .ptbMoveCall
  else if n == 3 then .ptbPublish
  else if n == 4 then .ccp
  else if n == 5 then .randomness
  else if n == 6 then .authenticator
  else if n == 7 then .endOfEpoch
  else if n == 8 then .changeEpoch
  else if n == 9 then .genesis
  else .programmableSystem

/-- Validated checkpoint index, summary, and pre-populated execution environment. -/
structure PreparedCheckpoint where
  ok : Bool
  errMsg : String
  idx : Sui.Index
  summary : Sui.Summary
  visEp : UInt64
  env : ReplayEnv
  deriving Inhabited

/-- Index a checkpoint blob, parse its summary, and pre-populate `ReplayEnv` with `archiveObjs`
and all pre-checkpoint input objects (excluding versions produced by earlier transactions in this
checkpoint). Shared by both serial `replayCheckpointWithArchive` and parallel wave execution. -/
def prepareCheckpointReplay (env0 : ReplayEnv) (blob : ByteArray)
    (archiveObjs : Array ByteArray) : PreparedCheckpoint := Id.run do
  let idxRes := Sui.index blob
  if idxRes.err != 0 then
    return ⟨false, "checkpoint BCS index error " ++ Bcs.errName idxRes.err ++ " at " ++ toString idxRes.at_,
            idxRes.idx, default, 0, env0⟩
  let idx := idxRes.idx
  let summary := Sui.Summary.parse blob idx.summary
  if !summary.ok then
    return ⟨false, "invalid checkpoint summary", idx, summary, 0, env0⟩

  let mut env := { env0 with epoch := summary.epoch }
  let mut objs0 := env.objs
  let mut pkgs0 := env.pkgs
  for ai in [0:archiveObjs.size] do
    let raw := archiveObjs[ai]!
    objs0 := objs0.putRaw raw
    pkgs0 := pkgs0.addObject raw summary.epoch
  let visEp : UInt64 := if summary.endOfEpoch then summary.epoch + 1 else summary.epoch
  let mut produced := ObjectTable.empty
  for ti in [0:idx.txs.size] do
    let tx := idx.txs[ti]!
    for ii in [0:tx.inCount] do
      let raw := (idx.objs[tx.inFirst + ii]!).bytes blob
      match ObjectView.parse raw with
      | some v =>
        if (produced.get v.id v.version).isNone then
          objs0 := objs0.putVersion v.id v.version raw
          pkgs0 := pkgs0.addObject raw summary.epoch
      | none => ()
    for oi in [0:tx.outCount] do
      let raw := (idx.objs[tx.outFirst + oi]!).bytes blob
      match ObjectView.parse raw with
      | some v => produced := produced.putVersion v.id v.version ByteArray.empty
      | none => ()
  env := { env with objs := objs0, pkgs := pkgs0 }
  return ⟨true, "", idx, summary, visEp, env⟩

/-- Execution + verification result for a single transaction inside a checkpoint replay. -/
structure SingleTxReplayOutcome where
  txIdx : Nat
  txClass : TxClass
  supported : Bool
  matched : Bool
  diff : String
  effectsDigest : ByteArray
  writtenObjects : Array WrittenObject
  gasUsed : GasCostSummary
  deriving Inhabited

/-- Execute and byte-verify transaction `ti` in `idx` against pre-wave/pre-tx `env`. -/
def replaySingleTx (env : ReplayEnv) (blob : ByteArray) (idx : Sui.Index)
    (perTxLoaded : Array (Array InputVersion)) (ti : Nat) : SingleTxReplayOutcome := Id.run do
  let tx := idx.txs[ti]!
  let txDataRaw := tx.data.bytes blob
  let wantEffects := tx.effects.bytes blob
  let wantEvents : Option ByteArray := if tx.hasEvents then some (tx.events.bytes blob) else none
  let mut directInputs : Array ByteArray := Array.emptyWithCapacity tx.inCount
  for ii in [0:tx.inCount] do
    let sp := idx.objs[tx.inFirst + ii]!
    directInputs := directInputs.push (sp.bytes blob)
  let mut wantOutputs : Array ByteArray := Array.emptyWithCapacity tx.outCount
  for oi in [0:tx.outCount] do
    let sp := idx.objs[tx.outFirst + oi]!
    wantOutputs := wantOutputs.push (sp.bytes blob)

  let hints := parseCertifiedEffectsHints wantEffects
  let insuffFunds := hints.failed && hints.statusErrorTag == 40
  let txLoaded : Array InputVersion :=
    if ti < perTxLoaded.size then perTxLoaded[ti]! else #[]
  let res := executeTxFull env txDataRaw directInputs #[] hints txLoaded insuffFunds none
  if !res.supported then
    return ⟨ti, res.txClass, false, false, "", ByteArray.empty, #[], res.gasUsed⟩
  else
    let fxDig := fxDigest res.effectsBcs
    match verifyExecResult res wantEffects wantEvents wantOutputs with
    | none =>
      return ⟨ti, res.txClass, true, true, "", fxDig, res.writtenObjects, res.gasUsed⟩
    | some diff =>
      return ⟨ti, res.txClass, true, false, diff, fxDig, #[], res.gasUsed⟩

/-- Mutable accumulator state while replaying transactions in checkpoint order. -/
structure ReplayAcc where
  env : ReplayEnv
  executed : Nat
  matched : Nat
  mismatched : Nat
  unsupported : Nat
  perClass : Array ClassCounts
  firstMismatch : String
  deriving Inhabited

def ReplayAcc.init (env : ReplayEnv) : ReplayAcc :=
  ⟨env, 0, 0, 0, 0, Array.replicate 11 ⟨0, 0, 0, 0, 0⟩, ""⟩

/-- Apply one verified `SingleTxReplayOutcome` in exact checkpoint order to `acc`. -/
def ReplayAcc.applyOutcome (acc : ReplayAcc) (blob : ByteArray) (idx : Sui.Index)
    (checkpointSeq visEp : UInt64) (out : SingleTxReplayOutcome) : ReplayAcc := Id.run do
  let ci := out.txClass.toNat
  let cc0 := acc.perClass[ci]!
  if !out.supported then
    let tx := idx.txs[out.txIdx]!
    let mut oNext := acc.env.objs
    let mut pNext := acc.env.pkgs
    for oi in [0:tx.outCount] do
      let sp := idx.objs[tx.outFirst + oi]!
      let raw := sp.bytes blob
      oNext := oNext.putRaw raw
      pNext := pNext.addObject raw visEp
    return { acc with
      env := { acc.env with objs := oNext, pkgs := pNext },
      unsupported := acc.unsupported + 1,
      perClass := acc.perClass.set! ci { cc0 with total := cc0.total + 1, unsupported := cc0.unsupported + 1 } }
  else if out.matched then
    let mut oNext := acc.env.objs
    let mut pNext := acc.env.pkgs
    for wi in [0:out.writtenObjects.size] do
      let raw := out.writtenObjects[wi]!.bytes
      oNext := oNext.putRaw raw
      pNext := pNext.addObject raw visEp
    return { acc with
      env := { acc.env with objs := oNext, pkgs := pNext },
      executed := acc.executed + 1,
      matched := acc.matched + 1,
      perClass := acc.perClass.set! ci { cc0 with total := cc0.total + 1, executed := cc0.executed + 1, matched := cc0.matched + 1 } }
  else
    let fm :=
      if acc.firstMismatch == "" then
        "cp " ++ toString checkpointSeq ++ " tx[" ++ toString out.txIdx ++
          "] (" ++ out.txClass.name ++ "): " ++ out.diff
      else
        acc.firstMismatch
    return { acc with
      executed := acc.executed + 1,
      mismatched := acc.mismatched + 1,
      perClass := acc.perClass.set! ci { cc0 with total := cc0.total + 1, executed := cc0.executed + 1, mismatched := cc0.mismatched + 1 },
      firstMismatch := fm }

def ReplayAcc.toReport (acc : ReplayAcc) (summary : Sui.Summary) (totalTxs : Nat) : CheckpointReplayReport :=
  ⟨acc.mismatched == 0, summary.sequenceNumber, summary.epoch, totalTxs,
   acc.executed, acc.matched, acc.mismatched, acc.unsupported, acc.perClass, acc.firstMismatch⟩

/-- Replay EVERY transaction in a verified `CheckpointData` blob (`0x01 ++ BCS`), optionally
providing archive read-only runtime objects (`archiveObjs`) and per-transaction
`unchanged_loaded_runtime_objects` (`perTxLoaded`), verifying effects, events, and every
output object byte-for-byte against the certified checkpoint! -/
def replayCheckpointWithArchive (env0 : ReplayEnv) (blob : ByteArray)
    (archiveObjs : Array ByteArray)
    (perTxLoaded : Array (Array InputVersion)) : CheckpointReplayReport := Id.run do
  let emptyPerClass : Array ClassCounts := Array.replicate 11 ⟨0, 0, 0, 0, 0⟩
  let prep := prepareCheckpointReplay env0 blob archiveObjs
  if !prep.ok then
    return ⟨false, 0, 0, 0, 0, 0, 0, 0, emptyPerClass, prep.errMsg⟩
  let mut acc := ReplayAcc.init prep.env
  for ti in [0:prep.idx.txs.size] do
    let out := replaySingleTx acc.env blob prep.idx perTxLoaded ti
    acc := acc.applyOutcome blob prep.idx prep.summary.sequenceNumber prep.visEp out
  return acc.toReport prep.summary prep.idx.txs.size

/-- Replay EVERY transaction in a verified `CheckpointData` blob (`0x01 ++ BCS`),
verifying effects, events, and every output object byte-for-byte against the certified checkpoint! -/
def replayCheckpoint (env0 : ReplayEnv) (blob : ByteArray) : CheckpointReplayReport :=
  replayCheckpointWithArchive env0 blob #[] #[]

end Exec
end Sui
