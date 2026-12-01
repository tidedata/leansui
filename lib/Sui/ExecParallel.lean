import Fast
import Sys
import Encoding.Bcs
import Sui.Checkpoint
import Sui.ExecGas
import Sui.Exec

/-!
# Parallel Checkpoint Execution DAG Scheduler & Fork-Wave Executor (`Sui.ExecParallel`)

Provides:
* **Object-Dependency Wave Scheduler (`buildWaves`):**
  * `TxAccess` — per-transaction read/write object ID sets plus `serial` barrier flag
  * `extractTxAccess` / `extractTxAccessFromData` / `extractCheckpointTxAccess` — extracts
    owned, shared, receiving, gas-coin, package, funds-withdrawal, and dynamic-field object
    accesses, marking system transactions and package publish/upgrade as `serial = true`
  * `buildWaves` — O(N) hash-indexed wave partitioning preserving exact Sui sequential semantics
    (every pair of transactions in the same wave is conflict-free, and no transaction is reordered
    across an earlier dependency)
  * `WaveStats` / `computeWaveStats` / `verifyWavesConflictFree`
* **Parallel Wave Executor (`replayCheckpointParallel`):**
  * Executes waves of width `>= 2` across `min workers wave.size` forked worker processes
    inheriting the pre-wave `ReplayEnv` via OS copy-on-write, streaming encoded per-tx outcomes
    back over pipes and applying mutations in exact ascending `txIdx` order.
  * Falls back cleanly to serial `Sui.Exec.replayCheckpointWithArchive` when
    `workers <= 1 || !Fast.compiled` (ensuring 100% portability under official Lean).
  * Guarantees bit-for-bit identical `CheckpointReplayReport`, effects digests, and final
    `ReplayEnv` state compared to serial `Sui.Exec.replayCheckpoint`.
-/

namespace Sui
namespace ExecParallel

open Sui.Exec

-- ============================================================================
-- Object-Dependency Wave Scheduler (`TxAccess`, `buildWaves`, `WaveStats`)
-- ============================================================================

/-- Per-transaction object access summary for parallel wave scheduling.
`reads` and `writes` hold 32-byte Sui object IDs.
`serial = true` forces the transaction into a singleton wave (used for system transactions
and package publish/upgrade transactions). -/
structure TxAccess where
  txIdx : Nat
  reads : Array ByteArray
  writes : Array ByteArray
  serial : Bool
  deriving Inhabited

/-- Summary statistics for a wave schedule over a checkpoint. -/
structure WaveStats where
  totalTxs : Nat
  numWaves : Nat
  maxWaveWidth : Nat
  parallelizableTxs : Nat
  deriving Inhabited

private def containsId (arr : Array ByteArray) (id : ByteArray) : Bool := Id.run do
  for i in [0:arr.size] do
    if bytesEq arr[i]! id then return true
  return false

private def pushUniqueId (arr : Array ByteArray) (id : ByteArray) : Array ByteArray :=
  if containsId arr id then arr else arr.push id

private def arraysIntersect (a b : Array ByteArray) : Bool := Id.run do
  for i in [0:a.size] do
    let x := a[i]!
    for j in [0:b.size] do
      if bytesEq x b[j]! then return true
  return false

/-- Returns `true` iff two transactions `a` and `b` conflict and cannot share a parallel wave:
either is `serial`, `writes(a) ∩ (reads(b) ∪ writes(b)) ≠ ∅`, or `reads(a) ∩ writes(b) ≠ ∅`. -/
def txsConflict (a b : TxAccess) : Bool :=
  a.serial || b.serial ||
  arraysIntersect a.writes b.reads ||
  arraysIntersect a.writes b.writes ||
  arraysIntersect a.reads b.writes

private def filterOutIds (reads writes : Array ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity reads.size
  for i in [0:reads.size] do
    let r := reads[i]!
    if !(containsId writes r) then
      out := out.push r
  return out

/-- Extract object read/write accesses from a parsed `TransactionDataV1`.
- System transactions (`ChangeEpoch`, `Genesis`, `ConsensusCommitPrologue*`,
  `AuthenticatorStateUpdate`, `EndOfEpoch`, `RandomnessStateUpdate`, `ProgrammableSystem`)
  are marked `serial = true`.
- PTBs containing `Publish` or `Upgrade` commands are marked `serial = true`.
- Gas coins, owned/receiving object inputs, mutable shared inputs (`mutability != 0`),
  and funds-withdrawal accounts are marked as `writes`.
- Immutable shared inputs (`mutability == 0`) and `MoveCall` package IDs are marked as `reads`. -/
def extractTxAccessFromData (txIdx : Nat) (data : TransactionDataV1) : TxAccess := Id.run do
  match data.kind with
  | .programmable pt =>
    let mut reads : Array ByteArray := #[]
    let mut writes : Array ByteArray := #[]
    -- Inspect commands: publish/upgrade must run serially; moveCall reads package IDs
    for ci in [0:pt.commands.size] do
      match pt.commands[ci]! with
      | .publish _ _ => return ⟨txIdx, #[], #[], true⟩
      | .upgrade _ _ _ _ => return ⟨txIdx, #[], #[], true⟩
      | .moveCall pkg _ _ _ _ =>
        reads := pushUniqueId reads pkg
      | _ => ()
    -- Concrete gas payment coins are always mutated (coin-reservation & address-balance gas emit commutative accumulator deltas)
    for gi in [0:data.gasData.payment.size] do
      let gr := data.gasData.payment[gi]!
      if !(isCoinReservationDigest gr.digest) then
        writes := pushUniqueId writes gr.id
    -- PTB CallArg inputs
    for ii in [0:pt.inputs.size] do
      match pt.inputs[ii]! with
      | .pure _ => ()
      | .object oa =>
        match oa with
        | .immOrOwned ref =>
          if !(isCoinReservationDigest ref.digest) then
            writes := pushUniqueId writes ref.id
        | .receiving ref =>
          writes := pushUniqueId writes ref.id
        | .shared sid _ mutability =>
          if mutability == 0 then
            reads := pushUniqueId reads sid
          else
            writes := pushUniqueId writes sid
      | .fundsWithdrawal arg =>
        writes := pushUniqueId writes idAccumulatorRoot
        writes := pushUniqueId writes data.sender
        if arg.withdrawFromTag == 1 then
          writes := pushUniqueId writes data.gasData.owner
        if !(isZero32 arg.funder) then
          writes := pushUniqueId writes arg.funder
    let cleanReads := filterOutIds reads writes
    return ⟨txIdx, cleanReads, writes, false⟩
  | _ =>
    return ⟨txIdx, #[], #[], true⟩

/-- Extract `TxAccess` directly from a raw BCS `TransactionData` payload.
Malformed/unparseable payloads conservatively return `serial = true`. -/
def extractTxAccess (txIdx : Nat) (txDataRaw : ByteArray) : TxAccess :=
  match parseTxData txDataRaw with
  | none => ⟨txIdx, #[], #[], true⟩
  | some data => extractTxAccessFromData txIdx data

private def objViewIsImmutable (ov : ObjectView) : Bool :=
  if ov.isPackage then true
  else
    match ov.owner with
    | .immutable => true
    | _ => false

/-- Extract checkpoint-aware `TxAccess` for transaction `ti` inside an indexed checkpoint blob.
In addition to `TransactionData` inputs, incorporates checkpoint `directInputs` (refining
immutable `immOrOwned` objects to `reads`, and capturing dynamically loaded child objects),
`wantOutputs` (capturing dynamically mutated/created objects and package writes), and
`perTxLoaded` (`unchanged_loaded_runtime_objects`). -/
def extractCheckpointTxAccess (blob : ByteArray) (idx : Sui.Index)
    (perTxLoaded : Array (Array InputVersion)) (ti : Nat) : TxAccess := Id.run do
  let tx := idx.txs[ti]!
  let txDataRaw := tx.data.bytes blob
  let base := extractTxAccess ti txDataRaw
  if base.serial then
    return base

  -- Collect IDs explicitly declared as immutable shared inputs (keep as read unless written)
  let mut reads := base.reads
  let mut writes := base.writes

  -- Track immutable input objects from directInputs so immutable immOrOwned refs become reads
  let mut immInputIds : Array ByteArray := #[]
  for ii in [0:tx.inCount] do
    let raw := (idx.objs[tx.inFirst + ii]!).bytes blob
    match ObjectView.parse raw with
    | some ov =>
      if objViewIsImmutable ov then
        immInputIds := pushUniqueId immInputIds ov.id
      else if !(containsId reads ov.id) then
        -- Non-immutable input not already marked read-only (e.g. dynamic field child): mark write
        writes := pushUniqueId writes ov.id
    | none => ()

  -- Any output object written by this tx is a write; any package output forces serial
  let mut writtenIds : Array ByteArray := #[]
  for oi in [0:tx.outCount] do
    let raw := (idx.objs[tx.outFirst + oi]!).bytes blob
    match ObjectView.parse raw with
    | some ov =>
      if ov.isPackage then
        return ⟨ti, #[], #[], true⟩
      writtenIds := pushUniqueId writtenIds ov.id
      writes := pushUniqueId writes ov.id
    | none => ()

  -- Refine immutable directInputs that were NOT written from `writes` -> `reads`
  if immInputIds.size > 0 then
    let mut newWrites : Array ByteArray := Array.emptyWithCapacity writes.size
    for wi in [0:writes.size] do
      let wid := writes[wi]!
      if containsId immInputIds wid && !(containsId writtenIds wid) then
        reads := pushUniqueId reads wid
      else
        newWrites := newWrites.push wid
    writes := newWrites
    for ii in [0:immInputIds.size] do
      let iid := immInputIds[ii]!
      if !(containsId writes iid) then
        reads := pushUniqueId reads iid

  -- Add unchanged loaded runtime objects as reads
  if ti < perTxLoaded.size then
    let loaded := perTxLoaded[ti]!
    for li in [0:loaded.size] do
      let lid := loaded[li]!.id
      if !(containsId writes lid) then
        reads := pushUniqueId reads lid

  let cleanReads := filterOutIds reads writes
  return ⟨ti, cleanReads, writes, false⟩

/-- Partition transactions in `accesses` into minimal ordered conflict-free waves preserving
exact Sui sequential execution semantics:
- Every `serial` transaction occupies its own singleton wave.
- Any transaction that conflicts with ANY earlier transaction in the current wave starts a new wave.
- Runs in O(total object references) using `Move.ObjectRuntime.IdIndex`. -/
def buildWaves (accesses : Array TxAccess) : Array (Array Nat) := Id.run do
  let mut waves : Array (Array Nat) := #[]
  let mut curWave : Array Nat := #[]
  let mut wKeys : Array ByteArray := #[]
  let mut wIdx := Move.ObjectRuntime.IdIndex.empty
  let mut rKeys : Array ByteArray := #[]
  let mut rIdx := Move.ObjectRuntime.IdIndex.empty

  for i in [0:accesses.size] do
    let a := accesses[i]!
    if a.serial then
      if curWave.size > 0 then
        waves := waves.push curWave
        curWave := #[]
        wKeys := #[]
        wIdx := Move.ObjectRuntime.IdIndex.empty
        rKeys := #[]
        rIdx := Move.ObjectRuntime.IdIndex.empty
      waves := waves.push #[a.txIdx]
    else
      let mut conflict := false
      if curWave.size > 0 then
        -- Check writes(prev) ∩ reads(cur)
        for ri in [0:a.reads.size] do
          if (wIdx.findWithKeys wKeys a.reads[ri]!).isSome then
            conflict := true
            break
        -- Check (writes(prev) ∪ reads(prev)) ∩ writes(cur)
        if !conflict then
          for wi in [0:a.writes.size] do
            let wid := a.writes[wi]!
            if (wIdx.findWithKeys wKeys wid).isSome || (rIdx.findWithKeys rKeys wid).isSome then
              conflict := true
              break
      if conflict then
        waves := waves.push curWave
        curWave := #[]
        wKeys := #[]
        wIdx := Move.ObjectRuntime.IdIndex.empty
        rKeys := #[]
        rIdx := Move.ObjectRuntime.IdIndex.empty
      curWave := curWave.push a.txIdx
      for wi in [0:a.writes.size] do
        let wid := a.writes[wi]!
        if (wIdx.findWithKeys wKeys wid).isNone then
          let ei := wKeys.size
          wKeys := wKeys.push wid
          wIdx := wIdx.putAllAlive wKeys wid ei
      for ri in [0:a.reads.size] do
        let rid := a.reads[ri]!
        if (rIdx.findWithKeys rKeys rid).isNone then
          let ei := rKeys.size
          rKeys := rKeys.push rid
          rIdx := rIdx.putAllAlive rKeys rid ei

  if curWave.size > 0 then
    waves := waves.push curWave
  return waves

/-- Compute summary statistics (`WaveStats`) for a wave schedule. -/
def computeWaveStats (waves : Array (Array Nat)) : WaveStats := Id.run do
  let mut totalTxs : Nat := 0
  let mut maxW : Nat := 0
  let mut parTxs : Nat := 0
  for i in [0:waves.size] do
    let w := waves[i]!.size
    totalTxs := totalTxs + w
    if w > maxW then maxW := w
    if w >= 2 then parTxs := parTxs + w
  return ⟨totalTxs, waves.size, maxW, parTxs⟩

/-- Verify that `waves` is an exact order-preserving partition of `accesses` with ZERO
intra-wave conflicts and every `serial` transaction isolated in a singleton wave. -/
def verifyWavesConflictFree (accesses : Array TxAccess) (waves : Array (Array Nat)) : Bool := Id.run do
  let mut pos : Nat := 0
  for wi in [0:waves.size] do
    let w := waves[wi]!
    if w.size == 0 then return false
    let startPos := pos
    for j in [0:w.size] do
      if pos >= accesses.size then return false
      if w[j]! != accesses[pos]!.txIdx then return false
      pos := pos + 1
    if w.size >= 2 then
      for a in [0:w.size] do
        let accA := accesses[startPos + a]!
        if accA.serial then return false
        for b in [a + 1:w.size] do
          if txsConflict accA accesses[startPos + b]! then return false
  return pos == accesses.size

/-- Build the wave schedule and `WaveStats` for an indexed checkpoint blob. -/
def scheduleCheckpoint (blob : ByteArray) (perTxLoaded : Array (Array InputVersion))
    : Array (Array Nat) × WaveStats := Id.run do
  let idxRes := Sui.index blob
  if idxRes.err != 0 then
    return (#[], ⟨0, 0, 0, 0⟩)
  let idx := idxRes.idx
  let mut accesses : Array TxAccess := Array.emptyWithCapacity idx.txs.size
  for ti in [0:idx.txs.size] do
    accesses := accesses.push (extractCheckpointTxAccess blob idx perTxLoaded ti)
  let waves := buildWaves accesses
  return (waves, computeWaveStats waves)

-- ============================================================================
-- Worker Pipe Binary Codec (for Forked Wave Execution)
-- ============================================================================

private def pipeMagicStart : UInt32 := 0x31584550 -- "PEX1"
private def pipeMagicEnd : UInt32 := 0x31444E45   -- "END1"

/-- Serialize an array of `SingleTxReplayOutcome`s for pipe transmission from worker to parent. -/
def encodeWorkerOutcomes (outs : Array SingleTxReplayOutcome) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 512
  b := Fast.push32 b pipeMagicStart.toUInt64
  b := Fast.push32 b outs.size.toUInt64
  for i in [0:outs.size] do
    let o := outs[i]!
    b := Fast.push32 b o.txIdx.toUInt64
    b := b.push o.txClass.toNat.toUInt8
    let tagByte : UInt8 := if !o.supported then 0 else if o.matched then 1 else 2
    b := b.push tagByte
    b := Fast.push32 b o.effectsDigest.size.toUInt64
    b := b ++ o.effectsDigest
    b := Fast.push64 b o.gasUsed.computationCost
    b := Fast.push64 b o.gasUsed.storageCost
    b := Fast.push64 b o.gasUsed.storageRebate
    b := Fast.push64 b o.gasUsed.nonRefundableStorageFee
    let diffUtf8 := o.diff.toUTF8
    b := Fast.push32 b diffUtf8.size.toUInt64
    b := b ++ diffUtf8
    b := Fast.push32 b o.writtenObjects.size.toUInt64
    for wi in [0:o.writtenObjects.size] do
      let wo := o.writtenObjects[wi]!
      b := Fast.push32 b wo.id.size.toUInt64
      b := b ++ wo.id
      b := Fast.push32 b wo.bytes.size.toUInt64
      b := b ++ wo.bytes
  b := Fast.push32 b pipeMagicEnd.toUInt64
  return b

/-- Decode worker pipe payload back into `SingleTxReplayOutcome`s. Returns `none` on truncation
or magic mismatch. -/
def decodeWorkerOutcomes (b : ByteArray) : Option (Array SingleTxReplayOutcome) := Id.run do
  if b.size < 12 then return none
  if (Fast.le32 b 0).toUInt32 != pipeMagicStart then return none
  let count := (Fast.le32 b 4).toNat
  let mut pos : Nat := 8
  let mut out : Array SingleTxReplayOutcome := Array.emptyWithCapacity count
  for _ in [0:count] do
    if pos + 46 > b.size then return none
    let txIdx := (Fast.le32 b pos).toNat
    pos := pos + 4
    let cls := TxClass.ofNat b[pos]!.toNat
    pos := pos + 1
    let tagByte := b[pos]!
    pos := pos + 1
    let supported := tagByte != 0
    let matched := tagByte == 1
    let fxLen := (Fast.le32 b pos).toNat
    pos := pos + 4
    if pos + fxLen + 36 > b.size then return none
    let fxDig := b.extract pos (pos + fxLen)
    pos := pos + fxLen
    let gComp := Fast.le64 b pos
    let gStor := Fast.le64 b (pos + 8)
    let gReb := Fast.le64 b (pos + 16)
    let gNonRef := Fast.le64 b (pos + 24)
    pos := pos + 32
    let diffLen := (Fast.le32 b pos).toNat
    pos := pos + 4
    if pos + diffLen + 4 > b.size then return none
    let diffBytes := b.extract pos (pos + diffLen)
    let diffStr := if diffLen == 0 then "" else String.fromUTF8! diffBytes
    pos := pos + diffLen
    let wCount := (Fast.le32 b pos).toNat
    pos := pos + 4
    let mut wos : Array WrittenObject := Array.emptyWithCapacity wCount
    for _ in [0:wCount] do
      if pos + 4 > b.size then return none
      let idLen := (Fast.le32 b pos).toNat
      pos := pos + 4
      if pos + idLen + 4 > b.size then return none
      let oid := b.extract pos (pos + idLen)
      pos := pos + idLen
      let rawLen := (Fast.le32 b pos).toNat
      pos := pos + 4
      if pos + rawLen > b.size then return none
      let oraw := b.extract pos (pos + rawLen)
      pos := pos + rawLen
      wos := wos.push ⟨oid, oraw⟩
    out := out.push ⟨txIdx, cls, supported, matched, diffStr, fxDig, wos, ⟨gComp, gStor, gReb, gNonRef⟩⟩
  if pos + 4 != b.size then return none
  if (Fast.le32 b pos).toUInt32 != pipeMagicEnd then return none
  return some out

-- ============================================================================
-- Fork-Based Parallel Wave Executor (`replayCheckpointParallel`)
-- ============================================================================

private def readAllPipe (fd : UInt64) : IO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity 4096
  while true do
    let chunk ← Sys.read fd 65536
    if chunk.size == 0 then
      break
    out := out ++ chunk
  return out

private def executeWaveSerial (acc0 : ReplayAcc) (blob : ByteArray) (idx : Sui.Index)
    (perTxLoaded : Array (Array InputVersion)) (checkpointSeq visEp : UInt64)
    (wave : Array Nat) : ReplayAcc := Id.run do
  let mut acc := acc0
  for j in [0:wave.size] do
    let ti := wave[j]!
    let out := replaySingleTx acc.env blob idx perTxLoaded ti
    acc := acc.applyOutcome blob idx checkpointSeq visEp out
  return acc

private def executeWaveParallel (acc0 : ReplayAcc) (blob : ByteArray) (idx : Sui.Index)
    (perTxLoaded : Array (Array InputVersion)) (checkpointSeq visEp : UInt64)
    (wave : Array Nat) (workers : Nat) : IO ReplayAcc := do
  let k := wave.size
  if k <= 1 || workers <= 1 then
    return executeWaveSerial acc0 blob idx perTxLoaded checkpointSeq visEp wave

  let w := if workers < k then workers else k
  let baseEnv := acc0.env
  let mut rdFds : Array UInt64 := Array.emptyWithCapacity w
  let mut workerPids : Array UInt64 := Array.emptyWithCapacity w
  let mut forkFailed := false

  -- Spawn `w` worker processes via Sys.fork (OS copy-on-write shares `baseEnv` and `blob`)
  for wi in [0:w] do
    -- no pipe (no descriptors left, or no processes at all, as on wasm32): the wave runs in-process
    let (rd, wr) ← match (← Sys.pipeOpt) with
      | some fds => pure fds
      | none => pure (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF)
    if rd == 0xFFFFFFFFFFFFFFFF then
      forkFailed := true
      break
    let pid ← Sys.fork
    if Sys.isErr pid then
      Sys.close rd
      Sys.close wr
      forkFailed := true
      break
    if pid == 0 then
      -- Child worker: close parent's read ends, execute assigned strided slice, write outcomes, exit
      Sys.close rd
      for prev in [0:rdFds.size] do
        Sys.close rdFds[prev]!
      let mut outs : Array SingleTxReplayOutcome := #[]
      let mut j := wi
      while j < k do
        let ti := wave[j]!
        let out := replaySingleTx baseEnv blob idx perTxLoaded ti
        outs := outs.push out
        j := j + w
      let payload := encodeWorkerOutcomes outs
      let okWrite ← Sys.writeFully wr payload
      Sys.close wr
      Sys.exit (if okWrite then 0 else 1)
    else
      -- Parent: close write end immediately so EOF triggers when child exits
      Sys.close wr
      rdFds := rdFds.push rd
      workerPids := workerPids.push pid

  -- Collect pipe outputs from all forked workers before reaping (prevents pipe buffer deadlock)
  let mut workerOk := !forkFailed
  let mut slotFilled : Array Bool := Array.replicate k false
  let mut slotOuts : Array SingleTxReplayOutcome := Array.replicate k default

  for wi in [0:rdFds.size] do
    let rd := rdFds[wi]!
    let raw ← readAllPipe rd
    Sys.close rd
    if workerOk then
      match decodeWorkerOutcomes raw with
      | none =>
        workerOk := false
      | some outs =>
        let mut idxInWorker : Nat := 0
        let mut j := wi
        while j < k do
          if idxInWorker >= outs.size then
            workerOk := false
            break
          let o := outs[idxInWorker]!
          if o.txIdx != wave[j]! then
            workerOk := false
            break
          slotOuts := slotOuts.set! j o
          slotFilled := slotFilled.set! j true
          idxInWorker := idxInWorker + 1
          j := j + w
        if idxInWorker != outs.size then
          workerOk := false

  -- Reap each forked worker specifically by PID so unrelated sibling processes are never stolen
  for pi in [0:workerPids.size] do
    let status ← Sys.waitPid workerPids[pi]!
    if status != 0 then
      workerOk := false

  -- Verify all slots were received; fall back cleanly to in-process wave execution if any worker failed
  if workerOk then
    for j in [0:k] do
      if !slotFilled[j]! then
        workerOk := false
        break

  if !workerOk then
    return executeWaveSerial acc0 blob idx perTxLoaded checkpointSeq visEp wave

  -- Apply wave mutations to `acc` in exact ascending `txIdx` order (wave order)
  let mut acc := acc0
  for j in [0:k] do
    acc := acc.applyOutcome blob idx checkpointSeq visEp slotOuts[j]!
  return acc

/-- Replay EVERY transaction in a verified `CheckpointData` blob (`0x01 ++ BCS`) using
object-dependency wave scheduling and `workers` forked processes for waves of width `>= 2`.
When `workers <= 1 || !Fast.compiled`, delegates directly to serial `replayCheckpointWithArchive`.
Guarantees bit-for-bit identical `CheckpointReplayReport`, effects digests, and final `ReplayEnv`. -/
def replayCheckpointParallelWithArchive (env0 : ReplayEnv) (blob : ByteArray)
    (archiveObjs : Array ByteArray)
    (perTxLoaded : Array (Array InputVersion))
    (workers : Nat) : IO CheckpointReplayReport := do
  if workers <= 1 || !Fast.compiled then
    return replayCheckpointWithArchive env0 blob archiveObjs perTxLoaded

  let emptyPerClass : Array ClassCounts := Array.replicate 11 ⟨0, 0, 0, 0, 0⟩
  let prep := prepareCheckpointReplay env0 blob archiveObjs
  if !prep.ok then
    return ⟨false, 0, 0, 0, 0, 0, 0, 0, emptyPerClass, prep.errMsg⟩

  let idx := prep.idx
  let mut accesses : Array TxAccess := Array.emptyWithCapacity idx.txs.size
  for ti in [0:idx.txs.size] do
    accesses := accesses.push (extractCheckpointTxAccess blob idx perTxLoaded ti)
  let waves := buildWaves accesses

  let mut acc := ReplayAcc.init prep.env
  for wi in [0:waves.size] do
    let wave := waves[wi]!
    if wave.size <= 1 then
      acc := executeWaveSerial acc blob idx perTxLoaded prep.summary.sequenceNumber prep.visEp wave
    else
      acc := ← executeWaveParallel acc blob idx perTxLoaded prep.summary.sequenceNumber prep.visEp wave workers

  return acc.toReport prep.summary idx.txs.size

/-- Replay EVERY transaction in a verified `CheckpointData` blob (`0x01 ++ BCS`) in parallel
across `workers` processes, matching `Sui.Exec.replayCheckpoint`'s exact types and semantics. -/
def replayCheckpointParallel (env0 : ReplayEnv) (blob : ByteArray) (workers : Nat)
    : IO CheckpointReplayReport :=
  replayCheckpointParallelWithArchive env0 blob #[] #[] workers

end ExecParallel
end Sui
