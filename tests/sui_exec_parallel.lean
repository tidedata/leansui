import Fast
import Encoding.Bcs
import Sui.Checkpoint
import Sui.Exec
import Sui.ExecParallel

/-!
# Parallel Checkpoint Execution DAG Scheduler & Fork-Wave Executor Tests (`Sui.ExecParallel`)

100% portable test (runs identically under `leanc` arm64/x86_64 and official Lean `--oracle-only`):
1. `buildWaves` & `WaveStats` on:
   - (a) 8 completely disjoint transactions -> 1 wave of width 8
   - (b) linear chain of 5 dependent transactions -> 5 waves of width 1
   - (c) mixed shared-object + independent transactions + system `serial` transactions
   - (d) read-read sharing (no conflict -> same wave) vs read-write / write-read / write-write
   - Verifies `verifyWavesConflictFree` (ZERO intra-wave conflicts!) on every schedule.
2. `extractTxAccess` on encoded BCS `TransactionData` (PTB with gas/owned/shared-imm/shared-mut/MoveCall,
   PTB with `Publish`, and system `ConsensusCommitPrologueV4`).
3. `encodeWorkerOutcomes` / `decodeWorkerOutcomes` binary pipe codec round-trip.
4. Real mainnet fixture checkpoints (`342451158.chk`, `342451159.chk`, `342451161.chk`):
   verifies `scheduleCheckpoint` conflict-freedom AND bit-for-bit equality between
   `replayCheckpointParallel` (`workers = 4`, real forked workers under `leanc`) and
   serial `replayCheckpoint`.
-/

open Sui
open Sui.Exec
open Sui.ExecParallel

private def objId (n : UInt8) : ByteArray :=
  (Fast.zeroed 31 32).push n

private def check (cond : Bool) (msg : String) : IO Unit := do
  if !cond then
    IO.println ("FAIL: " ++ msg)

private def formatWaves (waves : Array (Array Nat)) : String := Id.run do
  let mut s := "["
  for i in [0:waves.size] do
    if i > 0 then s := s ++ ","
    s := s ++ "["
    let w := waves[i]!
    for j in [0:w.size] do
      if j > 0 then s := s ++ ","
      s := s ++ toString w[j]!
    s := s ++ "]"
  return s ++ "]"

private def formatStats (st : WaveStats) : String :=
  "total=" ++ toString st.totalTxs ++
  " waves=" ++ toString st.numWaves ++
  " maxW=" ++ toString st.maxWaveWidth ++
  " par=" ++ toString st.parallelizableTxs

private def reportsEqual (a b : CheckpointReplayReport) : Bool := Id.run do
  if a.ok != b.ok || a.checkpointSeq != b.checkpointSeq || a.epoch != b.epoch ||
     a.totalTxs != b.totalTxs || a.executed != b.executed || a.matched != b.matched ||
     a.mismatched != b.mismatched || a.unsupported != b.unsupported ||
     a.firstMismatch != b.firstMismatch || a.perClass.size != b.perClass.size then
    return false
  for i in [0:a.perClass.size] do
    let ca := a.perClass[i]!
    let cb := b.perClass[i]!
    if ca.total != cb.total || ca.executed != cb.executed || ca.matched != cb.matched ||
       ca.mismatched != cb.mismatched || ca.unsupported != cb.unsupported then
      return false
  return true

private def encodeTxDataV1Ptb (inputsBcs : Array ByteArray) (cmdsBcs : Array ByteArray)
    (sender : ByteArray) (gasPay : Array ObjRef) (gasOwner : ByteArray)
    (gasPrice gasBudget : UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 256
  out := out.push 0 -- TransactionData::V1
  out := out.push 0 -- TransactionKind::ProgrammableTransaction
  out := pushUleb out inputsBcs.size
  for i in [0:inputsBcs.size] do out := out ++ inputsBcs[i]!
  out := pushUleb out cmdsBcs.size
  for i in [0:cmdsBcs.size] do out := out ++ cmdsBcs[i]!
  out := out ++ sender
  out := pushUleb out gasPay.size
  for i in [0:gasPay.size] do out := pushObjRef out gasPay[i]!
  out := out ++ gasOwner
  out := Fast.push64 out gasPrice
  out := Fast.push64 out gasBudget
  out := out.push 0 -- TransactionExpiration::None
  return out

private def encImmOrOwnedInput (r : ObjRef) : ByteArray :=
  pushObjRef ((ByteArray.empty.push 1).push 0) r

private def encSharedInput (id : ByteArray) (isv : UInt64) (mutab : UInt8) : ByteArray :=
  (Fast.push64 (((ByteArray.empty.push 1).push 1) ++ id) isv).push mutab

private def encCmdMoveCall (pkg : ByteArray) (modName fnName : String) : ByteArray :=
  let b0 := (ByteArray.empty.push 0) ++ pkg
  let b1 := pushStr b0 modName
  let b2 := pushStr b1 fnName
  (b2.push 0).push 0 -- 0 type args, 0 args

private def encCmdPublish (deps : Array ByteArray) : ByteArray := Id.run do
  let mut b := (ByteArray.empty.push 4).push 0 -- Command::Publish, 0 modules
  b := pushUleb b deps.size
  for i in [0:deps.size] do b := b ++ deps[i]!
  return b

private def encCcpV4Tx (epoch round tsMs : UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 192
  out := out.push 0 -- TransactionData::V1
  out := out.push 9 -- TransactionKind::ConsensusCommitPrologueV4
  out := Fast.push64 out epoch
  out := Fast.push64 out round
  out := out.push 0 -- sub_dag_index = None
  out := Fast.push64 out tsMs
  out := out ++ pushDigest ByteArray.empty (objId 0xAA)
  out := out ++ pushDigest ByteArray.empty (objId 0xBB)
  out := out ++ objId 0x00 -- sender
  out := out.push 0        -- 0 gas coins
  out := out ++ objId 0x00 -- gas owner
  out := Fast.push64 out 1000
  out := Fast.push64 out 0
  out := out.push 0 -- TransactionExpiration::None
  return out

def main : IO Unit := do
  -- 1a. 8 completely disjoint transactions -> 1 wave of width 8
  let mut accA : Array TxAccess := #[]
  for i in [0:8] do
    let k := (i + 1).toUInt8
    accA := accA.push ⟨i, #[objId (k + 100)], #[objId k], false⟩
  let wavesA := buildWaves accA
  let statsA := computeWaveStats wavesA
  check (wavesA.size == 1 && wavesA[0]!.size == 8) "1a: 1 wave of width 8"
  check (statsA.totalTxs == 8 && statsA.numWaves == 1 && statsA.maxWaveWidth == 8 && statsA.parallelizableTxs == 8) "1a: stats"
  check (verifyWavesConflictFree accA wavesA) "1a: conflict-free"
  IO.println ("case_a_disjoint: " ++ formatWaves wavesA ++ " " ++ formatStats statsA)

  -- 1b. Linear chain of 5 dependent transactions -> 5 waves of width 1
  let accB : Array TxAccess := #[
    ⟨0, #[], #[objId 10], false⟩,
    ⟨1, #[objId 10], #[objId 11], false⟩,
    ⟨2, #[objId 11], #[objId 12], false⟩,
    ⟨3, #[objId 12], #[objId 13], false⟩,
    ⟨4, #[objId 13], #[objId 14], false⟩
  ]
  let wavesB := buildWaves accB
  let statsB := computeWaveStats wavesB
  check (wavesB.size == 5 && statsB.maxWaveWidth == 1 && statsB.parallelizableTxs == 0) "1b: 5 serial waves"
  check (verifyWavesConflictFree accB wavesB) "1b: conflict-free"
  IO.println ("case_b_chain: " ++ formatWaves wavesB ++ " " ++ formatStats statsB)

  -- 1c. Mixed shared-object + independent txs + system `serial` txs
  let clockId := idClock
  let poolA := objId 0x50
  let accC : Array TxAccess := #[
    ⟨0, #[], #[], true⟩,                              -- CCP (serial -> wave 0)
    ⟨1, #[clockId], #[objId 1], false⟩,               -- wave 1
    ⟨2, #[clockId], #[objId 2], false⟩,               -- wave 1
    ⟨3, #[clockId], #[poolA, objId 3], false⟩,        -- wave 1
    ⟨4, #[clockId], #[poolA, objId 4], false⟩,        -- conflicts with tx3 on poolA -> wave 2
    ⟨5, #[clockId], #[objId 5], false⟩,               -- disjoint from tx4 -> wave 2
    ⟨6, #[], #[], true⟩,                              -- EndOfEpoch / Publish (serial -> wave 3)
    ⟨7, #[clockId], #[objId 7], false⟩,               -- wave 4
    ⟨8, #[clockId], #[objId 8], false⟩                -- wave 4
  ]
  let wavesC := buildWaves accC
  let statsC := computeWaveStats wavesC
  check (wavesC.size == 5 && statsC.totalTxs == 9 && statsC.maxWaveWidth == 3 && statsC.parallelizableTxs == 7) "1c: mixed stats"
  check (verifyWavesConflictFree accC wavesC) "1c: conflict-free"
  IO.println ("case_c_mixed: " ++ formatWaves wavesC ++ " " ++ formatStats statsC)

  -- 1d. Read-read sharing (same wave) vs read-write, write-read, write-write (separate waves)
  let sharedX := objId 0x77
  let accRR : Array TxAccess := #[
    ⟨0, #[sharedX], #[objId 20], false⟩,
    ⟨1, #[sharedX], #[objId 21], false⟩,
    ⟨2, #[sharedX], #[objId 22], false⟩,
    ⟨3, #[sharedX], #[objId 23], false⟩
  ]
  let wavesRR := buildWaves accRR
  check (wavesRR.size == 1 && wavesRR[0]!.size == 4 && verifyWavesConflictFree accRR wavesRR) "1d: read-read"

  let accRW : Array TxAccess := #[
    ⟨0, #[sharedX], #[objId 20], false⟩,
    ⟨1, #[], #[sharedX, objId 21], false⟩
  ]
  let wavesRW := buildWaves accRW
  check (wavesRW.size == 2 && verifyWavesConflictFree accRW wavesRW) "1d: read-write"

  let accWR : Array TxAccess := #[
    ⟨0, #[], #[sharedX, objId 20], false⟩,
    ⟨1, #[sharedX], #[objId 21], false⟩
  ]
  let wavesWR := buildWaves accWR
  check (wavesWR.size == 2 && verifyWavesConflictFree accWR wavesWR) "1d: write-read"

  let accWW : Array TxAccess := #[
    ⟨0, #[], #[sharedX, objId 20], false⟩,
    ⟨1, #[], #[sharedX, objId 21], false⟩
  ]
  let wavesWW := buildWaves accWW
  check (wavesWW.size == 2 && verifyWavesConflictFree accWW wavesWW) "1d: write-write"
  IO.println ("case_d_hazards: rr=" ++ formatWaves wavesRR ++
    " rw=" ++ formatWaves wavesRW ++
    " wr=" ++ formatWaves wavesWR ++
    " ww=" ++ formatWaves wavesWW)

  -- 2. extractTxAccess on real BCS-encoded TransactionData
  let sender := objId 0x11
  let gasRef : ObjRef := ⟨objId 0xA1, 1, objId 0xB1⟩
  let ownRef : ObjRef := ⟨objId 0xA2, 2, objId 0xB2⟩
  let pkgId := objId 0x02
  let txPtb := encodeTxDataV1Ptb
    #[encImmOrOwnedInput ownRef, encSharedInput clockId 1 0, encSharedInput poolA 5 1]
    #[encCmdMoveCall pkgId "coin" "value"]
    sender #[gasRef] sender 1000 5000000
  let axPtb := extractTxAccess 0 txPtb
  check (!axPtb.serial && axPtb.reads.size == 2 && axPtb.writes.size == 3) "2a: extractTxAccess PTB"

  let txPub := encodeTxDataV1Ptb #[] #[encCmdPublish #[idSuiFramework]] sender #[gasRef] sender 1000 5000000
  let axPub := extractTxAccess 1 txPub
  check axPub.serial "2b: extractTxAccess Publish is serial"

  let txCcp := encCcpV4Tx 10 5 1700000000000
  let axCcp := extractTxAccess 2 txCcp
  check axCcp.serial "2c: extractTxAccess CCP V4 is serial"
  IO.println ("extract_tx_access: ptb(serial=" ++ toString axPtb.serial ++
    ",r=" ++ toString axPtb.reads.size ++ ",w=" ++ toString axPtb.writes.size ++
    ") pub(serial=" ++ toString axPub.serial ++
    ") ccp(serial=" ++ toString axCcp.serial ++ ")")

  -- 3. Worker pipe codec round-trip
  let sampleOuts : Array SingleTxReplayOutcome := #[
    ⟨3, .ptbCoinTransfer, true, true, "", objId 0xCC, #[⟨objId 0xD1, "hello".toUTF8⟩, ⟨objId 0xD2, "world!".toUTF8⟩], ⟨1000, 2000, 500, 5⟩⟩,
    ⟨7, .ptbMoveCall, false, false, "", ByteArray.empty, #[], GasCostSummary.zero⟩,
    ⟨9, .ccp, true, false, "sample diff", objId 0xEE, #[], ⟨10, 20, 30, 40⟩⟩
  ]
  let enc := encodeWorkerOutcomes sampleOuts
  let mut codecOk := false
  match decodeWorkerOutcomes enc with
  | none => check false "3: decodeWorkerOutcomes returned none"
  | some dec =>
    if dec.size == 3 then
      let d0 := dec[0]!
      let d1 := dec[1]!
      let d2 := dec[2]!
      codecOk :=
        d0.txIdx == 3 && d0.txClass.toNat == 0 && d0.supported && d0.matched &&
        bytesEq d0.effectsDigest (objId 0xCC) && d0.writtenObjects.size == 2 &&
        bytesEq d0.writtenObjects[0]!.bytes "hello".toUTF8 &&
        bytesEq d0.writtenObjects[1]!.bytes "world!".toUTF8 &&
        d0.gasUsed.computationCost == 1000 && d0.gasUsed.storageRebate == 500 &&
        d1.txIdx == 7 && d1.txClass.toNat == 2 && !d1.supported && !d1.matched &&
        d2.txIdx == 9 && d2.txClass.toNat == 4 && d2.supported && !d2.matched &&
        d2.diff == "sample diff" && d2.gasUsed.nonRefundableStorageFee == 40
  check codecOk "3: pipe codec round-trip"
  IO.println ("pipe_codec: ok=" ++ toString codecOk ++ " bytes=" ++ toString enc.size)

  -- 4. Real mainnet fixture checkpoint schedule + parallel (4 workers) vs serial equivalence
  let fixtures : Array String := #["342451158", "342451159", "342451161"]
  for i in [0:fixtures.size] do
    let name := fixtures[i]!
    let blob ← IO.FS.readBinFile ("tests/fixtures/chk/" ++ name ++ ".chk")
    let idxRes := Sui.index blob
    check (idxRes.err == 0) ("4: index " ++ name)
    let mut accesses : Array TxAccess := #[]
    for ti in [0:idxRes.idx.txs.size] do
      accesses := accesses.push (extractCheckpointTxAccess blob idxRes.idx #[] ti)
    let waves := buildWaves accesses
    let st := computeWaveStats waves
    check (verifyWavesConflictFree accesses waves) ("4: conflict-free " ++ name)
    let env := ReplayEnv.init 141 1303 1794000000000 1000
    let repSerial := replayCheckpoint env blob
    let repPar ← replayCheckpointParallel env blob 4
    let eq := reportsEqual repSerial repPar
    check (eq && repPar.ok && repPar.mismatched == 0) ("4: parallel==serial " ++ name)
    IO.println ("fixture_" ++ name ++ ": " ++ formatStats st ++
      " matched=" ++ toString repPar.matched ++ "/" ++ toString repPar.executed ++
      " par_eq_serial=" ++ toString eq)
