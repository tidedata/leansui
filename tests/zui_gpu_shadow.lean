import Crypto.GpuEngine
import Sui.ShadowDiff
import Encoding.Hex

/-!
Comprehensive native `leanc` test suite for Workstream H (Wave 3):
1. `Crypto.GpuEngine` — GPU backend selection (`off`/`auto`/`forceGpu`/`checkCpuVsGpu`),
   crossover calibration (`calibrateOp`), Metal MSL & CUDA PTX shader generation across
   all 5 ops, tiled batch partitioning & reassembly equivalence on real BLAKE2b-256,
   Ed25519 ZIP-215, BLS12-381 G1 MSM/Verify, and Ristretto255 ECMH batches, plus
   deterministic CPU-vs-GPU cross-checking and automatic permanent fallback to CPU.
2. `Sui.ShadowDiff` — Live RPC shadow comparison (Protobuf `sui.rpc.v2.*` & JSON-RPC 2.0),
   volatile header & field normalization, exact first-diff offset & Protobuf field diagnostics,
   16-bucket microsecond `LatencyHist` (`p50 ≤ p95 ≤ p99`, count conservation),
   `ShadowStats` & `ShadowSession` per-method accounting (`parityBps`), and production
   cutover gate evaluation (`evaluateCutover`).
-/

open Crypto.GpuEngine
open Sui.ShadowDiff
open Sui.RpcProto

def check (name : String) (cond : Bool) : IO Bool := do
  if cond then
    IO.println s!"PASS  {name}"
    return true
  else
    IO.println s!"FAIL  {name}"
    return false

def main : IO Unit := do
  let mut allOk := true

  -- ==========================================================================
  -- 1. GPU Backend Selection (`off`, `auto`, `forceGpu`, `checkCpuVsGpu`)
  -- ==========================================================================
  let metalDev := GpuDeviceInfo.appleMetal "Apple M3 Max" 40 (64 * 1024 * 1024 * 1024)
  let cudaDev := GpuDeviceInfo.nvidiaCuda "NVIDIA H100" "0000:3b:00.0" 132 (80 * 1024 * 1024 * 1024)
  let cpuDev := GpuDeviceInfo.cpuOnly
  let cal0 := CalibrationTable.default

  let selOffOk :=
    GpuBackend.eq (selectBackend .off metalDev cal0 .ed25519VerifyBatch 4096) .cpuFallback
    && GpuBackend.eq (selectBackend .off cudaDev cal0 .blake2bBatch 65536) .cpuFallback
  allOk := (← check "gpu_select_off_always_cpu_fallback" selOffOk) && allOk

  -- In auto mode, ed25519 threshold is 128; blake2b threshold is 512
  let selAutoOk :=
    GpuBackend.eq (selectBackend .auto metalDev cal0 .ed25519VerifyBatch 0) .cpuFallback
    && GpuBackend.eq (selectBackend .auto metalDev cal0 .ed25519VerifyBatch 127) .cpuFallback
    && GpuBackend.eq (selectBackend .auto metalDev cal0 .ed25519VerifyBatch 128) .metal
    && GpuBackend.eq (selectBackend .auto cudaDev cal0 .blake2bBatch 511) .cpuFallback
    && GpuBackend.eq (selectBackend .auto cudaDev cal0 .blake2bBatch 512) .cuda
    && GpuBackend.eq (selectBackend .auto cpuDev cal0 .ed25519VerifyBatch 4096) .cpuFallback
  allOk := (← check "gpu_select_auto_crossover_and_availability" selAutoOk) && allOk

  -- ForceGpu & CheckCpuVsGpu bypass threshold (when batch > 0), but respect selfCheck & demotion
  let calFailedEd := cal0.dropFailedOp .ed25519VerifyBatch
  let demotedMetal := { metalDev with demoted := true }
  let selForceOk :=
    GpuBackend.eq (selectBackend .forceGpu metalDev cal0 .ed25519VerifyBatch 1) .metal
    && GpuBackend.eq (selectBackend .forceGpu metalDev cal0 .ed25519VerifyBatch 0) .cpuFallback
    && GpuBackend.eq (selectBackend .forceGpu metalDev calFailedEd .ed25519VerifyBatch 1024) .cpuFallback
    && GpuBackend.eq (selectBackend .forceGpu demotedMetal cal0 .blake2bBatch 1024) .cpuFallback
    && GpuBackend.eq (selectBackend .checkCpuVsGpu cudaDev cal0 .ecmhBatch 4) .cuda
  allOk := (← check "gpu_select_force_check_and_safety_guards" selForceOk) && allOk

  let parseModeOk :=
    (match GpuMode.parse "off" with | some .off => true | _ => false)
    && (match GpuMode.parse "auto" with | some .auto => true | _ => false)
    && (match GpuMode.parse "force_gpu" with | some .forceGpu => true | _ => false)
    && (match GpuMode.parse "check" with | some .checkCpuVsGpu => true | _ => false)
    && (GpuMode.parse "bogus").isNone
  allOk := (← check "gpu_mode_parse" parseModeOk) && allOk

  -- ==========================================================================
  -- 2. Calibration Runner (`calibrateOp`)
  -- ==========================================================================
  -- Intentionally provide unsorted ladder samples to prove global minimum crossover selection
  let samples : Array CalibSample := #[
    ⟨1024, 52000, 4800⟩,
    ⟨16, 800, 1400⟩,
    ⟨256, 13000, 2200⟩,
    ⟨64, 3200, 3500⟩,
    ⟨128, 6400, 1900⟩,
    ⟨1, 55, 1100⟩
  ]
  let calOut := calibrateOp .ed25519VerifyBatch samples 256
  let calibOk :=
    calOut.foundCrossover
    && calOut.entry.minBatchSize == 128
    && calOut.entry.selfCheckPassed
    && calOut.entry.gpuOpsPerSec > calOut.entry.cpuOpsPerSec
    && calOut.samplesChecked == 6

  let slowGpuSamples : Array CalibSample := #[
    ⟨16, 400, 1200⟩,
    ⟨128, 3000, 4500⟩,
    ⟨512, 12000, 12000⟩
  ]
  let slowOut := calibrateOp .blake2bBatch slowGpuSamples 512
  let calibNoWinOk := (!slowOut.foundCrossover) && (!slowOut.entry.selfCheckPassed)
  allOk := (← check "gpu_calibrate_minimal_crossover_and_no_win_fallback" (calibOk && calibNoWinOk)) && allOk

  -- ==========================================================================
  -- 3. Metal MSL & CUDA PTX Shader Emitters
  -- ==========================================================================
  let mut shadersOk := true
  for i in [0:allGpuOpKinds.size] do
    let op := allGpuOpKinds[i]!
    let msl := emitMetalShader op
    let ptx := emitCudaPtx op
    let mslGood :=
      msl.utf8ByteSize > 100
      && containsSubstr msl "#include <metal_stdlib>"
      && containsSubstr msl ("kernel void " ++ op.entryPointName)
      && containsSubstr msl "thread_position_in_grid"
      && containsSubstr msl "if (gid >= params[0]) return;"
    let ptxGood :=
      ptx.utf8ByteSize > 100
      && containsSubstr ptx ".version 8.0"
      && containsSubstr ptx ".target sm_80"
      && containsSubstr ptx (".visible .entry " ++ op.entryPointName)
      && containsSubstr ptx "mad.lo.s32 %r4, %r1, %r2, %r3;"
      && containsSubstr ptx "@%p1 bra L_exit;"
    if !mslGood || !ptxGood then
      shadersOk := false
  allOk := (← check "gpu_msl_and_ptx_shader_emitters_all_5_ops" shadersOk) && allOk

  -- ==========================================================================
  -- 4. Batch Partitioning, Reassembly & Real Crypto Equivalence
  -- ==========================================================================
  -- 4a. partitionIndices & chunkBatch/reassembleResults
  let t0 := partitionIndices 0 4
  let t7 := partitionIndices 7 3
  let partOk :=
    t0.size == 0
    && t7.size == 3
    && t7[0]!.start == 0 && t7[0]!.stop == 3
    && t7[1]!.start == 3 && t7[1]!.stop == 6
    && t7[2]!.start == 6 && t7[2]!.stop == 7

  let msgs : Array ByteArray := #[
    ByteArray.empty,
    "sui".toUTF8,
    "CheckpointSummary::0".toUTF8,
    "TransactionData::alpha".toUTF8,
    "Object::0x0000000000000000000000000000000000000000000000000000000000000002".toUTF8,
    Hex.decode "deadbeef0102030405060708090a0b0c0d0e0f10",
    "a-longer-message-crossing-the-128-byte-blake2b-block-boundary-0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-extra-tail".toUTF8,
    "final-item-8".toUTF8
  ]
  let roundTrip := reassembleResults (chunkBatch msgs 3)
  let mut rtEq := roundTrip.size == msgs.size
  for i in [0:msgs.size] do
    if rtEq && roundTrip[i]! != msgs[i]! then
      rtEq := false
  allOk := (← check "gpu_partition_indices_and_chunk_reassemble_id" (partOk && rtEq)) && allOk

  -- 4b. Real BLAKE2b-256 batch == map single across tile sizes 1, 2, 3, 5, 16
  let mut singleHashes : Array ByteArray := Array.emptyWithCapacity msgs.size
  for i in [0:msgs.size] do
    singleHashes := singleHashes.push (Blake2b.hash256 msgs[i]!)
  let tileSizes : Array Nat := #[1, 2, 3, 5, 16]
  let mut blakeEq := true
  for ti in [0:tileSizes.size] do
    let got := batchBlake2b msgs tileSizes[ti]!
    let rep := crossCheckBytesBatch got singleHashes
    if rep.mismatched != 0 || rep.matched != msgs.size then
      blakeEq := false
  allOk := (← check "gpu_batch_blake2b_eq_single_all_tile_sizes" blakeEq) && allOk

  -- 4c. Real Ed25519 ZIP-215 batch == map single (RFC 8032 vectors + tampered + bad pk)
  let pk1 := Hex.decode "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
  let msg1 := Hex.decode ""
  let sig1 := Hex.decode "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
  let pk2 := Hex.decode "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"
  let msg2 := Hex.decode "72"
  let sig2 := Hex.decode "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
  let badSig2 := sig2.set! 5 (sig2[5]! ^^^ 1)
  let badPk := Hex.decode "0200000000000000000000000000000000000000000000000000000000000000"
  let edItems : Array Ed25519BatchItem := #[
    ⟨pk1, msg1, sig1⟩,
    ⟨pk2, msg2, sig2⟩,
    ⟨pk2, msg2, badSig2⟩,
    ⟨badPk, msg1, sig1⟩,
    ⟨pk1, msg1, sig1⟩
  ]
  let mut singleEd : Array Nat := Array.emptyWithCapacity edItems.size
  for i in [0:edItems.size] do
    singleEd := singleEd.push (ed25519VerifySingle edItems[i]!)
  let edVerdictsOk :=
    singleEd[0]! == 0 && singleEd[1]! == 0 && singleEd[2]! == 4 && singleEd[3]! == 1 && singleEd[4]! == 0
  let mut edBatchEq := edVerdictsOk
  for ti in [0:tileSizes.size] do
    let got := batchEd25519 edItems tileSizes[ti]!
    let rep := crossCheckNatBatch got singleEd
    if rep.mismatched != 0 || rep.matched != edItems.size then
      edBatchEq := false
  allOk := (← check "gpu_batch_ed25519_zip215_eq_single_all_tile_sizes" edBatchEq) && allOk

  -- 4d. Real BLS12-381 G1 MSM tiled sum == direct scalar-mul sum
  let g1Gen := Bls.G1A.generator
  let msmItems : Array BlsG1MsmItem := #[
    ⟨g1Gen, #[2]⟩,
    ⟨g1Gen, #[3]⟩,
    ⟨g1Gen, #[5]⟩,
    ⟨g1Gen, #[7]⟩
  ]
  let msmTile1 := batchBlsG1Msm msmItems 1
  let msmTile2 := batchBlsG1Msm msmItems 2
  let msmTile4 := batchBlsG1Msm msmItems 4
  let expected17 := Bls.G1.scale (Bls.G1.ofAffine g1Gen) #[17]
  let blsMsmOk :=
    Bls.G1.eq msmTile1 expected17
    && Bls.G1.eq msmTile2 expected17
    && Bls.G1.eq msmTile4 expected17
  allOk := (← check "gpu_batch_bls12381_g1_msm_eq_expected" blsMsmOk) && allOk

  -- 4e. Real ECMH (Ristretto255) tiled batch == sequential Ecmh.insert fold
  let ecmhItems : Array ByteArray := #[
    "obj-1".toUTF8,
    "obj-2".toUTF8,
    ByteArray.empty,
    "obj-3-sui-state".toUTF8,
    Hex.decode "0123456789abcdef"
  ]
  let mut seqEcmh := Ecmh.empty
  for i in [0:ecmhItems.size] do
    seqEcmh := Ecmh.insert seqEcmh ecmhItems[i]!
  let seqBytes := Ecmh.toBytes seqEcmh
  let seqDigest := Ecmh.digest seqEcmh
  let mut ecmhEq := true
  for ti in [0:tileSizes.size] do
    let gotAcc := batchEcmh Ecmh.empty ecmhItems tileSizes[ti]!
    if Ecmh.toBytes gotAcc != seqBytes || Ecmh.digest gotAcc != seqDigest then
      ecmhEq := false
  allOk := (← check "gpu_batch_ecmh_ristretto_eq_sequential_fold" ecmhEq) && allOk

  -- ==========================================================================
  -- 5. Deterministic Cross-Check & Automatic GPU Demotion to CPU Fallback
  -- ==========================================================================
  let eng0 := GpuEngineState.init .checkCpuVsGpu metalDev cal0

  -- 5a. Clean GPU candidate matches CPU -> GPU stays healthy
  let (eng1, out1, rep1) := eng0.runBlake2bChecked msgs singleHashes
  let checkCleanOk :=
    rep1.ok && rep1.mismatched == 0 && rep1.matched == msgs.size
    && rep1.firstMismatchIdx.isNone && !rep1.lengthMismatch
    && !eng1.device.demoted
    && GpuBackend.eq (eng1.select .blake2bBatch 1024) .metal
    && (crossCheckBytesBatch out1 singleHashes).ok
  allOk := (← check "gpu_crosscheck_clean_keeps_gpu_active" checkCleanOk) && allOk

  -- 5b. Corrupted GPU digest at index 3 -> detected, GPU permanently demoted, CPU output returned
  let corruptedDigest := singleHashes[3]!.set! 0 (singleHashes[3]![0]! ^^^ 0xFF)
  let badCandidate := singleHashes.set! 3 corruptedDigest
  let (eng2, out2, rep2) := eng1.runBlake2bChecked msgs badCandidate
  let checkBadOk :=
    !rep2.ok && rep2.mismatched == 1 && rep2.matched == msgs.size - 1
    && (match rep2.firstMismatchIdx with | some idx => idx == 3 | none => false)
    && eng2.device.demoted
    && GpuBackend.eq eng2.device.backend .cpuFallback
    && eng2.fallbackCount == 1
    && !(eng2.cal.getOp .blake2bBatch).selfCheckPassed
    && GpuBackend.eq (eng2.select .blake2bBatch 4096) .cpuFallback
    && GpuBackend.eq (eng2.select .ed25519VerifyBatch 4096) .cpuFallback
    && (crossCheckBytesBatch out2 singleHashes).ok
  allOk := (← check "gpu_crosscheck_mismatch_auto_demotes_and_returns_cpu" checkBadOk) && allOk

  -- 5c. Ed25519 verdict mismatch at index 2 -> detected & auto-demoted
  let engEd0 := GpuEngineState.init .checkCpuVsGpu cudaDev cal0
  let badEdCand := singleEd.set! 2 0 -- falsely claims invalid signature is valid!
  let (engEd1, outEd1, repEd1) := engEd0.runEd25519Checked edItems badEdCand
  let checkEdBadOk :=
    !repEd1.ok && repEd1.mismatched == 1
    && (match repEd1.firstMismatchIdx with | some idx => idx == 2 | none => false)
    && engEd1.device.demoted
    && GpuBackend.eq (engEd1.select .ed25519VerifyBatch 1024) .cpuFallback
    && (crossCheckNatBatch outEd1 singleEd).ok
  allOk := (← check "gpu_crosscheck_ed25519_forged_accept_demotes_gpu" checkEdBadOk) && allOk

  -- 5d. Length mismatch in crossCheckBytesBatch
  let shortCand := singleHashes.pop
  let repLen := crossCheckBytesBatch shortCand singleHashes
  let lenMisOk :=
    repLen.lengthMismatch && repLen.mismatched == 1 && repLen.totalChecked == msgs.size
    && (match repLen.firstMismatchIdx with | some idx => idx == msgs.size - 1 | none => false)
  allOk := (← check "gpu_crosscheck_length_mismatch" lenMisOk) && allOk

  -- ==========================================================================
  -- 6. ShadowDiff: Exact Match, Header Normalization, Protobuf & JSON-RPC Diff
  -- ==========================================================================
  let svcMethod := "/sui.rpc.v2.LedgerService/GetServiceInfo"
  let svcCfg := NormalizeConfig.forMethod svcMethod

  -- Build two GetServiceInfoResponse protobuf payloads:
  -- field 1: chain_id (string), field 2: chain (string), field 3: checkpoint_height (uint64),
  -- field 4: server (string — ignored), field 7: timestamp (uint64 — ignored)
  let pbPrimary :=
    pbString 1 "35834a8a"
    ++ pbString 2 "mainnet"
    ++ pbVarint 3 342450000
    ++ pbString 4 "lean-sui/0.9.0"
    ++ pbVarint 7 1732900001000
  let pbRefSame := pbPrimary
  let pbRefDiffVolatile :=
    pbString 1 "35834a8a"
    ++ pbString 2 "mainnet"
    ++ pbVarint 3 342450000
    ++ pbString 4 "sui-node/1.83.1"
    ++ pbVarint 7 1732900001999
  let pbRefDiffHeight :=
    pbString 1 "35834a8a"
    ++ pbString 2 "mainnet"
    ++ pbVarint 3 342450001
    ++ pbString 4 "sui-node/1.83.1"
    ++ pbVarint 7 1732900001999

  let hdrsA : Array RpcHeader := #[
    ⟨"content-type", "application/grpc"⟩,
    ⟨"grpc-status", "0"⟩,
    ⟨"Date", "Mon, 30 Nov 2026 16:00:00 GMT"⟩,
    ⟨"X-Request-Id", "req-aaa-111"⟩,
    ⟨"X-Sui-Timestamp-Ms", "1732900001000"⟩
  ]
  let hdrsB : Array RpcHeader := #[
    ⟨"x-request-id", "req-bbb-222"⟩,
    ⟨"grpc-status", "0"⟩,
    ⟨"Server", "sui-node"⟩,
    ⟨"content-type", "application/grpc"⟩,
    ⟨"x-sui-timestamp-ms", "1732900001999"⟩
  ]
  let hdrsBadStatus : Array RpcHeader := #[
    ⟨"content-type", "application/grpc"⟩,
    ⟨"grpc-status", "14"⟩
  ]

  let respP : RpcResponse := ⟨.grpcProtobuf, svcMethod, 200, true, hdrsA, pbPrimary, 1200⟩
  let respR_Exact : RpcResponse := ⟨.grpcProtobuf, svcMethod, 200, true, hdrsA, pbRefSame, 1800⟩
  let respR_Norm : RpcResponse := ⟨.grpcProtobuf, svcMethod, 200, true, hdrsB, pbRefDiffVolatile, 1900⟩
  let respR_Div : RpcResponse := ⟨.grpcProtobuf, svcMethod, 200, true, hdrsB, pbRefDiffHeight, 1700⟩
  let respR_BadHdr : RpcResponse := ⟨.grpcProtobuf, svcMethod, 200, true, hdrsBadStatus, pbPrimary, 1700⟩
  let respR_Status : RpcResponse := ⟨.grpcProtobuf, svcMethod, 503, true, hdrsA, pbPrimary, 1700⟩
  let respP_Err : RpcResponse := ⟨.grpcProtobuf, svcMethod, 0, false, #[], ByteArray.empty, 500000⟩
  let respR_Err : RpcResponse := ⟨.grpcProtobuf, svcMethod, 0, false, #[], ByteArray.empty, 500000⟩

  let dExact := compareResponses svcCfg respP respR_Exact
  let dNorm := compareResponses svcCfg respP respR_Norm
  let dDiv := compareResponses svcCfg respP respR_Div
  let dBadHdr := compareResponses svcCfg respP respR_BadHdr
  let dStatus := compareResponses svcCfg respP respR_Status
  let dPErr := compareResponses svcCfg respP_Err respR_Exact
  let dRErr := compareResponses svcCfg respP respR_Err

  let pbCompareOk :=
    DiffKind.eq dExact.kind .exactMatch && dExact.firstDiffOffset.isNone
    && DiffKind.eq dNorm.kind .normalizedMatch && dNorm.firstDiffOffset.isNone
    && DiffKind.eq dDiv.kind .bodyDivergence
    && (match dDiv.firstDiffField with | some fno => fno == 3 | none => false)
    && dDiv.firstDiffOffset.isSome
    && DiffKind.eq dBadHdr.kind .bodyDivergence
    && DiffKind.eq dStatus.kind .statusMismatch
    && DiffKind.eq dPErr.kind .primaryError
    && DiffKind.eq dRErr.kind .referenceError
  allOk := (← check "shadow_protobuf_exact_normalized_divergence_and_errors" pbCompareOk) && allOk

  -- 6b. JSON-RPC 2.0 comparison (normalized volatile keys vs real result divergence)
  let jsonCfg := NormalizeConfig.default
  let jp := "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{\"totalBalance\":\"5000000\"},\"timestampMs\":1001}".toUTF8
  let jrNorm := "{ \"jsonrpc\": \"2.0\", \"id\": 1, \"timestampMs\": 9999, \"result\": {\"totalBalance\":\"5000000\"}, \"server\": \"sui-node\" }".toUTF8
  let jrDiv := "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{\"totalBalance\":\"5000001\"},\"timestampMs\":1001}".toUTF8
  let jRespP : RpcResponse := ⟨.jsonRpc2, "suix_getBalance", 200, true, hdrsA, jp, 900⟩
  let jRespRNorm : RpcResponse := ⟨.jsonRpc2, "suix_getBalance", 200, true, hdrsB, jrNorm, 1100⟩
  let jRespRDiv : RpcResponse := ⟨.jsonRpc2, "suix_getBalance", 200, true, hdrsA, jrDiv, 1100⟩

  let djNorm := compareResponses jsonCfg jRespP jRespRNorm
  let djDiv := compareResponses jsonCfg jRespP jRespRDiv
  let jsonCompareOk :=
    DiffKind.eq djNorm.kind .normalizedMatch
    && DiffKind.eq djDiv.kind .bodyDivergence
    && djDiv.firstDiffOffset.isSome
  allOk := (← check "shadow_jsonrpc2_normalization_and_divergence" jsonCompareOk) && allOk

  -- ==========================================================================
  -- 7. Latency Histogram, ShadowStats Conservation, Session & Cutover Gate
  -- ==========================================================================
  let mut hist := LatencyHist.empty
  -- Record 100 samples: 50 at 400us (bucket 2: <=500), 45 at 2000us (bucket 4: <=2500), 5 at 20000us (bucket 7: <=25000)
  for _ in [0:50] do
    hist := hist.record 400
  for _ in [0:45] do
    hist := hist.record 2000
  for _ in [0:5] do
    hist := hist.record 20000
  let histOk :=
    hist.count == 100
    && hist.bucketSum == 100
    && hist.p50 == 500
    && hist.p95 == 2500
    && hist.p99 == 25000
    && hist.p50 <= hist.p95
    && hist.p95 <= hist.p99
    && hist.maxUs == 20000
  allOk := (← check "shadow_latency_histogram_conservation_and_percentiles" histOk) && allOk

  -- ShadowSession accounting + CutoverPolicy pass/fail tests
  let mut sess := ShadowSession.init svcCfg 16
  for _ in [0:6] do
    let (s', _) := sess.recordPair respP respR_Exact
    sess := s'
  for _ in [0:4] do
    let (s', _) := sess.recordPair respP respR_Norm
    sess := s'
  let agg := sess.aggregate
  let conserved :=
    agg.total == agg.exactMatch + agg.normalizedMatch + agg.statusMismatch
      + agg.bodyDivergence + agg.primaryErrors + agg.referenceErrors
  let policy : CutoverPolicy :=
    { minSamples := 10, maxPrimaryErrors := 0, maxP99RegressionUs := 5000, minParityBps := 10000 }
  let policyNeedMore : CutoverPolicy :=
    { minSamples := 11, maxPrimaryErrors := 0, maxP99RegressionUs := 5000, minParityBps := 10000 }
  let vReady := evaluateCutover policy agg
  let vSmall := evaluateCutover policyNeedMore agg

  -- Add 1 divergence -> must fail divergenceDetected and parityBps < 10000
  let (sessDiv, _) := sess.recordPair respP respR_Div
  let vDiv := evaluateCutover policy sessDiv.aggregate

  -- Add 1 primary error on clean session -> must fail tooManyPrimaryErrors
  let (sessErr, _) := sess.recordPair respP_Err respR_Exact
  let vErr := evaluateCutover policy sessErr.aggregate

  -- Slow primary (p99 = 500000us vs reference 2500us) -> must fail p99LatencyRegression
  let slowP : RpcResponse := { respP with latencyUs := 400000 }
  let mut sessSlow := ShadowSession.init svcCfg 16
  for _ in [0:10] do
    let (s', _) := sessSlow.recordPair slowP respR_Exact
    sessSlow := s'
  let vSlow := evaluateCutover policy sessSlow.aggregate

  let methodTrackedOk :=
    match sess.getMethodStats svcMethod with
    | some ms => ms.total == 10 && ms.exactMatch == 6 && ms.normalizedMatch == 4
    | none => false

  let cutoverOk :=
    conserved
    && agg.total == 10 && agg.parityBps == 10000
    && CutoverVerdict.eq vReady .ready && vReady.isReady
    && CutoverVerdict.eq vSmall .insufficientSamples
    && CutoverVerdict.eq vDiv .divergenceDetected && sessDiv.aggregate.parityBps < 10000
    && sessDiv.recentDiffs.size == 1
    && CutoverVerdict.eq vErr .tooManyPrimaryErrors && sessErr.aggregate.parityBps < 10000
    && CutoverVerdict.eq vSlow .p99LatencyRegression
    && methodTrackedOk
  allOk := (← check "shadow_session_stats_conservation_and_cutover_gate" cutoverOk) && allOk

  if allOk then
    IO.println "ALL zui_gpu_shadow TESTS PASSED"
  else
    IO.println "SOME zui_gpu_shadow TESTS FAILED"
    IO.Process.exit 1
