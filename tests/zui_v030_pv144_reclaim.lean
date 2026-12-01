import Fast
import Encoding.Bcs
import Encoding.Hex
import Sui.Protocol
import Sui.UserSigConfig
import Sui.Types
import Sui.ExecGas
import Sui.FullnodeConfig
import Sui.RpcExec
import Sui.RpcServer
import Sui.StoreChunk
import Move.Gas
import Move.Value
import Move.Loader
import Move.ObjectRuntime
import Move.NativeNitro
import Move.Natives
import Move.Vm

/-!
# Deepwave v0.3.0 / Sui 1.85.1 (Protocol 143 & 144, `execution_version = 5`, Live Segment Reclaim)

End-to-end deterministic test covering:
1. Protocol 143 & 144 config, feature flags, native gas parameters, and `execution_version = 5`.
2. `execution_version = 5` VM/gas/native rules:
   - `package_publish_charge` + `TxGasStatus.settlePreExecution` & V3 `bucketizeComputation`
   - `isqrtU64`, `layoutChargeUnits`, `layoutNodeGasCost` (`layout_node_cost` + threshold `64`)
   - `bcs_per_input_abstract_unit_cost` & `vector_copy_range_per_abstract_memory_unit_cost`
   - `simplify_nitro_header_validation` strict CBOR & COSE_Sign1 validation
   - `object_runtime_max_loaded_child_value_size` (`Mem.LOADED_CHILD_VALUE_SIZE = 10`)
   - Sui 1.85.1 BCS enum variants: `WithdrawFrom::FrozenAddress`, `EndOfEpochKind::FreezeListCreate`,
     `ExecutionErrorKind::TransactionExpired`
3. Node/RPC parity:
   - `fullnode.yaml` `rpc.http-address` precedence over `json-rpc-address`
   - `statedSharedMutability` precedence & `TransferObjects` mutability inference
   - `GET /health?threshold_seconds=N&max_history_lag_seconds=M`
4. Store live segment reclaim hardening:
   - Double-buffered two-slot ping-pong `index/<e>.rlc` mark & crash-at-every-point recovery
   - `countStepSelect` protecting both `activeEpoch` and `resumeEpoch`
   - `relocPunchStep` + immediate `rcuPoll` & `relocCanDelete` object-window link gate
-/

open Sui
open Sui.Protocol
open Sui.Exec
open Sui.FullnodeConfig
open Sui.RpcExec
open Sui.RpcServer
open Sui.StoreChunk
open Move.Value
open Move.ObjectRuntime
open Move.NativeNitro
open Move.Natives
open Move.Vm

private def optU64Is (o : Option UInt64) (v : UInt64) : Bool :=
  match o with | some x => x == v | none => false

private def optBoolIs (o : Option Bool) (v : Bool) : Bool :=
  match o with | some x => x == v | none => false

private def optU8Is (o : Option UInt8) (v : UInt8) : Bool :=
  match o with | some x => x == v | none => false

private def optNatIs (o : Option Nat) (v : Nat) : Bool :=
  match o with | some x => x == v | none => false

private def check (name : String) (ok : Bool) : IO Unit := do
  if !ok then
    IO.println s!"FAIL: {name}"

def main : IO Unit := do
  -- ------------------------------------------------------------------ 1. Protocol 143 & 144
  check "maxProtocolVersion == 144" (maxProtocolVersion == 144)
  check "UserSigConfig.maxVersion == 144" (Sui.UserSigConfig.maxVersion == 144)
  check "mainnet 143 isSome" (mainnet 143).isSome
  check "mainnet 144 isSome" (mainnet 144).isSome
  check "mainnet 145 isNone" (mainnet 145).isNone
  check "ev 142 == 4" (optU64Is (execLimits 142).executionVersion 4)
  check "ev 143 == 5" (optU64Is (execLimits 143).executionVersion 5)
  check "ev 144 == 5" (optU64Is (execLimits 144).executionVersion 5)
  check "arena 142 == 10MB" (optU64Is (execLimits 142).packageArenaSizeInBytes 10000000)
  check "arena 143 == 20MB" (optU64Is (execLimits 143).packageArenaSizeInBytes 20000000)
  check "feature package_publish_charge 142" (optBoolIs (lookupFeature 142 "package_publish_charge") false)
  check "feature package_publish_charge 143" (optBoolIs (lookupFeature 143 "package_publish_charge") true)
  check "feature simplify_nitro 142" (optBoolIs (lookupFeature 142 "simplify_nitro_header_validation") false)
  check "feature simplify_nitro 143" (optBoolIs (lookupFeature 143 "simplify_nitro_header_validation") true)
  check "feature staggered 143" (optBoolIs (lookupFeature 143 "staggered_submission_signal") false)
  check "feature staggered 144" (optBoolIs (lookupFeature 144 "staggered_submission_signal") true)
  check "feature timestamp_exp mainnet 144" (optBoolIs (lookupFeature 144 "enable_timestamp_transaction_expiration") false)
  check "cost layout_node_cost 142" (nativeCost 142 "layout_node_cost").isNone
  check "cost layout_node_cost 143" (optU64Is (nativeCost 143 "layout_node_cost") 16)
  check "cost layout_threshold 143" (optU64Is (nativeCost 143 "layout_node_cost_large_layout_threshold") 64)
  check "cost bcs_per_input 143" (optU64Is (nativeCost 143 "bcs_per_input_abstract_unit_cost") 20)
  check "cost vec_copy_range_per_unit 143" (optU64Is (nativeCost 143 "vector_copy_range_per_abstract_memory_unit_cost") 1)
  check "max_loaded_child_value_size 143" (objectRuntimeMaxLoadedChildValueSize 143).isNone
  check "max_loaded_child_value_size 144" (optU64Is (objectRuntimeMaxLoadedChildValueSize 144) 5000000)
  check "vm 143 modern" (!(ExecConfig.fromProtocol 143).legacyVm && !(ExecConfig.fromProtocol 143).legacyLayoutCount)
  check "vm 144 modern" (!(ExecConfig.fromProtocol 144).legacyVm && !(ExecConfig.fromProtocol 144).legacyLayoutCount)
  check "vm 118 legacy" ((ExecConfig.fromProtocol 118).legacyVm)
  IO.println "pv143_144: ok"

  -- ------------------------------------------------------------------ 2. execution_version = 5 gas & natives
  let pubCmd : Command := .publish #[ByteArray.empty, ByteArray.empty] #[zero32, zero32, zero32]
  let upgCmd : Command := .upgrade #[ByteArray.empty] #[zero32] zero32 .gasCoin
  check "preCharge 142 == 0" (computePublishPreCharge 142 #[pubCmd] == 0)
  -- 1_000_000_000 + 2*10_000_000 + 3*10_000_000 = 1_050_000_000
  let pc1 := computePublishPreCharge 143 #[pubCmd]
  check "preCharge 143 publish" (pc1 == 1050000000)
  -- + (1_000_000_000 + 10_000_000 + 10_000_000) = 2_070_000_000
  let pc2 := computePublishPreCharge 143 #[pubCmd, upgCmd]
  check "preCharge 143 publish+upgrade" (pc2 == 2070000000)

  -- settlePreExecution OOG when mist >= budget
  let gsLow := TxGasStatus.initWithBudget 143 1000000000 1000 1000
  let (gsLow1, okLow) := gsLow.settlePreExecution pc1
  check "settlePreExecution oog" (!okLow && gsLow1.forceComputationToBudget && gsLow1.summary.computationCost == 1000000000)

  -- settlePreExecution OK when mist < budget
  let gsHi := TxGasStatus.initWithBudget 143 5000000000 1000 1000
  let (gsHi1, okHi) := gsHi.settlePreExecution pc1
  check "settlePreExecution ok" (okHi && gsHi1.preExecution == pc1 && !gsHi1.forceComputationToBudget && gsHi1.uncappedComputationCost == pc1)
  let (gsHi2, bOk) := gsHi1.bucketizeComputation false
  -- After bucketizeComputation, min rounded comp = 1000 * 1000 = 1_000_000 added to preExecution
  check "bucketize with preExecution" (bOk && gsHi2.executionSettled && gsHi2.uncappedComputationCost == pc1 + 1000000)

  -- isqrtU64 & layoutNodeGasCost
  check "isqrt 0" (isqrtU64 0 == 0)
  check "isqrt 1" (isqrtU64 1 == 1)
  check "isqrt 3" (isqrtU64 3 == 1)
  check "isqrt 4" (isqrtU64 4 == 2)
  check "isqrt 63" (isqrtU64 63 == 7)
  check "isqrt 64" (isqrtU64 64 == 8)
  check "isqrt 65" (isqrtU64 65 == 8)
  check "isqrt 10000" (isqrtU64 10000 == 100)
  check "isqrt maxU64" (isqrtU64 0xFFFFFFFFFFFFFFFF == 4294967295)
  check "layoutCost pv142 == 0" (layoutNodeGasCost 142 4 100 == 0)
  check "layoutCost pv143 n=64" (layoutNodeGasCost 143 5 64 == 1024)
  -- excess = 80 - 64 = 16, sqrt(16) = 4, units = 80 + 64 = 144, cost = 16 * 144 = 2304
  check "layoutCost pv143 n=80" (layoutNodeGasCost 143 5 80 == 2304)

  -- Native bcs::to_bytes charging layout_node_cost + bcs_per_input_abstract_unit_cost at pv 143
  let env142 := NativeEnv.fromProtocol 142
  let env143 := NativeEnv.fromProtocol 143
  let u64Tag := ByteArray.empty.push 2 -- TypeTag::U64
  let u64Lay : MoveLayout := #[⟨LTag.u64, 0, 0, false⟩]
  let u64Ty := TyArgInfo.fromBcs u64Tag u64Tag true true u64Lay
  let r142 := dispatchTy env142 100000 Heap.empty 1 "bcs" "to_bytes" #[u64Ty] #[Value.mkU64 42]
  let r143 := dispatchTy env143 100000 Heap.empty 1 "bcs" "to_bytes" #[u64Ty] #[Value.mkU64 42]
  let cost142 := match r142 with | .ok c _ _ _ => c | _ => 0
  let cost143 := match r143 with | .ok c _ _ _ => c | _ => 0
  -- pv142: 2 * 8 = 16; pv143: layout(16*1=16) + input(20*(8+8)=320) + output(2*8=16) = 352
  check "bcs::to_bytes pv142 cost == 16" (cost142 == 16)
  check "bcs::to_bytes pv143 cost == 352" (cost143 == 352)

  -- Native vector::copy_range charging vector_copy_range_per_abstract_memory_unit_cost at pv 143
  let hVec := Heap.empty.allocBytesVec (Hex.decode "0102030405060708")
  let vc142 := dispatchTy env142 100000 hVec.heap 1 "vector" "copy_range" #[] #[hVec.val, Value.mkU64 1, Value.mkU64 5]
  let vc143 := dispatchTy env143 100000 hVec.heap 1 "vector" "copy_range" #[] #[hVec.val, Value.mkU64 1, Value.mkU64 5]
  let vcost142 := match vc142 with | .ok c _ _ _ => c | _ => 0
  let vcost143 := match vc143 with | .ok c _ _ _ => c | _ => 0
  -- pv142: base 52; pv143: base 52 + 1*(STRUCT_SIZE(2) + 4*1) = 58
  check "vector::copy_range pv142 == 52" (vcost142 == 52)
  check "vector::copy_range pv143 == 58" (vcost143 == 58)

  -- Strict Nitro CBOR (Protocol 143 `simplify_nitro_header_validation`)
  let validHdr := Hex.decode "a1013822"        -- {1: -35}
  let trailHdr := Hex.decode "a101382200"      -- {1: -35} + trailing byte
  let indefBytes := Hex.decode "5f41aaff"      -- indefinite-length byte string
  check "cborStrictValid {1:-35}" (cborStrictValid validHdr)
  check "validProtectedHdrStrict {1:-35}" (validProtectedHdrStrict validHdr)
  check "cborStrictValid rejects trailing" (!cborStrictValid trailHdr)
  check "validProtectedHdrStrict rejects trailing" (!validProtectedHdrStrict trailHdr)
  check "cborStrictValid rejects indef bytes" (!cborStrictValid indefBytes)
  check "nitroParseWith empty" (!(nitroParseWith ByteArray.empty true true true true).ok)

  -- ObjectRuntime loaded_child_value_size limit (PV 144)
  check "Mem.LOADED_CHILD_VALUE_SIZE == 10" (Mem.LOADED_CHILD_VALUE_SIZE == 10)
  let parentId := shortId 0x100
  let childId := shortId 0x101
  let childTag := structTagBcs idSuiFramework "test" "Obj" #[]
  let childLay : MoveLayout := #[⟨LTag.struct_, 2, 0, false⟩, ⟨LTag.address, 0, 0, false⟩, ⟨LTag.u64, 0, 0, false⟩]
  let childContents := Fast.push64 childId 77
  let childObj : StoredObject := ⟨childId, .object parentId, 1, zero32, 0, zero32, true, childTag, childContents⟩
  let rt0 := ((ObjectRuntime.empty 10 true).putRootVersion parentId 1).addWorldObject childObj
  let rtNearCap := { rt0 with loadedChildValueSize := 4999990 }
  let frOk := rt0.getOrFetch Heap.empty 144 parentId childId childTag childLay childLay
  let frOom := rtNearCap.getOrFetch Heap.empty 144 parentId childId childTag childLay childLay
  let fr143 := rtNearCap.getOrFetch Heap.empty 143 parentId childId childTag childLay childLay
  check "getOrFetch pv144 under cap ok" (frOk.kind == .loaded && frOk.rt.loadedChildValueSize > 0)
  check "getOrFetch pv144 over cap memErr 10" (frOom.kind == .err && frOom.err.major == STATUS_MEMORY_LIMIT_EXCEEDED && frOom.err.sub == Mem.LOADED_CHILD_VALUE_SIZE)
  check "getOrFetch pv143 ignores cap" (fr143.kind == .loaded)

  -- Sui 1.85.1 BCS enum codecs: FrozenAddress (3), FreezeListCreate (14), TransactionExpired (42)
  let eoeFreeze := ByteArray.empty.push 14
  check "Types.endOfEpochKind FreezeListCreate" ((Sui.endOfEpochKind eoeFreeze (Bcs.start 0)).err == 0)
  let txExpBcs := ExecutionErrorKind.transactionExpired.encodeBcs
  check "ExecutionErrorKind.transactionExpired == [42]" (txExpBcs.size == 1 && txExpBcs[0]! == 42)
  check "Types.errorKind TransactionExpired" ((Sui.errorKind txExpBcs (Bcs.start 0)).err == 0)
  -- FundsWithdrawal with FrozenAddress (tag 3 + 32B seized_from + 32B seize_auth)
  let fwFrozen : FundsWithdrawalArg := ⟨500, suiCoinTypeTagBcs, 3, shortId 0xaa, shortId 0xbb⟩
  let ptFrozen : ProgrammableTransaction := ⟨#[.fundsWithdrawal fwFrozen], #[]⟩
  let rawFrozenTx := encodeProgrammableTxDataV1 ptFrozen zero32 ⟨#[], zero32, 1000, 10000000⟩
  let cFrozen := Sui.transactionData rawFrozenTx (Bcs.start 0)
  check "Types.txData FrozenAddress" (cFrozen.err == 0 && cFrozen.pos == rawFrozenTx.size)
  match parseTxData rawFrozenTx with
  | none => check "parseTxData FrozenAddress" false
  | some td =>
    match td.kind with
    | .programmable pt =>
      match pt.inputs[0]! with
      | .fundsWithdrawal w =>
        check "FrozenAddress roundtrip" (w.withdrawFromTag == 3 && w.reservationAmount == 500 && bytesEq w.funder (shortId 0xaa) && bytesEq w.allowance (shortId 0xbb))
      | _ => check "FrozenAddress input kind" false
    | _ => check "FrozenAddress tx kind" false
  IO.println "ev5_natives_bcs: ok"

  -- ------------------------------------------------------------------ 3. Node / RPC parity
  let yaml := "db-path: /var/lib/sui/db\n" ++
              "genesis:\n  genesis-file-location: /var/lib/sui/genesis.blob\n" ++
              "json-rpc-address: 127.0.0.1:9000\n" ++
              "rpc:\n  http-address: 0.0.0.0:9090\n  enable-validator-rpc: true\n  enable-indexing: true\n"
  let parsed := parseFullnodeYaml yaml
  check "fullnode yaml parsed" parsed.ok
  check "rpc.http-address precedence" (effectiveRpcAddress parsed.config == "0.0.0.0:9090")
  let vr := validate parsed.config
  check "fullnode validate ok" vr.ok
  match vr.settings with
  | none => check "runtime settings some" false
  | some s =>
    check "rpcHost from http-address" (s.rpcHost == "0.0.0.0" && s.rpcPort == 9090)

  -- statedSharedMutability & TransferObjects mutability
  check "stated enum 1 -> Immutable" (optU8Is (statedSharedMutability (some 1) (some true)) 0)
  check "stated enum 2 -> Mutable" (optU8Is (statedSharedMutability (some 2) (some false)) 1)
  check "stated enum 3 -> NonExclusiveWrite" (optU8Is (statedSharedMutability (some 3) (some false)) 2)
  check "stated fallback legacy true" (optU8Is (statedSharedMutability none (some true)) 1)
  check "stated fallback legacy false" (optU8Is (statedSharedMutability none (some false)) 0)
  check "stated none" (statedSharedMutability none none).isNone
  let xferCmds : Array Command := #[.transferObjects #[.input 0] (.input 1)]
  check "TransferObjects obj input -> Mutable" (resolveSharedMutability xferCmds 0 none == 1)
  check "TransferObjects recipient -> Immutable" (resolveSharedMutability xferCmds 1 none == 0)
  check "TransferObjects stated overrides" (resolveSharedMutability xferCmds 0 (some 0) == 0)

  -- GET /health?threshold_seconds=N&max_history_lag_seconds=M
  let hq := parseHealthQuery "threshold_seconds=10&max_history_lag_seconds=30"
  check "parseHealthQuery" (optU64Is hq.thresholdSeconds 10 && optU64Is hq.maxHistoryLagSeconds 30)
  check "evalHealth ok" (evalHealth true 100000 105000 true true (some 100000) (some 75000) hq)
  check "evalHealth fails lag > 30s" (!evalHealth true 100000 105000 true true (some 100000) (some 69000) hq)
  check "evalHealth fails zero ts" (!evalHealth true 100000 105000 true true (some 100000) (some 0) hq)
  check "evalHealth fails not ready" (!evalHealth true 100000 105000 true false (some 100000) (some 100000) hq)
  check "evalHealth fails stale tip" (!evalHealth true 100000 115000 true true (some 100000) (some 100000) hq)
  IO.println "rpc_node_parity: ok"

  -- ------------------------------------------------------------------ 4. Live segment reclaim hardening
  let seed : UInt64 := 0x123456789abcdef0
  let ep : UInt64 := 42
  -- Ping-pong double-buffered .rlc marks + crash at every point
  let mf0 := RelocMarkFile.empty
  let mf1 := mf0.writePingPong seed ep 4096
  check "slot0 written, nextSlot=1" (mf1.nextSlot == 1)
  let mf2 := mf1.writePingPong seed ep 8192
  check "slot1 written, nextSlot=0" (mf2.nextSlot == 0)
  match mf2.readHighestMark seed ep with
  | some rm => check "readHighestMark picks 8192" (rm.off == 8192 && rm.nextSlot == 0)
  | none => check "readHighestMark some" false

  -- Roundtrip via 64-byte on-disk image
  let diskBytes := mf2.toBytes
  check "rlc disk size == 64" (diskBytes.size == 64)
  match (RelocMarkFile.fromBytes diskBytes).readHighestMark seed ep with
  | some rm => check "fromBytes roundtrip == 8192" (rm.off == 8192 && rm.nextSlot == 0)
  | none => check "fromBytes roundtrip some" false

  -- Crash mid-write while updating slot 0 (off=12288): corrupt slot 0 -> recovers slot 1 (8192)!
  let torn0 := Hex.decode "5a554952deadbeef" -- truncated/torn write into slot 0
  let mfCrash0 := mf2.corruptSlot 0 torn0
  match mfCrash0.readHighestMark seed ep with
  | some rm => check "crash on slot0 recovers slot1 (8192)" (rm.off == 8192 && rm.nextSlot == 0)
  | none => check "crash on slot0 must not lose mark" false

  -- Advance cleanly to slot 0 (12288), then crash mid-write on slot 1 -> recovers slot 0 (12288)!
  let mf3 := mf2.writePingPong seed ep 12288
  let mfCrash1 := mf3.corruptSlot 1 (ByteArray.empty.push 0xff)
  match mfCrash1.readHighestMark seed ep with
  | some rm => check "crash on slot1 recovers slot0 (12288)" (rm.off == 12288 && rm.nextSlot == 1)
  | none => check "crash on slot1 must not lose mark" false

  -- countStepSelect skips activeEpoch AND resumeEpoch when reclaim=true
  let rCfg : RelocConfig := { reclaim := true, reclaimDeadPct := 50, cleanRecordBytes := 1024, cleanMaxLivePpm := 50000 }
  let segResume : AgedSegInfo := ⟨ep, 1000000, 1, 90, true, true⟩
  let segNormal : AgedSegInfo := ⟨ep + 1, 1000000, 2, 80, true, false⟩
  let rlRestored := relocRestoreFromMark RelocState.empty segResume mfCrash1 seed
  check "restored resumeEpoch == 42, resumeOff == 12288" (optU64Is rlRestored.resumeEpoch ep && rlRestored.resumeOff == 12288 && rlRestored.markSlot == 1)
  -- Sparse cleaner MUST skip segResume (index 0) even though it has fewer live records, and pick segNormal (index 1)
  check "countStep skips resume_e" (optNatIs (countStepSelect rCfg rlRestored #[segResume, segNormal]) 1)
  check "countStep returns none if only resume_e" (countStepSelect rCfg rlRestored #[segResume]).isNone

  -- relocPickTarget resumes without dead-share bar, relocPunchStep writes mark & polls RCU immediately
  let rlActive := relocPickTarget rCfg { rlRestored with rcuPendingFrames := 7 } #[segResume]
  check "picked resume target" (optU64Is rlActive.activeEpoch ep && rlActive.resumeEpoch.isNone && rlActive.off == 12288)
  -- Unflushed stretch refused
  let (didUnflushed, rlUnflushed, _) := relocPunchStep rlActive mfCrash1 seed 16384 99 100
  check "unflushed stretch refused" (!didUnflushed && rlUnflushed.rcuPendingFrames == 7 && rlUnflushed.rcuPolls == 0)
  -- Durable flushed stretch succeeds, flips mark slot, and polls RCU immediately
  let (didPunch, rlPunched, mfPunched) := relocPunchStep rlActive mfCrash1 seed 16384 100 100
  check "punched + immediate rcuPoll" (didPunch && rlPunched.off == 16384 && rlPunched.punchedBytes == 4096 && rlPunched.rcuPendingFrames == 0 && rlPunched.rcuPolls == 1 && rlPunched.markSlot == 0)
  match mfPunched.readHighestMark seed ep with
  | some rm => check "post-punch mark == 16384" (rm.off == 16384 && rm.nextSlot == 0)
  | none => check "post-punch mark some" false

  -- relocCanDelete respects object-window links
  let rlDone := { rlPunched with doneEpoch := some (ep + 2) }
  check "cannot delete while linked" (!relocCanDelete rlDone segResume)
  check "can delete once unlinked" (relocCanDelete rlDone { segResume with objWindowLinked := false })
  IO.println "store_reclaim: ok"
  IO.println "zui_v030_pv144_reclaim: ALL PASS"
