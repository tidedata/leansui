import Sys
import Args
import Sui.StoreChunk
import Sui.LsmIndex
import Sui.HistoryIndex
import Sui.SnapshotWrite
import Sui.StoreDst
import Sui.ConsensusCore
import Sui.ValidatorNode
import Net.Tls13Server
import Sui.FullnodeConfig
import Sui.RpcDisplay
import Sui.RpcReflection
import Sui.QuorumDriver
import Sui.RpcExec
import Net.Http3
import Sui.NativeProto
import Sui.SourceRacer
import Sui.EdgeProxy
import Sui.Standby
import Crypto.GpuEngine
import Sui.ShadowDiff

/-!
# Full `zui`-Parity CLI Commands (`consensus`, `validator`, `config`, `dst`, `gpu`, `shadow`)

Exposes `lean-sui-client`'s pure-Lean `zui`-parity subsystems directly from the `leansui` binary:
- `leansui consensus [--validators 4|7] [--rounds N] [--byzantine|--silent|--delayed]`
- `leansui validator` — 4-validator localnet (BLS PoP, DKG/ECIES randomness, object locks, BLS certs, epoch switch)
- `leansui config [--config-path FILE]` — `sui-node` drop-in `fullnode.yaml` parser & validator
- `leansui dst [--cycles N] [--seed S]` — deterministic crash & fault-injection storage simulator
- `leansui gpu [--mode auto|off|force|check] [--emit msl|ptx]` — GPU calibration & Metal MSL / CUDA PTX emitters
- `leansui shadow` — RPC shadow-diff comparator & cutover gate status
-/

namespace RunZui

/-- Pure parsing of `--validators` / `--rounds` / scenario flags for `leansui consensus`. -/
def defaultSimConfig (validators rounds : Nat) (scenarioTag : String) :
    Sui.Consensus.SimConfig :=
  let n := if validators < 4 then 4 else validators
  let r := if rounds < 4 then 4 else rounds
  let scen : Sui.Consensus.SimScenario :=
    if scenarioTag == "byzantine" then .byzantineEquivocator
    else if scenarioTag == "silent" then .silentLeader
    else if scenarioTag == "delayed" then .delayedOutOfOrder
    else .honest
  { numValidators := n, rounds := r, scenario := scen,
    verifySignatures := true, mode := .roundRobin }

/-- Pure summary formatting of a Mysticeti `SimResult`. -/
def formatSimSummary (cfg : Sui.Consensus.SimConfig) (res : Sui.Consensus.SimResult) : String :=
  s!"mysticeti-sim validators={cfg.numValidators} rounds={cfg.rounds} " ++
  s!"honest={res.honestCount} agree={res.allHonestAgree} " ++
  s!"commits={res.minCommits}..{res.maxCommits} proposed={res.totalBlocksProposed} " ++
  s!"txs={res.finalizedTxsTotal} rejected={res.rejectedTxsTotal} " ++
  s!"maxSuspended={res.maxSuspendedObserved}"

/-- Pure summary formatting of a 4-validator `LocalnetResult`. -/
def formatLocalnetSummary (res : Sui.ValidatorNode.LocalnetResult) : String :=
  s!"validator-localnet ok={res.ok} pop4={res.popAllValid} " ++
  s!"dkg_t={res.dkgThreshold} dkg_match={res.dkgPubkeysMatch} " ++
  s!"beacon_agree={res.beaconSubsetsAgree} tx1_cert={res.tx1Certified} " ++
  s!"double_spend_blocked={res.doubleSpendRejectedAll4} jwk_quorum={res.jwkQuorumReached} " ++
  s!"cp0={res.cp0Verified} cp1={res.cp1Verified} cp2_eoe={res.cp2EoeVerified} " ++
  s!"reconfig_epoch={res.reconfiguredEpoch} cp3={res.cp3Epoch1Verified}"

/-- Pure summary formatting of a `StoreDst.DstReport`. -/
def formatDstSummary (rep : Sui.StoreDst.DstReport) : String :=
  s!"store-dst ok={rep.ok} seed={rep.seed} cycles={rep.cycles} " ++
  s!"writes={rep.totalWrites} acked={rep.ackedCommits} crashes={rep.totalCrashes} " ++
  s!"corrupted={rep.corruptedCommitted} torn={rep.tornTailsTruncated} " ++
  s!"watermark={rep.finalWatermark}"

/-- Pure clamping of DST cycles into `[1, 10000]`. -/
def clampDstCycles (n : Nat) : Nat :=
  if n == 0 then 1 else if n > 10000 then 10000 else n

/-- Pure GPU calibration & kernel report for a given mode & batch size. -/
def formatGpuReport (mode : Crypto.GpuEngine.GpuMode) (batchSize : Nat) : String := Id.run do
  let cal := Crypto.GpuEngine.CalibrationTable.default
  let dev := Crypto.GpuEngine.GpuDeviceInfo.appleMetal "Apple Silicon" 16 17179869184
  let mut out := s!"gpu mode={mode.name} batch={batchSize} ops={Crypto.GpuEngine.allGpuOpKinds.size}\n"
  for op in Crypto.GpuEngine.allGpuOpKinds do
    let chosen := Crypto.GpuEngine.selectBackend mode dev cal op batchSize
    let entry := cal.getOp op
    let mslBytes := (Crypto.GpuEngine.emitMetalShader op).toUTF8.size
    let ptxBytes := (Crypto.GpuEngine.emitCudaPtx op).toUTF8.size
    out := out ++ s!"  {op.name}: backend={chosen.name} minBatch={entry.minBatchSize} " ++
      s!"msl={mslBytes}B ptx={ptxBytes}B\n"
  return out

/-- Pure `ShadowDiff` smoke report verifying cutover gate invariants. -/
def runShadowSelfCheck : Sui.ShadowDiff.CutoverVerdict × Sui.ShadowDiff.ShadowStats := Id.run do
  let mut sess := Sui.ShadowDiff.ShadowSession.init Sui.ShadowDiff.NormalizeConfig.default 16
  let sampleBody := (ByteArray.empty.push 0x08).push 0x2a
  let method := "/sui.rpc.v2.LedgerService/GetServiceInfo"
  let r1 : Sui.ShadowDiff.RpcResponse :=
    { protocol := .grpcProtobuf, method := method, statusCode := 0, transportOk := true,
      headers := #[⟨"date", "Mon"⟩], body := sampleBody, latencyUs := 420 }
  let r2 : Sui.ShadowDiff.RpcResponse :=
    { protocol := .grpcProtobuf, method := method, statusCode := 0, transportOk := true,
      headers := #[⟨"date", "Tue"⟩], body := sampleBody, latencyUs := 450 }
  for _ in [0:10] do
    sess := (sess.recordPair r1 r2).1
  let policy : Sui.ShadowDiff.CutoverPolicy :=
    { minSamples := 10, maxPrimaryErrors := 0,
      maxP99RegressionUs := 5000, minParityBps := 10000 }
  return (Sui.ShadowDiff.evaluateCutover policy sess.aggregate, sess.aggregate)

/-- `leansui consensus [--validators 4|7] [--rounds N] [--byzantine|--silent|--delayed]` -/
def consensusMain (argStart : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut validators : Nat := 4
  let mut rounds : Nat := 12
  let mut scen : String := "honest"
  let mut i := argStart
  while i < argc do
    let a ← Sys.arg i
    if a == "--validators" && i + 1 < argc then
      let v ← Sys.arg (i + 1)
      validators ← Args.number "--validators" v
      i := i + 2
    else if a == "--rounds" && i + 1 < argc then
      let v ← Sys.arg (i + 1)
      rounds ← Args.number "--rounds" v
      i := i + 2
    else if a == "--byzantine" then
      scen := "byzantine"; i := i + 1
    else if a == "--silent" then
      scen := "silent"; i := i + 1
    else if a == "--delayed" then
      scen := "delayed"; i := i + 1
    else
      Args.die s!"consensus: unknown option '{a}'"
  let cfg := defaultSimConfig validators rounds scen
  let res := Sui.Consensus.runSim cfg
  IO.println (formatSimSummary cfg res)
  if !res.allHonestAgree then
    Sys.exit 1

/-- `leansui validator` — executes the 4-validator Sui localnet harness end-to-end. -/
def validatorMain (_argStart : Nat) : IO Unit := do
  let res := Sui.ValidatorNode.runLocalnetDemo "leansui-localnet-seed".toUTF8
  IO.println (formatLocalnetSummary res)
  if !res.ok then
    IO.eprintln s!"validator-localnet error: {res.errMsg}"
    Sys.exit 1

/-- `leansui config [--config-path FILE]` — parses & validates `sui-node` `fullnode.yaml`. -/
def configMain (argStart : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut path : String := ""
  let mut i := argStart
  while i < argc do
    let a ← Sys.arg i
    if (a == "--config-path" || a == "-c") && i + 1 < argc then
      path ← Sys.arg (i + 1)
      i := i + 2
    else
      Args.die s!"config: unknown option '{a}'"
  let yamlText ←
    if path == "" then
      pure "db-path: /data/leansui\njson-rpc-address: 127.0.0.1:9000\nmetrics-address: 127.0.0.1:9184\nenable-index-processing: true\n"
    else do
      let bytes ← Sys.readFileAll path (4 * 1024 * 1024)
      if bytes.size == 0 then
        Args.die s!"config: cannot read '{path}'"
      pure (String.fromUTF8! bytes)
  let parsed := Sui.FullnodeConfig.parseFullnodeYaml yamlText
  let vres := Sui.FullnodeConfig.validate parsed.config
  if !vres.ok then
    for err in vres.errors do
      IO.eprintln s!"config error: {err}"
    Sys.exit 1
  match vres.settings with
  | some s =>
    IO.println s!"fullnode-config ok=true db={s.dbPath} rpc={s.rpcHost}:{s.rpcPort} metrics={s.metricsHost}:{s.metricsPort} p2p={s.p2pListenHost}:{s.p2pListenPort} tls={s.tlsEnabled} indexes={s.enableIndexProcessing}"
  | none =>
    Args.die "config: validation returned no settings"

/-- `leansui dst [--cycles N] [--seed S]` — deterministic crash & fault-injection storage check. -/
def dstMain (argStart : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut cycles : Nat := 100
  let mut seed : UInt64 := 0x51a7c0de
  let mut i := argStart
  while i < argc do
    let a ← Sys.arg i
    if a == "--cycles" && i + 1 < argc then
      let v ← Sys.arg (i + 1)
      cycles ← Args.number "--cycles" v
      i := i + 2
    else if a == "--seed" && i + 1 < argc then
      let v ← Sys.arg (i + 1)
      let n ← Args.number "--seed" v
      seed := n.toUInt64
      i := i + 2
    else
      Args.die s!"dst: unknown option '{a}'"
  let rep := Sui.StoreDst.runDstWorkload seed (clampDstCycles cycles)
  IO.println (formatDstSummary rep)
  if !rep.ok then
    IO.eprintln s!"store-dst error: {rep.err}"
    Sys.exit 1

/-- `leansui gpu [--mode auto|off|force|check] [--emit msl|ptx]` -/
def gpuMain (argStart : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut mode : Crypto.GpuEngine.GpuMode := .auto
  let mut emitKind : String := ""
  let mut i := argStart
  while i < argc do
    let a ← Sys.arg i
    if a == "--mode" && i + 1 < argc then
      let v ← Sys.arg (i + 1)
      match Crypto.GpuEngine.GpuMode.parse v with
      | some m => mode := m
      | none => Args.die s!"gpu: unknown mode '{v}'"
      i := i + 2
    else if a == "--emit" && i + 1 < argc then
      emitKind ← Sys.arg (i + 1)
      i := i + 2
    else
      Args.die s!"gpu: unknown option '{a}'"
  if emitKind == "msl" then
    IO.println (Crypto.GpuEngine.emitMetalShader .ed25519VerifyBatch)
  else if emitKind == "ptx" then
    IO.println (Crypto.GpuEngine.emitCudaPtx .ed25519VerifyBatch)
  else
    IO.print (formatGpuReport mode 256)

/-- `leansui shadow` — runs shadow-diff parity & cutover gate self-check. -/
def shadowMain (_argStart : Nat) : IO Unit := do
  let (verdict, stats) := runShadowSelfCheck
  let ready := match verdict with | .ready => true | _ => false
  IO.println s!"shadow-diff ready={ready} total={stats.total} exact={stats.exactMatch} normalized={stats.normalizedMatch} diverged={stats.diverged} parity_bps={stats.parityBps}"
  if !ready then
    Sys.exit 1

end RunZui
