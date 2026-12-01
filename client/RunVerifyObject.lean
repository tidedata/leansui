import Follower
import Net.GrpcWeb
import Sui.ObjectVerify
import Sui.MidEpochBootstrap

/-!
# `leansui verify-object <objectId> [--rpc URL]`

Light-mode cryptographic verification of a live Sui object over gRPC-web
(`sui.rpc.v2.LedgerService/{GetObject,GetTransaction,GetCheckpoint,GetEpoch}`).

1. Fetches `Object` BCS, `TransactionEffects` BCS (+ checkpoint hint), and the certifying
   checkpoint's `CheckpointSummary` + `ValidatorAggregatedSignature` + `CheckpointContents`
   (~5–10 KB total, no full checkpoint blob download).
2. Obtains a cryptographically verified `TrustedCommittee` for the checkpoint's epoch:
   - either from `--state FILE` (persisted `SUITC001` committee state), or
   - by walking `data/epochs/mainnet.epochs` from the hard-coded `mainnetGenesisDigest` anchor
     (in parallel via `Walkers`),
   and automatically advances across any newer end-of-epoch checkpoints via `GetEpoch` +
   `GetCheckpoint` + `TrustedCommittee.advanceFromProto` (real BLS12-381 quorum checks).
3. Verifies the complete cryptographic chain with pure `Sui.verifyObjectFromProto` and prints
   either a verified object summary or the explicit typed refusal reason.
-/

open Sui

def verifyObjectUsage : String :=
  "leansui verify-object — cryptographically verify a Sui object in light mode\n" ++
  "\n" ++
  "usage: leansui verify-object <objectId> [options]\n" ++
  "  <objectId>             Sui object ID (0x..., hex)\n" ++
  "  --rpc URL              gRPC-web endpoint (default: https://fullnode.mainnet.sui.io)\n" ++
  "                         also supports https://rpc.tide.ad\n" ++
  "  --version N            require exact object version N\n" ++
  "  --bundle PATH          epoch bundle (default: data/epochs/mainnet.epochs)\n" ++
  "  --state FILE           load/save persistable TrustedCommittee state (SUITC001)\n" ++
  "  --walkers N            parallel processes for genesis walk (default: 8)\n" ++
  "  --save-proof DIR       save raw proof files (committee.bin, checkpoint.pb, summary.bcs,\n" ++
  "                         sig.bcs, contents.bcs, effects.bcs, object.bcs) into DIR\n"

private def isHexChar (c : UInt8) : Bool :=
  (c >= 48 && c <= 57) || (c >= 97 && c <= 102) || (c >= 65 && c <= 70)

/-- Parses a Sui object ID (`0x...` or bare hex, 1..64 hex chars) into a 32-byte array. -/
private def parseObjectId (s : String) : Option ByteArray := Id.run do
  let raw := s.toUTF8
  let startOff := if raw.size >= 2 && raw[0]! == 48 && (raw[1]! == 120 || raw[1]! == 88) then 2 else 0
  let hexLen := raw.size - startOff
  if hexLen == 0 || hexLen > 64 then
    return none
  for i in [startOff:raw.size] do
    if !(isHexChar raw[i]!) then
      return none
  let mut padded := ByteArray.emptyWithCapacity 64
  for _ in [0:64 - hexLen] do
    padded := padded.push 48
  padded := padded ++ raw.extract startOff raw.size
  return some (Hex.decode (String.fromUTF8! padded))

/-- Advances a `TrustedCommittee` from its current epoch up to `targetEpoch` using untrusted
`GetEpoch` hints and real BLS12-381 verification on each end-of-epoch checkpoint. -/
private def advanceCommitteeToEpoch
    (c0 : GrpcWeb.Client)
    (tc0 : TrustedCommittee)
    (targetEpoch : UInt64) : IO (CommitteeStepResult × Nat × GrpcWeb.Client) := do
  let mut c := c0
  let mut tc := tc0
  let mut steps := 0
  while tc.epoch < targetEpoch do
    let curEpoch := tc.epoch
    let (epInfo, c1) ← GrpcWeb.getEpoch c curEpoch
    c := c1
    if !epInfo.ok then
      return (.err (.parseError s!"GetEpoch({curEpoch}) failed: {epInfo.err}"), steps, c)
    if !epInfo.hasLastCheckpoint then
      return (.err (.parseError s!"GetEpoch({curEpoch}) returned no last_checkpoint (epoch may not have ended)"), steps, c)
    let (ckResp, c2) ← GrpcWeb.getCheckpointProto c epInfo.lastCheckpoint false
    c := c2
    if !ckResp.ok then
      return (.err (.parseError s!"GetCheckpoint({epInfo.lastCheckpoint}) failed: {ckResp.err}"), steps, c)
    match tc.advanceFromProto ckResp.protoBytes with
    | .err e => return (.err e, steps, c)
    | .ok nextTc =>
      tc := nextTc
      steps := steps + 1
  return (.ok tc, steps, c)

/-- Walks the epoch bundle from `mainnetGenesisDigest` up to `targetEpoch` (capped at
`bd.entries.size`) using `walkers` parallel processes. -/
private def walkBundleToEpoch
    (bd : Bundle)
    (targetEpoch : UInt64)
    (walkers : Nat) : IO (Option TrustedCommittee × String) := do
  let n := bd.entries.size
  let stop := if targetEpoch.toNat < n then targetEpoch.toNat else n
  if stop == 0 then
    let w := Walk.genesis bd mainnetGenesisDigest
    if w.err != "" then
      return (none, w.err)
    return (some ⟨w.committee, w.last.sequenceNumber, w.last.digest⟩, "")
  if walkers == 1 then
    match TrustedCommittee.fromBundleAtEpoch bd mainnetGenesisDigest stop.toUInt64 with
    | .err e => return (none, e.describe)
    | .ok tc => return (some tc, "")
  let (t, _) ← Walkers.run bd mainnetGenesisDigest 0 stop walkers
  if t.err != "" then
    return (none, t.err)
  match bd.nextCommittee (stop - 1) with
  | none => return (none, s!"entry {stop - 1} names no next committee")
  | some (com, prev) =>
    match prepare com with
    | none => return (none, s!"committee {com.epoch} has invalid G2 key")
    | some pc => return (some ⟨pc, prev.sequenceNumber, prev.digest⟩, "")

def verifyObjectMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut objArg := ""
  let mut rpcUrl := "https://fullnode.mainnet.sui.io"
  let mut bundleArg := ""
  let mut stateFile := ""
  let mut saveDir := ""
  let mut walkers := 8
  let mut hasWantVer := false
  let mut wantVer : UInt64 := 0
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print verifyObjectUsage
      return
    if k == "--rpc" || k == "--bundle" || k == "--state" || k == "--walkers" || k == "--version" || k == "--save-proof" then
      if i + 1 >= argc then
        IO.eprint verifyObjectUsage
        Sys.exit 2
      let v ← Sys.arg (i + 1)
      if k == "--rpc" then rpcUrl := v
      else if k == "--bundle" then bundleArg := v
      else if k == "--state" then stateFile := v
      else if k == "--save-proof" then saveDir := v
      else if k == "--walkers" then walkers := ← Args.number k v
      else if k == "--version" then
        hasWantVer := true
        wantVer := (← Args.number k v).toUInt64
      i := i + 2
      continue
    if objArg == "" then
      objArg := k
      i := i + 1
      continue
    IO.eprint verifyObjectUsage
    Sys.exit 2
  if objArg == "" then
    IO.eprint verifyObjectUsage
    Sys.exit 2
  if walkers == 0 || walkers > Walkers.maxParts then
    Args.die s!"--walkers must be between 1 and {Walkers.maxParts}"
  let mut expectedId := ByteArray.empty
  match parseObjectId objArg with
  | some id => expectedId := id
  | none => Args.die s!"invalid Sui object ID '{objArg}'"
  let canonicalId := s!"0x{Hex.encode expectedId}"
  let wantVerOpt : Option UInt64 := if hasWantVer then some wantVer else none

  let mut client : GrpcWeb.Client := match GrpcWeb.Client.create rpcUrl with
    | some c => c
    | none =>
      -- unreachable after die below
      ⟨Https.Client.create "fullnode.mainnet.sui.io", "", rpcUrl⟩
  if (GrpcWeb.Client.create rpcUrl).isNone then
    Args.die s!"invalid --rpc URL '{rpcUrl}' (expected https://...)"

  let tTotal0 ← IO.monoMsNow

  -- Step 1: Fetch untrusted Object BCS, TransactionEffects BCS, and Checkpoint protobuf
  let tFetch0 ← IO.monoMsNow
  let (objResp, c1) ← GrpcWeb.getObjectBcs client canonicalId wantVerOpt
  client := c1
  if !objResp.ok then
    let _ ← client.close
    Args.die s!"GetObject({canonicalId}) failed: {objResp.err}"
  let objectBcs := objResp.objectBcs

  -- Parse untrusted Object BCS solely to learn the routing hint (previous_transaction)
  let mut hintPrevTx := ByteArray.empty
  match parseObjectBcs objectBcs with
  | some po => hintPrevTx := po.previousTransaction
  | none =>
    let _ ← client.close
    IO.println "result       REFUSED (ParseError): GetObject returned invalid Object BCS"
    Sys.exit 1
  let prevTxB58 := Base58.encode hintPrevTx

  let (txResp, c2) ← GrpcWeb.getTransactionEffects client prevTxB58
  client := c2
  if !txResp.ok then
    let _ ← client.close
    Args.die s!"GetTransaction({prevTxB58}) failed: {txResp.err}"
  let ckptSeq := txResp.checkpoint
  let effectsBcs := txResp.effectsBcs

  let (ckResp, c3) ← GrpcWeb.getCheckpointProto client ckptSeq true
  client := c3
  if !ckResp.ok then
    let _ ← client.close
    Args.die s!"GetCheckpoint({ckptSeq}) failed: {ckResp.err}"
  let ckptProto := ckResp.protoBytes
  let tFetch1 ← IO.monoMsNow

  -- Unwrap checkpoint proto to read claimed target epoch (routing hint only; verified below)
  let parts := unwrapCheckpointProto ckptProto
  if !parts.ok then
    let _ ← client.close
    IO.println s!"result       REFUSED (ParseError): {parts.err}"
    Sys.exit 1
  let csCheck := checkpointSummary parts.summaryBcs (Bcs.start 0)
  if csCheck.err != 0 || csCheck.pos != parts.summaryBcs.size then
    let _ ← client.close
    IO.println "result       REFUSED (ParseError): invalid CheckpointSummary BCS"
    Sys.exit 1
  let sumHint := Summary.parse parts.summaryBcs ⟨0, parts.summaryBcs.size⟩
  if !sumHint.ok then
    let _ ← client.close
    IO.println "result       REFUSED (ParseError): failed to parse CheckpointSummary"
    Sys.exit 1
  let targetEpoch := sumHint.epoch

  -- Step 2: Obtain cryptographically verified TrustedCommittee for targetEpoch
  let tCom0 ← IO.monoMsNow
  let mut tc : TrustedCommittee := default
  let mut haveTc := false
  let mut stateLoadedEpoch : UInt64 := 0
  let mut stateHadFile := false
  let mut comSource := ""
  if stateFile != "" then
    match (← Src.readWhole stateFile) with
    | some sb =>
      match TrustedCommittee.decode sb with
      | some loaded =>
        stateHadFile := true
        stateLoadedEpoch := loaded.epoch
        if loaded.epoch <= targetEpoch then
          tc := loaded
          haveTc := true
          comSource := s!"state {stateFile} (epoch {loaded.epoch})"
      | none => pure ()
    | none => pure ()

  if !haveTc then
    let path ← Startup.bundlePath bundleArg
    let bd := match (← Src.readWhole path) with
      | some b => Bundle.parse b
      | none => badBundle ByteArray.empty s!"cannot read {path}"
    if bd.err != "" then
      let _ ← client.close
      Args.die s!"{path}: {bd.err}"
    let (resTc, walkErr) ← walkBundleToEpoch bd targetEpoch walkers
    match resTc with
    | none =>
      let _ ← client.close
      Args.die s!"genesis bundle walk failed: {walkErr}"
    | some walked =>
      tc := walked
      comSource := s!"genesis bundle {path} -> epoch {walked.epoch}"

  let mut liveAdvances := 0
  if tc.epoch < targetEpoch then
    let startEp := tc.epoch
    let (advRes, steps, c4) ← advanceCommitteeToEpoch client tc targetEpoch
    client := c4
    match advRes with
    | .err e =>
      let _ ← client.close
      IO.println s!"result       REFUSED ({e.name}): {e.describe}"
      Sys.exit 1
    | .ok nextTc =>
      tc := nextTc
      liveAdvances := steps
      comSource := comSource ++ s!" + {steps} live end-of-epoch BLS handoff(s) ({startEp} -> {tc.epoch})"
  let tCom1 ← IO.monoMsNow

  if stateFile != "" && (!stateHadFile || tc.epoch > stateLoadedEpoch) then
    let _ ← Sys.writeFileAtomic stateFile tc.encode

  let _ ← client.close

  if saveDir != "" then
    Sys.mkdir saveDir
    let _ ← Sys.writeFileAtomic s!"{saveDir}/committee.bin" tc.encode
    let _ ← Sys.writeFileAtomic s!"{saveDir}/checkpoint.pb" ckptProto
    let _ ← Sys.writeFileAtomic s!"{saveDir}/summary.bcs" parts.summaryBcs
    let _ ← Sys.writeFileAtomic s!"{saveDir}/sig.bcs" parts.sigBcs
    let _ ← Sys.writeFileAtomic s!"{saveDir}/contents.bcs" parts.contentsBcs
    let _ ← Sys.writeFileAtomic s!"{saveDir}/effects.bcs" effectsBcs
    let _ ← Sys.writeFileAtomic s!"{saveDir}/object.bcs" objectBcs

  -- Step 3: Run pure cryptographic verification chain
  let tVer0 ← IO.monoMsNow
  let res := verifyObjectFromProto tc ckptProto effectsBcs objectBcs (some expectedId) wantVerOpt
  let tVer1 ← IO.monoMsNow

  let totalMs := tVer1 - tTotal0
  IO.println s!"rpc          {rpcUrl}"
  IO.println s!"committee    epoch {tc.epoch} ({tc.memberCount} validators, certified at checkpoint {tc.certifiedAtSeq}) via {comSource}"
  match res with
  | .err e =>
    IO.println s!"timings      fetch {tFetch1 - tFetch0} ms, committee {tCom1 - tCom0} ms, verify {tVer1 - tVer0} ms, total {totalMs} ms"
    IO.println s!"result       REFUSED ({e.name}): {e.describe}"
    Sys.exit 1
  | .ok v =>
    IO.println s!"object       0x{Hex.encode v.id}"
    IO.println s!"version      {v.version}"
    IO.println s!"digest       {Base58.encode v.digest} (0x{Hex.encode v.digest})"
    IO.println s!"type         {v.typeTag}"
    IO.println s!"owner        {v.owner.describe}"
    IO.println s!"previous_tx  {Base58.encode v.previousTransaction}"
    IO.println s!"checkpoint   {v.checkpointSeq} (epoch {v.epoch}, BLS12-381 quorum verified)"
    IO.println s!"bytes        object {objectBcs.size} B, contents {v.bcsContents.size} B, effects {effectsBcs.size} B, checkpoint proto {ckptProto.size} B"
    if v.typeTag == Sui.MidEpochBootstrap.authenticatorStateTypeTag then
      match Sui.MidEpochBootstrap.parseAuthenticatorStateRoot v.bcsContents with
      | some root =>
        let innerId := Sui.MidEpochBootstrap.authenticatorStateInnerId root.version
        IO.println s!"auth_state   version={root.version}, inner_field=0x{Hex.encode innerId}"
      | none => pure ()
    else if v.typeTag == Sui.MidEpochBootstrap.authenticatorStateInnerFieldTypeTag then
      if v.bcsContents.size >= 40 then
        let fieldVer := Bcs.u64At v.bcsContents 32
        match Sui.MidEpochBootstrap.parseAuthenticatorStateInner v.bcsContents v.id fieldVer with
        | some inner =>
          IO.println s!"jwks         version={inner.innerVersion}, {inner.activeJwks.size} active JWKs"
        | none => pure ()
    else if v.typeTag == Sui.MidEpochBootstrap.addressAliasStateTypeTag then
      match Sui.MidEpochBootstrap.parseAddressAliasStateRoot v.bcsContents with
      | some root =>
        IO.println s!"alias_state  version={root.version}"
      | none => pure ()
    else if v.typeTag == Sui.MidEpochBootstrap.addressAliasesTypeTag then
      match Sui.MidEpochBootstrap.parseAddressAliasesContents v.bcsContents v.id with
      | some als =>
        let mut s := ""
        for a in als do
          s := s ++ (if s == "" then "" else ", ") ++ s!"0x{Hex.encode a}"
        IO.println s!"aliases      {als.size} allowed address(es): {s}"
      | none => pure ()
    IO.println s!"timings      fetch {tFetch1 - tFetch0} ms, committee {tCom1 - tCom0} ms (advances: {liveAdvances}), verify {tVer1 - tVer0} ms, total {totalMs} ms"
    IO.println "result       VERIFIED"
