import Follower
import Sui.Store
import Sui.Exec
import Sui.ExecParallel
import Sui.HistoryFetch

/-!
# `leansui replay`: execute checkpoint transactions through the Lean Move VM

Replays every transaction in one or more `.chk` / `.binpb.zst` checkpoints through `Sui.Exec`
(`Move.Vm`, `Move.Natives`, `Move.ObjectRuntime`, `Sui.ExecPtb`, `Sui.ExecSystem`) and checks
the computed `TransactionEffects`, `TransactionEvents`, and every written `Object` byte-for-byte
against the checkpoint's certified truth.

When `--auto-fetch` is active (the default; pass `--offline` to disable), any missing historical
Move package, transitive dependency package, system package (`0x1`/`0x2`/`0x3`/`0xb`/`0xdee9`),
input object, dynamic-field child object, or balance accumulator field is automatically fetched
on demand from Sui archival GraphQL / gRPC-web / checkpoint archive sources, **cryptographically
verified via `Sui.ObjectVerify` (BLS12-381 quorum proof or certified checkpoint digest match)**,
cached in `<store>/history-cache`, and executed.
-/

open Sui
open Sui.Exec

def replayUsage : String :=
  "leansui replay — execute checkpoint transactions through the Move VM and verify effects\n" ++
  "\n" ++
  "usage: leansui replay FILE [FILE...] [options]\n" ++
  "  FILE                   a .chk or .binpb.zst checkpoint file (repeatable)\n" ++
  "  --store DIR            preload objects/packages from DIR and cache verified history in DIR/history-cache\n" ++
  "  --pkg-checkpoint FILE  preload MovePackage objects from a checkpoint file (repeatable)\n" ++
  "  --bundle PATH          epoch bundle for protocol versions & genesis-anchored committees\n" ++
  "                         (default data/epochs/mainnet.epochs)\n" ++
  "  --auto-fetch           enable verified on-demand fetching of missing packages & child objects (default)\n" ++
  "  --offline              disable network fetching (use only checkpoint inputs & local --store)\n" ++
  "  --rpc URL              gRPC-web fallback endpoint (default: https://fullnode.mainnet.sui.io)\n" ++
  "  --graphql URL          archival GraphQL endpoint (default: https://graphql.mainnet.sui.io/graphql)\n" ++
  "  --archive HOST         checkpoint archive host (default: checkpoints.mainnet.sui.io)\n" ++
  "  --protocol N           override protocol version (default: inferred from bundle/epoch)\n" ++
  "  --rgp N                override reference gas price (default: auto-resolved per epoch, or 1000 offline)\n" ++
  "  --epoch-start-ms N     override epoch start timestamp in ms (default: auto-resolved per epoch, or 0 offline)\n" ++
  "  --workers N            parallel DAG execution worker count (default: 1, max: 32)\n" ++
  "  --verbose              print per-class breakdown, wave stats, and auto-fetch verification stats\n"

private def replayEndsWith (s suf : String) : Bool :=
  let b := s.toUTF8
  let t := suf.toUTF8
  b.size >= t.size && Fast.sameAt b (b.size - t.size) t 0 t.size

private def loadReplayBlob (path : String) : IO ByteArray := do
  let mut raw := ByteArray.empty
  match (← Src.readWhole path) with
  | some b => raw := b
  | none => Args.die s!"cannot read checkpoint file '{path}'"
  let isZst := raw.size >= 4 && Fast.le32 raw 0 == 0xFD2FB528
  let isProto := replayEndsWith path ".zst" || replayEndsWith path ".binpb" || isZst
  if isProto then
    let proto :=
      if isZst then
        let (decBytes, decErr) := Zstd.decompress raw
        if decErr != "" then ByteArray.empty else decBytes
      else raw
    if proto.size == 0 then
      Args.die s!"cannot decompress checkpoint '{path}'"
    let conv := Sui.protoToBlob proto
    if conv.err != "" then
      Args.die s!"cannot convert protobuf checkpoint '{path}': {conv.err}"
    return conv.blob
  else
    return raw

/-- Infers protocol version of `epoch` from the epoch bundle (falling back to 4 for genesis
and `Sui.Protocol.maxProtocolVersion` for epochs past the bundle). -/
private def protocolOfEpoch (bd : Bundle) (epoch : UInt64) : Nat :=
  if epoch == 0 then 4
  else if epoch.toNat <= bd.entries.size then
    match bd.certified (epoch.toNat - 1) with
    | some c =>
      let sm := Summary.parse c.bytes c.summary
      if sm.ok && sm.nextProtocolVersion > 0 then sm.nextProtocolVersion.toNat else 4
    | none => 4
  else
    Sui.Protocol.maxProtocolVersion

private def loadPackagesFromStore (st : Sui.Store.Store) (pc0 : PackageCache) : IO (PackageCache × Nat) := do
  let mut pc := pc0
  let mut loaded : Nat := 0
  for i in [0:st.live.entries.size] do
    let e := st.live.entries[i]!
    if e.alive then
      match (← Sui.Store.readObjPayload st e.logOff e.payloadLen) with
      | some raw =>
        if raw.size > 0 && raw[0]! == 1 then
          match ObjectView.parse raw with
          | some ov =>
            -- Preload immutable user packages directly; system packages are versioned per epoch
            if !isSystemPackage ov.id then
              pc := pc.addUser ov.id raw
              loaded := loaded + 1
            else if st.epoch > 0 then
              pc := pc.addSystem ov.id st.epoch raw
              loaded := loaded + 1
          | none => pure ()
      | none => pure ()
  return (pc, loaded)

private def txClassName (idx : Nat) : String :=
  if idx == 0 then "ptb_coin_transfer"
  else if idx == 1 then "ptb_make_vec"
  else if idx == 2 then "ptb_move_call"
  else if idx == 3 then "ptb_publish"
  else if idx == 4 then "ccp"
  else if idx == 5 then "randomness"
  else if idx == 6 then "authenticator"
  else if idx == 7 then "end_of_epoch"
  else if idx == 8 then "change_epoch"
  else if idx == 9 then "genesis"
  else "programmable_system"

def replayMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut files : Array String := #[]
  let mut pkgFiles : Array String := #[]
  let mut storeDir := ""
  let mut bundleArg := ""
  let mut pvOverride : Nat := 0
  let mut hasRgpOverride := false
  let mut rgp : UInt64 := 1000
  let mut hasEpochStartOverride := false
  let mut epochStartMs : UInt64 := 0
  let mut workers : Nat := 1
  let mut verbose := false
  let mut autoFetch := true
  let mut rpcUrl := Sui.HistoryFetch.defaultRpcUrl
  let mut graphqlUrl := Sui.HistoryFetch.defaultGraphqlUrl
  let mut archiveHost := Sui.HistoryFetch.defaultArchiveHost
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print replayUsage
      return
    else if k == "--verbose" then
      verbose := true
      i := i + 1
    else if k == "--auto-fetch" then
      autoFetch := true
      i := i + 1
    else if k == "--offline" then
      autoFetch := false
      i := i + 1
    else if k == "--store" || k == "--pkg-checkpoint" || k == "--bundle" ||
            k == "--protocol" || k == "--rgp" || k == "--epoch-start-ms" ||
            k == "--workers" || k == "--rpc" || k == "--graphql" || k == "--archive" then
      if i + 1 >= argc then
        IO.eprint replayUsage
        Sys.exit 2
      let v ← Sys.arg (i + 1)
      if k == "--store" then
        storeDir := v
      else if k == "--pkg-checkpoint" then
        pkgFiles := pkgFiles.push v
      else if k == "--bundle" then
        bundleArg := v
      else if k == "--rpc" then
        rpcUrl := v
      else if k == "--graphql" then
        graphqlUrl := v
      else if k == "--archive" then
        archiveHost := v
      else if k == "--protocol" then
        pvOverride := ← Args.number k v
      else if k == "--rgp" then
        hasRgpOverride := true
        rgp := (← Args.number k v).toUInt64
      else if k == "--workers" then
        workers := ← Args.number k v
        if workers == 0 || workers > 32 then
          Args.die "--workers must be between 1 and 32"
      else
        hasEpochStartOverride := true
        epochStartMs := (← Args.number k v).toUInt64
      i := i + 2
    else
      files := files.push k
      i := i + 1

  if files.size == 0 then
    IO.eprint replayUsage
    Sys.exit 2

  -- Load optional epoch bundle for protocol versions & genesis-anchored committees
  let mut bd : Bundle := badBundle ByteArray.empty "unloaded"
  let mut pc := PackageCache.empty
  let mut genesisBlob := ByteArray.empty
  let bPath ← Startup.bundlePath bundleArg
  match (← Src.readWhole bPath) with
  | some b =>
    let parsed := Bundle.parse b
    if parsed.err == "" then
      bd := parsed
      if parsed.genesis.len > 0 then
        genesisBlob := parsed.genesis.bytes parsed.data
  | none => pure ()

  -- Open optional --store (read-only on primary dir + writable history-cache subdir)
  let mut readStoreOpt : Option Sui.Store.Store := none
  let mut cacheStoreOpt : Option Sui.Store.Store := none
  if storeDir != "" then
    let rs ← Sui.Store.openDir storeDir false
    let (pc1, nPkgs1) ← loadPackagesFromStore rs pc
    pc := pc1
    readStoreOpt := some rs
    let cacheDir := storeDir ++ "/history-cache"
    let cs ← Sui.Store.openDir cacheDir false
    let (pc2, nPkgs2) ← loadPackagesFromStore cs pc
    pc := pc2
    cacheStoreOpt := some cs
    IO.println s!"store        {storeDir}: preloaded {nPkgs1 + nPkgs2} MovePackage objects"

  for pf in pkgFiles do
    let pBlob ← loadReplayBlob pf
    pc := pc.loadFromCheckpoint pBlob

  let fetchCfg : Sui.HistoryFetch.Config := ⟨autoFetch, rpcUrl, graphqlUrl, archiveHost, verbose⟩
  let mut fetcher := Sui.HistoryFetch.Fetcher.create fetchCfg bd 0 #[] readStoreOpt cacheStoreOpt
  let mut bundleWalked := false

  let tAll0 ← IO.monoMsNow
  let mut totTxs : Nat := 0
  let mut totExec : Nat := 0
  let mut totMatch : Nat := 0
  let mut totMis : Nat := 0
  let mut totUnsup : Nat := 0
  let mut lastSeqOpt : Option UInt64 := none
  let mut carryObjs := ObjectTable.empty

  for f in files do
    let blob ← loadReplayBlob f
    let ix := Sui.index blob
    if ix.err != 0 then
      Args.die s!"invalid checkpoint '{f}': {Bcs.errName ix.err}"
    let sm := Sui.Summary.parse blob ix.idx.summary
    let pv := if pvOverride != 0 then pvOverride else protocolOfEpoch bd sm.epoch

    -- Carry live objects only across contiguous checkpoints (prevSeq + 1 == sm.sequenceNumber)
    let startObjs :=
      match lastSeqOpt with
      | some prev => if prev + 1 == sm.sequenceNumber then carryObjs else ObjectTable.empty
      | none => ObjectTable.empty

    -- Parallel-verify the epoch bundle ONCE (8 cores, ~250ms) when first replaying epoch > 0 online
    if autoFetch && !bundleWalked && sm.epoch > 0 && bd.err == "" && bd.entries.size > 0 then
      let (t, walkMs) ← Walkers.run bd mainnetGenesisDigest 0 bd.entries.size 8
      if t.err != "" then
        Args.die s!"epoch bundle verification failed: {t.err}"
      fetcher := { fetcher with bundleVerifiedUpTo := bd.entries.size }
      bundleWalked := true
      if verbose then
        IO.println s!"bundle       verified {t.checked} epoch certificates from genesis in {walkMs} ms"

    -- Auto-resolve epoch RGP and epochStartMs when not explicitly overridden
    let mut useRgp := rgp
    let mut useStartMs := epochStartMs
    if autoFetch && (!hasRgpOverride || !hasEpochStartOverride) && sm.epoch > 0 then
      let (emOpt, f1) ← Sui.HistoryFetch.fetchEpochMeta fetcher sm.epoch
      fetcher := f1
      match emOpt with
      | some (eRgp, eStart) =>
        if !hasRgpOverride then useRgp := eRgp
        if !hasEpochStartOverride then useStartMs := eStart
      | none => pure ()

    let usePc :=
      if sm.epoch <= 1 && genesisBlob.size > 0 then pc.loadFromCheckpoint genesisBlob
      else pc
    let env0 : ReplayEnv := ⟨pv, sm.epoch, useStartMs, useRgp, usePc, startObjs⟩
    let t0 ← IO.monoMsNow
    let mut rep : CheckpointReplayReport := default
    if autoFetch || storeDir != "" then
      let (r, envAfter, fNext) ← Sui.HistoryFetch.replayCheckpointAutoFetch fetcher env0 blob workers
      rep := r
      fetcher := fNext
      pc := envAfter.pkgs
      carryObjs := envAfter.objs
    else if workers > 1 then
      rep ← Sui.ExecParallel.replayCheckpointParallel env0 blob workers
      carryObjs := ObjectTable.empty
    else
      rep := replayCheckpoint env0 blob
      carryObjs := ObjectTable.empty
    lastSeqOpt := some sm.sequenceNumber
    let t1 ← IO.monoMsNow
    -- Carry newly published/upgraded packages forward to subsequent checkpoints
    if sm.epoch > 0 || storeDir != "" || pkgFiles.size > 0 then
      pc := pc.loadFromCheckpoint blob
    totTxs := totTxs + rep.totalTxs
    totExec := totExec + rep.executed
    totMatch := totMatch + rep.matched
    totMis := totMis + rep.mismatched
    totUnsup := totUnsup + rep.unsupported
    let waveNote :=
      if workers > 1 || verbose then
        let (_, ws) := Sui.ExecParallel.scheduleCheckpoint blob #[]
        s!", waves {ws.numWaves}, maxWidth {ws.maxWaveWidth}, workers {workers}"
      else ""
    IO.println s!"checkpoint {rep.checkpointSeq} (epoch {rep.epoch}, pv {pv}, {t1 - t0} ms{waveNote}): {rep.matched}/{rep.executed} matched, {rep.mismatched} mismatched, {rep.unsupported} unsupported (of {rep.totalTxs} txs)"
    if verbose then
      for ci in [0:rep.perClass.size] do
        let cc := rep.perClass[ci]!
        if cc.total > 0 then
          IO.println s!"  {txClassName ci}: {cc.matched}/{cc.executed} matched, {cc.mismatched} mismatched, {cc.unsupported} unsupported (total {cc.total})"
    if rep.firstMismatch != "" then
      IO.println s!"  first mismatch: {rep.firstMismatch}"

  let fetchStats := fetcher.stats
  fetcher.close
  match readStoreOpt with
  | some rs => Sui.Store.closeReadOnly rs
  | none => pure ()

  let tAll1 ← IO.monoMsNow
  if verbose || fetchStats.pkgsVerified > 0 || fetchStats.objsVerified > 0 || fetchStats.childrenVerified > 0 || fetchStats.refused > 0 then
    IO.println fetchStats.describe
  IO.println s!"replay total ({files.size} checkpoints, {tAll1 - tAll0} ms): {totMatch}/{totExec} executed matched byte-for-byte, {totMis} mismatched, {totUnsup} unsupported (of {totTxs} txs)"
  if totMis > 0 then
    Sys.exit 1
