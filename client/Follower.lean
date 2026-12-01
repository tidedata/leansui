import Tiles
import Source
import Startup
import Walkers
import FetchTile
import VerifyTile
import P2pTile
import HttpTile
import Dash
import Args
import Sui.Store
import Sui.Exec
import Sui.ExecParallel
import Sui.MidEpochBootstrap
import Sui.HistoryFetch

/-!
# `leansui follow`: the supervisor

Parses the command line, finds the committee to start with (`Startup`), creates the shared
memory, forks the tiles and the bundle walkers, then loops:

1. take the fetch tiles' notices: a hit moves the sequence number on to verification and raises
   the known tip; a miss above the tip means "not there yet" (asked again after `--poll-ms`, about
   100 ms: that is the tip polling); a miss at or below the tip, or a network error, backs off
   (100 ms doubling to 5 s) and is asked of the next source;
2. take the verify tiles' results;
3. once the walk has passed, commit in sequence order (`Follow.commitNext`): a checkpoint is
   accepted only if it verified and links to the last one accepted; at an end-of-epoch checkpoint
   the next committee goes to every verify tile; a refused checkpoint is fetched again, and eight
   refusals in a row stop the follower;
4. hand out what the fetch-ahead window allows, to the least loaded fetch tiles;
5. draw the dashboard (or a status line), write `--json-file`, and sleep on the futex until a
   tile reports or 20 ms pass.
-/

open Follow
open Sui

/-- How long the next checkpoint to commit may stay with one fetch tile before another is asked
too (`Sched.hedge`). -/
def hedgeMs : Nat := 1500

def followUsage : String :=
  "leansui follow — follow Sui mainnet's checkpoints and verify every one of them\n" ++
  "\n" ++
  "usage: leansui follow [options]\n" ++
  "  --from SEQ|tip|epoch   first checkpoint: a sequence number, the newest one (default), or the\n" ++
  "                         first of the current epoch (linked to the bundle's last certificate)\n" ++
  "  --to SEQ               stop after accepting checkpoint SEQ\n" ++
  "  --dir PATH             read <seq>.binpb.zst / <seq>.chk from PATH (or PATH/binpb, PATH/chk);\n" ++
  "                         repeatable; with only directories the run ends at the first gap\n" ++
  "  --source URL           an HTTPS object store laid out like the bucket (repeatable; default\n" ++
  "                         https://checkpoints.mainnet.sui.io); sources are tried in turn\n" ++
  "  --trust-checkpoint SEQ:DIGEST\n" ++
  "                         start from this end-of-epoch checkpoint (summary digest in hex or\n" ++
  "                         base58) instead of walking the bundle from genesis\n" ++
  "  --bundle PATH          the epoch bundle (default data/epochs/mainnet.epochs)\n" ++
  "  --save DIR             keep every accepted checkpoint in DIR, as fetched\n" ++
  "  --store DIR            persist accepted checkpoints, live objects, and ECMH digest in DIR\n" ++
  "  --execute              replay accepted checkpoints' transactions via the Move VM\n" ++
  "  --exec-workers N       parallel DAG execution workers for --execute (default 1, max 32)\n" ++
  "  --auto-fetch           enable verified on-demand fetching of missing packages & child objects\n" ++
  "                         during --execute (default on for network follows; off for --dir runs)\n" ++
  "  --offline              disable network auto-fetch during --execute\n" ++
  "  --rpc URL              gRPC-web fallback endpoint for --auto-fetch\n" ++
  "  --graphql URL          archival GraphQL endpoint for --auto-fetch\n" ++
  "  --archive HOST         checkpoint archive host for --auto-fetch\n" ++
  "  --p2p                  spawn dedicated multi-peer QUIC/Anemo P2P tile for live tip/discovery\n" ++
  "  --p2p-peer HOST:PORT   explicit Anemo peer for --p2p (repeatable; implies --p2p)\n" ++
  "  --transport MODE       P2P packet I/O backend: auto|xdp|io_uring|socket (default auto)\n" ++
  "  --pin-cores            pin supervisor and each tile process to distinct CPU cores (Linux)\n" ++
  "  --hugepages            prefer 2 MiB HugePages for shared-memory IPC rings (Linux)\n" ++
  "  --fetch-tiles N        download processes (default 4, max 32)\n" ++
  "  --verify-tiles N       verification processes (default 4, max 32)\n" ++
  "  --window N             checkpoints in flight at most (default 64)\n" ++
  "  --poll-ms N            how often the next checkpoint is asked for at the tip (default 100)\n" ++
  "  --duration SECONDS     exit after this long (default: run until interrupted)\n" ++
  "  --plain                one status line per second instead of the dashboard\n" ++
  "  --verbose              with --plain, also a line per accepted checkpoint\n" ++
  "  --json                 print the state as one JSON document on exit (status on stderr;\n" ++
  "                         runs 30 s unless --duration or --to is given)\n" ++
  "  --json-file PATH       rewrite PATH with that JSON document every 5 seconds\n" ++
  "  --metrics [IP:]PORT    serve Prometheus metrics at /metrics and the JSON at /summary.json\n" ++
  "  --quarantine DIR       keep a checkpoint whose user signature fails here (default quarantine)\n" ++
  "  --authenticator-state FILE\n" ++
  "                         start with the JWK set of this authenticator state object (BCS), not\n" ++
  "                         the one found in the sources (for --dir runs; it is not authenticated)\n" ++
  "  --rpc URL              gRPC-web endpoint for verified mid-epoch 0x7 JWK & 0xa AddressAliases\n" ++
  "                         bootstrap (default https://fullnode.mainnet.sui.io)\n" ++
  "  --no-bootstrap         disable automatic mid-epoch 0x7/0xa RPC bootstrap (strict offline mode)\n"

/-- Forks a child; true in the child. -/
def spawnTile (pids : Array UInt64) : IO (Array UInt64 × Bool) := do
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    return (pids, true)
  if Sys.isErr pid then
    Args.die "fork failed"
  return (pids.push pid, false)

def killAll (pids : Array UInt64) : IO Unit := do
  for pid in pids do
    Sys.kill pid 9
  for _ in pids do
    let _ ← Sys.waitChild

def hasPid (pids : Array UInt64) (pid : UInt64) : Bool := Id.run do
  for p in pids do
    if p == pid then
      return true
  return false

def event (jsonOut : Bool) (s : String) : IO Unit := do
  if jsonOut then
    IO.eprintln s
  else
    IO.println s

/-- Everything the command line says. -/
structure FollowArgs where
  sources : Array Src.Source
  dirOnly : Bool
  fromText : String
  toSeq : UInt64
  hasTo : Bool
  trust : String
  bundle : String
  save : String
  storeDir : String
  execute : Bool
  execWorkers : Nat
  autoFetch : Bool
  autoFetchSet : Bool
  graphqlUrl : String
  archiveHost : String
  p2p : Bool
  p2pPeers : Array P2pTile.PeerTarget
  transportMode : Net.Transport.Mode
  pinCores : Bool
  hugePages : Bool
  fetchTiles : Nat
  verifyTiles : Nat
  window : Nat
  pollMs : Nat
  duration : Nat
  plain : Bool
  verbose : Bool
  jsonOut : Bool
  jsonFile : String
  listen : UInt64
  quarantine : String
  authState : String
  rpc : String
  rpcExplicit : Bool
  noBootstrap : Bool
  deriving Inhabited

def FollowArgs.bootstrapEnabled (a : FollowArgs) : Bool :=
  !a.noBootstrap && (a.rpcExplicit || (!a.dirOnly && a.authState == ""))

def FollowArgs.rpcUrl (a : FollowArgs) : String :=
  if a.rpc != "" then a.rpc else Sui.MidEpochBootstrap.defaultRpcUrl

def parseFollowArgs (first : Nat) : IO FollowArgs := do
  let argc ← Sys.argc
  let mut a : FollowArgs := ⟨#[], true, "", 0, false, "", "", "", "", false, 1,
    true, false, Sui.HistoryFetch.defaultGraphqlUrl, Sui.HistoryFetch.defaultArchiveHost,
    false, #[], .auto, false, false, 4, 4, 64, 100, 0, !(← Sys.isTty 1), false, false, "", 0, "quarantine", "", "", false, false⟩
  let mut dirs : Array Src.Source := #[]
  let mut nets : Array Src.Source := #[]
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print followUsage
      Sys.exit 0
    if k == "--plain" then
      a := { a with plain := true }
      i := i + 1
      continue
    if k == "--verbose" then
      a := { a with verbose := true }
      i := i + 1
      continue
    if k == "--json" then
      a := { a with jsonOut := true, plain := true }
      i := i + 1
      continue
    if k == "--execute" then
      a := { a with execute := true }
      i := i + 1
      continue
    if k == "--auto-fetch" then
      a := { a with autoFetch := true, autoFetchSet := true }
      i := i + 1
      continue
    if k == "--offline" then
      a := { a with autoFetch := false, autoFetchSet := true }
      i := i + 1
      continue
    if k == "--p2p" then
      a := { a with p2p := true }
      i := i + 1
      continue
    if k == "--pin-cores" then
      a := { a with pinCores := true }
      i := i + 1
      continue
    if k == "--hugepages" then
      a := { a with hugePages := true }
      i := i + 1
      continue
    if k == "--no-bootstrap" then
      a := { a with noBootstrap := true }
      i := i + 1
      continue
    if i + 1 >= argc then
      IO.eprint followUsage
      Sys.exit 2
    let v ← Sys.arg (i + 1)
    if k == "--dir" then
      dirs := dirs.push (Src.parse v)
    else if k == "--source" then
      let s := Src.parse v
      if !s.https then
        Args.die s!"--source expects https://HOST[/PATH], got '{v}' (use --dir for a directory)"
      nets := nets.push s
    else if k == "--from" then
      a := { a with fromText := v }
    else if k == "--to" then
      a := { a with toSeq := (← Args.number k v).toUInt64, hasTo := true }
    else if k == "--trust-checkpoint" then
      a := { a with trust := v }
    else if k == "--bundle" then
      a := { a with bundle := v }
    else if k == "--save" then
      a := { a with save := v }
    else if k == "--store" then
      a := { a with storeDir := v }
    else if k == "--exec-workers" then
      let ew ← Args.number k v
      if ew == 0 || ew > 32 then
        Args.die "--exec-workers must be between 1 and 32"
      a := { a with execWorkers := ew }
    else if k == "--rpc" then
      a := { a with rpc := v, rpcExplicit := true }
    else if k == "--graphql" then
      a := { a with graphqlUrl := v }
    else if k == "--archive" then
      a := { a with archiveHost := v }
    else if k == "--p2p-peer" then
      match P2pTile.parsePeerTarget v with
      | some pt => a := { a with p2p := true, p2pPeers := a.p2pPeers.push pt }
      | none => Args.die s!"--p2p-peer expects HOST:PORT, got '{v}'"
    else if k == "--transport" then
      match Net.Transport.Mode.parse v with
      | some m => a := { a with transportMode := m }
      | none => Args.die s!"--transport expects auto|xdp|io_uring|socket, got '{v}'"
    else if k == "--fetch-tiles" then
      a := { a with fetchTiles := ← Args.number k v }
    else if k == "--verify-tiles" then
      a := { a with verifyTiles := ← Args.number k v }
    else if k == "--window" then
      a := { a with window := ← Args.number k v }
    else if k == "--poll-ms" then
      a := { a with pollMs := ← Args.number k v }
    else if k == "--duration" then
      a := { a with duration := ← Args.number k v }
    else if k == "--json-file" then
      a := { a with jsonFile := v }
    else if k == "--quarantine" then
      a := { a with quarantine := v }
    else if k == "--authenticator-state" then
      a := { a with authState := v }
    else if k == "--metrics" then
      let l := Args.parseListen v
      if l == 0 then
        Args.die s!"--metrics expects PORT or IP:PORT, got '{v}'"
      a := { a with listen := l }
    else
      IO.eprint followUsage
      Sys.exit 2
    i := i + 2
  if a.fetchTiles == 0 || a.fetchTiles > 32 || a.verifyTiles == 0 || a.verifyTiles > 32 then
    Args.die "--fetch-tiles and --verify-tiles must be between 1 and 32"
  if a.window < 2 || a.window > 4096 then
    Args.die "--window must be between 2 and 4096"
  if a.pollMs < 10 then
    Args.die "--poll-ms must be at least 10"
  if a.duration > 1000000000000 then
    Args.die "--duration is too large"
  let dirOnly := nets.size == 0 && dirs.size > 0
  let sources := if dirs.size + nets.size == 0 then #[Src.bucket] else joinSources nets dirs
  let effAutoFetch := if a.autoFetchSet then a.autoFetch else !dirOnly
  a := { a with sources := sources, dirOnly := dirOnly, autoFetch := effAutoFetch }
  if a.jsonOut && a.duration == 0 && !a.hasTo then
    a := { a with duration := 30 }
  return a

/-- The committee and the first checkpoint: bundle (and trust), `--from`, and the sources; and
the JWK set + verified mid-epoch bootstrapper to check zkLogin signatures and address aliases. -/
structure Begin where
  plan : Startup.Plan
  start : UInt64
  tip : UInt64
  jwk : Startup.JwkBoot
  bootstrapper : Option Sui.MidEpochBootstrap.Bootstrapper
  bootObjects : Array ByteArray
  aliasBootNote : String
  walkPreDone : Bool
  walkChecked : Nat
  walkMs : Nat
  walkPairings : Nat
  walkParts : Nat
  deriving Inhabited

def findBegin (a : FollowArgs) (bd : Bundle) : IO Begin := do
  let mut f := Src.Fetcher.create a.sources
  let n := bd.entries.size
  let lastSeq := if n == 0 then 0 else bd.entrySeq (n - 1)
  -- the trust anchor
  let mut trustedEntry := n
  let mut fetchedPlan : Startup.Plan := Startup.failedPlan ""
  let mut haveFetched := false
  if a.trust != "" then
    match Startup.parseTrust a.trust with
    | none => Args.die s!"--trust-checkpoint expects SEQ:DIGEST (digest in hex or base58), got '{a.trust}'"
    | some (seq, digest) =>
      let i := bd.entryAt seq
      if i < n then
        let w := Walk.trusted bd seq digest
        if w.err != "" then
          Args.die s!"--trust-checkpoint: {w.err}"
        trustedEntry := i
      else
        Startup.log s!"checkpoint {seq} is not in the bundle: fetching it"
        let (p, f2) ← Startup.fromTrustedFetch f seq digest
        f := f2
        if p.err != "" then
          Args.die s!"--trust-checkpoint: {p.err}"
        fetchedPlan := p
        haveFetched := true
  -- where to start, and its epoch (a guide: the checkpoint itself is verified later)
  let mut start : UInt64 := 0
  let mut epoch : UInt64 := 0
  let mut tip : UInt64 := 0
  let fromText := if a.fromText == "" then (if a.dirOnly then "" else "tip") else a.fromText
  if fromText == "" then
    Args.die "with only --dir sources, say where to start: --from SEQ"
  if fromText == "tip" || fromText == "epoch" then
    let lo := if haveFetched then fetchedPlan.prev.sequenceNumber + 1 else lastSeq + 1
    let (has, f2) ← Startup.probe f lo
    f := f2
    if !has then
      Args.die s!"checkpoint {lo} (just after the {if haveFetched then "trusted checkpoint" else "bundle's last epoch"}) is not in the sources; the bucket keeps about 30 days: start from a newer --trust-checkpoint, or give --from"
    let t0 ← IO.monoMsNow
    let wall ← Sys.nowMs
    let guess := if haveFetched then lo else Startup.tipGuess bd wall
    let (t, f3) ← Startup.findTip f lo guess
    f := f3
    if !t.found then
      Args.die "cannot find the newest checkpoint"
    tip := t.lo
    Startup.log s!"newest checkpoint: {tip} ({t.probes} probes, {(← IO.monoMsNow) - t0} ms)"
    let (ep, f4) ← Startup.epochAt f tip
    f := f4
    match ep with
    | none => Args.die s!"cannot read checkpoint {tip}"
    | some e => epoch := e
    start := tip
  else
    if !(Args.isNumber fromText) then
      Args.die s!"--from expects a sequence number, tip or epoch, got '{fromText}'"
    start := fromText.toNat!.toUInt64
    if !a.dirOnly then
      -- a checkpoint the sources no longer keep would be polled forever as "not there yet"
      let (has, f2) ← Startup.probe f start
      f := f2
      if !has then
        -- is anything later there? (just after the bundle's end, or where the tip should be now)
        let wall ← Sys.nowMs
        let mut later : UInt64 := 0
        for q in #[start + 1000, lastSeq + 1, Startup.tipGuess bd wall] do
          if later == 0 && q > start then
            let (hit, f3) ← Startup.probe f q
            f := f3
            if hit then
              later := q
        if later != 0 then
          Args.die s!"checkpoint {start} is not in the sources, but checkpoint {later} is: it is older than they keep (the bucket keeps about 30 days)"
    if !haveFetched && start <= lastSeq then
      epoch := (bd.epochOf start).toUInt64
    else
      let (ep, f2) ← Startup.epochAt f start
      f := f2
      match ep with
      | some e => epoch := e
      | none =>
        -- not there (yet): it belongs to the epoch after what we know, or later
        epoch := if haveFetched then fetchedPlan.epoch else n.toUInt64
  -- guard against 56-bit dataTag truncation and long-range epoch substitution
  if start >= 0x100000000000000 then
    Args.die s!"checkpoint {start} is out of range"
  if haveFetched && start <= fetchedPlan.prev.sequenceNumber then
    Args.die s!"checkpoint {start} is not after the trusted checkpoint {fetchedPlan.prev.sequenceNumber}"
  if !haveFetched && n > 0 && start > lastSeq && epoch.toNat < n then
    Args.die s!"checkpoint {start} is past the end of epoch {n - 1} ({lastSeq}), so it cannot belong to epoch {epoch}"
  -- the committee of that epoch
  let base := if haveFetched then fetchedPlan else Startup.fromBundle bd (if epoch.toNat > n then n.toUInt64 else epoch) trustedEntry
  if base.err != "" then
    Args.die base.err
  let mut plan := base
  if plan.epoch < epoch then
    Startup.log s!"the bundle ends at epoch {plan.epoch - 1}: following epochs {plan.epoch} to {epoch - 1} through their last checkpoints"
    let (p, f2) ← Startup.extend f plan epoch (Startup.lastEpochLength bd)
    f := f2
    if p.err != "" then
      Args.die p.err
    plan := p
  if plan.epoch != epoch then
    Args.die s!"checkpoint {start} is of epoch {epoch}, but the committees known end with epoch {plan.epoch}"
  if fromText == "epoch" then
    start := plan.prev.sequenceNumber + 1
  -- Mid-epoch bootstrap & JWK set as of `start`
  let t0 ← IO.monoMsNow
  let mut jwk : Startup.JwkBoot := default
  let mut bootstrapper : Option Sui.MidEpochBootstrap.Bootstrapper := none
  let mut bootObjects : Array ByteArray := #[]
  let mut aliasBootNote := ""
  let mut walkPreDone := false
  let mut walkChecked := 0
  let mut walkMs := 0
  let mut walkPairings := 0
  let mut walkPartsUsed := 0
  if a.bootstrapEnabled && plan.epoch > 0 then
    -- Verify the genesis-anchored bundle first so every TrustedCommittee used to verify 0x7 & 0xa
    -- descends cryptographically from mainnetGenesisDigest.
    let mut verifiedUpTo : Nat := 0
    if plan.walkStop > plan.walkFirst then
      let parts := min (max a.verifyTiles 4) Walkers.maxParts
      let (wt, wms) ← Walkers.run bd mainnetGenesisDigest plan.walkFirst plan.walkStop parts
      if wt.err != "" then
        let _ ← f.close
        Args.die s!"the epoch bundle does not verify: {wt.err}"
      if plan.walkFirst == 0 then
        verifiedUpTo := plan.walkStop
      walkPreDone := true
      walkChecked := wt.checked
      walkMs := wms
      walkPairings := wt.pairings
      walkPartsUsed := parts
      plan := { plan with walkFirst := plan.walkStop }
      Startup.log s!"bundle walk: {wt.checked} certificates verified in {wms} ms by {parts} walkers"
    let mut initComs := plan.extendedCommittees
    initComs := initComs.push ⟨plan.committee, plan.prev.sequenceNumber, plan.prev.digest⟩
    let rpcUrl := a.rpcUrl
    let mut bs : Sui.MidEpochBootstrap.Bootstrapper :=
      match Sui.MidEpochBootstrap.Bootstrapper.create rpcUrl bd initComs verifiedUpTo with
      | some b => b
      | none =>
        -- unreachable after die below
        ⟨⟨Https.Client.create "fullnode.mainnet.sui.io", "", rpcUrl⟩, bd, Sui.MidEpochBootstrap.CommitteeCache.empty, false, 0, 0, 0, #[], default⟩
    if (Sui.MidEpochBootstrap.Bootstrapper.create rpcUrl bd initComs verifiedUpTo).isNone then
      let _ ← f.close
      Args.die s!"invalid --rpc URL '{rpcUrl}' (expected https://...)"
    -- 1. Verified 0x7 AuthenticatorState JWK bootstrap (unless explicit --authenticator-state file given)
    if a.authState != "" then
      jwk ← Startup.jwksFromFile a.authState
      if !jwk.has then
        let _ ← bs.close
        let _ ← f.close
        Args.die s!"--authenticator-state: {jwk.note}"
    else
      let (authRes, bs1) ← bs.bootstrapAuthenticatorState
      bs := bs1
      match authRes with
      | .err e =>
        let _ ← bs.close
        let _ ← f.close
        Args.die s!"mid-epoch 0x7 AuthenticatorState bootstrap refused ({e.name}): {e.describe}"
      | .ok av =>
        bootObjects := (bootObjects.push av.rootObjectBcs).push av.innerObjectBcs
        let mut activeJwks := av.jwks
        let mut baseJwks := av.jwks
        let mut fetchedCps := 0
        if !a.dirOnly && plan.hasPrev && plan.prev.endOfEpoch then
          let (bj, f2) ← Startup.bootJwks f plan start
          f := f2
          fetchedCps := bj.fetched
          if bj.authenticated && bj.has then
            -- Insert-only union: keep epoch-start keys (in case of mid-epoch rotation) AND all verified 0x7 keys
            activeJwks := Sui.MidEpochBootstrap.mergeJwks bj.state.active av.jwks
            if av.innerObj.epoch != plan.epoch then
              baseJwks := bj.state.base
        let idShort := Hex.encode (av.innerFieldId.extract 0 4)
        jwk := ⟨true, ⟨baseJwks, activeJwks⟩, true,
          s!"{activeJwks.iss.size} keys, authenticated via verified 0x7 AuthenticatorState (v{av.stateVersion}, inner 0x{idShort}… ckpt {av.innerObj.checkpointSeq} epoch {av.innerObj.epoch}, {av.activeJwks.size} active JWKs)",
          fetchedCps⟩
    -- 2. Verified 0xa AddressAliasState root bootstrap (enables on-demand AddressAliases verification)
    let (alRes, bs2) ← bs.bootstrapAddressAliasState
    bs := bs2
    match alRes with
    | .err e =>
      let _ ← bs.close
      let _ ← f.close
      Args.die s!"mid-epoch 0xa AddressAliasState bootstrap refused ({e.name}): {e.describe}"
    | .ok aav =>
      bootObjects := bootObjects.push aav.rootObjectBcs
      aliasBootNote := s!"0xa AddressAliasState verified (v{aav.stateVersion}, ckpt {aav.rootObj.checkpointSeq} epoch {aav.rootObj.epoch}; on-demand alias resolution ready)"
      Startup.log aliasBootNote
    -- Close the TCP/TLS socket before returning so `followMain` never shares an open fd across `fork()`
    bs ← bs.close
    bootstrapper := some bs
  else if a.authState != "" then
    jwk ← Startup.jwksFromFile a.authState
    if !jwk.has then
      let _ ← f.close
      Args.die s!"--authenticator-state: {jwk.note}"
  else
    let (j, f2) ← Startup.bootJwks f plan start
    f := f2
    jwk := j
  let t1 ← IO.monoMsNow
  Startup.log s!"JWK set for zkLogin: {jwk.note} ({if jwk.fetched > 0 then s!"{jwk.fetched} checkpoints, " else ""}{t1 - t0} ms)"
  if !jwk.has then
    Startup.log "no JWK set: a zkLogin signature is refused until a checkpoint writes the authenticator state, which is then adopted"
  let _ ← f.close
  return ⟨plan, start, tip, jwk, bootstrapper, bootObjects, aliasBootNote, walkPreDone, walkChecked, walkMs, walkPairings, walkPartsUsed⟩

def removePid (pids : Array UInt64) (p : UInt64) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := #[]
  for x in pids do
    if x != p then
      out := out.push x
  return out

structure PendingBlob where
  seq : UInt64
  blob : ByteArray
  deriving Inhabited

def putPendingBlob (arr : Array PendingBlob) (seq : UInt64) (blob : ByteArray) : Array PendingBlob := Id.run do
  for i in [0:arr.size] do
    if arr[i]!.seq == seq then
      return arr.set! i ⟨seq, blob⟩
  return arr.push ⟨seq, blob⟩

def takePendingBlob (arr : Array PendingBlob) (seq : UInt64) : (Option ByteArray × Array PendingBlob) := Id.run do
  let mut found : Option ByteArray := none
  let mut out : Array PendingBlob := Array.emptyWithCapacity arr.size
  for p in arr do
    if p.seq == seq && found.isNone then
      found := some p.blob
    else
      out := out.push p
  return (found, out)

def dropPendingBlob (arr : Array PendingBlob) (seq : UInt64) : Array PendingBlob := Id.run do
  let mut out : Array PendingBlob := Array.emptyWithCapacity arr.size
  for p in arr do
    if p.seq != seq then
      out := out.push p
  return out

def drainBlobRings (blobs : Array Ipc.Ring) (pending0 : Array PendingBlob) : IO (Array PendingBlob) := do
  let mut pending := pending0
  for v in [0:blobs.size] do
    let mut more := true
    while more do
      match (← blobs[v]!.pop) with
      | none => more := false
      | some msg =>
        let seq := tagSeq msg.tag
        let flags := tagFlags msg.tag
        if (flags &&& tagInFile) != 0 then
          let path := String.fromUTF8! msg.data
          match (← Src.readWhole path) with
          | some b => pending := putPendingBlob pending seq b
          | none => pure ()
          Sys.unlink path
        else
          pending := putPendingBlob pending seq msg.data
  return pending

/-- Pushes a control message to every verify tile while draining verify results and blobs and
refreshing the supervisor heartbeat, preventing an AB-BA deadlock between `ctl[v]` and `results[v]`/`blobs[v]`.
Returns `false` if the message exceeds `ctlSlot`. -/
def pushCtlAll (metrics : Ipc.Metrics) (ctl results blobs : Array Ipc.Ring) (sched0 : Sched)
    (pending0 : Array PendingBlob) (tag : UInt64) (data : ByteArray) : IO (Bool × Sched × Array PendingBlob) := do
  let mut sched := sched0
  let mut pending := pending0
  for v in [0:ctl.size] do
    let r := ctl[v]!
    if data.size.toUInt64 + 16 > r.slotSize then
      return (false, sched, pending)
    let mut waited := false
    let mut sent := false
    while !sent do
      metrics.set FM.heartbeat (← IO.monoMsNow).toUInt64
      if (← r.push tag data) then
        sent := true
      else
        if !waited then
          waited := true
          metrics.add FM.ringWaits 1
        for k in [0:results.size] do
          let mut draining := true
          while draining do
            match (← results[k]!.pop) with
            | none => draining := false
            | some msg =>
              if msg.tag == tagChecked then
                sched := sched.checked (Checked.decode msg.data)
        if blobs.size > 0 then
          pending ← drainBlobRings blobs pending
        IO.sleep 1
  return (true, sched, pending)

def followMain (first : Nat) : IO Unit := do
  let a ← parseFollowArgs first
  let path ← Startup.bundlePath a.bundle
  let raw ← Src.readWhole path
  let bd := match raw with
    | some b => Bundle.parse b
    | none => badBundle ByteArray.empty s!"cannot read {path}"
  if bd.err != "" then
    Args.die s!"{path}: {bd.err}"
  Startup.log s!"bundle {path}: epochs 0 to {bd.entries.size - 1}, {bd.keyCount} keys"
  let b ← findBegin a bd
  if a.hasTo && a.toSeq < b.start then
    Args.die s!"--to {a.toSeq} is before the first checkpoint, {b.start}"
  let plan := b.plan
  let linked := plan.hasPrev && plan.prev.sequenceNumber + 1 == b.start
  let walkParts := if plan.walkStop > plan.walkFirst then min a.verifyTiles Walkers.maxParts else 0
  Startup.log (s!"starting at checkpoint {b.start}, epoch {plan.epoch}, committee of {plan.committee.committee.keys.size} ({plan.trust})" ++
    (if linked then s!"; it must link to checkpoint {plan.prev.sequenceNumber}" else ""))
  if walkParts > 0 then
    Startup.log s!"verifying bundle entries {plan.walkFirst} to {plan.walkStop - 1} in {walkParts} walkers while fetching"
  let needBlobs := a.storeDir != "" || a.execute
  let myPid ← Sys.getpid
  let tempStageDir := a.storeDir == "" && a.execute
  let stageDir ←
    if a.storeDir != "" then pure a.storeDir
    else if a.execute then do
      let rnd ← IO.getRandomBytes 8
      pure s!"/tmp/leansui-exec-{myPid}-{Hex.encode rnd}"
    else pure ""
  if stageDir != "" then
    Sys.mkdir stageDir
  let cfg : FConfig := ⟨a.sources, a.fetchTiles, a.verifyTiles, a.window, a.pollMs, a.save, a.listen, plan.trust,
    a.quarantine, b.jwk.note, stageDir, needBlobs, a.pinCores, a.hugePages⟩
  if a.save != "" then
    Sys.mkdir a.save
  let mut stateStore ← if a.storeDir != "" then Sui.Store.openDir a.storeDir true else pure (Sui.Store.openMemory false 16)
  let mut storeSinceFlush : Nat := 0
  if a.storeDir != "" then
    for rawObj in b.bootObjects do
      stateStore ← Sui.Store.putObjectRaw stateStore rawObj
    Startup.log s!"state store {a.storeDir}: {Sui.Store.liveCount stateStore} live objects, ecmh {Hex.encode (Sui.Store.stateDigest stateStore)}"
  let mut execEnv := Sui.Exec.ReplayEnv.init plan.protocol.toNat plan.epoch 0 1000
  if a.execute && plan.epoch <= 1 && bd.genesis.len > 0 then
    execEnv := execEnv.withPackagesFromCheckpoint (bd.genesis.bytes bd.data)
  if a.execute && a.storeDir != "" then
    let mut pc := execEnv.pkgs
    let mut loadedPkgs : Nat := 0
    for i in [0:stateStore.live.entries.size] do
      let e := stateStore.live.entries[i]!
      if e.alive && e.payloadLen > 0 then
        match (← Sui.Store.readObjPayload stateStore e.logOff e.payloadLen) with
        | some raw =>
          if raw.size > 0 && raw[0]! == 1 then
            pc := pc.addObject raw plan.epoch
            loadedPkgs := loadedPkgs + 1
        | none => pure ()
    execEnv := { execEnv with pkgs := pc }
    if loadedPkgs > 0 then
      Startup.log s!"execute: preloaded {loadedPkgs} MovePackage object(s) from {a.storeDir}"
  let mut execRan : Nat := 0
  let mut execMatched : Nat := 0
  let mut execMismatched : Nat := 0
  let mut execUnsupported : Nat := 0
  let mut histCacheOpt : Option Sui.Store.Store := none
  if a.execute && a.storeDir != "" then
    let hc ← Sui.Store.openDir (a.storeDir ++ "/history-cache") false
    let mut pc := execEnv.pkgs
    for i in [0:hc.live.entries.size] do
      let e := hc.live.entries[i]!
      if e.alive && e.payloadLen > 0 then
        match (← Sui.Store.readObjPayload hc e.logOff e.payloadLen) with
        | some raw =>
          if raw.size > 0 && raw[0]! == 1 then
            match Sui.Exec.ObjectView.parse raw with
            | some ov =>
              if !(Sui.Exec.isSystemPackage ov.id) then
                pc := pc.addUser ov.id raw
            | none => pure ()
        | none => pure ()
    execEnv := { execEnv with pkgs := pc }
    histCacheOpt := some hc
  let initTc : TrustedCommittee := ⟨plan.committee, plan.prev.sequenceNumber, plan.prev.digest⟩
  let histCfg : Sui.HistoryFetch.Config := ⟨a.execute && a.autoFetch, a.rpcUrl, a.graphqlUrl, a.archiveHost, a.verbose⟩
  let mut histFetcher := Sui.HistoryFetch.Fetcher.create histCfg bd
    (if walkParts == 0 then plan.walkStop else 0)
    #[initTc]
    (if a.storeDir != "" then some stateStore else none)
    histCacheOpt
  let mut execMetaEpoch : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut httpFd := noFd
  if a.listen != 0 then
    httpFd ← Sys.listenTcp (addrIp a.listen) (addrPort a.listen)
    if Sys.isErr httpFd then
      Args.die s!"cannot listen on {Ip.toString (addrIp a.listen)}:{addrPort a.listen} for --metrics"
    Startup.log s!"serving http://{Ip.toString (addrIp a.listen)}:{addrPort a.listen}/metrics and /summary.json"
  Sys.ignoreBrokenPipes
  -- ctrl-c (SIGINT to the process group) and SIGTERM end the run as --duration does: the JSON
  -- document, the last --json-file and the summary are written, then the tiles are stopped. The
  -- tiles inherit the mask, so they live until then.
  Sys.blockStopSignals
  -- ------------------------------------------------------------ shared memory
  let metrics ← Ipc.Metrics.create
  let superWaiter ← Ipc.Waiter.create
  let nf := a.fetchTiles
  let nv := a.verifyTiles
  let mut req : Array Ipc.Ring := #[]
  let mut notices : Array Ipc.Ring := #[]
  for _ in [0:nf] do
    req := req.push (← Ipc.Ring.createHuge 64 64 (← Ipc.Waiter.create) a.hugePages)
    notices := notices.push (← Ipc.Ring.createHuge 256 512 superWaiter a.hugePages)
  let mut verifyWaiters : Array Ipc.Waiter := #[]
  let mut ctl : Array Ipc.Ring := #[]
  let mut results : Array Ipc.Ring := #[]
  let mut blobs : Array Ipc.Ring := #[]
  for _ in [0:nv] do
    let w ← Ipc.Waiter.create
    verifyWaiters := verifyWaiters.push w
    ctl := ctl.push (← Ipc.Ring.createHuge 64 ctlSlot w a.hugePages)
    results := results.push (← Ipc.Ring.createHuge 128 ctlSlot superWaiter a.hugePages)
    if needBlobs then
      blobs := blobs.push (← Ipc.Ring.createHuge 4 dataSlot superWaiter a.hugePages)
  let mut data : Array Ipc.Ring := #[]
  for _ in [0:nf] do
    for v in [0:nv] do
      data := data.push (← Ipc.Ring.createHuge 4 dataSlot verifyWaiters[v]! a.hugePages)
  let p2pNotice ← if a.p2p then Ipc.Ring.createHuge 64 64 superWaiter a.hugePages else pure default
  let walkPage ← Walkers.create
  let sh : FShared := ⟨metrics, req, notices, data, ctl, results, blobs, p2pNotice, a.p2p, superWaiter, verifyWaiters, walkPage, httpFd⟩
  -- --pin-cores: tile k on the k-th CPU this process may use (wrapping around), the supervisor on the
  -- first, pinned only after the walkers and tiles are forked so that the walkers are not confined to it
  let cpus ← if a.pinCores then Sys.allowedCpus else pure #[]
  let startMs ← IO.monoMsNow
  metrics.set FM.startMs startMs.toUInt64
  metrics.set FM.heartbeat startMs.toUInt64
  metrics.set FM.startSeq b.start
  metrics.set FM.startEpoch plan.epoch
  metrics.set FM.tipSeq b.tip
  metrics.set FM.walkParts walkParts.toUInt64
  metrics.set FM.wallStartMs (← Sys.nowMs)
  -- the user-signature context every verify tile starts with (JWK generation 1)
  let user0 : UserCtx := ⟨true, #[plan.epoch], #[plan.protocol], b.jwk.has, plan.epoch, 1, b.jwk.state, #[]⟩
  metrics.set FM.jwkGen 1
  metrics.set FM.jwkKeys b.jwk.state.active.iss.size.toUInt64
  -- ---------------------------------------------------------------- the tiles
  let mut pids : Array UInt64 := #[]
  let walkers ← Walkers.start bd mainnetGenesisDigest plan.walkFirst plan.walkStop walkParts walkPage
  let mut liveWalkers := walkers
  for v in [0:nv] do
    let (p, child) ← spawnTile pids
    pids := p
    if child then
      if a.pinCores then
        let _ ← Sys.pinToNth cpus (1 + v)
      verifyTile sh cfg v (Committees.single plan.committee) user0
      return
  for t in [0:nf] do
    let (p, child) ← spawnTile pids
    pids := p
    if child then
      if a.pinCores then
        let _ ← Sys.pinToNth cpus (1 + nv + t)
      fetchTile sh cfg t
      return
  if a.p2p then
    let (p, child) ← spawnTile pids
    pids := p
    if child then
      if a.pinCores then
        let _ ← Sys.pinToNth cpus (1 + nv + nf)
      let tcfg := { Net.Transport.defaultUdpConfig with mode := a.transportMode }
      P2pTile.run sh a.p2pPeers tcfg 2
      return
  if httpFd != noFd then
    let (p, child) ← spawnTile pids
    pids := p
    if child then
      if a.pinCores then
        let _ ← Sys.pinToNth cpus (1 + nv + nf + (if a.p2p then 1 else 0))
      followHttpTile sh cfg
      return
  -- ----------------------------------------------------------- the supervisor
  if a.pinCores then
    let _ ← Sys.pinToNth cpus 0
  let mut sched := (Sched.create b.start a.window 2)
  if b.tip != 0 then
    sched := sched.sawTip b.tip
  if a.hasTo then
    sched := { sched with stop := a.toSeq + 1 }
  let mut head := if linked then Head.ofPrev plan.prev else Head.start plan.epoch
  let mut loads : Array Nat := Array.replicate nf 0
  let mut walkDone := walkParts == 0
  if walkDone then
    metrics.set FM.walkState 1
    if b.walkPreDone then
      metrics.set FM.walkParts b.walkParts.toUInt64
      metrics.set FM.walkChecked b.walkChecked.toUInt64
      metrics.set FM.walkMs b.walkMs.toUInt64
      metrics.set FM.walkPairings b.walkPairings.toUInt64
  let mut bootstrapper := b.bootstrapper
  let mut finished := false
  let mut why := ""
  let mut failed := false
  let mut prev ← FDash.sample sh
  let mut lastDraw := startMs
  let mut lastFile := 0
  let mut fileWarned := false
  let firstEpoch := plan.epoch
  -- the JWK set as of the last committed checkpoint (see `Follow.userSignatures`)
  let mut jwkGen : UInt64 := 1
  let mut jwkState := b.jwk.state
  let mut jwkHas := b.jwk.has
  let mut jwkEpoch := plan.epoch
  -- AddressAliases versions learned from committed checkpoints (shared with the same generation)
  let mut aliasCache : Array AliasEntry := #[]
  -- Zero-copy decoded BCS checkpoint blobs received from VerifyTiles (for --store / --execute)
  let mut pendingBlobs : Array PendingBlob := #[]
  if !a.plain then
    IO.print "\x1b[2J"
  while !finished do
    let nowAbs ← IO.monoMsNow
    let now := nowAbs - startMs
    metrics.set FM.heartbeat nowAbs.toUInt64
    -- 0. live P2P tile tip notifications (zero-latency tip discovery)
    if a.p2p then
      let mut pMore := true
      while pMore do
        match (← p2pNotice.pop) with
        | none => pMore := false
        | some msg =>
          if msg.tag == P2pTile.tagTip && msg.data.size >= 8 then
            let p2pTip := Fast.le64 msg.data 0
            if p2pTip > sched.tip then
              sched := sched.sawTip p2pTip
    -- 1. what the fetch tiles did
    for t in [0:nf] do
      let mut more := true
      while more do
        match (← notices[t]!.pop) with
        | none => more := false
        | some msg =>
          let n := Notice.decode msg.data
          loads := loads.set! t (loads[t]! - 1)
          if n.kind == noticeHit then
            sched := sched.fetched n.seq
          else if n.kind == noticeMiss then
            if a.dirOnly && n.seq == sched.base then
              finished := true
              why := s!"checkpoint {n.seq} is in none of the directories: done"
            sched := sched.missed n.seq now a.pollMs
          else
            if a.verbose then
              event a.jsonOut s!"fetch {n.seq}: {n.detail} (source {n.source})"
            sched := sched.fetchFailed n.seq now
    -- 2. what the verify tiles found (+ zero-copy decoded BCS blobs)
    if needBlobs then
      pendingBlobs ← drainBlobRings blobs pendingBlobs
    for v in [0:nv] do
      let mut more := true
      while more do
        match (← results[v]!.pop) with
        | none => more := false
        | some msg =>
          if msg.tag == tagChecked then
            sched := sched.checked (Checked.decode msg.data)
    if needBlobs then
      pendingBlobs ← drainBlobRings blobs pendingBlobs
    -- 3. the walk, then the commit
    if !walkDone then
      let t ← Walkers.tally walkPage walkParts
      if t.err != "" then
        metrics.set FM.walkState 2
        why := s!"the epoch bundle does not verify: {t.err}"
        failed := true
        break
      if t.done then
        walkDone := true
        if plan.walkStop > histFetcher.bundleVerifiedUpTo then
          histFetcher := { histFetcher with bundleVerifiedUpTo := plan.walkStop }
        let ms := (← IO.monoMsNow) - startMs
        metrics.set FM.walkState 1
        metrics.set FM.walkChecked t.checked.toUInt64
        metrics.set FM.walkMs ms.toUInt64
        metrics.set FM.walkPairings t.pairings.toUInt64
        event a.jsonOut s!"bundle walk: {t.checked} certificates verified (entries {plan.walkFirst} to {plan.walkStop - 1}) in {ms} ms by {walkParts} walkers"
    if walkDone then
      let mut more := true
      while more do
        -- On-demand cryptographic AddressAliases resolution BEFORE committing a checkpoint whose
        -- signers pinned an AddressAliases version not yet held in `aliasCache`.
        let mut handledAlias := false
        match sched.ready with
        | none => pure ()
        | some rc =>
          if rc.ok && rc.aliasMissing > 0 && a.bootstrapEnabled then
            let missing := decodeMissingAliases rc.missingAliases 0
            let mut needFetch : Array MissingAlias := #[]
            for m in missing do
              if (findAlias aliasCache (aliasObjectId m.signer) m.version).isNone then
                needFetch := needFetch.push m
            if needFetch.size > 0 then
              handledAlias := true
              let mut resolved : Array AliasEntry := #[]
              let mut resolveErr : Option Sui.MidEpochBootstrap.BootstrapError := none
              let mut resolveTarget : MissingAlias := default
              for m in needFetch do
                if resolveErr.isNone then
                  let aid := aliasObjectId m.signer
                  let mut fromStore : Option AliasEntry := none
                  if a.storeDir != "" then
                    match (← Sui.Store.getObjectVersion stateStore aid m.version) with
                    | some raw =>
                      match aliasesOfObject raw ⟨0, raw.size⟩ with
                      | some ae =>
                        if ae.id == aid && ae.version == m.version then
                          fromStore := some ae
                      | none => pure ()
                    | none => pure ()
                  match fromStore with
                  | some ae =>
                    resolved := resolved.push ae
                    event a.jsonOut s!"checkpoint {rc.seq}: loaded cached AddressAliases 0x{Hex.encode ae.id} v{ae.version} ({ae.aliases.size} alias(es)) from store"
                  | none =>
                    match bootstrapper with
                    | none =>
                      resolveTarget := m
                      resolveErr := some (.committeeError "mid-epoch bootstrapper not initialized")
                    | some bs0 =>
                      let (rAl, bs1) ← bs0.resolveAddressAliases m.signer (some m.version)
                      bootstrapper := some bs1
                      match rAl with
                      | .err e =>
                        resolveTarget := m
                        resolveErr := some e
                      | .ok v =>
                        resolved := resolved.push v.entry
                        if a.storeDir != "" then
                          stateStore ← Sui.Store.putObjectRaw stateStore v.rawObjectBcs
                        event a.jsonOut s!"checkpoint {rc.seq}: verified AddressAliases 0x{Hex.encode v.entry.id} v{v.entry.version} ({v.entry.aliases.size} alias(es)) at checkpoint {v.obj.checkpointSeq} (epoch {v.obj.epoch})"
              match resolveErr with
              | some e =>
                Sys.unlink (pendingName a.quarantine rc.seq true)
                Sys.unlink (pendingName a.quarantine rc.seq false)
                if needBlobs then
                  pendingBlobs := dropPendingBlob pendingBlobs rc.seq
                if stageDir != "" then
                  Sys.unlink (storePartName stageDir rc.seq true)
                  Sys.unlink (storePartName stageDir rc.seq false)
                event a.jsonOut s!"refused {rc.seq}: AddressAliases verification failed for 0x{Hex.encode resolveTarget.signer} v{resolveTarget.version} ({e.name}): {e.describe}"
                if e.isCryptoRefusal then
                  why := s!"checkpoint {rc.seq}: AddressAliases proof refused ({e.name}): {e.describe}"
                  failed := true
                  finished := true
                else
                  metrics.add FM.refused 1
                  let (fails, s2) := sched.refetch now
                  sched := s2
                  if fails >= maxRefusals then
                    why := s!"checkpoint {rc.seq}: AddressAliases RPC resolution failed {fails} times: {e.describe}"
                    failed := true
                    finished := true
                more := false
              | none =>
                aliasCache := addAliases aliasCache resolved
                jwkGen := jwkGen + 1
                let msg := aliasMessage jwkGen resolved
                let (ok, s2, pb2) ← pushCtlAll metrics ctl results blobs sched pendingBlobs tagAliases msg
                sched := s2
                pendingBlobs := pb2
                if !ok then
                  why := s!"checkpoint {rc.seq}: address-alias control message exceeds ring slot size ({msg.size} bytes)"
                  failed := true
                  finished := true
                else
                  metrics.set FM.jwkGen jwkGen
                  metrics.set FM.aliasKnown aliasCache.size.toUInt64
                  metrics.add FM.reverified 1
                  Sys.unlink (pendingName a.quarantine rc.seq true)
                  Sys.unlink (pendingName a.quarantine rc.seq false)
                  if needBlobs then
                    pendingBlobs := dropPendingBlob pendingBlobs rc.seq
                  if stageDir != "" then
                    Sys.unlink (storePartName stageDir rc.seq true)
                    Sys.unlink (storePartName stageDir rc.seq false)
                  sched := sched.reverify now
                more := false
        if handledAlias then
          continue
        let st := commitNextGen sched head now jwkGen
        sched := st.sched
        head := st.head
        if st.kind == commitNothing then
          more := false
        else if st.kind == commitReverify then
          -- made under an older JWK set: the tiles have the current one, verify it again
          metrics.add FM.reverified 1
          Sys.unlink (pendingName a.quarantine st.checked.seq true)
          Sys.unlink (pendingName a.quarantine st.checked.seq false)
          if needBlobs then
            pendingBlobs := dropPendingBlob pendingBlobs st.checked.seq
          if stageDir != "" then
            Sys.unlink (storePartName stageDir st.checked.seq true)
            Sys.unlink (storePartName stageDir st.checked.seq false)
          if a.verbose then
            event a.jsonOut s!"verifying {st.checked.seq} again under JWK generation {jwkGen} (it used {st.checked.jwkGen})"
          more := false
        else if st.kind == commitAccepted then
          let c := st.checked
          -- tip lag, from the first checkpoint accepted within 10 s of its timestamp on (the
          -- follower has caught up; not over directories, which have no live tip)
          let wall ← Sys.nowMs
          if !a.dirOnly && (← metrics.get FM.atTip) == 0 && wall < c.timestampMs + 10000 then
            metrics.set FM.atTip 1
          if (← metrics.get FM.atTip) == 1 && wall > c.timestampMs then
            let lag := wall - c.timestampMs
            let bucket := min (FM.lagBuckets - 1) (lag / 10).toNat
            metrics.add (FM.lagHist + bucket) 1
            metrics.add FM.lagCount 1
            if lag > (← metrics.get FM.lagMax) then
              metrics.set FM.lagMax lag
          -- the JWK set after it, and at an end of epoch the next epoch's
          let mut jwkSend := false
          if c.jwkChanged then
            jwkState := decodeState c.jwkState
            jwkSend := true
            metrics.add FM.jwkUpdates 1
            event a.jsonOut s!"checkpoint {c.seq} changed the JWK set: {jwkState.active.iss.size} keys for epoch {jwkEpoch}"
            if c.jwkHas && !jwkHas then
              -- held none: the authenticator state this certified checkpoint wrote is the set now
              jwkHas := true
              event a.jsonOut s!"checkpoint {c.seq} wrote the authenticator state: zkLogin signatures are checked against it from here on"
          if c.endOfEpoch then
            jwkState := jwkState.newEpoch
            jwkEpoch := c.epoch + 1
            jwkSend := true
          if c.newAliases.size > 0 then
            let es := decodeAliases c.newAliases 0
            aliasCache := addAliases aliasCache es
            jwkGen := jwkGen + 1
            let msg := aliasMessage jwkGen es
            let (ok, s2, pb2) ← pushCtlAll metrics ctl results blobs sched pendingBlobs tagAliases msg
            sched := s2
            pendingBlobs := pb2
            if !ok then
              why := s!"checkpoint {c.seq}: address-alias control message exceeds ring slot size ({msg.size} bytes)"
              failed := true
              finished := true
              more := false
            metrics.set FM.jwkGen jwkGen
            metrics.set FM.aliasKnown aliasCache.size.toUInt64
          if c.aliasMissing > 0 then
            metrics.add FM.aliasUnverified c.aliasMissing
            let mut kept := s!"{a.quarantine}/{c.seq}.alias-unverified.binpb.zst"
            if !(← Args.rename (pendingName a.quarantine c.seq true) kept) then
              kept := s!"{a.quarantine}/{c.seq}.alias-unverified.chk"
              if !(← Args.rename (pendingName a.quarantine c.seq false) kept) then
                kept := "(not kept)"
            IO.eprintln s!"leansui: checkpoint {c.seq}: {c.aliasMissing} signer(s) signed through an address alias whose AddressAliases version was written before this follower started, so alias membership could not be checked (every signature itself verified); kept in {kept}"
          if jwkSend then
            jwkGen := jwkGen + 1
            let msg := jwkMessage jwkHas jwkEpoch jwkGen jwkState
            let (ok, s2, pb2) ← pushCtlAll metrics ctl results blobs sched pendingBlobs tagJwks msg
            sched := s2
            pendingBlobs := pb2
            if !ok then
              why := s!"checkpoint {c.seq}: JWK control message exceeds ring slot size ({msg.size} bytes)"
              failed := true
              finished := true
              more := false
            metrics.set FM.jwkGen jwkGen
            metrics.set FM.jwkKeys jwkState.active.iss.size.toUInt64
          metrics.set FM.committedSeq c.seq
          metrics.set FM.committedEpoch c.epoch
          metrics.set FM.committedTs c.timestampMs
          metrics.set FM.networkTxs c.networkTxs
          storeDigest metrics FM.digest c.digest
          metrics.set FM.hasCommitted 1
          metrics.add FM.committed 1
          metrics.add FM.txs c.txs
          if a.save != "" then
            if !(← Args.rename (partName a.save c.seq true) (saveName a.save c.seq true)) then
              let _ ← Args.rename (partName a.save c.seq false) (saveName a.save c.seq false)
          if needBlobs then
            let (bOpt0, pb1) := takePendingBlob pendingBlobs c.seq
            pendingBlobs := pb1
            let mut blobOpt := bOpt0
            if blobOpt.isNone then
              pendingBlobs ← drainBlobRings blobs pendingBlobs
              let (bOpt1, pb2) := takePendingBlob pendingBlobs c.seq
              pendingBlobs := pb2
              blobOpt := bOpt1
            match blobOpt with
            | none =>
              why := s!"checkpoint {c.seq}: decoded BCS blob missing from zero-copy ring"
              failed := true
              finished := true
              more := false
            | some cpBlob =>
              let ixRes := Sui.index cpBlob
              if ixRes.err != 0 then
                why := s!"checkpoint {c.seq}: failed to index decoded BCS blob ({Bcs.errName ixRes.err})"
                failed := true
                finished := true
                more := false
              else
                if a.execute then
                  if a.storeDir != "" then
                    histFetcher := { histFetcher with readStore := some stateStore }
                  if a.autoFetch && execMetaEpoch != c.epoch then
                    let (emOpt, hf1) ← Sui.HistoryFetch.fetchEpochMeta histFetcher c.epoch
                    histFetcher := hf1
                    execMetaEpoch := c.epoch
                    match emOpt with
                    | some (eRgp, eStart) =>
                      execEnv := { execEnv with rgp := eRgp, epochStartMs := eStart, epoch := c.epoch }
                    | none => pure ()
                  let mut rep : Sui.Exec.CheckpointReplayReport := default
                  if a.autoFetch || a.storeDir != "" then
                    let (r, envAfter, hf2) ← Sui.HistoryFetch.replayCheckpointAutoFetch histFetcher execEnv cpBlob a.execWorkers
                    rep := r
                    histFetcher := hf2
                    execEnv := { execEnv with pkgs := envAfter.pkgs, objs := envAfter.objs }
                  else if a.execWorkers > 1 then
                    rep ← Sui.ExecParallel.replayCheckpointParallel execEnv cpBlob a.execWorkers
                  else
                    rep := Sui.Exec.replayCheckpoint execEnv cpBlob
                  execEnv := execEnv.withPackagesFromCheckpoint cpBlob
                  execRan := execRan + rep.executed
                  execMatched := execMatched + rep.matched
                  execMismatched := execMismatched + rep.mismatched
                  execUnsupported := execUnsupported + rep.unsupported
                  if a.verbose then
                    event a.jsonOut s!"execute {c.seq}: {rep.matched}/{rep.executed} matched, {rep.mismatched} mismatched, {rep.unsupported} unsupported"
                  if rep.mismatched > 0 then
                    event a.jsonOut s!"execute mismatch at {c.seq}: {rep.firstMismatch}"
                    why := s!"execute mismatch at {c.seq}: {rep.firstMismatch}"
                    failed := true
                    finished := true
                    more := false
                if !failed && a.storeDir != "" then
                  stateStore ← Sui.Store.applyCheckpoint stateStore cpBlob ixRes.idx
                  storeSinceFlush := storeSinceFlush + 1
                  if storeSinceFlush >= 64 || c.endOfEpoch then
                    let _ ← Sui.Store.flush stateStore
                    storeSinceFlush := 0
          if !finished then
            if a.verbose then
              event a.jsonOut s!"accepted {c.seq} epoch {c.epoch} {c.txs} txs digest {Base58.encode c.digest}"
            if c.endOfEpoch then
              match committeeOfSummary c.eoeSummary with
              | none =>
                why := s!"checkpoint {c.seq} ends epoch {c.epoch} but names no usable committee"
                failed := true
                finished := true
                more := false
              | some p =>
                let (ok, s2, pb2) ← pushCtlAll metrics ctl results blobs sched pendingBlobs tagCommittee c.eoeSummary
                sched := s2
                pendingBlobs := pb2
                if !ok then
                  why := s!"checkpoint {c.seq}: committee control message exceeds ring slot size ({c.eoeSummary.size} bytes)"
                  failed := true
                  finished := true
                  more := false
                else
                  metrics.add FM.epochChanges 1
                  match bootstrapper with
                  | some bs0 =>
                    bootstrapper := some { bs0 with cache := bs0.cache.insert ⟨p, c.seq, c.digest⟩ }
                  | none => pure ()
                  let eoeSm := Sui.Summary.parse c.eoeSummary ⟨0, c.eoeSummary.size⟩
                  if a.execute then
                    let nextTc : TrustedCommittee := ⟨p, c.seq, c.digest⟩
                    histFetcher := { histFetcher with committees := histFetcher.committees.push nextTc }
                    if eoeSm.ok && eoeSm.nextProtocolVersion > 0 then
                      execEnv := { execEnv with protocolVersion := eoeSm.nextProtocolVersion.toNat, epoch := c.epoch + 1 }
                  event a.jsonOut s!"epoch {c.epoch} ended at checkpoint {c.seq}: committee {p.committee.epoch} installed ({p.committee.keys.size} members)"
            if a.hasTo && c.seq >= a.toSeq then
              finished := true
              why := s!"reached checkpoint {a.toSeq}"
              more := false
        else
          metrics.add FM.refused 1
          let c := st.checked
          if needBlobs then
            pendingBlobs := dropPendingBlob pendingBlobs c.seq
          if stageDir != "" then
            Sys.unlink (storePartName stageDir c.seq true)
            Sys.unlink (storePartName stageDir c.seq false)
          event a.jsonOut s!"refused {c.seq}: {verdictName st.code}{if c.detail == "" then "" else " " ++ c.detail} (refusal {st.refusals} of {maxRefusals})"
          if st.code == vUserSig then
            -- certified, linked, every digest right, and still a user signature fails: our bug
            metrics.add FM.userSigFail 1
            let mut kept := saveName a.quarantine c.seq true
            if !(← Args.rename (pendingName a.quarantine c.seq true) kept) then
              kept := saveName a.quarantine c.seq false
              if !(← Args.rename (pendingName a.quarantine c.seq false) kept) then
                kept := "(not kept)"
            IO.eprintln s!"leansui: !!! USER SIGNATURE FAILURE in certified checkpoint {c.seq} (epoch {c.epoch}): {c.detail}. The validators checked this signature before certifying the checkpoint, so this is a bug in leansui. Checkpoint kept in {kept}; compare with zui."
          if st.kind == commitFatal then
            why := s!"checkpoint {c.seq} was refused {st.refusals} times: the sources do not serve a checkpoint that verifies"
            failed := true
            finished := true
          more := false
    if finished then
      break
    -- 4. hand out work
    let mut more := true
    while more do
      match sched.wanted now with
      | none => more := false
      | some q =>
        let t := pickTile loads 3
        if t >= nf then
          more := false
        else
          let x := sched.slot q
          if (← req[t]!.push 0 (requestBytes q (x.netFails + x.badFails))) then
            sched := sched.assignTo q t now
            loads := loads.set! t (loads[t]! + 1)
          else
            more := false
    -- a stalled request at the head of the chain: ask another tile too
    match sched.hedge now hedgeMs with
    | none => pure ()
    | some (q, stuck) =>
      let t := pickTileExcept loads 4 stuck
      if t < nf then
        let x := sched.slot q
        if (← req[t]!.push 0 (requestBytes q (x.netFails + x.badFails + 1))) then
          sched := sched.markHedged
          loads := loads.set! t (loads[t]! + 1)
          metrics.add FM.hedged 1
          if a.verbose then
            event a.jsonOut s!"checkpoint {q}: no answer from fetch tile {stuck} in {hedgeMs} ms, asking tile {t} too"
    metrics.set FM.tipSeq sched.tip
    metrics.set FM.inFlight sched.inFlight.toUInt64
    metrics.set FM.waiting sched.waiting.toUInt64
    metrics.set FM.baseSeq sched.base
    -- 5. the screen and the files
    if nowAbs - lastDraw >= (if a.plain then 1000 else 500) then
      lastDraw := nowAbs
      let cur ← FDash.sample sh
      if a.jsonOut then
        IO.eprintln (← FDash.logLine sh startMs prev cur)
      else if a.plain then
        IO.println (← FDash.logLine sh startMs prev cur)
      else
        IO.print (← FDash.frame sh cfg startMs prev cur)
      prev := cur
      if a.jsonFile != "" && nowAbs - lastFile >= 5000 then
        lastFile := nowAbs
        let ok ← Sys.writeFileAtomic a.jsonFile (← FDash.json sh cfg).toUTF8
        if !ok && !fileWarned then
          fileWarned := true
          Startup.log s!"cannot write {a.jsonFile}"
    if a.duration != 0 && now >= a.duration * 1000 then
      why := s!"ran {a.duration} s"
      break
    if (← Sys.stopRequested) then
      why := "interrupted (SIGINT or SIGTERM)"
      break
    let dead ← Sys.reapChild
    if dead != 0 && !(hasPid walkers dead) then
      why := s!"tile process {dead} exited unexpectedly"
      failed := true
      break
    if dead != 0 then
      liveWalkers := removePid liveWalkers dead
      if !walkDone then
        -- a walker exits after reporting; one that exits without its report failed the walk
        let e ← Walkers.lost walkPage walkers dead
        if e != "" then
          metrics.set FM.walkState 2
          why := s!"the bundle walk failed: {e}"
          failed := true
          break
    -- 6. sleep until a tile reports
    let seq ← superWaiter.prepare
    let mut empty := true
    for t in [0:nf] do
      if !(← notices[t]!.isEmpty) then
        empty := false
    for v in [0:nv] do
      if !(← results[v]!.isEmpty) then
        empty := false
    for v in [0:blobs.size] do
      if !(← blobs[v]!.isEmpty) then
        empty := false
    if a.p2p && !(← p2pNotice.isEmpty) then
      empty := false
    if empty then
      superWaiter.commit seq 20
    else
      superWaiter.cancel
  -- render while the tiles are alive, so the counters are settled
  let document ← FDash.json sh cfg
  match bootstrapper with
  | some bs0 =>
    let _ ← bs0.close
  | none => pure ()
  killAll pids
  killAll liveWalkers
  if tempStageDir then
    for i in [0:a.window] do
      let q := sched.base + i.toUInt64
      let p1 := storePartName stageDir q true
      let p2 := storePartName stageDir q false
      Sys.unlink p1
      Sys.unlink (p1 ++ ".tmp")
      Sys.unlink p2
      Sys.unlink (p2 ++ ".tmp")
  let histStats := histFetcher.stats
  histFetcher.close
  let mut storeSummary := ""
  if a.storeDir != "" then
    let _ ← Sui.Store.close stateStore
    storeSummary := s!"; store {a.storeDir}: {Sui.Store.liveCount stateStore} live objects, ecmh {Hex.encode (Sui.Store.stateDigest stateStore)}"
  if a.execute then
    storeSummary := storeSummary ++ s!"; execute: {execMatched}/{execRan} matched, {execMismatched} mismatched, {execUnsupported} unsupported"
    if histStats.pkgsVerified > 0 || histStats.objsVerified > 0 || histStats.childrenVerified > 0 || histStats.refused > 0 then
      storeSummary := storeSummary ++ s!"; {histStats.describe}"
  if needBlobs then
    let bh ← metrics.get FM.blobRingHits
    let bf ← metrics.get FM.blobFileFallbacks
    storeSummary := storeSummary ++ s!"; blob-ring {bh} zero-copy ({bf} file fallback)"
  if a.p2p then
    let pp ← metrics.get FM.p2pPeers
    let pt ← metrics.get FM.p2pTipSeq
    let ps ← metrics.get FM.p2pSummaries
    storeSummary := storeSummary ++ s!"; p2p: {pp} peers, tip {pt}, {ps} summaries"
  if a.jsonFile != "" then
    let _ ← Sys.writeFileAtomic a.jsonFile document.toUTF8
  let m := metrics
  let digest ← loadDigest m FM.digest
  let has := (← m.get FM.hasCommitted) != 0
  let lastSeq ← m.get FM.committedSeq
  let lastEpoch ← m.get FM.committedEpoch
  let count ← m.get FM.committed
  let txs ← m.get FM.txs
  let refused ← m.get FM.refused
  let summary := s!"accepted {count} checkpoints ({b.start} to {if has then toString lastSeq else "-"}), " ++
    s!"{txs} transactions, epochs {firstEpoch} to {if has then lastEpoch else firstEpoch}, refused {refused}, " ++
    s!"user signatures {← m.get FM.userSigs} checked ({← FDash.schemesText m}), {← m.get FM.userSigFail} refusals for a user signature; tip lag {← FDash.lagText m}" ++
    (if has then s!"; last digest {Base58.encode digest}" else "") ++ storeSummary
  if a.jsonOut then
    IO.print document
  if why != "" then
    Startup.log why
  if a.jsonOut then
    IO.eprintln summary
  else
    IO.println summary
  if failed then
    Sys.exit 1
