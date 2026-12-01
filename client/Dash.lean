import Tiles
import Fmt
import Fast
import Net.Ip
import Encoding.Hex
import Encoding.Base58
import Encoding.Json

/-!
# The follower's dashboard, status line, JSON and Prometheus text

All drawn from the shared metrics page, so the supervisor (dashboard, `--plain`, `--json`,
`--json-file`) and the http tile (`/summary.json`, `/metrics`) render the same numbers. The
tiles never print; they only bump counters.
-/

namespace FDash

def reset : String := "\x1b[0m"
def bold : String := "\x1b[1m"
def dim : String := "\x1b[2m"
def green : String := "\x1b[32m"
def cyan : String := "\x1b[36m"
def yellow : String := "\x1b[33m"
def red : String := "\x1b[31m"
def magenta : String := "\x1b[35m"
def eol : String := "\x1b[K\n"

/-- The counters that turn into rates. -/
structure Sample where
  ms : Nat
  committed : UInt64
  txs : UInt64
  fetchBytes : UInt64
  fetchReq : UInt64
  verifyBusy : Array UInt64
  fetchBusy : Array UInt64
  deriving Inhabited

def sample (sh : FShared) : IO Sample := do
  let m := sh.metrics
  let mut vb : Array UInt64 := #[]
  for i in [0:sh.ctl.size] do
    vb := vb.push (← m.get (FM.verifyBusy + i))
  let mut fb : Array UInt64 := #[]
  for i in [0:sh.req.size] do
    fb := fb.push (← m.get (FM.fetchBusy + i))
  return ⟨← IO.monoMsNow, ← m.get FM.committed, ← m.get FM.txs, ← m.get FM.fetchBytes, ← m.get FM.fetchReq, vb, fb⟩

def perSec (delta : UInt64) (ms : Nat) : UInt64 := if ms == 0 then 0 else delta * 1000 / ms.toUInt64

/-- Average of `total` over `n`, in milliseconds with one decimal, from microseconds. -/
def avgMs (totalUs n : UInt64) : String :=
  if n == 0 then "-" else Fmt.tenths (totalUs / n / 100)

/-- Seconds the last accepted checkpoint is behind the wall clock (its timestamp), in tenths. -/
def lagTenths (m : Ipc.Metrics) : IO UInt64 := do
  let ts ← m.get FM.committedTs
  if ts == 0 then
    return 0
  let now ← Sys.nowMs
  return if now > ts then (now - ts) / 100 else 0

/-- Tip lag percentiles (`perMille` of 1000: 500 is the median), in ms, from the histogram of
10 ms buckets: the upper edge of the bucket holding that rank, at most the largest lag (0 when
nothing was recorded). -/
def lagPercentiles (m : Ipc.Metrics) (perMille : Array Nat) : IO (Array UInt64) := do
  let n ← m.get FM.lagCount
  let mut out : Array UInt64 := Array.replicate perMille.size 0
  if n == 0 then
    return out
  let mut ranks : Array UInt64 := #[]
  for q in perMille do
    let r := (n * q.toUInt64 + 999) / 1000
    ranks := ranks.push (if r == 0 then 1 else r)
  let mut seen : UInt64 := 0
  let mut done := 0
  for k in [0:FM.lagBuckets] do
    if done < perMille.size then
      let c ← m.get (FM.lagHist + k)
      if c != 0 then
        seen := seen + c
        for i in [0:perMille.size] do
          if out[i]! == 0 && seen >= ranks[i]! then
            out := out.set! i ((k + 1) * 10).toUInt64
            done := done + 1
  -- a bucket's upper edge can be above the largest lag recorded
  let mx ← m.get FM.lagMax
  let mut clamped : Array UInt64 := #[]
  for x in out do
    clamped := clamped.push (if x > mx then mx else x)
  return clamped

/-- "p50 … p90 … p99 … max …" in seconds, or "-". -/
def lagText (m : Ipc.Metrics) : IO String := do
  let n ← m.get FM.lagCount
  if n == 0 then
    return "-"
  let p ← lagPercentiles m #[500, 900, 990]
  let mx ← m.get FM.lagMax
  return s!"p50 {Fmt.tenths (p[0]! / 100)} p90 {Fmt.tenths (p[1]! / 100)} p99 {Fmt.tenths (p[2]! / 100)} max {Fmt.tenths (mx / 100)} s ({n})"

/-- The user signatures by scheme, as "ed25519 N, secp256k1 N, ..." (schemes seen only). -/
def schemesText (m : Ipc.Metrics) : IO String := do
  let names := #["ed25519", "secp256k1", "secp256r1", "multisig", "?", "zklogin", "passkey", "mldsa65"]
  let mut s := ""
  for i in [0:8] do
    let n ← m.get (FM.sigFlags + i)
    if n != 0 then
      s := s ++ (if s == "" then "" else ", ") ++ s!"{names[i]!} {n}"
  return if s == "" then "none yet" else s

def schemesJson (m : Ipc.Metrics) : IO String := do
  let names := #["ed25519", "secp256k1", "secp256r1", "multisig", "flag4", "zklogin", "passkey", "mldsa65"]
  let mut s := ""
  for i in [0:8] do
    s := s ++ (if s == "" then "" else ", ") ++ s!"\"{names[i]!}\": {← m.get (FM.sigFlags + i)}"
  return "{" ++ s ++ "}"

def walkText (m : Ipc.Metrics) : IO String := do
  let st ← m.get FM.walkState
  let parts ← m.get FM.walkParts
  let n ← m.get FM.walkChecked
  if parts == 0 then
    return "not needed"
  if st == 0 then
    return s!"checking ({parts} walkers)…"
  if st == 1 then
    return s!"{Fmt.thousands n} certificates verified in {Fmt.thousands (← m.get FM.walkMs)} ms ({parts} walkers)"
  return "FAILED"

/-- One line per tick, for logs and pipes. -/
def logLine (sh : FShared) (startMs : Nat) (prev cur : Sample) : IO String := do
  let m := sh.metrics
  let dt := cur.ms - prev.ms
  let up := ((cur.ms - startMs) / 1000).toUInt64
  let lag ← lagTenths m
  return s!"[{Fmt.clock up}] checkpoint={← m.get FM.committedSeq} epoch={← m.get FM.committedEpoch}" ++
    s!" tip={← m.get FM.tipSeq} committed={cur.committed} cp/s={perSec (cur.committed - prev.committed) dt}" ++
    s!" tx/s={perSec (cur.txs - prev.txs) dt} lag={Fmt.tenths lag}s refused={← m.get FM.refused}" ++
    s!" inflight={← m.get FM.inFlight} waiting={← m.get FM.waiting} fetched={← m.get FM.fetchHit}" ++
    s!" misses={← m.get FM.fetchMiss} errors={← m.get FM.fetchErr} rx={Fmt.rate (perSec (cur.fetchBytes - prev.fetchBytes) dt)}" ++
    s!" conns={← m.get FM.connects} retries={← m.get FM.connRetries} hedged={← m.get FM.hedged} usersigs={← m.get FM.userSigs} usersigfail={← m.get FM.userSigFail}" ++
    s!" jwkgen={← m.get FM.jwkGen} reverified={← m.get FM.reverified} aliasunverified={← m.get FM.aliasUnverified} walk={← m.get FM.walkState}"

/-- The full-screen view. -/
def frame (sh : FShared) (cfg : FConfig) (startMs : Nat) (prev cur : Sample) : IO String := do
  let m := sh.metrics
  let dt := cur.ms - prev.ms
  let up := ((cur.ms - startMs) / 1000).toUInt64
  let mut s := "\x1b[H"
  s := s ++ s!" {bold}{magenta}◆ lean-sui-client{reset}  {dim}verify-mode follower · compiled by leanc · futex IPC{reset}{eol}"
  s := s ++ s!"   mainnet · up {Fmt.clock up} · trust: {cfg.trust}{eol}"
  let mut srcs := ""
  for x in cfg.sources do
    srcs := srcs ++ (if srcs == "" then "" else ", ") ++ x.name
  s := s ++ s!"   sources  {srcs}{eol}"
  if cfg.httpAddr != 0 then
    let url := s!"http://{Ip.toString (addrIp cfg.httpAddr)}:{addrPort cfg.httpAddr}"
    s := s ++ s!"   http     {url}/metrics · {url}/summary.json{eol}"
  s := s ++ s!"   walk     {← walkText m}{eol}{eol}"
  let has := (← m.get FM.hasCommitted) != 0
  let digest ← loadDigest m FM.digest
  let lag ← lagTenths m
  s := s ++ s!" {bold}CHAIN{reset}  {dim}accepted only after the BLS quorum, the link, contents, every transaction, effects, events and object{reset}{eol}"
  s := s ++ s!"   checkpoint   {(if has then green else dim)}{Fmt.thousands (← m.get FM.committedSeq)}{reset}" ++
    s!"   epoch {← m.get FM.committedEpoch}   tip {Fmt.thousands (← m.get FM.tipSeq)}   behind {Fmt.tenths lag} s{eol}"
  s := s ++ s!"   digest       {cyan}{if has then Base58.encode digest else "…"}{reset}{eol}"
  s := s ++ s!"   accepted     {Fmt.thousands cur.committed} checkpoints · {Fmt.thousands cur.txs} transactions · " ++
    s!"{perSec (cur.committed - prev.committed) dt} cp/s · {perSec (cur.txs - prev.txs) dt} tx/s{eol}"
  let refused ← m.get FM.refused
  s := s ++ s!"   refused      {(if refused == 0 then dim else red)}{refused}{reset}   epoch changes {← m.get FM.epochChanges}   tip lag {← lagText m}{eol}"
  let usf ← m.get FM.userSigFail
  s := s ++ s!"   user sigs    {Fmt.thousands (← m.get FM.userSigs)} checked · {(if usf == 0 then dim else red)}{usf} refusals of a certified checkpoint{reset}" ++
    s!" · JWK set {← m.get FM.jwkKeys} keys, generation {← m.get FM.jwkGen}, {← m.get FM.reverified} verified again{eol}"
  s := s ++ s!"   {dim}by scheme: {← schemesText m} · address aliases: {← m.get FM.aliasKnown} versions known, {← m.get FM.aliasUnverified} signers not checkable{reset}{eol}"
  s := s ++ s!"   {dim}JWKs at start: {cfg.jwkNote}{reset}{eol}{eol}"
  -- stages
  let n := (← m.get FM.verified) + (← m.get FM.verifyFailed)
  s := s ++ s!" {bold}VERIFY{reset}  {dim}average per checkpoint (ms){reset}{eol}"
  s := s ++ s!"   zstd {avgMs (← m.get FM.zstdUs) n}  convert {avgMs (← m.get FM.convertUs) n}  decode {avgMs (← m.get FM.indexUs) n}" ++
    s!"  bls {avgMs (← m.get FM.blsUs) n}  digests+objects {avgMs (← m.get FM.digestsUs) n}  user sigs {avgMs (← m.get FM.userSigUs) n}{eol}"
  s := s ++ s!"   {Fmt.thousands n} checked · {← m.get FM.verifyFailed} failed · {← m.get FM.parked} parked for a committee" ++
    s!" · {Fmt.thousands ((← m.get FM.rawBytes) / 1000000)} MB compressed, {Fmt.thousands ((← m.get FM.blobBytes) / 1000000)} MB as blobs{eol}"
  let mut load := ""
  for i in [0:cur.verifyBusy.size] do
    let pct := if dt == 0 then 0 else (cur.verifyBusy[i]! - prev.verifyBusy[i]!) / (dt.toUInt64 * 10)
    load := load ++ Fmt.padLeft s!"{pct}%" 5
  s := s ++ s!"   {yellow}verify{reset} x{cur.verifyBusy.size}  load{load}{eol}{eol}"
  -- fetching
  let hits ← m.get FM.fetchHit
  let misses ← m.get FM.fetchMiss
  s := s ++ s!" {bold}FETCH{reset}{eol}"
  s := s ++ s!"   {Fmt.thousands hits} fetched ({avgMs (← m.get FM.fetchHitUs) hits} ms) · {Fmt.thousands misses} not there yet ({avgMs (← m.get FM.fetchMissUs) misses} ms)" ++
    s!" · {← m.get FM.fetchErr} errors · {Fmt.rate (perSec (cur.fetchBytes - prev.fetchBytes) dt)}{eol}"
  s := s ++ s!"   {← m.get FM.connects} connections opened · {← m.get FM.connRetries} requests repeated on a fresh one · {← m.get FM.hedged} stalled requests asked of another tile{eol}"
  s := s ++ s!"   in flight {← m.get FM.inFlight} · waiting for an earlier one {← m.get FM.waiting} · window {cfg.window} · poll {cfg.pollMs} ms{eol}"
  let mut fl := ""
  for i in [0:cur.fetchBusy.size] do
    let pct := if dt == 0 then 0 else (cur.fetchBusy[i]! - prev.fetchBusy[i]!) / (dt.toUInt64 * 10)
    fl := fl ++ Fmt.padLeft s!"{pct}%" 5
  s := s ++ s!"   {yellow}fetch{reset} x{cur.fetchBusy.size}   busy{fl}{eol}{eol}"
  s := s ++ s!" {dim}ctrl-c to quit{reset}{eol}\x1b[J"
  return s

-- ------------------------------------------------------------------ machines

def uptimeSeconds (m : Ipc.Metrics) : IO UInt64 := do
  let start ← m.get FM.startMs
  let now ← IO.monoMsNow
  return (now.toUInt64 - start) / 1000

def json (sh : FShared) (cfg : FConfig) : IO String := do
  let m := sh.metrics
  let has := (← m.get FM.hasCommitted) != 0
  let digest ← loadDigest m FM.digest
  let mut srcs := ""
  for x in cfg.sources do
    srcs := srcs ++ (if srcs == "" then "" else ", ") ++ Json.quote x.name
  let walk ← m.get FM.walkState
  let mut s := "{\n"
  s := s ++ s!"  \"network\": \"mainnet\",\n"
  s := s ++ s!"  \"mode\": \"verify\",\n"
  s := s ++ s!"  \"timestampMs\": {← Sys.nowMs},\n"
  s := s ++ s!"  \"uptimeSeconds\": {← uptimeSeconds m},\n"
  s := s ++ s!"  \"trust\": {Json.quote cfg.trust},\n"
  s := s ++ s!"  \"sources\": [{srcs}],\n"
  s := s ++ s!"  \"walk\": \{\"state\": \"{if (← m.get FM.walkParts) == 0 then "not needed" else if walk == 0 then "running" else if walk == 1 then "passed" else "failed"}\", " ++
    s!"\"certificates\": {← m.get FM.walkChecked}, \"ms\": {← m.get FM.walkMs}, \"walkers\": {← m.get FM.walkParts}},\n"
  s := s ++ s!"  \"startCheckpoint\": {← m.get FM.startSeq},\n"
  if has then
    s := s ++ s!"  \"checkpoint\": \{\"sequenceNumber\": {← m.get FM.committedSeq}, \"epoch\": {← m.get FM.committedEpoch}, " ++
      s!"\"digest\": \"{Base58.encode digest}\", \"digestHex\": \"{Hex.encode digest}\", " ++
      s!"\"timestampMs\": {← m.get FM.committedTs}, \"networkTotalTransactions\": {← m.get FM.networkTxs}},\n"
  else
    s := s ++ "  \"checkpoint\": null,\n"
  s := s ++ s!"  \"tip\": {← m.get FM.tipSeq},\n"
  s := s ++ s!"  \"lagSeconds\": {Fmt.tenths (← lagTenths m)},\n"
  s := s ++ s!"  \"accepted\": {← m.get FM.committed},\n"
  s := s ++ s!"  \"transactions\": {← m.get FM.txs},\n"
  s := s ++ s!"  \"refused\": {← m.get FM.refused},\n"
  s := s ++ s!"  \"epochChanges\": {← m.get FM.epochChanges},\n"
  s := s ++ s!"  \"userSignatures\": \{\"checked\": {← m.get FM.userSigs}, \"badTransactions\": {← m.get FM.userSigsBad}, " ++
    s!"\"certifiedCheckpointsFailed\": {← m.get FM.userSigFail}, \"verifiedAgain\": {← m.get FM.reverified}, " ++
    s!"\"jwkGeneration\": {← m.get FM.jwkGen}, \"jwkKeys\": {← m.get FM.jwkKeys}, \"jwkUpdates\": {← m.get FM.jwkUpdates}, " ++
    s!"\"jwkAtStart\": {Json.quote cfg.jwkNote}, \"byScheme\": {← schemesJson m}, \"aliasVersionsKnown\": {← m.get FM.aliasKnown}, \"aliasMembershipUnverified\": {← m.get FM.aliasUnverified}},\n"
  let lp ← lagPercentiles m #[500, 900, 990]
  s := s ++ s!"  \"tipLagMs\": \{\"samples\": {← m.get FM.lagCount}, \"p50\": {lp[0]!}, \"p90\": {lp[1]!}, \"p99\": {lp[2]!}, \"max\": {← m.get FM.lagMax}},\n"
  s := s ++ s!"  \"verify\": \{\"checked\": {← m.get FM.verified}, \"failed\": {← m.get FM.verifyFailed}, " ++
    s!"\"parked\": {← m.get FM.parked}, \"zstdMicros\": {← m.get FM.zstdUs}, \"convertMicros\": {← m.get FM.convertUs}, " ++
    s!"\"decodeMicros\": {← m.get FM.indexUs}, \"blsMicros\": {← m.get FM.blsUs}, \"digestMicros\": {← m.get FM.digestsUs}, " ++
    s!"\"userSigMicros\": {← m.get FM.userSigUs}, \"compressedBytes\": {← m.get FM.rawBytes}, \"blobBytes\": {← m.get FM.blobBytes}},\n"
  s := s ++ s!"  \"fetch\": \{\"requests\": {← m.get FM.fetchReq}, \"fetched\": {← m.get FM.fetchHit}, \"missing\": {← m.get FM.fetchMiss}, " ++
    s!"\"errors\": {← m.get FM.fetchErr}, \"bytes\": {← m.get FM.fetchBytes}, \"fetchMicros\": {← m.get FM.fetchHitUs}, " ++
    s!"\"viaFile\": {← m.get FM.inFile}, \"connections\": {← m.get FM.connects}, \"retriedOnFreshConnection\": {← m.get FM.connRetries}, \"hedged\": {← m.get FM.hedged}},\n"
  s := s ++ s!"  \"tiles\": \{\"fetch\": {cfg.fetchTiles}, \"verify\": {cfg.verifyTiles}, \"window\": {cfg.window}}\n"
  return s ++ "}\n"

def metric (name kind help : String) (value : UInt64) : String :=
  s!"# HELP {name} {help}\n# TYPE {name} {kind}\n{name} {value}\n"

def prometheus (sh : FShared) : IO String := do
  let m := sh.metrics
  let mut s := ""
  s := s ++ metric "leansui_uptime_seconds" "gauge" "Seconds since the follower started." (← uptimeSeconds m)
  s := s ++ metric "leansui_checkpoint" "gauge" "Sequence number of the last checkpoint accepted." (← m.get FM.committedSeq)
  s := s ++ metric "leansui_epoch" "gauge" "Epoch of the last checkpoint accepted." (← m.get FM.committedEpoch)
  s := s ++ metric "leansui_checkpoint_timestamp_ms" "gauge" "Timestamp of the last checkpoint accepted." (← m.get FM.committedTs)
  s := s ++ metric "leansui_tip" "gauge" "Newest checkpoint known to exist in the sources." (← m.get FM.tipSeq)
  s := s ++ metric "leansui_checkpoints_accepted_total" "counter" "Checkpoints verified and linked to the chain." (← m.get FM.committed)
  s := s ++ metric "leansui_transactions_total" "counter" "Transactions in accepted checkpoints." (← m.get FM.txs)
  s := s ++ metric "leansui_checkpoints_refused_total" "counter" "Checkpoints refused (and fetched again)." (← m.get FM.refused)
  s := s ++ metric "leansui_epoch_changes_total" "counter" "Committees installed from end-of-epoch checkpoints." (← m.get FM.epochChanges)
  s := s ++ metric "leansui_verified_total" "counter" "Checkpoints that passed every check in a verify tile." (← m.get FM.verified)
  s := s ++ metric "leansui_verify_failed_total" "counter" "Checkpoints that failed a check in a verify tile." (← m.get FM.verifyFailed)
  s := s ++ metric "leansui_user_signatures_total" "counter" "User signatures checked." (← m.get FM.userSigs)
  s := s ++ metric "leansui_user_signature_bad_transactions_total" "counter" "Transactions whose user signatures failed in a verify tile (before any check again under a newer JWK set)." (← m.get FM.userSigsBad)
  s := s ++ metric "leansui_user_signature_failures_total" "counter" "Certified checkpoints refused for a user signature (a bug here; quarantined)." (← m.get FM.userSigFail)
  s := s ++ metric "leansui_alias_unverified_total" "counter" "Signers whose pinned AddressAliases version was written before the follower started (membership not checked)." (← m.get FM.aliasUnverified)
  s := s ++ metric "leansui_verified_again_total" "counter" "Results verified again under a newer JWK set." (← m.get FM.reverified)
  s := s ++ metric "leansui_jwk_generation" "gauge" "JWK set generation (changes and epoch starts)." (← m.get FM.jwkGen)
  s := s ++ metric "leansui_jwk_keys" "gauge" "Keys in the zkLogin JWK set." (← m.get FM.jwkKeys)
  let lp ← lagPercentiles m #[500, 900, 990]
  s := s ++ metric "leansui_tip_lag_samples" "counter" "Checkpoints accepted at the tip (lag recorded)." (← m.get FM.lagCount)
  s := s ++ metric "leansui_tip_lag_p50_ms" "gauge" "Median of accept time minus checkpoint timestamp, at the tip." lp[0]!
  s := s ++ metric "leansui_tip_lag_p90_ms" "gauge" "90th percentile tip lag." lp[1]!
  s := s ++ metric "leansui_tip_lag_p99_ms" "gauge" "99th percentile tip lag." lp[2]!
  s := s ++ metric "leansui_tip_lag_max_ms" "gauge" "Largest tip lag." (← m.get FM.lagMax)
  s := s ++ metric "leansui_connections_total" "counter" "TLS connections opened by the fetch tiles." (← m.get FM.connects)
  s := s ++ metric "leansui_fetch_hedged_total" "counter" "Requests for the next checkpoint to commit sent to a second fetch tile after the first stalled." (← m.get FM.hedged)
  s := s ++ metric "leansui_fetch_retried_total" "counter" "Requests repeated on a fresh connection after a reused one was found closed." (← m.get FM.connRetries)
  s := s ++ metric "leansui_fetch_requests_total" "counter" "Checkpoint requests made." (← m.get FM.fetchReq)
  s := s ++ metric "leansui_fetch_hits_total" "counter" "Checkpoints fetched." (← m.get FM.fetchHit)
  s := s ++ metric "leansui_fetch_misses_total" "counter" "Requests answered 404 (mostly polling the tip)." (← m.get FM.fetchMiss)
  s := s ++ metric "leansui_fetch_errors_total" "counter" "Requests that failed on the network." (← m.get FM.fetchErr)
  s := s ++ metric "leansui_fetch_bytes_total" "counter" "Compressed checkpoint bytes fetched." (← m.get FM.fetchBytes)
  s := s ++ metric "leansui_stage_zstd_micros_total" "counter" "Time spent in zstd." (← m.get FM.zstdUs)
  s := s ++ metric "leansui_stage_convert_micros_total" "counter" "Time spent converting the proto." (← m.get FM.convertUs)
  s := s ++ metric "leansui_stage_decode_micros_total" "counter" "Time spent in the strict decode." (← m.get FM.indexUs)
  s := s ++ metric "leansui_stage_bls_micros_total" "counter" "Time spent verifying certificates." (← m.get FM.blsUs)
  s := s ++ metric "leansui_stage_digests_micros_total" "counter" "Time spent on digests and objects." (← m.get FM.digestsUs)
  s := s ++ metric "leansui_stage_user_signatures_micros_total" "counter" "Time spent on user signatures." (← m.get FM.userSigUs)
  s := s ++ metric "leansui_walk_certificates" "gauge" "Bundle certificates verified at startup." (← m.get FM.walkChecked)
  s := s ++ metric "leansui_inflight" "gauge" "Checkpoints being fetched or verified." (← m.get FM.inFlight)
  s := s ++ metric "leansui_ring_full_total" "counter" "Messages whose sender found the ring full and waited (once each, any ring; the supervisor's requests never wait)." (← m.get FM.ringWaits)
  return s

end FDash
