import Ipc
import Sui.Follow
import Source

/-!
# What the follower's tiles share

`leansui follow` is a handful of single-purpose processes, as in lean-Solana-client. They share
nothing but the mappings below, all created by the supervisor before it forks:

```
              req[f]                      data[f][v]                 results[v]
  supervisor -------> fetch f (N tiles) ------------> verify v (M) -------------> supervisor
      ^   ctl[v] (committees) ---------------------------^                           |
      +------------------------- notices[f] (hit / miss / error) <-------------------+
```

* **fetch tiles** (`FetchTile`) take sequence numbers from the supervisor, download
  `<seq>.binpb.zst` over a keep-alive HTTPS connection (or read a local file), hand the bytes to
  the verify tile with the shortest queue, and tell the supervisor what happened.
* **verify tiles** (`VerifyTile`) decompress, convert and verify each checkpoint under the
  committee of its epoch (`Follow.checkRaw`) and report a `Follow.Checked`.
* **the supervisor** (`Follower`) owns the schedule (`Follow.Sched`: fetch-ahead window, tip
  polling, retries with backoff) and the head of the chain (`Follow.Head`): it commits results in
  sequence order, checks each link, and at an end-of-epoch checkpoint sends the next committee to
  every verify tile. It also draws the dashboard.
* **walkers** check the epoch bundle's certificates at startup, in parallel with the first
  fetches (`Walkers`); nothing is committed before they all pass.
* an optional **http** tile serves `/metrics` and `/summary.json` from the shared counters.

Every ring is single-producer/single-consumer (`Ipc.Ring`); a consumer with several input rings
sleeps on one futex that all of them wake.
-/

-- Slots in the shared metrics page (64-bit words).
namespace FM

def startMs : Nat := 0
/-- The supervisor's monotonic clock (ms), refreshed every loop: tiles exit when it stops. -/
def heartbeat : Nat := 1
def committedSeq : Nat := 2
def committedEpoch : Nat := 3
def committedTs : Nat := 4
def committed : Nat := 5
def txs : Nat := 6
def refused : Nat := 7
def tipSeq : Nat := 8
def hasTip : Nat := 9
/-- 0 running (or not needed: see `walkParts`), 1 passed, 2 failed. -/
def walkState : Nat := 10
def walkChecked : Nat := 11
def walkMs : Nat := 12
def startSeq : Nat := 13
def epochChanges : Nat := 14
def hasCommitted : Nat := 15
/-- 4 words: the last accepted checkpoint's digest. -/
def digest : Nat := 16
def inFlight : Nat := 20
def waiting : Nat := 21
def baseSeq : Nat := 22
def networkTxs : Nat := 23
def walkParts : Nat := 24
def walkPairings : Nat := 25
def startEpoch : Nat := 26
def wallStartMs : Nat := 27
def lastCommitMs : Nat := 28
/-- Tip lag (wall clock at commit minus the checkpoint's timestamp) of checkpoints accepted once
the follower first reached the tip: how many, the largest (ms), and a histogram in 10 ms buckets
at `lagHist` (the last bucket holds everything from 40.95 s up). -/
def lagCount : Nat := 29
def lagMax : Nat := 30
def atTip : Nat := 31
def lagHist : Nat := 1024
def lagBuckets : Nat := 4096
-- verify tiles, summed
def verified : Nat := 32
def verifyFailed : Nat := 33
def zstdUs : Nat := 34
def convertUs : Nat := 35
def indexUs : Nat := 36
def blsUs : Nat := 37
def digestsUs : Nat := 38
def userSigUs : Nat := 39
def rawBytes : Nat := 40
def blobBytes : Nat := 41
def parked : Nat := 42
def userSigs : Nat := 43
def userSigsBad : Nat := 44
def committees : Nat := 45
-- fetch tiles, summed
def fetchReq : Nat := 48
def fetchHit : Nat := 49
def fetchMiss : Nat := 50
def fetchErr : Nat := 51
def fetchBytes : Nat := 52
def fetchHitUs : Nat := 53
def inFile : Nat := 54
def fetchMissUs : Nat := 55
/-- TLS connections opened, and requests repeated at once on a fresh connection because a
reused one had been closed. -/
def connects : Nat := 56
def connRetries : Nat := 57
/-- Results verified again under the current JWK generation (`Follow.commitReverify`). -/
def reverified : Nat := 58
/-- Certified checkpoints refused for a user signature: a bug here (quarantined). -/
def userSigFail : Nat := 59
/-- The supervisor's JWK generation, the size of its map, and the updates it applied. -/
def jwkGen : Nat := 60
def jwkKeys : Nat := 61
def jwkUpdates : Nat := 62
/-- Requests for the head of the chain sent to a second tile after the first stalled. -/
def hedged : Nat := 63
/-- User signatures checked by scheme flag (`Follow.Checked.byFlag`): 8 words. -/
def sigFlags : Nat := 320
/-- Signers checked through an address alias whose AddressAliases version was not held, and the
versions held. -/
def aliasUnverified : Nat := 328
def aliasKnown : Nat := 329
/-- Messages whose sender found the ring full and waited (`pushWait`), once each, on any ring. -/
def ringWaits : Nat := 330
/-- Live P2P tile counters: connected Anemo peers, highest P2P tip seq, summaries fetched. -/
def p2pPeers : Nat := 331
def p2pTipSeq : Nat := 332
def p2pSummaries : Nat := 333
/-- Zero-copy VerifyTile -> Supervisor blob ring hits vs >4 MiB file fallbacks. -/
def blobRingHits : Nat := 334
def blobFileFallbacks : Nat := 335
/-- Per verify tile (up to 64): microseconds busy, checkpoints checked. -/
def verifyBusy : Nat := 64
def verifyCount : Nat := 128
/-- Per fetch tile (up to 64): microseconds in requests, requests. -/
def fetchBusy : Nat := 192
def fetchCount : Nat := 256

end FM

/-- Fixed before the tiles start. -/
structure FConfig where
  sources : Array Src.Source
  fetchTiles : Nat
  verifyTiles : Nat
  /-- Sequence numbers in flight at most (the fetch-ahead window). -/
  window : Nat
  /-- How often a sequence number above the tip is asked for again. -/
  pollMs : Nat
  /-- Directory accepted checkpoints are saved in ("" = none). -/
  save : String
  /-- Where the HTTP endpoint listens (packed address), or 0. -/
  httpAddr : UInt64
  /-- How the starting committee was obtained, for the dashboard. -/
  trust : String
  /-- Where a checkpoint whose user signature fails is kept (`<seq>.binpb.zst`). -/
  quarantine : String
  /-- How the starting JWK set was obtained, for the dashboard. -/
  jwkNote : String
  /-- Directory for the persistent crash-safe object & checkpoint store ("" = none). -/
  storeDir : String
  /-- Whether VerifyTile forwards decoded BCS blobs to Supervisor over the zero-copy blob ring. -/
  needBlobs : Bool
  /-- Whether tile processes pin themselves to distinct CPU cores on Linux (`sched_setaffinity`). -/
  pinCores : Bool
  /-- Whether IPC rings prefer 2 MiB HugePages on Linux (`MAP_HUGETLB` / `MADV_HUGEPAGE`). -/
  hugePages : Bool
  deriving Inhabited

def noFd : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The shared mappings, inherited by every tile across `fork`. -/
structure FShared where
  metrics : Ipc.Metrics
  /-- Per fetch tile: requests from the supervisor, and its notices back. -/
  req : Array Ipc.Ring
  notices : Array Ipc.Ring
  /-- Fetch tile `f` to verify tile `v` at `f * verifyTiles + v`. -/
  data : Array Ipc.Ring
  /-- Per verify tile: committees from the supervisor, its results back, and zero-copy BCS blobs. -/
  ctl : Array Ipc.Ring
  results : Array Ipc.Ring
  blobs : Array Ipc.Ring
  /-- Optional P2P tile tip/summary notices back to the supervisor. -/
  p2pNotice : Ipc.Ring
  hasP2p : Bool
  superWaiter : Ipc.Waiter
  verifyWaiters : Array Ipc.Waiter
  /-- The walkers' reports (`Walkers`). -/
  walkPage : UInt64
  httpFd : UInt64
  deriving Inhabited

/-- Slot size of the fetch-to-verify rings; a larger checkpoint goes through a file. -/
def dataSlot : UInt64 := 0x400000

/-- Slot size of the control and result rings: an end-of-epoch summary (about 13 KB), the
JWK state (about 60 KB), and batched address aliases must fit in one message. -/
def ctlSlot : UInt64 := 0x100000

/-- `a` then `b` (leanc's `++` is for strings and byte arrays only). -/
def joinSources (a b : Array Src.Source) : Array Src.Source := Id.run do
  let mut out := a
  for x in b do
    out := out.push x
  return out

def packAddr (ip : UInt32) (port : UInt16) : UInt64 := (ip.toUInt64 <<< 16) ||| port.toUInt64

def addrIp (addr : UInt64) : UInt32 := (addr >>> 16).toUInt32

def addrPort (addr : UInt64) : UInt16 := addr.toUInt16

/-- False once the supervisor has stopped refreshing its heartbeat for 15 s (it died without
taking the tiles with it; on macOS there is no parent-death signal). -/
def supervisorAlive (m : Ipc.Metrics) : IO Bool := do
  let hb ← m.get FM.heartbeat
  if hb == 0 then
    return true
  let now ← IO.monoMsNow
  return now.toUInt64 < hb + 15000

/-- Pushes a message, waiting while the ring is full (as long as the supervisor lives). -/
def pushWait (m : Ipc.Metrics) (r : Ipc.Ring) (tag : UInt64) (data : ByteArray) : IO Bool := do
  let mut waited := false
  repeat
    if (← r.push tag data) then
      return true
    if data.size.toUInt64 + 16 > r.slotSize then
      return false
    if !(← supervisorAlive m) then
      return false
    if !waited then
      waited := true
      m.add FM.ringWaits 1
    IO.sleep 1
  return false

/-- The 32-byte digest kept in four words at `slot`. -/
def storeDigest (m : Ipc.Metrics) (slot : Nat) (d : ByteArray) : IO Unit := do
  for i in [0:4] do
    m.set (slot + i) (if d.size == 32 then Fast.le64 d (8 * i) else 0)

def loadDigest (m : Ipc.Metrics) (slot : Nat) : IO ByteArray := do
  let mut b := ByteArray.emptyWithCapacity 32
  for i in [0:4] do
    b := Fast.push64 b (← m.get (slot + i))
  return b
