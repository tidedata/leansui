import Tiles
import Source

/-!
# fetch

Network I/O only. A fetch tile takes `(seq, attempt)` requests from the supervisor, gets
`<seq>.binpb.zst` from its sources (a keep-alive HTTPS connection per source, or a directory;
`Src.Fetcher.fetch` fails over between them), passes the bytes to the verify tile whose queue is
shortest, and tells the supervisor what happened: hit, miss (404 from every source) or network
error. Several requests are in flight across the tiles at once; the supervisor decides which.
-/

open Follow

/-- Hands checkpoint bytes to the verify tile with the shortest queue. Bytes too large for a ring
slot go through a file (the payload is then its path). -/
def deliver (sh : FShared) (t : Nat) (seq : UInt64) (g : Src.Got) : IO Bool := do
  let nv := sh.ctl.size
  let mut best := 0
  let mut bestDepth : UInt64 := 0xFFFFFFFFFFFFFFFF
  -- the shortest queue; ties go round by sequence number, so the work spreads at the tip too
  for k in [0:nv] do
    let v := (seq.toNat + k) % nv
    let d ← sh.data[t * nv + v]!.depth
    if d < bestDepth then
      best := v
      bestDepth := d
  let ring := sh.data[t * nv + best]!
  let proto := if g.proto then tagProto else 0
  if g.data.size.toUInt64 + 16 <= ring.slotSize then
    pushWait sh.metrics ring (dataTag seq proto) g.data
  else
    let path := s!"/tmp/leansui-{← Sys.getpid}-{seq}"
    if !(← Sys.writeFileAtomic path g.data) then
      return false
    sh.metrics.add FM.inFile 1
    pushWait sh.metrics ring (dataTag seq (proto ||| tagInFile)) path.toUTF8

def fetchTile (sh : FShared) (cfg : FConfig) (t : Nat) : IO Unit := do
  let m := sh.metrics
  let req := sh.req[t]!
  let out := sh.notices[t]!
  let mut f := Src.Fetcher.create cfg.sources
  repeat
    if !(← supervisorAlive m) then
      Sys.exit 0
    match (← req.recv 200) with
    | none => pure ()
    | some msg =>
      let seq := Fast.le64 msg.data 0
      let attempt := (Fast.le64 msg.data 8).toNat
      let t0 ← IO.monoNanosNow
      let (g, f2) ← f.fetch seq attempt false
      m.add FM.connects (f2.connects - f.connects).toUInt64
      m.add FM.connRetries (f2.retries - f.retries).toUInt64
      f := f2
      let t1 ← IO.monoNanosNow
      let us := ((t1 - t0) / 1000).toUInt64
      m.add FM.fetchReq 1
      m.add (FM.fetchBusy + t) us
      m.add (FM.fetchCount + t) 1
      let mut kind := noticeError
      let mut detail := g.err
      if g.found then
        m.add FM.fetchHit 1
        m.add FM.fetchBytes g.data.size.toUInt64
        m.add FM.fetchHitUs us
        if (← deliver sh t seq g) then
          kind := noticeHit
        else
          detail := "could not hand the bytes to a verify tile"
      else if g.missing then
        m.add FM.fetchMiss 1
        m.add FM.fetchMissUs us
        kind := noticeMiss
      else
        m.add FM.fetchErr 1
      let n : Notice := ⟨seq, kind, t, g.source, g.status, g.data.size.toUInt64, us, detail⟩
      let _ ← pushWait m out 0 n.encode
