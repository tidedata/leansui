import Sys
import Net.Https

/-!
# Where checkpoints come from

Every source is untrusted (SUI-SPEC §2): it decides how fast and how fresh the data is, never
whether a checkpoint is accepted. Two kinds:

* **HTTPS**: an object store laid out as the public bucket, `https://checkpoints.mainnet.sui.io`
  (the default): `GET /<seq>.binpb.zst`, one keep-alive connection per source and fetch tile
  (`Net/Https.lean`). Existence probes are one-byte ranged GETs (`Range: bytes=0-0`, answered
  206 or 404), never HEAD (zui crashed in its HEAD path, SUI-SPEC §11.3). A pooled connection the
  server closed is replaced once at once. Each attempt (connect, TLS handshake, request, whole
  response) must end within 15 s, as zui's, and a body may hold at most 1 GiB, zui's bound on a
  checkpoint blob; every read and write is bounded by the 15 s too.
* **a directory** (`--dir`): `<seq>.binpb.zst` or `<seq>.chk`, directly in it or under `binpb/`
  and `chk/` (the layout of `tests/fixtures` and of zui's corpus).

`Fetcher.fetch` tries the sources in turn, starting with a different one on each attempt, so a
checkpoint that was refused (bad bytes) or failed (network) is asked of the next source on a fresh
connection: that is the failover.
-/

namespace Src

/-- For `a[i]!` under official Lean (leanc skips instances). -/
instance : Inhabited Https.Client := ⟨Https.Client.create "localhost"⟩

structure Source where
  https : Bool
  host : String
  /-- Path before `/<seq>.binpb.zst` (no trailing slash). -/
  pathPrefix : String
  dir : String
  deriving Inhabited

def Source.name (s : Source) : String :=
  if s.https then "https://" ++ s.host ++ s.pathPrefix else s.dir

/-- The public bucket (30 days of `.binpb.zst`, SUI-SPEC §2.1). -/
def bucket : Source := ⟨true, "checkpoints.mainnet.sui.io", "", ""⟩

def startsWith (s pre : String) : Bool :=
  let a := s.toUTF8
  let b := pre.toUTF8
  a.size >= b.size && a.extract 0 b.size == b

/-- `https://host[/path]` or a directory. -/
def parse (v : String) : Source := Id.run do
  if startsWith v "https://" then
    let b := v.toUTF8
    let mut slash := b.size
    for i in [8:b.size] do
      if slash == b.size && b[i]! == 47 then
        slash := i
    let host := String.fromUTF8! (b.extract 8 slash)
    let mut e := b.size
    while e > slash && b[e - 1]! == 47 do
      e := e - 1
    let pre := if slash >= e then "" else String.fromUTF8! (b.extract slash e)
    return ⟨true, host, pre, ""⟩
  let b := v.toUTF8
  let mut e := b.size
  while e > 1 && b[e - 1]! == 47 do
    e := e - 1
  return ⟨false, "", "", String.fromUTF8! (b.extract 0 e)⟩

-- ------------------------------------------------------------------ HTTP with extra headers

/-- `GET path`, with `Range: bytes=0-0` for a probe. -/
def request (host path : String) (probe : Bool) : ByteArray :=
  (s!"GET {path} HTTP/1.1\r\nHost: {host}\r\nUser-Agent: lean-sui-client\r\nAccept: */*\r\n" ++
    (if probe then "Range: bytes=0-0\r\n" else "") ++
    "Accept-Encoding: identity\r\nConnection: keep-alive\r\n\r\n").toUTF8

/-- A response, the client for the next request, whether a new connection was made, and whether
the request was repeated because the reused connection had been closed. -/
structure Answer where
  resp : Https.Response
  client : Https.Client
  fresh : Bool
  retried : Bool

/-- One request; a reused connection that turns out closed is replaced once (it is idempotent).
Each attempt, connecting included, has the client's `deadlineMs`, and the body its `maxBody`. -/
def get (c0 : Https.Client) (path : String) (probe : Bool) : IO Answer := do
  let mut c := c0
  let mut fresh := false
  let mut retried := false
  for _ in [0:2] do
    let deadline ← c.deadline
    let reused := c.connected
    if !c.connected then
      let (why, c1) ← Https.connectBy c deadline
      c := c1
      fresh := true
      if why != "" then
        return ⟨Https.failed why, c, fresh, retried⟩
    let (r, c1) ← Https.exchangeBy c (request c.host path probe) deadline
    c := c1
    if r.ok || !reused then
      return ⟨r, c, fresh, retried⟩
    c ← Https.disconnect c
    retried := true
  return ⟨Https.failed "unreachable", c, fresh, retried⟩

-- ------------------------------------------------------------------ files

/-- Maximum local file size read into memory (matches `Https.maxBodyDefault`, 1 GiB). -/
def maxLocalFile : UInt64 := Https.maxBodyDefault.toUInt64

/-- A whole file (up to `maxLocalFile`), or `none` when it cannot be opened or exceeds the limit. -/
def readWhole (path : String) : IO (Option ByteArray) := do
  let fd ← Sys.openFile path 0
  if Sys.isErr fd then
    return none
  let n ← Sys.fileSize fd
  if n > maxLocalFile then
    Sys.close fd
    return none
  let b ← Sys.readAt fd 0 n.toNat
  Sys.close fd
  return some b

/-- Whether a local file exists and can be opened for reading. -/
def fileExists (path : String) : IO Bool := do
  let fd ← Sys.openFile path 0
  if Sys.isErr fd then
    return false
  Sys.close fd
  return true

/-- Where checkpoint `seq` may be in a directory (`k` from 0 to 3); the first two are
`.binpb.zst` files, the others blobs. -/
def dirCandidate (dir : String) (seq : UInt64) (k : Nat) : String :=
  if k == 0 then s!"{dir}/{seq}.binpb.zst" else if k == 1 then s!"{dir}/binpb/{seq}.binpb.zst"
  else if k == 2 then s!"{dir}/{seq}.chk" else s!"{dir}/chk/{seq}.chk"

-- ------------------------------------------------------------------ fetching

/-- What a source answered. -/
structure Got where
  /-- 200 the object (for a probe: 206 or 200, it exists), 404 none, another HTTP status, or 0
  when no answer came (network, TLS, timeout). -/
  status : Nat
  data : ByteArray
  /-- The bytes are a `.binpb.zst` (else a `.chk` blob). -/
  proto : Bool
  err : String
  /-- Index of the source that answered. -/
  source : Nat
  deriving Inhabited

def Got.found (g : Got) : Bool := g.status == 200 || g.status == 206

def Got.missing (g : Got) : Bool := g.status == 404

structure Fetcher where
  sources : Array Source
  clients : Array Https.Client
  /-- Connections opened (the first included). -/
  connects : Nat
  /-- Requests repeated on a fresh connection because the reused one had been closed. -/
  retries : Nat
  deriving Inhabited

def Fetcher.create (sources : Array Source) : Fetcher := Id.run do
  let mut cs : Array Https.Client := #[]
  for s in sources do
    cs := cs.push (Https.Client.create (if s.https then s.host else "localhost"))
  return ⟨sources, cs, 0, 0⟩

/-- Asks source `i` for checkpoint `seq` (a probe only checks that it exists). -/
def Fetcher.getFrom (f : Fetcher) (i : Nat) (seq : UInt64) (probe : Bool) : IO (Got × Fetcher) := do
  let s := f.sources[i]!
  if !s.https then
    for k in [0:4] do
      let p := dirCandidate s.dir seq k
      if probe then
        if (← fileExists p) then
          return (⟨200, ByteArray.empty, k < 2, "", i⟩, f)
      else
        match (← readWhole p) with
        | none => pure ()
        | some b =>
          return (⟨200, b, k < 2, "", i⟩, f)
    return (⟨404, ByteArray.empty, true, "", i⟩, f)
  let a ← get f.clients[i]! s!"{s.pathPrefix}/{seq}.binpb.zst" probe
  let r := a.resp
  let f2 := { f with clients := f.clients.set! i a.client, connects := f.connects + (if a.fresh then 1 else 0),
                     retries := f.retries + (if a.retried then 1 else 0) }
  if !r.ok then
    return (⟨0, ByteArray.empty, true, r.err, i⟩, f2)
  if r.status == 200 || r.status == 206 then
    return (⟨r.status, (if probe then ByteArray.empty else r.body), true, "", i⟩, f2)
  return (⟨r.status, ByteArray.empty, true, s!"HTTP {r.status}", i⟩, f2)

/-- Checkpoint `seq` from the first source that has it, starting at source `attempt % n`: found,
or 404 when every source answered that it has none, or the last error. -/
def Fetcher.fetch (f0 : Fetcher) (seq : UInt64) (attempt : Nat) (probe : Bool) : IO (Got × Fetcher) := do
  let mut f := f0
  let n := f.sources.size
  let mut last : Got := ⟨0, ByteArray.empty, true, "no source", 0⟩
  let mut allMissing := true
  for k in [0:n] do
    let i := (attempt + k) % n
    let (g, f2) ← f.getFrom i seq probe
    f := f2
    if g.found then
      return (g, f)
    if !g.missing then
      allMissing := false
      last := g
  if allMissing && n > 0 then
    return (⟨404, ByteArray.empty, true, "", attempt % n⟩, f)
  return (last, f)

/-- Closes every connection. -/
def Fetcher.close (f : Fetcher) : IO Fetcher := do
  let mut cs : Array Https.Client := #[]
  for c in f.clients do
    cs := cs.push (← Https.disconnect c)
  return { f with clients := cs }

end Src
