import Tiles
import Dash
import Net.Http

/-!
# http

An optional tile (`--metrics [IP:]PORT`) that answers HTTP on a socket the supervisor opened:

    GET /metrics        Prometheus text format
    GET /summary.json   the follower's state as JSON (the same document as --json)
    GET /               a short index

Connections are served side by side, one request each, from the shared counters only. Every
socket is non-blocking and the tile never waits on one: a connection that sends nothing (or reads
nothing) costs only its slot until its deadline (2 s to send the request line, 5 s to take the
response), and with `maxConns` open the oldest gives way to a new one, so idle connections cannot
hold back a scrape. The tile sees within 50 ms when the supervisor is gone (it may have been
killed, and on macOS nothing tells a child its parent died) and exits, freeing the port.
-/

def followIndex : String :=
  "lean-sui-client (verify-mode follower)\n\n" ++
  "  /metrics        Prometheus metrics\n" ++
  "  /summary.json   the last accepted checkpoint, rates, stage timings\n"

/-- A connection being served: the request so far, the response once there is one, how much of
it has been sent, and when the current deadline started (accepted, then response ready). -/
structure HttpConn where
  fd : UInt64
  req : ByteArray
  out : ByteArray
  sent : Nat
  since : Nat
  deriving Inhabited

def maxConns : Nat := 32
def maxRequest : Nat := 4096
def requestMs : Nat := 2000
def responseMs : Nat := 5000

/-- Reads what a non-blocking socket holds now: whether more may come, and the bytes (none when
nothing is there yet, or the peer closed or failed). -/
def readNow (fd : UInt64) : IO (Bool × ByteArray) := do
  let buf := Sys.scratch maxRequest
  let p := Unsafe.addr buf
  let r ← Sys.syscall 0 fd (p + 24) maxRequest.toUInt64 0 0 0
  if Sys.isErr r then
    -- EAGAIN (11): nothing yet; EINTR (4): try again later
    return (Sys.errno r == 11 || Sys.errno r == 4, ByteArray.empty)
  if r == 0 then
    return (false, ByteArray.empty)
  return (true, ← Sys.setSize buf r)

/-- Sends what a non-blocking socket takes now of `out` from `off`: whether the connection is still
good, and how many bytes went (`MSG_NOSIGNAL`: a peer that hung up is an error, not SIGPIPE). -/
def sendNow (fd : UInt64) (out : ByteArray) (off : Nat) : IO (Bool × Nat) := do
  if off >= out.size then
    return (true, 0)
  let p := Unsafe.addr out
  let r ← Sys.syscall 44 fd (p + 24 + off.toUInt64) (out.size - off).toUInt64 0x4000 0 0
  if Sys.isErr r then
    return (Sys.errno r == 11 || Sys.errno r == 4, 0)
  return (true, r.toNat)

/-- The request headers are complete (`\r\n\r\n` or `\n\n`), or the request buffer is full. -/
def requestIn (req : ByteArray) : Bool := Id.run do
  let n := req.size
  if n >= maxRequest then
    return true
  for i in [0:n] do
    if i + 3 < n && req[i]! == 13 && req[i + 1]! == 10 && req[i + 2]! == 13 && req[i + 3]! == 10 then
      return true
    if i + 1 < n && req[i]! == 10 && req[i + 1]! == 10 then
      return true
  return false

def answer (sh : FShared) (cfg : FConfig) (req : ByteArray) : IO ByteArray := do
  let text := "text/plain; charset=utf-8"
  let path := Http.requestPath req
  if Http.isPath path "/summary.json" then
    return Http.response "200 OK" "application/json" 1 (← FDash.json sh cfg).toUTF8
  if Http.isPath path "/metrics" then
    return Http.response "200 OK" "text/plain; version=0.0.4; charset=utf-8" 1 (← FDash.prometheus sh).toUTF8
  if Http.isPath path "/" then
    return Http.response "200 OK" text 60 followIndex.toUTF8
  if path.size == 0 then
    return Http.response "400 Bad Request" text 0 "only GET is supported\n".toUTF8
  return Http.response "404 Not Found" text 0 "not found\n".toUTF8

def followHttpTile (sh : FShared) (cfg : FConfig) : IO Unit := do
  Sys.setNonBlocking sh.httpFd true
  let mut conns : Array HttpConn := #[]
  repeat
    if !(← supervisorAlive sh.metrics) then
      Sys.exit 0
    let now ← IO.monoMsNow
    let mut busy := false
    -- up to `maxConns` waiting connections per tick so a flood cannot starve serving or shutdown
    let mut accepted := 0
    while accepted < maxConns do
      let fd ← Sys.accept sh.httpFd
      if Sys.isErr fd then
        break
      accepted := accepted + 1
      -- (on macOS an accepted socket inherits O_NONBLOCK; on Linux it does not)
      Sys.setNonBlocking fd true
      busy := true
      if conns.size >= maxConns then
        -- the oldest gives way
        Sys.close conns[0]!.fd
        let mut rest : Array HttpConn := #[]
        for i in [1:conns.size] do
          rest := rest.push conns[i]!
        conns := rest
      conns := conns.push ⟨fd, ByteArray.empty, ByteArray.empty, 0, now⟩
    -- each connection: read its request, then send its response, as far as each goes now
    let mut still : Array HttpConn := #[]
    for c0 in conns do
      let mut c := c0
      let mut keep := true
      if c.out.size == 0 then
        let (more, b) ← readNow c.fd
        if b.size > 0 then
          busy := true
          c := { c with req := c.req ++ b }
        if requestIn c.req || (!more && c.req.size > 0) then
          c := { c with out := ← answer sh cfg c.req, since := now }
        else if !more || now - c.since > requestMs then
          keep := false
      if keep && c.out.size > 0 then
        let (ok, n) ← sendNow c.fd c.out c.sent
        if n > 0 then
          busy := true
        c := { c with sent := c.sent + n }
        if !ok || c.sent >= c.out.size || now - c.since > responseMs then
          keep := false
      if keep then
        still := still.push c
      else
        Sys.close c.fd
    conns := still
    if !busy then
      IO.sleep (if conns.size == 0 then 50 else 5)
