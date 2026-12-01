import Sys
import Net.Dns
import Net.Tls13
import Net.X509
import Net.RootCAs
import Net.Transport

/-!
# HTTPS GET, with keep-alive

What the checkpoint follower needs from `https://checkpoints.mainnet.sui.io`:
many `GET`s, one after another, over one TLS 1.3 connection (`Net/Tls13.lean`) with
full X.509 certificate chain, validity-window, hostname, and `CertificateVerify`
validation enabled by default (`Net/X509.lean`, `Net/RootCAs.lean`).

The first half of this file is pure: the request bytes, and a parser that
finds one whole HTTP/1.1 response at the front of a buffer (status, raw
header block, body framed by Content-Length, by chunked transfer coding, or
by the end of the connection; interim 1xx responses skipped) and says
whether the connection may be reused. `tests/https.lean` tests it. The
second half is the socket loop: a `Client` holds the TCP socket and the TLS
connection, `get` sends a request and reads until the parser has a whole
response, and reconnects once if a reused connection turns out to have been
closed by the server in the meantime.

Even over an authenticated TLS connection, nothing the server sends may
cost more than a bound: a body is at most `maxBody` bytes (refused as soon as
a declared length or chunk size says it would be larger), an attempt at a
request ends at its deadline however slowly the bytes come, and a parse of a
grown buffer resumes where the last one stopped, so the time spent parsing is
linear in the size of the response however it is cut up
(`tests/hostile/run.sh`).

Header values and bodies come from the network, so they stay `ByteArray`s
and are never turned into `String`s here.
-/

namespace Https

-- ------------------------------------------------------------------ parsing

/-- One response. `ok` is false when no response arrived (network, TLS or framing error, `err` says
which); `status` is then 0. -/
structure Response where
  ok : Bool
  err : String
  status : Nat
  /-- The header lines after the status line, each ending in CRLF. -/
  headers : ByteArray
  body : ByteArray
  /-- Whether the server lets the connection carry another request. -/
  keepAlive : Bool

def failed (why : String) : Response := ⟨false, why, 0, ByteArray.empty, ByteArray.empty, false⟩

/-- What a parse that found the buffer incomplete has already read, so that the next parse of the
same buffer, grown, starts where it stopped: without it, a body arriving in many small chunks would
cost time quadratic in its size. All offsets are into the buffer. -/
structure Resume where
  /-- Where the response being read starts (after the interim responses before it), and how many
  interim responses came before. -/
  start : Nat
  interims : Nat
  /-- The end of the buffer when its header block was last searched for its end (0: not yet). -/
  scanned : Nat
  /-- In a chunked body: where the size line of the first chunk not yet whole starts (0: not
  reached), and the data bytes in the chunks before it. -/
  chunkAt : Nat
  chunkData : Nat

/-- Nothing read yet. -/
def fresh : Resume := ⟨0, 0, 0, 0, 0⟩

/-- The outcome of looking for a response at the front of a buffer. `result`: 0 not complete yet
(`next` says how far the parse got), 1 complete (`used` bytes), 2 malformed (`err`). -/
structure Parsed where
  result : Nat
  used : Nat
  resp : Response
  next : Resume

def malformed (why : String) : Parsed := ⟨2, 0, failed why, fresh⟩

/-- The most a response body may hold, unless the client says otherwise: zui's bound on a checkpoint
blob (`max_blob`, 1 GiB, SUI-SPEC §5), which the bytes fetched must decompress to fit in. -/
def maxBodyDefault : Nat := 1073741824

/-- The longest header block, and the longest size line (with extensions) and trailer section of a
chunked body. -/
def maxHeader : Nat := 65536
def maxChunkLine : Nat := 4096
def maxTrailers : Nat := 65536

/-- How many bytes more than its body a response may take in the buffer: status line, headers,
interim responses, and the framing of a chunked body. -/
def maxFraming : Nat := 1048576

def tooLarge (maxBody : Nat) : Parsed := malformed s!"response body larger than {maxBody} bytes"

/-- The request for `path` on `host`. -/
def request (host path : String) : ByteArray :=
  (s!"GET {path} HTTP/1.1\r\nHost: {host}\r\nUser-Agent: lean-sui-client\r\nAccept: */*\r\n" ++
    "Accept-Encoding: identity\r\nConnection: keep-alive\r\n\r\n").toUTF8

@[inline] def lower (c : UInt8) : UInt8 := if c >= 65 && c <= 90 then c + 32 else c

/-- Whether `b[o, o + name.size)` equals `name` (lower case) ignoring ASCII case. -/
def matchesAt (b : ByteArray) (o : Nat) (name : ByteArray) : Bool := Id.run do
  if o + name.size > b.size then
    return false
  for i in [0:name.size] do
    if lower b[o + i]! != name[i]! then
      return false
  return true

/-- Whether `name` (lower case) occurs in `b[start, stop)`, ignoring ASCII case. -/
def containsIn (b : ByteArray) (start stop : Nat) (name : ByteArray) : Bool := Id.run do
  let mut i := start
  while i + name.size <= stop do
    if matchesAt b i name then
      return true
    i := i + 1
  return false

/-- Where the header block ends: the offset just past the first CRLF CRLF at or after `from`, or 0. -/
def headerEnd (b : ByteArray) (start : Nat) : Nat := Id.run do
  let mut i := start
  while i + 4 <= b.size do
    if b[i]! == 13 && b[i + 1]! == 10 && b[i + 2]! == 13 && b[i + 3]! == 10 then
      return i + 4
    i := i + 1
  return 0

/-- The end of the line that starts at `o` (the offset of its CR), or `stop`. -/
def lineEnd (b : ByteArray) (o stop : Nat) : Nat := Id.run do
  let mut i := o
  while i + 1 < stop && !(b[i]! == 13 && b[i + 1]! == 10) do
    i := i + 1
  return if i + 1 < stop then i else stop

def isSpace (c : UInt8) : Bool := c == 32 || c == 9

/-- The decimal number in `b[o, stop)` after optional blanks; `none` if there are no digits, other
characters follow, or it has more than 18 digits. -/
def decimal (b : ByteArray) (o stop : Nat) : Option Nat := Id.run do
  let mut i := o
  while i < stop && isSpace b[i]! do
    i := i + 1
  let mut v := 0
  let mut digits := 0
  while i < stop && b[i]! >= 48 && b[i]! <= 57 do
    if digits == 18 then
      return none
    v := v * 10 + (b[i]! - 48).toNat
    digits := digits + 1
    i := i + 1
  while i < stop && isSpace b[i]! do
    i := i + 1
  if digits == 0 || i != stop then
    return none
  return some v

def hexDigit (c : UInt8) : Nat :=
  if c >= 48 && c <= 57 then (c - 48).toNat
  else if c >= 97 && c <= 102 then (c - 87).toNat
  else if c >= 65 && c <= 70 then (c - 55).toNat
  else 16

/-- What the headers say about the body and the connection. -/
structure Framing where
  contentLength : Option Nat
  chunked : Bool
  close : Bool
  keepAlive : Bool
  bad : Bool

/-- Reads the headers in `b[start, stop)` (the lines after the status line). -/
def framing (b : ByteArray) (start stop : Nat) : Framing := Id.run do
  let mut f : Framing := ⟨none, false, false, false, false⟩
  let mut o := start
  while o < stop do
    let e := lineEnd b o stop
    if e == o then
      break
    -- "name: value"
    let mut colon := o
    while colon < e && b[colon]! != 58 do
      colon := colon + 1
    if colon < e then
      if colon - o == 14 && matchesAt b o "content-length".toUTF8 then
        match decimal b (colon + 1) e with
        | some n =>
          match f.contentLength with
          | some m => if m != n then f := { f with bad := true }
          | none => f := { f with contentLength := some n }
        | none => f := { f with bad := true }
      else if colon - o == 17 && matchesAt b o "transfer-encoding".toUTF8 then
        if containsIn b (colon + 1) e "chunked".toUTF8 then
          f := { f with chunked := true }
        else
          f := { f with bad := true }
      else if colon - o == 10 && matchesAt b o "connection".toUTF8 then
        if containsIn b (colon + 1) e "close".toUTF8 then
          f := { f with close := true }
        if containsIn b (colon + 1) e "keep-alive".toUTF8 then
          f := { f with keepAlive := true }
    o := e + 2
  return f

/-- A chunked body starting at `start`: where it ends (after the trailers) and its decoded bytes.
`result` as in `Parsed`. The chunk headers are walked first, from where the parse `r` stopped, and the
data copied only once all of it has arrived. Refused: data beyond `maxBody` bytes (as soon as a size
line says so), a size line longer than `maxChunkLine`, trailers longer than `maxTrailers`. -/
def dechunk (b : ByteArray) (start maxBody : Nat) (r : Resume) : Parsed := Id.run do
  let resumed := r.chunkAt >= start
  let mut o := if resumed then r.chunkAt else start
  let mut total := if resumed then r.chunkData else 0
  let mut done := false
  -- pass 1: find the end
  while !done do
    let e := lineEnd b o b.size
    if e - o > maxChunkLine then
      return malformed "chunk size line too long"
    if e == b.size then
      return ⟨0, 0, failed "incomplete", ⟨0, 0, 0, o, total⟩⟩
    let mut size := 0
    let mut i := o
    let mut digits := 0
    while i < e && hexDigit b[i]! < 16 do
      if digits == 15 then
        return malformed "chunk size too large"
      size := size * 16 + hexDigit b[i]!
      digits := digits + 1
      i := i + 1
    if digits == 0 then
      return malformed "bad chunk size"
    if size > maxBody - total then
      return tooLarge maxBody
    if size == 0 then
      -- trailers, then an empty line
      let mut t := e + 2
      let mut more := true
      while more do
        let te := lineEnd b t b.size
        if te + 2 - (e + 2) > maxTrailers then
          return malformed "trailers too long"
        if te == b.size then
          return ⟨0, 0, failed "incomplete", ⟨0, 0, 0, o, total⟩⟩
        more := te != t
        t := te + 2
      o := t
      done := true
    else
      let dataEnd := e + 2 + size
      if dataEnd + 2 > b.size then
        return ⟨0, 0, failed "incomplete", ⟨0, 0, 0, o, total⟩⟩
      if b[dataEnd]! != 13 || b[dataEnd + 1]! != 10 then
        return malformed "chunk not followed by CRLF"
      total := total + size
      o := dataEnd + 2
  -- pass 2: copy the data
  let mut body := ByteArray.emptyWithCapacity total
  let mut p := start
  while body.size < total do
    let e := lineEnd b p b.size
    let mut size := 0
    let mut i := p
    while i < e && hexDigit b[i]! < 16 do
      size := size * 16 + hexDigit b[i]!
      i := i + 1
    body := b.copySlice (e + 2) body body.size size
    p := e + 2 + size + 2
  return ⟨1, o, ⟨true, "", 0, ByteArray.empty, body, false⟩, fresh⟩

/-- Looks for one whole response at the front of `b`, picking up where the parse `r` of a prefix of
`b` stopped (`fresh`: from the start). `eof`: the server has closed the connection, so a body without
a length ends where `b` does. `isHead`: the request was a HEAD (no body follows). A body longer than
`maxBody` bytes, by its declared length, its chunk sizes or the bytes that arrived, is refused, as is
a response taking more than `maxBody + maxFraming` bytes of `b` before it is whole. -/
def parseFrom (b : ByteArray) (eof isHead : Bool) (maxBody : Nat) (r : Resume) : Parsed := Id.run do
  let mut start := r.start
  -- interim responses (100 Continue, 103 Early Hints) come first and are skipped
  for k in [r.interims:8] do
    -- the header block's end is searched for only in bytes that arrived since the last search
    let scanFrom := if start == r.start && r.scanned >= start + 3 then r.scanned - 3 else start
    let hend := headerEnd b scanFrom
    if hend == 0 then
      if b.size - start > maxHeader then
        return malformed "header block too long"
      return if eof then malformed "connection closed before the response" else ⟨0, 0, failed "incomplete", ⟨start, k, b.size, 0, 0⟩⟩
    -- status line: HTTP/1.x SSS ...
    let sl := lineEnd b start hend
    if sl < start + 12 || !matchesAt b start "http/1.".toUTF8 || b[start + 8]! != 32 then
      return malformed "bad status line"
    let minor := b[start + 7]!
    let status := match decimal b (start + 9) (start + 12) with
      | some s => s
      | none => 0
    if status < 100 || status > 999 || (sl > start + 12 && b[start + 12]! != 32) then
      return malformed "bad status code"
    if status < 200 then
      start := hend
      continue
    let f := framing b (sl + 2) hend
    if f.bad then
      return malformed "bad Content-Length or Transfer-Encoding"
    let keep := !f.close && (minor == 49 || f.keepAlive)
    if isHead || status == 204 || status == 304 then
      return ⟨1, hend, ⟨true, "", status, b.extract (sl + 2) (hend - 2), ByteArray.empty, keep⟩, fresh⟩
    -- incomplete: the next parse finds this header block's end at once
    let wait : Parsed := ⟨0, 0, failed "incomplete", ⟨start, k, hend - 1, 0, 0⟩⟩
    if f.chunked then
      let c := dechunk b hend maxBody (if r.start == start then r else fresh)
      if c.result == 0 then
        if eof then
          return malformed "connection closed inside a chunked body"
        if b.size - start > maxBody + maxFraming then
          return malformed s!"response larger than {maxBody + maxFraming} bytes before its end"
        return ⟨0, 0, failed "incomplete", ⟨start, k, hend - 1, c.next.chunkAt, c.next.chunkData⟩⟩
      if c.result != 1 then
        return c
      return ⟨1, c.used, ⟨true, "", status, b.extract (sl + 2) (hend - 2), c.resp.body, keep⟩, fresh⟩
    match f.contentLength with
    | some n =>
      if n > maxBody then
        return tooLarge maxBody
      if b.size - hend < n then
        return if eof then malformed "connection closed inside the body" else wait
      return ⟨1, hend + n, ⟨true, "", status, b.extract (sl + 2) (hend - 2), b.extract hend (hend + n), keep⟩, fresh⟩
    | none =>
      -- no length: the body runs to the end of the connection
      if b.size - hend > maxBody then
        return tooLarge maxBody
      if !eof then
        return wait
      return ⟨1, b.size, ⟨true, "", status, b.extract (sl + 2) (hend - 2), b.extract hend b.size, false⟩, fresh⟩
  return malformed "too many interim responses"

/-- `parseFrom` from the start, with the default bound on the body. -/
def parse (b : ByteArray) (eof isHead : Bool) : Parsed := parseFrom b eof isHead maxBodyDefault fresh

/-- The value of header `name` (any case) in a response, without surrounding blanks; empty if absent. -/
def header (r : Response) (name : String) : ByteArray := Id.run do
  let h := r.headers
  let want := name.toUTF8
  let mut key := ByteArray.emptyWithCapacity want.size
  for c in want do
    key := key.push (lower c)
  let mut o := 0
  while o < h.size do
    let e := lineEnd h o h.size
    if matchesAt h o key && o + key.size < e && h[o + key.size]! == 58 then
      let mut s := o + key.size + 1
      while s < e && isSpace h[s]! do
        s := s + 1
      let mut t := e
      while t > s && isSpace h[t - 1]! do
        t := t - 1
      return h.extract s t
    o := e + 2
  return ByteArray.empty

-- ------------------------------------------------------------- the socket

/-- A connection to one host, reused across requests while the server allows it. -/
structure Client where
  host : String
  port : UInt16
  /-- The resolved address (0 until the first connection). -/
  ip : UInt32
  fd : UInt64
  tcp : Net.Transport.TcpTransport
  connected : Bool
  tls : Tls13.Conn
  /-- Decrypted bytes received but not yet part of a response. -/
  buf : ByteArray
  /-- Requests answered on the current connection. -/
  served : Nat
  /-- How long a read or write may block, in milliseconds. -/
  timeoutMs : UInt64
  /-- How long one attempt at a request may take in all (connecting, the TLS handshake, the request
  and the whole response), in milliseconds: zui's `timeout_ms` (`zui:src/node/http.zig:53-55`). -/
  deadlineMs : Nat
  /-- The longest body accepted (`maxBodyDefault`). -/
  maxBody : Nat
  /-- Whether X.509 chain + CertificateVerify validation is enabled (true by default). -/
  verifyCert : Bool
  /-- Cached trusted root CA certificates (loaded on first connect when empty). -/
  roots : Array X509.X509Cert

/-- A client for `host` on port 443 with full X.509 validation enabled; it connects on the first request. -/
def Client.create (host : String) : Client :=
  ⟨host, 443, 0, 0, Net.Transport.TcpTransport.empty, false, Tls13.idle, ByteArray.empty, 0, 15000, 15000,
   maxBodyDefault, true, #[]⟩

/-- When an attempt starting now must be over, on the `IO.monoMsNow` clock. -/
def Client.deadline (c : Client) : IO Nat := do
  return (← IO.monoMsNow) + c.deadlineMs

/-- Sends what the TLS connection has queued. -/
def flush (fd : UInt64) (tls : Tls13.Conn) : IO (Bool × Tls13.Conn) := do
  let (o, tls) := Tls13.takeOut tls
  if o.size == 0 then
    return (true, tls)
  let ok ← Sys.sendAll fd o
  return (ok, tls)

/-- Waits for bytes from the socket, at most `timeoutMs` and never past `deadline`: what arrived
(empty when the peer closed the connection), or why nothing did. A read that fails or times out is
an error, never the end of the connection, which would end a body without a length. -/
def receive (fd : UInt64) (timeoutMs : UInt64) (deadline : Nat) : IO (ByteArray × String) := do
  let now ← IO.monoMsNow
  if now >= deadline then
    return (ByteArray.empty, "timed out")
  let left := (deadline - now).toUInt64
  Sys.setTimeout fd 20 (if left < timeoutMs then left else timeoutMs)
  let buf := Sys.scratch 65536
  let r ← Sys.syscall 0 fd (Unsafe.addr buf + 24) 65536 0 0 0
  if Sys.isErr r then
    let late ← IO.monoMsNow
    if late >= deadline then
      return (ByteArray.empty, "timed out")
    return (ByteArray.empty, s!"read failed (errno {Sys.errno r}): nothing for {timeoutMs} ms or an error")
  let data ← Sys.setSize buf r
  return (data, "")

/-- Sends what the TLS connection has queued over a `TcpTransport` (`io_uring` or socket). -/
def flushTcp (tcp : Net.Transport.TcpTransport) (tls : Tls13.Conn) :
    IO (Bool × Net.Transport.TcpTransport × Tls13.Conn) := do
  let (o, tls) := Tls13.takeOut tls
  if o.size == 0 then
    return (true, tcp, tls)
  let (ok, tcp1) ← tcp.send o
  return (ok, tcp1, tls)

/-- Waits for bytes from `tcp` (`io_uring` / `kqueue` / socket), at most `timeoutMs` and never past
`deadline`. -/
def receiveTcp (tcp : Net.Transport.TcpTransport) (timeoutMs : UInt64) (deadline : Nat) :
    IO (ByteArray × String × Net.Transport.TcpTransport) := do
  let now ← IO.monoMsNow
  if now >= deadline then
    return (ByteArray.empty, "timed out", tcp)
  let left := (deadline - now).toUInt64
  let waitMs := if left < timeoutMs then left else timeoutMs
  let (data, err, tcp1) ← tcp.recv 65536 waitMs
  if err != "" then
    let late ← IO.monoMsNow
    if late >= deadline then
      return (ByteArray.empty, "timed out", tcp1)
    return (ByteArray.empty, s!"{err}: nothing for {timeoutMs} ms or an error", tcp1)
  return (data, "", tcp1)

/-- Closes the socket (after a close_notify if the connection got that far). -/
def disconnect (c : Client) : IO Client := do
  if c.connected then
    let (_, tcp1, _) ← flushTcp c.tcp (Tls13.close c.tls)
    tcp1.close
  return { c with fd := 0, tcp := Net.Transport.TcpTransport.empty, connected := false, buf := ByteArray.empty, served := 0 }

/-- Opens the TCP connection and runs the TLS handshake, by `deadline`. On failure, the error and
the client, not connected. -/
def connectBy (c0 : Client) (deadline : Nat) : IO (String × Client) := do
  let mut c := c0
  if c.ip == 0 then
    let ip ← Dns.resolve c.host
    if ip == 0 then
      return (s!"cannot resolve {c.host}", c)
    c := { c with ip := ip }
  let fd ← Sys.tcpSocket
  if Sys.isErr fd then
    return ("socket failed", c)
  Sys.setTimeout fd 20 c.timeoutMs
  Sys.setTimeout fd 21 c.timeoutMs
  let r ← Sys.connect fd c.ip c.port
  if Sys.isErr r then
    Sys.close fd
    return (s!"connect to {Ip.toString c.ip}:{c.port} failed (errno {Sys.errno r})", { c with ip := 0 })
  let mut tcp ← Net.Transport.openTcp fd c.timeoutMs
  let random ← IO.getRandomBytes 32
  let sid ← IO.getRandomBytes 32
  let priv ← IO.getRandomBytes 32
  let mut roots := c.roots
  if c.verifyCert && roots.isEmpty then
    roots ← RootCAs.loadSystemRoots
    c := { c with roots := roots }
  let nowSec ← if c.verifyCert then Sys.clockSec else pure 0
  let mut tls := Tls13.startWithConfig c.host random sid priv roots nowSec c.verifyCert
  let mut why := ""
  repeat
    let (ok, tcp1, t) ← flushTcp tcp tls
    tcp := tcp1
    tls := t
    if !ok then
      why := "send failed during the TLS handshake"
      break
    if tls.state == Tls13.stConnected then
      break
    if tls.state == Tls13.stFailed then
      why := s!"TLS: {tls.err}"
      break
    if tls.state == Tls13.stClosed then
      why := "the server closed the connection during the TLS handshake"
      break
    let (data, err, tcp2) ← receiveTcp tcp c.timeoutMs deadline
    tcp := tcp2
    if err == "timed out" then
      why := s!"no TLS handshake within {c.deadlineMs} ms"
      break
    if err != "" then
      why := err
      break
    if data.size == 0 then
      why := "the connection ended during the TLS handshake"
      break
    tls := Tls13.feed tls data
  if why != "" then
    tcp.close
    return (why, c)
  return ("", { c with fd := fd, tcp := tcp, connected := true, tls := tls, buf := ByteArray.empty, served := 0 })

/-- `connectBy` with a deadline of its own. -/
def connect (c : Client) : IO (String × Client) := do
  connectBy c (← c.deadline)

/-- Sends the request `req` on the open connection and reads its response, by `deadline`. The bytes
buffered never exceed what one response may take (`parseFrom`) and one read, and each byte is
looked at by the parser a bounded number of times however the response is cut into reads. -/
def exchangeBy (c : Client) (req : ByteArray) (deadline : Nat) : IO (Response × Client) := do
  let (ok, tcp0, t) ← flushTcp c.tcp (Tls13.write c.tls req)
  let mut tcp := tcp0
  let mut tls := t
  if !ok then
    let c2 ← disconnect { c with tcp := tcp, tls := tls }
    return (failed "send failed", c2)
  let mut buf := c.buf
  let mut eof := false
  let mut r := fresh
  repeat
    let p := parseFrom buf eof false c.maxBody r
    r := p.next
    if p.result == 1 then
      let c1 := { c with tcp := tcp, tls := tls, buf := buf.extract p.used buf.size, served := c.served + 1 }
      if p.resp.keepAlive && !eof && tls.state == Tls13.stConnected then
        return (p.resp, c1)
      let c2 ← disconnect c1
      return (p.resp, c2)
    if p.result == 2 || eof then
      let c2 ← disconnect { c with tcp := tcp, tls := tls }
      return (failed (if p.result == 2 then p.resp.err else "the connection ended before the response did"), c2)
    let (data, err, tcp1) ← receiveTcp tcp c.timeoutMs deadline
    tcp := tcp1
    if err != "" then
      let c2 ← disconnect { c with tcp := tcp, tls := tls }
      return (failed (if err == "timed out" then s!"no whole response within {c.deadlineMs} ms" else err), c2)
    if data.size == 0 then
      eof := true
    else
      tls := Tls13.feed tls data
      let (ok, tcp2, t) ← flushTcp tcp tls
      tcp := tcp2
      let (app, t) := Tls13.takeApp t
      tls := t
      buf := buf ++ app
      if tls.state == Tls13.stFailed then
        let c2 ← disconnect { c with tcp := tcp, tls := tls }
        return (failed s!"TLS: {tls.err}", c2)
      if tls.state == Tls13.stClosed || !ok then
        eof := true
  return (failed "unreachable", c)

/-- Sends one request for `path` on the open connection and reads its response. -/
def exchange (c : Client) (path : String) : IO (Response × Client) := do
  exchangeBy c (request c.host path) (← c.deadline)

/-- `GET path` (which starts with `/`): the response, and the client to use for the next request. A
connection the server closed while idle is replaced once, transparently. Each attempt has
`deadlineMs`. -/
def get (c0 : Client) (path : String) : IO (Response × Client) := do
  let mut c := c0
  for _ in [0:2] do
    let deadline ← c.deadline
    let reused := c.connected
    if !c.connected then
      let (why, c1) ← connectBy c deadline
      c := c1
      if why != "" then
        return (failed why, c)
    let (r, c1) ← exchangeBy c (request c.host path) deadline
    c := c1
    if r.ok || !reused then
      return (r, c)
    c ← disconnect c
  return (failed "unreachable", c)

/-- One request on a fresh connection, closed afterwards. -/
def fetch (host path : String) : IO Response := do
  let (r, c) ← get (Client.create host) path
  let _ ← disconnect c
  return r

end Https
