import Sys
import Args
import Source
import Sui.Follow
import Sui.Store
import Sui.RpcProto
import Sui.RpcServer
import Net.Http2

/-!
# `leansui serve`: Production Sui JSON-RPC + gRPC v2 Server

Serves both Sui JSON-RPC 2.0 (`POST /`) and Sui gRPC v2 (`POST /sui.rpc.v2.*`) over a
single TCP listener supporting:
- HTTP/1.1 keep-alive & chunked transfer encoding
- HTTP/2 cleartext (h2c, RFC 7540) with full HPACK + Huffman decoding and stream multiplexing
- gRPC (`application/grpc`) and browser gRPC-Web (`application/grpc-web+proto`,
  `application/grpc-web-text+proto`) with full CORS preflight & response headers
- Live `SubscriptionService/SubscribeCheckpoints` server-streaming (over both h2c DATA
  frames and HTTP/1.1 gRPC-Web chunked frames) as new checkpoints arrive via `--dir` / `--follow`
  or external appends to `--store`.
-/

namespace RunServe

open Net.Http2
open Sui.RpcProto
open Sui.RpcServer

def serveUsage : String :=
  "leansui serve — Sui JSON-RPC + gRPC v2 server (HTTP/1.1, HTTP/2 h2c, gRPC-Web)\n" ++
  "\n" ++
  "usage:\n" ++
  "  leansui serve --store DIR [options]\n" ++
  "\n" ++
  "options:\n" ++
  "  --store DIR            persistent leansui state store directory (required)\n" ++
  "  --listen [IP:]PORT     listen address (default: 127.0.0.1:9000)\n" ++
  "  --chain-id ID          chain identifier (default: 35834a8a)\n" ++
  "  --dir DIR              watch directory of .chk / .binpb.zst checkpoints and ingest live\n" ++
  "  --follow               continuously poll --dir / --store for newly arriving checkpoints\n" ++
  "  --from SEQ             starting checkpoint sequence number for --dir ingestion\n" ++
  "  --poll-ms N            live poll interval in milliseconds (default: 50)\n" ++
  "  --help, -h             show this help\n"

-- ============================================================================
-- Non-Blocking Socket I/O Helpers
-- ============================================================================

private def readChunkMax : Nat := 65536
private def maxBodyBytes : Nat := 16 * 1024 * 1024
private def maxConns : Nat := 128
private def idleTimeoutMs : Nat := 60000

/-- Non-blocking socket read: returns `(stillOpen, bytes)`. -/
private def readNow (fd : UInt64) : IO (Bool × ByteArray) := do
  let buf := Sys.scratch readChunkMax
  let p := Unsafe.addr buf
  let r ← Sys.syscall 0 fd (p + 24) readChunkMax.toUInt64 0 0 0
  if Sys.isErr r then
    let e := Sys.errno r
    return (e == 11 || e == 4, ByteArray.empty)
  if r == 0 then
    return (false, ByteArray.empty)
  return (true, ← Sys.setSize buf r)

/-- Non-blocking socket send (`MSG_NOSIGNAL`): returns `(stillOpen, bytesSent)`. -/
private def sendNow (fd : UInt64) (out : ByteArray) (off : Nat) : IO (Bool × Nat) := do
  if off >= out.size then
    return (true, 0)
  let p := Unsafe.addr out
  let r ← Sys.syscall 44 fd (p + 24 + off.toUInt64) (out.size - off).toUInt64 0x4000 0 0
  if Sys.isErr r then
    let e := Sys.errno r
    return (e == 11 || e == 4, 0)
  return (true, r.toNat)

-- ============================================================================
-- Per-Connection State (HTTP/1.1 + HTTP/2 h2c + Live Streaming)
-- ============================================================================

structure H2Sub where
  streamId : UInt32
  mask : Mask
  deriving Inhabited

structure ServeConn where
  fd : UInt64
  /-- `0` = auto-detecting, `1` = HTTP/1.1, `2` = HTTP/2 h2c -/
  proto : Nat
  inBuf : ByteArray
  outBuf : ByteArray
  sent : Nat
  closeAfterSend : Bool
  sentContinue : Bool
  h2 : H2Conn
  h2Subs : Array H2Sub
  h1SubActive : Bool
  h1SubText : Bool
  h1SubMask : Mask
  lastActiveMs : Nat
  deriving Inhabited

private def newConn (fd : UInt64) (now : Nat) : ServeConn :=
  ⟨fd, 0, ByteArray.empty, ByteArray.empty, 0, false, false, H2Conn.init, #[], false, false, Mask.all, now⟩

private def removeH2Subs (subs : Array H2Sub) (cancelled : Array UInt32) : Array H2Sub := Id.run do
  if cancelled.size == 0 then return subs
  let mut out : Array H2Sub := Array.emptyWithCapacity subs.size
  for i in [0:subs.size] do
    let s := subs[i]!
    let mut drop := false
    for j in [0:cancelled.size] do
      if cancelled[j]! == s.streamId then drop := true; break
    if !drop then out := out.push s
  return out

private def indexPage (srv : RpcServer) : ByteArray :=
  (s!"leansui serve ({srv.serverName})\n" ++
   s!"chain_id          {srv.chainIdHex} ({srv.chainIdB58})\n" ++
   s!"latest_checkpoint {srv.latestSeq}\n" ++
   s!"epoch             {srv.latestEpoch}\n" ++
   s!"live_objects      {Sui.Store.liveCount srv.store}\n" ++
   "endpoints:\n" ++
   "  POST /                                       Sui JSON-RPC 2.0\n" ++
   "  POST /sui.rpc.v2.LedgerService/*             Sui gRPC v2 / gRPC-Web\n" ++
   "  POST /sui.rpc.v2.StateService/*              Sui gRPC v2 / gRPC-Web\n" ++
   "  POST /sui.rpc.v2.TransactionExecutionService/SimulateTransaction\n" ++
   "  POST /sui.rpc.v2.SubscriptionService/SubscribeCheckpoints\n" ++
   "  GET  /health                                 liveness probe\n").toUTF8

private def hasExpectContinue (buf : ByteArray) : Bool := Id.run do
  match findSubBytes buf 0 "\r\n\r\n".toUTF8 with
  | none => return false
  | some headEnd =>
    let low := toLowerAscii (buf.extract 0 headEnd)
    return (findSubBytes low 0 "expect: 100-continue".toUTF8).isSome

-- ============================================================================
-- HTTP/1.1 Request Dispatch (JSON-RPC + gRPC-Web + CORS + Health)
-- ============================================================================

private def handleHttp1Request (srv : RpcServer) (c0 : ServeConn) (req : HttpRequest) : IO ServeConn := do
  let mut c := c0
  let keep := http1KeepAlive req
  let baseHdrs := concatHeaders (suiHeaders srv) corsHeaders

  if req.method == "OPTIONS" then
    let resp := buildHttp1Response "200 OK" baseHdrs ByteArray.empty keep
    c := { c with outBuf := c.outBuf ++ resp, closeAfterSend := !keep }
    return c

  if req.pathOnly == "/health" then
    if req.method == "GET" || req.method == "HEAD" then
      let nowMs ← Sys.nowMs
      let ok := checkServerHealth srv nowMs req.query
      let status := if ok then "200 OK" else "503 Service Unavailable"
      let body := if req.method == "HEAD" then ByteArray.empty else (if ok then "up".toUTF8 else "unhealthy".toUTF8)
      let hdrs := concatHeaders #[⟨"content-type", "text/plain; charset=utf-8"⟩] baseHdrs
      let resp := buildHttp1Response status hdrs body keep
      c := { c with outBuf := c.outBuf ++ resp, closeAfterSend := !keep }
      return c
    else
      let hdrs := concatHeaders #[⟨"allow", "GET, HEAD"⟩] baseHdrs
      let resp := buildHttp1Response "405 Method Not Allowed" hdrs ByteArray.empty keep
      c := { c with outBuf := c.outBuf ++ resp, closeAfterSend := !keep }
      return c

  if req.method == "GET" && req.pathOnly == "/" then
    let hdrs := concatHeaders #[⟨"content-type", "text/plain; charset=utf-8"⟩] baseHdrs
    let resp := buildHttp1Response "200 OK" hdrs (indexPage srv) keep
    c := { c with outBuf := c.outBuf ++ resp, closeAfterSend := !keep }
    return c

  -- Sui gRPC v2 / gRPC-Web over HTTP/1.1
  if isKnownGrpcService req.pathOnly then
    if req.method != "POST" then
      let resp := buildHttp1Response "405 Method Not Allowed" baseHdrs ByteArray.empty keep
      return { c with outBuf := c.outBuf ++ resp, closeAfterSend := !keep }
    let ct := match headerOf req.headers "content-type" with | some v => v | none => ""
    let accept := match headerOf req.headers "accept" with | some v => v | none => ""
    let ctKind := classifyGrpcContentType ct
    let isTextReq := ctKind == 3
    let isTextResp := wantsGrpcWebText accept ctKind
    let respCt := if isTextResp then "application/grpc-web-text+proto" else "application/grpc-web+proto"
    let dec := grpcWebDecodeRequest req.body isTextReq
    if !dec.ok then
      let body := grpcWebEncodeResponse #[] grpcStatusInternal dec.err isTextResp
      let hdrs := concatHeaders #[
        ⟨"content-type", respCt⟩,
        ⟨"grpc-status", toString grpcStatusInternal⟩,
        ⟨"grpc-message", percentEncode dec.err⟩
      ] baseHdrs
      let resp := buildHttp1Response "200 OK" hdrs body keep
      return { c with outBuf := c.outBuf ++ resp, closeAfterSend := !keep }
    let outcome ← handleGrpc srv req.pathOnly dec.payload
    if outcome.isSubscribeCheckpoints then
      -- Live server-streaming over HTTP/1.1 chunked gRPC-Web
      let hdrs := concatHeaders #[⟨"content-type", respCt⟩] baseHdrs
      let head := buildHttp1ChunkedHead "200 OK" hdrs keep
      return { c with
        outBuf := c.outBuf ++ head,
        h1SubActive := true,
        h1SubText := isTextResp,
        h1SubMask := outcome.subscribeMask,
        closeAfterSend := false
      }
    else
      let msgs := if outcome.status == 0 then #[outcome.payload] else #[]
      let body := grpcWebEncodeResponse msgs outcome.status outcome.message isTextResp
      let mut hdrs := concatHeaders #[⟨"content-type", respCt⟩] baseHdrs
      if outcome.status != 0 then
        hdrs := hdrs.push ⟨"grpc-status", toString outcome.status⟩
        if outcome.message != "" then
          hdrs := hdrs.push ⟨"grpc-message", percentEncode outcome.message⟩
      let resp := buildHttp1Response "200 OK" hdrs body keep
      return { c with outBuf := c.outBuf ++ resp, closeAfterSend := !keep }

  -- Sui JSON-RPC 2.0 (`POST /`)
  if req.method == "POST" && req.pathOnly == "/" then
    let body ← handleJsonRpc srv req.body
    let hdrs := concatHeaders #[⟨"content-type", "application/json"⟩] baseHdrs
    let resp := buildHttp1Response "200 OK" hdrs body keep
    return { c with outBuf := c.outBuf ++ resp, closeAfterSend := !keep }

  let hdrs := concatHeaders #[⟨"content-type", "text/plain; charset=utf-8"⟩] baseHdrs
  let resp := buildHttp1Response "404 Not Found" hdrs "not found\n".toUTF8 keep
  return { c with outBuf := c.outBuf ++ resp, closeAfterSend := !keep }

-- ============================================================================
-- HTTP/2 h2c Request Dispatch (gRPC + JSON-RPC + Health + Streaming)
-- ============================================================================

private def handleH2ReadyRequests (srv : RpcServer) (c0 : ServeConn)
    (ready : Array H2ReadyRequest) : IO ServeConn := do
  let mut h2 := c0.h2
  let mut subs := c0.h2Subs
  let sHdrs := suiHeaders srv
  let sCors := concatHeaders sHdrs corsHeaders
  for i in [0:ready.size] do
    let req := ready[i]!
    if req.method == "OPTIONS" then
      h2 := h2.sendHttpResponse req.streamId "200" sCors ByteArray.empty
    else if req.pathOnly == "/health" then
      let nowMs ← Sys.nowMs
      let ok := checkServerHealth srv nowMs req.query
      let code := if ok then "200" else "503"
      let body := if req.method == "HEAD" then ByteArray.empty else (if ok then "up".toUTF8 else "unhealthy".toUTF8)
      let hdrs := concatHeaders #[⟨"content-type", "text/plain; charset=utf-8"⟩] sCors
      h2 := h2.sendHttpResponse req.streamId code hdrs body
    else if isKnownGrpcService req.pathOnly then
      let dec := grpcDecodeMessage req.body
      if !dec.ok then
        h2 := h2.sendGrpcResponse req.streamId sHdrs #[] grpcStatusInternal dec.err
      else
        let outcome ← handleGrpc srv req.pathOnly dec.payload
        if outcome.isSubscribeCheckpoints then
          h2 := h2.startGrpcStream req.streamId sHdrs
          subs := subs.push ⟨req.streamId, outcome.subscribeMask⟩
        else if outcome.status == 0 then
          h2 := h2.sendGrpcResponse req.streamId sHdrs #[outcome.payload] 0 ""
        else
          h2 := h2.sendGrpcResponse req.streamId sHdrs #[] outcome.status outcome.message
    else if req.method == "POST" && req.pathOnly == "/" then
      let body ← handleJsonRpc srv req.body
      let hdrs := concatHeaders #[⟨"content-type", "application/json"⟩] sCors
      h2 := h2.sendHttpResponse req.streamId "200" hdrs body
    else
      let hdrs := concatHeaders #[⟨"content-type", "text/plain; charset=utf-8"⟩] corsHeaders
      h2 := h2.sendHttpResponse req.streamId "404" hdrs "not found\n".toUTF8
  let (outBytes, h2Clean) := h2.takeOutput
  return { c0 with
    h2 := h2Clean,
    h2Subs := subs,
    outBuf := c0.outBuf ++ outBytes,
    closeAfterSend := c0.closeAfterSend || h2Clean.closed
  }

-- ============================================================================
-- Live Checkpoint Ingestion & Broadcast to SubscribeCheckpoints Streams
-- ============================================================================

/-- Tries to read checkpoint `seq` from directory `dir` (`.binpb.zst` or `.chk`), decoding it to a
`.chk` blob (`0x01 ++ BCS`). Returns `none` if no file for `seq` exists yet. -/
private def tryLoadDirCheckpoint (dir : String) (seq : UInt64) : IO (Option ByteArray) := do
  for k in [0:4] do
    let path := Src.dirCandidate dir seq k
    match (← Src.readWhole path) with
    | none => pure ()
    | some raw =>
      if raw.size == 0 then pure ()
      else if k < 2 then
        let o ← Follow.openRaw seq raw true
        if o.verdict == Follow.vOk then
          return some o.blob
      else
        if raw[0]! == 1 then
          return some raw
  return none

/-- Pushes checkpoint `seq` to every active `SubscribeCheckpoints` stream (HTTP/2 and HTTP/1.1). -/
private def broadcastCheckpoint (srv : RpcServer) (conns0 : Array ServeConn) (seq : UInt64) : IO (Array ServeConn) := do
  let mut conns := conns0
  for i in [0:conns.size] do
    let mut c := conns[i]!
    if c.proto == 1 && c.h1SubActive then
      match (← renderSubscribeCheckpoint srv seq c.h1SubMask) with
      | some msg =>
        let frame := grpcWebEncodeOneFrame (grpcEncodeMessage msg) c.h1SubText
        c := { c with outBuf := c.outBuf ++ http1Chunk frame }
        conns := conns.set! i c
      | none => pure ()
    else if c.proto == 2 && c.h2Subs.size > 0 then
      let mut h2 := c.h2
      for j in [0:c.h2Subs.size] do
        let sub := c.h2Subs[j]!
        match (← renderSubscribeCheckpoint srv seq sub.mask) with
        | some msg =>
          h2 := h2.pushGrpcStreamMsg sub.streamId msg
        | none => pure ()
      let (outBytes, h2Clean) := h2.takeOutput
      c := { c with h2 := h2Clean, outBuf := c.outBuf ++ outBytes }
      conns := conns.set! i c
  return conns

-- ============================================================================
-- Main Server Loop & CLI Entrypoint
-- ============================================================================

private def formatIpPort (ip : UInt32) (port : UInt16) : String :=
  let a := (ip >>> 24) &&& 0xff
  let b := (ip >>> 16) &&& 0xff
  let c := (ip >>> 8) &&& 0xff
  let d := ip &&& 0xff
  s!"{a}.{b}.{c}.{d}:{port}"

def serveMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut storeDir := ""
  let mut listenArg := "127.0.0.1:9000"
  let mut chainIdArg := "35834a8a"
  let mut watchDir := ""
  let mut doFollow := false
  let mut hasFrom := false
  let mut fromSeq : UInt64 := 0
  let mut pollMs : Nat := 50
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print serveUsage
      return
    else if k == "--follow" then
      doFollow := true
      i := i + 1
    else
      if i + 1 >= argc then
        IO.eprint serveUsage
        Sys.exit 2
      let v ← Sys.arg (i + 1)
      if k == "--store" then
        storeDir := v
      else if k == "--listen" then
        listenArg := v
      else if k == "--chain-id" then
        chainIdArg := v
      else if k == "--dir" then
        watchDir := v
      else if k == "--from" then
        fromSeq := (← Args.number k v).toUInt64
        hasFrom := true
      else if k == "--poll-ms" then
        pollMs := ← Args.number k v
        if pollMs == 0 then pollMs := 10
      else
        IO.eprint serveUsage
        Sys.exit 2
      i := i + 2

  if storeDir == "" then
    Args.die "serve requires --store DIR"

  let packed := Args.parseListen listenArg
  if packed == 0 then
    Args.die s!"--listen expects [IP:]PORT, got '{listenArg}'"
  let ip := addrIp packed
  let port := addrPort packed

  Sys.ignoreBrokenPipes
  Sys.blockStopSignals

  let st0 ← Sui.Store.openDir storeDir true
  let mut srv ← Sui.RpcServer.fromStore st0 chainIdArg

  let mut nextWatchSeq : UInt64 :=
    if hasFrom then fromSeq
    else if srv.hasCheckpoint then srv.latestSeq + 1
    else 0
  let mut dirtyStore := false

  -- If --dir was given without --follow, ingest whatever checkpoints are currently present first
  if watchDir != "" && !doFollow then
    let mut ingested : Nat := 0
    while ingested < 10000 do
      match (← tryLoadDirCheckpoint watchDir nextWatchSeq) with
      | none => break
      | some blob =>
        let (ok, seq, srv1) ← Sui.RpcServer.ingestCheckpoint srv blob
        if !ok then break
        srv := srv1
        nextWatchSeq := seq + 1
        ingested := ingested + 1
        dirtyStore := true
    if dirtyStore then
      let _ ← Sui.Store.flush srv.store
      dirtyStore := false

  let listenFd ← Sys.listenTcp ip port
  if Sys.isErr listenFd then
    Sui.Store.closeReadOnly srv.store
    Args.die s!"cannot listen on {formatIpPort ip port} (errno {Sys.errno listenFd})"
  Sys.setNonBlocking listenFd true

  IO.println s!"leansui serve: listening on {formatIpPort ip port} (JSON-RPC + gRPC v2 h2c + gRPC-Web)"
  IO.println s!"  store={storeDir} chain_id={srv.chainIdHex} ({srv.chainIdB58}) head={if srv.hasCheckpoint then toString srv.latestSeq else "none"} epoch={srv.latestEpoch} live_objects={Sui.Store.liveCount srv.store}"
  if watchDir != "" then
    IO.println s!"  watching --dir {watchDir} from seq {nextWatchSeq} (follow={doFollow})"

  let mut conns : Array ServeConn := #[]
  let mut lastPollMs : Nat ← IO.monoMsNow

  repeat
    if (← Sys.stopRequested) then
      break
    let now ← IO.monoMsNow
    let mut busy := false

    -- 1. Live checkpoint ingestion (--dir / external store updates)
    if now - lastPollMs >= pollMs then
      lastPollMs := now
      if watchDir != "" then
        let mut batchCount : Nat := 0
        while batchCount < 16 do
          match (← tryLoadDirCheckpoint watchDir nextWatchSeq) with
          | none => break
          | some blob =>
            let (ok, seq, srv1) ← Sui.RpcServer.ingestCheckpoint srv blob
            if !ok then break
            srv := srv1
            nextWatchSeq := seq + 1
            batchCount := batchCount + 1
            dirtyStore := true
            busy := true
            conns ← broadcastCheckpoint srv conns seq
        if batchCount > 0 then
          let _ ← Sui.Store.flush srv.store
          dirtyStore := false
      else
        -- Poll for external appends to checkpoints.log / objects.log
        let (addedSeqs, srv1) ← Sui.RpcServer.pollExternalDiskUpdates srv
        if addedSeqs.size > 0 then
          srv := srv1
          busy := true
          for ai in [0:addedSeqs.size] do
            conns ← broadcastCheckpoint srv conns addedSeqs[ai]!

    -- 2. Accept waiting TCP connections
    let mut accepted : Nat := 0
    while accepted < 32 do
      let fd ← Sys.accept listenFd
      if Sys.isErr fd then break
      accepted := accepted + 1
      Sys.setNonBlocking fd true
      busy := true
      if conns.size >= maxConns then
        Sys.close conns[0]!.fd
        let mut rest : Array ServeConn := Array.emptyWithCapacity maxConns
        for ci in [1:conns.size] do
          rest := rest.push conns[ci]!
        conns := rest
      conns := conns.push (newConn fd now)

    -- 3. Service all active connections (read -> protocol dispatch -> send)
    let mut still : Array ServeConn := Array.emptyWithCapacity conns.size
    for ci in [0:conns.size] do
      let mut c := conns[ci]!
      let mut keep := true

      let (more, chunk) ← readNow c.fd
      if chunk.size > 0 then
        busy := true
        c := { c with lastActiveMs := now }
        if c.proto == 0 then
          c := { c with inBuf := c.inBuf ++ chunk }
          if isPrefacePrefix c.inBuf then
            if c.inBuf.size >= clientPreface.size then
              let (h2', ready, cancelled) := c.h2.feed c.inBuf
              let (outB, h2Clean) := h2'.takeOutput
              c := { c with
                proto := 2,
                inBuf := ByteArray.empty,
                h2 := h2Clean,
                h2Subs := removeH2Subs c.h2Subs cancelled,
                outBuf := c.outBuf ++ outB,
                closeAfterSend := h2Clean.closed
              }
              if ready.size > 0 then
                c ← handleH2ReadyRequests srv c ready
          else
            c := { c with proto := 1 }
        else if c.proto == 1 then
          if !c.h1SubActive then
            c := { c with inBuf := c.inBuf ++ chunk }
        else if c.proto == 2 then
          let (h2', ready, cancelled) := c.h2.feed chunk
          let (outB, h2Clean) := h2'.takeOutput
          c := { c with
            h2 := h2Clean,
            h2Subs := removeH2Subs c.h2Subs cancelled,
            outBuf := c.outBuf ++ outB,
            closeAfterSend := c.closeAfterSend || h2Clean.closed
          }
          if ready.size > 0 then
            c ← handleH2ReadyRequests srv c ready

      -- Process buffered HTTP/1.1 requests (supports keep-alive & pipelining)
      if c.proto == 1 && !c.h1SubActive && c.inBuf.size > 0 then
        let mut loops : Nat := 0
        while loops < 16 && !c.h1SubActive && !c.closeAfterSend && c.inBuf.size > 0 do
          loops := loops + 1
          match parseHttp1 c.inBuf maxBodyBytes with
          | .incomplete =>
            if !c.sentContinue && hasExpectContinue c.inBuf then
              c := { c with outBuf := c.outBuf ++ "HTTP/1.1 100 Continue\r\n\r\n".toUTF8, sentContinue := true }
            break
          | .malformed _ =>
            let resp := buildHttp1Response "400 Bad Request" corsHeaders "bad request\n".toUTF8 false
            c := { c with inBuf := ByteArray.empty, outBuf := c.outBuf ++ resp, closeAfterSend := true }
            break
          | .ok req consumed =>
            let rest := if consumed < c.inBuf.size then c.inBuf.extract consumed c.inBuf.size else ByteArray.empty
            c := { c with inBuf := rest, sentContinue := false }
            c ← handleHttp1Request srv c req
            busy := true

      if !more then
        if c.outBuf.size == 0 || c.sent >= c.outBuf.size then
          keep := false
        else
          c := { c with closeAfterSend := true }

      -- Flush outbound bytes
      if keep && c.sent < c.outBuf.size then
        let (okSend, n) ← sendNow c.fd c.outBuf c.sent
        if n > 0 then
          busy := true
          c := { c with sent := c.sent + n, lastActiveMs := now }
        if !okSend then
          keep := false
        else if c.sent >= c.outBuf.size then
          c := { c with outBuf := ByteArray.empty, sent := 0 }
          if c.closeAfterSend then
            keep := false

      -- Drop idle non-streaming connections after idleTimeoutMs
      let isStreaming := c.h1SubActive || c.h2Subs.size > 0
      if keep && !isStreaming && now - c.lastActiveMs > idleTimeoutMs then
        keep := false

      if keep then
        still := still.push c
      else
        Sys.close c.fd
    conns := still

    if !busy then
      IO.sleep (if conns.size == 0 then 10 else 2)

  -- Clean shutdown
  for ci in [0:conns.size] do
    Sys.close conns[ci]!.fd
  Sys.close listenFd
  if dirtyStore then
    let _ ← Sui.Store.close srv.store
  else
    Sui.Store.closeReadOnly srv.store

end RunServe
