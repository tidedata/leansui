import Net.Https
import Encoding.Protobuf
import Sui.ObjectVerify

/-!
# Minimal gRPC-web client (`application/grpc-web+proto`) over HTTP/1.1 + TLS 1.3

Calls `sui.rpc.v2.LedgerService` endpoints (`GetServiceInfo`, `GetEpoch`, `GetObject`,
`GetTransaction`, `GetCheckpoint`) over the existing pure-Lean `Net.Https` client.

Every byte received from the server is treated as untrusted: `GetEpoch` and `GetTransaction`
provide routing hints (checkpoint sequence numbers), while `GetObject`, `GetTransaction`, and
`GetCheckpoint` return raw BCS / protobuf payloads that `Sui.ObjectVerify` cryptographically
verifies against the genesis-anchored validator committee chain.
-/

namespace GrpcWeb

-- ------------------------------------------------------------------ protobuf wire encoder

def pushVarint (b : ByteArray) (v0 : UInt64) : ByteArray := Id.run do
  let mut out := b
  let mut v := v0
  while true do
    let byte := (v &&& 0x7f).toUInt8
    v := v >>> 7
    if v == 0 then
      out := out.push byte
      break
    else
      out := out.push (byte ||| 0x80)
  return out

def pbVarint (fieldNo : Nat) (val : UInt64) : ByteArray :=
  let k := (fieldNo.toUInt64 <<< 3) ||| 0
  pushVarint (pushVarint (ByteArray.emptyWithCapacity 12) k) val

def pbBytes (fieldNo : Nat) (val : ByteArray) : ByteArray :=
  let k := (fieldNo.toUInt64 <<< 3) ||| 2
  let head := pushVarint (pushVarint (ByteArray.emptyWithCapacity (12 + val.size)) k) val.size.toUInt64
  head ++ val

def pbString (fieldNo : Nat) (s : String) : ByteArray :=
  pbBytes fieldNo s.toUTF8

/-- `google.protobuf.FieldMask { repeated string paths = 1; }`. -/
def pbFieldMask (paths : Array String) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 64
  for p in paths do
    out := out ++ pbString 1 p
  return out

-- ------------------------------------------------------------------ gRPC-web framing

/-- Encodes one uncompressed gRPC-web data frame: `0x00 ++ u32be(len) ++ payload`. -/
def encodeFrame (payload : ByteArray) : ByteArray :=
  let n := payload.size.toUInt64
  let hdr := (ByteArray.emptyWithCapacity (5 + payload.size)).push 0
    |>.push ((n >>> 24) &&& 0xff).toUInt8
    |>.push ((n >>> 16) &&& 0xff).toUInt8
    |>.push ((n >>> 8) &&& 0xff).toUInt8
    |>.push (n &&& 0xff).toUInt8
  hdr ++ payload

structure DecodedFrames where
  ok : Bool
  err : String
  message : ByteArray
  trailers : ByteArray
  deriving Inhabited

/-- Decodes concatenated gRPC-web frames (`0x00` data, `0x80` trailers). -/
def decodeFrames (raw : ByteArray) : DecodedFrames := Id.run do
  let mut pos := 0
  let mut msg := ByteArray.empty
  let mut tr := ByteArray.empty
  while pos < raw.size do
    if pos + 5 > raw.size then
      return ⟨false, "truncated gRPC-web frame header", ByteArray.empty, ByteArray.empty⟩
    let flag := raw[pos]!
    let len := (raw[pos + 1]!.toNat <<< 24) ||| (raw[pos + 2]!.toNat <<< 16) |||
               (raw[pos + 3]!.toNat <<< 8) ||| raw[pos + 4]!.toNat
    pos := pos + 5
    if pos + len > raw.size then
      return ⟨false, "truncated gRPC-web frame body", ByteArray.empty, ByteArray.empty⟩
    let chunk := raw.extract pos (pos + len)
    pos := pos + len
    if flag == 0 then
      msg := msg ++ chunk
    else if flag == 0x80 then
      tr := tr ++ chunk
    else
      return ⟨false, s!"unsupported gRPC-web frame flag {flag}", ByteArray.empty, ByteArray.empty⟩
  return ⟨true, "", msg, tr⟩

/-- Looks up an ASCII header/trailer value (case-insensitive key) in a CRLF/LF-delimited block. -/
def lookupHeader (block : ByteArray) (keyLower : String) : Option String := Id.run do
  let key := keyLower.toUTF8
  let mut o := 0
  while o < block.size do
    let mut e := o
    while e < block.size && block[e]! != 10 && block[e]! != 13 do
      e := e + 1
    let mut colon := o
    while colon < e && block[colon]! != 58 do
      colon := colon + 1
    if colon < e && colon - o == key.size && Https.matchesAt block o key then
      let mut vs := colon + 1
      while vs < e && (block[vs]! == 32 || block[vs]! == 9) do
        vs := vs + 1
      let mut ve := e
      while ve > vs && (block[ve - 1]! == 32 || block[ve - 1]! == 9) do
        ve := ve - 1
      return some (String.fromUTF8! (block.extract vs ve))
    o := e + 1
    while o < block.size && (block[o]! == 10 || block[o]! == 13) do
      o := o + 1
  return none

-- ------------------------------------------------------------------ URL & HTTP/1.1 POST transport

structure Endpoint where
  ok : Bool
  err : String
  host : String
  port : UInt16
  basePath : String
  deriving Inhabited

/-- Parses `https://host[:port][/basePath]` (trailing slash stripped). -/
def parseUrl (url : String) : Endpoint := Id.run do
  let raw := url.toUTF8
  let pfx := "https://".toUTF8
  if raw.size <= pfx.size || !Https.matchesAt raw 0 pfx then
    return ⟨false, s!"expected https:// URL, got '{url}'", "", 443, ""⟩
  let rest := raw.extract pfx.size raw.size
  let mut slash := rest.size
  for i in [0:rest.size] do
    if rest[i]! == 47 then
      slash := i
      break
  let authority := rest.extract 0 slash
  let mut colon := authority.size
  for i in [0:authority.size] do
    if authority[i]! == 58 then
      colon := i
      break
  let host := String.fromUTF8! (authority.extract 0 colon)
  if host == "" then
    return ⟨false, s!"empty host in '{url}'", "", 443, ""⟩
  let mut port : UInt16 := 443
  if colon < authority.size then
    match Https.decimal authority (colon + 1) authority.size with
    | some n =>
      if n == 0 || n > 65535 then
        return ⟨false, s!"invalid port in '{url}'", "", 443, ""⟩
      port := n.toUInt16
    | none => return ⟨false, s!"invalid port in '{url}'", "", 443, ""⟩
  let mut pathEnd := rest.size
  while pathEnd > slash && rest[pathEnd - 1]! == 47 do
    pathEnd := pathEnd - 1
  let basePath := if pathEnd > slash then String.fromUTF8! (rest.extract slash pathEnd) else ""
  return ⟨true, "", host, port, basePath⟩

structure Client where
  https : Https.Client
  basePath : String
  url : String

def Client.create (url : String) : Option Client :=
  let ep := parseUrl url
  if !ep.ok then none
  else
    let hc := { Https.Client.create ep.host with port := ep.port, maxBody := 64 * 1024 * 1024 }
    some ⟨hc, ep.basePath, url⟩

def Client.close (c : Client) : IO Client := do
  let hc ← Https.disconnect c.https
  return { c with https := hc }

private def postRequest (host : String) (port : UInt16) (path : String) (body : ByteArray) : ByteArray :=
  let hostHdr := if port == 443 then host else s!"{host}:{port}"
  let head :=
    s!"POST {path} HTTP/1.1\r\n" ++
    s!"Host: {hostHdr}\r\n" ++
    "User-Agent: lean-sui-client\r\n" ++
    "Content-Type: application/grpc-web+proto\r\n" ++
    "X-Grpc-Web: 1\r\n" ++
    s!"Content-Length: {body.size}\r\n" ++
    "Accept: application/grpc-web+proto\r\n" ++
    "Accept-Encoding: identity\r\n" ++
    "Connection: keep-alive\r\n\r\n"
  head.toUTF8 ++ body

structure CallResult where
  ok : Bool
  err : String
  grpcStatus : String
  message : ByteArray
  deriving Inhabited

/-- Performs one unary gRPC-web call (`serviceMethod`, e.g. `sui.rpc.v2.LedgerService/GetObject`).
Reconnects once transparently if a reused keep-alive connection was closed by the server. -/
def call (c0 : Client) (serviceMethod : String) (reqProto : ByteArray) : IO (CallResult × Client) := do
  let path := s!"{c0.basePath}/{serviceMethod}"
  let reqBytes := postRequest c0.https.host c0.https.port path (encodeFrame reqProto)
  let mut hc := c0.https
  let mut resp : Https.Response := Https.failed "unreachable"
  for _ in [0:2] do
    let deadline ← hc.deadline
    let reused := hc.connected
    if !hc.connected then
      let (why, hc1) ← Https.connectBy hc deadline
      hc := hc1
      if why != "" then
        return (⟨false, why, "", ByteArray.empty⟩, { c0 with https := hc })
    let (r, hc1) ← Https.exchangeBy hc reqBytes deadline
    hc := hc1
    resp := r
    if r.ok || !reused then
      break
    hc ← Https.disconnect hc
  let cOut := { c0 with https := hc }
  if !resp.ok then
    return (⟨false, resp.err, "", ByteArray.empty⟩, cOut)
  if resp.status != 200 then
    return (⟨false, s!"HTTP {resp.status} from {c0.url}/{serviceMethod}", "", ByteArray.empty⟩, cOut)
  let frames := decodeFrames resp.body
  if !frames.ok then
    return (⟨false, frames.err, "", ByteArray.empty⟩, cOut)
  let st := match lookupHeader frames.trailers "grpc-status" with
    | some s => s
    | none =>
      match lookupHeader resp.headers "grpc-status" with
      | some s => s
      | none => "0"
  if st != "0" then
    let gm := match lookupHeader frames.trailers "grpc-message" with
      | some m => m
      | none =>
        match lookupHeader resp.headers "grpc-message" with
        | some m => m
        | none => ""
    return (⟨false, s!"gRPC error status={st}" ++ (if gm != "" then s!" ({gm})" else ""), st, ByteArray.empty⟩, cOut)
  return (⟨true, "", st, frames.message⟩, cOut)

-- ------------------------------------------------------------------ sui.rpc.v2.LedgerService

structure ServiceInfo where
  ok : Bool
  err : String
  epoch : UInt64
  checkpointHeight : UInt64
  lowestAvailableCheckpoint : UInt64
  server : String
  deriving Inhabited

def getServiceInfo (c : Client) : IO (ServiceInfo × Client) := do
  let (res, c1) ← call c "sui.rpc.v2.LedgerService/GetServiceInfo" ByteArray.empty
  if !res.ok then
    return (⟨false, res.err, 0, 0, 0, ""⟩, c1)
  let b := res.message
  let mut r := Protobuf.Reader.over b 0 b.size
  let mut epoch : UInt64 := 0
  let mut height : UInt64 := 0
  let mut lowest : UInt64 := 0
  let mut server := ""
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 3 && x.wire == 0 then epoch := x.varint
      else if x.number == 4 && x.wire == 0 then height := x.varint
      else if x.number == 6 && x.wire == 0 then lowest := x.varint
      else if x.number == 8 && x.wire == 2 then server := String.fromUTF8! (b.extract x.off (x.off + x.len))
  if r.bad then
    return (⟨false, "malformed GetServiceInfoResponse", 0, 0, 0, ""⟩, c1)
  return (⟨true, "", epoch, height, lowest, server⟩, c1)

structure EpochInfo where
  ok : Bool
  err : String
  epoch : UInt64
  firstCheckpoint : UInt64
  hasLastCheckpoint : Bool
  lastCheckpoint : UInt64
  deriving Inhabited

private def parseEpochMessage (b : ByteArray) (off len : Nat) : EpochInfo := Id.run do
  let mut r := Protobuf.Reader.over b off len
  let mut ep : UInt64 := 0
  let mut first : UInt64 := 0
  let mut hasLast := false
  let mut last : UInt64 := 0
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none =>
      if r.bad then return ⟨false, "malformed Epoch protobuf", 0, 0, false, 0⟩
      return ⟨true, "", ep, first, hasLast, last⟩
    | some x =>
      if x.number == 1 && x.wire == 0 then ep := x.varint
      else if x.number == 4 && x.wire == 0 then first := x.varint
      else if x.number == 5 && x.wire == 0 then
        hasLast := true
        last := x.varint
  return ⟨false, "unreachable", 0, 0, false, 0⟩

def getEpoch (c : Client) (epoch : UInt64) : IO (EpochInfo × Client) := do
  let req := pbVarint 1 epoch ++ pbBytes 2 (pbFieldMask #["epoch", "first_checkpoint", "last_checkpoint"])
  let (res, c1) ← call c "sui.rpc.v2.LedgerService/GetEpoch" req
  if !res.ok then
    return (⟨false, res.err, 0, 0, false, 0⟩, c1)
  let b := res.message
  let mut r := Protobuf.Reader.over b 0 b.size
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        return (parseEpochMessage b x.off x.len, c1)
  return (⟨false, "missing epoch in GetEpochResponse", 0, 0, false, 0⟩, c1)

structure ObjectBcsResp where
  ok : Bool
  err : String
  objectBcs : ByteArray
  deriving Inhabited

/-- Fetches raw `Object` BCS bytes via `LedgerService/GetObject`. -/
def getObjectBcs (c : Client) (objectId : String) (version : Option UInt64) : IO (ObjectBcsResp × Client) := do
  let mut req := pbString 1 objectId
  match version with
  | some v => req := req ++ pbVarint 2 v
  | none => pure ()
  req := req ++ pbBytes 3 (pbFieldMask #["bcs"])
  let (res, c1) ← call c "sui.rpc.v2.LedgerService/GetObject" req
  if !res.ok then
    return (⟨false, res.err, ByteArray.empty⟩, c1)
  match Sui.unwrapObjectProto res.message with
  | some bcs => return (⟨true, "", bcs⟩, c1)
  | none => return (⟨false, "missing object.bcs in GetObjectResponse", ByteArray.empty⟩, c1)

structure TxEffectsResp where
  ok : Bool
  err : String
  checkpoint : UInt64
  effectsBcs : ByteArray
  deriving Inhabited

/-- Fetches `(checkpoint, effects.bcs)` via `LedgerService/GetTransaction`. -/
def getTransactionEffects (c : Client) (txDigestBase58 : String) : IO (TxEffectsResp × Client) := do
  let req := pbString 1 txDigestBase58 ++ pbBytes 2 (pbFieldMask #["checkpoint", "effects.bcs"])
  let (res, c1) ← call c "sui.rpc.v2.LedgerService/GetTransaction" req
  if !res.ok then
    return (⟨false, res.err, 0, ByteArray.empty⟩, c1)
  match Sui.unwrapTransactionProto res.message with
  | some (ckpt, eff) => return (⟨true, "", ckpt, eff⟩, c1)
  | none => return (⟨false, "missing checkpoint or effects.bcs in GetTransactionResponse", 0, ByteArray.empty⟩, c1)

structure CheckpointProtoResp where
  ok : Bool
  err : String
  protoBytes : ByteArray
  deriving Inhabited

/-- Fetches `GetCheckpointResponse` protobuf with `summary.bcs`, `signature`, and optionally
`contents.bcs`. -/
def getCheckpointProto (c : Client) (seq : UInt64) (withContents : Bool) : IO (CheckpointProtoResp × Client) := do
  let mask := if withContents then #["summary.bcs", "signature", "contents.bcs"] else #["summary.bcs", "signature"]
  let req := pbVarint 1 seq ++ pbBytes 3 (pbFieldMask mask)
  let (res, c1) ← call c "sui.rpc.v2.LedgerService/GetCheckpoint" req
  if !res.ok then
    return (⟨false, res.err, ByteArray.empty⟩, c1)
  return (⟨true, "", res.message⟩, c1)

end GrpcWeb
