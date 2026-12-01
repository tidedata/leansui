import Sys
import Net.Ip
import Net.Dns
import Net.Quic
import Net.AnemoWire
import Net.Transport
import Encoding.Hex

/-!
# Anemo P2P Client over QUIC v1

Connects to a Sui node's Anemo UDP endpoint (QUIC v1 + TLS 1.3 with mutual Ed25519 X.509
authentication + Anemo version handshake on the peer's unidirectional hello stream), services
inbound requests (answering 200 to `PushCheckpointSummary` and 404 otherwise), and executes
unary RPC calls:
- `getKnownPeers` (`/sui.Discovery/GetKnownPeersV2`)
- `getCheckpointAvailability` (`/sui.StateSync/GetCheckpointAvailability`)
- `getCheckpointSummary` (`/sui.StateSync/GetCheckpointSummary`)
- `getCheckpointContents` (`/sui.StateSync/GetCheckpointContents` & `GetCheckpointContentsV2`)

Also exposes the Sui mainnet seed peers list (`mainnetSeeds`, from `zui/tools/p2p/seeds.sh`).
-/

namespace Anemo

-- ------------------------------------------------------------------ Sui mainnet seed peers

structure SeedPeer where
  host : String
  port : UInt16
  peerIdHex : String
  deriving Inhabited

/-- Sui mainnet state-sync seed peers (Mysten defaults + nodeinfra, overclock, rpcpool). -/
def mainnetSeeds : Array SeedPeer := #[
  ⟨"mel-00.mainnet.sui.io", 8084, "d32b55bdf1737ec415df8c88b3bf91e194b59ee3127e3f38ea46fd88ba2e7849"⟩,
  ⟨"ewr-00.mainnet.sui.io", 8084, "c7bf6cb93ca8fdda655c47ebb85ace28e6931464564332bf63e27e90199c50ee"⟩,
  ⟨"ewr-01.mainnet.sui.io", 8084, "3227f8a05f0faa1a197c075d31135a366a1c6f3d4872cb8af66c14dea3e0eb66"⟩,
  ⟨"lhr-00.mainnet.sui.io", 8084, "c619a5e0f8f36eac45118c1f8bda28f0f508e2839042781f1d4a9818043f732c"⟩,
  ⟨"sui-mainnet-ssfn-1.nodeinfra.com", 8084, "0c52ca8d2b9f51be4a50eb44ace863c05aadc940a7bd15d4d3f498deb81d7fc6"⟩,
  ⟨"sui-mainnet-ssfn-2.nodeinfra.com", 8084, "1dbc28c105aa7eb9d1d3ac07ae663ea638d91f2b99c076a52bbded296bd3ed5c"⟩,
  ⟨"sui-mainnet-ssfn-ashburn-na.overclock.run", 8084, "5ff8461ab527a8f241767b268c7aaf24d0312c7b923913dd3c11ee67ef181e45"⟩,
  ⟨"sui-mainnet-ssfn-dallas-na.overclock.run", 8084, "e1a4f40d66f1c89559a195352ba9ff84aec28abab1d3aa1c491901a252acefa6"⟩,
  ⟨"ssn01.mainnet.sui.rpcpool.com", 8084, "fadb7ccb0b7fc99223419176e707f5122fef4ea686eb8e80d1778588bf5a0bcd"⟩,
  ⟨"ssn02.mainnet.sui.rpcpool.com", 8084, "13783584a90025b87d4604f1991252221e5fd88cab40001642f4b00111ae9b7e"⟩
]

-- ------------------------------------------------------------------ Client

structure Client where
  transport : Net.Transport.UdpTransport
  ip : UInt32
  port : UInt16
  conn : Quic.Connection
  peerId : ByteArray
  helloDone : Bool
  hasHelloStream : Bool
  helloStream : UInt64
  inboundBidi : Array UInt64
  closingInbound : Array UInt64
  maxResponseFrame : Nat

def emptyClient : Client :=
  let z32 := Quic.zeros32
  let z100 := Fast.pushZeros (ByteArray.emptyWithCapacity 100) 100
  let conn := Quic.Connection.init (Quic.defaultConfig "" z32 z100 0) 0
  { transport := Net.Transport.UdpTransport.empty, ip := 0, port := 0,
    conn := { conn with state := Quic.connClosed },
    peerId := ByteArray.empty, helloDone := false, hasHelloStream := false, helloStream := 0,
    inboundBidi := #[], closingInbound := #[], maxResponseFrame := AnemoWire.suiMaxResponseFrame }

def flush (c0 : Client) : IO Client := do
  let mut c := c0
  let nowUs ← Sys.nowUs
  let mut batch : Array Net.Transport.UdpPacket := Array.emptyWithCapacity 16
  for _ in [0:64] do
    let (dgOpt, conn') := c.conn.pollTransmit nowUs
    c := { c with conn := conn' }
    match dgOpt with
    | none => break
    | some dg => batch := batch.push ⟨c.ip, c.port, dg⟩
  if batch.size > 0 then
    let t1 ← c.transport.sendBatch batch
    c := { c with transport := t1 }
  return c

def serviceInbound (c0 : Client) : Client := Id.run do
  let mut c := c0
  -- Drain peer-initiated uni streams once hello is done
  if c.helloDone then
    for _ in [0:16] do
      let (idOpt, conn') := c.conn.acceptUni
      c := { c with conn := conn' }
      match idOpt with
      | none => break
      | some id => c := { c with conn := c.conn.streamFree id }
  -- Accept inbound bidi requests
  for _ in [0:16] do
    let (idOpt, conn') := c.conn.acceptBidi
    c := { c with conn := conn' }
    match idOpt with
    | none => break
    | some id => c := { c with inboundBidi := c.inboundBidi.push id }
  -- Answer any complete inbound bidi requests
  let mut keep : Array UInt64 := #[]
  let mut closing := c.closingInbound
  for i in [0:c.inboundBidi.size] do
    let id := c.inboundBidi[i]!
    match c.conn.streamReset id with
    | some _ =>
      c := { c with conn := c.conn.streamFree id }
    | none =>
      let data := c.conn.streamContiguous id
      let pr := AnemoWire.parseRequest data AnemoWire.suiMaxRequestFrame
      if pr.state == 0 then
        keep := keep.push id
      else if pr.state == 2 then
        c := { c with conn := c.conn.streamFree id }
      else
        let st := if pr.req.route == AnemoWire.routePushCheckpointSummary then AnemoWire.statusSuccess else AnemoWire.statusNotFound
        let resp := AnemoWire.encodeResponse st #[] ByteArray.empty
        let conn1 := c.conn.streamConsume id data.size
        c := { c with conn := conn1.streamWrite id resp true }
        closing := closing.push id
  -- Free responded inbound bidi streams once their send buffer is drained (or closed/reset)
  let mut keepClosing : Array UInt64 := #[]
  for i in [0:closing.size] do
    let id := closing[i]!
    if c.conn.streamSendDrained id then
      c := { c with conn := c.conn.streamFree id }
    else
      keepClosing := keepClosing.push id
  return { c with inboundBidi := keep, closingInbound := keepClosing }

/-- One step of the client event loop: flush outgoing packets in a batch, receive up to 64
datagrams via the active transport (`AF_XDP` -> `io_uring` -> UDP socket), fire timers, service
inbound requests, and flush again. -/
def step (c0 : Client) (recvTimeoutMs : UInt64) : IO Client := do
  let mut c ← flush c0
  let (dgs, t1) ← c.transport.recvBatch recvTimeoutMs 64
  c := { c with transport := t1 }
  for i in [0:dgs.size] do
    let dg := dgs[i]!
    if dg.data.size > 0 && dg.ip == c.ip && dg.port == c.port then
      let nowUs ← Sys.nowUs
      c := { c with conn := c.conn.handleDatagram nowUs dg.data }
  let nowUs ← Sys.nowUs
  c := { c with conn := c.conn.onTimeout nowUs }
  c := serviceInbound c
  c ← flush c
  return c

structure ConnectRes where
  ok : Bool
  client : Client
  err : String

/-- Connects to a Sui Anemo peer at `ip:port` using the configured `Net.Transport.UdpConfig`
(`AF_XDP` -> `io_uring` -> UDP socket), completing QUIC + TLS 1.3 + Anemo version handshake. -/
def connectWithTransport (tcfg : Net.Transport.UdpConfig) (ip : UInt32) (port : UInt16)
    (serverName : String) (expectedPeer : Option ByteArray) (timeoutMs : UInt64) : IO ConnectRes := do
  let trRes ← Net.Transport.openUdp tcfg
  if !trRes.ok then
    return ⟨false, emptyClient, trRes.err⟩
  let rand ← IO.getRandomBytes 132
  let idSeed := rand.extract 0 32
  let connSeed := rand.extract 32 132
  let nowMs ← Sys.nowMs
  let nowUs ← Sys.nowUs
  let baseCfg := Quic.defaultConfig serverName idSeed connSeed (nowMs / 1000)
  let cfg :=
    match expectedPeer with
    | none => baseCfg
    | some ep => { baseCfg with hasExpectedPeer := true, expectedPeer := ep }
  let conn := Quic.Connection.init cfg nowUs
  let mut c : Client :=
    { transport := trRes.transport, ip := ip, port := port, conn := conn, peerId := ByteArray.empty,
      helloDone := false, hasHelloStream := false, helloStream := 0,
      inboundBidi := #[], closingInbound := #[], maxResponseFrame := AnemoWire.suiMaxResponseFrame }
  let deadlineUs := nowUs + timeoutMs * 1000
  repeat
    if c.conn.isClosed then
      let why := if c.conn.closeReason != "" then c.conn.closeReason else "connection closed"
      c.transport.close
      return ⟨false, emptyClient, why⟩
    if c.conn.isEstablished then
      if !c.hasHelloStream then
        let (idOpt, conn') := c.conn.acceptUni
        c := { c with conn := conn' }
        match idOpt with
        | none => pure ()
        | some id => c := { c with hasHelloStream := true, helloStream := id }
      if c.hasHelloStream then
        let data := c.conn.streamContiguous c.helloStream
        if data.size >= 8 then
          if !(AnemoWire.checkVersionFrame data 0) then
            c.transport.close
            return ⟨false, emptyClient, "bad anemo version frame"⟩
          let conn1 := c.conn.streamConsume c.helloStream 8
          let conn2 := conn1.streamFree c.helloStream
          c := { c with conn := conn2, peerId := c.conn.tls.peerId, helloDone := true }
          c ← flush c
          return ⟨true, c, ""⟩
    let now ← Sys.nowUs
    if now >= deadlineUs then
      c.transport.close
      return ⟨false, emptyClient, "handshake timeout"⟩
    c ← step c 25
  return ⟨false, emptyClient, "unreachable"⟩

/-- Connects to a Sui Anemo peer at `ip:port` using automatic transport selection (`AF_XDP` -> `io_uring` -> UDP socket). -/
def connect (ip : UInt32) (port : UInt16) (serverName : String) (expectedPeer : Option ByteArray) (timeoutMs : UInt64) : IO ConnectRes :=
  connectWithTransport Net.Transport.defaultUdpConfig ip port serverName expectedPeer timeoutMs

/-- Connects to a `SeedPeer` with a custom `Net.Transport.UdpConfig`. -/
def connectSeedWithTransport (tcfg : Net.Transport.UdpConfig) (seed : SeedPeer) (timeoutMs : UInt64) : IO ConnectRes := do
  let ip ← Dns.resolve seed.host
  if ip == 0 then
    return ⟨false, emptyClient, s!"dns resolve failed for {seed.host}"⟩
  let ep := if seed.peerIdHex.length == 64 then some (Hex.decode seed.peerIdHex) else none
  connectWithTransport tcfg ip seed.port AnemoWire.mainnetServerName ep timeoutMs

/-- Connects to a `SeedPeer` (resolving DNS if needed and verifying its expected `PeerId`). -/
def connectSeed (seed : SeedPeer) (timeoutMs : UInt64) : IO ConnectRes :=
  connectSeedWithTransport Net.Transport.defaultUdpConfig seed timeoutMs

/-- Gracefully closes the Anemo connection and its underlying transport (`AF_XDP` / `io_uring` / UDP socket). -/
def close (c : Client) : IO Unit := do
  if !(c.conn.isClosed) then
    let c1 := { c with conn := c.conn.closeApp 0 }
    let _ ← flush c1
  c.transport.close

-- ------------------------------------------------------------------ Unary RPCs

structure RpcRes where
  ok : Bool
  resp : AnemoWire.Response
  client : Client
  err : String

/-- Executes a single unary Anemo RPC on a fresh client-initiated bidirectional stream. -/
def request (c0 : Client) (route : String) (headers : Array AnemoWire.Header) (body : ByteArray) (timeoutMs : UInt64) : IO RpcRes := do
  let (idOpt, conn1) := c0.conn.openBidi
  let mut c := { c0 with conn := conn1 }
  match idOpt with
  | none => return ⟨false, AnemoWire.emptyResp, c, "cannot open bidi stream"⟩
  | some id =>
    let bytes := AnemoWire.encodeRequest route headers body
    c := { c with conn := c.conn.streamWrite id bytes true }
    let startUs ← Sys.nowUs
    let deadlineUs := startUs + timeoutMs * 1000
    repeat
      if c.conn.isClosed then
        return ⟨false, AnemoWire.emptyResp, c, "connection closed"⟩
      match c.conn.streamReset id with
      | some code =>
        c := { c with conn := c.conn.streamFree id }
        return ⟨false, AnemoWire.emptyResp, c, s!"stream reset {code}"⟩
      | none => pure ()
      let data := c.conn.streamContiguous id
      let pr := AnemoWire.parseResponse data c.maxResponseFrame
      if pr.state == 2 then
        c := { c with conn := c.conn.streamFree id }
        return ⟨false, AnemoWire.emptyResp, c, pr.err⟩
      if pr.state == 1 then
        c := { c with conn := c.conn.streamFree id }
        return ⟨true, pr.resp, c, ""⟩
      let now ← Sys.nowUs
      if now >= deadlineUs then
        c := { c with conn := c.conn.streamFree id }
        return ⟨false, AnemoWire.emptyResp, c, "request timeout"⟩
      c ← step c 20
    return ⟨false, AnemoWire.emptyResp, c, "unreachable"⟩

def defaultTimeoutHeaders : Array AnemoWire.Header := #[⟨AnemoWire.timeoutHeader, "10000000000"⟩]

structure KnownPeersRes where
  ok : Bool
  knownPeers : AnemoWire.KnownPeers
  client : Client
  err : String

/-- Calls `/sui.Discovery/GetKnownPeersV2` and decodes the response. -/
def getKnownPeers (c : Client) (timeoutMs : UInt64) : IO KnownPeersRes := do
  let r ← request c AnemoWire.routeGetKnownPeersV2 defaultTimeoutHeaders AnemoWire.encodeUnitRequest timeoutMs
  if !r.ok then
    return ⟨false, ⟨AnemoWire.emptyNodeInfo, #[], r.err⟩, r.client, r.err⟩
  if r.resp.status != AnemoWire.statusSuccess then
    return ⟨false, ⟨AnemoWire.emptyNodeInfo, #[], "status"⟩, r.client, s!"unexpected status {r.resp.status}"⟩
  let dec := AnemoWire.decodeBody r.resp.body
  if dec.err != "" then
    return ⟨false, ⟨AnemoWire.emptyNodeInfo, #[], dec.err⟩, r.client, dec.err⟩
  let kp := AnemoWire.decodeKnownPeers dec.data false
  if kp.err != "" then
    return ⟨false, kp, r.client, kp.err⟩
  return ⟨true, kp, r.client, ""⟩

structure BytesRpcRes where
  ok : Bool
  found : Bool
  bcs : ByteArray
  client : Client
  err : String

/-- Calls `/sui.StateSync/GetCheckpointSummary`. Returns `found = true` with raw BCS of
`CertifiedCheckpointSummary` if the peer has it. -/
def getCheckpointSummary (c : Client) (id : AnemoWire.CheckpointId) (timeoutMs : UInt64) : IO BytesRpcRes := do
  let body := AnemoWire.encodeSummaryRequest id
  let r ← request c AnemoWire.routeGetCheckpointSummary defaultTimeoutHeaders body timeoutMs
  if !r.ok then return ⟨false, false, ByteArray.empty, r.client, r.err⟩
  if r.resp.status != AnemoWire.statusSuccess then
    return ⟨false, false, ByteArray.empty, r.client, s!"unexpected status {r.resp.status}"⟩
  let dec := AnemoWire.decodeBody r.resp.body
  if dec.err != "" then return ⟨false, false, ByteArray.empty, r.client, dec.err⟩
  let opt := AnemoWire.optionPayload dec.data
  if opt.state == 0 then return ⟨false, false, ByteArray.empty, r.client, "malformed Option"⟩
  else if opt.state == 1 then return ⟨true, false, ByteArray.empty, r.client, ""⟩
  else return ⟨true, true, opt.payload, r.client, ""⟩

/-- Calls `/sui.StateSync/GetCheckpointContentsV2` (or V1 if `v2 = false`) by 32-byte contents digest. -/
def getCheckpointContents (c : Client) (digest : ByteArray) (v2 : Bool) (timeoutMs : UInt64) : IO BytesRpcRes := do
  let body := AnemoWire.encodeDigestRequest digest
  let route := if v2 then AnemoWire.routeGetCheckpointContentsV2 else AnemoWire.routeGetCheckpointContents
  let r ← request c route defaultTimeoutHeaders body timeoutMs
  if !r.ok then return ⟨false, false, ByteArray.empty, r.client, r.err⟩
  if r.resp.status != AnemoWire.statusSuccess then
    return ⟨false, false, ByteArray.empty, r.client, s!"unexpected status {r.resp.status}"⟩
  let dec := AnemoWire.decodeBody r.resp.body
  if dec.err != "" then return ⟨false, false, ByteArray.empty, r.client, dec.err⟩
  let opt := AnemoWire.optionPayload dec.data
  if opt.state == 0 then return ⟨false, false, ByteArray.empty, r.client, "malformed Option"⟩
  else if opt.state == 1 then return ⟨true, false, ByteArray.empty, r.client, ""⟩
  else return ⟨true, true, opt.payload, r.client, ""⟩

/-- Calls `/sui.StateSync/GetCheckpointContentsDigests` by sequence number (`CheckpointContents` BCS). -/
def getCheckpointContentsDigests (c : Client) (seq : UInt64) (timeoutMs : UInt64) : IO BytesRpcRes := do
  let body := AnemoWire.encodeSeqRequest seq
  let r ← request c AnemoWire.routeGetCheckpointContentsDigests defaultTimeoutHeaders body timeoutMs
  if !r.ok then return ⟨false, false, ByteArray.empty, r.client, r.err⟩
  if r.resp.status != AnemoWire.statusSuccess then
    return ⟨false, false, ByteArray.empty, r.client, s!"unexpected status {r.resp.status}"⟩
  let dec := AnemoWire.decodeBody r.resp.body
  if dec.err != "" then return ⟨false, false, ByteArray.empty, r.client, dec.err⟩
  let opt := AnemoWire.optionPayload dec.data
  if opt.state == 0 then return ⟨false, false, ByteArray.empty, r.client, "malformed Option"⟩
  else if opt.state == 1 then return ⟨true, false, ByteArray.empty, r.client, ""⟩
  else return ⟨true, true, opt.payload, r.client, ""⟩

structure AvailRes where
  ok : Bool
  avail : AnemoWire.Availability
  client : Client
  err : String

/-- Calls `/sui.StateSync/GetCheckpointAvailability`. -/
def getCheckpointAvailability (c : Client) (timeoutMs : UInt64) : IO AvailRes := do
  let r ← request c AnemoWire.routeGetCheckpointAvailability defaultTimeoutHeaders AnemoWire.encodeUnitRequest timeoutMs
  if !r.ok then return ⟨false, ⟨ByteArray.empty, 0⟩, r.client, r.err⟩
  if r.resp.status != AnemoWire.statusSuccess then
    return ⟨false, ⟨ByteArray.empty, 0⟩, r.client, s!"unexpected status {r.resp.status}"⟩
  let dec := AnemoWire.decodeBody r.resp.body
  if dec.err != "" then return ⟨false, ⟨ByteArray.empty, 0⟩, r.client, dec.err⟩
  match AnemoWire.splitAvailability dec.data with
  | none => return ⟨false, ⟨ByteArray.empty, 0⟩, r.client, "malformed availability"⟩
  | some av => return ⟨true, av, r.client, ""⟩

end Anemo
