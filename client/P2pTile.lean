import Tiles
import Net.Anemo
import Net.Dns
import Encoding.Hex

/-!
# Dedicated Multi-Peer QUIC/Anemo P2P Tile (`leansui follow --p2p`)

Runs as an isolated forked tile process alongside `FetchTile` and `VerifyTile`:
- Maintains 2 concurrent live QUIC v1 + mutual Ed25519 X.509 + Anemo sessions to Sui mainnet peers
  (user-specified `--p2p-peer HOST:PORT` endpoints or `Anemo.mainnetSeeds`).
- Uses `Net.Transport.UdpConfig` (`AF_XDP` -> `io_uring` -> UDP/kqueue auto-fallback).
- Polls `/sui.StateSync/GetCheckpointAvailability` across connected peers, extracts the live
  `CertifiedCheckpointSummary` sequence number, and pushes newly discovered tip advances directly
  into `sh.p2pNotice` so the supervisor advances its tip without waiting for HTTP bucket polling.
- Runs `/sui.Discovery/GetKnownPeersV2` (verifying every peer's Ed25519 ZIP-215 signature) and
  publishes live peer count, P2P tip sequence, and fetched summary count in `Ipc.Metrics`.
-/

namespace P2pTile

/-- Tag in `sh.p2pNotice` carrying an 8-byte little-endian `UInt64` live tip sequence number. -/
def tagTip : UInt64 := 1

structure PeerTarget where
  host : String
  port : UInt16
  peerIdHex : String
  deriving Inhabited

structure LivePeer where
  label : String
  client : Anemo.Client
  alive : Bool
  lastTip : UInt64

def emptyPeer : LivePeer := ⟨"", Anemo.emptyClient, false, 0⟩

def parsePeerTarget (s : String) : Option PeerTarget := Id.run do
  let b := s.toUTF8
  let mut colon := b.size
  for i in [0:b.size] do
    if b[i]! == 58 then
      colon := i
  if colon == 0 || colon >= b.size then
    return none
  let host := String.fromUTF8! (b.extract 0 colon)
  let portStr := String.fromUTF8! (b.extract (colon + 1) b.size)
  if portStr.toUTF8.size == 0 then
    return none
  let mut p : Nat := 0
  let pb := portStr.toUTF8
  for i in [0:pb.size] do
    let c := pb[i]!
    if c < 48 || c > 57 then
      return none
    p := p * 10 + (c - 48).toNat
  if p == 0 || p > 65535 then
    return none
  return some ⟨host, p.toUInt16, ""⟩

def defaultTargets : Array PeerTarget := Id.run do
  let mut out : Array PeerTarget := #[]
  for s in Anemo.mainnetSeeds do
    out := out.push ⟨s.host, s.port, s.peerIdHex⟩
  return out

private def connectOne (tcfg : Net.Transport.UdpConfig) (t : PeerTarget) (timeoutMs : UInt64) : IO LivePeer := do
  let ip ← Dns.resolve t.host
  if ip == 0 then
    return emptyPeer
  let ep : Option ByteArray :=
    if t.peerIdHex.toUTF8.size == 64 then some (Hex.decode t.peerIdHex) else none
  let res ← Anemo.connectWithTransport tcfg ip t.port AnemoWire.mainnetServerName ep timeoutMs
  if res.ok then
    return ⟨s!"{t.host}:{t.port}", res.client, true, 0⟩
  return emptyPeer

private def tipOfSummaryBytes (bcs : ByteArray) : UInt64 :=
  match Sui.Certified.ofBytes bcs with
  | none => 0
  | some cert =>
    let sm := Sui.Summary.parse cert.bytes cert.summary
    if sm.ok then sm.sequenceNumber else 0

private def countVerifiedPeers (kp : AnemoWire.KnownPeers) : Nat := Id.run do
  let mut n : Nat := if kp.own.verify then 1 else 0
  for p in kp.peers do
    if p.verify then
      n := n + 1
  return n

private def pollOnePeer (sh : FShared) (p : LivePeer) (bestTip0 : UInt64) (doDiscovery : Bool)
    : IO (LivePeer × UInt64) := do
  if !p.alive then
    return (p, bestTip0)
  let m := sh.metrics
  let mut bestTip := bestTip0
  let av ← Anemo.getCheckpointAvailability p.client 2500
  if !av.ok then
    Anemo.close av.client
    return (emptyPeer, bestTip)
  let mut c := av.client
  let tip := tipOfSummaryBytes av.avail.highestSyncedSummary
  if tip > 0 then
    m.add FM.p2pSummaries 1
  if tip > bestTip then
    bestTip := tip
    m.set FM.p2pTipSeq bestTip
    let payload := Fast.push64 (ByteArray.emptyWithCapacity 8) bestTip
    let _ ← sh.p2pNotice.push tagTip payload
  if doDiscovery then
    let kp ← Anemo.getKnownPeers c 2500
    c := kp.client
    if kp.ok then
      let vCount := countVerifiedPeers kp.knownPeers
      if vCount > 0 then
        m.set FM.p2pPeers vCount.toUInt64
  return (⟨p.label, c, true, tip⟩, bestTip)

/-- Main loop of the dedicated multi-peer P2P tile process (2 concurrent QUIC/Anemo sessions). -/
def run (sh : FShared) (targets : Array PeerTarget) (tcfg : Net.Transport.UdpConfig) (maxPeers : Nat) : IO Unit := do
  let m := sh.metrics
  let useTargets := if targets.size > 0 then targets else defaultTargets
  let wantTwo := maxPeers >= 2 && useTargets.size >= 2
  let mut p0 := emptyPeer
  let mut p1 := emptyPeer
  let mut nextTarget : Nat := 0
  let mut bestTip : UInt64 := 0
  let mut rounds : Nat := 0
  repeat
    if !(← supervisorAlive m) then
      if p0.alive then Anemo.close p0.client
      if p1.alive then Anemo.close p1.client
      Sys.exit 0
    if !p0.alive && useTargets.size > 0 then
      let t := useTargets[nextTarget % useTargets.size]!
      nextTarget := nextTarget + 1
      p0 ← connectOne tcfg t 3500
    if wantTwo && !p1.alive && useTargets.size > 0 then
      let t := useTargets[nextTarget % useTargets.size]!
      nextTarget := nextTarget + 1
      p1 ← connectOne tcfg t 3500
    let aliveCount : UInt64 := (if p0.alive then 1 else 0) + (if p1.alive then 1 else 0)
    let curPeers ← m.get FM.p2pPeers
    if aliveCount > curPeers || aliveCount == 0 then
      m.set FM.p2pPeers aliveCount
    let doDisc := rounds % 40 == 0
    let (p0', tip1) ← pollOnePeer sh p0 bestTip doDisc
    p0 := p0'
    bestTip := tip1
    let (p1', tip2) ← pollOnePeer sh p1 bestTip false
    p1 := p1'
    bestTip := tip2
    rounds := rounds + 1
    IO.sleep (if p0.alive || p1.alive then 250 else 500)

end P2pTile
