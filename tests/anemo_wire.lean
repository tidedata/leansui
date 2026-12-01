import Net.AnemoWire
import Encoding.Hex

def main : IO Unit := do
  -- Version frame
  IO.println s!"version={Hex.encode AnemoWire.versionFrame} ok={AnemoWire.checkVersionFrame AnemoWire.versionFrame 0}"
  let badVer := AnemoWire.versionFrame.set! 7 1
  IO.println s!"bad_version ok={AnemoWire.checkVersionFrame badVer 0}"

  -- Request round-trip + incremental prefix check
  let hs : Array AnemoWire.Header := #[⟨"timeout", "30000000000"⟩, ⟨"x-test", "val"⟩]
  let body := "payload".toUTF8
  let reqBytes := AnemoWire.encodeRequest AnemoWire.routeGetCheckpointSummary hs body
  let pr := AnemoWire.parseRequest reqBytes AnemoWire.defaultMaxFrame
  IO.println s!"req state={pr.state} route={pr.req.route} hdrs={pr.req.headers.size} body={String.fromUTF8! pr.req.body}"
  let mut allIncomplete := true
  for n in [0:reqBytes.size] do
    let sub := AnemoWire.parseRequest (reqBytes.extract 0 n) AnemoWire.defaultMaxFrame
    if sub.state != 0 then allIncomplete := false
  IO.println s!"req strict prefixes incomplete={allIncomplete}"

  -- Response round-trip + invalid status check
  let respBytes := AnemoWire.encodeResponse AnemoWire.statusSuccess #[⟨"x-k", "v"⟩] "ok".toUTF8
  let rp := AnemoWire.parseResponse respBytes AnemoWire.defaultMaxFrame
  IO.println s!"resp state={rp.state} status={rp.resp.status} body={String.fromUTF8! rp.resp.body}"
  let badStatus := AnemoWire.encodeResponse 999 #[] ByteArray.empty
  let rpBad := AnemoWire.parseResponse badStatus AnemoWire.defaultMaxFrame
  IO.println s!"bad_status state={rpBad.state} err={rpBad.err}"

  -- StateSync request codecs (byte-exact vs Rust mysten-network)
  let reqLatest := Hex.encode (AnemoWire.encodeSummaryRequest .latest)
  let reqSeq0 := Hex.encode (AnemoWire.encodeSummaryRequest (.seq 0))
  let reqSeq1 := Hex.encode (AnemoWire.encodeSummaryRequest (.seq 1))
  let reqUnit := Hex.encode AnemoWire.encodeUnitRequest
  IO.println s!"summary_latest={reqLatest}"
  IO.println s!"summary_seq0={reqSeq0}"
  IO.println s!"summary_seq1={reqSeq1}"
  IO.println s!"unit={reqUnit}"

  -- Option & Availability helpers
  let optNone := AnemoWire.optionPayload (Hex.decode "00")
  let optSome := AnemoWire.optionPayload (Hex.decode "01deadbeef")
  let optBad := AnemoWire.optionPayload (Hex.decode "00ff")
  IO.println s!"option none={optNone.state} some={optSome.state}:{Hex.encode optSome.payload} bad={optBad.state}"
  match AnemoWire.splitAvailability (Hex.decode "aabbccdd0500000000000000") with
  | none => IO.println "avail=none"
  | some av => IO.println s!"avail sum={Hex.encode av.highestSyncedSummary} lowest={av.lowestAvailableCheckpoint}"

  -- Discovery GetKnownPeersResponseV2 vector + Ed25519 signature verification
  let discHex :=
    "8a88e3dd7409f195fd52db2d3cba5d72ca6709bf1d94121bf3748801b40f6f5c" ++
    "011a2f6970342f39342e3133302e3233392e382f7564702f383038340068e5cf" ++
    "8b010000004fcc61c7452c4b2df80fb5df3668595730b67d7573449737fa37a3" ++
    "fed17ea21cfa40780d1f4260dc82f87d7cf99e5568c8d6ac00f926da2924c415" ++
    "d6ebe39e0a00"
  let discBytes := Hex.decode discHex
  let kp := AnemoWire.decodeKnownPeers discBytes false
  IO.println s!"disc err='{kp.err}' peers={kp.peers.size} own_ts={kp.own.timestampMs} own_sig={kp.own.verify} addr={kp.own.addresses[0]!}"
  let tampered := discBytes.set! (discBytes.size - 2) (discBytes[discBytes.size - 2]! ^^^ 1)
  let kpBad := AnemoWire.decodeKnownPeers tampered false
  IO.println s!"disc tampered_sig={kpBad.own.verify}"

  -- Multiaddr parsing
  let a1 := AnemoWire.parseMultiaddr "/ip4/94.130.239.8/udp/8084"
  let a2 := AnemoWire.parseMultiaddr "/dns/ewr-00.mainnet.sui.io/udp/8084"
  let a3 := AnemoWire.parseMultiaddr "/ip6/2001:db8::1/udp/8084"
  let a4 := AnemoWire.parseMultiaddr "/ip4/1.2.3.4/tcp/80"
  let a5 := AnemoWire.parseMultiaddr "ip4/1.2.3.4/udp/80"
  IO.println s!"multiaddr ip4={a1.isSome} dns={a2.isSome} ip6={a3.isSome} tcp={a4.isSome} noslash={a5.isSome}"
