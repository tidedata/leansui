import Net.Quic
import Net.QuicX509
import Encoding.Hex

def fillBytes (n : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do b := b.push v
  return b

def main : IO Unit := do
  -- 1. RFC 9001 Appendix A.1: Initial keys from DCID 8394c8f03e515708
  let dcid := Hex.decode "8394c8f03e515708"
  let (ck, sk) := Quic.initialKeys dcid
  IO.println s!"rfc9001 client_secret={Hex.encode ck.secret}"
  IO.println s!"rfc9001 client_key={Hex.encode ck.key}"
  IO.println s!"rfc9001 client_iv={Hex.encode ck.iv}"
  IO.println s!"rfc9001 client_hp={Hex.encode ck.hp}"
  IO.println s!"rfc9001 server_secret={Hex.encode sk.secret}"
  IO.println s!"rfc9001 server_key={Hex.encode sk.key}"
  IO.println s!"rfc9001 server_iv={Hex.encode sk.iv}"
  IO.println s!"rfc9001 server_hp={Hex.encode sk.hp}"

  -- 2. quinn-proto client Initial vector (DCID 06b858ec6f80452b, 16 zero bytes)
  let qDcid := Hex.decode "06b858ec6f80452b"
  let (qck, _) := Quic.initialKeys qDcid
  let qHdr := Hex.decode "c0000000010806b858ec6f80452b0000402100"
  let qPayload := fillBytes 16 0
  let qPkt := Quic.protectPacket qck 0 qHdr qPayload (qHdr.size - 1) 1
  let wantQuinn := "c8000000010806b858ec6f80452b00004021be3ef50807b84191a196f760a6dad1e9d1c430c48952cba0148250c21c0a6a70e1"
  IO.println s!"quinn_initial match={Hex.encode qPkt == wantQuinn} len={qPkt.size}"

  -- 3. RFC 9001 Appendix A.4: Retry integrity tag
  let retryNoTag := Hex.decode
    "ff000000010008f067a5502a4262b5746f6b656e"
  let rTag := Quic.retryTag dcid retryNoTag
  IO.println s!"rfc9001 retry_tag={Hex.encode rTag}"

  -- 4. ChaCha20-Poly1305 packet protection + HP + key update round-trip
  let ccKeys := Quic.PacketKeys.fromSecret Quic.suiteChaCha (Hex.decode "9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b")
  let ccHdr := Hex.decode "43000102030405060700000005"
  let ccPl := "quic chacha test".toUTF8
  let ccPkt := Quic.protectPacket ccKeys 5 ccHdr ccPl 9 4
  let ccMask := Quic.hpMask ccKeys (ccPkt.extract 13 29)
  let b0 := ccPkt[0]! ^^^ (ccMask[0]! &&& 0x1F)
  let mut unmHdr := ccPkt.extract 0 13
  unmHdr := unmHdr.set! 0 b0
  for i in [0:4] do
    unmHdr := unmHdr.set! (9 + i) (unmHdr[9 + i]! ^^^ ccMask[1 + i]!)
  let ccOpen := Quic.aeadOpen ccKeys 5 unmHdr (ccPkt.extract 13 ccPkt.size)
  let ccOk := match ccOpen with | some pt => pt == ccPl | none => false
  let ccNext := ccKeys.nextGeneration
  IO.println s!"chacha roundtrip={ccOk} hp_preserved={ccNext.hp == ccKeys.hp} key_rotated={ccNext.key != ccKeys.key}"

  -- 5. QUIC varint round-trip
  let vals : Array UInt64 := #[0, 63, 64, 16383, 16384, 1073741823, 1073741824, 4611686018427387903]
  let mut viOk := 0
  for i in [0:vals.size] do
    let v := vals[i]!
    let enc := Quic.pushVarint ByteArray.empty v
    let dec := Quic.readVarint enc 0
    if dec.ok && dec.val == v && dec.nextPos == enc.size && enc.size == Quic.varintLen v then
      viOk := viOk + 1
  IO.println s!"varint={viOk}/{vals.size}"

  -- 6. Packet number expansion (RFC 9000 Appendix A.3)
  let pn := Quic.expandPn true 0xa82f30ea 0x9b32 16
  IO.println s!"expand_pn={pn} match={pn == 0xa82f9b32}"

  -- 7. PnSet and RecvBuf
  let mut ps := Quic.PnSet.empty
  let pns : Array UInt64 := #[5, 3, 4, 10, 1, 2, 0, 11]
  for x in pns do
    ps := ps.insert x
  IO.println s!"pnset ranges={ps.ranges.size} largest={ps.largest} has4={ps.contains 4} has7={ps.contains 7}"
  let mut rb := Quic.RecvBuf.empty
  rb := rb.insert 5 "world".toUTF8
  let c0 := rb.contiguous.size
  rb := rb.insert 0 "hellowor".toUTF8
  let s1 := String.fromUTF8! rb.contiguous
  rb := { rb with hasFin := true, finAt := 10 }
  let comp := rb.complete
  rb := rb.consume 5
  let s2 := String.fromUTF8! rb.contiguous
  IO.println s!"recvbuf before={c0} full={s1} complete={comp} after_consume={s2}"

  -- 8. QuicX509 self-signed cert generation, verification, PeerId extraction, and error checks
  let seed := fillBytes 32 7
  let serial := fillBytes 20 0x42
  let pk := Ed25519.publicKey seed
  let der := QuicX509.generateSelfSigned seed serial "sui-35834a8a"
  let okCert := QuicX509.verifyPeerCert der "sui-35834a8a" false 1800000000
  let wrongName := QuicX509.verifyPeerCert der "sui-other" true 1800000000
  let badSigDer := der.set! (der.size - 3) (der[der.size - 3]! ^^^ 1)
  let badSig := QuicX509.verifyPeerCert badSigDer "sui-35834a8a" true 1800000000
  IO.println s!"x509 len={der.size} ok={okCert.err == "" && okCert.publicKey == pk} wrong_name={wrongName.err} bad_sig={badSig.err}"

  -- 9. Connection.init emits a 1200-byte Initial datagram containing TLS 1.3 ClientHello
  let connSeed := fillBytes 100 0x33
  let cfg := Quic.defaultConfig "sui-35834a8a" seed connSeed 1800000000
  let c0 := Quic.Connection.init cfg 1000
  let (dgOpt, _) := c0.pollTransmit 1000
  match dgOpt with
  | none => IO.println "initial_dgram=none"
  | some dg => IO.println s!"initial_dgram len={dg.size} long_hdr={(dg[0]! &&& 0x80) != 0}"
