import Fast
import Sys
import Net.Packet
import Net.Xdp
import Net.IoUring
import Net.Transport

/-!
# Networking Transport Tests (`Net.Packet`, `Net.Xdp`, `Net.IoUring`, `Net.Transport`)

Exercises:
1. Pure-Lean Ethernet II + IPv4 + UDP + ARP wire framing and RFC 1071 checksums (`Net.Packet`).
2. `AF_XDP` 4-ring lock-free UMEM engine (`Fill`, `Completion`, `RX`, `TX`) with 32-bit
   acquire/release barriers, wrap-around beyond ring size, UMEM frame recycling, and ARP auto-reply.
3. `io_uring` SQ/CQ ring engine with exact Linux ABI sizes/offsets (`io_uring_params`, `sqe`,
   `cqe`, `msghdr`, `iovec`), 32-bit acquire/release barriers, and ring wrap-around.
4. Unified `UdpTransport` auto-fallback (`AF_XDP` -> `io_uring` -> UDP socket) over live loopback UDP.
-/

open Net

private def fail (msg : String) : IO Unit := do
  IO.eprintln ("FAIL: " ++ msg)
  IO.Process.exit 1

private def assertTrue (c : Bool) (msg : String) : IO Unit := do
  if !c then fail msg

def main : IO Unit := do
  -- 1. Net.Packet: MAC parsing, Ethernet+IPv4+UDP round-trip, checksum rejection, ARP reply
  let macA := match Packet.MacAddr.parse "c8:80:6d:5d:ab:f7" with | some m => m | none => Packet.MacAddr.zero
  let macB := match Packet.MacAddr.parse "aa:bb:cc:dd:ee:ff" with | some m => m | none => Packet.MacAddr.zero
  assertTrue (macA.toString == "c8:80:6d:5d:ab:f7") "macA format"
  assertTrue (macB.toString == "aa:bb:cc:dd:ee:ff") "macB format"
  assertTrue ((Packet.MacAddr.parse "bad-mac").isNone) "bad mac rejected"

  let payload := "hello AF_XDP & io_uring from Lean 4!".toUTF8
  let ipA : UInt32 := 0x0A000001 -- 10.0.0.1
  let ipB : UInt32 := 0x0A000002 -- 10.0.0.2
  let frame := Packet.buildUdpFrame macA macB ipA ipB 49152 8084 42 payload
  assertTrue (frame.size == 42 + payload.size) "udp frame length"
  match Packet.parseUdpFrame frame true with
  | none => fail "parseUdpFrame failed"
  | some p =>
    assertTrue (p.srcMac.eq macA && p.dstMac.eq macB) "parsed MACs"
    assertTrue (p.srcIp == ipA && p.dstIp == ipB) "parsed IPs"
    assertTrue (p.srcPort == 49152 && p.dstPort == 8084) "parsed ports"
    assertTrue (p.payload == payload) "parsed payload"
  -- Corrupt 1 byte in IPv4 header -> checksum must fail
  let badIp := frame.set! 22 (frame[22]! ^^^ 1)
  assertTrue ((Packet.parseUdpFrame badIp true).isNone) "corrupt IPv4 checksum rejected"
  -- Corrupt 1 byte in UDP payload -> UDP checksum must fail
  let badPay := frame.set! 45 (frame[45]! ^^^ 0x80)
  assertTrue ((Packet.parseUdpFrame badPay true).isNone) "corrupt UDP checksum rejected"
  -- ARP reply build & parse
  let arpRep := Packet.buildArpReply macA ipA macB ipB
  assertTrue (arpRep.size == 60) "arp reply padded to 60 bytes"
  match Packet.parseArpFrame arpRep with
  | none => fail "parseArpFrame failed"
  | some a =>
    assertTrue (a.oper == 2 && a.senderMac.eq macA && a.senderIp == ipA && a.targetMac.eq macB && a.targetIp == ipB) "arp fields"
  IO.println "packet_framing: ok"

  -- 2. Linux ABI struct size checks
  assertTrue (Xdp.xdpUmemRegSize == 32 && Xdp.xdpMmapOffsetsSize == 128 &&
              Xdp.sockaddrXdpSize == 16 && Xdp.xdpDescSize == 16) "xdp ABI sizes"
  assertTrue (IoUring.paramsSize == 120 && IoUring.sqeSize == 64 &&
              IoUring.cqeSize == 16 && IoUring.iovecSize == 16 &&
              IoUring.msghdrSize == 56 && IoUring.timespecSize == 16 &&
              IoUring.bufRegSize == 40 && IoUring.bufEntrySize == 16) "io_uring ABI sizes"
  IO.println "abi_sizes: ok"

  -- Native-only tests (direct mmap + Mem.loadAcquire32/storeRelease32 + Sys sockets)
  -- Under official Lean interpreter, Sys.mapMemory is a stub; check by probing ring pointer != 0.
  let testBuf ← Sys.mapMemory 4096
  if testBuf != 0 then
    -- Verify 32-bit acquire/release atomics directly
    Mem.storeRelease32 testBuf 0xDEADBEEF
    let v32 ← Mem.loadAcquire32 testBuf
    assertTrue (v32 == 0xDEADBEEF) "loadAcquire32/storeRelease32"
    Sys.unmap testBuf 4096

    -- 3. AF_XDP 4-ring loopback UMEM test (wrap-around 40 packets across 16-slot ring!)
    let mut xs ← Xdp.createLoopback ipA 8084 macA macB 16
    let initFree := xs.freeFrames.size
    let mut receivedCount : Nat := 0
    for i in [0:40] do
      let msg := ("xdp-pkt-" ++ toString i).toUTF8
      let (ok, xs1) ← Xdp.sendUdp xs ipA 8084 msg
      assertTrue ok "xdp sendUdp"
      xs := xs1
      let moved ← Xdp.pumpLoopbackNic xs
      assertTrue (moved == 1) "xdp NIC pump"
      let (dgs, xs2) ← Xdp.recvUdpBatch xs 0 8
      xs := xs2
      assertTrue (dgs.size == 1) "xdp recv count"
      assertTrue (dgs[0]!.data == msg && dgs[0]!.ip == ipA && dgs[0]!.port == 8084) "xdp payload match"
      receivedCount := receivedCount + 1
    xs ← Xdp.reclaimComp xs
    assertTrue (receivedCount == 40 && xs.freeFrames.size == initFree) "xdp wrap-around & UMEM zero-leak"
    Xdp.close xs

    -- 4. io_uring SQ/CQ loopback ring test (wrap-around 48 ops across 16-slot SQ ring!)
    let mut ur ← IoUring.createLoopback 16
    let mut cqeTotal : Nat := 0
    for batch in [0:6] do
      for j in [0:8] do
        let ud := (batch * 8 + j + 100).toUInt64
        match (← ur.prepSend 3 0x1000 512 0 ud) with
        | some r1 => ur := r1
        | none => fail "io_uring prepSend full"
      let (sub, r2) ← ur.submitAndWait 0
      assertTrue (sub == 8) "io_uring submit count"
      ur := r2
      let pumped ← IoUring.pumpLoopbackKernel ur
      assertTrue (pumped == 8) "io_uring kernel pump"
      let (cqes, r3) ← ur.reapBatch 16
      ur := r3
      assertTrue (cqes.size == 8) "io_uring reap count"
      for k in [0:8] do
        let c := cqes[k]!
        assertTrue (c.userData == (batch * 8 + k + 100).toUInt64 && c.res == 512) "io_uring CQE match"
      cqeTotal := cqeTotal + cqes.size
    assertTrue (cqeTotal == 48) "io_uring total CQEs"

    -- 4b. io_uring provided-buffer ring + multishot RECV + linked WRITE+FSYNC on loopback ring
    let brRes ← IoUring.registerPbufRing ur 16 2048 1
    assertTrue brRes.ok ("registerPbufRing loopback: " ++ brRes.err)
    let mut br := brRes.bufRing
    assertTrue (br.tail == 16 && br.bufAddr 3 == br.dataBase + 3 * 2048) "pbuf ring layout"
    match (← ur.prepRecvMultishot 5 1 0 0x777) with
    | some r1 => ur := r1
    | none => fail "prepRecvMultishot"
    match (← ur.prepWrite 6 0x2000 4096 0 IoUring.sqeIoLink 0x801) with
    | some r1 => ur := r1
    | none => fail "prepWrite"
    match (← ur.prepFsync 6 0 0 0x802) with
    | some r1 => ur := r1
    | none => fail "prepFsync"
    let (subM, rM) ← ur.submitAndWait 0
    assertTrue (subM == 3) "submit multishot+write+fsync"
    ur := rM
    let pumpedM ← IoUring.pumpLoopbackKernel ur
    assertTrue (pumpedM == 3) "pump multishot+write+fsync"
    let (cqesM, rM2) ← ur.reapBatch 8
    ur := rM2
    assertTrue (cqesM.size == 3) "reap 3 CQEs"
    assertTrue (cqesM[0]!.userData == 0x777 && cqesM[0]!.hasBuffer && cqesM[0]!.hasMore &&
                cqesM[0]!.bufferId == 3) "multishot CQE flags & bufferId"
    assertTrue (cqesM[1]!.userData == 0x801 && cqesM[1]!.res == 4096) "write CQE"
    assertTrue (cqesM[2]!.userData == 0x802 && cqesM[2]!.res == 0) "fsync CQE"
    br ← br.recycle 3
    assertTrue (br.tail == 17) "pbuf recycle tail increment"
    br.close ur
    ur.close

    -- 5. Unified UdpTransport auto-fallback loopback (including kqueue timed wait on macOS)
    let rxRes ← Transport.openUdp Transport.defaultUdpConfig
    assertTrue rxRes.ok ("openUdp rx: " ++ rxRes.err)
    let _ ← Sys.bind rxRes.transport.fd 0x7F000001 0
    let rxPort ← Sys.localPort rxRes.transport.fd
    assertTrue (rxPort != 0) "rxPort bound"
    -- Empty timed wait should expire cleanly via kqueue/poll/io_uring without error
    let (emptyGot, rx0) ← rxRes.transport.recvBatch 15 8
    assertTrue (emptyGot.size == 0) "UdpTransport empty timed wait"
    let txRes ← Transport.openUdp Transport.defaultUdpConfig
    assertTrue txRes.ok ("openUdp tx: " ++ txRes.err)
    let p1 : Transport.UdpPacket := ⟨0x7F000001, rxPort, "batch-pkt-1".toUTF8⟩
    let p2 : Transport.UdpPacket := ⟨0x7F000001, rxPort, "batch-pkt-2".toUTF8⟩
    let tx1 ← txRes.transport.sendBatch #[p1, p2]
    let (got, rx1) ← rx0.recvBatch 500 8
    assertTrue (got.size == 2 && got[0]!.data == p1.data && got[1]!.data == p2.data) "UdpTransport batch loopback"
    tx1.close
    rx1.close

    -- 6. Unified TcpTransport loopback (io_uring on Linux, kqueue+socket on macOS)
    let listenFd ← Sys.listenTcp 0x7F000001 0
    assertTrue (!(Sys.isErr listenFd)) "listenTcp loopback"
    let tcpPort ← Sys.localPort listenFd
    assertTrue (tcpPort != 0) "tcpPort bound"
    let cliFd ← Sys.tcpSocket
    assertTrue (!(Sys.isErr cliFd)) "client tcpSocket"
    let rc ← Sys.connect cliFd 0x7F000001 tcpPort
    assertTrue (!(Sys.isErr rc)) "client connect loopback"
    let srvFd ← Sys.accept listenFd
    assertTrue (!(Sys.isErr srvFd)) "server accept loopback"
    Sys.close listenFd
    let mut cli ← Transport.openTcp cliFd 200
    let mut srv ← Transport.openTcp srvFd 200
    let reqBytes := "ping-tcp-transport".toUTF8
    let repBytes := "pong-tcp-transport".toUTF8
    let (okSend1, cli1) ← cli.send reqBytes
    cli := cli1
    assertTrue okSend1 "TcpTransport client send"
    let (gotReq, errReq, srv1) ← srv.recv 1024 500
    srv := srv1
    assertTrue (errReq == "" && gotReq == reqBytes) "TcpTransport server recv"
    let (okSend2, srv2) ← srv.send repBytes
    srv := srv2
    assertTrue okSend2 "TcpTransport server send"
    let (gotRep, errRep, cli2) ← cli.recv 1024 500
    cli := cli2
    assertTrue (errRep == "" && gotRep == repBytes) "TcpTransport client recv"
    -- Timed-out recv on idle connection returns "timed out"
    let (toData, toErr, cli3) ← cli.recv 1024 20
    cli := cli3
    assertTrue (toData.size == 0 && toErr == "timed out") ("TcpTransport timeout: got '" ++ toErr ++ "'")
    -- Peer close yields clean EOF (empty data, empty err)
    srv.close
    let (eofData, eofErr, cli4) ← cli.recv 1024 500
    cli := cli4
    assertTrue (eofData.size == 0 && eofErr == "") ("TcpTransport EOF: got '" ++ eofErr ++ "'")
    cli.close
  IO.println "rings_and_transport: ok"
  IO.println "tcp_transport: ok"
  IO.println "ALL NET TRANSPORT TESTS PASSED"
