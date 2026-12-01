import Net.Packet
import Net.Xdp
import Net.IoUring
import Net.Transport

/-!
# Portable L2/L3/L4 Packet Framing & Transport ABI Tests (`Net.Packet`, `Net.Transport`)

Runs under both `leanc` (arm64 / x86-64) and official Lean 4.36.0 (`--oracle-only`).
-/

open Net

private def check (c : Bool) (msg : String) : IO Unit := do
  if !c then
    IO.eprintln ("FAIL: " ++ msg)
    IO.Process.exit 1

def main : IO Unit := do
  let macA := match Packet.MacAddr.parse "c8:80:6d:5d:ab:f7" with | some m => m | none => Packet.MacAddr.zero
  let macB := match Packet.MacAddr.parse "aa:bb:cc:dd:ee:ff" with | some m => m | none => Packet.MacAddr.zero
  check (macA.toString == "c8:80:6d:5d:ab:f7" && macB.toString == "aa:bb:cc:dd:ee:ff") "mac roundtrip"
  check ((Packet.MacAddr.parse "not-a-mac").isNone) "bad mac"
  let payload := "hello AF_XDP & io_uring from Lean 4!".toUTF8
  let frame := Packet.buildUdpFrame macA macB 0x0A000001 0x0A000002 49152 8084 7 payload
  match Packet.parseUdpFrame frame true with
  | none => check false "parseUdpFrame"
  | some p =>
    check (p.srcMac.eq macA && p.dstMac.eq macB && p.srcIp == 0x0A000001 && p.dstIp == 0x0A000002 &&
           p.srcPort == 49152 && p.dstPort == 8084 && p.payload == payload) "udp fields"
  check ((Packet.parseUdpFrame (frame.set! 22 (frame[22]! ^^^ 1)) true).isNone) "bad ipv4 csum"
  check ((Packet.parseUdpFrame (frame.set! 45 (frame[45]! ^^^ 0x80)) true).isNone) "bad udp csum"
  let arp := Packet.buildArpReply macA 0x0A000001 macB 0x0A000002
  match Packet.parseArpFrame arp with
  | none => check false "parseArpFrame"
  | some a =>
    check (a.oper == 2 && a.senderMac.eq macA && a.targetMac.eq macB && a.senderIp == 0x0A000001 && a.targetIp == 0x0A000002) "arp fields"
  let mAuto := match Transport.Mode.parse "auto" with | some .auto => true | _ => false
  let mXdp := match Transport.Mode.parse "xdp" with | some .xdp => true | _ => false
  let mUring := match Transport.Mode.parse "io_uring" with | some .ioUring => true | _ => false
  let mSock := match Transport.Mode.parse "socket" with | some .socket => true | _ => false
  check (mAuto && mXdp && mUring && mSock) "mode parse"
  check (Xdp.xdpUmemRegSize == 32 && Xdp.xdpMmapOffsetsSize == 128 &&
         IoUring.paramsSize == 120 && IoUring.sqeSize == 64 && IoUring.cqeSize == 16) "abi sizes"
  IO.println "net_packet: ok"
