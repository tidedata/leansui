import Net.Packet
import Net.Bpf

/-!
# Portable eBPF (BPF64) ISA Encoder & XDP VM Tests (`Net.Bpf`)

100% pure (zero syscalls): builds real Linux-verifier-clean XDP UDP redirector bytecode via
`Net.Bpf.buildXdpUdpRedirect`, verifies instruction encoding, and executes it inside the
pure-Lean eBPF VM (`Net.Bpf.evalXdpProgram`) on Ethernet + IPv4 + UDP / TCP / ARP / truncated /
IPv4-options frames. Runs identically under `leanc` and official Lean 4 (`--oracle-only`).
-/

open Net

private def check (c : Bool) (msg : String) : IO Unit := do
  if !c then
    IO.eprintln ("FAIL: " ++ msg)
    IO.Process.exit 1

private def le32 (b : ByteArray) (off : Nat) : UInt32 :=
  b[off]!.toUInt32 ||| (b[off + 1]!.toUInt32 <<< 8) |||
    (b[off + 2]!.toUInt32 <<< 16) ||| (b[off + 3]!.toUInt32 <<< 24)

/-- Builds an Ethernet II + IPv4 (with `optWords` 32-bit option words, so `IHL = 5 + optWords`) +
UDP frame for testing variable-IHL parsing in the XDP program. -/
private def buildIpv4OptionsUdpFrame (srcMac dstMac : Packet.MacAddr) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) (optWords : Nat) (payload : ByteArray) : ByteArray := Id.run do
  let ihl := 5 + optWords
  let ipHdrLen := ihl * 4
  let totalIpLen := (ipHdrLen + 8 + payload.size).toUInt16
  let udpLen := (8 + payload.size).toUInt16
  let mut out := ByteArray.emptyWithCapacity (14 + ipHdrLen + 8 + payload.size)
  out := Packet.MacAddr.pushTo out dstMac
  out := Packet.MacAddr.pushTo out srcMac
  out := Packet.pushBe16 out Packet.etherTypeIpv4
  let ipStart := out.size
  out := out.push (((4 : UInt8) <<< 4) ||| ihl.toUInt8)
  out := out.push 0
  out := Packet.pushBe16 out totalIpLen
  out := Packet.pushBe16 out 1
  out := Packet.pushBe16 out 0x4000
  out := out.push 64
  out := out.push Packet.ipProtoUdp
  out := Packet.pushBe16 out 0
  out := Packet.pushBe32 out srcIp
  out := Packet.pushBe32 out dstIp
  for _ in [0:(optWords * 4)] do
    out := out.push 1 -- NOP IP option bytes
  let csum := Packet.checksum16 out ipStart ipHdrLen
  out := out.set! (ipStart + 10) (csum >>> 8).toUInt8
  out := out.set! (ipStart + 11) csum.toUInt8
  out := Packet.pushBe16 out srcPort
  out := Packet.pushBe16 out dstPort
  out := Packet.pushBe16 out udpLen
  out := Packet.pushBe16 out 0
  out := out ++ payload
  return out

def main : IO Unit := do
  let targetPort : UInt16 := 8084
  let mapFd : UInt32 := 7
  let prog := Bpf.buildXdpUdpRedirect mapFd targetPort

  -- 1. Bytecode size & instruction layout checks
  check (prog.size == Bpf.xdpUdpRedirectInsnCount * 8) "bytecode size == 32 * 8 = 256"
  check (prog[0]! == (Bpf.bpfLdx ||| Bpf.bpfW ||| Bpf.bpfMem)) "insn 0 is LDX_W"
  check (prog[1]! == Bpf.mkRegs Bpf.r2 Bpf.r1) "insn 0 dst=r2 src=r1"
  check (prog[25 * 8]! == (Bpf.bpfLd ||| Bpf.bpfDw ||| Bpf.bpfImm)) "insn 25 is LD_IMM64"
  check (prog[25 * 8 + 1]! == Bpf.mkRegs Bpf.r1 Bpf.bpfPseudoMapFd) "insn 25 uses BPF_PSEUDO_MAP_FD"
  check (le32 prog (25 * 8 + 4) == mapFd) "insn 25 embeds xskMapFd"
  check (prog[28 * 8]! == (Bpf.bpfJmp ||| Bpf.bpfCall)) "insn 28 is CALL"
  check (le32 prog (28 * 8 + 4) == Bpf.bpfFuncRedirectMap) "insn 28 calls bpf_redirect_map (51)"
  check (prog[29 * 8]! == (Bpf.bpfJmp ||| Bpf.bpfExit)) "insn 29 is EXIT"
  check (prog[30 * 8]! == (Bpf.bpfAlu64 ||| Bpf.bpfMov ||| Bpf.bpfK)) "insn 30 is MOV64_K"
  check (le32 prog (30 * 8 + 4) == Bpf.xdpPass) "insn 30 loads XDP_PASS"
  check (prog[31 * 8]! == (Bpf.bpfJmp ||| Bpf.bpfExit)) "insn 31 is EXIT"
  IO.println "bpf_encoding: ok"

  let macA : Packet.MacAddr := ⟨0xC8, 0x80, 0x6D, 0x5D, 0xAB, 0xF7⟩
  let macB : Packet.MacAddr := ⟨0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF⟩
  let ipA : UInt32 := 0x0A000001
  let ipB : UInt32 := 0x0A000002
  let pay := "sui-anemo-quic-datagram".toUTF8

  -- (a) Matching IPv4 UDP packet on target port -> XDP_REDIRECT (4)
  let udpMatch := Packet.buildUdpFrame macA macB ipA ipB 49152 targetPort 1 pay
  let rMatch := Bpf.evalXdpProgram prog udpMatch 0
  check (rMatch == Bpf.xdpRedirect) s!"matching UDP expected XDP_REDIRECT(4), got {rMatch}"

  -- (b) Non-matching UDP port -> XDP_PASS (2)
  let udpOther := Packet.buildUdpFrame macA macB ipA ipB 49152 9000 2 pay
  let rOther := Bpf.evalXdpProgram prog udpOther 0
  check (rOther == Bpf.xdpPass) s!"other UDP port expected XDP_PASS(2), got {rOther}"

  -- (c) TCP packet (IPPROTO_TCP = 6) -> XDP_PASS (2)
  let tcpPkt := udpMatch.set! 23 6
  let rTcp := Bpf.evalXdpProgram prog tcpPkt 0
  check (rTcp == Bpf.xdpPass) s!"TCP packet expected XDP_PASS(2), got {rTcp}"

  -- (d) ARP packet (EtherType 0x0806) -> XDP_PASS (2)
  let arpPkt := Packet.buildArpReply macA ipA macB ipB
  let rArp := Bpf.evalXdpProgram prog arpPkt 0
  check (rArp == Bpf.xdpPass) s!"ARP packet expected XDP_PASS(2), got {rArp}"

  -- (e) Truncated packets (0B, 13B, 33B, 41B) -> XDP_PASS (2), never out-of-bounds abort
  check (Bpf.evalXdpProgram prog ByteArray.empty 0 == Bpf.xdpPass) "empty pkt -> XDP_PASS"
  check (Bpf.evalXdpProgram prog (udpMatch.extract 0 13) 0 == Bpf.xdpPass) "13B pkt -> XDP_PASS"
  check (Bpf.evalXdpProgram prog (udpMatch.extract 0 33) 0 == Bpf.xdpPass) "33B pkt -> XDP_PASS"
  check (Bpf.evalXdpProgram prog (udpMatch.extract 0 41) 0 == Bpf.xdpPass) "41B pkt -> XDP_PASS"

  -- (f) IPv4 with options (IHL = 6, 24-byte IP header + 8-byte UDP header) -> XDP_REDIRECT (4)
  let optMatch := buildIpv4OptionsUdpFrame macA macB ipA ipB 49152 targetPort 1 pay
  let rOpt := Bpf.evalXdpProgram prog optMatch 2
  check (rOpt == Bpf.xdpRedirect) s!"IPv4 IHL=6 UDP expected XDP_REDIRECT(4), got {rOpt}"
  -- Truncated IPv4 IHL=6 packet missing last byte of UDP header (14 + 24 + 7 = 45 bytes) -> XDP_PASS (2)
  check (Bpf.evalXdpProgram prog (optMatch.extract 0 45) 2 == Bpf.xdpPass) "truncated IHL=6 -> XDP_PASS"
  -- Invalid IHL < 5 (ver=4, ihl=4 -> 0x44) -> XDP_PASS (2)
  check (Bpf.evalXdpProgram prog (udpMatch.set! 14 0x44) 0 == Bpf.xdpPass) "bad IHL=4 -> XDP_PASS"
  -- IPv6 version nibble (ver=6, ihl=5 -> 0x65) -> XDP_PASS (2)
  check (Bpf.evalXdpProgram prog (udpMatch.set! 14 0x65) 0 == Bpf.xdpPass) "bad IP version=6 -> XDP_PASS"

  IO.println "bpf_vm_eval: ok"
  IO.println "ALL NET BPF TESTS PASSED"
