import Fast
import Net.Ip

/-!
# Ethernet II, ARP, IPv4, and UDP Wire Framing (`Net.Packet`)

Pure-Lean L2/L3/L4 packet construction, parsing, and RFC 1071 ones'-complement checksums for
kernel-bypass `AF_XDP` networking (which delivers and transmits raw Ethernet frames directly
to/from NIC DMA UMEM buffers, bypassing the OS TCP/IP stack).
-/

namespace Net
namespace Packet

def ethHeaderLen : Nat := 14
def ipv4HeaderLen : Nat := 20
def udpHeaderLen : Nat := 8
def minUdpFrameLen : Nat := 42 -- 14 + 20 + 8
def arpPacketLen : Nat := 28
def minArpFrameLen : Nat := 42 -- 14 + 28

def etherTypeIpv4 : UInt16 := 0x0800
def etherTypeArp : UInt16 := 0x0806
def ipProtoUdp : UInt8 := 17

/-- A 6-byte Ethernet MAC address. -/
structure MacAddr where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  b5 : UInt8
  deriving Inhabited, BEq

def MacAddr.zero : MacAddr := ⟨0, 0, 0, 0, 0, 0⟩
def MacAddr.broadcast : MacAddr := ⟨0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF⟩

def MacAddr.isZero (m : MacAddr) : Bool :=
  m.b0 == 0 && m.b1 == 0 && m.b2 == 0 && m.b3 == 0 && m.b4 == 0 && m.b5 == 0

def MacAddr.eq (a b : MacAddr) : Bool :=
  a.b0 == b.b0 && a.b1 == b.b1 && a.b2 == b.b2 && a.b3 == b.b3 && a.b4 == b.b4 && a.b5 == b.b5

def MacAddr.ofBytes (b : ByteArray) (off : Nat) : MacAddr :=
  if off + 6 <= b.size then
    ⟨b[off]!, b[off + 1]!, b[off + 2]!, b[off + 3]!, b[off + 4]!, b[off + 5]!⟩
  else
    MacAddr.zero

def MacAddr.pushTo (out : ByteArray) (m : MacAddr) : ByteArray :=
  (((((out.push m.b0).push m.b1).push m.b2).push m.b3).push m.b4).push m.b5

private def hexNib (c : UInt8) : UInt8 :=
  if c >= 48 && c <= 57 then c - 48
  else if c >= 65 && c <= 70 then c - 55
  else if c >= 97 && c <= 102 then c - 87
  else 255

private def hexDigit (n : UInt8) : UInt8 :=
  let v := n &&& 0x0F
  if v < 10 then 48 + v else 87 + v

def MacAddr.toString (m : MacAddr) : String := Id.run do
  let bs : Array UInt8 := #[m.b0, m.b1, m.b2, m.b3, m.b4, m.b5]
  let mut out := ByteArray.emptyWithCapacity 17
  for i in [0:6] do
    if i > 0 then out := out.push 58 -- ':'
    let v := bs[i]!
    out := out.push (hexDigit (v >>> 4))
    out := out.push (hexDigit (v &&& 0x0F))
  return String.fromUTF8! out

/-- Parses `"aa:bb:cc:dd:ee:ff"` (or `'-'` separated). -/
def MacAddr.parse (s : String) : Option MacAddr := Id.run do
  let b := s.toUTF8
  if b.size != 17 then return none
  let mut vals : Array UInt8 := Array.emptyWithCapacity 6
  for i in [0:6] do
    let p := i * 3
    if i > 0 then
      let sep := b[p - 1]!
      if sep != 58 && sep != 45 then return none
    let hi := hexNib b[p]!
    let lo := hexNib b[p + 1]!
    if hi > 15 || lo > 15 then return none
    vals := vals.push ((hi <<< 4) ||| lo)
  return some ⟨vals[0]!, vals[1]!, vals[2]!, vals[3]!, vals[4]!, vals[5]!⟩

@[inline] def be16 (b : ByteArray) (off : Nat) : UInt16 :=
  ((b[off]!.toUInt16 <<< 8) ||| b[off + 1]!.toUInt16)

@[inline] def be32 (b : ByteArray) (off : Nat) : UInt32 :=
  (b[off]!.toUInt32 <<< 24) ||| (b[off + 1]!.toUInt32 <<< 16) |||
    (b[off + 2]!.toUInt32 <<< 8) ||| b[off + 3]!.toUInt32

@[inline] def pushBe16 (out : ByteArray) (v : UInt16) : ByteArray :=
  (out.push (v >>> 8).toUInt8).push v.toUInt8

@[inline] def pushBe32 (out : ByteArray) (v : UInt32) : ByteArray :=
  (((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

/-- Accumulates big-endian 16-bit words over `b[off .. off + len)` into a 32-bit sum. -/
def checksumAddSlice (acc0 : UInt32) (b : ByteArray) (off len : Nat) : UInt32 := Id.run do
  let mut sum := acc0
  let mut i : Nat := 0
  while i + 1 < len do
    let w := (b[off + i]!.toUInt32 <<< 8) ||| b[off + i + 1]!.toUInt32
    sum := sum + w
    i := i + 2
  if i < len then
    sum := sum + (b[off + i]!.toUInt32 <<< 8)
  return sum

/-- Folds a 32-bit ones'-complement accumulator to its final 16-bit RFC 1071 checksum. -/
def checksumFinish (sum0 : UInt32) : UInt16 := Id.run do
  let mut s := sum0
  while (s >>> 16) != 0 do
    s := (s &&& (0xFFFF : UInt32)) + (s >>> 16)
  return ((s ^^^ (0xFFFF : UInt32)) &&& (0xFFFF : UInt32)).toUInt16

/-- Computes the RFC 1071 internet checksum over `b[off .. off + len)`. -/
def checksum16 (b : ByteArray) (off len : Nat) : UInt16 :=
  checksumFinish (checksumAddSlice 0 b off len)

/-- Computes the UDP checksum over IPv4 pseudo-header + UDP header + payload.
Returns `0xFFFF` when the ones'-complement result is `0` per RFC 768. -/
def udpChecksum (srcIp dstIp : UInt32) (srcPort dstPort : UInt16) (payload : ByteArray) : UInt16 := Id.run do
  let udpLen := (udpHeaderLen + payload.size).toUInt32
  let mut s : UInt32 := 0
  s := s + (srcIp >>> 16) + (srcIp &&& (0xFFFF : UInt32))
  s := s + (dstIp >>> 16) + (dstIp &&& (0xFFFF : UInt32))
  s := s + ipProtoUdp.toUInt32 + udpLen
  s := s + srcPort.toUInt32 + dstPort.toUInt32 + udpLen
  s := checksumAddSlice s payload 0 payload.size
  let c := checksumFinish s
  return if c == 0 then 0xFFFF else c

/-- Builds a complete Ethernet II + IPv4 + UDP frame carrying `payload`. -/
def buildUdpFrame (srcMac dstMac : MacAddr) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) (ipId : UInt16) (payload : ByteArray) : ByteArray := Id.run do
  let totalIpLen := (ipv4HeaderLen + udpHeaderLen + payload.size).toUInt16
  let udpLen := (udpHeaderLen + payload.size).toUInt16
  let mut out := ByteArray.emptyWithCapacity (ethHeaderLen + ipv4HeaderLen + udpHeaderLen + payload.size)
  -- Ethernet II header (14 bytes)
  out := MacAddr.pushTo out dstMac
  out := MacAddr.pushTo out srcMac
  out := pushBe16 out etherTypeIpv4
  -- IPv4 header (20 bytes, checksum initially 0 at bytes 24..26)
  let ipStart := out.size
  out := out.push 0x45               -- version 4, IHL 5
  out := out.push 0x00               -- DSCP/ECN
  out := pushBe16 out totalIpLen     -- total length
  out := pushBe16 out ipId           -- identification
  out := pushBe16 out 0x4000         -- DF flag, fragment offset 0
  out := out.push 64                 -- TTL
  out := out.push ipProtoUdp         -- protocol = UDP (17)
  out := pushBe16 out 0              -- header checksum placeholder
  out := pushBe32 out srcIp
  out := pushBe32 out dstIp
  let ipCsum := checksum16 out ipStart ipv4HeaderLen
  out := out.set! (ipStart + 10) (ipCsum >>> 8).toUInt8
  out := out.set! (ipStart + 11) ipCsum.toUInt8
  -- UDP header (8 bytes)
  let uCsum := udpChecksum srcIp dstIp srcPort dstPort payload
  out := pushBe16 out srcPort
  out := pushBe16 out dstPort
  out := pushBe16 out udpLen
  out := pushBe16 out uCsum
  -- Payload
  out := out ++ payload
  return out

structure ParsedUdp where
  srcMac : MacAddr
  dstMac : MacAddr
  srcIp : UInt32
  dstIp : UInt32
  srcPort : UInt16
  dstPort : UInt16
  payload : ByteArray
  deriving Inhabited

/-- Parses and validates an Ethernet II + IPv4 + UDP frame (`verifyChecksum` checks both IPv4
header checksum and non-zero UDP checksum). -/
def parseUdpFrame (frame : ByteArray) (verifyChecksum : Bool) : Option ParsedUdp := Id.run do
  if frame.size < minUdpFrameLen then return none
  if be16 frame 12 != etherTypeIpv4 then return none
  let vihl := frame[14]!
  if (vihl >>> 4) != 4 then return none
  let ihl := (vihl &&& 0x0F).toNat * 4
  if ihl < ipv4HeaderLen || ethHeaderLen + ihl + udpHeaderLen > frame.size then return none
  let totalLen := (be16 frame 16).toNat
  if totalLen < ihl + udpHeaderLen || ethHeaderLen + totalLen > frame.size then return none
  -- Reject fragmented IPv4 packets (MF bit or non-zero fragment offset)
  let frag := be16 frame 20
  if (frag &&& 0x3FFF) != 0 then return none
  if frame[23]! != ipProtoUdp then return none
  if verifyChecksum && checksum16 frame ethHeaderLen ihl != 0 then return none
  let srcIp := be32 frame 26
  let dstIp := be32 frame 30
  let udpOff := ethHeaderLen + ihl
  let srcPort := be16 frame udpOff
  let dstPort := be16 frame (udpOff + 2)
  let udpLen := (be16 frame (udpOff + 4)).toNat
  let udpCsum := be16 frame (udpOff + 6)
  if udpLen < udpHeaderLen || udpOff + udpLen > ethHeaderLen + totalLen then return none
  let payload := frame.extract (udpOff + udpHeaderLen) (udpOff + udpLen)
  if verifyChecksum && udpCsum != 0 then
    let mut s : UInt32 := 0
    s := s + (srcIp >>> 16) + (srcIp &&& (0xFFFF : UInt32))
    s := s + (dstIp >>> 16) + (dstIp &&& (0xFFFF : UInt32))
    s := s + ipProtoUdp.toUInt32 + udpLen.toUInt32
    s := checksumAddSlice s frame udpOff udpLen
    if checksumFinish s != 0 then return none
  let dstMac := MacAddr.ofBytes frame 0
  let srcMac := MacAddr.ofBytes frame 6
  return some ⟨srcMac, dstMac, srcIp, dstIp, srcPort, dstPort, payload⟩

-- ------------------------------------------------------------------ ARP (RFC 826)

structure ArpPacket where
  oper : UInt16      -- 1 = request, 2 = reply
  senderMac : MacAddr
  senderIp : UInt32
  targetMac : MacAddr
  targetIp : UInt32
  deriving Inhabited

def parseArpFrame (frame : ByteArray) : Option ArpPacket := Id.run do
  if frame.size < minArpFrameLen then return none
  if be16 frame 12 != etherTypeArp then return none
  if be16 frame 14 != 1 || be16 frame 16 != etherTypeIpv4 then return none
  if frame[18]! != 6 || frame[19]! != 4 then return none
  let oper := be16 frame 20
  let senderMac := MacAddr.ofBytes frame 22
  let senderIp := be32 frame 28
  let targetMac := MacAddr.ofBytes frame 32
  let targetIp := be32 frame 38
  return some ⟨oper, senderMac, senderIp, targetMac, targetIp⟩

/-- Builds an Ethernet II ARP reply (padded to 60 bytes minimum Ethernet frame size). -/
def buildArpReply (ourMac : MacAddr) (ourIp : UInt32) (reqMac : MacAddr) (reqIp : UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 60
  out := MacAddr.pushTo out reqMac
  out := MacAddr.pushTo out ourMac
  out := pushBe16 out etherTypeArp
  out := pushBe16 out 1               -- HTYPE = Ethernet
  out := pushBe16 out etherTypeIpv4   -- PTYPE = IPv4
  out := out.push 6 |>.push 4         -- HLEN = 6, PLEN = 4
  out := pushBe16 out 2               -- OPER = Reply
  out := MacAddr.pushTo out ourMac
  out := pushBe32 out ourIp
  out := MacAddr.pushTo out reqMac
  out := pushBe32 out reqIp
  while out.size < 60 do
    out := out.push 0
  return out

end Packet
end Net
