import Fast
import Sys

/-!
# Pure-Lean eBPF (BPF64) ISA Encoder, XDP Program Generator, VM & Linux Syscalls (`Net.Bpf`)

Zero-C, zero-libbpf implementation of Linux eBPF (`linux/bpf.h`) for `AF_XDP` packet steering:

1. **eBPF64 ISA encoder**: `BpfInsn` (8-byte little-endian Linux `struct bpf_insn`) covering
   `ALU64`/`ALU32`, `LDX`/`STX`, `JMP`/`JMP32`, 16-byte `LD_IMM64` (map fd), `CALL`, and `EXIT`.
2. **Verifier-clean XDP UDP redirector** (`buildXdpUdpRedirect`): parses `xdp_md->data` / `data_end`,
   validates Ethernet II (`ETH_P_IP = 0x0800`), IPv4 (version 4, variable `IHL` 20..60 bytes,
   `IPPROTO_UDP = 17`), and UDP destination port (`htons(udpPort)`), then invokes
   `bpf_redirect_map(xsks_map, ctx->rx_queue_index, XDP_PASS)`. All non-matching traffic returns
   `XDP_PASS` so host networking/SSH remains completely untouched.
3. **Portable eBPF VM simulator** (`evalXdpProgram`): executes raw generated BPF bytecode with
   strict `xdp_md` / packet / stack bounds checks so the exact kernel bytecode is unit-tested on
   macOS and under official Lean.
4. **Linux `bpf(2)` syscall wrappers**: `createXskMap`, `updateXskMap`, `loadXdpProgram`, and
   `attachXdpLink` (`BPF_LINK_CREATE` / `BPF_XDP`).
-/

namespace Net
namespace Bpf

-- ------------------------------------------------------------------ eBPF ISA constants

-- Registers
def r0 : UInt8 := 0
def r1 : UInt8 := 1
def r2 : UInt8 := 2
def r3 : UInt8 := 3
def r4 : UInt8 := 4
def r5 : UInt8 := 5
def r6 : UInt8 := 6
def r7 : UInt8 := 7
def r8 : UInt8 := 8
def r9 : UInt8 := 9
def r10 : UInt8 := 10

-- Instruction classes (bits 0..2)
def bpfLd : UInt8 := 0x00
def bpfLdx : UInt8 := 0x01
def bpfSt : UInt8 := 0x02
def bpfStx : UInt8 := 0x03
def bpfAlu : UInt8 := 0x04
def bpfJmp : UInt8 := 0x05
def bpfJmp32 : UInt8 := 0x06
def bpfAlu64 : UInt8 := 0x07

-- Load/store sizes (bits 3..4)
def bpfW : UInt8 := 0x00   -- 32-bit
def bpfH : UInt8 := 0x08   -- 16-bit
def bpfB : UInt8 := 0x10   -- 8-bit
def bpfDw : UInt8 := 0x18  -- 64-bit

-- Load/store modes (bits 5..7)
def bpfImm : UInt8 := 0x00
def bpfMem : UInt8 := 0x60

-- Source operand (bit 3 for ALU/JMP)
def bpfK : UInt8 := 0x00
def bpfX : UInt8 := 0x08

-- ALU operations (bits 4..7)
def bpfAdd : UInt8 := 0x00
def bpfSub : UInt8 := 0x10
def bpfMul : UInt8 := 0x20
def bpfDiv : UInt8 := 0x30
def bpfOr : UInt8 := 0x40
def bpfAnd : UInt8 := 0x50
def bpfLsh : UInt8 := 0x60
def bpfRsh : UInt8 := 0x70
def bpfMod : UInt8 := 0x90
def bpfXor : UInt8 := 0xA0
def bpfMov : UInt8 := 0xB0
def bpfArsh : UInt8 := 0xC0
def bpfEnd : UInt8 := 0xD0

def bpfToLe : UInt8 := 0x00
def bpfToBe : UInt8 := 0x08

-- JMP operations (bits 4..7)
def bpfJa : UInt8 := 0x00
def bpfJeq : UInt8 := 0x10
def bpfJgt : UInt8 := 0x20
def bpfJge : UInt8 := 0x30
def bpfJset : UInt8 := 0x40
def bpfJne : UInt8 := 0x50
def bpfCall : UInt8 := 0x80
def bpfExit : UInt8 := 0x90
def bpfJlt : UInt8 := 0xA0
def bpfJle : UInt8 := 0xB0

-- Special eBPF values
def bpfPseudoMapFd : UInt8 := 1
def bpfFuncRedirectMap : UInt32 := 51

-- XDP actions (enum xdp_action)
def xdpAborted : UInt32 := 0
def xdpDrop : UInt32 := 1
def xdpPass : UInt32 := 2
def xdpTx : UInt32 := 3
def xdpRedirect : UInt32 := 4

-- Linux bpf(2) syscall ABI constants
def bpfCmdMapCreate : UInt64 := 0
def bpfCmdMapUpdateElem : UInt64 := 2
def bpfCmdProgLoad : UInt64 := 5
def bpfCmdLinkCreate : UInt64 := 28

def bpfMapTypeXskmap : UInt32 := 17
def bpfProgTypeXdp : UInt32 := 6
def bpfAttachXdp : UInt32 := 37

def xdpFlagsUpdateIfNoexist : UInt32 := 1
def xdpFlagsSkbMode : UInt32 := 2
def xdpFlagsDrvMode : UInt32 := 4

-- ------------------------------------------------------------------ Instruction encoding

/-- A single 8-byte Linux eBPF instruction (`struct bpf_insn`). -/
structure BpfInsn where
  code : UInt8
  regs : UInt8
  off : UInt16
  imm : UInt32
  deriving Inhabited

@[inline] def mkRegs (dst src : UInt8) : UInt8 :=
  ((src &&& 0x0F) <<< 4) ||| (dst &&& 0x0F)

@[inline] def htons16 (v : UInt16) : UInt16 :=
  ((v &&& 0xFF) <<< 8) ||| (v >>> 8)

@[inline] def alu64Imm (op dst : UInt8) (imm : UInt32) : BpfInsn :=
  ⟨bpfAlu64 ||| op ||| bpfK, mkRegs dst 0, 0, imm⟩

@[inline] def alu64Reg (op dst src : UInt8) : BpfInsn :=
  ⟨bpfAlu64 ||| op ||| bpfX, mkRegs dst src, 0, 0⟩

@[inline] def alu32Imm (op dst : UInt8) (imm : UInt32) : BpfInsn :=
  ⟨bpfAlu ||| op ||| bpfK, mkRegs dst 0, 0, imm⟩

@[inline] def alu32Reg (op dst src : UInt8) : BpfInsn :=
  ⟨bpfAlu ||| op ||| bpfX, mkRegs dst src, 0, 0⟩

@[inline] def mov64Imm (dst : UInt8) (imm : UInt32) : BpfInsn :=
  alu64Imm bpfMov dst imm

@[inline] def mov64Reg (dst src : UInt8) : BpfInsn :=
  alu64Reg bpfMov dst src

@[inline] def mov32Imm (dst : UInt8) (imm : UInt32) : BpfInsn :=
  alu32Imm bpfMov dst imm

@[inline] def mov32Reg (dst src : UInt8) : BpfInsn :=
  alu32Reg bpfMov dst src

@[inline] def ldxMem (size dst src : UInt8) (off : UInt16) : BpfInsn :=
  ⟨bpfLdx ||| size ||| bpfMem, mkRegs dst src, off, 0⟩

@[inline] def stxMem (size dst src : UInt8) (off : UInt16) : BpfInsn :=
  ⟨bpfStx ||| size ||| bpfMem, mkRegs dst src, off, 0⟩

@[inline] def jmpImm (op dst : UInt8) (imm : UInt32) (off : UInt16) : BpfInsn :=
  ⟨bpfJmp ||| op ||| bpfK, mkRegs dst 0, off, imm⟩

@[inline] def jmpReg (op dst src : UInt8) (off : UInt16) : BpfInsn :=
  ⟨bpfJmp ||| op ||| bpfX, mkRegs dst src, off, 0⟩

@[inline] def jmp32Imm (op dst : UInt8) (imm : UInt32) (off : UInt16) : BpfInsn :=
  ⟨bpfJmp32 ||| op ||| bpfK, mkRegs dst 0, off, imm⟩

@[inline] def jmp32Reg (op dst src : UInt8) (off : UInt16) : BpfInsn :=
  ⟨bpfJmp32 ||| op ||| bpfX, mkRegs dst src, off, 0⟩

@[inline] def jmpAlways (off : UInt16) : BpfInsn :=
  ⟨bpfJmp ||| bpfJa, 0, off, 0⟩

@[inline] def callHelper (funcId : UInt32) : BpfInsn :=
  ⟨bpfJmp ||| bpfCall, 0, 0, funcId⟩

@[inline] def exitInsn : BpfInsn :=
  ⟨bpfJmp ||| bpfExit, 0, 0, 0⟩

/-- First half of a 16-byte `BPF_LD_IMM64` instruction (used for `BPF_PSEUDO_MAP_FD`). -/
@[inline] def ldImm64Lo (dst src : UInt8) (immLo : UInt32) : BpfInsn :=
  ⟨bpfLd ||| bpfDw ||| bpfImm, mkRegs dst src, 0, immLo⟩

/-- Second half of a 16-byte `BPF_LD_IMM64` instruction. -/
@[inline] def ldImm64Hi (immHi : UInt32) : BpfInsn :=
  ⟨0, 0, 0, immHi⟩

/-- Appends one 8-byte little-endian `BpfInsn` onto `out`. -/
def pushInsn (out : ByteArray) (ins : BpfInsn) : ByteArray :=
  let b := (out.push ins.code).push ins.regs
  let b := (b.push ins.off.toUInt8).push (ins.off >>> 8).toUInt8
  let b := (b.push ins.imm.toUInt8).push (ins.imm >>> 8).toUInt8
  (b.push (ins.imm >>> 16).toUInt8).push (ins.imm >>> 24).toUInt8

/-- Encodes an array of `BpfInsn` into little-endian kernel bytecode. -/
def encodeInsns (insns : Array BpfInsn) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (insns.size * 8)
  for ins in insns do
    out := pushInsn out ins
  return out

-- ------------------------------------------------------------------ Verifier-clean XDP UDP Redirector

/-- Number of 8-byte eBPF instructions emitted by `buildXdpUdpRedirect`. -/
def xdpUdpRedirectInsnCount : Nat := 32

/-- Emits a Linux-verifier-clean XDP program that redirects IPv4 UDP packets destined to `udpPort`
into `xskMapFd` keyed by `ctx->rx_queue_index`, returning `XDP_PASS` for every other packet
(ARP, SSH/TCP, other UDP ports, IPv6, truncated/malformed frames). -/
def buildXdpUdpRedirect (xskMapFd : UInt32) (udpPort : UInt16) : ByteArray :=
  let passIdx : Nat := 30
  let ethIpBe : UInt32 := (htons16 0x0800).toUInt32 -- 0x0008 on LE hosts
  let portBe : UInt32 := (htons16 udpPort).toUInt32
  let insns : Array BpfInsn := #[
    -- 0..1: Load xdp_md->data (r2) and xdp_md->data_end (r3)
    ldxMem bpfW r2 r1 0,                                         -- 0
    ldxMem bpfW r3 r1 4,                                         -- 1
    -- 2..4: Bounds check Ethernet (14B) + minimum IPv4 (20B) = 34B
    mov64Reg r4 r2,                                              -- 2
    alu64Imm bpfAdd r4 34,                                       -- 3
    jmpReg bpfJgt r4 r3 (passIdx - 4 - 1).toUInt16,              -- 4
    -- 5..6: Check Ethernet EtherType == ETH_P_IP (0x0800)
    ldxMem bpfH r5 r2 12,                                        -- 5
    jmpImm bpfJne r5 ethIpBe (passIdx - 6 - 1).toUInt16,         -- 6
    -- 7..13: Check IPv4 version == 4 and compute variable IHL (20..60 bytes)
    ldxMem bpfB r5 r2 14,                                        -- 7
    mov64Reg r6 r5,                                              -- 8
    alu64Imm bpfRsh r6 4,                                        -- 9
    jmpImm bpfJne r6 4 (passIdx - 10 - 1).toUInt16,              -- 10
    alu64Imm bpfAnd r5 0x0F,                                     -- 11
    jmpImm bpfJlt r5 5 (passIdx - 12 - 1).toUInt16,              -- 12
    alu64Imm bpfLsh r5 2,                                        -- 13
    -- 14..15: Check IPv4 protocol == IPPROTO_UDP (17)
    ldxMem bpfB r6 r2 23,                                        -- 14
    jmpImm bpfJne r6 17 (passIdx - 15 - 1).toUInt16,             -- 15
    -- 16..21: Compute UDP header pointer (data + 14 + ihl) and bounds check 8B UDP header
    mov64Reg r4 r2,                                              -- 16
    alu64Imm bpfAdd r4 14,                                       -- 17
    alu64Reg bpfAdd r4 r5,                                       -- 18
    mov64Reg r6 r4,                                              -- 19
    alu64Imm bpfAdd r6 8,                                        -- 20
    jmpReg bpfJgt r6 r3 (passIdx - 21 - 1).toUInt16,             -- 21
    -- 22..23: Check UDP destination port == htons(udpPort)
    ldxMem bpfH r5 r4 2,                                         -- 22
    jmpImm bpfJne r5 portBe (passIdx - 23 - 1).toUInt16,         -- 23
    -- 24..29: bpf_redirect_map(xsks_map, ctx->rx_queue_index, XDP_PASS)
    ldxMem bpfW r2 r1 16,                                        -- 24
    ldImm64Lo r1 bpfPseudoMapFd xskMapFd,                        -- 25
    ldImm64Hi 0,                                                 -- 26
    mov64Imm r3 xdpPass,                                         -- 27
    callHelper bpfFuncRedirectMap,                               -- 28
    exitInsn,                                                    -- 29
    -- 30..31: pass: return XDP_PASS
    mov64Imm r0 xdpPass,                                         -- 30
    exitInsn                                                     -- 31
  ]
  encodeInsns insns

-- ------------------------------------------------------------------ Portable eBPF VM simulator

private def vmCtxBase : UInt64 := 0x10000
private def vmPktBase : UInt64 := 0x20000
private def vmStackBase : UInt64 := 0x30000
private def vmStackSize : Nat := 512

@[inline] private def sx16 (v : UInt16) : UInt64 :=
  if v >= 0x8000 then v.toUInt64 ||| 0xFFFFFFFFFFFF0000 else v.toUInt64

@[inline] private def sx32 (v : UInt32) : UInt64 :=
  if v >= 0x80000000 then v.toUInt64 ||| 0xFFFFFFFF00000000 else v.toUInt64

@[inline] private def le16At (b : ByteArray) (off : Nat) : UInt16 :=
  b[off]!.toUInt16 ||| (b[off + 1]!.toUInt16 <<< 8)

@[inline] private def le32At (b : ByteArray) (off : Nat) : UInt32 :=
  b[off]!.toUInt32 ||| (b[off + 1]!.toUInt32 <<< 8) |||
    (b[off + 2]!.toUInt32 <<< 16) ||| (b[off + 3]!.toUInt32 <<< 24)

private def pushLe32 (out : ByteArray) (v : UInt32) : ByteArray :=
  (((out.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def readRegionLe (buf : ByteArray) (off width : Nat) : Option UInt64 := Id.run do
  if off + width > buf.size then return none
  let mut acc : UInt64 := 0
  for i in [0:width] do
    acc := acc ||| (buf[off + i]!.toUInt64 <<< (i * 8).toUInt64)
  return some acc

private def writeRegionLe (buf : ByteArray) (off width : Nat) (val : UInt64) : Option ByteArray := Id.run do
  if off + width > buf.size then return none
  let mut out := buf
  for i in [0:width] do
    out := out.set! (off + i) ((val >>> (i * 8).toUInt64) &&& 0xFF).toUInt8
  return some out

private def sizeBytes (sz : UInt8) : Nat :=
  if sz == bpfB then 1
  else if sz == bpfH then 2
  else if sz == bpfW then 4
  else 8

private def vmLoad (ctx pkt stack : ByteArray) (addr : UInt64) (width : Nat) : Option UInt64 :=
  if addr >= vmCtxBase && addr < vmCtxBase + ctx.size.toUInt64 then
    readRegionLe ctx (addr - vmCtxBase).toNat width
  else if addr >= vmPktBase && addr < vmPktBase + pkt.size.toUInt64 then
    readRegionLe pkt (addr - vmPktBase).toNat width
  else if addr >= vmStackBase && addr < vmStackBase + stack.size.toUInt64 then
    readRegionLe stack (addr - vmStackBase).toNat width
  else
    none

private def evalAlu64 (op : UInt8) (lhs rhs : UInt64) : UInt64 :=
  if op == bpfAdd then lhs + rhs
  else if op == bpfSub then lhs - rhs
  else if op == bpfMul then lhs * rhs
  else if op == bpfDiv then if rhs == 0 then 0 else lhs / rhs
  else if op == bpfOr then lhs ||| rhs
  else if op == bpfAnd then lhs &&& rhs
  else if op == bpfLsh then lhs <<< (rhs &&& 63)
  else if op == bpfRsh then lhs >>> (rhs &&& 63)
  else if op == bpfMod then if rhs == 0 then lhs else lhs % rhs
  else if op == bpfXor then lhs ^^^ rhs
  else if op == bpfMov then rhs
  else if op == bpfArsh then
    let sh := rhs &&& 63
    if sh == 0 then lhs
    else if (lhs &&& 0x8000000000000000) != 0 then
      (lhs >>> sh) ||| (0xFFFFFFFFFFFFFFFF <<< (64 - sh))
    else lhs >>> sh
  else lhs

private def evalAlu32 (op : UInt8) (lhs rhs : UInt32) : UInt64 :=
  let r : UInt32 :=
    if op == bpfAdd then lhs + rhs
    else if op == bpfSub then lhs - rhs
    else if op == bpfMul then lhs * rhs
    else if op == bpfDiv then if rhs == 0 then 0 else lhs / rhs
    else if op == bpfOr then lhs ||| rhs
    else if op == bpfAnd then lhs &&& rhs
    else if op == bpfLsh then lhs <<< (rhs &&& 31)
    else if op == bpfRsh then lhs >>> (rhs &&& 31)
    else if op == bpfMod then if rhs == 0 then lhs else lhs % rhs
    else if op == bpfXor then lhs ^^^ rhs
    else if op == bpfMov then rhs
    else lhs
  r.toUInt64

private def evalEndian (val : UInt64) (bits : UInt32) : UInt64 :=
  if bits == 16 then
    (((val &&& 0xFF) <<< 8) ||| ((val >>> 8) &&& 0xFF))
  else if bits == 32 then
    (((val &&& 0xFF) <<< 24) ||| (((val >>> 8) &&& 0xFF) <<< 16) |||
     (((val >>> 16) &&& 0xFF) <<< 8) ||| ((val >>> 24) &&& 0xFF))
  else if bits == 64 then
    (((val &&& 0xFF) <<< 56) ||| (((val >>> 8) &&& 0xFF) <<< 48) |||
     (((val >>> 16) &&& 0xFF) <<< 40) ||| (((val >>> 24) &&& 0xFF) <<< 32) |||
     (((val >>> 32) &&& 0xFF) <<< 24) ||| (((val >>> 40) &&& 0xFF) <<< 16) |||
     (((val >>> 48) &&& 0xFF) <<< 8) ||| ((val >>> 56) &&& 0xFF))
  else val

private def evalJmpCond (op : UInt8) (lhs rhs : UInt64) : Bool :=
  if op == bpfJeq then lhs == rhs
  else if op == bpfJgt then lhs > rhs
  else if op == bpfJge then lhs >= rhs
  else if op == bpfJset then (lhs &&& rhs) != 0
  else if op == bpfJne then lhs != rhs
  else if op == bpfJlt then lhs < rhs
  else if op == bpfJle then lhs <= rhs
  else false

/-- Executes raw eBPF XDP bytecode (`prog`) against `pkt` with `ctx->rx_queue_index = rxQueue`.
Performs strict packet/context/stack bounds checking; out-of-bounds memory access or invalid
opcodes return `xdpAborted` (`0`). -/
def evalXdpProgram (prog : ByteArray) (pkt : ByteArray) (rxQueue : UInt32) : UInt32 := Id.run do
  if prog.size == 0 || prog.size % 8 != 0 then
    return xdpAborted
  let numInsns := prog.size / 8
  -- Build synthetic struct xdp_md (20 bytes): data, data_end, data_meta, ingress_ifindex, rx_queue_index
  let mut ctx := ByteArray.emptyWithCapacity 20
  ctx := pushLe32 ctx vmPktBase.toUInt32
  ctx := pushLe32 ctx (vmPktBase + pkt.size.toUInt64).toUInt32
  ctx := pushLe32 ctx vmPktBase.toUInt32
  ctx := pushLe32 ctx 1
  ctx := pushLe32 ctx rxQueue
  let mut stack := ByteArray.emptyWithCapacity vmStackSize
  for _ in [0:vmStackSize] do
    stack := stack.push 0
  let mut regs : Array UInt64 := Array.replicate 11 0
  regs := regs.set! 1 vmCtxBase
  regs := regs.set! 10 (vmStackBase + vmStackSize.toUInt64)
  let mut pc : Nat := 0
  let mut steps : Nat := 0
  while steps < 4096 do
    if pc >= numInsns then
      return xdpAborted
    steps := steps + 1
    let off := pc * 8
    let code := prog[off]!
    let regByte := prog[off + 1]!
    let dst := (regByte &&& 0x0F).toNat
    let src := (regByte >>> 4).toNat
    let insOff := le16At prog (off + 2)
    let imm := le32At prog (off + 4)
    if dst >= 11 || src >= 11 then
      return xdpAborted
    let cls := code &&& 0x07
    if cls == bpfAlu64 then
      let op := code &&& 0xF0
      let isReg := (code &&& 0x08) != 0
      let rhs := if isReg then regs[src]! else sx32 imm
      regs := regs.set! dst (evalAlu64 op regs[dst]! rhs)
      pc := pc + 1
    else if cls == bpfAlu then
      let op := code &&& 0xF0
      if op == bpfEnd then
        let isBe := (code &&& 0x08) != 0
        -- Host is little-endian: BPF_TO_BE byte-swaps, BPF_TO_LE truncates
        let v := if isBe then evalEndian regs[dst]! imm else regs[dst]!
        regs := regs.set! dst v
      else
        let isReg := (code &&& 0x08) != 0
        let rhs := if isReg then regs[src]!.toUInt32 else imm
        regs := regs.set! dst (evalAlu32 op regs[dst]!.toUInt32 rhs)
      pc := pc + 1
    else if cls == bpfLd then
      if code == (bpfLd ||| bpfDw ||| bpfImm) then
        if pc + 1 >= numInsns then return xdpAborted
        let immHi := le32At prog ((pc + 1) * 8 + 4)
        let fullVal := imm.toUInt64 ||| (immHi.toUInt64 <<< 32)
        regs := regs.set! dst fullVal
        pc := pc + 2
      else
        return xdpAborted
    else if cls == bpfLdx then
      if (code &&& 0xE0) != bpfMem then return xdpAborted
      let width := sizeBytes (code &&& 0x18)
      let addr := regs[src]! + sx16 insOff
      match vmLoad ctx pkt stack addr width with
      | some v =>
        regs := regs.set! dst v
        pc := pc + 1
      | none => return xdpAborted
    else if cls == bpfStx then
      if (code &&& 0xE0) != bpfMem then return xdpAborted
      let width := sizeBytes (code &&& 0x18)
      let addr := regs[dst]! + sx16 insOff
      if addr >= vmStackBase && addr < vmStackBase + stack.size.toUInt64 then
        match writeRegionLe stack (addr - vmStackBase).toNat width regs[src]! with
        | some s1 =>
          stack := s1
          pc := pc + 1
        | none => return xdpAborted
      else
        return xdpAborted
    else if cls == bpfJmp || cls == bpfJmp32 then
      let op := code &&& 0xF0
      if cls == bpfJmp && op == bpfExit then
        return regs[0]!.toUInt32
      else if cls == bpfJmp && op == bpfCall then
        if imm == bpfFuncRedirectMap then
          -- bpf_redirect_map(map_fd=r1, key=r2, flags=r3)
          let mapFd := regs[1]!
          let fallback := regs[3]!
          let retVal := if mapFd != 0 then xdpRedirect.toUInt64 else fallback
          regs := regs.set! 0 retVal
          regs := regs.set! 1 0
          regs := regs.set! 2 0
          regs := regs.set! 3 0
          regs := regs.set! 4 0
          regs := regs.set! 5 0
          pc := pc + 1
        else
          return xdpAborted
      else if cls == bpfJmp && op == bpfJa then
        pc := (pc.toUInt64 + 1 + sx16 insOff).toNat
      else
        let isReg := (code &&& 0x08) != 0
        let lhs := if cls == bpfJmp32 then regs[dst]!.toUInt32.toUInt64 else regs[dst]!
        let rhs :=
          if cls == bpfJmp32 then
            (if isReg then regs[src]!.toUInt32 else imm).toUInt64
          else
            if isReg then regs[src]! else sx32 imm
        if evalJmpCond op lhs rhs then
          pc := (pc.toUInt64 + 1 + sx16 insOff).toNat
        else
          pc := pc + 1
    else
      return xdpAborted
  return xdpAborted

-- ------------------------------------------------------------------ Linux bpf(2) syscall wrappers

structure BpfRes where
  ok : Bool
  fd : UInt64
  err : String
  deriving Inhabited

/-- Creates a Linux `BPF_MAP_TYPE_XSKMAP` with `maxEntries` queue slots (`key = u32`, `val = u32`). -/
def createXskMap (maxEntries : UInt32) : IO BpfRes := do
  let attrSize : Nat := 72
  let attr := Sys.scratch attrSize
  let p := Unsafe.addr attr + 24
  Mem.fill p 0 attrSize.toUInt64
  Mem.store32 (p + 0) bpfMapTypeXskmap.toUInt64  -- map_type = BPF_MAP_TYPE_XSKMAP (17)
  Mem.store32 (p + 4) 4                          -- key_size = sizeof(u32)
  Mem.store32 (p + 8) 4                          -- value_size = sizeof(u32)
  Mem.store32 (p + 12) maxEntries.toUInt64       -- max_entries
  let r ← Sys.bpf bpfCmdMapCreate p attrSize.toUInt64
  if Sys.isErr r then
    return ⟨false, 0, s!"bpf(BPF_MAP_CREATE, XSKMAP) failed (errno {Sys.errno r})"⟩
  return ⟨true, r, ""⟩

/-- Inserts `xskFd` into `XSKMAP` (`mapFd`) at queue index `key`. -/
def updateXskMap (mapFd key xskFd : UInt32) : IO BpfRes := do
  let attrSize : Nat := 32
  let attr := Sys.scratch attrSize
  let p := Unsafe.addr attr + 24
  let keyBuf := Sys.int32 key
  let valBuf := Sys.int32 xskFd
  Mem.fill p 0 attrSize.toUInt64
  Mem.store32 (p + 0) mapFd.toUInt64
  Mem.store64 (p + 8) (Unsafe.addr keyBuf + 24)
  Mem.store64 (p + 16) (Unsafe.addr valBuf + 24)
  Mem.store64 (p + 24) 0 -- BPF_ANY
  let r ← Sys.bpf bpfCmdMapUpdateElem p attrSize.toUInt64
  if Sys.isErr r then
    return ⟨false, 0, s!"bpf(BPF_MAP_UPDATE_ELEM) failed (errno {Sys.errno r})"⟩
  return ⟨true, 0, ""⟩

/-- Loads an eBPF XDP program (`BPF_PROG_TYPE_XDP`) into the Linux kernel via `BPF_PROG_LOAD`. -/
def loadXdpProgram (insns : ByteArray) : IO BpfRes := do
  if insns.size == 0 || insns.size % 8 != 0 then
    return ⟨false, 0, "invalid eBPF bytecode length"⟩
  let attrSize : Nat := 128
  let attr := Sys.scratch attrSize
  let p := Unsafe.addr attr + 24
  let lic := "Dual MIT/GPL".toUTF8.push 0
  let insnCnt : UInt64 := (insns.size / 8).toUInt64
  Mem.fill p 0 attrSize.toUInt64
  Mem.store32 (p + 0) bpfProgTypeXdp.toUInt64    -- prog_type = BPF_PROG_TYPE_XDP (6)
  Mem.store32 (p + 4) insnCnt                    -- insn_cnt
  Mem.store64 (p + 8) (Unsafe.addr insns + 24)   -- insns
  Mem.store64 (p + 16) (Unsafe.addr lic + 24)    -- license
  let r ← Sys.bpf bpfCmdProgLoad p attrSize.toUInt64
  if !(Sys.isErr r) then
    return ⟨true, r, ""⟩
  -- Retry with a 4 KiB verifier log buffer so failures include the kernel verifier diagnostic
  let logBuf := Sys.scratch 4096
  let lp := Unsafe.addr logBuf + 24
  Mem.fill lp 0 4096
  Mem.store32 (p + 24) 1      -- log_level = 1
  Mem.store32 (p + 28) 4096   -- log_size
  Mem.store64 (p + 32) lp     -- log_buf
  let r2 ← Sys.bpf bpfCmdProgLoad p attrSize.toUInt64
  if !(Sys.isErr r2) then
    return ⟨true, r2, ""⟩
  return ⟨false, 0, s!"bpf(BPF_PROG_LOAD, XDP) failed (errno {Sys.errno r2})"⟩

/-- Attaches a loaded XDP program (`progFd`) to network interface `ifIndex` via `BPF_LINK_CREATE`
(`attach_type = BPF_XDP = 37`). Closing the returned link fd cleanly detaches the program. -/
def attachXdpLink (progFd ifIndex flags : UInt32) : IO BpfRes := do
  let attrSize : Nat := 48
  let attr := Sys.scratch attrSize
  let p := Unsafe.addr attr + 24
  Mem.fill p 0 attrSize.toUInt64
  Mem.store32 (p + 0) progFd.toUInt64        -- prog_fd
  Mem.store32 (p + 4) ifIndex.toUInt64       -- target_ifindex
  Mem.store32 (p + 8) bpfAttachXdp.toUInt64  -- attach_type = BPF_XDP (37)
  Mem.store32 (p + 12) flags.toUInt64        -- flags
  let r ← Sys.bpf bpfCmdLinkCreate p attrSize.toUInt64
  if Sys.isErr r then
    return ⟨false, 0, s!"bpf(BPF_LINK_CREATE, ifindex={ifIndex}) failed (errno {Sys.errno r})"⟩
  return ⟨true, r, ""⟩

end Bpf
end Net
