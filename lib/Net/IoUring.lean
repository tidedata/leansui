import Fast
import Sys

/-!
# Linux `io_uring` Batched Async Ring Engine (`Net.IoUring`)

Pure-Lean implementation of Linux `io_uring` (`linux/io_uring.h`) using raw syscalls
(`io_uring_setup` = 425, `io_uring_enter` = 426, `io_uring_register` = 427) and 32-bit
acquire/release atomics (`Mem.loadAcquire32` / `Mem.storeRelease32`) over kernel-shared SQ/CQ
memory-mapped rings — zero libc, zero liburing:

- Works on **any NIC** and **without root privileges** on Linux >= 5.6 (the primary fallback when
  `AF_XDP` is unavailable or unprivileged).
- Supports `IORING_FEAT_SINGLE_MMAP`, optional `IORING_SETUP_SQPOLL` with automatic fallback to
  standard submission, batched `IORING_OP_SENDMSG` / `IORING_OP_RECVMSG` for UDP/QUIC datagrams,
  `IORING_OP_SEND` / `IORING_OP_RECV` for TCP, and `IORING_OP_TIMEOUT` for single-syscall timed waits.
- Pre-allocates a contiguous slab of RX/TX payload buffers + `msghdr` + `iovec` + `sockaddr_in`
  descriptors so batched packet I/O performs zero kernel-struct heap allocations per datagram.
- Includes `createLoopback` for portable in-memory SQ/CQ ring unit testing on both macOS and Linux.
-/

namespace Net
namespace IoUring

-- ------------------------------------------------------------------ Linux io_uring ABI constants

def opNop : UInt8 := 0
def opFsync : UInt8 := 3
def opSendMsg : UInt8 := 9
def opRecvMsg : UInt8 := 10
def opTimeout : UInt8 := 11
def opLinkTimeout : UInt8 := 15
def opRead : UInt8 := 22
def opWrite : UInt8 := 23
def opSend : UInt8 := 26
def opRecv : UInt8 := 27

def regOpPbufRing : UInt64 := 22
def regOpUnregisterPbufRing : UInt64 := 23

def sqeIoLink : UInt8 := 4          -- IOSQE_IO_LINK (1 << 2)
def sqeBufferSelect : UInt8 := 32   -- IOSQE_BUFFER_SELECT (1 << 5)
def recvMultishot : UInt16 := 2     -- IORING_RECV_MULTISHOT (1 << 1)

def cqeFBuffer : UInt32 := 1        -- IORING_CQE_F_BUFFER (1 << 0)
def cqeFMore : UInt32 := 2          -- IORING_CQE_F_MORE (1 << 1)
def cqeBufferShift : UInt32 := 16

def setupSqpoll : UInt32 := 2 -- 1 << 1
def featSingleMmap : UInt32 := 1 -- 1 << 0
def featNodrop : UInt32 := 2 -- 1 << 1

def enterGetEvents : UInt64 := 1
def enterSqWakeup : UInt64 := 2
def sqNeedWakeup : UInt64 := 1

def offSqRing : UInt64 := 0
def offCqRing : UInt64 := 0x80000000
def offSqes : UInt64 := 0x10000000

def paramsSize : Nat := 120
def sqeSize : Nat := 64
def cqeSize : Nat := 16
def iovecSize : Nat := 16
def msghdrSize : Nat := 56
def timespecSize : Nat := 16
def bufRegSize : Nat := 40
def bufEntrySize : Nat := 16

def msgNoSignal : UInt32 := 0x4000

-- ------------------------------------------------------------------ Core Ring

structure Ring where
  fd : UInt64
  loopback : Bool
  sqpoll : Bool
  features : UInt32
  sqMmapBase : UInt64
  sqMmapLen : UInt64
  cqMmapBase : UInt64
  cqMmapLen : UInt64
  sqesBase : UInt64
  sqesLen : UInt64
  singleMmap : Bool
  sqHeadAddr : UInt64
  sqTailAddr : UInt64
  sqMask : UInt32
  sqEntries : UInt32
  sqFlagsAddr : UInt64
  sqArrayAddr : UInt64
  cqHeadAddr : UInt64
  cqTailAddr : UInt64
  cqMask : UInt32
  cqEntries : UInt32
  cqesAddr : UInt64
  sqPending : UInt32
  cachedSqTail : UInt32
  cachedCqHead : UInt32
  deriving Inhabited

def Ring.empty : Ring :=
  ⟨0, false, false, 0, 0, 0, 0, 0, 0, 0, false,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

structure ProbeInfo where
  supported : Bool
  sqpoll : Bool
  features : UInt32
  detail : String
  deriving Inhabited

/-- Probes whether the host kernel supports `io_uring_setup` (and optionally `SQPOLL`). -/
def probeSupport : IO ProbeInfo := do
  let pBuf := Sys.scratch paramsSize
  let p := Unsafe.addr pBuf + 24
  Mem.fill p 0 paramsSize.toUInt64
  let fd ← Sys.ioUringSetup 8 p
  if Sys.isErr fd then
    let e := Sys.errno fd
    let why :=
      if e == 38 then "ENOSYS (not Linux or kernel < 5.1)"
      else if e == 1 || e == 13 then "EPERM (disabled by seccomp/sysctl)"
      else s!"errno {e}"
    return ⟨false, false, 0, why⟩
  let feats := (← Mem.load32 (p + 20)).toUInt32
  Sys.close fd
  -- Also probe SQPOLL availability
  Mem.fill p 0 paramsSize.toUInt64
  Mem.store32 (p + 8) setupSqpoll.toUInt64
  Mem.store32 (p + 16) 1000
  let fd2 ← Sys.ioUringSetup 8 p
  let mut hasSqpoll := false
  if !(Sys.isErr fd2) then
    hasSqpoll := true
    Sys.close fd2
  return ⟨true, hasSqpoll, feats,
          s!"supported (features=0x{feats}, sqpoll={if hasSqpoll then "yes" else "no"})"⟩

structure OpenRingRes where
  ok : Bool
  ring : Ring
  err : String
  deriving Inhabited

/-- Opens a real Linux `io_uring` instance with `entries` SQ slots (power of two). -/
def openRing (entries : UInt32) (trySqpoll : Bool) : IO OpenRingRes := do
  let pBuf := Sys.scratch paramsSize
  let p := Unsafe.addr pBuf + 24
  let mut fd : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut isSqpoll := false
  if trySqpoll then
    Mem.fill p 0 paramsSize.toUInt64
    Mem.store32 (p + 8) setupSqpoll.toUInt64
    Mem.store32 (p + 16) 2000 -- sq_thread_idle = 2000 ms
    let r ← Sys.ioUringSetup entries.toUInt64 p
    if !(Sys.isErr r) then
      fd := r
      isSqpoll := true
  if Sys.isErr fd then
    Mem.fill p 0 paramsSize.toUInt64
    let r ← Sys.ioUringSetup entries.toUInt64 p
    if Sys.isErr r then
      return ⟨false, Ring.empty, s!"io_uring_setup failed (errno {Sys.errno r})"⟩
    fd := r
  let sqEntries := (← Mem.load32 (p + 0)).toUInt32
  let cqEntries := (← Mem.load32 (p + 4)).toUInt32
  let features := (← Mem.load32 (p + 20)).toUInt32
  let sqOffHead ← Mem.load32 (p + 40)
  let sqOffTail ← Mem.load32 (p + 44)
  let sqOffMask ← Mem.load32 (p + 48)
  let sqOffFlags ← Mem.load32 (p + 56)
  let sqOffArray ← Mem.load32 (p + 64)
  let cqOffHead ← Mem.load32 (p + 80)
  let cqOffTail ← Mem.load32 (p + 84)
  let cqOffMask ← Mem.load32 (p + 88)
  let cqOffCqes ← Mem.load32 (p + 100)

  let sqRingSz := sqOffArray + sqEntries.toUInt64 * 4
  let cqRingSz := cqOffCqes + cqEntries.toUInt64 * cqeSize.toUInt64
  let single := (features &&& featSingleMmap) != 0
  let mapSqLen := if single && cqRingSz > sqRingSz then cqRingSz else sqRingSz
  let sqPtr ← Sys.mmapFd mapSqLen 3 0x8001 fd offSqRing
  if Sys.isErr sqPtr then
    Sys.close fd
    return ⟨false, Ring.empty, "io_uring SQ mmap failed"⟩
  let mut cqPtr := sqPtr
  let mut cqLen := mapSqLen
  if !single then
    let rCq ← Sys.mmapFd cqRingSz 3 0x8001 fd offCqRing
    if Sys.isErr rCq then
      Sys.unmap sqPtr mapSqLen
      Sys.close fd
      return ⟨false, Ring.empty, "io_uring CQ mmap failed"⟩
    cqPtr := rCq
    cqLen := cqRingSz
  let sqesLen := sqEntries.toUInt64 * sqeSize.toUInt64
  let sqesPtr ← Sys.mmapFd sqesLen 3 0x8001 fd offSqes
  if Sys.isErr sqesPtr then
    if !single then Sys.unmap cqPtr cqLen
    Sys.unmap sqPtr mapSqLen
    Sys.close fd
    return ⟨false, Ring.empty, "io_uring SQEs mmap failed"⟩

  let sqMask := (← Mem.load32 (sqPtr + sqOffMask)).toUInt32
  let cqMask := (← Mem.load32 (cqPtr + cqOffMask)).toUInt32
  let sqArrayAddr := sqPtr + sqOffArray
  -- Identity SQ indirection array: sq_array[i] = i
  for i in [0:sqEntries.toNat] do
    Mem.store32 (sqArrayAddr + i.toUInt64 * 4) i.toUInt64

  let ring : Ring :=
    ⟨fd, false, isSqpoll, features, sqPtr, mapSqLen, cqPtr, cqLen, sqesPtr, sqesLen, single,
     sqPtr + sqOffHead, sqPtr + sqOffTail, sqMask, sqEntries, sqPtr + sqOffFlags, sqArrayAddr,
     cqPtr + cqOffHead, cqPtr + cqOffTail, cqMask, cqEntries, cqPtr + cqOffCqes, 0, 0, 0⟩
  return ⟨true, ring, ""⟩

def Ring.close (r : Ring) : IO Unit := do
  if r.sqesBase != 0 then Sys.unmap r.sqesBase r.sqesLen
  if !r.singleMmap && r.cqMmapBase != 0 then Sys.unmap r.cqMmapBase r.cqMmapLen
  if r.sqMmapBase != 0 then Sys.unmap r.sqMmapBase r.sqMmapLen
  if !r.loopback && r.fd != 0 then Sys.close r.fd

/-- Acquires the next free 64-byte SQE address (zeroed), returning `none` if the SQ ring is full. -/
def Ring.nextSqe (r : Ring) : IO (Option (UInt64 × Ring)) := do
  let sqHead := (← Mem.loadAcquire32 r.sqHeadAddr).toUInt32
  if r.cachedSqTail - sqHead >= r.sqEntries then
    return none
  let idx := (r.cachedSqTail &&& r.sqMask).toUInt64
  let sqePtr := r.sqesBase + idx * sqeSize.toUInt64
  Mem.fill sqePtr 0 sqeSize.toUInt64
  Mem.store32 (r.sqArrayAddr + idx * 4) idx
  return some (sqePtr, { r with cachedSqTail := r.cachedSqTail + 1, sqPending := r.sqPending + 1 })

/-- Prepares an `IORING_OP_NOP` SQE. -/
def Ring.prepNop (r : Ring) (userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opNop.toUInt64
    Mem.store64 (p + 32) userData
    return some r1

/-- Prepares an `IORING_OP_SENDMSG` SQE (`msghdrPtr` points to a 56-byte `struct msghdr`). -/
def Ring.prepSendMsg (r : Ring) (fd msghdrPtr : UInt64) (flags : UInt32) (userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opSendMsg.toUInt64
    Mem.store32 (p + 4) fd
    Mem.store64 (p + 16) msghdrPtr
    Mem.store32 (p + 24) 1
    Mem.store32 (p + 28) flags.toUInt64
    Mem.store64 (p + 32) userData
    return some r1

/-- Prepares an `IORING_OP_RECVMSG` SQE (`msghdrPtr` points to a 56-byte `struct msghdr`). -/
def Ring.prepRecvMsg (r : Ring) (fd msghdrPtr : UInt64) (flags : UInt32) (userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opRecvMsg.toUInt64
    Mem.store32 (p + 4) fd
    Mem.store64 (p + 16) msghdrPtr
    Mem.store32 (p + 24) 1
    Mem.store32 (p + 28) flags.toUInt64
    Mem.store64 (p + 32) userData
    return some r1

/-- Prepares an `IORING_OP_SEND` SQE for TCP/connected sockets. -/
def Ring.prepSend (r : Ring) (fd bufPtr len : UInt64) (flags : UInt32) (userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opSend.toUInt64
    Mem.store32 (p + 4) fd
    Mem.store64 (p + 16) bufPtr
    Mem.store32 (p + 24) len
    Mem.store32 (p + 28) flags.toUInt64
    Mem.store64 (p + 32) userData
    return some r1

/-- Prepares an `IORING_OP_RECV` SQE for TCP/connected sockets. -/
def Ring.prepRecv (r : Ring) (fd bufPtr len : UInt64) (flags : UInt32) (userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opRecv.toUInt64
    Mem.store32 (p + 4) fd
    Mem.store64 (p + 16) bufPtr
    Mem.store32 (p + 24) len
    Mem.store32 (p + 28) flags.toUInt64
    Mem.store64 (p + 32) userData
    return some r1

/-- Prepares an `IORING_OP_RECV` SQE with custom SQE flags (e.g. `sqeIoLink`). -/
def Ring.prepRecvLinked (r : Ring) (fd bufPtr len : UInt64) (msgFlags : UInt32)
    (sqeFlags : UInt8) (userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opRecv.toUInt64
    Mem.store8 (p + 1) sqeFlags.toUInt64
    Mem.store32 (p + 4) fd
    Mem.store64 (p + 16) bufPtr
    Mem.store32 (p + 24) len
    Mem.store32 (p + 28) msgFlags.toUInt64
    Mem.store64 (p + 32) userData
    return some r1

/-- Prepares a multishot `IORING_OP_RECV` SQE backed by provided-buffer ring `bgid`
(`IOSQE_BUFFER_SELECT` + `IORING_RECV_MULTISHOT`). One SQE yields multiple CQEs while
`Cqe.hasMore` is set, each carrying its buffer ID in `Cqe.bufferId`. -/
def Ring.prepRecvMultishot (r : Ring) (fd : UInt64) (bgid : UInt16) (msgFlags : UInt32)
    (userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opRecv.toUInt64
    Mem.store8 (p + 1) sqeBufferSelect.toUInt64
    Mem.store16 (p + 2) recvMultishot.toUInt64
    Mem.store32 (p + 4) fd
    Mem.store32 (p + 28) msgFlags.toUInt64
    Mem.store64 (p + 32) userData
    Mem.store16 (p + 40) bgid.toUInt64
    return some r1

/-- Prepares an `IORING_OP_READ` SQE (`opcode = 22`) at file offset `off`. -/
def Ring.prepRead (r : Ring) (fd bufPtr len off : UInt64) (sqeFlags : UInt8) (userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opRead.toUInt64
    Mem.store8 (p + 1) sqeFlags.toUInt64
    Mem.store32 (p + 4) fd
    Mem.store64 (p + 8) off
    Mem.store64 (p + 16) bufPtr
    Mem.store32 (p + 24) len
    Mem.store64 (p + 32) userData
    return some r1

/-- Prepares an `IORING_OP_WRITE` SQE (`opcode = 23`) at file offset `off`. -/
def Ring.prepWrite (r : Ring) (fd bufPtr len off : UInt64) (sqeFlags : UInt8) (userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opWrite.toUInt64
    Mem.store8 (p + 1) sqeFlags.toUInt64
    Mem.store32 (p + 4) fd
    Mem.store64 (p + 8) off
    Mem.store64 (p + 16) bufPtr
    Mem.store32 (p + 24) len
    Mem.store64 (p + 32) userData
    return some r1

/-- Prepares an `IORING_OP_FSYNC` SQE (`opcode = 3`). -/
def Ring.prepFsync (r : Ring) (fd : UInt64) (fsyncFlags : UInt32) (sqeFlags : UInt8) (userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opFsync.toUInt64
    Mem.store8 (p + 1) sqeFlags.toUInt64
    Mem.store32 (p + 4) fd
    Mem.store32 (p + 28) fsyncFlags.toUInt64
    Mem.store64 (p + 32) userData
    return some r1

/-- Prepares an `IORING_OP_TIMEOUT` SQE waiting at most `tsPtr` (`struct __kernel_timespec`)
for `count` completions. -/
def Ring.prepTimeout (r : Ring) (tsPtr count userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opTimeout.toUInt64
    Mem.store32 (p + 4) 0xFFFFFFFF -- fd = -1
    Mem.store64 (p + 8) count
    Mem.store64 (p + 16) tsPtr
    Mem.store32 (p + 24) 1
    Mem.store64 (p + 32) userData
    return some r1

/-- Prepares an `IORING_OP_LINK_TIMEOUT` SQE (`opcode = 15`) linked immediately after an I/O SQE
that set `IOSQE_IO_LINK`. Cancels the preceding operation if `tsPtr` expires first. -/
def Ring.prepLinkTimeout (r : Ring) (tsPtr userData : UInt64) : IO (Option Ring) := do
  match (← r.nextSqe) with
  | none => return none
  | some (p, r1) =>
    Mem.store8 p opLinkTimeout.toUInt64
    Mem.store32 (p + 4) 0xFFFFFFFF
    Mem.store64 (p + 16) tsPtr
    Mem.store32 (p + 24) 1
    Mem.store64 (p + 32) userData
    return some r1

/-- Flushes pending SQEs to the kernel with 32-bit store-release and optionally waits for
`minComplete` completions via a single `io_uring_enter` syscall. -/
def Ring.submitAndWait (r : Ring) (minComplete : UInt32) : IO (UInt64 × Ring) := do
  let toSub := r.sqPending
  if toSub > 0 then
    Mem.storeRelease32 r.sqTailAddr r.cachedSqTail.toUInt64
  if r.loopback then
    return (toSub.toUInt64, { r with sqPending := 0 })
  let mut flags : UInt64 := if minComplete > 0 then enterGetEvents else 0
  let mut needEnter := toSub > 0 || minComplete > 0
  if r.sqpoll then
    let sqFl ← Mem.loadAcquire32 r.sqFlagsAddr
    if (sqFl &&& sqNeedWakeup) != 0 then
      flags := flags ||| enterSqWakeup
      needEnter := true
    else if minComplete == 0 then
      needEnter := false
  if !needEnter then
    return (toSub.toUInt64, { r with sqPending := 0 })
  let res ← Sys.ioUringEnter r.fd toSub.toUInt64 minComplete.toUInt64 flags 0 0
  return (res, { r with sqPending := 0 })

structure Cqe where
  userData : UInt64
  /-- Signed 32-bit kernel completion result (`< 0x80000000` = non-negative count, `>= 0x80000000` = `-errno`). -/
  res : UInt32
  flags : UInt32
  deriving Inhabited

@[inline] def Cqe.hasBuffer (c : Cqe) : Bool := (c.flags &&& cqeFBuffer) != 0
@[inline] def Cqe.hasMore (c : Cqe) : Bool := (c.flags &&& cqeFMore) != 0
@[inline] def Cqe.bufferId (c : Cqe) : UInt16 := (c.flags >>> cqeBufferShift).toUInt16
@[inline] def Cqe.isErr (c : Cqe) : Bool := c.res >= 0x80000000
@[inline] def Cqe.errno (c : Cqe) : UInt32 := 0 - c.res

/-- Reaps up to `maxCqes` completed CQEs using 32-bit acquire/release barriers. -/
def Ring.reapBatch (r : Ring) (maxCqes : Nat) : IO (Array Cqe × Ring) := do
  let cqTail := (← Mem.loadAcquire32 r.cqTailAddr).toUInt32
  let mut head := r.cachedCqHead
  let mut out : Array Cqe := Array.emptyWithCapacity (if maxCqes > 64 then 64 else maxCqes)
  while head != cqTail && out.size < maxCqes do
    let idx := (head &&& r.cqMask).toUInt64
    let cp := r.cqesAddr + idx * cqeSize.toUInt64
    let ud ← Mem.load64 cp
    let rawRes ← Mem.load32 (cp + 8)
    let fl ← Mem.load32 (cp + 12)
    out := out.push ⟨ud, rawRes.toUInt32, fl.toUInt32⟩
    head := head + 1
  if head != r.cachedCqHead then
    Mem.storeRelease32 r.cqHeadAddr head.toUInt64
  return (out, { r with cachedCqHead := head })

-- ------------------------------------------------------------------ Batched UDP over io_uring

def udpBatchSlots : Nat := 32
def udpSlotBufSize : Nat := 2048
-- Per slot in DMA slab: 2048 payload + 56 msghdr + 16 iovec + 16 sockaddr_in = 2136 -> rounded to 2176
def udpSlotStride : UInt64 := 2176
def udpRxTag : UInt64 := 0x10000
def udpTxTag : UInt64 := 0x20000
def udpTimeoutTag : UInt64 := 0x30000

structure UdpIoUring where
  ring : Ring
  fd : UInt64
  slabBase : UInt64
  slabLen : UInt64
  rxSlots : Nat
  txSlots : Nat
  rxArmed : Array Bool
  deriving Inhabited

def UdpIoUring.empty : UdpIoUring := ⟨Ring.empty, 0, 0, 0, 0, 0, #[]⟩

private def slotBase (u : UdpIoUring) (slot : Nat) : UInt64 :=
  u.slabBase + slot.toUInt64 * udpSlotStride

private def setupMsgHdr (base : UInt64) (bufLen : UInt64) : IO UInt64 := do
  let payPtr := base
  let msgPtr := base + 2048
  let iovPtr := base + 2048 + 56
  let saPtr := base + 2048 + 56 + 16
  Mem.fill msgPtr 0 88
  Mem.store64 iovPtr payPtr
  Mem.store64 (iovPtr + 8) bufLen
  Mem.store64 msgPtr saPtr        -- msg_name
  Mem.store32 (msgPtr + 8) 16     -- msg_namelen
  Mem.store64 (msgPtr + 16) iovPtr -- msg_iov
  Mem.store64 (msgPtr + 24) 1     -- msg_iovlen
  return msgPtr

private def armRxSlot (u : UdpIoUring) (slot : Nat) : IO UdpIoUring := do
  let base := slotBase u slot
  let msgPtr ← setupMsgHdr base udpSlotBufSize.toUInt64
  match (← u.ring.prepRecvMsg u.fd msgPtr 0 (udpRxTag + slot.toUInt64)) with
  | none => return u
  | some r1 => return { u with ring := r1, rxArmed := u.rxArmed.set! slot true }

structure OpenUdpRes where
  ok : Bool
  udp : UdpIoUring
  err : String
  deriving Inhabited

/-- Opens a batched `io_uring` UDP transport over an existing UDP socket `fd`. -/
def openUdp (fd : UInt64) (trySqpoll : Bool) : IO OpenUdpRes := do
  let rr ← openRing 128 trySqpoll
  if !rr.ok then
    return ⟨false, UdpIoUring.empty, rr.err⟩
  let totalSlots := udpBatchSlots * 2
  -- Reserve 64 extra bytes at end of slab for __kernel_timespec
  let slabLen := totalSlots.toUInt64 * udpSlotStride + 64
  let slab ← Sys.mapMemory slabLen
  if slab == 0 then
    rr.ring.close
    return ⟨false, UdpIoUring.empty, "io_uring UDP slab mmap failed"⟩
  let mut u : UdpIoUring :=
    ⟨rr.ring, fd, slab, slabLen, udpBatchSlots, udpBatchSlots, Array.replicate udpBatchSlots false⟩
  -- Pre-arm all RX slots in one batch
  for i in [0:udpBatchSlots] do
    u ← armRxSlot u i
  let (_, rSub) ← u.ring.submitAndWait 0
  u := { u with ring := rSub }
  return ⟨true, u, ""⟩

def UdpIoUring.close (u : UdpIoUring) : IO Unit := do
  u.ring.close
  if u.slabBase != 0 then Sys.unmap u.slabBase u.slabLen
  if u.fd != 0 then Sys.close u.fd

/-- Transmits a batch of UDP datagrams in a SINGLE `io_uring_enter` syscall! -/
def UdpIoUring.sendBatch (u0 : UdpIoUring) (ips : Array UInt32) (ports : Array UInt16)
    (datas : Array ByteArray) : IO UdpIoUring := do
  let mut u := u0
  let mut i : Nat := 0
  while i < datas.size do
    let chunk := if datas.size - i > u.txSlots then u.txSlots else datas.size - i
    let mut queued : UInt32 := 0
    for k in [0:chunk] do
      let idx := i + k
      let d := datas[idx]!
      if d.size <= udpSlotBufSize then
        let slot := u.rxSlots + k
        let base := slotBase u slot
        let msgPtr ← setupMsgHdr base d.size.toUInt64
        let saPtr := base + 2048 + 56 + 16
        let ip := ips[idx]!
        let port := ports[idx]!
        -- struct sockaddr_in (AF_INET=2, port BE, ip BE)
        Mem.store16 saPtr 2
        Mem.store8 (saPtr + 2) (port >>> 8).toUInt64
        Mem.store8 (saPtr + 3) (port &&& 0xFF).toUInt64
        Mem.store8 (saPtr + 4) (ip >>> 24).toUInt64
        Mem.store8 (saPtr + 5) ((ip >>> 16) &&& 0xFF).toUInt64
        Mem.store8 (saPtr + 6) ((ip >>> 8) &&& 0xFF).toUInt64
        Mem.store8 (saPtr + 7) (ip &&& 0xFF).toUInt64
        if d.size > 0 then
          Mem.copy base (Unsafe.addr d + 24) d.size.toUInt64
        match (← u.ring.prepSendMsg u.fd msgPtr 0 (udpTxTag + k.toUInt64)) with
        | some r1 =>
          u := { u with ring := r1 }
          queued := queued + 1
        | none => break
    if queued > 0 then
      let (_, rSub) ← u.ring.submitAndWait 0
      u := { u with ring := rSub }
    i := i + chunk
  return u

/-- Receives up to `maxPkts` UDP datagrams in a single batched `io_uring_enter` wait, immediately
re-arming consumed RX buffers. -/
def UdpIoUring.recvBatch (u0 : UdpIoUring) (timeoutMs : UInt64) (maxPkts : Nat) : IO (Array Sys.Datagram × UdpIoUring) := do
  let mut u := u0
  -- First try reaping already-completed CQEs with zero syscalls
  let (cqes0, r0) ← u.ring.reapBatch maxPkts
  u := { u with ring := r0 }
  let mut cqes := cqes0
  if cqes.size == 0 && timeoutMs > 0 then
    let tsPtr := u.slabBase + (u.rxSlots + u.txSlots).toUInt64 * udpSlotStride
    Mem.store64 tsPtr (timeoutMs / 1000)
    Mem.store64 (tsPtr + 8) ((timeoutMs % 1000) * 1000000)
    match (← u.ring.prepTimeout tsPtr 1 udpTimeoutTag) with
    | some rT =>
      let (_, rW) ← rT.submitAndWait 1
      let (cqes1, r1) ← rW.reapBatch maxPkts
      u := { u with ring := r1 }
      cqes := cqes1
    | none => pure ()
  let mut out : Array Sys.Datagram := Array.emptyWithCapacity cqes.size
  let mut needRearm := false
  for c in cqes do
    if c.userData >= udpRxTag && c.userData < udpRxTag + u.rxSlots.toUInt64 then
      let slot := (c.userData - udpRxTag).toNat
      u := { u with rxArmed := u.rxArmed.set! slot false }
      if c.res > 0 && c.res < 0x80000000 then
        let n := c.res.toNat
        let len := if n > udpSlotBufSize then udpSlotBufSize else n
        let base := slotBase u slot
        let saPtr := base + 2048 + 56 + 16
        let buf := Sys.scratch len
        Mem.copy (Unsafe.addr buf + 24) base len.toUInt64
        let data ← Sys.setSize buf len.toUInt64
        let p0 ← Mem.load8 (saPtr + 2)
        let p1 ← Mem.load8 (saPtr + 3)
        let a0 ← Mem.load8 (saPtr + 4)
        let a1 ← Mem.load8 (saPtr + 5)
        let a2 ← Mem.load8 (saPtr + 6)
        let a3 ← Mem.load8 (saPtr + 7)
        let ip := (a0 <<< 24) ||| (a1 <<< 16) ||| (a2 <<< 8) ||| a3
        out := out.push ⟨data, ip.toUInt32, ((p0 <<< 8) ||| p1).toUInt16⟩
      u ← armRxSlot u slot
      needRearm := true
  if needRearm then
    let (_, rSub) ← u.ring.submitAndWait 0
    u := { u with ring := rSub }
  return (out, u)

-- ------------------------------------------------------------------ Provided-buffer ring (IORING_REGISTER_PBUF_RING)

/-- A memory-mapped `io_uring` provided-buffer ring (`IORING_REGISTER_PBUF_RING`, Linux >= 5.19)
for zero-copy multishot `IORING_OP_RECV` (`IOSQE_BUFFER_SELECT` + `IORING_RECV_MULTISHOT`). -/
structure BufRing where
  ringBase : UInt64
  ringLen : UInt64
  dataBase : UInt64
  dataLen : UInt64
  entries : UInt32
  mask : UInt32
  bufSize : UInt32
  bgid : UInt16
  tail : UInt16
  registered : Bool
  deriving Inhabited

def BufRing.empty : BufRing := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩

structure OpenBufRingRes where
  ok : Bool
  bufRing : BufRing
  err : String
  deriving Inhabited

private def publishBufRingTail (ringBase : UInt64) (newTail : UInt16) : IO Unit := do
  -- struct io_uring_buf_ring aliases bufs[0].resv (offset 14..15) as u16 tail;
  -- offset 12 is 4-byte aligned and holds (u16 bid0, u16 tail).
  let bid0 ← Mem.load16 (ringBase + 12)
  let word32 : UInt64 := (bid0 &&& (0xFFFF : UInt64)) ||| (newTail.toUInt64 <<< 16)
  Mem.storeRelease32 (ringBase + 12) word32

/-- Allocates and registers a provided-buffer ring of `entries` (power of 2) buffers of `bufSize`
bytes each under buffer group `bgid`. Works on both real Linux rings and loopback rings. -/
def registerPbufRing (ring : Ring) (entries bufSize : UInt32) (bgid : UInt16) : IO OpenBufRingRes := do
  if entries == 0 || (entries &&& (entries - 1)) != 0 || entries > 32768 then
    return ⟨false, BufRing.empty, "pbuf ring entries must be a power of two <= 32768"⟩
  let rawRingLen := entries.toUInt64 * bufEntrySize.toUInt64
  let ringLen := if rawRingLen < 4096 then 4096 else rawRingLen
  let ringBase ← Sys.mapMemory ringLen
  if ringBase == 0 then
    return ⟨false, BufRing.empty, "pbuf ring mmap failed"⟩
  let dataLen := entries.toUInt64 * bufSize.toUInt64
  let dataBase ← Sys.mmapHuge dataLen
  if dataBase == 0 then
    Sys.unmap ringBase ringLen
    return ⟨false, BufRing.empty, "pbuf data slab mmap failed"⟩
  -- Populate all `entries` descriptors: { addr: u64, len: u32, bid: u16, resv: u16 }
  for i in [0:entries.toNat] do
    let ep := ringBase + i.toUInt64 * bufEntrySize.toUInt64
    Mem.store64 ep (dataBase + i.toUInt64 * bufSize.toUInt64)
    Mem.store32 (ep + 8) bufSize.toUInt64
    Mem.store16 (ep + 12) i.toUInt64
  publishBufRingTail ringBase entries.toUInt16
  let mut regOk := false
  if !ring.loopback then
    let regBuf := Sys.scratch bufRegSize
    let rp := Unsafe.addr regBuf + 24
    Mem.fill rp 0 bufRegSize.toUInt64
    Mem.store64 (rp + 0) ringBase          -- ring_addr
    Mem.store32 (rp + 8) entries.toUInt64  -- ring_entries
    Mem.store16 (rp + 12) bgid.toUInt64    -- bgid
    Mem.store16 (rp + 14) 0                -- flags
    let r ← Sys.ioUringRegister ring.fd regOpPbufRing rp 1
    if Sys.isErr r then
      Sys.unmap dataBase dataLen
      Sys.unmap ringBase ringLen
      return ⟨false, BufRing.empty, s!"io_uring_register(PBUF_RING) failed (errno {Sys.errno r})"⟩
    regOk := true
  return ⟨true, ⟨ringBase, ringLen, dataBase, dataLen, entries, entries - 1, bufSize, bgid, entries.toUInt16, regOk⟩, ""⟩

/-- Base address of provided buffer `bid` inside `br`'s data slab. -/
@[inline] def BufRing.bufAddr (br : BufRing) (bid : UInt16) : UInt64 :=
  br.dataBase + bid.toUInt64 * br.bufSize.toUInt64

/-- Recycles buffer `bid` back to the kernel provided-buffer ring with release ordering. -/
def BufRing.recycle (br : BufRing) (bid : UInt16) : IO BufRing := do
  let slot := (br.tail.toUInt32 &&& br.mask).toUInt64
  let ep := br.ringBase + slot * bufEntrySize.toUInt64
  Mem.store64 ep (br.bufAddr bid)
  Mem.store32 (ep + 8) br.bufSize.toUInt64
  Mem.store16 (ep + 12) bid.toUInt64
  let nextTail := br.tail + 1
  publishBufRingTail br.ringBase nextTail
  return { br with tail := nextTail }

/-- Unregisters (if registered) and unmaps a `BufRing`. -/
def BufRing.close (br : BufRing) (ring : Ring) : IO Unit := do
  if br.registered && !ring.loopback && ring.fd != 0 then
    let regBuf := Sys.scratch bufRegSize
    let rp := Unsafe.addr regBuf + 24
    Mem.fill rp 0 bufRegSize.toUInt64
    Mem.store16 (rp + 12) br.bgid.toUInt64
    let _ ← Sys.ioUringRegister ring.fd regOpUnregisterPbufRing rp 1
    pure ()
  if br.dataBase != 0 then Sys.unmap br.dataBase br.dataLen
  if br.ringBase != 0 then Sys.unmap br.ringBase br.ringLen

-- ------------------------------------------------------------------ Storage io_uring (WRITE + FSYNC)

/-- Opens a lightweight `io_uring` dedicated to asynchronous storage I/O (`READ`/`WRITE`/`FSYNC`). -/
def openStorageRing : IO OpenRingRes := openRing 64 false

structure WriteFsyncRes where
  ok : Bool
  written : Nat
  ring : Ring
  err : String
  deriving Inhabited

/-- Chains `IORING_OP_WRITE` (with `IOSQE_IO_LINK`) + `IORING_OP_FSYNC` in ONE `io_uring_enter`
syscall so durable appends pay a single kernel transition instead of `pwrite` + `fsync`. -/
def submitWriteAndFsync (r0 : Ring) (fd : UInt64) (buf : ByteArray) (off : UInt64) : IO WriteFsyncRes := do
  let wUd : UInt64 := 0xF001
  let fUd : UInt64 := 0xF002
  let mut r := r0
  match (← r.prepWrite fd (Unsafe.addr buf + 24) buf.size.toUInt64 off sqeIoLink wUd) with
  | none => return ⟨false, 0, r, "storage io_uring SQ full (write)"⟩
  | some r1 => r := r1
  match (← r.prepFsync fd 0 0 fUd) with
  | none => return ⟨false, 0, r, "storage io_uring SQ full (fsync)"⟩
  | some r2 => r := r2
  let (subRes, r3) ← r.submitAndWait 2
  r := r3
  if !r.loopback && Sys.isErr subRes then
    return ⟨false, 0, r, s!"io_uring_enter(write+fsync) failed (errno {Sys.errno subRes})"⟩
  let mut gotWrite := false
  let mut gotFsync := false
  let mut writeRes : UInt32 := 0
  let mut fsyncRes : UInt32 := 0
  let mut tries : Nat := 0
  while (!gotWrite || !gotFsync) && tries < 8 do
    tries := tries + 1
    let (cqes, rNext) ← r.reapBatch 8
    r := rNext
    for c in cqes do
      if c.userData == wUd then
        gotWrite := true
        writeRes := c.res
      else if c.userData == fUd then
        gotFsync := true
        fsyncRes := c.res
    if (!gotWrite || !gotFsync) && !r.loopback then
      let (_, rW) ← r.submitAndWait 1
      r := rW
    else if r.loopback then
      break
  if !gotWrite || !gotFsync then
    return ⟨false, 0, r, "incomplete write+fsync CQE batch"⟩
  if writeRes >= 0x80000000 then
    return ⟨false, 0, r, s!"io_uring write failed (errno {0 - writeRes})"⟩
  if fsyncRes >= 0x80000000 then
    return ⟨false, 0, r, s!"io_uring fsync failed (errno {0 - fsyncRes})"⟩
  return ⟨true, writeRes.toNat, r, ""⟩

-- ------------------------------------------------------------------ Async TCP over io_uring

def tcpSlabBufSize : Nat := 65536

structure TcpIoUring where
  ring : Ring
  fd : UInt64
  slabBase : UInt64
  slabLen : UInt64
  bufSize : Nat
  deriving Inhabited

def TcpIoUring.empty : TcpIoUring := ⟨Ring.empty, 0, 0, 0, tcpSlabBufSize⟩

structure OpenTcpRes where
  ok : Bool
  tcp : TcpIoUring
  err : String
  deriving Inhabited

/-- Opens an `io_uring` instance with a 64 KiB DMA slab for async TCP `SEND`/`RECV` over an
existing connected socket `fd`. Does NOT own or close `fd`. -/
def openTcp (fd : UInt64) : IO OpenTcpRes := do
  let rr ← openRing 16 false
  if !rr.ok then
    return ⟨false, TcpIoUring.empty, rr.err⟩
  -- 64 KiB I/O buffer + 64 bytes for __kernel_timespec
  let slabLen : UInt64 := tcpSlabBufSize.toUInt64 + 64
  let slab ← Sys.mapMemory slabLen
  if slab == 0 then
    rr.ring.close
    return ⟨false, TcpIoUring.empty, "io_uring TCP slab mmap failed"⟩
  return ⟨true, ⟨rr.ring, fd, slab, slabLen, tcpSlabBufSize⟩, ""⟩

/-- Releases the `io_uring` ring and DMA slab (caller remains responsible for closing `fd`). -/
def TcpIoUring.close (t : TcpIoUring) : IO Unit := do
  t.ring.close
  if t.slabBase != 0 then Sys.unmap t.slabBase t.slabLen

/-- Sends all bytes of `data` over `t.fd` using `IORING_OP_SEND` (`MSG_NOSIGNAL`). -/
def TcpIoUring.tcpSend (t0 : TcpIoUring) (data : ByteArray) : IO (Bool × TcpIoUring) := do
  let mut t := t0
  let total := data.size
  let mut off : Nat := 0
  while off < total do
    let chunk := if total - off > t.bufSize then t.bufSize else total - off
    Mem.copy t.slabBase (Unsafe.addr data + 24 + off.toUInt64) chunk.toUInt64
    match (← t.ring.prepSend t.fd t.slabBase chunk.toUInt64 msgNoSignal 0xA001) with
    | none => return (false, t)
    | some r1 =>
      let (subRes, r2) ← r1.submitAndWait 1
      t := { t with ring := r2 }
      if Sys.isErr subRes then return (false, t)
      let (cqes, r3) ← t.ring.reapBatch 4
      t := { t with ring := r3 }
      if cqes.size == 0 then return (false, t)
      let c := cqes[0]!
      if c.isErr || c.res == 0 then
        if c.isErr && c.errno == 4 then
          continue -- EINTR
        return (false, t)
      off := off + c.res.toNat
  return (true, t)

/-- Receives up to `maxBytes` from `t.fd` via `IORING_OP_RECV`, optionally linked with
`IORING_OP_LINK_TIMEOUT` (`timeoutMs > 0`) in a single `io_uring_enter` syscall.
Returns `(data, err, updatedTcp)`; `data.size == 0 && err == ""` signals clean EOF. -/
def TcpIoUring.tcpRecv (t0 : TcpIoUring) (maxBytes : Nat) (timeoutMs : UInt64) : IO (ByteArray × String × TcpIoUring) := do
  let mut t := t0
  let want := if maxBytes > t.bufSize then t.bufSize else maxBytes
  let recvUd : UInt64 := 0xB001
  let toUd : UInt64 := 0xB002
  if timeoutMs > 0 then
    let tsPtr := t.slabBase + t.bufSize.toUInt64
    Mem.store64 tsPtr (timeoutMs / 1000)
    Mem.store64 (tsPtr + 8) ((timeoutMs % 1000) * 1000000)
    match (← t.ring.prepRecvLinked t.fd t.slabBase want.toUInt64 0 sqeIoLink recvUd) with
    | none => return (ByteArray.empty, "io_uring SQ full", t)
    | some r1 =>
      match (← r1.prepLinkTimeout tsPtr toUd) with
      | none => return (ByteArray.empty, "io_uring SQ full", { t with ring := r1 })
      | some r2 =>
        let (subRes, r3) ← r2.submitAndWait 2
        t := { t with ring := r3 }
        if Sys.isErr subRes then
          return (ByteArray.empty, s!"io_uring_enter(recv) failed (errno {Sys.errno subRes})", t)
        let mut gotRecv := false
        let mut gotTo := false
        let mut recvRes : UInt32 := 0
        let mut tries : Nat := 0
        while (!gotRecv || !gotTo) && tries < 8 do
          tries := tries + 1
          let (cqes, rNext) ← t.ring.reapBatch 8
          t := { t with ring := rNext }
          for c in cqes do
            if c.userData == recvUd then
              gotRecv := true
              recvRes := c.res
            else if c.userData == toUd then
              gotTo := true
          if !gotRecv || !gotTo then
            let (_, rW) ← t.ring.submitAndWait 1
            t := { t with ring := rW }
        if !gotRecv then
          return (ByteArray.empty, "io_uring recv missing CQE", t)
        if recvRes >= 0x80000000 then
          let e := 0 - recvRes
          if e == 125 || e == 62 then -- ECANCELED / ETIME from LINK_TIMEOUT
            return (ByteArray.empty, "timed out", t)
          return (ByteArray.empty, s!"io_uring recv failed (errno {e})", t)
        if recvRes == 0 then
          return (ByteArray.empty, "", t)
        let n := recvRes.toNat
        let buf := Sys.scratch n
        Mem.copy (Unsafe.addr buf + 24) t.slabBase n.toUInt64
        let out ← Sys.setSize buf n.toUInt64
        return (out, "", t)
  else
    match (← t.ring.prepRecv t.fd t.slabBase want.toUInt64 0 recvUd) with
    | none => return (ByteArray.empty, "io_uring SQ full", t)
    | some r1 =>
      let (subRes, r2) ← r1.submitAndWait 1
      t := { t with ring := r2 }
      if Sys.isErr subRes then
        return (ByteArray.empty, s!"io_uring_enter(recv) failed (errno {Sys.errno subRes})", t)
      let (cqes, r3) ← t.ring.reapBatch 4
      t := { t with ring := r3 }
      if cqes.size == 0 then
        return (ByteArray.empty, "io_uring recv missing CQE", t)
      let c := cqes[0]!
      if c.isErr then
        return (ByteArray.empty, s!"io_uring recv failed (errno {c.errno})", t)
      if c.res == 0 then
        return (ByteArray.empty, "", t)
      let n := c.res.toNat
      let buf := Sys.scratch n
      Mem.copy (Unsafe.addr buf + 24) t.slabBase n.toUInt64
      let out ← Sys.setSize buf n.toUInt64
      return (out, "", t)

-- ------------------------------------------------------------------ In-memory SQ/CQ loopback (for portable unit tests)

/-- Creates an in-memory `io_uring` SQ/CQ ring (zero Linux kernel calls required) so SQE/CQE
memory layout, 32-bit acquire/release barriers, and ring wrap-around are unit-tested natively
on both macOS and Linux. -/
def createLoopback (entries : UInt32) : IO Ring := do
  let cqEntries := entries * 2
  -- Single contiguous synthetic mmap:
  -- header 64B (sqHead@0, sqTail@4, sqFlags@8, cqHead@16, cqTail@20)
  -- sqArray @ 64 (entries * 4)
  -- cqes @ 64 + entries * 4 (cqEntries * 16)
  let sqArrayOff : UInt64 := 64
  let cqesOff : UInt64 := sqArrayOff + entries.toUInt64 * 4
  let ringLen : UInt64 := cqesOff + cqEntries.toUInt64 * cqeSize.toUInt64
  let ringBase ← Sys.mapMemory ringLen
  let sqesLen : UInt64 := entries.toUInt64 * sqeSize.toUInt64
  let sqesBase ← Sys.mapMemory sqesLen
  for i in [0:entries.toNat] do
    Mem.store32 (ringBase + sqArrayOff + i.toUInt64 * 4) i.toUInt64
  return ⟨0, true, false, featSingleMmap, ringBase, ringLen, ringBase, ringLen, sqesBase, sqesLen, true,
          ringBase + 0, ringBase + 4, entries - 1, entries, ringBase + 8, ringBase + sqArrayOff,
          ringBase + 16, ringBase + 20, cqEntries - 1, cqEntries, ringBase + cqesOff, 0, 0, 0⟩

/-- Simulates the Linux kernel SQ->CQ completion worker on a loopback `Ring`. -/
def pumpLoopbackKernel (r : Ring) : IO Nat := do
  let sqTail := (← Mem.loadAcquire32 r.sqTailAddr).toUInt32
  let mut sqHead := (← Mem.load32 r.sqHeadAddr).toUInt32
  let mut cqTail := (← Mem.load32 r.cqTailAddr).toUInt32
  let mut done : Nat := 0
  while sqHead != sqTail do
    let sIdx := (sqHead &&& r.sqMask).toUInt64
    let sqeIdx ← Mem.load32 (r.sqArrayAddr + sIdx * 4)
    let sqePtr := r.sqesBase + (sqeIdx &&& r.sqMask.toUInt64) * sqeSize.toUInt64
    let op := (← Mem.load8 sqePtr).toUInt8
    let sqeFl := (← Mem.load8 (sqePtr + 1)).toUInt8
    let ioprio := (← Mem.load16 (sqePtr + 2)).toUInt16
    let len ← Mem.load32 (sqePtr + 24)
    let ud ← Mem.load64 (sqePtr + 32)
    let cIdx := (cqTail &&& r.cqMask).toUInt64
    let cqePtr := r.cqesAddr + cIdx * cqeSize.toUInt64
    Mem.store64 cqePtr ud
    -- Echo op-specific completion res (0 for nop/fsync, len for read/write/send/recv)
    let res : UInt64 := if op == opNop || op == opFsync then 0 else len
    let cqeFl : UInt64 :=
      if op == opRecv && (sqeFl &&& sqeBufferSelect) != 0 && (ioprio &&& recvMultishot) != 0 then
        (cqeFBuffer ||| cqeFMore ||| ((3 : UInt32) <<< cqeBufferShift)).toUInt64
      else 0
    Mem.store32 (cqePtr + 8) res
    Mem.store32 (cqePtr + 12) cqeFl
    sqHead := sqHead + 1
    cqTail := cqTail + 1
    done := done + 1
  if done > 0 then
    Mem.storeRelease32 r.sqHeadAddr sqHead.toUInt64
    Mem.storeRelease32 r.cqTailAddr cqTail.toUInt64
  return done

end IoUring
end Net
