import Fast
import Sys
import Net.Ip
import Net.Packet
import Net.Bpf

/-!
# Linux `AF_XDP` Zero-Copy Kernel-Bypass Socket & UMEM Engine (`Net.Xdp`)

Pure-Lean implementation of Linux `AF_XDP` (`linux/if_xdp.h`) using raw syscalls (`Sys`),
zero-copy contiguous UMEM DMA chunks, and 4 lock-free shared rings (`Fill`, `Completion`, `RX`, `TX`)
synchronized with 32-bit acquire/release atomics (`Mem.loadAcquire32` / `Mem.storeRelease32`):

- **Zero libc, zero libxdp, zero C wrappers**: directly registers `XDP_UMEM_REG`, configures all 4
  ring sizes via `SOL_XDP` `setsockopt`, queries `XDP_MMAP_OFFSETS` via `getsockopt`, maps the 4
  rings via `mmap`, and binds `struct sockaddr_xdp` trying `XDP_ZEROCOPY | XDP_USE_NEED_WAKEUP`
  first and automatically falling back to `XDP_COPY | XDP_USE_NEED_WAKEUP`.
- **Userspace L2/L3/L4 stack**: frames/parses Ethernet II + IPv4 + UDP packets directly inside UMEM
  buffers via `Net.Packet` and automatically answers ARP requests for the local IP.
- **Auto-discovery on Linux**: resolves NIC `ifindex`, MAC, and IPv4 via `ioctl` (`SIOCGIFINDEX`,
  `SIOCGIFHWADDR`, `SIOCGIFADDR`) and default gateway IP/MAC via `/proc/net/route` & `/proc/net/arp`.
- **Portable loopback test mode**: `createLoopback` allocates an in-memory 4-ring UMEM so the full
  ring producer/consumer protocol, wrap-around, UMEM recycling, and L2/L3/L4 encap/decap are tested
  natively on both macOS and Linux.
-/

namespace Net
namespace Xdp

-- ------------------------------------------------------------------ Linux AF_XDP ABI constants

def afXdp : UInt64 := 44
def solXdp : UInt64 := 283

def xdpMmapOffsets : UInt64 := 1
def xdpRxRing : UInt64 := 2
def xdpTxRing : UInt64 := 3
def xdpUmemReg : UInt64 := 4
def xdpUmemFillRing : UInt64 := 5
def xdpUmemCompletionRing : UInt64 := 6
def xdpStatistics : UInt64 := 7
def xdpOptions : UInt64 := 8

def xdpPgoffRxRing : UInt64 := 0
def xdpPgoffTxRing : UInt64 := 0x80000000
def xdpPgoffFillRing : UInt64 := 0x100000000
def xdpPgoffCompletionRing : UInt64 := 0x180000000

def xdpSharedUmem : UInt16 := 1
def xdpCopy : UInt16 := 2
def xdpZerocopy : UInt16 := 4
def xdpUseNeedWakeup : UInt16 := 8

def xdpRingNeedWakeup : UInt64 := 1
def msgDontWait : UInt64 := 0x40
def pollIn : UInt64 := 1

-- Linux netdevice ioctls (x86-64 & arm64 identical)
def siocGifAddr : UInt64 := 0x8915
def siocGifHwAddr : UInt64 := 0x8927
def siocGifIndex : UInt64 := 0x8933

-- Struct sizes
def xdpUmemRegSize : Nat := 32
def xdpMmapOffsetsSize : Nat := 128 -- 4 x (4 x u64)
def sockaddrXdpSize : Nat := 16
def xdpDescSize : Nat := 16

-- ------------------------------------------------------------------ Ring abstraction

/-- One memory-mapped AF_XDP ring (`Fill`, `Completion`, `RX`, or `TX`).
All producer/consumer indices are free-running `UInt32` counters masked by `mask` (`size - 1`). -/
structure Ring where
  mmapBase : UInt64
  mmapLen : UInt64
  prodAddr : UInt64
  consAddr : UInt64
  descAddr : UInt64
  flagsAddr : UInt64
  size : UInt32
  mask : UInt32
  cachedProd : UInt32
  cachedCons : UInt32
  deriving Inhabited

def Ring.empty : Ring := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Number of free slots available to produce into a producer ring (`Fill` or `TX`). -/
def Ring.prodFree (r : Ring) (nb : UInt32) : IO (UInt32 × Ring) := do
  let avail := r.cachedCons - r.cachedProd
  if avail >= nb then
    return (avail, r)
  let cons ← Mem.loadAcquire32 r.consAddr
  let cachedCons := cons.toUInt32 + r.size
  let avail2 := cachedCons - r.cachedProd
  return (avail2, { r with cachedCons := cachedCons })

/-- Publishes `n` newly produced entries to the kernel via 32-bit store-release. -/
def Ring.prodSubmit (r : Ring) (n : UInt32) : IO Ring := do
  let nextProd := r.cachedProd + n
  Mem.storeRelease32 r.prodAddr nextProd.toUInt64
  return { r with cachedProd := nextProd }

/-- Number of ready entries available to consume from a consumer ring (`RX` or `Completion`). -/
def Ring.consPeek (r : Ring) (nb : UInt32) : IO (UInt32 × Ring) := do
  let mut entries := r.cachedProd - r.cachedCons
  if entries == 0 then
    let prod ← Mem.loadAcquire32 r.prodAddr
    let cachedProd := prod.toUInt32
    entries := cachedProd - r.cachedCons
    let take := if entries > nb then nb else entries
    return (take, { r with cachedProd := cachedProd })
  let take := if entries > nb then nb else entries
  return (take, r)

/-- Releases `n` consumed entries back to the kernel via 32-bit store-release. -/
def Ring.consRelease (r : Ring) (n : UInt32) : IO Ring := do
  let nextCons := r.cachedCons + n
  Mem.storeRelease32 r.consAddr nextCons.toUInt64
  return { r with cachedCons := nextCons }

def Ring.needsWakeup (r : Ring) : IO Bool := do
  if r.flagsAddr == 0 then return false
  let fl ← Mem.loadAcquire32 r.flagsAddr
  return (fl &&& xdpRingNeedWakeup) != 0

/-- Reads a `u64` UMEM address entry at logical index `idx` (for `Fill` / `Completion`). -/
@[inline] def Ring.loadAddr64 (r : Ring) (idx : UInt32) : IO UInt64 :=
  Mem.load64 (r.descAddr + ((idx &&& r.mask).toUInt64 * 8))

/-- Stores a `u64` UMEM address entry at logical index `idx` (for `Fill` / `Completion`). -/
@[inline] def Ring.storeAddr64 (r : Ring) (idx : UInt32) (umemAddr : UInt64) : IO Unit :=
  Mem.store64 (r.descAddr + ((idx &&& r.mask).toUInt64 * 8)) umemAddr

/-- Reads an `xdp_desc` `(addr, len)` at logical index `idx` (for `RX` / `TX`). -/
@[inline] def Ring.loadDesc (r : Ring) (idx : UInt32) : IO (UInt64 × UInt32) := do
  let p := r.descAddr + ((idx &&& r.mask).toUInt64 * 16)
  let addr ← Mem.load64 p
  let len ← Mem.load32 (p + 8)
  return (addr, len.toUInt32)

/-- Stores an `xdp_desc` `(addr, len, options=0)` at logical index `idx` (for `RX` / `TX`). -/
@[inline] def Ring.storeDesc (r : Ring) (idx : UInt32) (addr : UInt64) (len : UInt32) : IO Unit := do
  let p := r.descAddr + ((idx &&& r.mask).toUInt64 * 16)
  Mem.store64 p addr
  Mem.store32 (p + 8) len.toUInt64
  Mem.store32 (p + 12) 0

-- ------------------------------------------------------------------ Config & Socket state

structure XdpConfig where
  iface : String
  queueId : UInt32
  localPort : UInt16
  localIp : UInt32
  localMac : Packet.MacAddr
  gatewayMac : Packet.MacAddr
  numFrames : UInt32
  frameSize : UInt32
  ringSize : UInt32
  preferZeroCopy : Bool
  attachBpfProgram : Bool
  deriving Inhabited

def defaultConfig (iface : String) (queueId : UInt32) (localPort : UInt16) : XdpConfig :=
  ⟨iface, queueId, localPort, 0, Packet.MacAddr.zero, Packet.MacAddr.zero, 2048, 4096, 1024, true, true⟩

structure XdpSocket where
  fd : UInt64
  loopback : Bool
  zeroCopy : Bool
  zeroCopyTried : Bool
  zeroCopyErr : UInt64
  needWakeup : Bool
  iface : String
  ifindex : UInt32
  queueId : UInt32
  localIp : UInt32
  localPort : UInt16
  localMac : Packet.MacAddr
  gatewayMac : Packet.MacAddr
  umemBase : UInt64
  umemLen : UInt64
  frameSize : UInt32
  rx : Ring
  tx : Ring
  fill : Ring
  comp : Ring
  freeFrames : Array UInt64
  nextIpId : UInt16
  bpfMapFd : UInt64
  bpfProgFd : UInt64
  bpfLinkFd : UInt64
  bpfAttachMode : String
  deriving Inhabited

def XdpSocket.empty : XdpSocket :=
  ⟨0, false, false, false, 0, true, "", 0, 0, 0, 0, Packet.MacAddr.zero, Packet.MacAddr.zero,
   0, 0, 4096, Ring.empty, Ring.empty, Ring.empty, Ring.empty, #[], 1, 0, 0, 0, ""⟩

/-- Human-readable Linux errno label for common AF_XDP / eBPF / netdevice failures. -/
def errnoDesc (e : UInt64) : String :=
  if e == 0 then "OK"
  else if e == 1 then "EPERM (1)"
  else if e == 2 then "ENOENT (2)"
  else if e == 12 then "ENOMEM (12)"
  else if e == 13 then "EACCES (13)"
  else if e == 16 then "EBUSY (16)"
  else if e == 19 then "ENODEV (19)"
  else if e == 22 then "EINVAL (22)"
  else if e == 38 then "ENOSYS (38)"
  else if e == 47 || e == 97 then s!"EAFNOSUPPORT ({e})"
  else if e == 95 then "EOPNOTSUPP (95)"
  else if e == 100 then "ENETDOWN (100)"
  else s!"errno {e}"

-- ------------------------------------------------------------------ Linux NIC / route / ARP helpers

/-- Queries `SIOCGIFINDEX`, `SIOCGIFHWADDR`, and `SIOCGIFADDR` for `iface` on Linux. -/
structure NicInfo where
  ok : Bool
  ifindex : UInt32
  mac : Packet.MacAddr
  ip : UInt32
  err : String
  deriving Inhabited

def queryNicInfo (iface : String) : IO NicInfo := do
  let ib := iface.toUTF8
  if ib.size == 0 || ib.size >= 16 then
    return ⟨false, 0, Packet.MacAddr.zero, 0, "invalid interface name"⟩
  let fd ← Sys.udpSocket
  if Sys.isErr fd then
    return ⟨false, 0, Packet.MacAddr.zero, 0, "udp control socket failed"⟩
  let ifr := Sys.scratch 40
  let p := Unsafe.addr ifr + 24
  Mem.fill p 0 40
  for i in [0:ib.size] do
    Mem.store8 (p + i.toUInt64) ib[i]!.toUInt64
  -- 1. SIOCGIFINDEX -> ifr_ifindex at offset 16 (u32)
  let rIdx ← Sys.ioctl fd siocGifIndex p
  if Sys.isErr rIdx then
    Sys.close fd
    return ⟨false, 0, Packet.MacAddr.zero, 0, s!"SIOCGIFINDEX failed for '{iface}' (errno {Sys.errno rIdx})"⟩
  let ifindex := (← Mem.load32 (p + 16)).toUInt32
  -- 2. SIOCGIFHWADDR -> sa_data (MAC) at offset 18..24
  Mem.fill (p + 16) 0 24
  let rMac ← Sys.ioctl fd siocGifHwAddr p
  let mut mac := Packet.MacAddr.zero
  if !(Sys.isErr rMac) then
    let b0 := (← Mem.load8 (p + 18)).toUInt8
    let b1 := (← Mem.load8 (p + 19)).toUInt8
    let b2 := (← Mem.load8 (p + 20)).toUInt8
    let b3 := (← Mem.load8 (p + 21)).toUInt8
    let b4 := (← Mem.load8 (p + 22)).toUInt8
    let b5 := (← Mem.load8 (p + 23)).toUInt8
    mac := ⟨b0, b1, b2, b3, b4, b5⟩
  -- 3. SIOCGIFADDR -> sockaddr_in.sin_addr at offset 20..24 (network byte order)
  Mem.fill (p + 16) 0 24
  let rIp ← Sys.ioctl fd siocGifAddr p
  let mut ip : UInt32 := 0
  if !(Sys.isErr rIp) then
    let a0 := (← Mem.load8 (p + 20)).toUInt32
    let a1 := (← Mem.load8 (p + 21)).toUInt32
    let a2 := (← Mem.load8 (p + 22)).toUInt32
    let a3 := (← Mem.load8 (p + 23)).toUInt32
    ip := (a0 <<< 24) ||| (a1 <<< 16) ||| (a2 <<< 8) ||| a3
  Sys.close fd
  return ⟨true, ifindex, mac, ip, ""⟩

private def parseHexU32 (b : ByteArray) (start stop : Nat) : Option UInt32 := Id.run do
  if start >= stop || stop - start > 8 then return none
  let mut v : UInt32 := 0
  for i in [start:stop] do
    let c := b[i]!
    let d : UInt32 :=
      if c >= 48 && c <= 57 then (c - 48).toUInt32
      else if c >= 65 && c <= 70 then (c - 55).toUInt32
      else if c >= 97 && c <= 102 then (c - 87).toUInt32
      else 16
    if d >= 16 then return none
    v := (v <<< 4) ||| d
  return some v

private def splitLineFields (b : ByteArray) (start stop : Nat) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut i := start
  while i < stop do
    while i < stop && (b[i]! == 32 || b[i]! == 9) do
      i := i + 1
    let fStart := i
    while i < stop && b[i]! != 32 && b[i]! != 9 && b[i]! != 13 do
      i := i + 1
    if i > fStart then
      out := out.push (String.fromUTF8! (b.extract fStart i))
  return out

/-- Reads `/proc/net/route` on Linux to find the default route `(iface, gatewayIp)`. -/
def discoverDefaultRoute : IO (Option (String × UInt32)) := do
  let raw ← Sys.readFile "/proc/net/route" 65536
  if raw.size == 0 then return none
  let mut pos : Nat := 0
  let mut lineNo : Nat := 0
  while pos < raw.size do
    let mut nl := pos
    while nl < raw.size && raw[nl]! != 10 do
      nl := nl + 1
    if lineNo > 0 then
      let fs := splitLineFields raw pos nl
      if fs.size >= 3 && fs[1]! == "00000000" then
        let gwBytes := fs[2]!.toUTF8
        match parseHexU32 gwBytes 0 gwBytes.size with
        | some leIp =>
          -- /proc/net/route stores IPv4 in host little-endian of network order -> byte-swap
          let gwIp := ((leIp &&& 0xFF) <<< 24) ||| (((leIp >>> 8) &&& 0xFF) <<< 16) |||
                      (((leIp >>> 16) &&& 0xFF) <<< 8) ||| ((leIp >>> 24) &&& 0xFF)
          return some (fs[0]!, gwIp)
        | none => pure ()
    pos := nl + 1
    lineNo := lineNo + 1
  return none

/-- Looks up an IPv4 address's MAC in `/proc/net/arp` on Linux. -/
def lookupArpMac (targetIp : UInt32) : IO (Option Packet.MacAddr) := do
  let raw ← Sys.readFile "/proc/net/arp" 65536
  if raw.size == 0 then return none
  let wantStr := Ip.toString targetIp
  let mut pos : Nat := 0
  let mut lineNo : Nat := 0
  while pos < raw.size do
    let mut nl := pos
    while nl < raw.size && raw[nl]! != 10 do
      nl := nl + 1
    if lineNo > 0 then
      let fs := splitLineFields raw pos nl
      if fs.size >= 4 && fs[0]! == wantStr then
        match Packet.MacAddr.parse fs[3]! with
        | some mac => if !(mac.isZero) then return some mac
        | none => pure ()
    pos := nl + 1
    lineNo := lineNo + 1
  return none

-- ------------------------------------------------------------------ AF_XDP open & ring mapping

private def mapXdpRing (fd : UInt64) (pgoff : UInt64) (offBase : UInt64) (ringEntries : UInt32)
    (elemBytes : UInt64) : IO (Option Ring) := do
  let offProd ← Mem.load64 offBase
  let offCons ← Mem.load64 (offBase + 8)
  let offDesc ← Mem.load64 (offBase + 16)
  let offFlags ← Mem.load64 (offBase + 24)
  let mapLen := offDesc + ringEntries.toUInt64 * elemBytes
  let base ← Sys.mmapFd mapLen 3 0x8001 fd pgoff -- PROT_READ|PROT_WRITE, MAP_SHARED|MAP_POPULATE
  if Sys.isErr base then
    return none
  return some ⟨base, mapLen, base + offProd, base + offCons, base + offDesc, base + offFlags,
               ringEntries, ringEntries - 1, 0, 0⟩

structure AttachBpfRes where
  ok : Bool
  sock : XdpSocket
  linkFd : UInt64
  err : String
  deriving Inhabited

/-- Creates a `BPF_MAP_TYPE_XSKMAP`, registers `st.fd` at `st.queueId`, loads a verifier-clean
XDP UDP redirector for `port`, and attaches it to `st.ifindex` via `BPF_LINK_CREATE` (native driver
mode first, falling back to SKB mode). Closing the `XdpSocket` automatically detaches the link. -/
def attachUdpRedirect (st : XdpSocket) (port : UInt16) : IO AttachBpfRes := do
  if st.loopback || st.fd == 0 then
    return ⟨false, st, 0, "cannot attach eBPF XDP program to loopback socket"⟩
  let maxEntries : UInt32 := if st.queueId + 1 > 64 then st.queueId + 1 else 64
  let mRes ← Bpf.createXskMap maxEntries
  if !mRes.ok then
    return ⟨false, st, 0, mRes.err⟩
  let uRes ← Bpf.updateXskMap mRes.fd.toUInt32 st.queueId st.fd.toUInt32
  if !uRes.ok then
    Sys.close mRes.fd
    return ⟨false, st, 0, uRes.err⟩
  let prog := Bpf.buildXdpUdpRedirect mRes.fd.toUInt32 port
  let pRes ← Bpf.loadXdpProgram prog
  if !pRes.ok then
    Sys.close mRes.fd
    return ⟨false, st, 0, pRes.err⟩
  let mut attachMode := "drv"
  let mut lRes : Bpf.BpfRes := ⟨false, 0, ""⟩
  for attempt in [0:10] do
    attachMode := "drv"
    lRes ← Bpf.attachXdpLink pRes.fd.toUInt32 st.ifindex 0
    if lRes.ok then break
    attachMode := "skb"
    lRes ← Bpf.attachXdpLink pRes.fd.toUInt32 st.ifindex Bpf.xdpFlagsSkbMode
    if lRes.ok then break
    if attempt + 1 < 10 then
      IO.sleep 25
  if !lRes.ok then
    Sys.close pRes.fd
    Sys.close mRes.fd
    return ⟨false, st, 0, lRes.err⟩
  let sock1 := { st with bpfMapFd := mRes.fd, bpfProgFd := pRes.fd, bpfLinkFd := lRes.fd, bpfAttachMode := attachMode }
  return ⟨true, sock1, lRes.fd, ""⟩

/-- Closes an `XdpSocket`, detaching any eBPF XDP link and unmapping UMEM and all 4 rings. -/
def close (s : XdpSocket) : IO Unit := do
  if !s.loopback then
    if s.bpfLinkFd != 0 then Sys.close s.bpfLinkFd
    if s.bpfProgFd != 0 then Sys.close s.bpfProgFd
    if s.bpfMapFd != 0 then Sys.close s.bpfMapFd
  if s.rx.mmapBase != 0 then Sys.unmap s.rx.mmapBase s.rx.mmapLen
  if s.tx.mmapBase != 0 && s.tx.mmapBase != s.rx.mmapBase then Sys.unmap s.tx.mmapBase s.tx.mmapLen
  if s.fill.mmapBase != 0 && s.fill.mmapBase != s.rx.mmapBase then Sys.unmap s.fill.mmapBase s.fill.mmapLen
  if s.comp.mmapBase != 0 && s.comp.mmapBase != s.rx.mmapBase then Sys.unmap s.comp.mmapBase s.comp.mmapLen
  if s.umemBase != 0 then Sys.unmap s.umemBase s.umemLen
  if !s.loopback && s.fd != 0 then Sys.close s.fd

structure OpenRes where
  ok : Bool
  sock : XdpSocket
  err : String
  deriving Inhabited

/-- Opens a real Linux `AF_XDP` socket with UMEM and 4 lock-free rings (`XDP_ZEROCOPY` first,
automatic fallback to `XDP_COPY`). Fails cleanly with descriptive error on non-Linux or
unprivileged environments so `Net.Transport` can fall back to `io_uring` / UDP sockets. -/
def openXdp (cfg0 : XdpConfig) : IO OpenRes := do
  let mut cfg := cfg0
  if cfg.iface == "" then
    match (← discoverDefaultRoute) with
    | none => return ⟨false, XdpSocket.empty, "no AF_XDP interface specified and /proc/net/route unavailable"⟩
    | some (ifn, gwIp) =>
      cfg := { cfg with iface := ifn }
      if cfg.gatewayMac.isZero then
        match (← lookupArpMac gwIp) with
        | some gmac => cfg := { cfg with gatewayMac := gmac }
        | none => pure ()
  else if cfg.gatewayMac.isZero then
    match (← discoverDefaultRoute) with
    | some (_, gwIp) =>
      match (← lookupArpMac gwIp) with
      | some gmac => cfg := { cfg with gatewayMac := gmac }
      | none => pure ()
    | none => pure ()

  let nic ← queryNicInfo cfg.iface
  if !nic.ok then
    return ⟨false, XdpSocket.empty, nic.err⟩
  if cfg.localMac.isZero then cfg := { cfg with localMac := nic.mac }
  if cfg.localIp == 0 then cfg := { cfg with localIp := nic.ip }
  if cfg.gatewayMac.isZero then
    return ⟨false, XdpSocket.empty, s!"could not resolve gateway MAC for '{cfg.iface}' (pass --gateway-mac)"⟩

  let fd ← Sys.xdpSocket
  if Sys.isErr fd then
    return ⟨false, XdpSocket.empty, s!"socket(AF_XDP) failed (errno {Sys.errno fd})"⟩

  -- 1. Allocate page-aligned contiguous UMEM (2 MiB HugePages preferred on Linux, clean fallback)
  let umemLen := cfg.numFrames.toUInt64 * cfg.frameSize.toUInt64
  let umem ← Sys.mmapHuge umemLen
  if umem == 0 then
    Sys.close fd
    return ⟨false, XdpSocket.empty, "UMEM mmap failed"⟩

  -- 2. Register UMEM (struct xdp_umem_reg: 32 bytes)
  let regBuf := Sys.scratch xdpUmemRegSize
  let rp := Unsafe.addr regBuf + 24
  Mem.fill rp 0 xdpUmemRegSize.toUInt64
  Mem.store64 rp umem
  Mem.store64 (rp + 8) umemLen
  Mem.store32 (rp + 16) cfg.frameSize.toUInt64
  Mem.store32 (rp + 20) 0 -- headroom
  Mem.store32 (rp + 24) 0 -- flags
  Mem.store32 (rp + 28) 0 -- tx_metadata_len
  let rReg ← Sys.setSockOptRaw fd solXdp xdpUmemReg rp xdpUmemRegSize.toUInt64
  if Sys.isErr rReg then
    Sys.unmap umem umemLen
    Sys.close fd
    return ⟨false, XdpSocket.empty, s!"XDP_UMEM_REG failed (errno {Sys.errno rReg})"⟩

  -- 3. Configure all 4 ring sizes
  let szBuf := Sys.int32 cfg.ringSize
  let szPtr := Unsafe.addr szBuf + 24
  let r1 ← Sys.setSockOptRaw fd solXdp xdpUmemFillRing szPtr 4
  let r2 ← Sys.setSockOptRaw fd solXdp xdpUmemCompletionRing szPtr 4
  let r3 ← Sys.setSockOptRaw fd solXdp xdpRxRing szPtr 4
  let r4 ← Sys.setSockOptRaw fd solXdp xdpTxRing szPtr 4
  if Sys.isErr r1 || Sys.isErr r2 || Sys.isErr r3 || Sys.isErr r4 then
    Sys.unmap umem umemLen
    Sys.close fd
    return ⟨false, XdpSocket.empty, "XDP ring setsockopt failed"⟩

  -- 4. Query XDP_MMAP_OFFSETS (128 bytes: rx@0, tx@32, fr@64, cr@96)
  let offBuf := Sys.scratch xdpMmapOffsetsSize
  let op := Unsafe.addr offBuf + 24
  Mem.fill op 0 xdpMmapOffsetsSize.toUInt64
  let lenBuf := Sys.int32 xdpMmapOffsetsSize.toUInt32
  let lp := Unsafe.addr lenBuf + 24
  let rOff ← Sys.getSockOptRaw fd solXdp xdpMmapOffsets op lp
  if Sys.isErr rOff then
    Sys.unmap umem umemLen
    Sys.close fd
    return ⟨false, XdpSocket.empty, s!"XDP_MMAP_OFFSETS failed (errno {Sys.errno rOff})"⟩

  -- 5. Memory-map RX, TX, Fill, Completion rings
  let rxOpt ← mapXdpRing fd xdpPgoffRxRing (op + 0) cfg.ringSize 16
  let txOpt ← mapXdpRing fd xdpPgoffTxRing (op + 32) cfg.ringSize 16
  let frOpt ← mapXdpRing fd xdpPgoffFillRing (op + 64) cfg.ringSize 8
  let crOpt ← mapXdpRing fd xdpPgoffCompletionRing (op + 96) cfg.ringSize 8
  match rxOpt, txOpt, frOpt, crOpt with
  | some rx, some tx, some fr0, some cr =>
    -- 6. Bind sockaddr_xdp: try XDP_ZEROCOPY first, fall back to XDP_COPY
    let saBuf := Sys.scratch sockaddrXdpSize
    let sp := Unsafe.addr saBuf + 24
    Mem.fill sp 0 sockaddrXdpSize.toUInt64
    Mem.store16 sp afXdp
    Mem.store32 (sp + 4) nic.ifindex.toUInt64
    Mem.store32 (sp + 8) cfg.queueId.toUInt64
    Mem.store32 (sp + 12) 0
    let mut isZc := false
    let mut zcTried := false
    let mut zcErr : UInt64 := 0
    let mut useNeedWakeup := true
    let mut bound := false
    let mut bindErr : UInt64 := 0
    -- Retry on transient EBUSY (16) while the kernel completes async RCU xp_release_deferred
    -- teardown of a recently closed AF_XDP socket on the same (ifindex, queueId).
    for attempt in [0:20] do
      if cfg.preferZeroCopy then
        zcTried := true
        Mem.store16 (sp + 2) (xdpZerocopy ||| xdpUseNeedWakeup).toUInt64
        let rb ← Sys.bindRaw fd sp sockaddrXdpSize.toUInt64
        if !(Sys.isErr rb) then
          isZc := true
          bound := true
          break
        else
          zcErr := Sys.errno rb
          bindErr := zcErr
          if zcErr == 16 && attempt + 1 < 20 then
            IO.sleep 25
            continue
      Mem.store16 (sp + 2) (xdpCopy ||| xdpUseNeedWakeup).toUInt64
      let rb ← Sys.bindRaw fd sp sockaddrXdpSize.toUInt64
      if !(Sys.isErr rb) then
        bound := true
        useNeedWakeup := true
        break
      else
        bindErr := Sys.errno rb
        if bindErr == 16 && attempt + 1 < 20 then
          IO.sleep 25
          continue
        Mem.store16 (sp + 2) xdpCopy.toUInt64
        let rb2 ← Sys.bindRaw fd sp sockaddrXdpSize.toUInt64
        if !(Sys.isErr rb2) then
          bound := true
          useNeedWakeup := false
          break
        else
          bindErr := Sys.errno rb2
          if bindErr == 16 && attempt + 1 < 20 then
            IO.sleep 25
            continue
          break
    if !bound then
      Sys.unmap rx.mmapBase rx.mmapLen
      Sys.unmap tx.mmapBase tx.mmapLen
      Sys.unmap fr0.mmapBase fr0.mmapLen
      Sys.unmap cr.mmapBase cr.mmapLen
      Sys.unmap umem umemLen
      Sys.close fd
      return ⟨false, XdpSocket.empty, s!"bind(AF_XDP, {cfg.iface}:q{cfg.queueId}) failed ({errnoDesc bindErr})"⟩

    -- 7. Partition UMEM frames: half into Fill ring for NIC RX, half into freeFrames for TX
    let half := (cfg.numFrames / 2).toNat
    let fillCount := if half > cfg.ringSize.toNat then cfg.ringSize.toNat else half
    let mut fr := { fr0 with cachedCons := fr0.size }
    for i in [0:fillCount] do
      let fAddr := i.toUInt64 * cfg.frameSize.toUInt64
      fr.storeAddr64 i.toUInt32 fAddr
    fr ← fr.prodSubmit fillCount.toUInt32
    let mut freeFrames : Array UInt64 := Array.emptyWithCapacity (cfg.numFrames.toNat - fillCount)
    for i in [fillCount:cfg.numFrames.toNat] do
      freeFrames := freeFrames.push (i.toUInt64 * cfg.frameSize.toUInt64)
    let txInit := { tx with cachedCons := tx.size }
    let sock : XdpSocket :=
      ⟨fd, false, isZc, zcTried, zcErr, useNeedWakeup, cfg.iface, nic.ifindex, cfg.queueId, cfg.localIp, cfg.localPort,
       cfg.localMac, cfg.gatewayMac, umem, umemLen, cfg.frameSize, rx, txInit, fr, cr, freeFrames, 1, 0, 0, 0, ""⟩
    if cfg.attachBpfProgram then
      let ar ← attachUdpRedirect sock cfg.localPort
      if ar.ok then
        return ⟨true, ar.sock, ""⟩
      else
        close sock
        return ⟨false, XdpSocket.empty, ar.err⟩
    return ⟨true, sock, ""⟩
  | _, _, _, _ =>
    match rxOpt with | some r => Sys.unmap r.mmapBase r.mmapLen | none => pure ()
    match txOpt with | some r => Sys.unmap r.mmapBase r.mmapLen | none => pure ()
    match frOpt with | some r => Sys.unmap r.mmapBase r.mmapLen | none => pure ()
    match crOpt with | some r => Sys.unmap r.mmapBase r.mmapLen | none => pure ()
    Sys.unmap umem umemLen
    Sys.close fd
    return ⟨false, XdpSocket.empty, "AF_XDP ring mmap failed"⟩

/-- Probes whether the host kernel supports `AF_XDP` (`socket(AF_XDP, SOCK_RAW, 0)`). -/
def probeSupport : IO (Bool × String) := do
  let fd ← Sys.xdpSocket
  if Sys.isErr fd then
    let e := Sys.errno fd
    let reason :=
      if e == 38 then "ENOSYS (not Linux)"
      else if e == 97 || e == 47 then "EAFNOSUPPORT (kernel lacks AF_XDP)"
      else if e == 1 || e == 13 then "EPERM (requires CAP_NET_RAW / CAP_BPF)"
      else errnoDesc e
    return (false, reason)
  Sys.close fd
  return (true, "AF_XDP socket supported")

private def findKeyLine (b : ByteArray) (prefixStr : String) : Option String := Id.run do
  let k := prefixStr.toUTF8
  let mut i : Nat := 0
  while i < b.size do
    let mut e := i
    while e < b.size && b[e]! != 10 do
      e := e + 1
    if i + k.size <= e then
      let mut hit := true
      for j in [0:k.size] do
        if b[i + j]! != k[j]! then hit := false
      if hit then
        return some (String.fromUTF8! (b.extract (i + k.size) e))
    i := e + 1
  return none

/-- Reads the Linux driver name for `iface` from sysfs (`/sys/class/net/<iface>/device/uevent`). -/
def nicDriver (iface : String) : IO String := do
  let devUevent ← Sys.readFile s!"/sys/class/net/{iface}/device/uevent" 4096
  match findKeyLine devUevent "DRIVER=" with
  | some drv => return drv
  | none =>
    let ifUevent ← Sys.readFile s!"/sys/class/net/{iface}/uevent" 4096
    match findKeyLine ifUevent "DEVTYPE=" with
    | some dt => return s!"virtual ({dt})"
    | none => return "virtual/unknown"

/-- Detailed result of probing `AF_XDP` (`XDP_ZEROCOPY` + `XDP_COPY`) and eBPF `XSKMAP` attachment
on a specific Linux network interface. -/
structure ProbeInterfaceRes where
  iface : String
  driver : String
  ifindex : UInt32
  mac : Packet.MacAddr
  ip : UInt32
  openOk : Bool
  zeroCopy : Bool
  zeroCopyTried : Bool
  zeroCopyErr : UInt64
  needWakeup : Bool
  bpfOk : Bool
  bpfAttachMode : String
  bpfProgFd : UInt64
  bpfMapFd : UInt64
  bpfLinkFd : UInt64
  err : String
  deriving Inhabited

/-- Probes `AF_XDP` zero-copy/copy bind modes and eBPF XDP `XSKMAP` attachment on `iface:queueId`,
recording whether `XDP_ZEROCOPY` succeeded or fell back to `XDP_COPY` (with the exact kernel errno)
and whether eBPF attached in native driver (`drv`) or generic (`skb`) mode, then cleanly detaches. -/
def probeInterface (iface : String) (queueId : UInt32) (port : UInt16) : IO ProbeInterfaceRes := do
  let drv ← nicDriver iface
  let nic ← queryNicInfo iface
  if !nic.ok then
    return ⟨iface, drv, 0, Packet.MacAddr.zero, 0, false, false, false, 0, false, false, "", 0, 0, 0, nic.err⟩
  -- Use a synthetic non-zero peer MAC so probing works on interfaces without a default route (e.g. veth).
  let dummyPeerMac : Packet.MacAddr := ⟨0x02, 0x00, 0x00, 0x00, 0x00, 0x01⟩
  let cfg := { defaultConfig iface queueId port with gatewayMac := dummyPeerMac, preferZeroCopy := true, attachBpfProgram := true }
  let xr ← openXdp cfg
  if !xr.ok then
    return ⟨iface, drv, nic.ifindex, nic.mac, nic.ip, false, false, true, 0, false, false, "", 0, 0, 0, xr.err⟩
  let s := xr.sock
  let res : ProbeInterfaceRes :=
    ⟨iface, drv, s.ifindex, s.localMac, s.localIp, true, s.zeroCopy, s.zeroCopyTried, s.zeroCopyErr,
     s.needWakeup, s.bpfLinkFd != 0, s.bpfAttachMode, s.bpfProgFd, s.bpfMapFd, s.bpfLinkFd, ""⟩
  close s
  return res

-- ------------------------------------------------------------------ Hot-path TX & RX

/-- Reclaims completed TX UMEM frame addresses from the Completion ring into `freeFrames`. -/
def reclaimComp (s0 : XdpSocket) : IO XdpSocket := do
  let (n, cr1) ← s0.comp.consPeek 64
  if n == 0 then return { s0 with comp := cr1 }
  let mut free := s0.freeFrames
  let baseIdx := cr1.cachedCons
  for i in [0:n.toNat] do
    let addr ← cr1.loadAddr64 (baseIdx + i.toUInt32)
    free := free.push addr
  let cr2 ← cr1.consRelease n
  return { s0 with comp := cr2, freeFrames := free }

/-- Enqueues one raw Ethernet frame directly into a free UMEM slot and the TX ring. -/
def enqueueRawFrame (s0 : XdpSocket) (frame : ByteArray) : IO (Bool × XdpSocket) := do
  if frame.size > s0.frameSize.toNat then return (false, s0)
  let mut s ← reclaimComp s0
  if s.freeFrames.size == 0 then return (false, s)
  let (avail, tx1) ← s.tx.prodFree 1
  s := { s with tx := tx1 }
  if avail == 0 then return (false, s)
  let fAddr := s.freeFrames[s.freeFrames.size - 1]!
  let free' := s.freeFrames.pop
  Mem.copy (s.umemBase + fAddr) (Unsafe.addr frame + 24) frame.size.toUInt64
  s.tx.storeDesc s.tx.cachedProd fAddr frame.size.toUInt32
  let tx2 ← s.tx.prodSubmit 1
  return (true, { s with tx := tx2, freeFrames := free' })

/-- Kicks the kernel TX path when `!needWakeup` or `XDP_RING_NEED_WAKEUP` is set (zero syscalls otherwise!). -/
def kickTx (s : XdpSocket) : IO Unit := do
  if s.loopback then return
  if !s.needWakeup || (← s.tx.needsWakeup) then
    let _ ← Sys.sendToRaw s.fd 0 0 msgDontWait 0 0
    pure ()

/-- Sends a UDP datagram via AF_XDP (building Ethernet II + IPv4 + UDP into a UMEM frame). -/
def sendUdp (s0 : XdpSocket) (dstIp : UInt32) (dstPort : UInt16) (payload : ByteArray) : IO (Bool × XdpSocket) := do
  let frame := Packet.buildUdpFrame s0.localMac s0.gatewayMac s0.localIp dstIp s0.localPort dstPort s0.nextIpId payload
  let (ok, s1) ← enqueueRawFrame { s0 with nextIpId := s0.nextIpId + 1 } frame
  if ok then kickTx s1
  return (ok, s1)

/-- Receives up to `maxPkts` UDP datagrams from the RX ring, auto-answering ARP requests and
immediately recycling consumed UMEM frames into the Fill ring. -/
def recvUdpBatch (s0 : XdpSocket) (timeoutMs : UInt64) (maxPkts : Nat) : IO (Array Sys.Datagram × XdpSocket) := do
  let mut s ← reclaimComp s0
  let (n0, rx1) ← s.rx.consPeek maxPkts.toUInt32
  s := { s with rx := rx1 }
  let mut n := n0
  if n == 0 && timeoutMs > 0 && !s.loopback then
    let _ ← Sys.poll1 s.fd pollIn timeoutMs
    let (n1, rx2) ← s.rx.consPeek maxPkts.toUInt32
    s := { s with rx := rx2 }
    n := n1
  if n == 0 then
    return (#[], s)
  let mut out : Array Sys.Datagram := Array.emptyWithCapacity n.toNat
  let mut recycle : Array UInt64 := Array.emptyWithCapacity n.toNat
  let baseIdx := s.rx.cachedCons
  let mut arpSent := false
  for i in [0:n.toNat] do
    let (fAddr, fLen) ← s.rx.loadDesc (baseIdx + i.toUInt32)
    recycle := recycle.push fAddr
    let lenNat := fLen.toNat
    if lenNat >= Packet.minUdpFrameLen && fAddr + fLen.toUInt64 <= s.umemLen then
      let buf := Sys.scratch lenNat
      Mem.copy (Unsafe.addr buf + 24) (s.umemBase + fAddr) lenNat.toUInt64
      let frame ← Sys.setSize buf lenNat.toUInt64
      match Packet.parseUdpFrame frame true with
      | some pkt =>
        if pkt.dstPort == s.localPort && (s.localIp == 0 || pkt.dstIp == s.localIp) then
          out := out.push ⟨pkt.payload, pkt.srcIp, pkt.srcPort⟩
      | none =>
        -- Handle ARP request for our local IP directly in userspace
        match Packet.parseArpFrame frame with
        | some arp =>
          if arp.oper == 1 && s.localIp != 0 && arp.targetIp == s.localIp then
            let reply := Packet.buildArpReply s.localMac s.localIp arp.senderMac arp.senderIp
            let (ok, sNext) ← enqueueRawFrame s reply
            s := sNext
            if ok then arpSent := true
        | none => pure ()
  let rxDone ← s.rx.consRelease n
  s := { s with rx := rxDone }
  if arpSent then kickTx s
  -- Recycle RX frames back into Fill ring (or freeFrames if Fill ring is temporarily full)
  let (fAvail, fr1) ← s.fill.prodFree recycle.size.toUInt32
  s := { s with fill := fr1 }
  let toFill := if fAvail.toNat < recycle.size then fAvail.toNat else recycle.size
  let fBase := s.fill.cachedProd
  for i in [0:toFill] do
    s.fill.storeAddr64 (fBase + i.toUInt32) recycle[i]!
  if toFill > 0 then
    let fr2 ← s.fill.prodSubmit toFill.toUInt32
    s := { s with fill := fr2 }
  for i in [toFill:recycle.size] do
    s := { s with freeFrames := s.freeFrames.push recycle[i]! }
  return (out, s)

-- ------------------------------------------------------------------ In-memory 4-ring loopback (for portable unit tests)

private def mkLoopbackRing (ringsBase ringsLen ringStride slot : UInt64) (ringSize : UInt32) : Ring :=
  let b := ringsBase + slot * ringStride
  ⟨ringsBase, ringsLen, b, b + 4, b + 64, b + 8, ringSize, ringSize - 1, 0, 0⟩

/-- Creates an in-memory 4-ring AF_XDP UMEM socket (zero kernel AF_XDP calls required) so the
full 4-ring acquire/release state machine, UMEM recycling, wrap-around, and L2/L3/L4 packet
framing can be unit-tested on any OS (macOS & Linux). -/
def createLoopback (localIp : UInt32) (localPort : UInt16) (localMac peerMac : Packet.MacAddr)
    (ringSize : UInt32) : IO XdpSocket := do
  let numFrames := ringSize * 2
  let frameSize : UInt32 := 4096
  let umemLen := numFrames.toUInt64 * frameSize.toUInt64
  let umem ← Sys.mapMemory umemLen
  -- Allocate one page-aligned region holding all 4 synthetic rings:
  -- header per ring: prod(0), cons(4), flags(8), pad(12), descs(64..)
  let ringStride : UInt64 := 64 + ringSize.toUInt64 * 16
  let ringsLen := ringStride * 4
  let ringsBase ← Sys.mapMemory ringsLen
  let rx := mkLoopbackRing ringsBase ringsLen ringStride 0 ringSize
  let tx := { mkLoopbackRing ringsBase ringsLen ringStride 1 ringSize with cachedCons := ringSize }
  let mut fill := { mkLoopbackRing ringsBase ringsLen ringStride 2 ringSize with cachedCons := ringSize }
  let comp := mkLoopbackRing ringsBase ringsLen ringStride 3 ringSize
  -- Pre-populate Fill ring with first `ringSize` frames
  for i in [0:ringSize.toNat] do
    fill.storeAddr64 i.toUInt32 (i.toUInt64 * frameSize.toUInt64)
  fill ← fill.prodSubmit ringSize
  let mut freeFrames : Array UInt64 := Array.emptyWithCapacity ringSize.toNat
  for i in [ringSize.toNat:numFrames.toNat] do
    freeFrames := freeFrames.push (i.toUInt64 * frameSize.toUInt64)
  return ⟨0, true, true, true, 0, true, "loopback0", 1, 0, localIp, localPort, localMac, peerMac,
          umem, umemLen, frameSize, rx, tx, fill, comp, freeFrames, 1, 0, 0, 0, "loopback"⟩

/-- Simulates the NIC DMA engine for a loopback `XdpSocket`: pops every pending TX descriptor,
copies its frame bytes into an RX UMEM frame popped from the Fill ring, publishes it on the RX
ring, and returns the TX frame address on the Completion ring! -/
def pumpLoopbackNic (s : XdpSocket) : IO Nat := do
  let txProd := (← Mem.loadAcquire32 s.tx.prodAddr).toUInt32
  let mut txCons := (← Mem.load32 s.tx.consAddr).toUInt32
  let fillProd := (← Mem.loadAcquire32 s.fill.prodAddr).toUInt32
  let mut fillCons := (← Mem.load32 s.fill.consAddr).toUInt32
  let mut rxProd := (← Mem.load32 s.rx.prodAddr).toUInt32
  let mut compProd := (← Mem.load32 s.comp.prodAddr).toUInt32
  let mut moved : Nat := 0
  while txCons != txProd && fillCons != fillProd do
    let (txAddr, txLen) ← s.tx.loadDesc txCons
    let rxAddr ← s.fill.loadAddr64 fillCons
    Mem.copy (s.umemBase + rxAddr) (s.umemBase + txAddr) txLen.toUInt64
    s.rx.storeDesc rxProd rxAddr txLen
    s.comp.storeAddr64 compProd txAddr
    txCons := txCons + 1
    fillCons := fillCons + 1
    rxProd := rxProd + 1
    compProd := compProd + 1
    moved := moved + 1
  if moved > 0 then
    Mem.storeRelease32 s.tx.consAddr txCons.toUInt64
    Mem.storeRelease32 s.fill.consAddr fillCons.toUInt64
    Mem.storeRelease32 s.rx.prodAddr rxProd.toUInt64
    Mem.storeRelease32 s.comp.prodAddr compProd.toUInt64
  return moved

end Xdp
end Net
