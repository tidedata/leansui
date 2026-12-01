import Sys
import Net.Packet
import Net.Xdp
import Net.IoUring

/-!
# Unified 3-Tier Networking Transport (`Net.Transport`)

Automatic tiered packet-I/O backend selection for `lean-sui-client` (modeled on Firedancer's
networking stack):

1. **Tier 1 — `AF_XDP` (`Net.Xdp`)**: zero-copy NIC DMA kernel bypass on Linux when an XDP-capable
   NIC and `CAP_NET_RAW`/`CAP_BPF` are present (trying `XDP_ZEROCOPY`, falling back to `XDP_COPY`).
2. **Tier 2 — `io_uring` (`Net.IoUring`)**: batched zero-alloc async `IORING_OP_SENDMSG` /
   `IORING_OP_RECVMSG` rings on Linux >= 5.6 (any NIC, unprivileged!).
3. **Tier 3 — POSIX/BSD Sockets (`Sys`)**: portable non-blocking UDP sockets (macOS/Darwin and
   restricted Linux containers/kernels).

Callers (`Net.Anemo`, `client/RunP2p.lean`) drive `UdpTransport` via `openUdp`, `sendBatch`,
`recvBatch`, and `close` without caring which tier won at runtime.
-/

namespace Net
namespace Transport

inductive Mode where
  | auto
  | xdp
  | ioUring
  | socket
  deriving Inhabited, BEq

def Mode.name (m : Mode) : String :=
  match m with
  | .auto => "auto"
  | .xdp => "xdp"
  | .ioUring => "io_uring"
  | .socket => "socket"

def Mode.parse (s : String) : Option Mode :=
  if s == "auto" then some .auto
  else if s == "xdp" || s == "af_xdp" then some .xdp
  else if s == "io_uring" || s == "uring" then some .ioUring
  else if s == "socket" || s == "udp" then some .socket
  else none

inductive Backend where
  | xdpZeroCopy
  | xdpCopy
  | ioUring
  | socket
  deriving Inhabited, BEq

def Backend.name (b : Backend) : String :=
  match b with
  | .xdpZeroCopy => "af_xdp (zero-copy)"
  | .xdpCopy => "af_xdp (copy)"
  | .ioUring => "io_uring"
  | .socket => "udp-socket"

structure UdpConfig where
  mode : Mode
  iface : String
  queueId : UInt32
  localPort : UInt16
  gatewayMac : Packet.MacAddr
  trySqpoll : Bool
  deriving Inhabited

def defaultUdpConfig : UdpConfig :=
  ⟨.auto, "", 0, 0, Packet.MacAddr.zero, false⟩

structure UdpPacket where
  ip : UInt32
  port : UInt16
  data : ByteArray
  deriving Inhabited

structure UdpTransport where
  backend : Backend
  note : String
  fd : UInt64
  kq : UInt64
  xdp : Xdp.XdpSocket
  uring : IoUring.UdpIoUring
  deriving Inhabited

def invalidKq : UInt64 := 0xFFFFFFFFFFFFFFFF

def UdpTransport.empty : UdpTransport :=
  ⟨.socket, "", 0, invalidKq, Xdp.XdpSocket.empty, IoUring.UdpIoUring.empty⟩

structure OpenUdpRes where
  ok : Bool
  transport : UdpTransport
  err : String
  deriving Inhabited

/-- Opens a `UdpTransport` using the requested `Mode` (`auto` tries `AF_XDP` -> `io_uring` -> UDP socket). -/
def openUdp (cfg : UdpConfig) : IO OpenUdpRes := do
  let mut notes := ""
  -- Tier 1: AF_XDP (Linux kernel bypass)
  if cfg.mode == .xdp || (cfg.mode == .auto && cfg.iface != "") then
    let port := if cfg.localPort != 0 then cfg.localPort else 49152
    let xcfg := { Xdp.defaultConfig cfg.iface cfg.queueId port with gatewayMac := cfg.gatewayMac }
    let xr ← Xdp.openXdp xcfg
    if xr.ok then
      let bk := if xr.sock.zeroCopy then Backend.xdpZeroCopy else Backend.xdpCopy
      let n := s!"{bk.name} on {xr.sock.iface}:q{xr.sock.queueId}"
      return ⟨true, ⟨bk, n, xr.sock.fd, invalidKq, xr.sock, IoUring.UdpIoUring.empty⟩, ""⟩
    else if cfg.mode == .xdp then
      return ⟨false, UdpTransport.empty, s!"AF_XDP requested but unavailable: {xr.err}"⟩
    else
      notes := s!"xdp unavailable ({xr.err}); "
  else if cfg.mode == .auto then
    -- Quick probe so the fallback note is accurate without mutating NIC queues unless requested
    let (hasXdp, xWhy) ← Xdp.probeSupport
    if hasXdp then
      notes := "xdp supported (pass --iface IFACE to attach NIC queue); "
    else
      notes := s!"xdp unavailable ({xWhy}); "

  -- Open standard UDP socket (shared by Tier 2 io_uring and Tier 3 POSIX/BSD socket)
  let fd ← Sys.udpSocket
  if Sys.isErr fd then
    return ⟨false, UdpTransport.empty, "udp socket failed"⟩
  Sys.setRecvBuffer fd 4194304
  if cfg.localPort != 0 then
    let rb ← Sys.bind fd 0 cfg.localPort
    if Sys.isErr rb then
      Sys.close fd
      return ⟨false, UdpTransport.empty, s!"udp bind port {cfg.localPort} failed"⟩

  -- Tier 2: Linux io_uring batched async UDP rings
  if cfg.mode == .ioUring || cfg.mode == .auto then
    let ur ← IoUring.openUdp fd cfg.trySqpoll
    if ur.ok then
      let sqTag := if ur.udp.ring.sqpoll then "+sqpoll" else ""
      let n := s!"{notes}using io_uring{sqTag}"
      return ⟨true, ⟨.ioUring, n, fd, invalidKq, Xdp.XdpSocket.empty, ur.udp⟩, ""⟩
    else if cfg.mode == .ioUring then
      Sys.close fd
      return ⟨false, UdpTransport.empty, s!"io_uring requested but unavailable: {ur.err}"⟩
    else
      notes := notes ++ s!"io_uring unavailable ({ur.err}); "

  -- Tier 3: Portable POSIX/BSD UDP socket (with native macOS kqueue wait when available)
  let kq ← Sys.kqueue
  let sockTag := if !(Sys.isErr kq) then "udp-socket+kqueue" else "udp-socket"
  return ⟨true, ⟨.socket, notes ++ "using " ++ sockTag, fd, kq, Xdp.XdpSocket.empty, IoUring.UdpIoUring.empty⟩, ""⟩

/-- Transmits a batch of UDP datagrams using the active transport tier. -/
def UdpTransport.sendBatch (t : UdpTransport) (pkts : Array UdpPacket) : IO UdpTransport := do
  if pkts.size == 0 then return t
  match t.backend with
  | .xdpZeroCopy | .xdpCopy =>
    let mut xs := t.xdp
    for p in pkts do
      let (_, xs1) ← Xdp.sendUdp xs p.ip p.port p.data
      xs := xs1
    return { t with xdp := xs }
  | .ioUring =>
    let mut ips : Array UInt32 := Array.emptyWithCapacity pkts.size
    let mut ports : Array UInt16 := Array.emptyWithCapacity pkts.size
    let mut datas : Array ByteArray := Array.emptyWithCapacity pkts.size
    for p in pkts do
      ips := ips.push p.ip
      ports := ports.push p.port
      datas := datas.push p.data
    let u1 ← t.uring.sendBatch ips ports datas
    return { t with uring := u1 }
  | .socket =>
    for p in pkts do
      let _ ← Sys.sendTo t.fd p.ip p.port p.data
    return t

/-- Receives up to `maxPkts` UDP datagrams (waiting at most `timeoutMs` for the first datagram,
then draining any immediately ready datagrams in one batch). -/
def UdpTransport.recvBatch (t : UdpTransport) (timeoutMs : UInt64) (maxPkts : Nat) : IO (Array Sys.Datagram × UdpTransport) := do
  match t.backend with
  | .xdpZeroCopy | .xdpCopy =>
    let (dgs, xs1) ← Xdp.recvUdpBatch t.xdp timeoutMs maxPkts
    return (dgs, { t with xdp := xs1 })
  | .ioUring =>
    let (dgs, u1) ← t.uring.recvBatch timeoutMs maxPkts
    return (dgs, { t with uring := u1 })
  | .socket =>
    let mut out : Array Sys.Datagram := Array.emptyWithCapacity (if maxPkts > 64 then 64 else maxPkts)
    if timeoutMs > 0 then
      let ready ← Sys.keventWaitRead t.kq t.fd timeoutMs
      if !ready then
        return (#[], t)
    if maxPkts > 0 then
      Sys.setNonBlocking t.fd true
      for _ in [0:maxPkts] do
        let dg ← Sys.recvFrom t.fd 65536
        if dg.data.size == 0 then break
        out := out.push dg
      Sys.setNonBlocking t.fd false
    return (out, t)

def UdpTransport.close (t : UdpTransport) : IO Unit := do
  match t.backend with
  | .xdpZeroCopy | .xdpCopy => Xdp.close t.xdp
  | .ioUring => t.uring.close
  | .socket =>
    if !(Sys.isErr t.kq) && t.kq != 0 then Sys.close t.kq
    if t.fd != 0 then Sys.close t.fd

-- ------------------------------------------------------------------ Unified TCP Transport

inductive TcpBackend where
  | ioUring
  | socket
  deriving Inhabited, BEq

/-- Unified async TCP transport over an existing connected socket `fd`:
uses Linux `io_uring` (`IORING_OP_SEND` / `IORING_OP_RECV` + `IORING_OP_LINK_TIMEOUT`) when
available, and falls back to POSIX/BSD sockets + native macOS `kqueue` (`Sys.keventWaitRead`). -/
structure TcpTransport where
  backend : TcpBackend
  fd : UInt64
  kq : UInt64
  uring : IoUring.TcpIoUring
  timeoutMs : UInt64
  deriving Inhabited

def TcpTransport.empty : TcpTransport :=
  ⟨.socket, 0, invalidKq, IoUring.TcpIoUring.empty, 15000⟩

def TcpTransport.backendName (t : TcpTransport) : String :=
  match t.backend with
  | .ioUring => "io_uring"
  | .socket => if !(Sys.isErr t.kq) then "tcp-socket+kqueue" else "tcp-socket"

/-- Wraps an already-connected TCP `fd` in a `TcpTransport` (`io_uring` on Linux, `kqueue`/socket fallback). -/
def openTcp (fd timeoutMs : UInt64) : IO TcpTransport := do
  let ur ← IoUring.openTcp fd
  if ur.ok then
    return ⟨.ioUring, fd, invalidKq, ur.tcp, timeoutMs⟩
  let kq ← Sys.kqueue
  return ⟨.socket, fd, kq, IoUring.TcpIoUring.empty, timeoutMs⟩

/-- Sends all bytes of `data` on the TCP connection. -/
def TcpTransport.send (t : TcpTransport) (data : ByteArray) : IO (Bool × TcpTransport) := do
  match t.backend with
  | .ioUring =>
    let (ok, u1) ← t.uring.tcpSend data
    return (ok, { t with uring := u1 })
  | .socket =>
    let ok ← Sys.sendAll t.fd data
    return (ok, t)

/-- Waits up to `timeoutMs` and receives up to `maxBytes` from the TCP connection.
Returns `(data, err, updatedTransport)`; `data.size == 0 && err == ""` signals clean EOF. -/
def TcpTransport.recv (t : TcpTransport) (maxBytes : Nat) (timeoutMs : UInt64) : IO (ByteArray × String × TcpTransport) := do
  match t.backend with
  | .ioUring =>
    let (data, err, u1) ← t.uring.tcpRecv maxBytes timeoutMs
    return (data, err, { t with uring := u1 })
  | .socket =>
    if timeoutMs > 0 then
      let ready ← Sys.keventWaitRead t.kq t.fd timeoutMs
      if !ready then
        return (ByteArray.empty, "timed out", t)
      Sys.setTimeout t.fd 20 timeoutMs
    let buf := Sys.scratch maxBytes
    let r ← Sys.syscall 0 t.fd (Unsafe.addr buf + 24) maxBytes.toUInt64 0 0 0
    if Sys.isErr r then
      return (ByteArray.empty, s!"read failed (errno {Sys.errno r})", t)
    let data ← Sys.setSize buf r
    return (data, "", t)

/-- Closes the `TcpTransport`, releasing any `io_uring` / `kqueue` resources and closing `fd`. -/
def TcpTransport.close (t : TcpTransport) : IO Unit := do
  match t.backend with
  | .ioUring =>
    t.uring.close
    if t.fd != 0 then Sys.close t.fd
  | .socket =>
    if !(Sys.isErr t.kq) && t.kq != 0 then Sys.close t.kq
    if t.fd != 0 then Sys.close t.fd

/-- Runtime capability report of kernel-bypass & async networking backends on this host. -/
def probeReport : IO String := do
  let (hasXdp, xMsg) ← Xdp.probeSupport
  let ur ← IoUring.probeSupport
  let kqProbe ← Sys.kqueue
  let hasKq := !(Sys.isErr kqProbe)
  if hasKq && kqProbe != 0 then Sys.close kqProbe
  let sockDesc := if hasKq then "udp/tcp-socket (kqueue)" else "udp/tcp-socket (POSIX/poll)"
  let defBackend :=
    if ur.supported then
      if hasXdp then "af_xdp (with --iface) -> io_uring (default)" else "io_uring"
    else if hasXdp then "af_xdp (with --iface) -> " ++ sockDesc
    else sockDesc
  let s :=
    "network transport (kernel capabilities):\n" ++
    s!"  AF_XDP      {if hasXdp then "yes" else "no"} ({xMsg})\n" ++
    s!"  io_uring    {if ur.supported then "yes" else "no"} ({ur.detail})\n" ++
    s!"  kqueue      {if hasKq then "yes (native BSD/macOS)" else "no"}\n" ++
    s!"  fallback    {defBackend}\n"
  return s

end Transport
end Net
