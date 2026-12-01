import Rt

/-!
# WebAssembly (wasm32) runtime and host import layer

On-demand `env.*` WebAssembly host imports: a module imports ONLY the host functions its
reachable code actually calls. Pure verification modules (such as `build/leanverify.wasm`)
import only `env.exit`, `env.write_stdout`, and `env.write_stderr`. Full client and test
modules gain writable filesystem I/O, TCP/UDP sockets, DNS resolution, pipes, shared memory
(`env.shm` with WebAssembly atomics and `memory.atomic.wait32`/`notify`), and multi-worker
`fork`/`wait` backed by Node `worker_threads`.

Linear memory layout (see `docs/WASM.md`):
- `0x0000..0x0FFF`: 4 KiB null guard zone
- `0x1000..0x1FFF`: runtime page (`Rt.page 0 = 0x1000`)
  - `Rt.page 0x20`: `wasmBrk` (linear-memory mmap cursor)
  - `Rt.page 0x28`: `wasmEnd` (linear-memory mmap limit)
- `0x2000..`: BSS globals, followed by active data segment (literals), then dynamic heap grown via `memory.grow`.
- `0x80000000..` (when `MAP_SHARED` / `fork` is reachable): shared linear memory (`env.shm`, Memory 1).
-/

namespace Wasm

-- WebAssembly linear-memory & shared-memory instructions (lowered directly by leanc/gen_wasm.c; not host imports).
@[extern "leanc_w_memory_grow"] opaque memGrow (pages : UInt64) : IO UInt64
@[extern "leanc_w_memory_size"] opaque memSize : IO UInt64
@[extern "leanc_w_shm_grow"] opaque shmGrow (pages : UInt64) : IO UInt64
@[extern "leanc_w_shm_wait32"] opaque shmWait32 (off expected : UInt32) (timeoutNs : UInt64) : IO UInt32
@[extern "leanc_w_shm_notify"] opaque shmNotify (off count : UInt32) : IO UInt32

-- Core host imports (`env.*`): only imported in the .wasm module when reachable.
@[extern "leanc_w_write_stdout"] opaque hostWriteStdout (ptr len : UInt32) : IO UInt32
@[extern "leanc_w_write_stderr"] opaque hostWriteStderr (ptr len : UInt32) : IO UInt32
@[extern "leanc_w_clock_ms"] opaque hostClockMs : IO UInt64
@[extern "leanc_w_random_bytes"] opaque hostRandomBytes (ptr len : UInt32) : IO UInt32
@[extern "leanc_w_exit"] opaque hostExit (code : UInt32) : IO Unit

-- Buffer-passing host imports (`env.*`) for browser / Web Worker RPC.
@[extern "leanc_w_input_len"] opaque hostInputLen : IO UInt32
@[extern "leanc_w_input_read"] opaque hostInputRead (ptr off len : UInt32) : IO UInt32
@[extern "leanc_w_output_write"] opaque hostOutputWrite (ptr len : UInt32) : IO UInt32

-- Filesystem host imports (`env.*`): imported on demand only when reachable.
@[extern "leanc_w_fs_open"] opaque hostFsOpen (pathPtr pathLen : UInt32) : IO UInt32
@[extern "leanc_w_fs_open_flags"] opaque hostFsOpenFlags (pathPtr pathLen flags mode : UInt32) : IO UInt32
@[extern "leanc_w_fs_read"] opaque hostFsRead (fd ptr len : UInt32) : IO UInt32
@[extern "leanc_w_fs_write"] opaque hostFsWrite (fd ptr len : UInt32) : IO UInt32
@[extern "leanc_w_fs_pread"] opaque hostFsPread (fd ptr len : UInt32) (off : UInt64) : IO UInt32
@[extern "leanc_w_fs_pwrite"] opaque hostFsPwrite (fd ptr len : UInt32) (off : UInt64) : IO UInt32
@[extern "leanc_w_fs_fsync"] opaque hostFsFsync (fd : UInt32) : IO UInt32
@[extern "leanc_w_fs_ftruncate"] opaque hostFsFtruncate (fd : UInt32) (len : UInt64) : IO UInt32
@[extern "leanc_w_fs_stat"] opaque hostFsStat (pathPtr pathLen outBuf : UInt32) : IO UInt32
@[extern "leanc_w_fs_fstat"] opaque hostFsFstat (fd outBuf : UInt32) : IO UInt32
@[extern "leanc_w_fs_statfs"] opaque hostFsStatfs (pathPtr pathLen outBuf : UInt32) : IO UInt32
@[extern "leanc_w_fs_unlink"] opaque hostFsUnlink (pathPtr pathLen : UInt32) : IO UInt32
@[extern "leanc_w_fs_rename"] opaque hostFsRename (oldPtr oldLen newPtr newLen : UInt32) : IO UInt32
@[extern "leanc_w_fs_mkdir"] opaque hostFsMkdir (pathPtr pathLen mode : UInt32) : IO UInt32
@[extern "leanc_w_fs_lseek"] opaque hostFsLseek (fd : UInt32) (off : UInt64) (whence : UInt32) : IO UInt64
@[extern "leanc_w_fs_close"] opaque hostFsClose (fd : UInt32) : IO UInt32
@[extern "leanc_w_fs_mmap_file"] opaque hostFsMmapFile (fd ptr len : UInt32) (off : UInt64) : IO UInt32

-- TCP/UDP sockets & DNS host imports (`env.*`): imported on demand only when reachable.
@[extern "leanc_w_sock_open"] opaque hostSockOpen (domain stype proto : UInt32) : IO UInt32
@[extern "leanc_w_sock_connect"] opaque hostSockConnect (fd addr port : UInt32) : IO UInt32
@[extern "leanc_w_sock_bind"] opaque hostSockBind (fd addr port : UInt32) : IO UInt32
@[extern "leanc_w_sock_listen"] opaque hostSockListen (fd backlog : UInt32) : IO UInt32
@[extern "leanc_w_sock_accept"] opaque hostSockAccept (fd outMeta : UInt32) : IO UInt32
@[extern "leanc_w_sock_getsockname"] opaque hostSockGetsockname (fd outMeta : UInt32) : IO UInt32
@[extern "leanc_w_sock_setsockopt"] opaque hostSockSetsockopt (fd level opt : UInt32) (val0 val1 : UInt64) : IO UInt32
@[extern "leanc_w_sock_send"] opaque hostSockSend (fd ptr len : UInt32) : IO UInt32
@[extern "leanc_w_sock_recv"] opaque hostSockRecv (fd ptr len : UInt32) : IO UInt32
@[extern "leanc_w_sock_sendto"] opaque hostSockSendto (fd ptr len addr port : UInt32) : IO UInt32
@[extern "leanc_w_sock_recvfrom"] opaque hostSockRecvfrom (fd ptr len outMeta : UInt32) : IO UInt32
@[extern "leanc_w_sock_close"] opaque hostSockClose (fd : UInt32) : IO UInt32
@[extern "leanc_w_sock_poll"] opaque hostSockPoll (fd events timeoutMs : UInt32) : IO UInt32
@[extern "leanc_w_dns_resolve"] opaque hostDnsResolve (hostPtr hostLen outIp4 : UInt32) : IO UInt32

-- Pipes, fcntl, sleep, workers & CLI args (`env.*`): imported on demand only when reachable.
@[extern "leanc_w_pipe_open"] opaque hostPipeOpen (outFdsPtr : UInt32) : IO UInt32
@[extern "leanc_w_fd_fcntl"] opaque hostFdFcntl (fd cmd arg : UInt32) : IO UInt32
@[extern "leanc_w_sleep_ms"] opaque hostSleepMs (ms : UInt32) : IO UInt32
@[extern "leanc_w_worker_wait"] opaque hostWorkerWait (pid : UInt64) (statusOutPtr options : UInt32) : IO UInt64
@[extern "leanc_w_worker_kill"] opaque hostWorkerKill (pid : UInt64) (sig : UInt32) : IO UInt32
@[extern "leanc_w_proc_getpid"] opaque hostProcGetpid : IO UInt32
@[extern "leanc_w_proc_argc"] opaque hostProcArgc : IO UInt32
@[extern "leanc_w_proc_argv"] opaque hostProcArgv (idx ptr cap : UInt32) : IO UInt32

def wasmBrk : UInt64 := Rt.page 0x20
def wasmEnd : UInt64 := Rt.page 0x28

/-- Sign-extends a 32-bit signed host result (`>= 0` success, negative `-errno`) to 64 bits. -/
def sx32 (r : UInt32) : UInt64 :=
  let v := r.toUInt64
  if v &&& 0x80000000 != 0 then v ||| 0xFFFFFFFF00000000 else v

/-- Length of a NUL-terminated C string in linear memory. -/
def cstrLen (cpath : UInt64) : IO UInt64 := do
  let mut len : UInt64 := 0
  repeat
    let c ← Mem.load8 (cpath + len)
    if c == 0 then
      break
    len := len + 1
  return len

/-- Reads host-order `(ip, port)` from a Linux `struct sockaddr_in`. -/
def readSockaddrIn (saPtr : UInt64) : IO (UInt32 × UInt32) := do
  let p0 ← Mem.load8 (saPtr + 2)
  let p1 ← Mem.load8 (saPtr + 3)
  let a0 ← Mem.load8 (saPtr + 4)
  let a1 ← Mem.load8 (saPtr + 5)
  let a2 ← Mem.load8 (saPtr + 6)
  let a3 ← Mem.load8 (saPtr + 7)
  let ip := (a0 <<< 24) ||| (a1 <<< 16) ||| (a2 <<< 8) ||| a3
  let port := (p0 <<< 8) ||| p1
  return (ip.toUInt32, port.toUInt32)

/-- Writes host-order `(ip, port)` into a Linux `struct sockaddr_in`. -/
def writeSockaddrIn (saPtr saLenPtr ip port : UInt64) : IO Unit := do
  if saPtr != 0 then
    Mem.fill saPtr 0 16
    Mem.store8 saPtr 2
    Mem.store8 (saPtr + 2) ((port >>> 8) &&& 0xFF)
    Mem.store8 (saPtr + 3) (port &&& 0xFF)
    Mem.store8 (saPtr + 4) ((ip >>> 24) &&& 0xFF)
    Mem.store8 (saPtr + 5) ((ip >>> 16) &&& 0xFF)
    Mem.store8 (saPtr + 6) ((ip >>> 8) &&& 0xFF)
    Mem.store8 (saPtr + 7) (ip &&& 0xFF)
  if saLenPtr != 0 then
    Mem.store32 saLenPtr 16

/-- Anonymous private mapping backed by WebAssembly `memory.grow` (zeroed by spec). -/
def sysMmap (len : UInt64) : IO UInt64 := do
  let aligned : UInt64 := if len == 0 then 4096 else (len + 4095) &&& 0xFFFFFFFFFFFFF000
  let brk ← Mem.load64 wasmBrk
  let endp ← Mem.load64 wasmEnd
  if brk != 0 && brk + aligned <= endp then
    Mem.store64 wasmBrk (brk + aligned)
    return brk
  let pages := (aligned + 65535) >>> 16
  let prev ← memGrow pages
  if prev == 0xFFFFFFFFFFFFFFFF then
    return 0 - 12
  let base := prev * 65536
  Mem.store64 wasmBrk (base + aligned)
  Mem.store64 wasmEnd (base + pages * 65536)
  return base

/-- Anonymous shared mapping (`MAP_SHARED | MAP_ANONYMOUS`) backed by shared Memory 1 (`env.shm`).
Pointers carry bit 31 (`0x80000000`) so `Mem.*` intrinsics route them to atomic operations on Memory 1. -/
def sysMmapShared (len : UInt64) : IO UInt64 := do
  let aligned : UInt64 := if len == 0 then 4096 else (len + 4095) &&& 0xFFFFFFFFFFFFF000
  let pages := (aligned + 65535) >>> 16
  let prev ← shmGrow pages
  if prev == 0xFFFFFFFFFFFFFFFF then
    return 0 - 12
  return 0x80000000 ||| (prev * 65536)

/-- File-backed `mmap`: allocates linear memory and populates it from `fd` at `off`. -/
def sysMmapFile (len _prot _flags fd off : UInt64) : IO UInt64 := do
  if len == 0 then
    return 0 - 22
  let ptr ← sysMmap len
  if ptr > 0xFFFFFFFFFFFFF000 then
    return ptr
  let r ← hostFsMmapFile fd.toUInt32 ptr.toUInt32 len.toUInt32 off
  if r &&& 0x80000000 != 0 then
    return sx32 r
  return ptr

/-- General `mmap` dispatcher when `flags` is not a compile-time constant. -/
def sysMmapAny (len prot flags fd off : UInt64) : IO UInt64 := do
  if flags &&& 0x40000 != 0 then
    return 0 - 22
  if flags &&& 0x20 != 0 then
    if flags &&& 0x01 != 0 then
      sysMmapShared len
    else
      sysMmap len
  else
    sysMmapFile len prot flags fd off

def sysMprotect (prot : UInt64) : IO UInt64 := do
  -- Refuse PROT_EXEC (Fast.codeLoad) so callers take portable Lean paths.
  if prot &&& 4 != 0 then
    return 0 - 13
  return 0

def sysWrite (fd ptr len : UInt64) : IO UInt64 := do
  if fd == 1 then
    let r ← hostWriteStdout ptr.toUInt32 len.toUInt32
    return r.toUInt64
  if fd == 2 then
    let r ← hostWriteStderr ptr.toUInt32 len.toUInt32
    return r.toUInt64
  let r ← hostFsWrite fd.toUInt32 ptr.toUInt32 len.toUInt32
  if r == 0xFFFFFFFF then
    return 0 - 9
  return sx32 r

def sysExit (code : UInt64) : IO UInt64 := do
  hostExit code.toUInt32
  return 0

def sysClock (ts : UInt64) : IO UInt64 := do
  let ms ← hostClockMs
  Mem.store64 ts (ms / 1000)
  Mem.store64 (ts + 8) ((ms % 1000) * 1000000)
  return 0

def sysRandom (ptr len : UInt64) : IO UInt64 := do
  let r ← hostRandomBytes ptr.toUInt32 len.toUInt32
  if r == 0xFFFFFFFF then
    return 0 - 5
  return r.toUInt64

def sysOpen (cpath : UInt64) : IO UInt64 := do
  let len ← cstrLen cpath
  let r ← hostFsOpen cpath.toUInt32 len.toUInt32
  if r == 0xFFFFFFFF then
    return 0 - 2
  return sx32 r

def sysOpenFlags (cpath flags mode : UInt64) : IO UInt64 := do
  let len ← cstrLen cpath
  let r ← hostFsOpenFlags cpath.toUInt32 len.toUInt32 flags.toUInt32 mode.toUInt32
  if r == 0xFFFFFFFF then
    return 0 - 2
  return sx32 r

def sysRead (fd ptr len : UInt64) : IO UInt64 := do
  let r ← hostFsRead fd.toUInt32 ptr.toUInt32 len.toUInt32
  if r == 0xFFFFFFFF then
    return 0 - 5
  return sx32 r

def sysClose (fd : UInt64) : IO UInt64 := do
  let r ← hostFsClose fd.toUInt32
  return sx32 r

def sysStat (cpath outBuf : UInt64) : IO UInt64 := do
  let len ← cstrLen cpath
  let r ← hostFsStat cpath.toUInt32 len.toUInt32 outBuf.toUInt32
  return sx32 r

def sysFstat (fd outBuf : UInt64) : IO UInt64 := do
  let r ← hostFsFstat fd.toUInt32 outBuf.toUInt32
  return sx32 r

def sysStatfs (cpath outBuf : UInt64) : IO UInt64 := do
  let len ← cstrLen cpath
  let r ← hostFsStatfs cpath.toUInt32 len.toUInt32 outBuf.toUInt32
  return sx32 r

def sysPread (fd ptr len off : UInt64) : IO UInt64 := do
  let r ← hostFsPread fd.toUInt32 ptr.toUInt32 len.toUInt32 off
  return sx32 r

def sysPwrite (fd ptr len off : UInt64) : IO UInt64 := do
  let r ← hostFsPwrite fd.toUInt32 ptr.toUInt32 len.toUInt32 off
  return sx32 r

def sysFsync (fd : UInt64) : IO UInt64 := do
  let r ← hostFsFsync fd.toUInt32
  return sx32 r

def sysFtruncate (fd len : UInt64) : IO UInt64 := do
  let r ← hostFsFtruncate fd.toUInt32 len
  return sx32 r

def sysUnlink (cpath : UInt64) : IO UInt64 := do
  let len ← cstrLen cpath
  let r ← hostFsUnlink cpath.toUInt32 len.toUInt32
  return sx32 r

def sysRename (oldPath newPath : UInt64) : IO UInt64 := do
  let oldLen ← cstrLen oldPath
  let newLen ← cstrLen newPath
  let r ← hostFsRename oldPath.toUInt32 oldLen.toUInt32 newPath.toUInt32 newLen.toUInt32
  return sx32 r

def sysMkdir (cpath mode : UInt64) : IO UInt64 := do
  let len ← cstrLen cpath
  let r ← hostFsMkdir cpath.toUInt32 len.toUInt32 mode.toUInt32
  return sx32 r

def sysLseek (fd off whence : UInt64) : IO UInt64 :=
  hostFsLseek fd.toUInt32 off whence.toUInt32

def sysPipe (fdsPtr : UInt64) : IO UInt64 := do
  let r ← hostPipeOpen fdsPtr.toUInt32
  return sx32 r

def sysFcntl (fd cmd arg : UInt64) : IO UInt64 := do
  let r ← hostFdFcntl fd.toUInt32 cmd.toUInt32 arg.toUInt32
  return sx32 r

def sysSleep (tsPtr : UInt64) : IO UInt64 := do
  if tsPtr != 0 then
    let sec ← Mem.load64 tsPtr
    let nsec ← Mem.load64 (tsPtr + 8)
    let ms := sec * 1000 + (nsec + 999999) / 1000000
    if ms > 0 then
      let _ ← hostSleepMs ms.toUInt32
      pure ()
  return 0

def sysGetpid : IO UInt64 := do
  let p ← hostProcGetpid
  return p.toUInt64

def sysPoll (pfds nfds timeoutMs : UInt64) : IO UInt64 := do
  if nfds == 0 then
    return 0
  let fd ← Mem.load32 pfds
  let ev ← Mem.load16 (pfds + 4)
  let rev ← hostSockPoll fd.toUInt32 ev.toUInt32 timeoutMs.toUInt32
  if rev &&& 0x80000000 != 0 then
    return sx32 rev
  Mem.store16 (pfds + 6) rev.toUInt64
  return if rev != 0 then 1 else 0

def sysSocket (domain stype proto : UInt64) : IO UInt64 := do
  let r ← hostSockOpen domain.toUInt32 (stype &&& 0xF).toUInt32 proto.toUInt32
  return sx32 r

def sysConnect (fd saPtr _saLen : UInt64) : IO UInt64 := do
  let (ip, port) ← readSockaddrIn saPtr
  let r ← hostSockConnect fd.toUInt32 ip port
  return sx32 r

def sysBind (fd saPtr _saLen : UInt64) : IO UInt64 := do
  let (ip, port) ← readSockaddrIn saPtr
  let r ← hostSockBind fd.toUInt32 ip port
  return sx32 r

def sysListen (fd backlog : UInt64) : IO UInt64 := do
  let r ← hostSockListen fd.toUInt32 backlog.toUInt32
  return sx32 r

def sysAccept (fd saPtr saLenPtr : UInt64) : IO UInt64 := do
  let metaBuf ← Rt.alloc 16
  let r ← hostSockAccept fd.toUInt32 metaBuf.toUInt32
  if r &&& 0x80000000 == 0 then
    let ip ← Mem.load32 metaBuf
    let port ← Mem.load32 (metaBuf + 4)
    writeSockaddrIn saPtr saLenPtr ip port
  Rt.free metaBuf 16
  return sx32 r

def sysGetsockname (fd saPtr saLenPtr : UInt64) : IO UInt64 := do
  let metaBuf ← Rt.alloc 16
  let r ← hostSockGetsockname fd.toUInt32 metaBuf.toUInt32
  if r &&& 0x80000000 == 0 then
    let ip ← Mem.load32 metaBuf
    let port ← Mem.load32 (metaBuf + 4)
    writeSockaddrIn saPtr saLenPtr ip port
  Rt.free metaBuf 16
  return sx32 r

def sysSetsockopt (fd level opt valPtr valLen : UInt64) : IO UInt64 := do
  let v0 ← if valLen >= 8 then Mem.load64 valPtr else if valLen >= 4 then Mem.load32 valPtr else pure 0
  let v1 ← if valLen >= 16 then Mem.load64 (valPtr + 8) else pure 0
  let r ← hostSockSetsockopt fd.toUInt32 level.toUInt32 opt.toUInt32 v0 v1
  return sx32 r

def sysSendto (fd ptr len _flags saPtr _saLen : UInt64) : IO UInt64 := do
  if saPtr == 0 then
    let r ← hostSockSend fd.toUInt32 ptr.toUInt32 len.toUInt32
    return sx32 r
  let (ip, port) ← readSockaddrIn saPtr
  let r ← hostSockSendto fd.toUInt32 ptr.toUInt32 len.toUInt32 ip port
  return sx32 r

def sysRecvfrom (fd ptr len _flags saPtr saLenPtr : UInt64) : IO UInt64 := do
  if saPtr == 0 then
    let r ← hostSockRecv fd.toUInt32 ptr.toUInt32 len.toUInt32
    return sx32 r
  let metaBuf ← Rt.alloc 16
  let r ← hostSockRecvfrom fd.toUInt32 ptr.toUInt32 len.toUInt32 metaBuf.toUInt32
  if r &&& 0x80000000 == 0 then
    let ip ← Mem.load32 metaBuf
    let port ← Mem.load32 (metaBuf + 4)
    writeSockaddrIn saPtr saLenPtr ip port
  Rt.free metaBuf 16
  return sx32 r

def sysWaitpid (pid statusPtr options : UInt64) : IO UInt64 :=
  hostWorkerWait pid statusPtr.toUInt32 options.toUInt32

def sysKill (pid sig : UInt64) : IO UInt64 := do
  let r ← hostWorkerKill pid sig.toUInt32
  return sx32 r

def sysFutex (addr op val tsPtr : UInt64) : IO UInt64 := do
  if addr &&& 0x80000000 == 0 then
    return 0
  let off := (addr &&& 0x7FFFFFFF).toUInt32
  let cmd := op &&& 127
  if cmd == 0 then
    let timeoutNs : UInt64 ←
      if tsPtr == 0 then
        pure 0xFFFFFFFFFFFFFFFF
      else do
        let sec ← Mem.load64 tsPtr
        let nsec ← Mem.load64 (tsPtr + 8)
        pure (sec * 1000000000 + nsec)
    let _ ← shmWait32 off val.toUInt32 timeoutNs
    return 0
  if cmd == 1 then
    let woken ← shmNotify off val.toUInt32
    return woken.toUInt64
  return 0 - 38

/-- Host-backed IPv4 DNS resolution (`Dns.resolve` override on wasm32). -/
def dnsResolve (host : UInt64) : IO UInt32 := do
  let len ← Mem.load64 (host + 8)
  let out ← Rt.alloc 16
  Mem.store32 out 0
  let r ← hostDnsResolve (host + 24).toUInt32 len.toUInt32 out.toUInt32
  let ip ← Mem.load32 out
  Rt.free out 16
  return if r == 0 then ip.toUInt32 else 0

/-- Host-backed CLI `argc` (`Rt.argc` override on wasm32). -/
def rtArgc : IO UInt64 := do
  let n ← hostProcArgc
  return n.toUInt64

/-- Host-backed CLI `argv[i]` (`Rt.argv` override on wasm32). -/
def rtArgv (i : UInt64) : IO UInt64 := do
  let len32 ← hostProcArgv i.toUInt32 0 0
  let len := len32.toUInt64
  let s ← Rt.baNew len
  if len > 0 then
    let _ ← hostProcArgv i.toUInt32 (s + 24).toUInt32 len32
    Mem.store64 (s + 8) len
  return s

/-- Direct socket close helper (alias for `env.sock_close`). -/
def sockClose (fd : UInt64) : IO UInt64 := do
  let r ← hostSockClose fd.toUInt32
  return sx32 r

/-- Generic Linux x86-64 syscall dispatcher (fallback for non-constant syscall numbers). -/
def syscall (n a b c d e f : UInt64) : IO UInt64 := do
  if n == 0 then sysRead a b c
  else if n == 1 then sysWrite a b c
  else if n == 2 then sysOpenFlags a b c
  else if n == 3 then sysClose a
  else if n == 4 then sysStat a b
  else if n == 5 then sysFstat a b
  else if n == 7 then sysPoll a b c
  else if n == 8 then sysLseek a b c
  else if n == 9 then sysMmapAny b c d e f
  else if n == 10 then sysMprotect c
  else if n == 11 || n == 13 || n == 14 || n == 28 || n == 127 || n == 157 then return 0
  else if n == 16 then return 0 - 25
  else if n == 17 then sysPread a b c d
  else if n == 18 then sysPwrite a b c d
  else if n == 22 then sysPipe a
  else if n == 35 then sysSleep a
  else if n == 39 then sysGetpid
  else if n == 41 then sysSocket a b c
  else if n == 42 then sysConnect a b c
  else if n == 43 then sysAccept a b c
  else if n == 44 then sysSendto a b c d e f
  else if n == 45 then sysRecvfrom a b c d e f
  else if n == 49 then sysBind a b c
  else if n == 50 then sysListen a b
  else if n == 51 then sysGetsockname a b c
  else if n == 54 then sysSetsockopt a b c d e
  else if n == 55 then return 0 - 92
  else if n == 61 then sysWaitpid a b c
  else if n == 62 then sysKill a b
  else if n == 72 then sysFcntl a b c
  else if n == 74 then sysFsync a
  else if n == 77 then sysFtruncate a b
  else if n == 82 then sysRename a b
  else if n == 83 then sysMkdir a b
  else if n == 87 then sysUnlink a
  else if n == 137 then sysStatfs a b
  else if n == 202 then sysFutex a b c d
  else if n == 228 then sysClock b
  else if n == 231 || n == 60 then sysExit a
  else if n == 318 then sysRandom a b
  else return 0 - 38

@[extern "leanc_ofptr"] opaque ofPtrBytes (p : UInt64) : ByteArray
@[extern "leanc_ptr"] opaque ptrBytes (b : @& ByteArray) : UInt64

/-- Reads the host-supplied input buffer into a fresh Lean `ByteArray`. -/
def readInput : IO ByteArray := do
  let len32 ← hostInputLen
  let len := len32.toUInt64
  let p ← Rt.baNew len
  if len > 0 then
    let _ ← hostInputRead (p + 24).toUInt32 0 len32
    Mem.store64 (p + 8) len
  return ofPtrBytes p

/-- Copies a Lean `ByteArray` into the host output buffer via `env.output_write`. -/
def writeOutput (b : ByteArray) : IO Unit := do
  let p := ptrBytes b
  let len ← Mem.load64 (p + 8)
  let _ ← hostOutputWrite (p + 24).toUInt32 len.toUInt32
  pure ()

/-- Copies raw linear-memory bytes `[ptr, ptr+len)` into a fresh Lean `ByteArray`. -/
def bytesFromLinear (ptr len : UInt64) : IO ByteArray := do
  let p ← Rt.baNew len
  if len > 0 then
    Mem.copy (p + 24) ptr len
    Mem.store64 (p + 8) len
  return ofPtrBytes p

/-- Copies a Lean `ByteArray` into a freshly `Rt.alloc`'d linear buffer, returning `(ptr, len)`. -/
def bytesToLinear (b : ByteArray) : IO (UInt64 × UInt64) := do
  let p := ptrBytes b
  let len ← Mem.load64 (p + 8)
  let out ← Rt.alloc (if len == 0 then 16 else len)
  if len > 0 then
    Mem.copy out (p + 24) len
  return (out, len)

end Wasm
