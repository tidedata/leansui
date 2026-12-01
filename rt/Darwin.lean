import Rt

/-!
# The Linux system calls, on macOS

`Rt` and `Sys` speak the Linux x86-64 system call interface. macOS has no
stable system call interface of its own: programs go through libSystem. On
`--target arm64-macos`, leanc compiles every `Sys.syscall n a b c d e f` as
a call to `Darwin.syscall` below, which does what Linux would have done with
the libSystem function of the same purpose, translating what differs:
flag and option numbers, `sockaddr_in` (Darwin's starts with a length
byte), the `stat` and `statfs` layouts, clock ids, and errors (libSystem
returns -1 and sets `errno`; Linux returns `-errno`, with its own numbers).

The futex becomes `os_sync_wait_on_address` / `os_sync_wake_by_address_*`
(public since macOS 14.4) with the flag for memory shared between
processes, which is what `Ipc` needs across `fork`.

Each `leanc_c_NAME` extern is a call to the C function `NAME` in libSystem
(`leanc_cvN_NAME`: a variadic one, with N named arguments). Under the
official toolchain this file only type-checks.
-/

namespace Darwin

@[extern "leanc_c_read"] opaque cRead (fd p n : UInt64) : IO UInt64
@[extern "leanc_c_write"] opaque cWrite (fd p n : UInt64) : IO UInt64
@[extern "leanc_cv2_open"] opaque cOpen (path flags mode : UInt64) : IO UInt64
@[extern "leanc_c_close"] opaque cClose (fd : UInt64) : IO UInt64
@[extern "leanc_c_fsync"] opaque cFsync (fd : UInt64) : IO UInt64
@[extern "leanc_c_fstat"] opaque cFstat (fd p : UInt64) : IO UInt64
@[extern "leanc_c_mmap"] opaque cMmap (addr len prot flags fd off : UInt64) : IO UInt64
@[extern "leanc_c_mprotect"] opaque cMprotect (addr len prot : UInt64) : IO UInt64
@[extern "leanc_c_munmap"] opaque cMunmap (addr len : UInt64) : IO UInt64
@[extern "leanc_c_signal"] opaque cSignal (sig handler : UInt64) : IO UInt64
@[extern "leanc_c_isatty"] opaque cIsatty (fd : UInt64) : IO UInt64
@[extern "leanc_c_pread"] opaque cPread (fd p n off : UInt64) : IO UInt64
@[extern "leanc_c_pipe"] opaque cPipe (fds : UInt64) : IO UInt64
@[extern "leanc_c_nanosleep"] opaque cNanosleep (ts rem : UInt64) : IO UInt64
@[extern "leanc_c_getpid"] opaque cGetpid : IO UInt64
@[extern "leanc_c_socket"] opaque cSocket (domain type proto : UInt64) : IO UInt64
@[extern "leanc_c_connect"] opaque cConnect (fd sa len : UInt64) : IO UInt64
@[extern "leanc_c_accept"] opaque cAccept (fd sa lenp : UInt64) : IO UInt64
@[extern "leanc_c_sendto"] opaque cSendto (fd p n flags sa len : UInt64) : IO UInt64
@[extern "leanc_c_recvfrom"] opaque cRecvfrom (fd p n flags sa lenp : UInt64) : IO UInt64
@[extern "leanc_c_bind"] opaque cBind (fd sa len : UInt64) : IO UInt64
@[extern "leanc_c_listen"] opaque cListen (fd backlog : UInt64) : IO UInt64
@[extern "leanc_c_getsockname"] opaque cGetsockname (fd sa lenp : UInt64) : IO UInt64
@[extern "leanc_c_setsockopt"] opaque cSetsockopt (fd level opt p len : UInt64) : IO UInt64
@[extern "leanc_c_fork"] opaque cFork : IO UInt64
@[extern "leanc_c_waitpid"] opaque cWaitpid (pid status options : UInt64) : IO UInt64
@[extern "leanc_c_kill"] opaque cKill (pid sig : UInt64) : IO UInt64
@[extern "leanc_cv2_fcntl"] opaque cFcntl (fd cmd arg : UInt64) : IO UInt64
@[extern "leanc_c_rename"] opaque cRename (a b : UInt64) : IO UInt64
@[extern "leanc_c_mkdir"] opaque cMkdir (path mode : UInt64) : IO UInt64
@[extern "leanc_c_unlink"] opaque cUnlink (path : UInt64) : IO UInt64
@[extern "leanc_c_statfs"] opaque cStatfs (path p : UInt64) : IO UInt64
@[extern "leanc_c_clock_gettime"] opaque cClockGettime (clk ts : UInt64) : IO UInt64
@[extern "leanc_c_getentropy"] opaque cGetentropy (p n : UInt64) : IO UInt64
@[extern "leanc_c__exit"] opaque cExit (code : UInt64) : IO UInt64
@[extern "leanc_c___error"] opaque cErrno : IO UInt64
@[extern "leanc_c_sigprocmask"] opaque cSigprocmask (how set old : UInt64) : IO UInt64
@[extern "leanc_c_sigpending"] opaque cSigpending (set : UInt64) : IO UInt64
@[extern "leanc_c_os_sync_wait_on_address"] opaque cWait (addr value size flags : UInt64) : IO UInt64
@[extern "leanc_c_os_sync_wait_on_address_with_timeout"]
opaque cWaitTimeout (addr value size flags clock ns : UInt64) : IO UInt64
@[extern "leanc_c_os_sync_wake_by_address_any"] opaque cWakeAny (addr size flags : UInt64) : IO UInt64
@[extern "leanc_c_os_sync_wake_by_address_all"] opaque cWakeAll (addr size flags : UInt64) : IO UInt64
@[extern "leanc_c_sysctlbyname"] opaque cSysctlbyname (name old oldlenp new newlen : UInt64) : IO UInt64
@[extern "leanc_c_poll"] opaque cPoll (fds nfds timeout : UInt64) : IO UInt64
@[extern "leanc_c_kqueue"] opaque cKqueue : IO UInt64
@[extern "leanc_c_kevent"] opaque cKevent (kq chg nchg evt nevt ts : UInt64) : IO UInt64
@[extern "leanc_c_getenv"] opaque cGetenv (name : UInt64) : IO UInt64

/-- A C `int` result as a 64-bit number (the upper half of the register is not defined). -/
def sx32 (r : UInt64) : UInt64 := if r &&& 0x80000000 != 0 then r ||| 0xFFFFFFFF00000000 else r &&& 0xFFFFFFFF

/-- Linux's number for a Darwin `errno`. -/
def linuxErrno (e : UInt64) : UInt64 :=
  if e == 11 then 35        -- EDEADLK
  else if e < 35 then e     -- EPERM .. ERANGE are the same
  else if e == 35 then 11   -- EAGAIN
  else if e == 36 then 115  -- EINPROGRESS
  else if e == 37 then 114  -- EALREADY
  else if e <= 59 then e + 50 -- ENOTSOCK (38 -> 88) .. ETOOMANYREFS (59 -> 109)
  else if e == 60 then 110  -- ETIMEDOUT
  else if e == 61 then 111  -- ECONNREFUSED
  else if e == 62 then 40   -- ELOOP
  else if e == 63 then 36   -- ENAMETOOLONG
  else if e == 64 then 112  -- EHOSTDOWN
  else if e == 65 then 113  -- EHOSTUNREACH
  else if e == 66 then 39   -- ENOTEMPTY
  else e

/-- `-errno`, in Linux's numbering. -/
def fail : IO UInt64 := do
  let p ← cErrno
  let e ← Mem.load32 p
  return 0 - linuxErrno e

/-- A result that is -1 on error (`ssize_t`, pointers). -/
def ret (r : UInt64) : IO UInt64 := do
  if r == 0xFFFFFFFFFFFFFFFF then
    let e ← fail
    return e
  return r

/-- A result that is a C `int`. -/
def retInt (r : UInt64) : IO UInt64 := ret (sx32 r)

def openFlags (f : UInt64) : UInt64 :=
  (f &&& 3) ||| (if f &&& 0x40 != 0 then 0x200 else 0) ||| (if f &&& 0x80 != 0 then 0x800 else 0) |||
    (if f &&& 0x200 != 0 then 0x400 else 0) ||| (if f &&& 0x400 != 0 then 0x8 else 0) |||
    (if f &&& 0x800 != 0 then 0x4 else 0) ||| (if f &&& 0x80000 != 0 then 0x1000000 else 0)

def mmapFlags (f : UInt64) : UInt64 :=
  (f &&& 0x13) ||| (if f &&& 0x20 != 0 then 0x1000 else 0) ||| (if f &&& 0x4000 != 0 then 0x40 else 0)

/-- A copy of a Linux `sockaddr_in` (family as a 16-bit word) in Darwin's form (length byte, family byte). -/
def sockaddrIn (sa len : UInt64) : IO UInt64 := do
  let n : UInt64 := if len < 16 then 16 else len
  let p ← Rt.alloc n
  Mem.copy p sa len
  let family ← Mem.load8 sa
  Mem.store8 p len
  Mem.store8 (p + 1) family
  return p

/-- Back to Linux's form, in place. -/
def sockaddrOut (sa : UInt64) : IO Unit := do
  if sa != 0 then
    let family ← Mem.load8 (sa + 1)
    Mem.store8 sa family
    Mem.store8 (sa + 1) 0

def sockOpt (opt : UInt64) : UInt64 :=
  if opt == 2 then 0x4 else if opt == 7 then 0x1001 else if opt == 8 then 0x1002
  else if opt == 9 then 0x8 else if opt == 15 then 0x200 else if opt == 20 then 0x1006
  else if opt == 21 then 0x1005 else opt

def clockId (c : UInt64) : UInt64 := if c == 1 then 6 else if c == 4 then 4 else c

def futex (addr op value ts : UInt64) : IO UInt64 := do
  let cmd := op &&& 127
  if cmd == 0 then
    -- wait while the word still holds `value`; flags 1: the memory is shared between processes
    if ts == 0 then
      let r ← cWait addr value 4 1
      let r ← retInt r
      return r
    let sec ← Mem.load64 ts
    let nsec ← Mem.load64 (ts + 8)
    -- clock 32: mach absolute time, which counts nanoseconds on this hardware's timebase as the call expects
    let r ← cWaitTimeout addr value 4 1 32 (sec * 1000000000 + nsec)
    let r ← retInt r
    return r
  if cmd == 1 then
    let mut r : UInt64 := 0
    if value == 1 then
      r ← cWakeAny addr 4 1
    else
      r ← cWakeAll addr 4 1
    -- (nobody waiting is ENOENT there and no error here)
    return if sx32 r == 0 then 1 else 0
  return 0 - 38

def syscall (n a b c d e f : UInt64) : IO UInt64 := do
  if n == 0 then
    let r ← cRead a b c
    ret r
  else if n == 1 then
    let r ← cWrite a b c
    ret r
  else if n == 2 then
    let r ← cOpen a (openFlags b) c
    retInt r
  else if n == 3 then
    let r ← cClose a
    retInt r
  else if n == 5 then
    -- Linux's stat: st_mode at 24 (32 bits), st_size at 48. Darwin's: st_mode at 4 (16 bits), st_size at 96.
    let st ← Rt.alloc 160
    let r ← cFstat a st
    let r ← retInt r
    if r == 0 then
      let mode ← Mem.load16 (st + 4)
      let size ← Mem.load64 (st + 96)
      Mem.fill b 0 144
      Mem.store32 (b + 24) mode
      Mem.store64 (b + 48) size
    Rt.free st 160
    return r
  else if n == 7 then
    let r ← cPoll a b c
    retInt r
  else if n == 9 then
    -- MAP_HUGETLB (0x40000) is Linux-only; reject cleanly so callers fall back to regular pages
    if d &&& 0x40000 != 0 then
      return 0 - 22
    let r ← cMmap a b c (mmapFlags d) e f
    ret r
  else if n == 10 then
    -- memory that turns executable would hold x86 code (Fast.codeLoad): refuse, the caller then runs without
    if c &&& 4 != 0 then
      return 0 - 13
    let r ← cMprotect a b c
    retInt r
  else if n == 11 then
    let r ← cMunmap a b
    retInt r
  else if n == 13 then
    -- rt_sigaction: only ever "ignore SIGPIPE" here
    if b != 0 then
      let handler ← Mem.load64 b
      let _ ← cSignal a handler
    return 0
  else if n == 14 then
    -- rt_sigprocmask: SIG_BLOCK, SIG_UNBLOCK, SIG_SETMASK are 0, 1, 2 there and 1, 2, 3 here; the set is
    -- 32 bits here (the low half of Linux's 64: the same signal numbers below 32)
    let r ← cSigprocmask (a + 1) b c
    retInt r
  else if n == 127 then
    -- rt_sigpending: writes 32 bits here (the caller clears the 64)
    let r ← cSigpending a
    retInt r
  else if n == 16 then
    if b == 0x5401 then
      let r ← cIsatty a
      return if sx32 r == 1 then 0 else 0 - 25
    return 0 - 25
  else if n == 17 then
    let r ← cPread a b c d
    ret r
  else if n == 22 then
    let r ← cPipe a
    retInt r
  else if n == 35 then
    let r ← cNanosleep a b
    retInt r
  else if n == 39 then
    let r ← cGetpid
    return sx32 r
  else if n == 41 then
    let r ← cSocket a (b &&& 0xF) c
    let r ← retInt r
    if r < 0xFFFFFFFFFFFFF000 then
      -- MSG_NOSIGNAL does not exist: the socket itself is told never to raise SIGPIPE
      let one ← Rt.alloc 16
      Mem.store32 one 1
      let _ ← cSetsockopt r 0xFFFF 0x1022 one 4
      Rt.free one 16
    return r
  else if n == 42 || n == 49 then
    let sa ← sockaddrIn b c
    let r ← if n == 42 then cConnect a sa c else cBind a sa c
    Rt.free sa (if c < 16 then 16 else c)
    retInt r
  else if n == 43 then
    let r ← retInt (← cAccept a b c)
    if r < Rt.errorFloor then
      sockaddrOut b
    return r
  else if n == 44 then
    if e == 0 then
      let r ← cSendto a b c (d &&& 0xBFFF) 0 0
      ret r
    else
      let sa ← sockaddrIn e f
      let r ← cSendto a b c (d &&& 0xBFFF) sa f
      Rt.free sa (if f < 16 then 16 else f)
      ret r
  else if n == 45 then
    let r ← ret (← cRecvfrom a b c d e f)
    if r < Rt.errorFloor then
      sockaddrOut e
    return r
  else if n == 50 then
    let r ← cListen a b
    retInt r
  else if n == 51 then
    let r ← retInt (← cGetsockname a b c)
    if r < Rt.errorFloor then
      sockaddrOut b
    return r
  else if n == 54 then
    let level := if b == 1 then 0xFFFF else b
    let opt := if b == 1 then sockOpt c else c
    let r ← cSetsockopt a level opt d e
    retInt r
  else if n == 57 then
    let r ← cFork
    retInt r
  else if n == 61 then
    let r ← cWaitpid a b c
    retInt r
  else if n == 62 then
    let r ← cKill a b
    retInt r
  else if n == 72 then
    if b == 3 then
      let r ← cFcntl a 3 0
      let r ← retInt r
      if r >= 0xFFFFFFFFFFFFF000 then
        return r
      -- O_NONBLOCK is 4 here and 0x800 there
      return (r &&& 0xFFFFFFFFFFFFFFFB) ||| (if r &&& 4 != 0 then 0x800 else 0)
    if b == 4 then
      let r ← cFcntl a 4 ((c &&& 0xFFFFFFFFFFFFF7FF) ||| (if c &&& 0x800 != 0 then 4 else 0))
      let r ← retInt r
      return r
    -- (F_SETPIPE_SZ and the rest: nothing to do)
    return 0
  else if n == 74 then
    let r ← cFsync a
    retInt r
  else if n == 82 then
    let r ← cRename a b
    retInt r
  else if n == 83 then
    let r ← cMkdir a b
    retInt r
  else if n == 87 then
    let r ← cUnlink a
    retInt r
  else if n == 137 then
    -- Linux's statfs: f_bsize at 8, f_bavail at 32. Darwin's: f_bsize (32 bits) at 0, f_bavail at 24.
    let st ← Rt.alloc 2176
    let r ← cStatfs a st
    let r ← retInt r
    if r == 0 then
      let bsize ← Mem.load32 st
      let avail ← Mem.load64 (st + 24)
      Mem.fill b 0 120
      Mem.store64 (b + 8) bsize
      Mem.store64 (b + 32) avail
    Rt.free st 2176
    return r
  else if n == 157 then
    -- prctl(PR_SET_PDEATHSIG): macOS has nothing like it
    return 0
  else if n == 202 then
    futex a b c d
  else if n == 228 then
    let r ← cClockGettime (clockId a) b
    retInt r
  else if n == 231 || n == 60 then
    let _ ← cExit a
    return 0
  else if n == 318 then
    -- getrandom: getentropy gives at most 256 bytes a call
    let mut got : UInt64 := 0
    while got < b do
      let k : UInt64 := if b - got < 256 then b - got else 256
      let r ← cGetentropy (a + got) k
      if sx32 r != 0 then
        let e ← fail
        return e
      got := got + k
    return b
  else if n == 500 then
    let r ← cKqueue
    retInt r
  else if n == 501 then
    let r ← cKevent a b c d e f
    retInt r
  else if n == 502 then
    cGetenv a
  else
    return 0 - 38

/-- One `hw.optional.arm.*` feature flag (0 if the system does not know the name). -/
def feature (name : String) : IO Bool := do
  let p := Rt.strAddr name
  let out ← Rt.alloc 16
  Mem.store64 out 0
  Mem.store64 (out + 8) 4
  let r ← cSysctlbyname (p + 24) out (out + 8) 0 0
  let v ← Mem.load32 out
  Rt.free out 16
  return sx32 r == 0 && v != 0

/-- `Fast.cpuBits`, in the shape of CPUID leaf 7 (`ebx` low, `ecx` high), for what this processor does the
same way: the 64-byte vector operations (AVX-512 F, DQ, BW, VL: bits 16, 17, 30, 31), which leanc carries
out on four NEON registers each; SHA-256 (bits 29 and 5) with FEAT_SHA256; shifts by any register (bit 8);
SHA-512 (bit 58, `Fast.sha512`) with FEAT_SHA512; CRC-32C (bit 59, `Fast.crc32`) with FEAT_CRC;
AES (bit 60, `Fast.aes`) with FEAT_AES; PMULL (bit 61, `Fast.pmull`) with FEAT_PMULL.
Not IFMA: there is no 52-bit multiply to put under `madd52lo`/`madd52hi` (they work, one lane at a time). -/
def cpuBits : IO UInt64 := do
  let sha ← feature "hw.optional.arm.FEAT_SHA256"
  let sha512 ← feature "hw.optional.arm.FEAT_SHA512"
  let neon ← feature "hw.optional.arm.AdvSIMD"
  let crc ← feature "hw.optional.armv8_crc32"
  let aes ← feature "hw.optional.arm.FEAT_AES"
  let pmull ← feature "hw.optional.arm.FEAT_PMULL"
  let wide : UInt64 := if neon then 0xC0030000 else 0
  return wide ||| (if sha then 0x20000020 else 0) ||| (if sha512 then 0x0400000000000000 else 0) |||
    (if crc then 0x0800000000000000 else 0) ||| (if aes then 0x1000000000000000 else 0) |||
    (if pmull then 0x2000000000000000 else 0) ||| 0x100

end Darwin
