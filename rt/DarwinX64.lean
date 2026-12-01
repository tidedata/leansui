import Rt
import Darwin

/-!
# The Linux system calls, on x86-64 macOS

On `--target x86_64-macos` (an Intel Mac, or Rosetta 2 on Apple Silicon),
leanc compiles every `Sys.syscall n a b c d e f` as a call to
`DarwinX64.syscall` below. It is `Darwin.syscall` (`rt/Darwin.lean`, the
same libSystem underneath) except where the x86-64 libSystem differs from
the arm64 one, or where this processor can do what the arm64 one cannot:

* `fstat` and `statfs`: the plain x86-64 symbols are the old ones with
  32-bit inode numbers and another layout; the `$INODE64` ones have the
  layout `Darwin` reads (the only one arm64 has).
* `mprotect` to executable memory is let through: `Fast.codeLoad` is given
  x86 code, which this processor (or Rosetta, which translates code made at
  run time too) can run.

Under the official toolchain this file only type-checks.
-/

namespace DarwinX64

@[extern "leanc_c_fstat$INODE64"] opaque cFstat (fd p : UInt64) : IO UInt64
@[extern "leanc_c_statfs$INODE64"] opaque cStatfs (path p : UInt64) : IO UInt64

def syscall (n a b c d e f : UInt64) : IO UInt64 := do
  if n == 5 then
    -- Linux's stat: st_mode at 24 (32 bits), st_size at 48. Darwin's: st_mode at 4 (16 bits), st_size at 96.
    let st ← Rt.alloc 160
    let r ← cFstat a st
    let r ← Darwin.retInt r
    if r == 0 then
      let mode ← Mem.load16 (st + 4)
      let size ← Mem.load64 (st + 96)
      Mem.fill b 0 144
      Mem.store32 (b + 24) mode
      Mem.store64 (b + 48) size
    Rt.free st 160
    return r
  else if n == 10 then
    let r ← Darwin.cMprotect a b c
    Darwin.retInt r
  else if n == 137 then
    -- Linux's statfs: f_bsize at 8, f_bavail at 32. Darwin's: f_bsize (32 bits) at 0, f_bavail at 24.
    let st ← Rt.alloc 2176
    let r ← cStatfs a st
    let r ← Darwin.retInt r
    if r == 0 then
      let bsize ← Mem.load32 st
      let avail ← Mem.load64 (st + 24)
      Mem.fill b 0 120
      Mem.store64 (b + 8) bsize
      Mem.store64 (b + 32) avail
    Rt.free st 2176
    return r
  else
    Darwin.syscall n a b c d e f

/-- Is the kernel's release (`kern.osrelease`, "major.minor.patch") `major.minor` or later? No if it
cannot be read or is not three numbers. -/
def kernelAtLeast (wantMajor wantMinor : UInt64) : IO Bool := do
  let buf ← Rt.alloc 64
  Mem.fill buf 0 64
  Mem.store64 (buf + 56) 48
  let name := "kern.osrelease"
  let r ← Darwin.cSysctlbyname (Rt.strAddr name + 24) buf (buf + 56) 0 0
  let mut dots : UInt64 := 0
  let mut major : UInt64 := 0
  let mut minor : UInt64 := 0
  let mut n : UInt64 := 0
  let mut digits : UInt64 := 0
  let mut ok := Darwin.sx32 r == 0
  let mut i : UInt64 := 0
  let mut going := ok
  while going && i < 48 do
    let c ← Mem.load8 (buf + i)
    if c == 0 then
      going := false
    else if c == 46 && digits > 0 then
      if dots == 0 then major := n
      if dots == 1 then minor := n
      dots := dots + 1
      n := 0
      digits := 0
    else if c >= 48 && c <= 57 && digits < 9 then
      n := n * 10 + (c - 48)
      digits := digits + 1
    else
      ok := false
      going := false
    i := i + 1
  Rt.free buf 64
  return ok && dots == 2 && digits > 0 && (major > wantMajor || (major == wantMajor && minor >= wantMinor))

/-- Will this system give a thread the AVX-512 state (the opmask and zmm registers)? macOS turns that
state on for a thread only when the thread first uses it, so XCR0 does not show it before then; leanc's
`Fast.cpuBits` asks here when XCR0 shows the AVX state and not the rest. Yes when the kernel says so
(`hw.optional.avx512f`) and is 21.3 (macOS 12.2) or later: from 19.6 to 21.2 a signal handler's return
could corrupt the opmask registers (golang.org/issue/49233; Go's x/sys/cpu asks the same two things). -/
def avx512 : IO Bool := do
  let f ← Darwin.feature "hw.optional.avx512f"
  if !f then return false
  kernelAtLeast 21 3

end DarwinX64
