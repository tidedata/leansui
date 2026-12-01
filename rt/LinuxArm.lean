import Rt

/-!
# The Linux x86-64 system calls, on Linux AArch64

`Rt` and `Sys` use the x86-64 system call numbers. AArch64 Linux has the
generic table instead, and lacks the calls that the `*at` forms replaced.
On `--target arm64-linux`, leanc compiles every `Sys.syscall` as a call to
`LinuxArm.syscall`, which renumbers it (and rewrites `open`, `pipe`,
`fork`, `rename`, `mkdir`, `unlink`) before the raw `svc`.
-/

namespace LinuxArm

/-- The raw `svc #0`: number in x8, arguments in x0-x5. -/
@[extern "leanc_svc"] opaque svc (n a b c d e f : UInt64) : IO UInt64

def atFdcwd : UInt64 := 0xFFFFFFFFFFFFFF9C

/-- The generic number for a call that exists under the same arguments, or 0. -/
def same (n : UInt64) : UInt64 :=
  if n == 0 then 63 else if n == 1 then 64 else if n == 3 then 57 else if n == 9 then 222
  else if n == 10 then 226 else if n == 11 then 215 else if n == 13 then 134 else if n == 16 then 29
  else if n == 17 then 67 else if n == 28 then 233 else if n == 35 then 101 else if n == 39 then 172 else if n == 41 then 198
  else if n == 42 then 203 else if n == 43 then 202 else if n == 44 then 206 else if n == 45 then 207
  else if n == 49 then 200 else if n == 50 then 201 else if n == 51 then 204 else if n == 54 then 208
  else if n == 55 then 209 else if n == 61 then 260 else if n == 62 then 129 else if n == 72 then 25
  else if n == 74 then 82 else if n == 137 then 43 else if n == 157 then 167 else if n == 202 then 98
  else if n == 203 then 122 else if n == 204 then 123
  else if n == 228 then 113 else if n == 231 then 94 else if n == 60 then 93 else if n == 318 then 278
  else if n == 321 then 280 else if n == 425 then 425 else if n == 426 then 426 else if n == 427 then 427
  else if n == 14 then 135 else if n == 127 then 136 else 0

def syscall (n a b c d e f : UInt64) : IO UInt64 := do
  -- memory that turns executable would hold x86 code (Fast.codeLoad): refuse, the caller then runs without
  if n == 10 && c &&& 4 != 0 then
    return 0 - 13
  let k := same n
  if k != 0 then
    let r ← svc k a b c d e f
    return r
  if n == 2 then
    let r ← svc 56 atFdcwd a b c 0 0
    return r
  if n == 5 then
    -- the generic stat has st_mode at 16, x86-64's at 24; st_size is at 48 in both
    let r ← svc 80 a b 0 0 0 0
    if r == 0 then
      let mode ← Mem.load32 (b + 16)
      Mem.store32 (b + 24) mode
    return r
  if n == 7 then
    -- poll(fds, nfds, timeout_ms) -> ppoll(fds, nfds, &ts, NULL, 8)
    if c == 0xFFFFFFFFFFFFFFFF then
      let r ← svc 73 a b 0 0 8 0
      return r
    let ts ← Rt.alloc 16
    Mem.store64 ts (c / 1000)
    Mem.store64 (ts + 8) ((c % 1000) * 1000000)
    let r ← svc 73 a b ts 0 8 0
    Rt.free ts 16
    return r
  if n == 22 then
    let r ← svc 59 a 0 0 0 0 0
    return r
  if n == 57 then
    let r ← svc 220 17 0 0 0 0 0
    return r
  if n == 82 then
    let r ← svc 38 atFdcwd a atFdcwd b 0 0
    return r
  if n == 83 then
    let r ← svc 34 atFdcwd a b 0 0 0
    return r
  if n == 87 then
    let r ← svc 35 atFdcwd a 0 0 0 0
    return r
  return 0 - 38

/-- `AT_HWCAP` from the auxiliary vector, which the kernel leaves after `envp` on the initial stack. -/
def hwcap : IO UInt64 := do
  let sp ← Mem.load64 Rt.bss
  let argc ← Mem.load64 sp
  let mut p := sp + 8 * (argc + 2)
  repeat
    let e ← Mem.load64 p
    p := p + 8
    if e == 0 then
      break
  repeat
    let key ← Mem.load64 p
    let value ← Mem.load64 (p + 8)
    if key == 0 then
      return 0
    if key == 16 then
      return value
    p := p + 16
  return 0

/-- `Fast.cpuBits` in CPUID's shape (see `Darwin.cpuBits`): the 64-byte vector operations with Advanced SIMD
(`HWCAP_ASIMD`), SHA-256 with `HWCAP_SHA2`, SHA-512 with `HWCAP_SHA512`, CRC-32C with `HWCAP_CRC32` (1<<7),
AES with `HWCAP_AES` (1<<3), PMULL with `HWCAP_PMULL` (1<<4), shifts by any register always. -/
def cpuBits : IO UInt64 := do
  let caps ← hwcap
  let wide : UInt64 := if caps &&& 2 != 0 then 0xC0030000 else 0
  return wide ||| (if caps &&& 64 != 0 then 0x20000020 else 0) |||
    (if caps &&& 0x200000 != 0 then 0x0400000000000000 else 0) |||
    (if caps &&& 128 != 0 then 0x0800000000000000 else 0) |||
    (if caps &&& 8 != 0 then 0x1000000000000000 else 0) |||
    (if caps &&& 16 != 0 then 0x2000000000000000 else 0) ||| 0x100

end LinuxArm
