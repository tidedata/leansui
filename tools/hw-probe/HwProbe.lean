import Fast
import Cpu
import Sys
import Ipc
import Encoding.Hex
import Crypto.Sha256
import Crypto.Sha512
import Crypto.Blake2b
import Crypto.Bls12381.Fp
import Crypto.Bls12381.Fp8
import Crypto.ChaChaPoly
import Crypto.Ed25519
import Crypto.Crc32c
import Crypto.AesGcm
import Net.Ip
import Net.Packet
import Net.Bpf
import Net.Xdp
import Net.IoUring
import Net.Transport
import Net.Anemo
import Sui.Checkpoint
import Sui.Bundle

/-!
# `hw-probe`: Native Hardware & Linux Kernel-Bypass Verification Suite

Compiles with `leanc` for both `--target x86_64-linux` and `--target arm64-linux` (as well as
macOS targets for portable crypto checks). Exercises and verifies:

1. **CPU & OS identification**: `Cpu.report` (`Fast.cpuBits` via `cpuid`/`xgetbv` on x86-64 or
   `AT_HWCAP`/`sysctlbyname` on AArch64), `/proc/cpuinfo` model name & feature flags (including
   AVX-512F/DQ/BW/VL/IFMA, ADX, BMI2, SHA-NI, AES-NI, AdvSIMD/CRC32/AES/PMULL/SHA256/SHA512),
   and `/proc/version`.
2. **Hardware crypto & SIMD kernels against `Fast.Ref.*`** (byte-exact pass/fail + throughput):
   - `Fast.mulMont381` / `Fast.addMod381` / `Fast.subMod381` (x86-64 ADX+BMI2 `mulx`/`adcx`/`adox`
     or `mul`/`adc`; AArch64 `mul`/`umulh`)
   - `Fast.sha256Blocks` (x86-64 SHA-NI / AArch64 `FEAT_SHA256`)
   - `Fast.blake2b8` (x86-64 AVX-512 8-lane) & `Fast.blake2bBlocks` (AArch64 scalar kernel)
   - `ChaChaPoly` 16-lane vector path (`blocks16`/`keystream16`/`xorStream` — AVX-512 / NEON)
   - `Fast.fpMul8` & `Bls.Fp8.powManyWith` (x86-64 AVX-512 IFMA 8-lane BLS12-381 Fp)
   - Primitive 64-byte vector ops (`add32`, `xor`, `ror32`, `add64`, `quarter32`, `shuffle128`,
     `madd52lo`/`madd52hi`)
   - AArch64 crypto kernels (`Fast.sha512Blocks`, `Fast.crc32cSlice`, `Fast.aes128Block`,
     `Fast.aes128Ctr`, `Fast.ghashBlocks`, `Fast.mul25519`/`Fast.sq25519`)
3. **Linux `io_uring`**: probe, UDP batched loopback (standard + `SQPOLL`), TCP loopback, linked
   storage `IORING_OP_WRITE + IORING_OP_FSYNC`, and `IORING_REGISTER_PBUF_RING`.
4. **Linux `MAP_HUGETLB` & THP**: `Sys.mmapHuge`, `Sys.mmapSharedHuge`, and `Ipc.Ring.createHuge`,
   verified directly against `/proc/meminfo` (`HugePages_Free`) and `/proc/self/smaps`
   (`Private_Hugetlb`, `Shared_Hugetlb`, `AnonHugePages`).
5. **Linux `sched_setaffinity`**: `Sys.allowedCpus`, per-core `Sys.pinToCore` verified via
   `/proc/self/status` (`Cpus_allowed_list`), out-of-range refusal, and multi-worker `Sys.pinToNth`.
6. **Linux `AF_XDP` + eBPF `XSKMAP` + live QUIC/Anemo**: `XDP_ZEROCOPY` attempt + `XDP_COPY`
   fallback + eBPF `BPF_PROG_TYPE_XDP` & `BPF_LINK_CREATE` probe (`Net.Xdp.probeInterface`),
   optional live bidirectional `AF_XDP` <-> `AF_XDP` UDP packet transfer + `XDP_PASS` test across
   a `veth` pair (`--xdp-iface veth0 --xdp-peer veth1`), and optional live Sui mainnet QUIC v1 /
   Anemo check (`--live`, `--live-xdp-iface IFACE`).
-/

namespace HwProbe

-- ------------------------------------------------------------------ String / procfs helpers

def bytesToStr (b : ByteArray) : String := String.fromUTF8! b

def trimAscii (s : String) : String := Id.run do
  let b := s.toUTF8
  let mut i : Nat := 0
  let mut j : Nat := b.size
  while i < j && (b[i]! == 32 || b[i]! == 9 || b[i]! == 10 || b[i]! == 13) do
    i := i + 1
  while j > i && (b[j - 1]! == 32 || b[j - 1]! == 9 || b[j - 1]! == 10 || b[j - 1]! == 13) do
    j := j - 1
  return String.fromUTF8! (b.extract i j)

def readFileAll (path : String) (maxBytes : Nat) : IO ByteArray := do
  let fd ← Sys.openFile path 0
  if Sys.isErr fd then
    return ByteArray.empty
  let mut out := ByteArray.empty
  while out.size < maxBytes do
    let want := if maxBytes - out.size > 65536 then 65536 else maxBytes - out.size
    let chunk ← Sys.read fd want
    if chunk.size == 0 then
      break
    out := out ++ chunk
  Sys.close fd
  return out

def hex64 (v : UInt64) : String := Id.run do
  let mut b := ByteArray.emptyWithCapacity 8
  for i in [0:8] do
    b := b.push (v >>> (56 - 8 * i).toUInt64).toUInt8
  return Hex.encode b

def baEq (a b : ByteArray) : Bool :=
  a.size == b.size && Fast.sameAt a 0 b 0 a.size

/-- Extracts trimmed value after `key` on the first line of `t` that starts with `key`. -/
def fieldValue (t : ByteArray) (key : String) : String := Id.run do
  let k := key.toUTF8
  let mut i : Nat := 0
  while i < t.size do
    let mut e := i
    while e < t.size && t[e]! != 10 do
      e := e + 1
    if i + k.size <= e then
      let mut hit := true
      for j in [0:k.size] do
        if t[i + j]! != k[j]! then hit := false
      if hit then
        let mut s := i + k.size
        while s < e && (t[s]! == 32 || t[s]! == 9 || t[s]! == 58) do
          s := s + 1
        let mut z := e
        while z > s && (t[z - 1]! == 32 || t[z - 1]! == 9 || t[z - 1]! == 13) do
          z := z - 1
        return bytesToStr (t.extract s z)
    i := e + 1
  return ""

/-- Leading decimal number in `s`, or 0. -/
def parseLeadingNat (s : String) : Nat := Id.run do
  let b := s.toUTF8
  let mut i : Nat := 0
  while i < b.size && (b[i]! == 32 || b[i]! == 9) do
    i := i + 1
  let mut n : Nat := 0
  while i < b.size && b[i]! >= 48 && b[i]! <= 57 do
    n := n * 10 + (b[i]! - 48).toNat
    i := i + 1
  return n

/-- Sums leading decimal numbers on all lines starting with `key` (e.g. `Private_Hugetlb:` in smaps). -/
def sumFieldValues (t : ByteArray) (key : String) : Nat := Id.run do
  let k := key.toUTF8
  let mut total : Nat := 0
  let mut i : Nat := 0
  while i < t.size do
    let mut e := i
    while e < t.size && t[e]! != 10 do
      e := e + 1
    if i + k.size <= e then
      let mut hit := true
      for j in [0:k.size] do
        if t[i + j]! != k[j]! then hit := false
      if hit then
        let valStr := bytesToStr (t.extract (i + k.size) e)
        total := total + parseLeadingNat valStr
    i := e + 1
  return total

def countPrefixLines (t : ByteArray) (key : String) : Nat := Id.run do
  let k := key.toUTF8
  let mut n : Nat := 0
  let mut i : Nat := 0
  while i < t.size do
    let mut e := i
    while e < t.size && t[e]! != 10 do
      e := e + 1
    if i + k.size <= e then
      let mut hit := true
      for j in [0:k.size] do
        if t[i + j]! != k[j]! then hit := false
      if hit then n := n + 1
    i := e + 1
  return n

/-- Checks whether whitespace-delimited token `tok` appears in `s`. -/
def hasToken (s tok : String) : Bool := Id.run do
  let a := s.toUTF8
  let b := tok.toUTF8
  if b.size == 0 then return false
  let mut i : Nat := 0
  while i < a.size do
    while i < a.size && (a[i]! == 32 || a[i]! == 9) do
      i := i + 1
    let start := i
    while i < a.size && a[i]! != 32 && a[i]! != 9 do
      i := i + 1
    if i - start == b.size then
      let mut same := true
      for j in [0:b.size] do
        if a[start + j]! != b[j]! then same := false
      if same then return true
  return false

def splitmix (x : UInt64) : UInt64 :=
  let z := x + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

def pseudoBytes (seed n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt64 := seed.toUInt64 + 0x9E3779B97F4A7C15
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    out := out.push (x >>> 24).toUInt8
  return out

def mbpsOf (bytes ns : Nat) : Nat :=
  bytes * 1000 / (if ns == 0 then 1 else ns)

-- ------------------------------------------------------------------ 1. System & CPU

def probeCpuAndOs : IO Bool := do
  IO.println "=== [1/6] CPU & OS Identification ==="
  let ver ← Sys.readFile "/proc/version" 4096
  let isLinux := ver.size > 0
  if isLinux then
    IO.println s!"kernel:       {trimAscii (bytesToStr ver)}"
  else
    IO.println "kernel:       non-Linux (/proc/version unavailable)"
  let cpuinfo ← readFileAll "/proc/cpuinfo" 524288
  if cpuinfo.size > 0 then
    let nCpu := countPrefixLines cpuinfo "processor"
    let model := fieldValue cpuinfo "model name"
    let flags := fieldValue cpuinfo "flags"
    let armFeats := fieldValue cpuinfo "Features"
    let armPart := fieldValue cpuinfo "CPU part"
    let armImpl := fieldValue cpuinfo "CPU implementer"
    if model != "" then
      IO.println s!"cpu_model:    {model} ({nCpu} CPUs)"
    else
      IO.println s!"cpu_model:    arm64 implementer={armImpl} part={armPart} ({nCpu} CPUs)"
    if flags != "" then
      let fList : Array String := #["avx2", "bmi2", "adx", "aes", "vaes", "sha_ni",
        "avx512f", "avx512dq", "avx512ifma", "avx512bw", "avx512vl", "avx512vbmi", "avx512_vbmi2"]
      let mut summary := ""
      for fl in fList do
        if summary != "" then summary := summary ++ " "
        summary := summary ++ s!"{fl}={if hasToken flags fl then "yes" else "no"}"
      IO.println s!"cpuinfo_x86:  {summary}"
    if armFeats != "" then
      let aList : Array String := #["asimd", "aes", "pmull", "sha1", "sha2", "crc32", "sha512", "atomics"]
      let mut summary := ""
      for fl in aList do
        if summary != "" then summary := summary ++ " "
        summary := summary ++ s!"{fl}={if hasToken armFeats fl then "yes" else "no"}"
      IO.println s!"cpuinfo_arm:  {summary}"
  IO.println s!"cpuBits_hex:  0x{hex64 Fast.cpuBits} (compiled={Fast.compiled}, x86={Fast.x86}, a64={Fast.a64})"
  IO.print Cpu.report
  let montPath :=
    if Fast.x86 then
      if Cpu.bmi2 && Cpu.adx then "x86-64 mulx/adcx/adox (BMI2+ADX)"
      else "x86-64 mul/adc (fallback)"
    else if Fast.a64 then "arm64 mul/umulh"
    else "portable Lean"
  IO.println s!"mulMont381:   {montPath}"
  return isLinux

-- ------------------------------------------------------------------ 2. Hardware crypto & SIMD kernels

def rk176Of (key : ByteArray) : ByteArray := Id.run do
  let rk := AesGcm.expandKey key
  let mut out := ByteArray.emptyWithCapacity 176
  for i in [0:44] do
    let w := rk[i]!
    out := out.push (w >>> 24).toUInt8
    out := out.push (w >>> 16).toUInt8
    out := out.push (w >>> 8).toUInt8
    out := out.push w.toUInt8
  return out

@[noinline] def runFpChain (x0 y : Bls.Fp) (n : Nat) : IO Bls.Fp := do
  let mut x := x0
  for _ in [0:n] do
    x := Fast.mulMont381 x y
  return x

def checkFpMont : IO Bool := do
  let edges : Array Bls.Fp := #[Bls.Fp.zero, ⟨1, 0, 0, 0, 0, 0⟩,
    (Bls.Fp.subRaw Bls.Fp.p ⟨1, 0, 0, 0, 0, 0⟩).1, Bls.Fp.one, Bls.Fp.r2, Bls.Fp.p,
    ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩]
  let mut pairs : Array (Bls.Fp × Bls.Fp) := #[]
  for a in edges do
    for b in edges do
      pairs := pairs.push (a, b)
  let mut x : UInt64 := 0x0123456789ABCDEF
  for i in [0:2000] do
    let mut w : Array UInt64 := #[]
    for _ in [0:12] do
      x := splitmix x
      w := w.push x
    let top : UInt64 := if i % 2 == 0 then 0x0FFFFFFFFFFFFFFF else 0xFFFFFFFFFFFFFFFF
    pairs := pairs.push (⟨w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]! &&& top⟩,
                         ⟨w[6]!, w[7]!, w[8]!, w[9]!, w[10]!, w[11]! &&& top⟩)
  let mut diffMul := 0
  let mut diffAdd := 0
  let mut diffSub := 0
  for i in [0:pairs.size] do
    let a := pairs[i]!.1
    let b := pairs[i]!.2
    if !Bls.Fp.eq (Fast.mulMont381 a b) (Fast.Ref.mulMont381 a b) then diffMul := diffMul + 1
    if !Bls.Fp.eq (Fast.addMod381 a b) (Fast.Ref.addMod381 a b) then diffAdd := diffAdd + 1
    if !Bls.Fp.eq (Fast.subMod381 a b) (Fast.Ref.subMod381 a b) then diffSub := diffSub + 1
  let nBench := 500000
  let t0 ← IO.monoNanosNow
  let acc ← runFpChain (Bls.Fp.ofNat 0x123456789) (Bls.Fp.ofNat 0xFEDCBA987) nBench
  let t1 ← IO.monoNanosNow
  let nsEach := (t1 - t0) / nBench
  let ok := diffMul == 0 && diffAdd == 0 && diffSub == 0
  let mode :=
    if Fast.x86 && Cpu.bmi2 && Cpu.adx then "x86-64 ADX+BMI2 (mulx/adcx/adox)"
    else if Fast.x86 then "x86-64 mul/adc"
    else if Fast.a64 then "arm64 mul/umulh"
    else "portable"
  IO.println s!"  [{if ok then "PASS" else "FAIL"}] Fast.mulMont381/addMod381/subMod381 ({mode}): {pairs.size} pairs, diffs={diffMul}/{diffAdd}/{diffSub}, {nsEach} ns/mul [chk={Hex.encode ((Bls.Fp.toBytes acc).extract 40 48)}]"
  return ok

def checkSha256 : IO Bool := do
  let f := pseudoBytes 17 2048
  let mut diffs := 0
  for start in [0:32] do
    let st := f.extract (3 * start) (3 * start + 32)
    let blocks := 1 + start % 8
    let want := Fast.Ref.sha256Blocks st f (64 + start) blocks
    let got := if Fast.sha then Fast.sha256Blocks st f (64 + start) blocks else want
    if !baEq got want then diffs := diffs + 1
  -- Throughput over 4 MiB (65536 blocks)
  let big := pseudoBytes 99 1048576
  let iv := Sha256.init
  let reps := 4
  let t0 ← IO.monoNanosNow
  let mut stHw := iv
  for _ in [0:reps] do
    stHw := if Fast.sha then Fast.sha256Blocks stHw big 0 16384 else Fast.Ref.sha256Blocks stHw big 0 16384
  let t1 ← IO.monoNanosNow
  let t2 ← IO.monoNanosNow
  let mut stSw := iv
  for _ in [0:1] do
    stSw := Fast.Ref.sha256Blocks stSw big 0 16384
  let t3 ← IO.monoNanosNow
  let hwMbps := mbpsOf (reps * big.size) (t1 - t0)
  let swMbps := mbpsOf big.size (t3 - t2)
  let mode :=
    if Fast.sha && Fast.x86 then "x86-64 SHA-NI"
    else if Fast.sha && Fast.a64 then "arm64 FEAT_SHA256"
    else "portable Lean"
  let ok := diffs == 0
  IO.println s!"  [{if ok then "PASS" else "FAIL"}] Fast.sha256Blocks ({mode}): 32 unaligned cases diffs={diffs}, {hwMbps} MB/s (ref {swMbps} MB/s) [chk={Hex.encode (stHw.extract 0 8)}]"
  return ok

def checkBlake2b : IO Bool := do
  let mut ok := true
  let mut big := pseudoBytes 31 5200
  let lens : Array Nat := #[0, 1, 127, 128, 129, 4097, 255, 256, 257, 3, 0, 1000, 64, 384, 385, 2,
    129, 128, 511, 512, 513, 4999, 7, 300, 300, 300, 870, 0, 1, 2, 3, 4, 5, 6, 127, 1023, 1024, 1025, 200, 2048, 33]
  let mut msgs : Array ByteArray := #[]
  for i in [0:lens.size] do
    msgs := msgs.push (big.extract i (i + lens[i]!))
  if Fast.x86 && Fast.wide then
    -- Direct Fast.blake2b8 vs Fast.Ref.blake2b8 on 64 randomized 26-register files
    let mut diffs8 := 0
    for r in [0:64] do
      let regFile := pseudoBytes (1000 + r) (64 * 26)
      let got := Fast.blake2b8 regFile
      let want := Fast.Ref.blake2b8 regFile
      if !baEq got want then diffs8 := diffs8 + 1
    let lanes := Blake2b.hash256Lanes msgs true
    let mut laneDiffs := 0
    for i in [0:msgs.size] do
      if !baEq lanes[i]! (Blake2b.hash256 msgs[i]!) then laneDiffs := laneDiffs + 1
    -- Throughput: 4096 calls to Fast.blake2b8 (8 x 128B = 1024B/call = 4 MiB)
    let mut rf := pseudoBytes 777 (64 * 26)
    let calls := 4096
    let t0 ← IO.monoNanosNow
    for _ in [0:calls] do
      rf := Fast.blake2b8 rf
    let t1 ← IO.monoNanosNow
    let mbps8 := mbpsOf (calls * 1024) (t1 - t0)
    -- Also benchmark single-lane Blake2b.hash256 on 1 MiB
    let oneM := pseudoBytes 42 1048576
    let t2 ← IO.monoNanosNow
    let mut d1 := ByteArray.empty
    for i in [0:4] do
      d1 := Blake2b.hash256 (oneM.set! 0 i.toUInt8)
    let t3 ← IO.monoNanosNow
    let mbps1 := mbpsOf (4 * oneM.size) (t3 - t2)
    let pass := diffs8 == 0 && laneDiffs == 0
    if !pass then ok := false
    IO.println s!"  [{if pass then "PASS" else "FAIL"}] Fast.blake2b8 (x86-64 AVX-512 8-lane): 64x8 blocks diffs={diffs8}, 41-msg lanes diffs={laneDiffs}, {mbps8} MB/s (1-lane {mbps1} MB/s) [chk={Hex.encode (rf.extract 0 8)}/{Hex.encode (d1.extract 0 6)}]"
  else if Fast.a64 then
    let mut st := big.extract 300 364
    let mut diffs := 0
    let offs : Array Nat := #[0, 3, 2500, 2560, 1, 2400, 77, 2432, 2561, 3000, 5000]
    let counts : Array Nat := #[1, 2, 1, 1, 19, 3, 0, 1, 1, 3, 1]
    let ts : Array UInt64 := #[0, 128, 5, 7, 1000, 0xFFFFFFFFFFFFFF00, 0, 1, 0xFFFFFFFFFFFFFF80, 0, 128]
    for i in [0:offs.size] do
      let last := i % 3 != 0
      let got := Fast.blake2bBlocks st big offs[i]! counts[i]! ts[i]! last
      let want := Fast.Ref.blake2bBlocks st big offs[i]! counts[i]! ts[i]! last
      if !baEq got want then diffs := diffs + 1
      st := got
    let oneM := pseudoBytes 42 1048576
    let t0 ← IO.monoNanosNow
    let mut d1 := ByteArray.empty
    for i in [0:8] do
      d1 := Blake2b.hash256 (oneM.set! 0 i.toUInt8)
    let t1 ← IO.monoNanosNow
    let mbps := mbpsOf (8 * oneM.size) (t1 - t0)
    let pass := diffs == 0
    if !pass then ok := false
    IO.println s!"  [{if pass then "PASS" else "FAIL"}] Fast.blake2bBlocks (arm64 register kernel): 11 edge cases diffs={diffs}, {mbps} MB/s [chk={Hex.encode (d1.extract 0 8)}]"
  else
    -- x86 without AVX-512: verify portable Ref.blake2b8 & Blake2b.hash256
    let lanes := Blake2b.hash256Lanes msgs false
    let mut laneDiffs := 0
    for i in [0:msgs.size] do
      if !baEq lanes[i]! (Blake2b.hash256 msgs[i]!) then laneDiffs := laneDiffs + 1
    let oneM := pseudoBytes 42 1048576
    let t0 ← IO.monoNanosNow
    let mut d1 := ByteArray.empty
    for i in [0:4] do
      d1 := Blake2b.hash256 (oneM.set! 0 i.toUInt8)
    let t1 ← IO.monoNanosNow
    let mbps := mbpsOf (4 * oneM.size) (t1 - t0)
    let pass := laneDiffs == 0
    if !pass then ok := false
    IO.println s!"  [{if pass then "PASS" else "FAIL"}] Fast.blake2b8 (AVX-512 unavailable; portable verified): 41-msg diffs={laneDiffs}, scalar {mbps} MB/s [chk={Hex.encode (d1.extract 0 8)}]"
  return ok

def chachaSingle (key : Array UInt32) (counter : UInt32) (nonce data : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity data.size
  let mut off := 0
  let mut ctr := counter
  while off < data.size do
    let ks := ChaChaPoly.blockBytes key ctr nonce
    let take := if data.size - off < 64 then data.size - off else 64
    for i in [0:take] do
      out := out.push (data[off + i]! ^^^ ks[i]!)
    off := off + take
    ctr := ctr + 1
  return out

def checkChaCha20 : IO Bool := do
  let key := ChaChaPoly.keyWords (Hex.decode "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
  let nonce := Hex.decode "000000090000004a00000000"
  let data := pseudoBytes 55 5000
  let mut diffs := 0
  for n in #[0, 1, 64, 128, 191, 192, 384, 511, 1024, 1088, 2111, 4999] do
    for ctr in #[1, 0xFFFFFFF8] do
      let piece := data.extract 0 n
      let got := ChaChaPoly.xorStream key ctr.toUInt32 nonce piece
      let want := chachaSingle key ctr.toUInt32 nonce piece
      if !baEq got want then diffs := diffs + 1
  if Fast.quick then
    -- Directly exercise 16-lane vector blocks16 / keystream16 / xorStreamWith true
    let ks := ChaChaPoly.keystream16 (Fast.zeroed (64 * 64) (64 * 64)) key 0xFFFFFFF9 0x09000000 0x4a000000 0
    for j in [0:16] do
      if !baEq (ks.extract (64 * (32 + j)) (64 * (33 + j))) (ChaChaPoly.blockBytes key (0xFFFFFFF9 + j.toUInt32) nonce) then
        diffs := diffs + 1
    let big := pseudoBytes 66 262144
    let reps := 16
    let t0 ← IO.monoNanosNow
    let mut outVec := ByteArray.empty
    for i in [0:reps] do
      outVec := ChaChaPoly.xorStreamWith true 64 key (i + 1).toUInt32 nonce big
    let t1 ← IO.monoNanosNow
    let t2 ← IO.monoNanosNow
    let mut outSc := ByteArray.empty
    for i in [0:4] do
      outSc := ChaChaPoly.xorStreamWith false 64 key (i + 1).toUInt32 nonce big
    let t3 ← IO.monoNanosNow
    let vecMbps := mbpsOf (reps * big.size) (t1 - t0)
    let scMbps := mbpsOf (4 * big.size) (t3 - t2)
    let mode := if Fast.x86 then "x86-64 AVX-512 16-lane" else "arm64 NEON 16-lane"
    let pass := diffs == 0
    IO.println s!"  [{if pass then "PASS" else "FAIL"}] ChaCha20 16-lane ({mode}): 24 lens+wraparound+ks16 diffs={diffs}, {vecMbps} MB/s (scalar {scMbps} MB/s) [chk={Hex.encode (outVec.extract 0 8)}/{Hex.encode (outSc.extract 0 6)}]"
    return pass
  else
    let big := pseudoBytes 66 262144
    let t0 ← IO.monoNanosNow
    let mut outSc := ByteArray.empty
    for i in [0:4] do
      outSc := ChaChaPoly.xorStream key (i + 1).toUInt32 nonce big
    let t1 ← IO.monoNanosNow
    let scMbps := mbpsOf (4 * big.size) (t1 - t0)
    let pass := diffs == 0
    IO.println s!"  [{if pass then "PASS" else "FAIL"}] ChaCha20 (16-lane vector skipped: no AVX-512/NEON; scalar verified): diffs={diffs}, {scMbps} MB/s [chk={Hex.encode (outSc.extract 0 8)}]"
    return pass

def checkFpMul8 : IO Bool := do
  let native := Fast.x86 && Fast.ifma
  let mut x : UInt64 := 0x5555AAAA0F0F0F0F
  let mut f := Fast.zeroed (64 * 24) (64 * 24)
  let mut diffs := 0
  let rounds := if native then 64 else 8
  for round in [0:rounds] do
    for k in [0:16] do
      for e in [0:8] do
        x := splitmix x
        let top := if e < 4 && k % 8 == 7 then x % 0x1A011 else x
        let junk : UInt64 := if e == 6 && round % 3 == 0 then 0xFFF0000000000000 else 0
        f := Fast.put64 f (64 * k + 8 * e) ((top &&& 0xFFFFFFFFFFFFF) ||| junk)
    let gGot := if native then Fast.fpMul8 f 16 0 8 else Fast.Ref.fpMul8 f 16 0 8
    let gWant := Fast.Ref.fpMul8 f 16 0 8
    if !baEq gGot gWant then diffs := diffs + 1
    -- In-place destination aliasing d == a
    let hGot := if native then Fast.fpMul8 gGot 8 8 16 else Fast.Ref.fpMul8 gGot 8 8 16
    let hWant := Fast.Ref.fpMul8 gWant 8 8 16
    if !baEq hGot hWant then diffs := diffs + 1
  -- Also verify Bls.Fp8.powManyWith against Bls.Fp.pow
  let mut xs : Array Bls.Fp := #[]
  for _ in [0:8] do
    x := splitmix x
    let y := splitmix x
    xs := xs.push (Bls.Fp.mulMont (Bls.Fp.ofNat x) (Bls.Fp.ofNat y))
  let mut powDiffs := 0
  for e in #[Bls.Fp.pMinus2, Bls.Fp.pPlus1Div4, #[0xFEDCBA9876543210]] do
    let got := Bls.Fp8.powManyWith native xs e
    for i in [0:8] do
      if !Bls.Fp.eq got[i]! (Bls.Fp.pow xs[i]! e) then powDiffs := powDiffs + 1
  let pass := diffs == 0 && powDiffs == 0
  if native then
    let mut bf := f
    let reps := 100000
    let t0 ← IO.monoNanosNow
    for _ in [0:reps] do
      bf := Fast.fpMul8 bf 0 0 8
    let t1 ← IO.monoNanosNow
    let nsBatch := (t1 - t0) / reps
    let nsLane := (t1 - t0) / (reps * 8)
    IO.println s!"  [{if pass then "PASS" else "FAIL"}] Fast.fpMul8 (x86-64 AVX-512 IFMA 8-lane): {rounds}x2 rounds diffs={diffs}, powMany diffs={powDiffs}, {nsBatch} ns/8-mul ({nsLane} ns/mul) [chk={Hex.encode (bf.extract 0 8)}]"
  else
    IO.println s!"  [{if pass then "PASS" else "FAIL"}] Fast.fpMul8 (AVX-512 IFMA unavailable; Ref + powMany verified): diffs={diffs}, powMany diffs={powDiffs}"
  return pass

def checkVectorOps : IO Bool := do
  if !Fast.quick then
    IO.println "  [SKIP] Fast vector ops (add32/xor/ror32/add64/quarter32/shuffle128): wide vectors unavailable on this CPU"
    return true
  let f := pseudoBytes 123 (64 * 40)
  let mut diffs := 0
  if !baEq (Fast.add32 f 3 1 2) (Fast.Ref.add32 f 3 1 2) then diffs := diffs + 1
  if !baEq (Fast.xor f 4 3 0) (Fast.Ref.xor f 4 3 0) then diffs := diffs + 1
  if !baEq (Fast.and f 5 4 39) (Fast.Ref.and f 5 4 39) then diffs := diffs + 1
  if !baEq (Fast.ror32 f 6 5 13) (Fast.Ref.ror32 f 6 5 13) then diffs := diffs + 1
  if !baEq (Fast.add16 f 7 6 5) (Fast.Ref.add16 f 7 6 5) then diffs := diffs + 1
  if !baEq (Fast.sub16 f 8 7 6) (Fast.Ref.sub16 f 8 7 6) then diffs := diffs + 1
  if !baEq (Fast.add64 f 9 8 7) (Fast.Ref.add64 f 9 8 7) then diffs := diffs + 1
  if !baEq (Fast.srl64 f 10 9 17) (Fast.Ref.srl64 f 10 9 17) then diffs := diffs + 1
  if !baEq (Fast.sll64 f 11 10 47) (Fast.Ref.sll64 f 11 10 47) then diffs := diffs + 1
  if !baEq (Fast.add32x3 f 12 11 10 9) (Fast.Ref.add32x3 f 12 11 10 9) then diffs := diffs + 1
  if !baEq (Fast.xorRor32 f 13 12 11 20) (Fast.Ref.xorRor32 f 13 12 11 20) then diffs := diffs + 1
  if !baEq (Fast.unpackLow32 f 14 13 12) (Fast.Ref.unpackLow32 f 14 13 12) then diffs := diffs + 1
  if !baEq (Fast.unpackHigh32 f 15 13 12) (Fast.Ref.unpackHigh32 f 15 13 12) then diffs := diffs + 1
  if !baEq (Fast.unpackLow64 f 16 15 14) (Fast.Ref.unpackLow64 f 16 15 14) then diffs := diffs + 1
  if !baEq (Fast.unpackHigh64 f 17 15 14) (Fast.Ref.unpackHigh64 f 17 15 14) then diffs := diffs + 1
  if !baEq (Fast.shuffle128 f 18 17 16 0x88) (Fast.Ref.shuffle128 f 18 17 16 0x88) then diffs := diffs + 1
  if !baEq (Fast.quarter32 f 20 21 22 23 3 4) (Fast.Ref.quarter32 f 20 21 22 23 3 4) then diffs := diffs + 1
  if Fast.ifma then
    if !baEq (Fast.madd52lo f 24 12 11 10) (Fast.Ref.madd52lo f 24 12 11 10) then diffs := diffs + 1
    if !baEq (Fast.madd52hi f 25 24 9 8) (Fast.Ref.madd52hi f 25 24 9 8) then diffs := diffs + 1
  let pass := diffs == 0
  let mode := if Fast.x86 then (if Fast.ifma then "AVX-512+IFMA" else "AVX-512") else "AArch64 NEON"
  IO.println s!"  [{if pass then "PASS" else "FAIL"}] Fast vector ops ({mode}): 17+{if Fast.ifma then "2" else "0"} ops diffs={diffs}"
  return pass

def checkArmAndSharedCrypto : IO Bool := do
  let buf := pseudoBytes 1 512
  -- CRC-32C
  let mut crcDiffs := 0
  let checkVec := "123456789".toUTF8
  let crcVec := (Crc32c.hash checkVec)
  if crcVec != 0xE3069283 then crcDiffs := crcDiffs + 1
  for len in [0:129] do
    let a := if Fast.a64 && Fast.crc32 then Fast.crc32cSlice 0xFFFFFFFF buf (len % 17) len
      else Crc32c.updateSliceSoft 0xFFFFFFFF buf (len % 17) len
    let b := Fast.Ref.crc32cSlice 0xFFFFFFFF buf (len % 17) len
    if a != b then crcDiffs := crcDiffs + 1
  let oneM := pseudoBytes 88 1048576
  let crcReps := if Fast.a64 && Fast.crc32 then 64 else 8
  let t0 ← IO.monoNanosNow
  let mut crcAcc : UInt32 := 0
  for i in [0:crcReps] do
    crcAcc := crcAcc + Crc32c.hash (oneM.set! 0 i.toUInt8)
  let t1 ← IO.monoNanosNow
  let crcMbps := mbpsOf (crcReps * oneM.size) (t1 - t0)
  let crcPass := crcDiffs == 0
  IO.println s!"  [{if crcPass then "PASS" else "FAIL"}] Crc32c ({if Fast.a64 && Fast.crc32 then "arm64 FEAT_CRC32" else "portable table"}): 129 lens diffs={crcDiffs}, {crcMbps} MB/s [acc={crcAcc}]"

  -- AES-128-GCM (block + CTR + GHASH)
  let fipsKey := Hex.decode "2b7e151628aed2a6abf7158809cf4f3c"
  let fipsRk := rk176Of fipsKey
  let iv := pseudoBytes 7 12
  let mut aesDiffs := 0
  let useAes := Fast.a64 && Fast.aes
  let usePmull := Fast.a64 && Fast.pmull
  for off in [0:16] do
    let a := if useAes then Fast.aes128Block fipsRk buf off else Fast.Ref.aes128Block fipsRk buf off
    let b := Fast.Ref.aes128Block fipsRk buf off
    if !baEq a b then aesDiffs := aesDiffs + 1
  for len in #[0, 1, 15, 16, 17, 63, 64, 65, 140] do
    let pt := pseudoBytes (200 + len) len
    let a := if useAes then Fast.aes128Ctr fipsRk iv 0xFFFFFFFE pt else Fast.Ref.aes128Ctr fipsRk iv 0xFFFFFFFE pt
    let b := Fast.Ref.aes128Ctr fipsRk iv 0xFFFFFFFE pt
    if !baEq a b then aesDiffs := aesDiffs + 1
  let h16 := Fast.Ref.aes128Block fipsRk (Fast.zeroed 16 16) 0
  for nb in [0:9] do
    let x0 := pseudoBytes (500 + nb) 16
    let a := if usePmull then Fast.ghashBlocks h16 x0 buf nb nb else Fast.Ref.ghashBlocks h16 x0 buf nb nb
    let b := Fast.Ref.ghashBlocks h16 x0 buf nb nb
    if !baEq a b then aesDiffs := aesDiffs + 1
  let gcmKey := AesGcm.Key.init fipsKey
  let aad := pseudoBytes 19 13
  let pt64 := pseudoBytes 29 65536
  let ctSw := AesGcm.encryptSoft gcmKey iv aad pt64
  let ctHw := AesGcm.encrypt gcmKey iv aad pt64
  if !baEq ctSw ctHw then aesDiffs := aesDiffs + 1
  let aesReps := if useAes && usePmull then 64 else 8
  let t2 ← IO.monoNanosNow
  let mut gcmOut := ByteArray.empty
  for i in [0:aesReps] do
    gcmOut := AesGcm.encrypt gcmKey (iv.set! 11 i.toUInt8) aad pt64
  let t3 ← IO.monoNanosNow
  let aesMbps := mbpsOf (aesReps * pt64.size) (t3 - t2)
  let aesPass := aesDiffs == 0
  IO.println s!"  [{if aesPass then "PASS" else "FAIL"}] AesGcm ({if useAes && usePmull then "arm64 FEAT_AES+PMULL" else "portable Lean"}): block/ctr/ghash/64K diffs={aesDiffs}, {aesMbps} MB/s [tag={Hex.encode (gcmOut.extract (gcmOut.size - 8) gcmOut.size)}]"

  -- SHA-512
  let mut s512Diffs := 0
  let st0 := buf.extract 0 64
  for blocks in #[0, 1, 2, 3] do
    let a := if Fast.sha512 then Fast.sha512Blocks st0 buf blocks blocks else Fast.Ref.sha512Blocks st0 buf blocks blocks
    let b := Fast.Ref.sha512Blocks st0 buf blocks blocks
    if !baEq a b then s512Diffs := s512Diffs + 1
  let s512Reps := if Fast.sha512 then 16 else 4
  let t4 ← IO.monoNanosNow
  let mut d512 := ByteArray.empty
  for i in [0:s512Reps] do
    d512 := Sha512.hash (oneM.set! 0 i.toUInt8)
  let t5 ← IO.monoNanosNow
  let s512Mbps := mbpsOf (s512Reps * oneM.size) (t5 - t4)
  let s512Pass := s512Diffs == 0
  IO.println s!"  [{if s512Pass then "PASS" else "FAIL"}] Sha512 ({if Fast.sha512 then "arm64 FEAT_SHA512" else "portable Lean"}): diffs={s512Diffs}, {s512Mbps} MB/s [chk={Hex.encode (d512.extract 0 8)}]"

  return crcPass && aesPass && s512Pass

def probeKernels : IO Bool := do
  IO.println "=== [2/6] Hardware Crypto & SIMD Kernels vs Fast.Ref ==="
  let r1 ← checkFpMont
  let r2 ← checkSha256
  let r3 ← checkBlake2b
  let r4 ← checkChaCha20
  let r5 ← checkFpMul8
  let r6 ← checkVectorOps
  let r7 ← checkArmAndSharedCrypto
  return r1 && r2 && r3 && r4 && r5 && r6 && r7

-- ------------------------------------------------------------------ 3. Linux io_uring

def probeIoUring (strictLinux : Bool) : IO Bool := do
  IO.println "=== [3/6] Linux io_uring ==="
  let info ← Net.IoUring.probeSupport
  IO.println s!"  probe: supported={info.supported}, sqpoll={info.sqpoll}, features=0x{hex64 info.features.toUInt64}, detail={info.detail}"
  if !info.supported then
    IO.println s!"  [{if strictLinux then "FAIL" else "SKIP"}] io_uring unavailable ({info.detail})"
    return !strictLinux
  let mut allOk := true
  -- 3a. UDP batched loopback (standard + SQPOLL)
  for k in [0:2] do
    let sq := k == 1
    let rx ← Net.Transport.openUdp { Net.Transport.defaultUdpConfig with mode := .ioUring, trySqpoll := sq }
    let tx ← Net.Transport.openUdp { Net.Transport.defaultUdpConfig with mode := .ioUring, trySqpoll := sq }
    if !rx.ok || !tx.ok then
      IO.println s!"  [FAIL] io_uring UDP (sqpoll={sq}): open failed ({rx.err}{tx.err})"
      allOk := false
    else
      let _ ← Sys.bind rx.transport.fd 0x7F000001 0
      let port ← Sys.localPort rx.transport.fd
      let mut pkts : Array Net.Transport.UdpPacket := #[]
      for i in [0:32] do
        pkts := pkts.push ⟨0x7F000001, port, s!"uring-dgram-{i}".toUTF8⟩
      let tx1 ← tx.transport.sendBatch pkts
      let mut got : Nat := 0
      let mut intact := true
      let mut r := rx.transport
      let mut tries := 0
      while got < 32 && tries < 30 do
        let (dgs, r1) ← r.recvBatch 100 32
        r := r1
        for d in dgs do
          if got < 32 && d.data != pkts[got]!.data then intact := false
          got := got + 1
        tries := tries + 1
      let pass := got == 32 && intact && r.backend == .ioUring
      if !pass then allOk := false
      IO.println s!"  [{if pass then "PASS" else "FAIL"}] io_uring UDP (trySqpoll={sq}, active={r.uring.ring.sqpoll}): {got}/32 datagrams, intact={intact}, note={r.note}"
      tx1.close
      r.close

  -- 3b. TCP io_uring loopback (64 KiB round-trip + timeout + EOF)
  let l ← Sys.listenTcp 0x7F000001 0
  if Sys.isErr l then
    IO.println "  [FAIL] io_uring TCP: listenTcp failed"
    allOk := false
  else
    let port ← Sys.localPort l
    let c ← Sys.tcpSocket
    let _ ← Sys.connect c 0x7F000001 port
    let s ← Sys.accept l
    Sys.close l
    let cli ← Net.Transport.openTcp c 500
    let srv ← Net.Transport.openTcp s 500
    let msg := pseudoBytes 73 4096
    let (okSend, cli1) ← cli.send msg
    let (got, err, srv1) ← srv.recv 8192 1000
    let (toData, toErr, srv2) ← srv1.recv 1024 30
    cli1.close
    let (eofData, eofErr, srv3) ← srv2.recv 1024 500
    let tcpPass := cli1.backend == .ioUring && srv3.backend == .ioUring &&
      okSend && err == "" && baEq got msg &&
      toData.size == 0 && toErr == "timed out" &&
      eofData.size == 0 && eofErr == ""
    if !tcpPass then allOk := false
    IO.println s!"  [{if tcpPass then "PASS" else "FAIL"}] io_uring TCP: backend={cli1.backendName}, send={okSend}, recv={got.size}/{msg.size} eq={baEq got msg}, timeout='{toErr}', eof='{eofErr}'"
    srv3.close

  -- 3c. Linked storage WRITE + FSYNC
  let sr ← Net.IoUring.openStorageRing
  if !sr.ok then
    IO.println s!"  [FAIL] io_uring storage ring open failed: {sr.err}"
    allOk := false
  else
    let path := "/tmp/hwprobe-uring-storage.bin"
    let fd ← Sys.openFile path 0x242
    if Sys.isErr fd then
      IO.println s!"  [FAIL] io_uring storage openFile failed (errno {Sys.errno fd})"
      sr.ring.close
      allOk := false
    else
      let data := pseudoBytes 404 1048576
      let w ← Net.IoUring.submitWriteAndFsync sr.ring fd data 0
      let back ← Sys.readAt fd 0 data.size
      Sys.close fd
      Sys.unlink path
      w.ring.close
      let stPass := w.ok && w.written == data.size && baEq back data
      if !stPass then allOk := false
      IO.println s!"  [{if stPass then "PASS" else "FAIL"}] io_uring storage linked WRITE+FSYNC: ok={w.ok}, written={w.written}, readback_eq={baEq back data}{if w.err != "" then " err=" ++ w.err else ""}"

  -- 3d. Provided-buffer ring (IORING_REGISTER_PBUF_RING, Linux >= 5.19)
  let pr ← Net.IoUring.openRing 16 false
  if pr.ok then
    let br ← Net.IoUring.registerPbufRing pr.ring 16 2048 1
    if br.ok then
      let br1 ← br.bufRing.recycle 0
      IO.println s!"  [PASS] io_uring IORING_REGISTER_PBUF_RING: registered 16x2048B bgid=1, tail={br1.tail}"
      br1.close pr.ring
    else
      IO.println s!"  [INFO] io_uring IORING_REGISTER_PBUF_RING: {br.err}"
    pr.ring.close
  return allOk

-- ------------------------------------------------------------------ 4. HugePages & /proc/self/smaps

def readSmapsHugetlb : IO (Nat × Nat × Nat) := do
  let sm ← readFileAll "/proc/self/smaps" 2097152
  if sm.size == 0 then
    return (0, 0, 0)
  let privH := sumFieldValues sm "Private_Hugetlb:"
  let shH := sumFieldValues sm "Shared_Hugetlb:"
  let anonH := sumFieldValues sm "AnonHugePages:"
  return (privH, shH, anonH)

def hugePagesFree : IO Nat := do
  let mi ← Sys.readFile "/proc/meminfo" 65536
  return parseLeadingNat (fieldValue mi "HugePages_Free:")

def touchPages (p len : UInt64) : IO Unit := do
  let mut off : UInt64 := 0
  while off < len do
    Mem.store64 (p + off) (off + 0xA5A50001)
    off := off + 4096

def verifyPages (p len : UInt64) : IO Bool := do
  let mut ok := true
  let mut off : UInt64 := 0
  while off < len do
    if (← Mem.load64 (p + off)) != off + 0xA5A50001 then
      ok := false
    off := off + 4096
  return ok

def probeHugePages (isLinux : Bool) (strictLinux : Bool) : IO Bool := do
  IO.println "=== [4/6] Linux MAP_HUGETLB & /proc/self/smaps ==="
  if !isLinux then
    IO.println "  [SKIP] non-Linux host"
    return true
  let mi ← Sys.readFile "/proc/meminfo" 65536
  let totalHp := parseLeadingNat (fieldValue mi "HugePages_Total:")
  let freeHp := parseLeadingNat (fieldValue mi "HugePages_Free:")
  let hpSize := fieldValue mi "Hugepagesize:"
  let thp ← Sys.readFile "/sys/kernel/mm/transparent_hugepage/enabled" 256
  let shm ← Sys.readFile "/sys/kernel/mm/transparent_hugepage/shmem_enabled" 256
  IO.println s!"  meminfo: HugePages_Total={totalHp}, HugePages_Free={freeHp}, Hugepagesize={hpSize}"
  if thp.size > 0 then
    IO.println s!"  thp:     enabled={trimAscii (bytesToStr thp)}, shmem_enabled={trimAscii (bytesToStr shm)}"

  let mut allOk := true
  -- Test 0: Sys.mmapHuge 8 MiB (private)
  -- Test 1: Sys.mmapSharedHuge 8 MiB (shared)
  -- Test 2: Ipc.Ring.createHuge 4 x 4 MiB + 4 KiB (shared, rounded up to 9 x 2 MiB = 18 MiB)
  for kind in [0:3] do
    let name :=
      if kind == 0 then "Sys.mmapHuge 8 MiB (private)"
      else if kind == 1 then "Sys.mmapSharedHuge 8 MiB (shared)"
      else "Ipc.Ring.createHuge 4x4MiB+4KiB"
    let len : UInt64 := if kind == 2 then 4096 + 4 * 4194304 else 8388608
    let f0 ← hugePagesFree
    let (p0, s0, a0) ← readSmapsHugetlb
    let p ←
      if kind == 0 then Sys.mmapHuge len
      else if kind == 1 then Sys.mmapSharedHuge len
      else do
        let r ← Ipc.Ring.createHuge 4 4194304 (← Ipc.Waiter.create) true
        pure r.base
    if p == 0 then
      IO.println s!"  [FAIL] {name}: mmap returned 0"
      allOk := false
    else
      touchPages p len
      let intact ← verifyPages p len
      let f1 ← hugePagesFree
      let (p1, s1, a1) ← readSmapsHugetlb
      let dFree := if f0 >= f1 then f0 - f1 else 0
      let dPriv := if p1 >= p0 then p1 - p0 else 0
      let dSh := if s1 >= s0 then s1 - s0 else 0
      let dAnon := if a1 >= a0 then a1 - a0 else 0
      let usedHugetlb := dFree > 0 || dPriv > 0 || dSh > 0
      let expectHugetlb := strictLinux && freeHp >= 16
      let pass := intact && (!expectHugetlb || usedHugetlb)
      if !pass then allOk := false
      let mode :=
        if usedHugetlb then s!"MAP_HUGETLB (freeDelta={dFree} pages, smaps Private_Hugetlb=+{dPriv}kB, Shared_Hugetlb=+{dSh}kB)"
        else if dAnon > 0 then s!"MADV_HUGEPAGE (smaps AnonHugePages=+{dAnon}kB)"
        else s!"4 KiB pages (smaps AnonHugePages=+{dAnon}kB)"
      IO.println s!"  [{if pass then "PASS" else "FAIL"}] {name}: {mode}, intact={intact}"
      let unmapLen :=
        if kind == 2 && usedHugetlb then (len + 2097151) / 2097152 * 2097152 else len
      Sys.unmap p unmapLen
  return allOk

-- ------------------------------------------------------------------ 5. Core pinning (sched_setaffinity)

def probeCorePinning (isLinux : Bool) (strictLinux : Bool) : IO Bool := do
  IO.println "=== [5/6] Linux Core Pinning (sched_setaffinity) ==="
  if !isLinux then
    IO.println "  [SKIP] non-Linux host"
    return true
  let cpus ← Sys.allowedCpus
  if cpus.isEmpty then
    IO.println s!"  [{if strictLinux then "FAIL" else "SKIP"}] Sys.allowedCpus returned empty"
    return !strictLinux
  let mut cpuListStr := ""
  let mut maxCpu : Nat := 0
  for i in [0:cpus.size] do
    let c := cpus[i]!
    if c > maxCpu then maxCpu := c
    if i > 0 then cpuListStr := cpuListStr ++ ","
    cpuListStr := cpuListStr ++ toString c
  IO.println s!"  allowed_cpus ({cpus.size}): {cpuListStr}"
  -- Run per-core pin verification in a forked child so parent keeps full affinity mask
  let pid ← Sys.fork
  if pid == 0 then
    let mut childOk := true
    let mut report := "  per_core_pin:"
    for i in [0:cpus.size] do
      let c := cpus[i]!
      let ok ← Sys.pinToCore c
      let st ← Sys.readFile "/proc/self/status" 65536
      let actual := fieldValue st "Cpus_allowed_list:"
      let matched := ok && actual == toString c
      if !matched then childOk := false
      report := report ++ s!" {c}->{actual}({if matched then "ok" else "BAD"})"
    let bad ← Sys.pinToCore (maxCpu + 64)
    if bad then childOk := false
    IO.println s!"{report}; invalid_cpu_{maxCpu + 64}={if bad then "ACCEPTED(BAD)" else "refused(ok)"}"
    Sys.exit (if childOk then 0 else 1)
  let st1 ← Sys.waitPid pid
  let pinPass := st1 == 0
  -- Also test multi-worker wrap-around Sys.pinToNth across forked children (like `leansui follow --pin-cores`)
  let workers := if cpus.size + 2 > 6 then 6 else cpus.size + 2
  let mut workerPass := true
  let mut workerLine := s!"  pinToNth ({workers} workers):"
  for w in [0:workers] do
    let wantCpu := cpus[w % cpus.size]!
    let cpid ← Sys.fork
    if cpid == 0 then
      let ok ← Sys.pinToNth cpus w
      let st ← Sys.readFile "/proc/self/status" 65536
      let actual := fieldValue st "Cpus_allowed_list:"
      Sys.exit (if ok && actual == toString wantCpu then 0 else 1)
    let wst ← Sys.waitPid cpid
    if wst != 0 then workerPass := false
    workerLine := workerLine ++ s!" w{w}->cpu{wantCpu}({if wst == 0 then "ok" else "FAIL"})"
  IO.println workerLine
  let pass := pinPass && workerPass
  IO.println s!"  [{if pass then "PASS" else "FAIL"}] sched_setaffinity & Sys.pinToNth"
  return pass

-- ------------------------------------------------------------------ 6. AF_XDP + eBPF + Live QUIC/Anemo

def testVethXdpPair (ifaceA ifaceB : String) : IO Bool := do
  let nicA ← Net.Xdp.queryNicInfo ifaceA
  let nicB ← Net.Xdp.queryNicInfo ifaceB
  if !nicA.ok || !nicB.ok then
    IO.println s!"  [FAIL] veth pair queryNicInfo: {ifaceA}=({nicA.ok}:{nicA.err}) {ifaceB}=({nicB.ok}:{nicB.err})"
    return false
  let portA : UInt16 := 49200
  let portB : UInt16 := 49201
  let passPort : UInt16 := 49299
  let cfgA : Net.Xdp.XdpConfig :=
    { Net.Xdp.defaultConfig ifaceA 0 portA with
      localIp := nicA.ip, localMac := nicA.mac, gatewayMac := nicB.mac,
      preferZeroCopy := true, attachBpfProgram := true }
  let cfgB : Net.Xdp.XdpConfig :=
    { Net.Xdp.defaultConfig ifaceB 0 portB with
      localIp := nicB.ip, localMac := nicB.mac, gatewayMac := nicA.mac,
      preferZeroCopy := true, attachBpfProgram := true }
  let rA ← Net.Xdp.openXdp cfgA
  if !rA.ok then
    IO.println s!"  [FAIL] AF_XDP open {ifaceA}: {rA.err}"
    return false
  let rB ← Net.Xdp.openXdp cfgB
  if !rB.ok then
    Net.Xdp.close rA.sock
    IO.println s!"  [FAIL] AF_XDP open {ifaceB}: {rB.err}"
    return false
  let mut sA := rA.sock
  let mut sB := rB.sock
  IO.println s!"  veth_open: {ifaceA}(mode={if sA.zeroCopy then "zerocopy" else "copy"}, zc_err={Net.Xdp.errnoDesc sA.zeroCopyErr}, bpf={sA.bpfAttachMode}, prog={sA.bpfProgFd}, map={sA.bpfMapFd}, link={sA.bpfLinkFd})"
  IO.println s!"  veth_open: {ifaceB}(mode={if sB.zeroCopy then "zerocopy" else "copy"}, zc_err={Net.Xdp.errnoDesc sB.zeroCopyErr}, bpf={sB.bpfAttachMode}, prog={sB.bpfProgFd}, map={sB.bpfMapFd}, link={sB.bpfLinkFd})"

  -- Send 16 UDP packets A -> B via AF_XDP + eBPF XSKMAP redirect
  let nPkts := 16
  let mut sentAB := 0
  for i in [0:nPkts] do
    let msg := s!"af_xdp-veth-A2B-{i}".toUTF8
    let (okS, sA1) ← Net.Xdp.sendUdp sA nicB.ip portB msg
    sA := sA1
    if okS then sentAB := sentAB + 1
  let mut gotB : Nat := 0
  let mut intactB := true
  let mut tries := 0
  while gotB < nPkts && tries < 40 do
    let (dgs, sB1) ← Net.Xdp.recvUdpBatch sB 50 16
    sB := sB1
    for d in dgs do
      let want := s!"af_xdp-veth-A2B-{gotB}".toUTF8
      if !baEq d.data want || d.ip != nicA.ip || d.port != portA then
        intactB := false
      gotB := gotB + 1
    tries := tries + 1

  -- Send 16 replies B -> A via AF_XDP + eBPF XSKMAP redirect
  let mut sentBA := 0
  for i in [0:nPkts] do
    let msg := s!"af_xdp-veth-B2A-{i}".toUTF8
    let (okS, sB1) ← Net.Xdp.sendUdp sB nicA.ip portA msg
    sB := sB1
    if okS then sentBA := sentBA + 1
  let mut gotA : Nat := 0
  let mut intactA := true
  tries := 0
  while gotA < nPkts && tries < 40 do
    let (dgs, sA1) ← Net.Xdp.recvUdpBatch sA 50 16
    sA := sA1
    for d in dgs do
      let want := s!"af_xdp-veth-B2A-{gotA}".toUTF8
      if !baEq d.data want || d.ip != nicB.ip || d.port != portB then
        intactA := false
      gotA := gotA + 1
    tries := tries + 1

  -- Verify XDP_PASS for non-matching UDP port (regular kernel UDP socket on veth1:49299).
  -- Use a non-local peer IP in veth1's /24 subnet (.99) so Linux rp_filter & accept_local=0 accept it.
  let mut passOk := false
  let passFd ← Sys.udpSocket
  if !(Sys.isErr passFd) then
    let rb ← Sys.bind passFd nicB.ip passPort
    if !(Sys.isErr rb) then
      Sys.setTimeout passFd 20 500
      let passMsg := "xdp-pass-check".toUTF8
      let passSrcIp : UInt32 := (nicB.ip &&& 0xFFFFFF00) ||| 99
      let passFrame := Net.Packet.buildUdpFrame nicA.mac nicB.mac passSrcIp nicB.ip portA passPort 99 passMsg
      let (okS, sA1) ← Net.Xdp.enqueueRawFrame sA passFrame
      sA := sA1
      if okS then
        Net.Xdp.kickTx sA
        let dg ← Sys.recvFrom passFd 256
        if baEq dg.data passMsg && dg.ip == passSrcIp && dg.port == portA then
          passOk := true
    Sys.close passFd

  sA ← Net.Xdp.reclaimComp sA
  sB ← Net.Xdp.reclaimComp sB
  let ok := sentAB == nPkts && gotB == nPkts && intactB &&
            sentBA == nPkts && gotA == nPkts && intactA && passOk
  IO.println s!"  [{if ok then "PASS" else "FAIL"}] AF_XDP veth bidirectional ({ifaceA}<->{ifaceB}): A->B {gotB}/{nPkts} (intact={intactB}), B->A {gotA}/{nPkts} (intact={intactA}), XDP_PASS={passOk}, freeUMEM={sA.freeFrames.size}/{sB.freeFrames.size}"
  Net.Xdp.close sB
  Net.Xdp.close sA
  return ok

def runLiveAnemoCheck (label : String) (tcfg : Net.Transport.UdpConfig) : IO Bool := do
  let mut connected := false
  let mut lastErr := ""
  for i in [0:Anemo.mainnetSeeds.size] do
    if connected then break
    let seed := Anemo.mainnetSeeds[i]!
    let t0 ← IO.monoNanosNow
    let cr ← Anemo.connectSeedWithTransport tcfg seed 7000
    let t1 ← IO.monoNanosNow
    if cr.ok then
      connected := true
      let ms := (t1 - t0) / 1000000
      let av ← Anemo.getCheckpointAvailability cr.client 7000
      let mut c := av.client
      if !av.ok then
        IO.println s!"  [FAIL] live QUIC/Anemo ({label}): connected {seed.host} ({c.transport.backend.name}) in {ms} ms, availability err={av.err}"
        Anemo.close c
        return false
      let sr ← Anemo.getCheckpointSummary c .latest 7000
      c := sr.client
      let mut chkDesc := "summary_err=" ++ sr.err
      let mut parsedOk := false
      if sr.ok && sr.found then
        match Sui.Certified.ofBytes sr.bcs with
        | some cert =>
          let sm := Sui.Summary.parse cert.bytes cert.summary
          if sm.ok then
            parsedOk := true
            chkDesc := s!"chk={sm.sequenceNumber} epoch={sm.epoch} ({sr.bcs.size}B)"
          else
            chkDesc := "summary_parse_failed"
        | none => chkDesc := "certified_parse_failed"
      IO.println s!"  [{if parsedOk then "PASS" else "FAIL"}] live QUIC/Anemo ({label}): peer={seed.host}, backend={c.transport.backend.name}, handshake={ms}ms, lowest={av.avail.lowestAvailableCheckpoint}, {chkDesc}"
      Anemo.close c
      return parsedOk
    else
      lastErr := s!"{seed.host}: {cr.err}"
  IO.println s!"  [FAIL] live QUIC/Anemo ({label}): all seeds failed (last: {lastErr})"
  return false

def probeXdpAndLive (isLinux : Bool) (strictLinux : Bool) (xdpIface xdpPeer : String)
    (wantLive : Bool) (liveXdpIface : String) : IO Bool := do
  IO.println "=== [6/6] AF_XDP + eBPF XSKMAP + Live QUIC/Anemo ==="
  IO.print (← Net.Transport.probeReport)
  let mut allOk := true
  if isLinux then
    -- Pick interface to probe: explicit --xdp-iface or default route interface
    let mut targetIface := xdpIface
    if targetIface == "" then
      match (← Net.Xdp.discoverDefaultRoute) with
      | some (ifn, _) => targetIface := ifn
      | none => pure ()
    if targetIface != "" then
      let pr ← Net.Xdp.probeInterface targetIface 0 49200
      if pr.openOk then
        let zcNote := if pr.zeroCopy then "XDP_ZEROCOPY=yes"
          else s!"XDP_ZEROCOPY=no ({Net.Xdp.errnoDesc pr.zeroCopyErr}), XDP_COPY=yes"
        IO.println s!"  [PASS] AF_XDP probe {pr.iface} (ifindex={pr.ifindex}, driver={pr.driver}, mac={pr.mac.toString}, ip={Ip.toString pr.ip}): {zcNote}, need_wakeup={pr.needWakeup}, eBPF={pr.bpfAttachMode} (prog={pr.bpfProgFd}, map={pr.bpfMapFd}, link={pr.bpfLinkFd})"
      else
        let tag := if strictLinux && xdpIface != "" then "FAIL" else "INFO"
        if strictLinux && xdpIface != "" then allOk := false
        IO.println s!"  [{tag}] AF_XDP probe {pr.iface} (driver={pr.driver}): {pr.err}"
    else
      IO.println "  [INFO] AF_XDP probe: no interface specified or discovered"
    if xdpIface != "" && xdpPeer != "" then
      let vOk ← testVethXdpPair xdpIface xdpPeer
      if !vOk then allOk := false
  else
    IO.println "  [SKIP] Linux AF_XDP / eBPF probes (non-Linux host)"

  if wantLive then
    let ur ← Net.IoUring.probeSupport
    if ur.supported then
      let okU ← runLiveAnemoCheck "io_uring" { Net.Transport.defaultUdpConfig with mode := .ioUring }
      if !okU then allOk := false
    let okS ← runLiveAnemoCheck "socket" { Net.Transport.defaultUdpConfig with mode := .socket }
    if !okS then allOk := false
    if liveXdpIface != "" then
      let okX ← runLiveAnemoCheck s!"af_xdp:{liveXdpIface}"
        { Net.Transport.defaultUdpConfig with mode := .xdp, iface := liveXdpIface }
      if !okX then allOk := false
  return allOk

end HwProbe

def main : IO Unit := do
  let argc ← Sys.argc
  let mut xdpIface := ""
  let mut xdpPeer := ""
  let mut liveXdpIface := ""
  let mut probeNicOnly := ""
  let mut wantLive := false
  let mut strictLinux := false
  let mut i : Nat := 1
  while i < argc do
    let a ← Sys.arg i
    if a == "--xdp-iface" && i + 1 < argc then
      xdpIface ← Sys.arg (i + 1)
      i := i + 2
    else if a == "--xdp-peer" && i + 1 < argc then
      xdpPeer ← Sys.arg (i + 1)
      i := i + 2
    else if a == "--live-xdp-iface" && i + 1 < argc then
      liveXdpIface ← Sys.arg (i + 1)
      wantLive := true
      i := i + 2
    else if a == "--probe-nic-only" && i + 1 < argc then
      probeNicOnly ← Sys.arg (i + 1)
      i := i + 2
    else if a == "--live" then
      wantLive := true
      i := i + 1
    else if a == "--strict-linux" then
      strictLinux := true
      i := i + 1
    else
      i := i + 1

  if probeNicOnly != "" then
    let pr ← Net.Xdp.probeInterface probeNicOnly 0 49200
    if pr.openOk then
      let zcNote := if pr.zeroCopy then "XDP_ZEROCOPY=yes"
        else s!"XDP_ZEROCOPY=no ({Net.Xdp.errnoDesc pr.zeroCopyErr}), XDP_COPY=yes"
      IO.println s!"AF_XDP probe {pr.iface} (ifindex={pr.ifindex}, driver={pr.driver}, mac={pr.mac.toString}, ip={Ip.toString pr.ip}): {zcNote}, need_wakeup={pr.needWakeup}, eBPF={pr.bpfAttachMode} (prog={pr.bpfProgFd}, map={pr.bpfMapFd}, link={pr.bpfLinkFd})"
    else
      IO.println s!"AF_XDP probe {pr.iface} (driver={pr.driver}, ifindex={pr.ifindex}): {pr.err}"
    return

  let isLinux ← HwProbe.probeCpuAndOs
  let kOk ← HwProbe.probeKernels
  let uOk ← HwProbe.probeIoUring (strictLinux && isLinux)
  let hOk ← HwProbe.probeHugePages isLinux (strictLinux && isLinux)
  let pOk ← HwProbe.probeCorePinning isLinux (strictLinux && isLinux)
  let xOk ← HwProbe.probeXdpAndLive isLinux (strictLinux && isLinux) xdpIface xdpPeer wantLive liveXdpIface
  let allOk := kOk && uOk && hOk && pOk && xOk
  IO.println s!"=== SUMMARY: {if allOk then "ALL PASSED" else "FAILED"} (kernels={kOk}, io_uring={uOk}, hugepages={hOk}, pinning={pOk}, xdp_live={xOk}) ==="
  if !allOk then
    Sys.exit 1
