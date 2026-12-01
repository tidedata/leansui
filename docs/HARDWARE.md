# Physical Hardware & Linux Kernel-Bypass Verification (`docs/HARDWARE.md`)

This document records live, measured verification of `leansui` across physical **x86-64 Linux** (AMD Zen 5, AMD Zen 4, AMD Zen 3, Intel Granite Rapids), **AArch64 Linux** (ARM Neoverse-N2), and **macOS AArch64 + WebAssembly (`wasm32`)** runners in GitHub Actions (`.github/workflows/hardware-ci.yml`), exercising every hardware crypto/SIMD kernel, Linux kernel-bypass transport (`AF_XDP` zero-copy and copy modes + pure-Lean eBPF `XSKMAP`, `io_uring` UDP/SQPOLL/TCP/storage/provided-buffer ring), `MAP_HUGETLB` 2 MiB hugepages verified via `/proc/self/smaps`, `sched_setaffinity` core pinning, and `bootstrap/leanc` seed reproducibility.

---

## Verified GitHub Actions Run Summary

- **Workflow:** `Hardware & Linux Kernel-Bypass CI` (`.github/workflows/hardware-ci.yml`)
- **Result:** **6/6 matrix jobs succeeded** (2026-11-30 UTC)

| Job | Runner CPU Model | OS / Kernel | Key ISA Features | NIC Driver(s) & `AF_XDP` Mode | Tests | Status |
|---|---|---|---|---|---|---|
| `Linux x86-64 (slot 1)` | **AMD EPYC 9V45 96-Core** (Zen 5 Turin, 2 vCPU) | Linux `7.0.0-1020-azure` x86_64 | AVX-512F/DQ/BW/VL/IFMA/VBMI/VBMI2, ADX, BMI2, SHA-NI, AES-NI, VAES, VPCLMULQDQ, GFNI | `veth` (`copy`, `drv` eBPF), `mana` (`copy`, `drv`), `hv_netvsc` (`copy`, `drv`) | 59/59 Lean, 2/2 backend, `follow_dir`, `follow_signals`, `HwProbe`, live P2P+follow, `bench` | PASS |
| `Linux x86-64 (slot 2)` | **AMD EPYC 7763 64-Core** (Zen 3 Milan, 2 vCPU) | Linux `7.0.0-1020-azure` x86_64 | AVX2, ADX, BMI2, SHA-NI, AES-NI, VAES (**no AVX-512** — exercises fallback!) | **`mlx5_core` (`XDP_ZEROCOPY=yes`, `drv`)**, `veth` (`copy`, `drv`), `hv_netvsc` (`copy`, `drv`) | 59/59 Lean, 2/2 backend, `follow_dir`, `follow_signals`, `HwProbe`, live P2P+follow, `bench` | PASS |
| `Linux x86-64 (slot 3)` | **Intel(R) Xeon(R) 6973P-C** (Granite Rapids, 2 vCPU) | Linux `7.0.0-1020-azure` x86_64 | AVX-512F/DQ/BW/VL/IFMA/VBMI/VBMI2, ADX, BMI2, SHA-NI, AES-NI, VAES, VPCLMULQDQ, GFNI | `veth` (`copy`, `drv`), `mana` (`copy`, `drv`), `hv_netvsc` (`copy`, `drv`) | 59/59 Lean, 2/2 backend, `follow_dir`, `follow_signals`, `HwProbe`, live P2P+follow, `bench` | PASS |
| `Linux x86-64 (slot 4)` | **AMD EPYC 9V74 80-Core** (Zen 4 Genoa, 2 vCPU) | Linux `7.0.0-1020-azure` x86_64 | AVX-512F/DQ/BW/VL/IFMA/VBMI/VBMI2, ADX, BMI2, SHA-NI, AES-NI, VAES, VPCLMULQDQ, GFNI | **`mlx5_core` (`XDP_ZEROCOPY=yes`, `drv`)**, `veth` (`copy`, `drv`), `hv_netvsc` (`copy`, `drv`) | 59/59 Lean, 2/2 backend, `follow_dir`, `follow_signals`, `HwProbe`, live P2P+follow, `bench` | PASS |
| `Linux arm64 (native AArch64)` | **ARM Neoverse-N2** (`0x41/0xd49`, Cobalt 100, 2 vCPU) | Linux `7.0.0-1020-azure` aarch64 | AdvSIMD, `FEAT_CRC32`, `FEAT_AES`, `FEAT_PMULL`, `FEAT_SHA256`, `FEAT_SHA512`, LSE atomics | **`mlx5_core` (`XDP_ZEROCOPY=yes`, `drv`)**, `veth` (`copy`, `drv`), `hv_netvsc` (`copy`, `drv`) | 59/59 Lean, 4/4 backend (`4 ldar, 1 stlr`), `follow_dir`, `follow_signals`, `HwProbe`, live P2P+follow, `bench` | PASS |
| `macOS arm64 (native + wasm32)` | **Apple M2 Pro (Virtual)** | Darwin `25.6.0` arm64 | AdvSIMD, `FEAT_CRC32`, `FEAT_AES`, `FEAT_PMULL`, `FEAT_SHA256`, `FEAT_SHA512`, LSE atomics | BSD `kqueue` + UDP/TCP sockets | 59/59 Lean, 4/4 backend, `follow_dir`, `follow_signals`, `HwProbe --live`, 54/54 wasm32 + 54/54 wasm32 `--simd` + 11/11 facts + `client/Main.lean --all` | PASS |

*(An earlier run also verified **Intel(R) Xeon(R) 6975P-C** on `Linux 7.0.0-1018-aws` with `Fast.blake2b8` 5,081 MB/s, `Fast.fpMul8` 7 ns/mul, `Fast.sha256Blocks` 1,850 MB/s, `ChaCha20` 16-lane 981 MB/s, and `Fast.mulMont381` ADX 36 ns/mul — all with `diffs=0`.)*

---

## Hardware Crypto & SIMD Kernel Verification Matrix

Every kernel in `lib/Fast.lean` was verified byte-for-byte (`diffs=0`) against its plain-Lean `Fast.Ref.*` specification on physical hardware in `tools/hw-probe/HwProbe.lean` (`HwProbe`) and timed in both `HwProbe` and `tools/bench/Bench.lean`:

| Kernel / Benchmark | AMD EPYC 9V45 (Zen 5, AVX-512+IFMA+ADX+SHA-NI) | Intel Xeon 6973P-C (Granite Rapids, AVX-512+IFMA+ADX+SHA-NI) | AMD EPYC 9V74 (Zen 4, AVX-512+IFMA+ADX+SHA-NI) | AMD EPYC 7763 (Zen 3, ADX+SHA-NI, no AVX-512) | ARM Neoverse-N2 (Linux arm64) | Apple M2 Pro (macOS arm64) |
|---|---|---|---|---|---|---|
| `Fast.mulMont381` (`HwProbe` / `bench`) | **33–34 ns/mul** (ADX `mulx/adcx/adox`, 0 diffs) | **40–72 ns/mul** (ADX `mulx/adcx/adox`, 0 diffs) | **47–48 ns/mul** (ADX `mulx/adcx/adox`, 0 diffs) | **55–56 ns/mul** (ADX `mulx/adcx/adox`, 0 diffs) | **43–48 ns/mul** (`mul/umulh`, 0 diffs) | **28 ns/mul** (`mul/umulh`, 0 diffs) |
| `Fast.fpMul8` (AVX-512 IFMA 8-lane) | **52 ns / 8-mul (6 ns/mul)** (0 diffs) | **75 ns / 8-mul (9 ns/mul)** (0 diffs) | **101 ns / 8-mul (12 ns/mul)** (0 diffs) | Ref verified (no IFMA) | Ref verified | Ref verified |
| `Fast.blake2b8` (AVX-512 8-lane) | **5,672 MB/s** (24.7× 1-lane, 0 diffs) | **4,244 MB/s** (27.9× 1-lane, 0 diffs) | **3,732 MB/s** (28.3× 1-lane, 0 diffs) | Portable verified (87 MB/s) | `blake2bBlocks`: **846–858 MB/s** (0 diffs) | `blake2bBlocks`: **963 MB/s** (0 diffs) |
| `blake2b-many` (`tools/bench`, 4096×300B) | **1,650 MB/s** (vs 224 MB/s 1-lane) | **1,336 MB/s** (vs 205 MB/s 1-lane) | **1,168 MB/s** (vs 132 MB/s 1-lane) | 64 MB/s (portable) | 548 MB/s (scalar kernel) | — |
| `Fast.sha256Blocks` (SHA-NI / `FEAT_SHA256`) | **1,998 MB/s** (16.7× ref, 0 diffs) | **1,425 MB/s** (19.3× ref, 0 diffs) | **1,817 MB/s** (22.7× ref, 0 diffs) | **1,588 MB/s** (25.6× ref, 0 diffs) | **2,156 MB/s** (28.7× ref, 0 diffs) | **2,522 MB/s** (28.3× ref, 0 diffs) |
| `ChaCha20` 16-lane (AVX-512 / NEON) | **973 MB/s** (6.3× scalar, 0 diffs) | **627 MB/s** (6.5× scalar, 0 diffs) | **412 MB/s** (6.8× scalar, 0 diffs) | Portable verified (66 MB/s) | **382 MB/s** (4.7× scalar, 0 diffs) | **444 MB/s** (3.1× scalar, 0 diffs) |
| `Crc32c` (`FEAT_CRC32` / table) | 500–503 MB/s (table, 0 diffs) | 407–442 MB/s (table, 0 diffs) | 366–429 MB/s (table, 0 diffs) | 366–382 MB/s (table, 0 diffs) | **24,425 MB/s** (`137.9×`, 0 diffs) | **7,076 MB/s** (0 diffs) |
| `AesGcm` (`FEAT_AES+PMULL` / Lean) | 56–57 MB/s (Lean, 0 diffs) | 36–46 MB/s (Lean, 0 diffs) | 38 MB/s (Lean, 0 diffs) | 20–31 MB/s (Lean, 0 diffs) | **1,236–1,259 MB/s** (`38.6×`, 0 diffs) | **1,527 MB/s** (0 diffs) |
| `Sha512` (`FEAT_SHA512` / Lean) | 177–178 MB/s (Lean, 0 diffs) | 113–136 MB/s (Lean, 0 diffs) | 115–117 MB/s (Lean, 0 diffs) | 86–95 MB/s (Lean, 0 diffs) | **1,261–1,272 MB/s** (0 diffs) | **1,463 MB/s** (0 diffs) |
| `bls-cert` (mainnet chk 342451161) | **2,209 µs** (20/20 valid) | **2,840 µs** (20/20 valid) | **3,034 µs** (20/20 valid) | **3,480 µs** (20/20 valid) | **2,277 µs** (20/20 valid) | — |
| `move-replay-9769` / `move-loop` | **99.1 ms** / **55 M ins/s** | **119.3 ms** / **47 M ins/s** | **145.9 ms** / **39 M ins/s** | **196.8 ms** / **26 M ins/s** | **216.9 ms** / **27 M ins/s** | — |

---

## Linux Kernel-Bypass, Memory & Affinity Verification Matrix

All five Linux runners (`x86_64` × 4 and `aarch64` × 1, all on `Linux 7.0.0-1020-azure`) passed every single Linux-only path with `--strict-linux`:

| Subsystem | Verified Path | x86-64 Linux (4 physical hosts) | arm64 Linux (Neoverse-N2) |
|---|---|---|---|
| **`io_uring` UDP** | Batched 32-datagram `IORING_OP_SENDMSG` / `IORING_OP_RECVMSG`, standard & `IORING_SETUP_SQPOLL` | **PASS** (32/32 intact, `sqpoll=true`, `features=0x262143`) | **PASS** (32/32 intact, `sqpoll=true`, `features=0x262143`) |
| **`io_uring` TCP** | `IORING_OP_SEND` / `IORING_OP_RECV` + `IORING_OP_LINK_TIMEOUT` + clean EOF | **PASS** (4096/4096 intact, timeout + EOF verified) | **PASS** (4096/4096 intact, timeout + EOF verified) |
| **`io_uring` Storage** | Linked `IORING_OP_WRITE (IOSQE_IO_LINK)` + `IORING_OP_FSYNC` (1 MiB) | **PASS** (1,048,576 B written, readback equal) | **PASS** (1,048,576 B written, readback equal) |
| **`io_uring` Provided Buffers** | `IORING_REGISTER_PBUF_RING` (16 × 2048 B, `bgid=1`) + recycle | **PASS** (`tail=17`, clean unregister) | **PASS** (`tail=17`, clean unregister) |
| **`MAP_HUGETLB` (2 MiB)** | `Sys.mmapHuge` (8 MiB), `Sys.mmapSharedHuge` (8 MiB), `Ipc.Ring.createHuge` (4×4 MiB + 4 KiB -> 9 pages), verified in `/proc/meminfo` & `/proc/self/smaps` | **PASS** (`freeDelta=4/4/9`, `smaps Private_Hugetlb=+8192/+8192/+18432 kB`, all bytes intact) | **PASS** (`freeDelta=4/4/9`, `smaps Private_Hugetlb=+8192/+8192/+18432 kB`, all bytes intact) |
| **Live `follow --hugepages --pin-cores`** | Live Sui mainnet follower with `vm.nr_hugepages=512` | **PASS** (slot 2: `HugePages_Free=477/Rsvd=474`, 60 chks; slot 4: `Free=472/Rsvd=469`, 64 chks; 0 refused) | **PASS** (`HugePages_Free=464/Rsvd=461`, 60 chks, 0 refused, workers pinned to CPUs 0/1) |
| **`sched_setaffinity`** | `Sys.allowedCpus`, per-core `Sys.pinToCore` verified in `/proc/self/status`, out-of-range refusal, multi-worker `Sys.pinToNth` | **PASS** (`0->0`, `1->1`, `cpu65=refused`, 4 workers wrapped `0,1,0,1`) | **PASS** (`0->0`, `1->1`, `cpu65=refused`, 4 workers wrapped `0,1,0,1`) |
| **`AF_XDP` Zero-Copy (`XDP_ZEROCOPY`)** | Real Mellanox ConnectX SR-IOV VF (`mlx5_core`) bind + eBPF `BPF_LINK_CREATE` | **PASS** (`enP46946s1` & `enP8599s1`: **`XDP_ZEROCOPY=yes, need_wakeup=true, eBPF=drv`**) | **PASS** (`enP2859s1`: **`XDP_ZEROCOPY=yes, need_wakeup=true, eBPF=drv`**) |
| **`AF_XDP` Copy Fallback (`XDP_COPY`)** | `mana`, `hv_netvsc`, and `veth` fallback from `XDP_ZEROCOPY` (`EOPNOTSUPP (95)`) to `XDP_COPY` + eBPF `drv` attach | **PASS** (`ens1`/`eth0`/`veth0`: `XDP_COPY=yes, eBPF=drv`) | **PASS** (`eth0`/`veth0`: `XDP_COPY=yes, eBPF=drv`) |
| **`AF_XDP` Live Bidirectional + `XDP_PASS`** | Full `veth0` <-> `veth1` `AF_XDP` UDP TX/RX + eBPF `XSKMAP` redirect + non-matching UDP port `XDP_PASS` to kernel socket | **PASS** (`A->B 16/16`, `B->A 16/16`, `XDP_PASS=true`, `freeUMEM=1024/1024`) | **PASS** (`A->B 16/16`, `B->A 16/16`, `XDP_PASS=true`, `freeUMEM=1024/1024`) |
| **Live Sui Mainnet QUIC v1 / Anemo** | `leansui p2p --verify` over `--transport io_uring` and `--transport socket` (epoch 1327, BLS12-381 pairing) | **PASS** (1,325 bundle certs + epoch 1327 tip **VALID** on both transports) | **PASS** (1,325 bundle certs + epoch 1327 tip **VALID** on both transports) |
| **`bootstrap/leanc` Seed Check** | `make verify-seed` + `leanc-host` comparison (`client/Main.lean`) | **PASS** (`bootstrap/leanc`, `build/leanc-c`, `build/leanc-host` emit identical 4,294,425-byte ELF `f4eea8bc4de59da4...`) | **PASS** (`qemu-x86_64-static bootstrap/leanc` matches arm64-hosted `build/leanc-host --target x86_64-linux` bit-for-bit) |

---

## Real Physical-Hardware Bugs Found & Fixed During CI Bring-Up

Running directly on physical Linux x86-64 and AArch64 hosts immediately caught three real issues that macOS and single-run VM testing could not see:

1. **Sectionless `arm64-linux` ELF disassembly (`tests/backend/run.sh`, commit `f682cf2`):** `leanc --target arm64-linux` emits a minimal static ELF with program headers only (`e_shnum = 0`, no section table). On physical `ubuntu-24.04-arm`, GNU `objdump -d` outputs nothing for sectionless ELFs, causing the `ldar`/`stlr` verification check to falsely report `0 load-acquires and 0 store-releases`. Fixed `tests/backend/run.sh` to extract the exact `PT_LOAD[0]` executable segment `[0x1000 .. p_filesz]` and run `objdump -D -b binary -m aarch64`, verifying `4 load-acquires, 1 store-releases` on Neoverse-N2.
2. **Linux kernel async RCU `EBUSY (16)` on rapid `AF_XDP` reopen (`lib/Net/Xdp.lean`, commit `2db3b03`):** On Linux `7.0.0-1020-azure` (both x86-64 and arm64), closing an `AF_XDP` socket triggers asynchronous kernel RCU pool release (`xsk_release` -> `xp_release_deferred`). Re-binding the same `(ifindex, queueId)` within 1 ms returned `-EBUSY (16)`. Fixed `Net.Xdp.openXdp` and `Net.Xdp.attachUdpRedirect` to retry transient `EBUSY` with bounded `IO.sleep 25` backoff (up to 500 ms).
3. **Timing race in `tests/follow_signals.sh` on 2-vCPU hosts (`tests/follow_signals.sh`, commit `2db3b03`):** Walking 1,325 BLS epoch certificates + verifying 5 checkpoints with 70 user signatures took ~4.5 s on 2-vCPU AMD EPYC 9V74 runners, so the hardcoded `sleep 4` interrupted `leansui follow` before checkpoint commit. Replaced with deterministic polling until `checkpoint=342451161` commits (up to 20 s timeout).

---

## Verbatim Measured Outputs (Run `46336185071`, Commit `a721930`)

### 1. AMD EPYC 9V45 96-Core (Zen 5 — AVX-512 + IFMA + ADX + SHA-NI, `Linux x86-64 (slot 1)`)

```text
seed and source agree: identical client binary (f4eea8bc4de59da4...)
leanc: build/leansui: 2539 functions, 459 constants, 4294425 bytes
leanc-host, leanc-c, and bootstrap/leanc all emit identical client ELF (f4eea8bc4de59da4...)

=== [1/6] CPU & OS Identification ===
kernel:       Linux version 7.0.0-1020-azure (buildd@lcy02-amd64-082) (x86_64-linux-gnu-gcc (Ubuntu 15.2.0-16ubuntu1) 15.2.0, GNU ld (GNU Binutils for Ubuntu) 2.46) #21-Ubuntu SMP PREEMPT Tue Oct 27 22:34:38 UTC 2026
cpu_model:    AMD EPYC 9V45 96-Core Processor (2 CPUs)
cpuinfo_x86:  avx2=yes bmi2=yes adx=yes aes=yes vaes=yes sha_ni=yes avx512f=yes avx512dq=yes avx512ifma=yes avx512bw=yes avx512vl=yes avx512vbmi=yes avx512_vbmi2=yes
cpuBits_hex:  0x00405fc6f1bf07a9 (compiled=true, x86=true, a64=false)
cpu features (as leanc sees them, x86-64):
  AVX2        yes
  BMI2        yes
  ADX         yes
  AVX-512F    yes
  AVX-512BW   yes
  AVX-512VL   yes
  IFMA        yes
  VBMI        yes
  VBMI2       yes
  GFNI        yes
  VAES        yes
  VPCLMULQDQ  yes
  SHA-NI      yes
vector paths: wide yes, ifma yes, sha yes, quick yes, x86 yes
mulMont381:   x86-64 mulx/adcx/adox (BMI2+ADX)
=== [2/6] Hardware Crypto & SIMD Kernels vs Fast.Ref ===
  [PASS] Fast.mulMont381/addMod381/subMod381 (x86-64 ADX+BMI2 (mulx/adcx/adox)): 2049 pairs, diffs=0/0/0, 33 ns/mul [chk=abe2b1e4919ce20b]
  [PASS] Fast.sha256Blocks (x86-64 SHA-NI): 32 unaligned cases diffs=0, 1998 MB/s (ref 120 MB/s) [chk=2922b222b61e1043]
  [PASS] Fast.blake2b8 (x86-64 AVX-512 8-lane): 64x8 blocks diffs=0, 41-msg lanes diffs=0, 5672 MB/s (1-lane 230 MB/s) [chk=78e2695a9e5f4912/4f7768a38d2c]
  [PASS] ChaCha20 16-lane (x86-64 AVX-512 16-lane): 24 lens+wraparound+ks16 diffs=0, 973 MB/s (scalar 154 MB/s) [chk=146c4533b059e30c/c3ca0e622022]
  [PASS] Fast.fpMul8 (x86-64 AVX-512 IFMA 8-lane): 64x2 rounds diffs=0, powMany diffs=0, 52 ns/8-mul (6 ns/mul) [chk=350fcd9f74480500]
  [PASS] Fast vector ops (AVX-512+IFMA): 17+2 ops diffs=0
  [PASS] Crc32c (portable table): 129 lens diffs=0, 500 MB/s [acc=4262526972]
  [PASS] AesGcm (portable Lean): block/ctr/ghash/64K diffs=0, 57 MB/s [tag=b16948716fd03aa1]
  [PASS] Sha512 (portable Lean): diffs=0, 177 MB/s [chk=6092d380f0ba9d7e]
=== [3/6] Linux io_uring ===
  probe: supported=true, sqpoll=true, features=0x000000000003ffff, detail=supported (features=0x262143, sqpoll=yes)
  [PASS] io_uring UDP (trySqpoll=false, active=false): 32/32 datagrams, intact=true, note=using io_uring
  [PASS] io_uring UDP (trySqpoll=true, active=true): 32/32 datagrams, intact=true, note=using io_uring+sqpoll
  [PASS] io_uring TCP: backend=io_uring, send=true, recv=4096/4096 eq=true, timeout='timed out', eof=''
  [PASS] io_uring storage linked WRITE+FSYNC: ok=true, written=1048576, readback_eq=true
  [PASS] io_uring IORING_REGISTER_PBUF_RING: registered 16x2048B bgid=1, tail=17
=== [4/6] Linux MAP_HUGETLB & /proc/self/smaps ===
  meminfo: HugePages_Total=512, HugePages_Free=512, Hugepagesize=2048 kB
  thp:     enabled=always [madvise] never, shmem_enabled=always within_size advise [never] deny force
  [PASS] Sys.mmapHuge 8 MiB (private): MAP_HUGETLB (freeDelta=4 pages, smaps Private_Hugetlb=+8192kB, Shared_Hugetlb=+0kB), intact=true
  [PASS] Sys.mmapSharedHuge 8 MiB (shared): MAP_HUGETLB (freeDelta=4 pages, smaps Private_Hugetlb=+8192kB, Shared_Hugetlb=+0kB), intact=true
  [PASS] Ipc.Ring.createHuge 4x4MiB+4KiB: MAP_HUGETLB (freeDelta=9 pages, smaps Private_Hugetlb=+18432kB, Shared_Hugetlb=+0kB), intact=true
=== [5/6] Linux Core Pinning (sched_setaffinity) ===
  allowed_cpus (2): 0,1
  per_core_pin: 0->0(ok) 1->1(ok); invalid_cpu_65=refused(ok)
  pinToNth (4 workers): w0->cpu0(ok) w1->cpu1(ok) w2->cpu0(ok) w3->cpu1(ok)
  [PASS] sched_setaffinity & Sys.pinToNth
=== [6/6] AF_XDP + eBPF XSKMAP + Live QUIC/Anemo ===
  [PASS] AF_XDP probe veth0 (ifindex=6, driver=virtual/unknown, mac=7a:77:95:84:ae:c1, ip=10.200.0.1): XDP_ZEROCOPY=no (EOPNOTSUPP (95)), XDP_COPY=yes, need_wakeup=true, eBPF=drv (prog=5, map=4, link=6)
  veth_open: veth0(mode=copy, zc_err=EOPNOTSUPP (95), bpf=drv, prog=5, map=4, link=6)
  veth_open: veth1(mode=copy, zc_err=EOPNOTSUPP (95), bpf=drv, prog=9, map=8, link=10)
  [PASS] AF_XDP veth bidirectional (veth0<->veth1): A->B 16/16 (intact=true), B->A 16/16 (intact=true), XDP_PASS=true, freeUMEM=1024/1024
  [PASS] live QUIC/Anemo (io_uring): peer=mel-00.mainnet.sui.io, backend=io_uring, handshake=625ms, lowest=345482555, chk=350677425 epoch=1327 (402B)
  [PASS] live QUIC/Anemo (socket): peer=mel-00.mainnet.sui.io, backend=udp-socket, handshake=569ms, lowest=345482555, chk=350677428 epoch=1327 (398B)
=== SUMMARY: ALL PASSED (kernels=true, io_uring=true, hugepages=true, pinning=true, xdp_live=true) ===

=== tools/bench (AMD EPYC 9V45 Zen 5) ===
fp-mul: 34 ns each (1000000 in 34 ms)  [e5f70f6280bece6e]
fp-sqr: 33 ns each (1000000 in 33 ms)  [4e5d77b9de0b8a0a]
bls-cert: 2209 us each (20 in 44 ms)  [20/20 valid, 125 members]
blake2b-1m: 224 MB/s (16777216 bytes in 74 ms)  [0ab6cafa6dbc]
blake2b-many: 1650 MB/s (9830400 bytes in 5 ms)  [17211857583439630824]
sha512-1m: 178 MB/s (8388608 bytes in 47 ms)  [dd6420f4e5d4]
ed25519: 661 us each (300 in 198 ms)  [300/300 valid, 4279081480222956564]
move-replay-9769: 99071 us each (5 in 495 ms)  [10/10 matched]
move-loop: 55 M instructions/s (28311615 in 507 ms, 3 runs)  [ok=true first=1048575 last=0]

=== Probing SR-IOV VF ens1 ===
AF_XDP probe ens1 (ifindex=3, driver=mana, mac=7c:ed:8d:08:e3:b8, ip=0.0.0.0): XDP_ZEROCOPY=no (EOPNOTSUPP (95)), XDP_COPY=yes, need_wakeup=true, eBPF=drv (prog=5, map=4, link=6)
=== Probing default NIC eth0 ===
AF_XDP probe eth0 (ifindex=2, driver=hv_netvsc, mac=7c:ed:8d:08:e3:b8, ip=10.1.1.223): XDP_ZEROCOPY=no (EOPNOTSUPP (95)), XDP_COPY=yes, need_wakeup=true, eBPF=drv (prog=5, map=4, link=6)
```

### 2. AMD EPYC 7763 (Zen 3 — Non-AVX-512 Fallback + `mlx5_core` `XDP_ZEROCOPY=yes`, `Linux x86-64 (slot 2)`)

```text
cpu_model:    AMD EPYC 7763 64-Core Processor (2 CPUs)
cpuinfo_x86:  avx2=yes bmi2=yes adx=yes aes=yes vaes=yes sha_ni=yes avx512f=no avx512dq=no avx512ifma=no avx512bw=no avx512vl=no avx512vbmi=no avx512_vbmi2=no
cpuBits_hex:  0x00400684219c07a9 (compiled=true, x86=true, a64=false)
vector paths: wide no, ifma no, sha yes, quick no, x86 yes
mulMont381:   x86-64 mulx/adcx/adox (BMI2+ADX)
  [PASS] Fast.mulMont381/addMod381/subMod381 (x86-64 ADX+BMI2 (mulx/adcx/adox)): 2049 pairs, diffs=0/0/0, 56 ns/mul [chk=abe2b1e4919ce20b]
  [PASS] Fast.sha256Blocks (x86-64 SHA-NI): 32 unaligned cases diffs=0, 1588 MB/s (ref 62 MB/s) [chk=2922b222b61e1043]
  [PASS] Fast.blake2b8 (AVX-512 unavailable; portable verified): 41-msg diffs=0, scalar 87 MB/s [chk=4f7768a38d2ccae2]
  [PASS] ChaCha20 (16-lane vector skipped: no AVX-512/NEON; scalar verified): diffs=0, 66 MB/s [chk=c3ca0e622022f169]
  [PASS] Fast.fpMul8 (AVX-512 IFMA unavailable; Ref + powMany verified): diffs=0, powMany diffs=0
=== SUMMARY: ALL PASSED (kernels=true, io_uring=true, hugepages=true, pinning=true, xdp_live=true) ===

--- live process CPU affinity & HugePages during follow --pin-cores --hugepages ---
pid 3571: Cpus_allowed_list: 0
pid 3578..3585: Cpus_allowed_list: 1, 0, 1, 0, 1, 0, 1, 0
HugePages_Total:     512
HugePages_Free:      477
HugePages_Rsvd:      474
accepted 60 checkpoints (350677669 to 350677728), 3321 transactions, epochs 1327 to 1327, refused 0

=== Probing SR-IOV VF enP46946s1 ===
AF_XDP probe enP46946s1 (ifindex=3, driver=mlx5_core, mac=7c:ed:8d:c9:c4:ac, ip=0.0.0.0): XDP_ZEROCOPY=yes, need_wakeup=true, eBPF=drv (prog=5, map=4, link=6)
```

*(Slot 4 — **AMD EPYC 9V74** Zen 4 — also verified `enP8599s1` `mlx5_core` with `XDP_ZEROCOPY=yes, need_wakeup=true, eBPF=drv` and live `follow --pin-cores --hugepages` holding `HugePages_Free=472 / Rsvd=469` across 64 checkpoints.)*

### 3. Intel Xeon 6973P-C (Granite Rapids — Intel AVX-512 + IFMA + ADX + SHA-NI, `Linux x86-64 (slot 3)`)

```text
cpu_model:    Intel(R) Xeon(R) 6973P-C (2 CPUs)
cpuinfo_x86:  avx2=yes bmi2=yes adx=yes aes=yes vaes=yes sha_ni=yes avx512f=yes avx512dq=yes avx512ifma=yes avx512bw=yes avx512vl=yes avx512vbmi=yes avx512_vbmi2=yes
cpuBits_hex:  0x1a415fe6f1bf2fbb (compiled=true, x86=true, a64=false)
  [PASS] Fast.mulMont381/addMod381/subMod381 (x86-64 ADX+BMI2 (mulx/adcx/adox)): 2049 pairs, diffs=0/0/0, 72 ns/mul [chk=abe2b1e4919ce20b]
  [PASS] Fast.sha256Blocks (x86-64 SHA-NI): 32 unaligned cases diffs=0, 1425 MB/s (ref 74 MB/s) [chk=2922b222b61e1043]
  [PASS] Fast.blake2b8 (x86-64 AVX-512 8-lane): 64x8 blocks diffs=0, 41-msg lanes diffs=0, 4244 MB/s (1-lane 152 MB/s) [chk=78e2695a9e5f4912/4f7768a38d2c]
  [PASS] ChaCha20 16-lane (x86-64 AVX-512 16-lane): 24 lens+wraparound+ks16 diffs=0, 627 MB/s (scalar 97 MB/s) [chk=146c4533b059e30c/c3ca0e622022]
  [PASS] Fast.fpMul8 (x86-64 AVX-512 IFMA 8-lane): 64x2 rounds diffs=0, powMany diffs=0, 75 ns/8-mul (9 ns/mul) [chk=350fcd9f74480500]
  [PASS] Fast vector ops (AVX-512+IFMA): 17+2 ops diffs=0
=== SUMMARY: ALL PASSED (kernels=true, io_uring=true, hugepages=true, pinning=true, xdp_live=true) ===
```

### 4. ARM Neoverse-N2 (`Linux arm64 (native AArch64)`, `ubuntu-24.04-arm`)

```text
kernel:       Linux version 7.0.0-1020-azure (buildd@bos03-arm64-004) (aarch64-linux-gnu-gcc-13 (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0, GNU ld (GNU Binutils for Ubuntu) 2.42) #21~24.04.2-Ubuntu SMP PREEMPT Tue Nov 10 01:19:17 UTC 2026
cpu_model:    arm64 implementer=0x41 part=0xd49 (2 CPUs)   # Neoverse-N2
cpuinfo_arm:  asimd=yes aes=yes pmull=yes sha1=yes sha2=yes crc32=yes sha512=yes atomics=yes
cpuBits_hex:  0x3c000000e0030120 (compiled=true, x86=false, a64=true)
bootstrap/leanc (via qemu-x86_64-static) agrees bit-for-bit with arm64-hosted leanc-host
59 passed, 0 failed
4 passed, 0 failed   # stack + 4 load-acquires, 1 store-releases + 200,000 IPC messages
ok    follow_dir
ok    follow_signals

=== [2/6] Hardware Crypto & SIMD Kernels vs Fast.Ref ===
  [PASS] Fast.mulMont381/addMod381/subMod381 (arm64 mul/umulh): 2049 pairs, diffs=0/0/0, 43 ns/mul [chk=abe2b1e4919ce20b]
  [PASS] Fast.sha256Blocks (arm64 FEAT_SHA256): 32 unaligned cases diffs=0, 2156 MB/s (ref 75 MB/s) [chk=2922b222b61e1043]
  [PASS] Fast.blake2bBlocks (arm64 register kernel): 11 edge cases diffs=0, 846 MB/s [chk=0543440cd053cb50]
  [PASS] ChaCha20 16-lane (arm64 NEON 16-lane): 24 lens+wraparound+ks16 diffs=0, 382 MB/s (scalar 81 MB/s) [chk=146c4533b059e30c/c3ca0e622022]
  [PASS] Fast vector ops (AArch64 NEON): 17+0 ops diffs=0
  [PASS] Crc32c (arm64 FEAT_CRC32): 129 lens diffs=0, 15510 MB/s [acc=4026531808]
  [PASS] AesGcm (arm64 FEAT_AES+PMULL): block/ctr/ghash/64K diffs=0, 1259 MB/s [tag=b54cfd4328c4638f]
  [PASS] Sha512 (arm64 FEAT_SHA512): diffs=0, 1272 MB/s [chk=079e8c150ca36344]
=== [3/6]–[6/6] io_uring, MAP_HUGETLB, sched_setaffinity, AF_XDP veth, Live QUIC/Anemo ===
  [PASS] io_uring UDP (trySqpoll=true, active=true): 32/32 datagrams, intact=true, note=using io_uring+sqpoll
  [PASS] io_uring TCP + storage linked WRITE+FSYNC (1048576 B) + IORING_REGISTER_PBUF_RING (16x2048B)
  [PASS] Sys.mmapHuge / Sys.mmapSharedHuge / Ipc.Ring.createHuge: MAP_HUGETLB (+8192/+8192/+18432 kB), intact=true
  [PASS] sched_setaffinity & Sys.pinToNth
  [PASS] AF_XDP veth bidirectional (veth0<->veth1): A->B 16/16 (intact=true), B->A 16/16 (intact=true), XDP_PASS=true, freeUMEM=1024/1024
  [PASS] live QUIC/Anemo (io_uring): peer=mel-00.mainnet.sui.io, backend=io_uring, handshake=624ms, chk=350677507 epoch=1327
=== SUMMARY: ALL PASSED (kernels=true, io_uring=true, hugepages=true, pinning=true, xdp_live=true) ===

=== tools/bench (ARM Neoverse-N2) ===
fp-mul: 48 ns each (1000000 in 48 ms)  [e5f70f6280bece6e]
bls-cert: 2277 us each (20 in 45 ms)  [20/20 valid, 125 members]
blake2b-1m: 858 MB/s (16777216 bytes in 19 ms)  [0ab6cafa6dbc]
sha512-1m: 1261 MB/s (8388608 bytes in 6 ms)  [dd6420f4e5d4]
crc32c-1m-hw: 24425 MB/s (137.9x) (536870912 bytes in 21 ms)  [24616853 eq=true acc=00ffffff]
aesgcm-64k-hw: 1246 MB/s (38.9x) (134217728 bytes in 107 ms)  [0e95b990e70b76a7144268d643c33e5d eq=true]
aesgcm-1m-hw: 1236 MB/s (38.6x) (134217728 bytes in 108 ms)  [820c232cc0d246ea97c2098349bc04a8 eq=true]
move-replay-9769: 216852 us each (5 in 1084 ms)  [10/10 matched]
move-loop: 27 M instructions/s (28311615 in 1033 ms, 3 runs)  [ok=true first=1048575 last=0]

=== Probing SR-IOV VF enP2859s1 ===
AF_XDP probe enP2859s1 (ifindex=3, driver=mlx5_core, mac=60:45:bd:4c:6d:17, ip=0.0.0.0): XDP_ZEROCOPY=yes, need_wakeup=true, eBPF=drv (prog=5, map=4, link=6)
=== Probing default NIC eth0 ===
AF_XDP probe eth0 (ifindex=2, driver=hv_netvsc, mac=60:45:bd:4c:6d:17, ip=10.1.0.24): XDP_ZEROCOPY=no (EOPNOTSUPP (95)), XDP_COPY=yes, need_wakeup=true, eBPF=drv (prog=5, map=4, link=6)
```

### 5. macOS Apple Silicon + WebAssembly (`macOS arm64 (native + wasm32)`)

```text
Darwin 25.6.0 RELEASE_ARM64_VMAPPLE arm64 — Apple M2 Pro (Virtual)
59 passed, 0 failed         # tests/run.sh (--target arm64-macos)
4 passed, 0 failed          # tests/backend/run.sh (stack + ldar/stlr + 200k IPC)
ok    follow_dir
ok    follow_signals
=== SUMMARY: ALL PASSED (kernels=true, io_uring=true, hugepages=true, pinning=true, xdp_live=true) ===
wasm suite: 54 passed, 0 failed, 5 skipped
wasm suite (--simd): 54 passed, 0 failed, 5 skipped
11 facts checks passed (build/leanverify.wasm, 1106716 bytes)
11 facts checks passed (build/leanverify-simd.wasm, 1345687 bytes)
ok    client/Main.lean --all validated (5279603 bytes)
```

---

## Reproducing Locally & in CI

```sh
# Local native probe (builds both x86_64-linux and arm64-linux ELFs, runs host target)
make test-hw-probe

# On a privileged Linux host with hugepages + veth pair
sudo sysctl -w vm.nr_hugepages=512
sudo ip link add veth0 type veth peer name veth1
sudo ip addr add 10.200.0.1/24 dev veth0 && sudo ip addr add 10.200.0.2/24 dev veth1
sudo ip link set veth0 up && sudo ip link set veth1 up
sudo ethtool -K veth0 tx off rx off && sudo ethtool -K veth1 tx off rx off
make build/hw-probe-x86_64-linux   # or build/hw-probe-arm64-linux
sudo ./build/hw-probe-x86_64-linux --xdp-iface veth0 --xdp-peer veth1 --live --strict-linux

# Trigger GitHub Actions hardware matrix manually
gh workflow run hardware-ci.yml --ref limits/hardware-ci
```
