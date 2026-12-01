<p align="center">
  <img src="assets/banner.png" alt="Lean Sui — Sui stack written in Lean 4" width="100%">
</p>

> **Experimental & unaudited.** Do not use with real validator keys or custody funds. Every Lean module is backed by kernel-checked proofs, but the custom compiler (`leanc`) and SIMD backends sit outside the Lean kernel (see [Trust Boundary](#trust-boundary--formal-verification)).

**`leansui` is a Sui node, Move VM, Mysticeti consensus / localnet validator stack, and browser WebAssembly light verifier written in Lean 4 — ported from [Deepwave](https://github.com/tidedata/deepwave) (Zig) with zero runtime dependencies.**

The goal is a Sui client you can inspect and prove properties about, that also uses cryptographic proofs to verify every byte it receives from the network without trusting any RPC or peer:

- **Trust the client (Lean source):** All **168 / 168** modules across `rt/`, `lib/`, and `client/` are backed by kernel-checked Lean 4.36.0 proofs — **72 proof files**, **100,489 proof LOC**, **4,622 theorems & lemmas** (`3,013` public), **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**, audited at `trustLevel := 0`.
- **Trust the data:** `leansui follow` and `leansui checkpoint` run in **verify mode** — walking the BLS12-381 validator committee chain from genesis and checking every checkpoint certificate, chain link, contents/tx/effects/events digest, output object, and **every user signature** (Ed25519 ZIP-215, secp256k1, secp256r1, MultiSig, zkLogin, Passkey, with verified `0x7` JWK and `0xa` `AddressAliases` bootstrap) without trusting the RPC or archive.
- **Standalone native & WASM binaries:** Compiled directly to static `x86-64` / `arm64` Linux ELF (`~5 MB`, zero libc), Apple Silicon Mach-O (`~7.0 MB`), and browser `wasm32` (`~1.1 MB`, 3 host imports: `exit`, `write_stdout`, `write_stderr`) by our standalone 380 KB compiler in `leanc/` *(not to be confused with the `leanc` C-compiler wrapper shipped with the official Lean toolchain)*. Building requires only `cc` to bootstrap `leanc`; running the formal proof audit requires Lean 4.36.0 and Python 3.

---

## Quick Start

```sh
make build/leansui-arm64          # macOS Apple Silicon (~7.0 MB Mach-O); use `make` on Linux x86-64 (~5 MB static ELF)
./build/leansui-arm64 checkpoint  # walk genesis -> current epoch via BLS certs & verify latest live mainnet checkpoint
./build/leansui-arm64 follow      # follow live Sui mainnet in verify mode with terminal dashboard
```

<details>
<summary>All CLI commands, Linux cross-compilation, WASM builds & test targets</summary>

```sh
# Mainnet verification, P2P, Move VM replay, store & RPC server
./build/leansui-arm64 bundle                                  # verify genesis -> epoch 1323 committee bundle (1,325 certs)
./build/leansui-arm64 p2p --peers --contents --verify         # live QUIC v1 / Anemo P2P + BLS verification
./build/leansui-arm64 verify-object 0x9ca5cd4b906a533ede9945dc5c3c3f1f2212b8d7dc9eabe9dd6a7c6e2e811e41
./build/leansui-arm64 replay tests/fixtures/chk/342451158.chk --workers 4   # re-execute checkpoint txs via Move VM
./build/leansui-arm64 serve --store /tmp/sui-store            # JSON-RPC + gRPC v2 (HTTP/1.1, h2c, gRPC-Web)

# Standalone localnet, simulator & tool commands
./build/leansui-arm64 consensus --validators 4 --rounds 10 --byzantine      # Mysticeti DAG Byzantine simulator
./build/leansui-arm64 validator                               # 4-validator in-process localnet (PoP, DKG, beacon, BLS certs)
./build/leansui-arm64 config --config-path fullnode.yaml      # sui-node fullnode.yaml parser & validator
./build/leansui-arm64 dst --cycles 100                        # deterministic 6-fault storage crash simulator
./build/leansui-arm64 gpu --mode auto                         # GPU calibration & Metal MSL / CUDA PTX emitters
./build/leansui-arm64 shadow                                  # RPC shadow-diff & cutover gate harness

# Linux (native or cross-compiled from macOS)
make                          # static x86-64 Linux ELF (~5 MB), zero libc / dynamic linker
make test-x86-linux           # freestanding compiler + full Lean test suite
./build/leanc-host --target arm64-linux -I rt -I lib -I client -o build/leansui-arm64-linux client/Main.lean

# WebAssembly (wasm32 & SIMD128)
make build/leanverify.wasm        # 3-import browser object/checkpoint verifier (~1.1 MB)
make build/leanverify-simd.wasm   # browser verifier with SIMD128 kernels
make build/leansui-simd.wasm      # full CLI with on-demand host I/O & worker threads
make test-wasm COMPARE_ARM64=1    # 72 scalar + 72 SIMD128 tests matched bit-for-bit against arm64

# Verification & test suites
make test-arm64                   # 72 Lean tests + 4 backend stack/atomic-ring checks
make test-follow-arm64            # offline follower, failover, signals, metrics
make test-rpc                     # JSON-RPC + gRPC v2 (HTTP/2 h2c + gRPC-Web + streaming)
make verify-proofs                # Lean 4.36.0 lake build (485 jobs) + trustLevel=0 axiom audit (168/168 modules)
```

</details>

---

## Trust Boundary & Formal Verification

**What "every module backed by proofs" means:** All **168 / 168** `.lean` modules under `rt/`, `lib/`, and `client/` are imported by at least one proof module in `proofs/Proofs/` (or `lib/Sui/Facts*Proof.lean`) with machine-checked invariants, soundness, safety, or round-trip theorems verified by Lean 4.36.0 at `trustLevel := 0`. Coverage does **not** mean full functional equivalence to `sui-node` or a verified compiler.

**Explicit Trusted Computing Base (TCB):**
1. **Lean 4.36.0 kernel:** Checks the portable Lean source definitions (`Fast.Ref.*`) using only standard axioms `{propext, Classical.choice, Quot.sound}`.
2. **`leanc` (`leanc/*.c`) and SIMD/hardware kernels are NOT formally verified:** `leanc` compiles a strict first-order/functional subset of Lean 4 directly to x86-64, AArch64, and wasm32 machine code and emits native SIMD/crypto intrinsics. Bit-for-bit agreement between `leanc` + SIMD paths and the verified portable Lean definitions is checked empirically via `make oracle-only`, `make test-wasm COMPARE_ARM64=1`, `tests/hw_crypto.lean`, `tools/x86emu`, physical hardware CI ([docs/HARDWARE.md](docs/HARDWARE.md)), and the 22.5M+ conformance corpus ([docs/CONFORMANCE.md](docs/CONFORMANCE.md)).
3. **51 legacy `partial def` helpers:** 51 recursive parsing/graph-walking helpers in `lib/` are `partial` (opaque to kernel unfolding); the newer Mysticeti, validator, reclaim/LSM/DST, TLS server, quorum driver, HTTP/3, `zui/1`, HA, and GPU/shadow modules are total.
4. **OS, hardware & cryptography:** Kernel syscalls, `AF_XDP`/`io_uring`, disk persistence, and standard cryptographic hardness assumptions remain outside the Lean logic.

Full proof matrix and TCB details: [docs/FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md).

| Proof Suite | Files | Modules | Public Theorems | Total Theorems | Proof LOC |
| --- | ---: | ---: | ---: | ---: | ---: |
| `proofs/Proofs/Zui/` *(Mysticeti, Validator, Store/LSM/Reclaim/DST, TLS/Display, QuorumDriver, HTTP/3 + `zui/1`, HA, GPU/Shadow)* | 8 | 26 | 548 | 846 | 19,889 |
| `proofs/Proofs/CryptoCurve/` *(BLS12-381, BN254, Groth16, Ed25519, X25519, secp256k1, P-256/384, ECDSA, Passkey, zkLogin)* | 13 | 21 | 550 | 943 | 13,306 |
| `proofs/Proofs/Move/` *(Gas, Value, Format, Loader, ObjectRuntime, VM Semantics & Arithmetic, Natives)* | 8 | 10 | 467 | 630 | 10,158 |
| `proofs/Proofs/SuiVerify/` *(Quorum, Committee, Checkpoint, Follow, ObjectVerify, Bootstrap, UserSig, Facts)* | 7 | 19 | 249 | 358 | 9,613 |
| `proofs/Proofs/SuiExec/` *(ExecGas, PTB, SystemTx, Parallel DAG, History, Store, Snapshot, RPC)* | 5 | 10 | 244 | 367 | 8,563 |
| `proofs/Proofs/Client/` *(CLI, Tiles, Follower, Replay, Runners, WASM ABI)* | 6 | 22 | 243 | 307 | 5,595 |
| `proofs/Proofs/CryptoSym/` *(SHA-2, BLAKE2b/3, Keccak, HMAC, ChaCha20-Poly1305, AES-GCM, CRC-32C, RSA, Poseidon, ECMH)* | 5 | 14 | 224 | 415 | 13,417 |
| `proofs/Proofs/EncodingCore/` *(Hex, Base58/64, BCS, Protobuf, JSON/JWT, Snappy, Zstd, Core, Runtime)* | 7 | 23 | 208 | 363 | 10,152 |
| `proofs/Proofs/Net/` *(X.509, TLS 1.3, HTTP/2, gRPC-Web, QUIC, Anemo, IP/DNS/Packet, eBPF, io_uring, AF_XDP)* | 6 | 18 | 176 | 289 | 7,756 |
| `lib/Sui/Facts*Proof.lean` + `Prelude.lean` | 7 | 5 | 104 | 104 | 2,040 |
| **Total** | **72** | **168 / 168** | **3,013** | **4,622** | **100,489** |

---

## What Runs Live Today vs. Standalone Modules

### Live Mainnet Commands (`follow`, `checkpoint`, `bundle`, `p2p`, `replay`, `verify-object`, `serve`)
- **Trustless Mainnet Follower (`follow`, `checkpoint`, `bundle`, `p2p`):** Multi-process **tiles** (isolated OS processes connected by lock-free futex shared-memory rings, optional `--pin-cores` and 2 MiB `--hugepages`) verify every checkpoint from genesis over HTTPS or QUIC v1 / Anemo P2P in **verify mode** (BLS certs, chain link, digests, output objects, and all user signatures; does not re-execute transactions during live `follow`).
- **Move VM & Replay (`replay`):** Move binary format v1–v7, mainnet protocol configs **v1–v142** (live on mainnet as of epoch 1328, 2026-12-01) plus upcoming **v143–v144** (`Sui 1.85.1`, `execution_version = 5`), 98 natives, `SuiGasMeter`, `ObjectRuntime`, `FundsWithdrawal`, address-balance gas, and parallel object-dependency wave scheduling (proven equivalent to sequential execution via `parallel_wave_equiv_sequential`). Replays checkpoints offline via `leansui replay`.
- **Persistent Store & Snapshots (`--store`, `object`, `snapshot`):** Append-only CRC-32C store with zero-copy `mmap` reads, `io_uring` linked `WRITE + FSYNC`, torn-tail recovery, live Ristretto255 ECMH `GlobalStateHasher` (v1/v2/v3), and formal snapshot restore/verification.
- **RPC Server (`serve`):** Single TCP listener over HTTP/1.1, HTTP/2 (`h2c`), and gRPC-Web serving a **subset** of Sui's RPC surface from `--store` (with live `SubscribeCheckpoints` streaming and `/health`):
  - **15 JSON-RPC methods:** `sui_getChainIdentifier`, `sui_getLatestCheckpointSequenceNumber`, `sui_getTotalTransactionNumbers`, `sui_getCheckpoint`, `sui_getCheckpoints`, `sui_getObject`, `sui_multiGetObjects`, `sui_getTransactionBlock`, `suix_getReferenceGasPrice`, `suix_getBalance`, `suix_getAllBalances`, `suix_getCoins`, `suix_getOwnedObjects`, `sui_dryRunTransactionBlock`, `rpc.discover`.
  - **13 `sui.rpc.v2.*` gRPC methods:** `LedgerService` (`GetServiceInfo`, `GetObject`, `BatchGetObjects`, `GetTransaction`, `BatchGetTransactions`, `GetCheckpoint`, `GetEpoch`), `StateService` (`GetBalance`, `ListBalances`, `ListOwnedObjects`, `GetCoinInfo`, `ListDynamicFields`), `SubscriptionService` (`SubscribeCheckpoints`), plus `TransactionExecutionService` (`SimulateTransaction`).
- **Light Object Verifier & Browser WASM (`verify-object`, `leanverify.wasm`):** Verifies individual Sui objects (~5–10 KB proofs) in browsers and Web Workers; also exports optional **Facts** ops (20–31: DeepBook quoting, vault accounting, effects & Move package inspection) used by WalrusOS ([docs/OBJECT-VERIFY.md](docs/OBJECT-VERIFY.md), [docs/FACTS.md](docs/FACTS.md), [docs/WASM.md](docs/WASM.md)).

### Standalone Subcommands & Proven Library Modules (Not Yet Wired Into One Unified Daemon)
- **Mysticeti Consensus & 4-Validator Localnet (`consensus`, `validator`):** Round-indexed DAG, `ThresholdClock`, `BlockManager`, `LeaderSchedule`, Universal Committer (with kernel-checked `mysticeti_direct_commit_and_direct_skip_impossible`), `Linearizer`, `CommitFinalizer`, BLS PoP, Feldman VSS + ECIES DKG/randomness beacon, and `ObjectLockTable` (`lock_equivocation_impossible`). Runs as an in-process 4-validator localnet and Byzantine simulator — **not** a mainnet staking validator.
- **Networking, Storage & HA Modules (`config`, `dst`, `gpu`, `shadow`, `lib/Net/*`, `lib/Sui/*`):**
  - Pure-Lean TLS 1.3 client & server (X.509 chain, validity window, CA/pathLen, and SAN wildcard checks; **no CRL/OCSP revocation**), HTTP/3 + QPACK + WebTransport, and Linux `AF_XDP` zero-copy + eBPF64 / `io_uring` transports.
  - Deepwave's raw-BCS proof-carrying **`zui/1`** wire protocol (`NativeProto`: `AgentPass` Ed25519 capability tokens + credit-based backpressure subscriptions), `fullnode.yaml` parser, Display v1/v2, SuiNS, gRPC Reflection, `QuorumDriver`, `DevInspect`, compressed store segments + live reclaim + LSM/history indexes + 6-fault `StoreDst`, `SourceRacer`, `EdgeProxy`, `Standby` (lease mutual exclusion & monotonic fencing tokens proven against a serialized `LeaseStore` at a given timestamp `nowMs`), `GpuEngine` (Metal MSL / CUDA PTX emitters), and `ShadowDiff`.

---

## Conformance & Benchmarks

### Conformance (22.5M+ Checks Against Mysten's Reference Crates)
Validated against **Deepwave's 34 GB conformance corpus** — truth files generated directly by Mysten's Rust crates (`sui-types` 1.83.1–1.85.1, `fastcrypto`, `bcs`), not by Deepwave's Zig code. Reproduce locally against `$SUI_CORPUS` with `sh tools/conformance/run-corpus.sh ./conformance $SUI_CORPUS out 16`. Highlights ([docs/CONFORMANCE.md](docs/CONFORMANCE.md)):
- **0 accept/reject disagreements** across `bls-cert` (309,910), `checkpoint-verify` (1,706,674), `committee` (2,639), checkpoint truth lines/digests (14,959,683), `usersig` incl. zkLogin/Groth16/Poseidon (3,546,154), `ecmh` (7,476), `exec-state-hash` (38,701), `store-replay` (1,572,051 live objects), `move-binary` (69,379), `protocol-config` v1–v142 (59,868), `move-vm-gas` (10,323; 180M+ instructions), and `natives` (29,500 mainnet vectors across 98 natives).
- `exec-replay`: **100.00%** (1,604/1,604) on modern `pv >= 104` sample; **99.60%** (2,979/2,991, 12 diffs: 10 × 1-gas rounding, 1 legacy `pv = 27`, 1 epoch-1304 deny snapshot) across all-class PV 4–141 sample.

### End-to-End Workloads ([docs/LIVE.md](docs/LIVE.md))

| Workload | Hardware | Measured Result |
| --- | --- | --- |
| Genesis bundle walk (1,325 certs, epochs 0–1323 as of 2026-11-27, 8 walkers) | Apple M6 (12c) | **257 ms** wall (**194 µs/cert**) |
| Live mainnet follow (verify mode incl. user sigs; 3 × 30 min runs, ~7,450 chk each) | Apple M6 (12c) | **0 failures**, **720 ms p50** tip lag, **0.17 cores**, **42 MB supervisor RSS** (**169–192 MB** summed across 10 tile processes incl. shared rings); **41 ms CPU/chk** *(scheduled on macOS E-cores when idle at tip)* |
| Live mainnet catch-up (20,001 chk, 741,213 txs, 534,806 user sigs, 8 fetch × 4 verify) | Apple M6 (12c) | **55.8 chk/s** (2,068 tx/s, bucket TTFB-bound), **12.1 ms CPU/chk** |
| Offline archive catch-up (10,000 chk, 184,450 user sigs) | Apple M5 Pro (18c) | **822 chk/s** (21,980 tx/s), **9.9 ms CPU/chk**, **42.6 MB max RSS** |
| Store replay (38,701 chks: 5.11M puts, 1.57M live) | Apple M5 Pro (18c) | **1.99 s** user (**6.6 s** wall) |
| Move VM interpreter loop / zero-copy `mmap` object reads | Apple M5 Pro / M6 | **187–230 MIPS** / **5.66M reads/s** |
| Parallel formal snapshot restore (**16-part test fixture**, 8 workers — not a full mainnet snapshot) | Apple M5 Pro (18c) | **28.7 ms** (**6.74×** scaling) |

*For context against Deepwave (Zig) and `sui-node` numbers, see the comparison table in [docs/LIVE.md](docs/LIVE.md#deepwaves-numbers-for-comparison).*

### Physical Linux, macOS & WASM Kernel Numbers ([docs/HARDWARE.md](docs/HARDWARE.md), [docs/WASM.md](docs/WASM.md))

| Kernel / Subsystem | Measured Hardware & Runtime | Result (`diffs = 0` vs `Fast.Ref.*`) |
| --- | --- | --- |
| BLS12-381 `Fp` Montgomery mul (1-lane / **8-lane batched** IFMA) | AMD EPYC 9V45 Zen 5 (Linux 7.0) | **33 ns/mul** (ADX 1-lane) / **6 ns/mul** (AVX-512 IFMA 8-lane batched) |
| BLS12-381 `Fp` Montgomery mul (1-lane) | Apple M2 Pro / ARM Neoverse-N2 | **28 ns/mul** / **43 ns/mul** (`mul/umulh`) |
| BLAKE2b-256 (**8-lane batched** AVX-512 vs 1-lane) | AMD EPYC 9V45 Zen 5 (Linux 7.0) | **5,672 MB/s** (8-lane batched) vs **224 MB/s** (1-lane) |
| SHA-256 (SHA-NI / `FEAT_SHA256`) | AMD Zen 5 / ARM Neoverse-N2 / Apple M2 Pro | **1,998 MB/s** / **2,156 MB/s** / **2,522 MB/s** |
| CRC-32C (`FEAT_CRC32`) / AES-128-GCM (`FEAT_AES+PMULL`) / SHA-512 (`FEAT_SHA512`) | ARM Neoverse-N2 (Linux arm64) | **24,425 MB/s** / **1,259 MB/s** / **1,272 MB/s** |
| ChaCha20 (**4-lane batched** WASM SIMD128 vs scalar WASM) | Apple Silicon, Node v26.13.1 (`wasm32`) | **2,236 MB/s** (`--simd`) vs **958 MB/s** (scalar; **2.33×**) |
| Linux `AF_XDP` zero-copy + eBPF64, `io_uring`, `MAP_HUGETLB` (2 MiB), `sched_setaffinity` | AMD Zen 4/3 & ARM Neoverse-N2 (`mlx5_core` VF, Linux 7.0) | **PASS** (`XDP_ZEROCOPY=yes, drv`, `io_uring` UDP/SQPOLL/TCP/fsync/pbuf, live `follow --hugepages --pin-cores`) |

---

## Repository Layout

| Path | Contents |
| --- | --- |
| `leanc/` | Standalone 380 KB Lean-to-machine-code compiler (`x86-64`, `arm64`, `wasm32` + `SIMD128`) |
| `rt/` | Freestanding runtime (`Rt`, `Darwin`, `DarwinX64`, `LinuxArm`, `Wasm`) |
| `lib/Crypto/` | BLS12-381, BN254, Groth16, Ed25519 ZIP-215, Ristretto255/ECMH, secp256k1, P-256/384, RSA, Poseidon, SHA-2/3, BLAKE2b/3, AEAD, zkLogin, Passkey, `GpuEngine` |
| `lib/Encoding/` | BCS, Protobuf, Zstandard, Snappy, Hex, Base58, Base64/JWT, JSON |
| `lib/Move/` | Move v1–v7 loader, `SuiGasMeter`, arena values, `ObjectRuntime`, 98 natives, bytecode VM |
| `lib/Net/` | TLS 1.3 client & server, X.509/RootCAs, HTTP/1.1, HTTP/2, HTTP/3 + QPACK + WebTransport, QUIC v1, Anemo, eBPF64, `AF_XDP`, `io_uring` |
| `lib/Sui/` | Mysticeti consensus, localnet validator, verification, Move/PTB/parallel DAG execution, store/LSM/history/snapshots/DST, RPC/Display/Reflection/QuorumDriver/DevInspect, `zui/1`, HA/ShadowDiff, Facts |
| `client/` | `leansui` CLI, tile follower pipeline, dashboard, `VerifyWasm` & `FactsWasm` |
| `proofs/` | 66 kernel-checked Lean 4 proof modules (72 total incl. `lib/Sui/Facts*Proof.lean`) covering 168/168 modules |
| `tests/` | 72 Lean test suites (`arm64`, `x86-64`, `wasm32`, `wasm32-SIMD128`), RPC, TLS, backend & follower tests |
| `tools/` | `verify_proofs.py` & `audit_axioms.lean` kernel audit gate, conformance runner, `x86emu`, benchmarks, `hw-probe` |
| `docs/` | [FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md), [HARDWARE.md](docs/HARDWARE.md), [CONFORMANCE.md](docs/CONFORMANCE.md), [LIVE.md](docs/LIVE.md), [WASM.md](docs/WASM.md), [OBJECT-VERIFY.md](docs/OBJECT-VERIFY.md), [FACTS.md](docs/FACTS.md) |

---

## License

MIT — see [LICENSE](LICENSE).
