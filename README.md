<p align="center">
  <img src="assets/banner.png" alt="Lean Sui — Sui stack written in Lean 4" width="100%">
</p>

**A standalone, zero-dependency, 100% formally verified Sui mainnet node, Move VM, Mysticeti DAG consensus engine, validator runtime, and WebAssembly light verifier — written entirely in pure Lean 4.**

Compiled directly to static machine code (x86-64/arm64 Linux ELF, Apple Silicon Mach-O) and WebAssembly (`wasm32` + `SIMD128`) by `leanc` — a 380 KB freestanding compiler with **no LLVM, no Rust, no Zig, no RocksDB, no libc, and no vendored C libraries**. One pure-Lean source tree serves native servers, Apple Silicon, and browsers.

---

## Highlights

- **100% Formal Verification:** All **168 / 168 production Lean modules** verified by the official Lean 4.36.0 kernel — **72 proof files**, **100,489 LOC of proofs**, **4,622 theorems & lemmas** (`3,013` public, `6,419` kernel entries), **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**, audited at `trustLevel := 0`.
- **Single ~7.3 MB Native Binary / ~1.1 MB Browser WASM:** Zero external runtime dependencies; `build/leanverify.wasm` imports only 3 host functions (`exit`, `write_stdout`, `write_stderr`).
- **42 MB Live Follower Footprint:** Follows Sui mainnet live at **0.17 cores**, **42 MB supervisor RSS**, and **720 ms p50 tip lag** with full BLS12-381 quorum + user signature verification.
- **22.5M+ Conformance Checks:** Validated byte-for-byte against Mysten's Sui truth corpus (`sui-types` **1.85.1**, `fastcrypto`, `bcs`) across protocol versions **1 – 144** (`execution_version = 5`).
- **Native Hardware Crypto & Kernel Bypass:** Pure-Lean runtime-dispatched **AVX-512 / IFMA / ADX / SHA-NI**, **Apple Silicon / Neoverse-N2 `FEAT_AES` + `FEAT_PMULL` + `FEAT_SHA512` + `FEAT_CRC32` + NEON**, **Wasm SIMD128**, **Linux `AF_XDP` zero-copy + pure-Lean eBPF64**, and **`io_uring`**.

---

## Full-Stack Capabilities

### 1. Mysticeti DAG Consensus & Validator Node
- **Mysticeti DAG Engine (`lib/Sui/Consensus*.lean`):** Round-indexed DAG, `ThresholdClock`, `BlockManager` out-of-order suspension/unsuspension, reputation-weighted `LeaderSchedule`, Universal Committer (direct commit, direct skip, indirect decision), causal `Linearizer`, and `CommitFinalizer` — backed by a kernel-checked **Mysticeti Direct-Decision Safety Theorem** (`mysticeti_direct_commit_and_direct_skip_impossible`).
- **Validator Runtime (`lib/Sui/Validator*.lean`):** Intent-scoped BLS12-381 & Ed25519 keys with Proof of Possession, Feldman VSS + ECIES (`X25519 + HKDF-SHA256 + ChaCha20-Poly1305`) threshold Randomness DKG & 32-byte beacon, equivocation-free `ObjectLockTable` (`lock_equivocation_impossible`), JWK quorum aggregator, `CheckpointBuilder`, epoch reconfiguration, and an in-process 4-validator localnet verified directly by `Sui.verifyCheckpointBls`.

### 2. Full Node, Move VM & Parallel Execution DAG
- **Trustless Follower (`follow`, `checkpoint`, `bundle`):** Genesis-anchored BLS12-381 committee chain (`data/epochs/mainnet.epochs`), isolated OS tile processes over lock-free futex shared-memory rings, optional core pinning (`--pin-cores`) and 2 MiB HugePages (`--hugepages`), verified mid-epoch `0x7` JWK & `0xa` `AddressAliases` bootstrap, and full user signature verification (Ed25519 ZIP-215, secp256k1, secp256r1, MultiSig, zkLogin Poseidon + BN254 Groth16, Passkey).
- **Move VM & PTB Engine (`lib/Move/*`, `lib/Sui/Exec*.lean`):** Move binary format v1–v7, Mainnet protocol config **v1–v144** (`execution_version = 5`, `package_publish_charge`, quadratic `charge_type_layout`, strict COSE_Sign1/Nitro CBOR header validation, `5 MB` loaded-child-value cap, `FrozenAddress` / `FreezeListCreate` / `TransactionExpired`), arena-backed interpreter (**187–230 MIPS**), 98 stdlib/crypto/Nitro/validator natives, exact `SuiGasMeter`, `ObjectRuntime`, `FundsWithdrawal` & address-balance gas, object-dependency wave scheduler + multi-process parallel execution DAG (proven equivalent to sequential execution via `parallel_wave_equiv_sequential`), and verified on-demand historical package/child fetching.

### 3. Storage, Secondary Indexing, Snapshots & Crash Simulator
- **Persistent Store & Compressed Segments (`Store`, `StoreChunk`):** Append-only CRC-32C logs with zero-copy `mmap` reads (**5.66M reads/s**), `io_uring` linked `WRITE + FSYNC`, torn-tail crash recovery, live Ristretto255 ECMH `GlobalStateHasher` (v1/v2/v3), Raw/Snappy/Zstd chunked segments with LRU cache, watermark-safe `--age-out` retention pruning, and crash-safe **live segment reclaim** (double-buffered ping-pong `.rlc` marks, cleaner protection for active/resuming epochs, and immediate RCU frame reclamation).
- **LSM `StateService` & History Indexes (`LsmIndex`, `HistoryIndex`):** Sorted memtable/SSTable compaction with zero-false-negative Bloom filters (`objectsByOwner`, `objectsByType`, `coinBalances`, `dynamicFields`) plus multi-dimensional historical tx/event indexing (`sender`, `inputObject`, `changedObject`, `moveCall`, `eventType`, `checkpoint`).
- **Formal Snapshots & Crash DST (`Snapshot`, `SnapshotWrite`, `StoreDst`):** Multi-worker parallel Mysten formal snapshot restore & writer verified against end-of-epoch `ECMHLiveObjectSetDigest`, plus a deterministic 6-fault crash-recovery simulator (`torn`, `lost`, `reordered`, `bitFlip`, `crashBefore/AfterFsync`).

### 4. Networking, RPC, TLS 1.3, HTTP/3 & `zui/1` Native Protocol
- **Transport & Kernel Bypass (`lib/Net/*`):** Pure-Lean RFC 8446 TLS 1.3 client & server (full RFC 5280/6125 X.509 validation, `h2`/`http/1.1`/`zui/1`/`h3` ALPN, Ed25519 & P-256 `CertificateVerify`), RFC 9000/9001/9002 QUIC v1, Anemo P2P Discovery & StateSync, RFC 9114 HTTP/3 + RFC 9204 QPACK + WebTransport, and tiered **Linux `AF_XDP` zero-copy + pure-Lean eBPF64 -> `io_uring` -> POSIX/kqueue** packet I/O.
- **Sui RPC & `zui/1` Serving (`RpcServer`, `RpcDisplay`, `RpcReflection`, `QuorumDriver`, `RpcExec`, `NativeProto`):** HTTP/1.1 + HTTP/2 + gRPC-Web server (`15` JSON-RPC + `13` `sui.rpc.v2.*` methods + `/health?threshold_seconds=&max_history_lag_seconds=`), drop-in `fullnode.yaml` config parser (`rpc.http-address` precedence over `json-rpc-address`), Move Object Display v1/v2, SuiNS resolver, `SignatureVerificationService`, gRPC Reflection v1/v1alpha, `ExecuteTransaction` validator Quorum Driver (Deny List v2 + Congestion Control), `SimulateTransaction` with auto gas-coin selection, explicit `SharedObjectMutability` + `TransferObjects` mutability resolution & `DevInspectTransactionBlock`, and the raw-BCS proof-carrying `zui/1` protocol (`AgentPass` Ed25519 capability auth + credit-based backpressure subscriptions).

### 5. High-Availability Ops, GPU Engine & Browser WASM
- **Production Ops (`SourceRacer`, `EdgeProxy`, `Standby`, `GpuEngine`, `ShadowDiff`):** Simultaneous 4-way checkpoint racing (`bucket`, `S3`, `gRPC`, `P2P`), Edge reverse proxy with read coalescing & backup fallback, split-brain-free Hot-Standby lease failover (`lease_mutual_exclusion` + strict fencing tokens), Metal MSL & CUDA PTX batch crypto emitters with CPU cross-check auto-demotion, and live `ShadowDiff` RPC parity + cutover gate.
- **Browser & Worker Verifier (`build/leanverify.wasm`):** Light-mode object inclusion proofs (~5–10 KB per object) and formally verified WalrusOS Facts ABI (ops 20–31: DeepBook quoting, vault accounting, effects & package inspection) running directly in browsers and workers.

---

## Formal Verification

Every production module across `rt/`, `lib/`, and `client/` is formally verified by the official Lean 4.36.0 kernel — no `sorry`, no custom axioms, no `native_decide`, no `bv_decide`. Full proof matrix and Trusted Computing Base details are in [docs/FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md).

| Verification Suite | Proof Files | Modules Covered | Public Theorems | Total Theorems | Proof LOC |
| --- | ---: | ---: | ---: | ---: | ---: |
| `proofs/Proofs/Zui/` *(Consensus, Validator, Store/LSM/Reclaim/DST, TLS/Display, QuorumDriver, HTTP/3 + `zui/1`, Racer/Edge/Standby, GPU/Shadow)* | 8 | 26 | 548 | 846 | 19,889 |
| `proofs/Proofs/CryptoCurve/` *(BLS12-381, BN254, Groth16, Ed25519, X25519, secp256k1, P-256/384, ECDSA, Passkey, zkLogin)* | 13 | 21 | 550 | 943 | 13,306 |
| `proofs/Proofs/Move/` *(Gas, Value, Format, Loader, ObjectRuntime, VM Semantics & Arithmetic, Natives)* | 8 | 10 | 467 | 630 | 10,158 |
| `proofs/Proofs/SuiVerify/` *(Quorum, Committee, Checkpoint, Follow, ObjectVerify, Bootstrap, UserSig, Facts)* | 7 | 19 | 249 | 358 | 9,613 |
| `proofs/Proofs/Client/` *(CLI, Tiles, Follower, Replay, Runners, WASM ABI)* | 6 | 22 | 243 | 307 | 5,595 |
| `proofs/Proofs/SuiExec/` *(ExecGas, PTB, SystemTx, Parallel DAG, History, Store, Snapshot, RPC)* | 5 | 10 | 244 | 367 | 8,563 |
| `proofs/Proofs/CryptoSym/` *(SHA-2, BLAKE2b/3, Keccak, HMAC, ChaCha20-Poly1305, AES-GCM, CRC-32C, RSA, Poseidon, ECMH)* | 5 | 14 | 224 | 415 | 13,417 |
| `proofs/Proofs/EncodingCore/` *(Hex, Base58/64, BCS, Protobuf, JSON/JWT, Snappy, Zstd, Core, Runtime)* | 7 | 23 | 208 | 363 | 10,152 |
| `proofs/Proofs/Net/` *(X.509, TLS 1.3, HTTP/2, gRPC-Web, QUIC, Anemo, IP/DNS/Packet, eBPF, io_uring, AF_XDP)* | 6 | 18 | 176 | 289 | 7,756 |
| `lib/Sui/Facts*Proof.lean` + `Prelude.lean` | 7 | 5 | 104 | 104 | 2,040 |
| **Total** | **72** | **168 / 168 (100%)** | **3,013** | **4,622** | **100,489** |

Run the entire formal verification gate locally (`lake build` + `trustLevel := 0` kernel axiom audit + 100% coverage check):

```sh
make verify-proofs
```

---

## Quick Start

### macOS (Apple Silicon)

Requires only a C compiler (`cc`) to bootstrap `build/leanc-host`:

```sh
make build/leansui-arm64
./build/leansui-arm64 bundle                                  # verify all 1,325 mainnet committees from genesis
./build/leansui-arm64 checkpoint                              # fetch & verify latest mainnet checkpoint
./build/leansui-arm64 follow                                  # follow mainnet live with terminal dashboard
./build/leansui-arm64 p2p --peers --contents --verify         # live QUIC v1 / Anemo P2P + BLS verification
./build/leansui-arm64 replay tests/fixtures/chk/342451158.chk --workers 4
./build/leansui-arm64 verify-object 0x9ca5cd4b906a533ede9945dc5c3c3f1f2212b8d7dc9eabe9dd6a7c6e2e811e41
./build/leansui-arm64 serve --store /tmp/sui-store            # Sui JSON-RPC + gRPC v2 server
./build/leansui-arm64 consensus --validators 4 --rounds 10 --byzantine
./build/leansui-arm64 validator                               # 4-validator localnet (PoP, DKG, beacon, BLS certs)
./build/leansui-arm64 config --config-path fullnode.yaml      # drop-in sui-node fullnode.yaml validation
./build/leansui-arm64 dst --cycles 100                        # deterministic crash-recovery storage simulator
./build/leansui-arm64 gpu --mode auto                         # GPU calibration & Metal MSL / CUDA PTX emitters
./build/leansui-arm64 shadow                                  # RPC shadow-diff & cutover readiness gate
```

### Linux (x86-64 & AArch64)

```sh
make                          # static x86-64 ELF (~5 MB), zero libc / dynamic linker
make test-x86-linux           # freestanding compiler + full Lean test suite
```

Cross-compile static Linux ELFs from macOS with `build/leanc-host --target x86_64-linux` or `--target arm64-linux`.

### WebAssembly (`wasm32` & `SIMD128`)

```sh
make build/leanverify.wasm        # 3-import browser verifier
make build/leanverify-simd.wasm   # 3-import browser verifier with SIMD128 kernels
make build/leansui-simd.wasm      # full CLI with on-demand host I/O & worker threads
make test-wasm COMPARE_ARM64=1    # 72/72 scalar + 72/72 --simd tests matched bit-for-bit with arm64
```

### Verification & Test Suites

```sh
make test-arm64                   # 72 Lean tests + 4 backend stack/atomic-ring checks
make test-wasm COMPARE_ARM64=1    # 72 scalar + 72 SIMD128 wasm32 tests + leanverify ABI
make test-follow-arm64            # offline follower, failover, signals, metrics
make test-rpc                     # JSON-RPC + gRPC v2 (HTTP/2 h2c + gRPC-Web + streaming)
make verify-proofs                # Lean 4.36.0 kernel build (485 jobs) + trustLevel=0 axiom audit (168/168 modules)
```

---

## Architecture

```text
  Bucket / S3 / gRPC / P2P (4-Way SourceRacer)           Mysticeti DAG Consensus & Validator
                       │                                                  │
                       ▼                                                  ▼
               [ Fetch Tiles ] ──(4 MiB futex rings)──▶ [ Verify Tiles ] ──▶ [ Supervisor ]
                                                                                  │
                 ┌───────────────────────────┬────────────────────────────────────┼──────────────────────┐
                 ▼                           ▼                                    ▼                      ▼
       [ Store + LSM + History ]    [ Parallel Move VM ]             [ gRPC v2 / JSON-RPC / zui/1 ]  [ Edge / Standby ]
       CRC-32C, Zstd/Snappy,        PTB + System Tx + 98 Natives,    TLS 1.3 (h2/h3), Display,       Coalescer, Fallback,
       ECMH, --age-out, DST         QuorumDriver, DevInspect         SuiNS, Reflection, AgentPass    Fencing-Token HA
```

---

## Benchmarks & Hardware Acceleration

### End-to-End Workloads

| Workload | Platform | Measured Result |
| --- | --- | --- |
| Genesis bundle walk (1,325 BLS certs, 8 walkers) | Apple M6 (12c) | **257 ms** wall (**204 µs/cert**) |
| Live mainnet follow (3 × 30 min runs, ~7,450 chk each) | Apple M6 (12c) | **0 failures**, **720 ms p50** tip lag, **0.17 cores**, **42 MB RSS** |
| Live catch-up (20,001 chk, 741,213 txs, 534,806 user sigs) | Apple M6 (12c) | **55.8 chk/s** (2,068 tx/s), **12.1 ms CPU/chk** |
| Offline archive catch-up (10,000 chk, 184,450 user sigs) | Apple M5 Pro (18c) | **822 chk/s** (21,980 tx/s), **9.9 ms CPU/chk**, **42.6 MB RSS** |
| Store replay (38,701 chks: 5.11M puts, 1.57M live) | Apple M5 Pro | **1.99 s** user |
| Move VM interpreter hot loop | Apple M5 Pro / M6 | **187–230 MIPS** |
| Zero-copy `mmap` object reads | Apple M5 Pro | **5.66M reads/s** |
| Parallel formal snapshot restore (16 parts, 8 workers) | Apple M5 Pro | **28.7 ms** (**6.74×** scaling) |

### Native Crypto & SIMD Kernels (`leanc` vs Official Lean 4.36.0)

| Kernel | `leanc` Native | Official Lean 4.36 | Speedup |
| --- | ---: | ---: | ---: |
| BLS12-381 `Fp` Montgomery product (AArch64 / x86-64 IFMA) | **17 ns** / **6 ns** | 92 ns | **5.4× – 15×** |
| Mainnet BLS certificate verify (agg + H2C + pairing) | **0.85 ms** | 3.67 ms | **4.3×** |
| BLAKE2b-256 (AArch64 / x86-64 AVX-512 8-lane) | **1,570 MB/s** / **5,672 MB/s** | 390 MB/s | **4.0× – 14.5×** |
| SHA-512 (`FEAT_SHA512`) | **2,050 MB/s** | 72 MB/s | **28.5×** |
| CRC-32C (`FEAT_CRC32`) | **12,730 MB/s** | 329 MB/s | **38.6×** |
| AES-128-GCM (`FEAT_AES` + `FEAT_PMULL`) | **2,174 MB/s** | 82 MB/s | **26.5×** |
| ChaCha20 (`wasm32 --simd` 4-lane SIMD128) | **2,236 MB/s** | — | **2.33×** vs scalar wasm |

All hardware paths are selected automatically at runtime via `CPUID`/`XCR0` (x86-64) or `sysctlbyname`/`AT_HWCAP` (AArch64) with verified portable Lean fallbacks everywhere.

---

## Repository Layout

| Path | Contents |
| --- | --- |
| `leanc/` | Zero-dependency Lean-to-machine-code compiler (`x86-64`, `arm64`, `wasm32` + `SIMD128`) |
| `rt/` | Freestanding runtime (`Rt`, `Darwin`, `DarwinX64`, `LinuxArm`, `Wasm`) |
| `lib/Crypto/` | BLS12-381, BN254, Groth16, Ed25519 ZIP-215, Ristretto255/ECMH, secp256k1, P-256/384, RSA, Poseidon, SHA-2/3, BLAKE2b/3, AEAD, zkLogin, Passkey, `GpuEngine` |
| `lib/Encoding/` | Pure-Lean BCS, Protobuf, Zstandard, Snappy, Hex, Base58, Base64/JWT, JSON |
| `lib/Move/` | Move v1–v7 binary loader, `SuiGasMeter`, arena values, `ObjectRuntime`, 98 natives, bytecode VM |
| `lib/Net/` | TLS 1.3 client & server, X.509/RootCAs, HTTP/1.1, HTTP/2, HTTP/3 + QPACK + WebTransport, QUIC v1, Anemo, eBPF64, `AF_XDP`, `io_uring` |
| `lib/Sui/` | Consensus (`Consensus*`), Validator (`Validator*`), Verification, Execution/DAG, Store/LSM/History/Snapshots/DST, RPC/Display/Reflection/QuorumDriver/DevInspect, `NativeProto` (`zui/1`), `SourceRacer`, `EdgeProxy`, `Standby`, `ShadowDiff`, Facts |
| `client/` | `leansui` CLI, tile pipeline, dashboard, `VerifyWasm` & `FactsWasm` |
| `proofs/` | 66 kernel-checked Lean 4 proof modules (72 total incl. `lib/Sui/Facts*Proof.lean`) covering 168/168 production modules |
| `tests/` | 72 Lean test suites (arm64 + x86-64 + wasm32 + wasm32-SIMD128 parity), RPC, TLS, backend & follower suites |
| `tools/` | `verify_proofs.py` & `audit_axioms.lean` kernel audit gate, conformance runner, `x86emu`, benchmarks, `hw-probe` |
| `docs/` | [FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md), [HARDWARE.md](docs/HARDWARE.md), [CONFORMANCE.md](docs/CONFORMANCE.md), [LIVE.md](docs/LIVE.md), [WASM.md](docs/WASM.md), [OBJECT-VERIFY.md](docs/OBJECT-VERIFY.md), [FACTS.md](docs/FACTS.md) |

---

## License

MIT — see [LICENSE](LICENSE).
