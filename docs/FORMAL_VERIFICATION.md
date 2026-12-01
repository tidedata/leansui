# Formal Verification (`leansui`)

Every production Lean module in `leansui` (**168 / 168 modules** across `rt/`, `lib/`, and `client/`) is backed by machine-checked Lean 4.36.0 proofs verified purely by Lean's trusted kernel.

## Summary Metrics

| Metric | Value |
| --- | ---: |
| Production `.lean` modules covered | **168 / 168 (100%)** |
| Proof modules | **72** (`66` in `proofs/Proofs/` + `6` in `lib/Sui/Facts*Proof.lean`) |
| Lines of proof code | **100,489** |
| Declared public theorems | **3,013** |
| Total declared theorems & helper lemmas | **4,622** (`6,419` kernel theorem entries) |
| Official `lake build` jobs | **485 / 485** (`Rt`, `Lib`, `Client`, `Proofs`) |
| `sorry` / `admit` / custom `axiom` / `native_decide` / `bv_decide` | **0** |
| Kernel axiom audit (`trustLevel := 0`) | **PASS — `BAD_AXIOMS=0`**, strictly ⊆ `{propext, Classical.choice, Quot.sound}` |

---

## Proof Suite Breakdown

| Suite | Proof Files | Production Modules Covered | Proof Lines | Public Theorems | Total Theorems | Key Verified Properties |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `proofs/Proofs/Zui/` | 8 | 26 (Full Deepwave `v0.3.0` feature-parity stack: Mysticeti Consensus, Validator Node + DKG/Randomness, Compressed Store/LSM/Live Reclaim/History/SnapshotWrite/DST, Server TLS 1.3/`fullnode.yaml`/Display/SuiNS/Reflection, QuorumDriver/DevInspect, HTTP/3 + `zui/1` Native Proto, 4-Way Racer/Edge/Standby HA, GPU Engine + ShadowDiff) | 19,889 | 548 | 846 | **Mysticeti Direct-Decision Safety Theorem** (`mysticeti_direct_commit_and_direct_skip_impossible`, `mysticeti_no_equivocating_certificates`), causal `Linearizer` completeness; **Object-Lock Equivocation-Freedom Theorem** (`lock_equivocation_impossible`), intent domain separation, ECIES/DKG/beacon soundness; zero-false-negative Bloom filter, LSM compaction sortedness, **double-buffered ping-pong `.rlc` crash safety, `countStep` reclaim protection, immediate RCU poll on punch & deletion gate safety**, 6-fault `StoreDst` durable prefix preservation; TLS 1.3 server nonce injectivity & AEAD tamper rejection, `rpc.http-address` precedence, SuiNS idempotence, Display bomb caps; QuorumDriver early-abort unreachability (`3334`), explicit `SharedObjectMutability` + `TransferObjects` mutability resolution, `selectGasCoins` soundness + `DevInspect` store immutability; HTTP/3/QPACK & `zui/1` credit-based backpressure conservation (`sub_never_pushes_without_credit`); 4-way racer unverified rejection, `EdgeProxy` mutations-never-coalesced, **Hot-Standby Lease Mutual Exclusion & strict fencing-token monotonicity**; GPU batch partitioning equivalence & mismatch auto-demotion; `ShadowDiff` conservation & cutover gate zero-divergence soundness |
| `proofs/Proofs/SuiVerify/` | 7 | 19 (`lib/Sui/` protocol v1–v144, consensus verify, committees, objects, bootstrap, usersig, facts) | 9,613 | 249 | 358 | Protocol v1–v144 monotonicity & `execution_version = 5` feature gates, Byzantine quorum intersection (`> 1/3` equivocating stake), duplicate-free Roaring bitmap stake counting, `verifyCheckpointBls` & `walkSteps_chain_of_trust` inductive genesis-to-epoch certification, `Follow` chain continuity & anti-stalling, `verifyObject_ok_sound` 6-part inclusion binding, `0x7` JWK & `0xa` `AddressAliases` bootstrap soundness, MultiSig/zkLogin/Passkey scheme & address domain separation, insert-only JWK monotonicity |
| `proofs/Proofs/SuiExec/` | 5 | 10 (`lib/Sui/` exec, gas, parallel, history, store, snapshot, RPC) | 8,563 | 244 | 367 | Exact signed `netGas` & 128-bit rebate conservation, `package_publish_charge` pre-execution settlement & v3 bucket monotonicity, budget safety, PTB upgrade/gas checks, `ConsensusCommitPrologue` Lamport clock & system-tx invariants, **full N-tx conflict-free parallel-wave equivalence to sequential execution**, certified historical object digest soundness, WAL/manifest CRC-32C & SHA3-256 integrity, gRPC v2 (`13/13` paths), JSON-RPC 2.0 (`15/15` methods), `/health` threshold & history-lag soundness, and FieldMask algebra |
| `lib/Sui/Facts*Proof.lean` | 6 | 5 (`FactsBcs`, `FactsMath`, `FactsDeepBook`, `FactsDeepBookPlan`, `FactsEffects`) | 2,010 | 99 | 99 | Strict BCS schema round-trip & trailing-byte rejection, 64×64→128 wide math, line-by-line DeepBook `get_quantity_out` & partial-slice monotonicity, optimal route & slippage floor, effects anchor & allowance accounting |
| `proofs/Proofs/Move/` | 8 | 10 (all `lib/Move/*`) | 10,158 | 467 | 630 | Exact `SuiGasMeter` conservation & monotonicity, arena value width bounds & heap invariants, Move binary format v1–v7 & loader table/ability safety, `ObjectRuntime` version monotonicity & ownership state machine, **exact Move VM `U8..U256` arithmetic/shift/cast abort soundness** & `execution_version = 4/5` modern VM dispatch, stack/vector/call-depth bounds, native dispatcher completeness, quadratic `charge_type_layout` gas bounds, OOG-before-work preconditions, strict COSE_Sign1/Nitro CBOR validation, Nitro PCR `0..15` bounds & validator metadata checks |
| `proofs/Proofs/CryptoCurve/` | 13 | 21 (`Mont`, `Bls12381/*`, `Bn254`, `Groth16`, `Ed25519*`, `X25519`, `Secp256k1`, `P256`, `P384`, `Ecdsa`, `Passkey`, `ZkLogin*`) | 13,306 | 550 | 943 | Montgomery & BLS12-381 `Fp`/`Fp8`/`Fp2`/`Fp6`/`Fp12` tower identities & involutions, G1/G2 infinity & BLS aggregate-verify rejection guards, BN254 & Groth16 IC-arity & canonical `< r` preconditions, X25519 RFC 7748 clamping, Ed25519 `GF(2^255-19)` arithmetic & **ZIP-215 canonical `S < L` non-malleability**, **ECDSA K1/R1 low-S (`s ≤ n/2`) non-malleability** & ASN.1 DER parsing, Passkey WebAuthn + P-256 soundness, zkLogin epoch/JWK/BN254-subgroup preconditions |
| `proofs/Proofs/CryptoSym/` | 5 | 14 (`Sha256`, `Sha512`, `Blake2b`, `Blake3`, `Keccak`, `Hmac`, `ChaCha`, `Poly1305`, `ChaChaPoly`, `AesGcm`, `Crc32c`, `Rsa`, `Poseidon`, `Ecmh`) | 13,417 | 224 | 415 | Exact digest sizes & padding alignment across all hashes & HMAC/HKDF, ChaCha20 quarter-round & XOR involution, Poly1305 `2^130-5` clamping/reduction, **ChaCha20-Poly1305 & AES-GCM full AEAD encrypt/decrypt round-trip + tag-bitflip rejection**, CRC-32C table-to-bitserial equivalence, RSA Montgomery `modPow` & PKCS#1 v1.5 / PSS soundness, Poseidon CIOS Montgomery & BN254 Fr canonicality, **full Ristretto255 group laws & ECMH multiset cancellation (`remove (insert s x) x = s`)** |
| `proofs/Proofs/Net/` | 6 | 18 (core `lib/Net/*`) | 7,756 | 176 | 289 | X.509 DER TLV bounds, validity windows, CA/pathLen, SAN wildcard hostname matching, RootCAs & QuicX509 Ed25519 SPKI, **TLS 1.3 per-record AEAD nonce injectivity** & `CertificateVerify` transcript prefix, HTTP/2 9-byte frame & HPACK & gRPC 5-byte framing bijections, **universal RFC 9000 QUIC varint bijection & Appendix A.3 packet-number reconstruction**, Anemo wire framing & seed invariants, IPv4/UDP checksum & DNS backward-only compression pointer loop-freedom, **universal Linux eBPF64 verifier safety**, `io_uring` & `AF_XDP` power-of-2 ring wrap-around & DMA slab disjointness |
| `proofs/Proofs/EncodingCore/` | 7 | 23 (all `lib/Encoding/*`, `lib/*.lean`, `rt/*.lean`) | 10,152 | 208 | 363 | Hex/Base58/Base64/JwtBase64 round-trips & non-canonical padding rejection, BCS canonical ULEB32 uniqueness & Protobuf varint round-trip, RFC 8259 JSON & JWT claim soundness, **universal Snappy & Zstd zip-bomb / `maxOut` output-cap safety** + raw-frame round-trip, `Set64`/`Tally`/`Ipc` wrap-around & `Cpu` bitmask disjointness, `Rt` 64-byte SIMD slab layout, `Wasm`/`Darwin`/`DarwinX64`/`LinuxArm` syscall-table bijections & W^X `PROT_EXEC` refusal |
| `proofs/Proofs/Client/` | 6 | 22 (all `client/*.lean` incl. `RunZui`) | 5,595 | 243 | 307 | CLI flag/port/19-command dispatch (`main_commands_nodup`), tile IPC framing & `VerifyTile` verified-only invariants, `Follower` head-acceptance monotonicity & Hinnant civil-calendar universal bounds, `RunReplay` tally conservation & exit-code soundness, `RunP2p`/`RunStore`/`RunServe`/`RunVerifyObject`/`RunZui` runner & 6-part object-verification invariants, `VerifyWasm` Ops `0..8` & `FactsWasm` Ops `20..31` cryptographic ABI soundness |
| `proofs/Proofs/Prelude.lean` | 1 | shared helpers | 30 | 5 | 5 | Shared `ByteArray` extensionality & length lemmas |
| **Total** | **72** | **168 / 168 (100%)** | **100,489** | **3,013** | **4,622** | **0 `sorry`, 0 custom `axiom`, 0 `native_decide`, `BAD_AXIOMS=0`** |

---

## Reproducing Locally & in CI

Run the complete formal verification gate locally (requires Lean 4.36.0 via `elan`, pinned in `lean-toolchain`):

```sh
make verify-proofs
# or directly:
python3 tools/verify_proofs.py
```

`tools/verify_proofs.py` enforces four independent checks:
1. **Static hygiene scan** across all 72 proof files confirming zero `sorry`, `admit` tactics, custom `axiom`, `native_decide`, `bv_decide`, `unsafe`, or `implemented_by`.
2. **Official Lean 4.36.0 `lake build`** across `Rt`, `Lib`, `Client`, and `Proofs` (485/485 jobs, batched in groups of 3 proof modules with `-M 3072` per file so memory stays comfortably bounded).
3. **Kernel axiom audit** (`tools/audit_axioms.lean`) loading every compiled `.olean` at `trustLevel := 0` and checking `Lean.collectAxioms` on every theorem in every proof module to confirm axioms are strictly a subset of `{propext, Classical.choice, Quot.sound}`.
4. **100% production module coverage check** verifying all 168 production `.lean` modules across `rt/`, `lib/`, and `client/` are imported and backed by verified proofs.

This exact gate runs automatically on every push to `main` and every pull request via `.github/workflows/formal-verification.yml`.

---

## Honest Trusted Computing Base (TCB) Boundaries

Formal verification in Lean 4 establishes strong machine-checked mathematical guarantees about the Lean source definitions, while keeping the Trusted Computing Base explicit and transparent:

1. **Lean 4.36.0 kernel & standard foundations:** Proofs are checked by Lean's official type checker at `trustLevel := 0` using only standard axioms `{propext, Classical.choice, Quot.sound}`.
2. **`leanc` native/WASM code generator & hardware kernels (`leanc/*.c`):** `leanc` is not a verified compiler (like CompCert/CakeML). The proofs verify the portable Lean 4 source code; agreement between `leanc`'s emitted x86-64, AArch64, and wasm32 machine code and official Lean 4 is validated empirically via `make oracle-only`, `make test-wasm COMPARE_ARM64=1`, `tests/hw_crypto.lean`, `tools/x86emu`, `make verify-seed`, and the 22.5M+ Mysten-truth conformance corpus.
3. **Operating system, network & hardware boundary:** External syscalls, kernel `AF_XDP`/`io_uring` drivers, disk persistence, and GPU/CPU hardware execution lie outside the Lean logic; our proofs cover the pure ABI encodings, flag/errno bijections, ring wrap-around math, shader emitters, CPU cross-check auto-demotion, and W^X guards at the boundary.
4. **51 `partial def` recursive helpers:** 51 legacy recursive parsing/graph-walking helpers across `lib/` use Lean's `partial def` (opaque to kernel unfolding); all new Mysticeti consensus, validator, storage/LSM/live-reclaim/DST, TLS server, quorum driver, HTTP/3, `zui/1`, racer/edge/standby, and GPU/shadow modules are written as total Lean 4 definitions.
5. **Cryptographic hardness assumptions:** Proofs establish algebraic, canonicality, length, non-malleability, domain-separation, and round-trip soundness of the implementations; computational hardness assumptions (discrete log on BLS12-381/BN254/Curve25519/P-256/P-384/secp256k1, RSA, collision resistance of BLAKE2b/SHA-2/Keccak/Poseidon) remain standard cryptographic assumptions.
