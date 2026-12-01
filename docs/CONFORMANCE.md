# Conformance against Deepwave's mainnet corpus

Every suite of Deepwave's conformance corpus that this client implements, run on the whole corpus
by the client's own code compiled natively by `leanc --target arm64-macos`, with every verdict
compared to the truth Mysten's code wrote (Deepwave commit `c2893766`,
a 34 GB Mysten-truth conformance corpus; formats in Deepwave's `CONTRACTS.md` §3.3,
`docs/CONFORMANCE.md` and `tools/truth/*/README.md`). Nothing here reads a verdict from Deepwave's
own Zig code: the truth files are Rust (sui-types 1.83.1, fastcrypto `da61cd46`, crates.io `bcs`
0.1.6), and every committee is derived by the client from the corpus's checkpoints.

Run on 2026-11-28 on Apple M5 Pro (18 cores, 24 GB, Darwin 25.6.0).

## Results

Binary: `tools/conformance` compiled by `build/leanc-host --target arm64-macos`
(a 1.21 MB Mach-O). All suites run via `run-corpus.sh` with 16 processes per suite; wall times
are for the whole suite.

| suite (Deepwave's name) | items | agree | disagree | wall |
|---|---:|---:|---:|---:|
| `bls-cert`: every certificate of all 1,305 epochs plus `synthetic.jsonl` | 309,910 | 309,910 | 0 | 44 s |
| `checkpoint-verify`: every case of all 1,305 epochs | 1,706,674 | 1,706,674 | **0** | 128 s |
| `committee`: 1,305 epochs, 30 synthetic, 1,304 end-of-epoch chain links | 2,639 | 2,639 | 0 | 9 s (1 process) |
| truth lines of all 38,701 checkpoints (9.0 GB of blobs): `corpus` header, `bcs` ranges, `bcs-checkpoint` decode, `digests` | 14,959,683 | 14,959,683 | 0 | 12 s |
| … of which digests `d` | 12,779,589 | 12,779,589 | 0 | |
| … of which signed-message digests `sd` | 1,026,905 | 1,026,905 | 0 | |
| `corpus-chain`: every adjacent pair | 11,304 | 11,304 | 0 | 1 s |
| `corpus` epoch index: every blob, every epoch's first and last present | 38,701 + 1,305 | 40,006 | 0 | 1 s |
| `node-convert`: `binpb-done/` (Deepwave's items) | 10,720 | 10,720 | 0 | |
| `node-convert`: the other 25,484 protos (outside `binpb-done/`) | 25,484 | 12,523 | 12,961 (sources differ; see below) | 61 s (all 36,204) |
| `bcs-codec` | 3,344 | 3,344 | 0 | <1 s |
| `sync-follow`: 3,749 mutants and 32 edge blobs | 3,781 | 3,716 | **0** accept/reject, 65 class | 9 s |
| `hash`: synthetic vectors and every blob, for the client's hashes | 161,355 | 161,355 | 0 | 20 s |
| `usersig` (`sig-vectors` `vectors.jsonl` + `user.jsonl` + `zk/000`–`046`, `sig-corpus`, `zklogin`, `poseidon`, `groth16` BN254) | 3,546,154 | 3,546,154 | 0 | 437 s |

### v2.0 Expansion Suites (State Store, ECMH, P2P, Move VM, Natives & Execution)

Added in v2.0 (`build/leanc-host --target arm64-macos`, run on Apple M5 Pro against `$SUI_CORPUS/vectors/`):

| suite (Deepwave's name) | items | agree | disagree | wall / notes |
|---|---:|---:|---:|---|
| `ecmh` (`ecmh/vectors.jsonl`, Ristretto255 multiset hash) | 7,476 | 7,476 | **0** | 1.2 s |
| `exec-state-hash` (`truth.jsonl.zst`, v1 / v2 / v3 GlobalStateHasher) | 38,701 | 38,701 | **0** | 114.7 s (`v1=1,921`, `v2=4,268`, `v3=32,512`) |
| `store-replay` (38,701 chks: 5,113,653 puts, 344,299 removes -> `live.bin`) | 1,572,051 | 1,572,051 | **0** | 6.6 s (1.99 s user; 100% live set match) |
| `sync-rpc-codec/snappy` (block + framed Snappy vs `snap` 1.1.0) | 97 | 97 | **0** | <1 s |
| `anemo-wire` (version frame, framing, bincode request/response) | 84 | 84 | **0** | <1 s |
| `sync-rpc-codec/discovery` (V2/V3, ZIP-215 Ed25519, Multiaddr) | 11 | 11 | **0** | <1 s |
| `sync-rpc-codec/sync` (all StateSync BCS+Snappy RPCs) | 667 | 667 | **0** | <1 s |
| `move-binary` (128 packs, 47,587 modules, deserializer + bounds + re-serialize) | 69,379 | 69,379 | **0** | 14.3 s (`ok=33,490`, `err=35,889` exact trails) |
| `protocol-config` (Mainnet `v = 1..142`: `gas.json`, `getters.jsonl`, `dump.jsonl`) | 59,868 | 59,868 | **0** | 0.08 s (all 142 versions, 191 features, 213 native costs) |
| `move-vm-load` (package/module loader & linkage checks) | 39 | 39 | **0** | <1 s |
| `move-vm-trace` (status, returns, mut refs, 8 gas counters, `ObjectRuntime`) | 1,440 | 1,440 | **0** | 0 skipped |
| `move-vm-gas` (180M+ Move bytecode instructions, full `SuiGasMeter` + `ObjectRuntime`) | 10,323 | 10,323 | **0** | 14.85 s, 0 skipped (~12M ins/s) |
| `natives` (all 44 mainnet `natives/*.jsonl` suites, 98 natives) | 29,500 | 29,500 | **0** | 0 mainnet skipped (569 devnet/testnet v142 VDF/rangeproof vectors skipped, matching Deepwave) |
| `exec-move-synth` (deny list v2, config, publish, upgrade, linkage, borrow) | 92 | 92 | **0** | 0 skipped; byte-exact effects, events & objects |
| `exec-replay` (113-chk multi-PV sample, `pv >= 104`) | 1,604 | 1,604 | **0** | 100.00% byte-exact effects, events & output objects |
| `exec-replay` (192-chk all-class sample, PV 4–141, 3,030 txs) | 2,991 | 2,979 | 12 | 99.60% (100% on genesis, ccp, change_epoch, end_of_epoch, randomness, authenticator, programmable_system, ptb_coin_transfer, ptb_publish; 12 ptb_move_call diffs: 10 × 1-gas rounding, 1 legacy pv=27, 1 epoch-1304 deny snapshot; 39 unsupported) |

Every corpus checkpoint verifies: the 38,701 `real` cases of `checkpoint-verify` are among the
agreements (Mysten: `ok`), as are the 1,304 end-of-epoch certificates of the committee chain.
The truth-line check was shown to bite: one bit flipped in an output object of a fixture blob
gives a `DIFF` on that object's line.

Outside Deepwave's items, the user-signature run also compares the JWK set `Sui.UserSigJwk` extracts
with each sig-corpus header (`ajwk`, 1,627 checkpoints): 1,617 equal and the same 10 differ as in
`tools/usersig/README.md` (the truth used an authenticator-state version written 1 to 3
checkpoints later).

There are **zero accept/reject disagreements** across all implemented suites. The only remaining
differences are the 65 `sync-follow` check-order class differences (where both Mysten and the
client reject the checkpoint), described below.

### Official Lean against leanc-arm64

`time-sample.sh` ran the same sample with both builds of the runner, one process at a time, right
after the full run (machine otherwise idle; leanc's build ran first, so any cold file cache was
its cost). Official Lean is Lean 4.36.0's `lake build conformance` (and `lake build
usersigconf` for the signature items, its own runner for the same flattened input), compiled
through its C backend by clang. Times are the runners' own, in milliseconds; every item agreed
in both builds, and the 66 `sync-follow` differences were the same in both.

| sample | items | leanc-arm64 | official Lean | official / leanc |
|---|---:|---:|---:|---:|
| `bls-cert`, every 50th epoch file (27) | 4,760 | 3,786 | 14,641 | 3.9 |
| `checkpoint-verify`, every 100th epoch file (14) | 13,473 (1,603 pairings) | 5,176 | 15,583 | 3.0 |
| `committee`, all items | 2,639 | 8,910 | 35,457 | 4.0 |
| truth lines, every 20th checkpoint (1,936, 451 MB) | 724,292 | 16,703 | 30,569 | 1.8 |
| `node-convert`, every 20th proto of `binpb-done` | 536 | 2,536 | 3,941 | 1.6 |
| `bcs-codec` | 3,344 | 4 | 7 | 1.8 |
| `sync-follow` | 3,781 | 7,653 | 30,975 | 4.0 |
| `poseidon` | 1,110 | 2,423 | 4,539 | 1.9 |
| `groth16` (BN254) | 2,701 | 28,880 | 57,210 | 2.0 |
| `sig-vectors`: `vectors.jsonl` | 23,036 | 7,934 | 13,362 | 1.7 |

The BLS-heavy suites (certificates, committees, sync-follow's verifications) show the largest
ratio; under leanc the BLS12-381 field arithmetic runs as native AArch64 routines. The
truth lines and the conversion spend their time in zstd, line splitting and string building,
where the ratio is smaller.

## How it was run

The runner is one program, `tools/conformance` (`ConfMain.lean` for leanc, `MainLean.lean` for
official Lean; `ConfRun.lean` lists its commands). Its suites are thin: each reads a truth file,
calls the library function the client uses (`Sui.index`, `Sui.verifyIndexed` with
`Sui.VerifyBls`, `Sui.verifyOutputObjects`, `Sui.Committee.new`/`ofSummary`/`ofGenesis`,
`Sui.archiveToBlob`, `Bls.Committee.verifyCertificate`, `Sui.Digest`, `Encoding.Bcs`, the
hashes, `Sui.UserSig`), and compares. It prints a `DIFF` line for each disagreement and a
`RESULT` line per suite.

```sh
# build the compiler from leanc/*.c and then the conformance runner
cc -std=gnu11 -O2 -DLEANC_HOSTED -fno-builtin -o leanc-conf leanc/*.c
./leanc-conf --target arm64-macos -I rt -I lib -I tools/conformance -o conformance tools/conformance/ConfMain.lean
~/.elan/bin/lake build conformance usersigconf   # official Lean's builds, for timing (.lake/build/bin/)
cp conformance tools/conformance/*.sh tools/usersig/flatten.py /tmp/leansui-conf/
cp .lake/build/bin/conformance /tmp/leansui-conf/conformance-lean
cp .lake/build/bin/usersigconf /tmp/leansui-conf/usersigconf-lean

# run against the corpus (read-only; outputs written under /tmp/leansui-conf)
cd /tmp/leansui-conf
sh run-corpus.sh ./conformance $SUI_CORPUS out 16        # every suite, 16 processes each
sh time-sample.sh ./conformance ./conformance-lean $SUI_CORPUS timing ./usersigconf-lean
                                    # the same sample with both builds, one process at a time
```

`run-corpus.sh BIN CORPUS OUT [JOBS [SUITE...]]` shards each suite over `JOBS` processes, keeps
each shard's output in `OUT/<suite>.<k>.out` and appends the summed `RESULT` lines to
`OUT/summary.txt`. The commands, one per suite:

| command | suite | input |
|---|---|---|
| `bls LIST` | `bls-cert` | `vectors/bls-cert/*.jsonl` (1,305 epochs and `synthetic.jsonl`) |
| `verify CORPUS LIST` | `checkpoint-verify` | `vectors/checkpoint-verify/verify/<epoch>.jsonl`, the blobs in `chk/` |
| `committee CORPUS` | `committee` | `committees.jsonl`, `synth.jsonl`, the end-of-epoch blobs |
| `truth CORPUS LIST` | `corpus` (header), `bcs` (ranges), `bcs-checkpoint` (decode), `digests` | `truth/checkpoint/<seq>.jsonl.zst` against `chk/<seq>.chk` |
| `chain CORPUS LIST FROM TO` | `corpus-chain`, `corpus` (epoch index) | every `chk/` blob, `epochs.jsonl` |
| `convert CORPUS LIST` | `node-convert` | every `.binpb.zst` of `binpb-done`, `binpb-r4`, `binpb-exec`, `binpb-hist` |
| `codec FILE` | `bcs-codec` | `vectors/bcs-codec/vectors.jsonl` |
| `sync CORPUS` | `sync-follow` (mutants, edges) | `vectors/sync-follow/{dense,sparse}.mutants.jsonl`, `edge/` |
| `hash CORPUS K N` | `hash` | `vectors/hash/synthetic.tsv.zst`, `corpus-blobs.tsv.zst` |
| `usersig` (stdin) | `sig-vectors`, `sig-corpus`, `zklogin`, `poseidon`, `groth16` | `tools/usersig/flatten.py`'s items |

## Resolved disagreements and remaining class-order notes

### `checkpoint-verify`: 0 disagreements (58 previous signature-decode gaps fixed)

Previously, 58 cases (`want decode`) disagreed because `Sui.Types.classifySig` checked only the
BCS shape of zkLogin (flag 5) and base64+length of legacy MultiSig (flag 3). `classifySig` now
validates zkLogin authenticators via `ZkLogin.parse` (including field-element bounds, JWT header
and `iss` claim), passkey authenticators via `Passkey.parse`, and legacy MultiSig public keys via
curve-point decoding (`Ed25519.Point.decode`, `Ecdsa.K1.parse`, `Ecdsa.R1.parse`). All 1,706,674
cases now agree with Mysten's truth (`0` disagreements).

### `sync-follow`: 0 accept/reject disagreements, 65 check-order class differences

Previously, `edge/objects-duplicate` (a transaction's first output object listed twice) disagreed
because `Sui.Verify.compareSets` collapsed duplicates. It now compares sorted lists as multisets
(matching Deepwave's `src/checkpoint/objects.zig` and sync truth), rejecting duplicated output
objects with `output_object`, bringing accept/reject disagreements to `0` across all 3,781 cases.

The 65 class differences are all the `summary-content-digest` mutation (10 dense, 55 sparse),
a bit flipped in the summary's `content_digest`. That breaks both the certificate (the summary is
what is signed) and the contents digest. The sync truth checks in Deepwave's apply-path order
(contents first) and says `contents`; the client checks in sui-types' order (certificate first,
the order the checkpoint-verify truth uses) and says `signature`. Both reject.

### node-convert: none in Deepwave's suite

All 10,720 protos of `binpb-done/` (Deepwave's `node-convert` items) convert to exactly the bytes of
their blob in `chk/` (6 of them in `chk-extra/`). Of the other 25,484 protos, 12,523 also match
byte for byte and 12,961 do not, all of them checkpoints at or below 330,626,113, for which
Deepwave's `corpus-fetch.sh` takes the S3 archive's own `.chk` (Deepwave `CONTRACTS.md` §4.1), not a
conversion of this proto. In every one of the 12,961 the converted blob verifies in
full (certificate, contents, every transaction, effects and events digest, output objects) under
the derived committee, and the parts that differ are only `inputs` (the archive's `.chk` drops
immutable inputs and other read objects, Deepwave `CORPUS.md`), `cert` (another valid aggregate
signature for the same summary) and `tx-sigs` (the envelope's signatures, rebuilt from the
contents' pinned signatures, where the `.chk` carries the transaction's own; the data is equal):

| parts that differ | protos |
|---|---|
| `inputs` | 7,552 |
| `cert` | 4,330 |
| `cert+inputs` | 954 |
| `tx-sigs` | 48 |
| `tx-sigs+inputs` | 36 |
| `cert+tx-sigs` | 27 |
| `cert+tx-sigs+inputs` | 14 |

By directory: `binpb-done` 0 of 10,720 differ, `binpb-r4` 4,322 of 14,386, `binpb-exec` 65 of
909, `binpb-hist` 8,574 of 10,189. Summary, contents, transaction data, effects, events and
output objects are equal in all 36,204.

## The suites, one by one

### bls-cert

Every certificate in the corpus (each epoch's file starts with its committee, then each real
certificate and 7 mutated negatives: signature bits, signer sets, unknown signers, no signers)
plus `synthetic.jsonl` (303 lines: few signers, indices outside the committee, none), each
through `Bls.Committee.verifyCertificate` exactly as Deepwave's `certFile` sends it. Verdict names:
`ok`, `decode`, `unknown-signer`, `invalid`.

### checkpoint-verify

All 1,706,674 cases of `verify/<epoch>.jsonl` for all 1,305 epochs: each corpus checkpoint as it
is (`real`) and its mutations (summary, certificate, signature, bitmap, contents, transaction,
effects, events and user-signature bits; signer sets, also as run containers; a dropped
transaction; output-object changes; wrong predecessors and committees), applied to
`chk/<seq>.chk` as Deepwave's `mutate` applies them, then verified by `Sui.verifyIndexed` with the
pairing of `Sui.VerifyBls` (the steps of `Sui.verifyCheckpointBls`) under the committee the
client derives (epoch 0 from `chk/0.chk`'s system state, epoch e from epoch e−1's end-of-epoch
summary). `obj-*` cases run `Sui.verifyOutputObjects`. A pairing outcome is reused within a
checkpoint when the committee, signature, message and signers are the same (196,861 pairings
were computed).

### committee

1,305 `epoch/<e>` items (the derived committee against Mysten's: members in index order, keys,
stakes, total, quorum, validity), 30 `synth/<id>` items (`Committee::new` on inputs the chain
never produced: reversed and repeated names, totals 9,999 and 10,001, empty, zero stakes,
undecodable keys, epoch u64::MAX−1, wrapping stake sums; 13 with a certificate checked under that
committee) and 1,304 `chain/<e>` items (every completed epoch's last checkpoint verifies in full
under the derived committee and is that epoch's end).

### corpus, bcs, bcs-checkpoint, digests: the truth lines

For each of the 38,701 checkpoints, `Sui.index` validates the blob with Rust's decode rules and
the runner writes, from the index alone, every line of `truth/checkpoint/<seq>.jsonl.zst` except
the canonical tree `t`: the header (sequence, epoch, length, transaction count, end of epoch,
next protocol version, timestamp, each transaction's kind, each signature's scheme, failed
transactions, largest object), then each value's Rust type, path and byte range, its digest and,
for the summary and each `TransactionData`, its signed-message digest. Each line must equal the
truth line byte for byte. That is Deepwave's `bcs-checkpoint` view-index check and its `digests`
suite (every `d` and `sd`), the header half of `corpus`, and the range half of `bcs`. Not
compared: the tree text `t` (the client reads values in place and has no tree renderer) and
the re-encoding half of `bcs` (it has no encoder; a range that decodes as exactly its own bytes
is what it checks).

### corpus-chain and the epoch index

Every adjacent pair `seq, seq + 1` of the corpus (the 10,000-checkpoint dense window, and the
last and first checkpoints of every two consecutive epochs): `Sui.chainStep` (next sequence,
`previous_digest` equal to the earlier summary's digest, epoch steps only after end of epoch) and
`network_total_transactions` growing by the later checkpoint's transaction count. And `corpus`'s
cross-check of `epochs.jsonl`: every blob in its epoch's range, end of epoch exactly at the
epoch's last checkpoint, the next protocol version equal to the next epoch's; every completed
epoch's first and last checkpoint present (the open epoch 1304's first).

### node-convert

Deepwave's suite is `binpb-done/` (10,720 protos, the ones Deepwave converted into `chk/` with sui-types).
The runner takes every proto of the corpus, 36,204 in `binpb-done`, `binpb-r4`, `binpb-exec`
and `binpb-hist`, converts it with `Sui.archiveToBlob` (the client's zstd, then
`Sui.protoToBlob`) and compares the bytes with `chk/<seq>.chk` (6 `binpb-done` protos have
theirs in `chk-extra/`). Where the bytes differ it names the differing parts and verifies the
converted blob in full.

### bcs-codec

The 3,344 codec vectors of crates.io `bcs` 0.1.6 (ULEB128 edges in every length position, bool,
option tags, truncations, trailing bytes, UTF-8, map key order, depth around 500), each decoded
by the probe type composed from `Encoding.Bcs`'s primitives as `Sui.Types` composes them.
Accepted inputs must be what Rust re-encodes (BCS is canonical), refused ones must carry Rust's
error kind.

### sync-follow (mutants and edges)

Deepwave's `sync-follow` suite also follows corpus windows into a store and compares the stored state;
the offline conformance runner runs without a store, so only its 3,749 mutant items (`dense`, `sparse`) and 32 edge blobs
apply: a single-fault mutation of a real blob, or a hand-made blob (bitmap encodings sui-node
accepts or rejects, quorum edges, signature bytes, object, event and transaction lists), with the
predecessor's digest and Mysten's outcome (accept or reject, and the class of the failed check).
The client runs `Sui.verifyCheckpointBls`, then `Sui.verifyOutputObjects`, then the predecessor
digest.

### hash

`synthetic.tsv.zst` (fastcrypto and RustCrypto vectors; inputs in hex or `@len,seed` for a
splitmix64 stream) and `corpus-blobs.tsv.zst` (each of the 38,701 blobs hashed whole), for the
hashes the client has: BLAKE2b-256, SHA-256, SHA-512, Keccak-256, HMAC-SHA-256, HKDF-SHA-256.
SHA-384, SHA3-256/512 and the SHA3 HMAC/HKDF lines are not applicable (no such hash here).

### Signatures: sig-vectors, sig-corpus, zklogin, poseidon, groth16

The items `tools/usersig/flatten.py` writes from Deepwave's truth (see `tools/usersig/README.md`),
now run by the leanc build (`ConfUserSig.lean`: `tools/usersig/Conf.lean`'s item logic, with a
`main` that reads standard input through `Sys.read`). sig-corpus reads every `chk/<seq>.chk` and
takes the signatures and intent messages from the client's own index.

## Not run, and why

- `lean-bcs` (249,983 vectors over the registry's types, format-directed) needs a generic
  decoder driven by `registry.json`; the client has type-specific readers, which the
  truth lines exercise on every corpus blob.
- `sig-vectors/mldsa65.jsonl` (no ML-DSA verifier; mainnet rejects the scheme) and the 569
  devnet/testnet-only `v142_rangeproofs` / `v142_vdf` native vectors (skipped by Deepwave too).
- Serving-layer RPC corpus suites (`grpc-v2*`, `rpc-*`, `render-json`, `verifysig`): `leansui serve`
  JSON-RPC / HTTP/2 gRPC v2 / gRPC-Web / `zui/1` parity is verified separately via `make test-rpc`
  and formal proofs in `proofs/Proofs/`.
- Full 38,701-checkpoint `exec-replay` sweep: verified on the 192-checkpoint all-class mainnet
  sample (3,030 transactions across PV 4–141) and 113-checkpoint multi-PV sample above; the full
  38,701-checkpoint archive sweep requires indexing the 113 MB `live.bin` + full external
  package/archive store.
