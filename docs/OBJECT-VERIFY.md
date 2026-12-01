# Light-Mode Sui Object Verification (`Sui.ObjectVerify`)

Zero-trust, light-mode cryptographic verification of individual Sui objects against a
genesis-anchored validator committee chain, implemented in pure Lean 4 with zero I/O in the
verification core (`lib/Sui/ObjectVerify.lean`) and a minimal HTTP/1.1 gRPC-web client
(`lib/Net/GrpcWeb.lean`) powering `leansui verify-object`.

Designed for both native CLI/service builds (`leanc` AArch64/x86-64, official `lake`) and
browser Web Worker execution (`leanverify.wasm` in WalrusOS via the raw-bytes ABI).

---

## 1. Cryptographic Trust Chain

Nothing received from an RPC server is trusted. RPC responses act purely as untrusted data
delivery and routing hints (`previous_transaction`, `checkpoint`, `last_checkpoint`); acceptance
depends solely on the following cryptographic chain anchored to the hard-coded mainnet genesis
checkpoint digest (`35834a8ac17ca48fb14ac8f99c17c98747e95dd07294ae41a46b382246a4499b`):

1. **Genesis -> Epoch `E` Committee Chain (`TrustedCommittee`)**
   - `data/epochs/mainnet.epochs` contains the genesis checkpoint (`0.chk`) and every
     end-of-epoch certified `CheckpointSummary`.
   - `Walk.genesis` verifies `BLAKE2b-256("CheckpointSummary::" ++ genesis_summary) == mainnetGenesisDigest`,
     verifies the genesis transaction, effects, output objects (including `0x5` `SuiSystemState`),
     extracts epoch 0's validator committee, and checks its BLS12-381 quorum certificate.
   - Each epoch transition `e -> e + 1` verifies that an end-of-epoch `CheckpointSummary` for
     epoch `e` carries a valid BLS12-381 aggregate signature (min-sig: G1 signature, G2 public
     keys, DST `BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_`) over
     `0x02 0x00 0x00 ++ summary_bcs ++ u64le(epoch)` from signers whose total voting power in
     committee `e` is `>= 6,667 / 10,000` (supermajority `>= 2/3`), then extracts
     `EndOfEpochData.next_epoch_committee`, enforces `Committee::new` invariants (sorted unique
     keys, total voting power `== 10,000`), and decompresses every G2 public key on the curve.
   - The resulting `TrustedCommittee` for epoch `E` serializes to a compact 12.8 KB binary
     state (`SUITC001`) so clients verify from genesis once and advance one epoch per day via
     `TrustedCommittee.advance` / `TrustedCommittee.advanceFromProto`.

2. **Checkpoint Certificate Verification (Step 1)**
   - Validates `CheckpointSummary` and `AuthorityStrongQuorumSignInfo` strictly under Sui BCS
     rules (`Sui.Types.checkpointSummary`, `Sui.Types.quorumSignInfo`, roaring bitmap validity).
   - Verifies `summary.epoch == sig.epoch == trustedCommittee.epoch`.
   - Runs real BLS12-381 aggregate pairing verification against the trusted committee `E` and
     requires `>= 6,667 / 10,000` stake.

3. **Checkpoint Contents Binding (Step 2)**
   - Computes `BLAKE2b-256("CheckpointContents::" ++ contents_bcs)` and requires equality with
     `summary.content_digest` *before* trusting/parsing `contents_bcs` (so any tampered byte in
     contents yields `ContentDigestMismatch`).
   - Validates `contents_bcs` as `CheckpointContents` (V1 or V2).

4. **Transaction Effects Inclusion & Digest Binding (Steps 3–4)**
   - Computes `actualEffectsDigest = BLAKE2b-256("TransactionEffects::" ++ effects_bcs)` and
     locates `(certifiedTxDigest, actualEffectsDigest)` inside `CheckpointContents` (V1 or V2).
   - Distinguishes `EffectsDigestMismatch` (the transaction is in the checkpoint, but
     `effects_bcs` hashes to a different digest) from `TxNotInCheckpoint` (the transaction is
     not in the checkpoint at all).
   - Strictly validates `effects_bcs` (`Sui.Types.effects`, V1 or V2) and verifies
     `effects.transaction_digest == certifiedTxDigest`.

5. **Output Object Inclusion & Digest Binding (Steps 5–6)**
   - Strictly validates `object_bcs` (`Sui.Types.object`, supporting both `Data::Move` and
     `Data::Package`) and parses `(id, version, owner, ownerBcs, typeTag, bcsContents,
     previousTransaction, storageRebate, hasPublicTransfer)`.
   - Optionally enforces caller-supplied `expectedObjectId` (`ObjectIdMismatch`) and
     `expectedVersion` (`VersionMismatch`).
   - Extracts all created, mutated, and unwrapped output entries from `effects_bcs` (handling
     both **TransactionEffects V1** `created`/`mutated`/`unwrapped` and **TransactionEffects V2**
     `changed_objects` `ObjectWrite` + `PackageWrite` + `lamport_version`).
   - Requires the object's `id` to appear as an output (`ObjectNotInEffects`), its `version`
     to match (`VersionMismatch`), `BLAKE2b-256("Object::" ++ object_bcs)` to equal the
     effects' `objectDigest` (`ObjectDigestMismatch`), `object.previous_transaction` to equal
     `certifiedTxDigest` (`PrevTxMismatch`), and `object.owner` BCS to match the effects'
     output owner (or `Owner::Immutable` for `PackageWrite`, else `OwnerMismatch`).

---

## 2. Pure Lean API (`lib/Sui/ObjectVerify.lean`)

`lib/Sui/ObjectVerify.lean` imports only `Sui.Bundle`, `Encoding.Protobuf`, and
`Encoding.Base58` — **zero I/O**, **zero networking**, **zero Move VM dependency** — so it
compiles cleanly to native code (`leanc`), official Lean 4 (`lake`), and wasm32 (W1).

### Core Types

```lean
structure TrustedCommittee where
  prepared          : PreparedCommittee
  certifiedAtSeq    : UInt64
  certifiedAtDigest : ByteArray

inductive VerifiedOwner where
  | addressOwner (addr : ByteArray)
  | objectOwner (id : ByteArray)
  | shared (initialSharedVersion : UInt64)
  | immutable
  | consensusAddressOwner (startVersion : UInt64) (addr : ByteArray)
  | party (startVersion : UInt64) (raw : ByteArray)

structure VerifiedObject where
  id                  : ByteArray     -- 32 bytes
  version             : UInt64
  digest              : ByteArray     -- 32 bytes (BLAKE2b-256 of "Object::" ++ objectBcs)
  owner               : VerifiedOwner
  ownerBcs            : ByteArray
  typeTag             : String        -- canonical Move type string, or "package"
  bcsContents         : ByteArray     -- MoveObject.contents or MovePackage bytes
  previousTransaction : ByteArray     -- 32 bytes
  storageRebate       : UInt64
  hasPublicTransfer   : Bool
  isPackage           : Bool
  checkpointSeq       : UInt64
  epoch               : UInt64

inductive ObjectVerifyError where
  | parseError (detail : String)                           -- code 1
  | epochMismatch (committeeEpoch checkpointEpoch : UInt64)-- code 2
  | badCertificate (verdict : Verdict)                     -- code 3
  | notEndOfEpoch (checkpointSeq : UInt64)                 -- code 4
  | badNextCommittee (errCode : Nat)                       -- code 5
  | invalidCommitteeKey (epoch : UInt64)                   -- code 6
  | contentDigestMismatch                                  -- code 7
  | txNotInCheckpoint                                      -- code 8
  | effectsDigestMismatch                                  -- code 9
  | effectsTxMismatch                                      -- code 10
  | objectNotInEffects                                     -- code 11
  | versionMismatch (expected actual : UInt64)             -- code 12
  | objectIdMismatch                                       -- code 13
  | objectDigestMismatch                                   -- code 14
  | prevTxMismatch                                         -- code 15
  | ownerMismatch                                          -- code 16
```

### Primary Functions

| Function | Signature | Purpose |
|---|---|---|
| `TrustedCommittee.fromBundle` | `Bundle -> ByteArray -> CommitteeStepResult` | Walk genesis bundle to latest epoch with full BLS12-381 verification |
| `TrustedCommittee.fromBundleAtEpoch` | `Bundle -> ByteArray -> UInt64 -> CommitteeStepResult` | Walk genesis bundle up to target epoch `E` |
| `TrustedCommittee.advance` | `TrustedCommittee -> ByteArray -> ByteArray -> CommitteeStepResult` | Advance `E -> E+1` from end-of-epoch `summaryBcs`, `sigBcs` |
| `TrustedCommittee.advanceFromProto` | `TrustedCommittee -> ByteArray -> CommitteeStepResult` | Advance `E -> E+1` directly from `GetCheckpointResponse` / `Checkpoint` protobuf |
| `TrustedCommittee.encode` / `decode` | `TrustedCommittee -> ByteArray` / `ByteArray -> Option TrustedCommittee` | Persist/reload `SUITC001` committee state (validates total stake + G2 curve points) |
| `verifyObject` | `TrustedCommittee -> ByteArray -> ByteArray -> ByteArray -> ByteArray -> ByteArray -> Option ByteArray -> Option UInt64 -> ObjectVerifyResult` | Verify object from raw BCS `(summary, sig, contents, effects, object)` |
| `verifyObjectFromProto` | `TrustedCommittee -> ByteArray -> ByteArray -> ByteArray -> Option ByteArray -> Option UInt64 -> ObjectVerifyResult` | Verify object from `GetCheckpointResponse`/`Checkpoint` proto + `effectsBcs` + `objectBcs` |
| `unwrapCheckpointProto` | `ByteArray -> ProtoCheckpointParts` | Unwrap `GetCheckpointResponse` or `Checkpoint` protobuf into BCS parts |
| `unwrapObjectProto` | `ByteArray -> Option ByteArray` | Unwrap `GetObjectResponse` or `Object` protobuf into `Object` BCS |
| `unwrapTransactionProto` | `ByteArray -> Option (UInt64 × ByteArray)` | Unwrap `GetTransactionResponse` or `ExecutedTransaction` into `(checkpointSeq, effectsBcs)` |

### Raw-Bytes ABI for wasm32 (`leanverify.wasm`)

All integers are little-endian. Length-prefixed byte chunks use `u32 LE` length followed by raw bytes.

1. **Persisted Committee State (`SUITC001`)**:
   ```
   "SUITC001" (8)
   epoch (u64 LE) | certifiedAtSeq (u64 LE) | certifiedAtDigest (32) | memberCount (u32 LE)
   repeat memberCount: pubkey (96, compressed G2) | stake (u64 LE)
   ```
   Size for 123 mainnet validators: `60 + 123 * 104 = 12,852 bytes`.

2. **`bootstrapCommitteeBytes : ByteArray -> ByteArray`**
   - Input: raw `mainnet.epochs` bundle bytes.
   - Output: `0x00 ++ u32le(len) ++ SUITC001`, or `errCode (u8) ++ u32le(msgLen) ++ msgUTF8`.

3. **`advanceCommitteeBytes : ByteArray -> ByteArray`**
   - Input (`SUICA001`):
     ```
     "SUICA001" (8) | flags (u8: bit 0 = checkpointIsProto)
     len+committeeBytes | len+summaryOrProtoBytes | len+sigBytes
     ```
   - Output: `0x00 ++ u32le(len) ++ nextSUITC001`, or `errCode (u8) ++ u32le(msgLen) ++ msgUTF8`.

4. **`verifyObjectBundleBytes : ByteArray -> ByteArray`**
   - Input (`SUIOV001`):
     ```
     "SUIOV001" (8) | flags (u8: bit 0 = hasExpId, bit 1 = hasExpVer, bit 2 = checkpointIsProto)
     len+committeeBytes | len+summaryOrProtoBytes | len+sigBytes | len+contentsBytes
     len+effectsBytes | len+objectBytes
     [if bit 0]: expectedObjectId (32)
     [if bit 1]: expectedVersion (u64 LE)
     ```
   - Output on error: `errCode (1..16) ++ u32le(msgLen) ++ msgUTF8`.
   - Output on success:
     ```
     0x00 (1) | id (32) | version (u64) | digest (32) | checkpointSeq (u64) | epoch (u64)
     previousTx (32) | storageRebate (u64) | flags (u8: bit 0 = isPackage, bit 1 = hasPublicTransfer)
     len+ownerBcs | len+typeTagUTF8 | len+bcsContents
     ```

---

## 3. gRPC-Web Wire Protocol (`lib/Net/GrpcWeb.lean`)

`lib/Net/GrpcWeb.lean` speaks `application/grpc-web+proto` over HTTP/1.1 + TLS 1.3 via
`lib/Net/Https.lean` (no HTTP/2 framing required; works against both CORS-open Sui mainnet
endpoints `https://fullnode.mainnet.sui.io` and `https://rpc.tide.ad`):

- **HTTP Request**:
  ```
  POST /sui.rpc.v2.LedgerService/<Method> HTTP/1.1
  Host: <host>
  Content-Type: application/grpc-web+proto
  X-Grpc-Web: 1
  Content-Length: <5 + payload.size>
  Accept: application/grpc-web+proto
  Connection: keep-alive

  0x00 || u32be(payload.size) || <protobuf payload>
  ```
- **HTTP Response**: concatenated frames `flag (u8) || u32be(len) || data[len]`:
  - `flag = 0x00`: uncompressed protobuf response message
  - `flag = 0x80`: trailers (`grpc-status: 0\r\ngrpc-message: ...\r\n`)
- **RPCs & Minimal FieldMasks (`google.protobuf.FieldMask { 1: repeated string paths }`)**:
  - `GetObject`: req `{ 1: object_id (string), 2?: version (u64), 3: FieldMask(["bcs"]) }` -> `Object.bcs.value`
  - `GetTransaction`: req `{ 1: digest (base58), 2: FieldMask(["checkpoint", "effects.bcs"]) }` -> `(checkpoint, effects.bcs.value)`
  - `GetCheckpoint`: req `{ 1: sequence_number (u64), 3: FieldMask(["summary.bcs", "signature", "contents.bcs"]) }` (or `["summary.bcs", "signature"]` for epoch handoffs) -> `GetCheckpointResponse`
  - `GetEpoch`: req `{ 1: epoch (u64), 2: FieldMask(["epoch", "first_checkpoint", "last_checkpoint"]) }` -> `last_checkpoint` hint for advancing past `data/epochs/mainnet.epochs`

Total wire transfer per warm verified object: **~5.5–7.5 KB** (vs ~180 KB–1 MB for a full
checkpoint download).

---

## 4. Live Mainnet Verification Outputs

Measured 2026-11-28 on Apple Silicon (`build/leansui-arm64`) against live Sui Mainnet
(epoch 1326, automatically advancing 2 epochs past the bundled epoch 1324 via live
end-of-epoch BLS12-381 handoffs at checkpoints `349941464` and `350298022`):

### Cold start (genesis walk + 2 live BLS epoch handoffs, saving `--state`) — Computer NFT

```text
$ build/leansui-arm64 verify-object 0x9ca5cd4b906a533ede9945dc5c3c3f1f2212b8d7dc9eabe9dd6a7c6e2e811e41 --state /tmp/committee.bin
rpc          https://fullnode.mainnet.sui.io
committee    epoch 1326 (123 validators, certified at checkpoint 350298022) via genesis bundle data/epochs/mainnet.epochs -> epoch 1324 + 2 live end-of-epoch BLS handoff(s) (1324 -> 1326)
object       0x9ca5cd4b906a533ede9945dc5c3c3f1f2212b8d7dc9eabe9dd6a7c6e2e811e41
version      1115932447
digest       DeivVrv9aGELomps5sc3w88qJpbPPxTm5muFxhQ3Mhsz (0xbbf62284308e7ba3f091fb421a8ac029e0524e073b2e7061bfc6efd17f8b914d)
type         0x75e5db3ffac98562781cb57b2039ab6bb8de4038168f4d2457a82cc4fca72916::computer::Computer
owner        AddressOwner(0x27cba495cbb84791511bc415b79c6f19509b07e9dcff4e7147c1a8eb381758e6)
previous_tx  DumUMMfBFKyc7QymgMtoJ8yWHXTwoqPaoeNbsJzevNQz
checkpoint   350343518 (epoch 1326, BLS12-381 quorum verified)
bytes        object 605 B, contents 467 B, effects 2383 B, checkpoint proto 4951 B
timings      fetch 360 ms, committee 686 ms (advances: 2), verify 2 ms, total 1049 ms
result       VERIFIED
```

### Warm `--state` (12,852-byte persisted committee) — Summary across all 6 live mainnet objects

| Object | RPC | Version | Digest (Base58) | Checkpoint | Pure Verify | Total |
|---|---|---|---|---|---|---|
| Computer NFT (`0x9ca5...1e41`) | `fullnode.mainnet.sui.io` | `1115932447` | `DeivVrv9aGELomps5sc3w88qJpbPPxTm5muFxhQ3Mhsz` | `350343518` (ep 1326) | `2 ms` | `1049 ms` (cold) |
| Shared Vault (`0xaf54...2281`) | `rpc.tide.ad` | `1115932932` | `3WcALFS3KaQzWP8TdKepWqaSTTZNBiuggWGqyHgveqLV` | `350361596` (ep 1326) | `3 ms` | `748 ms` (warm) |
| WalrusOS Registry (`0x4f86...2ea4`) | `fullnode.mainnet.sui.io` | `1115932447` | `9ko7xM3uxJw1KedaNEeAj74hogG4kgytXepZ5DswZkm7` | `350343518` (ep 1326) | `2 ms` | `441 ms` (warm) |
| Walrus Blob (`0xb522...7235`) | `rpc.tide.ad` | `1115865218` | `13XpUiqhTVdwcCCziy7GcTAoXzxYGVgFYnKvWSGMy2uY` | `350309895` (ep 1326) | `3 ms` | `517 ms` (warm) |
| Walrus System (`0x2134...ddd2`) | `fullnode.mainnet.sui.io` | `1115933033` | `jgCEMt6oZiGRhAESZWHaEg3SFdb5stpqgRj3bXYy95Q` | `350365107` (ep 1326) | `2 ms` | `376 ms` (warm) |
| WalrusOS Package (`0x75e5...2916`) | `fullnode.mainnet.sui.io` | `1` | `AmAZEcaDgGC6ddhDmpjHwYLHsjdU1EZ6pGAyxCAcNqyB` | `350343332` (ep 1326) | `2 ms` | `1202 ms` (cold) |

Pure cryptographic verification (BLS12-381 aggregate pairing + BLAKE2b-256 digests + strict BCS
parsing + effects/object binding) consistently takes **2–3 ms** natively.

---

## 5. Offline Test Suite (`make test-objverify`)

`tests/sui_objverify.lean` (expected output in `tests/expected/sui_objverify.txt`, offline real
mainnet fixtures in `tests/fixtures/objverify/`) verifies both `leanc` native output and
official Lean 4 (`lake env lean --run`) agree byte-for-byte on:

- **Positive checks**:
  - Genesis checkpoint (`0.chk`, **Effects V1**) verifying `0x5` `SuiSystemState`
  - BCS end-of-epoch handoff (`epoch 0 -> 1` at checkpoint `9769`)
  - `SUITC001` encode/decode round-trip + corruption refusals (bad magic, truncated, bad total stake, invalid G2 key)
  - Protobuf end-of-epoch handoffs (`epoch 1324 -> 1325` via `advanceFromProto`, `1325 -> 1326` via raw-bytes ABI `advanceCommitteeBytes`)
  - Effects V2 proofs for Computer NFT (`verifyObject` BCS, `verifyObjectFromProto`, `verifyObjectBundleBytes`), Shared Vault, and Walrus Blob
- **Negative refusal matrix**:

| Tamper / Attack Vector | Expected Refusal | ABI Code |
|---|---|---|
| Flipped bit in object Move payload (`contents`) — Effects V1 & V2 | `ObjectDigestMismatch` | `14` |
| Flipped bit in object `storage_rebate` | `ObjectDigestMismatch` | `14` |
| Tampered `version` inside object BCS — Effects V1 & V2 | `VersionMismatch` | `12` |
| Caller `expectedVersion` disagrees with verified object | `VersionMismatch` | `12` |
| Cross-transaction stale/newer version (Vault v1115932932 vs creation tx v1115932447) | `VersionMismatch` | `12` |
| Caller `expectedObjectId` disagrees with verified object | `ObjectIdMismatch` | `13` |
| Unrelated object not written by effects (Blob object vs Computer effects) | `ObjectNotInEffects` | `11` |
| Flipped bit in `TransactionEffects` BCS | `EffectsDigestMismatch` | `9` |
| Wrong effects paired with an object whose tx is in the checkpoint | `EffectsDigestMismatch` | `9` |
| Transaction & effects from a different checkpoint | `TxNotInCheckpoint` | `8` |
| Flipped bit in `CheckpointContents` BCS | `ContentDigestMismatch` | `7` |
| Flipped bit in 48-byte BLS12-381 aggregate signature | `BadCertificate` | `3` |
| Flipped bit in `CheckpointSummary` BCS | `BadCertificate` | `3` |
| Insufficient stake (single-signer roaring bitmap) | `BadCertificate` | `3` |
| Wrong-epoch committee (epoch 1324 committee vs epoch 1326 checkpoint) | `EpochMismatch` | `2` |
| Non-end-of-epoch checkpoint passed to `TrustedCommittee.advanceFromProto` | `NotEndOfEpoch` | `4` |
| Truncated / corrupt `Object` or `CheckpointSummary` BCS | `ParseError` | `1` |
