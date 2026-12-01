# Checkpoint fixtures

Mainnet checkpoints and the truth computed for them with Mysten's own code,
copied on 2026-11-27 from the Mysten-truth conformance corpus (layout in
Deepwave's CONTRACTS.md section 4, formats in
docs/CONFORMANCE.md and tools/truth/checkpoint-verify/README.md, zui at
commit c2893766). Every blob was compared by SHA-256 with its source after copying.

| seq | epoch | what | chk | binpb.zst | truth |
|---|---|---|---|---|---|
| 0 | 0 | genesis (1 tx, `Genesis`) | 642,945 | not in the corpus | 172,047 |
| 9769 | 0 | last of epoch 0 (`ChangeEpoch`, next protocol 4) | 264,202 | not in the corpus | 75,771 |
| 9770 | 1 | first of epoch 1 | 1,481 | not in the corpus | 1,702 |
| 342451157 | 1303 | ordinary (35 txs) | 410,663 | 96,073 | 79,066 |
| 342451158 | 1303 | ordinary (17 txs) | 84,804 | 29,944 | 26,061 |
| 342451159 | 1303 | ordinary (26 txs) | 136,407 | 56,737 | 44,558 |
| 342451160 | 1303 | last of epoch 1303 (`EndOfEpochTransaction`, protocol 140 to 141) | 7,597,178 | 474,481 | 641,006 |
| 342451161 | 1304 | first of epoch 1304 | 93,213 | 111,104 | 29,523 |

So 342451157 to 342451161 are five consecutive checkpoints across an epoch
change (they come from the corpus's dense window), and 9769 and 9770 are the
first epoch change, under protocol version 4.

## Files and where each came from

| here | corpus path | format |
|---|---|---|
| `chk/<seq>.chk` | `chk/<seq>.chk` | `0x01 ++ BCS(CheckpointData)`, the archive's `Blob` encoding |
| `binpb/<seq>.binpb.zst` | `binpb-done/<seq>.binpb.zst` | the S3 archive's zstd-compressed sui.rpc.v2 `Checkpoint` proto, from which zui made the `.chk` (`zui-dumper convert`). The archive's `.chk` files end at seq 330,626,113, so the corpus has protos only for later checkpoints. The archive has a proto for every seq, genesis included, but getting one means a requester-pays S3 read, which this copy did not do |
| `truth/<seq>.jsonl.zst` | `truth/checkpoint/<seq>.jsonl.zst` | `zui-dumper truth` output: a header line, then one line per BCS value with its byte range, digest, signed-message digest and canonical tree (zui docs/CONFORMANCE.md) |
| `manifest.jsonl` | the 8 matching lines of `manifest.jsonl` | truth header plus `cov`, the enum variants the checkpoint contains |
| `verify/cases.jsonl` | the lines for these seqs from `vectors/checkpoint-verify/verify/{0,1,1303,1304}.jsonl` | 339 certificate-verification cases: the real checkpoint and mutations of it (bit flips, splices, wrong committee) with the verdict Mysten's code gives |
| `verify/committees.jsonl` | the lines for epochs 0, 1, 1303, 1304 of `vectors/checkpoint-verify/committees.jsonl` | each epoch's committee: BLS public keys and stakes |

`../../data/epochs.tsv` is `epochs.jsonl` from the same corpus (sui.rpc.v2
`GetEpoch` from Mysten's archive endpoint, all 1,305 epochs 0 to 1304) as
`epoch, first, last, protocol_version`; `last` is `-` for the open epoch.

Nothing here was fetched from S3 for this repository; it is all from the existing corpus.
