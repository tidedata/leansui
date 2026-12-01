# leansui on mainnet

This file has the numbers from `leansui` running against Sui mainnet on 2026-11-27 (UTC): the
bundle walk from genesis, a catch-up benchmark, three 30-minute live follows at the tip, `--metrics`
and `--json`, and `leansui checkpoint`. It also has a 10,000-checkpoint run over Deepwave's corpus on
local disk archive and a replay of an epoch change from the bucket. Deepwave's published numbers are in the
last section for comparison. Every command is listed below.

A checkpoint is accepted only after all of these pass:

- the BLS quorum certificate
- the chain link to the previous checkpoint
- the contents digest
- every transaction, effects and events digest
- the output objects
- **every user signature**: Ed25519, secp256k1, secp256r1, MultiSig, zkLogin and passkey, with
  sui-node's verdicts (`Sui.UserSig`)

The last check goes beyond Deepwave's verify mode, which only decodes user
signatures. The sections below explain how it is wired in.

## Machine and build

| | |
|---|---|
| machine | Apple M6 (12 cores, 32 GB RAM) |
| network | home connection; to the bucket's front end about 20 to 30 ms for TCP, 90 to 260 ms until the first byte of an object (curl) |
| compiler | `leanc` built from `leanc/*.c` with Apple clang 21.0.0 (`cc -std=gnu11 -O2 -DLEANC_HOSTED -fno-builtin`, the `build/leanc-host` recipe) |
| client | `leanc-host --target arm64-macos -I rt -I lib -I client -o leansui client/Main.lean`: an arm64 Mach-O, 1.4 MB |
| intrinsics | everything `Fast` has on AArch64, chosen at run time: FEAT_SHA256/SHA512 routines, the BLAKE2b routine, the BLS12-381 and Ed25519 field routines, NEON lanes (`leansui cpu`: wide, sha, quick) |
| commits | bundle, catch-up, the 10,000-checkpoint corpus run and live run 1: `6b5c9ca`. Live run 2 and the epoch replay: `5e11667`, which adds the stall hedge (`7d938ca`). Live run 3, the alias re-run and the `--json` check: `7b30fe8`, which adds address aliases. The last change, `2e4d934`, only caps the reported lag percentiles |

The same source also compiles for x86_64-macos, x86_64-linux and arm64-linux, and
`tests/follow_dir.sh` passes with the x86-64 build under Rosetta. Only the arm64 build was run
against mainnet.

## 1. `leansui bundle`: every committee from genesis

```sh
leansui bundle --walkers N        # data/epochs/mainnet.epochs: genesis + 1,324 end-of-epoch certificates
```

| walkers | walk (3 runs) | wall (`time`) | CPU (user) |
|---|---|---|---|
| 1 (in order) | 1,344 / 1,329 / 1,322 ms (about 1.0 ms per certificate) | 1.32 to 1.47 s | 1.31 to 1.34 s |
| 4 | 404 / 419 / 404 ms | 0.40 to 0.42 s | 1.58 to 1.62 s |
| 8 (default) | 257 / 273 / 270 ms | 0.25 to 0.27 s | 1.93 to 1.95 s |
| 12 | 230 / 232 / 226 ms | 0.22 to 0.23 s | 2.28 to 2.29 s |
| 16 | 220 / 224 / 237 ms | 0.22 to 0.23 s | 2.30 to 2.34 s |

The walk checks 1,325 certificates and 1,325 pairings, and the result is VALID: the last epoch,
1323, ended at checkpoint 349,585,156 with digest `7P2NGYMN…3rqFH`, and the next committee has
123 members. The follower runs the same walk in `min(verify tiles, 64)` processes while its
first fetches are in flight, and commits nothing until the walk passes.

## 2. Catch-up from tip − 20,000

```sh
TIP=349874390        # leansui checkpoint, 2026-11-27 19:34:58 UTC
leansui follow --from $((TIP-20000)) --to $TIP --plain --fetch-tiles 8 --verify-tiles 4 --window 256 \
  --json-file catchup20k.json
```

The run was wrapped in a sampler (`ps` once a second over the session, plus
`getrusage(RUSAGE_CHILDREN)` at the end, which includes every tile the supervisor reaped).

| | |
|---|---|
| checkpoints | 20,001 (349,854,390 to 349,874,390), all in epoch 1324 |
| transactions | 741,213 |
| wall | 358.4 s, including about 3 s of startup (bundle walk 445 ms with 4 walkers; JWK set 278 ms) |
| **checkpoints/s** | **55.8** |
| **transactions/s** | **2,068** |
| CPU | 241.4 s (235.4 user, 6.0 system): **12.1 ms per checkpoint**, 326 µs per transaction, about 0.67 cores |
| user signatures | 534,806 checked (Ed25519 531,827, secp256k1 1,239, secp256r1 178, MultiSig 1,174, zkLogin 388); 0 failed |
| refused | 0 |
| fetch | 20,001 GETs, 2.01 GB compressed (100 KB average), mean 142.8 ms per request; **8 TLS connections for the whole run** (each reused for about 2,500 requests); 0 retries, 0 errors |
| RSS | largest process 49.6 MB (the supervisor, 42.9 MB at the end); sum over the 13 processes 222 MB after 50 s and 304 MB at the end (the sum counts the shared rings in every process that touches them) |

Verify time per checkpoint, averaged over the 20,001:

| zstd | protobuf to blob | decode | BLS certificate | digests and objects | user signatures | total |
|---|---|---|---|---|---|---|
| 4.40 ms | 1.05 ms | 0.34 ms | 1.01 ms | 0.42 ms | 3.63 ms | 10.85 ms |

**Tile counts.** Each configuration in the sweep took 2,000 checkpoints from its own range
(349,780,000 + 2,000·k), so that the front end's cache could not favour a later run:

| fetch × verify | wall | checkpoints/s | CPU | mean GET |
|---|---|---|---|---|
| 8 × 1 | 47.8 s | 41.8 | 24.1 s | 187 ms |
| 8 × 2 | 45.8 s | 43.6 | 26.5 s | 179 ms |
| **8 × 4** | **42.7 s** | **46.8** | 23.9 s | 167 ms |
| 8 × 8 | 42.7 s | 46.8 | 24.2 s | 163 ms |
| 6 × 4 | 56.0 s | 35.7 | 26.4 s | 161 ms |
| 4 × 4 | 80.7 s | 24.8 | 34.5 s | 158 ms |

Throughput scales with fetch tiles and barely with verify tiles. The verify tiles are 12 to 17%
busy each, and the fetch tiles use about 1 ms of CPU per checkpoint. **Catch-up from the public
bucket is bound by the number of connections times the time until the first byte.** At most 8
connections are allowed, and the front end takes about 100 ms before the first byte of each
object, so the ceiling is about 50 to 56 checkpoints/s. HTTP/1.1 pipelining does not get around
it: eight pipelined GETs on one connection took 1.74 to 1.81 s, against 1.43 to 1.51 s one at a
time, so the front end serialises them (`pipe.py`, two runs). Without the network the same binary
verifies about 820 checkpoints/s (§5).

## 3. Live at the tip, 30 minutes

```sh
leansui follow --plain --duration 1800 --metrics 127.0.0.1:9184 --json-file state.json
#   default tiles: 4 fetch, 4 verify, window 64, poll 100 ms
# alongside: curl /metrics and /summary.json every 60 s; `leansui checkpoint` at minute 15
```

Tip lag is the wall clock when a checkpoint is accepted minus its timestamp. It is recorded for
every checkpoint accepted after the first one within 10 s of the clock, in 10 ms buckets, so the
percentiles below are bucket upper edges.

### Run 1: 19:41:11 to 20:11:15 UTC, commit `6b5c9ca`

| | |
|---|---|
| checkpoints accepted | 7,427 (349,875,942 to 349,883,368), 4.1 per second |
| transactions | 255,886 |
| **verification failures** | **0 refused**; 0 user-signature failures; 0 checked again |
| user signatures | 177,255 checked: Ed25519 176,501, secp256k1 316, secp256r1 64, MultiSig 290, zkLogin 83, passkey 1 |
| **tip lag** | **p50 740 ms, p90 2,010 ms, p99 8,930 ms, max 13,484 ms** (7,427 samples) |
| CPU | 311.9 s (274.8 user, 37.1 system) over 1,804 s: **0.17 cores**, 42 ms per checkpoint |
| RSS | supervisor 33.0 MB at the start, 41.0 MB at 2 min, 41.7 MB at the end. Sum over the processes 136 MB at 2 min, 177 MB at 10 min, 192 MB at the end |
| connections | 4 (one per fetch tile) for the whole run; 0 retries on a fresh connection; 2 network errors |
| requests | 20,769 GETs: 7,427 checkpoints and 13,340 polls of the next sequence number that were not there yet (404) |

**What broke: two stalls.** Each of the 2 network errors was a request that got no answer on a
kept-alive connection. The fetch tile waited its full 15 s timeout, and the chain waited with it:
the lag climbed to 13.5 s, then everything queued behind it was accepted at once. These two
events alone produced the p90 and p99.

The fix is in `7d938ca`. When the next checkpoint to commit has been with one fetch tile for
1.5 s (requests normally take 50 to 300 ms), the supervisor asks another tile for it too
(`Sched.hedge`), and the first answer wins.

**CPU at the tip is about 3.5× catch-up per checkpoint.** Every stage is slower by about the same
factor: zstd 19.0 ms against 4.4, user signatures 6.2 against 3.6, BLS 2.4 against 1.0. This
points to the processor rather than the work. A process that sleeps between checkpoints most
likely runs on the efficiency cores or at a low clock under macOS's scheduler. That is an
inference; QoS classes were not tried.

### Run 2: 20:21:22 to 20:51:26 UTC, commit `5e11667` (with the hedge)

| | |
|---|---|
| checkpoints accepted | 7,433 (349,885,895 to 349,893,327) |
| transactions | 239,637 |
| **verification failures** | **0 refused**; 0 user-signature failures; 0 checked again |
| user signatures | 160,505 checked: Ed25519 159,784, secp256k1 210, secp256r1 62, MultiSig 301, zkLogin 148 |
| **tip lag** | **p50 720 ms, p90 890 ms, p99 1,660 ms, max 2,427 ms** (7,433 samples) |
| CPU | 307.2 s (269.6 user, 37.6 system) over 1,804 s: **0.17 cores**, 41 ms per checkpoint |
| RSS | supervisor 33.3 MB at the start, 41.3 MB at 2 min, 41.9 MB at 25 min and at the end. Verify tiles 10.5 MB each at 30 s, 18.7 to 21.5 MB at 6.5 min, 22.7 to 23.2 MB at the end. Fetch tiles 6.0 MB at 30 s, 10.3 MB at the end. Sum 137 MB at 2 min, 169 MB at the end |
| connections | 4 for the whole run; 0 retries on a fresh connection; 1 network error; **54 hedged requests** (a stalled request for the next checkpoint asked of a second tile) |
| requests | 20,896 GETs: 7,487 hits (7,433 checkpoints and 54 hedged duplicates), 13,408 polls that were not there yet |
| `leansui checkpoint` at minute 15 | checkpoint 349,889,615, VALID: 80 of 123 validators (stake 6,816), 39 transactions, 26 signatures of 25 user transactions, the link to 349,889,614 fetched and hashed |

With the hedge, the worst lag fell from 13.5 s to 2.4 s and p99 from 8.9 s to 1.7 s. The p50 is
the bucket's own delay: Deepwave measured objects appearing in S3 at p50 558 ms after their
timestamp. On top of that come the 100 ms poll and one GET of about 56 ms.

**Memory.** The supervisor is flat: 41.3 MB at 2 min, 41.9 MB at the end, unchanged over the
last 6 minutes. The tiles grow, and the growth slows down. `vmmap` of a verify tile during a
catch-up showed 18.8 MB resident in shared mappings (the rings), 18.5 MB private (Lean's heap and
stack), and 15.2 MB copy-on-write pages inherited at `fork` (the bundle, the committee).

The rings are 4 slots of 4 MiB per fetch-to-verify pair, so 64 MiB per verify tile with 4 fetch
tiles. A slot's pages stay resident once a large checkpoint has passed through it, so the shared
part can grow up to that bound as larger checkpoints arrive. That is the likely source of the
tiles' growth. It is an inference: the private and shared parts were not sampled over a whole
live run. A run of hours would settle whether the tiles level off.

### Run 3: 21:14:08 to 21:44:12 UTC, commit `7b30fe8` (hedge and address aliases)

| | |
|---|---|
| checkpoints accepted | 7,451 (349,898,966 to 349,906,416) |
| transactions | 233,309 |
| **verification failures** | **0 refused**; 0 user-signature failures; 0 checked again |
| user signatures | 155,850 checked: Ed25519 154,918, secp256k1 249, secp256r1 212, MultiSig 335, zkLogin 136 |
| address aliases | one signer, in checkpoint 349,902,955, signed through an alias whose AddressAliases version was written before the run. It was reported, counted and kept; its membership was not checked (see the address-alias section) |
| **tip lag** | **p50 720 ms, p90 860 ms, p99 1,650 ms, max 3,134 ms** (7,451 samples) |
| CPU | 303.6 s (266.1 user, 37.5 system) over 1,803 s: **0.17 cores**, 41 ms per checkpoint |
| RSS | supervisor 37.2 MB at 1 min, 41.6 MB at the end (41.2 MB at 2 min). Verify tiles 12.4 to 17.3 MB at 1 min, 22.0 to 29.2 MB at the end. Fetch tiles 6.8 to 7.0 MB at 1 min, 8.9 to 10.4 MB at the end. Sum 140 MB at 2 min, 175 MB at the end |
| connections | 4 for the whole run; 0 retries; 0 network errors; 26 hedged requests |
| requests | 20,991 GETs: 7,477 hits, 13,514 polls that were not there yet |
| `leansui checkpoint` at minute 15 | checkpoint 349,902,692, VALID: 85 of 123 validators (stake 6,713), 29 transactions, 17 signatures of 17 user transactions |

### `--metrics` and `--json`

- `/metrics` was scraped 29 times in run 1 (once a minute while the follower ran). Every scrape
  had 38 metrics, each with its `# HELP` and `# TYPE` lines, and no counter ever went down
  (checked with a script). Among them are `leansui_checkpoint`, the `leansui_tip_lag_*_ms`
  percentiles, `leansui_user_signatures_total`, `leansui_user_signature_failures_total`,
  `leansui_connections_total` (4 throughout), `leansui_fetch_retried_total`,
  `leansui_fetch_hedged_total`, `leansui_jwk_generation`, the per-stage time totals, and
  `leansui_ring_full_total` (0).
- `/summary.json` and the `--json-file` were valid JSON every time (Python `json.load`). They hold
  the checkpoint (sequence number, digest in base58 and hex, timestamp), `tipLagMs`
  {samples, p50, p90, p99, max}, `userSignatures` {checked, byScheme, jwkGeneration, jwkAtStart,
  …}, and `fetch` {connections, retriedOnFreshConnection, hedged, …}.
- `--json` (`leansui follow --json --duration 20`, after run 3): stdout was one valid JSON
  document, with the same keys as `/summary.json`, for 86 checkpoints, 0 refused. The status
  lines and the closing summary went to stderr, and the exit status was 0. The document showed
  `tipLagMs` p99 1,680 ms with max 1,670 ms: a percentile is a bucket's upper edge. Percentiles
  are now capped at the largest lag (`2e4d934`). A second 15 s run after the fix gave p99 1,747,
  max 1,747.

### `leansui checkpoint` on a live checkpoint

It was run during live run 1, at 19:56 UTC:

```
leansui: newest checkpoint: 349879656 (16 probes, 1248 ms)
leansui: JWK set for zkLogin: 62 keys, authenticated: written by end of epoch 1323 (349585156); updated by checkpoint 349585158 (3 checkpoints, 312 ms)
checkpoint   349879656 (from https://checkpoints.mainnet.sui.io)
epoch        1324
digest       A64fGXANYNatxU5ovKpFn1zq85bCsDhFs3nJMvukyuMf (87053979dd1ffa30ab8fdd8e38ad756784b314455c3561fcf8baebda6e66b72e)
previous     5Mv53W7h2MYztWEUxEBFz9jYtRf1fktPKvfvWJoUxFrH = checkpoint 349879655's summary digest (fetched and hashed)
time         2026-11-27 19:56:12.997 UTC
certificate  80 of 123 validators, stake 6,785 of 10,000 (quorum 6,667), BLS aggregate signature over the summary
committee    epoch 1324: genesis anchor; bundle walk 1325 certificates (8 walkers, done 2105 ms after start)
contents     26 transactions, 6,807,980,074 since genesis
objects      85 output objects
sizes        66,095 bytes compressed proto, 191,253 as a blob
user sigs    15 signatures of 15 user transactions, protocol 142; JWK set 62 keys, authenticated: …
timing       fetch 157 ms, zstd 5.7, convert 0.5, decode 0.1, bls 0.8, digests and objects 0.2, user signatures 1.3 ms (verify 3 ms in all)
checks       decode, epoch, signer bitmap, quorum, BLS certificate, contents digest, every transaction, effects and events digest, output objects, every user signature: all passed
result       VALID
```

## 4. An epoch change from the bucket, with user signatures

Mainnet's next epoch change was expected around 00:05 UTC on 2026-11-28, outside these runs. To
check the follower across one, the last one was replayed from the bucket over the network:

```sh
leansui follow --from 349585100 --to 349585300 --plain --verbose
```

```
leansui: JWK set for zkLogin: 63 keys, authenticated: …; updated by checkpoint 349229179 (3 checkpoints, 603 ms)
leansui: starting at checkpoint 349585100, epoch 1323, committee of 123 (genesis anchor)
checkpoint 349585156 changed the JWK set: 63 keys for epoch 1323
accepted 349585156 epoch 1323 11 txs digest 7P2NGYMNJVvkW8VRyE5UVrqSxetWiFD9BUKWFLk3rqFH
epoch 1323 ended at checkpoint 349585156: committee 1324 installed (123 members)
accepted 349585157 epoch 1324 353 txs digest 5vXUffAkLUavBDtTozqGseLxJjAnJQWYySreJDyKjBis
checkpoint 349585158 changed the JWK set: 62 keys for epoch 1324
accepted 201 checkpoints (349585100 to 349585300), 7382 transactions, epochs 1323 to 1324, refused 0,
  user signatures 6041 checked (ed25519 5943, secp256k1 95, zklogin 3), 0 refusals for a user signature
```

The end-of-epoch transaction's expiry wrote the authenticator state, taking it from 64 keys to 62.
At the change the verifier's map was reset to that state. Then the new epoch's
`AuthenticatorStateUpdate` (in its second checkpoint) refreshed it. The digest of the epoch's
last checkpoint, `7P2NGYMN…`, is the bundle's last entry.

## 5. Offline archive replay (10,000 checkpoints, an epoch change)

Measured on Apple M5 Pro (18
cores) and run over the corpus's consecutive range, which crosses the end of epoch 1303:

```sh
C=$SUI_CORPUS
/usr/bin/time -l ./leansui follow --bundle mainnet.epochs --dir $C/binpb-done --dir $C/chk \
  --from 342446161 --to 342456160 --plain --fetch-tiles 4 --verify-tiles 8 --window 256 \
  --authenticator-state $C/vectors/sig-corpus/aux-src/342086723.chk
```

| | |
|---|---|
| accepted | 10,000 (342,446,161 to 342,456,160), 267,283 transactions, epochs 1303 to 1304; 0 refused |
| user signatures | **184,450 checked, 0 failed**: Ed25519 177,169, secp256k1 6,891, secp256r1 1, MultiSig 3, zkLogin 386 |
| wall | 12.16 s: **822 checkpoints/s, 21,980 transactions/s** |
| CPU | 98.7 s (97.3 user, 1.4 system): 9.9 ms per checkpoint, 3.4 ms of it user signatures (zstd 3.8 ms, BLS 1.1 ms) |
| RSS | 42.6 MB maximum resident set, 23.5 MB peak memory footprint (as `/usr/bin/time -l` reports them) |

The run went through the epoch change at 342,451,160/161 and through epoch 1304's JWK refresh at
342,451,163, which raised the JWK generation to 3. Its start used epoch 1303's JWK set: the
authenticator state that checkpoint 342,086,723 wrote, read from the corpus's `aux-src` and
flagged as not authenticated. The 267,283 transactions are the same count S1's run reported for
this range, without user signatures.

## How user signatures are checked while following

- **Where.** The verify tiles run `Follow.userSignatures`, after the certificate, every digest
  and the output objects have passed. Each user transaction is checked with `Sui.UserSig`.
  Protocol flags come from the epoch's protocol version, which the previous end-of-epoch summary
  names: from the bundle at startup, then from each committee message. System transactions carry
  no user signature; they are where the JWK set changes.
- **The JWK set** follows sui-node's `SignatureVerifier`:
  - at each epoch start it is the authenticator state (0x7's `Field<u64, AuthenticatorStateInner>`);
  - during the epoch, each `AuthenticatorStateUpdate` inserts its `new_active_jwks`;
  - the state object itself is followed from output objects.

  Tiles work in parallel, so the set carries a generation. A tile checks with the set as of the
  last committed checkpoint and applies the checkpoint's own updates transaction by transaction.
  At commit, a result made under an older generation is verified again if it failed a user
  signature or changed the set. Within an epoch the set only grows, so a result that passed under
  an older generation stands. At an end of epoch the supervisor sends the next epoch's set before
  the next committee.
- **At startup** (`Startup.bootJwks`):
  1. It takes the end of the previous epoch, whose summary digest the bundle walk certifies, and
     checks every digest down from that summary. If its expiry wrote the state, that state is
     authenticated.
  2. It then verifies, in full, the epoch's first checkpoints up to its first
     `AuthenticatorStateUpdate`. Validators refresh every JWK at each epoch start, so this is
     usually 1 to 3 checkpoints in, and about 0.3 s at startup.
  3. A write between that update and the start point is not looked for. Such writes are rare: in
     Deepwave's corpus, mid-epoch writes are a few per hundred epochs. A zkLogin signature over a key
     added by such a write would fail loudly.
  4. `--authenticator-state FILE` (an object or a checkpoint blob) is for directory runs, and is
     flagged as not authenticated.
- **Address aliases.** Where the contents (V2) pin a version of a signer's AddressAliases object,
  the signer must be satisfied by an address in that version's `aliases`. Versions are learned
  from verified output objects and shared with the tiles under the same generation. A version
  written before the follower started is reported and counted (see "Other fixes" and "Gaps").
- **A user-signature failure on a certified checkpoint is our bug.** The supervisor refuses the
  checkpoint (eight refusals stop the follower) and prints `!!! USER SIGNATURE FAILURE …` on
  stderr. It keeps the checkpoint as `<quarantine>/<seq>.binpb.zst` (`--quarantine DIR`, default
  `quarantine`) for comparison with Deepwave. This happened once, for the address alias
  described under "Other fixes". After the fix, no run had a user-signature failure.
- **Tests.** `tests/sui_follow.lean` (official Lean and leanc arm64) covers:
  - the zkLogin transaction of the fixtures with and without the JWK set;
  - a flipped bit in a user signature, which is not under any digest, so the certificate holds
    and the signature fails;
  - the check under another generation and the commit-time decision;
  - the JWK message round trip, and the hedge;
  - the address-alias transaction of checkpoint 349,802,530, checked four ways.

  `tests/follow_dir.sh` now passes epoch 1303's JWK set and counts signatures by scheme.

## Other fixes found running it

- **Address aliases: a certified checkpoint the follower refused.** In a catch-up over
  349,800,000 to 349,804,999 (`--fetch-tiles 8 --verify-tiles 4`), checkpoint 349,802,530 was
  refused eight times: `user_signature transaction 100: SignerSignatureAbsent`. The follower
  printed `!!! USER SIGNATURE FAILURE`, kept the blob in the quarantine directory, and stopped.
  Transaction 100's sender is `0x3047b525…0de5`, but its one Ed25519 signature is from
  `0x3fab198a…9872`, and the contents (V2) pin version 1,098,242,380 of the sender's
  AddressAliases object. That object lets another address sign for the account. It is not among
  the transaction's objects, and the bucket cannot be searched by object, so the version the
  validators used was not available. Before this, the follower passed no alias sets at all.

  **Comparison with Deepwave:**
  - Deepwave's verify mode does not check user signatures, so it has no verdict for
    this transaction.
  - Deepwave's user-signature code (`src/crypto/sig/user.zig`, `AliasSet`) takes the alias lists from
    its caller, as ours does.
  - Deepwave's sig-corpus truth got them from GraphQL (`aux-src/SOURCE`: two AddressAliases writers,
    316,503,760 and 334,011,347).

  So no Deepwave verdict is available for it without the object. Our parsing and id derivation were
  checked against those two corpus writers: each object's id equals
  `aliasObjectId(sender of the writing transaction)`, and the ids and versions are the ones
  `SOURCE` lists.

  Fix (`7b30fe8`):
  - The follower learns every AddressAliases version from verified output objects. They are
    shared with the tiles under the JWK generation, so a result that missed one written by an
    earlier checkpoint is verified again.
  - It checks a pinned version it holds exactly, with sui-node's rule: the signer is satisfied
    only by an address in that version's `aliases`.
  - A version written before the follower started cannot be had. The transaction is then
    checked with every signature verified and any address that signed accepted for that signer.
    The supervisor prints a line for it, counts it (`leansui_alias_unverified_total`,
    `userSignatures.aliasMembershipUnverified`) and keeps the checkpoint as
    `<quarantine>/<seq>.alias-unverified.binpb.zst`.

  **This is the one place where a user signature's authorisation is not fully checked.** It is
  listed under the gaps below.

  The same range was run again with the fix: 5,000 accepted, 500,172 transactions, 497,340
  signatures, 0 refused, and the one alias-unverified signer reported. `tests/sui_follow.lean`
  checks transaction 100 four ways (fixture `tests/fixtures/usersig/alias-349802530.binpb.zst`):
  - version not held: passes, and is counted;
  - held, listing the address that signed: passes;
  - held, listing only the sender: `SignerSignatureAbsent`;
  - another version held: counted as not held.
- `--from SEQ` older than the bucket's 30 days polled the whole window, 90 requests/s, forever.
  It is now refused at once, naming a later checkpoint the sources do have. With no checkpoint
  known to exist, only the next two are polled after a miss (`f69428b`).
- The stall described in run 1 (`7d938ca`).

## Deepwave's numbers, for comparison

Compared against Deepwave's published README and BENCH.md numbers. The machines and sources
differ, so read the rows as context, not as a contest. Deepwave ran on x86 in AWS (us-west-2, next to
the S3 archive) or local disk. Also, Deepwave's verify mode does not verify user signatures; ours
does, which here costs 3.6 ms of the 10.9 ms per checkpoint.

| | Deepwave (verify mode) | leansui (this file) |
|---|---|---|
| committee walk from genesis | about 5 s from local files; 15 to 17 s from S3 (x86, 16 to 32 threads) | 0.26 s (8 walkers) to 1.3 s (1) from the 2.1 MB bundle, on the M6 |
| catch-up | 801.8 checkpoints/s, 20,997 transactions/s (i4i.4xlarge, S3, 64 GETs in flight; "bound by S3 fetch") | 55.8 checkpoints/s, 2,068 transactions/s from the public bucket with 8 connections, bound by the front end's time to first byte; 822 checkpoints/s, 21,980 transactions/s from local files (M5 Pro) |
| CPU per checkpoint, catch-up | 14.3 ms (545 µs per transaction) | 12.1 ms (326 µs per transaction), user signatures included; 9.9 ms on the M5 Pro from files |
| RSS, catch-up | 961 MB steady, 1,127 MB peak (with its store) | 50 MB for the largest process; no store |
| at the tip, CPU | 0.081 cores, 16.6 ms per checkpoint (10 min, x86) | 0.17 cores, 41 to 42 ms per checkpoint, user signatures included (see the note on the efficiency cores) |
| at the tip, RSS | 633 MB median | supervisor 41.6 to 41.9 MB; 10 processes 169 to 192 MB summed (shared rings counted in each) |
| tip lag (checkpoint timestamp to accepted) | p50 649, p90 808, p99 1,111 ms (S3, 100 ms poll, x86 in us-west-2, 10 min); 620 / 738 ms p50/p90 on Apple M5 Pro (S3, 1 h) | runs 2 and 3 (with the hedge): p50 720 / 720, p90 890 / 860, p99 1,660 / 1,650, max 2,427 / 3,134 ms; run 1 (without): p50 740, p90 2,010, p99 8,930 ms. Public bucket, 100 ms poll, 30 min each |
| object appears in the archive after its timestamp | p50 558, p99 996 ms (S3) | not measured here |

## Gaps

- **Resolved (`Sui.MidEpochBootstrap`):** Both the **AddressAliases versions written before the
  follower started** and **mid-epoch JWK writes before the start point** gaps from the runs above
  are now closed automatically at startup (`leansui follow` and `leansui checkpoint`, disabled with
  `--no-bootstrap` for offline tests):
  - `0x7` (`AuthenticatorState`) and its derived inner dynamic field
    (`Field<u64, AuthenticatorStateInner>`) are fetched over gRPC-web, cryptographically verified
    against genesis-anchored BLS12-381 checkpoint certificates via `Sui.ObjectVerify`, strictly
    parsed in BCS, and loaded into the JWK set before verifying the first checkpoint.
  - `0xa` (`AddressAliasState`) is verified via `Sui.ObjectVerify`, and any pinned `AddressAliases`
    version not yet in cache is resolved on demand by deriving its object ID under `0xa`,
    cryptographically verifying the object at the exact pinned version against a BLS-certified
    checkpoint via `Sui.ObjectVerify`, caching it (and persisting in `--store` when enabled), and
    completing full `UserSig` verification before accepting the checkpoint. (Checkpoints whose
    pinned alias object's writing transaction has been pruned by a non-archival RPC are refused
    rather than silently accepted.)
- **No live epoch change.** The next one was due about 00:05 UTC on 2026-11-28, after these runs.
  Epoch changes were exercised by replaying the last one from the bucket (§4) and by the corpus
  run (§5).
- **Live runs were 30 minutes each**, which the network rules cap at 35. Whether the tiles' RSS
  levels off over hours is not shown.
- **Only the arm64 macOS build was run against mainnet.** The x86-64 build passed
  `tests/follow_dir.sh` under Rosetta.
- **CPU at the tip** is about 3.5 times catch-up's per checkpoint. The likely cause, the
  efficiency cores, is an inference, and QoS classes were not tried.
