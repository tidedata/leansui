# User-signature conformance

`usersigconf` runs zui's conformance items for signatures (zui `src/crypto/sig/conformance.zig`
and `src/crypto/zk/conformance.zig`, truth written by Rust with fastcrypto da61cd4 and sui-types
mainnet-v1.83.1) through the Lean code: `Sui.UserSig`, `Crypto.Ecdsa`, `Crypto.Ed25519Zip215`,
`Crypto.Passkey`, `Crypto.ZkLogin`, `Crypto.Groth16`, `Sui.UserSigJwk`.

```sh
lake build usersigconf
C=/path/to/sui-corpus               # path to the conformance corpus
python3 tools/usersig/flatten.py sigvec $C/vectors/sig-vectors/vectors.jsonl | .lake/build/bin/usersigconf
python3 tools/usersig/flatten.py sigvec $C/vectors/sig-vectors/user.jsonl | .lake/build/bin/usersigconf
python3 tools/usersig/flatten.py sigvec $C/vectors/sig-vectors/zk/*.jsonl.zst | .lake/build/bin/usersigconf
python3 tools/usersig/flatten.py poseidon $C/vectors/poseidon/fastcrypto.jsonl | .lake/build/bin/usersigconf
python3 tools/usersig/flatten.py groth16 $C/vectors/groth16/bn254.jsonl | .lake/build/bin/usersigconf
python3 tools/usersig/flatten.py zkfns $C/vectors/zklogin/jwks.jsonld $C/vectors/zklogin/fns.jsonl \
    $C/vectors/zklogin/*.items.jsonl | .lake/build/bin/usersigconf
python3 tools/usersig/flatten.py corpus $C --shard 0/16 | .lake/build/bin/usersigconf   # ... 15/16
```

`flatten.py` turns the truth's JSON lines into tab-separated items (no JSON parser on the Lean
side); the runner computes every field the zui suite compares and prints `DIFF id field want
got` for each difference, then `items N agree A disagree D`. For `sig-corpus` it reads each
`chk/<seq>.chk` blob and indexes it with `Sui.index`, so the signature and transaction bytes come
from our own index rather than from zui's dumper truth. It also adds one item per checkpoint
whose header carries a JWK map (`ajwk`, not a zui item): the JWK set `Sui.UserSigJwk` extracts
from the authenticator state object in the `aux-src` checkpoint that wrote the version current
there, compared with the header's map.

`gen_flags.py` writes `lib/Sui/UserSigConfig.lean` from zui's `src/protocol/gen_data.zig`;
`check_flags.py` compares that table with the flags of every sig-corpus header.

## Results (2026-11-27)

Lean built by `lake build` (official Lean 4.36.0); the sig-corpus run on Apple M5 Pro (16 shards
in parallel), everything else on Apple M6.

| suite | items | agree | disagree |
|---|---|---|---|
| sig-vectors: vectors.jsonl (Ed25519 sign/verify/batch, ECDSA verify/recover, Wycheproof, ZIP-215) | 23,036 | 23,036 | 0 |
| sig-vectors: user.jsonl (MultiSig, legacy, passkey, single keys, alias transaction sets) | 12,848 | 12,848 | 0 |
| sig-vectors: zk/000..046 (mainnet zkLogin signatures as members and under variants) | 48,192 | 48,192 | 0 |
| sig-corpus (every signature in 38,701 checkpoints, mutations, every transaction) | 3,435,641 | 3,435,641 | 0 |
| zklogin (fns 410, edge 128, corpus 22,088) | 22,626 | 22,626 | 0 |
| poseidon | 1,110 | 1,110 | 0 |
| groth16, BN254 | 2,701 | 2,701 | 0 |

Not run: groth16's 438 BLS12-381 items (zui skips them too, its suite has no BLS12-381
Groth16), the ML-DSA-65 file `sig-vectors/mldsa65.jsonl` (not part of zui's sig-vectors suite;
no ML-DSA-65 verifier here, the protocol rejects the scheme on mainnet), and the `ecmh`/`ecvrf`
suites (not user signatures).

JWK cross-check (`ajwk`): 1,617 of 1,627 checkpoints match exactly. In the other 10, the truth's
map is the authenticator state version written one to three checkpoints *after* the checkpoint
(for example 22,595,861 for 22,595,859), which lacks one JWK that update dropped or replaced; see
`Sui.UserSigJwk` for why the follower keeps the validators' insert-only map instead.

Protocol flags: `check_flags.py` finds the table equal to the flags of all 38,701 sig-corpus
headers (98 protocol versions).
