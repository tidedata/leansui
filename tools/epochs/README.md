# The epoch bundle

`data/epochs/mainnet.epochs` holds what a follower needs to know every committee from genesis
on without trusting anyone: the genesis checkpoint (anchored by its summary digest
`35834a8a…a4499b`) and, for every finished epoch, the certified summary of its last
checkpoint. The format and the checks are in `lib/Sui/Bundle.lean`.

How it was built (2026-11-27, epochs 0 to 1323):

```sh
S=/some/scratch/dir
# epochs 0..1303: read from a local Sui corpus (read-only; reads the head of chk/<last>.chk)
SUI_CORPUS=/path/to/corpus python3 tools/epochs/corpus_eoe.py > $S/eoe-corpus.txt
# epochs 1304..: the public bucket (30-day retention), bisected for each epoch's last checkpoint
lake build epochs
python3 -I tools/epochs/bucket_eoe.py 1304 342451161 $S/bucket > $S/eoe-bucket.txt
# pack, then verify every certificate from genesis
python3 -I tools/epochs/pack.py tests/fixtures/chk/0.chk data/epochs/mainnet.epochs $S/eoe-corpus.txt $S/eoe-bucket.txt
.lake/build/bin/epochs walk data/epochs/mainnet.epochs
```

`bucket_eoe.py` took 322 GETs (1 min 43 s) for 20 epochs. To extend the bundle later, run it
from the first checkpoint of the first missing epoch (the last entry's sequence number plus
one) and pack again with all the lines; the bucket must still hold that checkpoint (30 days).

Result: 2,106,644 bytes (642,945 of them the genesis checkpoint), 1,324 epochs, 158 distinct
validator keys in all of mainnet's history. `epochs walk` (official Lean, compiled, Apple M-series,
one core) verifies all 1,325 certificates in 5.8 s, decoding each key once.

## Keeping it current

On 2026-11-27 at 17:30 UTC the bundle covers every finished epoch: mainnet is in epoch 1324
(it began at checkpoint 349,585,157, the checkpoint after the last entry), which ends about
00:05 UTC on 2026-11-28. `leansui bundle` checks the file natively (Apple M6, leanc arm64):
1,325 certificates in 11.4 s in order in one process, 2.2 s with 8 walkers, 1.7 s with 12.

A bundle that falls behind still works: `leansui` finds the last checkpoint of each missing
epoch in the bucket (a galloping search on "is checkpoint q there and of epoch e?", about 20
probes per epoch), verifies it in full under the committee before it, and takes the next
committee from it. Tested with a bundle cut two epochs short (`cut.py`): it found 349,229,177 and
349,585,156, the bundle's own last two entries. Rebuilding the file is only needed to keep
startup fast, or once the missing epochs leave the bucket's 30 days: run `bucket_eoe.py` from the
first checkpoint after the last entry and pack again, as above.

```sh
python3 -I tools/epochs/cut.py data/epochs/mainnet.epochs /tmp/short.epochs 1322
build/leansui-arm64 checkpoint --bundle /tmp/short.epochs
```

Not carried yet: the AuthenticatorState object that zkLogin verification needs (the JWKs,
object 0x7's dynamic field `Field<u64, AuthenticatorStateInner>`, id `cfecb053…617ae7`). An
end-of-epoch checkpoint only *reads* it (`AuthenticatorStateExpire`): in 342,451,160 it is among
the archive proto's loaded objects but not in the effects, so the certified data of the
end-of-epoch checkpoint does not commit to its bytes. They can be authenticated only through the
checkpoint whose `AuthenticatorStateUpdate` last wrote that version (the object's
`previous_transaction`), which needs a transaction-to-checkpoint index (the zui corpus, or a
full node's `GetTransaction` within its two weeks of history).

