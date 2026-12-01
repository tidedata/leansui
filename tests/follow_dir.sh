#!/bin/sh
# The follower end to end, offline: `leansui follow --dir` over tests/fixtures, with the real
# tiles (fork, rings, futexes), the bundle walk in parallel, epoch changes, failover between two
# directories, the stop after eight refusals, and --save. Compares the lines that do not depend
# on timing with tests/expected/follow_dir.txt.
#
#   tests/follow_dir.sh build/leansui-arm64      (or any leansui binary for this machine)
set -u
cd "$(dirname "$0")/.."
BIN=${1:-build/leansui-arm64}
T=$(mktemp -d "${TMPDIR:-/tmp}/leansui-follow.XXXXXX")
trap 'rm -rf "$T"' EXIT
OUT=$T/out.txt

# keep what does not depend on timing: commits, epoch changes, refusals, how a run ends
run() {
  echo "\$ leansui follow $*" | sed "s|$T|TMP|g" >> "$OUT"
  "$BIN" follow --plain --verbose "$@" > "$T/stdout" 2> "$T/stderr"
  code=$?
  cat "$T/stdout" "$T/stderr" | grep -E '^(accepted|epoch|refused|bundle walk|leansui: (starting|checkpoint [0-9]+ is (in none|past the end)|checkpoint [0-9]+ was refused|reached|cannot reach|--to|--trust-checkpoint expects))' |
    sed -E 's/ in [0-9]+ ms by/ in … ms by/' | sed -E 's/ \(last: .*\)$//' | sed "s|$T|TMP|g" >> "$OUT"
  echo "exit $code" >> "$OUT"
}

: > "$OUT"
TRUST=342086715:39c146bf562aa6cccc8f6826f0477f6e764bf785f899121cdc607d9ba8176d99
# epoch 1303's JWK set for its zkLogin signatures (the fixtures do not hold the end of epoch 1302)
JWK="--authenticator-state tests/fixtures/usersig/authstate-342086723.obj"
# across the change from epoch 1303 to 1304, the committee walked from genesis
run --dir tests/fixtures --from 342451157 $JWK
# the same from a trusted end of epoch 1302, two fetch tiles, three verify tiles, a window of 2
run --dir tests/fixtures --from 342451157 --trust-checkpoint $TRUST --fetch-tiles 2 --verify-tiles 3 --window 2 $JWK
# the first epoch change (protocol 4), and genesis
run --dir tests/fixtures --from 9769
run --dir tests/fixtures/chk --from 0 --to 0
# failover: the first directory serves 342451158 cut short, the second the real one
mkdir -p "$T/bad" "$T/good"
cp tests/fixtures/binpb/*.binpb.zst "$T/good/"
cp tests/fixtures/binpb/*.binpb.zst "$T/bad/"
head -c 20000 tests/fixtures/binpb/342451158.binpb.zst > "$T/bad/342451158.binpb.zst"
run --dir "$T/bad" --dir "$T/good" --from 342451157 --to 342451159 --trust-checkpoint $TRUST --save "$T/saved" $JWK
for f in 342451157 342451158 342451159; do
  cmp -s "$T/saved/$f.binpb.zst" "tests/fixtures/binpb/$f.binpb.zst" && echo "saved $f.binpb.zst: identical" >> "$OUT"
done
# only the bad copy: refused eight times, then the follower stops
run --dir "$T/bad" --from 342451157 --to 342451159 --trust-checkpoint $TRUST $JWK
# a source that serves 342451158 claiming the next epoch (its summary's epoch 1304, not 1303):
# refused, as any bad bytes are, and fetched again from the next source; with only that source,
# refused eight times, then the follower stops (it must not wait for a committee that never comes)
mkdir -p "$T/nextepoch" "$T/good1"
cp tests/fixtures/chk/34245115[789].chk tests/fixtures/chk/342451160.chk "$T/good1/"
cp "$T"/good1/*.chk "$T/nextepoch/"
printf '\030\005\000\000\000\000\000\000' | dd of="$T/nextepoch/342451158.chk" bs=1 seek=1 conv=notrunc 2> /dev/null
run --dir "$T/nextepoch" --dir "$T/good1" --from 342451157 --to 342451160 --trust-checkpoint $TRUST $JWK --duration 30
run --dir "$T/nextepoch" --from 342451157 --to 342451160 --trust-checkpoint $TRUST $JWK --duration 30
# a trusted digest of 64 characters that are not all hex, and --to before the start: refused at once
run --dir tests/fixtures --from 342451157 --trust-checkpoint 342086715:zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz $JWK
run --dir tests/fixtures --from 342451159 --to 342451157 --trust-checkpoint $TRUST $JWK --duration 10
# long-range start guard: a checkpoint past the bundle's last entry claiming an already-ended epoch is refused
mkdir -p "$T/longrange"
cp tests/fixtures/chk/9770.chk "$T/longrange/350000000.chk"
printf '\200\223\334\024\000\000\000\000' | dd of="$T/longrange/350000000.chk" bs=1 seek=9 conv=notrunc 2> /dev/null
run --dir "$T/longrange" --from 350000000 --to 350000000
# a source that gives no answer (here: a name that does not resolve) is not one without the
# checkpoint: startup asks again for a minute, then says the sources cannot be reached
run --source https://no-such-host.invalid --from tip

if cmp -s "$OUT" tests/expected/follow_dir.txt; then
  echo "ok    follow_dir"
else
  echo "FAIL  follow_dir"
  diff "$OUT" tests/expected/follow_dir.txt
  [ -n "${KEEP:-}" ] && cp "$OUT" "$KEEP"
  exit 1
fi
