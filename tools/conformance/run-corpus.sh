#!/bin/sh
# Runs every conformance suite against zui's corpus, on the machine that holds it.
#
#   run-corpus.sh BIN CORPUS OUT [JOBS [SUITE...]]
#
# BIN     the conformance runner (tools/conformance/ConfMain.lean compiled by leanc; or MainLean.lean
#         built by lake, which has every command but usersig)
# CORPUS  path to the Sui conformance corpus; only read
# OUT     a directory for lists, per-shard output and summary.txt
# JOBS    processes per suite (default 16)
# SUITE   any of: committee bls verify truth chain convert codec sync hash usersig (default: all,
#         in that order)
#
# usersig needs flatten.py next to this script or in OUT (tools/usersig/flatten.py) and zstd.
# Each suite's shards run in parallel; summary.txt gets one line per suite with the summed items,
# agreements and disagreements and the wall time. Every DIFF line stays in OUT/<suite>.<k>.out.
set -u
BIN=$1
C=$2
OUT=$3
J=${4:-16}
[ $# -ge 4 ] && shift 4 || shift $#
SUITES=${*:-"committee bls verify truth chain convert codec sync hash usersig"}
HERE=$(cd "$(dirname "$0")" && pwd)
FLATTEN=$HERE/flatten.py
[ -f "$FLATTEN" ] || FLATTEN=$HERE/../usersig/flatten.py
mkdir -p "$OUT"
SUMMARY=$OUT/summary.txt

# split LIST into J round-robin shards LIST.0 .. LIST.(J-1)
split_rr() {
  rm -f "$1".[0-9]*
  awk -v n="$J" -v f="$1" '{ print > (f "." ((NR - 1) % n)) }' "$1"
}

# sum the RESULT lines of OUT/$1.*.out and append them to the summary with the wall time $2
summarize() {
  cat "$OUT"/"$1".*.out | awk -v wall="$2" '
    $1 == "RESULT" {
      s = $2; seen[s] = 1; items[s] += $4; agree[s] += $6; dis[s] += $8
      for (i = 9; i < NF; i += 2) {
        k = $i; v = $(i + 1)
        if (v !~ /^[0-9]+$/) continue
        if (k == "ms") { if (v + 0 > ms[s]) ms[s] = v + 0; continue }
        if (!((s, k) in ex)) order[s] = order[s] " " k
        ex[s, k] += v
      }
    }
    END {
      for (s in seen) {
        line = sprintf("%-22s items %d agree %d disagree %d wall_s %d slowest_shard_ms %d", s, items[s], agree[s], dis[s], wall, ms[s])
        n = split(order[s], ks, " ")
        for (j = 1; j <= n; j++) line = line sprintf(" %s %d", ks[j], ex[s, ks[j]])
        print line
      }
    }' | sort | tee -a "$SUMMARY"
}

now() { date +%s; }

for suite in $SUITES; do
  t0=$(now)
  case $suite in
  committee)
    "$BIN" committee "$C" > "$OUT/committee.0.out" 2>&1
    ;;
  bls)
    ls "$C"/vectors/bls-cert/*.jsonl > "$OUT/bls.list"
    split_rr "$OUT/bls.list"
    for f in "$OUT"/bls.list.*; do k=${f##*.}; "$BIN" bls "$f" > "$OUT/bls.$k.out" 2>&1 & done
    wait
    ;;
  verify)
    ls "$C"/vectors/checkpoint-verify/verify/*.jsonl > "$OUT/verify.list"
    split_rr "$OUT/verify.list"
    for f in "$OUT"/verify.list.*; do k=${f##*.}; "$BIN" verify "$C" "$f" > "$OUT/verify.$k.out" 2>&1 & done
    wait
    ;;
  truth)
    ls "$C"/truth/checkpoint | sed -n 's/^\([0-9]*\)\.jsonl\.zst$/\1/p' > "$OUT/truth.list"
    split_rr "$OUT/truth.list"
    for f in "$OUT"/truth.list.*; do k=${f##*.}; "$BIN" truth "$C" "$f" > "$OUT/truth.$k.out" 2>&1 & done
    wait
    ;;
  chain)
    ls "$C"/chk | sed -n 's/^\([0-9]*\)\.chk$/\1/p' | sort -n > "$OUT/chain.list"
    n=$(wc -l < "$OUT/chain.list")
    per=$(( (n + J - 1) / J ))
    k=0
    while [ $((k * per)) -lt "$n" ]; do
      "$BIN" chain "$C" "$OUT/chain.list" $((k * per)) $(((k + 1) * per)) > "$OUT/chain.$k.out" 2>&1 &
      k=$((k + 1))
    done
    wait
    ;;
  convert)
    : > "$OUT/convert.list"
    for d in binpb-done binpb-r4 binpb-exec binpb-hist; do
      for p in "$C/$d"/*.binpb.zst; do
        [ -f "$p" ] || continue
        s=$(basename "$p" .binpb.zst)
        if [ -f "$C/chk/$s.chk" ]; then w="$C/chk/$s.chk"
        elif [ -f "$C/chk-extra/$s.chk" ]; then w="$C/chk-extra/$s.chk"
        else w=""; fi
        printf '%s\t%s\n' "$p" "$w" >> "$OUT/convert.list"
      done
    done
    split_rr "$OUT/convert.list"
    for f in "$OUT"/convert.list.*; do k=${f##*.}; "$BIN" convert "$C" "$f" > "$OUT/convert.$k.out" 2>&1 & done
    wait
    ;;
  codec)
    "$BIN" codec "$C/vectors/bcs-codec/vectors.jsonl" > "$OUT/codec.0.out" 2>&1
    ;;
  sync)
    "$BIN" sync "$C" > "$OUT/sync.0.out" 2>&1
    ;;
  hash)
    k=0
    while [ $k -lt "$J" ]; do "$BIN" hash "$C" $k "$J" > "$OUT/hash.$k.out" 2>&1 & k=$((k + 1)); done
    wait
    ;;
  usersig)
    V=$C/vectors
    k=0
    for z in "$V"/sig-vectors/vectors.jsonl "$V"/sig-vectors/user.jsonl; do
      (python3 "$FLATTEN" sigvec "$z" | "$BIN" usersig > "$OUT/usersig.$k.out" 2>&1) &
      k=$((k + 1))
    done
    (python3 "$FLATTEN" sigvec "$V"/sig-vectors/zk/*.jsonl.zst | "$BIN" usersig > "$OUT/usersig.$k.out" 2>&1) &
    k=$((k + 1))
    (python3 "$FLATTEN" poseidon "$V"/poseidon/fastcrypto.jsonl | "$BIN" usersig > "$OUT/usersig.$k.out" 2>&1) &
    k=$((k + 1))
    (python3 "$FLATTEN" groth16 "$V"/groth16/bn254.jsonl | "$BIN" usersig > "$OUT/usersig.$k.out" 2>&1) &
    k=$((k + 1))
    (python3 "$FLATTEN" zkfns "$V"/zklogin/jwks.jsonld "$V"/zklogin/fns.jsonl "$V"/zklogin/edge.items.jsonl | "$BIN" usersig > "$OUT/usersig.$k.out" 2>&1) &
    k=$((k + 1))
    # the zkLogin corpus items, a file per process at a time (each verifies three circuit modes)
    ls "$V"/zklogin/corpus*.items.jsonl > "$OUT/zk.list"
    split_rr "$OUT/zk.list"
    for f in "$OUT"/zk.list.*; do
      (python3 "$FLATTEN" zkfns "$V"/zklogin/jwks.jsonld - $(cat "$f") | "$BIN" usersig > "$OUT/usersig.$k.out" 2>&1) &
      k=$((k + 1))
    done
    wait
    s=0
    while [ $s -lt "$J" ]; do
      (python3 "$FLATTEN" corpus "$C" --shard $s/"$J" | "$BIN" usersig > "$OUT/usersig.$k.out" 2>&1) &
      s=$((s + 1)); k=$((k + 1))
    done
    wait
    ;;
  *)
    echo "unknown suite $suite" >&2
    continue
    ;;
  esac
  summarize "$suite" $(( $(now) - t0 ))
done
