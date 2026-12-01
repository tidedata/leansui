#!/bin/sh
# Times the same sample of every suite with two builds of the conformance runner, one process at
# a time, on the machine that holds the corpus:
#
#   time-sample.sh LEANC_BIN OFFICIAL_BIN CORPUS OUT [USERSIGCONF]
#
# LEANC_BIN     tools/conformance/ConfMain.lean compiled by leanc
# OFFICIAL_BIN  tools/conformance/MainLean.lean built by `lake build conformance` (official Lean)
# USERSIGCONF   optional: `lake build usersigconf` (tools/usersig), official Lean's runner for the
#               signature items, timed against `LEANC_BIN usersig` on the same input
#
# Each line of OUT/timing.txt: the sample, then each build's RESULT line (items, agreements,
# disagreements and the runner's own milliseconds). Run it on an otherwise idle machine.
set -u
L=$1
O=$2
C=$3
OUT=$4
U=${5:-}
HERE=$(cd "$(dirname "$0")" && pwd)
FLATTEN=$HERE/flatten.py
[ -f "$FLATTEN" ] || FLATTEN=$HERE/../usersig/flatten.py
mkdir -p "$OUT"
T=$OUT/timing.txt
: > "$T"

ls "$C"/vectors/bls-cert/*.jsonl | awk 'NR % 50 == 1' > "$OUT/s.bls"
ls "$C"/vectors/checkpoint-verify/verify/*.jsonl | awk 'NR % 100 == 1' > "$OUT/s.verify"
ls "$C"/truth/checkpoint | sed -n 's/^\([0-9]*\)\.jsonl\.zst$/\1/p' | awk 'NR % 20 == 1' > "$OUT/s.truth"
for p in "$C"/binpb-done/*.binpb.zst; do s=$(basename "$p" .binpb.zst); [ -f "$C/chk/$s.chk" ] && printf '%s\t%s\n' "$p" "$C/chk/$s.chk"; done | awk 'NR % 20 == 1' > "$OUT/s.convert"

one() {
  name=$1; shift
  for b in "$L" "$O"; do
    r=$("$b" "$@" 2>&1 | grep '^RESULT' | head -1)
    echo "$name $(basename "$b"): $r" | tee -a "$T"
  done
}

one "bls-cert, $(wc -l < "$OUT/s.bls" | tr -d ' ') files" bls "$OUT/s.bls"
one "checkpoint-verify, $(wc -l < "$OUT/s.verify" | tr -d ' ') files" verify "$C" "$OUT/s.verify"
one "committee" committee "$C"
one "truth, every 20th checkpoint" truth "$C" "$OUT/s.truth"
one "node-convert, every 20th of binpb-done" convert "$C" "$OUT/s.convert"
one "bcs-codec" codec "$C/vectors/bcs-codec/vectors.jsonl"
one "sync-follow mutants and edges" sync "$C"

if [ -n "$U" ]; then
  for what in poseidon groth16; do
    f=$C/vectors/$what/fastcrypto.jsonl
    [ "$what" = groth16 ] && f=$C/vectors/groth16/bn254.jsonl
    python3 "$FLATTEN" "$what" "$f" > "$OUT/s.$what"
    r=$("$L" usersig < "$OUT/s.$what" 2>&1 | grep '^RESULT usersig ' | head -1)
    echo "$what $(basename "$L"): $r" | tee -a "$T"
    r=$("$U" < "$OUT/s.$what" 2>&1 | tail -1)
    echo "$what $(basename "$U"): $r" | tee -a "$T"
  done
  python3 "$FLATTEN" sigvec "$C"/vectors/sig-vectors/vectors.jsonl > "$OUT/s.sigvec"
  r=$("$L" usersig < "$OUT/s.sigvec" 2>&1 | grep '^RESULT usersig ' | head -1)
  echo "sig-vectors $(basename "$L"): $r" | tee -a "$T"
  r=$("$U" < "$OUT/s.sigvec" 2>&1 | tail -1)
  echo "sig-vectors $(basename "$U"): $r" | tee -a "$T"
fi
