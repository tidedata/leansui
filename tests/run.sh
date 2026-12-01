#!/bin/sh
# Compiles every tests/*.lean with leanc, runs it, and compares the output
# with tests/expected/. The expected files were produced by the official
# Lean toolchain, so a pass means leanc agrees with the reference
# implementation on that program.
#
#   tests/run.sh                run the suite (needs only build/leanc; Linux x86-64)
#   tests/run.sh --oracle       additionally re-run each test under the official
#                               toolchain (needs `lake` on PATH) and compare
#   tests/run.sh --oracle-only  skip leanc entirely: run each test under the
#                               official toolchain and compare with tests/expected/.
#                               For machines that cannot run leanc's output
#                               (macOS, arm64). Run `lake build` first.
#
# Any further arguments name the tests to run (default: all).
set -u
cd "$(dirname "$0")/.."
LEANC=${LEANC:-build/leanc}
# LEANC_FLAGS="--target arm64-macos" (with LEANC=build/leanc-host) runs the suite natively on a Mac.
LEANC_FLAGS=${LEANC_FLAGS:-}
ORACLE=0
NATIVE=1
case "${1:-}" in
--oracle) ORACLE=1; shift ;;
--oracle-only) ORACLE=1; NATIVE=0; shift ;;
esac
# Tests that use raw syscalls only exist as machine code: the official
# interpreter has no implementation of the leanc_* intrinsics. `inplace` and
# `panic` check behaviour specific to leanc.
NATIVE_ONLY="ipc panic inplace sys net_transport"
if [ $ORACLE -eq 1 ] && ! command -v lake > /dev/null 2>&1; then
  [ -x "$HOME/.elan/bin/lake" ] && PATH="$HOME/.elan/bin:$PATH" || { echo "lake not found (install elan)"; exit 2; }
fi
mkdir -p build/tests
pass=0
fail=0
skip=0

if [ $# -gt 0 ]; then
  srcs=""
  for n in "$@"; do srcs="$srcs tests/$n.lean"; done
else
  srcs=$(ls tests/*.lean)
fi

for src in $srcs; do
  name=$(basename "$src" .lean)
  if [ $NATIVE -eq 1 ]; then
    bin=build/tests/$name
    if ! $LEANC $LEANC_FLAGS -I rt -I lib -o "$bin" "$src" 2> build/tests/$name.err; then
      echo "FAIL  $name (does not compile)"; cat build/tests/$name.err; fail=$((fail + 1)); continue
    fi
    "$bin" > build/tests/$name.out 2> build/tests/$name.stderr
    code=$?
    if [ "$name" = panic ]; then
      if [ $code -eq 101 ] && grep -q "index out of bounds (line 7)" build/tests/$name.stderr &&
         [ "$(cat build/tests/$name.out)" = "before" ]; then
        echo "ok    $name (aborted with a bounds panic, as it must)"; pass=$((pass + 1))
      else
        echo "FAIL  $name (expected exit 101 and a bounds panic, got exit $code)"; fail=$((fail + 1))
      fi
      continue
    fi
    # A test with tests/expected/NAME.panic must print NAME.txt, then stop with exit 101 and that panic.
    if [ -f tests/expected/$name.panic ]; then
      if [ $code -eq 101 ] && grep -qF "$(cat tests/expected/$name.panic)" build/tests/$name.stderr &&
         cmp -s build/tests/$name.out tests/expected/$name.txt; then
        echo "ok    $name (stopped with: $(cat tests/expected/$name.panic))"; pass=$((pass + 1))
      else
        echo "FAIL  $name (expected exit 101 and: $(cat tests/expected/$name.panic); got exit $code)"
        cat build/tests/$name.stderr; diff build/tests/$name.out tests/expected/$name.txt | head -10
        fail=$((fail + 1))
      fi
      continue
    fi
    if [ $code -ne 0 ] || ! cmp -s build/tests/$name.out tests/expected/$name.txt; then
      echo "FAIL  $name (exit $code)"; diff build/tests/$name.out tests/expected/$name.txt | head -10
      fail=$((fail + 1)); continue
    fi
  fi
  note=""
  if [ $ORACLE -eq 1 ]; then
    native_only=$NATIVE_ONLY
    [ -f tests/expected/$name.panic ] && native_only="$native_only $name" # official Lean computes on
    case " $native_only " in
    *" $name "*)
      if [ $NATIVE -eq 0 ]; then
        echo "skip  $name (native only: needs leanc's output)"; skip=$((skip + 1)); continue
      fi
      note=" (native only)" ;;
    *)
      if lake env lean --run "$src" > build/tests/$name.oracle 2> build/tests/$name.oracle.err &&
         cmp -s build/tests/$name.oracle tests/expected/$name.txt; then
        if [ $NATIVE -eq 1 ]; then note=" (official Lean agrees)"; else note=" (official Lean)"; fi
      else
        echo "FAIL  $name (official Lean output differs from tests/expected/$name.txt)"
        diff build/tests/$name.oracle tests/expected/$name.txt | head -10
        fail=$((fail + 1)); continue
      fi ;;
    esac
  fi
  echo "ok    $name$note"; pass=$((pass + 1))
done

if [ $skip -gt 0 ]; then
  echo "$pass passed, $fail failed, $skip skipped"
else
  echo "$pass passed, $fail failed"
fi
[ $fail -eq 0 ]
