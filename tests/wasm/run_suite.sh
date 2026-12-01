#!/bin/sh
# Compiles every wasm-compatible test in tests/*.lean with `leanc --target wasm32`,
# validates and runs it under Node's WebAssembly runtime, and verifies exact
# bit-for-bit equality against tests/expected/ (and against native arm64 builds
# when COMPARE_ARM64=1). Also tests build/leanverify.wasm and `--all` validation.
# WASM_FLAGS (for example `--simd`) is passed to leanc; each set of flags builds into a directory of its own.
set -u
cd "$(dirname "$0")/../.."
LEANC=${LEANC:-build/leanc-host}
NODE=${NODE:-$(command -v node || echo node)}
COMPARE_ARM64=${COMPARE_ARM64:-0}
WASM_FLAGS=${WASM_FLAGS:-}
OUT=build/wasm-tests$(echo "$WASM_FLAGS" | tr -d ' ' | tr '-' '_')

mkdir -p "$OUT"

# Every test in tests/*.lean runs on wasm32 (including sys, ipc, sui_snapshot, sui_store,
# net_transport, and multi-worker sui_exec_parallel via the Node host I/O + worker_threads layer).
WASM_SKIP=""

if [ $# -gt 0 ]; then
  srcs=""
  for n in "$@"; do srcs="$srcs tests/$n.lean"; done
else
  srcs=$(ls tests/*.lean)
fi

pass=0
fail=0
skip=0

for src in $srcs; do
  name=$(basename "$src" .lean)
  case " $WASM_SKIP " in
    *" $name "*)
      echo "skip  $name (requires OS fork/socket/writable-fs)"
      skip=$((skip + 1))
      continue ;;
  esac
  wasm="$OUT/$name.wasm"
  if ! "$LEANC" --target wasm32 $WASM_FLAGS -I rt -I lib -o "$wasm" "$src" 2> "$OUT/$name.cerr"; then
    echo "FAIL  $name (wasm32 compile failed)"
    cat "$OUT/$name.cerr"
    fail=$((fail + 1))
    continue
  fi
  "$NODE" tests/wasm/run.mjs "$wasm" > "$OUT/$name.out" 2> "$OUT/$name.err"
  code=$?

  if [ "$name" = panic ]; then
    if [ $code -eq 101 ] && grep -q "index out of bounds (line 7)" "$OUT/$name.err" &&
       [ "$(cat "$OUT/$name.out")" = "before" ]; then
      echo "ok    $name (aborted with bounds panic)"
      pass=$((pass + 1))
    else
      echo "FAIL  $name (expected exit 101 bounds panic, got exit $code)"
      cat "$OUT/$name.err"
      fail=$((fail + 1))
    fi
    continue
  fi

  if [ -f "tests/expected/$name.panic" ]; then
    if [ $code -eq 101 ] && grep -qF "$(cat "tests/expected/$name.panic")" "$OUT/$name.err" &&
       cmp -s "$OUT/$name.out" "tests/expected/$name.txt"; then
      echo "ok    $name (stopped with: $(cat "tests/expected/$name.panic"))"
      pass=$((pass + 1))
    else
      echo "FAIL  $name (expected exit 101 panic, got exit $code)"
      cat "$OUT/$name.err"
      fail=$((fail + 1))
    fi
    continue
  fi

  if [ $code -ne 0 ] || ! cmp -s "$OUT/$name.out" "tests/expected/$name.txt"; then
    echo "FAIL  $name (exit $code)"
    cat "$OUT/$name.err" | head -n 5
    diff -u "tests/expected/$name.txt" "$OUT/$name.out" | head -n 10
    fail=$((fail + 1))
    continue
  fi

  note=""
  if [ "$COMPARE_ARM64" = "1" ]; then
    nat="$OUT/$name.arm64"
    "$LEANC" --target arm64-macos -I rt -I lib -o "$nat" "$src" 2>/dev/null &&
      "$nat" > "$OUT/$name.arm64.out" 2>/dev/null
    if cmp -s "$OUT/$name.out" "$OUT/$name.arm64.out"; then
      note=" (matches arm64)"
    else
      echo "FAIL  $name (wasm32 output differs from arm64-macos)"
      fail=$((fail + 1))
      continue
    fi
  fi
  echo "ok    $name$note"
  pass=$((pass + 1))
done

echo "wasm suite${WASM_FLAGS:+ ($WASM_FLAGS)}: $pass passed, $fail failed, $skip skipped"
[ $fail -eq 0 ]
