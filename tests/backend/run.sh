#!/bin/sh
# What tests/run.sh cannot see from a program's output: how the compiled code behaves at the machine's
# edges, for one target.
#
#   stack   recursion that fits on the stack gives its result; recursion that does not must stop the
#           program (a fault on the guard below the stack), never run on into the memory under it
#   ring    (AArch64) the Ipc ring's indices are read with load-acquire and the consumer's index is
#           published with store-release, which x86's ordering gives plain loads and stores for free
#
#   tests/backend/run.sh    (LEANC=build/leanc-host LEANC_FLAGS="--target arm64-macos" by default)
set -u
cd "$(dirname "$0")/../.."
LEANC=${LEANC:-build/leanc-host}
LEANC_FLAGS=${LEANC_FLAGS:---target arm64-macos}
T=$(mktemp -d "${TMPDIR:-/tmp}/leansui-backend.XXXXXX")
trap 'rm -rf "$T"' EXIT
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }
case "$LEANC_FLAGS" in *arm64*) a64=1 ;; *) a64=0 ;; esac

# ---- stack
if $LEANC $LEANC_FLAGS -I rt -I lib -o "$T/deep" tests/backend/deep.lean; then
  # AArch64 runs Lean code on a 256 MiB stack of its own, x86-64 on the thread's (8 MiB on macOS and Linux)
  if [ $a64 -eq 1 ]; then fits=1000000; else fits=100000; fi
  out=$("$T/deep" $fits 2> /dev/null)
  want=$((fits * (fits + 1) / 2))
  if [ "$out" = "$want" ]; then ok "stack: $fits levels give $want"; else bad "stack: $fits levels gave '$out', not $want"; fi
  # 2^24 levels take at least 2^24 * 24 bytes = 384 MiB
  deep=16777216
  if [ $a64 -eq 1 ] && [ "$(uname -s)" = Darwin ]; then
    # Just past the end of the 256 MiB, which before the guard ran on into the 64.5 MiB of rw mappings
    # macOS puts under it: the bytes a level takes, from how much more memory 3M levels touch than 1M
    rss() { /usr/bin/time -l "$T/deep" $1 2>&1 > /dev/null | awk '/maximum resident/ { print $1 }'; }
    r1=$(rss 1000000); r3=$(rss 3000000)
    per=$(( (r3 - r1 + 1999999) / 2000000 ))
    if [ $per -ge 16 ]; then deep=$(( (272 << 20) / per )); else bad "stack: a level takes $per bytes?"; fi
  fi
  out=$("$T/deep" $deep 2> /dev/null)
  code=$?
  if [ $code -gt 128 ] && [ -z "$out" ]; then
    ok "stack: $deep levels stop the program (signal $((code - 128)))"
  else
    bad "stack: $deep levels ran past the stack: exit $code, printed '$out'"
  fi
else
  bad "stack: tests/backend/deep.lean does not compile"
fi

# ---- ring
if [ $a64 -eq 1 ]; then
  if $LEANC $LEANC_FLAGS -I rt -I lib -o "$T/ipc" tests/ipc.lean; then
    case "$LEANC_FLAGS" in
    *linux*)
      # leanc's static arm64-linux ELF has program headers only (no section table), so GNU objdump -d
      # sees no sections; extract PT_LOAD[0]'s code bytes [0x1000 .. p_filesz] and disassemble as aarch64.
      python3 -I -c 'import struct,sys; d=open(sys.argv[1],"rb").read(); n=struct.unpack_from("<Q",d,96)[0]; open(sys.argv[2],"wb").write(d[0x1000:n])' "$T/ipc" "$T/ipc.code"
      objdump -D -b binary -m aarch64 "$T/ipc.code" > "$T/ipc.dis" 2> /dev/null
      ;;
    *)
      objdump -d "$T/ipc" > "$T/ipc.dis" 2> /dev/null
      ;;
    esac
    # nothing in Rt needs ordered accesses: these are Ring.push's and Ring.pop's (and isEmpty's, depth's)
    acq=$(grep -cE '\sldar\s' "$T/ipc.dis"); rel=$(grep -cE '\sstlr\s' "$T/ipc.dis")
    if [ "$acq" -ge 2 ] && [ "$rel" -ge 1 ]; then
      ok "ring: $acq load-acquires, $rel store-releases"
    else
      bad "ring: $acq load-acquires and $rel store-releases in an Ipc program (want 2 and 1 at least)"
    fi
    out=$("$T/ipc")
    case "$out" in
    *"checksum match: true, order errors: 0, consumer done: true"*) ok "ring: $out" ;;
    *) bad "ring: $out" ;;
    esac
  else
    bad "ring: tests/ipc.lean does not compile"
  fi
fi

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
