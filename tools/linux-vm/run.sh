#!/bin/sh
# Runs the Linux builds on this Mac, in a Linux virtual machine of its own (Apple's Virtualization
# framework; nothing to install). The kernel and initramfs are Alpine Linux's netboot files, fetched
# once into build/linux-vm/cache and checked against the SHA-256s below; tools/linux-vm/init.sh is
# the machine's /init. leanc cross-compiles everything here, the machine runs it as root, and its
# output is compared here with tests/expected/, the way tests/run.sh does.
#
#   tools/linux-vm/run.sh [options] [test names]       (default: all tests)
#     --x86        x86_64-linux ELFs, run by Rosetta inside the machine (default: arm64-linux, native)
#     --no-live    skip the network checks (leansui p2p over each transport, verify-object)
#     --seed       x86 only: also compile the client with bootstrap/leanc and with a leanc built from
#                  leanc/*.c (zig cc, freestanding x86-64 Linux, as `make build/leanc-c` does on Linux),
#                  and compare both with build/leanc-host --target x86_64-linux
#
# Besides the suite: tests/backend's stack checks, tests/follow_dir.sh, tools/linux-vm/Probe.lean
# (which of io_uring, AF_XDP, eBPF, core pinning and 2 MiB pages the kernel really gave), and live
# `leansui p2p --verify` over --transport socket, io_uring and xdp (AF_XDP on eth0) and
# `leansui verify-object` on two mainnet objects. Results: build/linux-vm/out-ARCH/.
#
#   LEANC    the compiler (default build/leanc-host)
#   SDKROOT  for swiftc, if the newest SDK does not match the installed Swift compiler
#   ZIG      for --seed (default: zig on PATH)
set -u
cd "$(dirname "$0")/../.."
ARCH=arm64
LIVE=1
SEED=0
while [ $# -gt 0 ]; do
  case "$1" in
  --x86) ARCH=x86_64; shift ;;
  --no-live) LIVE=0; shift ;;
  --seed) SEED=1; shift ;;
  --*) echo "unknown option $1"; exit 2 ;;
  *) break ;;
  esac
done
[ "$(uname -s) $(uname -m)" = "Darwin arm64" ] || { echo "tools/linux-vm/run.sh needs a Mac with Apple silicon"; exit 2; }
LEANC=${LEANC:-build/leanc-host}
[ -x "$LEANC" ] || make "$LEANC" > /dev/null || exit 2

# ---- the machine: Alpine 3.24.4's aarch64 netboot kernel (6.18.60-0-virt), its initramfs and modules
CACHE=build/linux-vm/cache
URL=https://dl-cdn.alpinelinux.org/alpine/v3.24/releases/aarch64/netboot-3.24.4
mkdir -p "$CACHE"
fetch() {
  if [ ! -f "$CACHE/$1" ] || [ "$(shasum -a 256 < "$CACHE/$1" | cut -c1-64)" != "$2" ]; then
    echo "fetching $1"
    curl -fsSL -o "$CACHE/$1.part" "$URL/$1" || { echo "cannot fetch $URL/$1"; exit 2; }
    [ "$(shasum -a 256 < "$CACHE/$1.part" | cut -c1-64)" = "$2" ] || { echo "$1: SHA-256 mismatch"; rm -f "$CACHE/$1.part"; exit 2; }
    mv "$CACHE/$1.part" "$CACHE/$1"
  fi
}
fetch vmlinuz-virt cd05fed9e617b5df93dc62ece9b78c422fd94e9b432a2f7c092714b139d5eef4
fetch initramfs-virt 189402937646965374ef2df5d37f76467135179ae168c88175df2fe3e264a0b0
fetch modloop-virt a726889467d1d4fefa4ba1ed710f28b9db1fbd019ca3eba2d4c6c65b33536343
# The Virtualization framework boots a raw arm64 Image; Alpine ships it as an EFI zboot (PE header,
# "zimg", payload offset and size at bytes 8 and 12, gzip).
if [ ! -f "$CACHE/Image-virt" ]; then
  python3 -I -c '
import gzip, struct, sys
d = open(sys.argv[1], "rb").read()
assert d[4:8] == b"zimg" and d[24:28] == b"gzip", "not a gzip zboot image"
off, size = struct.unpack_from("<II", d, 8)
img = gzip.decompress(d[off:off + size])
assert img[0x38:0x3c] == b"ARMd", "not an arm64 Image"
open(sys.argv[2], "wb").write(img)' "$CACHE/vmlinuz-virt" "$CACHE/Image-virt" || exit 2
fi

VZ=build/linux-vm/vzlinux
if [ ! -x "$VZ" ] || [ tools/linux-vm/vzlinux.swift -nt "$VZ" ]; then
  swiftc -O -o "$VZ" tools/linux-vm/vzlinux.swift || { echo "swiftc failed (if it names an SDK mismatch, set SDKROOT)"; exit 2; }
  codesign --sign - --force --entitlements tools/linux-vm/vzlinux.entitlements "$VZ" || exit 2
fi

# ---- what runs in it
OUT=build/linux-vm/out-$ARCH
rm -rf "$OUT"
mkdir -p "$OUT/bin"
if [ $# -gt 0 ]; then names="$*"; else names=$(for s in tests/*.lean; do basename "$s" .lean; done); fi
F="--target $ARCH-linux"
built=""
fail=0
for n in $names; do
  if $LEANC $F -I rt -I lib -o "$OUT/bin/$n" "tests/$n.lean" 2> "$OUT/$n.err"; then
    built="$built $n"
  else
    echo "FAIL  $n (does not compile)"; cat "$OUT/$n.err"; fail=$((fail + 1))
  fi
done
$LEANC $F -I rt -I lib -I client -o "$OUT/bin/leansui" client/Main.lean || exit 1
$LEANC $F -I rt -I lib -o "$OUT/bin/probe" tools/linux-vm/Probe.lean || exit 1
$LEANC $F -I rt -I lib -o "$OUT/bin/deep" tests/backend/deep.lean || exit 1
if [ $ARCH = arm64 ]; then fits=1000000; else fits=100000; fi
seeds=""
if [ $SEED -eq 1 ]; then
  [ $ARCH = x86_64 ] || { echo "--seed needs --x86 (the seed is an x86-64 Linux ELF)"; exit 2; }
  ZIG=${ZIG:-zig}
  $LEANC $F -I rt -I lib -I client -o "$OUT/leansui.from-host" client/Main.lean || exit 1
  seeds="bootstrap/leanc"
  if command -v "$ZIG" > /dev/null 2>&1; then
    $ZIG cc -target x86_64-linux-none -std=gnu11 -O2 -g0 -Wall -Wextra -Wno-unused-parameter -Wno-missing-field-initializers \
      -ffreestanding -fno-stack-protector -fno-builtin -nostdlib -static -o "$OUT/leanc-c" leanc/*.c || exit 1
    seeds="$seeds $OUT/leanc-c"
  else
    echo "no zig (set ZIG=): checking only bootstrap/leanc, not a leanc built from leanc/*.c"
  fi
fi
OBJECTS=""
if [ $LIVE -eq 1 ]; then
  # the Computer and the Vault that docs/OBJECT-VERIFY.md verifies
  OBJECTS="0x9ca5cd4b906a533ede9945dc5c3c3f1f2212b8d7dc9eabe9dd6a7c6e2e811e41 0xaf54cc9a36cd0d905ee658ed155670128dba6d73caff0f3fe192db84a9e82281"
fi
cat > "$OUT/plan" << EOF
ARCH=$ARCH
CACHE=$CACHE
TESTS="$built"
DEEP_FITS=$fits
FOLLOW=1
LIVE=$LIVE
OBJECTS="$OBJECTS"
SEEDS="$seeds"
EOF

rm -rf build/linux-vm/overlay
mkdir -p build/linux-vm/overlay
cp tools/linux-vm/init.sh build/linux-vm/overlay/init
chmod 755 build/linux-vm/overlay/init
(cd build/linux-vm/overlay && echo init | cpio -o -H newc -R 0:0 2> /dev/null) | gzip -9 > build/linux-vm/overlay.cpio.gz
cat "$CACHE/initramfs-virt" build/linux-vm/overlay.cpio.gz > build/linux-vm/initrd

vzflags="--net"
[ $ARCH = x86_64 ] && vzflags="$vzflags --rosetta"
echo "booting Linux ($ARCH programs$([ $ARCH = x86_64 ] && echo ' through Rosetta'))"
{
  "$VZ" --kernel "$CACHE/Image-virt" --initrd build/linux-vm/initrd --cmdline "console=hvc0 quiet panic=-1" \
    --cpus "${VM_CPUS:-4}" --mem "${VM_MEM:-4096}" --timeout "${VM_TIMEOUT:-3600}" \
    --share "repo=$PWD:ro" --share "out=$PWD/$OUT" $vzflags
  echo $? > "$OUT/vzstatus"
} | tee "$OUT/console.log" | grep '^guest:'
vzstatus=$(cat "$OUT/vzstatus")

# ---- results
R=$OUT/res
pass=0
for n in $built; do
  out=$R/$n.out
  code=$(cat "$R/$n.code" 2> /dev/null || echo "?")
  if [ "$n" = panic ]; then
    if [ "$code" = 101 ] && grep -q "index out of bounds (line 7)" "$R/$n.stderr" && [ "$(cat "$out")" = before ]; then
      echo "ok    $n (aborted with a bounds panic, as it must)"; pass=$((pass + 1))
    else
      echo "FAIL  $n (expected exit 101 and a bounds panic, got exit $code)"; fail=$((fail + 1))
    fi
    continue
  fi
  if [ -f "tests/expected/$n.panic" ]; then
    if [ "$code" = 101 ] && grep -qF "$(cat "tests/expected/$n.panic")" "$R/$n.stderr" && cmp -s "$out" "tests/expected/$n.txt"; then
      echo "ok    $n (stopped with: $(cat "tests/expected/$n.panic"))"; pass=$((pass + 1))
    else
      echo "FAIL  $n (expected exit 101 and: $(cat "tests/expected/$n.panic"); got exit $code)"; fail=$((fail + 1))
    fi
    continue
  fi
  if [ "$code" != 0 ] || ! cmp -s "$out" "tests/expected/$n.txt"; then
    echo "FAIL  $n (exit $code)"; head -5 "$R/$n.stderr" 2> /dev/null; diff "$out" "tests/expected/$n.txt" 2>&1 | head -10
    fail=$((fail + 1)); continue
  fi
  echo "ok    $n"; pass=$((pass + 1))
done
echo "$pass passed, $fail failed (Linux $ARCH, in the virtual machine)"

if [ -f "$R/backend.txt" ]; then
  want=$((fits * (fits + 1) / 2))
  set -- $(sed -n 1p "$R/backend.txt")
  if [ "${3:-}" = 0 ] && [ "${4:-}" = "$want" ]; then echo "ok    stack: $fits levels give $want"; else echo "FAIL  stack: $fits levels: $*"; fail=$((fail + 1)); fi
  set -- $(sed -n 2p "$R/backend.txt")
  if [ "${3:-0}" -gt 128 ] && [ -z "${4:-}" ]; then echo "ok    stack: 16777216 levels stop the program (signal $(($3 - 128)))"; else echo "FAIL  stack: 16777216 levels: $*"; fail=$((fail + 1)); fi
else
  echo "FAIL  stack checks did not run"; fail=$((fail + 1))
fi
if [ -f "$OUT/live/follow_dir.txt" ]; then
  if [ "$(tail -1 "$OUT/live/follow_dir.txt")" = 0 ]; then echo "ok    follow_dir"; else echo "FAIL  follow_dir"; tail -15 "$OUT/live/follow_dir.txt"; fail=$((fail + 1)); fi
fi
for f in probe probe-huge cpu follow-procs; do
  [ -f "$OUT/live/$f.txt" ] && { echo "== $f"; cat "$OUT/live/$f.txt"; }
done
for f in follow follow-p2p-xdp; do
  [ -f "$OUT/live/$f.txt" ] || continue
  echo "== $f"
  grep -E '^leansui: (starting|p2p|.*transport|.*pinned|.*huge)|^bundle walk|^exit' "$OUT/live/$f.txt" | head -8
  grep -E '^\[' "$OUT/live/$f.txt" | tail -1
done
for f in "$OUT"/live/p2p-*.txt "$OUT"/live/verify-*.txt; do
  [ -f "$f" ] || continue
  echo "== $(basename "$f" .txt)"
  grep -E '^(packet_io|transport|checkpoint|certificate|result|status|object|version|verified|total|exit|leansui:)|VERIFIED|FAIL|error' "$f" | head -12
done
if [ $SEED -eq 1 ]; then
  for s in $seeds; do
    b=$(basename "$s")
    if [ -f "$OUT/seed/$b.leansui" ] && cmp -s "$OUT/seed/$b.leansui" "$OUT/leansui.from-host"; then
      echo "ok    $s compiles client/Main.lean to the same bytes as $LEANC $F"
    else
      echo "DIFF  $s: $(tail -3 "$OUT/seed/$b.log" 2> /dev/null | tr '\n' ' ')"
    fi
  done
fi
[ $vzstatus -eq 0 ] || echo "the virtual machine did not stop by itself (status $vzstatus)"
[ $fail -eq 0 ]
