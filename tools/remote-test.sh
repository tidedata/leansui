#!/bin/sh
# Runs the test suite as x86-64 Linux ELFs on another machine, over ssh.
#
# leanc cross-compiles, so everything is built here: every tests/*.lean, and the client (whose banner says
# what the processor offers, so which Fast paths ran: AVX-512 where cpuid reports it). The binaries go,
# with the fixtures and data they read, to a fresh directory under /tmp on HOST; each runs there, and
# what it printed is compared here with tests/expected/, the way tests/run.sh does. HOST needs only sh,
# tar and an ssh login; nothing is installed and the directory is removed afterwards.
#
#   tools/remote-test.sh HOST [test names]     (default: all tests)
#
#   LEANC        the compiler (default: build/leanc-host if it is there, else build/leanc)
#   LEANC_FLAGS  default "--target x86_64-linux"
#   SSH          the ssh command (default: ssh)
#   KEEP=1       leave the directory on HOST
set -u
cd "$(dirname "$0")/.."
[ $# -ge 1 ] || { echo "usage: tools/remote-test.sh HOST [test names]"; exit 2; }
host=$1
shift
if [ -z "${LEANC:-}" ]; then
  if [ -x build/leanc-host ]; then LEANC=build/leanc-host; else LEANC=build/leanc; fi
fi
LEANC_FLAGS=${LEANC_FLAGS:---target x86_64-linux}
SSH=${SSH:-ssh}
work=build/remote
rm -rf "$work"
mkdir -p "$work/bin"

if [ $# -gt 0 ]; then names="$*"; else names=$(for s in tests/*.lean; do basename "$s" .lean; done); fi
built=""
for n in $names; do
  if $LEANC $LEANC_FLAGS -I rt -I lib -o "$work/bin/$n" "tests/$n.lean" 2> "$work/$n.err"; then
    built="$built $n"
  else
    echo "FAIL  $n (does not compile)"; cat "$work/$n.err"
  fi
done
$LEANC $LEANC_FLAGS -I rt -I lib -I client -o "$work/bin/leansui" client/Main.lean || exit 1

dir=$($SSH "$host" 'mktemp -d /tmp/leansui-test.XXXXXX') || { echo "cannot reach $host"; exit 2; }
[ -n "$dir" ] || { echo "no directory on $host"; exit 2; }
echo "on $host: $dir"
# (bsdtar, on a Mac, would otherwise add Apple metadata that GNU tar complains about)
tarflags=""
tar --version 2>/dev/null | grep -q bsdtar && tarflags="--no-mac-metadata --no-xattrs"
COPYFILE_DISABLE=1 tar $tarflags -cf - -C "$work" bin -C "$PWD" tests/fixtures tests/zstd data |
  $SSH "$host" "mkdir -p '$dir/build' && tar -C '$dir' -xf -" || { echo "copy to $host failed"; exit 2; }
$SSH "$host" "cd '$dir' && uname -sm && ./bin/leansui | sed 1d && mkdir -p out &&
  for n in $built; do ./bin/\$n > out/\$n.out 2> out/\$n.stderr; echo \$? > out/\$n.code; done"
$SSH "$host" "tar -C '$dir' -cf - out" | tar -C "$work" -xf - || { echo "cannot fetch the results"; exit 2; }
[ "${KEEP:-0}" = 1 ] || $SSH "$host" "rm -rf '$dir'"

pass=0
fail=$(($(echo $names | wc -w) - $(echo $built | wc -w)))
for n in $built; do
  out=$work/out/$n.out
  code=$(cat "$work/out/$n.code" 2> /dev/null || echo "?")
  if [ "$n" = panic ]; then
    if [ "$code" = 101 ] && grep -q "index out of bounds (line 7)" "$work/out/$n.stderr" && [ "$(cat "$out")" = before ]; then
      echo "ok    $n (aborted with a bounds panic, as it must)"; pass=$((pass + 1))
    else
      echo "FAIL  $n (expected exit 101 and a bounds panic, got exit $code)"; fail=$((fail + 1))
    fi
    continue
  fi
  if [ "$code" != 0 ] || ! cmp -s "$out" "tests/expected/$n.txt"; then
    echo "FAIL  $n (exit $code)"; diff "$out" "tests/expected/$n.txt" | head -10
    fail=$((fail + 1)); continue
  fi
  echo "ok    $n"; pass=$((pass + 1))
done
echo "$pass passed, $fail failed (on $host)"
[ $fail -eq 0 ]
