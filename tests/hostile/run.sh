#!/bin/sh
# The fetch tile's HTTPS request (`Src.get`) against hostile servers on 127.0.0.1 (tests/hostile/server.js):
# a declared length or chunk size beyond the client's body cap is refused at once, a server that
# trickles or never stops is cut off at the whole-request deadline, and a body in one-byte chunks is
# parsed in time linear in its size. Native only: needs node, openssl and a leanc for this machine.
#
#   tests/hostile/run.sh       (LEANC=build/leanc-host LEANC_FLAGS="--target arm64-macos" by default)
set -u
cd "$(dirname "$0")/../.."
LEANC=${LEANC:-build/leanc-host}
LEANC_FLAGS=${LEANC_FLAGS:---target arm64-macos}
NODE=${NODE:-$(command -v node || echo /opt/homebrew/bin/node)}
T=$(mktemp -d "${TMPDIR:-/tmp}/leansui-hostile.XXXXXX")
trap 'rm -rf "$T"' EXIT
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes -subj /CN=127.0.0.1 \
  -addext "subjectAltName=IP:127.0.0.1" -addext "keyUsage=critical,digitalSignature" -days 2 \
  -keyout "$T/key.pem" -out "$T/cert.pem" > /dev/null 2>&1 || { echo "openssl failed"; exit 2; }
export SSL_CERT_FILE="$T/cert.pem"
$LEANC $LEANC_FLAGS -I rt -I lib -I client -o "$T/get" tests/hostile/get.lean || { echo "FAIL  does not compile"; exit 1; }
pass=0
fail=0
port=$((40000 + $$ % 20000))

# check MODE WANT_OK MAX_MS [BODY]: the request must end with ok = WANT_OK within MAX_MS ms (with BODY bytes)
check() {
  mode=$1; want=$2; maxms=$3; body=${4:-}
  port=$((port + 1))
  : > "$T/srv.log"
  "$NODE" tests/hostile/server.js "$T/cert.pem" "$T/key.pem" $port $mode 2> "$T/srv.log" &
  srv=$!
  i=0
  while [ $i -lt 50 ] && ! grep -q listening "$T/srv.log"; do sleep 0.1; i=$((i + 1)); done
  /usr/bin/time -l "$T/get" $port > "$T/out" 2> "$T/time" &
  cli=$!
  # a watchdog: twice the allowance and 5 s, then the client is killed
  ( sleep $((maxms * 2 / 1000 + 5)); pkill -P $cli 2> /dev/null; kill $cli 2> /dev/null ) &
  dog=$!
  wait $cli
  code=$?
  kill $dog $srv 2> /dev/null
  wait $dog $srv 2> /dev/null
  line=$(head -1 "$T/out")
  rss=$(awk '/maximum resident set size/ { printf "%d MB", $1 / 1048576 }' "$T/time")
  ms=$(echo "$line" | sed -n 's/.* ms \([0-9]*\)$/\1/p')
  ok=$(echo "$line" | sed -n 's/^ok \([a-z]*\) .*/\1/p')
  got=$(echo "$line" | sed -n 's/.* body \([0-9]*\) ms .*/\1/p')
  if [ $code -eq 0 ] && [ "$ok" = "$want" ] && [ "${ms:-999999}" -le "$maxms" ] && { [ -z "$body" ] || [ "$got" = "$body" ]; }; then
    echo "ok    $mode: $line (max RSS $rss)"; pass=$((pass + 1))
  else
    echo "FAIL  $mode (exit $code; want ok $want within $maxms ms${body:+ with body $body}): $line (max RSS $rss)"; fail=$((fail + 1))
  fi
}

check huge-length false 2000
check huge-chunk false 2000
check tiny-chunks true 6000 7000000
check trickle false 17000
check endless false 17000
echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
