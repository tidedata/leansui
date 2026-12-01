#!/bin/sh
# How `leansui follow` ends when it is told to, natively, without the network (the fixtures, and a
# second source that does not resolve, so the follower keeps running after the last fixture):
#
# 1. SIGINT (ctrl-c) or SIGTERM to the supervisor ends the run as --duration does: the --json
#    document and the summary are printed, --json-file is written last, and every tile is gone.
# 2. A supervisor killed outright (SIGKILL) leaves no tile behind: the --metrics tile, too, exits
#    within the 15 s heartbeat timeout and frees its port for the next run.
# 3. --metrics answers a scrape at once while other connections to it send nothing.
# 4. A bundle walker that dies before it reports (here SIGKILL) is a walk that failed: follow and
#    bundle stop with an error instead of waiting for its report forever.
#
#   tests/follow_signals.sh build/leansui-arm64      (or any leansui binary for this machine)
set -u
# job control: without it a background job starts with SIGINT ignored, as a terminal's would not
set -m
cd "$(dirname "$0")/.."
BIN=${1:-build/leansui-arm64}
T=$(mktemp -d "${TMPDIR:-/tmp}/leansui-signals.XXXXXX")
trap 'pkill -9 -f "$T/" 2>/dev/null; rm -rf "$T"' EXIT
PORT=$((20000 + $$ % 20000))
COMMON="--plain --dir tests/fixtures --source https://no-such-host.invalid --from 342451157 --authenticator-state tests/fixtures/usersig/authstate-342086723.obj"
fail=0

# gone NAME SECONDS: wait until no process has $T/NAME in its command line
gone() {
  i=0
  while pgrep -f "$T/$1" > /dev/null 2>&1; do
    i=$((i + 1))
    [ $i -gt $(($2 * 10)) ] && return 1
    sleep 0.1
  done
  return 0
}

for sig in INT TERM; do
  "$BIN" follow $COMMON --json --json-file "$T/$sig.json" --quarantine "$T/q$sig" > "$T/$sig.out" 2> "$T/$sig.err" &
  pid=$!
  # Wait for the 5 fixture checkpoints (342451157..342451161) to commit before interrupting (2-CPU runners need >4s).
  i=0
  while [ $i -lt 200 ]; do
    grep -q 'checkpoint=342451161' "$T/$sig.err" 2>/dev/null && break
    sleep 0.1
    i=$((i + 1))
  done
  sleep 0.5
  kill -$sig $pid
  wait $pid
  code=$?
  if [ $code -eq 0 ] && head -c 1 "$T/$sig.out" | grep -q '{' && grep -q '^accepted 5 checkpoints' "$T/$sig.err" &&
     grep -q 'interrupted' "$T/$sig.err" && grep -q '"sequenceNumber": 342451161' "$T/$sig.json" && gone "q$sig" 5; then
    echo "ok    SIG$sig: exit 0, the JSON document, the summary and --json-file written, no tile left"
  else
    echo "FAIL  SIG$sig: exit $code, $(wc -c < "$T/$sig.out") bytes of stdout"; tail -3 "$T/$sig.err"; fail=1
  fi
done

"$BIN" follow $COMMON --metrics $PORT --quarantine "$T/qkill" > "$T/kill.out" 2> "$T/kill.err" &
pid=$!
sleep 4
kill -9 $pid
wait $pid 2> /dev/null
if gone qkill 25; then
  if "$BIN" follow $COMMON --metrics $PORT --duration 2 --quarantine "$T/qagain" > "$T/again.out" 2> "$T/again.err"; then
    echo "ok    SIGKILL: every tile gone, the --metrics port free again"
  else
    echo "FAIL  SIGKILL: the next run on the same --metrics port failed"; tail -2 "$T/again.err"; fail=1
  fi
else
  echo "FAIL  SIGKILL: tiles still running 25 s after the supervisor was killed:"; pgrep -fl "$T/qkill"; fail=1
fi

# ten connections that send nothing, then a scrape: it must not wait behind them (2 s each)
"$BIN" follow $COMMON --metrics $PORT --duration 40 --quarantine "$T/qidle" > "$T/idle.out" 2> "$T/idle.err" &
pid=$!
sleep 2
scrape=$(python3 -I -c '
import socket, sys, time
port = int(sys.argv[1])
idle = [socket.create_connection(("127.0.0.1", port)) for _ in range(10)]
time.sleep(0.3)
t = time.time()
s = socket.create_connection(("127.0.0.1", port))
s.settimeout(30)
s.sendall(b"GET /metrics HTTP/1.1\r\nHost: localhost\r\n\r\n")
data = b""
while True:
    d = s.recv(65536)
    if not d:
        break
    data += d
print(int((time.time() - t) * 1000), data.split(b"\r\n")[0].decode(), b"leansui_" in data)
' $PORT 2>&1)
kill -INT $pid
wait $pid
set -- $scrape
if [ "${1:-}" -lt 1000 ] 2> /dev/null && [ "$2 $3 $4" = "HTTP/1.1 200 OK" ] && [ "${5:-}" = True ]; then
  echo "ok    --metrics with ten idle connections open: a scrape answered at once"
else
  echo "FAIL  --metrics with ten idle connections open: $scrape (ms, status, metrics)"; fail=1
fi

# firstchild PID: the first process PID forked (the lowest pid of its children), once there is one
firstchild() {
  i=0
  while [ $i -lt 1000 ]; do
    c=$(pgrep -P "$1" 2> /dev/null | sort -n | head -1)
    [ -n "$c" ] && { echo "$c"; return 0; }
    i=$((i + 1))
  done
  return 1
}

# no --trust-checkpoint: one walker checks entries 0 to 1302 (about a second); it is forked first
"$BIN" follow --plain --dir tests/fixtures --from 342451157 --authenticator-state tests/fixtures/usersig/authstate-342086723.obj \
  --verify-tiles 1 --fetch-tiles 1 --duration 20 --quarantine "$T/qwalk" > "$T/walk.out" 2> "$T/walk.err" &
pid=$!
w=$(firstchild $pid) && kill -9 "$w"
wait $pid
code=$?
if [ $code -eq 1 ] && grep -q 'bundle walk failed: walker 0 .* exited without reporting' "$T/walk.err" && grep -q '^accepted 0 checkpoints' "$T/walk.out"; then
  echo "ok    a follow walker killed: exit 1, the walk failed, nothing accepted"
else
  echo "FAIL  a follow walker killed: exit $code"; tail -2 "$T/walk.out"; tail -2 "$T/walk.err"; fail=1
fi
"$BIN" bundle --walkers 2 > "$T/bundle.out" 2> "$T/bundle.err" &
pid=$!
w=$(firstchild $pid) && kill -9 "$w"
i=0
while kill -0 $pid 2> /dev/null && [ $i -lt 150 ]; do sleep 0.1; i=$((i + 1)); done
if kill -0 $pid 2> /dev/null; then
  kill -9 $pid; wait $pid 2> /dev/null
  echo "FAIL  a bundle walker killed: still running after 15 s"; fail=1
else
  wait $pid
  code=$?
  if [ $code -eq 1 ] && grep -q 'INVALID: walker 0 .* exited without reporting' "$T/bundle.out"; then
    echo "ok    a bundle walker killed: exit 1, the walk failed"
  else
    echo "FAIL  a bundle walker killed: exit $code"; tail -2 "$T/bundle.out"; fail=1
  fi
fi

if [ $fail -eq 0 ]; then echo "ok    follow_signals"; else echo "FAIL  follow_signals"; exit 1; fi
