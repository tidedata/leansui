#!/bin/sh
# End-to-end integration test for `leansui serve`:
# Spawns a real `leansui serve` process against a real populated Sui.Store, exercises:
#   - GET /health & OPTIONS CORS preflight
#   - All 15 Sui JSON-RPC 2.0 methods via curl
#   - Sui gRPC v2 over HTTP/1.1 gRPC-Web (binary + text) for LedgerService, StateService,
#     TransactionExecutionService/SimulateTransaction
#   - Sui gRPC v2 over real HTTP/2 cleartext (h2c) via `curl --http2-prior-knowledge` (nghttp2)
#   - Live server-streaming `SubscriptionService/SubscribeCheckpoints` over BOTH gRPC-Web
#     (HTTP/1.1 chunked) AND HTTP/2 h2c as a new checkpoint arrives in `--dir`
#   - Exact schema and digest parity across JSON-RPC, gRPC-Web, and HTTP/2 h2c
#
# Usage: tests/rpc_server.sh [PATH_TO_LEANSUI_BIN]
set -eu
cd "$(dirname "$0")/.."

if [ $# -ge 1 ]; then
  BIN=$1
elif [ "$(uname -s)" = "Darwin" ]; then
  BIN=build/leansui-arm64
else
  BIN=build/leansui
fi

if [ ! -x "$BIN" ]; then
  echo "FAIL: binary '$BIN' not found or not executable" >&2
  exit 1
fi

T=$(mktemp -d "${TMPDIR:-/tmp}/leansui-rpc-test.XXXXXX")
SRV_PID=""
cleanup() {
  if [ -n "$SRV_PID" ]; then
    kill -TERM "$SRV_PID" 2>/dev/null || true
    wait "$SRV_PID" 2>/dev/null || true
  fi
  rm -rf "$T"
}
trap cleanup EXIT

mkdir -p "$T/store" "$T/live"

# 1. Populate initial store with genesis (0.chk) via `leansui follow --dir`
"$BIN" follow --plain --dir tests/fixtures/chk --from 0 --to 0 --store "$T/store" > "$T/follow.log" 2>&1

# Stage checkpoints 342451157 and 342451158 for live ingestion (hold 342451159 back for streaming test)
cp tests/fixtures/chk/342451157.chk "$T/live/342451157.chk"
cp tests/fixtures/chk/342451158.chk "$T/live/342451158.chk"

# Pick an unused ephemeral TCP port on 127.0.0.1
PORT=$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); p=s.getsockname()[1]; s.close(); print(p)')
URL="http://127.0.0.1:$PORT"

# 2. Launch `leansui serve` in live-follow mode
"$BIN" serve \
  --store "$T/store" \
  --dir "$T/live" \
  --from 342451157 \
  --follow \
  --poll-ms 25 \
  --chain-id 35834a8a \
  --listen "127.0.0.1:$PORT" > "$T/serve.out" 2> "$T/serve.err" &
SRV_PID=$!

# Wait until server is listening and has ingested checkpoint 342451158
ready=0
for _ in $(seq 1 100); do
  if ! kill -0 "$SRV_PID" 2>/dev/null; then
    echo "FAIL: leansui serve exited prematurely" >&2
    cat "$T/serve.out" "$T/serve.err" >&2
    exit 1
  fi
  h=$(curl -sS --max-time 2 "$URL/health" 2>/dev/null || true)
  if [ "$h" = "up" ]; then
    latest=$(curl -sS --max-time 2 -H "Content-Type: application/json" \
      -d '{"jsonrpc":"2.0","id":1,"method":"sui_getLatestCheckpointSequenceNumber","params":[]}' \
      "$URL/" 2>/dev/null || true)
    case "$latest" in
      *'"result":"342451158"'*) ready=1; break ;;
    esac
  fi
  sleep 0.05
done

if [ "$ready" -ne 1 ]; then
  echo "FAIL: leansui serve did not reach checkpoint 342451158 in time" >&2
  cat "$T/serve.out" "$T/serve.err" >&2
  exit 1
fi
echo "ok    leansui serve started on 127.0.0.1:$PORT (head=342451158)"

# 3. Verify CORS preflight (OPTIONS) and /health headers
CORS_HDRS=$(curl -sS -D - -o /dev/null -X OPTIONS \
  -H "Origin: https://example.com" \
  -H "Access-Control-Request-Method: POST" \
  -H "Access-Control-Request-Headers: content-type, x-grpc-web" \
  "$URL/sui.rpc.v2.LedgerService/GetServiceInfo")
echo "$CORS_HDRS" | grep -iq "^access-control-allow-origin: \*"
echo "$CORS_HDRS" | grep -iq "^access-control-expose-headers: .*grpc-status"
echo "$CORS_HDRS" | grep -iq "^access-control-expose-headers: .*grpc-message"
echo "ok    CORS preflight headers verified"

# 4. Run full JSON-RPC + gRPC-Web + HTTP/2 h2c + live SubscribeCheckpoints verification
python3 - "$PORT" "$T/live" "tests/fixtures/chk/342451159.chk" <<'PYEOF'
import base64
import json
import os
import shutil
import socket
import struct
import subprocess
import sys
import threading
import time
import urllib.request

PORT = int(sys.argv[1])
LIVE_DIR = sys.argv[2]
CP_159_SRC = sys.argv[3]
BASE = f"http://127.0.0.1:{PORT}"

# ---- minimal Protobuf wire codec ----
def enc_varint(v):
    out = bytearray()
    while True:
        b = v & 0x7f
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)

def pb_varint(fno, v):
    return enc_varint((fno << 3) | 0) + enc_varint(v)

def pb_bytes(fno, val):
    return enc_varint((fno << 3) | 2) + enc_varint(len(val)) + val

def pb_str(fno, s):
    return pb_bytes(fno, s.encode("utf-8"))

def pb_mask(paths):
    return b"".join(pb_str(1, p) for p in paths)

def pb_decode(buf):
    pos = 0
    fields = []
    while pos < len(buf):
        v, shift = 0, 0
        while True:
            b = buf[pos]; pos += 1
            v |= (b & 0x7f) << shift
            if not (b & 0x80): break
            shift += 7
        fno, wire = v >> 3, v & 7
        if wire == 0:
            vv, sh = 0, 0
            while True:
                b = buf[pos]; pos += 1
                vv |= (b & 0x7f) << sh
                if not (b & 0x80): break
                sh += 7
            fields.append((fno, 0, vv))
        elif wire == 2:
            ln, sh = 0, 0
            while True:
                b = buf[pos]; pos += 1
                ln |= (b & 0x7f) << sh
                if not (b & 0x80): break
                sh += 7
            fields.append((fno, 2, buf[pos:pos+ln]))
            pos += ln
        elif wire == 1:
            fields.append((fno, 1, buf[pos:pos+8])); pos += 8
        elif wire == 5:
            fields.append((fno, 5, buf[pos:pos+4])); pos += 4
        else:
            raise AssertionError(f"unsupported wire {wire}")
    return fields

def pb_first(fields, fno, default=None):
    for n, w, v in fields:
        if n == fno:
            return v
    return default

def pb_all(fields, fno):
    return [v for n, w, v in fields if n == fno]

# ---- JSON-RPC via curl ----
def jrpc(method, params, req_id=1):
    payload = json.dumps({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
    res = subprocess.run(
        ["curl", "-sS", "-f", "-H", "Content-Type: application/json", "-d", payload, f"{BASE}/"],
        capture_output=True, text=True, check=True,
    )
    doc = json.loads(res.stdout)
    assert doc.get("jsonrpc") == "2.0", doc
    assert doc.get("id") == req_id, doc
    assert "error" not in doc, f"{method} returned error: {doc}"
    return doc["result"]

# 1) Core JSON-RPC calls
assert jrpc("sui_getChainIdentifier", []) == "35834a8a"
assert jrpc("sui_getLatestCheckpointSequenceNumber", []) == "342451158"
tot_tx = int(jrpc("sui_getTotalTransactionNumbers", []))
assert tot_tx > 0

cp157 = jrpc("sui_getCheckpoint", ["342451157"])
assert cp157["sequenceNumber"] == "342451157"
cp157_digest = cp157["digest"]
assert len(cp157_digest) >= 32 and len(cp157["transactions"]) > 0
cp157_by_dig = jrpc("sui_getCheckpoint", [cp157_digest])
assert cp157_by_dig["sequenceNumber"] == "342451157"
assert cp157_by_dig["digest"] == cp157_digest

cps_page = jrpc("sui_getCheckpoints", [None, 2, True])
assert len(cps_page["data"]) == 2
assert cps_page["data"][0]["sequenceNumber"] == "342451158"
assert cps_page["data"][1]["sequenceNumber"] == "342451157"
assert cps_page["hasNextPage"] is True

rgp = int(jrpc("suix_getReferenceGasPrice", []))
assert rgp > 0

disc = jrpc("rpc.discover", [])
assert disc["openrpc"] == "1.2.6"
disc_names = {m["name"] for m in disc["methods"]}
for req_m in [
    "sui_getChainIdentifier", "sui_getLatestCheckpointSequenceNumber", "sui_getTotalTransactionNumbers",
    "sui_getCheckpoint", "sui_getCheckpoints", "sui_getObject", "sui_multiGetObjects",
    "sui_getTransactionBlock", "suix_getReferenceGasPrice", "suix_getBalance",
    "suix_getAllBalances", "suix_getCoins", "suix_getOwnedObjects", "sui_dryRunTransactionBlock",
    "rpc.discover",
]:
    assert req_m in disc_names, f"missing {req_m} in rpc.discover"

# Inspect a real transaction from checkpoint 342451157
tx_dig = cp157["transactions"][0]
tx_blk = jrpc("sui_getTransactionBlock", [
    tx_dig,
    {"showInput": True, "showRawInput": True, "showEffects": True, "showRawEffects": True,
     "showEvents": True, "showObjectChanges": True, "showBalanceChanges": True}
])
assert tx_blk["digest"] == tx_dig
assert tx_blk["checkpoint"] == "342451157"
assert tx_blk["effects"]["status"]["status"] == "success"
assert len(tx_blk["rawEffects"]) > 0

# Find a real live object & a real SUI coin owner from checkpoint 342451157's transactions
sample_obj_id = None
coin_owner = None
for td in cp157["transactions"]:
    tb = jrpc("sui_getTransactionBlock", [td, {"showObjectChanges": True, "showBalanceChanges": True}])
    for oc in tb.get("objectChanges", []):
        if sample_obj_id is None and oc.get("objectId") and oc.get("type") in ("created", "mutated"):
            sample_obj_id = oc["objectId"]
        if coin_owner is None and oc.get("objectType") == "0x2::coin::Coin<0x2::sui::SUI>":
            own = oc.get("owner")
            if isinstance(own, dict) and "AddressOwner" in own:
                coin_owner = own["AddressOwner"]
    if sample_obj_id and coin_owner:
        break
assert sample_obj_id is not None
assert coin_owner is not None

obj_resp = jrpc("sui_getObject", [
    sample_obj_id,
    {"showType": True, "showOwner": True, "showPreviousTransaction": True,
     "showBcs": True, "showContent": True, "showStorageRebate": True}
])
assert "data" in obj_resp
obj_data = obj_resp["data"]
assert obj_data["objectId"] == sample_obj_id

multi_resp = jrpc("sui_multiGetObjects", [
    [sample_obj_id, "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"],
    {"showType": True}
])
assert len(multi_resp) == 2
assert multi_resp[0]["data"]["objectId"] == sample_obj_id
assert multi_resp[1]["error"]["code"] == "notExists"

bal = jrpc("suix_getBalance", [coin_owner, "0x2::sui::SUI"])
assert bal["coinType"] == "0x2::sui::SUI"
assert int(bal["totalBalance"]) > 0 and bal["coinObjectCount"] >= 1

all_bals = jrpc("suix_getAllBalances", [coin_owner])
assert any(b["coinType"] == "0x2::sui::SUI" and b["totalBalance"] == bal["totalBalance"] for b in all_bals)

coins_page = jrpc("suix_getCoins", [coin_owner, "0x2::sui::SUI", None, 20])
assert len(coins_page["data"]) >= 1
assert sum(int(c["balance"]) for c in coins_page["data"]) <= int(bal["totalBalance"])

owned_page = jrpc("suix_getOwnedObjects", [coin_owner, {"options": {"showType": True, "showOwner": True}}, None, 20])
assert len(owned_page["data"]) >= 1

# ---- gRPC-Web (HTTP/1.1 binary & text) ----
def grpc_web_call(service_method, req_proto, text_mode=False):
    frame = b"\x00" + struct.pack(">I", len(req_proto)) + req_proto
    if text_mode:
        body = base64.b64encode(frame)
        ct = "application/grpc-web-text+proto"
    else:
        body = frame
        ct = "application/grpc-web+proto"
    req = urllib.request.Request(
        f"{BASE}/{service_method}",
        data=body,
        method="POST",
        headers={"Content-Type": ct, "Accept": ct, "X-Grpc-Web": "1"},
    )
    with urllib.request.urlopen(req, timeout=10) as resp:
        assert resp.status == 200
        hdrs = {k.lower(): v for k, v in resp.headers.items()}
        assert hdrs.get("access-control-allow-origin") == "*"
        assert "grpc-status" in hdrs.get("access-control-expose-headers", "").lower()
        raw = resp.read()
    if text_mode:
        raw = base64.b64decode(raw)
    pos, msg, tr = 0, b"", b""
    while pos < len(raw):
        fl = raw[pos]
        ln = struct.unpack(">I", raw[pos+1:pos+5])[0]
        chunk = raw[pos+5:pos+5+ln]
        pos += 5 + ln
        if fl == 0: msg += chunk
        elif fl == 0x80: tr += chunk
        else: raise AssertionError(f"bad frame flag {fl}")
    assert b"grpc-status:0\r\n" in tr, f"{service_method} trailer={tr!r}"
    return msg

# Find ConsensusCommitPrologue transaction in checkpoint 342451157 and fetch its exact TransactionData BCS
ccp_tx_data = None
for td in cp157["transactions"]:
    tb = jrpc("sui_getTransactionBlock", [td, {"showInput": True}])
    k = tb.get("transaction", {}).get("data", {}).get("transaction", {}).get("kind", "")
    if k.startswith("ConsensusCommitPrologue"):
        tx_bcs_pb = pb_decode(grpc_web_call(
            "sui.rpc.v2.LedgerService/GetTransaction",
            pb_str(1, td) + pb_bytes(2, pb_mask(["transaction.bcs"]))
        ))
        tx_m = pb_decode(pb_first(pb_decode(pb_first(tx_bcs_pb, 1)), 2))
        ccp_tx_data = pb_first(pb_decode(pb_first(tx_m, 1)), 2)
        break
assert ccp_tx_data is not None and len(ccp_tx_data) > 0

dry_res = jrpc("sui_dryRunTransactionBlock", [base64.b64encode(ccp_tx_data).decode("ascii")])
assert dry_res["effects"]["status"]["status"] == "success"
assert int(dry_res["suggestedGasPrice"]) == rgp

print("ok    JSON-RPC 2.0 (all 15 methods verified via curl)")

info_pb = pb_decode(grpc_web_call("sui.rpc.v2.LedgerService/GetServiceInfo", b""))
assert pb_first(info_pb, 2).decode() == "mainnet"
assert pb_first(info_pb, 4) == 342451158
assert pb_first(info_pb, 8).decode() == "leansui/0.3.0"
chain_id_b58 = pb_first(info_pb, 1).decode()

# Also test grpc-web-text+proto round-trip!
info_txt_pb = pb_decode(grpc_web_call("sui.rpc.v2.LedgerService/GetServiceInfo", b"", text_mode=True))
assert pb_first(info_txt_pb, 1).decode() == chain_id_b58
assert pb_first(info_txt_pb, 4) == 342451158

cp_pb = pb_decode(grpc_web_call(
    "sui.rpc.v2.LedgerService/GetCheckpoint",
    pb_varint(1, 342451157) + pb_bytes(3, pb_mask(["sequence_number", "digest", "summary.bcs", "signature", "contents.bcs"]))
))
cp_inner = pb_decode(pb_first(cp_pb, 1))
assert pb_first(cp_inner, 1) == 342451157
assert pb_first(cp_inner, 2).decode() == cp157_digest
assert pb_first(cp_inner, 3) is not None and pb_first(cp_inner, 4) is not None and pb_first(cp_inner, 5) is not None

obj_pb = pb_decode(grpc_web_call(
    "sui.rpc.v2.LedgerService/GetObject",
    pb_str(1, sample_obj_id) + pb_bytes(3, pb_mask(["bcs", "object_id", "version", "digest", "owner", "object_type"]))
))
obj_inner = pb_decode(pb_first(obj_pb, 1))
assert pb_first(obj_inner, 2).decode() == obj_data["objectId"]
assert str(pb_first(obj_inner, 3)) == obj_data["version"]
assert pb_first(obj_inner, 4).decode() == obj_data["digest"]

bobj_pb = pb_decode(grpc_web_call(
    "sui.rpc.v2.LedgerService/BatchGetObjects",
    pb_bytes(1, pb_str(1, sample_obj_id)) + pb_bytes(1, pb_str(1, "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"))
))
assert len(pb_all(bobj_pb, 1)) == 2

tx_pb = pb_decode(grpc_web_call(
    "sui.rpc.v2.LedgerService/GetTransaction",
    pb_str(1, tx_dig) + pb_bytes(2, pb_mask(["digest", "checkpoint", "effects.bcs"]))
))
tx_inner = pb_decode(pb_first(tx_pb, 1))
assert pb_first(tx_inner, 1).decode() == tx_dig
assert pb_first(tx_inner, 6) == 342451157
eff_inner = pb_decode(pb_first(tx_inner, 4))
eff_bcs = pb_decode(pb_first(eff_inner, 1))
assert list(pb_first(eff_bcs, 2)) == tx_blk["rawEffects"]

btx_pb = pb_decode(grpc_web_call(
    "sui.rpc.v2.LedgerService/BatchGetTransactions",
    pb_str(1, tx_dig) + pb_str(1, "11111111111111111111111111111111")
))
assert len(pb_all(btx_pb, 1)) == 2

ep_pb = pb_decode(grpc_web_call("sui.rpc.v2.LedgerService/GetEpoch", b""))
ep_inner = pb_decode(pb_first(ep_pb, 1))
assert pb_first(ep_inner, 1) == int(cp157["epoch"])

gb_pb = pb_decode(grpc_web_call("sui.rpc.v2.StateService/GetBalance", pb_str(1, coin_owner) + pb_str(2, "0x2::sui::SUI")))
gb_inner = pb_decode(pb_first(gb_pb, 1))
assert pb_first(gb_inner, 1).decode() == "0x0000000000000000000000000000000000000000000000000000000000000002::sui::SUI"
assert str(pb_first(gb_inner, 3)) == bal["totalBalance"]
assert str(pb_first(gb_inner, 5)) == bal["totalBalance"]

lb_pb = pb_decode(grpc_web_call("sui.rpc.v2.StateService/ListBalances", pb_str(1, coin_owner)))
assert len(pb_all(lb_pb, 1)) >= 1
assert any(str(pb_first(pb_decode(x), 3)) == bal["totalBalance"] for x in pb_all(lb_pb, 1))

lo_pb = pb_decode(grpc_web_call("sui.rpc.v2.StateService/ListOwnedObjects", pb_str(1, coin_owner) + pb_varint(2, 10)))
assert len(pb_all(lo_pb, 1)) >= 1

ci_pb = pb_decode(grpc_web_call("sui.rpc.v2.StateService/GetCoinInfo", pb_str(1, "0x2::sui::SUI")))
assert pb_first(pb_decode(pb_first(ci_pb, 2)), 2) == 9
assert pb_first(pb_decode(pb_first(ci_pb, 2)), 4).decode() == "SUI"

sim_req = pb_bytes(1, pb_bytes(1, pb_str(1, "TransactionData") + pb_bytes(2, ccp_tx_data)))
sim_pb = pb_decode(grpc_web_call("sui.rpc.v2.TransactionExecutionService/SimulateTransaction", sim_req))
assert pb_first(sim_pb, 3) == rgp
assert pb_first(pb_decode(pb_first(sim_pb, 1)), 4) is not None

print("ok    gRPC-Web (binary + text, all 12 unary sui.rpc.v2 methods & exact parity verified)")

# ---- Real HTTP/2 cleartext (h2c) via curl --http2-prior-knowledge (nghttp2) ----
def h2c_curl(service_method, req_proto):
    frame = b"\x00" + struct.pack(">I", len(req_proto)) + req_proto
    hdr_path = os.path.join(LIVE_DIR, ".h2_hdrs.tmp")
    res = subprocess.run(
        ["curl", "-sS", "--http2-prior-knowledge", "-D", hdr_path,
         "-H", "Content-Type: application/grpc", "-H", "TE: trailers",
         "--data-binary", "@-", f"{BASE}/{service_method}"],
        input=frame, capture_output=True, check=True,
    )
    with open(hdr_path, "r", encoding="latin1") as f:
        hdrs = f.read()
    os.unlink(hdr_path)
    body = res.stdout
    assert hdrs.startswith("HTTP/2 200"), f"expected HTTP/2 200, got: {hdrs!r}"
    assert "content-type: application/grpc" in hdrs.lower(), f"hdrs={hdrs!r}"
    assert "grpc-status: 0" in hdrs.lower(), f"missing grpc-status: 0 trailer in {hdrs!r}"
    assert len(body) >= 5 and body[0] == 0, f"body len={len(body)}"
    ln = struct.unpack(">I", body[1:5])[0]
    assert len(body) == 5 + ln, f"body len={len(body)} != {5 + ln}"
    return body[5:5+ln]

h2_info = pb_decode(h2c_curl("sui.rpc.v2.LedgerService/GetServiceInfo", b""))
assert pb_first(h2_info, 1).decode() == chain_id_b58
assert pb_first(h2_info, 4) == 342451158

h2_cp = pb_decode(h2c_curl(
    "sui.rpc.v2.LedgerService/GetCheckpoint",
    pb_varint(1, 342451157) + pb_bytes(3, pb_mask(["sequence_number", "digest", "summary.bcs"]))
))
h2_cp_inner = pb_decode(pb_first(h2_cp, 1))
assert pb_first(h2_cp_inner, 1) == 342451157
assert pb_first(h2_cp_inner, 2).decode() == cp157_digest

h2_obj = pb_decode(h2c_curl(
    "sui.rpc.v2.LedgerService/GetObject",
    pb_str(1, sample_obj_id) + pb_bytes(3, pb_mask(["object_id", "version", "digest"]))
))
h2_obj_inner = pb_decode(pb_first(h2_obj, 1))
assert pb_first(h2_obj_inner, 2).decode() == obj_data["objectId"]
assert str(pb_first(h2_obj_inner, 3)) == obj_data["version"]
assert pb_first(h2_obj_inner, 4).decode() == obj_data["digest"]

h2_tx = pb_decode(h2c_curl(
    "sui.rpc.v2.LedgerService/GetTransaction",
    pb_str(1, tx_dig) + pb_bytes(2, pb_mask(["digest", "checkpoint", "effects.bcs"]))
))
h2_tx_inner = pb_decode(pb_first(h2_tx, 1))
assert pb_first(h2_tx_inner, 1).decode() == tx_dig
assert pb_first(h2_tx_inner, 6) == 342451157

h2_lb = pb_decode(h2c_curl("sui.rpc.v2.StateService/ListBalances", pb_str(1, coin_owner)))
assert any(str(pb_first(pb_decode(x), 3)) == bal["totalBalance"] for x in pb_all(h2_lb, 1))

h2_sim = pb_decode(h2c_curl("sui.rpc.v2.TransactionExecutionService/SimulateTransaction", sim_req))
assert pb_first(h2_sim, 3) == rgp

# JSON-RPC over HTTP/2 h2c
h2_jrpc = subprocess.run(
    ["curl", "-sS", "--http2-prior-knowledge", "-H", "Content-Type: application/json",
     "-d", '{"jsonrpc":"2.0","id":77,"method":"sui_getChainIdentifier","params":[]}', f"{BASE}/"],
    capture_output=True, text=True, check=True,
)
assert json.loads(h2_jrpc.stdout)["result"] == "35834a8a"

# Negative status checks: NOT_FOUND (5) on h2c, UNIMPLEMENTED (12) on h2c, HTTP 404, JSON-RPC -32601
def h2c_status(service_method, req_proto):
    frame = b"\x00" + struct.pack(">I", len(req_proto)) + req_proto
    hdr_path = os.path.join(LIVE_DIR, ".h2_err.tmp")
    subprocess.run(
        ["curl", "-sS", "--http2-prior-knowledge", "-D", hdr_path, "-o", "/dev/null",
         "-H", "Content-Type: application/grpc", "--data-binary", "@-", f"{BASE}/{service_method}"],
        input=frame, check=True,
    )
    with open(hdr_path, "r", encoding="latin1") as f:
        hdrs = f.read().lower()
    os.unlink(hdr_path)
    return hdrs

nf_hdrs = h2c_status("sui.rpc.v2.LedgerService/GetObject", pb_str(1, "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"))
assert "grpc-status: 5" in nf_hdrs, nf_hdrs
unimpl_hdrs = h2c_status("sui.rpc.v2.LedgerService/NoSuchMethod", b"")
assert "grpc-status: 12" in unimpl_hdrs, unimpl_hdrs
bad_m = subprocess.run(
    ["curl", "-sS", "-H", "Content-Type: application/json",
     "-d", '{"jsonrpc":"2.0","id":99,"method":"sui_unknownMethod","params":[]}', f"{BASE}/"],
    capture_output=True, text=True, check=True,
)
assert json.loads(bad_m.stdout)["error"]["code"] == -32601

print("ok    HTTP/2 h2c via curl --http2-prior-knowledge (nghttp2 gRPC v2 + JSON-RPC + error statuses)")

# ---- Live SubscribeCheckpoints streaming over BOTH HTTP/1.1 gRPC-Web chunked AND raw HTTP/2 h2c ----
sub_req_proto = pb_bytes(1, pb_mask(["sequence_number", "digest"]))
sub_frame = b"\x00" + struct.pack(">I", len(sub_req_proto)) + sub_req_proto

# 1) Open HTTP/1.1 gRPC-Web streaming socket
s_h1 = socket.create_connection(("127.0.0.1", PORT), timeout=5)
s_h1.sendall(
    f"POST /sui.rpc.v2.SubscriptionService/SubscribeCheckpoints HTTP/1.1\r\n"
    f"Host: 127.0.0.1:{PORT}\r\n"
    f"Content-Type: application/grpc-web+proto\r\n"
    f"Content-Length: {len(sub_frame)}\r\n\r\n".encode() + sub_frame
)
# Read HTTP/1.1 chunked response headers
h1_buf = b""
while b"\r\n\r\n" not in h1_buf:
    h1_buf += s_h1.recv(4096)
hdr_end = h1_buf.index(b"\r\n\r\n")
assert b"200 OK" in h1_buf[:hdr_end] and b"transfer-encoding: chunked" in h1_buf[:hdr_end].lower()
h1_rest = h1_buf[hdr_end+4:]

# 2) Open HTTP/2 h2c streaming socket
s_h2 = socket.create_connection(("127.0.0.1", PORT), timeout=5)
def h2_frame(ftype, flags, sid, pay):
    return struct.pack(">I", len(pay))[1:] + bytes([ftype, flags]) + struct.pack(">I", sid) + pay
def hpack_lit(k, v):
    kb, vb = k.encode(), v.encode()
    return b"\x00" + bytes([len(kb)]) + kb + bytes([len(vb)]) + vb
req_blk = (
    b"\x83\x86"  # :method POST, :scheme http
    + hpack_lit(":authority", f"127.0.0.1:{PORT}")
    + hpack_lit(":path", "/sui.rpc.v2.SubscriptionService/SubscribeCheckpoints")
    + hpack_lit("content-type", "application/grpc")
)
s_h2.sendall(
    b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"
    + h2_frame(4, 0, 0, b"")  # SETTINGS
    + h2_frame(1, 0x04, 1, req_blk)  # HEADERS (END_HEADERS)
    + h2_frame(0, 0x01, 1, sub_frame)  # DATA (END_STREAM)
)
# Read server SETTINGS + HEADERS for stream 1
h2_buf = b""
saw_h2_hdrs = False
t0 = time.time()
while not saw_h2_hdrs and time.time() - t0 < 5:
    h2_buf += s_h2.recv(4096)
    pos = 0
    while pos + 9 <= len(h2_buf):
        ln = int.from_bytes(h2_buf[pos:pos+3], "big")
        if pos + 9 + ln > len(h2_buf): break
        ft, fl, sid = h2_buf[pos+3], h2_buf[pos+4], struct.unpack(">I", h2_buf[pos+5:pos+9])[0] & 0x7fffffff
        pos += 9 + ln
        if ft == 1 and sid == 1:
            saw_h2_hdrs = True
    h2_buf = h2_buf[pos:]
assert saw_h2_hdrs, "did not receive initial HTTP/2 HEADERS for SubscribeCheckpoints"

# 3) Drop checkpoint 342451159.chk atomically into LIVE_DIR!
tmp_dst = os.path.join(LIVE_DIR, ".342451159.tmp")
final_dst = os.path.join(LIVE_DIR, "342451159.chk")
shutil.copyfile(CP_159_SRC, tmp_dst)
os.replace(tmp_dst, final_dst)

# 4) Verify HTTP/1.1 gRPC-Web stream receives live chunk for cursor=342451159
t0 = time.time()
while b"\r\n" not in h1_rest and time.time() - t0 < 5:
    h1_rest += s_h1.recv(4096)
sz_end = h1_rest.index(b"\r\n")
chunk_sz = int(h1_rest[:sz_end].decode(), 16)
while len(h1_rest) < sz_end + 2 + chunk_sz + 2:
    h1_rest += s_h1.recv(4096)
h1_chunk = h1_rest[sz_end+2 : sz_end+2+chunk_sz]
assert len(h1_chunk) >= 5 and h1_chunk[0] == 0
h1_msg_len = struct.unpack(">I", h1_chunk[1:5])[0]
h1_sub_pb = pb_decode(h1_chunk[5:5+h1_msg_len])
h1_cursor = pb_first(h1_sub_pb, 1)
h1_cp_pb = pb_decode(pb_first(h1_sub_pb, 2))
h1_cp_dig = pb_first(h1_cp_pb, 2).decode()
assert h1_cursor == 342451159 and pb_first(h1_cp_pb, 1) == 342451159
s_h1.close()

# 5) Verify HTTP/2 h2c stream receives live DATA frame for cursor=342451159
h2_data = b""
t0 = time.time()
while len(h2_data) < 5 and time.time() - t0 < 5:
    h2_buf += s_h2.recv(4096)
    pos = 0
    while pos + 9 <= len(h2_buf):
        ln = int.from_bytes(h2_buf[pos:pos+3], "big")
        if pos + 9 + ln > len(h2_buf): break
        ft, fl, sid = h2_buf[pos+3], h2_buf[pos+4], struct.unpack(">I", h2_buf[pos+5:pos+9])[0] & 0x7fffffff
        pay = h2_buf[pos+9:pos+9+ln]
        pos += 9 + ln
        if ft == 0 and sid == 1:
            h2_data += pay
    h2_buf = h2_buf[pos:]
assert len(h2_data) >= 5 and h2_data[0] == 0
h2_mlen = struct.unpack(">I", h2_data[1:5])[0]
while len(h2_data) < 5 + h2_mlen:
    h2_buf += s_h2.recv(4096)
    pos = 0
    while pos + 9 <= len(h2_buf):
        ln = int.from_bytes(h2_buf[pos:pos+3], "big")
        if pos + 9 + ln > len(h2_buf): break
        ft, sid = h2_buf[pos+3], struct.unpack(">I", h2_buf[pos+5:pos+9])[0] & 0x7fffffff
        pay = h2_buf[pos+9:pos+9+ln]
        pos += 9 + ln
        if ft == 0 and sid == 1:
            h2_data += pay
    h2_buf = h2_buf[pos:]
h2_sub_pb = pb_decode(h2_data[5:5+h2_mlen])
h2_cursor = pb_first(h2_sub_pb, 1)
h2_cp_pb = pb_decode(pb_first(h2_sub_pb, 2))
h2_cp_dig = pb_first(h2_cp_pb, 2).decode()
assert h2_cursor == 342451159 and pb_first(h2_cp_pb, 1) == 342451159
s_h2.close()

# Cross-check streamed digest against JSON-RPC sui_getCheckpoint("342451159")
cp159 = jrpc("sui_getCheckpoint", ["342451159"])
assert cp159["digest"] == h1_cp_dig == h2_cp_dig, (cp159["digest"], h1_cp_dig, h2_cp_dig)
assert jrpc("sui_getLatestCheckpointSequenceNumber", []) == "342451159"

print(f"ok    SubscribeCheckpoints live streaming over gRPC-Web & HTTP/2 h2c (cursor=342451159, digest={h1_cp_dig})")
PYEOF

# 5. Clean SIGTERM shutdown check
kill -TERM "$SRV_PID"
wait "$SRV_PID"
code=$?
SRV_PID=""
if [ "$code" -ne 0 ]; then
  echo "FAIL: leansui serve exited with code $code on SIGTERM" >&2
  exit 1
fi
echo "ok    leansui serve shut down cleanly on SIGTERM (exit 0)"
