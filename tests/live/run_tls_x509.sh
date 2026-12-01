#!/bin/sh
# End-to-end live TLS 1.3 + X.509 validation suite:
# 1. Live valid hosts (checkpoints.mainnet.sui.io, fullnode.mainnet.sui.io, github.com)
#    under both system roots and embedded fallback roots.
# 2. Live TLS 1.3 bad-cert hosts (expired-rsa-dv.ssl.com, expired-ecc-dv.ssl.com,
#    wrong.host.pki.goog) and badssl.com hosts.
# 3. Live certificate chains fetched from badssl.com (expired, wrong.host, self-signed,
#    untrusted-root) verified directly by X509.verifyChain with exact refusal reasons.
# 4. Local TLS 1.3 HTTPS servers serving valid, expired, wrong-host, self-signed, and
#    untrusted-root certificates, verifying exact Https.get accept/refusal over TLS 1.3.
set -eu
cd "$(dirname "$0")/../.."
LEANC=${LEANC:-build/leanc-host}
LEANC_FLAGS=${LEANC_FLAGS:---target arm64-macos}
NODE=${NODE:-$(command -v node || echo /opt/homebrew/bin/node)}

mkdir -p build/tests
BIN=build/tests/live_tls_x509
$LEANC $LEANC_FLAGS -I rt -I lib -o "$BIN" tests/live/live_tls_x509.lean

echo "=== 1 & 2. Live HTTPS hosts (Sui, GitHub, SSL.com, pki.goog, badssl.com) ==="
"$BIN"

T=$(mktemp -d "${TMPDIR:-/tmp}/leansui-x509-live.XXXXXX")
trap 'rm -rf "$T"' EXIT

echo "=== 3. Real badssl.com certificate chains through X509.verifyChain ==="
python3 - "$T" "$BIN" <<'PY'
import subprocess, sys, re
from concurrent.futures import ThreadPoolExecutor

T, BIN = sys.argv[1], sys.argv[2]
cases = [
    ("expired.badssl.com", "certificate has expired"),
    ("wrong.host.badssl.com", "hostname mismatch"),
    ("self-signed.badssl.com", "self-signed certificate is not in trust store"),
    ("untrusted-root.badssl.com", "untrusted certificate: issuer not found in trust store"),
]

def fetch(host):
    args = ["openssl", "s_client", "-connect", f"{host}:443", "-servername", host, "-showcerts", "-tls1_2"]
    pems = []
    for _ in range(3):
        try:
            r = subprocess.run(args, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=10)
            out = r.stdout + r.stderr
        except subprocess.TimeoutExpired as e:
            out = (e.stdout or b"").decode("utf-8", "ignore") + (e.stderr or b"").decode("utf-8", "ignore")
        pems = re.findall(r"-----BEGIN CERTIFICATE-----.*?-----END CERTIFICATE-----", out, re.S)
        if pems:
            break
    path = f"{T}/{host}.pem"
    open(path, "w").write("\n".join(pems) + "\n")
    return host, path, len(pems)

fetched = dict((h, (p, n)) for h, p, n in (fetch(c[0]) for c in cases))

fail = 0
for host, want in cases:
    path, n = fetched[host]
    out = subprocess.check_output([BIN, "verify-pem", host, path]).decode().strip()
    ok = n > 0 and out.startswith("ERR ") and want in out
    print(f"{'PASS' if ok else 'FAIL'} badssl-x509:{host} ({n} certs) -> {out}")
    if not ok:
        fail += 1
if fail:
    sys.exit(1)
PY

echo "=== 4. Local TLS 1.3 end-to-end servers (valid, expired, wrong-host, self-signed, untrusted-root) ==="
# Generate local trusted CA, untrusted CA, and test leaf certs
openssl req -new -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes \
  -subj "/CN=Local Test Root CA" -days 30 \
  -addext "basicConstraints=critical,CA:TRUE" -addext "keyUsage=critical,keyCertSign" \
  -keyout "$T/ca.key" -out "$T/ca.pem" >/dev/null 2>&1

openssl req -new -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes \
  -subj "/CN=Local Untrusted Root CA" -days 30 \
  -addext "basicConstraints=critical,CA:TRUE" -addext "keyUsage=critical,keyCertSign" \
  -keyout "$T/untr_ca.key" -out "$T/untr_ca.pem" >/dev/null 2>&1

# Valid leaf signed by trusted CA
openssl req -new -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes \
  -subj "/CN=valid.local.test" -keyout "$T/leaf.key" -out "$T/leaf.csr" >/dev/null 2>&1
cat > "$T/valid.ext" <<EXT
basicConstraints=critical,CA:FALSE
keyUsage=critical,digitalSignature
extendedKeyUsage=serverAuth
subjectAltName=DNS:valid.local.test
EXT
openssl x509 -req -in "$T/leaf.csr" -CA "$T/ca.pem" -CAkey "$T/ca.key" -CAcreateserial \
  -days 10 -extfile "$T/valid.ext" -out "$T/valid.pem" >/dev/null 2>&1

# Untrusted-root leaf signed by untrusted CA
openssl x509 -req -in "$T/leaf.csr" -CA "$T/untr_ca.pem" -CAkey "$T/untr_ca.key" -CAcreateserial \
  -days 10 -extfile "$T/valid.ext" -out "$T/untr_leaf.pem" >/dev/null 2>&1

# Self-signed leaf (NOT in ca.pem)
openssl req -new -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes \
  -subj "/CN=self.local.test" -days 10 \
  -addext "basicConstraints=critical,CA:FALSE" -addext "keyUsage=critical,digitalSignature" \
  -addext "subjectAltName=DNS:self.local.test" \
  -keyout "$T/self.key" -out "$T/self.pem" >/dev/null 2>&1

# Expired leaf (using openssl ca with fixed past dates 2020)
mkdir -p "$T/ca_db"
: > "$T/ca_db/index.txt"
echo "1000" > "$T/ca_db/serial"
cat > "$T/ca.cnf" <<CNF
[ca]
default_ca = CA_default
[CA_default]
dir = $T/ca_db
database = \$dir/index.txt
new_certs_dir = \$dir
serial = \$dir/serial
private_key = $T/ca.key
certificate = $T/ca.pem
default_md = sha256
policy = policy_any
x509_extensions = v3_leaf
[policy_any]
commonName = supplied
[v3_leaf]
basicConstraints = critical,CA:FALSE
keyUsage = critical,digitalSignature
extendedKeyUsage = serverAuth
subjectAltName = DNS:expired.local.test
CNF
openssl ca -batch -config "$T/ca.cnf" -startdate 20200101000000Z -enddate 20200601000000Z \
  -in "$T/leaf.csr" -out "$T/expired.pem" >/dev/null 2>&1

# Start a tiny Node TLS 1.3 HTTPS server helper and test all 5 cases
"$NODE" - "$T" "$BIN" <<'JS'
const https = require('https');
const fs = require('fs');
const { execFile } = require('child_process');
const { promisify } = require('util');
const execFileAsync = promisify(execFile);

const T = process.argv[2];
const BIN = process.argv[3];

const cases = [
  { name: 'local-tls13-valid',          cert: `${T}/valid.pem`,     key: `${T}/leaf.key`, host: 'valid.local.test',   wantOk: true,  wantErr: '' },
  { name: 'local-tls13-wrong-host',     cert: `${T}/valid.pem`,     key: `${T}/leaf.key`, host: 'wrong.local.test',   wantOk: false, wantErr: 'hostname mismatch' },
  { name: 'local-tls13-expired',        cert: `${T}/expired.pem`,   key: `${T}/leaf.key`, host: 'expired.local.test', wantOk: false, wantErr: 'certificate has expired' },
  { name: 'local-tls13-self-signed',    cert: `${T}/self.pem`,      key: `${T}/self.key`, host: 'self.local.test',    wantOk: false, wantErr: 'self-signed certificate is not in trust store' },
  { name: 'local-tls13-untrusted-root', cert: `${T}/untr_leaf.pem`, key: `${T}/leaf.key`, host: 'valid.local.test',   wantOk: false, wantErr: 'untrusted certificate: issuer not found in trust store' },
];

(async () => {
  let fail = 0;
  for (const c of cases) {
    const srv = https.createServer({
      cert: fs.readFileSync(c.cert),
      key: fs.readFileSync(c.key),
      minVersion: 'TLSv1.3',
      maxVersion: 'TLSv1.3',
    }, (req, res) => { res.writeHead(200); res.end('ok'); });
    await new Promise(r => srv.listen(0, '127.0.0.1', r));
    const port = srv.address().port;
    const { stdout } = await execFileAsync(BIN, ['fetch-local', c.host, String(port)], {
      env: { ...process.env, SSL_CERT_FILE: `${T}/ca.pem` },
    });
    const out = stdout.trim();
    await new Promise(r => srv.close(r));
    const ok = c.wantOk ? out.startsWith('ok=true status=200') : (out.startsWith('ok=false') && out.includes(c.wantErr));
    console.log(`${ok ? 'PASS' : 'FAIL'} ${c.name}: ${out}`);
    if (!ok) fail++;
  }
  if (fail > 0) process.exit(1);
})();
JS
