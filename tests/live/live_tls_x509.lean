import Sys
import Net.Https
import Net.X509
import Net.RootCAs

/-!
Live HTTPS X.509 + TLS 1.3 CertificateVerify verification harness.

Default (no args):
  - Fetches `checkpoints.mainnet.sui.io`, `fullnode.mainnet.sui.io`, and `github.com`
    with default system roots AND with embedded roots only (must all succeed).
  - Fetches live TLS 1.3 bad-cert hosts (`expired-rsa-dv.ssl.com`, `expired-ecc-dv.ssl.com`,
    `wrong.host.pki.goog`) and `badssl.com` hosts (`expired.badssl.com`,
    `wrong.host.badssl.com`, `self-signed.badssl.com`, `untrusted-root.badssl.com`)
    (must all fail).

Subcommands for `tests/live/run_tls_x509.sh`:
  - `verify-pem <hostname> <pem-path>`: runs `X509.verifyChain` on a PEM chain file.
  - `fetch-local <hostname> <port>`: connects to `127.0.0.1:<port>` with TLS SNI/hostname `<hostname>`.
-/

def containsSubstr (s pat : String) : Bool := Id.run do
  let sb := s.toUTF8
  let pb := pat.toUTF8
  if pb.size == 0 then return true
  if pb.size > sb.size then return false
  let mut i : Nat := 0
  while i + pb.size <= sb.size do
    if Fast.sameAt sb i pb 0 pb.size then
      return true
    i := i + 1
  return false

def fetchWithRoots (host path : String) (roots : Array X509.X509Cert) : IO Https.Response := do
  let c0 := { Https.Client.create host with roots := roots }
  let (r, c1) ← Https.get c0 path
  let _ ← Https.disconnect c1
  return r

def pemToDerArray (pem : ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut pos : Nat := 0
  while pos < pem.size do
    let bIdx := RootCAs.findMarker pem RootCAs.beginMarker pos
    if bIdx >= pem.size then break
    let bodyStart := bIdx + RootCAs.beginMarker.size
    let eIdx := RootCAs.findMarker pem RootCAs.endMarker bodyStart
    if eIdx >= pem.size then break
    let der := RootCAs.decodeBase64Slice pem bodyStart eIdx
    if der.size > 0 then
      out := out.push der
    pos := eIdx + RootCAs.endMarker.size
  return out

def main : IO Unit := do
  let ac ← Sys.argc
  if ac >= 4 then
    let cmd ← Sys.arg 1
    if cmd == "verify-pem" then
      let host ← Sys.arg 2
      let pemPath ← Sys.arg 3
      let pem ← Sys.readFileAll pemPath RootCAs.maxBundleBytes
      let certs := pemToDerArray pem
      let roots ← RootCAs.loadSystemRoots
      let now ← Sys.clockSec
      match X509.verifyChain certs roots host now with
      | .ok c => IO.println s!"OK {host} cn={c.commonName}"
      | .error e => IO.println s!"ERR {host}: {e}"
      return
    if cmd == "fetch-local" then
      let host ← Sys.arg 2
      let port := (← Sys.arg 3).toNat!
      -- Connect directly to 127.0.0.1 while validating TLS SNI & X.509 against `host`
      let c0 := { Https.Client.create host with ip := 0x7F000001, port := port.toUInt16 }
      let (r, c1) ← Https.get c0 "/"
      let _ ← Https.disconnect c1
      IO.println s!"ok={r.ok} status={r.status} err={r.err}"
      return

  let mut failed : Nat := 0
  let sysRoots ← RootCAs.loadSystemRoots
  let embRoots := RootCAs.loadEmbeddedRoots
  IO.println s!"roots: system={sysRoots.size} embedded={embRoots.size}"

  -- 1. Live valid hosts (must SUCCEED with system roots AND with embedded fallback roots)
  let goodHosts : Array (String × String) := #[
    ("checkpoints.mainnet.sui.io", "/0.chk"),
    ("fullnode.mainnet.sui.io", "/"),
    ("github.com", "/")
  ]
  for pair in goodHosts do
    let host := pair.1
    let path := pair.2
    let rSys ← Https.fetch host path
    let okSys := rSys.ok && rSys.status >= 200 && rSys.status < 500
    IO.println s!"{if okSys then "PASS" else "FAIL"} live-sys:{host} ok={rSys.ok} status={rSys.status} body={rSys.body.size} err={rSys.err}"
    if !okSys then failed := failed + 1
    let rEmb ← fetchWithRoots host path embRoots
    let okEmb := rEmb.ok && rEmb.status >= 200 && rEmb.status < 500
    IO.println s!"{if okEmb then "PASS" else "FAIL"} live-emb:{host} ok={rEmb.ok} status={rEmb.status} body={rEmb.body.size} err={rEmb.err}"
    if !okEmb then failed := failed + 1

  -- 2. Live TLS 1.3 bad-cert hosts (must FAIL with precise X.509 refusal)
  let badTls13 : Array (String × String) := #[
    ("expired-rsa-dv.ssl.com", "certificate has expired"),
    ("expired-ecc-dv.ssl.com", "certificate has expired"),
    ("wrong.host.pki.goog", "hostname mismatch")
  ]
  for pair in badTls13 do
    let host := pair.1
    let want := pair.2
    let r ← Https.fetch host "/"
    let ok := !r.ok && containsSubstr r.err want
    IO.println s!"{if ok then "PASS" else "FAIL"} live-bad-tls13:{host} ok={r.ok} err={r.err}"
    if !ok then failed := failed + 1

  -- 3. Live badssl.com hosts over Https.fetch (must ALL FAIL, never accepted)
  let badsslHosts : Array String := #[
    "expired.badssl.com",
    "wrong.host.badssl.com",
    "self-signed.badssl.com",
    "untrusted-root.badssl.com"
  ]
  for host in badsslHosts do
    let r ← Https.fetch host "/"
    let ok := !r.ok
    IO.println s!"{if ok then "PASS" else "FAIL"} live-badssl-https:{host} ok={r.ok} err={r.err}"
    if !ok then failed := failed + 1

  if failed > 0 then
    IO.println s!"LIVE TLS X.509 FAILED ({failed} failures)"
    Sys.exit 1
  IO.println "LIVE TLS X.509: ALL PASSED"
