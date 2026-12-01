import Crypto.Sha256
import Crypto.Hmac
import Crypto.X25519
import Crypto.ChaChaPoly
import Crypto.AesGcm
import Net.X509
import Net.RootCAs

/-!
# A TLS 1.3 client (RFC 8446), without I/O

Pure Lean 4 TLS 1.3 client supporting X25519 key exchange, `TLS_CHACHA20_POLY1305_SHA256`
and `TLS_AES_128_GCM_SHA256`, full RFC 5280 / RFC 6125 X.509 certificate chain validation
(`Net/X509.lean`), and RFC 8446 §4.4.3 `CertificateVerify` verification (`ecdsa_secp256r1_sha256`,
`ecdsa_secp384r1_sha384`, `rsa_pss_rsae_sha256/384/512`, `rsa_pss_pss_sha256/384/512`, `ed25519`).

Full X.509 and `CertificateVerify` validation is **enabled by default** in `start` and
`startVerified` (and in `Net/Https.lean`). `startUnverified` and `startWithHello` are
provided strictly for replaying recorded RFC 8448 traces or synthetic framing-only tests.

Everything here is a pure function over byte arrays. A connection is a `Conn` value:
`start` / `startVerified` makes one and puts the ClientHello in its output, `feed` takes
bytes from the network and returns the updated connection with any bytes to send in `out`
and any decrypted application data in `app`, `write` encrypts application data into `out`.
The socket loop is in `Net/Https.lean`.
-/

namespace Tls13

-- ------------------------------------------------------------------ bytes

def push16 (b : ByteArray) (v : Nat) : ByteArray := (b.push (v >>> 8).toUInt8).push v.toUInt8

def push24 (b : ByteArray) (v : Nat) : ByteArray := push16 (b.push (v >>> 16).toUInt8) v

@[inline] def u8 (b : ByteArray) (o : Nat) : Nat := if o < b.size then b[o]!.toNat else 0

@[inline] def u16 (b : ByteArray) (o : Nat) : Nat := (u8 b o <<< 8) ||| u8 b (o + 1)

@[inline] def u24 (b : ByteArray) (o : Nat) : Nat := (u8 b o <<< 16) ||| (u8 b (o + 1) <<< 8) ||| u8 b (o + 2)

/-- `b[o, o + n)`, or empty if that runs past the end. -/
def slice (b : ByteArray) (o n : Nat) : ByteArray :=
  if o + n <= b.size then b.extract o (o + n) else ByteArray.empty

/-- Equality looking at every byte (for MACs). -/
def ctEq (a b : ByteArray) : Bool := Id.run do
  if a.size != b.size then
    return false
  let mut acc : UInt8 := 0
  for i in [0:a.size] do
    acc := acc ||| (a[i]! ^^^ b[i]!)
  return acc == 0

-- -------------------------------------------------------------- constants

def suiteAes128Gcm : Nat := 0x1301
def suiteChaCha : Nat := 0x1303
def groupX25519 : Nat := 0x001d

-- content types
def ctChangeCipherSpec : UInt8 := 20
def ctAlert : UInt8 := 21
def ctHandshake : UInt8 := 22
def ctAppData : UInt8 := 23

-- handshake message types
def hsClientHello : Nat := 1
def hsServerHello : Nat := 2
def hsNewSessionTicket : Nat := 4
def hsEncryptedExtensions : Nat := 8
def hsCertificate : Nat := 11
def hsCertificateRequest : Nat := 13
def hsCertificateVerify : Nat := 15
def hsFinished : Nat := 20
def hsKeyUpdate : Nat := 24
def hsMessageHash : Nat := 254

/-- A ServerHello with this random is a HelloRetryRequest (SHA-256 of "HelloRetryRequest"). -/
def hrrRandom : ByteArray := Sha256.hash "HelloRetryRequest".toUTF8

/-- The largest record body allowed: 2^14 bytes of plaintext plus up to 256 of expansion. -/
def maxRecord : Nat := 16384 + 256

-- ---------------------------------------------------------- record layer

/-- One direction's record protection: the traffic secret, key and IV derived from it, and the record
sequence number. `suite` 0 means records are not protected yet. -/
structure Dir where
  suite : Nat
  secret : ByteArray
  key : ByteArray
  iv : ByteArray
  aes : AesGcm.Key
  seq : UInt64

def Dir.plain : Dir := ⟨0, ByteArray.empty, ByteArray.empty, ByteArray.empty, ⟨#[], #[], #[]⟩, 0⟩

/-- Traffic keys from a traffic secret (RFC 8446, section 7.3). -/
def Dir.ofSecret (suite : Nat) (secret : ByteArray) : Dir :=
  let keyLen := if suite == suiteAes128Gcm then 16 else 32
  let key := Hkdf.expandLabel secret "key" ByteArray.empty keyLen
  let iv := Hkdf.expandLabel secret "iv" ByteArray.empty 12
  let aes : AesGcm.Key := if suite == suiteAes128Gcm then AesGcm.Key.init key else ⟨#[], #[], #[]⟩
  ⟨suite, secret, key, iv, aes, 0⟩

/-- The per-record nonce: the IV XORed with the sequence number, right-aligned. -/
def Dir.nonce (d : Dir) : ByteArray := Id.run do
  let mut n := d.iv
  for i in [0:8] do
    n := n.set! (4 + i) (n[4 + i]! ^^^ (d.seq >>> (8 * (7 - i)).toUInt64).toUInt8)
  return n

/-- The 5-byte header of an encrypted record whose body is `len` bytes. -/
def recordHeader (ctype : UInt8) (len : Nat) : ByteArray :=
  push16 (push16 ((ByteArray.emptyWithCapacity 5).push ctype) 0x0303) len

/-- Protects `data` as one record of inner type `ctype`: the whole record, and the direction with its
sequence number advanced. `data` must be at most 2^14 bytes. -/
def Dir.seal (d : Dir) (ctype : UInt8) (data : ByteArray) : ByteArray × Dir :=
  let inner := data.push ctype
  let hdr := recordHeader ctAppData (inner.size + 16)
  let body := if d.suite == suiteAes128Gcm then AesGcm.encrypt d.aes d.nonce hdr inner
    else ChaChaPoly.encrypt d.key d.nonce hdr inner
  (hdr ++ body, { d with seq := d.seq + 1 })

/-- Removes the protection from the record with header `hdr` and body `body`: the inner plaintext
(content, then its type, then zero padding), or `none` if the tag does not check out. -/
def Dir.unseal (d : Dir) (hdr body : ByteArray) : Option ByteArray × Dir :=
  let pt := if d.suite == suiteAes128Gcm then AesGcm.decrypt d.aes d.nonce hdr body
    else ChaChaPoly.decrypt d.key d.nonce hdr body
  (pt, { d with seq := d.seq + 1 })

/-- The next generation of a traffic secret (KeyUpdate, RFC 8446 section 7.2). -/
def Dir.next (d : Dir) : Dir := Dir.ofSecret d.suite (Hkdf.expandLabel d.secret "traffic upd" ByteArray.empty 32)

-- ----------------------------------------------------------- ClientHello

def ext (b : ByteArray) (typ : Nat) (body : ByteArray) : ByteArray := push16 (push16 b typ) body.size ++ body


/-- A one-byte array. -/
def one (x : Nat) : ByteArray := (ByteArray.emptyWithCapacity 8).push x.toUInt8

/-- The extensions of our ClientHello. `cookie` is empty unless a HelloRetryRequest sent one. -/
def helloExtensions (host : String) (pub cookie : ByteArray) : ByteArray := Id.run do
  let name := host.toUTF8
  let mut e := ByteArray.emptyWithCapacity 256
  -- server_name: one host_name entry (Google's front end routes on it)
  if name.size > 0 then
    let sn := push16 ((push16 ByteArray.empty (name.size + 3)).push 0) name.size
    e := ext e 0x0000 (sn ++ name)
  -- supported_versions: TLS 1.3 only
  e := ext e 0x002b (push16 (one 2) 0x0304)
  -- supported_groups: x25519 only
  e := ext e 0x000a (push16 (push16 ByteArray.empty 2) groupX25519)
  -- signature_algorithms: ECDSA P-256/P-384, RSA-PSS (SHA-256/384/512), RSA PKCS#1 (for X.509 certs), Ed25519
  let algs : Array Nat := #[0x0403, 0x0804, 0x0401, 0x0503, 0x0805, 0x0501, 0x0806, 0x0601, 0x0807]
  let mut sa := push16 ByteArray.empty (2 * algs.size)
  for a in algs do
    sa := push16 sa a
  e := ext e 0x000d sa
  -- application_layer_protocol_negotiation: HTTP/1.1
  let proto := "http/1.1".toUTF8
  let alpn := (push16 ByteArray.empty (proto.size + 1)).push proto.size.toUInt8
  e := ext e 0x0010 (alpn ++ proto)
  -- psk_key_exchange_modes: psk_dhe_ke (no PSK is ever offered)
  e := ext e 0x002d (push16 ByteArray.empty 0x0101)
  -- key_share: one x25519 share
  let ks := push16 (push16 (push16 ByteArray.empty (pub.size + 4)) groupX25519) pub.size
  e := ext e 0x0033 (ks ++ pub)
  -- cookie, echoed from a HelloRetryRequest
  if cookie.size > 0 then
    e := ext e 0x002c (push16 ByteArray.empty cookie.size ++ cookie)
  return e

/-- A ClientHello handshake message (with its 4-byte header). -/
def clientHello (host : String) (random sid pub cookie : ByteArray) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 512
  b := push16 b 0x0303
  b := b ++ random
  b := b.push sid.size.toUInt8
  b := b ++ sid
  -- cipher suites: ChaCha20 first, as the faster of the two without AES instructions
  b := push16 (push16 (push16 b 4) suiteChaCha) suiteAes128Gcm
  b := (b.push 1).push 0
  let e := helloExtensions host pub cookie
  b := push16 b e.size
  b := b ++ e
  return push24 (one hsClientHello) b.size ++ b

/-- An unprotected record. -/
def plainRecord (ctype : UInt8) (version : Nat) (data : ByteArray) : ByteArray :=
  push16 (push16 (one ctype.toNat) version) data.size ++ data

-- ------------------------------------------------------------- connection

def stWaitServerHello : Nat := 0
def stWaitEncryptedExtensions : Nat := 1
def stWaitCertOrRequest : Nat := 2
def stWaitCert : Nat := 3
def stWaitCertVerify : Nat := 4
def stWaitFinished : Nat := 5
def stConnected : Nat := 6
/-- The server sent close_notify. -/
def stClosed : Nat := 7
def stFailed : Nat := 8

/-- A client connection. -/
structure Conn where
  state : Nat
  /-- Why the connection failed (`state = stFailed`). -/
  err : String
  host : String
  suite : Nat
  priv : ByteArray
  pub : ByteArray
  random : ByteArray
  sessionId : ByteArray
  /-- The handshake messages so far, concatenated (hashed when a secret needs it). -/
  transcript : ByteArray
  hsSecret : ByteArray
  master : ByteArray
  cHs : ByteArray
  sHs : ByteArray
  rd : Dir
  wr : Dir
  /-- Received bytes not yet a whole record. -/
  inBuf : ByteArray
  /-- Handshake bytes not yet a whole message. -/
  hsBuf : ByteArray
  /-- Bytes to send. -/
  out : ByteArray
  /-- Application data received. -/
  app : ByteArray
  certReq : Bool
  certCtx : ByteArray
  retried : Bool
  /-- Whether X.509 chain and CertificateVerify validation are enforced (true by default). -/
  verifyCert : Bool
  /-- Trusted root CA certificates used when `verifyCert` is true. -/
  roots : Array X509.X509Cert
  /-- Current Unix epoch seconds for certificate validity checks (0 skips wall-clock check). -/
  nowSec : UInt64
  /-- Verified server leaf certificate after Certificate validation. -/
  serverCert : Option X509.X509Cert

def fail (c : Conn) (why : String) : Conn := { c with state := stFailed, err := why }

def zeros32 : ByteArray := Id.run do
  let mut z := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do
    z := z.push 0
  return z

def emptyHash : ByteArray := Sha256.hash ByteArray.empty

/-- A connection to `host` with explicit verification configuration. -/
def startWithConfig (host : String) (random sid priv : ByteArray)
    (roots : Array X509.X509Cert) (nowSec : UInt64) (verifyCert : Bool) : Conn :=
  let pub := X25519.publicKey priv
  let hello := clientHello host random sid pub ByteArray.empty
  { state := stWaitServerHello, err := "", host := host, suite := 0, priv := priv, pub := pub, random := random,
    sessionId := sid, transcript := hello, hsSecret := ByteArray.empty, master := ByteArray.empty,
    cHs := ByteArray.empty, sHs := ByteArray.empty, rd := Dir.plain, wr := Dir.plain, inBuf := ByteArray.empty,
    hsBuf := ByteArray.empty, out := plainRecord ctHandshake 0x0301 hello, app := ByteArray.empty, certReq := false,
    certCtx := ByteArray.empty, retried := false, verifyCert := verifyCert, roots := roots, nowSec := nowSec,
    serverCert := none }

/-- A connection to `host` with full X.509 + CertificateVerify validation against `roots` at `nowSec`. -/
def startVerified (host : String) (random sid priv : ByteArray)
    (roots : Array X509.X509Cert) (nowSec : UInt64) : Conn :=
  startWithConfig host random sid priv roots nowSec true

/-- A connection to `host` with full X.509 + CertificateVerify validation enabled by default
(against `RootCAs.loadEmbeddedRoots`). For system trust stores + wall-clock checks, use
`startVerified` with `RootCAs.loadSystemRoots` and `Sys.clockSec` (as `Net/Https.lean` does). -/
def start (host : String) (random sid priv : ByteArray) : Conn :=
  startWithConfig host random sid priv RootCAs.loadEmbeddedRoots 0 true

/-- Unverified connection strictly for synthetic framing-only tests without real certificates. -/
def startUnverified (host : String) (random sid priv : ByteArray) : Conn :=
  startWithConfig host random sid priv #[] 0 false

/-- A connection that is not one (closed, nothing in it): a placeholder until `start`. -/
def idle : Conn :=
  { state := stClosed, err := "", host := "", suite := 0, priv := ByteArray.empty, pub := ByteArray.empty,
    random := ByteArray.empty, sessionId := ByteArray.empty, transcript := ByteArray.empty,
    hsSecret := ByteArray.empty, master := ByteArray.empty, cHs := ByteArray.empty, sHs := ByteArray.empty,
    rd := Dir.plain, wr := Dir.plain, inBuf := ByteArray.empty, hsBuf := ByteArray.empty, out := ByteArray.empty,
    app := ByteArray.empty, certReq := false, certCtx := ByteArray.empty, retried := false,
    verifyCert := true, roots := #[], nowSec := 0, serverCert := none }

/-- A connection that sends the given ClientHello message (header included) instead of building one: for
replaying recorded RFC 8448 handshakes (without certificate validation). -/
def startWithHello (hello priv : ByteArray) : Conn :=
  let sidLen := u8 hello 38
  { startUnverified "" ByteArray.empty ByteArray.empty priv with
    random := slice hello 6 32, sessionId := slice hello 39 sidLen, transcript := hello,
    out := plainRecord ctHandshake 0x0301 hello }

/-- Same as `startWithHello`, but with full X.509 + CertificateVerify validation enabled against `roots`. -/
def startWithHelloVerified (hello priv : ByteArray) (host : String)
    (roots : Array X509.X509Cert) (nowSec : UInt64) : Conn :=
  let sidLen := u8 hello 38
  { startWithConfig host ByteArray.empty ByteArray.empty priv roots nowSec true with
    random := slice hello 6 32, sessionId := slice hello 39 sidLen, transcript := hello,
    out := plainRecord ctHandshake 0x0301 hello }

-- ---------------------------------------------------------------- handshake

/-- The ServerHello, or a HelloRetryRequest (RFC 8446, sections 4.1.3 and 4.1.4). -/
def onServerHello (c : Conn) (msg : ByteArray) : Conn := Id.run do
  if msg.size < 4 + 38 then
    return fail c "ServerHello too short"
  let random := slice msg 6 32
  let sidLen := u8 msg 38
  let mut o := 39 + sidLen
  let sid := slice msg 39 sidLen
  let suite := u16 msg o
  let comp := u8 msg (o + 2)
  let extLen := u16 msg (o + 3)
  o := o + 5
  if o + extLen != msg.size then
    return fail c "ServerHello: bad extensions length"
  let mut version := 0
  let mut group := 0
  let mut key := ByteArray.empty
  let mut cookie := ByteArray.empty
  while o + 4 <= msg.size do
    let typ := u16 msg o
    let len := u16 msg (o + 2)
    let body := slice msg (o + 4) len
    if o + 4 + len > msg.size then
      return fail c "ServerHello: truncated extension"
    if typ == 0x002b then
      version := u16 body 0
    else if typ == 0x0033 then
      group := u16 body 0
      if body.size >= 4 then
        key := slice body 4 (u16 body 2)
    else if typ == 0x002c then
      if body.size < 2 || 2 + u16 body 0 != body.size then
        return fail c "ServerHello: malformed cookie"
      cookie := slice body 2 (u16 body 0)
    o := o + 4 + len
  if !(ctEq sid c.sessionId) then
    return fail c "ServerHello: legacy_session_id_echo differs"
  if suite != suiteAes128Gcm && suite != suiteChaCha then
    return fail c s!"ServerHello: cipher suite {suite} was not offered"
  if comp != 0 then
    return fail c "ServerHello: compression"
  if version != 0x0304 then
    return fail c "the server does not speak TLS 1.3"
  if ctEq random hrrRandom then
    -- HelloRetryRequest: send the ClientHello again with the cookie (we only ever offer x25519)
    if c.retried then
      return fail c "a second HelloRetryRequest"
    if group != 0 && group != groupX25519 then
      return fail c s!"the server wants key exchange group {group}; only x25519 is offered"
    if cookie.size > 14000 then
      return fail c "HelloRetryRequest: cookie too large"
    let hello := clientHello c.host c.random c.sessionId c.pub cookie
    if hello.size > 16384 then
      return fail c "ClientHello exceeds TLS record limit"
    let mh := push24 (one hsMessageHash) 32 ++ Sha256.hash c.transcript
    return { c with transcript := mh ++ msg ++ hello, suite := suite, retried := true,
                    out := c.out ++ plainRecord ctHandshake 0x0303 hello }
  if c.retried && suite != c.suite then
    return fail c "ServerHello: cipher suite differs from the HelloRetryRequest's"
  if group != groupX25519 || key.size != 32 then
    return fail c "ServerHello: no x25519 key share"
  let shared := X25519.x25519 c.priv key
  if X25519.isZero shared then
    return fail c "ServerHello: x25519 key share of small order"
  let transcript := c.transcript ++ msg
  let h := Sha256.hash transcript
  let early := Hkdf.extract zeros32 zeros32
  let hs := Hkdf.extract (Hkdf.deriveSecret early "derived" emptyHash) shared
  let cHs := Hkdf.deriveSecret hs "c hs traffic" h
  let sHs := Hkdf.deriveSecret hs "s hs traffic" h
  let master := Hkdf.extract (Hkdf.deriveSecret hs "derived" emptyHash) zeros32
  return { c with state := stWaitEncryptedExtensions, suite := suite, transcript := transcript, hsSecret := hs,
                  master := master, cHs := cHs, sHs := sHs, rd := Dir.ofSecret suite sHs,
                  wr := Dir.ofSecret suite cHs, priv := ByteArray.empty }

/-- Parses a TLS 1.3 `Certificate` handshake message (RFC 8446 §4.4.2), returning
`(contextLen, certs)` or `none` if malformed. -/
def parseCertificateMsg (msg : ByteArray) : Option (Nat × Array ByteArray) := Id.run do
  if msg.size < 8 then
    return none
  let ctxLen := u8 msg 4
  let mut o := 5 + ctxLen
  if o + 3 > msg.size then
    return none
  let listLen := u24 msg o
  o := o + 3
  if o + listLen != msg.size then
    return none
  let mut certs : Array ByteArray := #[]
  while o < msg.size do
    if o + 3 > msg.size then
      return none
    let certLen := u24 msg o
    o := o + 3
    if o + certLen > msg.size then
      return none
    certs := certs.push (msg.extract o (o + certLen))
    o := o + certLen
    if o + 2 > msg.size then
      return none
    let extLen := u16 msg o
    o := o + 2
    if o + extLen > msg.size then
      return none
    o := o + extLen
  if o != msg.size then
    return none
  return some (ctxLen, certs)

/-- Handles the server's `Certificate` message, running full X.509 chain validation when `verifyCert` is true. -/
def onCertificate (c : Conn) (msg : ByteArray) : Conn :=
  match parseCertificateMsg msg with
  | none => fail c "malformed Certificate"
  | some (ctxLen, certs) =>
    if !c.verifyCert then
      { c with state := stWaitCertVerify, transcript := c.transcript ++ msg }
    else if ctxLen != 0 then
      fail c "server Certificate has non-empty request context"
    else if certs.size == 0 then
      fail c "server sent empty Certificate chain"
    else
      match X509.verifyChain certs c.roots c.host c.nowSec with
      | .error e => fail c s!"X.509: {e}"
      | .ok leaf =>
        { c with state := stWaitCertVerify, transcript := c.transcript ++ msg, serverCert := some leaf }

/-- Builds the RFC 8446 §4.4.3 server `CertificateVerify` signed input:
64 spaces (0x20) || `"TLS 1.3, server CertificateVerify"` || 0x00 || `transcriptHash`. -/
def certVerifyContent (transcriptHash : ByteArray) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (64 + 34 + transcriptHash.size)
  for _ in [0:64] do
    b := b.push 0x20
  b := b ++ "TLS 1.3, server CertificateVerify".toUTF8
  b := b.push 0x00
  return b ++ transcriptHash

/-- Handles the server's `CertificateVerify` message, verifying its signature over the
transcript hash under the verified leaf certificate's public key when `verifyCert` is true. -/
def onCertificateVerify (c : Conn) (msg : ByteArray) : Conn :=
  if msg.size < 8 || 8 + u16 msg 6 != msg.size then
    fail c "malformed CertificateVerify"
  else if !c.verifyCert then
    { c with state := stWaitFinished, transcript := c.transcript ++ msg }
  else
    match c.serverCert with
    | none => fail c "CertificateVerify without verified leaf certificate"
    | some leaf =>
      let scheme := u16 msg 4
      let sig := slice msg 8 (u16 msg 6)
      let content := certVerifyContent (Sha256.hash c.transcript)
      if X509.verifyTls13CertVerify leaf.pubKey scheme content sig then
        { c with state := stWaitFinished, transcript := c.transcript ++ msg }
      else
        fail c s!"CertificateVerify signature verification failed (scheme {scheme})"

/-- The server's Finished: check it, send ours, switch to the application traffic keys. -/
def onFinished (c : Conn) (msg : ByteArray) : Conn := Id.run do
  let want := Hmac.sha256 (Hkdf.expandLabel c.sHs "finished" ByteArray.empty 32) (Sha256.hash c.transcript)
  if msg.size != 36 || !(ctEq want (slice msg 4 32)) then
    return fail c "the server's Finished does not verify"
  let mut t := c.transcript ++ msg
  let h := Sha256.hash t
  let cAp := Hkdf.deriveSecret c.master "c ap traffic" h
  let sAp := Hkdf.deriveSecret c.master "s ap traffic" h
  -- our flight: an empty Certificate if one was asked for, then Finished, under the handshake keys
  let mut flight := ByteArray.empty
  if c.certReq then
    let body := push24 (one c.certCtx.size ++ c.certCtx) 0
    let cert := push24 (one hsCertificate) body.size ++ body
    t := t ++ cert
    flight := flight ++ cert
  let mac := Hmac.sha256 (Hkdf.expandLabel c.cHs "finished" ByteArray.empty 32) (Sha256.hash t)
  flight := flight ++ push24 (one hsFinished) 32 ++ mac
  let (rec, _) := c.wr.seal ctHandshake flight
  return { c with state := stConnected, out := c.out ++ rec, rd := Dir.ofSecret c.suite sAp,
                  wr := Dir.ofSecret c.suite cAp, transcript := ByteArray.empty, hsSecret := ByteArray.empty,
                  master := ByteArray.empty, cHs := ByteArray.empty, sHs := ByteArray.empty }

/-- KeyUpdate: the server's keys move on; if it asks, ours do too, announced under the old ones. -/
def onKeyUpdate (c : Conn) (msg : ByteArray) : Conn :=
  if msg.size != 5 || u8 msg 4 > 1 then fail c "malformed KeyUpdate"
  else
    let c1 := { c with rd := c.rd.next }
    if u8 msg 4 == 0 then c1
    else
      let (rec, wr) := c1.wr.seal ctHandshake ((push24 (one hsKeyUpdate) 1).push 0)
      { c1 with out := c1.out ++ rec, wr := wr.next }

/-- One whole handshake message (header included). -/
def onHandshake (c : Conn) (msg : ByteArray) : Conn :=
  let typ := u8 msg 0
  let st := c.state
  if st == stWaitServerHello && typ == hsServerHello then onServerHello c msg
  else if st == stWaitEncryptedExtensions && typ == hsEncryptedExtensions then
    { c with state := stWaitCertOrRequest, transcript := c.transcript ++ msg }
  else if st == stWaitCertOrRequest && typ == hsCertificateRequest then
    { c with state := stWaitCert, certReq := true, certCtx := slice msg 5 (u8 msg 4), transcript := c.transcript ++ msg }
  else if (st == stWaitCertOrRequest || st == stWaitCert) && typ == hsCertificate then
    onCertificate c msg
  else if st == stWaitCertVerify && typ == hsCertificateVerify then
    onCertificateVerify c msg
  else if st == stWaitFinished && typ == hsFinished then onFinished c msg
  else if st == stConnected && typ == hsNewSessionTicket then c  -- no resumption: tickets are dropped
  else if st == stConnected && typ == hsKeyUpdate then onKeyUpdate c msg
  else fail c s!"unexpected handshake message {typ} in state {st}"

/-- Handshake bytes from a record: whole messages are handled, the rest kept for the next record. -/
def onHandshakeData (c0 : Conn) (data : ByteArray) : Conn := Id.run do
  let mut c := { c0 with hsBuf := c0.hsBuf ++ data }
  let mut o := 0
  while c.state < stClosed do
    let buf := c.hsBuf
    if o + 4 > buf.size then
      break
    let len := u24 buf (o + 1)
    if len > 0x40000 then
      c := fail c "handshake message too long"
      break
    if o + 4 + len > buf.size then
      break
    let before := c.state
    let msgTyp := u8 buf o
    c := onHandshake c (buf.extract o (o + 4 + len))
    o := o + 4 + len
    -- the keys change after ServerHello, Finished, and KeyUpdate; no message may straddle that (RFC 8446 §5.1)
    let keysChanged := (before == stWaitServerHello && c.state == stWaitEncryptedExtensions) ||
      (before == stWaitFinished && c.state == stConnected) ||
      (before == stConnected && msgTyp == hsKeyUpdate && c.state == stConnected)
    if keysChanged && o < buf.size then
      c := fail c "handshake data after a key change in the same record"
  return { c with hsBuf := c.hsBuf.extract o c.hsBuf.size }

/-- An alert from the server: close_notify ends the connection cleanly, anything else is fatal. -/
def onAlert (c : Conn) (body : ByteArray) : Conn :=
  if body.size != 2 then fail c "malformed alert"
  else if body[1]! == 0 then { c with state := stClosed }
  else if body[1]! == 90 then c  -- user_canceled: a close_notify follows
  else fail c s!"the server sent alert {body[1]!}"

/-- The length of the content in an inner plaintext: everything before its last nonzero byte (the
content type). `inner.size` if every byte is zero. -/
def contentLength (inner : ByteArray) : Nat := Id.run do
  let mut n := inner.size
  while n > 0 && inner[n - 1]! == 0 do
    n := n - 1
  return if n == 0 then inner.size else n - 1

/-- One record. -/
def onRecord (c : Conn) (ctype : UInt8) (hdr body : ByteArray) : Conn :=
  if ctype == ctChangeCipherSpec then
    -- middlebox compatibility (RFC 8446, appendix D.4): a single byte 1, during the handshake
    if (c.state < stConnected) && body.size == 1 && body[0]! == 1 then c
    else fail c "unexpected change_cipher_spec"
  else if c.rd.suite == 0 then
    if ctype == ctHandshake then onHandshakeData c body
    else if ctype == ctAlert then onAlert c body
    else fail c s!"unexpected record type {ctype} before encryption"
  else if ctype != ctAppData then fail c s!"unprotected record of type {ctype} after the keys changed"
  else
    let (pt, rd) := c.rd.unseal hdr body
    let c := { c with rd := rd }
    match pt with
    | none => fail c "a record does not decrypt"
    | some inner =>
      let n := contentLength inner
      if n == inner.size then fail c "a record without a content type"
      else
        let t := inner[n]!
        let content := inner.extract 0 n
        if t == ctHandshake then
          if content.size == 0 then fail c "empty handshake record" else onHandshakeData c content
        else if t == ctAppData then
          if c.state == stConnected then { c with app := c.app ++ content }
          else fail c "application data before the handshake finished"
        else if t == ctAlert then onAlert c content
        else fail c s!"unexpected inner record type {t}"

-- ------------------------------------------------------------------ API

/-- Takes bytes received from the server. Handles every whole record among them; afterwards `out` may
hold bytes to send, `app` application data, and `state` says whether the handshake is done, the
server closed, or something failed. -/
def feed (c0 : Conn) (data : ByteArray) : Conn := Id.run do
  let mut c := { c0 with inBuf := c0.inBuf ++ data }
  let mut o := 0
  while c.state < stClosed do
    let buf := c.inBuf
    if o + 5 > buf.size then
      break
    let len := u16 buf (o + 3)
    if len > maxRecord then
      c := fail c "record too long"
      break
    if o + 5 + len > buf.size then
      break
    let ctype := buf[o]!
    let hdr := buf.extract o (o + 5)
    let body := buf.extract (o + 5) (o + 5 + len)
    o := o + 5 + len
    c := onRecord c ctype hdr body
  return { c with inBuf := c.inBuf.extract o c.inBuf.size }

/-- Encrypts application data into `out`, in records of at most 16 KB. Only once connected. -/
def write (c : Conn) (data : ByteArray) : Conn := Id.run do
  if c.state != stConnected then
    return c
  let mut wr := c.wr
  let mut out := c.out
  let mut o := 0
  while o < data.size do
    let n := min 16384 (data.size - o)
    let (rec, w) := wr.seal ctAppData (data.extract o (o + n))
    out := out ++ rec
    wr := w
    o := o + n
  return { c with wr := wr, out := out }

/-- Queues close_notify. -/
def close (c : Conn) : Conn :=
  if c.wr.suite == 0 then c
  else
    let (rec, w) := c.wr.seal ctAlert ((one 1).push 0)
    { c with out := c.out ++ rec, wr := w }

/-- The bytes to send, and the connection with its output emptied. -/
def takeOut (c : Conn) : ByteArray × Conn := (c.out, { c with out := ByteArray.empty })

/-- The application data received, and the connection with it emptied. -/
def takeApp (c : Conn) : ByteArray × Conn := (c.app, { c with app := ByteArray.empty })

end Tls13
