import Net.Tls13
import Encoding.Hex

/-! `Net.Tls13` against a scripted server written here from RFC 8446 with the same primitives, for the
paths RFC 8448's traces do not take: the ClientHello this client builds itself, a HelloRetryRequest
carrying a cookie (and the transcript's message_hash rule after it), ChaCha20-Poly1305, handshake
messages split across records and records holding several messages, a change_cipher_spec record, a
NewSessionTicket, KeyUpdate both ways, and close_notify. The keys are fixed, so the output is too. -/

open Tls13

def fixed (seed : Nat) (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    b := b.push ((i * 31 + seed * 17 + 5) % 251).toUInt8
  return b

/-- The handshake messages in a run of unprotected handshake records. -/
def recordsPayload (recs : ByteArray) : ByteArray := Id.run do
  let mut o := 0
  let mut out := ByteArray.empty
  while o + 5 <= recs.size do
    let len := u16 recs (o + 3)
    out := out ++ recs.extract (o + 5) (o + 5 + len)
    o := o + 5 + len
  return out

/-- The extension of type `typ` in a ClientHello message, or empty. -/
def helloExt (ch : ByteArray) (typ : Nat) : ByteArray := Id.run do
  let sidLen := u8 ch 38
  let mut o := 39 + sidLen
  o := o + 2 + u16 ch o  -- cipher suites
  o := o + 1 + u8 ch o   -- compression
  let stop := o + 2 + u16 ch o
  o := o + 2
  while o + 4 <= stop do
    let t := u16 ch o
    let len := u16 ch (o + 2)
    if t == typ then
      return slice ch (o + 4) len
    o := o + 4 + len
  return ByteArray.empty

def serverHello (random sid : ByteArray) (exts : ByteArray) : ByteArray :=
  let b := push16 ByteArray.empty 0x0303 ++ random ++ one sid.size ++ sid ++ push16 ByteArray.empty suiteChaCha ++ one 0 ++
    push16 ByteArray.empty exts.size ++ exts
  push24 (one hsServerHello) b.size ++ b

def msg (typ : Nat) (body : ByteArray) : ByteArray := push24 (one typ) body.size ++ body

/-- Encrypted records carrying `data` of inner type `ctype`, cut into pieces of `piece` bytes. -/
def sealPieces (d : Dir) (ctype : UInt8) (data : ByteArray) (piece : Nat) : ByteArray × Dir := Id.run do
  let mut out := ByteArray.empty
  let mut dir := d
  let mut o := 0
  while o < data.size do
    let n := min piece (data.size - o)
    let (rec, d2) := dir.seal ctype (data.extract o (o + n))
    out := out ++ rec
    dir := d2
    o := o + n
  return (out, dir)

/-- Opens every record in `recs` with `d`: the concatenated plaintexts with their inner types
("type:hex" per record), and the direction afterwards. -/
def openAll (d : Dir) (recs : ByteArray) : String × Dir := Id.run do
  let mut o := 0
  let mut dir := d
  let mut out := ""
  while o + 5 <= recs.size do
    let len := u16 recs (o + 3)
    let (pt, d2) := dir.unseal (recs.extract o (o + 5)) (recs.extract (o + 5) (o + 5 + len))
    dir := d2
    match pt with
    | some inner =>
      let n := contentLength inner
      out := out ++ s!"[{inner[n]!}:{Hex.encode (inner.extract 0 n)}]"
    | none => out := out ++ "[bad]"
    o := o + 5 + len
  return (out, dir)

def main : IO Unit := do
  let cpriv := fixed 1 32
  let c := startUnverified "checkpoints.mainnet.sui.io" (fixed 2 32) (fixed 3 32) cpriv
  let (o, c) := takeOut c
  let ch1 := recordsPayload o
  IO.println s!"client hello record: type {o[0]!} version {u16 o 1} length {u16 o 3}"
  IO.println s!"client hello: {Hex.encode ch1}"
  IO.println s!"  server_name {Hex.encode (helloExt ch1 0)}"
  IO.println s!"  supported_versions {Hex.encode (helloExt ch1 0x2b)} supported_groups {Hex.encode (helloExt ch1 0x0a)}"
  IO.println s!"  key_share holds our public key: {(helloExt ch1 0x33).extract 6 38 == X25519.publicKey cpriv}"
  -- HelloRetryRequest with a cookie
  let cookie := "a cookie from the server".toUTF8
  let hrrExts := ext (ext ByteArray.empty 0x002b (push16 ByteArray.empty 0x0304)) 0x002c
    (push16 ByteArray.empty cookie.size ++ cookie)
  let hrr := serverHello hrrRandom (fixed 3 32) hrrExts
  let c := feed c (plainRecord ctHandshake 0x0303 hrr)
  let (o, c) := takeOut c
  let ch2 := recordsPayload o
  IO.println s!"after HelloRetryRequest: state {c.state} {c.err}, record version {u16 o 1}"
  IO.println s!"  second hello echoes the cookie: {helloExt ch2 0x2c == push16 ByteArray.empty cookie.size ++ cookie}"
  IO.println s!"  and differs from the first only by it: {ch2.extract 4 39 == ch1.extract 4 39 && helloExt ch2 0x33 == helloExt ch1 0x33}"
  -- the server's side of the key schedule (RFC 8446 sections 4.4.1 and 7.1)
  let spriv := fixed 4 32
  let sh := serverHello (fixed 5 32) (fixed 3 32)
    (ext (ext ByteArray.empty 0x002b (push16 ByteArray.empty 0x0304)) 0x0033
      (push16 (push16 ByteArray.empty groupX25519) 32 ++ X25519.publicKey spriv))
  let shared := X25519.x25519 spriv (X25519.publicKey cpriv)
  let mut transcript := msg hsMessageHash (Sha256.hash ch1) ++ hrr ++ ch2 ++ sh
  let early := Hkdf.extract zeros32 zeros32
  let hs := Hkdf.extract (Hkdf.deriveSecret early "derived" emptyHash) shared
  let cHs := Hkdf.deriveSecret hs "c hs traffic" (Sha256.hash transcript)
  let sHs := Hkdf.deriveSecret hs "s hs traffic" (Sha256.hash transcript)
  let master := Hkdf.extract (Hkdf.deriveSecret hs "derived" emptyHash) zeros32
  let ee := msg hsEncryptedExtensions (push16 ByteArray.empty 0)
  let certEntry := push24 ByteArray.empty 3 ++ "DER".toUTF8 ++ push16 ByteArray.empty 0
  let cert := msg hsCertificate (one 0 ++ push24 ByteArray.empty certEntry.size ++ certEntry)
  let cv := msg hsCertificateVerify (push16 (push16 ByteArray.empty 0x0804) 4 ++ "sig!".toUTF8)
  transcript := transcript ++ ee ++ cert ++ cv
  let sfin := msg hsFinished (Hmac.sha256 (Hkdf.expandLabel sHs "finished" ByteArray.empty 32) (Sha256.hash transcript))
  transcript := transcript ++ sfin
  let cAp := Hkdf.deriveSecret master "c ap traffic" (Sha256.hash transcript)
  let sAp := Hkdf.deriveSecret master "s ap traffic" (Sha256.hash transcript)
  let wantCfin := msg hsFinished (Hmac.sha256 (Hkdf.expandLabel cHs "finished" ByteArray.empty 32) (Sha256.hash transcript))
  -- ServerHello, change_cipher_spec, then the encrypted flight in 7-byte records, all in one read
  let (flight, _) := sealPieces (Dir.ofSecret suiteChaCha sHs) ctHandshake (ee ++ cert ++ cv ++ sfin) 7
  let c := feed c (plainRecord ctHandshake 0x0303 sh ++ plainRecord ctChangeCipherSpec 0x0303 (one 1) ++ flight)
  IO.println s!"after the server's flight: state {c.state} {c.err}, suite {c.suite}"
  let (o, c) := takeOut c
  let (cf, _) := openAll (Dir.ofSecret suiteChaCha cHs) o
  let want := "[22:" ++ Hex.encode wantCfin ++ "]"
  IO.println s!"  client Finished as the server expects it: {cf == want}"
  -- a ticket and data in one record, then KeyUpdate asking for ours
  let mut srv := Dir.ofSecret suiteChaCha sAp
  let mut cli := Dir.ofSecret suiteChaCha cAp
  let nst := msg hsNewSessionTicket (fixed 6 40)
  let (r1, s1) := srv.seal ctHandshake nst
  let (r2, s2) := s1.seal ctAppData "hello".toUTF8
  let (r3, s3) := s2.seal ctHandshake (msg hsKeyUpdate (one 1))
  srv := s3.next
  let (r4, s4) := srv.seal ctAppData " again".toUTF8
  srv := s4
  let c := feed c (r1 ++ r2 ++ r3 ++ r4)
  let (a, c) := takeApp c
  IO.println s!"ticket, data, KeyUpdate, data: state {c.state} {c.err}, received [{String.fromUTF8! a}]"
  let c := write c "request".toUTF8
  let (o, c) := takeOut c
  let (seen, cli2) := openAll cli o
  IO.println s!"  the client's answer under its old keys: {seen}"
  cli := cli2
  -- that KeyUpdate was the client's last record under the old keys; "request" came under the new ones
  let (seen2, _) := openAll cli.next (o.extract (5 + u16 o 3) o.size)
  IO.println s!"  and under its new keys: {seen2}"
  -- a malformed KeyUpdate ends the connection
  let (rb, _) := srv.seal ctHandshake (msg hsKeyUpdate (one 2))
  let cBad := feed c rb
  IO.println s!"KeyUpdate with request_update 2: state {cBad.state} {cBad.err}"
  -- a KeyUpdate that does not ask for one back, then close_notify
  let (r5, s5) := srv.seal ctHandshake (msg hsKeyUpdate (one 0))
  srv := s5.next
  let (r6, _) := srv.seal ctAlert ((one 1).push 0)
  let c := feed c (r5 ++ r6)
  let (o, c) := takeOut c
  IO.println s!"KeyUpdate without request, close_notify: state {c.state} {c.err}, client sent {o.size} bytes"
  -- a server that answers in TLS 1.2
  let sh12 := serverHello (fixed 5 32) (fixed 3 32) ByteArray.empty
  let c3 := feed (startUnverified "" (fixed 2 32) (fixed 3 32) cpriv) (plainRecord ctHandshake 0x0303 sh12)
  IO.println s!"TLS 1.2 ServerHello: state {c3.state} {c3.err}"
  -- and one that refuses the handshake
  let c4 := feed (startUnverified "" (fixed 2 32) (fixed 3 32) cpriv) (plainRecord ctAlert 0x0303 ((one 2).push 40))
  IO.println s!"handshake_failure alert: state {c4.state} {c4.err}"
