import Crypto.Sha256
import Crypto.Hmac
import Crypto.X25519
import Crypto.Ed25519
import Crypto.P256
import Crypto.Ecdsa
import Crypto.Mont
import Crypto.ChaChaPoly
import Crypto.AesGcm
import Net.Tls13
import Net.QuicX509
import Net.X509

/-!
# Pure-Lean RFC 8446 TLS 1.3 Server (`Net.Tls13Server`)

Sans-I/O RFC 8446 TLS 1.3 server supporting:
- Cipher suites `TLS_AES_128_GCM_SHA256` (`0x1301`) and `TLS_CHACHA20_POLY1305_SHA256` (`0x1303`)
- ALPN negotiation (`h2`, `http/1.1`, `zui/1`, `h3`, or custom preference lists)
- X25519 ECDHE key agreement (`Crypto.X25519`) with RFC 7748 small-order rejection
- Full RFC 8446 §7.1 HKDF-SHA256 key schedule matching `Net.Tls13` byte-for-byte
- Ed25519 (`0x0807`) and ECDSA P-256 (`0x0403`) `CertificateVerify` signing over
  `64 × 0x20 || "TLS 1.3, server CertificateVerify\0" || transcriptHash`
- Self-signed Ed25519 X.509 certificate generation (`Net.QuicX509`) or operator-supplied X.509 chains
- Bidirectional AEAD-protected TLS 1.3 record framing (`encryptRecord` / `decryptRecord`) with
  per-record nonce XOR sequence counter, interoperating end-to-end with `Net.Tls13`.
-/

namespace Tls13Server

-- ------------------------------------------------------------------ constants

def suiteAes128Gcm : Nat := Tls13.suiteAes128Gcm
def suiteChaCha : Nat := Tls13.suiteChaCha
def groupX25519 : Nat := Tls13.groupX25519

def sigAlgEcdsaP256Sha256 : Nat := 0x0403
def sigAlgEd25519 : Nat := 0x0807

def extServerName : Nat := 0x0000
def extSigAlgs : Nat := 0x000d
def extAlpn : Nat := 0x0010
def extSupportedVersions : Nat := 0x002b
def extKeyShare : Nat := 0x0033
def extQuicTransportParams : Nat := 0x0039

def defaultAlpnProtocols : Array String := #["h2", "http/1.1", "zui/1", "h3"]
def defaultCipherSuites : Array Nat := #[suiteAes128Gcm, suiteChaCha]

def stWaitClientHello : Nat := 0
def stWaitClientFinished : Nat := 1
def stConnected : Nat := 2
def stClosed : Nat := 3
def stFailed : Nat := 4

-- ------------------------------------------------------------------ negotiation

/-- True iff `target` appears in `arr`. -/
def containsStr (arr : Array String) (target : String) : Bool := Id.run do
  for s in arr do
    if s == target then
      return true
  return false

/-- True iff `target` appears in `arr`. -/
def containsNat (arr : Array Nat) (target : Nat) : Bool := Id.run do
  for x in arr do
    if x == target then
      return true
  return false

/-- RFC 7301 ALPN selection: returns the first protocol in `serverOffered` that is also
offered by the client in `clientOffered`. -/
def negotiateAlpn (serverOffered clientOffered : Array String) : Option String := Id.run do
  for proto in serverOffered do
    if containsStr clientOffered proto then
      return some proto
  return none

/-- Cipher suite selection: returns the first suite in `serverPrefs` that is supported
(AES-128-GCM or ChaCha20-Poly1305) and offered in `clientSuites`. -/
def negotiateCipherSuite (serverPrefs clientSuites : Array Nat) : Option Nat := Id.run do
  for s in serverPrefs do
    if (s == suiteAes128Gcm || s == suiteChaCha) && containsNat clientSuites s then
      return some s
  return none

-- ------------------------------------------------------------------ ClientHello parser

structure ParsedClientHello where
  legacyVersion : Nat
  random : ByteArray
  sessionId : ByteArray
  cipherSuites : Array Nat
  hasNullCompression : Bool
  sni : String
  supportsTls13 : Bool
  sigAlgs : Array Nat
  alpnProtocols : Array String
  x25519KeyShare : Option ByteArray
  quicTransportParams : Option ByteArray
  deriving Inhabited

/-- Parses the SNI extension body (`0x0000`) and extracts the first `host_name` (type 0). -/
def parseSniExt (body : ByteArray) : String := Id.run do
  if body.size < 2 then
    return ""
  let listLen := Tls13.u16 body 0
  if 2 + listLen > body.size then
    return ""
  let mut o := 2
  let stop := 2 + listLen
  while o + 3 <= stop do
    let nameType := Tls13.u8 body o
    let nameLen := Tls13.u16 body (o + 1)
    o := o + 3
    if o + nameLen > stop then
      return ""
    if nameType == 0 then
      return String.fromUTF8! (body.extract o (o + nameLen))
    o := o + nameLen
  return ""

/-- Parses the ALPN extension body (`0x0010`) into protocol names. -/
def parseAlpnExt (body : ByteArray) : Option (Array String) := Id.run do
  if body.size < 2 then
    return none
  let listLen := Tls13.u16 body 0
  if 2 + listLen != body.size then
    return none
  let mut o := 2
  let mut out : Array String := #[]
  while o < body.size do
    let plen := Tls13.u8 body o
    o := o + 1
    if plen == 0 || o + plen > body.size then
      return none
    out := out.push (String.fromUTF8! (body.extract o (o + plen)))
    o := o + plen
  return some out

/-- Parses the body of a TLS 1.3 `ClientHello` handshake message (after the 4-byte header). -/
def parseClientHelloBody (body : ByteArray) : Option ParsedClientHello := Id.run do
  if body.size < 35 then
    return none
  let legacyVer := Tls13.u16 body 0
  if legacyVer != 0x0303 then
    return none
  let random := body.extract 2 34
  let sidLen := Tls13.u8 body 34
  if sidLen > 32 || 35 + sidLen + 2 > body.size then
    return none
  let sessionId := body.extract 35 (35 + sidLen)
  let mut o := 35 + sidLen
  let csLen := Tls13.u16 body o
  o := o + 2
  if csLen < 2 || csLen % 2 != 0 || o + csLen + 1 > body.size then
    return none
  let mut suites : Array Nat := Array.emptyWithCapacity (csLen / 2)
  let csEnd := o + csLen
  while o < csEnd do
    suites := suites.push (Tls13.u16 body o)
    o := o + 2
  let compLen := Tls13.u8 body o
  o := o + 1
  if compLen == 0 || o + compLen + 2 > body.size then
    return none
  let mut hasNullComp := false
  for i in [0:compLen] do
    if body[o + i]! == 0 then
      hasNullComp := true
  o := o + compLen
  let extLen := Tls13.u16 body o
  o := o + 2
  if o + extLen != body.size then
    return none
  let mut sni := ""
  let mut supportsTls13 := false
  let mut sigAlgs : Array Nat := #[]
  let mut alpn : Array String := #[]
  let mut x25519Key : Option ByteArray := none
  let mut quicTp : Option ByteArray := none
  while o < body.size do
    if o + 4 > body.size then
      return none
    let etyp := Tls13.u16 body o
    let elen := Tls13.u16 body (o + 2)
    o := o + 4
    if o + elen > body.size then
      return none
    let eb := body.extract o (o + elen)
    o := o + elen
    if etyp == extServerName then
      sni := parseSniExt eb
    else if etyp == extSupportedVersions then
      if eb.size < 1 then
        return none
      let vlen := Tls13.u8 eb 0
      if 1 + vlen != eb.size || vlen % 2 != 0 then
        return none
      let mut k := 1
      while k < eb.size do
        if Tls13.u16 eb k == 0x0304 then
          supportsTls13 := true
        k := k + 2
    else if etyp == extSigAlgs then
      if eb.size < 2 then
        return none
      let slen := Tls13.u16 eb 0
      if 2 + slen != eb.size || slen % 2 != 0 then
        return none
      let mut k := 2
      while k < eb.size do
        sigAlgs := sigAlgs.push (Tls13.u16 eb k)
        k := k + 2
    else if etyp == extAlpn then
      match parseAlpnExt eb with
      | none => return none
      | some ps => alpn := ps
    else if etyp == extKeyShare then
      if eb.size < 2 then
        return none
      let klen := Tls13.u16 eb 0
      if 2 + klen != eb.size then
        return none
      let mut k := 2
      while k < eb.size do
        if k + 4 > eb.size then
          return none
        let grp := Tls13.u16 eb k
        let kl := Tls13.u16 eb (k + 2)
        k := k + 4
        if k + kl > eb.size then
          return none
        if grp == groupX25519 && kl == 32 then
          x25519Key := some (eb.extract k (k + 32))
        k := k + kl
    else if etyp == extQuicTransportParams then
      quicTp := some eb
  return some {
    legacyVersion := legacyVer,
    random := random,
    sessionId := sessionId,
    cipherSuites := suites,
    hasNullCompression := hasNullComp,
    sni := sni,
    supportsTls13 := supportsTls13,
    sigAlgs := sigAlgs,
    alpnProtocols := alpn,
    x25519KeyShare := x25519Key,
    quicTransportParams := quicTp
  }

/-- Parses a complete TLS 1.3 `ClientHello` handshake message (including its 4-byte header). -/
def parseClientHello (msg : ByteArray) : Option ParsedClientHello :=
  if msg.size < 4 || Tls13.u8 msg 0 != Tls13.hsClientHello || 4 + Tls13.u24 msg 1 != msg.size then
    none
  else
    parseClientHelloBody (msg.extract 4 msg.size)

/-- Helper for tests/interop: builds a TLS 1.3 `ClientHello` offering arbitrary ALPN protocols
and cipher suites (compatible with `Tls13.startWithHello` and `Tls13.startWithHelloVerified`). -/
def buildClientHelloWithAlpn (host : String) (random sid pub : ByteArray)
    (alpn : Array String) (suites : Array Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 512
  b := Tls13.push16 b 0x0303
  b := b ++ random
  b := b.push sid.size.toUInt8
  b := b ++ sid
  b := Tls13.push16 b (2 * suites.size)
  for s in suites do
    b := Tls13.push16 b s
  b := (b.push 1).push 0
  let mut e := ByteArray.emptyWithCapacity 256
  let name := host.toUTF8
  if name.size > 0 then
    let sn := Tls13.push16 ((Tls13.push16 ByteArray.empty (name.size + 3)).push 0) name.size
    e := Tls13.ext e extServerName (sn ++ name)
  e := Tls13.ext e extSupportedVersions (Tls13.push16 (Tls13.one 2) 0x0304)
  e := Tls13.ext e 0x000a (Tls13.push16 (Tls13.push16 ByteArray.empty 2) groupX25519)
  let algs : Array Nat := #[sigAlgEcdsaP256Sha256, sigAlgEd25519, 0x0804, 0x0401, 0x0503]
  let mut sa := Tls13.push16 ByteArray.empty (2 * algs.size)
  for a in algs do
    sa := Tls13.push16 sa a
  e := Tls13.ext e extSigAlgs sa
  if alpn.size > 0 then
    let mut plist := ByteArray.emptyWithCapacity 64
    for p in alpn do
      let pb := p.toUTF8
      plist := plist.push pb.size.toUInt8 ++ pb
    e := Tls13.ext e extAlpn (Tls13.push16 ByteArray.empty plist.size ++ plist)
  e := Tls13.ext e 0x002d (Tls13.push16 ByteArray.empty 0x0101)
  let ks := Tls13.push16 (Tls13.push16 (Tls13.push16 ByteArray.empty (pub.size + 4)) groupX25519) pub.size
  e := Tls13.ext e extKeyShare (ks ++ pub)
  b := Tls13.push16 b e.size ++ e
  return Tls13.push24 (Tls13.one Tls13.hsClientHello) b.size ++ b

-- ------------------------------------------------------------------ per-record nonce & AEAD record layer

/-- RFC 8446 §5.3 per-record AEAD nonce: 12-byte IV XORed with big-endian 64-bit `seq` right-aligned
in bytes `4..11`. Byte-for-byte identical to `Tls13.Dir.nonce`. -/
def makeNonce (iv : ByteArray) (seq : UInt64) : ByteArray :=
  let b0 := if 0 < iv.size then iv[0]! else 0
  let b1 := if 1 < iv.size then iv[1]! else 0
  let b2 := if 2 < iv.size then iv[2]! else 0
  let b3 := if 3 < iv.size then iv[3]! else 0
  let b4 := (if 4 < iv.size then iv[4]! else 0) ^^^ (seq >>> 56).toUInt8
  let b5 := (if 5 < iv.size then iv[5]! else 0) ^^^ (seq >>> 48).toUInt8
  let b6 := (if 6 < iv.size then iv[6]! else 0) ^^^ (seq >>> 40).toUInt8
  let b7 := (if 7 < iv.size then iv[7]! else 0) ^^^ (seq >>> 32).toUInt8
  let b8 := (if 8 < iv.size then iv[8]! else 0) ^^^ (seq >>> 24).toUInt8
  let b9 := (if 9 < iv.size then iv[9]! else 0) ^^^ (seq >>> 16).toUInt8
  let b10 := (if 10 < iv.size then iv[10]! else 0) ^^^ (seq >>> 8).toUInt8
  let b11 := (if 11 < iv.size then iv[11]! else 0) ^^^ seq.toUInt8
  let out := ByteArray.emptyWithCapacity 12
  let out := out.push b0
  let out := out.push b1
  let out := out.push b2
  let out := out.push b3
  let out := out.push b4
  let out := out.push b5
  let out := out.push b6
  let out := out.push b7
  let out := out.push b8
  let out := out.push b9
  let out := out.push b10
  out.push b11

/-- One direction's TLS 1.3 record protection key state. `suite = 0` means unprotected. -/
structure RecordKey where
  suite : Nat
  secret : ByteArray
  key : ByteArray
  iv : ByteArray
  aes : AesGcm.Key
  seq : UInt64

def RecordKey.plain : RecordKey :=
  ⟨0, ByteArray.empty, ByteArray.empty, ByteArray.empty, ⟨#[], #[], #[]⟩, 0⟩

/-- Derives AEAD key and 12-byte IV from a 32-byte TLS 1.3 traffic secret (RFC 8446 §7.3). -/
def RecordKey.ofSecret (suite : Nat) (secret : ByteArray) : RecordKey :=
  let keyLen := if suite == suiteAes128Gcm then 16 else 32
  let key := Hkdf.expandLabel secret "key" ByteArray.empty keyLen
  let iv := Hkdf.expandLabel secret "iv" ByteArray.empty 12
  let aes : AesGcm.Key := if suite == suiteAes128Gcm then AesGcm.Key.init key else ⟨#[], #[], #[]⟩
  ⟨suite, secret, key, iv, aes, 0⟩

/-- Advances a traffic secret on KeyUpdate (RFC 8446 §7.2). -/
def RecordKey.next (k : RecordKey) : RecordKey :=
  RecordKey.ofSecret k.suite (Hkdf.expandLabel k.secret "traffic upd" ByteArray.empty 32)

/-- Encrypts `plaintext` with inner content type `ctype` into a complete TLS 1.3 protected record
(5-byte outer `application_data` header + AEAD ciphertext + 16-byte tag), incrementing `seq`. -/
def encryptRecord (k : RecordKey) (ctype : UInt8) (plaintext : ByteArray) : ByteArray × RecordKey :=
  let inner := plaintext.push ctype
  let hdr := Tls13.recordHeader Tls13.ctAppData (inner.size + 16)
  let nonce := makeNonce k.iv k.seq
  let body :=
    if k.suite == suiteAes128Gcm then
      AesGcm.encrypt k.aes nonce hdr inner
    else
      ChaChaPoly.encrypt k.key nonce hdr inner
  (hdr ++ body, { k with seq := k.seq + 1 })

/-- Strips trailing zero padding from TLSInnerPlaintext and returns `(innerType, content)` or `none`. -/
def stripInnerPlaintext (inner : ByteArray) : Option (UInt8 × ByteArray) :=
  let n := Tls13.contentLength inner
  if n < inner.size then
    some (inner[n]!, inner.extract 0 n)
  else
    none

/-- Decrypts a complete TLS 1.3 protected record (5-byte header + ciphertext + 16-byte tag),
verifying header framing and AEAD authentication tag, and advancing `seq`. -/
def decryptRecord (k : RecordKey) (record : ByteArray) : Option (UInt8 × ByteArray) × RecordKey :=
  if record.size < 5 + 17 then
    (none, { k with seq := k.seq + 1 })
  else if record[0]! != Tls13.ctAppData || record[1]! != 3 || record[2]! != 3 then
    (none, { k with seq := k.seq + 1 })
  else
    let bodyLen := Tls13.u16 record 3
    if bodyLen != record.size - 5 then
      (none, { k with seq := k.seq + 1 })
    else
      let hdr := record.extract 0 5
      let body := record.extract 5 record.size
      let nonce := makeNonce k.iv k.seq
      let pt :=
        if k.suite == suiteAes128Gcm then
          AesGcm.decrypt k.aes nonce hdr body
        else
          ChaChaPoly.decrypt k.key nonce hdr body
      let nextKey := { k with seq := k.seq + 1 }
      match pt with
      | none => (none, nextKey)
      | some inner => (stripInnerPlaintext inner, nextKey)

-- ------------------------------------------------------------------ RFC 8446 key schedule

structure HandshakeSecrets where
  hsSecret : ByteArray
  masterSecret : ByteArray
  cHs : ByteArray
  sHs : ByteArray
  deriving Inhabited

/-- RFC 8446 §7.1 key schedule from X25519 shared secret and `ClientHello || ServerHello` transcript. -/
def deriveHandshakeSecrets (sharedSecret transcriptCHSH : ByteArray) : HandshakeSecrets :=
  let h := Sha256.hash transcriptCHSH
  let early := Hkdf.extract Tls13.zeros32 Tls13.zeros32
  let hs := Hkdf.extract (Hkdf.deriveSecret early "derived" Tls13.emptyHash) sharedSecret
  let cHs := Hkdf.deriveSecret hs "c hs traffic" h
  let sHs := Hkdf.deriveSecret hs "s hs traffic" h
  let master := Hkdf.extract (Hkdf.deriveSecret hs "derived" Tls13.emptyHash) Tls13.zeros32
  ⟨hs, master, cHs, sHs⟩

/-- RFC 8446 §7.1 application traffic secrets `(cAp, sAp)` after server `Finished`. -/
def deriveAppSecrets (masterSecret transcriptUpToServerFinished : ByteArray) : ByteArray × ByteArray :=
  let h := Sha256.hash transcriptUpToServerFinished
  (Hkdf.deriveSecret masterSecret "c ap traffic" h,
   Hkdf.deriveSecret masterSecret "s ap traffic" h)

/-- RFC 8446 §4.4.4 `verify_data = HMAC(finished_key, transcript_hash)`. -/
def computeFinishedVerifyData (trafficSecret transcriptHash : ByteArray) : ByteArray :=
  Hmac.sha256 (Hkdf.expandLabel trafficSecret "finished" ByteArray.empty 32) transcriptHash

-- ------------------------------------------------------------------ CertificateVerify & P-256 / Ed25519 signing

/-- Exact 98-byte RFC 8446 §4.4.3 server CertificateVerify context prefix:
64 spaces (`0x20`) || `"TLS 1.3, server CertificateVerify"` || `0x00`. -/
def certVerifyPrefix : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 98
  for _ in [0:64] do
    b := b.push 0x20
  b := b ++ "TLS 1.3, server CertificateVerify".toUTF8
  return b.push 0x00

/-- Builds the RFC 8446 §4.4.3 signed input for server `CertificateVerify`. -/
def serverCertVerifyContent (transcriptHash : ByteArray) : ByteArray :=
  certVerifyPrefix ++ transcriptHash

/-- Encodes a 32-byte big-endian unsigned integer as a canonical positive ASN.1 DER INTEGER. -/
def encodeDerPosInt (be32 : ByteArray) : ByteArray := Id.run do
  let mut start := 0
  while start + 1 < be32.size && be32[start]! == 0 do
    start := start + 1
  let trimmed := be32.extract start be32.size
  let needZero := trimmed.size == 0 || (trimmed[0]! &&& 0x80) != 0
  let body := if needZero then (ByteArray.emptyWithCapacity (trimmed.size + 1)).push 0 ++ trimmed else trimmed
  return (ByteArray.emptyWithCapacity (2 + body.size)).push 0x02 |>.push body.size.toUInt8 |>.append body

/-- Encodes `(r, s)` as canonical ASN.1 DER `SEQUENCE { r INTEGER, s INTEGER }`. -/
def encodeDerEcdsaSig (rBytes sBytes : ByteArray) : ByteArray :=
  let body := encodeDerPosInt rBytes ++ encodeDerPosInt sBytes
  (ByteArray.emptyWithCapacity (2 + body.size)).push 0x30 |>.push body.size.toUInt8 |>.append body

/-- Derives the 65-byte uncompressed SEC1 public key (`0x04 || X || Y`) for a 32-byte P-256 scalar. -/
def p256PublicKey (privBytes : ByteArray) : Option ByteArray :=
  if privBytes.size != 32 then none
  else
    let d := Mont.ofBytes privBytes 0 true
    if Mont.isZero d || Mont.atLeast d P256.n then none
    else
      let pt := P256.combine d P256.generator Mont.zero P256.infinity
      if Mont.isZero pt.z then none
      else
        let (x, y) := Ecdsa.R1.affine pt
        some ((ByteArray.emptyWithCapacity 65).push 0x04 ++ Mont.toBytes x true ++ Mont.toBytes y true)

/-- Deterministic ECDSA P-256 SHA-256 signing producing canonical ASN.1 DER `Ecdsa-Sig-Value`,
verified by `P384.verifyP256DerSha256` / `X509.verifyTls13CertVerify`. -/
def p256SignDer (privBytes msg : ByteArray) : Option ByteArray := Id.run do
  if privBytes.size != 32 then
    return none
  let d := Mont.ofBytes privBytes 0 true
  if Mont.isZero d || Mont.atLeast d P256.n then
    return none
  let msgHash := Sha256.hash msg
  let hashNum := Mont.ofBytes msgHash 0 true
  let z := if Mont.atLeast hashNum P256.n then Mont.subRaw hashNum P256.n else hashNum
  for ctr in [1:256] do
    let kBytes := Hmac.sha256 privBytes (msgHash ++ (ByteArray.emptyWithCapacity 1).push ctr.toUInt8)
    let k := Mont.ofBytes kBytes 0 true
    if !(Mont.isZero k) && !(Mont.atLeast k P256.n) then
      let pt := P256.combine k P256.generator Mont.zero P256.infinity
      if !(Mont.isZero pt.z) then
        let (rx, _) := Ecdsa.R1.affine pt
        let r := if Mont.atLeast rx P256.n then Mont.subRaw rx P256.n else rx
        if !(Mont.isZero r) then
          let rd := P256.fn.leave (Mont.mul P256.fn (P256.fn.enter r) (P256.fn.enter d))
          let num := Mont.addMod P256.n z rd
          let kInv := Mont.inv P256.fn (P256.fn.enter k)
          let s := P256.fn.leave (Mont.mul P256.fn (P256.fn.enter num) kInv)
          if !(Mont.isZero s) then
            let sLow := if Mont.atLeast P256.halfN s then s else Mont.subMod P256.n Mont.zero s
            return some (encodeDerEcdsaSig (Mont.toBytes r true) (Mont.toBytes sLow true))
  return none

/-- Server TLS 1.3 authentication key: Ed25519 seed (32B) or ECDSA P-256 private scalar (32B). -/
inductive ServerKey where
  | ed25519 (seed : ByteArray)
  | ecdsaP256 (privKey : ByteArray)
  deriving Inhabited

def ServerKey.sigScheme (k : ServerKey) : Nat :=
  match k with
  | .ed25519 _ => sigAlgEd25519
  | .ecdsaP256 _ => sigAlgEcdsaP256Sha256

def ServerKey.signCertVerify (k : ServerKey) (transcriptHash : ByteArray) : Option ByteArray :=
  let content := serverCertVerifyContent transcriptHash
  match k with
  | .ed25519 seed =>
    if seed.size != 32 then none
    else
      let pk := Ed25519.publicKey seed
      some (Ed25519.sign seed pk content)
  | .ecdsaP256 priv =>
    p256SignDer priv content

-- ------------------------------------------------------------------ server handshake builders

/-- Builds a TLS 1.3 `ServerHello` handshake message (with 4-byte header). -/
def buildServerHello (random sessionId : ByteArray) (suite : Nat) (serverX25519Pub : ByteArray) : ByteArray :=
  let exts :=
    Tls13.ext ByteArray.empty extSupportedVersions (Tls13.push16 ByteArray.empty 0x0304) ++
    Tls13.ext ByteArray.empty extKeyShare
      (Tls13.push16 (Tls13.push16 ByteArray.empty groupX25519) serverX25519Pub.size ++ serverX25519Pub)
  let body :=
    Tls13.push16 ByteArray.empty 0x0303 ++
    random ++
    (ByteArray.emptyWithCapacity 1).push sessionId.size.toUInt8 ++
    sessionId ++
    Tls13.push16 ByteArray.empty suite ++
    (ByteArray.emptyWithCapacity 1).push 0 ++
    Tls13.push16 ByteArray.empty exts.size ++
    exts
  Tls13.push24 (Tls13.one Tls13.hsServerHello) body.size ++ body

/-- Builds a TLS 1.3 `EncryptedExtensions` handshake message (with negotiated ALPN & optional QUIC TP). -/
def buildEncryptedExtensions (selectedAlpn : Option String) (quicTp : Option ByteArray) : ByteArray := Id.run do
  let mut exts := ByteArray.emptyWithCapacity 64
  match selectedAlpn with
  | some proto =>
    let pb := proto.toUTF8
    let alpnBody := Tls13.push16 ByteArray.empty (1 + pb.size) |>.push pb.size.toUInt8 |>.append pb
    exts := Tls13.ext exts extAlpn alpnBody
  | none => pure ()
  match quicTp with
  | some tp =>
    exts := Tls13.ext exts extQuicTransportParams tp
  | none => pure ()
  let body := Tls13.push16 ByteArray.empty exts.size ++ exts
  return Tls13.push24 (Tls13.one Tls13.hsEncryptedExtensions) body.size ++ body

/-- Builds a TLS 1.3 `Certificate` handshake message carrying `certChain` (DER certificates). -/
def buildCertificate (certChain : Array ByteArray) : ByteArray := Id.run do
  let mut entries := ByteArray.emptyWithCapacity 512
  for cert in certChain do
    entries := Tls13.push24 entries cert.size ++ cert
    entries := Tls13.push16 entries 0
  let body := Tls13.push24 (Tls13.one 0) entries.size ++ entries
  return Tls13.push24 (Tls13.one Tls13.hsCertificate) body.size ++ body

/-- Builds a TLS 1.3 `CertificateVerify` handshake message signed by `key`. -/
def buildCertificateVerify (key : ServerKey) (transcriptHash : ByteArray) : Option ByteArray :=
  match key.signCertVerify transcriptHash with
  | none => none
  | some sig =>
    let body := Tls13.push16 (Tls13.push16 ByteArray.empty key.sigScheme) sig.size ++ sig
    some (Tls13.push24 (Tls13.one Tls13.hsCertificateVerify) body.size ++ body)

/-- Builds a TLS 1.3 `Finished` handshake message. -/
def buildFinished (sHs transcriptHash : ByteArray) : ByteArray :=
  let vd := computeFinishedVerifyData sHs transcriptHash
  Tls13.push24 (Tls13.one Tls13.hsFinished) vd.size ++ vd

/-- Verifies a client `Finished` handshake message (4-byte header + 32-byte verify_data). -/
def verifyClientFinished (cHs transcriptHash msg : ByteArray) : Bool :=
  if msg.size != 36 || Tls13.u8 msg 0 != Tls13.hsFinished || Tls13.u24 msg 1 != 32 then
    false
  else
    let want := computeFinishedVerifyData cHs transcriptHash
    Tls13.ctEq want (msg.extract 4 36)

-- ------------------------------------------------------------------ server connection state machine

structure ServerConfig where
  serverName : String
  key : ServerKey
  certChain : Array ByteArray
  alpnProtocols : Array String
  cipherSuites : Array Nat
  random : ByteArray
  x25519Priv : ByteArray
  requireAlpn : Bool
  deriving Inhabited

structure ServerConn where
  state : Nat
  err : String
  config : ServerConfig
  suite : Nat
  selectedAlpn : Option String
  clientSni : String
  transcript : ByteArray
  cHs : ByteArray
  sHs : ByteArray
  master : ByteArray
  rd : RecordKey
  wr : RecordKey
  inBuf : ByteArray
  hsBuf : ByteArray
  out : ByteArray
  app : ByteArray

def ServerConn.fail (s : ServerConn) (why : String) : ServerConn :=
  { s with state := stFailed, err := why }

def ServerConn.init (cfg : ServerConfig) : ServerConn :=
  { state := stWaitClientHello,
    err := "",
    config := cfg,
    suite := 0,
    selectedAlpn := none,
    clientSni := "",
    transcript := ByteArray.empty,
    cHs := ByteArray.empty,
    sHs := ByteArray.empty,
    master := ByteArray.empty,
    rd := RecordKey.plain,
    wr := RecordKey.plain,
    inBuf := ByteArray.empty,
    hsBuf := ByteArray.empty,
    out := ByteArray.empty,
    app := ByteArray.empty }

/-- Creates a TLS 1.3 server with a fresh self-signed Ed25519 X.509 certificate via `QuicX509`. -/
def ServerConn.initEd25519 (serverName : String) (edSeed serial random x25519Priv : ByteArray)
    (alpn : Array String) (suites : Array Nat) : ServerConn :=
  let certDer := QuicX509.generateSelfSigned edSeed serial serverName
  ServerConn.init {
    serverName := serverName,
    key := .ed25519 edSeed,
    certChain := #[certDer],
    alpnProtocols := alpn,
    cipherSuites := suites,
    random := random,
    x25519Priv := x25519Priv,
    requireAlpn := false
  }

/-- Creates a TLS 1.3 server with an operator-supplied X.509 certificate chain and signing key. -/
def ServerConn.initWithCertChain (serverName : String) (key : ServerKey) (certChain : Array ByteArray)
    (random x25519Priv : ByteArray) (alpn : Array String) (suites : Array Nat)
    (requireAlpn : Bool) : ServerConn :=
  ServerConn.init {
    serverName := serverName,
    key := key,
    certChain := certChain,
    alpnProtocols := alpn,
    cipherSuites := suites,
    random := random,
    x25519Priv := x25519Priv,
    requireAlpn := requireAlpn
  }

/-- Processes a received `ClientHello` handshake message and produces the full TLS 1.3 server flight
(plaintext `ServerHello` + middlebox `ChangeCipherSpec` + encrypted `EncryptedExtensions`,
`Certificate`, `CertificateVerify`, `Finished`). -/
def onClientHello (s : ServerConn) (msg : ByteArray) : ServerConn := Id.run do
  match parseClientHello msg with
  | none => return s.fail "malformed ClientHello"
  | some ch =>
    if !ch.supportsTls13 then
      return s.fail "client does not support TLS 1.3"
    if !ch.hasNullCompression then
      return s.fail "ClientHello missing null compression method"
    if s.config.random.size != 32 || s.config.x25519Priv.size != 32 then
      return s.fail "invalid server random or X25519 key length"
    if s.config.certChain.size == 0 then
      return s.fail "server has empty certificate chain"
    let mut suite : Nat := 0
    match negotiateCipherSuite s.config.cipherSuites ch.cipherSuites with
    | none => return s.fail "no shared TLS 1.3 cipher suite"
    | some cs => suite := cs
    let selAlpn := negotiateAlpn s.config.alpnProtocols ch.alpnProtocols
    if s.config.requireAlpn && selAlpn.isNone then
      return s.fail "no_application_protocol"
    if ch.alpnProtocols.size > 0 && s.config.alpnProtocols.size > 0 && selAlpn.isNone then
      return s.fail "no_application_protocol"
    let scheme := s.config.key.sigScheme
    if ch.sigAlgs.size > 0 && !(containsNat ch.sigAlgs scheme) then
      return s.fail "client does not support server signature scheme"
    let mut clientPub := ByteArray.empty
    match ch.x25519KeyShare with
    | none => return s.fail "ClientHello missing X25519 key_share"
    | some kp => clientPub := kp
    let shared := X25519.x25519 s.config.x25519Priv clientPub
    if X25519.isZero shared then
      return s.fail "ClientHello X25519 key_share of small order"
    let serverPub := X25519.publicKey s.config.x25519Priv
    let sh := buildServerHello s.config.random ch.sessionId suite serverPub
    let mut tr := msg ++ sh
    let hsSec := deriveHandshakeSecrets shared tr
    let mut hsWr := RecordKey.ofSecret suite hsSec.sHs
    let hsRd := RecordKey.ofSecret suite hsSec.cHs
    let ee := buildEncryptedExtensions selAlpn none
    tr := tr ++ ee
    let cert := buildCertificate s.config.certChain
    tr := tr ++ cert
    let mut cv := ByteArray.empty
    match buildCertificateVerify s.config.key (Sha256.hash tr) with
    | none => return s.fail "failed to sign CertificateVerify"
    | some m => cv := m
    tr := tr ++ cv
    let fin := buildFinished hsSec.sHs (Sha256.hash tr)
    tr := tr ++ fin
    let shRec := Tls13.plainRecord Tls13.ctHandshake 0x0303 sh
    let ccsRec := Tls13.plainRecord Tls13.ctChangeCipherSpec 0x0303 (Tls13.one 1)
    let hsFlight := ee ++ cert ++ cv ++ fin
    let (encHsRec, hsWr2) := encryptRecord hsWr Tls13.ctHandshake hsFlight
    hsWr := hsWr2
    return {
      s with
      state := stWaitClientFinished,
      suite := suite,
      selectedAlpn := selAlpn,
      clientSni := ch.sni,
      transcript := tr,
      cHs := hsSec.cHs,
      sHs := hsSec.sHs,
      master := hsSec.masterSecret,
      rd := hsRd,
      wr := hsWr,
      out := s.out ++ shRec ++ ccsRec ++ encHsRec
    }

/-- Processes the client's `Finished` message and switches to application traffic keys. -/
def onClientFinished (s : ServerConn) (msg : ByteArray) : ServerConn :=
  let th := Sha256.hash s.transcript
  if !verifyClientFinished s.cHs th msg then
    s.fail "client Finished verification failed"
  else
    let (cAp, sAp) := deriveAppSecrets s.master s.transcript
    { s with
      state := stConnected,
      rd := RecordKey.ofSecret s.suite cAp,
      wr := RecordKey.ofSecret s.suite sAp,
      transcript := ByteArray.empty,
      cHs := ByteArray.empty,
      sHs := ByteArray.empty,
      master := ByteArray.empty }

def onHandshake (s : ServerConn) (msg : ByteArray) : ServerConn :=
  let typ := Tls13.u8 msg 0
  if s.state == stWaitClientHello && typ == Tls13.hsClientHello then
    onClientHello s msg
  else if s.state == stWaitClientFinished && typ == Tls13.hsFinished then
    onClientFinished s msg
  else
    s.fail s!"unexpected handshake message {typ} in state {s.state}"

def onHandshakeData (s0 : ServerConn) (data : ByteArray) : ServerConn := Id.run do
  let mut s := { s0 with hsBuf := s0.hsBuf ++ data }
  let mut o := 0
  while s.state < stClosed do
    let buf := s.hsBuf
    if o + 4 > buf.size then
      break
    let len := Tls13.u24 buf (o + 1)
    if len > 0x40000 then
      s := s.fail "handshake message too long"
      break
    if o + 4 + len > buf.size then
      break
    let before := s.state
    s := onHandshake s (buf.extract o (o + 4 + len))
    o := o + 4 + len
    let keysChanged :=
      (before == stWaitClientHello && s.state == stWaitClientFinished) ||
      (before == stWaitClientFinished && s.state == stConnected)
    if keysChanged && o < buf.size then
      s := s.fail "handshake data after key change in same record"
  return { s with hsBuf := s.hsBuf.extract o s.hsBuf.size }

def onAlert (s : ServerConn) (body : ByteArray) : ServerConn :=
  if body.size != 2 then s.fail "malformed alert"
  else if body[1]! == 0 then { s with state := stClosed }
  else if body[1]! == 90 then s
  else s.fail s!"client sent alert {body[1]!}"

def onRecord (s : ServerConn) (ctype : UInt8) (fullRec body : ByteArray) : ServerConn :=
  if ctype == Tls13.ctChangeCipherSpec then
    if s.state < stConnected && body.size == 1 && body[0]! == 1 then s
    else s.fail "unexpected change_cipher_spec"
  else if s.rd.suite == 0 then
    if ctype == Tls13.ctHandshake then onHandshakeData s body
    else if ctype == Tls13.ctAlert then onAlert s body
    else s.fail s!"unexpected plaintext record type {ctype}"
  else if ctype != Tls13.ctAppData then
    s.fail s!"unprotected record type {ctype} after handshake keys installed"
  else
    let (dec, rd2) := decryptRecord s.rd fullRec
    let s1 := { s with rd := rd2 }
    match dec with
    | none => s1.fail "record AEAD decryption failed"
    | some (innerType, content) =>
      if innerType == Tls13.ctHandshake then
        if content.size == 0 then s1.fail "empty handshake record"
        else onHandshakeData s1 content
      else if innerType == Tls13.ctAppData then
        if s1.state == stConnected then { s1 with app := s1.app ++ content }
        else s1.fail "application data before handshake completion"
      else if innerType == Tls13.ctAlert then
        onAlert s1 content
      else
        s1.fail s!"unexpected inner record type {innerType}"

/-- Feeds network bytes received from a TLS 1.3 client into the server connection. -/
def ServerConn.feed (s0 : ServerConn) (data : ByteArray) : ServerConn := Id.run do
  let mut s := { s0 with inBuf := s0.inBuf ++ data }
  let mut o := 0
  while s.state < stClosed do
    let buf := s.inBuf
    if o + 5 > buf.size then
      break
    let len := Tls13.u16 buf (o + 3)
    if len > Tls13.maxRecord then
      s := s.fail "record too long"
      break
    if o + 5 + len > buf.size then
      break
    let ctype := buf[o]!
    let fullRec := buf.extract o (o + 5 + len)
    let body := buf.extract (o + 5) (o + 5 + len)
    o := o + 5 + len
    s := onRecord s ctype fullRec body
  return { s with inBuf := s.inBuf.extract o s.inBuf.size }

/-- Encrypts application data into outgoing TLS 1.3 records (in chunks of at most 16 KiB). -/
def ServerConn.write (s : ServerConn) (data : ByteArray) : ServerConn := Id.run do
  if s.state != stConnected then
    return s
  let mut wr := s.wr
  let mut out := s.out
  let mut o := 0
  while o < data.size do
    let n := min 16384 (data.size - o)
    let (rec, wr2) := encryptRecord wr Tls13.ctAppData (data.extract o (o + n))
    out := out ++ rec
    wr := wr2
    o := o + n
  return { s with wr := wr, out := out }

/-- Queues an encrypted TLS 1.3 `close_notify` alert. -/
def ServerConn.close (s : ServerConn) : ServerConn :=
  if s.wr.suite == 0 then s
  else
    let (rec, wr2) := encryptRecord s.wr Tls13.ctAlert ((Tls13.one 1).push 0)
    { s with out := s.out ++ rec, wr := wr2, state := stClosed }

/-- Takes queued outgoing bytes and clears the server's output buffer. -/
def ServerConn.takeOut (s : ServerConn) : ByteArray × ServerConn :=
  (s.out, { s with out := ByteArray.empty })

/-- Takes decrypted application data and clears the server's app buffer. -/
def ServerConn.takeApp (s : ServerConn) : ByteArray × ServerConn :=
  (s.app, { s with app := ByteArray.empty })

end Tls13Server
