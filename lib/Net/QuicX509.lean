import Fast
import Crypto.Ed25519
import Crypto.Ed25519Zip215

/-!
# Minimal X.509 v3 DER for Anemo Ed25519 Peer Certificates

Generates self-signed Ed25519 X.509 v3 certificates shaped like `rcgen`'s (used by Sui/Anemo
peers: v3, positive 20-byte serial, CN subject = issuer, validity 1975-01-01 .. 4096-01-01,
SAN dNSName = network server name), and verifies/parses a peer's X.509 certificate mirroring
`rustls-webpki` (`zui/src/net/x509.zig`) to extract its 32-byte Ed25519 public key (= Anemo
`PeerId`).
-/

namespace QuicX509

-- ------------------------------------------------------------------ constants

/-- AlgorithmIdentifier content for Ed25519 (OID 1.3.101.112, RFC 8410: no parameters). -/
def oidEd25519 : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 5
  b := b.push 0x06
  b := b.push 0x03
  b := b.push 0x2B
  b := b.push 0x65
  b := b.push 0x70
  return b

/-- Full AlgorithmIdentifier SEQUENCE for Ed25519. -/
def algEd25519Seq : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 7
  b := b.push 0x30
  b := b.push 0x05
  b := b.push 0x06
  b := b.push 0x03
  b := b.push 0x2B
  b := b.push 0x65
  b := b.push 0x70
  return b

def oidEkuServer : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 8
  b := b.push 0x2B; b := b.push 0x06; b := b.push 0x01; b := b.push 0x05
  b := b.push 0x05; b := b.push 0x07; b := b.push 0x03; b := b.push 0x01
  return b

def oidEkuClient : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 8
  b := b.push 0x2B; b := b.push 0x06; b := b.push 0x01; b := b.push 0x05
  b := b.push 0x05; b := b.push 0x07; b := b.push 0x03; b := b.push 0x02
  return b

def verV3 : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 3
  b := b.push 0x02; b := b.push 0x01; b := b.push 0x02
  return b

-- ------------------------------------------------------------------ DER TLV reader

/-- A parsed DER TLV within `buf`: content is `[cOff .. cOff + cLen)`, full TLV is
`[fullOff .. nextPos)`. -/
structure Tlv where
  ok : Bool
  tag : UInt8
  fullOff : Nat
  cOff : Nat
  cLen : Nat
  nextPos : Nat
  deriving Inhabited

def badTlv : Tlv := ⟨false, 0, 0, 0, 0, 0⟩

/-- Reads one DER TLV inside `buf[pos .. stop)`. Enforces minimal DER length encoding. -/
def readTlv (buf : ByteArray) (pos stop : Nat) : Tlv := Id.run do
  if stop - pos < 2 then
    return badTlv
  let tag := buf[pos]!
  if (tag &&& 0x1F) == 0x1F then
    return badTlv
  let b1 := buf[pos + 1]!.toNat
  let mut len := b1
  let mut p := pos + 2
  if (b1 &&& 0x80) != 0 then
    let n := b1 &&& 0x7F
    if n == 0 || n > 3 || stop - p < n then
      return badTlv
    if buf[p]! == 0 then
      return badTlv
    len := 0
    for i in [0:n] do
      len := (len <<< 8) ||| buf[p + i]!.toNat
    p := p + n
    if len < 128 then
      return badTlv
  if stop - p < len then
    return badTlv
  return ⟨true, tag, pos, p, len, p + len⟩

def expectTag (buf : ByteArray) (pos stop : Nat) (tag : UInt8) : Tlv :=
  let t := readTlv buf pos stop
  if t.ok && t.tag == tag then t else badTlv

-- ------------------------------------------------------------------ time parsing

def parseDigits (buf : ByteArray) (off len : Nat) : Option Nat := Id.run do
  let mut v : Nat := 0
  for i in [0:len] do
    let c := buf[off + i]!
    if c < 48 || c > 57 then
      return none
    v := v * 10 + (c - 48).toNat
  return some v

/-- Civil date `(year, month, day)` to non-negative proleptic Gregorian day count since 0000-03-01
offset (Unix epoch 1970-01-01 = `719468`). Avoids negative arithmetic for all years 0000..9999. -/
def civilDays (year month day : Nat) : Nat :=
  let y := if month <= 2 then year - 1 else year
  let era := y / 400
  let yoe := y - era * 400
  let mp := (month + 9) % 12
  let doy := (153 * mp + 2) / 5 + day - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe

def unixEpochOffsetSec : UInt64 := 719468 * 86400

/-- Parses UTCTime (0x17) or GeneralizedTime (0x18) into shifted seconds (`unixSec + unixEpochOffsetSec`). -/
def parseTimeShifted (buf : ByteArray) (t : Tlv) : Option UInt64 := Id.run do
  let mut year : Nat := 0
  let mut rOff : Nat := 0
  if t.tag == 0x17 then
    if t.cLen != 13 then
      return none
    match parseDigits buf t.cOff 2 with
    | none => return none
    | some yy =>
      year := if yy >= 50 then 1900 + yy else 2000 + yy
      rOff := t.cOff + 2
  else if t.tag == 0x18 then
    if t.cLen != 15 then
      return none
    match parseDigits buf t.cOff 4 with
    | none => return none
    | some yyyy =>
      year := yyyy
      rOff := t.cOff + 4
  else
    return none
  if buf[rOff + 10]! != 0x5A then -- 'Z'
    return none
  match parseDigits buf rOff 2, parseDigits buf (rOff + 2) 2,
        parseDigits buf (rOff + 4) 2, parseDigits buf (rOff + 6) 2,
        parseDigits buf (rOff + 8) 2 with
  | some mo, some da, some hh, some mi, some ss =>
    if mo < 1 || mo > 12 || da < 1 || da > 31 || hh > 23 || mi > 59 || ss > 60 then
      return none
    let days := civilDays year mo da
    return some (days.toUInt64 * 86400 + hh.toUInt64 * 3600 + mi.toUInt64 * 60 + ss.toUInt64)
  | _, _, _, _, _ => return none

-- ------------------------------------------------------------------ ASCII helpers

@[inline] def asciiLower (c : UInt8) : UInt8 :=
  if c >= 65 && c <= 90 then c + 32 else c

def eqlAsciiIgnoreCase (a : ByteArray) (aOff aLen : Nat) (b : ByteArray) : Bool := Id.run do
  if aLen != b.size then
    return false
  for i in [0:aLen] do
    if asciiLower a[aOff + i]! != asciiLower b[i]! then
      return false
  return true

-- ------------------------------------------------------------------ peer certificate verification

structure CertResult where
  publicKey : ByteArray
  err : String
  deriving Inhabited

def CertResult.ok (pk : ByteArray) : CertResult := ⟨pk, ""⟩
def CertResult.fail (why : String) : CertResult := ⟨ByteArray.empty, why⟩

/-- Verifies `der` as an Anemo self-signed Ed25519 peer certificate:
- v3, Ed25519 signature algorithm (outer, inner, SPKI), no parameters
- issuer == subject (self-signed trust anchor)
- `notBefore <= nowUnix <= notAfter` (when `nowUnix > 0`)
- self-signature over TBSCertificate verifies under SPKI Ed25519 key
- no unknown critical extensions, no repeated known extensions, not a CA, EKU matches role if present
- SAN contains a dNSName equal (ASCII case-insensitive) to `serverName` (when `serverName != ""`)

Returns the 32-byte Ed25519 public key (= Anemo `PeerId`). -/
def verifyPeerCert (der : ByteArray) (serverName : String) (isServer : Bool) (nowUnix : UInt64) : CertResult := Id.run do
  let cert := expectTag der 0 der.size 0x30
  if !cert.ok || cert.nextPos != der.size then
    return CertResult.fail "bad der"
  let cStop := cert.cOff + cert.cLen
  let tbs := expectTag der cert.cOff cStop 0x30
  if !tbs.ok then
    return CertResult.fail "bad der"
  let sigAlg := expectTag der tbs.nextPos cStop 0x30
  if !sigAlg.ok then
    return CertResult.fail "bad der"
  let sigVal := expectTag der sigAlg.nextPos cStop 0x03
  if !sigVal.ok || sigVal.nextPos != cStop then
    return CertResult.fail "bad der"
  if sigAlg.cLen != 5 || !Fast.sameAt der sigAlg.cOff oidEd25519 0 5 then
    return CertResult.fail "unsupported algorithm"
  if sigVal.cLen != 65 || der[sigVal.cOff]! != 0 then
    return CertResult.fail "bad der"

  -- TBSCertificate
  let tStop := tbs.cOff + tbs.cLen
  let version := expectTag der tbs.cOff tStop 0xA0
  if !version.ok || version.cLen != 3 || !Fast.sameAt der version.cOff verV3 0 3 then
    return CertResult.fail "bad der"
  let serial := expectTag der version.nextPos tStop 0x02
  if !serial.ok then
    return CertResult.fail "bad der"
  let innerAlg := expectTag der serial.nextPos tStop 0x30
  if !innerAlg.ok then
    return CertResult.fail "bad der"
  if innerAlg.cLen != 5 || !Fast.sameAt der innerAlg.cOff oidEd25519 0 5 then
    return CertResult.fail "unsupported algorithm"
  let issuer := expectTag der innerAlg.nextPos tStop 0x30
  if !issuer.ok then
    return CertResult.fail "bad der"
  let validity := expectTag der issuer.nextPos tStop 0x30
  if !validity.ok then
    return CertResult.fail "bad der"
  let vStop := validity.cOff + validity.cLen
  let nb := readTlv der validity.cOff vStop
  if !nb.ok then
    return CertResult.fail "bad der"
  let na := readTlv der nb.nextPos vStop
  if !na.ok || na.nextPos != vStop then
    return CertResult.fail "bad der"
  match parseTimeShifted der nb, parseTimeShifted der na with
  | some notBefore, some notAfter =>
    if notBefore > notAfter then
      return CertResult.fail "bad der"
    if nowUnix > 0 then
      let nowShifted := nowUnix + unixEpochOffsetSec
      if nowShifted < notBefore then
        return CertResult.fail "not yet valid"
      if nowShifted > notAfter then
        return CertResult.fail "expired"
  | _, _ => return CertResult.fail "bad der"

  let subject := expectTag der validity.nextPos tStop 0x30
  if !subject.ok then
    return CertResult.fail "bad der"
  if issuer.cLen != subject.cLen || !Fast.sameAt der issuer.cOff der subject.cOff issuer.cLen then
    return CertResult.fail "bad signature"
  let spki := expectTag der subject.nextPos tStop 0x30
  if !spki.ok then
    return CertResult.fail "bad der"
  let sStop := spki.cOff + spki.cLen
  let spkiAlg := expectTag der spki.cOff sStop 0x30
  if !spkiAlg.ok || spkiAlg.cLen != 5 || !Fast.sameAt der spkiAlg.cOff oidEd25519 0 5 then
    return CertResult.fail "unsupported algorithm"
  let spkiKey := expectTag der spkiAlg.nextPos sStop 0x03
  if !spkiKey.ok || spkiKey.nextPos != sStop || spkiKey.cLen != 33 || der[spkiKey.cOff]! != 0 then
    return CertResult.fail "bad der"
  let pk := der.extract (spkiKey.cOff + 1) (spkiKey.cOff + 33)

  -- Verify self-signature over full TBSCertificate DER
  let tbsFull := der.extract tbs.fullOff tbs.nextPos
  let sigBytes := der.extract (sigVal.cOff + 1) (sigVal.cOff + 65)
  if Ed25519Zip215.verifySlices pk tbsFull sigBytes != 0 then
    return CertResult.fail "bad signature"

  -- Extensions: optional [3] EXPLICIT SEQUENCE OF Extension
  let mut hasSan := false
  let mut sanOff : Nat := 0
  let mut sanLen : Nat := 0
  let mut hasEku := false
  let mut ekuOff : Nat := 0
  let mut ekuLen : Nat := 0
  let mut hasBasic := false
  let mut basicOff : Nat := 0
  let mut basicLen : Nat := 0
  let mut seen : Array Bool := Array.replicate 256 false
  let mut p := spki.nextPos
  if p < tStop then
    let e3 := expectTag der p tStop 0xA3
    if !e3.ok || e3.nextPos != tStop then
      return CertResult.fail "bad der"
    let exts := expectTag der e3.cOff (e3.cOff + e3.cLen) 0x30
    if !exts.ok || exts.nextPos != e3.cOff + e3.cLen then
      return CertResult.fail "bad der"
    let mut ep := exts.cOff
    let epStop := exts.cOff + exts.cLen
    while ep < epStop do
      let ext := expectTag der ep epStop 0x30
      if !ext.ok then
        return CertResult.fail "bad der"
      ep := ext.nextPos
      let extStop := ext.cOff + ext.cLen
      let oid := expectTag der ext.cOff extStop 0x06
      if !oid.ok then
        return CertResult.fail "bad der"
      let mut v := readTlv der oid.nextPos extStop
      if !v.ok then
        return CertResult.fail "bad der"
      let mut critical := false
      if v.tag == 0x01 then
        if v.cLen != 1 then
          return CertResult.fail "bad der"
        let cb := der[v.cOff]!
        if cb == 0xFF then critical := true
        else if cb == 0x00 then critical := false
        else return CertResult.fail "bad der"
        v := readTlv der v.nextPos extStop
        if !v.ok then
          return CertResult.fail "bad der"
      if v.tag != 0x04 || v.nextPos != extStop then
        return CertResult.fail "bad der"
      let isKnown := oid.cLen == 3 && der[oid.cOff]! == 0x55 && der[oid.cOff + 1]! == 0x1D &&
        (let id := der[oid.cOff + 2]!.toNat
         id == 15 || id == 17 || id == 19 || id == 30 || id == 31 || id == 37)
      if !isKnown then
        if critical then
          return CertResult.fail "bad usage"
        continue
      let id := der[oid.cOff + 2]!.toNat
      if seen[id]! then
        return CertResult.fail "bad der"
      seen := seen.set! id true
      if id == 15 then
        continue -- keyUsage ignored for end entities
      let inner := expectTag der v.cOff (v.cOff + v.cLen) 0x30
      if !inner.ok || inner.nextPos != v.cOff + v.cLen then
        return CertResult.fail "bad der"
      if id == 17 then
        hasSan := true; sanOff := inner.cOff; sanLen := inner.cLen
      else if id == 19 then
        hasBasic := true; basicOff := inner.cOff; basicLen := inner.cLen
      else if id == 37 then
        hasEku := true; ekuOff := inner.cOff; ekuLen := inner.cLen

  -- basicConstraints: cA must be absent or false
  if hasBasic && basicLen > 0 then
    let t := readTlv der basicOff (basicOff + basicLen)
    if !t.ok then
      return CertResult.fail "bad der"
    if t.tag == 0x01 then
      if t.cLen != 1 then
        return CertResult.fail "bad der"
      if der[t.cOff]! == 0xFF then
        return CertResult.fail "bad usage"
      if der[t.cOff]! != 0x00 then
        return CertResult.fail "bad der"

  -- extendedKeyUsage: if present, must be non-empty and name the role's purpose
  if hasEku then
    if ekuLen == 0 then
      return CertResult.fail "bad usage"
    let want := if isServer then oidEkuServer else oidEkuClient
    let mut up := ekuOff
    let uStop := ekuOff + ekuLen
    let mut found := false
    while up < uStop do
      let u := expectTag der up uStop 0x06
      if !u.ok then
        return CertResult.fail "bad der"
      up := u.nextPos
      if u.cLen == 8 && Fast.sameAt der u.cOff want 0 8 then
        found := true
    if !found then
      return CertResult.fail "bad usage"

  -- subject name: dNSName SAN matching serverName (case-insensitive)
  if serverName.length > 0 then
    let wantName := serverName.toUTF8
    let mut nameOk := false
    if hasSan then
      let mut np := sanOff
      let nStop := sanOff + sanLen
      while np < nStop do
        let n := readTlv der np nStop
        if !n.ok then
          return CertResult.fail "bad der"
        np := n.nextPos
        if n.tag == 0x82 && eqlAsciiIgnoreCase der n.cOff n.cLen wantName then
          nameOk := true
    if !nameOk then
      return CertResult.fail "name mismatch"

  return CertResult.ok pk

-- ------------------------------------------------------------------ DER writing

def derWrap (tag : UInt8) (content : ByteArray) : ByteArray := Id.run do
  let n := content.size
  let mut out := ByteArray.emptyWithCapacity (4 + n)
  out := out.push tag
  if n < 128 then
    out := out.push n.toUInt8
  else if n < 256 then
    out := (out.push 0x81).push n.toUInt8
  else
    out := ((out.push 0x82).push ((n >>> 8) &&& 0xFF).toUInt8).push (n &&& 0xFF).toUInt8
  return content.copySlice 0 out out.size n

def derCommonName (cn : String) : ByteArray := Id.run do
  let bytes := cn.toUTF8
  let mut atv := ByteArray.emptyWithCapacity (7 + bytes.size)
  atv := atv.push 0x06; atv := atv.push 0x03; atv := atv.push 0x55; atv := atv.push 0x04; atv := atv.push 0x03
  atv := atv.push 0x0C; atv := atv.push bytes.size.toUInt8
  atv := bytes.copySlice 0 atv atv.size bytes.size
  return derWrap 0x30 (derWrap 0x31 (derWrap 0x30 atv))

/-- Generates a self-signed Ed25519 X.509 v3 DER certificate for `serverName` (e.g. `"sui-35834a8a"`),
shaped like `rcgen`'s: v3, positive 20-byte serial, CN subject = issuer, validity 1975..4096,
SPKI = `Ed25519.publicKey seed`, SAN dNSName = `serverName`. -/
def generateSelfSigned (seed serial : ByteArray) (serverName : String) : ByteArray := Id.run do
  let pk := Ed25519.publicKey seed
  let mut tbsContent := ByteArray.emptyWithCapacity 256
  -- [0] EXPLICIT INTEGER 2 (v3)
  tbsContent := tbsContent.push 0xA0; tbsContent := tbsContent.push 0x03
  tbsContent := tbsContent.push 0x02; tbsContent := tbsContent.push 0x01; tbsContent := tbsContent.push 0x02
  -- serialNumber: INTEGER (20 bytes, positive: high bit cleared, bit 0 set)
  tbsContent := tbsContent.push 0x02; tbsContent := tbsContent.push 0x14
  for i in [0:20] do
    let raw := if i < serial.size then serial[i]! else (i + 1).toUInt8
    let b := if i == 0 then (raw &&& 0x7F) ||| 0x01 else raw
    tbsContent := tbsContent.push b
  -- signature AlgorithmIdentifier
  tbsContent := tbsContent ++ algEd25519Seq
  -- issuer
  let nameDer := derCommonName "leansui"
  tbsContent := tbsContent ++ nameDer
  -- validity: 1975-01-01 .. 4096-01-01
  let mut val := ByteArray.emptyWithCapacity 32
  val := val.push 0x17; val := val.push 0x0D
  val := val ++ "750101000000Z".toUTF8
  val := val.push 0x18; val := val.push 0x0F
  val := val ++ "40960101000000Z".toUTF8
  tbsContent := tbsContent ++ derWrap 0x30 val
  -- subject (= issuer)
  tbsContent := tbsContent ++ nameDer
  -- SubjectPublicKeyInfo
  let mut spki := ByteArray.emptyWithCapacity 42
  spki := spki ++ algEd25519Seq
  spki := spki.push 0x03; spki := spki.push 0x21; spki := spki.push 0x00
  spki := pk.copySlice 0 spki spki.size 32
  tbsContent := tbsContent ++ derWrap 0x30 spki
  -- extensions [3] EXPLICIT SEQUENCE { SAN }
  let snBytes := serverName.toUTF8
  let sanEntry := derWrap 0x82 snBytes
  let sanSeq := derWrap 0x30 sanEntry
  let sanOctet := derWrap 0x04 sanSeq
  let mut sanExt := ByteArray.emptyWithCapacity (5 + sanOctet.size)
  sanExt := sanExt.push 0x06; sanExt := sanExt.push 0x03
  sanExt := sanExt.push 0x55; sanExt := sanExt.push 0x1D; sanExt := sanExt.push 0x11
  sanExt := sanExt ++ sanOctet
  tbsContent := tbsContent ++ derWrap 0xA3 (derWrap 0x30 (derWrap 0x30 sanExt))

  let tbsDer := derWrap 0x30 tbsContent
  let sig := Ed25519.sign seed pk tbsDer
  let mut certContent := ByteArray.emptyWithCapacity (tbsDer.size + 7 + 3 + 64)
  certContent := certContent ++ tbsDer
  certContent := certContent ++ algEd25519Seq
  certContent := certContent.push 0x03; certContent := certContent.push 0x41; certContent := certContent.push 0x00
  certContent := sig.copySlice 0 certContent certContent.size 64
  return derWrap 0x30 certContent

end QuicX509
