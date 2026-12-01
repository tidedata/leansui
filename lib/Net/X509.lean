import Fast
import Crypto.Sha256
import Crypto.Sha512
import Crypto.Rsa
import Crypto.P384
import Crypto.Ed25519Zip215

/-!
# RFC 5280 / RFC 6125 X.509 v3 Certificate Parser & Chain Validator

Pure Lean 4 DER/ASN.1 X.509 certificate parsing, validity-window checking,
RFC 6125 hostname/wildcard and IPv4/IPv6 SAN matching, BasicConstraints/KeyUsage/EKU
enforcement, and full cryptographic chain verification over RSA (PKCS#1 v1.5 and
RSASSA-PSS with SHA-256/384/512), ECDSA (P-256 and P-384 with SHA-256/384/512),
and Ed25519.
-/

namespace X509

-- ------------------------------------------------------------------ types

inductive SigAlg where
  | rsaPkcs1Sha256
  | rsaPkcs1Sha384
  | rsaPkcs1Sha512
  | rsaPss (hashAlg : Rsa.HashAlg) (mgfAlg : Rsa.HashAlg) (saltLen : Nat)
  | ecdsaSha256
  | ecdsaSha384
  | ecdsaSha512
  | ed25519
  | unsupported
  deriving Inhabited

inductive PublicKey where
  | rsa (n : ByteArray) (e : ByteArray)
  | ecP256 (point : ByteArray)
  | ecP384 (point : ByteArray)
  | ed25519 (key : ByteArray)
  | unsupported
  deriving Inhabited

structure X509Cert where
  raw : ByteArray
  tbsRaw : ByteArray
  version : Nat
  serial : ByteArray
  sigAlg : SigAlg
  sigValue : ByteArray
  issuerDer : ByteArray
  subjectDer : ByteArray
  commonName : String
  notBefore : UInt64
  notAfter : UInt64
  pubKey : PublicKey
  hasBasicConstraints : Bool
  isCA : Bool
  hasPathLen : Bool
  pathLen : Nat
  hasKeyUsage : Bool
  keyUsage : UInt16
  hasSan : Bool
  sanDns : Array String
  sanIps : Array ByteArray
  hasEku : Bool
  ekuServerAuth : Bool
  hasUnknownCriticalExt : Bool
  deriving Inhabited

inductive VerifyResult where
  | ok (cert : X509Cert)
  | error (msg : String)
  deriving Inhabited

-- ------------------------------------------------------------------ DER TLV reader

structure Tlv where
  ok : Bool
  tag : UInt8
  fullOff : Nat
  cOff : Nat
  cLen : Nat
  nextPos : Nat
  deriving Inhabited

def badTlv : Tlv := ⟨false, 0, 0, 0, 0, 0⟩

/-- Reads one DER TLV inside `buf[pos .. stop)`. Enforces minimal DER length encoding
(rejects indefinite length, non-minimal lengths, and high-tag-number form). -/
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
    if n == 0 || n > 4 || stop - p < n then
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

def tlvFull (buf : ByteArray) (t : Tlv) : ByteArray :=
  buf.extract t.fullOff t.nextPos

def tlvContent (buf : ByteArray) (t : Tlv) : ByteArray :=
  buf.extract t.cOff (t.cOff + t.cLen)

/-- Checks whether `buf[off .. off + len)` equals `pat`. -/
def eqSlice (buf : ByteArray) (off len : Nat) (pat : ByteArray) : Bool :=
  len == pat.size && Fast.sameAt buf off pat 0 len

def bytesOf (a : Array UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity a.size
  for x in a do
    b := b.push x
  return b

-- ------------------------------------------------------------------ OID constants

-- Signature algorithms
def oidRsaPkcs1Sha256 : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b]
def oidRsaPkcs1Sha384 : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0c]
def oidRsaPkcs1Sha512 : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0d]
def oidRsaPss         : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a]
def oidEcdsaSha256    : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]
def oidEcdsaSha384    : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03]
def oidEcdsaSha512    : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x04]
def oidEd25519        : ByteArray := bytesOf #[0x2b, 0x65, 0x70]

-- Hash / MGF1 OIDs (for RSASSA-PSS-params)
def oidSha256         : ByteArray := bytesOf #[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01]
def oidSha384         : ByteArray := bytesOf #[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02]
def oidSha512         : ByteArray := bytesOf #[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03]
def oidMgf1           : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x08]

-- Public key & curve OIDs
def oidRsaEncryption  : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01]
def oidEcPublicKey    : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]
def oidPrime256v1     : ByteArray := bytesOf #[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]
def oidSecp384r1      : ByteArray := bytesOf #[0x2b, 0x81, 0x04, 0x00, 0x22]

-- Attribute & extension OIDs
def oidCommonName     : ByteArray := bytesOf #[0x55, 0x04, 0x03]
def oidEkuServerAuth  : ByteArray := bytesOf #[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01]
def oidEkuAny         : ByteArray := bytesOf #[0x55, 0x1d, 0x25, 0x00]

-- ------------------------------------------------------------------ DER integer helpers

/-- Parses a non-negative canonical DER INTEGER into unsigned big-endian bytes
(leading sign byte `0x00` stripped). -/
def parseDerUIntBytes (buf : ByteArray) (t : Tlv) : Option ByteArray :=
  if !t.ok || t.tag != 0x02 || t.cLen == 0 then none
  else if (buf[t.cOff]! &&& 0x80) != 0 then none
  else if t.cLen > 1 && buf[t.cOff]! == 0x00 && (buf[t.cOff + 1]! &&& 0x80) == 0 then none
  else
    let start := if t.cLen > 1 && buf[t.cOff]! == 0x00 then t.cOff + 1 else t.cOff
    some (buf.extract start (t.cOff + t.cLen))

/-- Parses a small non-negative DER INTEGER (fitting in `Nat`, <= 4 bytes). -/
def parseSmallInt (buf : ByteArray) (t : Tlv) : Option Nat := Id.run do
  match parseDerUIntBytes buf t with
  | none => return none
  | some b =>
    if b.size > 4 then
      return none
    let mut v : Nat := 0
    for i in [0:b.size] do
      v := (v <<< 8) ||| b[i]!.toNat
    return some v

-- ------------------------------------------------------------------ time parsing

def parseDigits (buf : ByteArray) (off len : Nat) : Option Nat := Id.run do
  let mut v : Nat := 0
  for i in [0:len] do
    let c := buf[off + i]!
    if c < 48 || c > 57 then
      return none
    v := v * 10 + (c - 48).toNat
  return some v

def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

def daysInMonth (y m : Nat) : Nat :=
  if m == 2 then (if isLeapYear y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else 31

/-- Civil date `(year, month, day)` to non-negative proleptic Gregorian day count
(1970-01-01 = `719468`). -/
def civilDays (year month day : Nat) : Nat :=
  let y := if month <= 2 then year - 1 else year
  let era := y / 400
  let yoe := y - era * 400
  let mp := (month + 9) % 12
  let doy := (153 * mp + 2) / 5 + day - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe

def unixEpochDays : Nat := 719468

/-- Parses `UTCTime` (`0x17`) or `GeneralizedTime` (`0x18`) into Unix epoch seconds.
Dates before 1970-01-01 clamp to `0`. -/
def parseTime (buf : ByteArray) (t : Tlv) : Option UInt64 := Id.run do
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
    if mo < 1 || mo > 12 || da < 1 || da > daysInMonth year mo || hh > 23 || mi > 59 || ss > 60 then
      return none
    let days := civilDays year mo da
    if days < unixEpochDays then
      return some 0
    let unixDays := days - unixEpochDays
    return some (unixDays.toUInt64 * 86400 + hh.toUInt64 * 3600 + mi.toUInt64 * 60 + ss.toUInt64)
  | _, _, _, _, _ => return none

-- ------------------------------------------------------------------ AlgorithmIdentifier parsing

def parseHashAlgId (buf : ByteArray) (seq : Tlv) : Option Rsa.HashAlg :=
  let stop := seq.cOff + seq.cLen
  let oid := expectTag buf seq.cOff stop 0x06
  if !oid.ok then none
  else
    -- Optional NULL parameter
    let restOk := oid.nextPos == stop ||
      (let p := readTlv buf oid.nextPos stop; p.ok && p.tag == 0x05 && p.cLen == 0 && p.nextPos == stop)
    if !restOk then none
    else if eqSlice buf oid.cOff oid.cLen oidSha256 then some .sha256
    else if eqSlice buf oid.cOff oid.cLen oidSha384 then some .sha384
    else if eqSlice buf oid.cOff oid.cLen oidSha512 then some .sha512
    else none

/-- Parses `RSASSA-PSS-params` SEQUENCE (RFC 4055 §3.1). -/
def parseRsaPssParams (buf : ByteArray) (paramsSeq : Tlv) : Option SigAlg := Id.run do
  if !paramsSeq.ok || paramsSeq.tag != 0x30 then
    return none
  let stop := paramsSeq.cOff + paramsSeq.cLen
  let mut p := paramsSeq.cOff
  let mut hasHash := false
  let mut hashAlg : Rsa.HashAlg := .sha256
  let mut hasMgf := false
  let mut mgfAlg : Rsa.HashAlg := .sha256
  let mut saltLen : Nat := 20
  let mut hasSalt := false
  while p < stop do
    let f := readTlv buf p stop
    if !f.ok then
      return none
    p := f.nextPos
    let fStop := f.cOff + f.cLen
    if f.tag == 0xA0 then
      let algSeq := expectTag buf f.cOff fStop 0x30
      if !algSeq.ok || algSeq.nextPos != fStop then return none
      match parseHashAlgId buf algSeq with
      | none => return none
      | some ha =>
        hashAlg := ha
        hasHash := true
    else if f.tag == 0xA1 then
      let mgfSeq := expectTag buf f.cOff fStop 0x30
      if !mgfSeq.ok || mgfSeq.nextPos != fStop then return none
      let mStop := mgfSeq.cOff + mgfSeq.cLen
      let mOid := expectTag buf mgfSeq.cOff mStop 0x06
      if !mOid.ok || !eqSlice buf mOid.cOff mOid.cLen oidMgf1 then return none
      let mHashSeq := expectTag buf mOid.nextPos mStop 0x30
      if !mHashSeq.ok || mHashSeq.nextPos != mStop then return none
      match parseHashAlgId buf mHashSeq with
      | none => return none
      | some ma =>
        mgfAlg := ma
        hasMgf := true
    else if f.tag == 0xA2 then
      let sInt := expectTag buf f.cOff fStop 0x02
      if !sInt.ok || sInt.nextPos != fStop then return none
      match parseSmallInt buf sInt with
      | none => return none
      | some sl =>
        if sl > 256 then return none
        saltLen := sl
        hasSalt := true
    else if f.tag == 0xA3 then
      let trInt := expectTag buf f.cOff fStop 0x02
      if !trInt.ok || trInt.nextPos != fStop then return none
      match parseSmallInt buf trInt with
      | some 1 => pure ()
      | _ => return none
    else
      return none
  -- Reject SHA-1 defaults (must explicitly specify SHA-256/384/512 hash and MGF1)
  if !hasHash || !hasMgf then
    return none
  let finalSalt := if hasSalt then saltLen else 20
  return some (.rsaPss hashAlg mgfAlg finalSalt)

/-- Parses an X.509 signature `AlgorithmIdentifier` SEQUENCE. Unknown or deprecated
algorithms (e.g., SHA-1 on legacy self-signed root anchors) parse as `.unsupported`. -/
def parseSigAlg (buf : ByteArray) (seq : Tlv) : SigAlg :=
  let stop := seq.cOff + seq.cLen
  let oid := expectTag buf seq.cOff stop 0x06
  if !oid.ok then .unsupported
  else if eqSlice buf oid.cOff oid.cLen oidRsaPkcs1Sha256 then .rsaPkcs1Sha256
  else if eqSlice buf oid.cOff oid.cLen oidRsaPkcs1Sha384 then .rsaPkcs1Sha384
  else if eqSlice buf oid.cOff oid.cLen oidRsaPkcs1Sha512 then .rsaPkcs1Sha512
  else if eqSlice buf oid.cOff oid.cLen oidRsaPss then
    if oid.nextPos >= stop then .unsupported
    else
      let params := readTlv buf oid.nextPos stop
      if !params.ok || params.nextPos != stop then .unsupported
      else match parseRsaPssParams buf params with
      | some sa => sa
      | none => .unsupported
  else if eqSlice buf oid.cOff oid.cLen oidEcdsaSha256 then .ecdsaSha256
  else if eqSlice buf oid.cOff oid.cLen oidEcdsaSha384 then .ecdsaSha384
  else if eqSlice buf oid.cOff oid.cLen oidEcdsaSha512 then .ecdsaSha512
  else if eqSlice buf oid.cOff oid.cLen oidEd25519 then .ed25519
  else .unsupported

-- ------------------------------------------------------------------ SPKI parsing

/-- Parses `SubjectPublicKeyInfo ::= SEQUENCE { algorithm AlgorithmIdentifier, subjectPublicKey BIT STRING }`. -/
def parseSpki (buf : ByteArray) (spki : Tlv) : Option PublicKey := Id.run do
  let sStop := spki.cOff + spki.cLen
  let algSeq := expectTag buf spki.cOff sStop 0x30
  if !algSeq.ok then
    return none
  let pkBits := expectTag buf algSeq.nextPos sStop 0x03
  if !pkBits.ok || pkBits.nextPos != sStop || pkBits.cLen < 1 || buf[pkBits.cOff]! != 0 then
    return none
  let keyOff := pkBits.cOff + 1
  let keyStop := pkBits.cOff + pkBits.cLen
  let aStop := algSeq.cOff + algSeq.cLen
  let algOid := expectTag buf algSeq.cOff aStop 0x06
  if !algOid.ok then
    return none
  if eqSlice buf algOid.cOff algOid.cLen oidRsaEncryption || eqSlice buf algOid.cOff algOid.cLen oidRsaPss then
    -- RSAPublicKey ::= SEQUENCE { modulus INTEGER, publicExponent INTEGER }
    let rsaSeq := expectTag buf keyOff keyStop 0x30
    if !rsaSeq.ok || rsaSeq.nextPos != keyStop then
      return none
    let rStop := rsaSeq.cOff + rsaSeq.cLen
    let nTlv := expectTag buf rsaSeq.cOff rStop 0x02
    if !nTlv.ok then
      return none
    let eTlv := expectTag buf nTlv.nextPos rStop 0x02
    if !eTlv.ok || eTlv.nextPos != rStop then
      return none
    match parseDerUIntBytes buf nTlv, parseDerUIntBytes buf eTlv with
    | some nBytes, some eBytes =>
      if !Rsa.validPubKey nBytes eBytes 1024 then
        return some .unsupported
      return some (.rsa nBytes eBytes)
    | _, _ => return none
  else if eqSlice buf algOid.cOff algOid.cLen oidEcPublicKey then
    let curveOid := expectTag buf algOid.nextPos aStop 0x06
    if !curveOid.ok || curveOid.nextPos != aStop then
      return some .unsupported
    let ptBytes := buf.extract keyOff keyStop
    if eqSlice buf curveOid.cOff curveOid.cLen oidPrime256v1 then
      match Ecdsa.R1.parse ptBytes with
      | some _ => return some (.ecP256 ptBytes)
      | none => return none
    else if eqSlice buf curveOid.cOff curveOid.cLen oidSecp384r1 then
      match P384.parsePublicKey ptBytes with
      | some _ => return some (.ecP384 ptBytes)
      | none => return none
    else
      return some .unsupported
  else if eqSlice buf algOid.cOff algOid.cLen oidEd25519 then
    if algOid.nextPos != aStop || keyStop - keyOff != 32 then
      return none
    return some (.ed25519 (buf.extract keyOff keyStop))
  else
    return some .unsupported

-- ------------------------------------------------------------------ Name / CN extraction

/-- Extracts the CommonName (`2.5.4.3`) string from a DER `Name` SEQUENCE (if present and valid UTF-8). -/
def extractCommonName (buf : ByteArray) (nameSeq : Tlv) : String := Id.run do
  let mut cn := ""
  let mut p := nameSeq.cOff
  let stop := nameSeq.cOff + nameSeq.cLen
  while p < stop do
    let rdn := readTlv buf p stop
    if !rdn.ok || rdn.tag != 0x31 then
      break
    p := rdn.nextPos
    let mut rp := rdn.cOff
    let rStop := rdn.cOff + rdn.cLen
    while rp < rStop do
      let atv := readTlv buf rp rStop
      if !atv.ok || atv.tag != 0x30 then
        break
      rp := atv.nextPos
      let aStop := atv.cOff + atv.cLen
      let oid := expectTag buf atv.cOff aStop 0x06
      if oid.ok && eqSlice buf oid.cOff oid.cLen oidCommonName then
        let val := readTlv buf oid.nextPos aStop
        if val.ok && (val.tag == 0x0C || val.tag == 0x13 || val.tag == 0x16 || val.tag == 0x14) then
          let raw := buf.extract val.cOff (val.cOff + val.cLen)
          if raw.validateUTF8 then
            cn := String.fromUTF8! raw
  return cn

-- ------------------------------------------------------------------ Certificate parser

inductive ParseCertResult where
  | ok (cert : X509Cert)
  | error (msg : String)
  deriving Inhabited

/-- Parses one DER-encoded X.509 certificate. -/
def parseCert (der : ByteArray) : ParseCertResult := Id.run do
  let cert := expectTag der 0 der.size 0x30
  if !cert.ok || cert.nextPos != der.size then
    return .error "malformed DER: outer SEQUENCE"
  let cStop := cert.cOff + cert.cLen
  let tbs := expectTag der cert.cOff cStop 0x30
  if !tbs.ok then
    return .error "malformed DER: TBSCertificate"
  let outerAlg := expectTag der tbs.nextPos cStop 0x30
  if !outerAlg.ok then
    return .error "malformed DER: signatureAlgorithm"
  let sigBits := expectTag der outerAlg.nextPos cStop 0x03
  if !sigBits.ok || sigBits.nextPos != cStop || sigBits.cLen < 1 || der[sigBits.cOff]! != 0 then
    return .error "malformed DER: signatureValue"

  let sigAlg := parseSigAlg der outerAlg
  let sigValue := der.extract (sigBits.cOff + 1) (sigBits.cOff + sigBits.cLen)
  let tbsRaw := tlvFull der tbs

  -- TBSCertificate fields
  let tStop := tbs.cOff + tbs.cLen
  let mut p := tbs.cOff
  let mut version : Nat := 0
  if p < tStop && der[p]! == 0xA0 then
    let verWrap := expectTag der p tStop 0xA0
    if !verWrap.ok then
      return .error "malformed DER: version wrapper"
    let verInt := expectTag der verWrap.cOff (verWrap.cOff + verWrap.cLen) 0x02
    if !verInt.ok || verInt.nextPos != verWrap.cOff + verWrap.cLen then
      return .error "malformed DER: version integer"
    match parseSmallInt der verInt with
    | some v =>
      if v > 2 then
        return .error "unsupported X.509 version"
      version := v
    | none => return .error "malformed DER: version value"
    p := verWrap.nextPos

  let serialTlv := expectTag der p tStop 0x02
  if !serialTlv.ok || serialTlv.cLen == 0 then
    return .error "malformed DER: serialNumber"
  let serial := tlvContent der serialTlv

  let innerAlg := expectTag der serialTlv.nextPos tStop 0x30
  if !innerAlg.ok then
    return .error "malformed DER: tbs.signature"
  -- RFC 5280 §4.1.1.2: outer signatureAlgorithm must match inner tbs.signature
  if !Fast.sameAt der outerAlg.fullOff der innerAlg.fullOff (outerAlg.nextPos - outerAlg.fullOff) ||
     (outerAlg.nextPos - outerAlg.fullOff) != (innerAlg.nextPos - innerAlg.fullOff) then
    return .error "signatureAlgorithm mismatch between Certificate and TBSCertificate"

  let issuer := expectTag der innerAlg.nextPos tStop 0x30
  if !issuer.ok then
    return .error "malformed DER: issuer"
  let issuerDer := tlvFull der issuer

  let validity := expectTag der issuer.nextPos tStop 0x30
  if !validity.ok then
    return .error "malformed DER: validity"
  let vStop := validity.cOff + validity.cLen
  let nbTlv := readTlv der validity.cOff vStop
  if !nbTlv.ok then
    return .error "malformed DER: notBefore"
  let naTlv := readTlv der nbTlv.nextPos vStop
  if !naTlv.ok || naTlv.nextPos != vStop then
    return .error "malformed DER: notAfter"
  let mut notBefore : UInt64 := 0
  let mut notAfter : UInt64 := 0
  match parseTime der nbTlv, parseTime der naTlv with
  | some nb, some na =>
    if nb > na then
      return .error "malformed certificate: notBefore > notAfter"
    notBefore := nb
    notAfter := na
  | _, _ => return .error "malformed DER: validity timestamp"

  let subject := expectTag der validity.nextPos tStop 0x30
  if !subject.ok then
    return .error "malformed DER: subject"
  let subjectDer := tlvFull der subject
  let commonName := extractCommonName der subject

  let spki := expectTag der subject.nextPos tStop 0x30
  if !spki.ok then
    return .error "malformed DER: subjectPublicKeyInfo"
  let mut pubKey : PublicKey := .unsupported
  match parseSpki der spki with
  | some pk => pubKey := pk
  | none => return .error "malformed DER: subjectPublicKeyInfo key"

  -- Optional issuerUniqueID [1], subjectUniqueID [2], extensions [3]
  let mut ep := spki.nextPos
  if ep < tStop && der[ep]! == 0x81 then
    let u1 := readTlv der ep tStop
    if !u1.ok || version == 0 then
      return .error "malformed DER: issuerUniqueID"
    ep := u1.nextPos
  if ep < tStop && der[ep]! == 0x82 then
    let u2 := readTlv der ep tStop
    if !u2.ok || version == 0 then
      return .error "malformed DER: subjectUniqueID"
    ep := u2.nextPos

  let mut hasBasicConstraints := false
  let mut isCA := false
  let mut hasPathLen := false
  let mut pathLen : Nat := 0
  let mut hasKeyUsage := false
  let mut keyUsage : UInt16 := 0
  let mut hasSan := false
  let mut sanDns : Array String := #[]
  let mut sanIps : Array ByteArray := #[]
  let mut hasEku := false
  let mut ekuServerAuth := false
  let mut hasUnknownCriticalExt := false

  if ep < tStop then
    if version < 2 then
      return .error "malformed DER: extensions in pre-v3 certificate"
    let e3 := expectTag der ep tStop 0xA3
    if !e3.ok || e3.nextPos != tStop then
      return .error "malformed DER: extensions wrapper"
    let exts := expectTag der e3.cOff (e3.cOff + e3.cLen) 0x30
    if !exts.ok || exts.nextPos != e3.cOff + e3.cLen then
      return .error "malformed DER: extensions SEQUENCE"
    let mut xp := exts.cOff
    let xStop := exts.cOff + exts.cLen
    while xp < xStop do
      let ext := expectTag der xp xStop 0x30
      if !ext.ok then
        return .error "malformed DER: extension entry"
      xp := ext.nextPos
      let extStop := ext.cOff + ext.cLen
      let oid := expectTag der ext.cOff extStop 0x06
      if !oid.ok then
        return .error "malformed DER: extension OID"
      let mut valTlv := readTlv der oid.nextPos extStop
      if !valTlv.ok then
        return .error "malformed DER: extension value"
      let mut critical := false
      if valTlv.tag == 0x01 then
        if valTlv.cLen != 1 then
          return .error "malformed DER: critical boolean"
        let cb := der[valTlv.cOff]!
        if cb == 0xFF then critical := true
        else if cb == 0x00 then critical := false
        else return .error "malformed DER: non-canonical boolean"
        valTlv := readTlv der valTlv.nextPos extStop
        if !valTlv.ok then
          return .error "malformed DER: extension extnValue"
      if valTlv.tag != 0x04 || valTlv.nextPos != extStop then
        return .error "malformed DER: extension OCTET STRING"
      let vOff := valTlv.cOff
      let vStop2 := valTlv.cOff + valTlv.cLen
      if oid.cLen == 3 && der[oid.cOff]! == 0x55 && der[oid.cOff + 1]! == 0x1D then
        let id := der[oid.cOff + 2]!.toNat
        if id == 19 then
          -- BasicConstraints ::= SEQUENCE { cA BOOLEAN DEFAULT FALSE, pathLenConstraint INTEGER OPTIONAL }
          if hasBasicConstraints then
            return .error "duplicate BasicConstraints extension"
          hasBasicConstraints := true
          let bc := expectTag der vOff vStop2 0x30
          if !bc.ok || bc.nextPos != vStop2 then
            return .error "malformed BasicConstraints"
          let mut bp := bc.cOff
          let bStop := bc.cOff + bc.cLen
          if bp < bStop && der[bp]! == 0x01 then
            let caT := readTlv der bp bStop
            if !caT.ok || caT.cLen != 1 then
              return .error "malformed BasicConstraints.cA"
            let cb := der[caT.cOff]!
            if cb == 0xFF then isCA := true
            else if cb == 0x00 then isCA := false
            else return .error "malformed BasicConstraints.cA boolean"
            bp := caT.nextPos
          if bp < bStop then
            let plT := expectTag der bp bStop 0x02
            if !plT.ok || plT.nextPos != bStop then
              return .error "malformed BasicConstraints.pathLenConstraint"
            match parseSmallInt der plT with
            | some pl =>
              hasPathLen := true
              pathLen := pl
            | none => return .error "malformed BasicConstraints.pathLenConstraint value"
        else if id == 15 then
          -- KeyUsage ::= BIT STRING
          if hasKeyUsage then
            return .error "duplicate KeyUsage extension"
          hasKeyUsage := true
          let ku := expectTag der vOff vStop2 0x03
          if !ku.ok || ku.nextPos != vStop2 || ku.cLen < 1 then
            return .error "malformed KeyUsage"
          let unused := der[ku.cOff]!.toNat
          if unused > 7 then
            return .error "malformed KeyUsage unused bits"
          if ku.cLen == 1 then
            if unused != 0 then
              return .error "malformed empty KeyUsage"
            keyUsage := 0
          else
            let b0 := der[ku.cOff + 1]!.toUInt16 <<< 8
            let b1 : UInt16 := if ku.cLen >= 3 then der[ku.cOff + 2]!.toUInt16 else 0
            keyUsage := b0 ||| b1
        else if id == 17 then
          -- SubjectAltName ::= GeneralNames (SEQUENCE OF GeneralName)
          if hasSan then
            return .error "duplicate SubjectAltName extension"
          hasSan := true
          let san := expectTag der vOff vStop2 0x30
          if !san.ok || san.nextPos != vStop2 then
            return .error "malformed SubjectAltName"
          let mut sp := san.cOff
          let sStop2 := san.cOff + san.cLen
          while sp < sStop2 do
            let gn := readTlv der sp sStop2
            if !gn.ok then
              return .error "malformed GeneralName in SAN"
            sp := gn.nextPos
            if gn.tag == 0x82 then
              -- dNSName (IA5String)
              let raw := der.extract gn.cOff (gn.cOff + gn.cLen)
              if raw.validateUTF8 then
                sanDns := sanDns.push (String.fromUTF8! raw)
            else if gn.tag == 0x87 then
              -- iPAddress (4 bytes IPv4 or 16 bytes IPv6)
              if gn.cLen == 4 || gn.cLen == 16 then
                sanIps := sanIps.push (der.extract gn.cOff (gn.cOff + gn.cLen))
        else if id == 37 then
          -- ExtendedKeyUsage ::= SEQUENCE OF KeyPurposeId
          if hasEku then
            return .error "duplicate ExtendedKeyUsage extension"
          hasEku := true
          let eku := expectTag der vOff vStop2 0x30
          if !eku.ok || eku.nextPos != vStop2 || eku.cLen == 0 then
            return .error "malformed ExtendedKeyUsage"
          let mut up := eku.cOff
          let uStop := eku.cOff + eku.cLen
          while up < uStop do
            let u := expectTag der up uStop 0x06
            if !u.ok then
              return .error "malformed EKU OID"
            up := u.nextPos
            if eqSlice der u.cOff u.cLen oidEkuServerAuth || eqSlice der u.cOff u.cLen oidEkuAny then
              ekuServerAuth := true
        else if id == 14 || id == 31 || id == 32 || id == 35 then
          -- SubjectKeyIdentifier, CRLDistributionPoints, CertificatePolicies, AuthorityKeyIdentifier
          pure ()
        else if critical then
          hasUnknownCriticalExt := true
      else if critical then
        hasUnknownCriticalExt := true

  return .ok {
    raw := der, tbsRaw := tbsRaw, version := version, serial := serial,
    sigAlg := sigAlg, sigValue := sigValue, issuerDer := issuerDer, subjectDer := subjectDer,
    commonName := commonName, notBefore := notBefore, notAfter := notAfter, pubKey := pubKey,
    hasBasicConstraints := hasBasicConstraints, isCA := isCA, hasPathLen := hasPathLen,
    pathLen := pathLen, hasKeyUsage := hasKeyUsage, keyUsage := keyUsage, hasSan := hasSan,
    sanDns := sanDns, sanIps := sanIps, hasEku := hasEku, ekuServerAuth := ekuServerAuth,
    hasUnknownCriticalExt := hasUnknownCriticalExt
  }

-- ------------------------------------------------------------------ Hostname & IP matching (RFC 6125)

@[inline] def asciiLower (c : UInt8) : UInt8 :=
  if c >= 65 && c <= 90 then c + 32 else c

def toLowerAscii (s : String) : ByteArray := Id.run do
  let raw := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity raw.size
  for c in raw do
    out := out.push (asciiLower c)
  return out

/-- Parses a dotted-quad IPv4 literal (`a.b.c.d`, each 0..255, no leading zeros unless `"0"`). -/
def parseIpv4 (s : String) : Option ByteArray := Id.run do
  let b := s.toUTF8
  if b.size < 7 || b.size > 15 then
    return none
  let mut out := ByteArray.emptyWithCapacity 4
  let mut i : Nat := 0
  for part in [0:4] do
    if i >= b.size then
      return none
    let start := i
    let mut v : Nat := 0
    while i < b.size && b[i]! >= 48 && b[i]! <= 57 do
      v := v * 10 + (b[i]! - 48).toNat
      if v > 255 then
        return none
      i := i + 1
    let digits := i - start
    if digits == 0 || (digits > 1 && b[start]! == 48) then
      return none
    out := out.push v.toUInt8
    if part < 3 then
      if i >= b.size || b[i]! != 46 then
        return none
      i := i + 1
  if i != b.size then
    return none
  return some out

def hexVal (c : UInt8) : Nat :=
  if c >= 48 && c <= 57 then (c - 48).toNat
  else if c >= 97 && c <= 102 then (c - 87).toNat
  else if c >= 65 && c <= 70 then (c - 55).toNat
  else 16

/-- Parses an IPv6 literal (with or without `[...]` brackets, supporting `::` compression). -/
def parseIpv6 (s : String) : Option ByteArray := Id.run do
  let raw := s.toUTF8
  let b := if raw.size >= 2 && raw[0]! == 91 && raw[raw.size - 1]! == 93 then
      raw.extract 1 (raw.size - 1)
    else raw
  if b.size < 2 || b.size > 39 then
    return none
  -- Quick reject if no colon
  let mut hasColon := false
  for c in b do
    if c == 58 then hasColon := true
  if !hasColon then
    return none
  let mut left : Array UInt16 := #[]
  let mut right : Array UInt16 := #[]
  let mut seenDouble := false
  let mut i : Nat := 0
  if b.size >= 2 && b[0]! == 58 && b[1]! == 58 then
    seenDouble := true
    i := 2
  else if b[0]! == 58 then
    return none
  while i < b.size do
    let mut v : Nat := 0
    let mut digits : Nat := 0
    while i < b.size && hexVal b[i]! < 16 do
      if digits >= 4 then
        return none
      v := (v <<< 4) ||| hexVal b[i]!
      digits := digits + 1
      i := i + 1
    if digits == 0 then
      return none
    if seenDouble then right := right.push v.toUInt16 else left := left.push v.toUInt16
    if i < b.size then
      if b[i]! != 58 then
        return none
      i := i + 1
      if i == b.size then
        return none
      if b[i]! == 58 then
        if seenDouble then
          return none
        seenDouble := true
        i := i + 1
  let total := left.size + right.size
  if seenDouble then
    if total >= 8 then return none
  else
    if total != 8 then return none
  let zeros := 8 - total
  let mut out := ByteArray.emptyWithCapacity 16
  for w in left do
    out := (out.push (w >>> 8).toUInt8).push w.toUInt8
  for _ in [0:zeros] do
    out := (out.push 0).push 0
  for w in right do
    out := (out.push (w >>> 8).toUInt8).push w.toUInt8
  return some out

/-- Checks whether a DNS pattern (exact or RFC 6125 single-label wildcard `*.example.com`)
matches `hostname`. Case-insensitive ASCII. -/
def matchDnsPattern (pattern hostname : String) : Bool := Id.run do
  let mut pat := toLowerAscii pattern
  let mut host := toLowerAscii hostname
  -- Strip optional single trailing dot on hostname
  if host.size > 0 && host[host.size - 1]! == 46 then
    host := host.extract 0 (host.size - 1)
  if pat.size == 0 || host.size == 0 then
    return false
  -- Hostname must not contain wildcard or NUL/whitespace
  for c in host do
    if c == 42 || c <= 32 then
      return false
  -- Check if pattern contains '*'
  let mut hasStar := false
  for c in pat do
    if c == 42 then hasStar := true
    if c <= 32 then return false
  if !hasStar then
    return pat == host
  -- RFC 6125 §6.4.3: wildcard must be the entire leftmost label "*."
  if pat.size < 4 || pat[0]! != 42 || pat[1]! != 46 then
    return false
  let suffix := pat.extract 2 pat.size
  -- Suffix must not contain another '*', must have at least two non-empty labels (e.g. "example.com")
  let mut dots : Nat := 0
  let mut labelLen : Nat := 0
  for c in suffix do
    if c == 42 then
      return false
    if c == 46 then
      if labelLen == 0 then
        return false
      dots := dots + 1
      labelLen := 0
    else
      labelLen := labelLen + 1
  if dots == 0 || labelLen == 0 then
    return false
  -- Find first dot in host: leftmost label must be non-empty, not an A-label ("xn--"),
  -- and everything after the first dot must exactly equal `suffix`.
  let mut firstDot := host.size
  for i in [0:host.size] do
    if host[i]! == 46 then
      firstDot := i
      break
  if firstDot == 0 || firstDot >= host.size then
    return false
  -- Reject matching wildcard against punycode A-label (RFC 6125 §6.4.3)
  if firstDot >= 4 && host[0]! == 120 && host[1]! == 110 && host[2]! == 45 && host[3]! == 45 then
    return false
  let hostRest := host.extract (firstDot + 1) host.size
  return hostRest == suffix

/-- Verifies whether `cert` matches `hostname` (IPv4/IPv6 SAN for IP literals,
SAN `dNSName` when SAN has DNS/IP entries, or CommonName fallback only when SAN has none). -/
def matchesHostname (cert : X509Cert) (hostname : String) : Bool := Id.run do
  if hostname.length == 0 then
    return false
  match parseIpv4 hostname with
  | some ip4 =>
    for sip in cert.sanIps do
      if sip == ip4 then return true
    return false
  | none => pure ()
  match parseIpv6 hostname with
  | some ip6 =>
    for sip in cert.sanIps do
      if sip == ip6 then return true
    return false
  | none => pure ()
  if cert.sanDns.size > 0 || cert.sanIps.size > 0 then
    for dns in cert.sanDns do
      if matchDnsPattern dns hostname then
        return true
    return false
  if cert.commonName.length > 0 then
    return matchDnsPattern cert.commonName hostname
  return false

-- ------------------------------------------------------------------ Signature verification

/-- Verifies `child`'s cryptographic signature over `child.tbsRaw` using `issuerKey`. -/
def verifyCertSignature (child : X509Cert) (issuerKey : PublicKey) : Bool :=
  match child.sigAlg, issuerKey with
  | .rsaPkcs1Sha256, .rsa n e => Rsa.verifyPkcs1v15 n e .sha256 child.tbsRaw child.sigValue
  | .rsaPkcs1Sha384, .rsa n e => Rsa.verifyPkcs1v15 n e .sha384 child.tbsRaw child.sigValue
  | .rsaPkcs1Sha512, .rsa n e => Rsa.verifyPkcs1v15 n e .sha512 child.tbsRaw child.sigValue
  | .rsaPss ha ma sl, .rsa n e => Rsa.verifyPssWith n e ha ma sl child.tbsRaw child.sigValue
  | .ecdsaSha256, .ecP256 pt => P384.verifyP256DerSha256 pt child.tbsRaw child.sigValue
  | .ecdsaSha384, .ecP256 pt => P384.verifyP256DerSha384 pt child.tbsRaw child.sigValue
  | .ecdsaSha512, .ecP256 pt => P384.verifyP256DerSha512 pt child.tbsRaw child.sigValue
  | .ecdsaSha256, .ecP384 pt => P384.verifyDerSha256 pt child.tbsRaw child.sigValue
  | .ecdsaSha384, .ecP384 pt => P384.verifyDerSha384 pt child.tbsRaw child.sigValue
  | .ecdsaSha512, .ecP384 pt => P384.verifyDerSha512 pt child.tbsRaw child.sigValue
  | .ed25519, .ed25519 pk =>
    child.sigValue.size == 64 && Ed25519Zip215.verifySlices pk child.tbsRaw child.sigValue == 0
  | _, _ => false

/-- Verifies a TLS 1.3 `CertificateVerify` signature (RFC 8446 §4.4.3) over `content`
for `scheme` using the verified leaf certificate's public key. -/
def verifyTls13CertVerify (pubKey : PublicKey) (scheme : Nat) (content sig : ByteArray) : Bool :=
  match pubKey with
  | .ecP256 pt =>
    if scheme == 0x0403 then P384.verifyP256DerSha256 pt content sig else false
  | .ecP384 pt =>
    if scheme == 0x0503 then P384.verifyDerSha384 pt content sig else false
  | .rsa n e =>
    if scheme == 0x0804 || scheme == 0x0809 then Rsa.verifyPss n e .sha256 content sig
    else if scheme == 0x0805 || scheme == 0x080a then Rsa.verifyPss n e .sha384 content sig
    else if scheme == 0x0806 || scheme == 0x080b then Rsa.verifyPss n e .sha512 content sig
    else false
  | .ed25519 pk =>
    if scheme == 0x0807 then sig.size == 64 && Ed25519Zip215.verifySlices pk content sig == 0
    else false
  | .unsupported => false

-- ------------------------------------------------------------------ Chain validation

/-- Checks CA constraints on `ca` when it appears with `intermCount` intermediate CAs
strictly beneath it (between the leaf and `ca`). Returns `none` if valid, else error message. -/
def checkCaConstraints (ca : X509Cert) (intermCount : Nat) (isRoot : Bool) (nowSec : UInt64) : Option String :=
  if nowSec > 0 && nowSec < ca.notBefore then
    some "CA certificate is not yet valid"
  else if nowSec > 0 && nowSec > ca.notAfter then
    some "CA certificate has expired"
  else if !isRoot && ca.hasUnknownCriticalExt then
    some "intermediate CA has unknown critical extension"
  else if !isRoot && (!ca.hasBasicConstraints || !ca.isCA) then
    some "intermediate certificate is not a CA (basicConstraints cA=false)"
  else if isRoot && ca.version >= 2 && ca.hasBasicConstraints && !ca.isCA then
    some "root certificate has basicConstraints cA=false"
  else if ca.hasKeyUsage && (ca.keyUsage &&& 0x0400) == 0 then
    some "CA certificate lacks keyCertSign keyUsage"
  else if ca.hasPathLen && intermCount > ca.pathLen then
    some "CA pathLenConstraint exceeded"
  else if ca.hasEku && !ca.ekuServerAuth then
    some "CA extendedKeyUsage does not permit serverAuth"
  else
    none

/-- Recursive DFS path builder from `cur` up to a trusted root in `roots`.
Returns `""` on success, or the best diagnostic error string if no valid chain exists. -/
private partial def buildPath (cur : X509Cert) (interms roots : Array X509Cert)
    (used : Array Bool) (intermCount depth : Nat) (nowSec : UInt64) : String := Id.run do
  let mut bestErr := ""
  -- 1. Try terminating directly at a trusted root whose subject matches cur.issuer
  for root in roots do
    if root.subjectDer == cur.issuerDer then
      match checkCaConstraints root intermCount true nowSec with
      | some e =>
        if bestErr == "" then bestErr := e
      | none =>
        if verifyCertSignature cur root.pubKey then
          return ""
        else
          if bestErr == "" then bestErr := "certificate signature verification failed"
  -- 2. Otherwise walk through an unused intermediate CA (up to max depth 10)
  if depth < 10 then
    for idx in [0:interms.size] do
      if !used[idx]! then
        let cand := interms[idx]!
        if cand.subjectDer == cur.issuerDer && cand.raw != cur.raw then
          match checkCaConstraints cand intermCount false nowSec with
          | some e =>
            if bestErr == "" then bestErr := e
          | none =>
            if verifyCertSignature cur cand.pubKey then
              let subErr := buildPath cand interms roots (used.set! idx true)
                (intermCount + 1) (depth + 1) nowSec
              if subErr == "" then
                return ""
              if bestErr == "" then bestErr := subErr
            else
              if bestErr == "" then bestErr := "certificate signature verification failed"
  if bestErr != "" then
    return bestErr
  if cur.issuerDer == cur.subjectDer && depth == 0 then
    return "self-signed certificate is not in trust store"
  return "untrusted certificate: issuer not found in trust store"

/-- Full RFC 5280 / RFC 6125 certificate chain verification:
- Parses leaf and intermediate DER certificates.
- Verifies leaf validity window (`notBefore <= nowSec <= notAfter`, when `nowSec > 0`),
  hostname match (SAN dNSName/iPAddress or CN fallback), EKU, and KeyUsage.
- Walks leaf -> intermediates -> trusted root in `roots`, enforcing validity window,
  `BasicConstraints` (`cA == true`, `pathLenConstraint`), `KeyUsage` (`keyCertSign`),
  and cryptographic signatures on every link.
Returns `.ok leafCert` or `.error reason`. -/
def verifyChain (certs : Array ByteArray) (roots : Array X509Cert)
    (hostname : String) (nowSec : UInt64) : VerifyResult := Id.run do
  if certs.size == 0 then
    return .error "empty certificate chain"
  let mut leaf : X509Cert := default
  match parseCert certs[0]! with
  | .error e => return .error s!"malformed leaf certificate: {e}"
  | .ok c => leaf := c
  if leaf.hasUnknownCriticalExt then
    return .error "leaf certificate has unknown critical extension"
  if nowSec > 0 then
    if nowSec < leaf.notBefore then
      return .error "certificate is not yet valid"
    if nowSec > leaf.notAfter then
      return .error "certificate has expired"
  if leaf.hasEku && !leaf.ekuServerAuth then
    return .error "certificate extendedKeyUsage does not permit serverAuth"
  if leaf.hasKeyUsage && (leaf.keyUsage &&& 0x8000) == 0 then
    return .error "leaf certificate lacks digitalSignature keyUsage"
  if hostname.length > 0 && !matchesHostname leaf hostname then
    return .error s!"hostname mismatch: certificate does not match {hostname}"
  -- Check if leaf itself is directly pinned as a trusted cert in `roots`
  for root in roots do
    if root.raw == leaf.raw then
      return .ok leaf
  -- Parse candidate intermediates
  let mut interms : Array X509Cert := Array.emptyWithCapacity (certs.size - 1)
  for i in [1:certs.size] do
    match parseCert certs[i]! with
    | .ok c => interms := interms.push c
    | .error e => return .error s!"malformed intermediate certificate {i}: {e}"
  let used : Array Bool := Array.replicate interms.size false
  let err := buildPath leaf interms roots used 0 0 nowSec
  if err == "" then
    return .ok leaf
  return .error err

end X509
