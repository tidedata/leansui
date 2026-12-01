import Fast
import Encoding.Bcs
import Crypto.Sha256
import Crypto.Hmac
import Crypto.X25519
import Crypto.AesGcm
import Crypto.ChaChaPoly
import Crypto.Ed25519
import Crypto.Ed25519Zip215
import Net.QuicX509

/-!
# QUIC v1 Client (RFC 9000, RFC 9001, RFC 9002)

Sans-I/O QUIC v1 client connection with:
- QUIC variable-length integer encoding/decoding
- Initial salt & packet key derivation (`quic key`, `quic iv`, `quic hp`, `quic ku`)
- AES-128-GCM and ChaCha20-Poly1305 packet protection + AES-ECB / ChaCha20 header protection
- Packet number encoding & RFC 9000 Appendix A.3 reconstruction
- Retry integrity tag validation (RFC 9001 §5.8)
- TLS 1.3 client over QUIC CRYPTO frames with QUIC transport parameters (`0x0039`), optional ALPN,
  and mutual Ed25519 X.509 Certificate + CertificateVerify authentication
- Full QUIC frame processing (PADDING, PING, ACK, RESET_STREAM, STOP_SENDING, CRYPTO, NEW_TOKEN,
  STREAM, MAX_DATA, MAX_STREAM_DATA, MAX_STREAMS, BLOCKED frames, NEW_CONNECTION_ID,
  RETIRE_CONNECTION_ID, PATH_CHALLENGE/PATH_RESPONSE, CONNECTION_CLOSE, HANDSHAKE_DONE)
- Out-of-order CRYPTO & STREAM reassembly, flow control window updates, loss recovery & PTO probes,
  and bidirectional/unidirectional stream management.

Modeled on `zui/src/net/{qcrypto,tls13,buf,conn}.zig`. All times are monotonic microseconds.
-/

namespace Quic

-- ------------------------------------------------------------------ constants

def maxDatagram : Nat := 1200
def cidLen : Nat := 8
def ackDelayUs : UInt64 := 2000
def maxCryptoBuffer : Nat := 1048576
def maxRetryLen : Nat := 1500

def suiteAes128Gcm : Nat := 0x1301
def suiteChaCha : Nat := 0x1303
def groupX25519 : Nat := 0x001D
def sigEd25519 : Nat := 0x0807

def spaceInitial : Nat := 0
def spaceHandshake : Nat := 1
def spaceApp : Nat := 2

def connHandshaking : Nat := 0
def connEstablished : Nat := 1
def connClosing : Nat := 2
def connDraining : Nat := 3
def connClosed : Nat := 4

def msUs : UInt64 := 1000

-- ------------------------------------------------------------------ byte helpers

def pushBe16 (b : ByteArray) (v : Nat) : ByteArray :=
  (b.push ((v >>> 8) &&& 0xFF).toUInt8).push (v &&& 0xFF).toUInt8

def pushBe24 (b : ByteArray) (v : Nat) : ByteArray :=
  pushBe16 (b.push ((v >>> 16) &&& 0xFF).toUInt8) v

def pushBe32 (b : ByteArray) (v : UInt64) : ByteArray :=
  (((b.push ((v >>> 24) &&& 0xFF).toUInt8).push ((v >>> 16) &&& 0xFF).toUInt8).push
    ((v >>> 8) &&& 0xFF).toUInt8).push (v &&& 0xFF).toUInt8

def pushBe64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushBe32 (pushBe32 b (v >>> 32)) v

@[inline] def be16 (b : ByteArray) (o : Nat) : Nat :=
  if o + 2 <= b.size then (b[o]!.toNat <<< 8) ||| b[o + 1]!.toNat else 0

@[inline] def be24 (b : ByteArray) (o : Nat) : Nat :=
  if o + 3 <= b.size then (b[o]!.toNat <<< 16) ||| (b[o + 1]!.toNat <<< 8) ||| b[o + 2]!.toNat else 0

@[inline] def be32 (b : ByteArray) (o : Nat) : UInt64 :=
  if o + 4 <= b.size then
    (b[o]!.toUInt64 <<< 24) ||| (b[o + 1]!.toUInt64 <<< 16) |||
    (b[o + 2]!.toUInt64 <<< 8) ||| b[o + 3]!.toUInt64
  else 0

def ctEq (a b : ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  let mut acc : UInt8 := 0
  for i in [0:a.size] do
    acc := acc ||| (a[i]! ^^^ b[i]!)
  return acc == 0

def zeros32 : ByteArray := Fast.pushZeros (ByteArray.emptyWithCapacity 32) 32

def emptySha256 : ByteArray := Sha256.hash ByteArray.empty

-- ------------------------------------------------------------------ QUIC varints (RFC 9000 §16)

def varintLen (v : UInt64) : Nat :=
  if v < 64 then 1
  else if v < 16384 then 2
  else if v < 1073741824 then 4
  else 8

def pushVarint (out : ByteArray) (v : UInt64) : ByteArray :=
  if v < 64 then
    out.push v.toUInt8
  else if v < 16384 then
    pushBe16 out (v.toNat ||| 0x4000)
  else if v < 1073741824 then
    pushBe32 out (v ||| 0x80000000)
  else
    pushBe64 out (v ||| 0xC000000000000000)

structure VarintRes where
  ok : Bool
  val : UInt64
  nextPos : Nat
  deriving Inhabited

def readVarint (b : ByteArray) (pos : Nat) : VarintRes := Id.run do
  if pos >= b.size then
    return ⟨false, 0, pos⟩
  let first := b[pos]!
  let n : Nat := 1 <<< (first >>> 6).toNat
  if b.size - pos < n then
    return ⟨false, 0, pos⟩
  let mut v : UInt64 := (first &&& 0x3F).toUInt64
  for i in [1:n] do
    v := (v <<< 8) ||| b[pos + i]!.toUInt64
  return ⟨true, v, pos + n⟩

-- ------------------------------------------------------------------ QUIC packet crypto (RFC 9001)

/-- QUIC v1 Initial salt (RFC 9001 §5.2). -/
def initialSaltV1 : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 20
  b := b.push 0x38; b := b.push 0x76; b := b.push 0x2C; b := b.push 0xF7
  b := b.push 0xF5; b := b.push 0x59; b := b.push 0x34; b := b.push 0xB3
  b := b.push 0x4D; b := b.push 0x17; b := b.push 0x9A; b := b.push 0xE6
  b := b.push 0xA4; b := b.push 0xC8; b := b.push 0x0C; b := b.push 0xAD
  b := b.push 0xCC; b := b.push 0xBB; b := b.push 0x7F; b := b.push 0x0A
  return b

/-- Retry integrity tag key & nonce (RFC 9001 §5.8). -/
def retryKeyV1 : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 16
  b := b.push 0xBE; b := b.push 0x0C; b := b.push 0x69; b := b.push 0x0B
  b := b.push 0x9F; b := b.push 0x66; b := b.push 0x57; b := b.push 0x5A
  b := b.push 0x1D; b := b.push 0x76; b := b.push 0x6B; b := b.push 0x54
  b := b.push 0xE3; b := b.push 0x68; b := b.push 0xC8; b := b.push 0x4E
  return b

def retryNonceV1 : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 12
  b := b.push 0x46; b := b.push 0x15; b := b.push 0x99; b := b.push 0xD3
  b := b.push 0x5D; b := b.push 0x63; b := b.push 0x2B; b := b.push 0xF2
  b := b.push 0x23; b := b.push 0x98; b := b.push 0x25; b := b.push 0xBB
  return b

structure PacketKeys where
  valid : Bool
  suite : Nat
  secret : ByteArray
  key : ByteArray
  iv : ByteArray
  hp : ByteArray
  aes : AesGcm.Key
  hpRk : Array UInt32
  hpChaCha : Array UInt32

def emptyAesKey : AesGcm.Key := ⟨#[], #[], #[]⟩

def PacketKeys.none : PacketKeys :=
  ⟨false, 0, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, emptyAesKey, #[], #[]⟩

def PacketKeys.fromSecret (suite : Nat) (secret : ByteArray) : PacketKeys :=
  let isChaCha := suite == suiteChaCha
  let keyLen := if isChaCha then 32 else 16
  let key := Hkdf.expandLabel secret "quic key" ByteArray.empty keyLen
  let iv := Hkdf.expandLabel secret "quic iv" ByteArray.empty 12
  let hp := Hkdf.expandLabel secret "quic hp" ByteArray.empty keyLen
  let aes := if isChaCha then emptyAesKey else AesGcm.Key.init key
  let hpRk := if isChaCha then #[] else AesGcm.expandKey hp
  let hpChaCha := if isChaCha then ChaChaPoly.keyWords hp else #[]
  ⟨true, suite, secret, key, iv, hp, aes, hpRk, hpChaCha⟩

/-- Next 1-RTT key generation (RFC 9001 §6): new secret, key, iv; `hp` stays unchanged. -/
def PacketKeys.nextGeneration (k : PacketKeys) : PacketKeys :=
  let s := Hkdf.expandLabel k.secret "quic ku" ByteArray.empty 32
  let n := PacketKeys.fromSecret k.suite s
  { n with hp := k.hp, hpRk := k.hpRk, hpChaCha := k.hpChaCha }

/-- Derives `(clientInitialKeys, serverInitialKeys)` from the client's initial DCID (RFC 9001 §5.2). -/
def initialKeys (dcid : ByteArray) : PacketKeys × PacketKeys :=
  let initial := Hkdf.extract initialSaltV1 dcid
  let c := Hkdf.expandLabel initial "client in" ByteArray.empty 32
  let s := Hkdf.expandLabel initial "server in" ByteArray.empty 32
  (PacketKeys.fromSecret suiteAes128Gcm c, PacketKeys.fromSecret suiteAes128Gcm s)

/-- Per-packet AEAD nonce: `iv` XORed with big-endian `pn` in the last 8 bytes. -/
def makeNonce (iv : ByteArray) (pn : UInt64) : ByteArray := Id.run do
  let mut n := iv
  for i in [0:8] do
    let sh := (8 * (7 - i)).toUInt64
    n := n.set! (4 + i) (n[4 + i]! ^^^ (pn >>> sh).toUInt8)
  return n

/-- Header protection 5-byte mask (RFC 9001 §5.4.3 AES-ECB, §5.4.4 ChaCha20). -/
def hpMask (k : PacketKeys) (sample : ByteArray) : ByteArray :=
  if k.suite == suiteChaCha then
    let ctr := (Fast.le32 sample 0).toUInt32
    let nonce := sample.extract 4 16
    (ChaChaPoly.blockBytes k.hpChaCha ctr nonce).extract 0 5
  else
    let blk := AesGcm.blockBytes (AesGcm.encryptBlock k.hpRk (AesGcm.blockOf sample 0))
    blk.extract 0 5

/-- AEAD encrypt of `payload` with `aad = hdr`. Returns `ciphertext ++ 16-byte tag`. -/
def aeadSeal (k : PacketKeys) (pn : UInt64) (hdr payload : ByteArray) : ByteArray :=
  let nonce := makeNonce k.iv pn
  if k.suite == suiteChaCha then
    ChaChaPoly.encrypt k.key nonce hdr payload
  else
    AesGcm.encrypt k.aes nonce hdr payload

/-- AEAD decrypt of `ctWithTag` with `aad = hdr`. -/
def aeadOpen (k : PacketKeys) (pn : UInt64) (hdr ctWithTag : ByteArray) : Option ByteArray :=
  let nonce := makeNonce k.iv pn
  if k.suite == suiteChaCha then
    ChaChaPoly.decrypt k.key nonce hdr ctWithTag
  else
    AesGcm.decrypt k.aes nonce hdr ctWithTag

/-- Applies packet protection + header protection to an unprotected header `hdr` (ending in
`pnLen` packet-number bytes at `pnOff`) and `payload`. Returns the full protected QUIC packet. -/
def protectPacket (k : PacketKeys) (pn : UInt64) (hdr payload : ByteArray) (pnOff pnLen : Nat) : ByteArray := Id.run do
  let ct := aeadSeal k pn hdr payload
  let mut pkt := ByteArray.emptyWithCapacity (hdr.size + ct.size)
  pkt := hdr.copySlice 0 pkt 0 hdr.size
  pkt := ct.copySlice 0 pkt hdr.size ct.size
  let sample := pkt.extract (pnOff + 4) (pnOff + 20)
  let mask := hpMask k sample
  let b0 := pkt[0]!
  let firstMask : UInt8 := if (b0 &&& 0x80) != 0 then 0x0F else 0x1F
  pkt := pkt.set! 0 (b0 ^^^ (mask[0]! &&& firstMask))
  for i in [0:pnLen] do
    pkt := pkt.set! (pnOff + i) (pkt[pnOff + i]! ^^^ mask[1 + i]!)
  return pkt

/-- Reconstructs a full packet number from a truncated packet number (RFC 9000 Appendix A.3). -/
def expandPn (hasLargest : Bool) (largest truncated : UInt64) (nbits : Nat) : UInt64 :=
  let expected : UInt64 := if hasLargest then largest + 1 else 0
  let win : UInt64 := (1 : UInt64) <<< nbits.toUInt64
  let hwin : UInt64 := win >>> 1
  let mask : UInt64 := win - 1
  let cand : UInt64 := (expected &&& (0xFFFFFFFFFFFFFFFF ^^^ mask)) ||| truncated
  let maxPn : UInt64 := (1 : UInt64) <<< 62
  if cand + hwin <= expected && cand < maxPn - win then cand + win
  else if cand > expected + hwin && cand >= win then cand - win
  else cand

/-- Retry integrity tag (RFC 9001 §5.8): 16-byte AES-128-GCM tag over Retry pseudo-packet. -/
def retryTag (odcid retryWithoutTag : ByteArray) : ByteArray := Id.run do
  let mut aad := ByteArray.emptyWithCapacity (1 + odcid.size + retryWithoutTag.size)
  aad := aad.push odcid.size.toUInt8
  aad := odcid.copySlice 0 aad aad.size odcid.size
  aad := retryWithoutTag.copySlice 0 aad aad.size retryWithoutTag.size
  let k := AesGcm.Key.init retryKeyV1
  return AesGcm.encrypt k retryNonceV1 aad ByteArray.empty

-- ------------------------------------------------------------------ PnSet & RecvBuf (buf.zig)

structure Range where
  start : UInt64
  end_ : UInt64
  deriving Inhabited

/-- Received packet numbers as disjoint ranges, newest first (capped at 48 ranges). -/
structure PnSet where
  ranges : Array Range
  deriving Inhabited

def PnSet.empty : PnSet := ⟨#[]⟩

def PnSet.hasAny (s : PnSet) : Bool := s.ranges.size > 0

def PnSet.largest (s : PnSet) : UInt64 :=
  if s.ranges.size == 0 then 0 else s.ranges[0]!.end_ - 1

def PnSet.contains (s : PnSet) (pn : UInt64) : Bool := Id.run do
  for i in [0:s.ranges.size] do
    let r := s.ranges[i]!
    if pn >= r.start && pn < r.end_ then
      return true
  return false

def PnSet.insert (s : PnSet) (pn : UInt64) : PnSet := Id.run do
  let mut rs := s.ranges
  let mut i : Nat := 0
  while i < rs.size do
    let r := rs[i]!
    if pn >= r.start && pn < r.end_ then
      return ⟨rs⟩
    if pn == r.end_ then
      let newEnd := r.end_ + 1
      if i > 0 && rs[i - 1]!.start == newEnd then
        rs := rs.set! (i - 1) ⟨r.start, rs[i - 1]!.end_⟩
        -- remove i
        let mut out : Array Range := Array.emptyWithCapacity (rs.size - 1)
        for k in [0:rs.size] do
          if k != i then out := out.push rs[k]!
        return ⟨out⟩
      else
        rs := rs.set! i ⟨r.start, newEnd⟩
        return ⟨rs⟩
    if pn + 1 == r.start then
      let newStart := pn
      if i + 1 < rs.size && rs[i + 1]!.end_ == newStart then
        rs := rs.set! (i + 1) ⟨rs[i + 1]!.start, r.end_⟩
        let mut out : Array Range := Array.emptyWithCapacity (rs.size - 1)
        for k in [0:rs.size] do
          if k != i then out := out.push rs[k]!
        return ⟨out⟩
      else
        rs := rs.set! i ⟨newStart, r.end_⟩
        return ⟨rs⟩
    if pn > r.end_ then
      break
    i := i + 1
  -- insert single [pn, pn+1) at index i, cap at 48
  let keep := if rs.size >= 48 then 47 else rs.size
  let insIdx := if i > keep then keep else i
  let mut out : Array Range := Array.emptyWithCapacity (keep + 1)
  for k in [0:insIdx] do
    out := out.push rs[k]!
  out := out.push ⟨pn, pn + 1⟩
  for k in [insIdx:keep] do
    out := out.push rs[k]!
  return ⟨out⟩

/-- Out-of-order byte stream reassembly buffer (CRYPTO or STREAM data). -/
structure RecvBuf where
  data : ByteArray
  base : UInt64
  ranges : Array Range
  hasFin : Bool
  finAt : UInt64
  deriving Inhabited

def RecvBuf.empty : RecvBuf := ⟨ByteArray.empty, 0, #[], false, 0⟩

def RecvBuf.highest (b : RecvBuf) : UInt64 :=
  if b.ranges.size == 0 then b.base else b.ranges[b.ranges.size - 1]!.end_

def RecvBuf.addRange (b : RecvBuf) (start stop : UInt64) : RecvBuf := Id.run do
  let mut s := start
  let mut e := stop
  let mut out : Array Range := Array.emptyWithCapacity (b.ranges.size + 1)
  let mut inserted := false
  for i in [0:b.ranges.size] do
    let r := b.ranges[i]!
    if r.end_ < s then
      out := out.push r
    else if r.start > e then
      if !inserted then
        out := out.push ⟨s, e⟩
        inserted := true
      out := out.push r
    else
      if r.start < s then s := r.start
      if r.end_ > e then e := r.end_
  if !inserted then
    out := out.push ⟨s, e⟩
  return { b with ranges := out }

def RecvBuf.insert (b : RecvBuf) (off : UInt64) (bytes : ByteArray) : RecvBuf := Id.run do
  if bytes.size == 0 then
    return b
  let stop := off + bytes.size.toUInt64
  if stop <= b.base then
    return b
  let mut o := off
  let mut srcOff : Nat := 0
  if o < b.base then
    srcOff := (b.base - o).toNat
    o := b.base
  let copyLen := bytes.size - srcOff
  let relStart := (o - b.base).toNat
  let relEnd := (stop - b.base).toNat
  let mut d := b.data
  if d.size < relEnd then
    d := Fast.pushZeros d (relEnd - d.size)
  d := bytes.copySlice srcOff d relStart copyLen
  let b1 := { b with data := d }
  return b1.addRange o stop

def RecvBuf.contiguousLen (b : RecvBuf) : Nat :=
  if b.ranges.size == 0 then 0
  else
    let r := b.ranges[0]!
    if r.start > b.base then 0 else (r.end_ - b.base).toNat

def RecvBuf.contiguous (b : RecvBuf) : ByteArray :=
  let n := b.contiguousLen
  if n == 0 then ByteArray.empty else b.data.extract 0 n

def RecvBuf.complete (b : RecvBuf) : Bool :=
  b.hasFin && (b.base + b.contiguousLen.toUInt64 >= b.finAt)

def RecvBuf.consume (b : RecvBuf) (n : Nat) : RecvBuf := Id.run do
  if n == 0 then return b
  let newData := b.data.extract n b.data.size
  let newBase := b.base + n.toUInt64
  let mut newRanges : Array Range := Array.emptyWithCapacity b.ranges.size
  for i in [0:b.ranges.size] do
    let r := b.ranges[i]!
    if r.end_ > newBase then
      let s := if r.start < newBase then newBase else r.start
      newRanges := newRanges.push ⟨s, r.end_⟩
  return { b with data := newData, base := newBase, ranges := newRanges }

-- ------------------------------------------------------------------ TLS 1.3 over QUIC CRYPTO

def tlsWaitSh : Nat := 0
def tlsWaitEe : Nat := 1
def tlsWaitCertOrReq : Nat := 2
def tlsWaitCert : Nat := 3
def tlsWaitCertVerify : Nat := 4
def tlsWaitFinished : Nat := 5
def tlsConnected : Nat := 6
def tlsFailed : Nat := 7

def hrrRandom : ByteArray := Sha256.hash "HelloRetryRequest".toUTF8

structure TlsConfig where
  serverName : String
  alpn : String
  localTp : ByteArray
  identitySeed : ByteArray
  identityPub : ByteArray
  certDer : ByteArray
  hasExpectedPeer : Bool
  expectedPeer : ByteArray
  nowUnix : UInt64
  random : ByteArray
  x25519Secret : ByteArray
  deriving Inhabited

structure QuicTls where
  cfg : TlsConfig
  state : Nat
  err : String
  suite : Nat
  xPub : ByteArray
  transcript : ByteArray
  in0 : ByteArray
  in1 : ByteArray
  in2 : ByteArray
  out0 : ByteArray
  out1 : ByteArray
  out2 : ByteArray
  hsSecret : ByteArray
  masterSecret : ByteArray
  hasCHs : Bool
  cHs : ByteArray
  sHs : ByteArray
  hasCAp : Bool
  cAp : ByteArray
  sAp : ByteArray
  certReqCtx : ByteArray
  clientAuth : Bool
  hasPeerId : Bool
  peerId : ByteArray
  peerTp : ByteArray
  complete : Bool
  deriving Inhabited

def QuicTls.fail (t : QuicTls) (why : String) : QuicTls :=
  { t with state := tlsFailed, err := why }

def QuicTls.ext (b : ByteArray) (typ : Nat) (body : ByteArray) : ByteArray :=
  pushBe16 (pushBe16 b typ) body.size ++ body

def QuicTls.buildClientHello (cfg : TlsConfig) (xPub : ByteArray) : ByteArray := Id.run do
  let mut e := ByteArray.emptyWithCapacity 256
  -- server_name (0x0000)
  let sn := cfg.serverName.toUTF8
  if sn.size > 0 then
    let mut sni := ByteArray.emptyWithCapacity (5 + sn.size)
    sni := pushBe16 sni (sn.size + 3)
    sni := sni.push 0
    sni := pushBe16 sni sn.size
    sni := sni ++ sn
    e := QuicTls.ext e 0x0000 sni
  -- optional ALPN (0x0010)
  let alpnBytes := cfg.alpn.toUTF8
  if alpnBytes.size > 0 then
    let mut alpn := ByteArray.emptyWithCapacity (3 + alpnBytes.size)
    alpn := pushBe16 alpn (alpnBytes.size + 1)
    alpn := alpn.push alpnBytes.size.toUInt8
    alpn := alpn ++ alpnBytes
    e := QuicTls.ext e 0x0010 alpn
  -- supported_groups: x25519 (0x000a)
  let mut sg := ByteArray.emptyWithCapacity 4
  sg := pushBe16 (pushBe16 sg 2) groupX25519
  e := QuicTls.ext e 0x000A sg
  -- signature_algorithms: ed25519 (0x000d)
  let mut sa := ByteArray.emptyWithCapacity 4
  sa := pushBe16 (pushBe16 sa 2) sigEd25519
  e := QuicTls.ext e 0x000D sa
  -- key_share: x25519 (0x0033)
  let mut ks := ByteArray.emptyWithCapacity (6 + xPub.size)
  ks := pushBe16 (pushBe16 (pushBe16 ks (xPub.size + 4)) groupX25519) xPub.size
  ks := ks ++ xPub
  e := QuicTls.ext e 0x0033 ks
  -- supported_versions: TLS 1.3 (0x002b)
  let mut sv := ByteArray.emptyWithCapacity 3
  sv := pushBe16 (sv.push 2) 0x0304
  e := QuicTls.ext e 0x002B sv
  -- quic_transport_parameters (0x0039)
  e := QuicTls.ext e 0x0039 cfg.localTp

  let mut body := ByteArray.emptyWithCapacity (64 + e.size)
  body := pushBe16 body 0x0303
  body := body ++ cfg.random
  body := body.push 0 -- empty legacy_session_id for QUIC
  -- cipher suites: AES-128-GCM, ChaCha20-Poly1305
  body := pushBe16 (pushBe16 (pushBe16 body 4) suiteAes128Gcm) suiteChaCha
  body := (body.push 1).push 0 -- compression methods: null
  body := pushBe16 body e.size
  body := body ++ e
  return pushBe24 ((ByteArray.emptyWithCapacity 4).push 1) body.size ++ body

def QuicTls.init (cfg : TlsConfig) : QuicTls :=
  let xPub := X25519.publicKey cfg.x25519Secret
  let ch := QuicTls.buildClientHello cfg xPub
  { cfg := cfg, state := tlsWaitSh, err := "", suite := suiteAes128Gcm, xPub := xPub,
    transcript := ch, in0 := ByteArray.empty, in1 := ByteArray.empty, in2 := ByteArray.empty,
    out0 := ch, out1 := ByteArray.empty, out2 := ByteArray.empty,
    hsSecret := ByteArray.empty, masterSecret := ByteArray.empty,
    hasCHs := false, cHs := ByteArray.empty, sHs := ByteArray.empty,
    hasCAp := false, cAp := ByteArray.empty, sAp := ByteArray.empty,
    certReqCtx := ByteArray.empty, clientAuth := false,
    hasPeerId := false, peerId := ByteArray.empty, peerTp := ByteArray.empty, complete := false }

def QuicTls.onServerHello (t : QuicTls) (msg : ByteArray) : QuicTls := Id.run do
  if msg.size < 4 + 38 then
    return t.fail "ServerHello too short"
  let random := msg.extract 6 38
  if ctEq random hrrRandom then
    return t.fail "HelloRetryRequest unsupported"
  let sidLen := msg[38]!.toNat
  let mut p := 39 + sidLen
  if p + 5 > msg.size then
    return t.fail "ServerHello truncated"
  let suite := be16 msg p
  if suite != suiteAes128Gcm && suite != suiteChaCha then
    return t.fail "ServerHello: unsupported cipher suite"
  let comp := msg[p + 2]!
  if comp != 0 then
    return t.fail "ServerHello: non-zero compression"
  let extLen := be16 msg (p + 3)
  p := p + 5
  if p + extLen != msg.size then
    return t.fail "ServerHello: bad extensions length"
  let mut gotVersion := false
  let mut serverPub := ByteArray.empty
  while p < msg.size do
    if msg.size - p < 4 then
      return t.fail "ServerHello: truncated extension"
    let et := be16 msg p
    let el := be16 msg (p + 2)
    p := p + 4
    if msg.size - p < el then
      return t.fail "ServerHello: truncated extension body"
    if et == 0x002B then
      if el != 2 || be16 msg p != 0x0304 then
        return t.fail "ServerHello: bad supported_versions"
      gotVersion := true
    else if et == 0x0033 then
      if el != 36 || be16 msg p != groupX25519 || be16 msg (p + 2) != 32 then
        return t.fail "ServerHello: bad key_share"
      serverPub := msg.extract (p + 4) (p + 36)
    p := p + el
  if !gotVersion || serverPub.size != 32 then
    return t.fail "ServerHello: missing version or key_share"
  let shared := X25519.x25519 t.cfg.x25519Secret serverPub
  if X25519.isZero shared then
    return t.fail "ServerHello: small-order key share"
  let tr := t.transcript ++ msg
  let th := Sha256.hash tr
  let early := Hkdf.extract zeros32 zeros32
  let hs := Hkdf.extract (Hkdf.deriveSecret early "derived" emptySha256) shared
  let cHs := Hkdf.deriveSecret hs "c hs traffic" th
  let sHs := Hkdf.deriveSecret hs "s hs traffic" th
  let master := Hkdf.extract (Hkdf.deriveSecret hs "derived" emptySha256) zeros32
  return { t with state := tlsWaitEe, suite := suite, transcript := tr, hsSecret := hs,
                  masterSecret := master, hasCHs := true, cHs := cHs, sHs := sHs }

def QuicTls.onEncryptedExtensions (t : QuicTls) (msg : ByteArray) : QuicTls := Id.run do
  if msg.size < 6 then
    return t.fail "EncryptedExtensions too short"
  let tl := be16 msg 4
  if 6 + tl != msg.size then
    return t.fail "EncryptedExtensions bad length"
  let mut p := 6
  let mut gotTp := false
  let mut peerTp := ByteArray.empty
  while p < msg.size do
    if msg.size - p < 4 then
      return t.fail "EncryptedExtensions truncated"
    let et := be16 msg p
    let el := be16 msg (p + 2)
    p := p + 4
    if msg.size - p < el then
      return t.fail "EncryptedExtensions truncated body"
    if et == 0x0039 then
      peerTp := msg.extract p (p + el)
      gotTp := true
    p := p + el
  if !gotTp then
    return t.fail "missing QUIC transport parameters"
  return { t with state := tlsWaitCertOrReq, transcript := t.transcript ++ msg, peerTp := peerTp }

def QuicTls.onCertificate (t : QuicTls) (msg : ByteArray) : QuicTls := Id.run do
  if msg.size < 8 then
    return t.fail "Certificate too short"
  let ctxLen := msg[4]!.toNat
  if ctxLen != 0 then
    return t.fail "server Certificate has non-empty context"
  let listLen := be24 msg 5
  if 8 + listLen != msg.size || listLen < 3 then
    return t.fail "Certificate bad list length"
  let certLen := be24 msg 8
  if 11 + certLen > msg.size then
    return t.fail "Certificate truncated"
  let der := msg.extract 11 (11 + certLen)
  let res := QuicX509.verifyPeerCert der t.cfg.serverName true t.cfg.nowUnix
  if res.err != "" then
    return t.fail ("bad server certificate: " ++ res.err)
  if t.cfg.hasExpectedPeer && !(ctEq t.cfg.expectedPeer res.publicKey) then
    return t.fail "peer id mismatch"
  return { t with state := tlsWaitCertVerify, transcript := t.transcript ++ msg,
                  hasPeerId := true, peerId := res.publicKey }

def certVerifyPayload (label : String) (th : ByteArray) : ByteArray := Id.run do
  let mut m := ByteArray.emptyWithCapacity 130
  for _ in [0:64] do
    m := m.push 0x20
  m := m ++ label.toUTF8
  m := m.push 0
  return m ++ th

def QuicTls.onCertificateVerify (t : QuicTls) (msg : ByteArray) : QuicTls :=
  if msg.size < 8 then t.fail "CertificateVerify too short"
  else
    let scheme := be16 msg 4
    let sigLen := be16 msg 6
    if scheme != sigEd25519 || sigLen != 64 || msg.size != 72 then
      t.fail "CertificateVerify: bad scheme or length"
    else
      let th := Sha256.hash t.transcript
      let signed := certVerifyPayload "TLS 1.3, server CertificateVerify" th
      let sig := msg.extract 8 72
      if Ed25519Zip215.verifySlices t.peerId signed sig != 0 then
        t.fail "CertificateVerify: signature invalid"
      else
        { t with state := tlsWaitFinished, transcript := t.transcript ++ msg }

def QuicTls.onServerFinished (t : QuicTls) (msg : ByteArray) : QuicTls := Id.run do
  if msg.size != 36 then
    return t.fail "Finished bad length"
  let th := Sha256.hash t.transcript
  let fk := Hkdf.expandLabel t.sHs "finished" ByteArray.empty 32
  let want := Hmac.sha256 fk th
  if !(ctEq want (msg.extract 4 36)) then
    return t.fail "server Finished verification failed"
  let mut tr := t.transcript ++ msg
  let thServer := Sha256.hash tr
  let cAp := Hkdf.deriveSecret t.masterSecret "c ap traffic" thServer
  let sAp := Hkdf.deriveSecret t.masterSecret "s ap traffic" thServer
  let mut out1 := t.out1
  if t.clientAuth then
    -- Client Certificate
    let certDer := t.cfg.certDer
    let listLen := 3 + certDer.size + 2
    let mut certBody := ByteArray.emptyWithCapacity (1 + t.certReqCtx.size + 3 + listLen)
    certBody := certBody.push t.certReqCtx.size.toUInt8
    certBody := certBody ++ t.certReqCtx
    certBody := pushBe24 certBody listLen
    certBody := pushBe24 certBody certDer.size
    certBody := certBody ++ certDer
    certBody := pushBe16 certBody 0 -- empty certificate extensions
    let certMsg := pushBe24 ((ByteArray.emptyWithCapacity 4).push 11) certBody.size ++ certBody
    tr := tr ++ certMsg
    out1 := out1 ++ certMsg
    -- Client CertificateVerify
    let thCv := Sha256.hash tr
    let signed := certVerifyPayload "TLS 1.3, client CertificateVerify" thCv
    let sig := Ed25519.sign t.cfg.identitySeed t.cfg.identityPub signed
    let mut cvBody := ByteArray.emptyWithCapacity 68
    cvBody := pushBe16 cvBody sigEd25519
    cvBody := pushBe16 cvBody 64
    cvBody := cvBody ++ sig
    let cvMsg := pushBe24 ((ByteArray.emptyWithCapacity 4).push 15) cvBody.size ++ cvBody
    tr := tr ++ cvMsg
    out1 := out1 ++ cvMsg
  -- Client Finished
  let thFin := Sha256.hash tr
  let cFk := Hkdf.expandLabel t.cHs "finished" ByteArray.empty 32
  let mac := Hmac.sha256 cFk thFin
  let finMsg := pushBe24 ((ByteArray.emptyWithCapacity 4).push 20) 32 ++ mac
  tr := tr ++ finMsg
  out1 := out1 ++ finMsg
  return { t with state := tlsConnected, transcript := tr, out1 := out1,
                  hasCAp := true, cAp := cAp, sAp := sAp, complete := true }

def QuicTls.handleMsg (t : QuicTls) (level : Nat) (msg : ByteArray) : QuicTls :=
  let mt := msg[0]!.toNat
  if t.state == tlsWaitSh then
    if level != spaceInitial || mt != 2 then t.fail "expected ServerHello"
    else t.onServerHello msg
  else if t.state == tlsWaitEe then
    if level != spaceHandshake || mt != 8 then t.fail "expected EncryptedExtensions"
    else t.onEncryptedExtensions msg
  else if t.state == tlsWaitCertOrReq then
    if level != spaceHandshake then t.fail "unexpected level"
    else if mt == 13 then
      if msg.size < 5 then t.fail "CertificateRequest too short"
      else
        let cl := msg[4]!.toNat
        if 5 + cl > msg.size then t.fail "CertificateRequest bad ctx len"
        else
          { t with state := tlsWaitCert, clientAuth := true, certReqCtx := msg.extract 5 (5 + cl),
                   transcript := t.transcript ++ msg }
    else if mt == 11 then t.onCertificate msg
    else t.fail "expected Certificate or CertificateRequest"
  else if t.state == tlsWaitCert then
    if level != spaceHandshake || mt != 11 then t.fail "expected Certificate"
    else t.onCertificate msg
  else if t.state == tlsWaitCertVerify then
    if level != spaceHandshake || mt != 15 then t.fail "expected CertificateVerify"
    else t.onCertificateVerify msg
  else if t.state == tlsWaitFinished then
    if level != spaceHandshake || mt != 20 then t.fail "expected Finished"
    else t.onServerFinished msg
  else if t.state == tlsConnected then
    if level == spaceApp && mt == 4 then t -- ignore NewSessionTicket
    else t.fail "unexpected post-handshake message"
  else t

def QuicTls.feed (t0 : QuicTls) (level : Nat) (data : ByteArray) : QuicTls := Id.run do
  let mut t := t0
  let mut buf :=
    if level == spaceInitial then t.in0 ++ data
    else if level == spaceHandshake then t.in1 ++ data
    else t.in2 ++ data
  let mut o := 0
  while t.state != tlsFailed do
    if buf.size - o < 4 then break
    let len := be24 buf (o + 1)
    if len > 1048576 then
      t := t.fail "handshake message too long"
      break
    if buf.size - o < 4 + len then break
    let msg := buf.extract o (o + 4 + len)
    o := o + 4 + len
    t := t.handleMsg level msg
  let rem := buf.extract o buf.size
  if level == spaceInitial then return { t with in0 := rem }
  else if level == spaceHandshake then return { t with in1 := rem }
  else return { t with in2 := rem }

-- ------------------------------------------------------------------ QUIC connection structures

structure Config where
  serverName : String
  alpn : String
  identitySeed : ByteArray
  hasExpectedPeer : Bool
  expectedPeer : ByteArray
  seed : ByteArray -- >= 92 random bytes (scid 8, odcid 8, tlsRandom 32, x25519 32, certSerial 20)
  nowUnix : UInt64
  maxData : UInt64
  maxStreamData : UInt64
  maxStreamsUni : UInt64
  maxStreamsBidi : UInt64
  idleTimeoutMs : UInt64
  keepAliveMs : UInt64
  deriving Inhabited

def defaultConfig (serverName : String) (identitySeed seed : ByteArray) (nowUnix : UInt64) : Config :=
  { serverName := serverName, alpn := "", identitySeed := identitySeed,
    hasExpectedPeer := false, expectedPeer := ByteArray.empty, seed := seed, nowUnix := nowUnix,
    maxData := 268435456, maxStreamData := 134217728, maxStreamsUni := 16, maxStreamsBidi := 16,
    idleTimeoutMs := 30000, keepAliveMs := 3000 }

inductive FrameRec where
  | crypto (off : UInt64) (len : Nat)
  | stream (id : UInt64) (off : UInt64) (len : Nat) (fin : Bool)
  | maxData
  | maxStreamData (id : UInt64)
  | maxStreamsUni
  | maxStreamsBidi
  deriving Inhabited

structure SentPkt where
  pn : UInt64
  time : UInt64
  size : Nat
  ackEliciting : Bool
  inFlight : Bool
  recs : Array FrameRec
  deriving Inhabited

structure SpaceState where
  send : PacketKeys
  recv : PacketKeys
  nextPn : UInt64
  recvSet : PnSet
  largestRecvTime : UInt64
  ackNeeded : Bool
  ackNow : Bool
  unackedEliciting : Nat
  hasAckDeadline : Bool
  ackDeadline : UInt64
  cryptoOut : ByteArray
  cryptoSent : UInt64
  cryptoRetx : Array Range
  cryptoIn : RecvBuf
  sent : Array SentPkt
  hasLargestAcked : Bool
  largestAcked : UInt64
  hasLossTime : Bool
  lossTime : UInt64
  timeLastAckEliciting : UInt64
  probe : Nat
  ackElicitingInFlight : Nat
  discarded : Bool

def SpaceState.empty : SpaceState :=
  { send := PacketKeys.none, recv := PacketKeys.none, nextPn := 0, recvSet := PnSet.empty,
    largestRecvTime := 0, ackNeeded := false, ackNow := false, unackedEliciting := 0,
    hasAckDeadline := false, ackDeadline := 0, cryptoOut := ByteArray.empty, cryptoSent := 0,
    cryptoRetx := #[], cryptoIn := RecvBuf.empty, sent := #[], hasLargestAcked := false,
    largestAcked := 0, hasLossTime := false, lossTime := 0, timeLastAckEliciting := 0,
    probe := 0, ackElicitingInFlight := 0, discarded := false }

structure Stream where
  id : UInt64
  sendBuf : ByteArray
  sendOff : UInt64
  finQueued : Bool
  finSent : Bool
  retx : Array Range
  peerMax : UInt64
  recv : RecvBuf
  recvLimit : UInt64
  hasReset : Bool
  resetCode : UInt64
  hasStopped : Bool
  stoppedCode : UInt64
  freed : Bool
  deriving Inhabited

def Stream.mkEmpty (id recvLimit peerMax : UInt64) : Stream :=
  { id := id, sendBuf := ByteArray.empty, sendOff := 0, finQueued := false, finSent := false,
    retx := #[], peerMax := peerMax, recv := RecvBuf.empty, recvLimit := recvLimit,
    hasReset := false, resetCode := 0, hasStopped := false, stoppedCode := 0, freed := false }

def Stream.hasPending (s : Stream) : Bool :=
  !s.freed && (s.retx.size > 0 || s.sendOff < s.sendBuf.size.toUInt64 || (s.finQueued && !s.finSent))

structure PeerParams where
  idleTimeoutMs : UInt64
  maxUdpPayload : UInt64
  maxData : UInt64
  maxStreamDataBidiLocal : UInt64
  maxStreamDataBidiRemote : UInt64
  maxStreamDataUni : UInt64
  maxStreamsBidi : UInt64
  maxStreamsUni : UInt64
  ackDelayExponent : Nat
  maxAckDelayMs : UInt64
  deriving Inhabited

def PeerParams.default : PeerParams :=
  ⟨0, 65527, 0, 0, 0, 0, 0, 0, 3, 25⟩

structure Connection where
  cfg : Config
  tls : QuicTls
  state : Nat
  closeCode : UInt64
  closeAppFlag : Bool
  closeRemote : Bool
  closeReason : String
  closePending : Bool
  closeSent : Bool
  scid : ByteArray
  dcid : ByteArray
  odcid : ByteArray
  retryToken : ByteArray
  hasRetryScid : Bool
  retryScid : ByteArray
  gotServerPacket : Bool
  sp0 : SpaceState
  sp1 : SpaceState
  sp2 : SpaceState
  appRecvPrev : PacketKeys
  hasRecvPrev : Bool
  recvPrevMaxPn : UInt64
  appRecvNext : PacketKeys
  sendPhase : Bool
  recvPhase : Bool
  handshakeConfirmed : Bool
  peer : PeerParams
  peerTpChecked : Bool
  sendMaxData : UInt64
  sentData : UInt64
  recvMaxData : UInt64
  recvData : UInt64
  recvConsumed : UInt64
  needMaxData : Bool
  needMaxStreamsUni : Bool
  needMaxStreamsBidi : Bool
  streamsUniLimit : UInt64
  streamsBidiLimit : UInt64
  streamsUniSeen : UInt64
  streamsBidiSeen : UInt64
  streams : Array Stream
  nextBidi : UInt64
  incomingUni : Array UInt64
  incomingBidi : Array UInt64
  pendingMsd : Array UInt64
  pathResponses : Array ByteArray
  rttInit : Bool
  latestRtt : UInt64
  minRtt : UInt64
  srtt : UInt64
  rttvar : UInt64
  ptoCount : Nat
  bytesInFlight : UInt64
  cwnd : UInt64
  lastRecv : UInt64
  lastSend : UInt64
  idleUs : UInt64

def Connection.getSpace (c : Connection) (sp : Nat) : SpaceState :=
  if sp == spaceInitial then c.sp0
  else if sp == spaceHandshake then c.sp1
  else c.sp2

def Connection.setSpace (c : Connection) (sp : Nat) (s : SpaceState) : Connection :=
  if sp == spaceInitial then { c with sp0 := s }
  else if sp == spaceHandshake then { c with sp1 := s }
  else { c with sp2 := s }

def Connection.findStreamIdx (c : Connection) (id : UInt64) : Option Nat := Id.run do
  for i in [0:c.streams.size] do
    if c.streams[i]!.id == id then
      return some i
  return none

def encodeParam (out : ByteArray) (id val : UInt64) : ByteArray :=
  pushVarint (pushVarint (pushVarint out id) (varintLen val).toUInt64) val

def encodeLocalParams (cfg : Config) (scid : ByteArray) : ByteArray := Id.run do
  let mut o := ByteArray.emptyWithCapacity 128
  o := encodeParam o 0x01 cfg.idleTimeoutMs
  o := encodeParam o 0x03 1500
  o := encodeParam o 0x04 cfg.maxData
  o := encodeParam o 0x05 cfg.maxStreamData
  o := encodeParam o 0x06 cfg.maxStreamData
  o := encodeParam o 0x07 cfg.maxStreamData
  o := encodeParam o 0x08 cfg.maxStreamsBidi
  o := encodeParam o 0x09 cfg.maxStreamsUni
  o := encodeParam o 0x0E 4
  o := pushVarint o 0x0F
  o := pushVarint o scid.size.toUInt64
  return o ++ scid

def Connection.startClose (c : Connection) (code : UInt64) (app : Bool) (reason : String) : Connection :=
  if c.state == connClosing || c.state == connDraining || c.state == connClosed then c
  else
    { c with state := connClosing, closeCode := code, closeAppFlag := app, closeRemote := false,
             closeReason := reason, closePending := true }

def Connection.closeApp (c : Connection) (code : UInt64) : Connection :=
  c.startClose code true ""

def Connection.isEstablished (c : Connection) : Bool := c.state == connEstablished

def Connection.isClosed (c : Connection) : Bool :=
  c.state == connClosed || c.state == connDraining || (c.state == connClosing && c.closeSent)

def Connection.checkPeerParams (c : Connection) : Connection := Id.run do
  let tp := c.tls.peerTp
  let mut p : Nat := 0
  let mut gotOdcid := false
  let mut gotIscid := false
  let mut gotRetry := false
  let mut peer := c.peer
  while p < tp.size do
    let idR := readVarint tp p
    if !idR.ok then return c.startClose 0x08 false "bad transport parameters"
    let lenR := readVarint tp idR.nextPos
    if !lenR.ok then return c.startClose 0x08 false "bad transport parameters"
    p := lenR.nextPos
    if lenR.val > (tp.size - p).toUInt64 then
      return c.startClose 0x08 false "bad transport parameters"
    let vLen := lenR.val.toNat
    let v := tp.extract p (p + vLen)
    p := p + vLen
    let id := idR.val
    if id == 0x00 then
      gotOdcid := ctEq v c.odcid
    else if id == 0x0F then
      gotIscid := ctEq v c.dcid
    else if id == 0x10 then
      gotRetry := c.hasRetryScid && ctEq v c.retryScid
    else if id <= 0x0B && id != 0x02 then
      let numR := readVarint v 0
      if !numR.ok then return c.startClose 0x08 false "bad transport parameter value"
      let num := numR.val
      if id == 0x01 then peer := { peer with idleTimeoutMs := num }
      else if id == 0x03 then
        if num < 1200 then return c.startClose 0x08 false "max_udp_payload_size"
        peer := { peer with maxUdpPayload := num }
      else if id == 0x04 then peer := { peer with maxData := num }
      else if id == 0x05 then peer := { peer with maxStreamDataBidiLocal := num }
      else if id == 0x06 then peer := { peer with maxStreamDataBidiRemote := num }
      else if id == 0x07 then peer := { peer with maxStreamDataUni := num }
      else if id == 0x08 then peer := { peer with maxStreamsBidi := num }
      else if id == 0x09 then peer := { peer with maxStreamsUni := num }
      else if id == 0x0A then
        if num > 20 then return c.startClose 0x08 false "ack_delay_exponent"
        peer := { peer with ackDelayExponent := num.toNat }
      else if id == 0x0B then
        if num >= 16384 then return c.startClose 0x08 false "max_ack_delay"
        peer := { peer with maxAckDelayMs := num }
  if !gotOdcid || !gotIscid then
    return c.startClose 0x08 false "cid transport param mismatch"
  if c.hasRetryScid && !gotRetry then
    return c.startClose 0x08 false "retry scid mismatch"
  let mut idleUs := c.idleUs
  if peer.idleTimeoutMs != 0 then
    let peerUs := peer.idleTimeoutMs * msUs
    if idleUs == 0 || peerUs < idleUs then
      idleUs := peerUs
  return { c with peer := peer, peerTpChecked := true, sendMaxData := peer.maxData, idleUs := idleUs }

def Connection.drainTls (c0 : Connection) : Connection := Id.run do
  let mut c := c0
  if c.tls.out0.size > 0 then
    c := { c with sp0 := { c.sp0 with cryptoOut := c.sp0.cryptoOut ++ c.tls.out0 },
                  tls := { c.tls with out0 := ByteArray.empty } }
  if c.tls.out1.size > 0 then
    c := { c with sp1 := { c.sp1 with cryptoOut := c.sp1.cryptoOut ++ c.tls.out1 },
                  tls := { c.tls with out1 := ByteArray.empty } }
  if c.tls.out2.size > 0 then
    c := { c with sp2 := { c.sp2 with cryptoOut := c.sp2.cryptoOut ++ c.tls.out2 },
                  tls := { c.tls with out2 := ByteArray.empty } }
  if c.tls.hasCHs && !c.sp1.send.valid then
    let ks := PacketKeys.fromSecret c.tls.suite c.tls.cHs
    let kr := PacketKeys.fromSecret c.tls.suite c.tls.sHs
    c := { c with sp1 := { c.sp1 with send := ks, recv := kr } }
  if c.tls.complete && !c.sp2.send.valid then
    let ks := PacketKeys.fromSecret c.tls.suite c.tls.cAp
    let kr := PacketKeys.fromSecret c.tls.suite c.tls.sAp
    c := { c with sp2 := { c.sp2 with send := ks, recv := kr } }
    c := c.checkPeerParams
    if c.state == connHandshaking then
      c := { c with state := connEstablished }
  return c

/-- Creates a new QUIC v1 client connection ready to emit its ClientHello Initial datagram. -/
def Connection.init (cfg : Config) (nowUs : UInt64) : Connection :=
  let scid := cfg.seed.extract 0 cidLen
  let odcid := cfg.seed.extract cidLen (2 * cidLen)
  let tlsRandom := cfg.seed.extract 16 48
  let xsec := cfg.seed.extract 48 80
  let serial := cfg.seed.extract 80 100
  let idPub := Ed25519.publicKey cfg.identitySeed
  let certDer := QuicX509.generateSelfSigned cfg.identitySeed serial cfg.serverName
  let localTp := encodeLocalParams cfg scid
  let tlsCfg : TlsConfig :=
    { serverName := cfg.serverName, alpn := cfg.alpn, localTp := localTp,
      identitySeed := cfg.identitySeed, identityPub := idPub, certDer := certDer,
      hasExpectedPeer := cfg.hasExpectedPeer, expectedPeer := cfg.expectedPeer,
      nowUnix := cfg.nowUnix, random := tlsRandom, x25519Secret := xsec }
  let tls := QuicTls.init tlsCfg
  let (ic, is_) := initialKeys odcid
  let sp0 := { SpaceState.empty with send := ic, recv := is_ }
  let c : Connection :=
    { cfg := cfg, tls := tls, state := connHandshaking, closeCode := 0, closeAppFlag := false,
      closeRemote := false, closeReason := "", closePending := false, closeSent := false,
      scid := scid, dcid := odcid, odcid := odcid, retryToken := ByteArray.empty,
      hasRetryScid := false, retryScid := ByteArray.empty, gotServerPacket := false,
      sp0 := sp0, sp1 := SpaceState.empty, sp2 := SpaceState.empty,
      appRecvPrev := PacketKeys.none, hasRecvPrev := false, recvPrevMaxPn := 0,
      appRecvNext := PacketKeys.none, sendPhase := false, recvPhase := false,
      handshakeConfirmed := false, peer := PeerParams.default, peerTpChecked := false,
      sendMaxData := 0, sentData := 0, recvMaxData := cfg.maxData, recvData := 0, recvConsumed := 0,
      needMaxData := false, needMaxStreamsUni := false, needMaxStreamsBidi := false,
      streamsUniLimit := cfg.maxStreamsUni, streamsBidiLimit := cfg.maxStreamsBidi,
      streamsUniSeen := 0, streamsBidiSeen := 0, streams := #[], nextBidi := 0,
      incomingUni := #[], incomingBidi := #[], pendingMsd := #[], pathResponses := #[],
      rttInit := false, latestRtt := 0, minRtt := 0xFFFFFFFFFFFFFFFF, srtt := 333000,
      rttvar := 166500, ptoCount := 0, bytesInFlight := 0, cwnd := 14400,
      lastRecv := nowUs, lastSend := nowUs, idleUs := cfg.idleTimeoutMs * msUs }
  c.drainTls

-- ------------------------------------------------------------------ loss recovery & discard

def Connection.discardSpace (c : Connection) (spId : Nat) : Connection := Id.run do
  let sp := c.getSpace spId
  if sp.discarded then return c
  let mut inFlight := c.bytesInFlight
  for i in [0:sp.sent.size] do
    let s := sp.sent[i]!
    if s.inFlight then
      inFlight := if inFlight >= s.size.toUInt64 then inFlight - s.size.toUInt64 else 0
  let sp' := { sp with discarded := true, sent := #[], send := PacketKeys.none, recv := PacketKeys.none,
                       hasLossTime := false, ackNeeded := false, ackNow := false, hasAckDeadline := false,
                       ackElicitingInFlight := 0, probe := 0, cryptoRetx := #[] }
  return { (c.setSpace spId sp') with bytesInFlight := inFlight, ptoCount := 0 }

def Connection.ptoDuration (c : Connection) (spId : Nat) : UInt64 :=
  let fourVar := 4 * c.rttvar
  let d0 := c.srtt + (if fourVar > msUs then fourVar else msUs)
  let d1 := if spId == spaceApp then d0 + c.peer.maxAckDelayMs * msUs else d0
  let sh := if c.ptoCount < 16 then c.ptoCount else 16
  d1 <<< sh.toUInt64

def Connection.requeueLost (c0 : Connection) (spId : Nat) (recs : Array FrameRec) : Connection := Id.run do
  let mut c := c0
  for i in [0:recs.size] do
    match recs[i]! with
    | .crypto off len =>
      let sp := c.getSpace spId
      c := c.setSpace spId { sp with cryptoRetx := sp.cryptoRetx.push ⟨off, off + len.toUInt64⟩ }
    | .stream id off len _ =>
      match c.findStreamIdx id with
      | none => pure ()
      | some idx =>
        let st := c.streams[idx]!
        if !st.freed then
          let st' := { st with retx := st.retx.push ⟨off, off + len.toUInt64⟩ }
          c := { c with streams := c.streams.set! idx st' }
    | .maxData => c := { c with needMaxData := true }
    | .maxStreamData id => c := { c with pendingMsd := c.pendingMsd.push id }
    | .maxStreamsUni => c := { c with needMaxStreamsUni := true }
    | .maxStreamsBidi => c := { c with needMaxStreamsBidi := true }
  return c

def Connection.detectLoss (c0 : Connection) (nowUs : UInt64) (spId : Nat) : Connection := Id.run do
  let mut c := c0
  let sp := c.getSpace spId
  if !sp.hasLargestAcked then return c
  let largest := sp.largestAcked
  let maxRtt := if c.latestRtt > c.srtt then c.latestRtt else c.srtt
  let lossDelay0 := maxRtt + maxRtt / 8
  let lossDelay := if lossDelay0 > msUs then lossDelay0 else msUs
  let lostTime := if nowUs >= lossDelay then nowUs - lossDelay else 0
  let mut kept : Array SentPkt := Array.emptyWithCapacity sp.sent.size
  let mut lost : Array SentPkt := #[]
  let mut hasLt := false
  let mut lt : UInt64 := 0
  let mut inFlight := c.bytesInFlight
  let mut aef := sp.ackElicitingInFlight
  for i in [0:sp.sent.size] do
    let s := sp.sent[i]!
    if s.pn > largest then
      kept := kept.push s
    else if s.time <= lostTime || largest >= s.pn + 3 then
      if s.inFlight then
        inFlight := if inFlight >= s.size.toUInt64 then inFlight - s.size.toUInt64 else 0
      if s.ackEliciting && aef > 0 then
        aef := aef - 1
      lost := lost.push s
    else
      let t := s.time + lossDelay
      if !hasLt || t < lt then
        hasLt := true
        lt := t
      kept := kept.push s
  let sp' := { sp with sent := kept, hasLossTime := hasLt, lossTime := lt, ackElicitingInFlight := aef }
  c := { (c.setSpace spId sp') with bytesInFlight := inFlight }
  if lost.size > 0 then
    let half := c.cwnd / 2
    let newCwnd := if half > 2400 then half else 2400
    c := { c with cwnd := newCwnd }
    for i in [0:lost.size] do
      c := c.requeueLost spId lost[i]!.recs
  return c

def Connection.updateRtt (c : Connection) (latestRtt ackDelayUs : UInt64) (spId : Nat) : Connection :=
  let minRtt := if latestRtt < c.minRtt then latestRtt else c.minRtt
  if !c.rttInit then
    { c with rttInit := true, latestRtt := latestRtt, minRtt := minRtt,
             srtt := latestRtt, rttvar := latestRtt / 2 }
  else
    let maxDelay := c.peer.maxAckDelayMs * msUs
    let cappedDelay := if spId == spaceApp && ackDelayUs > maxDelay then maxDelay else ackDelayUs
    let adj := if latestRtt >= minRtt + cappedDelay then latestRtt - cappedDelay else latestRtt
    let diff := if c.srtt >= adj then c.srtt - adj else adj - c.srtt
    let rttvar := (3 * c.rttvar + diff) / 4
    let srtt := (7 * c.srtt + adj) / 8
    { c with latestRtt := latestRtt, minRtt := minRtt, srtt := srtt, rttvar := rttvar }

-- ------------------------------------------------------------------ incoming frame handlers

def Connection.streamClosed (c : Connection) (id : UInt64) : Bool :=
  match c.findStreamIdx id with
  | some idx => c.streams[idx]!.freed
  | none =>
    let index := id >>> 2
    if (id &&& 1) == 1 then
      index < (if (id &&& 2) != 0 then c.streamsUniSeen else c.streamsBidiSeen)
    else
      (id &&& 2) == 0 && id < c.nextBidi

def Connection.ensureRemoteStream (c0 : Connection) (id : UInt64) : Option Nat × Connection := Id.run do
  match c0.findStreamIdx id with
  | some idx =>
    if c0.streams[idx]!.freed then return (none, c0)
    else return (some idx, c0)
  | none =>
    if (id &&& 1) == 0 then return (none, c0) -- client-initiated stream we never opened
    let uni := (id &&& 2) != 0
    let index := id >>> 2
    let seen := if uni then c0.streamsUniSeen else c0.streamsBidiSeen
    let lim := if uni then c0.streamsUniLimit else c0.streamsBidiLimit
    if index < seen || index >= lim then return (none, c0)
    let mut c := c0
    let mut cur := seen
    while cur <= index do
      let sid := (cur <<< 2) ||| (id &&& 3)
      let peerMax := if uni then 0 else c.peer.maxStreamDataBidiLocal
      let st := Stream.mkEmpty sid c.cfg.maxStreamData peerMax
      c := { c with streams := c.streams.push st }
      if uni then
        c := { c with incomingUni := c.incomingUni.push sid, streamsUniSeen := cur + 1 }
      else
        c := { c with incomingBidi := c.incomingBidi.push sid, streamsBidiSeen := cur + 1 }
      cur := cur + 1
    return (c.findStreamIdx id, c)

def Connection.onAck (c0 : Connection) (nowUs : UInt64) (spId : Nat) (pl : ByteArray) (pos0 : Nat) (hasEcn : Bool) : Nat × Connection := Id.run do
  let rLargest := readVarint pl pos0
  if !rLargest.ok then return (pl.size, c0.startClose 0x07 false "bad ack")
  let rDelay := readVarint pl rLargest.nextPos
  if !rDelay.ok then return (pl.size, c0.startClose 0x07 false "bad ack")
  let rCount := readVarint pl rDelay.nextPos
  if !rCount.ok then return (pl.size, c0.startClose 0x07 false "bad ack")
  let rFirst := readVarint pl rCount.nextPos
  if !rFirst.ok then return (pl.size, c0.startClose 0x07 false "bad ack")
  let largest := rLargest.val
  let firstRange := rFirst.val
  if firstRange > largest then return (pl.size, c0.startClose 0x07 false "bad ack range")
  if rCount.val > ((pl.size - rFirst.nextPos) / 2).toUInt64 || rCount.val > 1024 then
    return (pl.size, c0.startClose 0x07 false "bad ack")
  let mut ackRanges : Array Range := Array.emptyWithCapacity (rCount.val.toNat + 1)
  let mut smallest := largest - firstRange
  ackRanges := ackRanges.push ⟨smallest, largest + 1⟩
  let mut p := rFirst.nextPos
  for _ in [0:rCount.val.toNat] do
    let rGap := readVarint pl p
    if !rGap.ok then return (pl.size, c0.startClose 0x07 false "bad ack gap")
    let rLen := readVarint pl rGap.nextPos
    if !rLen.ok then return (pl.size, c0.startClose 0x07 false "bad ack len")
    p := rLen.nextPos
    let gap := rGap.val + 2
    if gap > smallest then return (pl.size, c0.startClose 0x07 false "bad ack gap")
    let hi := smallest - gap
    if rLen.val > hi then return (pl.size, c0.startClose 0x07 false "bad ack range")
    smallest := hi - rLen.val
    ackRanges := ackRanges.push ⟨smallest, hi + 1⟩
  if hasEcn then
    for _ in [0:3] do
      let rEcn := readVarint pl p
      if !rEcn.ok then return (pl.size, c0.startClose 0x07 false "bad ecn")
      p := rEcn.nextPos
  let mut c := c0
  let sp := c.getSpace spId
  let prevHasLa := sp.hasLargestAcked
  let prevLa := sp.largestAcked
  let mut newLa := if prevHasLa && prevLa > largest then prevLa else largest
  let mut kept : Array SentPkt := Array.emptyWithCapacity sp.sent.size
  let mut ackedLargest := false
  let mut largestTime : UInt64 := 0
  let mut ackedEliciting := false
  let mut ackedBytes : UInt64 := 0
  let mut inFlight := c.bytesInFlight
  let mut aef := sp.ackElicitingInFlight
  for i in [0:sp.sent.size] do
    let s := sp.sent[i]!
    let mut hit := false
    for j in [0:ackRanges.size] do
      let ar := ackRanges[j]!
      if s.pn >= ar.start && s.pn < ar.end_ then
        hit := true
        break
    if hit then
      if s.inFlight then
        inFlight := if inFlight >= s.size.toUInt64 then inFlight - s.size.toUInt64 else 0
        ackedBytes := ackedBytes + s.size.toUInt64
      if s.ackEliciting then
        ackedEliciting := true
        if aef > 0 then aef := aef - 1
      if s.pn == largest then
        ackedLargest := true
        largestTime := s.time
    else
      kept := kept.push s
  let sp' := { sp with sent := kept, hasLargestAcked := true, largestAcked := newLa, ackElicitingInFlight := aef }
  c := { (c.setSpace spId sp') with bytesInFlight := inFlight, ptoCount := 0 }
  if ackedLargest && ackedEliciting && nowUs >= largestTime then
    let delayUs := rDelay.val <<< c.peer.ackDelayExponent.toUInt64
    c := c.updateRtt (nowUs - largestTime) delayUs spId
  if ackedBytes > 0 then
    let newCwnd := c.cwnd + ackedBytes
    c := { c with cwnd := if newCwnd > 4194304 then 4194304 else newCwnd }
  c := c.detectLoss nowUs spId
  return (p, c)

def Connection.onCrypto (c0 : Connection) (spId : Nat) (off : UInt64) (data : ByteArray) : Connection := Id.run do
  let sp := c0.getSpace spId
  if off + data.size.toUInt64 > sp.cryptoIn.base + maxCryptoBuffer.toUInt64 then
    return c0.startClose 0x0D false "crypto buffer exceeded"
  let cin := sp.cryptoIn.insert off data
  let ready := cin.contiguous
  let mut c := c0.setSpace spId { sp with cryptoIn := cin }
  if ready.size > 0 then
    let tls' := c.tls.feed spId ready
    let spAfter := c.getSpace spId
    let cin2 := spAfter.cryptoIn.consume ready.size
    c := c.setSpace spId { spAfter with cryptoIn := cin2 }
    c := { c with tls := tls' }
    if tls'.state == tlsFailed then
      return c.startClose (0x100 + 0x28) false tls'.err
    c := c.drainTls
  return c

def Connection.onStream (c0 : Connection) (pl : ByteArray) (pos0 : Nat) (ty : UInt64) : Nat × Connection := Id.run do
  let rId := readVarint pl pos0
  if !rId.ok then return (pl.size, c0.startClose 0x07 false "bad stream id")
  let id := rId.val
  let hasOff := (ty &&& 4) != 0
  let hasLen := (ty &&& 2) != 0
  let fin := (ty &&& 1) != 0
  let mut p := rId.nextPos
  let mut off : UInt64 := 0
  if hasOff then
    let rOff := readVarint pl p
    if !rOff.ok then return (pl.size, c0.startClose 0x07 false "bad stream off")
    off := rOff.val
    p := rOff.nextPos
  let mut len : Nat := pl.size - p
  if hasLen then
    let rLen := readVarint pl p
    if !rLen.ok || rLen.val > (pl.size - rLen.nextPos).toUInt64 then
      return (pl.size, c0.startClose 0x07 false "bad stream len")
    len := rLen.val.toNat
    p := rLen.nextPos
  let data := pl.extract p (p + len)
  p := p + len
  let (idxOpt, c1) := c0.ensureRemoteStream id
  match idxOpt with
  | none =>
    if c1.streamClosed id then return (p, c1)
    else if (id &&& 1) == 0 then return (pl.size, c1.startClose 0x05 false "stream never opened")
    else return (pl.size, c1.startClose 0x04 false "stream limit")
  | some idx =>
    let st := c1.streams[idx]!
    let endOff := off + len.toUInt64
    if endOff > st.recvLimit then
      return (pl.size, c1.startClose 0x03 false "stream flow control")
    let before := st.recv.highest
    let mut recv' := st.recv.insert off data
    if fin then
      recv' := { recv' with hasFin := true, finAt := endOff }
    let after := recv'.highest
    let mut recvData := c1.recvData
    if after > before then
      recvData := recvData + (after - before)
      if recvData > c1.recvMaxData then
        return (pl.size, c1.startClose 0x03 false "conn flow control")
    let st' := { st with recv := recv' }
    let c := { c1 with recvData := recvData, streams := c1.streams.set! idx st' }
    return (p, c)

def Connection.processFrames (c0 : Connection) (nowUs : UInt64) (spId : Nat) (pl : ByteArray) : Bool × Connection := Id.run do
  let mut p : Nat := 0
  let mut eliciting := false
  let mut c := c0
  while p < pl.size && c.state != connClosing && c.state != connDraining && c.state != connClosed do
    let rTy := readVarint pl p
    if !rTy.ok then
      return (eliciting, c.startClose 0x07 false "frame encoding")
    let ty := rTy.val
    p := rTy.nextPos
    if spId != spaceApp && ty != 0x00 && ty != 0x01 && ty != 0x02 && ty != 0x03 && ty != 0x06 && ty != 0x1C then
      return (eliciting, c.startClose 0x0A false "frame not permitted")
    if ty == 0x00 then
      continue -- PADDING
    else if ty == 0x01 then
      eliciting := true -- PING
    else if ty == 0x02 || ty == 0x03 then
      let (p2, c2) := c.onAck nowUs spId pl p (ty == 0x03)
      p := p2; c := c2
    else if ty == 0x04 then -- RESET_STREAM
      let r1 := readVarint pl p
      let r2 := readVarint pl r1.nextPos
      let r3 := readVarint pl r2.nextPos
      if !r1.ok || !r2.ok || !r3.ok then return (eliciting, c.startClose 0x07 false "bad reset_stream")
      p := r3.nextPos
      eliciting := true
      let (idxOpt, c1) := c.ensureRemoteStream r1.val
      c := c1
      match idxOpt with
      | none => pure ()
      | some idx =>
        let st := c.streams[idx]!
        let st' := { st with hasReset := true, resetCode := r2.val, recv := { st.recv with hasFin := true, finAt := r3.val } }
        c := { c with streams := c.streams.set! idx st' }
    else if ty == 0x05 then -- STOP_SENDING
      let r1 := readVarint pl p
      let r2 := readVarint pl r1.nextPos
      if !r1.ok || !r2.ok then return (eliciting, c.startClose 0x07 false "bad stop_sending")
      p := r2.nextPos
      eliciting := true
      match c.findStreamIdx r1.val with
      | none => pure ()
      | some idx =>
        let st := c.streams[idx]!
        c := { c with streams := c.streams.set! idx { st with hasStopped := true, stoppedCode := r2.val } }
    else if ty == 0x06 then -- CRYPTO
      let rOff := readVarint pl p
      let rLen := readVarint pl rOff.nextPos
      if !rOff.ok || !rLen.ok || rLen.val > (pl.size - rLen.nextPos).toUInt64 then
        return (eliciting, c.startClose 0x07 false "bad crypto")
      let len := rLen.val.toNat
      let data := pl.extract rLen.nextPos (rLen.nextPos + len)
      p := rLen.nextPos + len
      eliciting := true
      c := c.onCrypto spId rOff.val data
    else if ty == 0x07 then -- NEW_TOKEN
      let rLen := readVarint pl p
      if !rLen.ok || rLen.val > (pl.size - rLen.nextPos).toUInt64 then
        return (eliciting, c.startClose 0x07 false "bad new_token")
      p := rLen.nextPos + rLen.val.toNat
      eliciting := true
    else if ty >= 0x08 && ty <= 0x0F then -- STREAM
      eliciting := true
      let (p2, c2) := c.onStream pl p ty
      p := p2; c := c2
    else if ty == 0x10 then -- MAX_DATA
      let r := readVarint pl p
      if !r.ok then return (eliciting, c.startClose 0x07 false "bad max_data")
      p := r.nextPos
      if r.val > c.sendMaxData then c := { c with sendMaxData := r.val }
      eliciting := true
    else if ty == 0x11 then -- MAX_STREAM_DATA
      let r1 := readVarint pl p
      let r2 := readVarint pl r1.nextPos
      if !r1.ok || !r2.ok then return (eliciting, c.startClose 0x07 false "bad max_stream_data")
      p := r2.nextPos
      match c.findStreamIdx r1.val with
      | none => pure ()
      | some idx =>
        let st := c.streams[idx]!
        if r2.val > st.peerMax then
          c := { c with streams := c.streams.set! idx { st with peerMax := r2.val } }
      eliciting := true
    else if ty == 0x12 || ty == 0x13 then -- MAX_STREAMS
      let r := readVarint pl p
      if !r.ok then return (eliciting, c.startClose 0x07 false "bad max_streams")
      p := r.nextPos
      if ty == 0x12 then
        if r.val > c.peer.maxStreamsBidi then
          c := { c with peer := { c.peer with maxStreamsBidi := r.val } }
      else
        if r.val > c.peer.maxStreamsUni then
          c := { c with peer := { c.peer with maxStreamsUni := r.val } }
      eliciting := true
    else if ty == 0x14 || ty == 0x16 || ty == 0x17 then -- BLOCKED (1 varint)
      let r := readVarint pl p
      if !r.ok then return (eliciting, c.startClose 0x07 false "bad blocked")
      p := r.nextPos
      eliciting := true
    else if ty == 0x15 then -- STREAM_DATA_BLOCKED (2 varints)
      let r1 := readVarint pl p
      let r2 := readVarint pl r1.nextPos
      if !r1.ok || !r2.ok then return (eliciting, c.startClose 0x07 false "bad stream_data_blocked")
      p := r2.nextPos
      eliciting := true
    else if ty == 0x18 then -- NEW_CONNECTION_ID
      let r1 := readVarint pl p
      let r2 := readVarint pl r1.nextPos
      if !r1.ok || !r2.ok || r2.nextPos >= pl.size then
        return (eliciting, c.startClose 0x07 false "bad new_cid")
      let l := pl[r2.nextPos]!.toNat
      let p2 := r2.nextPos + 1
      if l < 1 || l > 20 || pl.size - p2 < l + 16 then
        return (eliciting, c.startClose 0x07 false "bad new_cid len")
      p := p2 + l + 16
      eliciting := true
    else if ty == 0x19 then -- RETIRE_CONNECTION_ID
      let r := readVarint pl p
      if !r.ok then return (eliciting, c.startClose 0x07 false "bad retire_cid")
      p := r.nextPos
      eliciting := true
    else if ty == 0x1A then -- PATH_CHALLENGE
      if pl.size - p < 8 then return (eliciting, c.startClose 0x07 false "bad path_challenge")
      c := { c with pathResponses := c.pathResponses.push (pl.extract p (p + 8)) }
      p := p + 8
      eliciting := true
    else if ty == 0x1B then -- PATH_RESPONSE
      if pl.size - p < 8 then return (eliciting, c.startClose 0x07 false "bad path_response")
      p := p + 8
      eliciting := true
    else if ty == 0x1C || ty == 0x1D then -- CONNECTION_CLOSE
      let rCode := readVarint pl p
      if !rCode.ok then return (eliciting, c.startClose 0x07 false "bad close")
      p := rCode.nextPos
      if ty == 0x1C then
        let rFt := readVarint pl p
        if !rFt.ok then return (eliciting, c.startClose 0x07 false "bad close")
        p := rFt.nextPos
      let rLen := readVarint pl p
      if !rLen.ok || rLen.val > (pl.size - rLen.nextPos).toUInt64 then
        return (eliciting, c.startClose 0x07 false "bad close")
      let rBytes := pl.extract rLen.nextPos (rLen.nextPos + rLen.val.toNat)
      let reason := if Bcs.utf8Valid rBytes 0 rBytes.size then String.fromUTF8! rBytes else ""
      c := { c with state := connDraining, closeCode := rCode.val, closeAppFlag := (ty == 0x1D),
                    closeRemote := true, closeReason := reason }
      return (false, c)
    else if ty == 0x1E then -- HANDSHAKE_DONE
      if spId != spaceApp then
        return (eliciting, c.startClose 0x0A false "HANDSHAKE_DONE outside 1-RTT")
      eliciting := true
      c := { c with handshakeConfirmed := true }
      c := c.discardSpace spaceHandshake
    else
      return (eliciting, c.startClose 0x07 false "unknown frame")
  return (eliciting, c)

-- ------------------------------------------------------------------ incoming datagrams

def Connection.handleRetry (c : Connection) (pkt : ByteArray) (tokenOff : Nat) (scid : ByteArray) : Connection := Id.run do
  if c.gotServerPacket || c.hasRetryScid then return c
  if pkt.size < tokenOff + 17 then return c -- need >= 1 byte token + 16 byte tag
  let body := pkt.extract 0 (pkt.size - 16)
  if body.size > maxRetryLen then return c
  let want := retryTag c.odcid body
  let got := pkt.extract (pkt.size - 16) pkt.size
  if !(ctEq want got) then return c
  let token := pkt.extract tokenOff (pkt.size - 16)
  let (ic, is_) := initialKeys scid
  let sp0 := c.sp0
  let mut inFlight := c.bytesInFlight
  for i in [0:sp0.sent.size] do
    let s := sp0.sent[i]!
    if s.inFlight then
      inFlight := if inFlight >= s.size.toUInt64 then inFlight - s.size.toUInt64 else 0
  let sp0' := { sp0 with send := ic, recv := is_, sent := #[], ackElicitingInFlight := 0,
                         cryptoSent := 0, cryptoRetx := #[], probe := 0 }
  return { c with retryToken := token, dcid := scid, hasRetryScid := true, retryScid := scid,
                  sp0 := sp0', bytesInFlight := inFlight }

def Connection.decryptAndProcess (c0 : Connection) (nowUs : UInt64) (pkt0 : ByteArray) (pnOff spId : Nat) : Bool × Connection := Id.run do
  if pkt0.size < pnOff + 4 + 16 then return (false, c0)
  let sp := c0.getSpace spId
  if !sp.recv.valid then return (false, c0)
  let keys := sp.recv
  let sample := pkt0.extract (pnOff + 4) (pnOff + 20)
  let mask := hpMask keys sample
  let b0 := pkt0[0]!
  let isLong := (b0 &&& 0x80) != 0
  let firstMask : UInt8 := if isLong then 0x0F else 0x1F
  let first := b0 ^^^ (mask[0]! &&& firstMask)
  let pnLen := (first &&& 3).toNat + 1
  if !isLong && (first &&& 0x40) == 0 then return (false, c0)
  if isLong && (first &&& 0x0C) != 0 then return (false, c0)
  if !isLong && (first &&& 0x18) != 0 then return (false, c0)
  if pkt0.size < pnOff + pnLen + 16 then return (false, c0)
  let mut hdr := pkt0.extract 0 (pnOff + pnLen)
  hdr := hdr.set! 0 first
  let mut trunc : UInt64 := 0
  for i in [0:pnLen] do
    let b := hdr[pnOff + i]! ^^^ mask[1 + i]!
    hdr := hdr.set! (pnOff + i) b
    trunc := (trunc <<< 8) ||| b.toUInt64
  let pn := expandPn sp.recvSet.hasAny sp.recvSet.largest trunc (pnLen * 8)
  let mut useKeys := keys
  let mut rotated := false
  let mut appRecvNext := c0.appRecvNext
  if spId == spaceApp then
    let phase := (first &&& 0x04) != 0
    if phase != c0.recvPhase then
      if c0.hasRecvPrev && c0.appRecvPrev.valid && pn <= c0.recvPrevMaxPn then
        useKeys := c0.appRecvPrev
      else if !sp.recvSet.hasAny || pn > sp.recvSet.largest then
        if !appRecvNext.valid then
          appRecvNext := keys.nextGeneration
        useKeys := appRecvNext
        rotated := true
      else
        return (false, c0)
  let ct := pkt0.extract (pnOff + pnLen) pkt0.size
  match aeadOpen useKeys pn hdr ct with
  | none => return (false, c0)
  | some payload =>
    let mut c := c0
    if rotated then
      let hasPrev := pn > 0
      let prevMax := if hasPrev then pn - 1 else 0
      let newSendKeys := if c.sendPhase == c.recvPhase then c.sp2.send.nextGeneration else c.sp2.send
      let newSendPhase := if c.sendPhase == c.recvPhase then !c.sendPhase else c.sendPhase
      c := { c with recvPhase := !c.recvPhase,
                    sendPhase := newSendPhase,
                    appRecvPrev := if hasPrev then c.sp2.recv else PacketKeys.none,
                    hasRecvPrev := hasPrev,
                    recvPrevMaxPn := prevMax,
                    appRecvNext := PacketKeys.none,
                    sp2 := { c.sp2 with recv := useKeys, send := newSendKeys } }
    if sp.recvSet.contains pn then
      return (true, c) -- duplicate packet
    if !c.gotServerPacket && spId == spaceInitial && isLong then
      -- Adopt server's SCID as our DCID (RFC 9000 §7.2)
      let dl := hdr[5]!.toNat
      let slOff := 6 + dl
      let sl := hdr[slOff]!.toNat
      c := { c with dcid := hdr.extract (slOff + 1) (slOff + 1 + sl), gotServerPacket := true }
    let (eliciting, c1) := c.processFrames nowUs spId payload
    c := c1
    let spNow := c.getSpace spId
    let prevHas := spNow.recvSet.hasAny
    let prevLargest := spNow.recvSet.largest
    let rs' := spNow.recvSet.insert pn
    let outOfOrder := if prevHas then pn != prevLargest + 1 else pn != 0
    let mut ackNeeded := spNow.ackNeeded
    let mut ackNow := spNow.ackNow
    let mut unacked := spNow.unackedEliciting
    let mut hasAckDl := spNow.hasAckDeadline
    let mut ackDl := spNow.ackDeadline
    if eliciting then
      ackNeeded := true
      unacked := unacked + 1
      if spId != spaceApp || unacked >= 2 || outOfOrder || c.state != connEstablished then
        ackNow := true
      else if !hasAckDl then
        hasAckDl := true
        ackDl := nowUs + ackDelayUs
    c := c.setSpace spId { spNow with recvSet := rs', largestRecvTime := nowUs,
                                      ackNeeded := ackNeeded, ackNow := ackNow,
                                      unackedEliciting := unacked,
                                      hasAckDeadline := hasAckDl, ackDeadline := ackDl }
    if spId == spaceHandshake && c.sp0.recv.valid then
      c := c.discardSpace spaceInitial
    return (true, c)

/-- Feeds one received UDP datagram (which may carry multiple coalesced QUIC packets). -/
def Connection.handleDatagram (c0 : Connection) (nowUs : UInt64) (dgram : ByteArray) : Connection := Id.run do
  if c0.state == connClosed || c0.state == connDraining then return c0
  let mut c := c0
  let mut pos : Nat := 0
  let mut any := false
  while pos < dgram.size do
    let rem := dgram.size - pos
    let b0 := dgram[pos]!
    if (b0 &&& 0x80) != 0 then
      -- Long header packet
      if rem < 7 then break
      let ver := be32 dgram (pos + 1)
      let dl := dgram[pos + 5]!.toNat
      if dl > 20 || rem < 7 + dl then break
      let dcid := dgram.extract (pos + 6) (pos + 6 + dl)
      let slOff := pos + 6 + dl
      let sl := dgram[slOff]!.toNat
      if sl > 20 || dgram.size < slOff + 1 + sl then break
      let scid := dgram.extract (slOff + 1) (slOff + 1 + sl)
      let mut p := slOff + 1 + sl
      if ver == 0 then
        if !c.gotServerPacket && ctEq dcid c.scid && ctEq scid c.odcid then
          c := c.startClose 0x0A false "version negotiation"
        break
      if ver != 1 then break
      if !(ctEq dcid c.scid) then break
      let ty := ((b0 >>> 4) &&& 3).toNat
      if ty == 3 then
        c := c.handleRetry (dgram.extract pos dgram.size) (p - pos) scid
        any := true
        break
      if ty == 1 then break -- 0-RTT never accepted by client
      let spId := if ty == 0 then spaceInitial else spaceHandshake
      if ty == 0 then
        let rTok := readVarint dgram p
        if !rTok.ok || rTok.val > (dgram.size - rTok.nextPos).toUInt64 then break
        p := rTok.nextPos + rTok.val.toNat
      let rLen := readVarint dgram p
      if !rLen.ok || rLen.val > (dgram.size - rLen.nextPos).toUInt64 then break
      let pnOff := rLen.nextPos - pos
      let pktLen := pnOff + rLen.val.toNat
      let pkt := dgram.extract pos (pos + pktLen)
      let (ok, c1) := c.decryptAndProcess nowUs pkt pnOff spId
      c := c1
      if !ok then break
      any := true
      pos := pos + pktLen
    else
      -- Short header (1-RTT) packet: consumes rest of datagram
      if rem < 1 + cidLen + 4 + 16 then break
      let dcid := dgram.extract (pos + 1) (pos + 1 + cidLen)
      if !(ctEq dcid c.scid) then break
      let pkt := dgram.extract pos dgram.size
      let (ok, c1) := c.decryptAndProcess nowUs pkt (1 + cidLen) spaceApp
      c := c1
      if ok then any := true
      break
  if any then
    c := { c with lastRecv := nowUs }
  return c

-- ------------------------------------------------------------------ timeouts & PTO

def Connection.onTimeout (c0 : Connection) (nowUs : UInt64) : Connection := Id.run do
  let mut c := c0
  if c.state == connClosed || c.state == connDraining then return c
  if c.idleUs != 0 && nowUs >= c.lastRecv + c.idleUs then
    return { c with state := connClosed, closeReason := "idle timeout" }
  -- Check loss timers
  for spId in [0:3] do
    let sp := c.getSpace spId
    if sp.hasLossTime && nowUs >= sp.lossTime then
      c := c.detectLoss nowUs spId
  -- Check delayed ACK deadline on 1-RTT
  if c.sp2.ackNeeded && c.sp2.hasAckDeadline && nowUs >= c.sp2.ackDeadline then
    c := { c with sp2 := { c.sp2 with ackNow := true, hasAckDeadline := false } }
  -- Check PTO across spaces
  let mut needPto := false
  let mut ptoSpace : Nat := spaceInitial
  let mut bestTime : UInt64 := 0xFFFFFFFFFFFFFFFF
  for spId in [0:3] do
    let sp := c.getSpace spId
    if !sp.discarded && sp.send.valid then
      let hasFlight := sp.ackElicitingInFlight > 0
      let hsProbe := c.state == connHandshaking && !c.handshakeConfirmed
      if hasFlight || hsProbe then
        let base := if hasFlight then sp.timeLastAckEliciting else c.lastSend
        let t := base + c.ptoDuration spId
        if nowUs >= t && t < bestTime then
          bestTime := t
          ptoSpace := spId
          needPto := true
  if needPto then
    c := { c with ptoCount := c.ptoCount + 1 }
    let sp := c.getSpace ptoSpace
    let mut sp' := { sp with probe := 2 }
    if ptoSpace != spaceApp then
      -- Retransmit unacked CRYPTO data
      let mut retx := sp'.cryptoRetx
      for i in [0:sp'.sent.size] do
        let s := sp'.sent[i]!
        for j in [0:s.recs.size] do
          match s.recs[j]! with
          | .crypto off len => retx := retx.push ⟨off, off + len.toUInt64⟩
          | _ => pure ()
      sp' := { sp' with cryptoRetx := retx }
    else
      -- Retransmit unacked STREAM data on PTO
      for i in [0:sp'.sent.size] do
        c := c.requeueLost spaceApp sp'.sent[i]!.recs
      sp' := c.getSpace spaceApp
      sp' := { sp' with probe := 2 }
    c := c.setSpace ptoSpace sp'
  -- Keepalive PING on established connection
  if c.cfg.keepAliveMs != 0 && c.state == connEstablished then
    let lastAct := if c.lastSend > c.lastRecv then c.lastSend else c.lastRecv
    if nowUs >= lastAct + c.cfg.keepAliveMs * msUs && c.sp2.probe == 0 then
      c := { c with sp2 := { c.sp2 with probe := 1 } }
  return c

-- ------------------------------------------------------------------ outgoing packet construction

def encodeAckFrame (sp : SpaceState) (nowUs : UInt64) (budget : Nat) : ByteArray := Id.run do
  let rs := sp.recvSet.ranges
  if rs.size == 0 || budget < 16 then return ByteArray.empty
  let mut out := ByteArray.emptyWithCapacity 64
  out := out.push 0x02
  let largest := rs[0]!.end_ - 1
  out := pushVarint out largest
  let delayUs := if nowUs >= sp.largestRecvTime then nowUs - sp.largestRecvTime else 0
  out := pushVarint out (delayUs >>> 3)
  let mut count := rs.size
  while count > 1 && 40 + 16 * (count - 1) > budget do
    count := count - 1
  out := pushVarint out (count - 1).toUInt64
  out := pushVarint out (rs[0]!.end_ - rs[0]!.start - 1)
  let mut prevStart := rs[0]!.start
  for i in [1:count] do
    let r := rs[i]!
    out := pushVarint out (prevStart - r.end_ - 1)
    out := pushVarint out (r.end_ - r.start - 1)
    prevStart := r.start
  return out

structure Plan where
  spId : Nat
  frames : ByteArray
  eliciting : Bool
  recs : Array FrameRec
  deriving Inhabited

def Connection.headerOverhead (c : Connection) (spId : Nat) : Nat :=
  if spId == spaceApp then 1 + c.dcid.size + 4
  else if spId == spaceInitial then
    1 + 4 + 1 + c.dcid.size + 1 + c.scid.size + varintLen c.retryToken.size.toUInt64 + c.retryToken.size + 2 + 4
  else
    1 + 4 + 1 + c.dcid.size + 1 + c.scid.size + 2 + 4

def Connection.fillPlan (c0 : Connection) (nowUs : UInt64) (spId budget : Nat) : Plan × Connection := Id.run do
  let mut c := c0
  let mut sp := c.getSpace spId
  let mut frames := ByteArray.emptyWithCapacity budget
  let mut eliciting := false
  let mut recs : Array FrameRec := #[]
  let canSend := c.bytesInFlight < c.cwnd || sp.probe > 0
  -- Decide if we should send an ACK (either ackNow, or piggybacking with data)
  let hasCrypto := sp.cryptoRetx.size > 0 || sp.cryptoSent < sp.cryptoOut.size.toUInt64
  let mut hasAppWork := false
  if spId == spaceApp then
    if c.pathResponses.size > 0 || c.needMaxData || c.pendingMsd.size > 0 ||
       c.needMaxStreamsBidi || c.needMaxStreamsUni then
      hasAppWork := true
    else
      for i in [0:c.streams.size] do
        if c.streams[i]!.hasPending then
          hasAppWork := true
          break
  let willSendData := canSend && (hasCrypto || hasAppWork || sp.probe > 0)
  if sp.ackNeeded && sp.recvSet.hasAny && (sp.ackNow || willSendData) then
    let ack := encodeAckFrame sp nowUs budget
    if ack.size > 0 && frames.size + ack.size <= budget then
      frames := frames ++ ack
      sp := { sp with ackNeeded := false, ackNow := false, unackedEliciting := 0, hasAckDeadline := false }
  -- CRYPTO frames (retransmissions first, then new bytes)
  if canSend then
    while frames.size + 16 < budget do
      let mut start : UInt64 := 0
      let mut stop : UInt64 := 0
      let mut fromRetx := false
      if sp.cryptoRetx.size > 0 then
        let r := sp.cryptoRetx[0]!
        start := r.start; stop := r.end_; fromRetx := true
      else if sp.cryptoSent < sp.cryptoOut.size.toUInt64 then
        start := sp.cryptoSent; stop := sp.cryptoOut.size.toUInt64
      else
        break
      let hdrSz := 1 + varintLen start + 2
      if frames.size + hdrSz + 1 > budget then break
      let avail := budget - frames.size - hdrSz
      let want := (stop - start).toNat
      let take := if want < avail then want else avail
      if take == 0 then break
      frames := frames.push 0x06
      frames := pushVarint frames start
      frames := pushVarint frames take.toUInt64
      frames := sp.cryptoOut.copySlice start.toNat frames frames.size take
      eliciting := true
      recs := recs.push (.crypto start take)
      if fromRetx then
        let newStart := start + take.toUInt64
        if newStart < stop then
          sp := { sp with cryptoRetx := sp.cryptoRetx.set! 0 ⟨newStart, stop⟩ }
        else
          let mut rest : Array Range := Array.emptyWithCapacity (sp.cryptoRetx.size - 1)
          for k in [1:sp.cryptoRetx.size] do
            rest := rest.push sp.cryptoRetx[k]!
          sp := { sp with cryptoRetx := rest }
      else
        sp := { sp with cryptoSent := start + take.toUInt64 }
  -- 1-RTT control & STREAM frames
  if spId == spaceApp && canSend then
    -- PATH_RESPONSE
    while c.pathResponses.size > 0 && frames.size + 9 <= budget do
      let pr := c.pathResponses[0]!
      frames := frames.push 0x1B
      frames := frames ++ pr
      eliciting := true
      let mut rest : Array ByteArray := Array.emptyWithCapacity (c.pathResponses.size - 1)
      for k in [1:c.pathResponses.size] do rest := rest.push c.pathResponses[k]!
      c := { c with pathResponses := rest }
    -- MAX_DATA
    if c.needMaxData && frames.size + 1 + varintLen c.recvMaxData <= budget then
      frames := pushVarint (frames.push 0x10) c.recvMaxData
      eliciting := true
      recs := recs.push .maxData
      c := { c with needMaxData := false }
    -- MAX_STREAM_DATA
    while c.pendingMsd.size > 0 && frames.size + 18 <= budget do
      let sid := c.pendingMsd[0]!
      let mut rest : Array UInt64 := Array.emptyWithCapacity (c.pendingMsd.size - 1)
      for k in [1:c.pendingMsd.size] do rest := rest.push c.pendingMsd[k]!
      c := { c with pendingMsd := rest }
      match c.findStreamIdx sid with
      | none => pure ()
      | some idx =>
        let st := c.streams[idx]!
        if !st.freed then
          frames := pushVarint (pushVarint (frames.push 0x11) sid) st.recvLimit
          eliciting := true
          recs := recs.push (.maxStreamData sid)
    -- MAX_STREAMS
    if c.needMaxStreamsBidi && frames.size + 1 + varintLen c.streamsBidiLimit <= budget then
      frames := pushVarint (frames.push 0x12) c.streamsBidiLimit
      eliciting := true
      recs := recs.push .maxStreamsBidi
      c := { c with needMaxStreamsBidi := false }
    if c.needMaxStreamsUni && frames.size + 1 + varintLen c.streamsUniLimit <= budget then
      frames := pushVarint (frames.push 0x13) c.streamsUniLimit
      eliciting := true
      recs := recs.push .maxStreamsUni
      c := { c with needMaxStreamsUni := false }
    -- STREAM frames
    for idx in [0:c.streams.size] do
      if frames.size + 18 >= budget then break
      let mut st := c.streams[idx]!
      if !st.hasPending || st.hasStopped then continue
      -- Retransmissions first
      while st.retx.size > 0 && frames.size + 18 < budget do
        let r := st.retx[0]!
        let off := r.start
        let hdrSz := 1 + varintLen st.id + (if off > 0 then varintLen off else 0) + 2
        if frames.size + hdrSz + 1 > budget then break
        let avail := budget - frames.size - hdrSz
        let want := (r.end_ - off).toNat
        let take := if want < avail then want else avail
        let fin := st.finSent && (off + take.toUInt64 == st.sendBuf.size.toUInt64)
        let ftype : UInt8 := 0x08 ||| (if off > 0 then 0x04 else 0) ||| 0x02 ||| (if fin then 0x01 else 0)
        frames := frames.push ftype
        frames := pushVarint frames st.id
        if off > 0 then frames := pushVarint frames off
        frames := pushVarint frames take.toUInt64
        frames := st.sendBuf.copySlice off.toNat frames frames.size take
        eliciting := true
        recs := recs.push (.stream st.id off take fin)
        let newStart := off + take.toUInt64
        if newStart < r.end_ then
          st := { st with retx := st.retx.set! 0 ⟨newStart, r.end_⟩ }
        else
          let mut rest : Array Range := Array.emptyWithCapacity (st.retx.size - 1)
          for k in [1:st.retx.size] do rest := rest.push st.retx[k]!
          st := { st with retx := rest }
      -- New stream bytes / FIN
      if frames.size + 18 < budget && (st.sendOff < st.sendBuf.size.toUInt64 || (st.finQueued && !st.finSent)) then
        let off := st.sendOff
        let remBytes := st.sendBuf.size.toUInt64 - off
        let streamRoom := if st.peerMax > off then st.peerMax - off else 0
        let connRoom := if c.sendMaxData > c.sentData then c.sendMaxData - c.sentData else 0
        let fcRoom := if streamRoom < connRoom then streamRoom else connRoom
        let hdrSz := 1 + varintLen st.id + (if off > 0 then varintLen off else 0) + 2
        let avail := if budget > frames.size + hdrSz then budget - frames.size - hdrSz else 0
        let mut take64 := if remBytes < fcRoom then remBytes else fcRoom
        if take64 > avail.toUInt64 then take64 := avail.toUInt64
        let take := take64.toNat
        let sendFin := st.finQueued && !st.finSent && (off + take64 == st.sendBuf.size.toUInt64)
        if take > 0 || sendFin then
          let ftype : UInt8 := 0x08 ||| (if off > 0 then 0x04 else 0) ||| 0x02 ||| (if sendFin then 0x01 else 0)
          frames := frames.push ftype
          frames := pushVarint frames st.id
          if off > 0 then frames := pushVarint frames off
          frames := pushVarint frames take.toUInt64
          if take > 0 then
            frames := st.sendBuf.copySlice off.toNat frames frames.size take
          eliciting := true
          recs := recs.push (.stream st.id off take sendFin)
          st := { st with sendOff := off + take64, finSent := st.finSent || sendFin }
          c := { c with sentData := c.sentData + take64 }
      c := { c with streams := c.streams.set! idx st }
  -- Probe PING if requested and nothing ack-eliciting added yet
  if sp.probe > 0 then
    if !eliciting && frames.size + 1 <= budget then
      frames := frames.push 0x01
      eliciting := true
    sp := { sp with probe := sp.probe - 1 }
  c := c.setSpace spId sp
  return (⟨spId, frames, eliciting, recs⟩, c)

def Connection.writePacket (c0 : Connection) (nowUs : UInt64) (plan : Plan) : ByteArray × Connection := Id.run do
  let sp := c0.getSpace plan.spId
  let pn := sp.nextPn
  let mut payload := plan.frames
  if payload.size < 4 then
    payload := Fast.pushZeros payload (4 - payload.size)
  let mut hdr := ByteArray.emptyWithCapacity 64
  let mut pnOff : Nat := 0
  if plan.spId == spaceApp then
    let b0 : UInt8 := 0x40 ||| 0x03 ||| (if c0.sendPhase then 0x04 else 0)
    hdr := hdr.push b0
    hdr := hdr ++ c0.dcid
    pnOff := hdr.size
    hdr := pushBe32 hdr pn
  else
    let ty : UInt8 := if plan.spId == spaceInitial then 0 else 2
    let b0 : UInt8 := (0xC0 : UInt8) ||| (ty <<< 4) ||| (0x03 : UInt8)
    hdr := hdr.push b0
    hdr := pushBe32 hdr 1 -- QUIC v1
    hdr := hdr.push c0.dcid.size.toUInt8
    hdr := hdr ++ c0.dcid
    hdr := hdr.push c0.scid.size.toUInt8
    hdr := hdr ++ c0.scid
    if plan.spId == spaceInitial then
      hdr := pushVarint hdr c0.retryToken.size.toUInt64
      hdr := hdr ++ c0.retryToken
    let pktLen := 4 + payload.size + 16
    hdr := pushBe16 hdr (pktLen ||| 0x4000)
    pnOff := hdr.size
    hdr := pushBe32 hdr pn
  let pkt := protectPacket sp.send pn hdr payload pnOff 4
  let mut sp' := { sp with nextPn := pn + 1 }
  let mut inFlight := c0.bytesInFlight
  if plan.eliciting then
    let pktRec : SentPkt := ⟨pn, nowUs, pkt.size, true, true, plan.recs⟩
    sp' := { sp' with sent := sp'.sent.push pktRec, timeLastAckEliciting := nowUs,
                      ackElicitingInFlight := sp'.ackElicitingInFlight + 1 }
    inFlight := inFlight + pkt.size.toUInt64
  let mut c := { (c0.setSpace plan.spId sp') with bytesInFlight := inFlight }
  if plan.spId == spaceHandshake then
    c := c.discardSpace spaceInitial
  return (pkt, c)

def Connection.buildClose (c0 : Connection) (nowUs : UInt64) : Option ByteArray × Connection := Id.run do
  let order : Array Nat := #[spaceApp, spaceHandshake, spaceInitial]
  for i in [0:order.size] do
    let spId := order[i]!
    let sp := c0.getSpace spId
    if sp.send.valid then
      let mut frames := ByteArray.emptyWithCapacity 64
      let isAppClose := c0.closeAppFlag && spId == spaceApp
      frames := frames.push (if isAppClose then 0x1D else 0x1C)
      let code := if c0.closeAppFlag && spId != spaceApp then 0x0C else c0.closeCode
      frames := pushVarint frames code
      if !isAppClose then
        frames := pushVarint frames 0
      let rBytes := c0.closeReason.toUTF8
      let rLen := if rBytes.size > 48 then 48 else rBytes.size
      frames := pushVarint frames rLen.toUInt64
      frames := rBytes.copySlice 0 frames frames.size rLen
      let (pkt, c1) := c0.writePacket nowUs ⟨spId, frames, false, #[]⟩
      return (some pkt, { c1 with closePending := false, closeSent := true, lastSend := nowUs })
  return (none, { c0 with closePending := false, closeSent := true, state := connClosed })

/-- Produces the next UDP datagram to transmit, or `none` if nothing is ready to send. -/
def Connection.pollTransmit (c0 : Connection) (nowUs : UInt64) : Option ByteArray × Connection := Id.run do
  if c0.state == connClosed || c0.state == connDraining then
    return (none, c0)
  if c0.state == connClosing then
    if !c0.closePending then return (none, c0)
    return c0.buildClose nowUs
  let mut c := c0
  let mut plans : Array Plan := #[]
  let mut used : Nat := 0
  let mut hasInitial := false
  for spId in [0:3] do
    let sp := c.getSpace spId
    if !sp.send.valid then continue
    let overhead := c.headerOverhead spId + 16
    if used + overhead + 4 >= maxDatagram then break
    let budget := maxDatagram - used - overhead
    let (plan, c1) := c.fillPlan nowUs spId budget
    c := c1
    if plan.frames.size == 0 then continue
    plans := plans.push plan
    let effLen := if plan.frames.size < 4 then 4 else plan.frames.size
    used := used + overhead + effLen
    if spId == spaceInitial then hasInitial := true
  if plans.size == 0 then
    return (none, c)
  -- Pad datagrams carrying Initial packets to 1200 bytes (RFC 9000 §14.1)
  if hasInitial && used < maxDatagram then
    let lastIdx := plans.size - 1
    let last := plans[lastIdx]!
    let curEff := if last.frames.size < 4 then 4 else last.frames.size
    let pad := maxDatagram - used + (curEff - last.frames.size)
    plans := plans.set! lastIdx { last with frames := Fast.pushZeros last.frames pad }
  let mut dgram := ByteArray.emptyWithCapacity maxDatagram
  for i in [0:plans.size] do
    let (pkt, c1) := c.writePacket nowUs plans[i]!
    c := c1
    dgram := dgram ++ pkt
  return (some dgram, { c with lastSend := nowUs })

-- ------------------------------------------------------------------ Stream API

/-- Opens the next client-initiated bidirectional stream (`0, 4, 8, ...`). -/
def Connection.openBidi (c : Connection) : Option UInt64 × Connection :=
  if c.state != connEstablished then (none, c)
  else
    let id := c.nextBidi
    if (id >>> 2) >= c.peer.maxStreamsBidi then (none, c)
    else
      let st := Stream.mkEmpty id c.cfg.maxStreamData c.peer.maxStreamDataBidiRemote
      (some id, { c with streams := c.streams.push st, nextBidi := id + 4 })

def Connection.streamWrite (c : Connection) (id : UInt64) (data : ByteArray) (fin : Bool) : Connection :=
  match c.findStreamIdx id with
  | none => c
  | some idx =>
    let st := c.streams[idx]!
    if st.freed then c
    else
      let st' := { st with sendBuf := st.sendBuf ++ data, finQueued := st.finQueued || fin }
      { c with streams := c.streams.set! idx st' }

def Connection.acceptUni (c : Connection) : Option UInt64 × Connection := Id.run do
  if c.incomingUni.size == 0 then return (none, c)
  let id := c.incomingUni[0]!
  let mut rest : Array UInt64 := Array.emptyWithCapacity (c.incomingUni.size - 1)
  for k in [1:c.incomingUni.size] do rest := rest.push c.incomingUni[k]!
  return (some id, { c with incomingUni := rest })

def Connection.acceptBidi (c : Connection) : Option UInt64 × Connection := Id.run do
  if c.incomingBidi.size == 0 then return (none, c)
  let id := c.incomingBidi[0]!
  let mut rest : Array UInt64 := Array.emptyWithCapacity (c.incomingBidi.size - 1)
  for k in [1:c.incomingBidi.size] do rest := rest.push c.incomingBidi[k]!
  return (some id, { c with incomingBidi := rest })

def Connection.streamContiguous (c : Connection) (id : UInt64) : ByteArray :=
  match c.findStreamIdx id with
  | none => ByteArray.empty
  | some idx => c.streams[idx]!.recv.contiguous

def Connection.streamConsume (c : Connection) (id : UInt64) (n : Nat) : Connection := Id.run do
  match c.findStreamIdx id with
  | none => return c
  | some idx =>
    let st := c.streams[idx]!
    if st.freed || n == 0 then return c
    let take := min n st.recv.contiguousLen
    if take == 0 then return c
    let recv' := st.recv.consume take
    let mut st' := { st with recv := recv' }
    let mut c1 := { c with recvConsumed := c.recvConsumed + take.toUInt64 }
    if recv'.base + c1.cfg.maxStreamData / 2 > st'.recvLimit then
      st' := { st' with recvLimit := recv'.base + c1.cfg.maxStreamData }
      c1 := { c1 with pendingMsd := c1.pendingMsd.push id }
    c1 := { c1 with streams := c1.streams.set! idx st' }
    if c1.recvConsumed + c1.cfg.maxData / 2 > c1.recvMaxData then
      c1 := { c1 with recvMaxData := c1.recvConsumed + c1.cfg.maxData, needMaxData := true }
    return c1

def Connection.streamReset (c : Connection) (id : UInt64) : Option UInt64 :=
  match c.findStreamIdx id with
  | none => none
  | some idx =>
    let st := c.streams[idx]!
    if st.hasReset then some st.resetCode else none

def Connection.streamSendDrained (c : Connection) (id : UInt64) : Bool :=
  match c.findStreamIdx id with
  | none => true
  | some idx =>
    let st := c.streams[idx]!
    st.freed || st.hasReset || st.hasStopped ||
      (st.finSent && st.sendOff >= st.sendBuf.size.toUInt64 && st.retx.size == 0)

def Connection.streamFree (c : Connection) (id : UInt64) : Connection := Id.run do
  match c.findStreamIdx id with
  | none => return c
  | some idx =>
    let st := c.streams[idx]!
    let unconsumed := if st.recv.highest > st.recv.base then st.recv.highest - st.recv.base else 0
    let mut out : Array Stream := Array.emptyWithCapacity (c.streams.size - 1)
    for k in [0:c.streams.size] do
      if k != idx then out := out.push c.streams[k]!
    let mut c1 := { c with streams := out, recvConsumed := c.recvConsumed + unconsumed }
    if c1.recvConsumed + c1.cfg.maxData / 2 > c1.recvMaxData then
      c1 := { c1 with recvMaxData := c1.recvConsumed + c1.cfg.maxData, needMaxData := true }
    if (id &&& 1) == 1 then
      if (id &&& 2) != 0 then
        c1 := { c1 with streamsUniLimit := c1.streamsUniLimit + 1, needMaxStreamsUni := true }
      else
        c1 := { c1 with streamsBidiLimit := c1.streamsBidiLimit + 1, needMaxStreamsBidi := true }
    return c1

end Quic
