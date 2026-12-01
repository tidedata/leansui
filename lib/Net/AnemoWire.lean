import Fast
import Encoding.Bcs
import Encoding.Snappy
import Crypto.Ed25519Zip215
import Net.Ip

/-!
# Anemo Wire Protocol, Discovery, and Sui StateSync Codecs

Implements:
1. Anemo wire framing (`anemo\0\1\0` version frame, 4-byte BE length-prefixed frames, bincode 1.x
   `RawRequestHeader` / `RawResponseHeader`).
2. Sui StateSync BCS + Snappy request/response codecs (`GetCheckpointSummary`,
   `GetCheckpointContents[V2]`, `GetCheckpointContentsDigests`, `GetCheckpointTransactions`,
   `GetCheckpointAvailability`, `PushCheckpointSummary`).
3. Sui Discovery (`GetKnownPeersV2` / `GetKnownPeersV3`) BCS decoding, `SignedNodeInfo` Ed25519
   signature verification (ZIP-215 / fastcrypto), and Multiaddr parsing (`/ip4/.../udp/...`,
   `/ip6/.../udp/...`, `/dns/.../udp/...`).

Modeled byte-for-byte on `zui/src/net/{wire,state_sync,discovery}.zig` and verified against the
`anemo-wire` and `sync-rpc-codec` conformance corpora.
-/

namespace AnemoWire

-- ------------------------------------------------------------------ constants

def mainnetServerName : String := "sui-35834a8a"
def defaultMaxFrame : Nat := 8 * 1024 * 1024
def suiMaxRequestFrame : Nat := 1024 * 1024
def suiMaxResponseFrame : Nat := 128 * 1024 * 1024
def maxDecompressed : Nat := 128 * 1024 * 1024
def maxHeaders : Nat := 256
def timeoutHeader : String := "timeout"

-- Status codes (`anemo::types::response::StatusCode`)
def statusSuccess : Nat := 200
def statusBadRequest : Nat := 400
def statusNotFound : Nat := 404
def statusRequestTimeout : Nat := 408
def statusTooManyRequests : Nat := 429
def statusInternalServerError : Nat := 500
def statusVersionNotSupported : Nat := 505
def statusUnknown : Nat := 520

def validStatus (code : Nat) : Bool :=
  code == 200 || code == 400 || code == 404 || code == 408 ||
  code == 429 || code == 500 || code == 505 || code == 520

-- Sui Anemo RPC routes
def routePushCheckpointSummary : String := "/sui.StateSync/PushCheckpointSummary"
def routeGetCheckpointSummary : String := "/sui.StateSync/GetCheckpointSummary"
def routeGetCheckpointContents : String := "/sui.StateSync/GetCheckpointContents"
def routeGetCheckpointContentsV2 : String := "/sui.StateSync/GetCheckpointContentsV2"
def routeGetCheckpointContentsDigests : String := "/sui.StateSync/GetCheckpointContentsDigests"
def routeGetCheckpointTransactions : String := "/sui.StateSync/GetCheckpointTransactions"
def routeGetCheckpointAvailability : String := "/sui.StateSync/GetCheckpointAvailability"
def routeGetKnownPeersV2 : String := "/sui.Discovery/GetKnownPeersV2"
def routeGetKnownPeersV3 : String := "/sui.Discovery/GetKnownPeersV3"
def routeSendSignatures : String := "/sui.Randomness/SendSignatures"

/-- The 8-byte Anemo version handshake frame: `anemo 0x0001 0x00`. -/
def versionFrame : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 8
  b := b.push 0x61 -- 'a'
  b := b.push 0x6E -- 'n'
  b := b.push 0x65 -- 'e'
  b := b.push 0x6D -- 'm'
  b := b.push 0x6F -- 'o'
  b := b.push 0x00
  b := b.push 0x01
  b := b.push 0x00
  return b

def checkVersionFrame (b : ByteArray) (off : Nat) : Bool :=
  off + 8 <= b.size && Fast.sameAt b off versionFrame 0 8

-- ------------------------------------------------------------------ wire types

structure Header where
  name : String
  value : String
  deriving Inhabited

structure Request where
  route : String
  headers : Array Header
  body : ByteArray
  deriving Inhabited

structure Response where
  status : Nat
  headers : Array Header
  body : ByteArray
  deriving Inhabited

-- ------------------------------------------------------------------ wire encode

def pushBe32 (out : ByteArray) (v : Nat) : ByteArray :=
  (((out.push ((v >>> 24) &&& 0xFF).toUInt8).push ((v >>> 16) &&& 0xFF).toUInt8).push
    ((v >>> 8) &&& 0xFF).toUInt8).push (v &&& 0xFF).toUInt8

@[inline] def be32 (b : ByteArray) (o : Nat) : Nat :=
  (b[o]!.toNat <<< 24) ||| (b[o + 1]!.toNat <<< 16) ||| (b[o + 2]!.toNat <<< 8) ||| b[o + 3]!.toNat

def appendFrame (out payload : ByteArray) : ByteArray :=
  let o := pushBe32 out payload.size
  payload.copySlice 0 o o.size payload.size

def pushBincodeString (out : ByteArray) (s : String) : ByteArray :=
  let bytes := s.toUTF8
  let o := Fast.push64 out bytes.size.toUInt64
  bytes.copySlice 0 o o.size bytes.size

def pushBincodeHeaders (out : ByteArray) (headers : Array Header) : ByteArray := Id.run do
  let mut o := Fast.push64 out headers.size.toUInt64
  for i in [0:headers.size] do
    let h := headers[i]!
    o := pushBincodeString o h.name
    o := pushBincodeString o h.value
  return o

def encodeRequestHeader (route : String) (headers : Array Header) : ByteArray :=
  pushBincodeHeaders (pushBincodeString (ByteArray.emptyWithCapacity 64) route) headers

def encodeResponseHeader (status : Nat) (headers : Array Header) : ByteArray :=
  pushBincodeHeaders (Fast.push16 (ByteArray.emptyWithCapacity 64) status.toUInt64) headers

def encodeRequest (route : String) (headers : Array Header) (body : ByteArray) : ByteArray :=
  let hdr := encodeRequestHeader route headers
  let out := ByteArray.emptyWithCapacity (8 + 4 + hdr.size + 4 + body.size)
  let out := versionFrame.copySlice 0 out 0 8
  let out := appendFrame out hdr
  appendFrame out body

def encodeResponse (status : Nat) (headers : Array Header) (body : ByteArray) : ByteArray :=
  let hdr := encodeResponseHeader status headers
  let out := ByteArray.emptyWithCapacity (8 + 4 + hdr.size + 4 + body.size)
  let out := versionFrame.copySlice 0 out 0 8
  let out := appendFrame out hdr
  appendFrame out body

-- ------------------------------------------------------------------ wire decode

/-- Frame read state: `state = 0` incomplete, `1` ok, `2` error. -/
structure FrameRes where
  state : Nat
  payload : ByteArray
  nextPos : Nat
  err : String
  deriving Inhabited

def nextFrame (buf : ByteArray) (pos maxFrame : Nat) : FrameRes :=
  if buf.size - pos < 4 then
    ⟨0, ByteArray.empty, pos, ""⟩
  else
    let len := be32 buf pos
    if len > maxFrame then
      ⟨2, ByteArray.empty, pos, "frame too large"⟩
    else if buf.size - pos - 4 < len then
      ⟨0, ByteArray.empty, pos, ""⟩
    else
      ⟨1, buf.extract (pos + 4) (pos + 4 + len), pos + 4 + len, ""⟩

structure StrRes where
  ok : Bool
  val : String
  nextPos : Nat
  deriving Inhabited

/-- Converts a UTF-8 validated slice `b[off .. off + len)` to `String`. -/
def stringOfSlice (b : ByteArray) (off len : Nat) : String :=
  String.fromUTF8! (b.extract off (off + len))

def readBincodeString (b : ByteArray) (pos : Nat) : StrRes :=
  if b.size - pos < 8 then
    ⟨false, "", pos⟩
  else
    let n64 := Fast.le64 b pos
    let p := pos + 8
    if n64 > (b.size - p).toUInt64 then
      ⟨false, "", pos⟩
    else
      let n := n64.toNat
      if !(Bcs.utf8Valid b p (p + n)) then
        ⟨false, "", pos⟩
      else
        ⟨true, stringOfSlice b p n, p + n⟩

structure HeadersRes where
  ok : Bool
  headers : Array Header
  nextPos : Nat
  err : String
  deriving Inhabited

def readBincodeHeaders (b : ByteArray) (pos : Nat) : HeadersRes := Id.run do
  if b.size - pos < 8 then
    return ⟨false, #[], pos, "malformed"⟩
  let n64 := Fast.le64 b pos
  let mut p := pos + 8
  if n64 > maxHeaders.toUInt64 then
    return ⟨false, #[], pos, "too many headers"⟩
  let n := n64.toNat
  if n > (b.size - p) / 16 then
    return ⟨false, #[], pos, "malformed"⟩
  let mut out : Array Header := Array.emptyWithCapacity n
  for _ in [0:n] do
    let k := readBincodeString b p
    if !k.ok then
      return ⟨false, #[], pos, "malformed"⟩
    p := k.nextPos
    let v := readBincodeString b p
    if !v.ok then
      return ⟨false, #[], pos, "malformed"⟩
    p := v.nextPos
    out := out.push ⟨k.val, v.val⟩
  return ⟨true, out, p, ""⟩

/-- Parse result: `state = 0` incomplete, `1` ok, `2` error. -/
structure ParseReqRes where
  state : Nat
  req : Request
  consumed : Nat
  err : String
  deriving Inhabited

structure ParseRespRes where
  state : Nat
  resp : Response
  consumed : Nat
  err : String
  deriving Inhabited

def emptyReq : Request := ⟨"", #[], ByteArray.empty⟩
def emptyResp : Response := ⟨0, #[], ByteArray.empty⟩

def parseRequest (buf : ByteArray) (maxFrame : Nat) : ParseReqRes :=
  if buf.size < 8 then
    ⟨0, emptyReq, 0, ""⟩
  else if !(checkVersionFrame buf 0) then
    ⟨2, emptyReq, 0, "bad version"⟩
  else
    let f1 := nextFrame buf 8 maxFrame
    if f1.state == 0 then ⟨0, emptyReq, 0, ""⟩
    else if f1.state == 2 then ⟨2, emptyReq, 0, f1.err⟩
    else
      let f2 := nextFrame buf f1.nextPos maxFrame
      if f2.state == 0 then ⟨0, emptyReq, 0, ""⟩
      else if f2.state == 2 then ⟨2, emptyReq, 0, f2.err⟩
      else
        let r := readBincodeString f1.payload 0
        if !r.ok then ⟨2, emptyReq, 0, "malformed"⟩
        else
          let hs := readBincodeHeaders f1.payload r.nextPos
          if !hs.ok then ⟨2, emptyReq, 0, hs.err⟩
          else ⟨1, ⟨r.val, hs.headers, f2.payload⟩, f2.nextPos, ""⟩

def parseResponse (buf : ByteArray) (maxFrame : Nat) : ParseRespRes :=
  if buf.size < 8 then
    ⟨0, emptyResp, 0, ""⟩
  else if !(checkVersionFrame buf 0) then
    ⟨2, emptyResp, 0, "bad version"⟩
  else
    let f1 := nextFrame buf 8 maxFrame
    if f1.state == 0 then ⟨0, emptyResp, 0, ""⟩
    else if f1.state == 2 then ⟨2, emptyResp, 0, f1.err⟩
    else
      let f2 := nextFrame buf f1.nextPos maxFrame
      if f2.state == 0 then ⟨0, emptyResp, 0, ""⟩
      else if f2.state == 2 then ⟨2, emptyResp, 0, f2.err⟩
      else if f1.payload.size < 2 then ⟨2, emptyResp, 0, "malformed"⟩
      else
        let code := (Fast.le16 f1.payload 0).toNat
        if !(validStatus code) then ⟨2, emptyResp, 0, "invalid status"⟩
        else
          let hs := readBincodeHeaders f1.payload 2
          if !hs.ok then ⟨2, emptyResp, 0, hs.err⟩
          else ⟨1, ⟨code, hs.headers, f2.payload⟩, f2.nextPos, ""⟩

-- ------------------------------------------------------------------ StateSync BCS + Snappy codecs

inductive CheckpointId where
  | latest
  | digest (d : ByteArray)
  | seq (n : UInt64)
  deriving Inhabited

def bcsSummaryRequest (id : CheckpointId) : ByteArray :=
  match id with
  | .latest => (ByteArray.emptyWithCapacity 1).push 0
  | .digest d =>
    let b := ((ByteArray.emptyWithCapacity 34).push 1).push 32
    d.copySlice 0 b 2 32
  | .seq n =>
    Fast.push64 ((ByteArray.emptyWithCapacity 9).push 2) n

def encodeSummaryRequest (id : CheckpointId) : ByteArray :=
  Snappy.compressFrame (bcsSummaryRequest id)

def encodeDigestRequest (digest : ByteArray) : ByteArray :=
  let b := (ByteArray.emptyWithCapacity 33).push 32
  Snappy.compressFrame (digest.copySlice 0 b 1 32)

def encodeSeqRequest (seq : UInt64) : ByteArray :=
  Snappy.compressFrame (Fast.push64 (ByteArray.emptyWithCapacity 8) seq)

def encodeTransactionsRequest (seq start stop : UInt64) : ByteArray :=
  let b := Fast.push64 (Fast.push64 (Fast.push64 (ByteArray.emptyWithCapacity 24) seq) start) stop
  Snappy.compressFrame b

def encodePushSummaryRequest (certifiedSummaryBcs : ByteArray) : ByteArray :=
  Snappy.compressFrame certifiedSummaryBcs

def encodeUnitRequest : ByteArray := ByteArray.empty

def decodeBody (body : ByteArray) : Snappy.Result :=
  Snappy.decompressFrame body maxDecompressed

/-- Decodes BCS `Option<T>`: `0` = malformed/trailing, `1` = None, `2` = Some(payload). -/
structure OptionRes where
  state : Nat
  payload : ByteArray
  deriving Inhabited

def optionPayload (bcs : ByteArray) : OptionRes :=
  if bcs.size == 0 then ⟨0, ByteArray.empty⟩
  else if bcs[0]! == 0 then
    if bcs.size == 1 then ⟨1, ByteArray.empty⟩ else ⟨0, ByteArray.empty⟩
  else if bcs[0]! == 1 then
    ⟨2, bcs.extract 1 bcs.size⟩
  else ⟨0, ByteArray.empty⟩

structure Availability where
  highestSyncedSummary : ByteArray
  lowestAvailableCheckpoint : UInt64
  deriving Inhabited

def splitAvailability (bcs : ByteArray) : Option Availability :=
  if bcs.size < 8 then none
  else
    let split := bcs.size - 8
    some ⟨bcs.extract 0 split, Fast.le64 bcs split⟩

-- ------------------------------------------------------------------ Discovery

def accessPublic : Nat := 0
def accessPrivate : Nat := 1
def accessTrusted : Nat := 2

def maxDiscoveryPeers : Nat := 65536
def maxDiscoveryAddresses : Nat := 64

structure SignedNodeInfo where
  peerId : ByteArray
  addresses : Array String
  timestampMs : UInt64
  accessType : Nat
  version : Nat
  signedBytes : ByteArray
  signature : ByteArray
  deriving Inhabited

/-- Verifies the peer's Ed25519 signature over `signedBytes` (ZIP-215 / fastcrypto semantics). -/
def SignedNodeInfo.verify (s : SignedNodeInfo) : Bool :=
  Ed25519Zip215.verifySlices s.peerId s.signedBytes s.signature == 0

structure KnownPeers where
  own : SignedNodeInfo
  peers : Array SignedNodeInfo
  err : String
  deriving Inhabited

def emptyNodeInfo : SignedNodeInfo :=
  ⟨ByteArray.empty, #[], 0, 0, 0, ByteArray.empty, ByteArray.empty⟩

structure DiscUleb where
  ok : Bool
  val : UInt64
  nextPos : Nat
  deriving Inhabited

def readDiscUleb (b : ByteArray) (pos : Nat) : DiscUleb := Id.run do
  let mut v : UInt64 := 0
  let mut shift : UInt64 := 0
  let mut p := pos
  repeat
    if p >= b.size then
      return ⟨false, 0, p⟩
    let byte := b[p]!
    p := p + 1
    if shift == 63 && byte > 1 then
      return ⟨false, 0, p⟩
    v := v ||| ((byte &&& 0x7F).toUInt64 <<< shift)
    if (byte &&& 0x80) == 0 then
      if byte == 0 && shift > 0 then
        return ⟨false, 0, p⟩
      return ⟨true, v, p⟩
    shift := shift + 7
    if shift > 63 then
      return ⟨false, 0, p⟩
  return ⟨false, 0, p⟩

structure AddrsRes where
  ok : Bool
  addrs : Array String
  nextPos : Nat
  err : String
  deriving Inhabited

def readAddresses (b : ByteArray) (pos : Nat) : AddrsRes := Id.run do
  let nRes := readDiscUleb b pos
  if !nRes.ok then
    return ⟨false, #[], pos, "malformed"⟩
  if nRes.val > maxDiscoveryAddresses.toUInt64 then
    return ⟨false, #[], pos, "too many"⟩
  let n := nRes.val.toNat
  let mut p := nRes.nextPos
  let mut out : Array String := Array.emptyWithCapacity n
  for _ in [0:n] do
    let lRes := readDiscUleb b p
    if !lRes.ok then
      return ⟨false, #[], pos, "malformed"⟩
    p := lRes.nextPos
    if lRes.val > (b.size - p).toUInt64 then
      return ⟨false, #[], pos, "malformed"⟩
    let len := lRes.val.toNat
    if !(Bcs.utf8Valid b p (p + len)) then
      return ⟨false, #[], pos, "malformed"⟩
    out := out.push (stringOfSlice b p len)
    p := p + len
  return ⟨true, out, p, ""⟩

structure InfoRes where
  ok : Bool
  info : SignedNodeInfo
  nextPos : Nat
  err : String
  deriving Inhabited

def readNodeInfoV1 (b : ByteArray) (pos : Nat) : InfoRes := Id.run do
  let start := pos
  if b.size - pos < 32 then
    return ⟨false, emptyNodeInfo, pos, "malformed"⟩
  let peerId := b.extract pos (pos + 32)
  let addrs := readAddresses b (pos + 32)
  if !addrs.ok then
    return ⟨false, emptyNodeInfo, pos, addrs.err⟩
  let p := addrs.nextPos
  if b.size - p < 9 then
    return ⟨false, emptyNodeInfo, pos, "malformed"⟩
  let ts := Fast.le64 b p
  let acc := b[p + 8]!.toNat
  if acc > 2 then
    return ⟨false, emptyNodeInfo, pos, "malformed"⟩
  let stop := p + 9
  return ⟨true, ⟨peerId, addrs.addrs, ts, acc, 1, b.extract start stop, ByteArray.empty⟩, stop, ""⟩

def readVersionedNodeInfo (b : ByteArray) (pos : Nat) : InfoRes := Id.run do
  let start := pos
  let tagRes := readDiscUleb b pos
  if !tagRes.ok then
    return ⟨false, emptyNodeInfo, pos, "malformed"⟩
  let tag := tagRes.val
  let mut p := tagRes.nextPos
  if tag == 0 then
    let v1 := readNodeInfoV1 b p
    if !v1.ok then
      return v1
    let info := { v1.info with signedBytes := b.extract start v1.nextPos }
    return ⟨true, info, v1.nextPos, ""⟩
  else if tag == 1 then
    let nRes := readDiscUleb b p
    if !nRes.ok then
      return ⟨false, emptyNodeInfo, pos, "malformed"⟩
    if nRes.val > 8 then
      return ⟨false, emptyNodeInfo, pos, "too many"⟩
    p := nRes.nextPos
    let mut hasP2p := false
    let mut peerId := ByteArray.empty
    let mut p2pAddrs : Array String := #[]
    for _ in [0:nRes.val.toNat] do
      let epRes := readDiscUleb b p
      if !epRes.ok then
        return ⟨false, emptyNodeInfo, pos, "malformed"⟩
      p := epRes.nextPos
      if epRes.val == 0 then
        if b.size - p < 32 then
          return ⟨false, emptyNodeInfo, pos, "malformed"⟩
        let id := b.extract p (p + 32)
        p := p + 32
        let aRes := readAddresses b p
        if !aRes.ok then
          return ⟨false, emptyNodeInfo, pos, aRes.err⟩
        p := aRes.nextPos
        if !hasP2p then
          hasP2p := true
          peerId := id
          p2pAddrs := aRes.addrs
      else if epRes.val == 1 then
        if b.size - p < 32 then
          return ⟨false, emptyNodeInfo, pos, "malformed"⟩
        p := p + 32
        let aRes := readAddresses b p
        if !aRes.ok then
          return ⟨false, emptyNodeInfo, pos, aRes.err⟩
        p := aRes.nextPos
      else
        return ⟨false, emptyNodeInfo, pos, "malformed"⟩
    if !hasP2p then
      return ⟨false, emptyNodeInfo, pos, "malformed"⟩
    if b.size - p < 9 then
      return ⟨false, emptyNodeInfo, pos, "malformed"⟩
    let ts := Fast.le64 b p
    let acc := b[p + 8]!.toNat
    if acc > 2 then
      return ⟨false, emptyNodeInfo, pos, "malformed"⟩
    let stop := p + 9
    return ⟨true, ⟨peerId, p2pAddrs, ts, acc, 2, b.extract start stop, ByteArray.empty⟩, stop, ""⟩
  else
    return ⟨false, emptyNodeInfo, pos, "malformed"⟩

def readEnvelope (b : ByteArray) (pos : Nat) (versioned : Bool) : InfoRes :=
  let r := if versioned then readVersionedNodeInfo b pos else readNodeInfoV1 b pos
  if !r.ok then r
  else if b.size - r.nextPos < 64 then ⟨false, emptyNodeInfo, pos, "malformed"⟩
  else
    let sig := b.extract r.nextPos (r.nextPos + 64)
    ⟨true, { r.info with signature := sig }, r.nextPos + 64, ""⟩

/-- Decodes BCS of `GetKnownPeersResponseV2` (`versioned = false`) or `V3` (`versioned = true`). -/
def decodeKnownPeers (bcs : ByteArray) (versioned : Bool) : KnownPeers := Id.run do
  let ownRes := readEnvelope bcs 0 versioned
  if !ownRes.ok then
    return ⟨emptyNodeInfo, #[], ownRes.err⟩
  let nRes := readDiscUleb bcs ownRes.nextPos
  if !nRes.ok then
    return ⟨emptyNodeInfo, #[], "malformed"⟩
  if nRes.val > maxDiscoveryPeers.toUInt64 then
    return ⟨emptyNodeInfo, #[], "too many"⟩
  let n := nRes.val.toNat
  let mut p := nRes.nextPos
  let mut peers : Array SignedNodeInfo := Array.emptyWithCapacity n
  for _ in [0:n] do
    let r := readEnvelope bcs p versioned
    if !r.ok then
      return ⟨emptyNodeInfo, #[], r.err⟩
    peers := peers.push r.info
    p := r.nextPos
  if p != bcs.size then
    return ⟨emptyNodeInfo, #[], "trailing bytes"⟩
  return ⟨ownRes.info, peers, ""⟩

/-- Decodes a single `SignedVersionedNodeInfo` (as in `GetKnownPeersRequestV3`). -/
def decodeSignedVersionedInfo (bcs : ByteArray) : Option SignedNodeInfo :=
  let r := readEnvelope bcs 0 true
  if r.ok && r.nextPos == bcs.size then some r.info else none

-- ------------------------------------------------------------------ Multiaddr parsing

inductive DialAddr where
  | ip4 (ip : UInt32) (port : UInt16)
  | ip6 (host : String) (port : UInt16)
  | dns (host : String) (port : UInt16)
  deriving Inhabited

def parsePortAt (b : ByteArray) (start stop : Nat) : Option UInt16 := Id.run do
  if start >= stop || stop - start > 5 then
    return none
  let mut v : Nat := 0
  for i in [start:stop] do
    let c := b[i]!
    if c < 48 || c > 57 then
      return none
    v := v * 10 + (c - 48).toNat
  if v > 65535 then
    return none
  return some v.toUInt16

def parseIpv4Strict (b : ByteArray) (start stop : Nat) : Option UInt32 := Id.run do
  let mut ip : UInt32 := 0
  let mut part : UInt32 := 0
  let mut digits := 0
  let mut dots := 0
  for i in [start:stop] do
    let c := b[i]!
    if c >= 48 && c <= 57 then
      if digits > 0 && part == 0 then
        return none
      part := part * 10 + (c - 48).toUInt32
      digits := digits + 1
      if part > 255 || digits > 3 then
        return none
    else if c == 46 && digits > 0 && dots < 3 then
      ip := (ip <<< 8) ||| part
      part := 0
      digits := 0
      dots := dots + 1
    else
      return none
  if dots != 3 || digits == 0 then
    return none
  return some ((ip <<< 8) ||| part)

def isHexByte (c : UInt8) : Bool :=
  (c >= 48 && c <= 57) || (c >= 65 && c <= 70) || (c >= 97 && c <= 102)

def looksLikeIpv6 (b : ByteArray) (start stop : Nat) : Bool := Id.run do
  if start >= stop then
    return false
  let mut colons := 0
  for i in [start:stop] do
    let c := b[i]!
    if c == 58 then
      colons := colons + 1
    else if !(isHexByte c) && c != 46 then
      return false
  return colons >= 2

def eqAsciiAt (b : ByteArray) (start stop : Nat) (s : String) : Bool :=
  let t := s.toUTF8
  stop - start == t.size && Fast.sameAt b start t 0 t.size

/-- Parses `/ip4/<a>/udp/<port>`, `/ip6/<a>/udp/<port>`, or `/dns/<name>/udp/<port>`. -/
def parseMultiaddr (text : String) : Option DialAddr := Id.run do
  let b := text.toUTF8
  if b.size == 0 || b[0]! != 47 then
    return none
  -- split into 4 components after leading '/'
  let mut starts : Array Nat := Array.emptyWithCapacity 5
  let mut stops : Array Nat := Array.emptyWithCapacity 5
  let mut cur := 1
  for i in [1:b.size + 1] do
    if i == b.size || b[i]! == 47 then
      starts := starts.push cur
      stops := stops.push i
      cur := i + 1
  if starts.size < 4 then
    return none
  let p0 := starts[0]!
  let e0 := stops[0]!
  let p1 := starts[1]!
  let e1 := stops[1]!
  let p2 := starts[2]!
  let e2 := stops[2]!
  let p3 := starts[3]!
  let e3 := stops[3]!
  if !(eqAsciiAt b p2 e2 "udp") then
    return none
  match parsePortAt b p3 e3 with
  | none => return none
  | some port =>
    if eqAsciiAt b p0 e0 "ip4" then
      match parseIpv4Strict b p1 e1 with
      | none => return none
      | some ip => return some (.ip4 ip port)
    else if eqAsciiAt b p0 e0 "ip6" then
      if looksLikeIpv6 b p1 e1 then
        return some (.ip6 (stringOfSlice b p1 (e1 - p1)) port)
      else
        return none
    else if eqAsciiAt b p0 e0 "dns" then
      if p1 < e1 then
        return some (.dns (stringOfSlice b p1 (e1 - p1)) port)
      else
        return none
    else
      return none

end AnemoWire
