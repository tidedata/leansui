import Fast
import Encoding.Bcs
import Net.Quic
import Net.Http2

/-!
# RFC 9114 HTTP/3, RFC 9204 QPACK (Static Table Mode) & WebTransport Framing (`Net.Http3`)

Pure-Lean 4 sans-I/O implementation matching `zui/src/serve/native/{h3,qpack}.zig` and
`zui/docs/NATIVE-PROTOCOL.md` §1.2:

- **HTTP/3 Frame Codec (RFC 9114 §7.2):**
  `DATA` (`0x00`), `HEADERS` (`0x01`), `CANCEL_PUSH` (`0x03`), `SETTINGS` (`0x04`),
  `PUSH_PROMISE` (`0x05`), `GOAWAY` (`0x07`), `MAX_PUSH_ID` (`0x0d`), and
  `WEBTRANSPORT_STREAM` (`0x41`), built directly on `Quic.pushVarint` / `Quic.readVarint`
  with strict length/EOF rejection.
- **HTTP/3 `SETTINGS` Codec (RFC 9114 §7.2.4):**
  Encodes/decodes `(id, value)` varint pairs including `SETTINGS_QPACK_MAX_TABLE_CAPACITY` (`0x01`),
  `SETTINGS_MAX_FIELD_SECTION_SIZE` (`0x06`), `SETTINGS_QPACK_BLOCKED_STREAMS` (`0x07`),
  `SETTINGS_ENABLE_CONNECT_PROTOCOL` (`0x08`), `SETTINGS_H3_DATAGRAM` (`0x33`),
  `SETTINGS_ENABLE_WEBTRANSPORT` (`0x2b603742`), and `SETTINGS_WEBTRANSPORT_MAX_SESSIONS`
  (`0xc671706a`), rejecting forbidden HTTP/2 settings (`0x02..0x05`) and duplicate setting IDs.
- **RFC 9204 QPACK (0-Dynamic-Table Mode):**
  Complete 99-entry Appendix A static table, RFC 9204 §4.1.1 / RFC 7541 §5.1 prefix-integer
  codec, literal/indexed/name-ref header block encode/decode with `RIC = 0, Base = 0` and
  RFC 7541 Appendix B Huffman string decoding (`Net.Http2.huffmanDecode`).
- **Unidirectional Stream Headers & WebTransport Framing:**
  Control (`0x00`), Push (`0x01`), QPACK Encoder (`0x02`), QPACK Decoder (`0x03`),
  WebTransport Uni (`0x54 || session_id`), WebTransport Bidi (`0x41 || session_id`),
  session capsules (`CLOSE_WEBTRANSPORT_SESSION = 0x2843`), extended CONNECT validation,
  and draft-ietf-webtrans-http3 error code mapping.
-/

namespace Net.Http3

-- ============================================================================
-- RFC 9114 Frame Types, Stream Types, Settings & Error Codes
-- ============================================================================

-- HTTP/3 Frame Types (RFC 9114 §7.2 + draft-ietf-webtrans-http3)
def frameData : UInt64 := 0x00
def frameHeaders : UInt64 := 0x01
def frameCancelPush : UInt64 := 0x03
def frameSettings : UInt64 := 0x04
def framePushPromise : UInt64 := 0x05
def frameGoaway : UInt64 := 0x07
def frameMaxPushId : UInt64 := 0x0d
def frameWebTransportStream : UInt64 := 0x41

-- HTTP/3 Unidirectional Stream Types (RFC 9114 §6.2 + WebTransport)
def streamTypeControl : UInt64 := 0x00
def streamTypePush : UInt64 := 0x01
def streamTypeQpackEncoder : UInt64 := 0x02
def streamTypeQpackDecoder : UInt64 := 0x03
def streamTypeWebTransportUni : UInt64 := 0x54

-- HTTP/3 SETTINGS Identifiers (RFC 9114 §7.2.4.1, RFC 9204, RFC 9220, RFC 9297, WebTransport)
def settingQpackMaxTableCapacity : UInt64 := 0x01
def settingMaxFieldSectionSize : UInt64 := 0x06
def settingQpackBlockedStreams : UInt64 := 0x07
def settingEnableConnectProtocol : UInt64 := 0x08
def settingH3Datagram : UInt64 := 0x33
def settingEnableWebTransport : UInt64 := 0x2b603742
def settingWebTransportMaxSessions : UInt64 := 0xc671706a

-- WebTransport Capsules (RFC 9297 / draft-ietf-webtrans-http3)
def capsuleCloseSession : UInt64 := 0x2843
def capsuleDrainSession : UInt64 := 0x78ae

-- HTTP/3 Application Error Codes (RFC 9114 §8.1)
def errNoError : UInt64 := 0x100
def errGeneralProtocol : UInt64 := 0x101
def errInternal : UInt64 := 0x102
def errStreamCreation : UInt64 := 0x103
def errClosedCriticalStream : UInt64 := 0x104
def errFrameUnexpected : UInt64 := 0x105
def errFrame : UInt64 := 0x106
def errId : UInt64 := 0x108
def errSettings : UInt64 := 0x109
def errMissingSettings : UInt64 := 0x10a
def errMessage : UInt64 := 0x10e
def errQpackDecompression : UInt64 := 0x200

/-- Maximum field section bytes accepted by QPACK decoder. -/
def maxFieldSectionSize : Nat := 16384

/-- Default WebTransport path for `zui/1`. -/
def zuiWtPath : String := "/zui/1"

/-- RFC 9114 reserved (GREASE) identifier check: `0x1f * N + 0x21`. -/
def isReservedId (v : UInt64) : Bool :=
  v >= 0x21 && (v - 0x21) % 0x1f == 0

/-- WebTransport application error code `e` mapped to an HTTP/3 error code
(`0x52e4a40fa8db + e + floor(e / 0x1e)`, skipping reserved GREASE code points). -/
def wtErrorCode (e : UInt64) : UInt64 :=
  0x52e4a40fa8db + e + e / 0x1e

/-- RFC 9114 §7.2.4.1 forbids HTTP/2 setting identifiers `0x02..0x05`. -/
def isForbiddenH2Setting (id : UInt64) : Bool :=
  id == 0x02 || id == 0x03 || id == 0x04 || id == 0x05

-- ============================================================================
-- HTTP/3 Frame Codec (RFC 9114 §7.1)
-- ============================================================================

/-- An HTTP/3 wire frame: `varint(frameType) || varint(payload.size) || payload`. -/
structure H3Frame where
  frameType : UInt64
  payload : ByteArray
  deriving Inhabited

/-- Appends an encoded `H3Frame` onto `out`. -/
def pushFrame (out : ByteArray) (f : H3Frame) : ByteArray :=
  Quic.pushVarint (Quic.pushVarint out f.frameType) f.payload.size.toUInt64 ++ f.payload

/-- Encodes an `H3Frame` into a fresh `ByteArray`. -/
def encodeFrame (f : H3Frame) : ByteArray :=
  pushFrame ByteArray.empty f

/-- Decodes one `H3Frame` starting at `pos` in `buf`, strictly rejecting truncated headers or payloads. -/
def decodeFrame (buf : ByteArray) (pos : Nat) : Option (H3Frame × Nat) :=
  let rType := Quic.readVarint buf pos
  if !rType.ok then none
  else
    let rLen := Quic.readVarint buf rType.nextPos
    if !rLen.ok then none
    else
      let payloadLen := rLen.val.toNat
      if payloadLen > buf.size - rLen.nextPos then none
      else
        let endPos := rLen.nextPos + payloadLen
        some (⟨rType.val, buf.extract rLen.nextPos endPos⟩, endPos)

/-- Encodes an HTTP/3 `DATA` frame (`0x00`). -/
def encodeDataFrame (data : ByteArray) : ByteArray :=
  encodeFrame ⟨frameData, data⟩

/-- Encodes an HTTP/3 `HEADERS` frame (`0x01`) from a QPACK field section. -/
def encodeHeadersFrame (fieldSection : ByteArray) : ByteArray :=
  encodeFrame ⟨frameHeaders, fieldSection⟩

/-- Encodes an HTTP/3 `GOAWAY` frame (`0x07`) carrying a varint stream/push ID. -/
def encodeGoawayFrame (id : UInt64) : ByteArray :=
  encodeFrame ⟨frameGoaway, Quic.pushVarint ByteArray.empty id⟩

/-- Decodes an HTTP/3 `GOAWAY` frame payload into its varint ID, rejecting trailing bytes. -/
def decodeGoawayPayload (payload : ByteArray) : Option UInt64 :=
  let r := Quic.readVarint payload 0
  if r.ok && r.nextPos == payload.size then some r.val else none

-- ============================================================================
-- HTTP/3 SETTINGS Payload Codec (RFC 9114 §7.2.4)
-- ============================================================================

/-- One HTTP/3 `SETTINGS` key-value entry. -/
structure H3Setting where
  id : UInt64
  value : UInt64
  deriving Inhabited

/-- Standard `zui/1` WebTransport server `SETTINGS` (matching `zui/src/serve/native/h3.zig`). -/
def defaultWebTransportSettings : Array H3Setting := #[
  ⟨settingQpackMaxTableCapacity, 0⟩,
  ⟨settingQpackBlockedStreams, 0⟩,
  ⟨settingEnableConnectProtocol, 1⟩,
  ⟨settingH3Datagram, 1⟩,
  ⟨settingEnableWebTransport, 1⟩,
  ⟨settingWebTransportMaxSessions, 1⟩
]

/-- True iff `id` already appears in `settings`. -/
def hasSettingIdAux (settings : Array H3Setting) (id : UInt64) (idx : Nat) (rem : Nat) : Bool :=
  if rem < 1 then false
  else if idx >= settings.size then false
  else if settings[idx]!.id == id then true
  else hasSettingIdAux settings id (idx + 1) (rem - 1)

def hasSettingId (settings : Array H3Setting) (id : UInt64) : Bool :=
  hasSettingIdAux settings id 0 settings.size

/-- Looks up the value of setting `id` in a decoded `SETTINGS` array. -/
def getSetting (settings : Array H3Setting) (id : UInt64) : Option UInt64 := Id.run do
  for i in [0:settings.size] do
    let s := settings[i]!
    if s.id == id then
      return some s.value
  return none

/-- Encodes an array of `H3Setting` pairs as a `SETTINGS` frame payload. -/
def encodeSettingsPayloadAux (settings : Array H3Setting) (idx : Nat) (acc : ByteArray) (rem : Nat) : ByteArray :=
  if rem < 1 then acc
  else if idx >= settings.size then acc
  else
    let s := settings[idx]!
    let acc1 := Quic.pushVarint (Quic.pushVarint acc s.id) s.value
    encodeSettingsPayloadAux settings (idx + 1) acc1 (rem - 1)

def encodeSettingsPayload (settings : Array H3Setting) : ByteArray :=
  encodeSettingsPayloadAux settings 0 ByteArray.empty settings.size

/-- Encodes a complete HTTP/3 `SETTINGS` frame (`0x04`). -/
def encodeSettingsFrame (settings : Array H3Setting) : ByteArray :=
  encodeFrame ⟨frameSettings, encodeSettingsPayload settings⟩

/-- Structurally recursive `SETTINGS` payload decoder rejecting truncated pairs,
forbidden HTTP/2 settings (`0x02..0x05`), and duplicate setting IDs (RFC 9114 §7.2.4). -/
def decodeSettingsPayloadAux (payload : ByteArray) (pos : Nat) (acc : Array H3Setting)
    (fuel : Nat) : Option (Array H3Setting) :=
  if fuel < 1 then
    if pos == payload.size then some acc else none
  else if pos >= payload.size then
    if pos == payload.size then some acc else none
  else
    let rk := Quic.readVarint payload pos
    if !rk.ok then none
    else if isForbiddenH2Setting rk.val then none
    else if hasSettingId acc rk.val then none
    else
      let rv := Quic.readVarint payload rk.nextPos
      if !rv.ok then none
      else decodeSettingsPayloadAux payload rv.nextPos (acc.push ⟨rk.val, rv.val⟩) (fuel - 1)

/-- Decodes an HTTP/3 `SETTINGS` payload, returning `none` on truncation, forbidden HTTP/2 IDs,
or duplicate setting IDs. -/
def decodeSettingsPayload (payload : ByteArray) : Option (Array H3Setting) :=
  decodeSettingsPayloadAux payload 0 #[] payload.size

-- ============================================================================
-- Unidirectional Stream Type Headers & WebTransport Stream Framing
-- ============================================================================

/-- Classification of an HTTP/3 unidirectional stream type header. -/
inductive UniStreamKind where
  | control
  | push
  | qpackEncoder
  | qpackDecoder
  | webTransportUni
  | unknown (rawType : UInt64)
  deriving Inhabited

def classifyUniStreamType (ty : UInt64) : UniStreamKind :=
  if ty == streamTypeControl then .control
  else if ty == streamTypePush then .push
  else if ty == streamTypeQpackEncoder then .qpackEncoder
  else if ty == streamTypeQpackDecoder then .qpackDecoder
  else if ty == streamTypeWebTransportUni then .webTransportUni
  else .unknown ty

/-- Encodes an HTTP/3 unidirectional stream type header varint. -/
def encodeUniStreamHeader (streamType : UInt64) : ByteArray :=
  Quic.pushVarint ByteArray.empty streamType

/-- Decodes an HTTP/3 unidirectional stream type header varint at `pos`. -/
def decodeUniStreamHeader (buf : ByteArray) (pos : Nat) : Option (UniStreamKind × Nat) :=
  let r := Quic.readVarint buf pos
  if !r.ok then none
  else some (classifyUniStreamType r.val, r.nextPos)

/-- Encodes a WebTransport unidirectional stream prefix: `varint(0x54) || varint(sessionId)`. -/
def encodeWtUniHeader (sessionId : UInt64) : ByteArray :=
  Quic.pushVarint (Quic.pushVarint ByteArray.empty streamTypeWebTransportUni) sessionId

/-- Decodes a WebTransport unidirectional stream prefix (`0x54 || sessionId`) at `pos`. -/
def decodeWtUniHeader (buf : ByteArray) (pos : Nat) : Option (UInt64 × Nat) :=
  let rType := Quic.readVarint buf pos
  if !rType.ok || rType.val != streamTypeWebTransportUni then none
  else
    let rSid := Quic.readVarint buf rType.nextPos
    if !rSid.ok then none
    else some (rSid.val, rSid.nextPos)

/-- Encodes a WebTransport bidirectional stream prefix: `varint(0x41) || varint(sessionId)`. -/
def encodeWtBidiHeader (sessionId : UInt64) : ByteArray :=
  Quic.pushVarint (Quic.pushVarint ByteArray.empty frameWebTransportStream) sessionId

/-- Decodes a WebTransport bidirectional stream prefix (`0x41 || sessionId`) at `pos`. -/
def decodeWtBidiHeader (buf : ByteArray) (pos : Nat) : Option (UInt64 × Nat) :=
  let rType := Quic.readVarint buf pos
  if !rType.ok || rType.val != frameWebTransportStream then none
  else
    let rSid := Quic.readVarint buf rType.nextPos
    if !rSid.ok then none
    else some (rSid.val, rSid.nextPos)

/-- Encodes a `CLOSE_WEBTRANSPORT_SESSION` capsule (`0x2843 || len || u32be(code) || msg`). -/
def encodeCloseSessionCapsule (errCode : UInt32) (msg : String) : ByteArray :=
  let msgBytes := msg.toUTF8
  let body := Net.Http2.pushU32BE ByteArray.empty errCode ++ msgBytes
  Quic.pushVarint (Quic.pushVarint ByteArray.empty capsuleCloseSession) body.size.toUInt64 ++ body

/-- Decodes a `CLOSE_WEBTRANSPORT_SESSION` capsule starting at `pos`. -/
def decodeCloseSessionCapsule (buf : ByteArray) (pos : Nat) : Option (UInt32 × String × Nat) :=
  let rType := Quic.readVarint buf pos
  if !rType.ok || rType.val != capsuleCloseSession then none
  else
    let rLen := Quic.readVarint buf rType.nextPos
    if !rLen.ok then none
    else
      let bodyLen := rLen.val.toNat
      if bodyLen < 4 || bodyLen > buf.size - rLen.nextPos then none
      else
        let code := Net.Http2.readU32BE buf rLen.nextPos
        let msgStart := rLen.nextPos + 4
        let msgEnd := rLen.nextPos + bodyLen
        if !(Bcs.utf8Valid buf msgStart msgEnd) then none
        else
          let msg := String.fromUTF8! (buf.extract msgStart msgEnd)
          some (code, msg, msgEnd)

-- ============================================================================
-- RFC 9204 QPACK: Prefix Integers, Static Table (99 entries) & Field Sections
-- ============================================================================

/-- One decoded or encoded HTTP/3 QPACK header field. -/
structure QpackHeader where
  name : String
  value : String
  deriving Inhabited

/-- Complete RFC 9204 Appendix A QPACK static table (99 entries, indices `0..98`). -/
def qpackStaticTable : Array QpackHeader := #[
  ⟨":authority", ""⟩,
  ⟨":path", "/"⟩,
  ⟨"age", "0"⟩,
  ⟨"content-disposition", ""⟩,
  ⟨"content-length", "0"⟩,
  ⟨"cookie", ""⟩,
  ⟨"date", ""⟩,
  ⟨"etag", ""⟩,
  ⟨"if-modified-since", ""⟩,
  ⟨"if-none-match", ""⟩,
  ⟨"last-modified", ""⟩,
  ⟨"link", ""⟩,
  ⟨"location", ""⟩,
  ⟨"referer", ""⟩,
  ⟨"set-cookie", ""⟩,
  ⟨":method", "CONNECT"⟩,
  ⟨":method", "DELETE"⟩,
  ⟨":method", "GET"⟩,
  ⟨":method", "HEAD"⟩,
  ⟨":method", "OPTIONS"⟩,
  ⟨":method", "POST"⟩,
  ⟨":method", "PUT"⟩,
  ⟨":scheme", "http"⟩,
  ⟨":scheme", "https"⟩,
  ⟨":status", "103"⟩,
  ⟨":status", "200"⟩,
  ⟨":status", "304"⟩,
  ⟨":status", "404"⟩,
  ⟨":status", "503"⟩,
  ⟨"accept", "*/*"⟩,
  ⟨"accept", "application/dns-message"⟩,
  ⟨"accept-encoding", "gzip, deflate, br"⟩,
  ⟨"accept-ranges", "bytes"⟩,
  ⟨"access-control-allow-headers", "cache-control"⟩,
  ⟨"access-control-allow-headers", "content-type"⟩,
  ⟨"access-control-allow-origin", "*"⟩,
  ⟨"cache-control", "max-age=0"⟩,
  ⟨"cache-control", "max-age=2592000"⟩,
  ⟨"cache-control", "max-age=604800"⟩,
  ⟨"cache-control", "no-cache"⟩,
  ⟨"cache-control", "no-store"⟩,
  ⟨"cache-control", "public, max-age=31536000"⟩,
  ⟨"content-encoding", "br"⟩,
  ⟨"content-encoding", "gzip"⟩,
  ⟨"content-type", "application/dns-message"⟩,
  ⟨"content-type", "application/javascript"⟩,
  ⟨"content-type", "application/json"⟩,
  ⟨"content-type", "application/x-www-form-urlencoded"⟩,
  ⟨"content-type", "image/gif"⟩,
  ⟨"content-type", "image/jpeg"⟩,
  ⟨"content-type", "image/png"⟩,
  ⟨"content-type", "text/css"⟩,
  ⟨"content-type", "text/html; charset=utf-8"⟩,
  ⟨"content-type", "text/plain"⟩,
  ⟨"content-type", "text/plain;charset=utf-8"⟩,
  ⟨"range", "bytes=0-"⟩,
  ⟨"strict-transport-security", "max-age=31536000"⟩,
  ⟨"strict-transport-security", "max-age=31536000; includesubdomains"⟩,
  ⟨"strict-transport-security", "max-age=31536000; includesubdomains; preload"⟩,
  ⟨"vary", "accept-encoding"⟩,
  ⟨"vary", "origin"⟩,
  ⟨"x-content-type-options", "nosniff"⟩,
  ⟨"x-xss-protection", "1; mode=block"⟩,
  ⟨":status", "100"⟩,
  ⟨":status", "204"⟩,
  ⟨":status", "206"⟩,
  ⟨":status", "302"⟩,
  ⟨":status", "400"⟩,
  ⟨":status", "403"⟩,
  ⟨":status", "421"⟩,
  ⟨":status", "425"⟩,
  ⟨":status", "500"⟩,
  ⟨"accept-language", ""⟩,
  ⟨"access-control-allow-credentials", "FALSE"⟩,
  ⟨"access-control-allow-credentials", "TRUE"⟩,
  ⟨"access-control-allow-headers", "*"⟩,
  ⟨"access-control-allow-methods", "get"⟩,
  ⟨"access-control-allow-methods", "get, post, options"⟩,
  ⟨"access-control-allow-methods", "options"⟩,
  ⟨"access-control-expose-headers", "content-length"⟩,
  ⟨"access-control-request-headers", "content-type"⟩,
  ⟨"access-control-request-method", "get"⟩,
  ⟨"access-control-request-method", "post"⟩,
  ⟨"alt-svc", "clear"⟩,
  ⟨"authorization", ""⟩,
  ⟨"content-security-policy", "script-src 'none'; object-src 'none'; base-uri 'none'"⟩,
  ⟨"early-data", "1"⟩,
  ⟨"expect-ct", ""⟩,
  ⟨"forwarded", ""⟩,
  ⟨"if-range", ""⟩,
  ⟨"origin", ""⟩,
  ⟨"purpose", "prefetch"⟩,
  ⟨"server", ""⟩,
  ⟨"timing-allow-origin", "*"⟩,
  ⟨"upgrade-insecure-requests", "1"⟩,
  ⟨"user-agent", ""⟩,
  ⟨"x-forwarded-for", ""⟩,
  ⟨"x-frame-options", "deny"⟩,
  ⟨"x-frame-options", "sameorigin"⟩
]

/-- Continuation-byte encoder for RFC 9204 §4.1.1 / RFC 7541 §5.1 prefix integers.
Structurally recursive on `fuel` (9 continuation bytes cover all values `< 2^63`). -/
def pushPrefixIntCont (out : ByteArray) (v : Nat) (fuel : Nat) : ByteArray :=
  if fuel < 1 then out.push (v % 128).toUInt8
  else if v < 128 then out.push v.toUInt8
  else pushPrefixIntCont (out.push ((v % 128) + 128).toUInt8) (v / 128) (fuel - 1)

/-- Encodes an RFC 9204 prefix integer (`1 ≤ prefixBits ≤ 8`) with upper flag bits `firstBits`. -/
def pushPrefixInt (out : ByteArray) (firstBits : UInt8) (prefixBits : Nat) (val : Nat) : ByteArray :=
  let maxP : Nat := (1 <<< prefixBits) - 1
  if val < maxP then
    out.push (firstBits ||| val.toUInt8)
  else
    pushPrefixIntCont (out.push (firstBits ||| maxP.toUInt8)) (val - maxP) 9

/-- Continuation-byte decoder for RFC 9204 prefix integers. -/
def readPrefixIntCont (buf : ByteArray) (pos : Nat) (acc : Nat) (mul : Nat) (fuel : Nat) : Option (Nat × Nat) :=
  if fuel < 1 then none
  else if pos >= buf.size then none
  else
    let b := buf[pos]!
    let lo := (b &&& 0x7f).toNat
    let nextAcc := acc + lo * mul
    if (b &&& 0x80) == 0 then
      some (nextAcc, pos + 1)
    else
      readPrefixIntCont buf (pos + 1) nextAcc (mul * 128) (fuel - 1)

/-- Decodes an RFC 9204 prefix integer (`1 ≤ prefixBits ≤ 8`) starting at `pos` in `buf`. -/
def readPrefixInt (buf : ByteArray) (pos : Nat) (prefixBits : Nat) : Option (Nat × Nat) :=
  if pos >= buf.size || prefixBits == 0 || prefixBits > 8 then none
  else
    let maxP : Nat := (1 <<< prefixBits) - 1
    let mask : UInt8 := maxP.toUInt8
    let v : Nat := (buf[pos]! &&& mask).toNat
    if v < maxP then
      some (v, pos + 1)
    else
      readPrefixIntCont buf (pos + 1) maxP 1 10

/-- Encodes a plain (non-Huffman) QPACK string literal with length prefix width `prefixBits`. -/
def pushQpackString (out : ByteArray) (firstBits : UInt8) (prefixBits : Nat) (s : String) : ByteArray :=
  let raw := s.toUTF8
  pushPrefixInt out firstBits prefixBits raw.size ++ raw

/-- Decodes a QPACK string literal (supporting both plain and RFC 7541 Huffman encoding). -/
def readQpackString (buf : ByteArray) (pos : Nat) (prefixBits : Nat) : Option (String × Nat) :=
  if pos >= buf.size || prefixBits == 0 || prefixBits > 7 then none
  else
    let isHuff := ((buf[pos]! >>> prefixBits.toUInt8) &&& 1) == 1
    match readPrefixInt buf pos prefixBits with
    | none => none
    | some (len, p1) =>
      if len > buf.size - p1 then none
      else
        let raw := buf.extract p1 (p1 + len)
        if !isHuff then
          if !(Bcs.utf8Valid buf p1 (p1 + len)) then none
          else some (String.fromUTF8! raw, p1 + len)
        else
          match Net.Http2.huffmanDecode raw with
          | none => none
          | some dec =>
            if !(Bcs.utf8Valid dec 0 dec.size) then none
            else some (String.fromUTF8! dec, p1 + len)

/-- Looks up an exact `(name, value)` match and a `name`-only match in `qpackStaticTable`. -/
def findStaticMatch (name value : String) : Option Nat × Option Nat := Id.run do
  let mut exactIdx : Option Nat := none
  let mut nameIdx : Option Nat := none
  for i in [0:qpackStaticTable.size] do
    let e := qpackStaticTable[i]!
    if e.name == name then
      if nameIdx.isNone then
        nameIdx := some i
      if e.value == value then
        exactIdx := some i
        break
  return (exactIdx, nameIdx)

/-- Encodes a single `QpackHeader` in 0-dynamic-table mode (static indexed, static name ref, or literal). -/
def pushQpackHeader (out : ByteArray) (h : QpackHeader) : ByteArray :=
  let (exactIdx, nameIdx) := findStaticMatch h.name h.value
  match exactIdx with
  | some i =>
    -- Indexed field line (static): `1 1 index(6)` -> firstBits = 0xC0
    pushPrefixInt out 0xC0 6 i
  | none =>
    match nameIdx with
    | some i =>
      -- Literal with static name reference: `0 1 0 1 index(4)` -> firstBits = 0x50, then H=0 value(7)
      let out1 := pushPrefixInt out 0x50 4 i
      pushQpackString out1 0x00 7 h.value
    | none =>
      -- Literal with literal name: `0 0 1 0 0 len(3)` -> firstBits = 0x20, then H=0 value(7)
      let out1 := pushQpackString out 0x20 3 h.name
      pushQpackString out1 0x00 7 h.value

/-- Encodes a QPACK header block (field section) in 0-dynamic-table mode (`RIC = 0, Base = 0`). -/
def encodeHeaderBlock (headers : Array QpackHeader) : ByteArray := Id.run do
  let mut out := (ByteArray.emptyWithCapacity 128).push 0x00 |>.push 0x00
  for i in [0:headers.size] do
    out := pushQpackHeader out headers[i]!
  return out

/-- Structurally recursive QPACK field line decoder (0-dynamic-table mode). -/
def decodeHeaderLinesAux (block : ByteArray) (pos : Nat) (acc : Array QpackHeader)
    (fuel : Nat) : Option (Array QpackHeader) :=
  if fuel < 1 then
    if pos == block.size then some acc else none
  else if pos >= block.size then
    if pos == block.size then some acc else none
  else
    let b := block[pos]!
    if (b &&& 0x80) != 0 then
      -- Indexed field line: `1 T index(6)`; T=1 required (static table only)
      if (b &&& 0x40) == 0 then none
      else
        match readPrefixInt block pos 6 with
        | none => none
        | some (idx, p1) =>
          if idx >= qpackStaticTable.size then none
          else decodeHeaderLinesAux block p1 (acc.push qpackStaticTable[idx]!) (fuel - 1)
    else if (b &&& 0x40) != 0 then
      -- Literal with name reference: `0 1 N T index(4)`; T=1 required
      if (b &&& 0x10) == 0 then none
      else
        match readPrefixInt block pos 4 with
        | none => none
        | some (idx, p1) =>
          if idx >= qpackStaticTable.size then none
          else
            match readQpackString block p1 7 with
            | none => none
            | some (val, p2) =>
              let e := qpackStaticTable[idx]!
              decodeHeaderLinesAux block p2 (acc.push ⟨e.name, val⟩) (fuel - 1)
    else if (b &&& 0x20) != 0 then
      -- Literal with literal name: `0 0 1 N H len(3)`
      match readQpackString block pos 3 with
      | none => none
      | some (name, p1) =>
        match readQpackString block p1 7 with
        | none => none
        | some (val, p2) =>
          decodeHeaderLinesAux block p2 (acc.push ⟨name, val⟩) (fuel - 1)
    else
      -- Post-base dynamic references (`0001xxxx` / `0000xxxx`) forbidden in 0-dynamic-table mode
      none

/-- Decodes a QPACK encoded field section in 0-dynamic-table mode (`RIC = 0, Base = 0`).
Strictly rejects nonzero Required Insert Count, nonzero Delta Base, dynamic table references,
out-of-range static indices, malformed strings, and oversized sections. -/
def decodeHeaderBlock (block : ByteArray) : Option (Array QpackHeader) :=
  if block.size > maxFieldSectionSize then none
  else
    match readPrefixInt block 0 8 with
    | none => none
    | some (ric, p1) =>
      if ric != 0 then none
      else
        match readPrefixInt block p1 7 with
        | none => none
        | some (deltaBase, p2) =>
          if deltaBase != 0 then none
          else decodeHeaderLinesAux block p2 #[] (block.size - p2)

/-- Returns the first header value matching `name` (exact lowercase wire name). -/
def getHeader (headers : Array QpackHeader) (name : String) : Option String := Id.run do
  for i in [0:headers.size] do
    let h := headers[i]!
    if h.name == name then
      return some h.value
  return none

-- ============================================================================
-- WebTransport Extended CONNECT Session Helpers (RFC 9220 + draft-ietf-webtrans-http3)
-- ============================================================================

/-- Builds the QPACK header list for a WebTransport Extended CONNECT request. -/
def buildWtConnectHeaders (authority path : String) (origin : Option String) : Array QpackHeader :=
  let base : Array QpackHeader := #[
    ⟨":method", "CONNECT"⟩,
    ⟨":protocol", "webtransport"⟩,
    ⟨":scheme", "https"⟩,
    ⟨":authority", authority⟩,
    ⟨":path", path⟩,
    ⟨"sec-webtransport-http3-draft02", "1"⟩
  ]
  match origin with
  | some orig => base.push ⟨"origin", orig⟩
  | none => base

/-- Builds the QPACK header list for a WebTransport Extended CONNECT response. -/
def buildWtConnectResponseHeaders (status : String) : Array QpackHeader :=
  if status == "200" then
    #[⟨":status", "200"⟩, ⟨"sec-webtransport-http3-draft", "draft02"⟩]
  else
    #[⟨":status", status⟩]

/-- Extracts a `token=<val>` query parameter from a `:path` string if present. -/
def tokenFromPathQuery (path : String) : Option String := Id.run do
  let (_, q) := Net.Http2.splitPathQuery path
  if q == "" then return none
  let raw := q.toUTF8
  let mut start := 0
  let mut i := 0
  while i <= raw.size do
    if i == raw.size || raw[i]! == 38 then -- '&'
      let seg := raw.extract start i
      if seg.size >= 6 && Fast.sameAt seg 0 "token=".toUTF8 0 6 then
        let tok := seg.extract 6 seg.size
        if Bcs.utf8Valid tok 0 tok.size then
          return some (String.fromUTF8! tok)
      start := i + 1
    i := i + 1
  return none

/-- Extracts a Bearer token from an `authorization` header if present. -/
def tokenFromAuthHeader (authVal : String) : Option String :=
  let lower := Net.Http2.toLowerStr authVal
  if Net.Http2.startsWithStr lower "bearer " then
    let raw := authVal.toUTF8
    if raw.size > 7 then
      let trimmed := Net.Http2.trimAscii (raw.extract 7 raw.size)
      if trimmed.size > 0 && Bcs.utf8Valid trimmed 0 trimmed.size then
        some (String.fromUTF8! trimmed)
      else none
    else none
  else none

/-- Result of validating an incoming WebTransport Extended CONNECT request. -/
structure WtConnectValidation where
  status : String
  accepted : Bool
  token : Option String
  deriving Inhabited

/-- Validates WebTransport Extended CONNECT headers against `expectedPath` (default `/zui/1`),
matching `zui/docs/NATIVE-PROTOCOL.md` §1.2 & §6 (Bearer header wins over `?token=`). -/
def validateWtConnect (headers : Array QpackHeader) (expectedPath : String) :
    WtConnectValidation :=
  match getHeader headers ":method" with
  | none => ⟨"405", false, none⟩
  | some m =>
    if m != "CONNECT" then ⟨"405", false, none⟩
    else
      let protoOk := match getHeader headers ":protocol" with
        | some p => p == "webtransport"
        | none => false
      let authOk := (getHeader headers ":authority").isSome
      if !protoOk || !authOk then ⟨"400", false, none⟩
      else
        match getHeader headers ":path" with
        | none => ⟨"404", false, none⟩
        | some path =>
          let (pathOnly, _) := Net.Http2.splitPathQuery path
          if pathOnly != expectedPath then ⟨"404", false, none⟩
          else
            let bearerTok := match getHeader headers "authorization" with
              | some a => tokenFromAuthHeader a
              | none => none
            let tok := match bearerTok with
              | some t => some t
              | none => tokenFromPathQuery path
            ⟨"200", true, tok⟩

end Net.Http3
