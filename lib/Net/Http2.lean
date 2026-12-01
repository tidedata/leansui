import Fast
import Encoding.Base64

/-!
# HTTP/1.1 + HTTP/2 Cleartext (h2c, RFC 7540) + HPACK (RFC 7541) + gRPC / gRPC-Web

Pure Lean 4 transport layer compiled by `leanc` for `leansui serve`:

- **Protocol detection**: detects the 24-byte HTTP/2 connection preface
  (`PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n`) on accepted TCP connections and speaks either
  HTTP/2 cleartext (h2c) or HTTP/1.1 keep-alive / chunked transfer on the same port.
- **HTTP/2 (RFC 7540)**: frame codec (`DATA`, `HEADERS`, `PRIORITY`, `RST_STREAM`,
  `SETTINGS`, `PING`, `GOAWAY`, `WINDOW_UPDATE`, `CONTINUATION`), stream multiplexing,
  flow control windows, unary and server-streaming gRPC responses.
- **HPACK (RFC 7541)**: static table (61 entries), dynamic table with FIFO eviction and
  size updates, integer coding, full canonical RFC 7541 Appendix B Huffman decoder,
  and compact static/literal response encoder.
- **gRPC & gRPC-Web**: 5-byte length-prefixed message framing (`0x00` data, `0x80` trailers),
  binary (`application/grpc-web+proto`) and text (`application/grpc-web-text+proto`) modes,
  percent-encoded `grpc-message`, HTTP/1.1 chunked streaming, and CORS preflight/response headers.
-/

namespace Net.Http2

-- ============================================================================
-- Common Header & String Utilities
-- ============================================================================

structure Header where
  name : String
  value : String
  deriving Inhabited

def toLowerAscii (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [0:b.size] do
    let c := b[i]!
    out := out.push (if c >= 65 && c <= 90 then c + 32 else c)
  return out

def toLowerStr (s : String) : String :=
  String.fromUTF8! (toLowerAscii s.toUTF8)

def trimAscii (b : ByteArray) : ByteArray := Id.run do
  let mut s := 0
  let mut e := b.size
  while s < e && (b[s]! == 32 || b[s]! == 9 || b[s]! == 13 || b[s]! == 10) do
    s := s + 1
  while e > s && (b[e - 1]! == 32 || b[e - 1]! == 9 || b[e - 1]! == 13 || b[e - 1]! == 10) do
    e := e - 1
  return b.extract s e

def trimStr (s : String) : String :=
  String.fromUTF8! (trimAscii s.toUTF8)

def startsWithStr (s pfx : String) : Bool :=
  let a := s.toUTF8
  let b := pfx.toUTF8
  a.size >= b.size && Fast.sameAt a 0 b 0 b.size

def headerOf (hdrs : Array Header) (nameLower : String) : Option String := Id.run do
  for i in [0:hdrs.size] do
    let h := hdrs[i]!
    if toLowerStr h.name == nameLower then
      return some h.value
  return none

def parseDecimal (b : ByteArray) : Option Nat := Id.run do
  if b.size == 0 || b.size > 18 then return none
  let mut v : Nat := 0
  for i in [0:b.size] do
    let c := b[i]!
    if c < 48 || c > 57 then return none
    v := v * 10 + (c - 48).toNat
  return some v

def parseHexNat (b : ByteArray) : Option Nat := Id.run do
  if b.size == 0 || b.size > 15 then return none
  let mut v : Nat := 0
  for i in [0:b.size] do
    let c := b[i]!
    let d : Nat :=
      if c >= 48 && c <= 57 then (c - 48).toNat
      else if c >= 97 && c <= 102 then (c - 87).toNat
      else if c >= 65 && c <= 70 then (c - 55).toNat
      else 16
    if d == 16 then return none
    v := v * 16 + d
  return some v

def hexUpperDigit (n : Nat) : UInt8 :=
  if n < 10 then (48 + n).toUInt8 else (55 + n).toUInt8

def natToHexUpper (n0 : Nat) : String := Id.run do
  if n0 == 0 then return "0"
  let mut n := n0
  let mut rev := ByteArray.emptyWithCapacity 16
  while n > 0 do
    rev := rev.push (hexUpperDigit (n % 16))
    n := n / 16
  let mut out := ByteArray.emptyWithCapacity rev.size
  for i in [0:rev.size] do
    out := out.push rev[rev.size - 1 - i]!
  return String.fromUTF8! out

/-- Percent-encodes a gRPC status message per gRPC HTTP/2 spec / tonic. -/
def percentEncode (s : String) : String := Id.run do
  let raw := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (raw.size + 16)
  for i in [0:raw.size] do
    let c := raw[i]!
    let enc := c < 0x20 || c >= 0x7f || c == 32 || c == 34 || c == 35 || c == 37 ||
               c == 60 || c == 62 || c == 96 || c == 63 || c == 123 || c == 125
    if enc then
      out := out.push 37
      out := out.push (hexUpperDigit (c.toNat / 16))
      out := out.push (hexUpperDigit (c.toNat % 16))
    else
      out := out.push c
  return String.fromUTF8! out

def pushU16BE (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push ((v >>> 8) &&& 0xff).toUInt8).push (v &&& 0xff).toUInt8

def pushU24BE (b : ByteArray) (v : Nat) : ByteArray :=
  ((b.push ((v >>> 16) &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).push (v &&& 0xff).toUInt8

def pushU32BE (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push ((v >>> 24) &&& 0xff).toUInt8).push ((v >>> 16) &&& 0xff).toUInt8).push
    ((v >>> 8) &&& 0xff).toUInt8).push (v &&& 0xff).toUInt8

def readU16BE (b : ByteArray) (off : Nat) : UInt16 :=
  ((b[off]!.toUInt16 <<< 8) ||| b[off + 1]!.toUInt16)

def readU24BE (b : ByteArray) (off : Nat) : Nat :=
  (b[off]!.toNat <<< 16) ||| (b[off + 1]!.toNat <<< 8) ||| b[off + 2]!.toNat

def readU32BE (b : ByteArray) (off : Nat) : UInt32 :=
  (b[off]!.toUInt32 <<< 24) ||| (b[off + 1]!.toUInt32 <<< 16) |||
  (b[off + 2]!.toUInt32 <<< 8) ||| b[off + 3]!.toUInt32

def findSubBytes (hay : ByteArray) (start : Nat) (needle : ByteArray) : Option Nat := Id.run do
  if needle.size == 0 then return some start
  if start + needle.size > hay.size then return none
  let limit := hay.size - needle.size + 1
  for i in [start:limit] do
    if hay[i]! == needle[0]! && Fast.sameAt hay i needle 0 needle.size then
      return some i
  return none

def splitPathQuery (target : String) : String × String := Id.run do
  let raw := target.toUTF8
  for i in [0:raw.size] do
    if raw[i]! == 63 then
      return (String.fromUTF8! (raw.extract 0 i), String.fromUTF8! (raw.extract (i + 1) raw.size))
  return (target, "")

-- ============================================================================
-- CORS Headers (browser gRPC-Web + JSON-RPC)
-- ============================================================================

def corsHeaders : Array Header := #[
  ⟨"access-control-allow-origin", "*"⟩,
  ⟨"access-control-allow-methods", "GET, POST, OPTIONS"⟩,
  ⟨"access-control-allow-headers", "*"⟩,
  ⟨"access-control-expose-headers", "grpc-status, grpc-message, x-sui-chain-id, x-sui-chain, x-sui-epoch, x-sui-checkpoint-height, x-sui-timestamp-ms, x-sui-timestamp"⟩,
  ⟨"vary", "origin, access-control-request-method, access-control-request-headers"⟩
]

def concatHeaders (a b : Array Header) : Array Header := Id.run do
  let mut out := Array.emptyWithCapacity (a.size + b.size)
  for i in [0:a.size] do out := out.push a[i]!
  for i in [0:b.size] do out := out.push b[i]!
  return out

-- ============================================================================
-- gRPC & gRPC-Web Framing
-- ============================================================================

def grpcStatusOk : Nat := 0
def grpcStatusCancelled : Nat := 1
def grpcStatusUnknown : Nat := 2
def grpcStatusInvalidArgument : Nat := 3
def grpcStatusNotFound : Nat := 5
def grpcStatusUnimplemented : Nat := 12
def grpcStatusInternal : Nat := 13
def grpcStatusUnavailable : Nat := 14

/-- Classifies HTTP `content-type` for gRPC / gRPC-Web.
`0` = not gRPC, `1` = `application/grpc*`, `2` = `application/grpc-web` binary,
`3` = `application/grpc-web-text` base64. -/
def classifyGrpcContentType (ct0 : String) : Nat := Id.run do
  let raw := toLowerAscii ct0.toUTF8
  -- Strip optional `; charset=...` parameter
  let mut stop := raw.size
  for i in [0:raw.size] do
    if raw[i]! == 59 then
      stop := i
      break
  let ct := String.fromUTF8! (trimAscii (raw.extract 0 stop))
  if ct == "application/grpc-web-text" || ct == "application/grpc-web-text+proto" then 3
  else if ct == "application/grpc-web" || ct == "application/grpc-web+proto" then 2
  else if ct == "application/grpc" || ct == "application/grpc+proto" then 1
  else 0

def wantsGrpcWebText (accept : String) (reqKind : Nat) : Bool :=
  let a := toLowerStr (trimStr accept)
  if a == "application/grpc-web-text" || a == "application/grpc-web-text+proto" then true
  else if a == "application/grpc-web" || a == "application/grpc-web+proto" then false
  else reqKind == 3

/-- Encodes one uncompressed gRPC data frame: `0x00 ++ u32be(len) ++ payload`. -/
def grpcEncodeMessage (payload : ByteArray) : ByteArray :=
  let hdr := pushU32BE ((ByteArray.emptyWithCapacity (5 + payload.size)).push 0) payload.size.toUInt32
  hdr ++ payload

structure GrpcDecodeResult where
  ok : Bool
  err : String
  payload : ByteArray
  deriving Inhabited

/-- Decodes one uncompressed gRPC length-prefixed message frame. -/
def grpcDecodeMessage (raw : ByteArray) : GrpcDecodeResult :=
  if raw.size == 0 then
    ⟨true, "", ByteArray.empty⟩
  else if raw.size < 5 then
    ⟨false, "Unexpected EOF decoding gRPC message header", ByteArray.empty⟩
  else
    let flag := raw[0]!
    if flag != 0 then
      ⟨false, s!"unsupported gRPC compression flag {flag}", ByteArray.empty⟩
    else
      let len := (readU32BE raw 1).toNat
      if 5 + len > raw.size then
        ⟨false, "Unexpected EOF decoding gRPC message body", ByteArray.empty⟩
      else
        ⟨true, "", raw.extract 5 (5 + len)⟩

/-- Decodes concatenated base64 chunks (gRPC-Web text format). -/
def base64DecodeChunks (raw : ByteArray) : Option ByteArray := Id.run do
  let mut clean := ByteArray.emptyWithCapacity raw.size
  for i in [0:raw.size] do
    let c := raw[i]!
    if c != 32 && c != 9 && c != 10 && c != 13 then
      clean := clean.push c
  if clean.size == 0 then return some ByteArray.empty
  let mut out := ByteArray.emptyWithCapacity (clean.size * 3 / 4 + 4)
  let mut i : Nat := 0
  while i < clean.size do
    let mut j := i
    while j < clean.size do
      if j + 4 > clean.size then return none
      let hasEq := clean[j]! == 61 || clean[j + 1]! == 61 || clean[j + 2]! == 61 || clean[j + 3]! == 61
      j := j + 4
      if hasEq then break
    let chunkStr := String.fromUTF8! (clean.extract i j)
    let dec := Base64.decode chunkStr
    if dec.size == 0 && j > i then return none
    out := out ++ dec
    i := j
  return some out

def grpcWebDecodeRequest (raw : ByteArray) (isText : Bool) : GrpcDecodeResult :=
  if isText then
    match base64DecodeChunks raw with
    | none => ⟨false, "invalid base64 in grpc-web-text request", ByteArray.empty⟩
    | some bin => grpcDecodeMessage bin
  else
    grpcDecodeMessage raw

/-- Encodes a gRPC-Web trailer frame: `0x80 ++ u32be(len) ++ "grpc-status:N\r\n..."`. -/
def grpcWebEncodeTrailers (status : Nat) (message : String) : ByteArray :=
  let txt := s!"grpc-status:{status}\r\n" ++
    (if message != "" then s!"grpc-message:{percentEncode message}\r\n" else "")
  let tb := txt.toUTF8
  (pushU32BE ((ByteArray.emptyWithCapacity (5 + tb.size)).push 0x80) tb.size.toUInt32) ++ tb

/-- Encodes a complete gRPC-Web response body (data frames + trailer frame). -/
def grpcWebEncodeResponse (msgs : Array ByteArray) (status : Nat) (message : String) (asText : Bool) : ByteArray := Id.run do
  let mut bin := ByteArray.empty
  for i in [0:msgs.size] do
    bin := bin ++ grpcEncodeMessage msgs[i]!
  bin := bin ++ grpcWebEncodeTrailers status message
  if asText then (Base64.encode bin).toUTF8 else bin

/-- Encodes one gRPC-Web frame (data or trailer) for chunked streaming (`asText` base64-encodes the frame). -/
def grpcWebEncodeOneFrame (frame : ByteArray) (asText : Bool) : ByteArray :=
  if asText then (Base64.encode frame).toUTF8 else frame

-- ============================================================================
-- HTTP/1.1 Parser & Response Builder
-- ============================================================================

structure HttpRequest where
  method : String
  path : String
  pathOnly : String
  query : String
  http10 : Bool
  headers : Array Header
  body : ByteArray
  deriving Inhabited

inductive Http1Parse where
  | incomplete
  | malformed (err : String)
  | ok (req : HttpRequest) (consumed : Nat)
  deriving Inhabited

private def crlf2 : ByteArray := "\r\n\r\n".toUTF8
private def lf2 : ByteArray := "\n\n".toUTF8
private def crlf : ByteArray := "\r\n".toUTF8

/-- Decodes an HTTP/1.1 `Transfer-Encoding: chunked` body starting at `start`.
Returns `none` if incomplete, `some (false, ...)` if malformed, `some (true, body, consumed)`. -/
def parseChunkedBody (buf : ByteArray) (start : Nat) (maxBody : Nat) : Option (Bool × ByteArray × Nat) := Id.run do
  let mut p := start
  let mut out := ByteArray.empty
  while true do
    match findSubBytes buf p crlf with
    | none => return none
    | some lineEnd =>
      let line := buf.extract p lineEnd
      let mut semi := line.size
      for i in [0:line.size] do
        if line[i]! == 59 then
          semi := i
          break
      let szBytes := trimAscii (line.extract 0 semi)
      match parseHexNat szBytes with
      | none => return some (false, ByteArray.empty, 0)
      | some sz =>
        if out.size + sz > maxBody then
          return some (false, ByteArray.empty, 0)
        let dataStart := lineEnd + 2
        if sz == 0 then
          -- Consume optional trailers up to empty CRLF line
          let mut q := dataStart
          while true do
            if q + 2 <= buf.size && buf[q]! == 13 && buf[q + 1]! == 10 then
              return some (true, out, q + 2)
            match findSubBytes buf q crlf with
            | none => return none
            | some te => q := te + 2
        else
          if dataStart + sz + 2 > buf.size then return none
          if buf[dataStart + sz]! != 13 || buf[dataStart + sz + 1]! != 10 then
            return some (false, ByteArray.empty, 0)
          out := out ++ buf.extract dataStart (dataStart + sz)
          p := dataStart + sz + 2
  return none

/-- Parses one HTTP/1.1 (or HTTP/1.0) request from `buf`. -/
def parseHttp1 (buf : ByteArray) (maxBody : Nat) : Http1Parse := Id.run do
  let (headEnd, sepLen) :=
    match findSubBytes buf 0 crlf2 with
    | some i => (i, 4)
    | none =>
      match findSubBytes buf 0 lf2 with
      | some i => (i, 2)
      | none => (0, 0)
  if sepLen == 0 then
    if buf.size > 65536 then return .malformed "HTTP headers too large"
    return .incomplete
  let bodyStart := headEnd + sepLen
  -- Parse request line
  let mut lineEnd : Nat := 0
  while lineEnd < headEnd && buf[lineEnd]! != 13 && buf[lineEnd]! != 10 do
    lineEnd := lineEnd + 1
  let reqLine := buf.extract 0 lineEnd
  let mut sp1 := reqLine.size
  for i in [0:reqLine.size] do
    if reqLine[i]! == 32 then sp1 := i; break
  if sp1 == 0 || sp1 >= reqLine.size then
    return .malformed "malformed request line"
  let method := String.fromUTF8! (reqLine.extract 0 sp1)
  let mut sp2 := reqLine.size
  for i in [sp1 + 1:reqLine.size] do
    if reqLine[i]! == 32 then sp2 := i; break
  if sp2 <= sp1 + 1 then
    return .malformed "malformed request target"
  let target := String.fromUTF8! (reqLine.extract (sp1 + 1) sp2)
  let ver := if sp2 < reqLine.size then String.fromUTF8! (reqLine.extract (sp2 + 1) reqLine.size) else "HTTP/1.1"
  let http10 := ver == "HTTP/1.0"
  let (pathOnly, query) := splitPathQuery target

  -- Parse headers
  let mut hdrs : Array Header := #[]
  let mut pos := lineEnd
  while pos < headEnd && (buf[pos]! == 13 || buf[pos]! == 10) do
    pos := pos + 1
  let mut contentLength : Option Nat := none
  let mut chunked := false
  while pos < headEnd do
    let mut e := pos
    while e < headEnd && buf[e]! != 13 && buf[e]! != 10 do
      e := e + 1
    let mut colon := pos
    while colon < e && buf[colon]! != 58 do
      colon := colon + 1
    if colon < e then
      let name := String.fromUTF8! (toLowerAscii (trimAscii (buf.extract pos colon)))
      let value := String.fromUTF8! (trimAscii (buf.extract (colon + 1) e))
      hdrs := hdrs.push ⟨name, value⟩
      if name == "content-length" then
        contentLength := parseDecimal value.toUTF8
      else if name == "transfer-encoding" then
        if toLowerStr value == "chunked" || (findSubBytes (toLowerAscii value.toUTF8) 0 "chunked".toUTF8).isSome then
          chunked := true
    pos := e
    while pos < headEnd && (buf[pos]! == 13 || buf[pos]! == 10) do
      pos := pos + 1

  if chunked then
    match parseChunkedBody buf bodyStart maxBody with
    | none => return .incomplete
    | some (false, _, _) => return .malformed "invalid chunked body"
    | some (true, body, consumed) =>
      return .ok ⟨method, target, pathOnly, query, http10, hdrs, body⟩ consumed
  else
    match contentLength with
    | some cl =>
      if cl > maxBody then return .malformed "payload too large"
      if bodyStart + cl > buf.size then return .incomplete
      let body := buf.extract bodyStart (bodyStart + cl)
      return .ok ⟨method, target, pathOnly, query, http10, hdrs, body⟩ (bodyStart + cl)
    | none =>
      return .ok ⟨method, target, pathOnly, query, http10, hdrs, ByteArray.empty⟩ bodyStart

def http1KeepAlive (req : HttpRequest) : Bool :=
  match headerOf req.headers "connection" with
  | some v =>
    let lv := toLowerStr (trimStr v)
    if lv == "close" then false
    else if lv == "keep-alive" then true
    else !req.http10
  | none => !req.http10

def buildHttp1Response (status : String) (hdrs : Array Header) (body : ByteArray) (keepAlive : Bool) : ByteArray := Id.run do
  let mut head := s!"HTTP/1.1 {status}\r\n"
  for i in [0:hdrs.size] do
    let h := hdrs[i]!
    head := head ++ s!"{h.name}: {h.value}\r\n"
  head := head ++ s!"content-length: {body.size}\r\n"
  head := head ++ (if keepAlive then "connection: keep-alive\r\n\r\n" else "connection: close\r\n\r\n")
  return head.toUTF8 ++ body

def buildHttp1ChunkedHead (status : String) (hdrs : Array Header) (keepAlive : Bool) : ByteArray := Id.run do
  let mut head := s!"HTTP/1.1 {status}\r\n"
  for i in [0:hdrs.size] do
    let h := hdrs[i]!
    head := head ++ s!"{h.name}: {h.value}\r\n"
  head := head ++ "transfer-encoding: chunked\r\n"
  head := head ++ (if keepAlive then "connection: keep-alive\r\n\r\n" else "connection: close\r\n\r\n")
  return head.toUTF8

def http1Chunk (data : ByteArray) : ByteArray :=
  if data.size == 0 then ByteArray.empty
  else (natToHexUpper data.size ++ "\r\n").toUTF8 ++ data ++ crlf

def http1EndChunk : ByteArray := "0\r\n\r\n".toUTF8

-- ============================================================================
-- HPACK (RFC 7541): Static Table, Canonical Huffman Decoder, Dynamic Table
-- ============================================================================

def staticTable : Array Header := #[
  ⟨":authority", ""⟩,
  ⟨":method", "GET"⟩,
  ⟨":method", "POST"⟩,
  ⟨":path", "/"⟩,
  ⟨":path", "/index.html"⟩,
  ⟨":scheme", "http"⟩,
  ⟨":scheme", "https"⟩,
  ⟨":status", "200"⟩,
  ⟨":status", "204"⟩,
  ⟨":status", "206"⟩,
  ⟨":status", "304"⟩,
  ⟨":status", "400"⟩,
  ⟨":status", "404"⟩,
  ⟨":status", "500"⟩,
  ⟨"accept-charset", ""⟩,
  ⟨"accept-encoding", "gzip, deflate"⟩,
  ⟨"accept-language", ""⟩,
  ⟨"accept-ranges", ""⟩,
  ⟨"accept", ""⟩,
  ⟨"access-control-allow-origin", ""⟩,
  ⟨"age", ""⟩,
  ⟨"allow", ""⟩,
  ⟨"authorization", ""⟩,
  ⟨"cache-control", ""⟩,
  ⟨"content-disposition", ""⟩,
  ⟨"content-encoding", ""⟩,
  ⟨"content-language", ""⟩,
  ⟨"content-length", ""⟩,
  ⟨"content-location", ""⟩,
  ⟨"content-range", ""⟩,
  ⟨"content-type", ""⟩,
  ⟨"cookie", ""⟩,
  ⟨"date", ""⟩,
  ⟨"etag", ""⟩,
  ⟨"expect", ""⟩,
  ⟨"expires", ""⟩,
  ⟨"from", ""⟩,
  ⟨"host", ""⟩,
  ⟨"if-match", ""⟩,
  ⟨"if-modified-since", ""⟩,
  ⟨"if-none-match", ""⟩,
  ⟨"if-range", ""⟩,
  ⟨"if-unmodified-since", ""⟩,
  ⟨"last-modified", ""⟩,
  ⟨"link", ""⟩,
  ⟨"location", ""⟩,
  ⟨"max-forwards", ""⟩,
  ⟨"proxy-authenticate", ""⟩,
  ⟨"proxy-authorization", ""⟩,
  ⟨"range", ""⟩,
  ⟨"referer", ""⟩,
  ⟨"refresh", ""⟩,
  ⟨"retry-after", ""⟩,
  ⟨"server", ""⟩,
  ⟨"set-cookie", ""⟩,
  ⟨"strict-transport-security", ""⟩,
  ⟨"transfer-encoding", ""⟩,
  ⟨"user-agent", ""⟩,
  ⟨"vary", ""⟩,
  ⟨"via", ""⟩,
  ⟨"www-authenticate", ""⟩
]

-- RFC 7541 Appendix B canonical Huffman decode tables (indexed by bit length 0..30).
private def huffMinCode : Array UInt32 := #[
  0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x14, 0x5c, 0xf8, 0x0, 0x3f8, 0x7fa, 0xffa, 0x1ff8,
  0x3ffc, 0x7ffc, 0x0, 0x0, 0x0, 0x7fff0, 0xfffe6, 0x1fffdc, 0x3fffd2, 0x7fffd8,
  0xffffea, 0x1ffffec, 0x3ffffe0, 0x7ffffde, 0xfffffe2, 0x0, 0x3ffffffc
]

private def huffCount : Array Nat := #[
  0, 0, 0, 0, 0, 10, 26, 32, 6, 0, 5, 3, 2, 6, 2, 3, 0, 0, 0, 3, 8, 13, 26, 29, 12, 4, 15, 19, 29, 0, 3
]

private def huffBase : Array Nat := #[
  0, 0, 0, 0, 0, 0, 10, 36, 68, 74, 74, 79, 82, 84, 90, 92, 95, 95, 95, 95, 98, 106, 119, 145, 174,
  186, 190, 205, 224, 253, 253
]

private def huffSyms : Array UInt8 := #[
  48, 49, 50, 97, 99, 101, 105, 111, 115, 116, 32, 37, 45, 46, 47, 51, 52, 53, 54, 55, 56, 57,
  61, 65, 95, 98, 100, 102, 103, 104, 108, 109, 110, 112, 114, 117, 58, 66, 67, 68, 69, 70, 71,
  72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 106, 107, 113, 118, 119,
  120, 121, 122, 38, 42, 44, 59, 88, 90, 33, 34, 40, 41, 63, 39, 43, 124, 35, 62, 0, 36, 64, 91,
  93, 126, 94, 125, 60, 96, 123, 92, 195, 208, 128, 130, 131, 162, 184, 194, 224, 226, 153, 161,
  167, 172, 176, 177, 179, 209, 216, 217, 227, 229, 230, 129, 132, 133, 134, 136, 146, 154, 156,
  160, 163, 164, 169, 170, 173, 178, 181, 185, 186, 187, 189, 190, 196, 198, 228, 232, 233, 1,
  135, 137, 138, 139, 140, 141, 143, 147, 149, 150, 151, 152, 155, 157, 158, 165, 166, 168, 174,
  175, 180, 182, 183, 188, 191, 197, 231, 239, 9, 142, 144, 145, 148, 159, 171, 206, 215, 225,
  236, 237, 199, 207, 234, 235, 192, 193, 200, 201, 202, 205, 210, 213, 218, 219, 238, 240, 242,
  243, 255, 203, 204, 211, 212, 214, 221, 222, 223, 241, 244, 245, 246, 247, 248, 250, 251, 252,
  253, 254, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28,
  29, 30, 31, 127, 220, 249, 10, 13, 22
]

/-- Decodes an RFC 7541 Appendix B Huffman-encoded byte slice. -/
def huffmanDecode (raw : ByteArray) : Option ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (raw.size * 2)
  let mut code : UInt32 := 0
  let mut nbits : Nat := 0
  for bi in [0:raw.size] do
    let byte := raw[bi]!
    for k in [0:8] do
      let shift : UInt8 := (7 - k).toUInt8
      let bit : UInt32 := ((byte >>> shift) &&& 1).toUInt32
      code := (code <<< 1) ||| bit
      nbits := nbits + 1
      if nbits > 30 then return none
      let cnt := huffCount[nbits]!
      if cnt > 0 then
        let mc := huffMinCode[nbits]!
        if code >= mc && (code - mc).toNat < cnt then
          out := out.push huffSyms[huffBase[nbits]! + (code - mc).toNat]!
          code := 0
          nbits := 0
  if nbits > 7 then return none
  if nbits > 0 then
    let wantPad : UInt32 := ((1 : UInt32) <<< nbits.toUInt32) - 1
    if code != wantPad then return none
  return some out

/-- Reads an HPACK prefix-encoded integer (RFC 7541 §5.1). -/
def hpackReadInt (buf : ByteArray) (pos : Nat) (prefixBits : Nat) : Option (UInt64 × Nat) := Id.run do
  if pos >= buf.size then return none
  let mask : UInt8 := (((1 : Nat) <<< prefixBits) - 1).toUInt8
  let mut v : UInt64 := (buf[pos]! &&& mask).toUInt64
  let mut p := pos + 1
  if v < mask.toUInt64 then
    return some (v, p)
  let mut shift : UInt64 := 0
  while true do
    if p >= buf.size || shift > 56 then return none
    let b := buf[p]!
    p := p + 1
    v := v + ((b &&& 0x7f).toUInt64 <<< shift)
    if (b &&& 0x80) == 0 then
      return some (v, p)
    shift := shift + 7
  return none

/-- Encodes an HPACK prefix-encoded integer (RFC 7541 §5.1). -/
def hpackWriteInt (out0 : ByteArray) (firstMask : UInt8) (prefixBits : Nat) (val : Nat) : ByteArray := Id.run do
  let maxP : Nat := (1 <<< prefixBits) - 1
  if val < maxP then
    return out0.push (firstMask ||| val.toUInt8)
  let mut out := out0.push (firstMask ||| maxP.toUInt8)
  let mut v := val - maxP
  while v >= 128 do
    out := out.push ((v &&& 0x7f).toUInt8 ||| 0x80)
    v := v >>> 7
  return out.push v.toUInt8

def hpackReadString (buf : ByteArray) (pos : Nat) : Option (String × Nat) :=
  if pos >= buf.size then none
  else
    let isHuff := (buf[pos]! &&& 0x80) != 0
    match hpackReadInt buf pos 7 with
    | none => none
    | some (lenU64, p1) =>
      let len := lenU64.toNat
      if p1 + len > buf.size then none
      else
        let raw := buf.extract p1 (p1 + len)
        if !isHuff then
          some (String.fromUTF8! raw, p1 + len)
        else
          match huffmanDecode raw with
          | none => none
          | some dec => some (String.fromUTF8! dec, p1 + len)

structure HpackDecoder where
  /-- Dynamic table entries, newest first (index 0 = HPACK index 62). -/
  dyn : Array Header
  dynSize : Nat
  maxSize : Nat
  limit : Nat
  deriving Inhabited

def HpackDecoder.init (limit : Nat) : HpackDecoder :=
  ⟨#[], 0, limit, limit⟩

def HpackDecoder.entrySize (h : Header) : Nat :=
  32 + h.name.utf8ByteSize + h.value.utf8ByteSize

def HpackDecoder.evict (d0 : HpackDecoder) (room : Nat) : HpackDecoder := Id.run do
  let mut dyn := d0.dyn
  let mut sz := d0.dynSize
  while dyn.size > 0 && sz + room > d0.maxSize do
    let last := dyn[dyn.size - 1]!
    dyn := dyn.pop
    let es := HpackDecoder.entrySize last
    sz := if sz >= es then sz - es else 0
  return { d0 with dyn := dyn, dynSize := sz }

def HpackDecoder.insert (d0 : HpackDecoder) (name value : String) : HpackDecoder := Id.run do
  let h : Header := ⟨name, value⟩
  let es := HpackDecoder.entrySize h
  let d1 := d0.evict es
  if es > d1.maxSize then
    return { d1 with dyn := #[], dynSize := 0 }
  let mut next := Array.emptyWithCapacity (d1.dyn.size + 1)
  next := next.push h
  for i in [0:d1.dyn.size] do
    next := next.push d1.dyn[i]!
  return { d1 with dyn := next, dynSize := d1.dynSize + es }

def HpackDecoder.lookup (d : HpackDecoder) (idx : Nat) : Option Header :=
  if idx == 0 then none
  else if idx <= staticTable.size then some staticTable[idx - 1]!
  else
    let di := idx - staticTable.size - 1
    if di < d.dyn.size then some d.dyn[di]! else none

/-- Decodes one complete HPACK header block. Returns `(ok, headers, updatedDecoder)`. -/
def HpackDecoder.decode (d0 : HpackDecoder) (block : ByteArray) : Bool × Array Header × HpackDecoder := Id.run do
  let mut d := d0
  let mut out : Array Header := #[]
  let mut pos : Nat := 0
  let mut seenField := false
  while pos < block.size do
    let b := block[pos]!
    if (b &&& 0x80) != 0 then
      -- Indexed Header Field (RFC 7541 §6.1)
      match hpackReadInt block pos 7 with
      | none => return (false, #[], d)
      | some (idx, p1) =>
        match d.lookup idx.toNat with
        | none => return (false, #[], d)
        | some h =>
          out := out.push h
          pos := p1
          seenField := true
    else if (b &&& 0xc0) == 0x40 || (b &&& 0xf0) == 0x00 || (b &&& 0xf0) == 0x10 then
      -- Literal Header Field (incremental indexing / without indexing / never indexed)
      let incr := (b &&& 0xc0) == 0x40
      let pbits := if incr then 6 else 4
      match hpackReadInt block pos pbits with
      | none => return (false, #[], d)
      | some (idx, p1) =>
        let mut name := ""
        let mut p2 := p1
        if idx == 0 then
          match hpackReadString block p1 with
          | none => return (false, #[], d)
          | some (n, pn) =>
            name := n
            p2 := pn
        else
          match d.lookup idx.toNat with
          | none => return (false, #[], d)
          | some h => name := h.name
        match hpackReadString block p2 with
        | none => return (false, #[], d)
        | some (val, p3) =>
          out := out.push ⟨name, val⟩
          if incr then
            d := d.insert name val
          pos := p3
          seenField := true
    else if (b &&& 0xe0) == 0x20 then
      -- Dynamic Table Size Update (RFC 7541 §6.3)
      if seenField then return (false, #[], d)
      match hpackReadInt block pos 5 with
      | none => return (false, #[], d)
      | some (sz, p1) =>
        if sz.toNat > d.limit then return (false, #[], d)
        d := ({ d with maxSize := sz.toNat }).evict 0
        pos := p1
    else
      return (false, #[], d)
  return (true, out, d)

/-- Looks up an exact `(name, value)` static index (1-based), or `0` if none. -/
private def staticExactIndex (name value : String) : Nat := Id.run do
  for i in [0:staticTable.size] do
    let e := staticTable[i]!
    if e.name == name && e.value == value then
      return i + 1
  return 0

/-- Looks up a static name index (1-based), or `0` if none. -/
private def staticNameIndex (name : String) : Nat := Id.run do
  for i in [0:staticTable.size] do
    if staticTable[i]!.name == name then
      return i + 1
  return 0

/-- Encodes headers into an HPACK header block using static indexes + literals without indexing. -/
def hpackEncodeHeaders (hdrs : Array Header) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (hdrs.size * 32)
  for i in [0:hdrs.size] do
    let h := hdrs[i]!
    let exact := staticExactIndex h.name h.value
    if exact > 0 then
      out := hpackWriteInt out 0x80 7 exact
    else
      let nameIdx := staticNameIndex h.name
      if nameIdx > 0 then
        out := hpackWriteInt out 0x00 4 nameIdx
        let vb := h.value.toUTF8
        out := hpackWriteInt out 0x00 7 vb.size
        out := out ++ vb
      else
        out := out.push 0x00
        let nb := h.name.toUTF8
        out := hpackWriteInt out 0x00 7 nb.size
        out := out ++ nb
        let vb := h.value.toUTF8
        out := hpackWriteInt out 0x00 7 vb.size
        out := out ++ vb
  return out

-- ============================================================================
-- HTTP/2 Frame Codec (RFC 7540)
-- ============================================================================

def clientPreface : ByteArray := "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8

def frameData : UInt8 := 0x0
def frameHeaders : UInt8 := 0x1
def framePriority : UInt8 := 0x2
def frameRstStream : UInt8 := 0x3
def frameSettings : UInt8 := 0x4
def framePushPromise : UInt8 := 0x5
def framePing : UInt8 := 0x6
def frameGoaway : UInt8 := 0x7
def frameWindowUpdate : UInt8 := 0x8
def frameContinuation : UInt8 := 0x9

def flagEndStream : UInt8 := 0x1
def flagAck : UInt8 := 0x1
def flagEndHeaders : UInt8 := 0x4
def flagPadded : UInt8 := 0x8
def flagPriority : UInt8 := 0x20

def settingHeaderTableSize : UInt16 := 0x1
def settingEnablePush : UInt16 := 0x2
def settingMaxConcurrentStreams : UInt16 := 0x3
def settingInitialWindowSize : UInt16 := 0x4
def settingMaxFrameSize : UInt16 := 0x5
def settingMaxHeaderListSize : UInt16 := 0x6

def h2ErrNoError : UInt32 := 0x0
def h2ErrProtocolError : UInt32 := 0x1
def h2ErrInternalError : UInt32 := 0x2
def h2ErrFrameSizeError : UInt32 := 0x6
def h2ErrCompressionError : UInt32 := 0x9

/-- True if `buf` matches a non-empty prefix of the HTTP/2 client connection preface. -/
def isPrefacePrefix (buf : ByteArray) : Bool :=
  if buf.size == 0 then false
  else
    let n := min buf.size clientPreface.size
    Fast.sameAt buf 0 clientPreface 0 n

structure Frame where
  ftype : UInt8
  flags : UInt8
  streamId : UInt32
  payload : ByteArray
  deriving Inhabited

def encodeFrame (f : Frame) : ByteArray :=
  let h0 := ByteArray.emptyWithCapacity (9 + f.payload.size)
  let h1 := pushU24BE h0 f.payload.size
  let h2 := (h1.push f.ftype).push f.flags
  let h3 := pushU32BE h2 (f.streamId &&& 0x7fffffff)
  h3 ++ f.payload

def decodeFrame (buf : ByteArray) (off : Nat) : Option (Frame × Nat) :=
  if off + 9 > buf.size then none
  else
    let len := readU24BE buf off
    if off + 9 + len > buf.size then none
    else
      let ftype := buf[off + 3]!
      let flags := buf[off + 4]!
      let sid := readU32BE buf (off + 5) &&& 0x7fffffff
      let payload := buf.extract (off + 9) (off + 9 + len)
      some (⟨ftype, flags, sid, payload⟩, off + 9 + len)

def encodeSettings (pairs : Array (UInt16 × UInt32)) : ByteArray := Id.run do
  let mut pay := ByteArray.emptyWithCapacity (pairs.size * 6)
  for i in [0:pairs.size] do
    let (k, v) := pairs[i]!
    pay := pushU32BE (pushU16BE pay k) v
  return encodeFrame ⟨frameSettings, 0, 0, pay⟩

def encodeSettingsAck : ByteArray :=
  encodeFrame ⟨frameSettings, flagAck, 0, ByteArray.empty⟩

def encodePingAck (opaque8 : ByteArray) : ByteArray :=
  let pay := if opaque8.size >= 8 then opaque8.extract 0 8 else Fast.zeroed 8 8
  encodeFrame ⟨framePing, flagAck, 0, pay⟩

def encodeWindowUpdate (streamId : UInt32) (inc : UInt32) : ByteArray :=
  encodeFrame ⟨frameWindowUpdate, 0, streamId, pushU32BE (ByteArray.emptyWithCapacity 4) (inc &&& 0x7fffffff)⟩

def encodeRstStream (streamId : UInt32) (errCode : UInt32) : ByteArray :=
  encodeFrame ⟨frameRstStream, 0, streamId, pushU32BE (ByteArray.emptyWithCapacity 4) errCode⟩

def encodeGoaway (lastStreamId : UInt32) (errCode : UInt32) : ByteArray :=
  let pay := pushU32BE (pushU32BE (ByteArray.emptyWithCapacity 8) (lastStreamId &&& 0x7fffffff)) errCode
  encodeFrame ⟨frameGoaway, 0, 0, pay⟩

/-- Encodes a header block as `HEADERS` (+ `CONTINUATION` if larger than `maxFrameSize`). -/
def encodeHeaderBlock (streamId : UInt32) (block : ByteArray) (endStream : Bool)
    (maxFrameSize : Nat) : ByteArray := Id.run do
  let lim := if maxFrameSize < 256 then 16384 else maxFrameSize
  let esFlag : UInt8 := if endStream then flagEndStream else 0
  if block.size <= lim then
    return encodeFrame ⟨frameHeaders, esFlag ||| flagEndHeaders, streamId, block⟩
  let mut out := encodeFrame ⟨frameHeaders, esFlag, streamId, block.extract 0 lim⟩
  let mut off := lim
  while off < block.size do
    let stop := min block.size (off + lim)
    let fl : UInt8 := if stop == block.size then flagEndHeaders else 0
    out := out ++ encodeFrame ⟨frameContinuation, fl, streamId, block.extract off stop⟩
    off := stop
  return out

/-- Encodes `data` into one or more `DATA` frames respecting `maxFrameSize`. -/
def encodeDataFrames (streamId : UInt32) (data : ByteArray) (endStream : Bool)
    (maxFrameSize : Nat) : ByteArray := Id.run do
  let lim := if maxFrameSize < 256 then 16384 else maxFrameSize
  if data.size == 0 then
    if endStream then return encodeFrame ⟨frameData, flagEndStream, streamId, ByteArray.empty⟩
    else return ByteArray.empty
  let mut out := ByteArray.emptyWithCapacity (data.size + (data.size / lim + 1) * 9)
  let mut off : Nat := 0
  while off < data.size do
    let stop := min data.size (off + lim)
    let fl : UInt8 := if endStream && stop == data.size then flagEndStream else 0
    out := out ++ encodeFrame ⟨frameData, fl, streamId, data.extract off stop⟩
    off := stop
  return out

-- ============================================================================
-- Sans-IO HTTP/2 Server Connection (h2c)
-- ============================================================================

structure H2Stream where
  id : UInt32
  hdrBuf : ByteArray
  headersDone : Bool
  headers : Array Header
  dataBuf : ByteArray
  endStream : Bool
  dispatched : Bool
  streaming : Bool
  deriving Inhabited

structure H2ReadyRequest where
  streamId : UInt32
  method : String
  path : String
  pathOnly : String
  query : String
  authority : String
  contentType : String
  headers : Array Header
  body : ByteArray
  deriving Inhabited

structure H2Conn where
  prefaceDone : Bool
  inBuf : ByteArray
  outBuf : ByteArray
  hpack : HpackDecoder
  peerMaxFrameSize : Nat
  peerInitWindow : Nat
  lastStreamId : UInt32
  streams : Array H2Stream
  closed : Bool
  deriving Inhabited

/-- Creates a fresh h2c server connection with the initial server `SETTINGS` frame queued. -/
def H2Conn.init : H2Conn :=
  let initSettings := encodeSettings #[
    (settingMaxConcurrentStreams, 128),
    (settingInitialWindowSize, 1048576),
    (settingMaxFrameSize, 16384)
  ]
  -- Also open up the connection-level receive window by 1 MiB
  let winUpd := encodeWindowUpdate 0 1048576
  ⟨false, ByteArray.empty, initSettings ++ winUpd, HpackDecoder.init 4096, 16384, 65535, 0, #[], false⟩

private def H2Conn.findStreamIdx (c : H2Conn) (sid : UInt32) : Option Nat := Id.run do
  for i in [0:c.streams.size] do
    if c.streams[i]!.id == sid then return some i
  return none

private def H2Conn.upsertStream (c : H2Conn) (s : H2Stream) : H2Conn :=
  match c.findStreamIdx s.id with
  | some idx => { c with streams := c.streams.set! idx s }
  | none => { c with streams := c.streams.push s }

def H2Conn.removeStream (c : H2Conn) (sid : UInt32) : H2Conn := Id.run do
  let mut out : Array H2Stream := Array.emptyWithCapacity c.streams.size
  for i in [0:c.streams.size] do
    if c.streams[i]!.id != sid then
      out := out.push c.streams[i]!
  return { c with streams := out }

def H2Conn.takeOutput (c : H2Conn) : ByteArray × H2Conn :=
  (c.outBuf, { c with outBuf := ByteArray.empty })

private def stripHeaderFragment (f : Frame) : Option ByteArray := Id.run do
  let p := f.payload
  let mut off : Nat := 0
  let mut padLen : Nat := 0
  if (f.flags &&& flagPadded) != 0 then
    if off >= p.size then return none
    padLen := p[off]!.toNat
    off := off + 1
  if f.ftype == frameHeaders && (f.flags &&& flagPriority) != 0 then
    if off + 5 > p.size then return none
    off := off + 5
  if off + padLen > p.size then return none
  return some (p.extract off (p.size - padLen))

private def stripDataPayload (f : Frame) : Option ByteArray := Id.run do
  let p := f.payload
  let mut off : Nat := 0
  let mut padLen : Nat := 0
  if (f.flags &&& flagPadded) != 0 then
    if off >= p.size then return none
    padLen := p[off]!.toNat
    off := off + 1
  if off + padLen > p.size then return none
  return some (p.extract off (p.size - padLen))

private def mkReadyRequest (s : H2Stream) : H2ReadyRequest :=
  let method := match headerOf s.headers ":method" with | some m => m | none => ""
  let path := match headerOf s.headers ":path" with | some p => p | none => ""
  let authority := match headerOf s.headers ":authority" with | some a => a | none => ""
  let ct := match headerOf s.headers "content-type" with | some c => c | none => ""
  let (po, q) := splitPathQuery path
  ⟨s.id, method, path, po, q, authority, ct, s.headers, s.dataBuf⟩

/-- Feeds received bytes into the h2c connection. Returns updated connection, newly completed
requests ready for dispatch, and stream IDs cancelled by peer `RST_STREAM`. -/
def H2Conn.feed (c0 : H2Conn) (chunk : ByteArray) : H2Conn × Array H2ReadyRequest × Array UInt32 := Id.run do
  let mut c := { c0 with inBuf := c0.inBuf ++ chunk }
  let mut ready : Array H2ReadyRequest := #[]
  let mut cancelled : Array UInt32 := #[]
  if c.closed then return (c, ready, cancelled)

  if !c.prefaceDone then
    if c.inBuf.size < clientPreface.size then
      if !isPrefacePrefix c.inBuf then
        c := { c with outBuf := c.outBuf ++ encodeGoaway 0 h2ErrProtocolError, closed := true }
      return (c, ready, cancelled)
    if !(Fast.sameAt c.inBuf 0 clientPreface 0 clientPreface.size) then
      c := { c with outBuf := c.outBuf ++ encodeGoaway 0 h2ErrProtocolError, closed := true }
      return (c, ready, cancelled)
    c := { c with
      prefaceDone := true,
      inBuf := c.inBuf.extract clientPreface.size c.inBuf.size
    }

  let mut off : Nat := 0
  while true do
    match decodeFrame c.inBuf off with
    | none => break
    | some (f, nextOff) =>
      off := nextOff
      if f.ftype == frameSettings then
        if (f.flags &&& flagAck) == 0 then
          if f.payload.size % 6 != 0 then
            c := { c with outBuf := c.outBuf ++ encodeGoaway c.lastStreamId h2ErrFrameSizeError, closed := true }
            break
          let mut p := 0
          while p + 6 <= f.payload.size do
            let id := readU16BE f.payload p
            let val := readU32BE f.payload (p + 2)
            if id == settingMaxFrameSize && val >= 16384 && val <= 16777215 then
              c := { c with peerMaxFrameSize := val.toNat }
            else if id == settingInitialWindowSize then
              c := { c with peerInitWindow := val.toNat }
            p := p + 6
          c := { c with outBuf := c.outBuf ++ encodeSettingsAck }
      else if f.ftype == framePing then
        if (f.flags &&& flagAck) == 0 then
          c := { c with outBuf := c.outBuf ++ encodePingAck f.payload }
      else if f.ftype == frameWindowUpdate then
        pure ()
      else if f.ftype == framePriority then
        pure ()
      else if f.ftype == frameGoaway then
        c := { c with closed := true }
        break
      else if f.ftype == frameRstStream then
        if f.streamId != 0 then
          cancelled := cancelled.push f.streamId
          c := c.removeStream f.streamId
      else if f.ftype == frameHeaders || f.ftype == frameContinuation then
        if f.streamId == 0 then
          c := { c with outBuf := c.outBuf ++ encodeGoaway c.lastStreamId h2ErrProtocolError, closed := true }
          break
        match stripHeaderFragment f with
        | none =>
          c := { c with outBuf := c.outBuf ++ encodeGoaway c.lastStreamId h2ErrProtocolError, closed := true }
          break
        | some frag =>
          let mut st : H2Stream :=
            match c.findStreamIdx f.streamId with
            | some idx => c.streams[idx]!
            | none => ⟨f.streamId, ByteArray.empty, false, #[], ByteArray.empty, false, false, false⟩
          if f.streamId > c.lastStreamId then
            c := { c with lastStreamId := f.streamId }
          st := { st with hdrBuf := st.hdrBuf ++ frag }
          if f.ftype == frameHeaders && (f.flags &&& flagEndStream) != 0 then
            st := { st with endStream := true }
          if (f.flags &&& flagEndHeaders) != 0 then
            let (okH, hdrs, hp1) := c.hpack.decode st.hdrBuf
            c := { c with hpack := hp1 }
            if !okH then
              c := { c with outBuf := c.outBuf ++ encodeGoaway c.lastStreamId h2ErrCompressionError, closed := true }
              break
            st := { st with headersDone := true, headers := hdrs, hdrBuf := ByteArray.empty }
            if st.endStream && !st.dispatched then
              st := { st with dispatched := true }
              ready := ready.push (mkReadyRequest st)
          c := c.upsertStream st
      else if f.ftype == frameData then
        if f.streamId == 0 then
          c := { c with outBuf := c.outBuf ++ encodeGoaway c.lastStreamId h2ErrProtocolError, closed := true }
          break
        match stripDataPayload f with
        | none =>
          c := { c with outBuf := c.outBuf ++ encodeGoaway c.lastStreamId h2ErrProtocolError, closed := true }
          break
        | some pay =>
          if f.payload.size > 0 then
            let inc := f.payload.size.toUInt32
            c := { c with outBuf := c.outBuf ++ encodeWindowUpdate 0 inc ++ encodeWindowUpdate f.streamId inc }
          match c.findStreamIdx f.streamId with
          | none => pure ()
          | some idx =>
            let mut st := c.streams[idx]!
            st := { st with dataBuf := st.dataBuf ++ pay }
            if (f.flags &&& flagEndStream) != 0 then
              st := { st with endStream := true }
            if st.headersDone && st.endStream && !st.dispatched then
              st := { st with dispatched := true }
              ready := ready.push (mkReadyRequest st)
            c := { c with streams := c.streams.set! idx st }

  if off > 0 then
    c := { c with inBuf := c.inBuf.extract off c.inBuf.size }
  return (c, ready, cancelled)

/-- Queues a unary gRPC response (HEADERS + DATA + trailing HEADERS with `grpc-status`). -/
def H2Conn.sendGrpcResponse (c0 : H2Conn) (streamId : UInt32) (extraHdrs : Array Header)
    (msgs : Array ByteArray) (grpcStatus : Nat) (grpcMessage : String) : H2Conn := Id.run do
  let mut c := c0
  if msgs.size == 0 && grpcStatus != 0 then
    -- Trailers-only error response
    let mut hdrs : Array Header := #[
      ⟨":status", "200"⟩,
      ⟨"content-type", "application/grpc"⟩
    ]
    for i in [0:extraHdrs.size] do hdrs := hdrs.push extraHdrs[i]!
    for i in [0:corsHeaders.size] do hdrs := hdrs.push corsHeaders[i]!
    hdrs := hdrs.push ⟨"grpc-status", toString grpcStatus⟩
    if grpcMessage != "" then
      hdrs := hdrs.push ⟨"grpc-message", percentEncode grpcMessage⟩
    let blk := hpackEncodeHeaders hdrs
    c := { c with outBuf := c.outBuf ++ encodeHeaderBlock streamId blk true c.peerMaxFrameSize }
    return c.removeStream streamId

  let mut hdrs : Array Header := #[
    ⟨":status", "200"⟩,
    ⟨"content-type", "application/grpc"⟩
  ]
  for i in [0:extraHdrs.size] do hdrs := hdrs.push extraHdrs[i]!
  for i in [0:corsHeaders.size] do hdrs := hdrs.push corsHeaders[i]!
  let hblk := hpackEncodeHeaders hdrs
  let mut out := c.outBuf ++ encodeHeaderBlock streamId hblk false c.peerMaxFrameSize
  for i in [0:msgs.size] do
    let framed := grpcEncodeMessage msgs[i]!
    out := out ++ encodeDataFrames streamId framed false c.peerMaxFrameSize
  let mut trailers : Array Header := #[⟨"grpc-status", toString grpcStatus⟩]
  if grpcMessage != "" then
    trailers := trailers.push ⟨"grpc-message", percentEncode grpcMessage⟩
  let tblk := hpackEncodeHeaders trailers
  out := out ++ encodeHeaderBlock streamId tblk true c.peerMaxFrameSize
  c := { c with outBuf := out }
  return c.removeStream streamId

/-- Starts a server-streaming gRPC response on `streamId` by sending initial response `HEADERS`. -/
def H2Conn.startGrpcStream (c0 : H2Conn) (streamId : UInt32) (extraHdrs : Array Header) : H2Conn := Id.run do
  let mut hdrs : Array Header := #[
    ⟨":status", "200"⟩,
    ⟨"content-type", "application/grpc"⟩
  ]
  for i in [0:extraHdrs.size] do hdrs := hdrs.push extraHdrs[i]!
  for i in [0:corsHeaders.size] do hdrs := hdrs.push corsHeaders[i]!
  let hblk := hpackEncodeHeaders hdrs
  let mut c := { c0 with outBuf := c0.outBuf ++ encodeHeaderBlock streamId hblk false c0.peerMaxFrameSize }
  match c.findStreamIdx streamId with
  | some idx =>
    let st := c.streams[idx]!
    c := { c with streams := c.streams.set! idx { st with streaming := true } }
  | none => pure ()
  return c

/-- Pushes one protobuf message on an active HTTP/2 gRPC server stream. -/
def H2Conn.pushGrpcStreamMsg (c : H2Conn) (streamId : UInt32) (payload : ByteArray) : H2Conn :=
  let framed := grpcEncodeMessage payload
  { c with outBuf := c.outBuf ++ encodeDataFrames streamId framed false c.peerMaxFrameSize }

/-- Ends an active HTTP/2 gRPC server stream with trailers (`grpc-status`, optional `grpc-message`). -/
def H2Conn.endGrpcStream (c0 : H2Conn) (streamId : UInt32) (grpcStatus : Nat) (grpcMessage : String) : H2Conn := Id.run do
  let mut trailers : Array Header := #[⟨"grpc-status", toString grpcStatus⟩]
  if grpcMessage != "" then
    trailers := trailers.push ⟨"grpc-message", percentEncode grpcMessage⟩
  let tblk := hpackEncodeHeaders trailers
  let c := { c0 with outBuf := c0.outBuf ++ encodeHeaderBlock streamId tblk true c0.peerMaxFrameSize }
  return c.removeStream streamId

/-- Sends a plain HTTP response (JSON-RPC, health, OPTIONS, 404) on an HTTP/2 stream. -/
def H2Conn.sendHttpResponse (c0 : H2Conn) (streamId : UInt32) (statusCode : String)
    (extraHdrs : Array Header) (body : ByteArray) : H2Conn := Id.run do
  let mut hdrs : Array Header := #[⟨":status", statusCode⟩]
  for i in [0:extraHdrs.size] do hdrs := hdrs.push extraHdrs[i]!
  hdrs := hdrs.push ⟨"content-length", toString body.size⟩
  let hblk := hpackEncodeHeaders hdrs
  let mut out := c0.outBuf
  if body.size == 0 then
    out := out ++ encodeHeaderBlock streamId hblk true c0.peerMaxFrameSize
  else
    out := out ++ encodeHeaderBlock streamId hblk false c0.peerMaxFrameSize
    out := out ++ encodeDataFrames streamId body true c0.peerMaxFrameSize
  return ({ c0 with outBuf := out }).removeStream streamId

end Net.Http2
