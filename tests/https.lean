import Net.Https
import Encoding.Hex

/-! The pure half of `Net.Https`: the request it sends, and the response parser on the framings
HTTP/1.1 allows (Content-Length, chunked with extensions and trailers, close-delimited), interim
responses, keep-alive, several responses in one buffer, every split point, and malformed input; the
bounds on the body and its framing; and a parse resumed as the buffer grows, which must agree with
a parse from the start at every split point while never walking the chunks it has walked. -/

def text (b : ByteArray) : String := String.fromUTF8! b

def describe (p : Https.Parsed) : String :=
  if p.result == 0 then "need more"
  else if p.result == 2 then s!"malformed: {p.resp.err}"
  else s!"{p.resp.status} used {p.used} keep {p.resp.keepAlive} body [{text p.resp.body}]"

def check (label : String) (raw : String) (eof : Bool) : IO Unit :=
  IO.println s!"{label}: {describe (Https.parse raw.toUTF8 eof false)}"

/-- How many proper prefixes of `raw` the parser calls incomplete (it must call all of them so), and
whether the whole of it parses to the same as before. -/
def prefixes (label : String) (raw : String) : IO Unit := do
  let b := raw.toUTF8
  let whole := describe (Https.parse b false false)
  let mut incomplete := 0
  for n in [0:b.size] do
    if (Https.parse (b.extract 0 n) false false).result == 0 then
      incomplete := incomplete + 1
  IO.println s!"{label}: {incomplete} of {b.size} prefixes incomplete; whole: {whole}"

def checkMax (label : String) (raw : String) (eof : Bool) (maxBody : Nat) : IO Unit :=
  IO.println s!"{label}: {describe (Https.parseFrom raw.toUTF8 eof false maxBody Https.fresh)}"

/-- `raw` fed to the parser `step` bytes at a time, each parse resuming the last one: how it ends,
whether every incomplete parse agreed with a parse from the start, and where the last incomplete
parse left the chunk walk. -/
def resumed (label : String) (raw : ByteArray) (step : Nat) (maxBody : Nat) : IO Unit := do
  let mut r := Https.fresh
  let mut n := 0
  let mut agree := true
  let mut last := "none"
  let mut chunkAt := 0
  let mut done := false
  while !done do
    n := if n + step > raw.size then raw.size else n + step
    let b := raw.extract 0 n
    let p := Https.parseFrom b false false maxBody r
    let q := Https.parseFrom b false false maxBody Https.fresh
    if describe p != describe q || p.used != q.used then
      agree := false
    if p.result == 0 then
      r := p.next
      chunkAt := r.chunkAt
    else
      last := if p.result == 2 then describe p else s!"{p.resp.status} used {p.used} body {p.resp.body.size} bytes"
      done := true
    if n == raw.size then
      done := true
  IO.println s!"{label}: {last}; agrees with a fresh parse {agree}; last chunk walk resumed at {chunkAt}"

/-- `n` letters e. -/
def es (n : Nat) : String := Id.run do
  let mut s := ""
  for _ in [0:n] do
    s := s ++ "e"
  return s

/-- A chunked body of `n` one-byte chunks `x`. -/
def tinyChunks (n : Nat) (last : Bool) : ByteArray := Id.run do
  let mut b := "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n".toUTF8
  for _ in [0:n] do
    b := b ++ "1\r\nx\r\n".toUTF8
  if last then
    b := b ++ "0\r\n\r\n".toUTF8
  return b

def main : IO Unit := do
  IO.println (text (Https.request "checkpoints.mainnet.sui.io" "/342451157.binpb.zst"))
  let ok := "HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Length: 5\r\nCache-Control: public, max-age=3600\r\n\r\nhello"
  check "content-length" ok false
  check "content-length, short" "HTTP/1.1 200 OK\r\nContent-Length: 6\r\n\r\nhello" false
  check "content-length, short at eof" "HTTP/1.1 200 OK\r\nContent-Length: 6\r\n\r\nhello" true
  prefixes "content-length prefixes" ok
  -- two responses back to back: the second starts where the first ended
  let two := (ok ++ "HTTP/1.1 404 Not Found\r\ncontent-length: 9\r\nConnection: close\r\n\r\nNot Found").toUTF8
  let p1 := Https.parse two false false
  IO.println s!"first of two: {describe p1}"
  IO.println s!"second of two: {describe (Https.parse (two.extract p1.used two.size) false false)}"
  let chunked := "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5;name=value\r\nhello\r\n1\r\n,\r\nA\r\n world....\r\n0\r\nX-Trailer: yes\r\n\r\n"
  check "chunked" chunked false
  prefixes "chunked prefixes" chunked
  check "chunked, no trailers" "HTTP/1.1 200 OK\r\ntransfer-encoding: Chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\nNEXT" false
  check "chunked, bad size" "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nzz\r\nabc\r\n0\r\n\r\n" false
  check "chunked, missing CRLF" "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabcd\r\n0\r\n\r\n" false
  check "chunked, cut at eof" "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nab" true
  check "close-delimited" "HTTP/1.0 200 ok\r\nContent-type: text/plain\r\n\r\nuntil the end" false
  check "close-delimited at eof" "HTTP/1.0 200 ok\r\nContent-type: text/plain\r\n\r\nuntil the end" true
  check "http/1.0 keep-alive" "HTTP/1.0 200 OK\r\nConnection: Keep-Alive\r\nContent-Length: 2\r\n\r\nhi" false
  check "connection close" "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 2\r\n\r\nhi" false
  check "100 continue first" "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi" false
  check "204" "HTTP/1.1 204 No Content\r\n\r\nHTTP/1.1 200" false
  check "304" "HTTP/1.1 304 Not Modified\r\nContent-Length: 10\r\n\r\n" false
  IO.println s!"head: {describe (Https.parse "HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n".toUTF8 false true)}"
  check "headers incomplete" "HTTP/1.1 200 OK\r\nContent-Len" false
  check "headers incomplete at eof" "HTTP/1.1 200 OK\r\nContent-Len" true
  check "bad status line" "HTTP/2 200\r\n\r\n" false
  check "bad status code" "HTTP/1.1 2x0 OK\r\n\r\n" false
  check "status without reason" "HTTP/1.1 200\r\nContent-Length: 0\r\n\r\n" false
  check "conflicting lengths" "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 3\r\n\r\nhi" false
  check "repeated equal lengths" "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\nhi" false
  check "bad length" "HTTP/1.1 200 OK\r\nContent-Length: 2a\r\n\r\nhi" false
  check "huge length" "HTTP/1.1 200 OK\r\nContent-Length: 99999999999999999999\r\n\r\nhi" false
  check "unknown transfer coding" "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nhi" false
  let r := (Https.parse ok.toUTF8 false false).resp
  IO.println s!"header content-type: [{text (Https.header r "content-type")}]"
  IO.println s!"header CACHE-CONTROL: [{text (Https.header r "CACHE-CONTROL")}]"
  IO.println s!"header absent: [{text (Https.header r "x-goog-expiration")}]"
  IO.println s!"header prefix only: [{text (Https.header r "content")}]"
  -- bounds: refused as soon as the headers or a chunk size say the body is too large
  check "declared length beyond the default cap" "HTTP/1.1 200 OK\r\nContent-Length: 999999999999999\r\n\r\n" false
  check "declared length at the default cap" "HTTP/1.1 200 OK\r\nContent-Length: 1073741824\r\n\r\n" false
  check "declared length past the default cap" "HTTP/1.1 200 OK\r\nContent-Length: 1073741825\r\n\r\n" false
  check "chunk beyond the default cap" "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n7fffffffffff\r\n" false
  checkMax "length at cap 5" ok false 5
  checkMax "length over cap 4" ok false 4
  checkMax "chunks at cap 16" chunked false 16
  checkMax "chunks over cap 15" chunked false 15
  checkMax "close-delimited at cap 13" "HTTP/1.0 200 ok\r\n\r\nuntil the end" true 13
  checkMax "close-delimited over cap 12" "HTTP/1.0 200 ok\r\n\r\nuntil the end" false 12
  check "chunk size line too long" ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1;" ++ es 4100) false
  check "chunk size line at the limit" ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1;" ++ es 4094) false
  check "trailers too long" ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX: " ++ es 65540) false
  check "header block too long" ("HTTP/1.1 200 OK\r\nX: " ++ es 65540) false
  -- the framing of one-byte chunks: 6 bytes on the wire per byte of data, bounded by cap + 1 MiB
  let wire := tinyChunks 300000 false
  IO.println s!"300000 one-byte chunks, unfinished, cap 400000: {describe (Https.parseFrom wire false false 400000 Https.fresh)}"
  IO.println s!"300000 one-byte chunks, unfinished, cap 900000: {describe (Https.parseFrom wire false false 900000 Https.fresh)}"
  -- resumed parses
  resumed "chunked, 7 bytes at a time" chunked.toUTF8 7 1000
  resumed "chunked, 1 byte at a time" chunked.toUTF8 1 1000
  resumed "content-length, 3 at a time" ok.toUTF8 3 1000
  resumed "100 continue, 5 at a time" "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi".toUTF8 5 1000
  resumed "two interims, 1 at a time" "HTTP/1.1 103 Early\r\nLink: x\r\n\r\nHTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi".toUTF8 1 1000
  resumed "1000 one-byte chunks, 64 at a time" (tinyChunks 1000 true) 64 1000
  resumed "1000 one-byte chunks over cap 999, 64 at a time" (tinyChunks 1000 true) 64 999
  resumed "1000 one-byte chunks, unfinished, 64 at a time" (tinyChunks 1000 false) 64 1000
