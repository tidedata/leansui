import Fast
import Crypto.Crc32c

/-!
# Snappy block and framing format

Byte-exact with Rust's `snap` 1.1.0 crate (used by Sui / `mysten-network`'s `BcsSnappyCodec` over
Anemo) and `zui/src/net/snappy.zig`.

Supports both raw Snappy blocks (`compressBlock`, `decompressBlock`, `blockLen`) and the Snappy
framing format (`compressFrame`, `decompressFrame`: stream identifier `\xff\x06\x00\x00sNaPpY`,
compressed/uncompressed/skippable chunks, masked CRC-32C verification, bounded output limit).
-/

namespace Snappy

def maxBlockSize : Nat := 65536
def maxCompressBlockSize : Nat := 76490
def maxTableSize : Nat := 16384
def inputMargin : Nat := 15
def minNonLiteralBlockSize : Nat := 17

/-- The 10-byte Snappy framed stream identifier: `\xff\x06\x00\x00sNaPpY`. -/
def streamIdentifier : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 10
  b := b.push 0xFF
  b := b.push 0x06
  b := b.push 0x00
  b := b.push 0x00
  b := b.push 0x73 -- 's'
  b := b.push 0x4E -- 'N'
  b := b.push 0x61 -- 'a'
  b := b.push 0x50 -- 'P'
  b := b.push 0x70 -- 'p'
  b := b.push 0x59 -- 'Y'
  return b

/-- Result of a Snappy decompression call: `err == ""` on success. -/
structure Result where
  data : ByteArray
  err : String
  deriving Inhabited

def Result.ok (data : ByteArray) : Result := ⟨data, ""⟩
def Result.fail (msg : String) : Result := ⟨ByteArray.empty, msg⟩

def maxCompressedLen (n : Nat) : Nat := 32 + n + n / 6

@[inline] def crc32cMasked (b : ByteArray) (off len : Nat) : UInt32 :=
  Crc32c.mask (Crc32c.hashSlice b off len)

-- ------------------------------------------------------------------ varint

structure VarintRes where
  val : UInt64
  nextPos : Nat
  ok : Bool
  deriving Inhabited

/-- Reads a Snappy varint from `b[off .. stop)`. -/
def readVarintSlice (b : ByteArray) (off stop : Nat) : VarintRes := Id.run do
  let mut v : UInt64 := 0
  let mut shift : UInt64 := 0
  let mut p := off
  let mut i := 0
  while p < stop do
    if i >= 10 then
      return ⟨0, p, false⟩
    let byte := b[p]!
    p := p + 1
    v := v ||| ((byte &&& 0x7F).toUInt64 <<< shift)
    if byte < 0x80 then
      return ⟨v, p, true⟩
    shift := shift + 7
    i := i + 1
  return ⟨0, p, false⟩

/-- Appends a Snappy varint encoding of `v0` to `out`. -/
def pushVarint (out : ByteArray) (v0 : UInt64) : ByteArray := Id.run do
  let mut o := out
  let mut v := v0
  while v >= 0x80 do
    o := o.push ((v.toUInt8) ||| 0x80)
    v := v >>> 7
  return o.push v.toUInt8

/-- Declared uncompressed length of a raw Snappy block in `b[off .. off + len)`. -/
def blockLenSlice (b : ByteArray) (off len : Nat) : Option Nat :=
  let stop := if off + len <= b.size then off + len else b.size
  let r := readVarintSlice b off stop
  if !r.ok || r.val > 0xFFFFFFFF then none
  else some r.val.toNat

def blockLen (b : ByteArray) : Option Nat := blockLenSlice b 0 b.size

-- ------------------------------------------------------------------ raw block decompression

/-- Decompresses one raw Snappy block from `b[off .. off + len)`, checking `outLen <= maxOut`. -/
def decompressBlockSlice (b : ByteArray) (off len maxOut : Nat) : Result := Id.run do
  if off > b.size || len > b.size - off then
    return Result.fail "corrupt"
  let stop := off + len
  let hdr := readVarintSlice b off stop
  if !hdr.ok then
    return Result.fail "corrupt"
  if hdr.val > 0xFFFFFFFF then
    return Result.fail "too large"
  let outLen := hdr.val.toNat
  if outLen > maxOut then
    return Result.fail "too large"
  let mut out := ByteArray.emptyWithCapacity (min outLen (len * 64 + 64))
  let mut s := hdr.nextPos
  while s < stop do
    let tag := b[s]!.toNat
    s := s + 1
    let kind := tag &&& 3
    if kind == 0 then
      -- literal
      let mut litLen := tag >>> 2
      if litLen < 60 then
        litLen := litLen + 1
      else
        let nb := litLen - 59
        if nb > stop - s then
          return Result.fail "corrupt"
        let mut v : Nat := 0
        for i in [0:nb] do
          v := v ||| (b[s + i]!.toNat <<< (8 * i))
        s := s + nb
        litLen := v + 1
      if litLen > stop - s || litLen > outLen - out.size then
        return Result.fail "corrupt"
      out := b.copySlice s out out.size litLen
      s := s + litLen
    else
      -- copy
      let mut copyLen : Nat := 0
      let mut copyOff : Nat := 0
      if kind == 1 then
        if s + 1 > stop then
          return Result.fail "corrupt"
        copyLen := 4 + ((tag >>> 2) &&& 7)
        copyOff := ((tag >>> 5) <<< 8) ||| b[s]!.toNat
        s := s + 1
      else if kind == 2 then
        if s + 2 > stop then
          return Result.fail "corrupt"
        copyLen := 1 + (tag >>> 2)
        copyOff := (Fast.le16 b s).toNat
        s := s + 2
      else
        if s + 4 > stop then
          return Result.fail "corrupt"
        copyLen := 1 + (tag >>> 2)
        copyOff := (Fast.le32 b s).toNat
        s := s + 4
      if copyOff == 0 || copyOff > out.size || copyLen > outLen - out.size then
        return Result.fail "corrupt"
      let base := out.size - copyOff
      if copyOff >= copyLen then
        out := out.copySlice base out out.size copyLen
      else
        for i in [0:copyLen] do
          out := out.push out[base + i]!
  if out.size != outLen then
    return Result.fail "corrupt"
  return Result.ok out

/-- Decompresses one raw Snappy block, bounded by `maxOut`. -/
def decompressBlock (b : ByteArray) (maxOut : Nat) : Result :=
  decompressBlockSlice b 0 b.size maxOut

-- ------------------------------------------------------------------ raw block compression

@[inline] def hash32 (x : UInt32) (shift : UInt32) : Nat :=
  ((x * 0x1E35A7BD) >>> shift).toNat

@[inline] def load32 (b : ByteArray) (i : Nat) : UInt32 :=
  (Fast.le32 b i).toUInt32

def emitLiteral (dst : ByteArray) (src : ByteArray) (litStart litEnd : Nat) : ByteArray := Id.run do
  let len := litEnd - litStart
  let n := len - 1
  let mut o := dst
  if n <= 59 then
    o := o.push (n <<< 2).toUInt8
  else if n < 256 then
    o := (o.push (60 <<< 2).toUInt8).push n.toUInt8
  else
    o := Fast.push16 (o.push (61 <<< 2).toUInt8) n.toUInt64
  return src.copySlice litStart o o.size len

@[inline] def emitCopy2 (dst : ByteArray) (offset len : Nat) : ByteArray :=
  Fast.push16 (dst.push (((len - 1) <<< 2) ||| 2).toUInt8) offset.toUInt64

def emitCopy (dst : ByteArray) (offset lenIn : Nat) : ByteArray := Id.run do
  let mut o := dst
  let mut len := lenIn
  while len >= 68 do
    o := emitCopy2 o offset 64
    len := len - 64
  if len > 64 then
    o := emitCopy2 o offset 60
    len := len - 60
  if len <= 11 && offset <= 2047 then
    let b0 := (((offset >>> 8) <<< 5) ||| ((len - 4) <<< 2) ||| 1).toUInt8
    let b1 := (offset &&& 0xFF).toUInt8
    o := (o.push b0).push b1
  else
    o := emitCopy2 o offset len
  return o

/-- Extends a match starting at `s` and `cand` within `src[0 .. srcStop)`. Returns new `s`. -/
def extendMatch (src : ByteArray) (srcStop sIn candIn : Nat) : Nat := Id.run do
  let mut s := sIn
  let mut cand := candIn
  while s + 8 <= srcStop do
    let x := Fast.le64 src s
    let y := Fast.le64 src cand
    if x == y then
      s := s + 8
      cand := cand + 8
    else
      let mut d := x ^^^ y
      while (d &&& 0xFF) == 0 do
        s := s + 1
        d := d >>> 8
      return s
  while s < srcStop && src[s]! == src[cand]! do
    s := s + 1
    cand := cand + 1
  return s

/-- Compresses one chunk `src[chunkOff .. chunkOff + chunkLen)` (at most `maxBlockSize` bytes) and
appends the compressed tokens to `dst0`. Exact match with Rust `snap` 1.1.0. -/
def compressChunk (dst0 src : ByteArray) (chunkOff chunkLen : Nat) : ByteArray := Id.run do
  let stop := chunkOff + chunkLen
  if chunkLen < minNonLiteralBlockSize then
    return emitLiteral dst0 src chunkOff stop
  let mut shift : UInt32 := 24 -- 32 - 8
  let mut tableSize : Nat := 256
  while tableSize < maxTableSize && tableSize < chunkLen do
    shift := shift - 1
    tableSize := tableSize * 2
  let mut table : Array Nat := Array.replicate tableSize 0
  let mut dst := dst0
  let mut s : Nat := 1
  let sLimit := chunkLen - inputMargin
  let mut nextEmit : Nat := 0
  let mut nextHash := hash32 (load32 src (chunkOff + s)) shift
  let mut done := false
  while !done do
    let mut skip : Nat := 32
    let mut candidate : Nat := 0
    let mut sNext := s
    repeat
      s := sNext
      let between := skip >>> 5
      sNext := s + between
      skip := skip + between
      if sNext > sLimit then
        done := true
        break
      candidate := table[nextHash]!
      table := table.set! nextHash s
      nextHash := hash32 (load32 src (chunkOff + sNext)) shift
      if load32 src (chunkOff + s) == load32 src (chunkOff + candidate) then
        break
    if done then
      break
    dst := emitLiteral dst src (chunkOff + nextEmit) (chunkOff + s)
    repeat
      let base := s
      let newS := extendMatch src stop (chunkOff + s + 4) (chunkOff + candidate + 4)
      s := newS - chunkOff
      let offset := base - candidate
      let len := s - base
      dst := emitCopy dst offset len
      nextEmit := s
      if s >= sLimit then
        done := true
        break
      let x := Fast.le64 src (chunkOff + s - 1)
      let prevHash := hash32 x.toUInt32 shift
      table := table.set! prevHash (s - 1)
      let curWord := (x >>> 8).toUInt32
      let curHash := hash32 curWord shift
      candidate := table[curHash]!
      table := table.set! curHash s
      let y := load32 src (chunkOff + candidate)
      if curWord != y then
        nextHash := hash32 (x >>> 16).toUInt32 shift
        s := s + 1
        break
  if nextEmit < chunkLen then
    dst := emitLiteral dst src (chunkOff + nextEmit) stop
  return dst

/-- Compresses `src[srcOff .. srcOff + srcLen)` as a raw Snappy block. -/
def compressBlockSlice (src : ByteArray) (srcOff srcLen : Nat) : ByteArray := Id.run do
  if srcLen == 0 then
    return (ByteArray.emptyWithCapacity 1).push 0
  let mut out := ByteArray.emptyWithCapacity (maxCompressedLen srcLen)
  out := pushVarint out srcLen.toUInt64
  let mut p := srcOff
  let stop := srcOff + srcLen
  while p < stop do
    let rem := stop - p
    let n := if rem < maxBlockSize then rem else maxBlockSize
    out := compressChunk out src p n
    p := p + n
  return out

/-- Compresses `src` as a raw Snappy block. -/
def compressBlock (src : ByteArray) : ByteArray := compressBlockSlice src 0 src.size

-- ------------------------------------------------------------------ framed stream

/-- Decompresses a Snappy framed stream (`snap::read::FrameDecoder` semantics), bounding output at
`maxOut` bytes. -/
def decompressFrame (input : ByteArray) (maxOut : Nat) : Result := Id.run do
  let mut out := ByteArray.emptyWithCapacity (if input.size < maxOut then input.size else maxOut)
  let mut p : Nat := 0
  let mut seenIdent := false
  while p < input.size do
    if input.size - p < 4 then
      return Result.fail "corrupt"
    let ty := input[p]!.toNat
    let len := input[p + 1]!.toNat ||| (input[p + 2]!.toNat <<< 8) ||| (input[p + 3]!.toNat <<< 16)
    if !seenIdent then
      if ty != 0xFF then
        return Result.fail "stream header"
      seenIdent := true
    if len > maxCompressBlockSize then
      return Result.fail "unsupported chunk"
    p := p + 4
    if input.size - p < len then
      return Result.fail "corrupt"
    let bodyOff := p
    p := p + len
    if ty == 0xFF then
      if len != 6 || !Fast.sameAt input bodyOff streamIdentifier 4 6 then
        return Result.fail "stream header"
    else if ty >= 0x02 && ty <= 0x7F then
      return Result.fail "unsupported chunk"
    else if ty >= 0x80 && ty <= 0xFE then
      -- skippable chunk
      continue
    else if ty == 0x01 then
      -- uncompressed data chunk
      if len < 4 then
        return Result.fail "unsupported chunk"
      let n := len - 4
      if n > maxBlockSize then
        return Result.fail "unsupported chunk"
      let expect := (Fast.le32 input bodyOff).toUInt32
      if crc32cMasked input (bodyOff + 4) n != expect then
        return Result.fail "checksum"
      if n > maxOut - out.size then
        return Result.fail "too large"
      out := input.copySlice (bodyOff + 4) out out.size n
    else
      -- ty == 0x00: compressed data chunk
      if len < 4 then
        return Result.fail "unsupported chunk"
      let expect := (Fast.le32 input bodyOff).toUInt32
      let blkOff := bodyOff + 4
      let blkLen := len - 4
      match blockLenSlice input blkOff blkLen with
      | none => return Result.fail "corrupt"
      | some dn =>
        if dn > maxBlockSize then
          return Result.fail "unsupported chunk"
        if dn > maxOut - out.size then
          return Result.fail "too large"
        let r := decompressBlockSlice input blkOff blkLen dn
        if r.err != "" then
          return r
        if crc32cMasked r.data 0 r.data.size != expect then
          return Result.fail "checksum"
        out := r.data.copySlice 0 out out.size r.data.size
  return Result.ok out

/-- Compresses `input` into a Snappy framed stream (`snap::write::FrameEncoder` semantics for one
`write_all`). Empty input yields empty output. -/
def compressFrame (input : ByteArray) : ByteArray := Id.run do
  if input.size == 0 then
    return ByteArray.empty
  let chunks := (input.size + maxBlockSize - 1) / maxBlockSize
  let mut out := ByteArray.emptyWithCapacity (10 + chunks * 12 + input.size)
  out := out ++ streamIdentifier
  let mut p : Nat := 0
  while p < input.size do
    let rem := input.size - p
    let n := if rem < maxBlockSize then rem else maxBlockSize
    let comp := compressBlockSlice input p n
    let sum := crc32cMasked input p n
    let useRaw := comp.size >= n - n / 8
    let payloadLen := if useRaw then n else comp.size
    let chunkLen := 4 + payloadLen
    out := out.push (if useRaw then 0x01 else 0x00)
    out := out.push (chunkLen &&& 0xFF).toUInt8
    out := out.push ((chunkLen >>> 8) &&& 0xFF).toUInt8
    out := out.push ((chunkLen >>> 16) &&& 0xFF).toUInt8
    out := Fast.push32 out sum.toUInt64
    if useRaw then
      out := input.copySlice p out out.size n
    else
      out := comp.copySlice 0 out out.size comp.size
    p := p + n
  return out

end Snappy
