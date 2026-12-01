import Fast
import Crypto.Crc32c
import Encoding.Snappy
import Encoding.Zstd

/-!
# Compressed Chunked Segment Store & `--age-out` Retention Pruning

Pure-Lean 4 implementation inspired by `zui/src/store/chunk.zig`, `zui/src/store/cache.zig`,
and `zui/src/store/agepend.zig`:

- **Chunk Frame Format (`"ZCHK"`, 40-byte header + compressed body + 4-byte CRC-32C)**:
  - `[0..4)`   magic `"ZCHK"` (`0x4B48435A`, LE)
  - `[4]`      format version (`1`)
  - `[5]`      codec (`0` = raw, `1` = Snappy block, `2` = RFC 8878 Zstd raw frame)
  - `[6..8)`   flags (LE)
  - `[8..16)`  `firstSeq : UInt64` (LE)
  - `[16..24)` `lastSeq : UInt64` (LE), invariant `firstSeq <= lastSeq`
  - `[24..28)` `logicalLen : UInt32` (LE), uncompressed byte length
  - `[28..32)` `bodyLen : UInt32` (LE), stored body byte length
  - `[32..36)` `payloadCrc : UInt32` (LE), CRC-32C of logical payload
  - `[36..40)` `segmentId : UInt32` (LE)
  - `[40 .. 40 + bodyLen)` stored body
  - `[40 + bodyLen .. 44 + bodyLen)` `frameCrc : UInt32` (LE), CRC-32C of header + stored body
- **Decoded-Chunk LRU Cache (`ChunkCache`)**: bounded by both entry count and byte budget,
  with segment-level invalidation on segment retirement.
- **Retention & `--age-out` Pruning Engine (`RetentionPolicy`, `SegmentMeta`, `planAgeOut`,
  `applyAgeOut`)**: computes a pin-safe retention watermark, identifies hole-punch / retire
  candidates, and guarantees that unsealed segments, pinned segments, and any segment holding
  checkpoints `>= watermark` (or `>= pinnedMinSeq`) are never pruned.
-/

namespace Sui.StoreChunk

-- ------------------------------------------------------------------ Constants

def chunkMagic     : UInt32 := 0x4B48435A -- "ZCHK"
def chunkVersion   : UInt8  := 1
def chunkHeaderLen : Nat    := 40
def chunkFooterLen : Nat    := 4
def chunkMinLen    : Nat    := chunkHeaderLen + chunkFooterLen

def codecRaw    : UInt8 := 0
def codecSnappy : UInt8 := 1
def codecZstd   : UInt8 := 2

def maxLogicalChunkBytes : Nat := 64 * 1024 * 1024

-- ------------------------------------------------------------------ Zstd raw frame helper

/-- Wraps `data` in a valid RFC 8878 Zstandard frame using raw blocks (max 128 KiB per block).
Decompresses identically via `Zstd.decompressAtMost` and `libzstd`. -/
def zstdWrapRaw (data : ByteArray) : ByteArray := Id.run do
  let n := data.size
  let mut out := ByteArray.emptyWithCapacity (n + 64)
  out := Fast.push32 out 0xFD2FB528
  out := out.push 0x80
  out := out.push 0x38
  out := Fast.push32 out n.toUInt64
  if n == 0 then
    out := out.push 1 |>.push 0 |>.push 0
    return out
  let blockLimit : Nat := 131072
  let numBlocks := (n + blockLimit - 1) / blockLimit
  for bIdx in [0:numBlocks] do
    let off := bIdx * blockLimit
    let rem := n - off
    let chunk := if rem > blockLimit then blockLimit else rem
    let last : Nat := if off + chunk == n then 1 else 0
    let hdr : UInt64 := ((chunk <<< 3) ||| last).toUInt64
    out := out.push hdr.toUInt8
    out := out.push (hdr >>> 8).toUInt8
    out := out.push (hdr >>> 16).toUInt8
    out := data.copySlice off out out.size chunk
  return out

-- ------------------------------------------------------------------ Chunk Header & Framing

structure ChunkHeader where
  version    : UInt8
  codec      : UInt8
  flags      : UInt16
  firstSeq   : UInt64
  lastSeq    : UInt64
  logicalLen : UInt32
  bodyLen    : UInt32
  payloadCrc : UInt32
  segmentId  : UInt32
  deriving Inhabited

def emptyChunkHeader : ChunkHeader :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

structure ChunkDecodeResult where
  ok      : Bool
  err     : String
  header  : ChunkHeader
  payload : ByteArray
  deriving Inhabited

def ChunkDecodeResult.fail (msg : String) : ChunkDecodeResult :=
  ⟨false, msg, emptyChunkHeader, ByteArray.empty⟩

/-- Compresses `payload` according to `codec` (`0 = raw`, `1 = snappy`, `2 = zstd`).
Unknown codecs fall back to raw (`0`). Returns `(actualCodec, bodyBytes)`. -/
def compressBody (codec : UInt8) (payload : ByteArray) : UInt8 × ByteArray :=
  if codec == codecRaw then
    (codecRaw, payload)
  else if codec == codecSnappy then
    (codecSnappy, Snappy.compressBlock payload)
  else if codec == codecZstd then
    (codecZstd, zstdWrapRaw payload)
  else
    (codecRaw, payload)

/-- Decompresses a stored chunk body slice according to `codec`, enforcing exact `logicalLen`. -/
def decompressBody (codec : UInt8) (frame : ByteArray) (bodyOff bodyLen logicalLen : Nat) :
    Bool × String × ByteArray :=
  if logicalLen > maxLogicalChunkBytes then
    (false, "logical chunk length exceeds limit", ByteArray.empty)
  else if codec == codecRaw then
    if bodyLen != logicalLen then
      (false, "raw chunk body length mismatch", ByteArray.empty)
    else
      (true, "", frame.extract bodyOff (bodyOff + bodyLen))
  else if codec == codecSnappy then
    let r := Snappy.decompressBlockSlice frame bodyOff bodyLen logicalLen
    if r.err != "" then
      (false, "snappy decompress error: " ++ r.err, ByteArray.empty)
    else if r.data.size != logicalLen then
      (false, "snappy decompressed size mismatch", ByteArray.empty)
    else
      (true, "", r.data)
  else if codec == codecZstd then
    let body := frame.extract bodyOff (bodyOff + bodyLen)
    let (data, err) := Zstd.decompressAtMost body logicalLen
    if err != "" then
      (false, "zstd decompress error: " ++ err, ByteArray.empty)
    else if data.size != logicalLen then
      (false, "zstd decompressed size mismatch", ByteArray.empty)
    else
      (true, "", data)
  else
    (false, "unsupported chunk codec", ByteArray.empty)

/-- Encodes a 40-byte chunk header prefix for an already-prepared body. -/
def encodeChunkHeader (h : ChunkHeader) : ByteArray :=
  let b := ByteArray.emptyWithCapacity chunkHeaderLen
  let b := Fast.push32 b chunkMagic.toUInt64
  let b := b.push h.version
  let b := b.push h.codec
  let b := Fast.push16 b h.flags.toUInt64
  let b := Fast.push64 b h.firstSeq
  let b := Fast.push64 b h.lastSeq
  let b := Fast.push32 b h.logicalLen.toUInt64
  let b := Fast.push32 b h.bodyLen.toUInt64
  let b := Fast.push32 b h.payloadCrc.toUInt64
  Fast.push32 b h.segmentId.toUInt64

/-- Encodes a payload and metadata into a CRC-32C-framed chunk (`"ZCHK"` + header + body + CRC-32C). -/
def encodeChunk (segmentId : UInt32) (firstSeq lastSeq : UInt64) (codec : UInt8)
    (payload : ByteArray) : ByteArray :=
  let (actualCodec, body) := compressBody codec payload
  let payloadCrc := Crc32c.hash payload
  let hdr : ChunkHeader :=
    ⟨chunkVersion, actualCodec, 0, firstSeq, lastSeq,
      payload.size.toUInt32, body.size.toUInt32, payloadCrc, segmentId⟩
  let prefixBytes := encodeChunkHeader hdr ++ body
  let frameCrc := Crc32c.hash prefixBytes
  Fast.push32 prefixBytes frameCrc.toUInt64

/-- Encodes a chunk choosing the smallest representation among Snappy and Raw (or forcing raw when
compression does not shrink the body). -/
def encodeChunkAuto (segmentId : UInt32) (firstSeq lastSeq : UInt64) (payload : ByteArray) : ByteArray :=
  let sn := Snappy.compressBlock payload
  if sn.size < payload.size then
    encodeChunk segmentId firstSeq lastSeq codecSnappy payload
  else
    encodeChunk segmentId firstSeq lastSeq codecRaw payload

/-- Decodes and strictly verifies a CRC-32C-framed chunk:
1. Minimum length & exact total frame length (`40 + bodyLen + 4`)
2. Magic `"ZCHK"`, version `1`, valid codec `0..2`, valid checkpoint range `firstSeq <= lastSeq`
3. Frame CRC-32C over header + body BEFORE decompression
4. Decompression to exact `logicalLen`
5. Logical payload CRC-32C check AFTER decompression. -/
def decodeChunk (frame : ByteArray) : ChunkDecodeResult :=
  if frame.size < chunkMinLen then
    ChunkDecodeResult.fail "chunk frame too short"
  else if Fast.le32 frame 0 != chunkMagic.toUInt64 then
    ChunkDecodeResult.fail "bad chunk magic"
  else if frame[4]! != chunkVersion then
    ChunkDecodeResult.fail "unsupported chunk version"
  else
    let codec := frame[5]!
    if codec > codecZstd then
      ChunkDecodeResult.fail "unsupported chunk codec"
    else
      let flags := (Fast.le16 frame 6).toUInt16
      let firstSeq := Fast.le64 frame 8
      let lastSeq := Fast.le64 frame 16
      if firstSeq > lastSeq then
        ChunkDecodeResult.fail "invalid chunk checkpoint range"
      else
        let logicalLen := (Fast.le32 frame 24).toUInt32
        let bodyLen := (Fast.le32 frame 28).toUInt32
        let payloadCrc := (Fast.le32 frame 32).toUInt32
        let segmentId := (Fast.le32 frame 36).toUInt32
        if chunkHeaderLen + bodyLen.toNat + chunkFooterLen != frame.size then
          ChunkDecodeResult.fail "chunk frame length mismatch"
        else
          let wantFrameCrc := Fast.le32 frame (chunkHeaderLen + bodyLen.toNat)
          let gotFrameCrc := (Crc32c.hashSlice frame 0 (chunkHeaderLen + bodyLen.toNat)).toUInt64
          if wantFrameCrc != gotFrameCrc then
            ChunkDecodeResult.fail "chunk frame CRC-32C mismatch"
          else
            let (okDec, errDec, payload) :=
              decompressBody codec frame chunkHeaderLen bodyLen.toNat logicalLen.toNat
            if !okDec then
              ChunkDecodeResult.fail errDec
            else if Crc32c.hash payload != payloadCrc then
              ChunkDecodeResult.fail "chunk logical payload CRC-32C mismatch"
            else
              let hdr : ChunkHeader :=
                ⟨chunkVersion, codec, flags, firstSeq, lastSeq,
                  logicalLen, bodyLen, payloadCrc, segmentId⟩
              ⟨true, "", hdr, payload⟩

-- ------------------------------------------------------------------ Chunked Segment Container

structure ChunkDirEntry where
  chunkIdx   : UInt32
  firstSeq   : UInt64
  lastSeq    : UInt64
  frameOff   : UInt64
  frameLen   : UInt32
  logicalLen : UInt32
  codec      : UInt8
  deriving Inhabited

structure ChunkedSegment where
  segmentId : UInt32
  epoch     : UInt64
  firstSeq  : UInt64
  lastSeq   : UInt64
  hasChunks : Bool
  sealed    : Bool
  pinned    : Bool
  blob      : ByteArray
  dir       : Array ChunkDirEntry
  deriving Inhabited

def ChunkedSegment.empty (segmentId : UInt32) (epoch : UInt64) : ChunkedSegment :=
  ⟨segmentId, epoch, 0, 0, false, false, false, ByteArray.empty, #[]⟩

/-- Appends one compressed chunk covering `[firstSeq, lastSeq]` to an unsealed segment. -/
def ChunkedSegment.appendChunk (seg : ChunkedSegment) (firstSeq lastSeq : UInt64)
    (codec : UInt8) (payload : ByteArray) : ChunkedSegment :=
  if seg.sealed || firstSeq > lastSeq then
    seg
  else
    let frame := encodeChunk seg.segmentId firstSeq lastSeq codec payload
    let off := seg.blob.size.toUInt64
    let cIdx := seg.dir.size.toUInt32
    let actualCodec := if codec <= codecZstd then codec else codecRaw
    let ent : ChunkDirEntry :=
      ⟨cIdx, firstSeq, lastSeq, off, frame.size.toUInt32, payload.size.toUInt32, actualCodec⟩
    let newFirst := if !seg.hasChunks || firstSeq < seg.firstSeq then firstSeq else seg.firstSeq
    let newLast := if !seg.hasChunks || lastSeq > seg.lastSeq then lastSeq else seg.lastSeq
    { seg with
      firstSeq := newFirst,
      lastSeq := newLast,
      hasChunks := true,
      blob := seg.blob ++ frame,
      dir := seg.dir.push ent
    }

def ChunkedSegment.seal (seg : ChunkedSegment) : ChunkedSegment :=
  { seg with sealed := true }

def ChunkedSegment.setPinned (seg : ChunkedSegment) (pinned : Bool) : ChunkedSegment :=
  { seg with pinned := pinned }

/-- Finds the directory index of the first chunk containing checkpoint `seq`. -/
def ChunkedSegment.findChunkForSeq (seg : ChunkedSegment) (seq : UInt64) : Option Nat := Id.run do
  for i in [0:seg.dir.size] do
    let e := seg.dir[i]!
    if e.firstSeq <= seq && seq <= e.lastSeq then
      return some i
  return none

/-- Extracts and decodes chunk `idx` from `seg`, checking magic, CRC-32C, and decompression. -/
def ChunkedSegment.readChunk (seg : ChunkedSegment) (idx : Nat) : ChunkDecodeResult :=
  if idx >= seg.dir.size then
    ChunkDecodeResult.fail "chunk index out of bounds"
  else
    let e := seg.dir[idx]!
    let off := e.frameOff.toNat
    let len := e.frameLen.toNat
    if off + len > seg.blob.size then
      ChunkDecodeResult.fail "chunk slice out of segment bounds"
    else
      decodeChunk (seg.blob.extract off (off + len))

/-- Verifies every chunk in `seg` in order. -/
def ChunkedSegment.verifyAll (seg : ChunkedSegment) : Bool := Id.run do
  for i in [0:seg.dir.size] do
    let r := seg.readChunk i
    if !r.ok then
      return false
  return true

-- ------------------------------------------------------------------ Decoded-Chunk LRU Cache

structure CacheEntry where
  segmentId : UInt32
  chunkIdx  : UInt32
  lastUsed  : UInt64
  payload   : ByteArray
  deriving Inhabited

structure ChunkCache where
  maxEntries : Nat
  maxBytes   : Nat
  totalBytes : Nat
  clock      : UInt64
  hits       : Nat
  misses     : Nat
  evictions  : Nat
  entries    : Array CacheEntry
  deriving Inhabited

def ChunkCache.create (maxEntries maxBytes : Nat) : ChunkCache :=
  ⟨maxEntries, maxBytes, 0, 0, 0, 0, 0, #[]⟩

/-- Looks up `(segId, chunkIdx)` in the LRU cache, updating recency and hit/miss counters. -/
def ChunkCache.get (c : ChunkCache) (segId chunkIdx : UInt32) : Option ByteArray × ChunkCache := Id.run do
  let nextClock := c.clock + 1
  for i in [0:c.entries.size] do
    let e := c.entries[i]!
    if e.segmentId == segId && e.chunkIdx == chunkIdx then
      let updated := c.entries.set! i { e with lastUsed := nextClock }
      return (some e.payload, { c with clock := nextClock, hits := c.hits + 1, entries := updated })
  return (none, { c with clock := nextClock, misses := c.misses + 1 })

/-- Removes the entry at index `idx` from `entries` preserving remaining entries. -/
def removeEntryAt (entries : Array CacheEntry) (idx : Nat) : Array CacheEntry := Id.run do
  let mut out : Array CacheEntry := Array.emptyWithCapacity (entries.size - 1)
  for i in [0:entries.size] do
    if i != idx then
      out := out.push entries[i]!
  return out

/-- Finds the index of the least-recently-used entry in a non-empty cache array. -/
def findLruIndex (entries : Array CacheEntry) : Nat := Id.run do
  let mut bestIdx : Nat := 0
  let mut bestTick : UInt64 := if entries.size > 0 then entries[0]!.lastUsed else 0
  for i in [1:entries.size] do
    let t := entries[i]!.lastUsed
    if t < bestTick then
      bestTick := t
      bestIdx := i
  return bestIdx

/-- Inserts or updates `(segId, chunkIdx) -> payload` in `c`, evicting LRU entries to enforce
`maxEntries` and `maxBytes`. -/
def ChunkCache.put (c : ChunkCache) (segId chunkIdx : UInt32) (payload : ByteArray) : ChunkCache := Id.run do
  if c.maxEntries == 0 || (c.maxBytes > 0 && payload.size > c.maxBytes) then
    return c
  let nextClock := c.clock + 1
  let mut entries := c.entries
  let mut totalBytes := c.totalBytes
  let mut evictions := c.evictions
  -- Update existing entry if present
  let mut found := false
  for i in [0:entries.size] do
    let e := entries[i]!
    if e.segmentId == segId && e.chunkIdx == chunkIdx then
      totalBytes := totalBytes - e.payload.size + payload.size
      entries := entries.set! i ⟨segId, chunkIdx, nextClock, payload⟩
      found := true
      break
  if !found then
    entries := entries.push ⟨segId, chunkIdx, nextClock, payload⟩
    totalBytes := totalBytes + payload.size
  -- Evict LRU entries until both entry count and byte limits hold (bounded by entries.size)
  let maxIters := entries.size
  for _ in [0:maxIters] do
    let overCount := entries.size > c.maxEntries
    let overBytes := c.maxBytes > 0 && totalBytes > c.maxBytes
    if (!overCount && !overBytes) || entries.size == 0 then
      break
    let victimIdx := findLruIndex entries
    let victim := entries[victimIdx]!
    totalBytes := totalBytes - victim.payload.size
    entries := removeEntryAt entries victimIdx
    evictions := evictions + 1
  return { c with
    totalBytes := totalBytes,
    clock := nextClock,
    evictions := evictions,
    entries := entries
  }

/-- Evicts all cached decoded chunks belonging to a retired segment `segId`. -/
def ChunkCache.invalidateSegment (c : ChunkCache) (segId : UInt32) : ChunkCache := Id.run do
  let mut kept : Array CacheEntry := Array.emptyWithCapacity c.entries.size
  let mut totalBytes : Nat := 0
  let mut removed : Nat := 0
  for i in [0:c.entries.size] do
    let e := c.entries[i]!
    if e.segmentId == segId then
      removed := removed + 1
    else
      kept := kept.push e
      totalBytes := totalBytes + e.payload.size
  return { c with totalBytes := totalBytes, evictions := c.evictions + removed, entries := kept }

/-- Reads chunk `idx` of `seg` through `cache`, decoding and populating the cache on a miss. -/
def readChunkCached (seg : ChunkedSegment) (idx : Nat) (cache : ChunkCache) :
    ChunkDecodeResult × ChunkCache :=
  let (hit, cache1) := cache.get seg.segmentId idx.toUInt32
  match hit with
  | some payload =>
    if idx < seg.dir.size then
      let e := seg.dir[idx]!
      let hdr : ChunkHeader :=
        ⟨chunkVersion, e.codec, 0, e.firstSeq, e.lastSeq,
          e.logicalLen, e.frameLen, Crc32c.hash payload, seg.segmentId⟩
      (⟨true, "", hdr, payload⟩, cache1)
    else
      (ChunkDecodeResult.fail "chunk index out of bounds", cache1)
  | none =>
    let res := seg.readChunk idx
    if res.ok then
      (res, cache1.put seg.segmentId idx.toUInt32 res.payload)
    else
      (res, cache1)

-- ------------------------------------------------------------------ Retention & `--age-out` Pruning

structure RetentionPolicy where
  /-- Minimum checkpoint window behind `headSeq` to always retain (`[headSeq - retainCheckpoints, headSeq]`). -/
  retainCheckpoints : UInt64
  /-- Active snapshot/reader pin: if `some p`, no checkpoint `seq >= p` may ever be pruned. -/
  pinnedMinSeq      : Option UInt64
  /-- Optional cap on segments retired per pruning pass (`0` = unlimited). -/
  maxPrunePerPass   : Nat
  deriving Inhabited

structure SegmentMeta where
  segmentId : UInt32
  epoch     : UInt64
  firstSeq  : UInt64
  lastSeq   : UInt64
  sizeBytes : UInt64
  sealed    : Bool
  pinned    : Bool
  deriving Inhabited

def ChunkedSegment.meta (seg : ChunkedSegment) : SegmentMeta :=
  ⟨seg.segmentId, seg.epoch, seg.firstSeq, seg.lastSeq,
    seg.blob.size.toUInt64, seg.sealed, seg.pinned⟩

/-- Computes the safe retention watermark from `pol` and `headSeq`.
Every checkpoint `seq >= effectiveWatermark pol headSeq` MUST be retained:
- `effectiveWatermark pol headSeq <= headSeq`
- If `pol.pinnedMinSeq = some pin`, `effectiveWatermark pol headSeq <= pin`. -/
def effectiveWatermark (pol : RetentionPolicy) (headSeq : UInt64) : UInt64 :=
  let ageFloor := if headSeq > pol.retainCheckpoints then headSeq - pol.retainCheckpoints else 0
  match pol.pinnedMinSeq with
  | none => ageFloor
  | some pin => if pin < ageFloor then pin else ageFloor

/-- Predicate for whether a segment is safe to retire / hole-punch at `watermark`.
A segment is prunable iff it is sealed, not pinned, and its entire checkpoint range lies strictly
below `watermark` (`seg.lastSeq < watermark`). -/
def segCanPrune (watermark : UInt64) (seg : SegmentMeta) : Bool :=
  seg.sealed && !seg.pinned && seg.lastSeq < watermark

structure HoleRange where
  segmentId : UInt32
  firstSeq  : UInt64
  lastSeq   : UInt64
  reclaimBytes : UInt64
  deriving Inhabited

structure AgeOutPlan where
  watermark    : UInt64
  prunable     : Array SegmentMeta
  retained     : Array SegmentMeta
  holes        : Array HoleRange
  reclaimBytes : UInt64
  deriving Inhabited

/-- Plans one `--age-out` pruning pass over `segs` without mutating any state.
Partitions `segs` into `prunable` (sealed, unpinned, `lastSeq < watermark`, capped by
`pol.maxPrunePerPass` when nonzero) and `retained`. -/
def planAgeOut (pol : RetentionPolicy) (headSeq : UInt64) (segs : Array SegmentMeta) : AgeOutPlan := Id.run do
  let wm := effectiveWatermark pol headSeq
  let mut prunable : Array SegmentMeta := #[]
  let mut retained : Array SegmentMeta := #[]
  let mut holes : Array HoleRange := #[]
  let mut reclaimBytes : UInt64 := 0
  for i in [0:segs.size] do
    let seg := segs[i]!
    let underCap := pol.maxPrunePerPass == 0 || prunable.size < pol.maxPrunePerPass
    if underCap && segCanPrune wm seg then
      let hr : HoleRange := ⟨seg.segmentId, seg.firstSeq, seg.lastSeq, seg.sizeBytes⟩
      prunable := prunable.push seg
      holes := holes.push hr
      reclaimBytes := reclaimBytes + seg.sizeBytes
    else
      retained := retained.push seg
  return ⟨wm, prunable, retained, holes, reclaimBytes⟩

structure AgeOutResult where
  watermark      : UInt64
  retained       : Array SegmentMeta
  prunedIds      : Array UInt32
  reclaimedBytes : UInt64
  cache          : ChunkCache
  deriving Inhabited

/-- Applies an `--age-out` pruning pass: retires eligible segments according to `planAgeOut` and
invalidates their decoded chunks from `cache`. -/
def applyAgeOut (pol : RetentionPolicy) (headSeq : UInt64) (segs : Array SegmentMeta)
    (cache0 : ChunkCache) : AgeOutResult := Id.run do
  let plan := planAgeOut pol headSeq segs
  let mut cache := cache0
  let mut ids : Array UInt32 := Array.emptyWithCapacity plan.prunable.size
  for i in [0:plan.prunable.size] do
    let sid := plan.prunable[i]!.segmentId
    ids := ids.push sid
    cache := cache.invalidateSegment sid
  return ⟨plan.watermark, plan.retained, ids, plan.reclaimBytes, cache⟩

-- ============================================================================
-- Live Segment Reclaim Hardening (Deepwave v0.3.0 / `zui` commits e9428bef..6c90edc8)
-- ============================================================================
-- * Double-buffered two-slot ping-pong `index/<e>.rlc` reclaim progress mark (`"ZUIRLC01"`),
--   so a crash mid-write never loses the previous committed reclaim offset.
-- * `countStepSelect` protects both `rl.activeEpoch` and `rl.resumeEpoch` (when `cfg.reclaim`
--   is enabled) from normal sparse segment cleaning after restart while object-window links
--   still reference historical versions in the segment.
-- * Immediate RCU poll (`rcuPoll`) right after `relocPunchStep` frees frames so hole punches
--   execute promptly without waiting for a later checkpoint commit.

/-- `"ZUIRLC01"` magic in little-endian (`0x3130434C5249555A`). -/
def relocMagic : UInt64 := 0x3130434C5249555A
def relocSlotSize : Nat := 32
def relocFileSize : Nat := 64
def relocChecksumDomain : UInt64 := 0x726c63

/-- Keyed checksum for one 32-byte `index/<e>.rlc` mark slot (deterministic across `leanc`
and Lean 4, seeded with `seed ^^^ 0x726c63` over `(magic, epoch, off)`). -/
def relocMarkChecksum (seed epoch off : UInt64) : UInt64 :=
  let h0 := (seed ^^^ relocChecksumDomain) + relocMagic
  let h1 := (h0 ^^^ (h0 >>> 30)) * 0xbf58476d1ce4e5b9
  let h2 := (h1 ^^^ epoch) * 0x94d049bb133111eb
  let h3 := (h2 ^^^ (h2 >>> 27)) + off * 0x9e3779b97f4a7c15
  h3 ^^^ (h3 >>> 31)

/-- Encodes one 32-byte `index/<e>.rlc` slot:
`[0..8) magic "ZUIRLC01" | [8..16) epoch | [16..24) off | [24..32) checksum`. -/
def encodeRelocSlot (seed epoch off : UInt64) : ByteArray :=
  let sum := relocMarkChecksum seed epoch off
  let b := ByteArray.emptyWithCapacity relocSlotSize
  let b := Fast.push64 b relocMagic
  let b := Fast.push64 b epoch
  let b := Fast.push64 b off
  Fast.push64 b sum

/-- Decodes and validates one 32-byte `index/<e>.rlc` slot against `(seed, expectedEpoch)`.
Returns `some off` iff length is `>= 32`, magic is `"ZUIRLC01"`, epoch matches, and checksum verifies. -/
def decodeRelocSlot (seed expectedEpoch : UInt64) (slotBytes : ByteArray) : Option UInt64 :=
  if slotBytes.size < relocSlotSize then none
  else
    let magic := Fast.le64 slotBytes 0
    let epoch := Fast.le64 slotBytes 8
    let off := Fast.le64 slotBytes 16
    let sum := Fast.le64 slotBytes 24
    if magic == relocMagic && epoch == expectedEpoch && sum == relocMarkChecksum seed epoch off then
      some off
    else
      none

/-- Double-buffered two-slot ping-pong `index/<e>.rlc` mark file. -/
structure RelocMarkFile where
  slot0    : ByteArray
  slot1    : ByteArray
  nextSlot : Nat -- 0 or 1 (`mark_slot`)
  deriving Inhabited

def RelocMarkFile.empty : RelocMarkFile :=
  ⟨ByteArray.empty, ByteArray.empty, 0⟩

private def padSlot32 (b : ByteArray) : ByteArray := Id.run do
  if b.size >= relocSlotSize then return b.extract 0 relocSlotSize
  let mut out := ByteArray.emptyWithCapacity relocSlotSize
  for i in [0:b.size] do
    out := out.push b[i]!
  for _ in [b.size:relocSlotSize] do
    out := out.push 0
  return out

/-- Serializes both ping-pong slots into the 64-byte on-disk `index/<e>.rlc` image. -/
def RelocMarkFile.toBytes (f : RelocMarkFile) : ByteArray :=
  padSlot32 f.slot0 ++ padSlot32 f.slot1

/-- Loads a 64-byte (or shorter/torn) on-disk `index/<e>.rlc` image into two slots. -/
def RelocMarkFile.fromBytes (buf : ByteArray) : RelocMarkFile :=
  let s0 := if buf.size >= relocSlotSize then buf.extract 0 relocSlotSize else buf
  let s1 := if buf.size > relocSlotSize then buf.extract relocSlotSize (min buf.size relocFileSize) else ByteArray.empty
  ⟨s0, s1, 0⟩

/-- Writes a synced reclaim mark to the alternating slot (`nextSlot % 2`) and flips `nextSlot`,
leaving the opposite slot untouched so a crash mid-write never loses the previous mark. -/
def RelocMarkFile.writePingPong (f : RelocMarkFile) (seed epoch off : UInt64) : RelocMarkFile :=
  let encoded := encodeRelocSlot seed epoch off
  if f.nextSlot % 2 == 0 then
    ⟨encoded, f.slot1, 1⟩
  else
    ⟨f.slot0, encoded, 0⟩

/-- Models a crash/torn write into `slotIdx % 2` replacing only that slot with `tornBytes`. -/
def RelocMarkFile.corruptSlot (f : RelocMarkFile) (slotIdx : Nat) (tornBytes : ByteArray) : RelocMarkFile :=
  if slotIdx % 2 == 0 then
    ⟨tornBytes, f.slot1, f.nextSlot⟩
  else
    ⟨f.slot0, tornBytes, f.nextSlot⟩

structure RelocMark where
  off      : UInt64
  nextSlot : Nat
  deriving Inhabited

/-- Reads both slots of `index/<e>.rlc` and returns the highest intact reclaim mark
together with `nextSlot = bestSlot ^ 1` (exact mirror of `zui` `Store::relocReadMark`). -/
def RelocMarkFile.readHighestMark (f : RelocMarkFile) (seed epoch : UInt64) : Option RelocMark :=
  let m0 := decodeRelocSlot seed epoch f.slot0
  let m1 := decodeRelocSlot seed epoch f.slot1
  match m0, m1 with
  | none, none => none
  | some o0, none => some ⟨o0, 1⟩
  | none, some o1 => some ⟨o1, 0⟩
  | some o0, some o1 =>
    if o1 >= o0 then some ⟨o1, 0⟩ else some ⟨o0, 1⟩

/-- Configuration for live segment reclaim (`--reclaim`, `ZUI_RECLAIM_DEAD_PCT`, `ZUI_RECLAIM_RPS`). -/
structure RelocConfig where
  reclaim          : Bool := false
  reclaimDeadPct   : UInt64 := 50
  reclaimRps       : UInt64 := 1000
  cleanRecordBytes : UInt64 := 1024
  cleanMaxLivePpm  : UInt64 := 50000 -- 5% sparse threshold in parts-per-million
  deriving Inhabited

/-- Metadata of one aged segment evaluated by `countStepSelect` and live segment reclaim. -/
structure AgedSegInfo where
  epoch           : UInt64
  sizeBytes       : UInt64
  liveCount       : UInt64
  deadPct         : UInt64
  compressed      : Bool
  objWindowLinked : Bool
  deriving Inhabited

/-- Runtime state of the live segment reclaimer (`zui/src/store/store.zig` `Reloc`). -/
structure RelocState where
  activeEpoch      : Option UInt64 := none
  resumeEpoch      : Option UInt64 := none
  resumeOff        : UInt64 := 0
  markSlot         : Nat := 0
  off              : UInt64 := 0
  doneEpoch        : Option UInt64 := none
  rcuPendingFrames : Nat := 0
  rcuPolls         : Nat := 0
  punchedBytes     : UInt64 := 0
  relocatedObjects : UInt64 := 0
  deletedSegments  : UInt64 := 0
  deriving Inhabited

def RelocState.empty : RelocState := {}

/-- Immediate RCU poll (`Store::rcuPoll`): reclaims all retired frames promptly. -/
def RelocState.rcuPoll (rl : RelocState) : RelocState :=
  { rl with rcuPendingFrames := 0, rcuPolls := rl.rcuPolls + 1 }

def optU64Is (o : Option UInt64) (x : UInt64) : Bool :=
  match o with
  | some v => v == x
  | none => false

/-- Predicate: segment `epoch` is currently owned by live reclaim (active OR waiting to resume
after restart with `cfg.reclaim = true`), so sparse segment cleaning MUST skip it. -/
def segProtectedByReclaim (cfg : RelocConfig) (rl : RelocState) (epoch : UInt64) : Bool :=
  optU64Is rl.activeEpoch epoch || (cfg.reclaim && optU64Is rl.resumeEpoch epoch)

/-- Sparse segment cleaner target selection (`Store::countStep`, `zui` `6c90edc8`):
picks the aged segment with the lowest live-byte ppm strictly `<= cfg.cleanMaxLivePpm`,
NEVER selecting `rl.activeEpoch` or (when `cfg.reclaim` is on) `rl.resumeEpoch`. -/
def countStepSelect (cfg : RelocConfig) (rl : RelocState) (aged : Array AgedSegInfo) : Option Nat := Id.run do
  let mut best : Option Nat := none
  let mut bestPpm : UInt64 := 0xFFFFFFFFFFFFFFFF
  for i in [0:aged.size] do
    let seg := aged[i]!
    if segProtectedByReclaim cfg rl seg.epoch then
      continue
    let sz := if seg.sizeBytes > 0 then seg.sizeBytes else 1
    let liveB := seg.liveCount * cfg.cleanRecordBytes
    let ppm := (liveB * 1000000) / sz
    if ppm <= cfg.cleanMaxLivePpm && ppm < bestPpm then
      bestPpm := ppm
      best := some i
  return best

/-- Open-time reclaim mark scanner: finds the first aged compressed segment with an intact
ping-pong `.rlc` mark whose `off <= seg.sizeBytes` and records `(resumeEpoch, resumeOff, markSlot)`. -/
def relocRestoreFromMark (rl : RelocState) (seg : AgedSegInfo) (mf : RelocMarkFile)
    (seed : UInt64) : RelocState :=
  if !seg.compressed then rl
  else
    match mf.readHighestMark seed seg.epoch with
    | none => rl
    | some rm =>
      if rm.off > seg.sizeBytes then rl
      else { rl with resumeEpoch := some seg.epoch, resumeOff := rm.off, markSlot := rm.nextSlot }

/-- Chooses the next segment for live reclaim: resumes `rl.resumeEpoch` without requiring the
dead-share bar, or picks the first aged compressed segment with `deadPct >= cfg.reclaimDeadPct`
(resetting `markSlot := 0`). -/
def relocPickTarget (cfg : RelocConfig) (rl : RelocState) (aged : Array AgedSegInfo) : RelocState := Id.run do
  if !cfg.reclaim || rl.activeEpoch.isSome then return rl
  match rl.resumeEpoch with
  | some re =>
    return { rl with
      activeEpoch := some re,
      resumeEpoch := none,
      off := rl.resumeOff,
      doneEpoch := none }
  | none =>
    for i in [0:aged.size] do
      let seg := aged[i]!
      if seg.compressed && seg.deadPct >= cfg.reclaimDeadPct then
        return { rl with
          activeEpoch := some seg.epoch,
          markSlot := 0,
          off := 0,
          doneEpoch := none }
    return rl

/-- Punches one durable flushed stretch `[rl.off, stretchEnd)` of the active reclaim segment:
requires `rl.activeEpoch = some e`, `stretchEnd > rl.off`, and `flushedLiveSeq >= stretchFlushSeq`.
Writes the double-buffered ping-pong `.rlc` mark and immediately polls RCU (`rcuPoll`) so
retired frames are freed promptly (exact mirror of `zui` `6c90edc8`). -/
def relocPunchStep (rl : RelocState) (mf : RelocMarkFile) (seed : UInt64)
    (stretchEnd flushedLiveSeq stretchFlushSeq : UInt64) :
    Bool × RelocState × RelocMarkFile :=
  match rl.activeEpoch with
  | none => (false, rl, mf)
  | some e =>
    if stretchEnd <= rl.off || flushedLiveSeq < stretchFlushSeq then
      (false, rl, mf)
    else
      let delta := stretchEnd - rl.off
      let mfWithSlot : RelocMarkFile := { mf with nextSlot := rl.markSlot % 2 }
      let mf1 := mfWithSlot.writePingPong seed e stretchEnd
      let rl1 : RelocState := {
        rl with
          off := stretchEnd,
          markSlot := mf1.nextSlot,
          punchedBytes := rl.punchedBytes + delta
      }
      let rl2 := rl1.rcuPoll
      (true, rl2, mf1)

/-- Segment deletion gate: an aged segment under reclaim may be deleted ONLY once its sweep has
finished (`rl.doneEpoch.isSome`) and no object-window links remain (`!seg.objWindowLinked`). -/
def relocCanDelete (rl : RelocState) (seg : AgedSegInfo) : Bool :=
  optU64Is rl.activeEpoch seg.epoch && rl.doneEpoch.isSome && !seg.objWindowLinked

end Sui.StoreChunk
