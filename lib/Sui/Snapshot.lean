import Fast
import Sys
import Crypto.Ecmh
import Crypto.Keccak
import Encoding.Bcs
import Encoding.Zstd
import Sui.Types
import Sui.Checkpoint
import Sui.Digest
import Sui.Store

/-!
# Mysten Formal Snapshots (`sui-snapshot`)

Implements Sui's formal snapshot format (matching `sui-snapshot` / `zui/src/node/snapshot.zig`):

Layout of a snapshot directory (`epoch_<E>/` or flat directory):
- `MANIFEST`: `0x00C0FFEE` (u32 BE) ++ BCS(`Manifest::V1 { snapshot_version: u8,
  address_length: u64, file_metadata: Vec<FileMetadata>, epoch: u64 }`) ++
  `sha3_256(everything before)`.
- `<b>_<p>.obj`: (raw or zstd) `0x00B7EC75` (u32 BE) ++ repeated
  `{ uvarint len, encoding: u8 (1 = BCS), BCS(LiveObject::{Normal(Object), Wrapped(ObjectKey)}) }`.
- `<b>_<p>.ref`: (raw or zstd) `0xDEADBEEF` (u32 BE) ++ repeated 72-byte entries
  `{ id: [u8; 32], version: u64 BE, digest: [u8; 32] }`, one per entry in `.obj` in order.

Security model:
- Every file's SHA3-256 (over stored/compressed bytes) is verified against `MANIFEST`.
- Every live object's full BCS structure, `(id, version)`, and `BLAKE2b-256("Object::" ++ bytes)`
  are verified against its corresponding `.ref` entry.
- Every wrapped entry (`LiveObject::Wrapped`) is verified to match `(id, version)` AND carry
  `OBJECT_DIGEST_WRAPPED` (32 bytes of `88`) in its `.ref` entry.
- The ECMH accumulator of all ref digests across all partitions is verified against the
  certified end-of-epoch `CheckpointSummary`'s `ECMHLiveObjectSetDigest` commitment before
  trusting the restored `Sui.Store`.
-/

namespace Sui.Snapshot

-- ------------------------------------------------------------------ constants & big-endian helpers

def manifestMagic  : UInt32 := 0x00C0FFEE
def objectMagic    : UInt32 := 0x00B7EC75
def referenceMagic : UInt32 := 0xDEADBEEF
def refLen         : Nat    := 72   -- 32 id + 8 version BE + 32 digest
def wrappedByte    : UInt8  := 88   -- ObjectDigest::OBJECT_DIGEST_WRAPPED

def fileTypeObject    : UInt8 := 0
def fileTypeReference : UInt8 := 1
def compNone          : UInt8 := 0
def compZstd          : UInt8 := 1

@[inline] def be32 (b : ByteArray) (o : Nat) : UInt32 :=
  (b[o]!.toUInt32 <<< 24) ||| (b[o + 1]!.toUInt32 <<< 16) |||
    (b[o + 2]!.toUInt32 <<< 8) ||| b[o + 3]!.toUInt32

@[inline] def be64 (b : ByteArray) (o : Nat) : UInt64 :=
  (b[o]!.toUInt64 <<< 56) ||| (b[o + 1]!.toUInt64 <<< 48) |||
    (b[o + 2]!.toUInt64 <<< 40) ||| (b[o + 3]!.toUInt64 <<< 32) |||
    (b[o + 4]!.toUInt64 <<< 24) ||| (b[o + 5]!.toUInt64 <<< 16) |||
    (b[o + 6]!.toUInt64 <<< 8) ||| b[o + 7]!.toUInt64

def pushBe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

def pushBe64 (b : ByteArray) (v : UInt64) : ByteArray :=
  let b := (((b.push (v >>> 56).toUInt8).push (v >>> 48).toUInt8).push (v >>> 40).toUInt8).push (v >>> 32).toUInt8
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

def pushUleb (b0 : ByteArray) (v0 : Nat) : ByteArray := Id.run do
  let mut b := b0
  let mut x := v0
  repeat
    let byte : UInt8 := (x &&& 0x7F).toUInt8
    x := x >>> 7
    if x == 0 then
      b := b.push byte
      break
    else
      b := b.push (byte ||| 0x80)
  return b

/-- Wraps `data` in a valid RFC 8878 Zstandard frame using raw blocks (max 128 KiB per block).
Decompresses identically with `Zstd.decompress` and `libzstd`. -/
def zstdWrapRaw (data : ByteArray) : ByteArray := Id.run do
  let n := data.size
  let mut out := ByteArray.emptyWithCapacity (n + 64)
  -- Zstd magic 0xFD2FB528 (LE)
  out := Fast.push32 out 0xFD2FB528
  -- Frame_Header_Descriptor: Frame_Content_Size_Flag = 2 (4 bytes), Single_Segment = 0
  out := out.push 0x80
  -- Window_Descriptor: 0x38 => windowSize = 1 << (10 + 7) = 131072 (128 KiB)
  out := out.push 0x38
  -- Frame_Content_Size (u32 LE)
  out := Fast.push32 out n.toUInt64
  if n == 0 then
    -- Empty last raw block: header = (0 << 3) | (0 << 1) | 1 = 1
    out := out.push 1 |>.push 0 |>.push 0
    return out
  let mut off : Nat := 0
  while off < n do
    let rem := n - off
    let chunk := if rem > 131072 then 131072 else rem
    let last : Nat := if off + chunk == n then 1 else 0
    let hdr : UInt64 := ((chunk <<< 3) ||| last).toUInt64
    out := out.push hdr.toUInt8
    out := out.push (hdr >>> 8).toUInt8
    out := out.push (hdr >>> 16).toUInt8
    out := data.copySlice off out out.size chunk
    off := off + chunk
  return out

-- ------------------------------------------------------------------ Manifest

structure FileMeta where
  kind : UInt8          -- 0 = object, 1 = reference
  bucket : UInt32
  part : UInt32
  compression : UInt8   -- 0 = none, 1 = zstd
  sha3 : ByteArray      -- 32 bytes
  deriving Inhabited

def FileMeta.fileName (f : FileMeta) : String :=
  toString f.bucket ++ "_" ++ toString f.part ++ (if f.kind == fileTypeObject then ".obj" else ".ref")

structure Manifest where
  snapshotVersion : UInt8
  addressLength : UInt64
  files : Array FileMeta
  epoch : UInt64
  deriving Inhabited

structure ManifestResult where
  ok : Bool
  err : String
  manifest : Manifest
  deriving Inhabited

def emptyManifest : Manifest := ⟨0, 0, #[], 0⟩

/-- Parses and verifies a formal snapshot `MANIFEST` (magic, trailing SHA3-256, BCS `Manifest::V1`). -/
def parseManifestResult (raw : ByteArray) : ManifestResult := Id.run do
  if raw.size < 4 + 32 then
    return ⟨false, "manifest too short", emptyManifest⟩
  if be32 raw 0 != manifestMagic then
    return ⟨false, "bad manifest magic", emptyManifest⟩
  let bodyEnd := raw.size - 32
  let gotSha3 := Keccak.sha3_256 (raw.extract 0 bodyEnd)
  let wantSha3 := raw.extract bodyEnd raw.size
  if gotSha3 != wantSha3 then
    return ⟨false, "manifest sha3 checksum mismatch", emptyManifest⟩
  let mut c := Bcs.start 4
  let tag := Bcs.uleb32 raw c
  c := tag.cur
  if c.err != 0 || tag.val != 0 then
    return ⟨false, "unsupported manifest enum variant", emptyManifest⟩
  if c.pos + 9 > bodyEnd then
    return ⟨false, "truncated manifest header", emptyManifest⟩
  let ver := raw[c.pos]!
  let addrLen := Fast.le64 raw (c.pos + 1)
  c := Bcs.take raw c 9
  let nFiles := Bcs.length raw c
  c := nFiles.cur
  if c.err != 0 then
    return ⟨false, "bad file metadata vector length", emptyManifest⟩
  if nFiles.val * 42 > bodyEnd - c.pos then
    return ⟨false, "file metadata count exceeds body size", emptyManifest⟩
  let mut files : Array FileMeta := Array.emptyWithCapacity nFiles.val
  for _ in [0:nFiles.val] do
    let ft := Bcs.uleb32 raw c
    c := ft.cur
    if c.err != 0 || ft.val > 1 then
      return ⟨false, "invalid file type tag", emptyManifest⟩
    if c.pos + 8 > bodyEnd then
      return ⟨false, "truncated file metadata", emptyManifest⟩
    let bucket := (Fast.le32 raw c.pos).toUInt32
    let part := (Fast.le32 raw (c.pos + 4)).toUInt32
    c := Bcs.take raw c 8
    let comp := Bcs.uleb32 raw c
    c := comp.cur
    if c.err != 0 || comp.val > 1 then
      return ⟨false, "invalid compression tag", emptyManifest⟩
    if c.pos + 32 > bodyEnd then
      return ⟨false, "truncated file sha3", emptyManifest⟩
    let digest := raw.extract c.pos (c.pos + 32)
    c := Bcs.take raw c 32
    files := files.push ⟨ft.val.toUInt8, bucket, part, comp.val.toUInt8, digest⟩
  if c.pos + 8 != bodyEnd then
    return ⟨false, "trailing bytes or truncated epoch in manifest", emptyManifest⟩
  let epoch := Fast.le64 raw c.pos
  if ver != 1 || addrLen != 32 then
    return ⟨false, "unsupported snapshot version or address length", emptyManifest⟩
  return ⟨true, "", ⟨ver, addrLen, files, epoch⟩⟩

/-- Parses and verifies a formal snapshot `MANIFEST`. -/
def parseManifest (raw : ByteArray) : Option Manifest :=
  let r := parseManifestResult raw
  if r.ok then some r.manifest else none

/-- Encodes a `Manifest` to canonical Mysten bytes (`0x00C0FFEE ++ BCS ++ sha3_256`). -/
def encodeManifest (m : Manifest) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (64 + m.files.size * 44)
  out := pushBe32 out manifestMagic
  out := out.push 0                     -- Manifest::V1
  out := out.push m.snapshotVersion
  out := Fast.push64 out m.addressLength
  out := pushUleb out m.files.size
  for i in [0:m.files.size] do
    let f := m.files[i]!
    out := out.push f.kind
    out := Fast.push32 out f.bucket.toUInt64
    out := Fast.push32 out f.part.toUInt64
    out := out.push f.compression
    out := out ++ f.sha3
  out := Fast.push64 out m.epoch
  let h := Keccak.sha3_256 out
  out := out ++ h
  return out

-- ------------------------------------------------------------------ Partition pairing

structure Partition where
  bucket : UInt32
  part : UInt32
  obj : FileMeta
  ref : FileMeta
  deriving Inhabited

structure PartitionSlot where
  bucket : UInt32
  part : UInt32
  hasObj : Bool
  hasRef : Bool
  obj : FileMeta
  ref : FileMeta
  deriving Inhabited

def emptyFileMeta : FileMeta := ⟨0, 0, 0, 0, Sui.Store.zero32⟩

def partitionLess (a b : Partition) : Bool :=
  if a.bucket != b.bucket then a.bucket < b.bucket else a.part < b.part

/-- Pairs `.obj` and `.ref` entries in `m` into sorted `(bucket, part)` partitions. -/
def partitionsOf (m : Manifest) : Array Partition × String := Id.run do
  let mut slots : Array PartitionSlot := #[]
  for i in [0:m.files.size] do
    let f := m.files[i]!
    let mut found : Nat := slots.size
    for j in [0:slots.size] do
      if slots[j]!.bucket == f.bucket && slots[j]!.part == f.part then
        found := j
        break
    if found == slots.size then
      if f.kind == fileTypeObject then
        slots := slots.push ⟨f.bucket, f.part, true, false, f, emptyFileMeta⟩
      else
        slots := slots.push ⟨f.bucket, f.part, false, true, emptyFileMeta, f⟩
    else
      let sl := slots[found]!
      if f.kind == fileTypeObject then
        if sl.hasObj then return (#[], "duplicate object file in manifest")
        slots := slots.set! found { sl with hasObj := true, obj := f }
      else
        if sl.hasRef then return (#[], "duplicate reference file in manifest")
        slots := slots.set! found { sl with hasRef := true, ref := f }
  let mut parts : Array Partition := Array.emptyWithCapacity slots.size
  for i in [0:slots.size] do
    let sl := slots[i]!
    if !sl.hasObj || !sl.hasRef then
      return (#[], "unpaired object/reference partition in manifest")
    parts := parts.push ⟨sl.bucket, sl.part, sl.obj, sl.ref⟩
  -- Insertion sort by (bucket, part)
  for i in [1:parts.size] do
    let x := parts[i]!
    let mut j := i
    while j > 0 && partitionLess x parts[j - 1]! do
      parts := parts.set! j parts[j - 1]!
      j := j - 1
    parts := parts.set! j x
  return (parts, "")

-- ------------------------------------------------------------------ Partition verification

structure SnapshotEntry where
  isWrapped : Bool
  id : ByteArray
  version : UInt64
  digest : ByteArray
  bytes : ByteArray
  deriving Inhabited

structure PartitionResult where
  ok : Bool
  err : String
  entries : Array SnapshotEntry
  acc : Ecmh.Accumulator
  objCount : Nat
  wrappedCount : Nat
  deriving Inhabited

def decompressFile (raw : ByteArray) (comp : UInt8) : ByteArray × String :=
  if comp == compNone then (raw, "")
  else if comp == compZstd then Zstd.decompress raw
  else (ByteArray.empty, "unsupported compression")

def allWrappedBytes (b : ByteArray) (off : Nat) : Bool := Id.run do
  for i in [0:32] do
    if b[off + i]! != wrappedByte then return false
  return true

/-- Verifies one partition `(p.obj, p.ref)` against its raw stored files:
1. SHA3-256 of both compressed/raw files against manifest
2. Decompression (none or zstd)
3. Magic headers (`0x00B7EC75`, `0xDEADBEEF`)
4. Exact 1-to-1 match of every `LiveObject` against its 72-byte `.ref` entry
5. ECMH accumulation of every `.ref` digest -/
def checkPartition (p : Partition) (objRaw refRaw : ByteArray) : PartitionResult := Id.run do
  if Keccak.sha3_256 objRaw != p.obj.sha3 then
    return ⟨false, "object file sha3 mismatch", #[], Ecmh.empty, 0, 0⟩
  if Keccak.sha3_256 refRaw != p.ref.sha3 then
    return ⟨false, "reference file sha3 mismatch", #[], Ecmh.empty, 0, 0⟩
  let (ob, oErr) := decompressFile objRaw p.obj.compression
  if oErr != "" then
    return ⟨false, "object file decompress error: " ++ oErr, #[], Ecmh.empty, 0, 0⟩
  let (rb, rErr) := decompressFile refRaw p.ref.compression
  if rErr != "" then
    return ⟨false, "reference file decompress error: " ++ rErr, #[], Ecmh.empty, 0, 0⟩
  if ob.size < 4 || be32 ob 0 != objectMagic then
    return ⟨false, "bad object file magic", #[], Ecmh.empty, 0, 0⟩
  if rb.size < 4 || be32 rb 0 != referenceMagic then
    return ⟨false, "bad reference file magic", #[], Ecmh.empty, 0, 0⟩
  if (rb.size - 4) % refLen != 0 then
    return ⟨false, "reference file length not a multiple of 72", #[], Ecmh.empty, 0, 0⟩

  let nRefs := (rb.size - 4) / refLen
  let mut entries : Array SnapshotEntry := Array.emptyWithCapacity nRefs
  let mut acc := Ecmh.empty
  let mut objCount : Nat := 0
  let mut wrappedCount : Nat := 0
  let mut c := Bcs.start 4
  let mut i : Nat := 0

  while c.pos < ob.size do
    if i >= nRefs then
      return ⟨false, "more objects than refs", #[], Ecmh.empty, 0, 0⟩
    let lenR := Bcs.length ob c
    c := lenR.cur
    if c.err != 0 || lenR.val == 0 then
      return ⟨false, "bad object entry length", #[], Ecmh.empty, 0, 0⟩
    if c.pos + 1 + lenR.val > ob.size then
      return ⟨false, "truncated object entry", #[], Ecmh.empty, 0, 0⟩
    let enc := ob[c.pos]!
    if enc != 1 then
      return ⟨false, "unsupported blob encoding (expected BCS=1)", #[], Ecmh.empty, 0, 0⟩
    let blobStart := c.pos + 1
    let blobEnd := blobStart + lenR.val
    c := Bcs.take ob c (1 + lenR.val)

    let refOff := 4 + i * refLen
    let rid := rb.extract refOff (refOff + 32)
    let rver := be64 rb (refOff + 32)
    let rdig := rb.extract (refOff + 40) (refOff + 72)

    let kind := ob[blobStart]!
    if kind == 0 then
      -- LiveObject::Normal(Object)
      let objBytes := ob.extract (blobStart + 1) blobEnd
      let k := Sui.Store.objectKeyValidated objBytes
      if !k.ok then
        return ⟨false, "invalid BCS object in snapshot", #[], Ecmh.empty, 0, 0⟩
      let d := Sui.Store.objectDigestBytes objBytes
      if k.id != rid || k.version != rver || d != rdig then
        return ⟨false, "object ref mismatch", #[], Ecmh.empty, 0, 0⟩
      entries := entries.push ⟨false, k.id, k.version, d, objBytes⟩
      objCount := objCount + 1
    else if kind == 1 then
      -- LiveObject::Wrapped(ObjectKey { id: [u8; 32], version: u64 LE })
      if lenR.val != 41 then
        return ⟨false, "invalid wrapped entry length", #[], Ecmh.empty, 0, 0⟩
      let id := ob.extract (blobStart + 1) (blobStart + 33)
      let ver := Fast.le64 ob (blobStart + 33)
      if id != rid || ver != rver || !(allWrappedBytes rb (refOff + 40)) then
        return ⟨false, "wrapped object ref mismatch", #[], Ecmh.empty, 0, 0⟩
      entries := entries.push ⟨true, id, ver, rdig, ByteArray.empty⟩
      wrappedCount := wrappedCount + 1
    else
      return ⟨false, "invalid LiveObject tag", #[], Ecmh.empty, 0, 0⟩

    acc := Ecmh.insert acc rdig
    i := i + 1

  if i != nRefs then
    return ⟨false, "fewer objects than refs", #[], Ecmh.empty, 0, 0⟩
  return ⟨true, "", entries, acc, objCount, wrappedCount⟩

-- ------------------------------------------------------------------ End-of-epoch commitment extraction

/-- Extracts the 32-byte `ECMHLiveObjectSetDigest` from a validated end-of-epoch
`CheckpointSummary` span inside `blob`. -/
def commitmentOfSummary (blob : ByteArray) (summarySpan : Bcs.Span) : Option ByteArray := Id.run do
  let sm := Sui.Summary.parse blob summarySpan
  if !sm.ok || !sm.endOfEpoch then return none
  let n := Bcs.length blob (Bcs.start sm.epochCommitments.off)
  let mut c := n.cur
  for _ in [0:n.val] do
    let t := Bcs.tag blob (Bcs.enter c) 2
    if t.cur.err != 0 then return none
    if t.val == 0 then
      -- ECMHLiveObjectSetDigest { digest: Digest (length byte 32 + 32 bytes) }
      let dStart := t.cur.pos + 1
      if dStart + 32 <= sm.epochCommitments.stop then
        return some (blob.extract dStart (dStart + 32))
      return none
    c := Bcs.leave (Bcs.leave (Sui.digest blob (Bcs.enter t.cur)))
  return none

-- ------------------------------------------------------------------ Verify & Load into Sui.Store

structure LoadResult where
  ok : Bool
  err : String
  store : Sui.Store.Store
  epoch : UInt64
  partitions : Nat
  objects : Nat
  wrapped : Nat
  ecmhDigest : ByteArray
  deriving Inhabited

/-- Verifies a formal snapshot from in-memory file buffers (sorted partition order matching
`partitionsOf`), checks its accumulated ECMH digest against `expectEcmhDigest`, and loads
all live objects and wrapped tombstones into `st0`. -/
def verifyAndLoadMemory (manifestRaw : ByteArray) (partObjRaws partRefRaws : Array ByteArray)
    (expectEpoch : UInt64) (expectEcmhDigest : ByteArray) (st0 : Sui.Store.Store) : IO LoadResult := do
  let mr := parseManifestResult manifestRaw
  if !mr.ok then
    return ⟨false, mr.err, st0, 0, 0, 0, 0, Sui.Store.zero32⟩
  let m := mr.manifest
  if m.epoch != expectEpoch then
    return ⟨false, "snapshot epoch mismatch", st0, m.epoch, 0, 0, 0, Sui.Store.zero32⟩
  let (parts, pErr) := partitionsOf m
  if pErr != "" then
    return ⟨false, pErr, st0, m.epoch, 0, 0, 0, Sui.Store.zero32⟩
  if partObjRaws.size != parts.size || partRefRaws.size != parts.size then
    return ⟨false, "partition file count mismatch", st0, m.epoch, 0, 0, 0, Sui.Store.zero32⟩

  -- Pass 1: verify every partition & compute total ECMH BEFORE mutating the store
  let mut totalAcc := Ecmh.empty
  let mut checkedParts : Array PartitionResult := Array.emptyWithCapacity parts.size
  for i in [0:parts.size] do
    let pr := checkPartition parts[i]! partObjRaws[i]! partRefRaws[i]!
    if !pr.ok then
      return ⟨false, pr.err, st0, m.epoch, i, 0, 0, Sui.Store.zero32⟩
    totalAcc := Ecmh.union totalAcc pr.acc
    checkedParts := checkedParts.push pr

  let gotDigest := Ecmh.digest totalAcc
  if gotDigest != expectEcmhDigest then
    return ⟨false, "snapshot ECMH state digest mismatch", st0, m.epoch, parts.size, 0, 0, gotDigest⟩

  if st0.trackEcmh && Sui.Store.liveCount st0 != 0 then
    return ⟨false, "snapshot restore requires an empty store when ECMH tracking is enabled", st0, m.epoch, parts.size, 0, 0, gotDigest⟩

  -- Pass 2: ECMH matches trusted commitment -> load all live objects into Sui.Store
  let origTrack := st0.trackEcmh
  let mut st := { st0 with trackEcmh := false }
  let mut totalObjs : Nat := 0
  let mut totalWrapped : Nat := 0
  for i in [0:checkedParts.size] do
    let pr := checkedParts[i]!
    for j in [0:pr.entries.size] do
      let e := pr.entries[j]!
      let prevSz := st.objLogSize
      if e.isWrapped then
        st ← Sui.Store.wrapObject st e.id e.version
        if st.objLogSize == prevSz then
          return ⟨false, "failed to append wrapped object to store log", { st with trackEcmh := origTrack }, m.epoch, i, totalObjs, totalWrapped, gotDigest⟩
        totalWrapped := totalWrapped + 1
      else
        st ← Sui.Store.putObject st e.id e.version e.digest e.bytes
        if st.objLogSize == prevSz then
          return ⟨false, "failed to append object to store log", { st with trackEcmh := origTrack }, m.epoch, i, totalObjs, totalWrapped, gotDigest⟩
        totalObjs := totalObjs + 1
  -- Reconcile wrapped-object ECMH against the verified snapshot accumulator
  st := { st with trackEcmh := origTrack, ecmh := totalAcc, epoch := m.epoch }
  if Sui.Store.stateDigest st != gotDigest then
    return ⟨false, "store ECMH state digest mismatch after snapshot load", st, m.epoch, parts.size, totalObjs, totalWrapped, gotDigest⟩
  return ⟨true, "", st, m.epoch, parts.size, totalObjs, totalWrapped, gotDigest⟩

/-- Serializes all verified entries in one partition into a single CRC-32C-framed
`Sui.Store` `objects.log` batch buffer. -/
def framePartitionEntries (entries : Array SnapshotEntry) : ByteArray := Id.run do
  let mut est : Nat := 0
  for j in [0:entries.size] do
    est := est + Sui.Store.objHdrLen + entries[j]!.bytes.size + 4
  let mut batch := ByteArray.emptyWithCapacity est
  for j in [0:entries.size] do
    let e := entries[j]!
    if e.isWrapped then
      batch := Sui.Store.appendObjRecordTo batch Sui.Store.recKindWrap e.id e.version Sui.Store.wrappedDigest ByteArray.empty
    else
      batch := Sui.Store.appendObjRecordTo batch Sui.Store.recKindPut e.id e.version e.digest e.bytes
  return batch

/-- Reads a formal snapshot from `snapDir` streaming one partition at a time (never buffering
the full snapshot in RAM), verifies SHA3-256 of every file, checks every object's digest
against its `.ref`, verifies ECMH == `expectEcmhDigest`, loads all live objects and wrapped
tombstones into `st0`, reconciles ECMH, refreshes `mmap`, and flushes `st0`. -/
def verifyAndLoadDirWithRoot (snapDir : String) (expectEpoch : UInt64)
    (expectEcmhDigest : ByteArray) (st0 : Sui.Store.Store) : IO LoadResult := do
  let manifestRaw ← IO.FS.readBinFile (snapDir ++ "/MANIFEST")
  let mr := parseManifestResult manifestRaw
  if !mr.ok then
    return ⟨false, mr.err, st0, 0, 0, 0, 0, Sui.Store.zero32⟩
  let m := mr.manifest
  if m.epoch != expectEpoch then
    return ⟨false, "snapshot epoch mismatch", st0, m.epoch, 0, 0, 0, Sui.Store.zero32⟩
  let (parts, pErr) := partitionsOf m
  if pErr != "" then
    return ⟨false, pErr, st0, m.epoch, 0, 0, 0, Sui.Store.zero32⟩

  -- Pass 1 (streaming): read one partition at a time, verify SHA3 + BCS + ref digests,
  -- accumulate total ECMH, and drop partition buffers/entries immediately.
  let mut totalAcc := Ecmh.empty
  for i in [0:parts.size] do
    let p := parts[i]!
    let ob ← IO.FS.readBinFile (snapDir ++ "/" ++ p.obj.fileName)
    let rb ← IO.FS.readBinFile (snapDir ++ "/" ++ p.ref.fileName)
    let pr := checkPartition p ob rb
    if !pr.ok then
      return ⟨false, pr.err, st0, m.epoch, i, 0, 0, Sui.Store.zero32⟩
    totalAcc := Ecmh.union totalAcc pr.acc

  let gotDigest := Ecmh.digest totalAcc
  if gotDigest != expectEcmhDigest then
    return ⟨false, "snapshot ECMH state digest mismatch", st0, m.epoch, parts.size, 0, 0, gotDigest⟩

  if st0.trackEcmh && Sui.Store.liveCount st0 != 0 then
    return ⟨false, "snapshot restore requires an empty store when ECMH tracking is enabled", st0, m.epoch, parts.size, 0, 0, gotDigest⟩

  -- Pass 2 (streaming): ECMH matches trusted commitment -> re-read & decode one partition
  -- at a time (re-verifying SHA3 against MANIFEST to prevent TOCTOU) and batch-load into Sui.Store.
  let origTrack := st0.trackEcmh
  let mut st := { st0 with trackEcmh := false }
  let mut totalObjs : Nat := 0
  let mut totalWrapped : Nat := 0
  for i in [0:parts.size] do
    let p := parts[i]!
    let ob ← IO.FS.readBinFile (snapDir ++ "/" ++ p.obj.fileName)
    let rb ← IO.FS.readBinFile (snapDir ++ "/" ++ p.ref.fileName)
    let pr := checkPartition p ob rb
    if !pr.ok then
      return ⟨false, pr.err, { st with trackEcmh := origTrack }, m.epoch, i, totalObjs, totalWrapped, gotDigest⟩
    let batch := framePartitionEntries pr.entries
    let (okW, st1) ← Sui.Store.appendFramedObjLog st batch
    if !okW then
      return ⟨false, "failed to append object batch to store log", { st with trackEcmh := origTrack }, m.epoch, i, totalObjs, totalWrapped, gotDigest⟩
    st := st1
    totalObjs := totalObjs + pr.objCount
    totalWrapped := totalWrapped + pr.wrappedCount

  -- Reconcile wrapped-object ECMH against the verified snapshot accumulator
  st := { st with trackEcmh := origTrack, ecmh := totalAcc, epoch := m.epoch }
  if Sui.Store.stateDigest st != gotDigest then
    return ⟨false, "store ECMH state digest mismatch after snapshot load", st, m.epoch, parts.size, totalObjs, totalWrapped, gotDigest⟩

  st ← Sui.Store.remap st
  let okFlush ← Sui.Store.flush st
  if !okFlush then
    return ⟨false, "failed to flush restored store to disk", st, m.epoch, parts.size, totalObjs, totalWrapped, gotDigest⟩
  return ⟨true, "", st, m.epoch, parts.size, totalObjs, totalWrapped, gotDigest⟩

-- ------------------------------------------------------------------ Parallel multi-process verify & load

structure WorkerReport where
  ok : Bool
  objCount : Nat
  wrappedCount : Nat
  ecmhBytes : ByteArray
  err : String
  deriving Inhabited

def encodeWorkerReport (r : WorkerReport) : ByteArray := Id.run do
  let eb := r.err.toUTF8
  let mut b := ByteArray.emptyWithCapacity (53 + eb.size)
  b := b.push (if r.ok then 1 else 0)
  b := Fast.push64 b r.objCount.toUInt64
  b := Fast.push64 b r.wrappedCount.toUInt64
  b := b ++ (if r.ecmhBytes.size == 32 then r.ecmhBytes else Sui.Store.zero32)
  b := Fast.push32 b eb.size.toUInt64
  b := b ++ eb
  return b

def decodeWorkerReport (b : ByteArray) : WorkerReport :=
  if b.size < 53 then
    ⟨false, 0, 0, Sui.Store.zero32, "worker exited without valid report"⟩
  else
    let ok := b[0]! != 0
    let objCount := (Fast.le64 b 1).toNat
    let wrappedCount := (Fast.le64 b 9).toNat
    let ecmhBytes := b.extract 17 49
    let errLen := (Fast.le32 b 49).toNat
    let err :=
      if errLen == 0 || 53 + errLen > b.size then ""
      else
        let eb := b.extract 53 (53 + errLen)
        if eb.validateUTF8 then String.fromUTF8! eb else "worker error"
    ⟨ok, objCount, wrappedCount, ecmhBytes, err⟩

/-- Reads a file via `Sys` without terminating on missing files. -/
def readFileSysOpt (path : String) : IO (Option ByteArray) := do
  let fd ← Sys.openFile path 0
  if Sys.isErr fd then
    return none
  let sz ← Sys.fileSize fd
  let data ← if sz == 0 then pure ByteArray.empty else Sys.readAt fd 0 sz.toNat
  Sys.close fd
  if data.size != sz.toNat then
    return none
  return some data

/-- Reads all bytes from pipe `fd` until EOF (retrying on `EINTR`). -/
def readPipeAll (fd : UInt64) : IO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity 128
  repeat
    let buf := Sys.scratch 4096
    let p := Unsafe.addr buf
    let r ← Sys.syscall 0 fd (p + 24) 4096 0 0 0
    if Sys.isErr r then
      if Sys.errno r == 4 then continue
      break
    if r == 0 then break
    let got ← Sys.setSize buf r
    out := out ++ got
  return out

def cleanupShards (shardPaths : Array String) : IO Unit := do
  for k in [0:shardPaths.size] do
    Sys.unlink shardPaths[k]!

/-- Child worker body: verifies every partition `i` where `i % numWorkers == workerId`
(SHA3-256, zstd, BCS, BLAKE2b, `.ref` digest match), accumulates its partial Ristretto255
ECMH point, and streams CRC-32C-framed `Sui.Store` object records into `shardPath`. -/
def runPartitionWorker (snapDir : String) (parts : Array Partition) (workerId numWorkers : Nat)
    (shardPath : String) : IO WorkerReport := do
  let fd ← Sys.openFile shardPath 0x241
  if Sys.isErr fd then
    return ⟨false, 0, 0, Sui.Store.zero32, "worker failed to create shard temp file"⟩
  let mut acc := Ecmh.empty
  let mut objCount : Nat := 0
  let mut wrappedCount : Nat := 0
  let mut i := workerId
  while i < parts.size do
    let p := parts[i]!
    match (← readFileSysOpt (snapDir ++ "/" ++ p.obj.fileName)) with
    | none =>
      Sys.close fd
      return ⟨false, objCount, wrappedCount, Sui.Store.zero32, "failed to read object partition file"⟩
    | some ob =>
      match (← readFileSysOpt (snapDir ++ "/" ++ p.ref.fileName)) with
      | none =>
        Sys.close fd
        return ⟨false, objCount, wrappedCount, Sui.Store.zero32, "failed to read reference partition file"⟩
      | some rb =>
        let pr := checkPartition p ob rb
        if !pr.ok then
          Sys.close fd
          return ⟨false, objCount, wrappedCount, Sui.Store.zero32, pr.err⟩
        acc := Ecmh.union acc pr.acc
        objCount := objCount + pr.objCount
        wrappedCount := wrappedCount + pr.wrappedCount
        let batch := framePartitionEntries pr.entries
        if batch.size > 0 then
          let okW ← Sys.writeFully fd batch
          if !okW then
            Sys.close fd
            return ⟨false, objCount, wrappedCount, Sui.Store.zero32, "worker failed to write shard batch"⟩
    i := i + numWorkers
  Sys.close fd
  return ⟨true, objCount, wrappedCount, Ecmh.toBytes acc, ""⟩

/-- Streams a worker's pre-framed CRC-32C shard file into `st0` in ~4 MiB record-aligned batches. -/
def ingestShardFile (st0 : Sui.Store.Store) (shardPath : String) : IO (Bool × Sui.Store.Store) := do
  let fd ← Sys.openFile shardPath 0
  if Sys.isErr fd then
    return (false, st0)
  let totalSz ← Sys.fileSize fd
  let chunkTarget : Nat := 4194304
  let mut st := st0
  let mut fileOff : UInt64 := 0
  while fileOff < totalSz do
    let rem := (totalSz - fileOff).toNat
    let want := if rem < chunkTarget then rem else chunkTarget
    let buf ← Sys.readAt fd fileOff want
    if buf.size != want then
      Sys.close fd
      return (false, st)
    let mut cut : Nat := 0
    while cut + Sui.Store.objHdrLen + 4 <= buf.size do
      let plen := (Fast.le32 buf (cut + 80)).toNat
      let recLen := Sui.Store.objHdrLen + plen + 4
      if cut + recLen > buf.size then
        break
      cut := cut + recLen
    if cut > 0 then
      let slice := if cut == buf.size then buf else buf.extract 0 cut
      let (ok, st1) ← Sui.Store.appendFramedObjLog st slice
      if !ok then
        Sys.close fd
        return (false, st)
      st := st1
      fileOff := fileOff + cut.toUInt64
    else
      if buf.size < Sui.Store.objHdrLen + 4 then
        Sys.close fd
        return (false, st)
      let plen := (Fast.le32 buf 80).toNat
      let recLen := Sui.Store.objHdrLen + plen + 4
      if fileOff + recLen.toUInt64 > totalSz then
        Sys.close fd
        return (false, st)
      let bigRec ← Sys.readAt fd fileOff recLen
      if bigRec.size != recLen then
        Sys.close fd
        return (false, st)
      let (ok, st1) ← Sui.Store.appendFramedObjLog st bigRec
      if !ok then
        Sys.close fd
        return (false, st)
      st := st1
      fileOff := fileOff + recLen.toUInt64
  Sys.close fd
  return (true, st)

/-- Parallel multi-process formal snapshot verifier and loader.
Delegates directly to `verifyAndLoadDirWithRoot` when `workers <= 1`, `!Fast.compiled`,
or there is at most one partition. Otherwise forks `min workers parts.size` child workers
with strided partition assignment (`i % w`): each worker verifies SHA3-256, zstd, BCS,
BLAKE2b, and `.ref` digests, accumulates its partial Ristretto255 ECMH point, and stages
CRC-32C-framed `Sui.Store` records into a private temporary shard file. The parent merges
partial ECMH points via abelian group addition (`Ecmh.union`), verifies the combined digest
against `expectEcmhDigest`, and only then streams the pre-framed shards into `st0`. -/
def verifyAndLoadDirWithRootParallel (snapDir : String) (expectEpoch : UInt64)
    (expectEcmhDigest : ByteArray) (st0 : Sui.Store.Store) (workers : Nat) : IO LoadResult := do
  if workers <= 1 || !Fast.compiled then
    return (← verifyAndLoadDirWithRoot snapDir expectEpoch expectEcmhDigest st0)
  let manifestRaw ← IO.FS.readBinFile (snapDir ++ "/MANIFEST")
  let mr := parseManifestResult manifestRaw
  if !mr.ok then
    return ⟨false, mr.err, st0, 0, 0, 0, 0, Sui.Store.zero32⟩
  let m := mr.manifest
  if m.epoch != expectEpoch then
    return ⟨false, "snapshot epoch mismatch", st0, m.epoch, 0, 0, 0, Sui.Store.zero32⟩
  let (parts, pErr) := partitionsOf m
  if pErr != "" then
    return ⟨false, pErr, st0, m.epoch, 0, 0, 0, Sui.Store.zero32⟩
  if parts.size <= 1 then
    return (← verifyAndLoadDirWithRoot snapDir expectEpoch expectEcmhDigest st0)
  if st0.trackEcmh && Sui.Store.liveCount st0 != 0 then
    return ⟨false, "snapshot restore requires an empty store when ECMH tracking is enabled", st0, m.epoch, parts.size, 0, 0, Sui.Store.zero32⟩

  let w := if workers < parts.size then workers else parts.size
  let myPid ← Sys.getpid
  let baseDir := if st0.onDisk && st0.dir != "" then st0.dir else "/tmp"
  let mut shardPaths : Array String := Array.emptyWithCapacity w
  for k in [0:w] do
    shardPaths := shardPaths.push (baseDir ++ "/.snap-shard-" ++ toString myPid ++ "-" ++ toString k ++ ".tmp")

  let mut rdFds : Array UInt64 := Array.emptyWithCapacity w
  let mut pids : Array UInt64 := Array.emptyWithCapacity w
  for k in [0:w] do
    let (rd, wr) ← Sys.pipe
    let pid ← Sys.fork
    if Sys.isErr pid then
      Sys.close rd
      Sys.close wr
      for j in [0:rdFds.size] do
        Sys.close rdFds[j]!
      for j in [0:pids.size] do
        Sys.kill pids[j]! 9
      for j in [0:pids.size] do
        let _ ← Sys.waitPid pids[j]!
      cleanupShards shardPaths
      return ⟨false, "fork failed while spawning snapshot workers", st0, m.epoch, parts.size, 0, 0, Sui.Store.zero32⟩
    if pid == 0 then
      Sys.close rd
      for j in [0:rdFds.size] do
        Sys.close rdFds[j]!
      let rep ← runPartitionWorker snapDir parts k w shardPaths[k]!
      let _ ← Sys.writeFully wr (encodeWorkerReport rep)
      Sys.close wr
      Sys.exit 0
      return ⟨false, "", st0, m.epoch, parts.size, 0, 0, Sui.Store.zero32⟩
    Sys.close wr
    rdFds := rdFds.push rd
    pids := pids.push pid

  -- Read pipe report from every worker
  let mut reports : Array WorkerReport := Array.emptyWithCapacity w
  for k in [0:w] do
    let rawRep ← readPipeAll rdFds[k]!
    Sys.close rdFds[k]!
    reports := reports.push (decodeWorkerReport rawRep)

  -- Reap each forked snapshot worker specifically by PID
  let mut childFailed := false
  for j in [0:pids.size] do
    let status ← Sys.waitPid pids[j]!
    if status != 0 then
      childFailed := true

  -- Validate all worker reports and combine partial ECMH points via abelian group addition
  let mut totalAcc := Ecmh.empty
  let mut totalObjs : Nat := 0
  let mut totalWrapped : Nat := 0
  let mut firstErr : String := ""
  for k in [0:reports.size] do
    let rep := reports[k]!
    if !rep.ok then
      if firstErr == "" then
        firstErr := if rep.err != "" then rep.err else "snapshot worker failed"
    else
      match Ecmh.fromBytes rep.ecmhBytes with
      | none =>
        if firstErr == "" then
          firstErr := "invalid partial ECMH point from worker"
      | some wAcc =>
        totalAcc := Ecmh.union totalAcc wAcc
        totalObjs := totalObjs + rep.objCount
        totalWrapped := totalWrapped + rep.wrappedCount

  if firstErr != "" then
    cleanupShards shardPaths
    return ⟨false, firstErr, st0, m.epoch, parts.size, 0, 0, Sui.Store.zero32⟩
  if childFailed then
    cleanupShards shardPaths
    return ⟨false, "snapshot worker exited with non-zero status", st0, m.epoch, parts.size, 0, 0, Sui.Store.zero32⟩

  let gotDigest := Ecmh.digest totalAcc
  if gotDigest != expectEcmhDigest then
    cleanupShards shardPaths
    return ⟨false, "snapshot ECMH state digest mismatch", st0, m.epoch, parts.size, 0, 0, gotDigest⟩

  -- ECMH verified against trusted commitment -> ingest pre-framed shards into Sui.Store
  let origTrack := st0.trackEcmh
  let mut st := { st0 with trackEcmh := false }
  for k in [0:w] do
    let sp := shardPaths[k]!
    let (okIngest, st1) ← ingestShardFile st sp
    Sys.unlink sp
    if !okIngest then
      cleanupShards shardPaths
      return ⟨false, "failed to ingest pre-framed worker shard into store", { st with trackEcmh := origTrack }, m.epoch, parts.size, totalObjs, totalWrapped, gotDigest⟩
    st := st1

  st := { st with trackEcmh := origTrack, ecmh := totalAcc, epoch := m.epoch }
  if Sui.Store.stateDigest st != gotDigest then
    return ⟨false, "store ECMH state digest mismatch after parallel snapshot load", st, m.epoch, parts.size, totalObjs, totalWrapped, gotDigest⟩

  st ← Sui.Store.remap st
  let okFlush ← Sui.Store.flush st
  if !okFlush then
    return ⟨false, "failed to flush restored store to disk", st, m.epoch, parts.size, totalObjs, totalWrapped, gotDigest⟩
  return ⟨true, "", st, m.epoch, parts.size, totalObjs, totalWrapped, gotDigest⟩

/-- Reads a formal snapshot from `snapDir`, extracts the expected `ECMHLiveObjectSetDigest`
and epoch from the certified end-of-epoch checkpoint blob `eoeBlob`, verifies SHA3-256 +
ref digests + ECMH, loads all live objects and the end-of-epoch checkpoint into `st0`,
and flushes `st0`. -/
def verifyAndLoadDir (snapDir : String) (eoeBlob : ByteArray) (st0 : Sui.Store.Store) : IO LoadResult := do
  let ix := Sui.index eoeBlob
  if ix.err != 0 then
    return ⟨false, "invalid end-of-epoch checkpoint blob", st0, 0, 0, 0, 0, Sui.Store.zero32⟩
  let sm := Sui.Summary.parse eoeBlob ix.idx.summary
  if !sm.ok || !sm.endOfEpoch then
    return ⟨false, "checkpoint is not an end-of-epoch summary", st0, 0, 0, 0, 0, Sui.Store.zero32⟩
  match commitmentOfSummary eoeBlob ix.idx.summary with
  | none =>
    return ⟨false, "no ECMHLiveObjectSetDigest in end-of-epoch summary", st0, sm.epoch, 0, 0, 0, Sui.Store.zero32⟩
  | some wantDigest =>
    let res ← verifyAndLoadDirWithRoot snapDir sm.epoch wantDigest st0
    if !res.ok then return res
    let st1 ← Sui.Store.putCheckpoint res.store sm.sequenceNumber sm.epoch eoeBlob
    if st1.cpLogSize == res.store.cpLogSize then
      return ⟨false, "failed to append end-of-epoch checkpoint to store log", res.store, sm.epoch, res.partitions, res.objects, res.wrapped, res.ecmhDigest⟩
    let st2 ← Sui.Store.remap st1
    let okFlush ← Sui.Store.flush st2
    if !okFlush then
      return ⟨false, "failed to flush store after saving end-of-epoch checkpoint", st2, sm.epoch, res.partitions, res.objects, res.wrapped, res.ecmhDigest⟩
    return { res with store := st2 }

/-- Parallel version of `verifyAndLoadDir`, spawning up to `workers` forked processes to
verify partitions and compute partial Ristretto255 ECMH points in parallel. Delegates to
`verifyAndLoadDir` when `workers <= 1` or `!Fast.compiled`. -/
def verifyAndLoadDirParallel (snapDir : String) (eoeBlob : ByteArray)
    (st0 : Sui.Store.Store) (workers : Nat) : IO LoadResult := do
  if workers <= 1 || !Fast.compiled then
    return (← verifyAndLoadDir snapDir eoeBlob st0)
  let ix := Sui.index eoeBlob
  if ix.err != 0 then
    return ⟨false, "invalid end-of-epoch checkpoint blob", st0, 0, 0, 0, 0, Sui.Store.zero32⟩
  let sm := Sui.Summary.parse eoeBlob ix.idx.summary
  if !sm.ok || !sm.endOfEpoch then
    return ⟨false, "checkpoint is not an end-of-epoch summary", st0, 0, 0, 0, 0, Sui.Store.zero32⟩
  match commitmentOfSummary eoeBlob ix.idx.summary with
  | none =>
    return ⟨false, "no ECMHLiveObjectSetDigest in end-of-epoch summary", st0, sm.epoch, 0, 0, 0, Sui.Store.zero32⟩
  | some wantDigest =>
    let res ← verifyAndLoadDirWithRootParallel snapDir sm.epoch wantDigest st0 workers
    if !res.ok then return res
    let st1 ← Sui.Store.putCheckpoint res.store sm.sequenceNumber sm.epoch eoeBlob
    if st1.cpLogSize == res.store.cpLogSize then
      return ⟨false, "failed to append end-of-epoch checkpoint to store log", res.store, sm.epoch, res.partitions, res.objects, res.wrapped, res.ecmhDigest⟩
    let st2 ← Sui.Store.remap st1
    let okFlush ← Sui.Store.flush st2
    if !okFlush then
      return ⟨false, "failed to flush store after saving end-of-epoch checkpoint", st2, sm.epoch, res.partitions, res.objects, res.wrapped, res.ecmhDigest⟩
    return { res with store := st2 }

-- ------------------------------------------------------------------ Snapshot builder (for tests & tools)

structure BuiltSnapshot where
  manifest : ByteArray
  partNamesObj : Array String
  partNamesRef : Array String
  partObjs : Array ByteArray
  partRefs : Array ByteArray
  ecmhDigest : ByteArray
  deriving Inhabited

/-- Builds a formal snapshot (zstd-compressed when `useZstd == true`) from raw BCS `Object`s
and optional wrapped `(id, version)` entries, partitioned into chunks of `perPart`. -/
def buildSnapshot (epoch : UInt64) (objects : Array ByteArray) (wrapped : Array Sui.Store.KeyRef)
    (perPart : Nat) (useZstd : Bool) : BuiltSnapshot := Id.run do
  let step := if perPart == 0 then 1 else perPart
  let totalItems := objects.size + wrapped.size
  let mut files : Array FileMeta := #[]
  let mut namesObj : Array String := #[]
  let mut namesRef : Array String := #[]
  let mut objsOut : Array ByteArray := #[]
  let mut refsOut : Array ByteArray := #[]
  let mut acc := Ecmh.empty
  let mut part : UInt32 := 1
  let mut idx : Nat := 0
  let comp : UInt8 := if useZstd then compZstd else compNone

  while idx < totalItems || (idx == 0 && totalItems == 0) do
    let endIdx := if idx + step < totalItems then idx + step else totalItems
    let mut ob := pushBe32 (ByteArray.emptyWithCapacity 1024) objectMagic
    let mut rb := pushBe32 (ByteArray.emptyWithCapacity 256) referenceMagic
    for k in [idx:endIdx] do
      if k < objects.size then
        let o := objects[k]!
        let key := Sui.Store.objectKey o
        let dig := Sui.Store.objectDigestBytes o
        ob := pushUleb ob (o.size + 1)
        ob := ob.push 1 -- BlobEncoding::Bcs
        ob := ob.push 0 -- LiveObject::Normal
        ob := ob ++ o
        rb := rb ++ key.id
        rb := pushBe64 rb key.version
        rb := rb ++ dig
        acc := Ecmh.insert acc dig
      else
        let w := wrapped[k - objects.size]!
        ob := pushUleb ob 41
        ob := ob.push 1 -- BlobEncoding::Bcs
        ob := ob.push 1 -- LiveObject::Wrapped
        ob := ob ++ w.id
        ob := Fast.push64 ob w.version
        rb := rb ++ w.id
        rb := pushBe64 rb w.version
        rb := rb ++ Sui.Store.wrappedDigest
        acc := Ecmh.insert acc Sui.Store.wrappedDigest
    let obStored := if useZstd then zstdWrapRaw ob else ob
    let rbStored := if useZstd then zstdWrapRaw rb else rb
    let fmObj : FileMeta := ⟨fileTypeObject, 1, part, comp, Keccak.sha3_256 obStored⟩
    let fmRef : FileMeta := ⟨fileTypeReference, 1, part, comp, Keccak.sha3_256 rbStored⟩
    files := files.push fmObj |>.push fmRef
    namesObj := namesObj.push fmObj.fileName
    namesRef := namesRef.push fmRef.fileName
    objsOut := objsOut.push obStored
    refsOut := refsOut.push rbStored
    part := part + 1
    idx := endIdx
    if totalItems == 0 then break

  let m : Manifest := ⟨1, 32, files, epoch⟩
  let mBytes := encodeManifest m
  return ⟨mBytes, namesObj, namesRef, objsOut, refsOut, Ecmh.digest acc⟩

/-- Writes a `BuiltSnapshot` to `snapDir` on disk using `Sys`. -/
def writeSnapshotDir (snapDir : String) (bs : BuiltSnapshot) : IO Bool := do
  Sys.mkdir snapDir
  let okM ← Sys.writeFileAtomic (snapDir ++ "/MANIFEST") bs.manifest
  if !okM then return false
  for i in [0:bs.partObjs.size] do
    let ok1 ← Sys.writeFileAtomic (snapDir ++ "/" ++ bs.partNamesObj[i]!) bs.partObjs[i]!
    let ok2 ← Sys.writeFileAtomic (snapDir ++ "/" ++ bs.partNamesRef[i]!) bs.partRefs[i]!
    if !ok1 || !ok2 then return false
  return true

end Sui.Snapshot
