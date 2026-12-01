import Fast
import Sys
import Crypto.Ecmh
import Crypto.Keccak
import Sui.Store
import Sui.Snapshot

/-!
# Mysten-Compatible Formal Snapshot Writer

Pure-Lean 4 formal snapshot producer modeled on `zui/src/node/snapwrite.zig` and
`sui-snapshot/src/writer.rs`:

- Produces canonical Mysten formal snapshot artifacts directly compatible with `Sui.Snapshot`:
  - `<bucket>_<part>.obj`: `0x00B7EC75` (u32 BE) ++ `LiveObject` BCS records (optional RFC 8878 Zstd).
  - `<bucket>_<part>.ref`: `0xDEADBEEF` (u32 BE) ++ 72-byte `(id, version BE, digest)` entries.
  - `MANIFEST`: `0x00C0FFEE` (u32 BE) ++ BCS(`Manifest::V1`) ++ trailing `SHA3-256`.
- Multi-bucket sharding + plain-byte partition cutting (`partMaxBytes`, matching Mysten's
  128 MiB cut rule).
- Strict object validation (`Sui.Store.objectKeyValidated`, canonical `Object::` BLAKE2b-256 digest)
  and end-of-epoch `ECMHLiveObjectSetDigest` verification (`expectRoot`): if the computed ECMH
  root disagrees with `expectRoot`, refuses to publish `MANIFEST`.
- Atomic on-disk publication (`writeSnapshotToDir`): writes all `.obj`/`.ref` partitions first,
  then atomically writes `MANIFEST` last so readers never observe a partial snapshot.
-/

namespace Sui.SnapshotWrite

open Sui.Snapshot

-- ------------------------------------------------------------------ Constants & Configuration

def defaultPartMaxBytes : Nat := 128 * 1024 * 1024

structure SnapshotWriteConfig where
  epoch          : UInt64
  checkpoint     : UInt64
  expectRoot     : Option ByteArray
  partMaxBytes   : Nat
  numBuckets     : UInt32
  useZstd        : Bool
  includeWrapped : Bool
  deriving Inhabited

def SnapshotWriteConfig.default (epoch checkpoint : UInt64) : SnapshotWriteConfig :=
  ⟨epoch, checkpoint, none, defaultPartMaxBytes, 1, true, false⟩

-- ------------------------------------------------------------------ Snapshot Items

structure SnapshotItem where
  isWrapped : Bool
  id        : ByteArray
  version   : UInt64
  digest    : ByteArray
  rawBytes  : ByteArray
  deriving Inhabited

/-- Builds a validated `LiveObject::Normal` snapshot item from raw BCS `Object` bytes.
Returns `none` if BCS validation fails. -/
def SnapshotItem.normal (rawBytes : ByteArray) : Option SnapshotItem :=
  let k := Sui.Store.objectKeyValidated rawBytes
  if !k.ok then none
  else
    let d := Sui.Store.objectDigestBytes rawBytes
    some ⟨false, k.id, k.version, d, rawBytes⟩

/-- Builds a `LiveObject::Wrapped` snapshot item with canonical `OBJECT_DIGEST_WRAPPED`. -/
def SnapshotItem.wrapped (id : ByteArray) (version : UInt64) : Option SnapshotItem :=
  if id.size != 32 then none
  else some ⟨true, id, version, Sui.Store.wrappedDigest, ByteArray.empty⟩

/-- Validates one `SnapshotItem` before writing it into a formal snapshot partition. -/
def validateItem (item : SnapshotItem) : Bool :=
  if item.isWrapped then
    item.id.size == 32 && item.digest == Sui.Store.wrappedDigest
  else
    let k := Sui.Store.objectKeyValidated item.rawBytes
    k.ok && k.id == item.id && k.version == item.version &&
      Sui.Store.objectDigestBytes item.rawBytes == item.digest &&
      item.id.size == 32 && item.digest.size == 32

-- ------------------------------------------------------------------ Partition Encoders

/-- Encodes `items` as an uncompressed Mysten `.obj` partition file (`0x00B7EC75` + BCS entries). -/
def encodeObjPartition (items : Array SnapshotItem) : ByteArray := Id.run do
  let mut ob := pushBe32 (ByteArray.emptyWithCapacity (4 + items.size * 128)) objectMagic
  for i in [0:items.size] do
    let item := items[i]!
    if item.isWrapped then
      ob := pushUleb ob 41
      ob := ob.push 1 -- BlobEncoding::Bcs
      ob := ob.push 1 -- LiveObject::Wrapped
      ob := ob ++ item.id
      ob := Fast.push64 ob item.version
    else
      ob := pushUleb ob (item.rawBytes.size + 1)
      ob := ob.push 1 -- BlobEncoding::Bcs
      ob := ob.push 0 -- LiveObject::Normal
      ob := ob ++ item.rawBytes
  return ob

/-- Encodes `items` as an uncompressed Mysten `.ref` partition file
(`0xDEADBEEF` + 72-byte `(id, version BE, digest)` entries). -/
def encodeRefPartition (items : Array SnapshotItem) : ByteArray := Id.run do
  let mut rb := pushBe32 (ByteArray.emptyWithCapacity (4 + items.size * refLen)) referenceMagic
  for i in [0:items.size] do
    let item := items[i]!
    let dig := if item.isWrapped then Sui.Store.wrappedDigest else item.digest
    let id32 := if item.id.size == 32 then item.id else Sui.Store.zero32
    let dig32 := if dig.size == 32 then dig else Sui.Store.zero32
    rb := rb ++ id32
    rb := pushBe64 rb item.version
    rb := rb ++ dig32
  return rb

/-- Computes the Ristretto255 ECMH accumulator over all ref digests in `items`. -/
def accumulateEcmh (items : Array SnapshotItem) : Ecmh.Accumulator := Id.run do
  let mut acc := Ecmh.empty
  for i in [0:items.size] do
    let item := items[i]!
    let dig := if item.isWrapped then Sui.Store.wrappedDigest else item.digest
    acc := Ecmh.insert acc dig
  return acc

-- ------------------------------------------------------------------ Written Partition & Result

structure WrittenPartition where
  bucket       : UInt32
  part         : UInt32
  objMeta      : FileMeta
  refMeta      : FileMeta
  objBytes     : ByteArray
  refBytes     : ByteArray
  objCount     : Nat
  wrappedCount : Nat
  plainBytes   : Nat
  acc          : Ecmh.Accumulator
  deriving Inhabited

/-- Builds one complete `(bucket, part)` snapshot partition (`.obj`, `.ref`, SHA3-256, ECMH). -/
def buildPartition (bucket part : UInt32) (useZstd : Bool) (items : Array SnapshotItem) :
    WrittenPartition := Id.run do
  let obPlain := encodeObjPartition items
  let rbPlain := encodeRefPartition items
  let comp : UInt8 := if useZstd then compZstd else compNone
  let obStored := if useZstd then zstdWrapRaw obPlain else obPlain
  let rbStored := if useZstd then zstdWrapRaw rbPlain else rbPlain
  let fmObj : FileMeta := ⟨fileTypeObject, bucket, part, comp, Keccak.sha3_256 obStored⟩
  let fmRef : FileMeta := ⟨fileTypeReference, bucket, part, comp, Keccak.sha3_256 rbStored⟩
  let mut nObj : Nat := 0
  let mut nWrap : Nat := 0
  for i in [0:items.size] do
    if items[i]!.isWrapped then nWrap := nWrap + 1 else nObj := nObj + 1
  let acc := accumulateEcmh items
  return ⟨bucket, part, fmObj, fmRef, obStored, rbStored, nObj, nWrap, obPlain.size + rbPlain.size, acc⟩

structure SnapshotWriteResult where
  ok           : Bool
  err          : String
  epoch        : UInt64
  checkpoint   : UInt64
  manifest     : ByteArray
  partitions   : Array WrittenPartition
  totalObjects : Nat
  totalWrapped : Nat
  plainBytes   : Nat
  storedBytes  : Nat
  ecmhAcc      : Ecmh.Accumulator
  ecmhDigest   : ByteArray
  deriving Inhabited

def SnapshotWriteResult.fail (epoch checkpoint : UInt64) (msg : String) : SnapshotWriteResult :=
  ⟨false, msg, epoch, checkpoint, ByteArray.empty, #[], 0, 0, 0, 0, Ecmh.empty, Sui.Store.zero32⟩

-- ------------------------------------------------------------------ Deterministic Bucketing & Sorting

def itemBytesLt (a b : ByteArray) : Bool := Id.run do
  let n := if a.size < b.size then a.size else b.size
  for i in [0:n] do
    if a[i]! < b[i]! then return true
    if a[i]! > b[i]! then return false
  return a.size < b.size

def itemLess (a b : SnapshotItem) : Bool :=
  if a.id != b.id then itemBytesLt a.id b.id
  else a.version < b.version

/-- Deterministic insertion sort of `SnapshotItem`s by `(id, version)`. -/
def sortItems (items0 : Array SnapshotItem) : Array SnapshotItem := Id.run do
  let mut arr := items0
  for i in [1:arr.size] do
    let x := arr[i]!
    let mut pos : Nat := i
    for k in [0:i] do
      let j := i - k
      if itemLess x arr[j - 1]! then
        arr := arr.set! j arr[j - 1]!
        pos := j - 1
      else
        break
    arr := arr.set! pos x
  return arr

/-- Deterministically assigns an item to 1-based bucket `1 .. numBuckets`. -/
def bucketOfItem (item : SnapshotItem) (numBuckets : UInt32) : UInt32 :=
  let nb := if numBuckets == 0 then 1 else numBuckets
  let lead : UInt32 := if item.id.size > 0 then item.id[0]!.toUInt32 else 0
  (lead % nb) + 1

/-- Estimates one item's uncompressed `.obj` framing bytes for Mysten's `partMaxBytes` cut rule. -/
def itemObjPlainSize (item : SnapshotItem) : Nat :=
  if item.isWrapped then 44 else item.rawBytes.size + 8

/-- Cuts a sorted bucket of items into parts respecting `partMaxBytes`, producing `WrittenPartition`s
numbered `part = 1, 2, ...`. -/
def buildBucketPartitions (bucket : UInt32) (partMaxBytes : Nat) (useZstd : Bool)
    (items : Array SnapshotItem) : Array WrittenPartition := Id.run do
  if items.size == 0 then return #[]
  let budget := if partMaxBytes == 0 then defaultPartMaxBytes else partMaxBytes
  let mut parts : Array WrittenPartition := #[]
  let mut cur : Array SnapshotItem := #[]
  let mut curPlain : Nat := 4
  let mut partNum : UInt32 := 1
  for i in [0:items.size] do
    let it := items[i]!
    let addSz := itemObjPlainSize it
    if cur.size > 0 && curPlain + addSz > budget then
      parts := parts.push (buildPartition bucket partNum useZstd cur)
      partNum := partNum + 1
      cur := #[it]
      curPlain := 4 + addSz
    else
      cur := cur.push it
      curPlain := curPlain + addSz
  if cur.size > 0 then
    parts := parts.push (buildPartition bucket partNum useZstd cur)
  return parts

-- ------------------------------------------------------------------ Formal Snapshot Writer

/-- Writes a Mysten-compatible formal snapshot in memory from `items`:
1. Validates every item (strict BCS + canonical BLAKE2b-256 digest / wrapped digest).
2. Shards items into `cfg.numBuckets` deterministic buckets, sorts each bucket by `(id, version)`,
   and cuts parts at `cfg.partMaxBytes`.
3. Encodes `.obj` and `.ref` partitions (with optional RFC 8878 Zstd framing) and SHA3-256 digests.
4. Combines partial Ristretto255 ECMH accumulators via `Ecmh.union` and derives `ecmhDigest`.
5. If `cfg.expectRoot = some want` and `ecmhDigest != want`, refuses and emits NO `MANIFEST`.
6. Otherwise encodes canonical `MANIFEST` (`0x00C0FFEE ++ BCS(Manifest::V1) ++ SHA3-256`). -/
def writeSnapshotMemory (cfg : SnapshotWriteConfig) (items : Array SnapshotItem) :
    SnapshotWriteResult := Id.run do
  -- 1. Validate all items before writing anything
  for i in [0:items.size] do
    if !validateItem items[i]! then
      return SnapshotWriteResult.fail cfg.epoch cfg.checkpoint "invalid snapshot item (BCS or digest mismatch)"

  let nb : UInt32 := if cfg.numBuckets == 0 then 1 else cfg.numBuckets
  let mut partitions : Array WrittenPartition := #[]

  if items.size == 0 then
    -- Empty snapshot still emits one canonical (bucket=1, part=1) empty partition
    partitions := #[buildPartition 1 1 cfg.useZstd #[]]
  else
    -- Group items into deterministic buckets 1 .. nb
    let nbNat := nb.toNat
    let mut buckets : Array (Array SnapshotItem) := Array.replicate nbNat #[]
    for i in [0:items.size] do
      let it := items[i]!
      let bIdx := (bucketOfItem it nb - 1).toNat
      if bIdx < buckets.size then
        buckets := buckets.set! bIdx (buckets[bIdx]!.push it)
    for bIdx in [0:buckets.size] do
      let bucketItems := sortItems buckets[bIdx]!
      let bParts := buildBucketPartitions (bIdx + 1).toUInt32 cfg.partMaxBytes cfg.useZstd bucketItems
      for j in [0:bParts.size] do
        partitions := partitions.push bParts[j]!

  -- Combine partial ECMH points & assemble MANIFEST file metadata
  let mut totalAcc := Ecmh.empty
  let mut totalObjs : Nat := 0
  let mut totalWrapped : Nat := 0
  let mut plainBytes : Nat := 0
  let mut storedBytes : Nat := 0
  let mut fileMetas : Array FileMeta := Array.emptyWithCapacity (partitions.size * 2)
  for i in [0:partitions.size] do
    let wp := partitions[i]!
    totalAcc := Ecmh.union totalAcc wp.acc
    totalObjs := totalObjs + wp.objCount
    totalWrapped := totalWrapped + wp.wrappedCount
    plainBytes := plainBytes + wp.plainBytes
    storedBytes := storedBytes + wp.objBytes.size + wp.refBytes.size
    fileMetas := fileMetas.push wp.objMeta |>.push wp.refMeta

  let gotDigest := Ecmh.digest totalAcc
  match cfg.expectRoot with
  | some want =>
    if gotDigest != want then
      return { SnapshotWriteResult.fail cfg.epoch cfg.checkpoint "computed ECMH digest does not match expected root" with
        ecmhAcc := totalAcc,
        ecmhDigest := gotDigest
      }
  | none => pure ()

  let manifest : Manifest := ⟨1, 32, fileMetas, cfg.epoch⟩
  let manifestBytes := encodeManifest manifest
  return ⟨true, "", cfg.epoch, cfg.checkpoint, manifestBytes, partitions,
    totalObjs, totalWrapped, plainBytes, storedBytes, totalAcc, gotDigest⟩

/-- Extracts all live objects (and optionally wrapped tombstones) from a `Sui.Store.Store`. -/
def extractStoreLiveItems (st : Sui.Store.Store) (includeWrapped : Bool) :
    IO (Array SnapshotItem) := do
  let mut items : Array SnapshotItem := Array.emptyWithCapacity st.live.entries.size
  for i in [0:st.live.entries.size] do
    let e := st.live.entries[i]!
    if e.alive then
      match (← Sui.Store.readObjPayload st e.logOff e.payloadLen) with
      | some raw =>
        items := items.push ⟨false, e.id, e.version, e.digest, raw⟩
      | none => pure ()
    else if includeWrapped && e.wrapped then
      items := items.push ⟨true, e.id, e.version, Sui.Store.wrappedDigest, ByteArray.empty⟩
  return items

/-- Reads the live set from `st` and writes a Mysten-compatible formal snapshot in memory. -/
def writeSnapshotFromStore (cfg : SnapshotWriteConfig) (st : Sui.Store.Store) :
    IO SnapshotWriteResult := do
  let items ← extractStoreLiveItems st cfg.includeWrapped
  return writeSnapshotMemory cfg items

/-- Atomically writes a `SnapshotWriteResult` to `dir`: all `.obj`/`.ref` partitions first,
and `MANIFEST` last (matching Mysten & `zui/src/node/snapwrite.zig` publication order). -/
def writeSnapshotToDir (dir : String) (res : SnapshotWriteResult) : IO Bool := do
  if !res.ok || res.manifest.size == 0 then return false
  Sys.mkdir dir
  for i in [0:res.partitions.size] do
    let wp := res.partitions[i]!
    let okObj ← Sys.writeFileAtomic (dir ++ "/" ++ wp.objMeta.fileName) wp.objBytes
    let okRef ← Sys.writeFileAtomic (dir ++ "/" ++ wp.refMeta.fileName) wp.refBytes
    if !okObj || !okRef then return false
  Sys.writeFileAtomic (dir ++ "/MANIFEST") res.manifest

/-- Converts a `SnapshotWriteResult` into `Sui.Snapshot.BuiltSnapshot` arrays for direct
round-trip verification with `Sui.Snapshot.verifyAndLoadMemory`. -/
def toBuiltSnapshot (res : SnapshotWriteResult) : BuiltSnapshot := Id.run do
  let mut namesObj : Array String := Array.emptyWithCapacity res.partitions.size
  let mut namesRef : Array String := Array.emptyWithCapacity res.partitions.size
  let mut partObjs : Array ByteArray := Array.emptyWithCapacity res.partitions.size
  let mut partRefs : Array ByteArray := Array.emptyWithCapacity res.partitions.size
  for i in [0:res.partitions.size] do
    let wp := res.partitions[i]!
    namesObj := namesObj.push wp.objMeta.fileName
    namesRef := namesRef.push wp.refMeta.fileName
    partObjs := partObjs.push wp.objBytes
    partRefs := partRefs.push wp.refBytes
  return ⟨res.manifest, namesObj, namesRef, partObjs, partRefs, res.ecmhDigest⟩

/-- Round-trip self-verification using `Sui.Snapshot.parseManifestResult`, `partitionsOf`,
and `checkPartition` over every emitted partition. -/
def verifyWrittenSnapshot (res : SnapshotWriteResult) : Bool × String := Id.run do
  if !res.ok then return (false, res.err)
  let mr := parseManifestResult res.manifest
  if !mr.ok then return (false, mr.err)
  if mr.manifest.epoch != res.epoch then return (false, "manifest epoch mismatch")
  let (parts, pErr) := partitionsOf mr.manifest
  if pErr != "" then return (false, pErr)
  if parts.size != res.partitions.size then return (false, "partition count mismatch")
  let mut totalAcc := Ecmh.empty
  for i in [0:parts.size] do
    let pr := checkPartition parts[i]! res.partitions[i]!.objBytes res.partitions[i]!.refBytes
    if !pr.ok then return (false, pr.err)
    totalAcc := Ecmh.union totalAcc pr.acc
  if Ecmh.digest totalAcc != res.ecmhDigest then
    return (false, "verified ECMH digest mismatch")
  return (true, "")

end Sui.SnapshotWrite
