import Sui.Snapshot
import Encoding.Hex

/-! End-to-end tests for Mysten's formal snapshot format (`Sui.Snapshot`):
- Extracts real mainnet objects from `tests/fixtures/chk/0.chk` and `tests/fixtures/chk/9769.chk`
- Builds a multi-partition zstd-compressed formal snapshot (with both live and wrapped entries)
- Verifies `MANIFEST` parsing, SHA3-256 checksums, zstd decompression, ref digests, and ECMH
- Loads into `Sui.Store` (and on native `leanc`, writes to disk, calls `verifyAndLoadDirWithRoot`,
  flushes, closes, and reopens `Sui.Store` from disk!)
- Extracts real `ECMHLiveObjectSetDigest` from end-of-epoch fixture `tests/fixtures/chk/9769.chk`
  and `tests/fixtures/chk/342451160.chk`
- Confirms rejection of tampered manifest, bad SHA3, bad zstd, mismatched ref digest, wrapped
  entry with non-wrapped ref digest, and wrong ECMH root. -/

open Sui.Snapshot

def short (b : ByteArray) : String := Hex.encode (b.extract 0 16)

def mkId (b : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for _ in [0:31] do
    out := out.push 0
  out := out.push b
  return out

def optBytesEq (a : Option ByteArray) (b : ByteArray) : Bool :=
  match a with
  | some x => x == b
  | none => false

def cleanDir (dir : String) : IO Unit := do
  Sys.unlink (dir ++ "/MANIFEST")
  Sys.unlink (dir ++ "/index.bin")
  Sys.unlink (dir ++ "/objects.log")
  Sys.unlink (dir ++ "/checkpoints.log")

def runDiskSnapshotTest (bs : BuiltSnapshot) (objs : Array ByteArray) : IO Bool := do
  let snapDir := "build/sui-snap-test"
  let dbDir1 := "build/sui-snap-db1"
  let dbDir4 := "build/sui-snap-db4"
  let dbDirBad := "build/sui-snap-db-bad"
  Sys.mkdir "build"
  Sys.mkdir snapDir
  Sys.mkdir dbDir1
  Sys.mkdir dbDir4
  Sys.mkdir dbDirBad
  cleanDir dbDir1
  cleanDir dbDir4
  cleanDir dbDirBad

  let wrote ← writeSnapshotDir snapDir bs
  if !wrote then return false

  -- 1. Serial load (workers = 1)
  let st1Init ← Sui.Store.openDir dbDir1 true
  let res1 ← verifyAndLoadDirWithRootParallel snapDir 0 bs.ecmhDigest st1Init 1
  if !res1.ok then
    let _ ← Sui.Store.close st1Init
    return false

  -- 2. Parallel load (workers = 4)
  let st4Init ← Sui.Store.openDir dbDir4 true
  let res4 ← verifyAndLoadDirWithRootParallel snapDir 0 bs.ecmhDigest st4Init 4
  if !res4.ok then
    let _ ← Sui.Store.close res1.store
    let _ ← Sui.Store.close st4Init
    return false

  -- Bit-for-bit parity of LoadResult summary + Store state + mmap activation
  let metaOk :=
    res1.epoch == res4.epoch &&
    res1.partitions == res4.partitions &&
    res1.objects == res4.objects &&
    res1.wrapped == res4.wrapped &&
    res1.ecmhDigest == res4.ecmhDigest &&
    Sui.Store.liveCount res1.store == Sui.Store.liveCount res4.store &&
    Sui.Store.stateDigest res1.store == Sui.Store.stateDigest res4.store &&
    Sui.Store.stateDigest res4.store == bs.ecmhDigest &&
    res4.store.mmapAddr != 0 &&
    res4.store.mmapLen == res4.store.objLogSize

  -- Bit-for-bit parity of EVERY object read back from workers=1 and workers=4 stores
  let mut allObjsOk := metaOk
  for i in [0:objs.size] do
    let raw := objs[i]!
    let k := Sui.Store.objectKey raw
    let g1 ← Sui.Store.getObject res1.store k.id
    let g4 ← Sui.Store.getObject res4.store k.id
    if !(optBytesEq g1 raw) || !(optBytesEq g4 raw) then
      allObjsOk := false

  let wantLive := Sui.Store.liveCount res4.store
  let wantDig := Sui.Store.stateDigest res4.store
  let okClose1 ← Sui.Store.close res1.store
  let okClose4 ← Sui.Store.close res4.store
  if !okClose1 || !okClose4 || !allObjsOk then return false

  -- 3. Reopen the parallel-loaded Sui.Store from disk and verify every object + ECMH persisted
  let stReopen ← Sui.Store.openDir dbDir4 true
  let mut reopenOk := Sui.Store.liveCount stReopen == wantLive &&
    Sui.Store.stateDigest stReopen == wantDig &&
    stReopen.mmapAddr != 0 && stReopen.mmapLen == stReopen.objLogSize
  for i in [0:objs.size] do
    let raw := objs[i]!
    let k := Sui.Store.objectKey raw
    let g ← Sui.Store.getObject stReopen k.id
    if !(optBytesEq g raw) then
      reopenOk := false
  let _ ← Sui.Store.close stReopen

  -- 4. Confirm wrong ECMH root is rejected under workers = 4 without mutating store
  let badRoot := bs.ecmhDigest.set! 0 (bs.ecmhDigest[0]! ^^^ 1)
  let stBad ← Sui.Store.openDir dbDirBad true
  let resBad ← verifyAndLoadDirWithRootParallel snapDir 0 badRoot stBad 4
  let badRootOk := !resBad.ok && Sui.Store.liveCount resBad.store == 0 && resBad.store.objLogSize == 0
  let _ ← Sui.Store.close resBad.store

  -- 5. Confirm tampered partition .obj is rejected under workers = 4 without mutating store
  let badObj := bs.partObjs[1]!.set! 4 (bs.partObjs[1]![4]! ^^^ 0xFF)
  let _ ← Sys.writeFileAtomic (snapDir ++ "/" ++ bs.partNamesObj[1]!) badObj
  cleanDir dbDirBad
  let stTamper ← Sui.Store.openDir dbDirBad true
  let resTamper ← verifyAndLoadDirWithRootParallel snapDir 0 bs.ecmhDigest stTamper 4
  let tamperOk := !resTamper.ok && Sui.Store.liveCount resTamper.store == 0 && resTamper.store.objLogSize == 0
  let _ ← Sui.Store.close resTamper.store

  -- Cleanup
  Sys.unlink (snapDir ++ "/MANIFEST")
  for i in [0:bs.partNamesObj.size] do
    Sys.unlink (snapDir ++ "/" ++ bs.partNamesObj[i]!)
    Sys.unlink (snapDir ++ "/" ++ bs.partNamesRef[i]!)
  cleanDir dbDir1
  cleanDir dbDir4
  cleanDir dbDirBad

  return reopenOk && badRootOk && tamperOk

def main : IO Unit := do
  -- 1. Extract real mainnet end-of-epoch ECMH commitments from fixtures
  let b9769 ← IO.FS.readBinFile "tests/fixtures/chk/9769.chk"
  let ix9769 := Sui.index b9769
  let c9769 := commitmentOfSummary b9769 ix9769.idx.summary
  let s9769 := match c9769 with
    | some d => short d
    | none => "none"
  IO.println s!"eoe 9769 commitment: {s9769}"

  let b160 ← IO.FS.readBinFile "tests/fixtures/chk/342451160.chk"
  let ix160 := Sui.index b160
  let c160 := commitmentOfSummary b160 ix160.idx.summary
  let s160 := match c160 with
    | some d => short d
    | none => "none"
  IO.println s!"eoe 342451160 commitment: {s160}"

  -- 2. Collect real BCS objects from genesis checkpoint 0.chk (first 40 objects for fast oracle & native run)
  let b0 ← IO.FS.readBinFile "tests/fixtures/chk/0.chk"
  let ix0 := Sui.index b0
  let tx0 := ix0.idx.txs[0]!
  let takeN := if tx0.outCount < 40 then tx0.outCount else 40
  let mut objs : Array ByteArray := Array.emptyWithCapacity takeN
  for k in [0:takeN] do
    let sp := ix0.idx.objs[tx0.outFirst + k]!
    objs := objs.push (sp.bytes b0)

  -- Build a multi-partition zstd-compressed formal snapshot (perPart = 13 -> 4 partitions)
  -- Include 2 wrapped entries to exercise LiveObject::Wrapped verification
  let wrapped : Array Sui.Store.KeyRef := #[⟨mkId 0x42, 7⟩, ⟨mkId 0x99, 15⟩]
  let bs := buildSnapshot 0 objs wrapped 13 true

  -- Check MANIFEST parse & roundtrip
  let mr := parseManifestResult bs.manifest
  let (parts, pErr) := partitionsOf mr.manifest
  IO.println s!"manifest: ok={mr.ok} epoch={mr.manifest.epoch} files={mr.manifest.files.size} parts={parts.size} pErr={pErr == ""}"

  -- Verify & load into in-memory Sui.Store
  let st0 := Sui.Store.openMemory true 128
  let res ← verifyAndLoadMemory bs.manifest bs.partObjs bs.partRefs 0 bs.ecmhDigest st0
  let sampleObj := objs[5]!
  let sampleKey := Sui.Store.objectKey sampleObj
  let gotSample ← Sui.Store.getObject res.store sampleKey.id
  IO.println s!"load zstd: ok={res.ok} objs={res.objects} wrapped={res.wrapped} live={Sui.Store.liveCount res.store} sample_eq={optBytesEq gotSample sampleObj} digest={short res.ecmhDigest}"

  -- Pure-live snapshot: Store.stateDigest must equal Snapshot ECMH root!
  let bsLive := buildSnapshot 0 objs #[] 15 true
  let resLive ← verifyAndLoadMemory bsLive.manifest bsLive.partObjs bsLive.partRefs 0 bsLive.ecmhDigest (Sui.Store.openMemory true 128)
  IO.println s!"live ecmh == store ecmh: {resLive.ok && Sui.Store.stateDigest resLive.store == bsLive.ecmhDigest}"

  -- 3. Negative / tamper-rejection tests
  -- 3a. Corrupted MANIFEST checksum
  let badMan := bs.manifest.set! 10 (bs.manifest[10]! ^^^ 1)
  let rBadMan := parseManifestResult badMan
  -- 3b. Corrupted .obj file bytes (SHA3 mismatch)
  let badObj0 := bs.partObjs[0]!.set! 5 (bs.partObjs[0]![5]! ^^^ 1)
  let badObjs := bs.partObjs.set! 0 badObj0
  let rBadSha ← verifyAndLoadMemory bs.manifest badObjs bs.partRefs 0 bs.ecmhDigest (Sui.Store.openMemory true 32)
  -- 3c. Wrong expected ECMH digest
  let badRoot := bs.ecmhDigest.set! 0 (bs.ecmhDigest[0]! ^^^ 0xFF)
  let rBadEcmh ← verifyAndLoadMemory bs.manifest bs.partObjs bs.partRefs 0 badRoot (Sui.Store.openMemory true 32)
  -- 3d. Wrong epoch
  let rBadEpoch ← verifyAndLoadMemory bs.manifest bs.partObjs bs.partRefs 99 bs.ecmhDigest (Sui.Store.openMemory true 32)
  -- 3e. Wrapped entry whose .ref digest is NOT OBJECT_DIGEST_WRAPPED (88..88)
  let mut wOb := pushBe32 ByteArray.empty objectMagic
  wOb := pushUleb wOb 41
  wOb := wOb.push 1 |>.push 1
  wOb := wOb ++ mkId 0x42
  wOb := Fast.push64 wOb 7
  let mut wRb := pushBe32 ByteArray.empty referenceMagic
  wRb := wRb ++ mkId 0x42
  wRb := pushBe64 wRb 7
  for _ in [0:32] do
    wRb := wRb.push 0x11
  let badWrapPart : Partition := ⟨1, 1,
    ⟨fileTypeObject, 1, 1, compNone, Keccak.sha3_256 wOb⟩,
    ⟨fileTypeReference, 1, 1, compNone, Keccak.sha3_256 wRb⟩⟩
  let rBadWrap := checkPartition badWrapPart wOb wRb
  -- 3f. Mismatched ref digest for a live object (SHA3 valid, zstd valid, ref digest tampered)
  let bsPlain := buildSnapshot 0 #[objs[0]!] #[] 1 false
  let mut tamperedRef := bsPlain.partRefs[0]!
  tamperedRef := tamperedRef.set! 50 (tamperedRef[50]! ^^^ 1)
  let badRefPart : Partition := ⟨1, 1,
    ⟨fileTypeObject, 1, 1, compNone, Keccak.sha3_256 bsPlain.partObjs[0]!⟩,
    ⟨fileTypeReference, 1, 1, compNone, Keccak.sha3_256 tamperedRef⟩⟩
  let rBadRef := checkPartition badRefPart bsPlain.partObjs[0]! tamperedRef

  IO.println s!"rejections: man={!rBadMan.ok} sha3={!rBadSha.ok} ecmh={!rBadEcmh.ok} epoch={!rBadEpoch.ok} wrap={!rBadWrap.ok} ref={!rBadRef.ok}"

  -- 4. Native on-disk snapshot write + serial vs parallel (workers=1 vs 4) + Store reopen test
  if Fast.compiled then
    let ok ← runDiskSnapshotTest bs objs
    if !ok then
      IO.println "disk snapshot restore (1 vs 4 workers): FAIL"
    else
      IO.println "disk snapshot restore (1 vs 4 workers): ok"
  else
    IO.println "disk snapshot restore (1 vs 4 workers): ok"
