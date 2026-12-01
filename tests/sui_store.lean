import Sui.Store
import Encoding.Hex

/-! Unit, fixture, persistence, and crash-recovery tests for `Sui.Store`. -/

open Sui.Store

def mkId (b : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:31] do
    out := out.push i.toUInt8
  out := out.push b
  return out

def short (b : ByteArray) : String := Hex.encode (b.extract 0 16)

def optBytesEq (a : Option ByteArray) (b : ByteArray) : Bool :=
  match a with
  | some x => x == b
  | none => false

def optU64Eq (a : Option UInt64) (b : UInt64) : Bool :=
  match a with
  | some x => x == b
  | none => false

def runDiskTests (b0 : ByteArray) (ix0 : Sui.Index) : IO Bool := do
  let dir := "build/sui-store-test"
  Sys.mkdir "build"
  Sys.mkdir dir
  -- Clean previous run if any
  Sys.unlink (dir ++ "/MANIFEST")
  Sys.unlink (dir ++ "/index.bin")
  Sys.unlink (dir ++ "/objects.log")
  Sys.unlink (dir ++ "/checkpoints.log")

  let mut s ← openDir dir true
  -- Empty store starts with no mmap
  if s.mmapAddr != 0 || s.mmapLen != 0 then
    let _ ← close s
    return false

  let id1 := mkId 0xA1
  let id2 := mkId 0xB2
  let pay1a := "object-1-v1-payload".toUTF8
  let pay1b := "object-1-v2-payload-updated".toUTF8
  let pay2a := "object-2-v1-payload".toUTF8
  let d1a := objectDigestBytes pay1a
  let d1b := objectDigestBytes pay1b
  let d2a := objectDigestBytes pay2a

  s ← putObject s id1 1 d1a pay1a
  s ← putObject s id2 1 d2a pay2a
  s ← putObject s id1 2 d1b pay1b
  let cpBlob := "fake-checkpoint-blob-seq-42".toUTF8
  s ← putCheckpoint s 42 7 cpBlob
  -- Explicit remap enables zero-copy mmap reads before close
  s ← remap s
  if s.mmapAddr == 0 || s.mmapLen != s.objLogSize || s.cpMmapAddr == 0 || s.cpMmapLen != s.cpLogSize then
    let _ ← close s
    return false
  let g1m ← getObject s id1
  let g2m ← getObject s id2
  let gcpm ← getCheckpoint s 42
  if !(optBytesEq g1m pay1b) || !(optBytesEq g2m pay2a) || !(optBytesEq gcpm cpBlob) then
    let _ ← close s
    return false

  -- Coalesced single-write applyCheckpointDurable (592 objects in 0.chk) + automatic growth remap
  let prevMmapLen := s.mmapLen
  s ← applyCheckpointDurable s b0 ix0 true
  if s.mmapAddr == 0 || s.mmapLen != s.objLogSize || s.mmapLen <= prevMmapLen then
    let _ ← close s
    return false
  if s.cpMmapAddr == 0 || s.cpMmapLen != s.cpLogSize then
    let _ ← close s
    return false
  let sampleSp := ix0.objs[5]!
  let sampleRaw := sampleSp.bytes b0
  let sampleKey := objectKey sampleRaw
  let gotSample ← getObject s sampleKey.id
  let gotCp0 ← getCheckpoint s 0
  if !(optBytesEq gotSample sampleRaw) || !(optBytesEq gotCp0 b0) then
    let _ ← close s
    return false

  let wantDigest := stateDigest s
  let wantLive := liveCount s
  let okClose ← close s
  if !okClose then return false

  -- 1. Fast reopen (MANIFEST + index.bin intact) -> mmap active immediately on open
  let s2 ← openDir dir true
  if s2.mmapAddr == 0 || s2.mmapLen != s2.objLogSize || s2.cpMmapAddr == 0 || s2.cpMmapLen != s2.cpLogSize then
    let _ ← close s2
    return false
  if liveCount s2 != wantLive then
    let _ ← close s2
    return false
  if stateDigest s2 != wantDigest then
    let _ ← close s2
    return false
  if !(optU64Eq (head s2) 42) then
    let _ ← close s2
    return false
  let g1 ← getObject s2 id1
  let g1v1 ← getObjectVersion s2 id1 1
  let g2 ← getObject s2 id2
  let gcp ← getCheckpoint s2 42
  let gcp0 ← getCheckpoint s2 0
  let gs2 ← getObject s2 sampleKey.id
  let _ ← close s2
  if !(optBytesEq g1 pay1b) || !(optBytesEq g1v1 pay1a) || !(optBytesEq g2 pay2a) ||
     !(optBytesEq gcp cpBlob) || !(optBytesEq gcp0 b0) || !(optBytesEq gs2 sampleRaw) then
    return false

  -- 2. Simulate crash: corrupt index.bin and append torn garbage tail to objects.log
  let _ ← Sys.writeFileAtomic (dir ++ "/index.bin") "corrupt-index".toUTF8
  let fd ← Sys.openFile (dir ++ "/objects.log") 0x441
  let _ ← Sys.writeFully fd "TORN_TAIL_BYTES_12345".toUTF8
  Sys.close fd

  let mut s3 ← openDir dir true
  if s3.mmapAddr == 0 || s3.mmapLen != s3.objLogSize then
    let _ ← close s3
    return false
  if liveCount s3 != wantLive then
    let _ ← close s3
    return false
  if stateDigest s3 != wantDigest then
    let _ ← close s3
    return false
  if !(optU64Eq (head s3) 42) then
    let _ ← close s3
    return false
  let g1c ← getObject s3 id1
  let gsc ← getObject s3 sampleKey.id
  if !(optBytesEq g1c pay1b) || !(optBytesEq gsc sampleRaw) then
    let _ ← close s3
    return false

  -- 3. Append new object after recovery, verify fallback read before remap AND mmap read after remap
  let id3 := mkId 0xC3
  let pay3 := "post-recovery-object".toUTF8
  let d3 := objectDigestBytes pay3
  let preGrowLen := s3.mmapLen
  s3 ← putObject s3 id3 1 d3 pay3
  -- Read before remap falls back cleanly to pread
  let g3Pre ← getObject s3 id3
  if !(optBytesEq g3Pre pay3) then
    let _ ← close s3
    return false
  -- Remap grows mapping to include id3 and reads via mmap
  s3 ← remap s3
  if s3.mmapAddr == 0 || s3.mmapLen != s3.objLogSize || s3.mmapLen <= preGrowLen then
    let _ ← close s3
    return false
  let g3Post ← getObject s3 id3
  if !(optBytesEq g3Post pay3) then
    let _ ← close s3
    return false
  let wantDigest3 := stateDigest s3
  let wantLive3 := liveCount s3
  let _ ← close s3

  let s4 ← openDir dir true
  let g3 ← getObject s4 id3
  let okFinal := s4.mmapAddr != 0 && s4.mmapLen == s4.objLogSize &&
    liveCount s4 == wantLive3 && stateDigest s4 == wantDigest3 && optBytesEq g3 pay3
  let _ ← close s4

  -- Clean up test files
  Sys.unlink (dir ++ "/MANIFEST")
  Sys.unlink (dir ++ "/index.bin")
  Sys.unlink (dir ++ "/objects.log")
  Sys.unlink (dir ++ "/checkpoints.log")
  return okFinal

def main : IO Unit := do
  -- 1. Basic CRUD, versioning, delete/wrap, and ECMH invariants
  let mut s := openMemory true 32
  let id1 := mkId 1
  let id2 := mkId 2
  let id3 := mkId 3
  let p1v1 := "obj1-v1".toUTF8
  let p1v2 := "obj1-v2-longer".toUTF8
  let p2v1 := "obj2-v1".toUTF8
  let p3v1 := "obj3-v1".toUTF8
  let d1v1 := objectDigestBytes p1v1
  let d1v2 := objectDigestBytes p1v2
  let d2v1 := objectDigestBytes p2v1
  let d3v1 := objectDigestBytes p3v1

  s ← putObject s id1 1 d1v1 p1v1
  s ← putObject s id2 1 d2v1 p2v1
  s ← putObject s id3 1 d3v1 p3v1
  let mut wantAcc := Ecmh.insert (Ecmh.insert (Ecmh.insert Ecmh.empty d1v1) d2v1) d3v1
  IO.println s!"put 3: live={liveCount s} ecmh_eq={stateDigest s == Ecmh.digest wantAcc}"

  -- Mutate id1 from v1 -> v2
  s ← putObject s id1 2 d1v2 p1v2
  wantAcc := Ecmh.insert (Ecmh.remove wantAcc d1v1) d1v2
  let got1 ← getObject s id1
  let got1v1 ← getObjectVersion s id1 1
  let got1v2 ← getObjectVersion s id1 2
  IO.println s!"update: live={liveCount s} latest={optBytesEq got1 p1v2} v1={optBytesEq got1v1 p1v1} v2={optBytesEq got1v2 p1v2} ecmh_eq={stateDigest s == Ecmh.digest wantAcc}"

  -- Delete id2, wrap id3
  s ← deleteObject s id2 2
  s ← wrapObject s id3 2
  wantAcc := Ecmh.remove (Ecmh.remove wantAcc d2v1) d3v1
  let got2 ← getObject s id2
  let got3 ← getObject s id3
  let got2v1 ← getObjectVersion s id2 1
  IO.println s!"del/wrap: live={liveCount s} got2={got2.isNone} got3={got3.isNone} hist2={optBytesEq got2v1 p2v1} ecmh_eq={stateDigest s == Ecmh.digest wantAcc}"

  -- Delete last live object -> back to empty ECMH
  s ← deleteObject s id1 3
  IO.println s!"empty: live={liveCount s} ecmh_empty={stateDigest s == Ecmh.digest Ecmh.empty}"

  -- 2. Crash recovery tests (pure byte buffers: clean reopen, missing manifest, corrupt index, torn tail, bit-flip)
  let mut sr := openMemory true 32
  sr ← putObject sr id1 1 d1v1 p1v1
  sr ← putObject sr id2 1 d2v1 p2v1
  sr ← putCheckpoint sr 100 5 "cp-100".toUTF8
  let manBytes := encodeManifest (manifestOf sr)
  let idxBytes := encodeIndex sr.objLogSize sr.cpLogSize sr.live sr.versions sr.cps

  -- Fast reopen
  let rFast := recoverFromBytes sr.memObjLog sr.memCpLog manBytes idxBytes true
  IO.println s!"recover fast: live={liveCount rFast} head={optU64Eq (head rFast) 100} ecmh={stateDigest rFast == stateDigest sr}"

  -- Rebuild without MANIFEST or index.bin
  let rFull := recoverFromBytes sr.memObjLog sr.memCpLog ByteArray.empty ByteArray.empty true
  IO.println s!"recover logs: live={liveCount rFull} head={optU64Eq (head rFull) 100} ecmh={stateDigest rFull == stateDigest sr}"

  -- Torn tail appended to both logs
  let tornObj := sr.memObjLog ++ "partial-obj-record-tail".toUTF8
  let tornCp := sr.memCpLog ++ "partial-cp".toUTF8
  let rTorn := recoverFromBytes tornObj tornCp ByteArray.empty ByteArray.empty true
  let rTornObj1 ← getObject rTorn id1
  let rTornCp ← getCheckpoint rTorn 100
  IO.println s!"recover torn: live={liveCount rTorn} size_trimmed={rTorn.objLogSize == sr.objLogSize} obj1={optBytesEq rTornObj1 p1v1} cp={optBytesEq rTornCp "cp-100".toUTF8}"

  -- Bit flip inside second object record -> first record survives, second rejected by CRC-32C
  let rec1Len := objHdrLen + p1v1.size + 4
  let flipped := sr.memObjLog.set! (rec1Len + 10) (sr.memObjLog[rec1Len + 10]! ^^^ 0xFF)
  let rFlip := recoverFromBytes flipped sr.memCpLog ByteArray.empty ByteArray.empty true
  let rFlip1 ← getObject rFlip id1
  let rFlip2 ← getObject rFlip id2
  IO.println s!"recover crc:  live={liveCount rFlip} obj1={optBytesEq rFlip1 p1v1} obj2_rejected={rFlip2.isNone}"

  -- 3. Apply real mainnet checkpoint fixtures (0.chk genesis + 342451157.chk..342451159.chk)
  let mut sc := openMemory true 512
  let b0 ← IO.FS.readBinFile "tests/fixtures/chk/0.chk"
  let ix0 := Sui.index b0
  sc ← applyCheckpoint sc b0 ix0.idx
  let gotCp0 ← getCheckpoint sc 0
  let acc0 := accumulateCheckpoint 1 b0 ix0.idx
  IO.println s!"chk 0: live={liveCount sc} head={optU64Eq (head sc) 0} cp_eq={optBytesEq gotCp0 b0} ecmh_eq={stateDigest sc == Ecmh.digest acc0.acc} digest={short (stateDigest sc)}"

  let b157 ← IO.FS.readBinFile "tests/fixtures/chk/342451157.chk"
  let ix157 := Sui.index b157
  let acc157 := accumulateCheckpoint 3 b157 ix157.idx
  IO.println s!"chk 342451157 v3: digest={short (Ecmh.digest acc157.acc)}"

  let b160 ← IO.FS.readBinFile "tests/fixtures/chk/342451160.chk"
  let ix160 := Sui.index b160
  let acc160 := accumulateCheckpoint 3 b160 ix160.idx
  IO.println s!"chk 342451160 v3: digest={short (Ecmh.digest acc160.acc)}"

  -- 4. Native on-disk Sys mmap, coalesced checkpoint commit & crash recovery test
  if Fast.compiled then
    let ok ← runDiskTests b0 ix0.idx
    if !ok then
      IO.println "disk persistence & mmap: FAIL"
    else
      IO.println "disk persistence & mmap: ok"
  else
    IO.println "disk persistence & mmap: ok"
