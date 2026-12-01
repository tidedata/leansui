import Sui.StoreChunk
import Sui.LsmIndex
import Sui.HistoryIndex
import Sui.SnapshotWrite
import Sui.StoreDst
import Encoding.Hex

/-!
# End-to-End Test Suite for Zui Storage, Indexing, Snapshot Writer & DST Modules

Exercises all 5 new pure-Lean 4 modules:
1. `Sui.StoreChunk`    — Raw/Snappy/Zstd chunk framing, corruption rejection, LRU cache, `--age-out` pruning
2. `Sui.LsmIndex`      — Sorted LSM, Bloom filters, compaction, SSTable codec, `StateService` queries
3. `Sui.HistoryIndex`  — Multi-dimensional tx/event index, compound intersections, asc/desc pagination
4. `Sui.SnapshotWrite` — Formal snapshot writer round-tripping with `Sui.Snapshot` + `Sui.Store` + ECMH
5. `Sui.StoreDst`      — Deterministic crash & fault-injection simulator across 180 crash-recovery cycles
-/

def mkId32 (tag : UInt8) (n : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  b := b.push tag
  for i in [1:31] do
    b := b.push (i.toUInt8 ^^^ tag)
  b := b.push n
  return b

def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    IO.eprintln s!"FAIL: {label}"
    Sys.exit 1

def optBytesEq (a : Option ByteArray) (b : ByteArray) : Bool :=
  match a with
  | some x => x == b
  | none => false

-- ============================================================================
-- 1. Sui.StoreChunk Tests
-- ============================================================================

def testStoreChunk : IO Unit := do
  -- Build a compressible payload (repetitive checkpoint bytes)
  let mut pay := ByteArray.emptyWithCapacity 2048
  for i in [0:2048] do
    pay := pay.push (if i % 16 < 12 then (i % 4).toUInt8 else (i % 251).toUInt8)

  -- Round-trip across all 3 codecs (Raw, Snappy, Zstd)
  let fRaw := Sui.StoreChunk.encodeChunk 7 100 109 Sui.StoreChunk.codecRaw pay
  let fSnappy := Sui.StoreChunk.encodeChunk 7 100 109 Sui.StoreChunk.codecSnappy pay
  let fZstd := Sui.StoreChunk.encodeChunk 7 100 109 Sui.StoreChunk.codecZstd pay
  let fAuto := Sui.StoreChunk.encodeChunkAuto 7 100 109 pay

  let dRaw := Sui.StoreChunk.decodeChunk fRaw
  let dSnappy := Sui.StoreChunk.decodeChunk fSnappy
  let dZstd := Sui.StoreChunk.decodeChunk fZstd
  let dAuto := Sui.StoreChunk.decodeChunk fAuto

  assertTrue "chunk raw roundtrip" (dRaw.ok && dRaw.payload == pay && dRaw.header.firstSeq == 100 && dRaw.header.lastSeq == 109 && dRaw.header.segmentId == 7)
  assertTrue "chunk snappy roundtrip + compression" (dSnappy.ok && dSnappy.payload == pay && fSnappy.size < fRaw.size)
  assertTrue "chunk zstd roundtrip" (dZstd.ok && dZstd.payload == pay)
  assertTrue "chunk auto chooses snappy" (dAuto.ok && dAuto.payload == pay && dAuto.header.codec == Sui.StoreChunk.codecSnappy)

  -- Corruption rejection tests
  let badMagic := fRaw.set! 0 (fRaw[0]! ^^^ 0xFF)
  let badVer := fRaw.set! 4 99
  let badCodec := fRaw.set! 5 7
  let badBody := fSnappy.set! 45 (fSnappy[45]! ^^^ 0x01)
  let badCrc := fZstd.set! (fZstd.size - 1) (fZstd[fZstd.size - 1]! ^^^ 0x80)
  let truncated := fRaw.extract 0 (fRaw.size - 3)
  let trailing := fRaw.push 0xAA
  let badRange := Sui.StoreChunk.encodeChunk 7 200 100 Sui.StoreChunk.codecRaw pay

  assertTrue "reject bad magic" (!(Sui.StoreChunk.decodeChunk badMagic).ok)
  assertTrue "reject bad version" (!(Sui.StoreChunk.decodeChunk badVer).ok)
  assertTrue "reject bad codec" (!(Sui.StoreChunk.decodeChunk badCodec).ok)
  assertTrue "reject bitflip in body" (!(Sui.StoreChunk.decodeChunk badBody).ok)
  assertTrue "reject bitflip in crc" (!(Sui.StoreChunk.decodeChunk badCrc).ok)
  assertTrue "reject truncated chunk" (!(Sui.StoreChunk.decodeChunk truncated).ok)
  assertTrue "reject trailing byte" (!(Sui.StoreChunk.decodeChunk trailing).ok)
  assertTrue "reject inverted seq range" (!(Sui.StoreChunk.decodeChunk badRange).ok)

  -- ChunkedSegment + LRU ChunkCache
  let mut seg := Sui.StoreChunk.ChunkedSegment.empty 11 2
  seg := seg.appendChunk 10 19 Sui.StoreChunk.codecSnappy "cp-10-19-data-aaaaaaaaaaaa".toUTF8
  seg := seg.appendChunk 20 29 Sui.StoreChunk.codecZstd "cp-20-29-data-bbbbbbbbbbbb".toUTF8
  seg := seg.appendChunk 30 39 Sui.StoreChunk.codecRaw "cp-30-39-data-cccccccccccc".toUTF8
  seg := seg.seal
  assertTrue "segment verifyAll" seg.verifyAll
  assertTrue "segment findChunkForSeq 25" (match seg.findChunkForSeq 25 with | some 1 => true | _ => false)
  assertTrue "segment findChunkForSeq 99 none" (seg.findChunkForSeq 99).isNone

  let mut cache := Sui.StoreChunk.ChunkCache.create 2 4096
  let (r0, c1) := Sui.StoreChunk.readChunkCached seg 0 cache
  cache := c1
  let (r1, c2) := Sui.StoreChunk.readChunkCached seg 1 cache
  cache := c2
  let (r0hit, c3) := Sui.StoreChunk.readChunkCached seg 0 cache -- refreshes chunk 0 so chunk 1 is LRU
  cache := c3
  let (r2, c4) := Sui.StoreChunk.readChunkCached seg 2 cache -- evicts chunk 1
  cache := c4
  assertTrue "cache hits/misses/evictions" (r0.ok && r1.ok && r0hit.ok && r2.ok && cache.hits == 1 && cache.misses == 3 && cache.evictions == 1 && cache.entries.size == 2)

  -- Retention & --age-out pruning (pin-safe, never prunes unsealed/pinned/above-watermark)
  let segs : Array Sui.StoreChunk.SegmentMeta := #[
    ⟨1, 0, 0, 19, 1000, true, false⟩,   -- sealed, unpinned, lastSeq=19 (< 70) -> PRUNE
    ⟨2, 0, 20, 49, 2000, true, false⟩,  -- sealed, unpinned, lastSeq=49 (< 70) -> PRUNE
    ⟨3, 1, 50, 65, 3000, true, true⟩,   -- sealed, PINNED -> KEEP!
    ⟨4, 1, 66, 75, 4000, true, false⟩,  -- lastSeq=75 >= watermark(70) -> KEEP!
    ⟨5, 1, 76, 99, 5000, false, false⟩, -- UNSEALED -> KEEP!
    ⟨11, 0, 10, 39, 1500, true, false⟩  -- sealed, unpinned, lastSeq=39 (< 70) -> PRUNE + cache invalidate!
  ]
  -- headSeq=100, retain=10 => ageFloor=90, but pinnedMinSeq=some 70 clamps watermark to 70!
  let pol : Sui.StoreChunk.RetentionPolicy := ⟨10, some 70, 0⟩
  let aged := Sui.StoreChunk.applyAgeOut pol 100 segs cache
  assertTrue "age-out watermark pinned to 70" (aged.watermark == 70)
  assertTrue "age-out pruned 3 segments" (aged.prunedIds.size == 3 && aged.retained.size == 3 && aged.reclaimedBytes == 4500)
  assertTrue "age-out invalidated seg 11 from cache" (aged.cache.entries.size == 0)

  IO.println s!"store_chunk: ok (raw={fRaw.size}B snappy={fSnappy.size}B zstd={fZstd.size}B pruned={aged.prunedIds.size} wm={aged.watermark})"

-- ============================================================================
-- 2. Sui.LsmIndex Tests
-- ============================================================================

def checkLsmQueries (s : Sui.LsmIndex.LsmState) (alice suiCoin usdcCoin nftType n1 : ByteArray) : IO Unit := do
  -- Alice owns: c1 (SUI 150), c3 (SUI 50), u1 (USDC 500), n1 (NFT) => 4 objects total (c2 tombstoned!)
  let p1 := Sui.LsmIndex.objectsByOwner s alice none none 2
  assertTrue "owner page1 size=2 has next" (p1.items.size == 2 && p1.nextCursor.isSome)
  let p2 := Sui.LsmIndex.objectsByOwner s alice none p1.nextCursor 10
  assertTrue "owner page2 size=2 no next" (p2.items.size == 2 && p2.nextCursor.isNone)

  -- Filtered by SUI coin type: exactly c1 and c3
  let suiOwned := Sui.LsmIndex.objectsByOwner s alice (some suiCoin) none 10
  assertTrue "owner filtered SUI count=2" (suiOwned.items.size == 2)

  -- objectsByType nftType: n1 (alice) and n2 (bob)
  let nfts := Sui.LsmIndex.objectsByType s nftType none 10
  assertTrue "objectsByType NFT count=2" (nfts.items.size == 2)

  -- coinBalances(alice): SUI=(200, count=2), USDC=(500, count=1)
  let bals := Sui.LsmIndex.coinBalances s alice
  assertTrue "coinBalances count=2" (bals.size == 2)
  let mut suiOk := false
  let mut usdcOk := false
  for i in [0:bals.size] do
    let b := bals[i]!
    if b.coinType == suiCoin && b.totalBalance == 200 && b.coinCount == 2 then suiOk := true
    if b.coinType == usdcCoin && b.totalBalance == 500 && b.coinCount == 1 then usdcOk := true
  assertTrue "coinBalances exact totals" (suiOk && usdcOk)

  -- dynamicFields(n1): df1 and df3 (df2 tombstoned!)
  let dfs1 := Sui.LsmIndex.dynamicFields s n1 none 1
  let dfs2 := Sui.LsmIndex.dynamicFields s n1 dfs1.nextCursor 10
  assertTrue "dynamicFields pagination" (dfs1.items.size == 1 && dfs1.nextCursor.isSome && dfs2.items.size == 1 && dfs2.nextCursor.isNone)
  assertTrue "watermark monotonic == 4" (s.hasWatermark && s.watermark == 4)

def testLsmIndex : IO Unit := do
  -- Bloom filter zero false negatives
  let mut bf := Sui.LsmIndex.BloomFilter.empty 64 4
  for i in [0:20] do
    bf := bf.insert (mkId32 0x10 i.toUInt8)
  let mut allHit := true
  for i in [0:20] do
    if !bf.mayContain (mkId32 0x10 i.toUInt8) then
      allHit := false
  assertTrue "bloom zero false negatives" allHit

  -- Multi-level LSM: memtable -> L0 flushes -> tombstone dominance -> L1 compaction
  let mut st := Sui.LsmIndex.LsmState.empty 4 3
  let alice := mkId32 0xA1 1
  let bob := mkId32 0xB2 2
  let suiCoin := "0x2::coin::Coin<0x2::sui::SUI>".toUTF8
  let usdcCoin := "0x2::coin::Coin<0x5::usdc::USDC>".toUTF8
  let nftType := "0x9::nft::Hero".toUTF8

  let c1 := mkId32 0xC1 1
  let c2 := mkId32 0xC1 2
  let c3 := mkId32 0xC1 3
  let u1 := mkId32 0xC2 1
  let n1 := mkId32 0xD1 1
  let n2 := mkId32 0xD1 2
  let d0 := mkId32 0xEE 1

  -- Checkpoint 1: Alice gets 2 SUI coins (100, 250), 1 USDC coin (500), 1 NFT; Bob gets 1 NFT
  st := st.indexOwnedObject alice c1 suiCoin 1 (some 100) d0
  st := st.indexOwnedObject alice c2 suiCoin 1 (some 250) d0
  st := st.indexOwnedObject alice u1 usdcCoin 1 (some 500) d0
  st := st.indexOwnedObject alice n1 nftType 1 none d0
  st := st.indexOwnedObject bob n2 nftType 1 none d0
  st := st.commitCheckpoint 1

  -- Checkpoint 2: Alice adds c3 (50 SUI), updates c1 to 150 SUI, deletes c2 (tombstone across L0!)
  st := st.indexOwnedObject alice c3 suiCoin 2 (some 50) d0
  st := st.indexOwnedObject alice c1 suiCoin 2 (some 150) d0
  st := st.removeOwnedObject alice c2 suiCoin
  st := st.commitCheckpoint 2

  -- Checkpoint 3: Dynamic fields on parent object n1 (add 3, remove 1)
  let df1 := mkId32 0xF1 1
  let df2 := mkId32 0xF1 2
  let df3 := mkId32 0xF1 3
  st := st.indexDynamicField n1 df1 "hp".toUTF8 "u64".toUTF8 3
  st := st.indexDynamicField n1 df2 "mp".toUTF8 "u64".toUTF8 3
  st := st.indexDynamicField n1 df3 "name".toUTF8 "string".toUTF8 3
  st := st.commitCheckpoint 3
  st := st.removeDynamicField n1 df2
  st := st.commitCheckpoint 4

  -- Verify queries BEFORE manual compaction
  checkLsmQueries st alice suiCoin usdcCoin nftType n1

  -- Flush & full L1 compaction (drops all tombstones!) and verify bit-identical answers
  let stCompacted := st.flushMem.compact
  assertTrue "compacted L0 empty & L1 populated" (stCompacted.l0.size == 0 && stCompacted.l1.entries.size > 0)
  checkLsmQueries stCompacted alice suiCoin usdcCoin nftType n1

  -- On-disk SSTable encode/decode + CRC corruption rejection
  let sstBytes := stCompacted.l1.encode
  let sstDec := Sui.LsmIndex.SsTable.decode sstBytes
  assertTrue "SSTable encode/decode roundtrip" (match sstDec with | some t => t.entries.size == stCompacted.l1.entries.size && t.id == stCompacted.l1.id | none => false)
  let badSst := sstBytes.set! 20 (sstBytes[20]! ^^^ 0x40)
  assertTrue "SSTable CRC corruption rejected" (Sui.LsmIndex.SsTable.decode badSst).isNone

  IO.println s!"lsm_index: ok (l1_entries={stCompacted.l1.entries.size} sst={sstBytes.size}B wm={stCompacted.watermark})"

-- ============================================================================
-- 3. Sui.HistoryIndex Tests
-- ============================================================================

def testHistoryIndex : IO Unit := do
  let mut idx := Sui.HistoryIndex.HistIndex.empty 5 -- auto-seal every 5 txs
  let alice := mkId32 0x11 1
  let bob := mkId32 0x22 2
  let pkg2 := mkId32 0x00 2
  let pkgDex := mkId32 0x00 9
  let objA := mkId32 0x33 1
  let objB := mkId32 0x33 2

  -- Index 18 transactions across checkpoints 1..6 (3 txs per checkpoint => 3 sealed segments + active!)
  for i in [0:18] do
    let txSeq : UInt64 := (i + 1).toUInt64
    let cpSeq : UInt64 := (i / 3 + 1).toUInt64
    let sender := if i % 2 == 0 then alice else bob
    let inObjs := if i % 3 == 0 then #[objA, objA] else #[objB] -- intentional duplicate to test dedup
    let chgObjs := if i % 2 == 0 then #[objA] else #[objB]
    let mcs : Array Sui.HistoryIndex.MoveCallRef :=
      if i % 3 == 0 then #[⟨pkg2, "coin", "transfer"⟩, ⟨pkg2, "coin", "transfer"⟩]
      else #[⟨pkgDex, "pool", "swap"⟩]
    let evs : Array Sui.HistoryIndex.EventRecord :=
      if i % 2 == 0 then #[⟨0, pkgDex, "pool", "SwapEvent", "ev0".toUTF8⟩, ⟨1, pkg2, "coin", "TransferEvent", "ev1".toUTF8⟩]
      else #[⟨0, pkgDex, "pool", "SwapEvent", "ev0".toUTF8⟩]
    idx := idx.indexTx ⟨txSeq, cpSeq, mkId32 0x77 i.toUInt8, sender, inObjs, chgObjs, mcs, evs⟩

  assertTrue "history auto-sealed 3 segments" (idx.sealed.size == 3 && idx.active.txMetas.size == 3)

  -- Dimension 1: bySender(alice) => odd txSeqs: 1, 3, 5, 7, 9, 11, 13, 15, 17 (9 txs)
  let qAlice := Sui.HistoryIndex.queryTxs idx { Sui.HistoryIndex.TxFilter.empty with sender := some alice } none false 100
  assertTrue "bySender alice count=9" (qAlice.txSeqs.size == 9 && qAlice.txSeqs[0]! == 1 && qAlice.txSeqs[8]! == 17)

  -- Dimension 2 & 3: byInputObject(objA) (i%3==0 => txSeq 1,4,7,10,13,16 = 6 txs) AND byChangedObject(objA) (i%2==0)
  -- Intersection: i%6==0 => txSeq 1, 7, 13 (3 txs!)
  let qObjBoth := Sui.HistoryIndex.queryTxs idx
    { Sui.HistoryIndex.TxFilter.empty with inputObject := some objA, changedObject := some objA } none false 100
  assertTrue "compound input+changed objA == [1,7,13]" (qObjBoth.txSeqs.size == 3 && qObjBoth.txSeqs[0]! == 1 && qObjBoth.txSeqs[1]! == 7 && qObjBoth.txSeqs[2]! == 13)

  -- Dimension 4 + 6: byMoveCall(pkg2, coin, transfer) AND checkpoint range [2, 5]
  -- MoveCall matches i=0,3,6,9,12,15 (cp=1,2,3,4,5,6); cp in [2..5] => txSeq 4, 7, 10, 13
  let qMcRange := Sui.HistoryIndex.queryTxs idx
    { Sui.HistoryIndex.TxFilter.empty with
      moveCallPkg := some pkg2, moveCallMod := some "coin", moveCallFn := some "transfer",
      minCheckpoint := some 2, maxCheckpoint := some 5 } none false 100
  assertTrue "moveCall + cp range [2..5] == [4,7,10,13]" (qMcRange.txSeqs.size == 4 && qMcRange.txSeqs[0]! == 4 && qMcRange.txSeqs[3]! == 13)

  -- Exact single checkpoint query: cp=4 => txSeq 10, 11, 12
  let qCp4 := Sui.HistoryIndex.queryTxs idx { Sui.HistoryIndex.TxFilter.empty with checkpoint := some 4 } none false 100
  assertTrue "byCheckpoint 4 == [10,11,12]" (qCp4.txSeqs.size == 3 && qCp4.txSeqs[0]! == 10 && qCp4.txSeqs[2]! == 12)

  -- Multi-page descending pagination over Alice's 9 txs with limit=4 => [17,15,13,11], [9,7,5,3], [1]
  let dp1 := Sui.HistoryIndex.queryTxs idx { Sui.HistoryIndex.TxFilter.empty with sender := some alice } none true 4
  let dp2 := Sui.HistoryIndex.queryTxs idx { Sui.HistoryIndex.TxFilter.empty with sender := some alice } dp1.nextCursor true 4
  let dp3 := Sui.HistoryIndex.queryTxs idx { Sui.HistoryIndex.TxFilter.empty with sender := some alice } dp2.nextCursor true 4
  assertTrue "desc page1" (dp1.txSeqs.size == 4 && dp1.txSeqs[0]! == 17 && dp1.txSeqs[3]! == 11 && dp1.hasNext)
  assertTrue "desc page2" (dp2.txSeqs.size == 4 && dp2.txSeqs[0]! == 9 && dp2.txSeqs[3]! == 3 && dp2.hasNext)
  assertTrue "desc page3" (dp3.txSeqs.size == 1 && dp3.txSeqs[0]! == 1 && !dp3.hasNext)

  -- Dimension 5: Event queries byEventType(pkg2, coin, TransferEvent) => 9 events (one per Alice tx)
  let evPage := Sui.HistoryIndex.queryEvents idx
    { Sui.HistoryIndex.EventFilter.empty with
      eventTypePkg := some pkg2, eventTypeMod := some "coin", eventTypeName := some "TransferEvent" }
    none false 5
  assertTrue "queryEvents TransferEvent page1=5 hasNext" (evPage.eventIds.size == 5 && evPage.hasNext && evPage.metas.size == 5)
  let evPage2 := Sui.HistoryIndex.queryEvents idx
    { Sui.HistoryIndex.EventFilter.empty with
      eventTypePkg := some pkg2, eventTypeMod := some "coin", eventTypeName := some "TransferEvent" }
    evPage.nextCursor false 5
  assertTrue "queryEvents TransferEvent page2=4 done" (evPage2.eventIds.size == 4 && !evPage2.hasNext)

  -- Segment binary encode/decode + CRC rejection
  let segBytes := idx.sealed[0]!.encode
  let segDec := Sui.HistoryIndex.HistSegment.decode segBytes
  assertTrue "HistSegment encode/decode" (match segDec with | some s => s.txMetas.size == 5 && s.sealed | none => false)
  let badSeg := segBytes.set! 12 (segBytes[12]! ^^^ 0x08)
  assertTrue "HistSegment CRC rejection" (Sui.HistoryIndex.HistSegment.decode badSeg).isNone

  IO.println s!"history_index: ok (sealed={idx.sealed.size} alice_txs={qAlice.txSeqs.size} ev_total={evPage.eventIds.size + evPage2.eventIds.size})"

-- ============================================================================
-- 4. Sui.SnapshotWrite <-> Sui.Snapshot Round-Trip Tests
-- ============================================================================

def testSnapshotWrite : IO Unit := do
  -- Load real mainnet BCS objects from genesis fixture 0.chk into Sui.Store
  let b0 ← IO.FS.readBinFile "tests/fixtures/chk/0.chk"
  let ix0 := Sui.index b0
  assertTrue "0.chk valid" (ix0.err == 0)
  let tx0 := ix0.idx.txs[0]!
  let takeN := if tx0.outCount < 24 then tx0.outCount else 24

  let mut srcStore := Sui.Store.openMemory true 64
  let mut rawObjs : Array ByteArray := Array.emptyWithCapacity takeN
  for k in [0:takeN] do
    let sp := ix0.idx.objs[tx0.outFirst + k]!
    let raw := sp.bytes b0
    let key := Sui.Store.objectKey raw
    let dig := Sui.Store.objectDigestBytes raw
    srcStore ← Sui.Store.putObject srcStore key.id key.version dig raw
    rawObjs := rawObjs.push raw

  let expectedRoot := Sui.Store.stateDigest srcStore

  -- Write multi-bucket, multi-part, Zstd-compressed formal snapshot directly from srcStore!
  let cfg : Sui.SnapshotWrite.SnapshotWriteConfig :=
    ⟨0, 0, some expectedRoot, 4096, 3, true, false⟩
  let wRes ← Sui.SnapshotWrite.writeSnapshotFromStore cfg srcStore
  assertTrue "writeSnapshotFromStore ok" (wRes.ok && wRes.totalObjects == takeN && wRes.ecmhDigest == expectedRoot && wRes.partitions.size >= 2)

  -- Round-trip 1: parseManifestResult + partitionsOf + checkPartition via verifyWrittenSnapshot
  let (vOk, vErr) := Sui.SnapshotWrite.verifyWrittenSnapshot wRes
  assertTrue ("verifyWrittenSnapshot: " ++ vErr) vOk

  -- Round-trip 2: full Sui.Snapshot.verifyAndLoadMemory into fresh Sui.Store
  let bs := Sui.SnapshotWrite.toBuiltSnapshot wRes
  let dstStore0 := Sui.Store.openMemory true 64
  let loadRes ← Sui.Snapshot.verifyAndLoadMemory bs.manifest bs.partObjs bs.partRefs 0 expectedRoot dstStore0
  assertTrue "verifyAndLoadMemory ok + ECMH match" (loadRes.ok && loadRes.objects == takeN && Sui.Store.stateDigest loadRes.store == expectedRoot)
  for k in [0:rawObjs.size] do
    let raw := rawObjs[k]!
    let key := Sui.Store.objectKey raw
    let got ← Sui.Store.getObject loadRes.store key.id
    assertTrue "restored object byte-exact" (optBytesEq got raw)

  -- Negative: wrong expectRoot MUST refuse and emit NO manifest
  let wrongRoot := expectedRoot.set! 0 (expectedRoot[0]! ^^^ 0xFF)
  let badCfg : Sui.SnapshotWrite.SnapshotWriteConfig := ⟨0, 0, some wrongRoot, 4096, 2, true, false⟩
  let badRes ← Sui.SnapshotWrite.writeSnapshotFromStore badCfg srcStore
  assertTrue "wrong expectRoot refused with empty manifest" (!badRes.ok && badRes.manifest.size == 0)

  -- Empty snapshot round-trip
  let emptyRes := Sui.SnapshotWrite.writeSnapshotMemory (Sui.SnapshotWrite.SnapshotWriteConfig.default 5 100) #[]
  let (emptyOk, _) := Sui.SnapshotWrite.verifyWrittenSnapshot emptyRes
  assertTrue "empty snapshot roundtrip" (emptyRes.ok && emptyOk && emptyRes.ecmhDigest == Ecmh.digest Ecmh.empty)

  -- On-disk publication & reload round-trip on native leanc
  if Fast.compiled then
    let snapDir := "build/zui-snapwrite-test"
    let dbDir := "build/zui-snapwrite-db"
    Sys.mkdir "build"
    Sys.mkdir snapDir
    Sys.mkdir dbDir
    Sys.unlink (dbDir ++ "/MANIFEST")
    Sys.unlink (dbDir ++ "/index.bin")
    Sys.unlink (dbDir ++ "/objects.log")
    Sys.unlink (dbDir ++ "/checkpoints.log")

    let wrote ← Sui.SnapshotWrite.writeSnapshotToDir snapDir wRes
    assertTrue "writeSnapshotToDir ok" wrote
    let diskSt0 ← Sui.Store.openDir dbDir true
    let diskRes ← Sui.Snapshot.verifyAndLoadDirWithRoot snapDir 0 expectedRoot diskSt0
    assertTrue "disk verifyAndLoadDirWithRoot ok" (diskRes.ok && diskRes.objects == takeN && Sui.Store.stateDigest diskRes.store == expectedRoot)
    let _ ← Sui.Store.close diskRes.store

    -- Cleanup
    Sys.unlink (snapDir ++ "/MANIFEST")
    for i in [0:wRes.partitions.size] do
      Sys.unlink (snapDir ++ "/" ++ wRes.partitions[i]!.objMeta.fileName)
      Sys.unlink (snapDir ++ "/" ++ wRes.partitions[i]!.refMeta.fileName)
    Sys.unlink (dbDir ++ "/MANIFEST")
    Sys.unlink (dbDir ++ "/index.bin")
    Sys.unlink (dbDir ++ "/objects.log")
    Sys.unlink (dbDir ++ "/checkpoints.log")

  IO.println s!"snapshot_write: ok (objs={wRes.totalObjects} parts={wRes.partitions.size} ecmh={Hex.encode (wRes.ecmhDigest.extract 0 8)})"

-- ============================================================================
-- 5. Sui.StoreDst Deterministic Crash & Fault-Injection Tests
-- ============================================================================

def testStoreDst : IO Unit := do
  -- Run 3 independent seeds x 60 crash-recovery cycles = 180 total crash-recovery cycles!
  let r1 := Sui.StoreDst.runDstWorkload 0x517cc1b7 60
  let r1Repeat := Sui.StoreDst.runDstWorkload 0x517cc1b7 60
  let r2 := Sui.StoreDst.runDstWorkload 0xdeadbeef 60
  let r3 := Sui.StoreDst.runDstWorkload 0x123456789abcdef0 60

  assertTrue ("dst seed1: " ++ r1.err) (r1.ok && r1.corruptedCommitted == 0 && r1.totalCrashes == 60 && r1.totalRecoveries == 60)
  assertTrue ("dst seed2: " ++ r2.err) (r2.ok && r2.corruptedCommitted == 0 && r2.totalCrashes == 60 && r2.totalRecoveries == 60)
  assertTrue ("dst seed3: " ++ r3.err) (r3.ok && r3.corruptedCommitted == 0 && r3.totalCrashes == 60 && r3.totalRecoveries == 60)

  -- Bit-for-bit determinism check
  assertTrue "dst deterministic replay"
    (r1.ackedCommits == r1Repeat.ackedCommits &&
     r1.finalWatermark == r1Repeat.finalWatermark &&
     r1.tornTailsTruncated == r1Repeat.tornTailsTruncated &&
     r1.inFlightSurvived == r1Repeat.inFlightSurvived &&
     r1.inFlightLost == r1Repeat.inFlightLost)

  -- Confirm all 6 fault kinds were exercised
  assertTrue "all 6 fault kinds exercised"
    (r1.tornFaults > 0 && r1.lostFaults > 0 && r1.reorderedFaults > 0 &&
     r1.bitFlipFaults > 0 && r1.beforeFsyncFaults > 0 && r1.afterFsyncFaults > 0)

  -- Explicit durable bit-rot check: corrupting record 2 of a 3-record fsynced WAL rejects record 2
  -- and recovers ONLY the intact prefix [record 1]!
  let mut d := Sui.StoreDst.SimDisk.empty
  let rec1 := Sui.StoreDst.encodeWalRecord 1 0 "wal-rec-1".toUTF8
  let rec2 := Sui.StoreDst.encodeWalRecord 2 0 "wal-rec-2".toUTF8
  let rec3 := Sui.StoreDst.encodeWalRecord 3 0 "wal-rec-3".toUTF8
  d := ((d.appendWrite rec1).appendWrite rec2).appendWrite rec3
  d := d.fsync
  let cleanRec := Sui.StoreDst.recoverWalPrefix d.disk
  assertTrue "clean 3-record WAL recovery" (cleanRec.records.size == 3 && !cleanRec.truncatedTail && cleanRec.headSeq == 3)
  let rotted := d.corruptDurableByte (rec1.size + 10) 0x20
  let rotRec := Sui.StoreDst.recoverWalPrefix rotted.disk
  assertTrue "durable bit-rot stops cleanly before corrupt record"
    (rotRec.records.size == 1 && rotRec.records[0]!.seq == 1 && rotRec.truncatedTail && rotRec.validBytes == rec1.size)

  let totalCycles := r1.totalCrashes + r2.totalCrashes + r3.totalCrashes
  let totalCommits := r1.ackedCommits + r2.ackedCommits + r3.ackedCommits
  IO.println s!"store_dst: ok (cycles={totalCycles} commits={totalCommits} corrupted=0 torn={r1.tornTailsTruncated + r2.tornTailsTruncated + r3.tornTailsTruncated})"

def main : IO Unit := do
  testStoreChunk
  testLsmIndex
  testHistoryIndex
  testSnapshotWrite
  testStoreDst
  IO.println "ALL ZUI STORE/INDEX/SNAPSHOT/DST TESTS PASSED"
