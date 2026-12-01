import Fast
import Crypto.Crc32c

/-!
# On-Disk Sorted LSM `StateService` Secondary Index

Pure-Lean 4 log-structured merge-tree secondary index inspired by `zui/src/index/lsm.zig`
and `zui/src/index/state.zig`:

- **Single ordered byte keyspace** with 1-byte table prefixes:
  - `0x00 || owner(32) || typeTag || 0x00 || objectId(32)` -> `(version, hasCoin, coinBalance, digest)`
  - `0x01 || owner(32) || coinType` -> `(totalBalance, coinCount)`
  - `0x02 || typeTag || 0x00 || objectId(32)` -> `(version, owner(32))`
  - `0x03 || parentId(32) || fieldId(32)` -> `(version, nameLen, nameBytes, typeLen, fieldTypeBytes)`
- **Architecture**:
  - Sorted `MemTable` + immutable L0 `SsTable`s (newest-first) + compacted L1 base `SsTable`.
  - Compact k-probe `BloomFilter` per SSTable with guaranteed zero false negatives.
  - Binary-search point lookup + prefix/cursor range scan.
  - Sorted merge & compaction preserving newest version and tombstone dominance.
  - CRC-32C-framed on-disk SSTable codec (`SsTable.encode` / `SsTable.decode`).
  - Atomic checkpoint watermark tracking.
- **`StateService` queries**:
  - `objectsByOwner`, `objectsByType`, `coinBalances`, `dynamicFields`.
-/

namespace Sui.LsmIndex

-- ------------------------------------------------------------------ Constants & Table Prefixes

def sstMagic   : UInt32 := 0x494D534C -- "LSMI"
def sstVersion : UInt8  := 1

def tableOwner    : UInt8 := 0x00
def tableBalance  : UInt8 := 0x01
def tableType     : UInt8 := 0x02
def tableDynField : UInt8 := 0x03

def zero32 : ByteArray := Fast.zeroed 32 32

-- ------------------------------------------------------------------ Byte Ordering

/-- Lexicographical comparison of `ByteArray`s: `0` = lt, `1` = eq, `2` = gt. -/
def bytesCmp (a b : ByteArray) : UInt8 := Id.run do
  let n := if a.size < b.size then a.size else b.size
  for i in [0:n] do
    let x := a[i]!
    let y := b[i]!
    if x < y then return 0
    if x > y then return 2
  if a.size < b.size then return 0
  if a.size > b.size then return 2
  return 1

@[inline] def bytesLt (a b : ByteArray) : Bool := bytesCmp a b == 0
@[inline] def bytesEq (a b : ByteArray) : Bool := bytesCmp a b == 1
@[inline] def bytesLe (a b : ByteArray) : Bool := bytesCmp a b != 2

/-- True iff `key` begins with `prefixBytes`. -/
def bytesHasPrefix (key prefixBytes : ByteArray) : Bool :=
  if key.size < prefixBytes.size then false
  else Fast.sameAt key 0 prefixBytes 0 prefixBytes.size

-- ------------------------------------------------------------------ Compact Bloom Filter

@[inline] def mix64 (x0 : UInt64) : UInt64 :=
  let x := x0 ^^^ (x0 >>> 30)
  let x := x * 0xbf58476d1ce4e5b9
  let x := x ^^^ (x >>> 27)
  let x := x * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

/-- Primary 64-bit FNV-1a + mix64 hash of `key`. -/
def bloomHash1 (key : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for i in [0:key.size] do
    h := (h ^^^ key[i]!.toUInt64) * 0x100000001b3
  return mix64 h

/-- Secondary 64-bit hash of `key` (odd-valued stride for double hashing). -/
def bloomHash2 (key : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0x9e3779b97f4a7c15
  for i in [0:key.size] do
    h := mix64 (h ^^^ (key[i]!.toUInt64 + (i.toUInt64 * 0x517cc1b727220a95)))
  return h ||| 1

/-- Bit index for probe `p` in a Bloom filter with `numBits` bits. -/
@[inline] def bloomBitPos (numBits : Nat) (key : ByteArray) (probe : Nat) : Nat :=
  let h := bloomHash1 key + probe.toUInt64 * bloomHash2 key
  h.toNat % numBits

structure BloomFilter where
  bits      : ByteArray
  numHashes : Nat
  deriving Inhabited

def BloomFilter.empty (numBytes numHashes : Nat) : BloomFilter :=
  let sz := if numBytes == 0 then 8 else numBytes
  let k := if numHashes == 0 then 1 else numHashes
  ⟨Fast.zeroed sz sz, k⟩

/-- Sets bit `bitPos` in `bits` (no-op if out of bounds). -/
@[inline] def setBitAt (bits : ByteArray) (bitPos : Nat) : ByteArray :=
  let byteIdx := bitPos / 8
  let mask : UInt8 := (1 : UInt8) <<< (bitPos % 8).toUInt8
  if byteIdx < bits.size then
    bits.set! byteIdx (bits[byteIdx]! ||| mask)
  else
    bits

/-- Tests bit `bitPos` in `bits` (`false` if out of bounds). -/
@[inline] def testBitAt (bits : ByteArray) (bitPos : Nat) : Bool :=
  let byteIdx := bitPos / 8
  let mask : UInt8 := (1 : UInt8) <<< (bitPos % 8).toUInt8
  if byteIdx < bits.size then
    (bits[byteIdx]! &&& mask) != 0
  else
    false

/-- Inserts `key` into the Bloom filter by setting all `numHashes` probe bits. -/
def BloomFilter.insert (bf : BloomFilter) (key : ByteArray) : BloomFilter := Id.run do
  if bf.bits.size == 0 then return bf
  let numBits := bf.bits.size * 8
  let mut bits := bf.bits
  for p in [0:bf.numHashes] do
    bits := setBitAt bits (bloomBitPos numBits key p)
  return { bf with bits := bits }

/-- Queries whether `key` may be present in the Bloom filter.
Guaranteed zero false negatives: after `bf.insert key`, `mayContain key == true`. -/
def BloomFilter.mayContain (bf : BloomFilter) (key : ByteArray) : Bool := Id.run do
  if bf.bits.size == 0 then return false
  let numBits := bf.bits.size * 8
  for p in [0:bf.numHashes] do
    if !testBitAt bf.bits (bloomBitPos numBits key p) then
      return false
  return true

-- ------------------------------------------------------------------ LSM Entries & Sorted Merge

structure LsmEntry where
  key     : ByteArray
  seq     : UInt64
  deleted : Bool
  val     : ByteArray
  deriving Inhabited

/-- Resolves a key collision between two entries: strictly higher `seq` wins; on tie, `newer` wins. -/
@[inline] def pickWinner (newer older : LsmEntry) : LsmEntry :=
  if newer.seq >= older.seq then newer else older

/-- Inserts or updates one entry into a strictly key-sorted array, keeping strict key order.
If `e.key` already exists, keeps `pickWinner e existing`. -/
def upsertSorted (entries : Array LsmEntry) (e : LsmEntry) : Array LsmEntry := Id.run do
  let n := entries.size
  let mut out : Array LsmEntry := Array.emptyWithCapacity (n + 1)
  let mut placed := false
  for i in [0:n] do
    let cur := entries[i]!
    if placed then
      out := out.push cur
    else
      let c := bytesCmp e.key cur.key
      if c == 0 then
        out := out.push e
        out := out.push cur
        placed := true
      else if c == 1 then
        out := out.push (pickWinner e cur)
        placed := true
      else
        out := out.push cur
  if !placed then
    out := out.push e
  return out

/-- Binary search for `key` in a strictly key-sorted `Array LsmEntry`. -/
def binarySearchEntries (entries : Array LsmEntry) (key : ByteArray) : Option LsmEntry := Id.run do
  let n := entries.size
  if n == 0 then return none
  let mut lo : Nat := 0
  let mut hi : Nat := n
  for _ in [0:n + 1] do
    if lo >= hi then break
    let mid := lo + (hi - lo) / 2
    let e := entries[mid]!
    let c := bytesCmp key e.key
    if c == 1 then
      return some e
    else if c == 0 then
      hi := mid
    else
      lo := mid + 1
  return none

/-- Two-pointer sorted merge of `newer` over `older` (both strictly sorted by `key`).
When both contain the same key, `pickWinner` keeps the newest version (or tombstone).
When `dropTombstones == true`, tombstones are omitted from the output (bottom-level compaction). -/
def mergeSorted (newer older : Array LsmEntry) (dropTombstones : Bool) : Array LsmEntry := Id.run do
  let n1 := newer.size
  let n2 := older.size
  let mut out : Array LsmEntry := Array.emptyWithCapacity (n1 + n2)
  let mut i : Nat := 0
  let mut j : Nat := 0
  for _ in [0:n1 + n2] do
    if i >= n1 && j >= n2 then
      break
    else if i >= n1 then
      let e := older[j]!
      if !(dropTombstones && e.deleted) then
        out := out.push e
      j := j + 1
    else if j >= n2 then
      let e := newer[i]!
      if !(dropTombstones && e.deleted) then
        out := out.push e
      i := i + 1
    else
      let a := newer[i]!
      let b := older[j]!
      let c := bytesCmp a.key b.key
      if c == 0 then
        if !(dropTombstones && a.deleted) then
          out := out.push a
        i := i + 1
      else if c == 2 then
        if !(dropTombstones && b.deleted) then
          out := out.push b
        j := j + 1
      else
        let w := pickWinner a b
        if !(dropTombstones && w.deleted) then
          out := out.push w
        i := i + 1
        j := j + 1
  return out

-- ------------------------------------------------------------------ MemTable & SSTable

structure MemTable where
  entries : Array LsmEntry
  deriving Inhabited

def MemTable.empty : MemTable := ⟨#[]⟩

def MemTable.put (m : MemTable) (key val : ByteArray) (seq : UInt64) : MemTable :=
  ⟨upsertSorted m.entries ⟨key, seq, false, val⟩⟩

def MemTable.delete (m : MemTable) (key : ByteArray) (seq : UInt64) : MemTable :=
  ⟨upsertSorted m.entries ⟨key, seq, true, ByteArray.empty⟩⟩

def MemTable.find (m : MemTable) (key : ByteArray) : Option LsmEntry :=
  binarySearchEntries m.entries key

structure SsTable where
  id      : UInt64
  level   : Nat
  minKey  : ByteArray
  maxKey  : ByteArray
  minSeq  : UInt64
  maxSeq  : UInt64
  bloom   : BloomFilter
  entries : Array LsmEntry
  deriving Inhabited

/-- Builds an immutable sorted SSTable (with Bloom filter & key/seq bounds) from sorted entries. -/
def SsTable.fromSorted (id : UInt64) (level : Nat) (entries : Array LsmEntry) : SsTable := Id.run do
  let bloomBytes := if entries.size * 2 < 16 then 16 else entries.size * 2
  let mut bf := BloomFilter.empty bloomBytes 4
  let mut minSeq : UInt64 := if entries.size > 0 then entries[0]!.seq else 0
  let mut maxSeq : UInt64 := minSeq
  for i in [0:entries.size] do
    let e := entries[i]!
    bf := bf.insert e.key
    if e.seq < minSeq then minSeq := e.seq
    if e.seq > maxSeq then maxSeq := e.seq
  let minK := if entries.size > 0 then entries[0]!.key else ByteArray.empty
  let maxK := if entries.size > 0 then entries[entries.size - 1]!.key else ByteArray.empty
  return ⟨id, level, minK, maxK, minSeq, maxSeq, bf, entries⟩

/-- Point lookup in an SSTable using range bounds + Bloom filter + binary search. -/
def SsTable.find (sst : SsTable) (key : ByteArray) : Option LsmEntry :=
  if sst.entries.size == 0 then none
  else if bytesLt key sst.minKey || bytesLt sst.maxKey key then none
  else if !sst.bloom.mayContain key then none
  else binarySearchEntries sst.entries key

/-- Encodes an SSTable to CRC-32C-verified on-disk bytes (`"LSMI"` + metadata + bloom + entries + CRC). -/
def SsTable.encode (sst : SsTable) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (64 + sst.bloom.bits.size + sst.entries.size * 64)
  b := Fast.push32 b sstMagic.toUInt64
  b := b.push sstVersion
  b := b.push 0 |>.push 0 |>.push 0
  b := Fast.push64 b sst.id
  b := Fast.push32 b sst.level.toUInt64
  b := Fast.push64 b sst.minSeq
  b := Fast.push64 b sst.maxSeq
  b := Fast.push32 b sst.bloom.numHashes.toUInt64
  b := Fast.push32 b sst.bloom.bits.size.toUInt64
  b := b ++ sst.bloom.bits
  b := Fast.push32 b sst.entries.size.toUInt64
  for i in [0:sst.entries.size] do
    let e := sst.entries[i]!
    b := Fast.push32 b e.key.size.toUInt64
    b := b ++ e.key
    b := Fast.push64 b e.seq
    b := b.push (if e.deleted then 1 else 0)
    b := Fast.push32 b e.val.size.toUInt64
    b := b ++ e.val
  let crc := Crc32c.hash b
  b := Fast.push32 b crc.toUInt64
  return b

/-- Decodes and verifies a CRC-32C-protected on-disk SSTable. -/
def SsTable.decode (raw : ByteArray) : Option SsTable := Id.run do
  if raw.size < 48 then return none
  if Fast.le32 raw 0 != sstMagic.toUInt64 then return none
  if raw[4]! != sstVersion then return none
  let bodyEnd := raw.size - 4
  let wantCrc := Fast.le32 raw bodyEnd
  if wantCrc != (Crc32c.hashSlice raw 0 bodyEnd).toUInt64 then return none
  let id := Fast.le64 raw 8
  let level := (Fast.le32 raw 16).toNat
  let minSeq := Fast.le64 raw 20
  let maxSeq := Fast.le64 raw 28
  let numHashes := (Fast.le32 raw 36).toNat
  let bloomLen := (Fast.le32 raw 40).toNat
  if 44 + bloomLen + 4 > bodyEnd then return none
  let bloomBits := raw.extract 44 (44 + bloomLen)
  let mut off := 44 + bloomLen
  let count := (Fast.le32 raw off).toNat
  off := off + 4
  let mut entries : Array LsmEntry := Array.emptyWithCapacity count
  for _ in [0:count] do
    if off + 4 > bodyEnd then return none
    let kLen := (Fast.le32 raw off).toNat
    off := off + 4
    if off + kLen + 13 > bodyEnd then return none
    let key := raw.extract off (off + kLen)
    off := off + kLen
    let seq := Fast.le64 raw off
    off := off + 8
    let del := raw[off]! != 0
    off := off + 1
    let vLen := (Fast.le32 raw off).toNat
    off := off + 4
    if off + vLen > bodyEnd then return none
    let val := raw.extract off (off + vLen)
    off := off + vLen
    entries := entries.push ⟨key, seq, del, val⟩
  if off != bodyEnd then return none
  let minK := if entries.size > 0 then entries[0]!.key else ByteArray.empty
  let maxK := if entries.size > 0 then entries[entries.size - 1]!.key else ByteArray.empty
  return some ⟨id, level, minK, maxK, minSeq, maxSeq, ⟨bloomBits, numHashes⟩, entries⟩

-- ------------------------------------------------------------------ LSM Tree State

structure LsmState where
  mem          : MemTable
  /-- Immutable L0 SSTables, newest first (`l0[0]` is most recent flush). -/
  l0           : Array SsTable
  /-- Compacted base L1 SSTable (empty entries if none yet). -/
  l1           : SsTable
  nextSeq      : UInt64
  nextTableId  : UInt64
  memLimit     : Nat
  l0Limit      : Nat
  hasWatermark : Bool
  watermark    : UInt64
  deriving Inhabited

def LsmState.empty (memLimit l0Limit : Nat) : LsmState :=
  let ml := if memLimit == 0 then 64 else memLimit
  let ll := if l0Limit == 0 then 4 else l0Limit
  ⟨MemTable.empty, #[], SsTable.fromSorted 0 1 #[], 1, 1, ml, ll, false, 0⟩

/-- Writes a key/value put into the active memtable at the next monotonic sequence number. -/
def LsmState.put (st : LsmState) (key val : ByteArray) : LsmState :=
  { st with
    mem := st.mem.put key val st.nextSeq,
    nextSeq := st.nextSeq + 1
  }

/-- Writes a deletion tombstone into the active memtable at the next monotonic sequence number. -/
def LsmState.delete (st : LsmState) (key : ByteArray) : LsmState :=
  { st with
    mem := st.mem.delete key st.nextSeq,
    nextSeq := st.nextSeq + 1
  }

/-- Prepends `sst` to the front of `l0` (keeping newest-first order). -/
def prependSsTable (sst : SsTable) (l0 : Array SsTable) : Array SsTable := Id.run do
  let mut out : Array SsTable := Array.emptyWithCapacity (l0.size + 1)
  out := out.push sst
  for i in [0:l0.size] do
    out := out.push l0[i]!
  return out

/-- Flushes the active memtable to a new immutable L0 SSTable (prepended newest-first). -/
def LsmState.flushMem (st : LsmState) : LsmState :=
  if st.mem.entries.size == 0 then st
  else
    let sst := SsTable.fromSorted st.nextTableId 0 st.mem.entries
    let newL0 := prependSsTable sst st.l0
    { st with
      mem := MemTable.empty,
      l0 := newL0,
      nextTableId := st.nextTableId + 1
    }

/-- Compacts all L0 SSTables and L1 into a single sorted L1 SSTable, dropping tombstones. -/
def LsmState.compact (st : LsmState) : LsmState := Id.run do
  if st.l0.size == 0 then return st
  -- Merge L0 tables from newest (`0`) to oldest (`l0.size - 1`), preserving tombstones until L1 merge
  let mut acc := st.l0[0]!.entries
  for i in [1:st.l0.size] do
    acc := mergeSorted acc st.l0[i]!.entries false
  -- Bottom-level merge against L1 drops tombstones
  let merged := mergeSorted acc st.l1.entries true
  let newL1 := SsTable.fromSorted st.nextTableId 1 merged
  return { st with
    l0 := #[],
    l1 := newL1,
    nextTableId := st.nextTableId + 1
  }

/-- Atomically advances the checkpoint watermark (monotonically), auto-flushing and auto-compacting
when memtable / L0 thresholds are reached. -/
def LsmState.commitCheckpoint (st0 : LsmState) (cpSeq : UInt64) : LsmState :=
  let newWm := if !st0.hasWatermark || cpSeq > st0.watermark then cpSeq else st0.watermark
  let st1 := { st0 with hasWatermark := true, watermark := newWm }
  let st2 := if st1.mem.entries.size >= st1.memLimit then st1.flushMem else st1
  if st2.l0.size >= st2.l0Limit then st2.compact else st2

/-- Looks up the newest `LsmEntry` (live or tombstone) for `key` across `mem`, `l0` (newest-first),
and `l1`. -/
def LsmState.getEntry (st : LsmState) (key : ByteArray) : Option LsmEntry := Id.run do
  match st.mem.find key with
  | some e => return some e
  | none => pure ()
  for i in [0:st.l0.size] do
    match st.l0[i]!.find key with
    | some e => return some e
    | none => pure ()
  return st.l1.find key

/-- Point lookup returning `some val` iff the newest entry for `key` is live (not tombstoned). -/
def LsmState.get (st : LsmState) (key : ByteArray) : Option ByteArray :=
  match st.getEntry key with
  | some e => if e.deleted then none else some e.val
  | none => none

/-- Produces the complete deduplicated, tombstone-free sorted view across `mem`, `l0`, and `l1`. -/
def LsmState.mergedLiveEntries (st : LsmState) : Array LsmEntry := Id.run do
  let mut acc := st.mem.entries
  for i in [0:st.l0.size] do
    acc := mergeSorted acc st.l0[i]!.entries false
  return mergeSorted acc st.l1.entries true

/-- Prefix & cursor range scan over live entries in strict sorted key order.
Returns `(items, nextCursor)` where `items.size <= limit` and every item has key starting with
`prefixBytes` and (if `cursor = some c`) strictly greater than `c`. -/
def LsmState.scanPrefix (st : LsmState) (prefixBytes : ByteArray)
    (cursor : Option ByteArray) (limit : Nat) : Array LsmEntry × Option ByteArray := Id.run do
  if limit == 0 then return (#[], none)
  let live := st.mergedLiveEntries
  let mut items : Array LsmEntry := #[]
  let mut hasMore := false
  for i in [0:live.size] do
    let e := live[i]!
    if bytesHasPrefix e.key prefixBytes then
      let afterCursor := match cursor with
        | none => true
        | some c => bytesLt c e.key
      if afterCursor then
        if items.size < limit then
          items := items.push e
        else
          hasMore := true
          break
  let nextCur := if hasMore && items.size > 0 then some items[items.size - 1]!.key else none
  return (items, nextCur)

-- ------------------------------------------------------------------ StateService Secondary Keys & Codecs

def ownerPrefix (owner : ByteArray) (typeFilter : Option ByteArray) : ByteArray :=
  let b := (ByteArray.emptyWithCapacity 64).push tableOwner ++ owner
  match typeFilter with
  | none => b
  | some ty => (b ++ ty).push 0

def ownerKey (owner typeTag objectId : ByteArray) : ByteArray :=
  (((ByteArray.emptyWithCapacity (34 + typeTag.size + 32)).push tableOwner ++ owner) ++ typeTag).push 0 ++ objectId

def typePrefix (typeTag : ByteArray) : ByteArray :=
  ((ByteArray.emptyWithCapacity (2 + typeTag.size)).push tableType ++ typeTag).push 0

def typeKey (typeTag objectId : ByteArray) : ByteArray :=
  typePrefix typeTag ++ objectId

def balancePrefix (owner : ByteArray) : ByteArray :=
  (ByteArray.emptyWithCapacity 33).push tableBalance ++ owner

def balanceKey (owner coinType : ByteArray) : ByteArray :=
  balancePrefix owner ++ coinType

def dynFieldPrefix (parentId : ByteArray) : ByteArray :=
  (ByteArray.emptyWithCapacity 33).push tableDynField ++ parentId

def dynFieldKey (parentId fieldId : ByteArray) : ByteArray :=
  dynFieldPrefix parentId ++ fieldId

/-- Encodes owner-table value: `version(8) || hasCoin(1) || balance(8) || digest(32)` (49 bytes). -/
def encodeOwnerVal (version : UInt64) (coinBalance : Option UInt64) (digest : ByteArray) : ByteArray :=
  let b := Fast.push64 (ByteArray.emptyWithCapacity 49) version
  let b := match coinBalance with
    | none => Fast.push64 (b.push 0) 0
    | some bal => Fast.push64 (b.push 1) bal
  b ++ (if digest.size == 32 then digest else zero32)

/-- Encodes balance-table value: `totalBalance(8) || coinCount(8)` (16 bytes). -/
def encodeBalanceVal (totalBalance coinCount : UInt64) : ByteArray :=
  Fast.push64 (Fast.push64 (ByteArray.emptyWithCapacity 16) totalBalance) coinCount

/-- Encodes type-table value: `version(8) || owner(32)` (40 bytes). -/
def encodeTypeVal (version : UInt64) (owner : ByteArray) : ByteArray :=
  Fast.push64 (ByteArray.emptyWithCapacity 40) version ++ (if owner.size == 32 then owner else zero32)

/-- Encodes dynamic-field value: `version(8) || nameLen(4) || name || typeLen(4) || fieldType`. -/
def encodeDynFieldVal (version : UInt64) (nameBytes fieldType : ByteArray) : ByteArray :=
  let b := Fast.push64 (ByteArray.emptyWithCapacity (16 + nameBytes.size + fieldType.size)) version
  let b := Fast.push32 b nameBytes.size.toUInt64
  let b := b ++ nameBytes
  let b := Fast.push32 b fieldType.size.toUInt64
  b ++ fieldType

-- ------------------------------------------------------------------ StateService Index Updaters

/-- Indexes a live owned object across owner, type, and (when `coinBalance = some bal`) coin-balance tables. -/
def LsmState.indexOwnedObject (st0 : LsmState) (owner objectId typeTag : ByteArray)
    (version : UInt64) (coinBalance : Option UInt64) (digest : ByteArray) : LsmState :=
  let oKey := ownerKey owner typeTag objectId
  let tKey := typeKey typeTag objectId
  -- If object already indexed under this owner+type with an older coin balance, adjust delta cleanly
  let prevCoin : Option UInt64 := match st0.get oKey with
    | some raw =>
      if raw.size >= 17 && raw[8]! != 0 then some (Fast.le64 raw 9) else none
    | none => none
  let st1 := st0.put oKey (encodeOwnerVal version coinBalance digest)
  let st2 := st1.put tKey (encodeTypeVal version owner)
  match coinBalance with
  | none => st2
  | some newBal =>
    let bKey := balanceKey owner typeTag
    let (curBal, curCnt) := match st2.get bKey with
      | some raw =>
        if raw.size >= 16 then (Fast.le64 raw 0, Fast.le64 raw 8) else (0, 0)
      | none => (0, 0)
    let (nextBal, nextCnt) := match prevCoin with
      | some oldBal => (curBal - oldBal + newBal, curCnt)
      | none => (curBal + newBal, curCnt + 1)
    st2.put bKey (encodeBalanceVal nextBal nextCnt)

/-- Removes an owned object (tombstones in owner & type tables, decrements coin balance & count). -/
def LsmState.removeOwnedObject (st0 : LsmState) (owner objectId typeTag : ByteArray) : LsmState :=
  let oKey := ownerKey owner typeTag objectId
  let tKey := typeKey typeTag objectId
  let prevCoin : Option UInt64 := match st0.get oKey with
    | some raw =>
      if raw.size >= 17 && raw[8]! != 0 then some (Fast.le64 raw 9) else none
    | none => none
  let st1 := (st0.delete oKey).delete tKey
  match prevCoin with
  | none => st1
  | some oldBal =>
    let bKey := balanceKey owner typeTag
    match st1.get bKey with
    | none => st1
    | some raw =>
      if raw.size < 16 then st1
      else
        let curBal := Fast.le64 raw 0
        let curCnt := Fast.le64 raw 8
        if curCnt <= 1 || curBal <= oldBal then
          st1.delete bKey
        else
          st1.put bKey (encodeBalanceVal (curBal - oldBal) (curCnt - 1))

/-- Indexes a dynamic field belonging to `parentId`. -/
def LsmState.indexDynamicField (st : LsmState) (parentId fieldId nameBytes fieldType : ByteArray)
    (version : UInt64) : LsmState :=
  st.put (dynFieldKey parentId fieldId) (encodeDynFieldVal version nameBytes fieldType)

/-- Removes a dynamic field belonging to `parentId`. -/
def LsmState.removeDynamicField (st : LsmState) (parentId fieldId : ByteArray) : LsmState :=
  st.delete (dynFieldKey parentId fieldId)

-- ------------------------------------------------------------------ StateService Query API

structure OwnedObjectRow where
  owner       : ByteArray
  typeTag     : ByteArray
  objectId    : ByteArray
  version     : UInt64
  coinBalance : Option UInt64
  digest      : ByteArray
  deriving Inhabited

structure OwnerQueryPage where
  items      : Array OwnedObjectRow
  nextCursor : Option ByteArray
  deriving Inhabited

/-- Sui `StateService.ListOwnedObjects`: lists objects owned by `owner` (optionally filtered by
`typeFilter`), paginated by `cursor` and `limit`. -/
def objectsByOwner (st : LsmState) (owner : ByteArray) (typeFilter : Option ByteArray)
    (cursor : Option ByteArray) (limit : Nat) : OwnerQueryPage := Id.run do
  let pfx := ownerPrefix owner typeFilter
  let (rawRows, nextCur) := st.scanPrefix pfx cursor limit
  let mut items : Array OwnedObjectRow := Array.emptyWithCapacity rawRows.size
  for i in [0:rawRows.size] do
    let e := rawRows[i]!
    if e.key.size >= 66 && e.val.size >= 49 then
      let idStart := e.key.size - 32
      let tyEnd := idStart - 1
      let tyTag := e.key.extract 33 tyEnd
      let objId := e.key.extract idStart e.key.size
      let ver := Fast.le64 e.val 0
      let coinBal := if e.val[8]! != 0 then some (Fast.le64 e.val 9) else none
      let dig := e.val.extract 17 49
      items := items.push ⟨owner, tyTag, objId, ver, coinBal, dig⟩
  return ⟨items, nextCur⟩

structure TypeObjectRow where
  typeTag  : ByteArray
  objectId : ByteArray
  version  : UInt64
  owner    : ByteArray
  deriving Inhabited

structure TypeQueryPage where
  items      : Array TypeObjectRow
  nextCursor : Option ByteArray
  deriving Inhabited

/-- Sui `StateService` type secondary index scan (`objectsByType`). -/
def objectsByType (st : LsmState) (typeTag : ByteArray)
    (cursor : Option ByteArray) (limit : Nat) : TypeQueryPage := Id.run do
  let pfx := typePrefix typeTag
  let (rawRows, nextCur) := st.scanPrefix pfx cursor limit
  let mut items : Array TypeObjectRow := Array.emptyWithCapacity rawRows.size
  for i in [0:rawRows.size] do
    let e := rawRows[i]!
    if e.key.size >= pfx.size + 32 && e.val.size >= 40 then
      let objId := e.key.extract pfx.size (pfx.size + 32)
      let ver := Fast.le64 e.val 0
      let owner := e.val.extract 8 40
      items := items.push ⟨typeTag, objId, ver, owner⟩
  return ⟨items, nextCur⟩

structure CoinBalance where
  coinType     : ByteArray
  totalBalance : UInt64
  coinCount    : UInt64
  deriving Inhabited

/-- Sui `StateService.ListBalances`: returns `(coinType, totalBalance, coinCount)` for every coin
type held by `owner`. -/
def coinBalances (st : LsmState) (owner : ByteArray) : Array CoinBalance := Id.run do
  let pfx := balancePrefix owner
  let live := st.mergedLiveEntries
  let mut out : Array CoinBalance := #[]
  for i in [0:live.size] do
    let e := live[i]!
    if bytesHasPrefix e.key pfx && e.val.size >= 16 then
      let coinType := e.key.extract pfx.size e.key.size
      let bal := Fast.le64 e.val 0
      let cnt := Fast.le64 e.val 8
      out := out.push ⟨coinType, bal, cnt⟩
  return out

structure DynamicFieldRow where
  parentId  : ByteArray
  fieldId   : ByteArray
  version   : UInt64
  nameBytes : ByteArray
  fieldType : ByteArray
  deriving Inhabited

structure DynamicFieldPage where
  items      : Array DynamicFieldRow
  nextCursor : Option ByteArray
  deriving Inhabited

/-- Sui `StateService.ListDynamicFields`: lists dynamic fields attached to `parentId`, paginated
by `cursor` and `limit`. -/
def dynamicFields (st : LsmState) (parentId : ByteArray)
    (cursor : Option ByteArray) (limit : Nat) : DynamicFieldPage := Id.run do
  let pfx := dynFieldPrefix parentId
  let (rawRows, nextCur) := st.scanPrefix pfx cursor limit
  let mut items : Array DynamicFieldRow := Array.emptyWithCapacity rawRows.size
  for i in [0:rawRows.size] do
    let e := rawRows[i]!
    if e.key.size >= 65 && e.val.size >= 16 then
      let fieldId := e.key.extract 33 65
      let ver := Fast.le64 e.val 0
      let nameLen := (Fast.le32 e.val 8).toNat
      if 12 + nameLen + 4 <= e.val.size then
        let nameBytes := e.val.extract 12 (12 + nameLen)
        let typeLen := (Fast.le32 e.val (12 + nameLen)).toNat
        if 16 + nameLen + typeLen <= e.val.size then
          let fieldType := e.val.extract (16 + nameLen) (16 + nameLen + typeLen)
          items := items.push ⟨parentId, fieldId, ver, nameBytes, fieldType⟩
  return ⟨items, nextCur⟩

end Sui.LsmIndex
