import Fast
import Crypto.Crc32c

/-!
# Multi-Dimensional Historical Transaction & Event Index

Pure-Lean 4 inverted history index modeled on `zui/src/history/dims.zig`,
`zui/src/history/seg.zig`, and `zui/src/history/root.zig`:

- **Indexed dimensions** (keys `[dimTag] ++ value`):
  - `bySender`        (`0x01 || sender(32)`)
  - `byInputObject`   (`0x02 || objectId(32)`)
  - `byChangedObject` (`0x03 || objectId(32)`)
  - `byMoveCall`      (`0x04 || pkg(32) [|| mod [|| 0x00 || fn]]`)
  - `byEventType`     (`0x06 || pkg(32) [|| mod [|| 0x00 || name]]`)
  - `byCheckpoint`    (`0x0B || checkpointSeq(u64 BE)`)
  - plus universe keys (`dimTxUniverse = 0x09`, `dimEventExtant = 0x08`) for unfiltered scans.
- **Sorted deduplicated posting segments (`HistSegment`, `HistIndex`)**:
  - Every posting list is strictly ascending and deduplicated (`insertSortedUnique`,
    `unionPostings`, `intersectPostings`).
  - Sealed immutable segments carry CRC-32C-framed binary serialization (`HistSegment.encode` /
    `HistSegment.decode`).
- **Compound queries & checkpoint-ordered pagination**:
  - `queryTxs` and `queryEvents` intersect all specified dimension posting lists across sealed
    and active segments, filter by checkpoint range, and paginate forward or backward with
    strict cursor and limit bounds.
-/

namespace Sui.HistoryIndex

-- ------------------------------------------------------------------ Dimension Tags & Key Builders

def histSegMagic   : UInt32 := 0x5349485A -- "ZHIS"
def histSegVersion : UInt8  := 1

def dimSender        : UInt8 := 1
def dimInputObject   : UInt8 := 2
def dimChangedObject : UInt8 := 3
def dimMoveCall      : UInt8 := 4
def dimEventType     : UInt8 := 6
def dimEventExtant   : UInt8 := 8
def dimTxUniverse    : UInt8 := 9
def dimCheckpoint    : UInt8 := 11

def pushBe64 (b : ByteArray) (v : UInt64) : ByteArray :=
  let b := (((b.push (v >>> 56).toUInt8).push (v >>> 48).toUInt8).push (v >>> 40).toUInt8).push (v >>> 32).toUInt8
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

def keySender (sender : ByteArray) : ByteArray :=
  (ByteArray.emptyWithCapacity (1 + sender.size)).push dimSender ++ sender

def keyInputObject (objId : ByteArray) : ByteArray :=
  (ByteArray.emptyWithCapacity (1 + objId.size)).push dimInputObject ++ objId

def keyChangedObject (objId : ByteArray) : ByteArray :=
  (ByteArray.emptyWithCapacity (1 + objId.size)).push dimChangedObject ++ objId

def keyMoveCallPkg (pkg : ByteArray) : ByteArray :=
  (ByteArray.emptyWithCapacity (1 + pkg.size)).push dimMoveCall ++ pkg

def keyMoveCallMod (pkg : ByteArray) (modName : String) : ByteArray :=
  keyMoveCallPkg pkg ++ modName.toUTF8

def keyMoveCallFn (pkg : ByteArray) (modName fnName : String) : ByteArray :=
  (keyMoveCallMod pkg modName).push 0 ++ fnName.toUTF8

def keyEventTypePkg (pkg : ByteArray) : ByteArray :=
  (ByteArray.emptyWithCapacity (1 + pkg.size)).push dimEventType ++ pkg

def keyEventTypeMod (pkg : ByteArray) (modName : String) : ByteArray :=
  keyEventTypePkg pkg ++ modName.toUTF8

def keyEventTypeName (pkg : ByteArray) (modName eventName : String) : ByteArray :=
  (keyEventTypeMod pkg modName).push 0 ++ eventName.toUTF8

def keyCheckpoint (cpSeq : UInt64) : ByteArray :=
  pushBe64 ((ByteArray.emptyWithCapacity 9).push dimCheckpoint) cpSeq

def keyTxUniverse : ByteArray :=
  ((ByteArray.emptyWithCapacity 2).push dimTxUniverse).push 0

def keyEventExtant : ByteArray :=
  ((ByteArray.emptyWithCapacity 2).push dimEventExtant).push 0

/-- Packed event position `(txSeq << 16) | (eventIdx & 0xFFFF)` (monotone in `(txSeq, eventIdx)`). -/
@[inline] def packEventId (txSeq : UInt64) (eventIdx : UInt32) : UInt64 :=
  (txSeq <<< 16) ||| (eventIdx.toUInt64 &&& 0xFFFF)

@[inline] def eventTxSeq (eventId : UInt64) : UInt64 := eventId >>> 16
@[inline] def eventIdxOf (eventId : UInt64) : UInt32 := (eventId &&& 0xFFFF).toUInt32

-- ------------------------------------------------------------------ Byte Key Comparison

/-- Lexicographical byte comparison: `0` = lt, `1` = eq, `2` = gt. -/
def keyCmp (a b : ByteArray) : UInt8 := Id.run do
  let n := if a.size < b.size then a.size else b.size
  for i in [0:n] do
    let x := a[i]!
    let y := b[i]!
    if x < y then return 0
    if x > y then return 2
  if a.size < b.size then return 0
  if a.size > b.size then return 2
  return 1

-- ------------------------------------------------------------------ Sorted Deduplicated Postings

/-- Inserts `x` into a strictly ascending `Array UInt64`, deduplicating if already present. -/
def insertSortedUnique (arr : Array UInt64) (x : UInt64) : Array UInt64 := Id.run do
  let n := arr.size
  let mut out : Array UInt64 := Array.emptyWithCapacity (n + 1)
  let mut placed := false
  for i in [0:n] do
    let v := arr[i]!
    if placed then
      out := out.push v
    else if x < v then
      out := out.push x
      out := out.push v
      placed := true
    else if x == v then
      out := out.push v
      placed := true
    else
      out := out.push v
  if !placed then
    out := out.push x
  return out

/-- Merges two strictly ascending posting lists into their deduplicated strictly ascending union. -/
def unionPostings (a b : Array UInt64) : Array UInt64 := Id.run do
  let n1 := a.size
  let n2 := b.size
  let mut out : Array UInt64 := Array.emptyWithCapacity (n1 + n2)
  let mut i : Nat := 0
  let mut j : Nat := 0
  for _ in [0:n1 + n2] do
    if i >= n1 && j >= n2 then
      break
    else if i >= n1 then
      out := out.push b[j]!
      j := j + 1
    else if j >= n2 then
      out := out.push a[i]!
      i := i + 1
    else
      let x := a[i]!
      let y := b[j]!
      if x < y then
        out := out.push x
        i := i + 1
      else if y < x then
        out := out.push y
        j := j + 1
      else
        out := out.push x
        i := i + 1
        j := j + 1
  return out

/-- Two-pointer intersection of two strictly ascending posting lists (strictly ascending, deduplicated). -/
def intersectPostings (a b : Array UInt64) : Array UInt64 := Id.run do
  let n1 := a.size
  let n2 := b.size
  let cap := if n1 < n2 then n1 else n2
  let mut out : Array UInt64 := Array.emptyWithCapacity cap
  let mut i : Nat := 0
  let mut j : Nat := 0
  for _ in [0:n1 + n2] do
    if i >= n1 || j >= n2 then
      break
    let x := a[i]!
    let y := b[j]!
    if x < y then
      i := i + 1
    else if y < x then
      j := j + 1
    else
      out := out.push x
      i := i + 1
      j := j + 1
  return out

-- ------------------------------------------------------------------ Pagination

structure PostingPage where
  items      : Array UInt64
  hasNext    : Bool
  nextCursor : Option UInt64
  deriving Inhabited

/-- Paginates a strictly ascending posting list `sortedAsc` with optional `cursor`, direction
`descending`, and hard item cap `limit`:
- Ascending (`descending = false`): returns up to `limit` items strictly `> cursor` in ascending order.
- Descending (`descending = true`): returns up to `limit` items strictly `< cursor` in descending order. -/
def paginatePostings (sortedAsc : Array UInt64) (cursor : Option UInt64)
    (descending : Bool) (limit : Nat) : PostingPage := Id.run do
  if limit == 0 || sortedAsc.size == 0 then
    return ⟨#[], false, none⟩
  let n := sortedAsc.size
  let mut items : Array UInt64 := Array.emptyWithCapacity (if limit < n then limit else n)
  let mut hasNext := false
  if !descending then
    for i in [0:n] do
      let v := sortedAsc[i]!
      let okCur := match cursor with
        | none => true
        | some c => c < v
      if okCur then
        if items.size < limit then
          items := items.push v
        else
          hasNext := true
          break
  else
    for k in [0:n] do
      let v := sortedAsc[n - 1 - k]!
      let okCur := match cursor with
        | none => true
        | some c => v < c
      if okCur then
        if items.size < limit then
          items := items.push v
        else
          hasNext := true
          break
  let nextCur := if hasNext && items.size > 0 then some items[items.size - 1]! else none
  return ⟨items, hasNext, nextCur⟩

-- ------------------------------------------------------------------ Posting Table Helpers

structure PostingEntry where
  dimKey   : ByteArray
  postings : Array UInt64
  deriving Inhabited

/-- Binary search for `dimKey` in a `keyCmp`-sorted `Array PostingEntry`. -/
def findPostingList (tbl : Array PostingEntry) (dimKey : ByteArray) : Array UInt64 := Id.run do
  let n := tbl.size
  if n == 0 then return #[]
  let mut lo : Nat := 0
  let mut hi : Nat := n
  for _ in [0:n + 1] do
    if lo >= hi then break
    let mid := lo + (hi - lo) / 2
    let e := tbl[mid]!
    let c := keyCmp dimKey e.dimKey
    if c == 1 then
      return e.postings
    else if c == 0 then
      hi := mid
    else
      lo := mid + 1
  return #[]

/-- Inserts `(dimKey, pos)` into a `keyCmp`-sorted `Array PostingEntry`, keeping postings
strictly ascending and deduplicated. -/
def addPosting (tbl : Array PostingEntry) (dimKey : ByteArray) (pos : UInt64) :
    Array PostingEntry := Id.run do
  let n := tbl.size
  let mut out : Array PostingEntry := Array.emptyWithCapacity (n + 1)
  let mut placed := false
  for i in [0:n] do
    let e := tbl[i]!
    if placed then
      out := out.push e
    else
      let c := keyCmp dimKey e.dimKey
      if c == 0 then
        out := out.push ⟨dimKey, #[pos]⟩
        out := out.push e
        placed := true
      else if c == 1 then
        out := out.push ⟨e.dimKey, insertSortedUnique e.postings pos⟩
        placed := true
      else
        out := out.push e
  if !placed then
    out := out.push ⟨dimKey, #[pos]⟩
  return out

-- ------------------------------------------------------------------ Records & Segments

structure MoveCallRef where
  pkg     : ByteArray
  modName : String
  fnName  : String
  deriving Inhabited

structure EventRecord where
  eventIdx  : UInt32
  pkg       : ByteArray
  modName   : String
  eventName : String
  payload   : ByteArray
  deriving Inhabited

structure TxRecord where
  txSeq          : UInt64
  checkpointSeq  : UInt64
  digest         : ByteArray
  sender         : ByteArray
  inputObjects   : Array ByteArray
  changedObjects : Array ByteArray
  moveCalls      : Array MoveCallRef
  events         : Array EventRecord
  deriving Inhabited

structure TxMeta where
  txSeq         : UInt64
  checkpointSeq : UInt64
  digest        : ByteArray
  sender        : ByteArray
  eventCount    : UInt32
  deriving Inhabited

structure EventMeta where
  eventId       : UInt64
  txSeq         : UInt64
  checkpointSeq : UInt64
  eventIdx      : UInt32
  sender        : ByteArray
  pkg           : ByteArray
  modName       : String
  eventName     : String
  payload       : ByteArray
  deriving Inhabited

structure HistSegment where
  segmentId     : UInt64
  sealed        : Bool
  hasRange      : Bool
  firstCp       : UInt64
  lastCp        : UInt64
  firstTxSeq    : UInt64
  lastTxSeq     : UInt64
  txPostings    : Array PostingEntry
  eventPostings : Array PostingEntry
  txMetas       : Array TxMeta
  eventMetas    : Array EventMeta
  deriving Inhabited

def HistSegment.empty (segmentId : UInt64) : HistSegment :=
  ⟨segmentId, false, false, 0, 0, 0, 0, #[], #[], #[], #[]⟩

def HistSegment.seal (seg : HistSegment) : HistSegment :=
  { seg with sealed := true }

def upsertTxMeta (arr : Array TxMeta) (m : TxMeta) : Array TxMeta := Id.run do
  let n := arr.size
  let mut out : Array TxMeta := Array.emptyWithCapacity (n + 1)
  let mut placed := false
  for i in [0:n] do
    let cur := arr[i]!
    if placed then
      out := out.push cur
    else if m.txSeq < cur.txSeq then
      out := out.push m
      out := out.push cur
      placed := true
    else if m.txSeq == cur.txSeq then
      out := out.push m
      placed := true
    else
      out := out.push cur
  if !placed then
    out := out.push m
  return out

def upsertEventMeta (arr : Array EventMeta) (m : EventMeta) : Array EventMeta := Id.run do
  let n := arr.size
  let mut out : Array EventMeta := Array.emptyWithCapacity (n + 1)
  let mut placed := false
  for i in [0:n] do
    let cur := arr[i]!
    if placed then
      out := out.push cur
    else if m.eventId < cur.eventId then
      out := out.push m
      out := out.push cur
      placed := true
    else if m.eventId == cur.eventId then
      out := out.push m
      placed := true
    else
      out := out.push cur
  if !placed then
    out := out.push m
  return out

def findTxMetaInSeg (seg : HistSegment) (txSeq : UInt64) : Option TxMeta := Id.run do
  let n := seg.txMetas.size
  if n == 0 then return none
  let mut lo : Nat := 0
  let mut hi : Nat := n
  for _ in [0:n + 1] do
    if lo >= hi then break
    let mid := lo + (hi - lo) / 2
    let m := seg.txMetas[mid]!
    if m.txSeq == txSeq then return some m
    else if txSeq < m.txSeq then hi := mid
    else lo := mid + 1
  return none

def findEventMetaInSeg (seg : HistSegment) (eventId : UInt64) : Option EventMeta := Id.run do
  let n := seg.eventMetas.size
  if n == 0 then return none
  let mut lo : Nat := 0
  let mut hi : Nat := n
  for _ in [0:n + 1] do
    if lo >= hi then break
    let mid := lo + (hi - lo) / 2
    let m := seg.eventMetas[mid]!
    if m.eventId == eventId then return some m
    else if eventId < m.eventId then hi := mid
    else lo := mid + 1
  return none

/-- Indexes one transaction and all of its events across all 6 dimensions in `seg`. -/
def HistSegment.indexTx (seg : HistSegment) (tx : TxRecord) : HistSegment := Id.run do
  if seg.sealed then return seg
  let mut txP := seg.txPostings
  let mut evP := seg.eventPostings
  let mut evM := seg.eventMetas

  -- Transaction-space dimensions
  txP := addPosting txP keyTxUniverse tx.txSeq
  txP := addPosting txP (keySender tx.sender) tx.txSeq
  txP := addPosting txP (keyCheckpoint tx.checkpointSeq) tx.txSeq

  for i in [0:tx.inputObjects.size] do
    txP := addPosting txP (keyInputObject tx.inputObjects[i]!) tx.txSeq

  for i in [0:tx.changedObjects.size] do
    txP := addPosting txP (keyChangedObject tx.changedObjects[i]!) tx.txSeq

  for i in [0:tx.moveCalls.size] do
    let mc := tx.moveCalls[i]!
    txP := addPosting txP (keyMoveCallPkg mc.pkg) tx.txSeq
    txP := addPosting txP (keyMoveCallMod mc.pkg mc.modName) tx.txSeq
    txP := addPosting txP (keyMoveCallFn mc.pkg mc.modName mc.fnName) tx.txSeq

  -- Event-space dimensions (and event-type forwarding into tx-space, matching `dims.zig`)
  for i in [0:tx.events.size] do
    let ev := tx.events[i]!
    let eid := packEventId tx.txSeq ev.eventIdx
    txP := addPosting txP (keyEventTypePkg ev.pkg) tx.txSeq
    txP := addPosting txP (keyEventTypeMod ev.pkg ev.modName) tx.txSeq
    txP := addPosting txP (keyEventTypeName ev.pkg ev.modName ev.eventName) tx.txSeq

    evP := addPosting evP keyEventExtant eid
    evP := addPosting evP (keySender tx.sender) eid
    evP := addPosting evP (keyCheckpoint tx.checkpointSeq) eid
    evP := addPosting evP (keyEventTypePkg ev.pkg) eid
    evP := addPosting evP (keyEventTypeMod ev.pkg ev.modName) eid
    evP := addPosting evP (keyEventTypeName ev.pkg ev.modName ev.eventName) eid
    evM := upsertEventMeta evM ⟨eid, tx.txSeq, tx.checkpointSeq, ev.eventIdx,
      tx.sender, ev.pkg, ev.modName, ev.eventName, ev.payload⟩

  let txM := upsertTxMeta seg.txMetas ⟨tx.txSeq, tx.checkpointSeq, tx.digest, tx.sender, tx.events.size.toUInt32⟩
  let firstCp := if !seg.hasRange || tx.checkpointSeq < seg.firstCp then tx.checkpointSeq else seg.firstCp
  let lastCp := if !seg.hasRange || tx.checkpointSeq > seg.lastCp then tx.checkpointSeq else seg.lastCp
  let firstTx := if !seg.hasRange || tx.txSeq < seg.firstTxSeq then tx.txSeq else seg.firstTxSeq
  let lastTx := if !seg.hasRange || tx.txSeq > seg.lastTxSeq then tx.txSeq else seg.lastTxSeq
  return { seg with
    hasRange := true,
    firstCp := firstCp,
    lastCp := lastCp,
    firstTxSeq := firstTx,
    lastTxSeq := lastTx,
    txPostings := txP,
    eventPostings := evP,
    txMetas := txM,
    eventMetas := evM
  }

-- ------------------------------------------------------------------ Segment Binary Codec (CRC-32C)

def encodePostingTable (b0 : ByteArray) (tbl : Array PostingEntry) : ByteArray := Id.run do
  let mut b := Fast.push32 b0 tbl.size.toUInt64
  for i in [0:tbl.size] do
    let e := tbl[i]!
    b := Fast.push32 b e.dimKey.size.toUInt64
    b := b ++ e.dimKey
    b := Fast.push32 b e.postings.size.toUInt64
    for j in [0:e.postings.size] do
      b := Fast.push64 b e.postings[j]!
  return b

def decodePostingTable (raw : ByteArray) (off0 bodyEnd : Nat) : Option (Array PostingEntry × Nat) := Id.run do
  if off0 + 4 > bodyEnd then return none
  let count := (Fast.le32 raw off0).toNat
  let mut off := off0 + 4
  let mut out : Array PostingEntry := Array.emptyWithCapacity count
  for _ in [0:count] do
    if off + 4 > bodyEnd then return none
    let kLen := (Fast.le32 raw off).toNat
    off := off + 4
    if off + kLen + 4 > bodyEnd then return none
    let dk := raw.extract off (off + kLen)
    off := off + kLen
    let pCount := (Fast.le32 raw off).toNat
    off := off + 4
    if off + pCount * 8 > bodyEnd then return none
    let mut ps : Array UInt64 := Array.emptyWithCapacity pCount
    for _ in [0:pCount] do
      ps := ps.push (Fast.le64 raw off)
      off := off + 8
    out := out.push ⟨dk, ps⟩
  return some (out, off)

/-- Serializes a `HistSegment`'s posting index and metadata with `"ZHIS"` magic and CRC-32C. -/
def HistSegment.encode (seg : HistSegment) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 256
  b := Fast.push32 b histSegMagic.toUInt64
  b := b.push histSegVersion
  b := b.push (if seg.sealed then 1 else 0)
  b := b.push (if seg.hasRange then 1 else 0)
  b := b.push 0
  b := Fast.push64 b seg.segmentId
  b := Fast.push64 b seg.firstCp
  b := Fast.push64 b seg.lastCp
  b := Fast.push64 b seg.firstTxSeq
  b := Fast.push64 b seg.lastTxSeq
  b := encodePostingTable b seg.txPostings
  b := encodePostingTable b seg.eventPostings
  b := Fast.push32 b seg.txMetas.size.toUInt64
  for i in [0:seg.txMetas.size] do
    let m := seg.txMetas[i]!
    b := Fast.push64 b m.txSeq
    b := Fast.push64 b m.checkpointSeq
    b := Fast.push32 b m.digest.size.toUInt64
    b := b ++ m.digest
    b := Fast.push32 b m.sender.size.toUInt64
    b := b ++ m.sender
    b := Fast.push32 b m.eventCount.toUInt64
  let crc := Crc32c.hash b
  b := Fast.push32 b crc.toUInt64
  return b

/-- Decodes and CRC-32C-verifies a serialized `HistSegment`. -/
def HistSegment.decode (raw : ByteArray) : Option HistSegment := Id.run do
  if raw.size < 52 then return none
  if Fast.le32 raw 0 != histSegMagic.toUInt64 then return none
  if raw[4]! != histSegVersion then return none
  let bodyEnd := raw.size - 4
  if Fast.le32 raw bodyEnd != (Crc32c.hashSlice raw 0 bodyEnd).toUInt64 then return none
  let sealed := raw[5]! != 0
  let hasRange := raw[6]! != 0
  let segId := Fast.le64 raw 8
  let firstCp := Fast.le64 raw 16
  let lastCp := Fast.le64 raw 24
  let firstTx := Fast.le64 raw 32
  let lastTx := Fast.le64 raw 40
  match decodePostingTable raw 48 bodyEnd with
  | none => return none
  | some (txP, off1) =>
    match decodePostingTable raw off1 bodyEnd with
    | none => return none
    | some (evP, off2) =>
      if off2 + 4 > bodyEnd then return none
      let mCount := (Fast.le32 raw off2).toNat
      let mut off := off2 + 4
      let mut txMetas : Array TxMeta := Array.emptyWithCapacity mCount
      for _ in [0:mCount] do
        if off + 20 > bodyEnd then return none
        let txSeq := Fast.le64 raw off
        let cpSeq := Fast.le64 raw (off + 8)
        let dLen := (Fast.le32 raw (off + 16)).toNat
        off := off + 20
        if off + dLen + 4 > bodyEnd then return none
        let dig := raw.extract off (off + dLen)
        off := off + dLen
        let sLen := (Fast.le32 raw off).toNat
        off := off + 4
        if off + sLen + 4 > bodyEnd then return none
        let snd := raw.extract off (off + sLen)
        off := off + sLen
        let ec := (Fast.le32 raw off).toUInt32
        off := off + 4
        txMetas := txMetas.push ⟨txSeq, cpSeq, dig, snd, ec⟩
      if off != bodyEnd then return none
      return some ⟨segId, sealed, hasRange, firstCp, lastCp, firstTx, lastTx, txP, evP, txMetas, #[]⟩

-- ------------------------------------------------------------------ Multi-Segment History Index

structure HistIndex where
  active        : HistSegment
  sealed        : Array HistSegment
  segmentMaxTxs : Nat
  nextSegId     : UInt64
  deriving Inhabited

def HistIndex.empty (segmentMaxTxs : Nat) : HistIndex :=
  let cap := if segmentMaxTxs == 0 then 1024 else segmentMaxTxs
  ⟨HistSegment.empty 0, #[], cap, 1⟩

/-- Seals the current active segment into `sealed` and opens a fresh active segment. -/
def HistIndex.sealActive (idx : HistIndex) : HistIndex :=
  if !idx.active.hasRange then idx
  else
    { idx with
      active := HistSegment.empty idx.nextSegId,
      sealed := idx.sealed.push idx.active.seal,
      nextSegId := idx.nextSegId + 1
    }

/-- Indexes one transaction, automatically sealing the active segment once it reaches `segmentMaxTxs`. -/
def HistIndex.indexTx (idx : HistIndex) (tx : TxRecord) : HistIndex :=
  let active1 := idx.active.indexTx tx
  let idx1 := { idx with active := active1 }
  if active1.txMetas.size >= idx1.segmentMaxTxs then idx1.sealActive else idx1

/-- Indexes a whole batch of transactions in order. -/
def HistIndex.indexCheckpoint (idx0 : HistIndex) (txs : Array TxRecord) : HistIndex := Id.run do
  let mut idx := idx0
  for i in [0:txs.size] do
    idx := idx.indexTx txs[i]!
  return idx

/-- Unions postings for a single tx-space dimension key across all sealed + active segments. -/
def HistIndex.lookupTxDim (idx : HistIndex) (dimKey : ByteArray) : Array UInt64 := Id.run do
  let mut acc : Array UInt64 := #[]
  for i in [0:idx.sealed.size] do
    let ps := findPostingList idx.sealed[i]!.txPostings dimKey
    if ps.size > 0 then
      acc := unionPostings acc ps
  let actPs := findPostingList idx.active.txPostings dimKey
  if actPs.size > 0 then
    acc := unionPostings acc actPs
  return acc

/-- Unions postings for a single event-space dimension key across all sealed + active segments. -/
def HistIndex.lookupEventDim (idx : HistIndex) (dimKey : ByteArray) : Array UInt64 := Id.run do
  let mut acc : Array UInt64 := #[]
  for i in [0:idx.sealed.size] do
    let ps := findPostingList idx.sealed[i]!.eventPostings dimKey
    if ps.size > 0 then
      acc := unionPostings acc ps
  let actPs := findPostingList idx.active.eventPostings dimKey
  if actPs.size > 0 then
    acc := unionPostings acc actPs
  return acc

def HistIndex.lookupTxMeta (idx : HistIndex) (txSeq : UInt64) : Option TxMeta := Id.run do
  match findTxMetaInSeg idx.active txSeq with
  | some m => return some m
  | none => pure ()
  for i in [0:idx.sealed.size] do
    match findTxMetaInSeg idx.sealed[i]! txSeq with
    | some m => return some m
    | none => pure ()
  return none

def HistIndex.lookupEventMeta (idx : HistIndex) (eventId : UInt64) : Option EventMeta := Id.run do
  match findEventMetaInSeg idx.active eventId with
  | some m => return some m
  | none => pure ()
  for i in [0:idx.sealed.size] do
    match findEventMetaInSeg idx.sealed[i]! eventId with
    | some m => return some m
    | none => pure ()
  return none

-- ------------------------------------------------------------------ Compound Multi-Dimensional Queries

structure TxFilter where
  sender        : Option ByteArray
  inputObject   : Option ByteArray
  changedObject : Option ByteArray
  moveCallPkg   : Option ByteArray
  moveCallMod   : Option String
  moveCallFn    : Option String
  eventTypePkg  : Option ByteArray
  eventTypeMod  : Option String
  eventTypeName : Option String
  checkpoint    : Option UInt64
  minCheckpoint : Option UInt64
  maxCheckpoint : Option UInt64
  deriving Inhabited

def TxFilter.empty : TxFilter :=
  ⟨none, none, none, none, none, none, none, none, none, none, none, none⟩

structure TxPage where
  txSeqs     : Array UInt64
  metas      : Array TxMeta
  hasNext    : Bool
  nextCursor : Option UInt64
  deriving Inhabited

def resolveMoveCallKey (pkg : ByteArray) (modOpt fnOpt : Option String) : ByteArray :=
  match modOpt with
  | none => keyMoveCallPkg pkg
  | some m =>
    match fnOpt with
    | none => keyMoveCallMod pkg m
    | some f => keyMoveCallFn pkg m f

def resolveEventTypeKey (pkg : ByteArray) (modOpt nameOpt : Option String) : ByteArray :=
  match modOpt with
  | none => keyEventTypePkg pkg
  | some m =>
    match nameOpt with
    | none => keyEventTypeMod pkg m
    | some n => keyEventTypeName pkg m n

/-- Intersects a list of required dimension keys over tx-space postings, falling back to the
transaction universe when no dimension key is specified. -/
def HistIndex.matchTxPostings (idx : HistIndex) (f : TxFilter) : Array UInt64 := Id.run do
  let mut keys : Array ByteArray := #[]
  match f.sender with
  | some s => keys := keys.push (keySender s)
  | none => pure ()
  match f.inputObject with
  | some oid => keys := keys.push (keyInputObject oid)
  | none => pure ()
  match f.changedObject with
  | some oid => keys := keys.push (keyChangedObject oid)
  | none => pure ()
  match f.moveCallPkg with
  | some pkg => keys := keys.push (resolveMoveCallKey pkg f.moveCallMod f.moveCallFn)
  | none => pure ()
  match f.eventTypePkg with
  | some pkg => keys := keys.push (resolveEventTypeKey pkg f.eventTypeMod f.eventTypeName)
  | none => pure ()
  match f.checkpoint with
  | some cp => keys := keys.push (keyCheckpoint cp)
  | none => pure ()

  let mut cur : Array UInt64 :=
    if keys.size == 0 then
      idx.lookupTxDim keyTxUniverse
    else
      idx.lookupTxDim keys[0]!
  for i in [1:keys.size] do
    if cur.size == 0 then break
    cur := intersectPostings cur (idx.lookupTxDim keys[i]!)

  -- Apply optional [minCheckpoint, maxCheckpoint] range filter
  match f.minCheckpoint, f.maxCheckpoint with
  | none, none => return cur
  | minOpt, maxOpt =>
    let mut filtered : Array UInt64 := Array.emptyWithCapacity cur.size
    for i in [0:cur.size] do
      let txSeq := cur[i]!
      match idx.lookupTxMeta txSeq with
      | none => pure ()
      | some m =>
        let okMin := match minOpt with | none => true | some lo => lo <= m.checkpointSeq
        let okMax := match maxOpt with | none => true | some hi => m.checkpointSeq <= hi
        if okMin && okMax then
          filtered := filtered.push txSeq
    return filtered

/-- Queries transactions matching compound filter `f` with checkpoint/txSeq-ordered pagination. -/
def queryTxs (idx : HistIndex) (f : TxFilter) (cursor : Option UInt64)
    (descending : Bool) (limit : Nat) : TxPage := Id.run do
  let matched := idx.matchTxPostings f
  let page := paginatePostings matched cursor descending limit
  let mut metas : Array TxMeta := Array.emptyWithCapacity page.items.size
  for i in [0:page.items.size] do
    match idx.lookupTxMeta page.items[i]! with
    | some m => metas := metas.push m
    | none => pure ()
  return ⟨page.items, metas, page.hasNext, page.nextCursor⟩

structure EventFilter where
  sender        : Option ByteArray
  eventTypePkg  : Option ByteArray
  eventTypeMod  : Option String
  eventTypeName : Option String
  checkpoint    : Option UInt64
  minCheckpoint : Option UInt64
  maxCheckpoint : Option UInt64
  deriving Inhabited

def EventFilter.empty : EventFilter :=
  ⟨none, none, none, none, none, none, none⟩

structure EventPage where
  eventIds   : Array UInt64
  metas      : Array EventMeta
  hasNext    : Bool
  nextCursor : Option UInt64
  deriving Inhabited

/-- Intersects a list of required dimension keys over event-space postings. -/
def HistIndex.matchEventPostings (idx : HistIndex) (f : EventFilter) : Array UInt64 := Id.run do
  let mut keys : Array ByteArray := #[]
  match f.sender with
  | some s => keys := keys.push (keySender s)
  | none => pure ()
  match f.eventTypePkg with
  | some pkg => keys := keys.push (resolveEventTypeKey pkg f.eventTypeMod f.eventTypeName)
  | none => pure ()
  match f.checkpoint with
  | some cp => keys := keys.push (keyCheckpoint cp)
  | none => pure ()

  let mut cur : Array UInt64 :=
    if keys.size == 0 then
      idx.lookupEventDim keyEventExtant
    else
      idx.lookupEventDim keys[0]!
  for i in [1:keys.size] do
    if cur.size == 0 then break
    cur := intersectPostings cur (idx.lookupEventDim keys[i]!)

  match f.minCheckpoint, f.maxCheckpoint with
  | none, none => return cur
  | minOpt, maxOpt =>
    let mut filtered : Array UInt64 := Array.emptyWithCapacity cur.size
    for i in [0:cur.size] do
      let eid := cur[i]!
      match idx.lookupEventMeta eid with
      | none => pure ()
      | some m =>
        let okMin := match minOpt with | none => true | some lo => lo <= m.checkpointSeq
        let okMax := match maxOpt with | none => true | some hi => m.checkpointSeq <= hi
        if okMin && okMax then
          filtered := filtered.push eid
    return filtered

/-- Queries events matching compound filter `f` with checkpoint/event-ordered pagination. -/
def queryEvents (idx : HistIndex) (f : EventFilter) (cursor : Option UInt64)
    (descending : Bool) (limit : Nat) : EventPage := Id.run do
  let matched := idx.matchEventPostings f
  let page := paginatePostings matched cursor descending limit
  let mut metas : Array EventMeta := Array.emptyWithCapacity page.items.size
  for i in [0:page.items.size] do
    match idx.lookupEventMeta page.items[i]! with
    | some m => metas := metas.push m
    | none => pure ()
  return ⟨page.items, metas, page.hasNext, page.nextCursor⟩

end Sui.HistoryIndex
