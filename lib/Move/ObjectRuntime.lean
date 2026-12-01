import Fast
import Encoding.Bcs
import Encoding.Hex
import Move.Format
import Move.Gas
import Move.Value
import Move.Loader
import Sui.Protocol

/-!
# Sui Move Object Runtime (`ObjectRuntime`) & Standalone Layout/TypeTag Codec

Exact port of `zui/src/natives/objrt.zig` (`sui-move-natives` `object_runtime/{mod,object_store,fingerprint}.rs`,
Mainnet v1–v142 / Sui 1.83.1–1.84.0).

Supports BOTH:
* Execution inside `Move.Vm` (using `Move.Value.Heap` and `Move.Loader.RuntimeType`)
* Standalone native conformance (`natives/*.jsonl`, using raw BCS `TypeTag`, `MoveTypeLayout`,
  and `AnnotatedMoveTypeLayout` without requiring a loaded Move module).
-/

namespace Move
namespace ObjectRuntime

open Move.Format
open Move.Gas
open Move.Value
open Move.Loader

-- ============================================================================
-- Status / Memory Limit Constants
-- ============================================================================

namespace Mem
def EVENT_COUNT : UInt64 := 0
def EVENT_SIZE : UInt64 := 1
def NEW_ID_COUNT : UInt64 := 2
def DELETED_ID_COUNT : UInt64 := 3
def TRANSFER_ID_COUNT : UInt64 := 4
def CACHE : UInt64 := 5
def STORE : UInt64 := 6
def TOTAL_EVENT_SIZE : UInt64 := 7
def SCRATCH_SIZE : UInt64 := 8
def ACCUMULATOR_EVENT_COUNT : UInt64 := 9
def LOADED_CHILD_VALUE_SIZE : UInt64 := 10
end Mem

def STATUS_MEMORY_LIMIT_EXCEEDED : Nat := 4028
def STATUS_STORAGE_ERROR : Nat := 2008
def STATUS_FAILED_TO_DESERIALIZE_RESOURCE : Nat := 2020
def STATUS_MALFORMED : Nat := StatusCode.MALFORMED

/-- `SequenceNumber::MAX` (`sui-types/src/base_types.rs`). -/
def SEQUENCE_NUMBER_MAX : UInt64 := 0x7fffffffffffffff

structure RtError where
  major : Nat
  hasSub : Bool
  sub : UInt64
  deriving Inhabited

def RtError.mem (sub : UInt64) : RtError := ⟨STATUS_MEMORY_LIMIT_EXCEEDED, true, sub⟩
def RtError.invariant : RtError := ⟨StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR, false, 0⟩
def RtError.storage : RtError := ⟨STATUS_STORAGE_ERROR, false, 0⟩
def RtError.deserRes : RtError := ⟨STATUS_FAILED_TO_DESERIALIZE_RESOURCE, false, 0⟩
def RtError.arith : RtError := ⟨StatusCode.ARITHMETIC_ERROR, false, 0⟩

-- ============================================================================
-- 32-byte ID helpers & Fast Indexed Set/Map
-- ============================================================================

def idEq (a b : ByteArray) : Bool :=
  a.size == b.size && Fast.sameAt a 0 b 0 a.size

def idLt (a b : ByteArray) : Bool := Id.run do
  let n := if a.size < b.size then a.size else b.size
  for i in [0:n] do
    if a[i]! < b[i]! then return true
    if a[i]! > b[i]! then return false
  return a.size < b.size

def idHash (id : ByteArray) : UInt64 :=
  if id.size >= 32 then
    let h0 := Fast.le64 id 0
    let h1 := Fast.le64 id 8
    let h2 := Fast.le64 id 16
    let h3 := Fast.le64 id 24
    let x := h0 ^^^ (h1 * 0x9e3779b97f4a7c15) ^^^ (h2 * 0xbf58476d1ce4e5b9) ^^^ (h3 * 0x94d049bb133111eb)
    x ^^^ (x >>> 32)
  else Id.run do
    let mut h : UInt64 := 0xcbf29ce484222325
    for i in [0:id.size] do
      h := (h ^^^ id[i]!.toUInt64) * 0x100000001b3
    return h

def sortIds (ids0 : Array ByteArray) : Array ByteArray := Id.run do
  let n := ids0.size
  if n <= 1 then return ids0
  -- Bottom-up iterative merge sort (O(n log n), first-order, no recursion)
  let mut src := ids0
  let mut dst := ids0
  let mut width : Nat := 1
  while width < n do
    let mut lo : Nat := 0
    while lo < n do
      let mid := if lo + width < n then lo + width else n
      let hi := if lo + 2 * width < n then lo + 2 * width else n
      let mut i := lo
      let mut j := mid
      let mut k := lo
      while i < mid && j < hi do
        if idLt src[i]! src[j]! then
          dst := dst.set! k src[i]!
          i := i + 1
        else
          dst := dst.set! k src[j]!
          j := j + 1
        k := k + 1
      while i < mid do
        dst := dst.set! k src[i]!
        i := i + 1
        k := k + 1
      while j < hi do
        dst := dst.set! k src[j]!
        j := j + 1
        k := k + 1
      lo := lo + 2 * width
    src := dst
    width := width * 2
  return src

/-- Open-addressing hash index from 32-byte `id` to entry index in a parallel array.
Slot value `0` = empty, `1` = tombstone, `k + 2` = entry index `k`. -/
structure IdIndex where
  slots : Array Nat
  used : Nat -- live + tombstones
  deriving Inhabited

def IdIndex.empty : IdIndex := ⟨#[], 0⟩

def IdIndex.findWithKeys (idx : IdIndex) (keys : Array ByteArray) (id : ByteArray) : Option Nat := Id.run do
  let cap := idx.slots.size
  if cap == 0 then return none
  let mask := cap - 1
  let mut pos := (idHash id).toNat &&& mask
  for _ in [0:cap] do
    let sv := idx.slots[pos]!
    if sv == 0 then return none
    if sv >= 2 then
      let ei := sv - 2
      if idEq keys[ei]! id then return some ei
    pos := (pos + 1) &&& mask
  return none

private def IdIndex.insertRaw (slots0 : Array Nat) (keys : Array ByteArray) (id : ByteArray) (ei : Nat) : Array Nat := Id.run do
  let cap := slots0.size
  let mask := cap - 1
  let mut pos := (idHash id).toNat &&& mask
  let mut firstTomb : Option Nat := none
  for _ in [0:cap] do
    let sv := slots0[pos]!
    if sv == 0 then
      let target := match firstTomb with | some t => t | none => pos
      return slots0.set! target (ei + 2)
    else if sv == 1 then
      if firstTomb.isNone then firstTomb := some pos
    else
      let oldEi := sv - 2
      if idEq keys[oldEi]! id then
        return slots0.set! pos (ei + 2)
    pos := (pos + 1) &&& mask
  return slots0

def IdIndex.rehash (keys : Array ByteArray) (alive : Array Bool) (newCap : Nat) : IdIndex := Id.run do
  let mut slots := Array.replicate newCap 0
  let mut live : Nat := 0
  for i in [0:keys.size] do
    if alive[i]! then
      slots := IdIndex.insertRaw slots keys keys[i]! i
      live := live + 1
  return ⟨slots, live⟩

def IdIndex.put (idx : IdIndex) (keys : Array ByteArray) (alive : Array Bool) (id : ByteArray) (ei : Nat) : IdIndex := Id.run do
  let cap := idx.slots.size
  let mut cur := idx
  if cap == 0 then
    cur := ⟨Array.replicate 16 0, 0⟩
  else if (cur.used + 1) * 2 >= cap then
    -- Count live entries to avoid growing on tombstones alone
    let mut live : Nat := 0
    for i in [0:alive.size] do
      if alive[i]! then live := live + 1
    let nextCap := if (live + 1) * 4 >= cap then cap * 2 else cap
    cur := IdIndex.rehash keys alive nextCap
  let slots1 := IdIndex.insertRaw cur.slots keys id ei
  return ⟨slots1, cur.used + 1⟩

def IdIndex.rehashAllAlive (keys : Array ByteArray) (newCap : Nat) : IdIndex := Id.run do
  let mut slots := Array.replicate newCap 0
  for i in [0:keys.size] do
    slots := IdIndex.insertRaw slots keys keys[i]! i
  return ⟨slots, keys.size⟩

def IdIndex.putAllAlive (idx : IdIndex) (keys : Array ByteArray) (id : ByteArray) (ei : Nat) : IdIndex := Id.run do
  let cap := idx.slots.size
  let mut cur := idx
  if cap == 0 then
    cur := ⟨Array.replicate 16 0, 0⟩
  else if (cur.used + 1) * 2 >= cap then
    cur := IdIndex.rehashAllAlive keys (cap * 2)
  let slots1 := IdIndex.insertRaw cur.slots keys id ei
  return ⟨slots1, cur.used + 1⟩

def IdIndex.remove (idx : IdIndex) (keys : Array ByteArray) (id : ByteArray) : IdIndex := Id.run do
  let cap := idx.slots.size
  if cap == 0 then return idx
  let mask := cap - 1
  let mut pos := (idHash id).toNat &&& mask
  for _ in [0:cap] do
    let sv := idx.slots[pos]!
    if sv == 0 then return idx
    if sv >= 2 then
      let ei := sv - 2
      if idEq keys[ei]! id then
        return ⟨idx.slots.set! pos 1, idx.used⟩
    pos := (pos + 1) &&& mask
  return idx

/-- Insertion-ordered set of 32-byte IDs with O(1) lookup, insert, and orderedRemove. -/
structure IdSet where
  keys : Array ByteArray
  alive : Array Bool
  count : Nat
  index : IdIndex
  deriving Inhabited

def IdSet.empty : IdSet := ⟨#[], #[], 0, IdIndex.empty⟩

def IdSet.contains (s : IdSet) (id : ByteArray) : Bool :=
  (s.index.findWithKeys s.keys id).isSome

def IdSet.remove (s : IdSet) (id : ByteArray) : IdSet × Bool :=
  match s.index.findWithKeys s.keys id with
  | none => (s, false)
  | some ei =>
    let idx1 := s.index.remove s.keys id
    (⟨s.keys, s.alive.set! ei false, s.count - 1, idx1⟩, true)

/-- Insert into set. If `moveToBack` is true (`ev < 2` LinkedHashSet), re-inserting an existing ID moves it to the back. -/
def IdSet.insert (s : IdSet) (id : ByteArray) (moveToBack : Bool) : IdSet :=
  match s.index.findWithKeys s.keys id with
  | some ei =>
    if !moveToBack then s
    else
      let alive0 := s.alive.set! ei false
      let idx0 := s.index.remove s.keys id
      let newEi := s.keys.size
      let keys1 := s.keys.push id
      let alive1 := alive0.push true
      let idx1 := idx0.put keys1 alive1 id newEi
      ⟨keys1, alive1, s.count, idx1⟩
  | none =>
    let newEi := s.keys.size
    let keys1 := s.keys.push id
    let alive1 := s.alive.push true
    let idx1 := s.index.put keys1 alive1 id newEi
    ⟨keys1, alive1, s.count + 1, idx1⟩

def IdSet.toArray (s : IdSet) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity s.count
  for i in [0:s.keys.size] do
    if s.alive[i]! then
      out := out.push s.keys[i]!
  return out

-- ============================================================================
-- Flat Preorder `MoveLayout` (Unified `MoveTypeLayout` + `AnnotatedMoveTypeLayout`)
-- ============================================================================

namespace LTag
def bool : UInt8 := 0
def u8 : UInt8 := 1
def u64 : UInt8 := 2
def u128 : UInt8 := 3
def address : UInt8 := 4
def vector : UInt8 := 5
def struct_ : UInt8 := 6
def signer : UInt8 := 7
def u16 : UInt8 := 8
def u32 : UInt8 := 9
def u256 : UInt8 := 10
def enum_ : UInt8 := 11
def variant : UInt8 := 12
end LTag

structure LayoutNode where
  tag : UInt8
  arity : Nat       -- vector=1, struct=nFields, enum=nVariants, variant=nFields, prim=0
  vtag : Nat        -- variant u16 tag (for LTag.variant), 0 otherwise
  isUid : Bool      -- true iff struct is `0x2::object::UID` (from AnnotatedMoveTypeLayout or Loader)
  deriving Inhabited

abbrev MoveLayout := Array LayoutNode

def LayoutNode.childCount (n : LayoutNode) : Nat :=
  if n.tag == LTag.vector then 1
  else if n.tag == LTag.struct_ || n.tag == LTag.enum_ || n.tag == LTag.variant then n.arity
  else 0

def layoutSubtreeLen (lay : MoveLayout) (start : Nat) : Nat := Id.run do
  let mut need : Nat := 1
  let mut i := start
  while need > 0 && i < lay.size do
    need := need - 1 + lay[i]!.childCount
    i := i + 1
  return i - start

def layoutVecKind (elemTag : UInt8) : UInt8 :=
  if elemTag == LTag.u8 then ContainerKind.vecU8
  else if elemTag == LTag.u16 then ContainerKind.vecU16
  else if elemTag == LTag.u32 then ContainerKind.vecU32
  else if elemTag == LTag.u64 then ContainerKind.vecU64
  else if elemTag == LTag.u128 then ContainerKind.vecU128
  else if elemTag == LTag.u256 then ContainerKind.vecU256
  else if elemTag == LTag.bool then ContainerKind.vecBool
  else if elemTag == LTag.address then ContainerKind.vecAddress
  else ContainerKind.vec

def layoutPrimWidth (elemTag : UInt8) : Option UInt64 :=
  if elemTag == LTag.u8 || elemTag == LTag.bool then some 1
  else if elemTag == LTag.u16 then some 2
  else if elemTag == LTag.u32 then some 4
  else if elemTag == LTag.u64 then some 8
  else if elemTag == LTag.u128 then some 16
  else if elemTag == LTag.u256 || elemTag == LTag.address then some 32
  else none

-- ============================================================================
-- BCS TypeTag Inspection (no Loader needed!)
-- ============================================================================

private structure BcsSkipRes where
  ok : Bool
  pos : Nat
  typeSize : UInt64
  absSize : UInt64
  deriving Inhabited

private partial def inspectTypeTagRec (b : ByteArray) (pos : Nat) (depth : Nat) : BcsSkipRes := Id.run do
  if depth > 256 || pos >= b.size then return ⟨false, pos, 0, 0⟩
  let tag := b[pos]!
  let p := pos + 1
  let enumSz : UInt64 := 24
  if tag <= 5 || tag == 8 || tag == 9 || tag == 10 then
    return ⟨true, p, 1, enumSz⟩
  else if tag == 6 then
    let r := inspectTypeTagRec b p (depth + 1)
    if !r.ok then return r
    return ⟨true, r.pos, u64AddSat 1 r.typeSize, u64AddSat enumSz r.absSize⟩
  else if tag == 7 then
    -- StructTag: 32B addr, uleb+mod, uleb+name, uleb+arity, args...
    if p + 32 > b.size then return ⟨false, p, 0, 0⟩
    let p1 := p + 32
    let rm := Bcs.uleb32 b (Bcs.start p1)
    if !rm.cur.ok || rm.cur.pos + rm.val > b.size then return ⟨false, p1, 0, 0⟩
    let modLen := rm.val.toUInt64
    let p2 := rm.cur.pos + rm.val
    let rn := Bcs.uleb32 b (Bcs.start p2)
    if !rn.cur.ok || rn.cur.pos + rn.val > b.size then return ⟨false, p2, 0, 0⟩
    let nameLen := rn.val.toUInt64
    let p3 := rn.cur.pos + rn.val
    let ra := Bcs.uleb32 b (Bcs.start p3)
    if !ra.cur.ok then return ⟨false, p3, 0, 0⟩
    let arity := ra.val
    let mut pCur := ra.cur.pos
    let mut ts : UInt64 := 1
    let mut ss : UInt64 := u64AddSat (u64AddSat 32 modLen) nameLen
    for _ in [0:arity] do
      let rc := inspectTypeTagRec b pCur (depth + 1)
      if !rc.ok then return rc
      pCur := rc.pos
      ts := u64AddSat ts rc.typeSize
      ss := u64AddSat ss rc.absSize
    return ⟨true, pCur, ts, u64AddSat enumSz ss⟩
  else
    return ⟨false, pos, 0, 0⟩

private def skipStructTagBcs (b : ByteArray) (pos : Nat) (depth : Nat) : Option (Nat × Bool) := Id.run do
  -- Returns (nextPos, isUid)
  if pos + 32 > b.size then return none
  let mut isTwo := true
  for i in [0:30] do
    if b[pos + i]! != 0 then isTwo := false
  if b[pos + 30]! != 0 || b[pos + 31]! != 2 then isTwo := false
  let p1 := pos + 32
  let rm := Bcs.uleb32 b (Bcs.start p1)
  if !rm.cur.ok || rm.cur.pos + rm.val > b.size then return none
  let modBytes := b.extract rm.cur.pos (rm.cur.pos + rm.val)
  let p2 := rm.cur.pos + rm.val
  let rn := Bcs.uleb32 b (Bcs.start p2)
  if !rn.cur.ok || rn.cur.pos + rn.val > b.size then return none
  let nameBytes := b.extract rn.cur.pos (rn.cur.pos + rn.val)
  let p3 := rn.cur.pos + rn.val
  let ra := Bcs.uleb32 b (Bcs.start p3)
  if !ra.cur.ok then return none
  let arity := ra.val
  let mut pCur := ra.cur.pos
  for _ in [0:arity] do
    let rc := inspectTypeTagRec b pCur (depth + 1)
    if !rc.ok then return none
    pCur := rc.pos
  let uid := isTwo && arity == 0 && idEq modBytes "object".toUTF8 && idEq nameBytes "UID".toUTF8
  return some (pCur, uid)

structure StructTagHeader where
  addr : ByteArray
  modName : ByteArray
  structName : ByteArray
  arity : Nat
  deriving Inhabited

def parseStructTagHeader (tagBcs : ByteArray) : Option StructTagHeader := Id.run do
  if tagBcs.size < 34 || tagBcs[0]! != 7 then return none
  let addr := tagBcs.extract 1 33
  let rm := Bcs.uleb32 tagBcs (Bcs.start 33)
  if !rm.cur.ok || rm.cur.pos + rm.val > tagBcs.size then return none
  let modName := tagBcs.extract rm.cur.pos (rm.cur.pos + rm.val)
  let p2 := rm.cur.pos + rm.val
  let rn := Bcs.uleb32 tagBcs (Bcs.start p2)
  if !rn.cur.ok || rn.cur.pos + rn.val > tagBcs.size then return none
  let structName := tagBcs.extract rn.cur.pos (rn.cur.pos + rn.val)
  let p3 := rn.cur.pos + rn.val
  let ra := Bcs.uleb32 tagBcs (Bcs.start p3)
  if !ra.cur.ok then return none
  return some ⟨addr, modName, structName, ra.val⟩

private structure CanonTagRes where
  ok : Bool
  pos : Nat
  out : ByteArray
  deriving Inhabited

private partial def canonicalFromTypeTagRec (b : ByteArray) (pos : Nat) (withPrefix : Bool)
    (out0 : ByteArray) (depth : Nat) : CanonTagRes := Id.run do
  if depth > 256 || pos >= b.size then return ⟨false, pos, out0⟩
  let tag := b[pos]!
  let p := pos + 1
  if tag == 0 then return ⟨true, p, out0 ++ "bool".toUTF8⟩
  else if tag == 1 then return ⟨true, p, out0 ++ "u8".toUTF8⟩
  else if tag == 2 then return ⟨true, p, out0 ++ "u64".toUTF8⟩
  else if tag == 3 then return ⟨true, p, out0 ++ "u128".toUTF8⟩
  else if tag == 4 then return ⟨true, p, out0 ++ "address".toUTF8⟩
  else if tag == 5 then return ⟨true, p, out0 ++ "signer".toUTF8⟩
  else if tag == 8 then return ⟨true, p, out0 ++ "u16".toUTF8⟩
  else if tag == 9 then return ⟨true, p, out0 ++ "u32".toUTF8⟩
  else if tag == 10 then return ⟨true, p, out0 ++ "u256".toUTF8⟩
  else if tag == 6 then
    let r := canonicalFromTypeTagRec b p withPrefix (out0 ++ "vector<".toUTF8) (depth + 1)
    if !r.ok then return r
    return ⟨true, r.pos, r.out.push 62⟩
  else if tag == 7 then
    if p + 32 > b.size then return ⟨false, p, out0⟩
    let addr := b.extract p (p + 32)
    let p1 := p + 32
    let rm := Bcs.uleb32 b (Bcs.start p1)
    if !rm.cur.ok || rm.cur.pos + rm.val > b.size then return ⟨false, p1, out0⟩
    let modBytes := b.extract rm.cur.pos (rm.cur.pos + rm.val)
    let p2 := rm.cur.pos + rm.val
    let rn := Bcs.uleb32 b (Bcs.start p2)
    if !rn.cur.ok || rn.cur.pos + rn.val > b.size then return ⟨false, p2, out0⟩
    let nameBytes := b.extract rn.cur.pos (rn.cur.pos + rn.val)
    let p3 := rn.cur.pos + rn.val
    let ra := Bcs.uleb32 b (Bcs.start p3)
    if !ra.cur.ok then return ⟨false, p3, out0⟩
    let arity := ra.val
    let mut out := out0
    if withPrefix then out := out ++ "0x".toUTF8
    out := out ++ (Hex.encode addr).toUTF8 ++ "::".toUTF8 ++ modBytes ++ "::".toUTF8 ++ nameBytes
    let mut pCur := ra.cur.pos
    if arity > 0 then
      out := out.push 60
      for k in [0:arity] do
        if k > 0 then out := out.push 44
        let rc := canonicalFromTypeTagRec b pCur withPrefix out (depth + 1)
        if !rc.ok then return rc
        out := rc.out
        pCur := rc.pos
      out := out.push 62
    return ⟨true, pCur, out⟩
  else
    return ⟨false, pos, out0⟩

def canonicalBytesFromTypeTag (tagBcs : ByteArray) (withPrefix : Bool) : ByteArray :=
  (canonicalFromTypeTagRec tagBcs 0 withPrefix ByteArray.empty 0).out

-- ============================================================================
-- BCS Decoding of `MoveTypeLayout` and `AnnotatedMoveTypeLayout` -> `MoveLayout`
-- ============================================================================

private structure ParseLayRes where
  ok : Bool
  pos : Nat
  nodes : MoveLayout
  deriving Inhabited

private partial def parseMoveLayoutRec (b : ByteArray) (pos : Nat) (acc0 : MoveLayout) (depth : Nat) : ParseLayRes := Id.run do
  if depth > 512 || pos >= b.size then return ⟨false, pos, acc0⟩
  let tag := b[pos]!
  let p := pos + 1
  if tag <= 4 || tag == 7 || tag == 8 || tag == 9 || tag == 10 then
    return ⟨true, p, acc0.push ⟨tag, 0, 0, false⟩⟩
  else if tag == 5 then
    let acc1 := acc0.push ⟨LTag.vector, 1, 0, false⟩
    return parseMoveLayoutRec b p acc1 (depth + 1)
  else if tag == 6 then
    let rn := Bcs.uleb32 b (Bcs.start p)
    if !rn.cur.ok then return ⟨false, p, acc0⟩
    let nf := rn.val
    let mut acc := acc0.push ⟨LTag.struct_, nf, 0, false⟩
    let mut pCur := rn.cur.pos
    for _ in [0:nf] do
      let rf := parseMoveLayoutRec b pCur acc (depth + 1)
      if !rf.ok then return rf
      acc := rf.nodes
      pCur := rf.pos
    return ⟨true, pCur, acc⟩
  else if tag == 11 then
    let rnv := Bcs.uleb32 b (Bcs.start p)
    if !rnv.cur.ok then return ⟨false, p, acc0⟩
    let nv := rnv.val
    let mut acc := acc0.push ⟨LTag.enum_, nv, 0, false⟩
    let mut pCur := rnv.cur.pos
    for vi in [0:nv] do
      let rnf := Bcs.uleb32 b (Bcs.start pCur)
      if !rnf.cur.ok then return ⟨false, pCur, acc⟩
      let nf := rnf.val
      acc := acc.push ⟨LTag.variant, nf, vi, false⟩
      pCur := rnf.cur.pos
      for _ in [0:nf] do
        let rf := parseMoveLayoutRec b pCur acc (depth + 1)
        if !rf.ok then return rf
        acc := rf.nodes
        pCur := rf.pos
    return ⟨true, pCur, acc⟩
  else
    return ⟨false, pos, acc0⟩

def parseMoveLayoutBcs (b : ByteArray) : Option MoveLayout :=
  let r := parseMoveLayoutRec b 0 #[] 0
  if r.ok && r.pos == b.size then some r.nodes else none

private partial def parseAnnotatedLayoutRec (b : ByteArray) (pos : Nat) (acc0 : MoveLayout) (depth : Nat) : ParseLayRes := Id.run do
  if depth > 512 || pos >= b.size then return ⟨false, pos, acc0⟩
  let tag := b[pos]!
  let p := pos + 1
  if tag <= 4 || tag == 7 || tag == 8 || tag == 9 || tag == 10 then
    return ⟨true, p, acc0.push ⟨tag, 0, 0, false⟩⟩
  else if tag == 5 then
    let acc1 := acc0.push ⟨LTag.vector, 1, 0, false⟩
    return parseAnnotatedLayoutRec b p acc1 (depth + 1)
  else if tag == 6 then
    match skipStructTagBcs b p (depth + 1) with
    | none => return ⟨false, p, acc0⟩
    | some (p1, uid) =>
      let rn := Bcs.uleb32 b (Bcs.start p1)
      if !rn.cur.ok then return ⟨false, p1, acc0⟩
      let nf := rn.val
      let mut acc := acc0.push ⟨LTag.struct_, nf, 0, uid⟩
      let mut pCur := rn.cur.pos
      for _ in [0:nf] do
        -- Identifier (uleb + bytes)
        let rfn := Bcs.uleb32 b (Bcs.start pCur)
        if !rfn.cur.ok || rfn.cur.pos + rfn.val > b.size then return ⟨false, pCur, acc⟩
        pCur := rfn.cur.pos + rfn.val
        let rf := parseAnnotatedLayoutRec b pCur acc (depth + 1)
        if !rf.ok then return rf
        acc := rf.nodes
        pCur := rf.pos
      return ⟨true, pCur, acc⟩
  else if tag == 11 then
    match skipStructTagBcs b p (depth + 1) with
    | none => return ⟨false, p, acc0⟩
    | some (p1, _) =>
      let rnv := Bcs.uleb32 b (Bcs.start p1)
      if !rnv.cur.ok then return ⟨false, p1, acc0⟩
      let nv := rnv.val
      let mut acc := acc0.push ⟨LTag.enum_, nv, 0, false⟩
      let mut pCur := rnv.cur.pos
      for _ in [0:nv] do
        -- Variant key: (Identifier, tag: u16)
        let rvn := Bcs.uleb32 b (Bcs.start pCur)
        if !rvn.cur.ok || rvn.cur.pos + rvn.val + 2 > b.size then return ⟨false, pCur, acc⟩
        pCur := rvn.cur.pos + rvn.val
        let vtag := (Fast.le16 b pCur).toNat
        pCur := pCur + 2
        let rnf := Bcs.uleb32 b (Bcs.start pCur)
        if !rnf.cur.ok then return ⟨false, pCur, acc⟩
        let nf := rnf.val
        acc := acc.push ⟨LTag.variant, nf, vtag, false⟩
        pCur := rnf.cur.pos
        for _ in [0:nf] do
          let rfn := Bcs.uleb32 b (Bcs.start pCur)
          if !rfn.cur.ok || rfn.cur.pos + rfn.val > b.size then return ⟨false, pCur, acc⟩
          pCur := rfn.cur.pos + rfn.val
          let rf := parseAnnotatedLayoutRec b pCur acc (depth + 1)
          if !rf.ok then return rf
          acc := rf.nodes
          pCur := rf.pos
      return ⟨true, pCur, acc⟩
  else
    return ⟨false, pos, acc0⟩

def parseAnnotatedLayoutBcs (b : ByteArray) : Option MoveLayout :=
  let r := parseAnnotatedLayoutRec b 0 #[] 0
  if r.ok && r.pos == b.size then some r.nodes else none

/-- Build `MoveLayout` (with `isUid` populated!) from `Move.Loader` + `RuntimeType`. -/
private partial def buildLayoutFromRTRec (l : Loader) (t : RuntimeType) (acc0 : MoveLayout) (depth : Nat) : Option MoveLayout := Id.run do
  if depth > 512 || t.size == 0 then return none
  let n := t[0]!
  let g := n.tag
  if g == RTTag.bool then return some (acc0.push ⟨LTag.bool, 0, 0, false⟩)
  else if g == RTTag.u8 then return some (acc0.push ⟨LTag.u8, 0, 0, false⟩)
  else if g == RTTag.u16 then return some (acc0.push ⟨LTag.u16, 0, 0, false⟩)
  else if g == RTTag.u32 then return some (acc0.push ⟨LTag.u32, 0, 0, false⟩)
  else if g == RTTag.u64 then return some (acc0.push ⟨LTag.u64, 0, 0, false⟩)
  else if g == RTTag.u128 then return some (acc0.push ⟨LTag.u128, 0, 0, false⟩)
  else if g == RTTag.u256 then return some (acc0.push ⟨LTag.u256, 0, 0, false⟩)
  else if g == RTTag.address then return some (acc0.push ⟨LTag.address, 0, 0, false⟩)
  else if g == RTTag.signer then return some (acc0.push ⟨LTag.signer, 0, 0, false⟩)
  else if g == RTTag.vector then
    let acc1 := acc0.push ⟨LTag.vector, 1, 0, false⟩
    return buildLayoutFromRTRec l (rtElemType t) acc1 (depth + 1)
  else if g == RTTag.datatype then
    let dt := l.datatypes[n.idx]!
    let m := l.modules[dt.modId]!
    let targs := rtDatatypeArgs t
    if dt.isEnum then
      let mut acc := acc0.push ⟨LTag.enum_, dt.variants.size, 0, false⟩
      for vi in [0:dt.variants.size] do
        let vd := dt.variants[vi]!
        acc := acc.push ⟨LTag.variant, vd.fields.size, vi, false⟩
        for fi in [0:vd.fields.size] do
          match instantiateToken l dt.modId vd.fields[fi]!.signature targs with
          | none => return none
          | some ft =>
            match buildLayoutFromRTRec l ft acc (depth + 1) with
            | none => return none
            | some a2 => acc := a2
      return some acc
    else
      let isTwo :=
        dt.definingId.size == 32 && dt.definingId[30]! == 0 && dt.definingId[31]! == 2 &&
        (Id.run do
          for i in [0:30] do
            if dt.definingId[i]! != 0 then return false
          return true)
      let uid := isTwo && n.arity == 0 && m.name == "object" && dt.name == "UID"
      let mut acc := acc0.push ⟨LTag.struct_, dt.fields.size, 0, uid⟩
      for fi in [0:dt.fields.size] do
        match instantiateToken l dt.modId dt.fields[fi]!.signature targs with
        | none => return none
        | some ft =>
          match buildLayoutFromRTRec l ft acc (depth + 1) with
          | none => return none
          | some a2 => acc := a2
      return some acc
  else
    return none

def buildLayoutFromRT (l : Loader) (t : RuntimeType) : Option MoveLayout :=
  buildLayoutFromRTRec l t #[] 0

-- ============================================================================
-- Layout-Driven BCS Codec, Size Computation, and UID Collection on `Heap`
-- ============================================================================

private structure LayDeserRes where
  ok : Bool
  heap : Heap
  val : Value
  pos : Nat
  nextNode : Nat
  deriving Inhabited

private def decodeLayPrim (h : Heap) (tag : UInt8) (b : ByteArray) (pos : Nat) : LayDeserRes :=
  if tag == LTag.bool then
    if pos >= b.size || b[pos]! > 1 then ⟨false, h, Value.invalid, pos, 0⟩
    else ⟨true, h, Value.mkBool (b[pos]! != 0), pos + 1, 0⟩
  else if tag == LTag.u8 then
    if pos >= b.size then ⟨false, h, Value.invalid, pos, 0⟩
    else ⟨true, h, Value.mkU8 b[pos]!.toUInt64, pos + 1, 0⟩
  else if tag == LTag.u16 then
    if pos + 2 > b.size then ⟨false, h, Value.invalid, pos, 0⟩
    else ⟨true, h, Value.mkU16 (Fast.le16 b pos), pos + 2, 0⟩
  else if tag == LTag.u32 then
    if pos + 4 > b.size then ⟨false, h, Value.invalid, pos, 0⟩
    else ⟨true, h, Value.mkU32 (Fast.le32 b pos), pos + 4, 0⟩
  else if tag == LTag.u64 then
    if pos + 8 > b.size then ⟨false, h, Value.invalid, pos, 0⟩
    else ⟨true, h, Value.mkU64 (Fast.le64 b pos), pos + 8, 0⟩
  else if tag == LTag.u128 then
    if pos + 16 > b.size then ⟨false, h, Value.invalid, pos, 0⟩
    else ⟨true, h, Value.mkU128 (Fast.le64 b pos) (Fast.le64 b (pos + 8)), pos + 16, 0⟩
  else if tag == LTag.u256 then
    if pos + 32 > b.size then ⟨false, h, Value.invalid, pos, 0⟩
    else
      let r := h.allocBox32At b pos
      ⟨true, r.heap, Value.mkU256 r.idx, pos + 32, 0⟩
  else if tag == LTag.address then
    if pos + 32 > b.size then ⟨false, h, Value.invalid, pos, 0⟩
    else
      let r := h.allocBox32At b pos
      ⟨true, r.heap, Value.mkAddress r.idx, pos + 32, 0⟩
  else if tag == LTag.signer then
    if pos + 32 > b.size then ⟨false, h, Value.invalid, pos, 0⟩
    else
      let r := h.allocBox32At b pos
      let rs := r.heap.allocStruct #[Value.mkAddress r.idx]
      ⟨true, rs.heap, rs.val, pos + 32, 0⟩
  else
    ⟨false, h, Value.invalid, pos, 0⟩

private partial def layoutDeserializeRec (h : Heap) (lay : MoveLayout) (nodeIdx : Nat)
    (b : ByteArray) (pos depth : Nat) : LayDeserRes := Id.run do
  if depth > 1024 || nodeIdx >= lay.size then return ⟨false, h, Value.invalid, pos, nodeIdx⟩
  let n := lay[nodeIdx]!
  let g := n.tag
  if g == LTag.vector then
    let elemNode := nodeIdx + 1
    let endNode := elemNode + layoutSubtreeLen lay elemNode
    let rn := Bcs.uleb32 b (Bcs.start pos)
    if !rn.cur.ok then return ⟨false, h, Value.invalid, pos, endNode⟩
    let count := rn.val
    let p := rn.cur.pos
    if count > b.size - p then return ⟨false, h, Value.invalid, p, endNode⟩
    let elemTag := lay[elemNode]!.tag
    let k := layoutVecKind elemTag
    if k != ContainerKind.vec then
      let w := ContainerKind.elemWidth k
      let nBytes := count * w
      if p + nBytes > b.size then return ⟨false, h, Value.invalid, p, endNode⟩
      if k == ContainerKind.vecBool then
        for i in [0:nBytes] do
          if b[p + i]! > 1 then return ⟨false, h, Value.invalid, p + i, endNode⟩
      let slice := b.extract p (p + nBytes)
      let r := h.allocContainer ⟨k, 0, count, #[], slice⟩
      return ⟨true, r.heap, Value.mkContainer r.idx, p + nBytes, endNode⟩
    else
      let mut hCur := h
      let mut pCur := p
      let mut vals : Array Value := Array.emptyWithCapacity count
      for _ in [0:count] do
        let ri := layoutDeserializeRec hCur lay elemNode b pCur (depth + 1)
        hCur := ri.heap
        if !ri.ok then return ⟨false, hCur, Value.invalid, ri.pos, endNode⟩
        pCur := ri.pos
        vals := vals.push ri.val
      let r := hCur.allocContainer ⟨ContainerKind.vec, 0, count, vals, ByteArray.empty⟩
      return ⟨true, r.heap, Value.mkContainer r.idx, pCur, endNode⟩
  else if g == LTag.struct_ then
    let mut hCur := h
    let mut pCur := pos
    let mut curNode := nodeIdx + 1
    let mut vals : Array Value := Array.emptyWithCapacity n.arity
    for _ in [0:n.arity] do
      let rf := layoutDeserializeRec hCur lay curNode b pCur (depth + 1)
      if !rf.ok then return rf
      hCur := rf.heap
      pCur := rf.pos
      curNode := rf.nextNode
      vals := vals.push rf.val
    let r := hCur.allocStruct vals
    return ⟨true, r.heap, r.val, pCur, curNode⟩
  else if g == LTag.enum_ then
    let endNode := nodeIdx + layoutSubtreeLen lay nodeIdx
    let rtag := Bcs.uleb32 b (Bcs.start pos)
    if !rtag.cur.ok then return ⟨false, h, Value.invalid, pos, endNode⟩
    let vtag := rtag.val
    -- Find variant node with matching vtag (usually index vtag)
    let mut vn := nodeIdx + 1
    let mut found := false
    for _ in [0:n.arity] do
      if vn < lay.size && lay[vn]!.tag == LTag.variant then
        if lay[vn]!.vtag == vtag then
          found := true
          break
        vn := vn + layoutSubtreeLen lay vn
    if !found then return ⟨false, h, Value.invalid, pos, endNode⟩
    let nf := lay[vn]!.arity
    let mut hCur := h
    let mut pCur := rtag.cur.pos
    let mut curNode := vn + 1
    let mut vals : Array Value := Array.emptyWithCapacity nf
    for _ in [0:nf] do
      let rf := layoutDeserializeRec hCur lay curNode b pCur (depth + 1)
      hCur := rf.heap
      if !rf.ok then return ⟨false, hCur, Value.invalid, rf.pos, endNode⟩
      pCur := rf.pos
      curNode := rf.nextNode
      vals := vals.push rf.val
    let r := hCur.allocVariant vtag vals
    return ⟨true, r.heap, r.val, pCur, endNode⟩
  else
    let rp := decodeLayPrim h g b pos
    return ⟨rp.ok, rp.heap, rp.val, rp.pos, nodeIdx + 1⟩

def layoutDeserialize (h : Heap) (lay : MoveLayout) (b : ByteArray) : Option HeapVal :=
  let r := layoutDeserializeRec h lay 0 b 0 0
  if r.ok && r.pos == b.size then some ⟨r.heap, r.val⟩ else none

private structure LaySerRes where
  ok : Bool
  out : ByteArray
  nextNode : Nat
  deriving Inhabited

private partial def layoutSerializeRec (h : Heap) (lay : MoveLayout) (nodeIdx : Nat) (v : Value)
    (out0 : ByteArray) : LaySerRes := Id.run do
  if nodeIdx >= lay.size then return ⟨false, out0, nodeIdx⟩
  let n := lay[nodeIdx]!
  let g := n.tag
  if g == LTag.bool || g == LTag.u8 then
    return ⟨true, out0.push v.a.toUInt8, nodeIdx + 1⟩
  else if g == LTag.u16 then
    return ⟨true, Fast.push16 out0 v.a, nodeIdx + 1⟩
  else if g == LTag.u32 then
    return ⟨true, Fast.push32 out0 v.a, nodeIdx + 1⟩
  else if g == LTag.u64 then
    return ⟨true, Fast.push64 out0 v.a, nodeIdx + 1⟩
  else if g == LTag.u128 then
    return ⟨true, Fast.push64 (Fast.push64 out0 v.a) v.b, nodeIdx + 1⟩
  else if g == LTag.u256 || g == LTag.address then
    let o := v.a.toNat * 32
    return ⟨true, out0 ++ h.boxes.extract o (o + 32), nodeIdx + 1⟩
  else if g == LTag.signer then
    let c := h.containers[v.a.toNat]!
    let addrVal := c.vals[0]!
    let o := addrVal.a.toNat * 32
    return ⟨true, out0 ++ h.boxes.extract o (o + 32), nodeIdx + 1⟩
  else if g == LTag.vector then
    let elemNode := nodeIdx + 1
    let endNode := elemNode + layoutSubtreeLen lay elemNode
    let c := h.containers[v.a.toNat]!
    let mut out := Bcs.putUleb out0 c.len
    if ContainerKind.isPrimVec c.kind then
      let nBytes := c.len * ContainerKind.elemWidth c.kind
      return ⟨true, out ++ c.bytes.extract 0 nBytes, endNode⟩
    else
      for i in [0:c.len] do
        let ri := layoutSerializeRec h lay elemNode c.vals[i]! out
        out := ri.out
        if !ri.ok then return ⟨false, out, endNode⟩
      return ⟨true, out, endNode⟩
  else if g == LTag.struct_ then
    let c := h.containers[v.a.toNat]!
    let mut out := out0
    let mut curNode := nodeIdx + 1
    for i in [0:n.arity] do
      let rf := layoutSerializeRec h lay curNode c.vals[i]! out
      if !rf.ok then return rf
      out := rf.out
      curNode := rf.nextNode
    return ⟨true, out, curNode⟩
  else if g == LTag.enum_ then
    let endNode := nodeIdx + layoutSubtreeLen lay nodeIdx
    let c := h.containers[v.a.toNat]!
    let mut vn := nodeIdx + 1
    let mut found := false
    for _ in [0:n.arity] do
      if vn < lay.size && lay[vn]!.tag == LTag.variant then
        if lay[vn]!.vtag == c.variantTag then
          found := true
          break
        vn := vn + layoutSubtreeLen lay vn
    if !found then return ⟨false, out0, endNode⟩
    let nf := lay[vn]!.arity
    let mut out := Bcs.putUleb out0 c.variantTag
    let mut curNode := vn + 1
    for i in [0:nf] do
      let rf := layoutSerializeRec h lay curNode c.vals[i]! out
      out := rf.out
      if !rf.ok then return ⟨false, out, endNode⟩
      curNode := rf.nextNode
    return ⟨true, out, endNode⟩
  else
    return ⟨false, out0, nodeIdx + 1⟩

def layoutSerialize (h : Heap) (lay : MoveLayout) (v : Value) : Option ByteArray :=
  let r := layoutSerializeRec h lay 0 v ByteArray.empty
  if r.ok then some r.out else none

/-- Collect all addresses inside any `0x2::object::UID` struct in `v` (sorted, unique). -/
private partial def collectUidsRec (h : Heap) (lay : MoveLayout) (nodeIdx : Nat) (v : Value)
    (inUid : Bool) (acc0 : Array ByteArray) : Array ByteArray × Nat := Id.run do
  if nodeIdx >= lay.size then return (acc0, nodeIdx)
  let n := lay[nodeIdx]!
  let g := n.tag
  if g == LTag.address then
    if inUid then return (acc0.push (h.readBox32 v.a), nodeIdx + 1)
    else return (acc0, nodeIdx + 1)
  else if g == LTag.vector then
    let elemNode := nodeIdx + 1
    let endNode := elemNode + layoutSubtreeLen lay elemNode
    let c := h.containers[v.a.toNat]!
    if ContainerKind.isPrimVec c.kind then
      if inUid && c.kind == ContainerKind.vecAddress then
        let mut acc := acc0
        for i in [0:c.len] do
          acc := acc.push (c.bytes.extract (i * 32) ((i + 1) * 32))
        return (acc, endNode)
      else
        return (acc0, endNode)
    else
      let mut acc := acc0
      for i in [0:c.len] do
        let (a2, _) := collectUidsRec h lay elemNode c.vals[i]! inUid acc
        acc := a2
      return (acc, endNode)
  else if g == LTag.struct_ then
    let c := h.containers[v.a.toNat]!
    let u := inUid || n.isUid
    let mut acc := acc0
    let mut curNode := nodeIdx + 1
    for i in [0:n.arity] do
      let (a2, nxt) := collectUidsRec h lay curNode c.vals[i]! u acc
      acc := a2
      curNode := nxt
    return (acc, curNode)
  else if g == LTag.enum_ then
    let endNode := nodeIdx + layoutSubtreeLen lay nodeIdx
    let c := h.containers[v.a.toNat]!
    let mut vn := nodeIdx + 1
    let mut found := false
    for _ in [0:n.arity] do
      if vn < lay.size && lay[vn]!.tag == LTag.variant then
        if lay[vn]!.vtag == c.variantTag then
          found := true
          break
        vn := vn + layoutSubtreeLen lay vn
    if !found then return (acc0, endNode)
    let nf := lay[vn]!.arity
    let mut acc := acc0
    let mut curNode := vn + 1
    for i in [0:nf] do
      let (a2, nxt) := collectUidsRec h lay curNode c.vals[i]! inUid acc
      acc := a2
      curNode := nxt
    return (acc, endNode)
  else
    return (acc0, nodeIdx + 1)

def layoutAllUids (h : Heap) (lay : MoveLayout) (v : Value) : Array ByteArray := Id.run do
  let (raw, _) := collectUidsRec h lay 0 v false #[]
  if raw.size <= 1 then return raw
  let sorted := sortIds raw
  let mut out : Array ByteArray := Array.emptyWithCapacity sorted.size
  for i in [0:sorted.size] do
    if i == 0 || !(idEq sorted[i - 1]! sorted[i]!) then
      out := out.push sorted[i]!
  return out

/-- Exact `Value::legacy_size` (`v0..v2` and before `abstract_size_in_object_runtime` at pv 104).
Note: variants count `2 + 2 = 4` (unlike `abstractMemorySize` which counts `2`). -/
partial def legacyValueSize (h : Heap) (v : Value) : UInt64 := Id.run do
  let t := v.tag
  if t == ValueTag.invalid then return 0
  if t == ValueTag.address then return 32
  if t == ValueTag.u8 || t == ValueTag.u16 || t == ValueTag.u32 || t == ValueTag.u64 ||
     t == ValueTag.u128 || t == ValueTag.u256 || t == ValueTag.bool then
    return 16
  if t == ValueTag.container then
    let c := h.containers[v.a.toNat]!
    if ContainerKind.isPrimVec c.kind then
      return u64MulSat c.len.toUInt64 (ContainerKind.elemWidth c.kind).toUInt64
    else
      let base : UInt64 := if c.kind == ContainerKind.variant then 4 else 2
      let mut acc : UInt64 := base
      for i in [0:c.len] do
        acc := u64AddSat acc (legacyValueSize h c.vals[i]!)
      return acc
  if Value.isRef v then return 8
  return 0

def useLegacyObjectSizes (pv : Nat) (ev : UInt64) : Bool :=
  let hasAbs := match Sui.Protocol.lookupFeature pv "abstract_size_in_object_runtime" with | some b => b | none => false
  ev < 3 || !hasAbs

/-- `object_runtime` abstract size (v3+ after pv 104: `includeVectorSize = true, fineGrained = true`;
earlier: `legacyValueSize`). -/
def objectRuntimeValueSize (pv : Nat) (ev : UInt64) (h : Heap) (v : Value) : UInt64 :=
  if useLegacyObjectSizes pv ev then legacyValueSize h v
  else abstractMemorySize h v ⟨false, true, true⟩

/-- Modern `abstract_size` with `includeVectorSize = true, fineGrained = true`. -/
def modernAbstractSize (h : Heap) (v : Value) : UInt64 :=
  abstractMemorySize h v ⟨false, true, true⟩

/-- Extract `ObjectID` (`Object { id: UID { id: ID { bytes } } .. }`). -/
def valueObjectId (h : Heap) (v : Value) : Option ByteArray :=
  if v.tag != ValueTag.container then none
  else
    let c0 := h.containers[v.a.toNat]!
    if c0.len == 0 || c0.vals[0]!.tag != ValueTag.container then none
    else
      let c1 := h.containers[c0.vals[0]!.a.toNat]!
      if c1.len == 0 || c1.vals[0]!.tag != ValueTag.container then none
      else
        let c2 := h.containers[c1.vals[0]!.a.toNat]!
        if c2.len == 0 || c2.vals[0]!.tag != ValueTag.address then none
        else some (h.readBox32 c2.vals[0]!.a)

/-- Extract `address` inside a `UID { id: ID { bytes } }` (possibly behind a ref). -/
def uidAddress (h : Heap) (v : Value) : Option ByteArray :=
  let v0 := if Value.isSlotRef v then (match h.readSlotRef v with | some x => x | none => Value.invalid) else v
  if v0.tag != ValueTag.container then none
  else
    let c1 := h.containers[v0.a.toNat]!
    if c1.len == 0 || c1.vals[0]!.tag != ValueTag.container then none
    else
      let c2 := h.containers[c1.vals[0]!.a.toNat]!
      if c2.len == 0 || c2.vals[0]!.tag != ValueTag.address then none
      else some (h.readBox32 c2.vals[0]!.a)

/-- Extract `address` inside an `ID { bytes }` (possibly behind a ref). -/
def idStructAddress (h : Heap) (v : Value) : Option ByteArray :=
  let v0 := if Value.isSlotRef v then (match h.readSlotRef v with | some x => x | none => Value.invalid) else v
  if v0.tag != ValueTag.container then none
  else
    let c := h.containers[v0.a.toNat]!
    if c.len == 0 || c.vals[0]!.tag != ValueTag.address then none
    else some (h.readBox32 c.vals[0]!.a)

-- ============================================================================
-- `TyArgInfo` (Unified Type Argument Descriptor for VM & Direct Native Calls)
-- ============================================================================

structure TyArgInfo where
  tagBcs : ByteArray           -- defining IDs (`type_to_type_tag`)
  runtimeTagBcs : ByteArray    -- original IDs (`type_to_runtime_type_tag`)
  hasLayout : Bool             -- false when `type_to_type_layout` hit VM limits
  hasAnnotated : Bool          -- false when `type_to_fully_annotated_layout` is null
  layout : MoveLayout          -- traversal layout (with `isUid` populated when `hasAnnotated`)
  typeSize : UInt64            -- legacy `Type::size` (= `TypeTag::node_count`)
  tagAbstractSize : UInt64     -- `TypeTag::abstract_size_for_gas_metering`
  structAbstractSize : UInt64  -- `StructTag::abstract_size_for_gas_metering` (valid if `isStruct`)
  isStruct : Bool
  layoutNodes : UInt64 := 0    -- Protocol 143 expanded layout node count (`0` => fallback to `layout.size`)
  deriving Inhabited

/-- Expanded runtime layout node count of `TyArgInfo` for Protocol 143 `layout_node_cost`. -/
def TyArgInfo.effectiveLayoutNodes (t : TyArgInfo) : UInt64 :=
  if t.layoutNodes != 0 then t.layoutNodes
  else if t.layout.size > 0 then t.layout.size.toUInt64
  else 1

def TyArgInfo.fromBcs (tagBcs runtimeTagBcs : ByteArray)
    (hasLayout hasAnnotated : Bool) (layout : MoveLayout) : TyArgInfo :=
  let ins := inspectTypeTagRec tagBcs 0 0
  let isSt := tagBcs.size > 0 && tagBcs[0]! == 7
  let structAbs := if isSt && ins.absSize >= 24 then ins.absSize - 24 else 0
  let rtag := if runtimeTagBcs.size == 0 then tagBcs else runtimeTagBcs
  let ln := if layout.size > 0 then layout.size.toUInt64 else 1
  ⟨tagBcs, rtag, hasLayout, hasAnnotated, layout, ins.typeSize, ins.absSize, structAbs, isSt, ln⟩

def TyArgInfo.fromRuntimeType (l : Loader) (t : RuntimeType) (maxDepth maxNodes : Nat)
    (legacyLayoutCount : Bool) : TyArgInfo :=
  let tagBcs := Loader.encodeTypeTagBcs l t false
  let rtagBcs := Loader.encodeTypeTagBcs l t true
  let fits := Loader.layoutFits l t maxDepth maxNodes legacyLayoutCount
  let lay := match buildLayoutFromRT l t with | some ml => ml | none => #[]
  let info := TyArgInfo.fromBcs tagBcs rtagBcs fits fits lay
  { info with layoutNodes := Loader.typeLayoutNodes l t }

def TyArgInfo.structTagBcs (t : TyArgInfo) : ByteArray :=
  if t.isStruct && t.tagBcs.size > 1 then t.tagBcs.extract 1 t.tagBcs.size else ByteArray.empty

-- ============================================================================
-- Owners, Storage World, and ObjectRuntime Entries
-- ============================================================================

inductive Owner where
  | address (addr : ByteArray)
  | object (addr : ByteArray)
  | shared (initialSharedVersion : UInt64)
  | immutable
  | consensus (startVersion : UInt64) (owner : ByteArray)
  | party (rawBcs : ByteArray)
  deriving Inhabited

def Owner.encodeBcs (o : Owner) : ByteArray :=
  match o with
  | .address a => (ByteArray.empty.push 0) ++ a
  | .object a => (ByteArray.empty.push 1) ++ a
  | .shared v => Fast.push64 (ByteArray.empty.push 2) v
  | .immutable => ByteArray.empty.push 3
  | .consensus start a => (Fast.push64 (ByteArray.empty.push 4) start) ++ a
  | .party raw => raw

def Owner.decodeBcsAt (b : ByteArray) (pos : Nat) : Option (Owner × Nat) :=
  if pos >= b.size then none
  else
    let tag := b[pos]!
    let p := pos + 1
    if tag == 0 then
      if p + 32 > b.size then none else some (.address (b.extract p (p + 32)), p + 32)
    else if tag == 1 then
      if p + 32 > b.size then none else some (.object (b.extract p (p + 32)), p + 32)
    else if tag == 2 then
      if p + 8 > b.size then none else some (.shared (Fast.le64 b p), p + 8)
    else if tag == 3 then
      some (.immutable, p)
    else if tag == 4 then
      if p + 40 > b.size then none
      else some (.consensus (Fast.le64 b p) (b.extract (p + 8) (p + 40)), p + 40)
    else
      -- Party or unknown owner tag: preserve raw bytes to end
      some (.party (b.extract pos b.size), b.size)

def Owner.decodeBcs (b : ByteArray) : Option Owner :=
  match Owner.decodeBcsAt b 0 with
  | some (o, p) => if p == b.size then some o else none
  | none => none

def Owner.sameAs (newOwner oldOwner : Owner) : Bool :=
  match newOwner, oldOwner with
  | .shared _, .shared _ => true
  | .consensus _ a, .consensus _ b => idEq a b
  | .address a, .address b => idEq a b
  | .object a, .object b => idEq a b
  | .immutable, .immutable => true
  | _, _ => false

def Owner.isShared (o : Owner) : Bool :=
  match o with
  | .shared _ => true
  | _ => false

structure StoredObject where
  id : ByteArray
  owner : Owner
  version : UInt64
  previousTransaction : ByteArray
  storageRebate : UInt64
  digest : ByteArray
  isMove : Bool
  typeTagBcs : ByteArray   -- TypeTag BCS (starting with 7 for StructTag)
  contents : ByteArray     -- Move BCS contents
  deriving Inhabited

structure StoredPackage where
  id : ByteArray
  version : UInt64
  originalId : ByteArray
  size : UInt64
  deriving Inhabited

structure SettledBalance where
  owner : ByteArray
  typeTagBcs : ByteArray
  amountLo : UInt64
  amountHi : UInt64
  deriving Inhabited

structure InputObject where
  id : ByteArray
  version : UInt64
  owner : Owner
  containedUids : Array ByteArray
  deriving Inhabited

inductive CacheInfo where
  | cachedObject
  | cachedValue
  | loaded (bcsLen : Option UInt64)
  deriving Inhabited

structure ChildObject where
  id : ByteArray
  owner : ByteArray
  typeTagBcs : ByteArray
  layout : MoveLayout
  exists_ : Bool
  rootIdx : Nat
  hasFp : Bool
  fpOwner : ByteArray
  fpTypeTagBcs : ByteArray
  fpBcs : ByteArray
  dirty : Bool
  deriving Inhabited

structure Transfer where
  id : ByteArray
  owner : Owner
  typeTagBcs : ByteArray
  bcs : ByteArray
  deriving Inhabited

structure Event where
  typeTagBcs : ByteArray
  bcs : ByteArray
  deriving Inhabited

structure AccEvent where
  accumulatorId : ByteArray
  action : UInt8           -- 0 = merge, 1 = split
  targetAddr : ByteArray
  targetTypeTagBcs : ByteArray
  isEventRef : Bool
  val : UInt64
  deriving Inhabited

structure LoadedMeta where
  id : ByteArray
  version : UInt64
  digest : ByteArray
  storageRebate : UInt64
  owner : Owner
  previousTransaction : ByteArray
  deriving Inhabited

structure AccTotal where
  addr : ByteArray
  typeTagBcs : ByteArray
  lo : UInt64
  hi : UInt64
  deriving Inhabited

structure FundsEntry where
  addr : ByteArray
  typeTagBcs : ByteArray
  avail : U256
  queried : Bool
  deriving Inhabited

structure ConfigSetting where
  name : ByteArray
  config : ByteArray
  typeTagBcs : ByteArray
  val : Value
  deriving Inhabited

structure ScratchEntry where
  key : ByteArray
  runtimeTagBcs : ByteArray
  val : Value
  layout : MoveLayout
  hasLayout : Bool
  alive : Bool
  deriving Inhabited

structure CachedObjEntry where
  id : ByteArray
  obj : Option StoredObject
  deriving Inhabited

structure TransferSlot where
  alive : Bool
  val : Transfer
  deriving Inhabited

structure IdOwnerEntry where
  id : ByteArray
  owner : Owner
  deriving Inhabited

structure IdU64Entry where
  id : ByteArray
  val : UInt64
  deriving Inhabited

structure IdPairEntry where
  id : ByteArray
  parent : ByteArray
  deriving Inhabited

-- ============================================================================
-- `ObjectRuntime` State
-- ============================================================================

structure MissedObject where
  id : ByteArray
  versionBound : UInt64
  exactVersion : Bool
  deriving Inhabited

structure ObjectRuntime where
  isMetered : Bool
  epoch : UInt64
  -- Preloaded storage world (for child objects, received, packages, balances, clock)
  worldObjKeys : Array ByteArray
  worldObjs : Array StoredObject
  worldObjIndex : IdIndex
  worldPackages : Array StoredPackage
  worldBalances : Array SettledBalance
  clockBytes : Option ByteArray
  -- Input & tracking maps
  inputKeys : Array ByteArray
  inputOwners : Array Owner
  inputIndex : IdIndex
  rootVerKeys : Array ByteArray
  rootVers : Array UInt64
  rootVerIndex : IdIndex
  wrappedKeys : Array ByteArray
  wrappedParents : Array ByteArray
  wrappedIndex : IdIndex
  -- Child object cache & store
  cachedKeys : Array ByteArray
  cachedEntries : Array CachedObjEntry
  cachedIndex : IdIndex
  storeKeys : Array ByteArray
  storeEntries : Array ChildObject
  storeAlive : Array Bool
  storeCount : Nat
  storeIndex : IdIndex
  configCache : Array ConfigSetting
  -- IDs, transfers, events, accumulators
  newIds : IdSet
  generatedIds : IdSet
  deletedIds : IdSet
  transferKeys : Array ByteArray
  transferSlots : Array TransferSlot
  transferAlive : Array Bool
  transferCount : Nat
  transferIndex : IdIndex
  events : Array Event
  accEvents : Array AccEvent
  totalEventsSize : UInt64
  totalEventsEmitted : UInt64
  receivedKeys : Array ByteArray
  receivedEntries : Array LoadedMeta
  receivedIndex : IdIndex
  settlementInputSui : UInt64
  settlementOutputSui : UInt64
  mergeTotals : Array AccTotal
  splitTotals : Array AccTotal
  funds : Array FundsEntry
  clockRootIdx : Option Nat
  -- Scratch pad
  scratchKeys : Array ByteArray
  scratchEntries : Array ScratchEntry
  scratchAlive : Array Bool
  scratchCount : Nat
  scratchIndex : IdIndex
  -- Legacy dirty write watch (`ev < 3` or `!minimize_child_object_mutations`)
  watchedRoots : Array Nat
  watchedCids : Array (Nat × Nat)
  -- World-store misses recorded for on-demand verified historical fetch
  missedObjects : Array MissedObject
  missedBalances : Array (ByteArray × ByteArray)
  -- Protocol 144 (`object_runtime_max_loaded_child_value_size`): cumulative abstract size of
  -- child values loaded from storage.
  loadedChildValueSize : UInt64 := 0
  deriving Inhabited

def ObjectRuntime.empty (epoch : UInt64) (isMetered : Bool) : ObjectRuntime :=
  ⟨isMetered, epoch,
   #[], #[], IdIndex.empty, #[], #[], none,
   #[], #[], IdIndex.empty,
   #[], #[], IdIndex.empty,
   #[], #[], IdIndex.empty,
   #[], #[], IdIndex.empty,
   #[], #[], #[], 0, IdIndex.empty,
   #[],
   IdSet.empty, IdSet.empty, IdSet.empty,
   #[], #[], #[], 0, IdIndex.empty,
   #[], #[], 0, 0,
   #[], #[], IdIndex.empty,
   0, 0,
   #[], #[], #[], none,
   #[], #[], #[], 0, IdIndex.empty,
   #[], #[],
   #[], #[], 0⟩

def ObjectRuntime.recordMissedObject (rt : ObjectRuntime) (id : ByteArray) (verBound : UInt64)
    (exact : Bool) : ObjectRuntime := Id.run do
  for i in [0:rt.missedObjects.size] do
    let m := rt.missedObjects[i]!
    if idEq m.id id && m.versionBound == verBound && m.exactVersion == exact then
      return rt
  return { rt with missedObjects := rt.missedObjects.push ⟨id, verBound, exact⟩ }

def ObjectRuntime.recordMissedBalance (rt : ObjectRuntime) (owner tyBcs : ByteArray) : ObjectRuntime := Id.run do
  for i in [0:rt.missedBalances.size] do
    let (o, t) := rt.missedBalances[i]!
    if idEq o owner && idEq t tyBcs then
      return rt
  return { rt with missedBalances := rt.missedBalances.push (owner, tyBcs) }

-- ============================================================================
-- World Setup Helpers
-- ============================================================================

def ObjectRuntime.addWorldObject (rt : ObjectRuntime) (obj : StoredObject) : ObjectRuntime :=
  match rt.worldObjIndex.findWithKeys rt.worldObjKeys obj.id with
  | some ei => { rt with worldObjs := rt.worldObjs.set! ei obj }
  | none =>
    let ei := rt.worldObjKeys.size
    let ks := rt.worldObjKeys.push obj.id
    let os := rt.worldObjs.push obj
    let idx := rt.worldObjIndex.putAllAlive ks obj.id ei
    { rt with worldObjKeys := ks, worldObjs := os, worldObjIndex := idx }

def ObjectRuntime.addWorldPackage (rt : ObjectRuntime) (pkg : StoredPackage) : ObjectRuntime :=
  { rt with worldPackages := rt.worldPackages.push pkg }

def ObjectRuntime.addWorldBalance (rt : ObjectRuntime) (bal : SettledBalance) : ObjectRuntime :=
  { rt with worldBalances := rt.worldBalances.push bal }

def ObjectRuntime.setClockBytes (rt : ObjectRuntime) (b : Option ByteArray) : ObjectRuntime :=
  { rt with clockBytes := b }

def ObjectRuntime.putRootVersion (rt : ObjectRuntime) (id : ByteArray) (ver : UInt64) : ObjectRuntime :=
  match rt.rootVerIndex.findWithKeys rt.rootVerKeys id with
  | some ei => { rt with rootVers := rt.rootVers.set! ei ver }
  | none =>
    let ei := rt.rootVerKeys.size
    let ks := rt.rootVerKeys.push id
    let vs := rt.rootVers.push ver
    let idx := rt.rootVerIndex.putAllAlive ks id ei
    { rt with rootVerKeys := ks, rootVers := vs, rootVerIndex := idx }

def ObjectRuntime.getRootVersion (rt : ObjectRuntime) (id : ByteArray) : Option UInt64 :=
  match rt.rootVerIndex.findWithKeys rt.rootVerKeys id with
  | some ei => some rt.rootVers[ei]!
  | none => none

def ObjectRuntime.putWrapped (rt : ObjectRuntime) (child parent : ByteArray) : ObjectRuntime :=
  match rt.wrappedIndex.findWithKeys rt.wrappedKeys child with
  | some ei => { rt with wrappedParents := rt.wrappedParents.set! ei parent }
  | none =>
    let ei := rt.wrappedKeys.size
    let ks := rt.wrappedKeys.push child
    let ps := rt.wrappedParents.push parent
    let idx := rt.wrappedIndex.putAllAlive ks child ei
    { rt with wrappedKeys := ks, wrappedParents := ps, wrappedIndex := idx }

def ObjectRuntime.putInputOwner (rt : ObjectRuntime) (id : ByteArray) (owner : Owner) : ObjectRuntime :=
  match rt.inputIndex.findWithKeys rt.inputKeys id with
  | some ei => { rt with inputOwners := rt.inputOwners.set! ei owner }
  | none =>
    let ei := rt.inputKeys.size
    let ks := rt.inputKeys.push id
    let os := rt.inputOwners.push owner
    let idx := rt.inputIndex.putAllAlive ks id ei
    { rt with inputKeys := ks, inputOwners := os, inputIndex := idx }

def ObjectRuntime.inputOwner (rt : ObjectRuntime) (id : ByteArray) : Option Owner :=
  match rt.inputIndex.findWithKeys rt.inputKeys id with
  | some ei => some rt.inputOwners[ei]!
  | none => none

def ObjectRuntime.addInput (rt0 : ObjectRuntime) (inp : InputObject) : ObjectRuntime := Id.run do
  let mut rt := rt0.putInputOwner inp.id inp.owner
  for i in [0:inp.containedUids.size] do
    let u := inp.containedUids[i]!
    rt := rt.putRootVersion u inp.version
    if !(idEq u inp.id) then
      rt := rt.putWrapped u inp.id
  return rt

-- ============================================================================
-- Protocol Limit Helpers & Framework Object Check
-- ============================================================================

def execVer (pv : Nat) : UInt64 :=
  match (Sui.Protocol.execLimits pv).executionVersion with | some v => v | none => 0

def legacyDirty (pv : Nat) : Bool :=
  let ev := execVer pv
  let minMut := match Sui.Protocol.lookupFeature pv "minimize_child_object_mutations" with | some b => b | none => false
  ev < 3 || !minMut

def frameworkObjects : Array Nat := #[0x5, 0x6, 0x7, 0x8, 0x403, 0x9, 0xacc, 0xc, 0xd, 0xa, 0xfa]

def isFrameworkObject (id : ByteArray) (pv : Nat) : Bool := Id.run do
  if id.size != 32 then return false
  for i in [0:30] do
    if id[i]! != 0 then return false
  let short := id[30]!.toNat * 256 + id[31]!.toNat
  let ev := (execVer pv).toNat
  let lim :=
    if ev == 0 then 2
    else if ev == 1 then 3
    else if ev == 2 then 5
    else if ev == 3 then 10
    else frameworkObjects.size
  for i in [0:lim] do
    if frameworkObjects[i]! == short then return true
  return false

private def rtLimitNewIds (rt : ObjectRuntime) (pv : Nat) : Option UInt64 :=
  let lim := Sui.Protocol.execLimits pv
  if rt.isMetered then some lim.maxNumNewMoveObjectIds else lim.maxNumNewMoveObjectIdsSystemTx

private def rtLimitDelIds (rt : ObjectRuntime) (pv : Nat) : Option UInt64 :=
  let lim := Sui.Protocol.execLimits pv
  if rt.isMetered then some lim.maxNumDeletedMoveObjectIds else lim.maxNumDeletedMoveObjectIdsSystemTx

private def rtLimitCached (rt : ObjectRuntime) (pv : Nat) : Option UInt64 :=
  let lim := Sui.Protocol.execLimits pv
  if rt.isMetered then some lim.objectRuntimeMaxNumCachedObjects else lim.objectRuntimeMaxNumCachedObjectsSystemTx

private def rtLimitStore (rt : ObjectRuntime) (pv : Nat) : Option UInt64 :=
  let lim := Sui.Protocol.execLimits pv
  if rt.isMetered then some lim.objectRuntimeMaxNumStoreEntries else lim.objectRuntimeMaxNumStoreEntriesSystemTx

-- ============================================================================
-- IDs: newId, newIdFromHash, deleteId
-- ============================================================================

def ObjectRuntime.newId (rt : ObjectRuntime) (pv : Nat) (id : ByteArray) : ObjectRuntime × Option RtError :=
  match rtLimitNewIds rt pv with
  | some l =>
    if rt.newIds.count.toUInt64 >= l then (rt, some (RtError.mem Mem.NEW_ID_COUNT))
    else
      let (del1, wasDel) := rt.deletedIds.remove id
      if wasDel then ({ rt with deletedIds := del1 }, none)
      else
        let mv := execVer pv < 2
        ({ rt with generatedIds := rt.generatedIds.insert id false, newIds := rt.newIds.insert id mv }, none)
  | none =>
    let (del1, wasDel) := rt.deletedIds.remove id
    if wasDel then ({ rt with deletedIds := del1 }, none)
    else
      let mv := execVer pv < 2
      ({ rt with generatedIds := rt.generatedIds.insert id false, newIds := rt.newIds.insert id mv }, none)

def ObjectRuntime.newIdFromHash (rt0 : ObjectRuntime) (pv : Nat) (parent id : ByteArray) : ObjectRuntime × Option RtError :=
  let (rt1, err) := rt0.newId pv id
  match err with
  | some e => (rt1, some e)
  | none =>
    match rt1.getRootVersion parent with
    | none => (rt1, none)
    | some rv =>
      match rt1.getRootVersion id with
      | some _ => (rt1, none)
      | none => (rt1.putRootVersion id rv, none)

def ObjectRuntime.deleteId (rt : ObjectRuntime) (pv : Nat) (id : ByteArray) : ObjectRuntime × Option RtError :=
  match rtLimitDelIds rt pv with
  | some l =>
    if rt.deletedIds.count.toUInt64 >= l then (rt, some (RtError.mem Mem.DELETED_ID_COUNT))
    else
      let (new1, wasNew) := rt.newIds.remove id
      if wasNew then ({ rt with newIds := new1 }, none)
      else
        let mv := execVer pv < 2
        ({ rt with deletedIds := rt.deletedIds.insert id mv }, none)
  | none =>
    let (new1, wasNew) := rt.newIds.remove id
    if wasNew then ({ rt with newIds := new1 }, none)
    else
      let mv := execVer pv < 2
      ({ rt with deletedIds := rt.deletedIds.insert id mv }, none)

-- ============================================================================
-- Clock (`clock::native_borrow`, v142)
-- ============================================================================

structure ClockBorrowRes where
  rt : ObjectRuntime
  heap : Heap
  rootIdx : Nat
  err : Option RtError
  deriving Inhabited

def ObjectRuntime.borrowClock (rt : ObjectRuntime) (h : Heap) : ClockBorrowRes :=
  match rt.clockRootIdx with
  | some ri => ⟨rt, h, ri, none⟩
  | none =>
    match rt.clockBytes with
    | none => ⟨rt, h, 0, some RtError.invariant⟩
    | some contents =>
      if contents.size != 40 then ⟨rt, h, 0, some RtError.deserRes⟩
      else
        let ra := h.allocAddress (contents.extract 0 32)
        let rId := ra.heap.allocStruct #[ra.val]
        let rUid := rId.heap.allocStruct #[rId.val]
        let ts := Value.mkU64 (Fast.le64 contents 32)
        let rClk := rUid.heap.allocStruct #[rUid.val, ts]
        let rRoot := rClk.heap.allocRoot rClk.val
        let ri := rRoot.idx.toNat
        ⟨{ rt with clockRootIdx := some ri }, rRoot.heap, ri, none⟩

-- ============================================================================
-- Transfers
-- ============================================================================

inductive TransferResult where
  | new
  | sameOwner
  | ownerChanged
  deriving Inhabited

private def ObjectRuntime.putTransfer (rt : ObjectRuntime) (tr : Transfer) (moveToBack : Bool) : ObjectRuntime :=
  match rt.transferIndex.findWithKeys rt.transferKeys tr.id with
  | some ei =>
    if !moveToBack then
      { rt with transferSlots := rt.transferSlots.set! ei ⟨true, tr⟩ }
    else
      let slots0 := rt.transferSlots.set! ei ⟨false, rt.transferSlots[ei]!.val⟩
      let alive0 := rt.transferAlive.set! ei false
      let idx0 := rt.transferIndex.remove rt.transferKeys tr.id
      let newEi := rt.transferKeys.size
      let ks1 := rt.transferKeys.push tr.id
      let slots1 := slots0.push ⟨true, tr⟩
      let alive1 := alive0.push true
      let idx1 := idx0.put ks1 alive1 tr.id newEi
      { rt with transferKeys := ks1, transferSlots := slots1, transferAlive := alive1, transferIndex := idx1 }
  | none =>
    let newEi := rt.transferKeys.size
    let ks1 := rt.transferKeys.push tr.id
    let slots1 := rt.transferSlots.push ⟨true, tr⟩
    let alive1 := rt.transferAlive.push true
    let idx1 := rt.transferIndex.put ks1 alive1 tr.id newEi
    { rt with transferKeys := ks1, transferSlots := slots1, transferAlive := alive1,
              transferCount := rt.transferCount + 1, transferIndex := idx1 }

structure DoTransferRes where
  rt : ObjectRuntime
  result : TransferResult
  err : Option RtError
  deriving Inhabited

def ObjectRuntime.transfer (rt0 : ObjectRuntime) (pv : Nat) (owner : Owner) (id typeTagBcs bcs : ByteArray)
    (endOfTx : Bool) : DoTransferRes := Id.run do
  let fw := isFrameworkObject id pv
  let mut rt := rt0
  let mut res := TransferResult.ownerChanged
  if rt.newIds.contains id then
    res := .new
  else
    match rt.inputOwner id with
    | some prev => res := if owner.sameAs prev then .sameOwner else .ownerChanged
    | none =>
      if fw then
        if execVer pv > 0 then
          rt := { rt with newIds := rt.newIds.insert id false, generatedIds := rt.generatedIds.insert id false }
        res := .new
      else
        res := .ownerChanged
  if endOfTx then
    match res with
    | .ownerChanged => return ⟨rt, res, some RtError.invariant⟩
    | _ => ()
  let lim := Sui.Protocol.execLimits pv
  if rt.isMetered && !fw && !endOfTx then
    if rt.transferCount.toUInt64 >= lim.maxNumTransferredMoveObjectIds then
      return ⟨rt, res, some (RtError.mem Mem.TRANSFER_ID_COUNT)⟩
  else
    match lim.maxNumTransferredMoveObjectIdsSystemTx with
    | some l =>
      if rt.transferCount.toUInt64 >= l then
        return ⟨rt, res, some (RtError.mem Mem.TRANSFER_ID_COUNT)⟩
    | none => ()
  let mv := execVer pv < 2
  rt := rt.putTransfer ⟨id, owner, typeTagBcs, bcs⟩ mv
  return ⟨rt, res, none⟩

-- ============================================================================
-- Events, Accumulators & Funds
-- ============================================================================

def ObjectRuntime.emitEvent (rt : ObjectRuntime) (pv : Nat) (typeTagBcs bcs : ByteArray) : ObjectRuntime × Option RtError :=
  let maxEv := (Sui.Protocol.execLimits pv).maxNumEventEmit
  if rt.events.size.toUInt64 >= maxEv then
    (rt, some (RtError.mem Mem.EVENT_COUNT))
  else
    ({ rt with events := rt.events.push ⟨typeTagBcs, bcs⟩, totalEventsEmitted := rt.totalEventsEmitted + 1 }, none)

private def findAccTotal (arr : Array AccTotal) (addr tyBcs : ByteArray) : Option Nat := Id.run do
  for i in [0:arr.size] do
    let e := arr[i]!
    if idEq e.addr addr && idEq e.typeTagBcs tyBcs then return some i
  return none

private def findFunds (arr : Array FundsEntry) (addr tyBcs : ByteArray) : Option Nat := Id.run do
  for i in [0:arr.size] do
    let e := arr[i]!
    if idEq e.addr addr && idEq e.typeTagBcs tyBcs then return some i
  return none

def ObjectRuntime.emitAccumulatorEvent (rt0 : ObjectRuntime) (pv : Nat) (accId : ByteArray) (action : UInt8)
    (targetAddr targetTypeTagBcs : ByteArray) (isEventRef : Bool) (val : UInt64) : ObjectRuntime × Option RtError := Id.run do
  match (Sui.Protocol.execLimits pv).maxNumAccumulatorEvents with
  | some maxAcc =>
    if rt0.accEvents.size.toUInt64 >= maxAcc then
      return (rt0, some (RtError.mem Mem.ACCUMULATOR_EVENT_COUNT))
  | none => ()
  let mut rt := rt0
  if !isEventRef then
    -- Overflow check: cumulative merge/split total per (target, ty) must fit in u64!
    let totals := if action == 0 then rt.mergeTotals else rt.splitTotals
    let cur := match findAccTotal totals targetAddr targetTypeTagBcs with
      | some idx => (totals[idx]!.lo, totals[idx]!.hi)
      | none => (0, 0)
    let sum := u128Add cur.1 cur.2 val 0
    if !sum.ok || sum.hi != 0 then
      return (rt, some RtError.arith)
    let totals1 := match findAccTotal totals targetAddr targetTypeTagBcs with
      | some idx => totals.set! idx ⟨targetAddr, targetTypeTagBcs, sum.lo, sum.hi⟩
      | none => totals.push ⟨targetAddr, targetTypeTagBcs, sum.lo, sum.hi⟩
    rt := if action == 0 then { rt with mergeTotals := totals1 } else { rt with splitTotals := totals1 }
    let checkWithdraw := match Sui.Protocol.lookupFeature pv "check_object_funds_withdraw_in_execution" with | some b => b | none => false
    if action == 0 && checkWithdraw then
      match findFunds rt.funds targetAddr targetTypeTagBcs with
      | some idx =>
        let fe := rt.funds[idx]!
        let addRes := u256Add fe.avail ⟨val, 0, 0, 0⟩
        if !addRes.ok then return (rt, some RtError.arith)
        rt := { rt with funds := rt.funds.set! idx { fe with avail := addRes.val } }
      | none =>
        rt := { rt with funds := rt.funds.push ⟨targetAddr, targetTypeTagBcs, ⟨val, 0, 0, 0⟩, false⟩ }
  rt := { rt with accEvents := rt.accEvents.push ⟨accId, action, targetAddr, targetTypeTagBcs, isEventRef, val⟩ }
  return (rt, none)

def ObjectRuntime.fundsNeedsStoreRead (rt : ObjectRuntime) (owner tyBcs : ByteArray) (amount : U256) : Bool :=
  match findFunds rt.funds owner tyBcs with
  | none => u256Cmp u256Zero amount == 0
  | some idx =>
    let fe := rt.funds[idx]!
    u256Cmp fe.avail amount == 0 && !fe.queried

inductive FundsSufficiency where
  | sufficient
  | insufficient
  | overflow
  | loadError
  deriving Inhabited

def ObjectRuntime.lookupWorldBalanceOpt (rt : ObjectRuntime) (owner tyBcs : ByteArray) : Option (UInt64 × UInt64) := Id.run do
  for i in [0:rt.worldBalances.size] do
    let b := rt.worldBalances[i]!
    if idEq b.owner owner && idEq b.typeTagBcs tyBcs then
      return some (b.amountLo, b.amountHi)
  return none

def ObjectRuntime.lookupWorldBalance (rt : ObjectRuntime) (owner tyBcs : ByteArray) : UInt64 × UInt64 :=
  match rt.lookupWorldBalanceOpt owner tyBcs with
  | some p => p
  | none => (0, 0)

def ObjectRuntime.checkFundsSufficiency (rt0 : ObjectRuntime) (owner tyBcs : ByteArray)
    (amount : U256) : ObjectRuntime × FundsSufficiency := Id.run do
  let mut rt := rt0
  let mut idx : Nat := 0
  match findFunds rt.funds owner tyBcs with
  | some i => idx := i
  | none =>
    idx := rt.funds.size
    rt := { rt with funds := rt.funds.push ⟨owner, tyBcs, u256Zero, false⟩ }
  let mut fe := rt.funds[idx]!
  if u256Cmp fe.avail amount == 0 && !fe.queried then
    let mut sLo : UInt64 := 0
    let mut sHi : UInt64 := 0
    match rt.lookupWorldBalanceOpt owner tyBcs with
    | some p =>
      sLo := p.1
      sHi := p.2
    | none =>
      rt := rt.recordMissedBalance owner tyBcs
    let sum := u256Add fe.avail ⟨sLo, sHi, 0, 0⟩
    if !sum.ok then
      return (rt, .overflow)
    fe := { fe with avail := sum.val, queried := true }
    rt := { rt with funds := rt.funds.set! idx fe }
  if u256Cmp fe.avail amount >= 1 then
    let sub := u256Sub fe.avail amount
    rt := { rt with funds := rt.funds.set! idx { fe with avail := sub.val } }
    return (rt, .sufficient)
  return (rt, .insufficient)

def ObjectRuntime.recordSettlement (rt : ObjectRuntime) (inputSui outputSui : UInt64) : ObjectRuntime :=
  { rt with settlementInputSui := rt.settlementInputSui + inputSui,
            settlementOutputSui := rt.settlementOutputSui + outputSui }

-- ============================================================================
-- Child Object Store, Receive, Config, Package
-- ============================================================================

private def ObjectRuntime.fetchUnbounded (rt : ObjectRuntime) (parent child : ByteArray)
    (upper : UInt64) (hadRoot : Bool) : Option StoredObject × Option RtError :=
  match rt.worldObjIndex.findWithKeys rt.worldObjKeys child with
  | none => (none, none)
  | some ei =>
    let o := rt.worldObjs[ei]!
    if !hadRoot then (none, some RtError.storage)
    else
      match o.owner with
      | .object own =>
        if !(idEq own parent) || o.version > upper || !o.isMove then (none, some RtError.storage)
        else (some o, none)
      | _ => (none, some RtError.storage)

private structure FromStoreRes where
  rt : ObjectRuntime
  info : CacheInfo
  obj : Option StoredObject
  err : Option RtError
  deriving Inhabited

private def ObjectRuntime.fromStore (rt : ObjectRuntime) (pv : Nat) (parent child : ByteArray) : FromStoreRes :=
  let count := rt.cachedKeys.size
  let rvOpt := rt.getRootVersion parent
  match rt.cachedIndex.findWithKeys rt.cachedKeys child with
  | some ei => ⟨rt, .cachedObject, rt.cachedEntries[ei]!.obj, none⟩
  | none =>
    let upper := match rvOpt with | some v => v | none => 0
    let (objOpt, errOpt) := rt.fetchUnbounded parent child upper rvOpt.isSome
    match errOpt with
    | some e =>
      let rt1 := if rvOpt.isSome then rt.recordMissedObject child upper false else rt
      ⟨rt1, .cachedObject, none, some e⟩
    | none =>
      let overLim : Bool := match rtLimitCached rt pv with
        | some l => if count.toUInt64 >= l then true else false
        | none => false
      if overLim then ⟨rt, .cachedObject, none, some (RtError.mem Mem.CACHE)⟩
      else
        let ei := rt.cachedKeys.size
        let ks1 := rt.cachedKeys.push child
        let es1 := rt.cachedEntries.push ⟨child, objOpt⟩
        let idx1 := rt.cachedIndex.putAllAlive ks1 child ei
        let rtBase := { rt with cachedKeys := ks1, cachedEntries := es1, cachedIndex := idx1 }
        let rt1 := if objOpt.isNone then rtBase.recordMissedObject child upper false else rtBase
        let bcsLen := match objOpt with | some o => some o.contents.size.toUInt64 | none => none
        ⟨rt1, .loaded bcsLen, objOpt, none⟩

structure ChildExistsRes where
  rt : ObjectRuntime
  info : CacheInfo
  exists_ : Bool
  err : Option RtError
  deriving Inhabited

def ObjectRuntime.childExists (rt : ObjectRuntime) (pv : Nat) (parent child : ByteArray) : ChildExistsRes :=
  match rt.storeIndex.findWithKeys rt.storeKeys child with
  | some ei => ⟨rt, .cachedValue, rt.storeEntries[ei]!.exists_, none⟩
  | none =>
    let r := rt.fromStore pv parent child
    ⟨r.rt, r.info, r.obj.isSome, r.err⟩

def ObjectRuntime.childExistsWithType (rt : ObjectRuntime) (pv : Nat) (parent child tyBcs : ByteArray) : ChildExistsRes :=
  match rt.storeIndex.findWithKeys rt.storeKeys child with
  | some ei =>
    let c := rt.storeEntries[ei]!
    ⟨rt, .cachedValue, c.exists_ && idEq c.typeTagBcs tyBcs, none⟩
  | none =>
    let r := rt.fromStore pv parent child
    let ok := match r.obj with | some o => idEq o.typeTagBcs tyBcs | none => false
    ⟨r.rt, r.info, ok, r.err⟩

inductive FetchKind where
  | loaded
  | mismatched
  | err
  deriving Inhabited

structure FetchRes where
  kind : FetchKind
  rt : ObjectRuntime
  heap : Heap
  info : CacheInfo
  childIdx : Nat
  err : RtError
  deriving Inhabited

def ObjectRuntime.getOrFetch (rt0 : ObjectRuntime) (h0 : Heap) (pv : Nat)
    (parent child tyBcs : ByteArray) (layout annLayout : MoveLayout) : FetchRes := Id.run do
  let entries := rt0.storeCount
  match rt0.storeIndex.findWithKeys rt0.storeKeys child with
  | some ei =>
    let c := rt0.storeEntries[ei]!
    if !(idEq c.typeTagBcs tyBcs) then
      return ⟨.mismatched, rt0, h0, .cachedValue, 0, RtError.invariant⟩
    return ⟨.loaded, rt0, h0, .cachedValue, ei, RtError.invariant⟩
  | none =>
    let fr := rt0.fromStore pv parent child
    match fr.err with
    | some e => return ⟨.err, fr.rt, h0, fr.info, 0, e⟩
    | none =>
      let mut rt := fr.rt
      let mut h := h0
      let mut co : ChildObject := ⟨child, parent, tyBcs, layout, false, 0, false, ByteArray.empty, ByteArray.empty, ByteArray.empty, false⟩
      match fr.obj with
      | some o =>
        if !(idEq o.typeTagBcs tyBcs) then
          return ⟨.mismatched, rt, h, fr.info, 0, RtError.invariant⟩
        match layoutDeserialize h layout o.contents with
        | none => return ⟨.err, rt, h, fr.info, 0, RtError.deserRes⟩
        | some hv =>
          h := hv.heap
          if hv.val.tag != ValueTag.container || h.containers[hv.val.a.toNat]!.kind != ContainerKind.struct_ then
            return ⟨.err, rt, h, fr.info, 0, RtError.storage⟩
          let mut nextLoadedSz := rt.loadedChildValueSize
          if rt.isMetered then
            match Sui.Protocol.objectRuntimeMaxLoadedChildValueSize pv with
            | some lim =>
              let sz := modernAbstractSize h hv.val
              let total := u64AddSat rt.loadedChildValueSize sz
              if total > lim then
                return ⟨.err, rt, h, fr.info, 0, RtError.mem Mem.LOADED_CHILD_VALUE_SIZE⟩
              nextLoadedSz := total
            | none => ()
          let rr := h.allocRoot hv.val
          h := rr.heap
          co := ⟨child, parent, tyBcs, layout, true, rr.idx.toNat, true, parent, tyBcs, o.contents, false⟩
          let uids := layoutAllUids h annLayout hv.val
          rt := { rt with loadedChildValueSize := nextLoadedSz }
          match rt.getRootVersion parent with
          | some rv =>
            for i in [0:uids.size] do
              let u := uids[i]!
              rt := rt.putRootVersion u rv
              if !(idEq u child) then
                rt := rt.putWrapped u child
          | none => ()
      | none => ()
      match rtLimitStore rt pv with
      | some l =>
        if entries.toUInt64 >= l then
          return ⟨.err, rt, h, fr.info, 0, RtError.mem Mem.STORE⟩
      | none => ()
      let ei := rt.storeKeys.size
      let ks1 := rt.storeKeys.push child
      let es1 := rt.storeEntries.push co
      let al1 := rt.storeAlive.push true
      let idx1 := rt.storeIndex.put ks1 al1 child ei
      rt := { rt with storeKeys := ks1, storeEntries := es1, storeAlive := al1,
                      storeCount := rt.storeCount + 1, storeIndex := idx1 }
      return ⟨.loaded, rt, h, fr.info, ei, RtError.invariant⟩

def ObjectRuntime.addChild (rt0 : ObjectRuntime) (h0 : Heap) (pv : Nat)
    (parent child tyBcs : ByteArray) (layout : MoveLayout) (v : Value) : ObjectRuntime × Heap × Option RtError := Id.run do
  match rtLimitStore rt0 pv with
  | some l =>
    if rt0.storeCount.toUInt64 >= l then
      return (rt0, h0, some (RtError.mem Mem.STORE))
  | none => ()
  let ev := execVer pv
  if v.tag != ValueTag.container || h0.containers[v.a.toNat]!.kind != ContainerKind.struct_ then
    return (rt0, h0, some RtError.invariant)
  let rr := h0.allocRoot v
  let h1 := rr.heap
  let rootIdx := rr.idx.toNat
  if ev == 0 then
    let prevExisted := match rt0.storeIndex.findWithKeys rt0.storeKeys child with
      | some ei => rt0.storeEntries[ei]!.exists_
      | none => false
    let co : ChildObject := ⟨child, parent, tyBcs, layout, true, rootIdx, false, ByteArray.empty, ByteArray.empty, ByteArray.empty, false⟩
    let rt1 := match rt0.storeIndex.findWithKeys rt0.storeKeys child with
      | some ei => { rt0 with storeEntries := rt0.storeEntries.set! ei co }
      | none =>
        let ei := rt0.storeKeys.size
        let ks1 := rt0.storeKeys.push child
        let es1 := rt0.storeEntries.push co
        let al1 := rt0.storeAlive.push true
        let idx1 := rt0.storeIndex.put ks1 al1 child ei
        { rt0 with storeKeys := ks1, storeEntries := es1, storeAlive := al1,
                   storeCount := rt0.storeCount + 1, storeIndex := idx1 }
    if prevExisted then return (rt1, h1, some RtError.invariant)
    return (rt1, h1, none)

  let mut hasFp := false
  let mut fpOwner := ByteArray.empty
  let mut fpTy := ByteArray.empty
  let mut fpBcs := ByteArray.empty
  let mut readded := false
  let mut rt := rt0
  match rt.storeIndex.findWithKeys rt.storeKeys child with
  | some ei =>
    let prev := rt.storeEntries[ei]!
    let idxRem := rt.storeIndex.remove rt.storeKeys child
    let rtRem := { rt with storeAlive := rt.storeAlive.set! ei false,
                           storeCount := rt.storeCount - 1, storeIndex := idxRem }
    if prev.exists_ then return (rtRem, h1, some RtError.invariant)
    readded := true
    let loadedFmt := match Sui.Protocol.lookupFeature pv "loaded_child_object_format" with | some b => b | none => false
    let loadedFmtTy := match Sui.Protocol.lookupFeature pv "loaded_child_object_format_type" with | some b => b | none => false
    if ev >= 3 || loadedFmt then
      if ev < 3 && !loadedFmtTy && !(idEq prev.typeTagBcs tyBcs) then
        return (rtRem, h1, some RtError.invariant)
      hasFp := prev.hasFp
      fpOwner := prev.fpOwner
      fpTy := prev.fpTypeTagBcs
      fpBcs := prev.fpBcs
    let co : ChildObject := ⟨child, parent, tyBcs, layout, true, rootIdx, hasFp, fpOwner, fpTy, fpBcs, readded && legacyDirty pv⟩
    rt := { rt with storeEntries := rt.storeEntries.set! ei co }
    return (rt, h1, none)
  | none =>
    let co : ChildObject := ⟨child, parent, tyBcs, layout, true, rootIdx, false, ByteArray.empty, ByteArray.empty, ByteArray.empty, false⟩
    let ei := rt.storeKeys.size
    let ks1 := rt.storeKeys.push child
    let es1 := rt.storeEntries.push co
    let al1 := rt.storeAlive.push true
    let idx1 := rt.storeIndex.put ks1 al1 child ei
    rt := { rt with storeKeys := ks1, storeEntries := es1, storeAlive := al1,
                    storeCount := rt.storeCount + 1, storeIndex := idx1 }
    return (rt, h1, none)

def ObjectRuntime.markChildRemoved (rt : ObjectRuntime) (childIdx : Nat) : ObjectRuntime :=
  let c := rt.storeEntries[childIdx]!
  { rt with storeEntries := rt.storeEntries.set! childIdx { c with exists_ := false } }

def ObjectRuntime.markChildDirtyByRoot (rt : ObjectRuntime) (rootIdx : Nat) : ObjectRuntime := Id.run do
  for i in [0:rt.storeEntries.size] do
    if rt.storeAlive[i]! && rt.storeEntries[i]!.rootIdx == rootIdx then
      let c := rt.storeEntries[i]!
      return { rt with storeEntries := rt.storeEntries.set! i { c with dirty := true } }
  return rt

private partial def collectWatchedCids (h : Heap) (v : Value) (rootIdx : Nat)
    (acc : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  if v.tag != ValueTag.container then return acc
  let cid := v.a.toNat
  let mut out := acc.push (cid, rootIdx)
  let c := h.containers[cid]!
  if !(ContainerKind.isPrimVec c.kind) then
    for i in [0:c.len] do
      out := collectWatchedCids h c.vals[i]! rootIdx out
  return out

def ObjectRuntime.watchRoot (rt : ObjectRuntime) (h : Heap) (rootIdx : Nat) : ObjectRuntime :=
  let roots1 := rt.watchedRoots.push rootIdx
  let cids1 := collectWatchedCids h h.roots[rootIdx]! rootIdx rt.watchedCids
  { rt with watchedRoots := roots1, watchedCids := cids1 }

def ObjectRuntime.noteWriteContainer (rt0 : ObjectRuntime) (cid : Nat) : ObjectRuntime := Id.run do
  if rt0.watchedRoots.size == 0 then return rt0
  let mut rt := rt0
  for i in [0:rt.watchedCids.size] do
    let (c, ri) := rt.watchedCids[i]!
    if c == cid then
      rt := rt.markChildDirtyByRoot ri
  return rt

def ObjectRuntime.noteWrite (rt0 : ObjectRuntime) (r : Value) : ObjectRuntime := Id.run do
  if rt0.watchedRoots.size == 0 then return rt0
  let mut rt := rt0
  if r.tag == ValueTag.refRoot then
    let ri := r.a.toNat
    for i in [0:rt.watchedRoots.size] do
      if rt.watchedRoots[i]! == ri then
        rt := rt.markChildDirtyByRoot ri
        break
  else if r.tag == ValueTag.refField || r.tag == ValueTag.refPrimElem then
    rt := rt.noteWriteContainer r.a.toNat
  return rt

-- Receive object
inductive ReceiveKind where
  | loaded
  | none
  | mismatched
  | err
  deriving Inhabited

structure ReceiveRes where
  kind : ReceiveKind
  rt : ObjectRuntime
  heap : Heap
  val : Value
  err : RtError
  deriving Inhabited

def ObjectRuntime.receiveObject (rt0 : ObjectRuntime) (h0 : Heap) (pv : Nat)
    (parent child : ByteArray) (version : UInt64) (layout annLayout : MoveLayout) (tyBcs : ByteArray) : ReceiveRes := Id.run do
  match rt0.worldObjIndex.findWithKeys rt0.worldObjKeys child with
  | none => return ⟨.none, rt0.recordMissedObject child version true, h0, Value.invalid, RtError.invariant⟩
  | some ei =>
    let o := rt0.worldObjs[ei]!
    -- World.receivedAt: returns null if not address-owned by parent or wrong version
    let ownerOk := match o.owner with
      | .address a => idEq a parent
      | _ => false
    if !ownerOk || o.version != version then
      return ⟨.none, (if o.version != version then rt0.recordMissedObject child version true else rt0), h0, Value.invalid, RtError.invariant⟩
    if !o.isMove then
      return ⟨.err, rt0, h0, Value.invalid, RtError.storage⟩
    let loadedMeta : LoadedMeta := ⟨child, version, o.digest, o.storageRebate, o.owner, o.previousTransaction⟩
    let mut rt := rt0
    let mut h := h0
    let mut kind := ReceiveKind.loaded
    let mut outVal := Value.invalid
    if !(idEq o.typeTagBcs tyBcs) then
      kind := .mismatched
    else
      match layoutDeserialize h layout o.contents with
      | none => return ⟨.err, rt, h, Value.invalid, RtError.deserRes⟩
      | some hv =>
        h := hv.heap
        outVal := hv.val
        let uids := layoutAllUids h annLayout outVal
        for i in [0:uids.size] do
          let u := uids[i]!
          rt := rt.putRootVersion u version
          if !(idEq u child) then
            rt := rt.putWrapped u child
    let earlyRet := match Sui.Protocol.lookupFeature pv "early_return_receive_object_mismatched_type" with | some b => b | none => false
    let alreadyRec := (rt.receivedIndex.findWithKeys rt.receivedKeys child).isSome
    if earlyRet && alreadyRec then
      match kind with
      | .mismatched => return ⟨.mismatched, rt, h, Value.invalid, RtError.invariant⟩
      | _ => ()
    if alreadyRec then
      return ⟨.err, rt, h, Value.invalid, RtError.invariant⟩
    let rei := rt.receivedKeys.size
    let rks := rt.receivedKeys.push child
    let res := rt.receivedEntries.push loadedMeta
    let ridx := rt.receivedIndex.putAllAlive rks child rei
    rt := { rt with receivedKeys := rks, receivedEntries := res, receivedIndex := ridx }
    return ⟨kind, rt, h, outVal, RtError.invariant⟩

-- Config unsequenced read
def ObjectRuntime.configRead (rt0 : ObjectRuntime) (h0 : Heap) (config name : ByteArray)
    (layout : MoveLayout) (tyBcs : ByteArray) : ObjectRuntime × Heap × Option Value := Id.run do
  for i in [0:rt0.configCache.size] do
    let s := rt0.configCache[i]!
    if idEq s.name name then
      if !(idEq s.typeTagBcs tyBcs) || !(idEq s.config config) then
        return (rt0, h0, none)
      return (rt0, h0, some s.val)
  let (objOpt, errOpt) := rt0.fetchUnbounded config name SEQUENCE_NUMBER_MAX true
  if errOpt.isSome then return (rt0, h0, none)
  match objOpt with
  | none => return (rt0.recordMissedObject name SEQUENCE_NUMBER_MAX false, h0, none)
  | some o =>
    match layoutDeserialize h0 layout o.contents with
    | none => return (rt0, h0, none)
    | some hv =>
      let rt1 := { rt0 with configCache := rt0.configCache.push ⟨name, config, tyBcs, hv.val⟩ }
      return (rt1, hv.heap, some hv.val)

-- Package lookup
def ObjectRuntime.packageAt (rt : ObjectRuntime) (id : ByteArray) (version : UInt64) : Option StoredPackage := Id.run do
  for i in [0:rt.worldPackages.size] do
    let p := rt.worldPackages[i]!
    if idEq p.id id then
      if p.version == version then return some p
      else return none
  return none

-- ============================================================================
-- Scratch Pad (`0x2::scratch`)
-- ============================================================================

inductive ScratchAddResult where
  | inserted
  | duplicate
  | limitExceeded
  deriving Inhabited

def ObjectRuntime.scratchAdd (rt : ObjectRuntime) (pv : Nat) (key runtimeTagBcs : ByteArray)
    (val : Value) (layout : MoveLayout) (hasLayout : Bool) : ObjectRuntime × ScratchAddResult :=
  match rt.scratchIndex.findWithKeys rt.scratchKeys key with
  | some _ => (rt, .duplicate)
  | none =>
    let over : Bool := match (Sui.Protocol.execLimits pv).maxScratchPadSize with
      | some mx => if rt.scratchCount.toUInt64 >= mx then true else false
      | none => false
    if over then (rt, .limitExceeded)
    else
      let ei := rt.scratchKeys.size
      let ks1 := rt.scratchKeys.push key
      let es1 := rt.scratchEntries.push ⟨key, runtimeTagBcs, val, layout, hasLayout, true⟩
      let al1 := rt.scratchAlive.push true
      let idx1 := rt.scratchIndex.put ks1 al1 key ei
      ({ rt with scratchKeys := ks1, scratchEntries := es1, scratchAlive := al1,
                 scratchCount := rt.scratchCount + 1, scratchIndex := idx1 }, .inserted)

def ObjectRuntime.scratchGet (rt : ObjectRuntime) (key : ByteArray) : Option ScratchEntry :=
  match rt.scratchIndex.findWithKeys rt.scratchKeys key with
  | some ei => if rt.scratchAlive[ei]! then some rt.scratchEntries[ei]! else none
  | none => none

def ObjectRuntime.scratchRemove (rt : ObjectRuntime) (key : ByteArray) : ObjectRuntime × Option ScratchEntry :=
  match rt.scratchIndex.findWithKeys rt.scratchKeys key with
  | none => (rt, none)
  | some ei =>
    if !rt.scratchAlive[ei]! then (rt, none)
    else
      let e := rt.scratchEntries[ei]!
      let idx1 := rt.scratchIndex.remove rt.scratchKeys key
      let rt1 := { rt with scratchAlive := rt.scratchAlive.set! ei false,
                           scratchCount := rt.scratchCount - 1, scratchIndex := idx1 }
      (rt1, some e)

-- ============================================================================
-- End of Transaction: `ObjectRuntime.finish` / `finishFor`
-- ============================================================================

structure LoadedChild where
  id : ByteArray
  version : UInt64
  modified : Bool
  deriving Inhabited

structure FinishResults where
  writes : Array Transfer
  events : Array Event
  accEvents : Array AccEvent
  loaded : Array LoadedChild
  created : Array ByteArray
  deleted : Array ByteArray
  generated : Array ByteArray
  wrapped : Array (ByteArray × ByteArray)
  settlementInputSui : UInt64
  settlementOutputSui : UInt64
  v0WrappedChildren : Array ByteArray
  deriving Inhabited

inductive FinishError where
  | circular (id : ByteArray)
  | invariant
  deriving Inhabited

inductive FinishOutcome where
  | ok (results : FinishResults)
  | err (error : FinishError)
  deriving Inhabited

def ObjectRuntime.finish (rt0 : ObjectRuntime) (h : Heap) : FinishOutcome := Id.run do
  let mut rt := rt0
  -- 1. loaded_runtime_objects: cached found objects, then received
  let mut loadedKeys : Array ByteArray := #[]
  let mut loadedVals : Array LoadedChild := #[]
  let mut loadedIdx := IdIndex.empty
  for i in [0:rt.cachedEntries.size] do
    let ce := rt.cachedEntries[i]!
    match ce.obj with
    | some o =>
      match loadedIdx.findWithKeys loadedKeys ce.id with
      | some ei => loadedVals := loadedVals.set! ei ⟨ce.id, o.version, false⟩
      | none =>
        let ei := loadedKeys.size
        loadedKeys := loadedKeys.push ce.id
        loadedVals := loadedVals.push ⟨ce.id, o.version, false⟩
        loadedIdx := loadedIdx.putAllAlive loadedKeys ce.id ei
    | none => ()
  for i in [0:rt.receivedEntries.size] do
    let m := rt.receivedEntries[i]!
    match loadedIdx.findWithKeys loadedKeys m.id with
    | some ei => loadedVals := loadedVals.set! ei ⟨m.id, m.version, false⟩
    | none =>
      let ei := loadedKeys.size
      loadedKeys := loadedKeys.push m.id
      loadedVals := loadedVals.push ⟨m.id, m.version, false⟩
      loadedIdx := loadedIdx.putAllAlive loadedKeys m.id ei

  -- 2. Child object effects, in sorted id order
  let mut liveChildIds : Array ByteArray := Array.emptyWithCapacity rt.storeCount
  for i in [0:rt.storeKeys.size] do
    if rt.storeAlive[i]! then
      liveChildIds := liveChildIds.push rt.storeKeys[i]!
  let sortedChildIds := sortIds liveChildIds
  for ci in [0:sortedChildIds.size] do
    let cid := sortedChildIds[ci]!
    match rt.storeIndex.findWithKeys rt.storeKeys cid with
    | none => ()
    | some ei =>
      let c := rt.storeEntries[ei]!
      let finalBcsOpt : Option ByteArray :=
        if c.exists_ then layoutSerialize h c.layout h.roots[c.rootIdx]! else none
      let changed :=
        if !c.hasFp then finalBcsOpt.isSome
        else
          match finalBcsOpt with
          | none => true
          | some fb => !(idEq c.fpOwner c.owner && idEq c.fpTypeTagBcs c.typeTagBcs && idEq c.fpBcs fb)
      let legDirty := c.dirty && finalBcsOpt.isSome
      if changed || legDirty then
        match loadedIdx.findWithKeys loadedKeys cid with
        | some li => loadedVals := loadedVals.set! li { loadedVals[li]! with modified := true }
        | none => ()
        match finalBcsOpt with
        | some fb => rt := rt.putTransfer ⟨cid, Owner.object c.owner, c.typeTagBcs, fb⟩ false
        | none => ()

  -- 3. check_circular_ownership
  let mut ownerKeys : Array ByteArray := #[]
  let mut ownerVals : Array ByteArray := #[]
  let mut ownerAlive : Array Bool := #[]
  let mut ownerIdx := IdIndex.empty
  let mut writes : Array Transfer := Array.emptyWithCapacity rt.transferCount
  for i in [0:rt.transferSlots.size] do
    let sl := rt.transferSlots[i]!
    if !sl.alive then continue
    let tr := sl.val
    -- remove tr.id from owners
    match ownerIdx.findWithKeys ownerKeys tr.id with
    | some oi =>
      ownerAlive := ownerAlive.set! oi false
      ownerIdx := ownerIdx.remove ownerKeys tr.id
    | none => ()
    match tr.owner with
    | .object newOwner =>
      let mut cur := newOwner
      let mut steps : Nat := 0
      while steps <= ownerKeys.size + 1 do
        if idEq cur tr.id then
          return .err (.circular cur)
        match ownerIdx.findWithKeys ownerKeys cur with
        | some oi => cur := ownerVals[oi]!
        | none => break
        steps := steps + 1
      let oi := ownerKeys.size
      ownerKeys := ownerKeys.push tr.id
      ownerVals := ownerVals.push newOwner
      ownerAlive := ownerAlive.push true
      ownerIdx := ownerIdx.put ownerKeys ownerAlive tr.id oi
    | _ => ()
    match loadedIdx.findWithKeys loadedKeys tr.id with
    | some li => loadedVals := loadedVals.set! li { loadedVals[li]! with modified := true }
    | none => ()
    writes := writes.push tr

  -- 4. Mark deleted and received objects as modified in loaded
  let deletedArr := rt.deletedIds.toArray
  for i in [0:deletedArr.size] do
    match loadedIdx.findWithKeys loadedKeys deletedArr[i]! with
    | some li => loadedVals := loadedVals.set! li { loadedVals[li]! with modified := true }
    | none => ()
  for i in [0:rt.receivedKeys.size] do
    match loadedIdx.findWithKeys loadedKeys rt.receivedKeys[i]! with
    | none => return .err .invariant
    | some li => loadedVals := loadedVals.set! li { loadedVals[li]! with modified := true }

  -- 5. Sort loaded, generated, wrapped by ID
  let sortedLoadedIds := sortIds loadedKeys
  let mut loadedOut : Array LoadedChild := Array.emptyWithCapacity sortedLoadedIds.size
  for i in [0:sortedLoadedIds.size] do
    match loadedIdx.findWithKeys loadedKeys sortedLoadedIds[i]! with
    | some li => loadedOut := loadedOut.push loadedVals[li]!
    | none => ()

  let sortedGen := sortIds rt.generatedIds.toArray
  let sortedWrapIds := sortIds rt.wrappedKeys
  let mut wrapOut : Array (ByteArray × ByteArray) := Array.emptyWithCapacity sortedWrapIds.size
  for i in [0:sortedWrapIds.size] do
    let wid := sortedWrapIds[i]!
    match rt.wrappedIndex.findWithKeys rt.wrappedKeys wid with
    | some wi => wrapOut := wrapOut.push (wid, rt.wrappedParents[wi]!)
    | none => ()

  return .ok ⟨writes, rt.events, rt.accEvents, loadedOut, rt.newIds.toArray, deletedArr,
              sortedGen, wrapOut, rt.settlementInputSui, rt.settlementOutputSui, #[]⟩

def ObjectRuntime.finishFor (rt : ObjectRuntime) (h : Heap) (pv : Nat) : FinishOutcome :=
  match rt.finish h with
  | .err e => .err e
  | .ok r =>
    if execVer pv != 0 then .ok r
    else Id.run do
      let mut lo : Array LoadedChild := Array.emptyWithCapacity r.loaded.size
      for i in [0:r.loaded.size] do
        let l := r.loaded[i]!
        lo := lo.push ⟨l.id, l.version, false⟩
      let sysState := (Fast.zeroed 31 32).push 5
      let mut cr : Array ByteArray := #[]
      for i in [0:r.writes.size] do
        let w := r.writes[i]!
        let mut isCreate := false
        for j in [0:r.created.size] do
          if idEq w.id r.created[j]! then isCreate := true; break
        if !isCreate && idEq w.id sysState && (rt.inputOwner w.id).isNone then
          let mut inLoaded := false
          for j in [0:lo.size] do
            if idEq lo[j]!.id w.id then inLoaded := true; break
          if !inLoaded then isCreate := true
        if isCreate then cr := cr.push w.id
      let mut liveChildIds : Array ByteArray := Array.emptyWithCapacity rt.storeCount
      for i in [0:rt.storeKeys.size] do
        if rt.storeAlive[i]! then liveChildIds := liveChildIds.push rt.storeKeys[i]!
      let sortedChildIds := sortIds liveChildIds
      let mut wc : Array ByteArray := #[]
      for i in [0:sortedChildIds.size] do
        let cid := sortedChildIds[i]!
        match rt.storeIndex.findWithKeys rt.storeKeys cid with
        | some ei =>
          let c := rt.storeEntries[ei]!
          if !c.exists_ && c.hasFp then
            let inTr := (rt.transferIndex.findWithKeys rt.transferKeys cid).isSome
            if !inTr && !(rt.deletedIds.contains cid) && !(rt.newIds.contains cid) then
              wc := wc.push cid
        | none => ()
      return .ok { r with loaded := lo, created := cr, v0WrappedChildren := wc }

end ObjectRuntime
end Move
