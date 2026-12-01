import Fast
import Encoding.Bcs
import Move.Gas

/-!
# Move VM Runtime Values, Arena Heap, Wide Integer Arithmetic & Value Operations

First-order arena-backed Move runtime values modeled on `zui/src/move/vm/value.zig`
(`move-vm-runtime` 1.83/1.84 `values_impl.rs`).

Design choices for first-order `leanc` + official Lean 4.36.0:
* `Value` is a flat 3-field record `{ tag : UInt8, a : UInt64, b : UInt64 }`.
  * `u8`/`u16`/`u32`/`u64`/`bool` live in `a`.
  * `u128` lives in `(a = lo, b = hi)`.
  * `u256`/`address` store index `a` into `Heap.boxes` (32 bytes per box at `32 * a`).
  * `signer` is represented as a 1-field `struct_` container holding an `address` (exact match
    with Rust `move-vm-types` abstract memory size `2 + 32 = 34`).
  * `container` stores index `a` into `Heap.containers`.
  * References live entirely inside `Heap` (no raw pointers, no frame dependency):
    * `refLocal`: `a` = flat index into `Heap.locals`
    * `refField`: `a` = container id, `b` = field/element index in `c.vals`
    * `refPrimElem`: `a` = container id, `b` = element index in `c.bytes`
    * `refRoot`: `a` = slot index into `Heap.roots`
* Container mutations use swap-out / modify / swap-in so `Array` and `ByteArray` keep refcount 1
  and mutate in place in O(1).
-/

namespace Move
namespace Value

-- ============================================================================
-- Value & Container Tags
-- ============================================================================

namespace ValueTag
def invalid : UInt8 := 0
def u8 : UInt8 := 1
def u16 : UInt8 := 2
def u32 : UInt8 := 3
def u64 : UInt8 := 4
def u128 : UInt8 := 5
def u256 : UInt8 := 6
def bool : UInt8 := 7
def address : UInt8 := 8
def container : UInt8 := 9
def refLocal : UInt8 := 10
def refField : UInt8 := 11
def refPrimElem : UInt8 := 12
def refRoot : UInt8 := 13
end ValueTag

namespace ContainerKind
def struct_ : UInt8 := 0
def variant : UInt8 := 1
def vec : UInt8 := 2
def vecU8 : UInt8 := 3
def vecU16 : UInt8 := 4
def vecU32 : UInt8 := 5
def vecU64 : UInt8 := 6
def vecU128 : UInt8 := 7
def vecU256 : UInt8 := 8
def vecBool : UInt8 := 9
def vecAddress : UInt8 := 10

@[inline] def isPrimVec (k : UInt8) : Bool := k >= vecU8
@[inline] def isVector (k : UInt8) : Bool := k >= vec

def elemWidth (k : UInt8) : Nat :=
  if k == vecU8 || k == vecBool then 1
  else if k == vecU16 then 2
  else if k == vecU32 then 4
  else if k == vecU64 then 8
  else if k == vecU128 then 16
  else if k == vecU256 || k == vecAddress then 32
  else 0

def elemTag (k : UInt8) : UInt8 :=
  if k == vecU8 then ValueTag.u8
  else if k == vecU16 then ValueTag.u16
  else if k == vecU32 then ValueTag.u32
  else if k == vecU64 then ValueTag.u64
  else if k == vecU128 then ValueTag.u128
  else if k == vecU256 then ValueTag.u256
  else if k == vecBool then ValueTag.bool
  else if k == vecAddress then ValueTag.address
  else ValueTag.invalid
end ContainerKind

-- ============================================================================
-- Runtime Value, Container & Heap
-- ============================================================================

structure Value where
  tag : UInt8
  a : UInt64
  b : UInt64
  deriving Inhabited

namespace Value

def invalid : Value := ⟨ValueTag.invalid, 0, 0⟩
@[inline] def mkU8 (x : UInt64) : Value := ⟨ValueTag.u8, x &&& 0xff, 0⟩
@[inline] def mkU16 (x : UInt64) : Value := ⟨ValueTag.u16, x &&& 0xffff, 0⟩
@[inline] def mkU32 (x : UInt64) : Value := ⟨ValueTag.u32, x &&& 0xffffffff, 0⟩
@[inline] def mkU64 (x : UInt64) : Value := ⟨ValueTag.u64, x, 0⟩
@[inline] def mkU128 (lo hi : UInt64) : Value := ⟨ValueTag.u128, lo, hi⟩
@[inline] def mkU256 (boxIdx : UInt64) : Value := ⟨ValueTag.u256, boxIdx, 0⟩
@[inline] def mkBool (x : Bool) : Value := ⟨ValueTag.bool, if x then 1 else 0, 0⟩
@[inline] def mkAddress (boxIdx : UInt64) : Value := ⟨ValueTag.address, boxIdx, 0⟩
@[inline] def mkContainer (cid : UInt64) : Value := ⟨ValueTag.container, cid, 0⟩
@[inline] def mkRefLocal (slotIdx : UInt64) : Value := ⟨ValueTag.refLocal, slotIdx, 0⟩
@[inline] def mkRefField (cid fieldIdx : UInt64) : Value := ⟨ValueTag.refField, cid, fieldIdx⟩
@[inline] def mkRefPrimElem (cid elemIdx : UInt64) : Value := ⟨ValueTag.refPrimElem, cid, elemIdx⟩
@[inline] def mkRefRoot (rootIdx : UInt64) : Value := ⟨ValueTag.refRoot, rootIdx, 0⟩

@[inline] def isRef (v : Value) : Bool :=
  v.tag == ValueTag.refLocal || v.tag == ValueTag.refField ||
  v.tag == ValueTag.refPrimElem || v.tag == ValueTag.refRoot

@[inline] def isSlotRef (v : Value) : Bool :=
  v.tag == ValueTag.refLocal || v.tag == ValueTag.refField || v.tag == ValueTag.refRoot

end Value

structure Container where
  kind : UInt8
  variantTag : Nat
  len : Nat
  vals : Array Value
  bytes : ByteArray
  deriving Inhabited

def emptyContainer : Container := ⟨ContainerKind.struct_, 0, 0, #[], ByteArray.empty⟩

structure Heap where
  containers : Array Container
  boxes : ByteArray
  roots : Array Value
  locals : Array Value
  deriving Inhabited

def Heap.empty : Heap := ⟨#[], ByteArray.empty, #[], #[]⟩

structure HeapIdx where
  heap : Heap
  idx : UInt64
  deriving Inhabited

structure HeapVal where
  heap : Heap
  val : Value
  deriving Inhabited

-- ============================================================================
-- 32-byte boxes & Container allocation
-- ============================================================================

/-- Direct-mutation Heap helpers (consume `h` so `leanc` updates arrays in place with RC=1). -/
def Heap.pushContainer (h : Heap) (c : Container) : Heap :=
  let ⟨containers, boxes, roots, locals⟩ := h
  ⟨containers.push c, boxes, roots, locals⟩

def Heap.pushBox32At (h : Heap) (src : ByteArray) (off : Nat) : Heap := Id.run do
  let ⟨containers, boxes, roots, locals⟩ := h
  let mut bx := boxes
  for i in [0:32] do
    bx := bx.push (if off + i < src.size then src[off + i]! else 0)
  return ⟨containers, bx, roots, locals⟩

def Heap.pushBoxU256 (h : Heap) (w0 w1 w2 w3 : UInt64) : Heap :=
  let ⟨containers, boxes, roots, locals⟩ := h
  let bx := Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 boxes w0) w1) w2) w3
  ⟨containers, bx, roots, locals⟩

def Heap.vecPopDrop (h : Heap) (cid : Nat) : Heap :=
  let ⟨containers, boxes, roots, locals⟩ := h
  let c := containers[cid]!
  if c.len == 0 then
    ⟨containers, boxes, roots, locals⟩
  else
    let containers0 := containers.set! cid emptyContainer
    let ⟨kind, vtag, len, vals, bytes⟩ := c
    if ContainerKind.isPrimVec kind then
      ⟨containers0.set! cid ⟨kind, vtag, len - 1, vals, bytes⟩, boxes, roots, locals⟩
    else
      ⟨containers0.set! cid ⟨kind, vtag, len - 1, vals.pop, bytes⟩, boxes, roots, locals⟩

def Heap.vecPopPrimBox32 (h : Heap) (cid : Nat) : Heap := Id.run do
  let ⟨containers, boxes, roots, locals⟩ := h
  let c := containers[cid]!
  let containers0 := containers.set! cid emptyContainer
  let ⟨kind, vtag, len, vals, bytes⟩ := c
  let off := (len - 1) * 32
  let mut bx := boxes
  for i in [0:32] do
    bx := bx.push bytes[off + i]!
  return ⟨containers0.set! cid ⟨kind, vtag, len - 1, vals, bytes⟩, bx, roots, locals⟩

/-- Append 32 bytes from `src[off .. off + 32)` into `h.boxes` (in-place O(1)). -/
def Heap.allocBox32At (h : Heap) (src : ByteArray) (off : Nat) : HeapIdx := Id.run do
  let ⟨containers, boxes, roots, locals⟩ := h
  let idx := (boxes.size / 32).toUInt64
  let mut bx := boxes
  for i in [0:32] do
    bx := bx.push (if off + i < src.size then src[off + i]! else 0)
  return ⟨⟨containers, bx, roots, locals⟩, idx⟩

def Heap.allocBox32 (h : Heap) (b : ByteArray) : HeapIdx :=
  h.allocBox32At b 0

def Heap.allocBoxU256 (h : Heap) (w0 w1 w2 w3 : UInt64) : HeapIdx :=
  let ⟨containers, boxes, roots, locals⟩ := h
  let idx := (boxes.size / 32).toUInt64
  let bx := Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 boxes w0) w1) w2) w3
  ⟨⟨containers, bx, roots, locals⟩, idx⟩

def Heap.allocU256 (h : Heap) (w0 w1 w2 w3 : UInt64) : HeapVal :=
  let r := h.allocBoxU256 w0 w1 w2 w3
  ⟨r.heap, Value.mkU256 r.idx⟩

def Heap.allocAddress (h : Heap) (addr : ByteArray) : HeapVal :=
  let r := h.allocBox32 addr
  ⟨r.heap, Value.mkAddress r.idx⟩

def Heap.allocContainer (h : Heap) (c : Container) : HeapIdx :=
  let ⟨containers, boxes, roots, locals⟩ := h
  let idx := containers.size.toUInt64
  ⟨⟨containers.push c, boxes, roots, locals⟩, idx⟩

def Heap.allocStruct (h : Heap) (fields : Array Value) : HeapVal :=
  let r := h.allocContainer ⟨ContainerKind.struct_, 0, fields.size, fields, ByteArray.empty⟩
  ⟨r.heap, Value.mkContainer r.idx⟩

def Heap.allocVariant (h : Heap) (vtag : Nat) (fields : Array Value) : HeapVal :=
  let r := h.allocContainer ⟨ContainerKind.variant, vtag, fields.size, fields, ByteArray.empty⟩
  ⟨r.heap, Value.mkContainer r.idx⟩

def Heap.allocSigner (h : Heap) (addr : ByteArray) : HeapVal :=
  let ra := h.allocAddress addr
  ra.heap.allocStruct #[ra.val]

def Heap.allocEmptyVec (h : Heap) (kind : UInt8) : HeapVal :=
  let r := h.allocContainer ⟨kind, 0, 0, #[], ByteArray.empty⟩
  ⟨r.heap, Value.mkContainer r.idx⟩

def Heap.allocBytesVec (h : Heap) (b : ByteArray) : HeapVal :=
  let r := h.allocContainer ⟨ContainerKind.vecU8, 0, b.size, #[], b⟩
  ⟨r.heap, Value.mkContainer r.idx⟩

def Heap.allocRoot (h : Heap) (v : Value) : HeapIdx :=
  let ⟨containers, boxes, roots, locals⟩ := h
  let idx := roots.size.toUInt64
  ⟨⟨containers, boxes, roots.push v, locals⟩, idx⟩

def Heap.setLocal (h : Heap) (slotIdx : Nat) (v : Value) : Heap :=
  let ⟨containers, boxes, roots, locals⟩ := h
  ⟨containers, boxes, roots, locals.set! slotIdx v⟩

def Heap.popLocalsTo (h : Heap) (targetLen : Nat) : Heap := Id.run do
  let ⟨containers, boxes, roots, locals⟩ := h
  let mut locs := locals
  while locs.size > targetLen do
    locs := locs.pop
  return ⟨containers, boxes, roots, locs⟩

def Heap.pushFrameLocals (h : Heap) (stack : Array Value) (argBase nArgs nLocals : Nat) : Heap := Id.run do
  let ⟨containers, boxes, roots, locals⟩ := h
  let mut locs := locals
  for i in [0:nArgs] do
    locs := locs.push stack[argBase + i]!
  for _ in [nArgs:nLocals] do
    locs := locs.push Value.invalid
  return ⟨containers, boxes, roots, locs⟩

@[inline] def Heap.boxOffset (boxIdx : UInt64) : Nat :=
  boxIdx.toNat * 32

def Heap.readBox32 (h : Heap) (boxIdx : UInt64) : ByteArray :=
  let o := boxIdx.toNat * 32
  h.boxes.extract o (o + 32)

@[inline] def Heap.readBoxWord (h : Heap) (boxIdx : UInt64) (wordIdx : Nat) : UInt64 :=
  Fast.le64 h.boxes (boxIdx.toNat * 32 + wordIdx * 8)

def Heap.boxEq (h : Heap) (idx1 idx2 : UInt64) : Bool :=
  if idx1 == idx2 then true
  else Fast.sameAt h.boxes (idx1.toNat * 32) h.boxes (idx2.toNat * 32) 32

-- ============================================================================
-- Primitive vector element read / write / push / pop / swap
-- ============================================================================

def Heap.readPrimElem (h : Heap) (cid idx : Nat) : HeapVal :=
  let c := h.containers[cid]!
  let k := c.kind
  let w := ContainerKind.elemWidth k
  let off := idx * w
  if k == ContainerKind.vecU8 then
    ⟨h, Value.mkU8 c.bytes[off]!.toUInt64⟩
  else if k == ContainerKind.vecBool then
    ⟨h, Value.mkBool (c.bytes[off]! != 0)⟩
  else if k == ContainerKind.vecU16 then
    ⟨h, Value.mkU16 (Fast.le16 c.bytes off)⟩
  else if k == ContainerKind.vecU32 then
    ⟨h, Value.mkU32 (Fast.le32 c.bytes off)⟩
  else if k == ContainerKind.vecU64 then
    ⟨h, Value.mkU64 (Fast.le64 c.bytes off)⟩
  else if k == ContainerKind.vecU128 then
    ⟨h, Value.mkU128 (Fast.le64 c.bytes off) (Fast.le64 c.bytes (off + 8))⟩
  else if k == ContainerKind.vecU256 then
    let r := h.allocBox32At c.bytes off
    ⟨r.heap, Value.mkU256 r.idx⟩
  else if k == ContainerKind.vecAddress then
    let r := h.allocBox32At c.bytes off
    ⟨r.heap, Value.mkAddress r.idx⟩
  else
    ⟨h, Value.invalid⟩

private def writePrimBytesAt (bytes0 : ByteArray) (k : UInt8) (off : Nat) (h : Heap) (v : Value) : ByteArray := Id.run do
  let mut b := bytes0
  if k == ContainerKind.vecU8 || k == ContainerKind.vecBool then
    return b.set! off v.a.toUInt8
  else if k == ContainerKind.vecU16 then
    return Fast.put16 b off v.a
  else if k == ContainerKind.vecU32 then
    return Fast.put32 b off v.a
  else if k == ContainerKind.vecU64 then
    return Fast.put64 b off v.a
  else if k == ContainerKind.vecU128 then
    let b1 := Fast.put64 b off v.a
    return Fast.put64 b1 (off + 8) v.b
  else
    -- vecU256 or vecAddress: copy 32 bytes from box
    let bo := v.a.toNat * 32
    for i in [0:32] do
      b := b.set! (off + i) h.boxes[bo + i]!
    return b

private def pushPrimBytes (bytes0 : ByteArray) (k : UInt8) (h : Heap) (v : Value) : ByteArray := Id.run do
  let mut b := bytes0
  if k == ContainerKind.vecU8 || k == ContainerKind.vecBool then
    return b.push v.a.toUInt8
  else if k == ContainerKind.vecU16 then
    return Fast.push16 b v.a
  else if k == ContainerKind.vecU32 then
    return Fast.push32 b v.a
  else if k == ContainerKind.vecU64 then
    return Fast.push64 b v.a
  else if k == ContainerKind.vecU128 then
    return Fast.push64 (Fast.push64 b v.a) v.b
  else
    let bo := v.a.toNat * 32
    for i in [0:32] do
      b := b.push h.boxes[bo + i]!
    return b

def Heap.writePrimElem (h : Heap) (cid idx : Nat) (v : Value) : Heap :=
  let ⟨containers, boxes, roots, locals⟩ := h
  let c := containers[cid]!
  let containers0 := containers.set! cid emptyContainer
  let ⟨kind, vtag, len, vals, bytes⟩ := c
  let w := ContainerKind.elemWidth kind
  let b := writePrimBytesAt bytes kind (idx * w) ⟨containers0, boxes, roots, locals⟩ v
  ⟨containers0.set! cid ⟨kind, vtag, len, vals, b⟩, boxes, roots, locals⟩

def Heap.vecPushBack (h : Heap) (cid : Nat) (v : Value) : Heap :=
  let ⟨containers, boxes, roots, locals⟩ := h
  let c := containers[cid]!
  let containers0 := containers.set! cid emptyContainer
  let ⟨kind, vtag, len, vals, bytes⟩ := c
  if ContainerKind.isPrimVec kind then
    let w := ContainerKind.elemWidth kind
    let off := len * w
    let b :=
      if off + w <= bytes.size then
        writePrimBytesAt bytes kind off ⟨containers0, boxes, roots, locals⟩ v
      else
        pushPrimBytes bytes kind ⟨containers0, boxes, roots, locals⟩ v
    ⟨containers0.set! cid ⟨kind, vtag, len + 1, vals, b⟩, boxes, roots, locals⟩
  else
    ⟨containers0.set! cid ⟨kind, vtag, len + 1, vals.push v, bytes⟩, boxes, roots, locals⟩

def Heap.vecPopBack (h : Heap) (cid : Nat) : HeapVal :=
  let ⟨containers, boxes, roots, locals⟩ := h
  let c := containers[cid]!
  if c.len == 0 then
    ⟨⟨containers, boxes, roots, locals⟩, Value.invalid⟩
  else if ContainerKind.isPrimVec c.kind then
    let containers0 := containers.set! cid emptyContainer
    let ⟨kind, vtag, len, vals, bytes⟩ := c
    let w := ContainerKind.elemWidth kind
    let off := (len - 1) * w
    let h1 : Heap := ⟨containers0.set! cid ⟨kind, vtag, len - 1, vals, bytes⟩, boxes, roots, locals⟩
    if kind == ContainerKind.vecU8 then
      ⟨h1, Value.mkU8 bytes[off]!.toUInt64⟩
    else if kind == ContainerKind.vecBool then
      ⟨h1, Value.mkBool (bytes[off]! != 0)⟩
    else if kind == ContainerKind.vecU16 then
      ⟨h1, Value.mkU16 (Fast.le16 bytes off)⟩
    else if kind == ContainerKind.vecU32 then
      ⟨h1, Value.mkU32 (Fast.le32 bytes off)⟩
    else if kind == ContainerKind.vecU64 then
      ⟨h1, Value.mkU64 (Fast.le64 bytes off)⟩
    else if kind == ContainerKind.vecU128 then
      ⟨h1, Value.mkU128 (Fast.le64 bytes off) (Fast.le64 bytes (off + 8))⟩
    else if kind == ContainerKind.vecU256 then
      let r := h1.allocBox32At bytes off
      ⟨r.heap, Value.mkU256 r.idx⟩
    else
      let r := h1.allocBox32At bytes off
      ⟨r.heap, Value.mkAddress r.idx⟩
  else
    let containers0 := containers.set! cid emptyContainer
    let ⟨kind, vtag, len, vals, bytes⟩ := c
    let v := vals[len - 1]!
    ⟨⟨containers0.set! cid ⟨kind, vtag, len - 1, vals.pop, bytes⟩, boxes, roots, locals⟩, v⟩

def Heap.vecSwap (h : Heap) (cid i j : Nat) : Heap := Id.run do
  if i == j then return h
  let ⟨containers, boxes, roots, locals⟩ := h
  let c := containers[cid]!
  let containers0 := containers.set! cid emptyContainer
  let ⟨kind, vtag, len, vals, bytes⟩ := c
  if ContainerKind.isPrimVec kind then
    let w := ContainerKind.elemWidth kind
    let oi := i * w
    let oj := j * w
    let mut b := bytes
    for k in [0:w] do
      let x := b[oi + k]!
      let y := b[oj + k]!
      b := b.set! (oi + k) y
      b := b.set! (oj + k) x
    return ⟨containers0.set! cid ⟨kind, vtag, len, vals, b⟩, boxes, roots, locals⟩
  else
    let x := vals[i]!
    let y := vals[j]!
    let vals1 := (vals.set! i y).set! j x
    return ⟨containers0.set! cid ⟨kind, vtag, len, vals1, bytes⟩, boxes, roots, locals⟩

def Heap.vecReverse (h : Heap) (cid : Nat) : Heap := Id.run do
  let ⟨containers, boxes, roots, locals⟩ := h
  let c0 := containers[cid]!
  let n := c0.len
  if n <= 1 then return ⟨containers, boxes, roots, locals⟩
  let containers0 := containers.set! cid emptyContainer
  let ⟨kind, vtag, len, vals, bytes⟩ := c0
  if ContainerKind.isPrimVec kind then
    let w := ContainerKind.elemWidth kind
    let mut b := bytes
    let mut i : Nat := 0
    let mut j : Nat := n - 1
    while i < j do
      let oi := i * w
      let oj := j * w
      for k in [0:w] do
        let x := b[oi + k]!
        let y := b[oj + k]!
        b := b.set! (oi + k) y
        b := b.set! (oj + k) x
      i := i + 1
      j := j - 1
    return ⟨containers0.set! cid ⟨kind, vtag, len, vals, b⟩, boxes, roots, locals⟩
  else
    let mut vs := vals
    let mut i : Nat := 0
    let mut j : Nat := n - 1
    while i < j do
      let x := vs[i]!
      let y := vs[j]!
      vs := (vs.set! i y).set! j x
      i := i + 1
      j := j - 1
    return ⟨containers0.set! cid ⟨kind, vtag, len, vs, bytes⟩, boxes, roots, locals⟩

-- ============================================================================
-- Reference Dereference & Write-Through
-- ============================================================================

/-- Pure read through a slot reference (`refLocal`, `refField`, `refRoot`). -/
def Heap.readSlotRef (h : Heap) (r : Value) : Option Value :=
  if r.tag == ValueTag.refLocal then
    some h.locals[r.a.toNat]!
  else if r.tag == ValueTag.refField then
    let c := h.containers[r.a.toNat]!
    some c.vals[r.b.toNat]!
  else if r.tag == ValueTag.refRoot then
    some h.roots[r.a.toNat]!
  else
    none

/-- Read through any reference (without deep copying containers). -/
def Heap.deref (h : Heap) (r : Value) : HeapVal :=
  if r.tag == ValueTag.refLocal then
    ⟨h, h.locals[r.a.toNat]!⟩
  else if r.tag == ValueTag.refField then
    let c := h.containers[r.a.toNat]!
    ⟨h, c.vals[r.b.toNat]!⟩
  else if r.tag == ValueTag.refRoot then
    ⟨h, h.roots[r.a.toNat]!⟩
  else if r.tag == ValueTag.refPrimElem then
    h.readPrimElem r.a.toNat r.b.toNat
  else
    ⟨h, r⟩

/-- Write `v` through any mutable reference (in-place O(1)). -/
def Heap.writeRef (h : Heap) (r v : Value) : Heap :=
  if r.tag == ValueTag.refLocal then
    h.setLocal r.a.toNat v
  else if r.tag == ValueTag.refRoot then
    let ⟨containers, boxes, roots, locals⟩ := h
    ⟨containers, boxes, roots.set! r.a.toNat v, locals⟩
  else if r.tag == ValueTag.refField then
    let ⟨containers, boxes, roots, locals⟩ := h
    let cid := r.a.toNat
    let c := containers[cid]!
    let containers0 := containers.set! cid emptyContainer
    let ⟨kind, vtag, len, vals, bytes⟩ := c
    ⟨containers0.set! cid ⟨kind, vtag, len, vals.set! r.b.toNat v, bytes⟩, boxes, roots, locals⟩
  else if r.tag == ValueTag.refPrimElem then
    h.writePrimElem r.a.toNat r.b.toNat v
  else
    h

-- ============================================================================
-- Deep Copy (`copy_value`)
-- ============================================================================

partial def Heap.deepCopy (h : Heap) (v : Value) : HeapVal := Id.run do
  if v.tag == ValueTag.u256 || v.tag == ValueTag.address then
    let r := h.allocBox32At h.boxes (v.a.toNat * 32)
    return ⟨r.heap, ⟨v.tag, r.idx, 0⟩⟩
  else if v.tag == ValueTag.container then
    let src := h.containers[v.a.toNat]!
    if ContainerKind.isPrimVec src.kind then
      let byteLen := src.len * ContainerKind.elemWidth src.kind
      let bytesCopy := src.bytes.extract 0 byteLen
      let r := h.allocContainer ⟨src.kind, src.variantTag, src.len, #[], bytesCopy⟩
      return ⟨r.heap, Value.mkContainer r.idx⟩
    else
      let mut hCur := h
      let mut valsCopy : Array Value := Array.emptyWithCapacity src.len
      for i in [0:src.len] do
        let fv := hCur.containers[v.a.toNat]!.vals[i]!
        let rc := hCur.deepCopy fv
        hCur := rc.heap
        valsCopy := valsCopy.push rc.val
      let r := hCur.allocContainer ⟨src.kind, src.variantTag, src.len, valsCopy, ByteArray.empty⟩
      return ⟨r.heap, Value.mkContainer r.idx⟩
  else
    return ⟨h, v⟩

-- ============================================================================
-- Abstract Memory Size (`ValueView::abstract_memory_size`, saturating)
-- ============================================================================

def PRIMITIVE_SIZE : UInt64 := 8
def U128_SIZE : UInt64 := 16
def U256_SIZE : UInt64 := 32
def ADDRESS_SIZE : UInt64 := 32
def LEGACY_CONST_SIZE : UInt64 := 16

def primSize (t : UInt8) (cfg : Move.Gas.SizeCfg) : UInt64 :=
  if !cfg.fineGrained then
    if t == ValueTag.address then ADDRESS_SIZE else LEGACY_CONST_SIZE
  else if t == ValueTag.u8 || t == ValueTag.u16 || t == ValueTag.u32 ||
          t == ValueTag.u64 || t == ValueTag.bool then
    PRIMITIVE_SIZE
  else if t == ValueTag.u128 then U128_SIZE
  else if t == ValueTag.u256 then U256_SIZE
  else if t == ValueTag.address then ADDRESS_SIZE
  else 0

partial def abstractMemorySize (h : Heap) (v : Value) (cfg : Move.Gas.SizeCfg) : UInt64 := Id.run do
  let t := v.tag
  if t == ValueTag.invalid then return 0
  if t == ValueTag.u8 || t == ValueTag.u16 || t == ValueTag.u32 || t == ValueTag.u64 ||
     t == ValueTag.bool || t == ValueTag.u128 || t == ValueTag.u256 || t == ValueTag.address then
    return primSize t cfg
  if t == ValueTag.container then
    let c := h.containers[v.a.toNat]!
    if ContainerKind.isPrimVec c.kind then
      let base : UInt64 := if cfg.includeVectorSize then Move.Gas.STRUCT_SIZE else 0
      let w := (ContainerKind.elemWidth c.kind).toUInt64
      return Move.Gas.u64AddSat base (Move.Gas.u64MulSat c.len.toUInt64 w)
    else
      let mut acc : UInt64 := Move.Gas.STRUCT_SIZE
      for i in [0:c.len] do
        acc := Move.Gas.u64AddSat acc (abstractMemorySize h c.vals[i]! cfg)
      return acc
  if t == ValueTag.refPrimElem then
    if cfg.traverseReferences then
      let c := h.containers[v.a.toNat]!
      return Move.Gas.u64AddSat Move.Gas.REFERENCE_SIZE (primSize (ContainerKind.elemTag c.kind) cfg)
    else
      return Move.Gas.REFERENCE_SIZE
  if Value.isSlotRef v then
    if cfg.traverseReferences then
      match h.readSlotRef v with
      | some inner => return Move.Gas.u64AddSat Move.Gas.REFERENCE_SIZE (abstractMemorySize h inner cfg)
      | none => return Move.Gas.REFERENCE_SIZE
    else
      return Move.Gas.REFERENCE_SIZE
  return 0

/-- Size of the value behind a reference (`Reference::value_view`, no reference header). -/
def referentMemorySize (h : Heap) (r : Value) (cfg : Move.Gas.SizeCfg) : UInt64 :=
  if r.tag == ValueTag.refPrimElem then
    let c := h.containers[r.a.toNat]!
    primSize (ContainerKind.elemTag c.kind) cfg
  else
    match h.readSlotRef r with
    | some inner => abstractMemorySize h inner cfg
    | none => 0

-- ============================================================================
-- Value Equality (`Value::equals`)
-- ============================================================================

private def primEqualsElem (h : Heap) (v : Value) (cid idx : Nat) : Bool :=
  let c := h.containers[cid]!
  let w := ContainerKind.elemWidth c.kind
  let off := idx * w
  if v.tag == ValueTag.u8 || v.tag == ValueTag.bool then
    c.bytes[off]! == v.a.toUInt8
  else if v.tag == ValueTag.u16 then
    Fast.le16 c.bytes off == v.a
  else if v.tag == ValueTag.u32 then
    Fast.le32 c.bytes off == v.a
  else if v.tag == ValueTag.u64 then
    Fast.le64 c.bytes off == v.a
  else if v.tag == ValueTag.u128 then
    Fast.le64 c.bytes off == v.a && Fast.le64 c.bytes (off + 8) == v.b
  else if v.tag == ValueTag.u256 || v.tag == ValueTag.address then
    Fast.sameAt c.bytes off h.boxes (v.a.toNat * 32) 32
  else
    false

partial def valueEq (h : Heap) (x y : Value) : Bool := Id.run do
  if Value.isRef x || Value.isRef y then
    if x.tag == ValueTag.refPrimElem && y.tag == ValueTag.refPrimElem then
      let cx := h.containers[x.a.toNat]!
      let cy := h.containers[y.a.toNat]!
      let wx := ContainerKind.elemWidth cx.kind
      let wy := ContainerKind.elemWidth cy.kind
      if wx != wy then return false
      return Fast.sameAt cx.bytes (x.b.toNat * wx) cy.bytes (y.b.toNat * wy) wx
    if Value.isSlotRef x && Value.isSlotRef y then
      if x.tag == y.tag && x.a == y.a && x.b == y.b then return true
      match h.readSlotRef x, h.readSlotRef y with
      | some vx, some vy => return valueEq h vx vy
      | _, _ => return false
    if x.tag == ValueTag.refPrimElem then
      match h.readSlotRef y with
      | some vy => return primEqualsElem h vy x.a.toNat x.b.toNat
      | none => return false
    if y.tag == ValueTag.refPrimElem then
      match h.readSlotRef x with
      | some vx => return primEqualsElem h vx y.a.toNat y.b.toNat
      | none => return false
    return false
  if x.tag != y.tag then return false
  let t := x.tag
  if t == ValueTag.u8 || t == ValueTag.u16 || t == ValueTag.u32 ||
     t == ValueTag.u64 || t == ValueTag.bool then
    return x.a == y.a
  if t == ValueTag.u128 then
    return x.a == y.a && x.b == y.b
  if t == ValueTag.u256 || t == ValueTag.address then
    return h.boxEq x.a y.a
  if t == ValueTag.container then
    let cx := h.containers[x.a.toNat]!
    let cy := h.containers[y.a.toNat]!
    if cx.len != cy.len then return false
    if cx.kind == ContainerKind.variant && cx.variantTag != cy.variantTag then return false
    if ContainerKind.isPrimVec cx.kind then
      let nBytes := cx.len * ContainerKind.elemWidth cx.kind
      return Fast.sameAt cx.bytes 0 cy.bytes 0 nBytes
    for i in [0:cx.len] do
      if !(valueEq h cx.vals[i]! cy.vals[i]!) then return false
    return true
  return false

-- ============================================================================
-- Exact 128-bit and 256-bit Unsigned Integer Arithmetic
-- ============================================================================

structure U128Res where
  ok : Bool
  lo : UInt64
  hi : UInt64
  deriving Inhabited

structure U256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving Inhabited

structure U256Res where
  ok : Bool
  val : U256
  deriving Inhabited

def Heap.readU256 (h : Heap) (boxIdx : UInt64) : U256 :=
  let o := boxIdx.toNat * 32
  ⟨Fast.le64 h.boxes o, Fast.le64 h.boxes (o + 8), Fast.le64 h.boxes (o + 16), Fast.le64 h.boxes (o + 24)⟩

-- ---- U128 ops ----

/-- Compare two u128 values: 0 = lt, 1 = eq, 2 = gt. -/
def u128Cmp (aLo aHi bLo bHi : UInt64) : UInt8 :=
  if aHi < bHi then 0
  else if aHi > bHi then 2
  else if aLo < bLo then 0
  else if aLo > bLo then 2
  else 1

def u128Add (aLo aHi bLo bHi : UInt64) : U128Res :=
  let lo := aLo + bLo
  let c1 : UInt64 := if lo < aLo then 1 else 0
  let hi1 := aHi + bHi
  let c2 : UInt64 := if hi1 < aHi then 1 else 0
  let hi := hi1 + c1
  let c3 : UInt64 := if hi < hi1 then 1 else 0
  if c2 + c3 != 0 then ⟨false, 0, 0⟩ else ⟨true, lo, hi⟩

def u128Sub (aLo aHi bLo bHi : UInt64) : U128Res :=
  if aHi < bHi || (aHi == bHi && aLo < bLo) then
    ⟨false, 0, 0⟩
  else
    let borrow : UInt64 := if aLo < bLo then 1 else 0
    ⟨true, aLo - bLo, aHi - bHi - borrow⟩

def u128Mul (aLo aHi bLo bHi : UInt64) : U128Res :=
  if aHi != 0 && bHi != 0 then ⟨false, 0, 0⟩
  else
    let p0Lo := aLo * bLo
    let p0Hi := Fast.mulHi aLo bLo
    let p1Lo := aLo * bHi
    let p1Hi := Fast.mulHi aLo bHi
    let p2Lo := aHi * bLo
    let p2Hi := Fast.mulHi aHi bLo
    if p1Hi != 0 || p2Hi != 0 then ⟨false, 0, 0⟩
    else
      let h1 := p0Hi + p1Lo
      if h1 < p0Hi then ⟨false, 0, 0⟩
      else
        let h2 := h1 + p2Lo
        if h2 < h1 then ⟨false, 0, 0⟩
        else ⟨true, p0Lo, h2⟩

def u128Shl (lo hi : UInt64) (sh : Nat) : U128Res :=
  if sh >= 128 then ⟨false, 0, 0⟩
  else if sh == 0 then ⟨true, lo, hi⟩
  else if sh >= 64 then
    ⟨true, 0, lo <<< (sh - 64).toUInt64⟩
  else
    let s := sh.toUInt64
    let r := (64 - sh).toUInt64
    ⟨true, lo <<< s, (hi <<< s) ||| (lo >>> r)⟩

def u128Shr (lo hi : UInt64) (sh : Nat) : U128Res :=
  if sh >= 128 then ⟨false, 0, 0⟩
  else if sh == 0 then ⟨true, lo, hi⟩
  else if sh >= 64 then
    ⟨true, hi >>> (sh - 64).toUInt64, 0⟩
  else
    let s := sh.toUInt64
    let r := (64 - sh).toUInt64
    ⟨true, (lo >>> s) ||| (hi <<< r), hi >>> s⟩

structure U128DivModRes where
  ok : Bool
  qLo : UInt64
  qHi : UInt64
  rLo : UInt64
  rHi : UInt64
  deriving Inhabited

def u128DivMod (aLo aHi bLo bHi : UInt64) : U128DivModRes := Id.run do
  if bLo == 0 && bHi == 0 then
    return ⟨false, 0, 0, 0, 0⟩
  if aHi == 0 && bHi == 0 then
    return ⟨true, aLo / bLo, 0, aLo % bLo, 0⟩
  if u128Cmp aLo aHi bLo bHi == 0 then
    return ⟨true, 0, 0, aLo, aHi⟩
  let mut qLo : UInt64 := 0
  let mut qHi : UInt64 := 0
  let mut rLo : UInt64 := 0
  let mut rHi : UInt64 := 0
  for step in [0:128] do
    let bitIdx := 127 - step
    -- r <<= 1
    let rCarry := rLo >>> 63
    rHi := (rHi <<< 1) ||| rCarry
    rLo := rLo <<< 1
    -- bring down bit `bitIdx` of a
    let aBit : UInt64 :=
      if bitIdx >= 64 then (aHi >>> (bitIdx - 64).toUInt64) &&& 1
      else (aLo >>> bitIdx.toUInt64) &&& 1
    rLo := rLo ||| aBit
    if u128Cmp rLo rHi bLo bHi >= 1 then
      let sub := u128Sub rLo rHi bLo bHi
      rLo := sub.lo
      rHi := sub.hi
      if bitIdx >= 64 then
        qHi := qHi ||| (1 <<< (bitIdx - 64).toUInt64)
      else
        qLo := qLo ||| (1 <<< bitIdx.toUInt64)
  return ⟨true, qLo, qHi, rLo, rHi⟩

-- ---- U256 ops ----

def u256Zero : U256 := ⟨0, 0, 0, 0⟩

def u256IsZero (a : U256) : Bool :=
  a.w0 == 0 && a.w1 == 0 && a.w2 == 0 && a.w3 == 0

/-- Compare two u256 values: 0 = lt, 1 = eq, 2 = gt. -/
def u256Cmp (a b : U256) : UInt8 :=
  if a.w3 != b.w3 then (if a.w3 < b.w3 then 0 else 2)
  else if a.w2 != b.w2 then (if a.w2 < b.w2 then 0 else 2)
  else if a.w1 != b.w1 then (if a.w1 < b.w1 then 0 else 2)
  else if a.w0 != b.w0 then (if a.w0 < b.w0 then 0 else 2)
  else 1

def u256Add (a b : U256) : U256Res :=
  let s0 := a.w0 + b.w0
  let c0 : UInt64 := if s0 < a.w0 then 1 else 0
  let t1 := a.w1 + b.w1
  let c1a : UInt64 := if t1 < a.w1 then 1 else 0
  let s1 := t1 + c0
  let c1b : UInt64 := if s1 < t1 then 1 else 0
  let c1 := c1a + c1b
  let t2 := a.w2 + b.w2
  let c2a : UInt64 := if t2 < a.w2 then 1 else 0
  let s2 := t2 + c1
  let c2b : UInt64 := if s2 < t2 then 1 else 0
  let c2 := c2a + c2b
  let t3 := a.w3 + b.w3
  let c3a : UInt64 := if t3 < a.w3 then 1 else 0
  let s3 := t3 + c2
  let c3b : UInt64 := if s3 < t3 then 1 else 0
  if c3a + c3b != 0 then ⟨false, u256Zero⟩ else ⟨true, ⟨s0, s1, s2, s3⟩⟩

def u256Sub (a b : U256) : U256Res :=
  if u256Cmp a b == 0 then ⟨false, u256Zero⟩
  else
    let d0 := a.w0 - b.w0
    let bw0 : UInt64 := if a.w0 < b.w0 then 1 else 0
    let t1 := a.w1 - b.w1
    let bw1a : UInt64 := if a.w1 < b.w1 then 1 else 0
    let d1 := t1 - bw0
    let bw1b : UInt64 := if t1 < bw0 then 1 else 0
    let bw1 := bw1a + bw1b
    let t2 := a.w2 - b.w2
    let bw2a : UInt64 := if a.w2 < b.w2 then 1 else 0
    let d2 := t2 - bw1
    let bw2b : UInt64 := if t2 < bw1 then 1 else 0
    let bw2 := bw2a + bw2b
    let d3 := a.w3 - b.w3 - bw2
    ⟨true, ⟨d0, d1, d2, d3⟩⟩

def u256Mul (a b : U256) : U256Res := Id.run do
  let al : Array UInt64 := #[a.w0, a.w1, a.w2, a.w3]
  let bl : Array UInt64 := #[b.w0, b.w1, b.w2, b.w3]
  let mut out : Array UInt64 := Array.replicate 4 0
  for i in [0:4] do
    let ai := al[i]!
    if ai == 0 then continue
    let mut carry : UInt64 := 0
    for j in [0:4] do
      let bj := bl[j]!
      let k := i + j
      let lo := ai * bj
      let hi := Fast.mulHi ai bj
      if k >= 4 then
        if lo != 0 || hi != 0 || carry != 0 then
          return ⟨false, u256Zero⟩
      else
        let s1 := out[k]! + lo
        let c1 : UInt64 := if s1 < out[k]! then 1 else 0
        let s2 := s1 + carry
        let c2 : UInt64 := if s2 < s1 then 1 else 0
        out := out.set! k s2
        let nextCarry := hi + c1 + c2
        -- hi <= 2^64 - 2, c1+c2 <= 2 -> hi + c1 + c2 can't overflow unless hi = 2^64-1 (impossible for mulHi)
        carry := nextCarry
    if carry != 0 then
      return ⟨false, u256Zero⟩
  return ⟨true, ⟨out[0]!, out[1]!, out[2]!, out[3]!⟩⟩

def u256BitOr (a b : U256) : U256 := ⟨a.w0 ||| b.w0, a.w1 ||| b.w1, a.w2 ||| b.w2, a.w3 ||| b.w3⟩
def u256BitAnd (a b : U256) : U256 := ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3⟩
def u256BitXor (a b : U256) : U256 := ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3⟩

def u256Shl (a : U256) (sh : Nat) : U256Res := Id.run do
  if sh >= 256 then return ⟨false, u256Zero⟩
  if sh == 0 then return ⟨true, a⟩
  let limbs : Array UInt64 := #[a.w0, a.w1, a.w2, a.w3]
  let wordShift := sh / 64
  let bitShift := sh % 64
  let mut out : Array UInt64 := Array.replicate 4 0
  for i in [0:4] do
    if i >= wordShift then
      let src := i - wordShift
      let mut v := limbs[src]! <<< bitShift.toUInt64
      if bitShift > 0 && src > 0 then
        v := v ||| (limbs[src - 1]! >>> (64 - bitShift).toUInt64)
      out := out.set! i v
  return ⟨true, ⟨out[0]!, out[1]!, out[2]!, out[3]!⟩⟩

def u256Shr (a : U256) (sh : Nat) : U256Res := Id.run do
  if sh >= 256 then return ⟨false, u256Zero⟩
  if sh == 0 then return ⟨true, a⟩
  let limbs : Array UInt64 := #[a.w0, a.w1, a.w2, a.w3]
  let wordShift := sh / 64
  let bitShift := sh % 64
  let mut out : Array UInt64 := Array.replicate 4 0
  for i in [0:4] do
    let src := i + wordShift
    if src < 4 then
      let mut v := limbs[src]! >>> bitShift.toUInt64
      if bitShift > 0 && src + 1 < 4 then
        v := v ||| (limbs[src + 1]! <<< (64 - bitShift).toUInt64)
      out := out.set! i v
  return ⟨true, ⟨out[0]!, out[1]!, out[2]!, out[3]!⟩⟩

structure U256DivModRes where
  ok : Bool
  q : U256
  r : U256
  deriving Inhabited

def u256DivMod (a b : U256) : U256DivModRes := Id.run do
  if u256IsZero b then
    return ⟨false, u256Zero, u256Zero⟩
  if a.w1 == 0 && a.w2 == 0 && a.w3 == 0 && b.w1 == 0 && b.w2 == 0 && b.w3 == 0 then
    return ⟨true, ⟨a.w0 / b.w0, 0, 0, 0⟩, ⟨a.w0 % b.w0, 0, 0, 0⟩⟩
  if u256Cmp a b == 0 then
    return ⟨true, u256Zero, a⟩
  let mut q : Array UInt64 := Array.replicate 4 0
  let mut r : Array UInt64 := Array.replicate 4 0
  let al : Array UInt64 := #[a.w0, a.w1, a.w2, a.w3]
  for step in [0:256] do
    let bitIdx := 255 - step
    -- r <<= 1
    let c0 := r[0]! >>> 63
    let c1 := r[1]! >>> 63
    let c2 := r[2]! >>> 63
    r := r.set! 3 ((r[3]! <<< 1) ||| c2)
    r := r.set! 2 ((r[2]! <<< 1) ||| c1)
    r := r.set! 1 ((r[1]! <<< 1) ||| c0)
    let limbIdx := bitIdx / 64
    let bitInLimb := (bitIdx % 64).toUInt64
    let aBit := (al[limbIdx]! >>> bitInLimb) &&& 1
    r := r.set! 0 ((r[0]! <<< 1) ||| aBit)
    let rVal : U256 := ⟨r[0]!, r[1]!, r[2]!, r[3]!⟩
    if u256Cmp rVal b >= 1 then
      let sub := u256Sub rVal b
      r := (((r.set! 0 sub.val.w0).set! 1 sub.val.w1).set! 2 sub.val.w2).set! 3 sub.val.w3
      q := q.set! limbIdx (q[limbIdx]! ||| (1 <<< bitInLimb))
  return ⟨true, ⟨q[0]!, q[1]!, q[2]!, q[3]!⟩, ⟨r[0]!, r[1]!, r[2]!, r[3]!⟩⟩

/-- Extract any integer `Value` (`u8..u256`) as `U256`. -/
def intToU256 (h : Heap) (v : Value) : U256 :=
  if v.tag == ValueTag.u8 || v.tag == ValueTag.u16 || v.tag == ValueTag.u32 || v.tag == ValueTag.u64 then
    ⟨v.a, 0, 0, 0⟩
  else if v.tag == ValueTag.u128 then
    ⟨v.a, v.b, 0, 0⟩
  else if v.tag == ValueTag.u256 then
    h.readU256 v.a
  else
    u256Zero

def Heap.u256ToInt (h : Heap) (targetTag : UInt8) (x : U256) : Option HeapVal :=
  if targetTag == ValueTag.u8 then
    if x.w1 == 0 && x.w2 == 0 && x.w3 == 0 && x.w0 <= 0xff then some ⟨h, Value.mkU8 x.w0⟩ else none
  else if targetTag == ValueTag.u16 then
    if x.w1 == 0 && x.w2 == 0 && x.w3 == 0 && x.w0 <= 0xffff then some ⟨h, Value.mkU16 x.w0⟩ else none
  else if targetTag == ValueTag.u32 then
    if x.w1 == 0 && x.w2 == 0 && x.w3 == 0 && x.w0 <= 0xffffffff then some ⟨h, Value.mkU32 x.w0⟩ else none
  else if targetTag == ValueTag.u64 then
    if x.w1 == 0 && x.w2 == 0 && x.w3 == 0 then some ⟨h, Value.mkU64 x.w0⟩ else none
  else if targetTag == ValueTag.u128 then
    if x.w2 == 0 && x.w3 == 0 then some ⟨h, Value.mkU128 x.w0 x.w1⟩ else none
  else if targetTag == ValueTag.u256 then
    some (h.allocU256 x.w0 x.w1 x.w2 x.w3)
  else
    none

end Value
end Move
