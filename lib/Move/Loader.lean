import Fast
import Encoding.Bcs
import Encoding.Hex
import Move.Format
import Move.Gas
import Move.Value
import Sui.Protocol

/-!
# Move Package & Module Loader, Runtime Types, and BCS Value Codec

Exact port of `zui/src/move/vm/{loader,types}.zig` (`move-vm-runtime` 1.83/1.84).

* `RuntimeType` is a flat preorder array of `RTNode`s (mirroring `Move.Format.SignatureToken`),
  making generic type substitution a single linear loop with zero recursion.
* Supports full package loading, linkage resolution, load-time validation and JIT type-node
  limits (`move-vm-load` conformance), BCS `TypeTag` parsing/encoding, canonical `TypeTag`
  formatting (`type_name`), layout-limit checking (`bcs::to_bytes`), and BCS value
  serialization/deserialization by `RuntimeType`.
-/

namespace Move
namespace Loader

open Move.Format
open Move.Value

-- ============================================================================
-- ByteArray comparison & cross-heap copy helpers
-- ============================================================================

def bytesEq (a b : ByteArray) : Bool :=
  a.size == b.size && Fast.sameAt a 0 b 0 a.size

def bytesLt (a b : ByteArray) : Bool := Id.run do
  let n := if a.size < b.size then a.size else b.size
  for i in [0:n] do
    if a[i]! < b[i]! then return true
    if a[i]! > b[i]! then return false
  return a.size < b.size

def strLt (a b : String) : Bool :=
  bytesLt a.toUTF8 b.toUTF8

/-- Copy a `Value` (such as a pre-decoded constant) from `src` heap into `dst` heap. -/
partial def copyFromHeap (src dst : Heap) (v : Value) : HeapVal := Id.run do
  if v.tag == ValueTag.u256 || v.tag == ValueTag.address then
    let r := dst.allocBox32At src.boxes (v.a.toNat * 32)
    return ⟨r.heap, ⟨v.tag, r.idx, 0⟩⟩
  else if v.tag == ValueTag.container then
    let c := src.containers[v.a.toNat]!
    if ContainerKind.isPrimVec c.kind then
      let byteLen := c.len * ContainerKind.elemWidth c.kind
      let bytesCopy := c.bytes.extract 0 byteLen
      let r := dst.allocContainer ⟨c.kind, c.variantTag, c.len, #[], bytesCopy⟩
      return ⟨r.heap, Value.mkContainer r.idx⟩
    else
      let mut hCur := dst
      let mut valsCopy : Array Value := Array.emptyWithCapacity c.len
      for i in [0:c.len] do
        let rc := copyFromHeap src hCur c.vals[i]!
        hCur := rc.heap
        valsCopy := valsCopy.push rc.val
      let r := hCur.allocContainer ⟨c.kind, c.variantTag, c.len, valsCopy, ByteArray.empty⟩
      return ⟨r.heap, Value.mkContainer r.idx⟩
  else
    return ⟨dst, v⟩

-- ============================================================================
-- Runtime Types (flat preorder array of RTNode)
-- ============================================================================

namespace RTTag
def bool : UInt8 := 0
def u8 : UInt8 := 1
def u16 : UInt8 := 2
def u32 : UInt8 := 3
def u64 : UInt8 := 4
def u128 : UInt8 := 5
def u256 : UInt8 := 6
def address : UInt8 := 7
def signer : UInt8 := 8
def vector : UInt8 := 9
def datatype : UInt8 := 10
def ref : UInt8 := 11
def mutRef : UInt8 := 12
def param : UInt8 := 13
end RTTag

structure RTNode where
  tag : UInt8
  idx : Nat     -- dtId for `datatype`, param index for `param`, 0 otherwise
  arity : Nat   -- type arg count for `datatype`, 1 for `vector`/`ref`/`mutRef`, 0 otherwise
  deriving Inhabited

def RTNode.childCount (n : RTNode) : Nat :=
  if n.tag == RTTag.vector || n.tag == RTTag.ref || n.tag == RTTag.mutRef then 1
  else if n.tag == RTTag.datatype then n.arity
  else 0

abbrev RuntimeType := Array RTNode

def rtPrim (tag : UInt8) : RuntimeType := #[⟨tag, 0, 0⟩]
def rtBool : RuntimeType := rtPrim RTTag.bool
def rtU8 : RuntimeType := rtPrim RTTag.u8
def rtU16 : RuntimeType := rtPrim RTTag.u16
def rtU32 : RuntimeType := rtPrim RTTag.u32
def rtU64 : RuntimeType := rtPrim RTTag.u64
def rtU128 : RuntimeType := rtPrim RTTag.u128
def rtU256 : RuntimeType := rtPrim RTTag.u256
def rtAddress : RuntimeType := rtPrim RTTag.address
def rtSigner : RuntimeType := rtPrim RTTag.signer

def rtSubtreeLenAt (t : RuntimeType) (start : Nat) : Nat := Id.run do
  let mut need : Nat := 1
  let mut i := start
  while need > 0 && i < t.size do
    need := need - 1 + t[i]!.childCount
    i := i + 1
  return i - start

/-- Vector specialization kind for `vector<t>`. -/
def rtVecKind (t : RuntimeType) : UInt8 :=
  if t.size == 0 then ContainerKind.vec
  else
    let g := t[0]!.tag
    if g == RTTag.u8 then ContainerKind.vecU8
    else if g == RTTag.u16 then ContainerKind.vecU16
    else if g == RTTag.u32 then ContainerKind.vecU32
    else if g == RTTag.u64 then ContainerKind.vecU64
    else if g == RTTag.u128 then ContainerKind.vecU128
    else if g == RTTag.u256 then ContainerKind.vecU256
    else if g == RTTag.bool then ContainerKind.vecBool
    else if g == RTTag.address then ContainerKind.vecAddress
    else ContainerKind.vec

def rtIsRef (t : RuntimeType) : Bool :=
  t.size > 0 && (t[0]!.tag == RTTag.ref || t[0]!.tag == RTTag.mutRef)

def rtIsMutRef (t : RuntimeType) : Bool :=
  t.size > 0 && t[0]!.tag == RTTag.mutRef

def rtSlice (t : RuntimeType) (start stop : Nat) : RuntimeType := Id.run do
  let mut out : Array RTNode := Array.emptyWithCapacity (stop - start)
  for i in [start:stop] do
    out := out.push t[i]!
  return out

def rtStripRef (t : RuntimeType) : RuntimeType :=
  if rtIsRef t then rtSlice t 1 t.size else t

def rtElemType (t : RuntimeType) : RuntimeType :=
  if t.size > 1 && t[0]!.tag == RTTag.vector then rtSlice t 1 t.size else #[]

/-- Extract the direct type arguments of a `datatype` `RuntimeType`. -/
def rtDatatypeArgs (t : RuntimeType) : Array RuntimeType := Id.run do
  if t.size == 0 || t[0]!.tag != RTTag.datatype then return #[]
  let arity := t[0]!.arity
  let mut out : Array RuntimeType := Array.emptyWithCapacity arity
  let mut pos : Nat := 1
  for _ in [0:arity] do
    let len := rtSubtreeLenAt t pos
    out := out.push (rtSlice t pos (pos + len))
    pos := pos + len
  return out

def tokenPrimRTTag (tag : TokenTag) : Option UInt8 :=
  if tag == TokenTag.bool then some RTTag.bool
  else if tag == TokenTag.u8 then some RTTag.u8
  else if tag == TokenTag.u16 then some RTTag.u16
  else if tag == TokenTag.u32 then some RTTag.u32
  else if tag == TokenTag.u64 then some RTTag.u64
  else if tag == TokenTag.u128 then some RTTag.u128
  else if tag == TokenTag.u256 then some RTTag.u256
  else if tag == TokenTag.address then some RTTag.address
  else if tag == TokenTag.signer then some RTTag.signer
  else none

def tokenVecKindAt (t : SignatureToken) (off : Nat) : Option UInt8 :=
  if off >= t.size then none
  else
    let g := t[off]!.tag
    if g == TokenTag.u8 then some ContainerKind.vecU8
    else if g == TokenTag.u16 then some ContainerKind.vecU16
    else if g == TokenTag.u32 then some ContainerKind.vecU32
    else if g == TokenTag.u64 then some ContainerKind.vecU64
    else if g == TokenTag.u128 then some ContainerKind.vecU128
    else if g == TokenTag.u256 then some ContainerKind.vecU256
    else if g == TokenTag.bool then some ContainerKind.vecBool
    else if g == TokenTag.address then some ContainerKind.vecAddress
    else if g == TokenTag.vector || g == TokenTag.datatype ||
            g == TokenTag.datatypeInstantiation || g == TokenTag.signer then
      some ContainerKind.vec
    else none

def tokenVecKind (t : SignatureToken) : Option UInt8 :=
  tokenVecKindAt t 0

-- ============================================================================
-- Load-time Validation & Error Structures
-- ============================================================================

inductive LoadLoc where
  | undefined
  | package (addr : ByteArray)
  | module (addr : ByteArray) (name : String)
  deriving Inhabited

structure LoadFail where
  major : Nat
  hasSub : Bool
  sub : UInt64
  loc : LoadLoc
  offsets : Array OffsetEntry
  deriving Inhabited

namespace RefusalStage
def none : UInt8 := 0
def validate : UInt8 := 1
def jit : UInt8 := 2
end RefusalStage

/-- Rust `expect_no_verification_errors`. -/
def expectNoVerificationErrors (f : LoadFail) : LoadFail :=
  if f.major >= 3000 && f.major < 4000 then
    { f with major := Move.Gas.Status.UNEXPECTED_DESERIALIZATION_ERROR, hasSub := false, sub := 0 }
  else if f.major >= 1000 && f.major < 2000 then
    { f with major := Move.Gas.Status.UNEXPECTED_VERIFIER_ERROR, hasSub := false, sub := 0 }
  else
    f

def MAX_TYPE_INSTANTIATION_NODES : Nat := 128

def jitTypesOk (cm : CompiledModule) : Bool := Id.run do
  for i in [0:cm.structDefs.size] do
    let sd := cm.structDefs[i]!
    for j in [0:sd.fields.size] do
      if sd.fields[j]!.signature.size > MAX_TYPE_INSTANTIATION_NODES then return false
  for i in [0:cm.enumDefs.size] do
    let ed := cm.enumDefs[i]!
    for j in [0:ed.variants.size] do
      let v := ed.variants[j]!
      for k in [0:v.fields.size] do
        if v.fields[k]!.signature.size > MAX_TYPE_INSTANTIATION_NODES then return false
  for i in [0:cm.signatures.size] do
    let sig := cm.signatures[i]!
    for j in [0:sig.size] do
      if sig[j]!.size > MAX_TYPE_INSTANTIATION_NODES then return false
  for i in [0:cm.constantPool.size] do
    if cm.constantPool[i]!.type_.size > MAX_TYPE_INSTANTIATION_NODES then return false
  return true

-- ============================================================================
-- Package, Module, Datatype, Function, Constant Structures
-- ============================================================================

structure LinkageEntry where
  originalId : ByteArray
  versionId : ByteArray
  deriving Inhabited

structure TypeOrigin where
  moduleName : String
  typeName : String
  definingId : ByteArray
  deriving Inhabited

structure NamedModule where
  name : String
  bytes : ByteArray
  deriving Inhabited

structure PackageInput where
  versionId : ByteArray
  originalId : ByteArray
  version : UInt64
  linkage : Array LinkageEntry
  typeOrigins : Array TypeOrigin
  modules : Array NamedModule
  deriving Inhabited

structure LoadedConstant where
  val : Value
  abstractSize : UInt64
  byteLen : UInt64
  deriving Inhabited

structure LoadedDatatype where
  modId : Nat
  defIdx : Nat
  name : String
  isEnum : Bool
  nTypeParams : Nat
  abilities : AbilitySet
  definingId : ByteArray
  fields : Array FieldDefinition
  variants : Array VariantDefinition
  deriving Inhabited

structure LoadedFunction where
  modId : Nat
  defIdx : Nat
  name : String
  isNative : Bool
  code : Array Bytecode
  jumpTables : Array JumpTable
  params : Array SignatureToken
  locals : Array SignatureToken
  returns : Array SignatureToken
  nLocals : Nat
  nTypeParams : Nat
  deriving Inhabited

def NO_TARGET : Nat := 0xFFFFFFFF

structure LoadedModule where
  pkgId : Nat
  name : String
  cm : CompiledModule
  fnIds : Array Nat
  structDtIds : Array Nat
  enumDtIds : Array Nat
  constants : Array LoadedConstant
  dtHandleTargets : Array Nat
  localCallTargets : Array Nat
  deriving Inhabited

structure LoadedPackage where
  versionId : ByteArray
  originalId : ByteArray
  version : UInt64
  linkage : Array LinkageEntry
  typeOrigins : Array TypeOrigin
  modIds : Array Nat
  refusalStage : UInt8
  refusal : Option LoadFail
  deriving Inhabited

def LoadedPackage.linked (p : LoadedPackage) (originalId : ByteArray) : Option ByteArray := Id.run do
  for i in [0:p.linkage.size] do
    if bytesEq p.linkage[i]!.originalId originalId then
      return some p.linkage[i]!.versionId
  return none

structure Loader where
  binaryCfg : BinaryConfig
  validateOnLoad : Bool
  jitLimits : Bool
  constHeap : Heap
  packages : Array LoadedPackage
  modules : Array LoadedModule
  datatypes : Array LoadedDatatype
  functions : Array LoadedFunction
  deriving Inhabited

def Loader.init (binaryCfg : BinaryConfig) (validateOnLoad jitLimits : Bool) : Loader :=
  ⟨binaryCfg, validateOnLoad, jitLimits, Heap.empty, #[], #[], #[], #[]⟩

-- ============================================================================
-- Constant Decoding (for `constant_pool`)
-- ============================================================================

private structure DecConstRes where
  ok : Bool
  heap : Heap
  val : Value
  pos : Nat
  deriving Inhabited

private def decodePrimAt (h : Heap) (tag : UInt8) (b : ByteArray) (pos : Nat) : DecConstRes :=
  if tag == RTTag.bool then
    if pos >= b.size then ⟨false, h, Value.invalid, pos⟩
    else
      let x := b[pos]!
      if x > 1 then ⟨false, h, Value.invalid, pos⟩
      else ⟨true, h, Value.mkBool (x == 1), pos + 1⟩
  else if tag == RTTag.u8 then
    if pos >= b.size then ⟨false, h, Value.invalid, pos⟩
    else ⟨true, h, Value.mkU8 b[pos]!.toUInt64, pos + 1⟩
  else if tag == RTTag.u16 then
    if pos + 2 > b.size then ⟨false, h, Value.invalid, pos⟩
    else ⟨true, h, Value.mkU16 (Fast.le16 b pos), pos + 2⟩
  else if tag == RTTag.u32 then
    if pos + 4 > b.size then ⟨false, h, Value.invalid, pos⟩
    else ⟨true, h, Value.mkU32 (Fast.le32 b pos), pos + 4⟩
  else if tag == RTTag.u64 then
    if pos + 8 > b.size then ⟨false, h, Value.invalid, pos⟩
    else ⟨true, h, Value.mkU64 (Fast.le64 b pos), pos + 8⟩
  else if tag == RTTag.u128 then
    if pos + 16 > b.size then ⟨false, h, Value.invalid, pos⟩
    else ⟨true, h, Value.mkU128 (Fast.le64 b pos) (Fast.le64 b (pos + 8)), pos + 16⟩
  else if tag == RTTag.u256 then
    if pos + 32 > b.size then ⟨false, h, Value.invalid, pos⟩
    else
      let r := h.allocBox32At b pos
      ⟨true, r.heap, Value.mkU256 r.idx, pos + 32⟩
  else if tag == RTTag.address then
    if pos + 32 > b.size then ⟨false, h, Value.invalid, pos⟩
    else
      let r := h.allocBox32At b pos
      ⟨true, r.heap, Value.mkAddress r.idx, pos + 32⟩
  else if tag == RTTag.signer then
    if pos + 32 > b.size then ⟨false, h, Value.invalid, pos⟩
    else
      let ra := h.allocBox32At b pos
      let rs := ra.heap.allocStruct #[Value.mkAddress ra.idx]
      ⟨true, rs.heap, rs.val, pos + 32⟩
  else
    ⟨false, h, Value.invalid, pos⟩

private partial def decodeConstRec (h : Heap) (tok : SignatureToken) (tokOff : Nat)
    (b : ByteArray) (pos : Nat) (depth : Nat) : DecConstRes := Id.run do
  if depth > 512 || tokOff >= tok.size then
    return ⟨false, h, Value.invalid, pos⟩
  let g := tok[tokOff]!.tag
  if g == TokenTag.vector then
    let rn := Bcs.uleb32 b (Bcs.start pos)
    if !rn.cur.ok then return ⟨false, h, Value.invalid, pos⟩
    let n := rn.val
    let p := rn.cur.pos
    if n > b.size - p then return ⟨false, h, Value.invalid, p⟩
    match tokenVecKindAt tok (tokOff + 1) with
    | some k =>
      if k != ContainerKind.vec then
        let w := ContainerKind.elemWidth k
        let nBytes := n * w
        if p + nBytes > b.size then return ⟨false, h, Value.invalid, p⟩
        if k == ContainerKind.vecBool then
          for i in [0:nBytes] do
            if b[p + i]! > 1 then return ⟨false, h, Value.invalid, p + i⟩
        let slice := b.extract p (p + nBytes)
        let r := h.allocContainer ⟨k, 0, n, #[], slice⟩
        return ⟨true, r.heap, Value.mkContainer r.idx, p + nBytes⟩
      else
        let mut hCur := h
        let mut pCur := p
        let mut vals : Array Value := Array.emptyWithCapacity n
        for _ in [0:n] do
          let ri := decodeConstRec hCur tok (tokOff + 1) b pCur (depth + 1)
          if !ri.ok then return ⟨false, hCur, Value.invalid, ri.pos⟩
          hCur := ri.heap
          pCur := ri.pos
          vals := vals.push ri.val
        let r := hCur.allocContainer ⟨ContainerKind.vec, 0, n, vals, ByteArray.empty⟩
        return ⟨true, r.heap, Value.mkContainer r.idx, pCur⟩
    | none => return ⟨false, h, Value.invalid, pos⟩
  else
    match tokenPrimRTTag g with
    | some pt =>
      if pt == RTTag.signer then return ⟨false, h, Value.invalid, pos⟩
      return decodePrimAt h pt b pos
    | none => return ⟨false, h, Value.invalid, pos⟩

private def definingIdOf (origins : Array TypeOrigin) (origId : ByteArray) (modName dtName : String) : ByteArray := Id.run do
  for i in [0:origins.size] do
    let o := origins[i]!
    if o.moduleName == modName && o.typeName == dtName then
      return o.definingId
  return origId

-- ============================================================================
-- Loader Lookup Helpers
-- ============================================================================

def Loader.findPackageId (l : Loader) (versionId : ByteArray) : Option Nat := Id.run do
  for i in [0:l.packages.size] do
    if bytesEq l.packages[i]!.versionId versionId then
      return some i
  return none

def Loader.findValidPackageId (l : Loader) (versionId : ByteArray) : Option Nat :=
  match l.findPackageId versionId with
  | some pid => if l.packages[pid]!.refusalStage == RefusalStage.none then some pid else none
  | none => none

def Loader.findModuleInPkg (l : Loader) (pkgId : Nat) (modName : String) : Option Nat := Id.run do
  let mIds := l.packages[pkgId]!.modIds
  let mut lo : Nat := 0
  let mut hi : Nat := mIds.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let midName := l.modules[mIds[mid]!]!.name
    if midName == modName then
      return some mIds[mid]!
    else if strLt midName modName then
      lo := mid + 1
    else
      hi := mid
  return none

def Loader.findFunctionInMod (l : Loader) (modId : Nat) (fnName : String) : Option Nat := Id.run do
  let fIds := l.modules[modId]!.fnIds
  for i in [0:fIds.size] do
    let fid := fIds[i]!
    if l.functions[fid]!.name == fnName then
      return some fid
  return none

def Loader.findDatatype (l : Loader) (origAddr : ByteArray) (modName dtName : String) : Option Nat := Id.run do
  for pi in [0:l.packages.size] do
    let p := l.packages[pi]!
    if p.refusalStage == RefusalStage.none && bytesEq p.originalId origAddr then
      match l.findModuleInPkg pi modName with
      | some mid =>
        let m := l.modules[mid]!
        for j in [0:m.structDtIds.size] do
          let did := m.structDtIds[j]!
          if l.datatypes[did]!.name == dtName then return some did
        for j in [0:m.enumDtIds.size] do
          let did := m.enumDtIds[j]!
          if l.datatypes[did]!.name == dtName then return some did
      | none => ()
  return none

def Loader.findDatatypeByDefiningId (l : Loader) (defAddr : ByteArray) (modName dtName : String) : Option Nat := Id.run do
  for pi in [0:l.packages.size] do
    let p := l.packages[pi]!
    if p.refusalStage == RefusalStage.none then
      for oi in [0:p.typeOrigins.size] do
        let o := p.typeOrigins[oi]!
        if bytesEq o.definingId defAddr && o.moduleName == modName && o.typeName == dtName then
          return l.findDatatype p.originalId modName dtName
  -- Fallback: check originalId directly (for packages loaded without explicit type_origins)
  return l.findDatatype defAddr modName dtName

def Loader.resolveDatatypeHandle (l : Loader) (modId dhIdx : Nat) : Option Nat :=
  let m := l.modules[modId]!
  let cached := m.dtHandleTargets[dhIdx]!
  if cached != NO_TARGET then some cached
  else
    let dh := m.cm.datatypeHandles[dhIdx]!
    let mh := m.cm.moduleHandles[dh.module]!
    let addr := m.cm.addressIdentifiers[mh.address]!
    let mname := String.fromUTF8! m.cm.identifiers[mh.name]!
    let dname := String.fromUTF8! m.cm.identifiers[dh.name]!
    l.findDatatype addr mname dname

/-- Pre-resolve all datatype handles across all loaded modules for O(1) runtime lookup. -/
def Loader.linkAllDatatypes (l : Loader) : Loader := Id.run do
  let mut mods := l.modules
  for mid in [0:mods.size] do
    let m := mods[mid]!
    let mut targets := m.dtHandleTargets
    for dhIdx in [0:targets.size] do
      if targets[dhIdx]! == NO_TARGET then
        let dh := m.cm.datatypeHandles[dhIdx]!
        let mh := m.cm.moduleHandles[dh.module]!
        let addr := m.cm.addressIdentifiers[mh.address]!
        let mname := String.fromUTF8! m.cm.identifiers[mh.name]!
        let dname := String.fromUTF8! m.cm.identifiers[dh.name]!
        match l.findDatatype addr mname dname with
        | some did => targets := targets.set! dhIdx did
        | none => ()
    mods := mods.set! mid { m with dtHandleTargets := targets }
  return { l with modules := mods }

/-- Resolve a function handle from `modId` through `rootPkgId`'s linkage table. -/
def Loader.resolveCall (l : Loader) (rootPkgId modId fhIdx : Nat) : Option Nat :=
  let m := l.modules[modId]!
  let loc := m.localCallTargets[fhIdx]!
  if loc != NO_TARGET then some loc
  else
    let fh := m.cm.functionHandles[fhIdx]!
    let mh := m.cm.moduleHandles[fh.module]!
    let addr := m.cm.addressIdentifiers[mh.address]!
    let mname := String.fromUTF8! m.cm.identifiers[mh.name]!
    let fname := String.fromUTF8! m.cm.identifiers[fh.name]!
    match l.packages[rootPkgId]!.linked addr with
    | none => none
    | some vid =>
      match l.findValidPackageId vid with
      | none => none
      | some pid =>
        match l.findModuleInPkg pid mname with
        | none => none
        | some tmid => l.findFunctionInMod tmid fname

/-- Resolve `(runtimeAddr, moduleName, fnName)` through `rootPkgId`'s linkage table. -/
def Loader.resolveFunction (l : Loader) (rootPkgId : Nat) (runtimeAddr : ByteArray)
    (modName fnName : String) : Option Nat :=
  match l.packages[rootPkgId]!.linked runtimeAddr with
  | none => none
  | some vid =>
    match l.findValidPackageId vid with
    | none => none
    | some pid =>
      match l.findModuleInPkg pid modName with
      | none => none
      | some mid => l.findFunctionInMod mid fnName

-- ============================================================================
-- Adding Packages & Checking Linkages (`move-vm-load` exact semantics)
-- ============================================================================

private def validateModuleConstants (cm : CompiledModule) : Bool := Id.run do
  let mut h := Heap.empty
  for i in [0:cm.constantPool.size] do
    let c := cm.constantPool[i]!
    let r := decodeConstRec h c.type_ 0 c.data 0 0
    if !r.ok || r.pos != c.data.size then
      return false
    h := r.heap
  return true

/-- Add a package to `Loader` (idempotent by `versionId`). -/
def Loader.addPackage (l0 : Loader) (inp : PackageInput) : Loader := Id.run do
  match l0.findPackageId inp.versionId with
  | some _ => return l0
  | none => ()
  -- Sort modules lexicographically by name
  let mut sorted := inp.modules
  for i in [1:sorted.size] do
    let key := sorted[i]!
    let mut j := i
    while j > 0 && strLt key.name sorted[j - 1]!.name do
      sorted := sorted.set! j sorted[j - 1]!
      j := j - 1
    sorted := sorted.set! j key

  let pkgId := l0.packages.size
  let atPkg : LoadLoc := .package inp.versionId

  -- Pass 1: Deserialize & validate
  let mut cms : Array CompiledModule := Array.emptyWithCapacity sorted.size
  let mut refusalStage : UInt8 := RefusalStage.none
  let mut refusal : Option LoadFail := none

  for i in [0:sorted.size] do
    let nm := sorted[i]!
    match Move.Format.deserialize nm.bytes l0.binaryCfg with
    | .err e =>
      refusalStage := RefusalStage.validate
      refusal := some (expectNoVerificationErrors ⟨e.major, e.hasSubStatus, e.subStatus, atPkg, e.offsets⟩)
      break
    | .ok cm =>
      if l0.validateOnLoad then
        if nm.name != cm.selfName then
          refusalStage := RefusalStage.validate
          refusal := some (expectNoVerificationErrors ⟨StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR, false, 0, atPkg, #[]⟩)
          break
        if !(bytesEq cm.selfAddress inp.originalId) then
          refusalStage := RefusalStage.validate
          refusal := some (expectNoVerificationErrors ⟨Move.Gas.Status.MISMATCHED_MODULE_IDS_IN_PACKAGE, false, 0, atPkg, #[]⟩)
          break
        if i > 0 && sorted[i - 1]!.name == nm.name then
          refusalStage := RefusalStage.validate
          refusal := some (expectNoVerificationErrors ⟨Move.Gas.Status.DUPLICATE_MODULE_NAME, false, 0, atPkg, #[]⟩)
          break
      cms := cms.push cm

  if refusalStage == RefusalStage.none && l0.validateOnLoad then
    if sorted.size == 0 then
      refusalStage := RefusalStage.validate
      refusal := some (expectNoVerificationErrors ⟨StatusCode.EMPTY_PACKAGE, false, 0, atPkg, #[]⟩)
    else
      for i in [0:cms.size] do
        let cm := cms[i]!
        if !validateModuleConstants cm then
          refusalStage := RefusalStage.validate
          refusal := some (expectNoVerificationErrors ⟨StatusCode.UNKNOWN_VERIFICATION_ERROR, false, 0, .module cm.selfAddress cm.selfName, #[]⟩)
          break

  -- Pass 2: JIT per-token type-node limit
  if refusalStage == RefusalStage.none && l0.jitLimits then
    for i in [0:cms.size] do
      if !jitTypesOk cms[i]! then
        refusalStage := RefusalStage.jit
        refusal := some ⟨Move.Gas.Status.VM_MAX_TYPE_NODES_REACHED, false, 0, atPkg, #[]⟩
        break

  if refusalStage != RefusalStage.none then
    let pkg : LoadedPackage := ⟨inp.versionId, inp.originalId, inp.version, inp.linkage, inp.typeOrigins, #[], refusalStage, refusal⟩
    return { l0 with packages := l0.packages.push pkg }

  -- Pass 3: Build modules, datatypes, functions, constants
  let mut constHeap := l0.constHeap
  let mut mods := l0.modules
  let mut dts := l0.datatypes
  let mut fns := l0.functions
  let mut pkgModIds : Array Nat := Array.emptyWithCapacity cms.size
  let plainCfg : Move.Gas.SizeCfg := ⟨false, true, true⟩

  for i in [0:cms.size] do
    let cm := cms[i]!
    let modId := mods.size
    let modName := cm.selfName
    let mut dtHandleTargets : Array Nat := Array.replicate cm.datatypeHandles.size NO_TARGET
    let mut structDtIds : Array Nat := Array.emptyWithCapacity cm.structDefs.size
    let mut enumDtIds : Array Nat := Array.emptyWithCapacity cm.enumDefs.size

    for si in [0:cm.structDefs.size] do
      let sd := cm.structDefs[si]!
      let dh := cm.datatypeHandles[sd.structHandle]!
      let dname := String.fromUTF8! cm.identifiers[dh.name]!
      let defId := definingIdOf inp.typeOrigins inp.originalId modName dname
      let did := dts.size
      dts := dts.push ⟨modId, si, dname, false, dh.typeParameters.size, dh.abilities, defId, sd.fields, #[]⟩
      structDtIds := structDtIds.push did
      dtHandleTargets := dtHandleTargets.set! sd.structHandle did

    for ei in [0:cm.enumDefs.size] do
      let ed := cm.enumDefs[ei]!
      let dh := cm.datatypeHandles[ed.enumHandle]!
      let dname := String.fromUTF8! cm.identifiers[dh.name]!
      let defId := definingIdOf inp.typeOrigins inp.originalId modName dname
      let did := dts.size
      dts := dts.push ⟨modId, ei, dname, true, dh.typeParameters.size, dh.abilities, defId, #[], ed.variants⟩
      enumDtIds := enumDtIds.push did
      dtHandleTargets := dtHandleTargets.set! ed.enumHandle did

    let mut fnIds : Array Nat := Array.emptyWithCapacity cm.functionDefs.size
    for fi in [0:cm.functionDefs.size] do
      let fd := cm.functionDefs[fi]!
      let fh := cm.functionHandles[fd.function]!
      let fname := String.fromUTF8! cm.identifiers[fh.name]!
      let params := cm.signatures[fh.parameters]!
      let returns := cm.signatures[fh.return_]!
      let fid := fns.size
      match fd.code with
      | none =>
        fns := fns.push ⟨modId, fi, fname, true, #[], #[], params, #[], returns,
                         params.size, fh.typeParameters.size⟩
      | some cu =>
        let locs := cm.signatures[cu.locals]!
        fns := fns.push ⟨modId, fi, fname, false, cu.code, cu.jumpTables, params, locs, returns,
                         params.size + locs.size, fh.typeParameters.size⟩
      fnIds := fnIds.push fid

    let mut consts : Array LoadedConstant := Array.emptyWithCapacity cm.constantPool.size
    let mut badConst := false
    for ci in [0:cm.constantPool.size] do
      let c := cm.constantPool[ci]!
      let rc := decodeConstRec constHeap c.type_ 0 c.data 0 0
      if !rc.ok || rc.pos != c.data.size then
        badConst := true
        break
      constHeap := rc.heap
      let absSz := abstractMemorySize constHeap rc.val plainCfg
      consts := consts.push ⟨rc.val, absSz, c.data.size.toUInt64⟩

    if badConst then
      let pkg : LoadedPackage := ⟨inp.versionId, inp.originalId, inp.version, inp.linkage, inp.typeOrigins, #[],
        RefusalStage.jit, some ⟨Move.Gas.Status.VERIFIER_INVARIANT_VIOLATION, false, 0, atPkg, #[]⟩⟩
      return { l0 with packages := l0.packages.push pkg }

    let localCalls : Array Nat := Array.replicate cm.functionHandles.size NO_TARGET
    mods := mods.push ⟨pkgId, modName, cm, fnIds, structDtIds, enumDtIds, consts, dtHandleTargets, localCalls⟩
    pkgModIds := pkgModIds.push modId

  -- Pass 4: Link same-package function calls
  for pi in [0:pkgModIds.size] do
    let mid := pkgModIds[pi]!
    let m := mods[mid]!
    let selfAddr := m.cm.selfAddress
    let mut lcalls := m.localCallTargets
    for fhIdx in [0:m.cm.functionHandles.size] do
      let fh := m.cm.functionHandles[fhIdx]!
      let mh := m.cm.moduleHandles[fh.module]!
      let targetAddr := m.cm.addressIdentifiers[mh.address]!
      if bytesEq targetAddr selfAddr then
        let targetModName := String.fromUTF8! m.cm.identifiers[mh.name]!
        let targetFnName := String.fromUTF8! m.cm.identifiers[fh.name]!
        -- Find module in pkgModIds
        for ti in [0:pkgModIds.size] do
          let tmid := pkgModIds[ti]!
          if mods[tmid]!.name == targetModName then
            let tfIds := mods[tmid]!.fnIds
            for fj in [0:tfIds.size] do
              let tfid := tfIds[fj]!
              if fns[tfid]!.name == targetFnName then
                lcalls := lcalls.set! fhIdx tfid
                break
            break
    mods := mods.set! mid { m with localCallTargets := lcalls }

  let pkg : LoadedPackage := ⟨inp.versionId, inp.originalId, inp.version, inp.linkage, inp.typeOrigins,
                              pkgModIds, RefusalStage.none, none⟩
  return ⟨l0.binaryCfg, l0.validateOnLoad, l0.jitLimits, constHeap,
          l0.packages.push pkg, mods, dts, fns⟩

/-- Exact mirror of `Runtime.checkLinkage` (`make_vm` linkage validation). -/
def Loader.checkLinkage (l : Loader) (linkage : Array LinkageEntry) : Option LoadFail := Id.run do
  let mut ids : Array ByteArray := Array.emptyWithCapacity linkage.size
  for i in [0:linkage.size] do
    ids := ids.push linkage[i]!.versionId
  -- Insertion sort by versionId bytewise
  for i in [1:ids.size] do
    let key := ids[i]!
    let mut j := i
    while j > 0 && bytesLt key ids[j - 1]! do
      ids := ids.set! j ids[j - 1]!
      j := j - 1
    ids := ids.set! j key
  -- 1. Missing packages (LINKER_ERROR -> expectNoVerificationErrors -> UNEXPECTED_VERIFIER_ERROR)
  for i in [0:ids.size] do
    let id := ids[i]!
    match l.findPackageId id with
    | none =>
      return some (expectNoVerificationErrors ⟨Move.Gas.Status.LINKER_ERROR, false, 0, .package id, #[]⟩)
    | some _ => ()
  -- 2. Validation refusals in sorted versionId order
  for i in [0:ids.size] do
    let id := ids[i]!
    match l.findPackageId id with
    | some pid =>
      let p := l.packages[pid]!
      if p.refusalStage == RefusalStage.validate then
        return p.refusal
    | none => ()
  -- 3. JIT refusals in sorted versionId order
  for i in [0:ids.size] do
    let id := ids[i]!
    match l.findPackageId id with
    | some pid =>
      let p := l.packages[pid]!
      if p.refusalStage == RefusalStage.jit then
        return p.refusal
    | none => ()
  -- 4. Original-id consistency check
  for i in [0:linkage.size] do
    let e := linkage[i]!
    match l.findPackageId e.versionId with
    | some pid =>
      if !(bytesEq l.packages[pid]!.originalId e.originalId) then
        return some ⟨StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR, false, 0, .undefined, #[]⟩
    | none => ()
  return none

-- ============================================================================
-- Generic Type Instantiation (linear preorder substitution, zero recursion)
-- ============================================================================

def instantiateToken (l : Loader) (modId : Nat) (tok : SignatureToken)
    (tyArgs : Array RuntimeType) : Option RuntimeType := Id.run do
  let mut out : Array RTNode := Array.emptyWithCapacity tok.size
  for i in [0:tok.size] do
    let n := tok[i]!
    let g := n.tag
    match tokenPrimRTTag g with
    | some pt => out := out.push ⟨pt, 0, 0⟩
    | none =>
      if g == TokenTag.typeParameter then
        if n.idx >= tyArgs.size then return none
        let arg := tyArgs[n.idx]!
        for j in [0:arg.size] do
          out := out.push arg[j]!
      else if g == TokenTag.vector then
        out := out.push ⟨RTTag.vector, 0, 1⟩
      else if g == TokenTag.reference then
        out := out.push ⟨RTTag.ref, 0, 1⟩
      else if g == TokenTag.mutableReference then
        out := out.push ⟨RTTag.mutRef, 0, 1⟩
      else if g == TokenTag.datatype then
        match l.resolveDatatypeHandle modId n.idx with
        | some did => out := out.push ⟨RTTag.datatype, did, 0⟩
        | none => return none
      else if g == TokenTag.datatypeInstantiation then
        match l.resolveDatatypeHandle modId n.idx with
        | some did => out := out.push ⟨RTTag.datatype, did, n.arity⟩
        | none => return none
      else
        return none
  return some out

def instantiateAll (l : Loader) (modId : Nat) (toks : Array SignatureToken)
    (tyArgs : Array RuntimeType) : Option (Array RuntimeType) := Id.run do
  let mut out : Array RuntimeType := Array.emptyWithCapacity toks.size
  for i in [0:toks.size] do
    match instantiateToken l modId toks[i]! tyArgs with
    | some rt => out := out.push rt
    | none => return none
  return some out

-- ============================================================================
-- BCS TypeTag Parsing, Encoding, and Canonical Formatting (`type_name`)
-- ============================================================================

structure TagParseRes where
  ok : Bool
  nodes : Array RTNode
  pos : Nat
  deriving Inhabited

private partial def parseTypeTagRec (l : Loader) (b : ByteArray) (pos0 depth : Nat)
    (acc0 : Array RTNode) : TagParseRes := Id.run do
  if depth > 256 then return ⟨false, acc0, pos0⟩
  let rt := Bcs.uleb32 b (Bcs.start pos0)
  if !rt.cur.ok then return ⟨false, acc0, pos0⟩
  let tag := rt.val
  let p := rt.cur.pos
  if tag == 0 then return ⟨true, acc0.push ⟨RTTag.bool, 0, 0⟩, p⟩
  else if tag == 1 then return ⟨true, acc0.push ⟨RTTag.u8, 0, 0⟩, p⟩
  else if tag == 2 then return ⟨true, acc0.push ⟨RTTag.u64, 0, 0⟩, p⟩
  else if tag == 3 then return ⟨true, acc0.push ⟨RTTag.u128, 0, 0⟩, p⟩
  else if tag == 4 then return ⟨true, acc0.push ⟨RTTag.address, 0, 0⟩, p⟩
  else if tag == 5 then return ⟨true, acc0.push ⟨RTTag.signer, 0, 0⟩, p⟩
  else if tag == 8 then return ⟨true, acc0.push ⟨RTTag.u16, 0, 0⟩, p⟩
  else if tag == 9 then return ⟨true, acc0.push ⟨RTTag.u32, 0, 0⟩, p⟩
  else if tag == 10 then return ⟨true, acc0.push ⟨RTTag.u256, 0, 0⟩, p⟩
  else if tag == 6 then
    return parseTypeTagRec l b p (depth + 1) (acc0.push ⟨RTTag.vector, 0, 1⟩)
  else if tag == 7 then
    if p + 32 > b.size then return ⟨false, acc0, p⟩
    let addr := b.extract p (p + 32)
    let p1 := p + 32
    let rml := Bcs.uleb32 b (Bcs.start p1)
    if !rml.cur.ok || rml.cur.pos + rml.val > b.size then return ⟨false, acc0, p1⟩
    if !(Bcs.utf8Valid b rml.cur.pos (rml.cur.pos + rml.val)) then return ⟨false, acc0, p1⟩
    let mname := String.fromUTF8! (b.extract rml.cur.pos (rml.cur.pos + rml.val))
    let p2 := rml.cur.pos + rml.val
    let rnl := Bcs.uleb32 b (Bcs.start p2)
    if !rnl.cur.ok || rnl.cur.pos + rnl.val > b.size then return ⟨false, acc0, p2⟩
    if !(Bcs.utf8Valid b rnl.cur.pos (rnl.cur.pos + rnl.val)) then return ⟨false, acc0, p2⟩
    let dname := String.fromUTF8! (b.extract rnl.cur.pos (rnl.cur.pos + rnl.val))
    let p3 := rnl.cur.pos + rnl.val
    let rna := Bcs.uleb32 b (Bcs.start p3)
    if !rna.cur.ok then return ⟨false, acc0, p3⟩
    let arity := rna.val
    let mut pCur := rna.cur.pos
    match l.findDatatypeByDefiningId addr mname dname with
    | none => return ⟨false, acc0, pCur⟩
    | some did =>
      if arity != l.datatypes[did]!.nTypeParams || arity > b.size - pCur then
        return ⟨false, acc0, pCur⟩
      let mut acc := acc0.push ⟨RTTag.datatype, did, arity⟩
      for _ in [0:arity] do
        let ra := parseTypeTagRec l b pCur (depth + 1) acc
        if !ra.ok then return ⟨false, acc, ra.pos⟩
        acc := ra.nodes
        pCur := ra.pos
      return ⟨true, acc, pCur⟩
  else
    return ⟨false, acc0, p⟩

def parseTypeTagBytes (l : Loader) (b : ByteArray) : Option RuntimeType :=
  let r := parseTypeTagRec l b 0 0 #[]
  if r.ok && r.pos == b.size then some r.nodes else none

/-- Encode `RuntimeType` as BCS `TypeTag` bytes (preorder linear loop). -/
def encodeTypeTagBcs (l : Loader) (t : RuntimeType) (useOriginalIds : Bool) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:t.size] do
    let n := t[i]!
    let g := n.tag
    if g == RTTag.bool then out := out.push 0
    else if g == RTTag.u8 then out := out.push 1
    else if g == RTTag.u64 then out := out.push 2
    else if g == RTTag.u128 then out := out.push 3
    else if g == RTTag.address then out := out.push 4
    else if g == RTTag.signer then out := out.push 5
    else if g == RTTag.vector then out := out.push 6
    else if g == RTTag.u16 then out := out.push 8
    else if g == RTTag.u32 then out := out.push 9
    else if g == RTTag.u256 then out := out.push 10
    else if g == RTTag.datatype then
      out := out.push 7
      let dt := l.datatypes[n.idx]!
      let m := l.modules[dt.modId]!
      let addr := if useOriginalIds then l.packages[m.pkgId]!.originalId else dt.definingId
      out := out ++ addr
      let mb := m.name.toUTF8
      out := Bcs.putUleb out mb.size
      out := out ++ mb
      let db := dt.name.toUTF8
      out := Bcs.putUleb out db.size
      out := out ++ db
      out := Bcs.putUleb out n.arity
  return out

private structure CanonRes where
  out : ByteArray
  nextIdx : Nat
  deriving Inhabited

private partial def writeCanonicalRec (l : Loader) (t : RuntimeType) (idx : Nat)
    (useOriginalIds withPrefix : Bool) (out0 : ByteArray) : CanonRes := Id.run do
  if idx >= t.size then return ⟨out0, idx⟩
  let n := t[idx]!
  let g := n.tag
  if g == RTTag.bool then return ⟨out0 ++ "bool".toUTF8, idx + 1⟩
  else if g == RTTag.u8 then return ⟨out0 ++ "u8".toUTF8, idx + 1⟩
  else if g == RTTag.u16 then return ⟨out0 ++ "u16".toUTF8, idx + 1⟩
  else if g == RTTag.u32 then return ⟨out0 ++ "u32".toUTF8, idx + 1⟩
  else if g == RTTag.u64 then return ⟨out0 ++ "u64".toUTF8, idx + 1⟩
  else if g == RTTag.u128 then return ⟨out0 ++ "u128".toUTF8, idx + 1⟩
  else if g == RTTag.u256 then return ⟨out0 ++ "u256".toUTF8, idx + 1⟩
  else if g == RTTag.address then return ⟨out0 ++ "address".toUTF8, idx + 1⟩
  else if g == RTTag.signer then return ⟨out0 ++ "signer".toUTF8, idx + 1⟩
  else if g == RTTag.vector then
    let r := writeCanonicalRec l t (idx + 1) useOriginalIds withPrefix (out0 ++ "vector<".toUTF8)
    return ⟨r.out.push 62, r.nextIdx⟩ -- '>'
  else if g == RTTag.datatype then
    let dt := l.datatypes[n.idx]!
    let m := l.modules[dt.modId]!
    let addr := if useOriginalIds then l.packages[m.pkgId]!.originalId else dt.definingId
    let mut out := out0
    if withPrefix then out := out ++ "0x".toUTF8
    out := out ++ (Hex.encode addr).toUTF8
    out := out ++ "::".toUTF8
    out := out ++ m.name.toUTF8
    out := out ++ "::".toUTF8
    out := out ++ dt.name.toUTF8
    let mut cur := idx + 1
    if n.arity > 0 then
      out := out.push 60 -- '<'
      for k in [0:n.arity] do
        if k > 0 then out := out.push 44 -- ','
        let r := writeCanonicalRec l t cur useOriginalIds withPrefix out
        out := r.out
        cur := r.nextIdx
      out := out.push 62 -- '>'
    return ⟨out, cur⟩
  else
    return ⟨out0, idx + 1⟩

/-- `TypeTag::to_canonical_string(with_prefix)`. -/
def canonicalTypeBytes (l : Loader) (t : RuntimeType) (useOriginalIds withPrefix : Bool) : ByteArray :=
  (writeCanonicalRec l t 0 useOriginalIds withPrefix ByteArray.empty).out

def canonicalTypeString (l : Loader) (t : RuntimeType) (useOriginalIds withPrefix : Bool) : String :=
  String.fromUTF8! (canonicalTypeBytes l t useOriginalIds withPrefix)

-- ============================================================================
-- Layout Limits Check (`type_to_type_layout` depth & node bounds)
-- ============================================================================

private structure LayoutState where
  ok : Bool
  depth : Nat
  nodes : Nat
  deriving Inhabited

private partial def layoutFitsRec (l : Loader) (t : RuntimeType) (maxDepth maxNodes : Nat)
    (legacy : Bool) (st0 : LayoutState) : LayoutState := Id.run do
  if !st0.ok || t.size == 0 then return ⟨false, st0.depth, st0.nodes⟩
  let mut depth := st0.depth
  let mut nodes := st0.nodes
  if legacy then
    if nodes > maxNodes || depth > maxDepth then return ⟨false, depth, nodes⟩
    depth := depth + 1
    nodes := nodes + 1
  else
    depth := depth + 1
    nodes := nodes + 1
    if depth > maxDepth || nodes > maxNodes then return ⟨false, depth, nodes⟩

  let n := t[0]!
  let g := n.tag
  if g == RTTag.ref || g == RTTag.mutRef || g == RTTag.param then
    return ⟨false, depth, nodes⟩
  else if g == RTTag.vector then
    let r := layoutFitsRec l (rtElemType t) maxDepth maxNodes legacy ⟨true, depth, nodes⟩
    if !r.ok then return r
    depth := r.depth
    nodes := r.nodes
  else if g == RTTag.datatype then
    if !legacy && (depth > maxDepth || nodes > maxNodes) then return ⟨false, depth, nodes⟩
    let dt := l.datatypes[n.idx]!
    let targs := rtDatatypeArgs t
    if dt.isEnum then
      for vi in [0:dt.variants.size] do
        if !legacy then
          nodes := nodes + 1
          if nodes > maxNodes then return ⟨false, depth, nodes⟩
        let vd := dt.variants[vi]!
        for fi in [0:vd.fields.size] do
          match instantiateToken l dt.modId vd.fields[fi]!.signature targs with
          | none => return ⟨false, depth, nodes⟩
          | some ft =>
            let r := layoutFitsRec l ft maxDepth maxNodes legacy ⟨true, depth, nodes⟩
            if !r.ok then return r
            depth := r.depth
            nodes := r.nodes
    else
      for fi in [0:dt.fields.size] do
        match instantiateToken l dt.modId dt.fields[fi]!.signature targs with
        | none => return ⟨false, depth, nodes⟩
        | some ft =>
          let r := layoutFitsRec l ft maxDepth maxNodes legacy ⟨true, depth, nodes⟩
          if !r.ok then return r
          depth := r.depth
          nodes := r.nodes
    if !legacy && (depth > maxDepth || nodes > maxNodes) then return ⟨false, depth, nodes⟩

  if !legacy && (depth > maxDepth || nodes > maxNodes) then return ⟨false, depth, nodes⟩
  return ⟨true, depth - 1, nodes⟩

def layoutFits (l : Loader) (t : RuntimeType) (maxDepth maxNodes : Nat) (legacy : Bool) : Bool :=
  (layoutFitsRec l t maxDepth maxNodes legacy ⟨true, 0, 0⟩).ok

mutual
private partial def datatypeLayoutNodesRec (l : Loader) (dtId : Nat) (argCounts : Array UInt64)
    (depth : Nat) : UInt64 := Id.run do
  if depth > 512 || dtId >= l.datatypes.size then return 1
  let dt := l.datatypes[dtId]!
  let mut acc : UInt64 := 1
  if dt.isEnum then
    for vi in [0:dt.variants.size] do
      acc := Move.Gas.u64AddSat acc 1
      let vd := dt.variants[vi]!
      for fi in [0:vd.fields.size] do
        let (cnt, _) := tokenLayoutNodesRec l dt.modId vd.fields[fi]!.signature 0 argCounts (depth + 1)
        acc := Move.Gas.u64AddSat acc cnt
  else
    for fi in [0:dt.fields.size] do
      let (cnt, _) := tokenLayoutNodesRec l dt.modId dt.fields[fi]!.signature 0 argCounts (depth + 1)
      acc := Move.Gas.u64AddSat acc cnt
  return acc

private partial def tokenLayoutNodesRec (l : Loader) (modId : Nat) (tok : SignatureToken)
    (idx0 : Nat) (argCounts : Array UInt64) (depth : Nat) : UInt64 × Nat := Id.run do
  if depth > 512 || idx0 >= tok.size then return (1, idx0)
  let n := tok[idx0]!
  let g := n.tag
  let next := idx0 + 1
  match tokenPrimRTTag g with
  | some _ => return (1, next)
  | none =>
    if g == TokenTag.typeParameter then
      return (if n.idx < argCounts.size then argCounts[n.idx]! else 1, next)
    else if g == TokenTag.vector || g == TokenTag.reference || g == TokenTag.mutableReference then
      let (inner, p1) := tokenLayoutNodesRec l modId tok next argCounts (depth + 1)
      return (Move.Gas.u64AddSat 1 inner, p1)
    else if g == TokenTag.datatype then
      match l.resolveDatatypeHandle modId n.idx with
      | some did => return (datatypeLayoutNodesRec l did #[] (depth + 1), next)
      | none => return (1, next)
    else if g == TokenTag.datatypeInstantiation then
      let mut sub : Array UInt64 := Array.emptyWithCapacity n.arity
      let mut p := next
      for _ in [0:n.arity] do
        let (c, p1) := tokenLayoutNodesRec l modId tok p argCounts (depth + 1)
        sub := sub.push c
        p := p1
      match l.resolveDatatypeHandle modId n.idx with
      | some did => return (datatypeLayoutNodesRec l did sub (depth + 1), p)
      | none => return (1, p)
    else
      return (1, next)
end

/-- Expanded runtime layout node count (`VMDispatchTables::type_size_of(ty).layout_size`,
Protocol 143 `layout_node_cost`): primitive = 1, vector/ref = 1 + inner,
struct = 1 + sum(fields), enum = 1 + sum(1 + sum(variant_fields)).
Computes linearly through datatype signatures using argument node counts to avoid
exponential instantiation blowup on nested generic types. -/
partial def typeLayoutNodes (l : Loader) (t : RuntimeType) : UInt64 := Id.run do
  if t.size == 0 then return 1
  let n := t[0]!
  let g := n.tag
  if g == RTTag.vector || g == RTTag.ref || g == RTTag.mutRef then
    return Move.Gas.u64AddSat 1 (typeLayoutNodes l (rtElemType t))
  else if g == RTTag.datatype then
    let targs := rtDatatypeArgs t
    let mut argCounts : Array UInt64 := Array.emptyWithCapacity targs.size
    for i in [0:targs.size] do
      argCounts := argCounts.push (typeLayoutNodes l targs[i]!)
    return datatypeLayoutNodesRec l n.idx argCounts 0
  else
    return 1

-- ============================================================================
-- BCS Value Deserialization & Serialization by `RuntimeType`
-- ============================================================================

structure DeserValRes where
  ok : Bool
  heap : Heap
  val : Value
  pos : Nat
  deriving Inhabited

partial def deserializeValueRec (l : Loader) (h : Heap) (t : RuntimeType)
    (b : ByteArray) (pos depth : Nat) : DeserValRes := Id.run do
  if depth > 1024 || t.size == 0 then return ⟨false, h, Value.invalid, pos⟩
  let n := t[0]!
  let g := n.tag
  if g == RTTag.vector then
    let rn := Bcs.uleb32 b (Bcs.start pos)
    if !rn.cur.ok then return ⟨false, h, Value.invalid, pos⟩
    let count := rn.val
    let p := rn.cur.pos
    if count > b.size - p then return ⟨false, h, Value.invalid, p⟩
    let elemTy := rtElemType t
    let k := rtVecKind elemTy
    if k != ContainerKind.vec then
      let w := ContainerKind.elemWidth k
      let nBytes := count * w
      if p + nBytes > b.size then return ⟨false, h, Value.invalid, p⟩
      if k == ContainerKind.vecBool then
        for i in [0:nBytes] do
          if b[p + i]! > 1 then return ⟨false, h, Value.invalid, p + i⟩
      let slice := b.extract p (p + nBytes)
      let r := h.allocContainer ⟨k, 0, count, #[], slice⟩
      return ⟨true, r.heap, Value.mkContainer r.idx, p + nBytes⟩
    else
      let mut hCur := h
      let mut pCur := p
      let mut vals : Array Value := Array.emptyWithCapacity count
      for _ in [0:count] do
        let ri := deserializeValueRec l hCur elemTy b pCur (depth + 1)
        if !ri.ok then return ⟨false, hCur, Value.invalid, ri.pos⟩
        hCur := ri.heap
        pCur := ri.pos
        vals := vals.push ri.val
      let r := hCur.allocContainer ⟨ContainerKind.vec, 0, count, vals, ByteArray.empty⟩
      return ⟨true, r.heap, Value.mkContainer r.idx, pCur⟩
  else if g == RTTag.datatype then
    let dt := l.datatypes[n.idx]!
    let targs := rtDatatypeArgs t
    if dt.isEnum then
      let rtag := Bcs.uleb32 b (Bcs.start pos)
      if !rtag.cur.ok || rtag.val >= dt.variants.size then return ⟨false, h, Value.invalid, pos⟩
      let vtag := rtag.val
      let fields := dt.variants[vtag]!.fields
      let mut hCur := h
      let mut pCur := rtag.cur.pos
      let mut vals : Array Value := Array.emptyWithCapacity fields.size
      for fi in [0:fields.size] do
        match instantiateToken l dt.modId fields[fi]!.signature targs with
        | none => return ⟨false, hCur, Value.invalid, pCur⟩
        | some ft =>
          let rf := deserializeValueRec l hCur ft b pCur (depth + 1)
          if !rf.ok then return ⟨false, hCur, Value.invalid, rf.pos⟩
          hCur := rf.heap
          pCur := rf.pos
          vals := vals.push rf.val
      let r := hCur.allocVariant vtag vals
      return ⟨true, r.heap, r.val, pCur⟩
    else
      let fields := dt.fields
      let mut hCur := h
      let mut pCur := pos
      let mut vals : Array Value := Array.emptyWithCapacity fields.size
      for fi in [0:fields.size] do
        match instantiateToken l dt.modId fields[fi]!.signature targs with
        | none => return ⟨false, hCur, Value.invalid, pCur⟩
        | some ft =>
          let rf := deserializeValueRec l hCur ft b pCur (depth + 1)
          if !rf.ok then return ⟨false, hCur, Value.invalid, rf.pos⟩
          hCur := rf.heap
          pCur := rf.pos
          vals := vals.push rf.val
      let r := hCur.allocStruct vals
      return ⟨true, r.heap, r.val, pCur⟩
  else if g == RTTag.ref || g == RTTag.mutRef || g == RTTag.param then
    return ⟨false, h, Value.invalid, pos⟩
  else
    let rp := decodePrimAt h g b pos
    return ⟨rp.ok, rp.heap, rp.val, rp.pos⟩

/-- Strict BCS value deserialization consuming all of `bytes`. Strips outer `&`/`&mut` if present. -/
def deserializeArg (l : Loader) (h : Heap) (paramTy : RuntimeType) (bytes : ByteArray) : Option HeapVal :=
  let inner := rtStripRef paramTy
  let r := deserializeValueRec l h inner bytes 0 0
  if r.ok && r.pos == bytes.size then some ⟨r.heap, r.val⟩ else none

partial def serializeValueRec (l : Loader) (h : Heap) (t : RuntimeType) (v : Value)
    (out0 : ByteArray) : Option ByteArray := Id.run do
  if t.size == 0 then return none
  let n := t[0]!
  let g := n.tag
  if g == RTTag.bool || g == RTTag.u8 then
    return some (out0.push v.a.toUInt8)
  else if g == RTTag.u16 then
    return some (Fast.push16 out0 v.a)
  else if g == RTTag.u32 then
    return some (Fast.push32 out0 v.a)
  else if g == RTTag.u64 then
    return some (Fast.push64 out0 v.a)
  else if g == RTTag.u128 then
    return some (Fast.push64 (Fast.push64 out0 v.a) v.b)
  else if g == RTTag.u256 || g == RTTag.address then
    let o := v.a.toNat * 32
    return some (out0 ++ h.boxes.extract o (o + 32))
  else if g == RTTag.signer then
    let c := h.containers[v.a.toNat]!
    let addrVal := c.vals[0]!
    let o := addrVal.a.toNat * 32
    return some (out0 ++ h.boxes.extract o (o + 32))
  else if g == RTTag.vector then
    let c := h.containers[v.a.toNat]!
    let mut out := Bcs.putUleb out0 c.len
    if ContainerKind.isPrimVec c.kind then
      let nBytes := c.len * ContainerKind.elemWidth c.kind
      return some (out ++ c.bytes.extract 0 nBytes)
    else
      let elemTy := rtElemType t
      for i in [0:c.len] do
        match serializeValueRec l h elemTy c.vals[i]! out with
        | some o2 => out := o2
        | none => return none
      return some out
  else if g == RTTag.datatype then
    let dt := l.datatypes[n.idx]!
    let targs := rtDatatypeArgs t
    let c := h.containers[v.a.toNat]!
    let mut out := out0
    if dt.isEnum then
      out := Bcs.putUleb out c.variantTag
      let fields := dt.variants[c.variantTag]!.fields
      for fi in [0:fields.size] do
        match instantiateToken l dt.modId fields[fi]!.signature targs with
        | none => return none
        | some ft =>
          match serializeValueRec l h ft c.vals[fi]! out with
          | some o2 => out := o2
          | none => return none
      return some out
    else
      let fields := dt.fields
      for fi in [0:fields.size] do
        match instantiateToken l dt.modId fields[fi]!.signature targs with
        | none => return none
        | some ft =>
          match serializeValueRec l h ft c.vals[fi]! out with
          | some o2 => out := o2
          | none => return none
      return some out
  else
    return none

def serializeValue (l : Loader) (h : Heap) (t : RuntimeType) (v : Value) : Option ByteArray :=
  serializeValueRec l h t v ByteArray.empty

-- ============================================================================
-- `ZUIMVPK1` packages.bin Binary Loader (for conformance & tooling)
-- ============================================================================

def loadPackagesBin (l0 : Loader) (bytes : ByteArray) : Option Loader := Id.run do
  if bytes.size < 12 then return none
  let magic := "ZUIMVPK1".toUTF8
  if !(Fast.sameAt bytes 0 magic 0 8) then return none
  let count := (Fast.le32 bytes 8).toNat
  let mut pos : Nat := 12
  let mut l := l0
  for _ in [0:count] do
    if pos + 76 > bytes.size then return none
    let vid := bytes.extract pos (pos + 32); pos := pos + 32
    let oid := bytes.extract pos (pos + 32); pos := pos + 32
    let ver := Fast.le64 bytes pos; pos := pos + 8
    let nl := (Fast.le32 bytes pos).toNat; pos := pos + 4
    if nl > (bytes.size - pos) / 64 then return none
    let mut linkage : Array LinkageEntry := Array.emptyWithCapacity (min nl (bytes.size - pos))
    for _ in [0:nl] do
      let a := bytes.extract pos (pos + 32); pos := pos + 32
      let b := bytes.extract pos (pos + 32); pos := pos + 32
      linkage := linkage.push ⟨a, b⟩
    if pos + 4 > bytes.size then return none
    let nt := (Fast.le32 bytes pos).toNat; pos := pos + 4
    if nt > (bytes.size - pos) / 40 then return none
    let mut origins : Array TypeOrigin := Array.emptyWithCapacity (min nt (bytes.size - pos))
    for _ in [0:nt] do
      if pos + 4 > bytes.size then return none
      let ml := (Fast.le32 bytes pos).toNat; pos := pos + 4
      if pos + ml + 4 > bytes.size then return none
      if !(Bcs.utf8Valid bytes pos (pos + ml)) then return none
      let mn := String.fromUTF8! (bytes.extract pos (pos + ml)); pos := pos + ml
      let tl := (Fast.le32 bytes pos).toNat; pos := pos + 4
      if pos + tl + 32 > bytes.size then return none
      if !(Bcs.utf8Valid bytes pos (pos + tl)) then return none
      let tn := String.fromUTF8! (bytes.extract pos (pos + tl)); pos := pos + tl
      let defId := bytes.extract pos (pos + 32); pos := pos + 32
      origins := origins.push ⟨mn, tn, defId⟩
    if pos + 4 > bytes.size then return none
    let nm := (Fast.le32 bytes pos).toNat; pos := pos + 4
    if nm > (bytes.size - pos) / 8 then return none
    let mut mods : Array NamedModule := Array.emptyWithCapacity (min nm (bytes.size - pos))
    for _ in [0:nm] do
      if pos + 4 > bytes.size then return none
      let ml := (Fast.le32 bytes pos).toNat; pos := pos + 4
      if pos + ml + 4 > bytes.size then return none
      if !(Bcs.utf8Valid bytes pos (pos + ml)) then return none
      let mn := String.fromUTF8! (bytes.extract pos (pos + ml)); pos := pos + ml
      let bl := (Fast.le32 bytes pos).toNat; pos := pos + 4
      if pos + bl > bytes.size then return none
      let mb := bytes.extract pos (pos + bl); pos := pos + bl
      mods := mods.push ⟨mn, mb⟩
    l := l.addPackage ⟨vid, oid, ver, linkage, origins, mods⟩
  return some l.linkAllDatatypes

end Loader
end Move
