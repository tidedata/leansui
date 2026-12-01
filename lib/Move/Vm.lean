import Fast
import Move.Format
import Move.Gas
import Move.Value
import Move.Loader
import Move.Natives
import Sui.Protocol

/-!
# Move Bytecode Interpreter VM

Exact port of `zui/src/move/vm/interp.zig` (`move-vm-runtime` 1.83/1.84 `execution/interpreter`)
with `SuiGasMeter`, supporting all Move v6 & v7 opcodes (`0x01..0x56`), type instantiation
node limits, value depth formula checking, exact gas charging & high-water marks, and
extensible native dispatch via `Move.Natives`.
-/

namespace Move
namespace Vm

open Move.Format
open Move.Gas
open Move.Value
open Move.Loader
open Move.Natives

def OPERAND_STACK_SIZE_LIMIT : Nat := 1024
def CALL_STACK_SIZE_LIMIT : Nat := 1024
def MAX_TYPE_INSTANTIATION_NODES : UInt64 := 128

def LATEST_EXECUTION_VERSION : UInt64 := 5

structure ExecConfig where
  vectorLenMax : UInt64
  maxValueDepth : Option UInt64
  maxTypeNodes : UInt64
  ldConstAbstractSize : Bool
  executionVersion : UInt64
  legacyLayoutCount : Bool
  deriving Inhabited

def ExecConfig.legacyVm (c : ExecConfig) : Bool :=
  c.executionVersion < 4

def ExecConfig.fromProtocol (pv : Nat) : ExecConfig :=
  let gasCfg := Sui.Protocol.gasConfig pv
  let lim := Sui.Protocol.execLimits pv
  let ev : UInt64 := match lim.executionVersion with | some v => v | none => 0
  let maxTN : UInt64 := match lim.maxTypeToLayoutNodes with | some v => v | none => 256
  let hasVariantNodes : Bool := match Sui.Protocol.lookupFeature pv "variant_nodes" with | some b => b | none => false
  let legacyLay : Bool := ev < 4 && (ev < 3 || !hasVariantNodes)
  ⟨lim.maxMoveVectorLen, lim.maxMoveValueDepth, maxTN, gasCfg.chargeLdConstAbstractSize, ev, legacyLay⟩

structure VmError where
  major : Nat
  hasSub : Bool
  sub : UInt64
  modId : Option Nat
  hasOff : Bool
  offFdef : Nat
  offPc : Nat
  deriving Inhabited

def VmError.mkSimple (major : Nat) : VmError :=
  ⟨major, false, 0, none, false, 0, 0⟩

def finalizeExecutionError (cfg : ExecConfig) (rawErr : Bool) (e : VmError) : VmError :=
  if e.major < 1000 || e.major >= 2000 then e
  else if cfg.legacyVm then
    if rawErr then e
    else ⟨StatusCode.VERIFICATION_ERROR, false, 0, e.modId, false, 0, 0⟩
  else
    ⟨StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR, false, 0, e.modId, false, 0, 0⟩

inductive VmOutcome where
  | ok (vals : Array Value)
  | err (error : VmError)
  | unimplementedNative (addr : ByteArray) (modName : String) (fnName : String)
  deriving Inhabited

-- ============================================================================
-- Depth Formula (for `Pack`, `PackGeneric`, `PackVariant`, `VecPack`)
-- ============================================================================

structure DepthTerm where
  paramIdx : Nat
  factor : UInt64
  deriving Inhabited

structure DepthFormula where
  terms : Array DepthTerm
  constant : UInt64
  deriving Inhabited

private def DepthFormula.solve (f : DepthFormula) (depths : Array UInt64) : Option UInt64 := Id.run do
  let mut d := f.constant
  for i in [0:f.terms.size] do
    let t := f.terms[i]!
    if t.paramIdx >= depths.size then return none
    let v := u64AddSat depths[t.paramIdx]! t.factor
    if v > d then d := v
  return some d

private def DepthFormula.addConst (f : DepthFormula) (c : UInt64) : DepthFormula := Id.run do
  let mut ts : Array DepthTerm := Array.emptyWithCapacity f.terms.size
  for i in [0:f.terms.size] do
    let t := f.terms[i]!
    ts := ts.push ⟨t.paramIdx, u64AddSat t.factor c⟩
  return ⟨ts, u64AddSat f.constant c⟩

private def normalizeFormulas (fs : Array DepthFormula) : DepthFormula := Id.run do
  let mut terms : Array DepthTerm := #[]
  let mut constant : UInt64 := 0
  for i in [0:fs.size] do
    let f := fs[i]!
    if f.constant > constant then constant := f.constant
    for j in [0:f.terms.size] do
      let t := f.terms[j]!
      let mut found := false
      for k in [0:terms.size] do
        if terms[k]!.paramIdx == t.paramIdx then
          if t.factor > terms[k]!.factor then
            terms := terms.set! k ⟨t.paramIdx, t.factor⟩
          found := true
          break
      if !found then
        terms := terms.push t
  -- Insertion sort by paramIdx
  for i in [1:terms.size] do
    let key := terms[i]!
    let mut j := i
    while j > 0 && key.paramIdx < terms[j - 1]!.paramIdx do
      terms := terms.set! j terms[j - 1]!
      j := j - 1
    terms := terms.set! j key
  return ⟨terms, constant⟩

private structure FormulaState where
  cache : Array (Option DepthFormula)
  depth : UInt64
  nodes : UInt64
  maxDepth : UInt64
  maxNodes : UInt64
  err : Nat
  deriving Inhabited

private def FormulaState.check (st : FormulaState) : FormulaState :=
  if st.err != 0 then st
  else if st.depth > st.maxDepth then { st with err := Status.VM_MAX_TYPE_DEPTH_REACHED }
  else if st.nodes > st.maxNodes then { st with err := Status.VM_MAX_TYPE_NODES_REACHED }
  else st

private structure FormulaRes where
  st : FormulaState
  formula : DepthFormula
  nextTokIdx : Nat
  deriving Inhabited

private partial def computeFormula (loader : Loader) (isDt : Bool) (dtId modId : Nat)
    (tok : SignatureToken) (tokIdx : Nat) (st0 : FormulaState) : FormulaRes := Id.run do
  if isDt then
    let st1 := st0.check
    if st1.err != 0 then return ⟨st1, ⟨#[], 0⟩, 0⟩
    match st1.cache[dtId]! with
    | some f => return ⟨st1, f, 0⟩
    | none => ()
    let dt := loader.datatypes[dtId]!
    let mut st := st1
    let mut parts : Array DepthFormula := #[]
    if dt.isEnum then
      for vi in [0:dt.variants.size] do
        let vd := dt.variants[vi]!
        for fi in [0:vd.fields.size] do
          let r := computeFormula loader false 0 dt.modId vd.fields[fi]!.signature 0 st
          st := r.st
          if st.err != 0 then return ⟨st, ⟨#[], 0⟩, 0⟩
          parts := parts.push r.formula
    else
      for fi in [0:dt.fields.size] do
        let r := computeFormula loader false 0 dt.modId dt.fields[fi]!.signature 0 st
        st := r.st
        if st.err != 0 then return ⟨st, ⟨#[], 0⟩, 0⟩
        parts := parts.push r.formula
    let f := (normalizeFormulas parts).addConst 1
    st := { st with cache := st.cache.set! dtId (some f) }
    st := st.check
    return ⟨st, f, 0⟩
  else
    let st1 := ({ st0 with depth := u64AddSat st0.depth 1, nodes := u64AddSat st0.nodes 1 }).check
    if st1.err != 0 then return ⟨st1, ⟨#[], 0⟩, tokIdx⟩
    if tokIdx >= tok.size then
      return ⟨{ st1 with err := StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR }, ⟨#[], 0⟩, tokIdx⟩
    let n := tok[tokIdx]!
    let g := n.tag
    let mut st := st1
    let mut resF : DepthFormula := ⟨#[], 1⟩
    let mut nextI := tokIdx + 1
    if g == TokenTag.vector || g == TokenTag.reference || g == TokenTag.mutableReference then
      let r := computeFormula loader false 0 modId tok nextI st
      st := r.st
      if st.err != 0 then return ⟨st, ⟨#[], 0⟩, r.nextTokIdx⟩
      resF := r.formula.addConst 1
      nextI := r.nextTokIdx
    else if g == TokenTag.typeParameter then
      resF := ⟨#[⟨n.idx, 0⟩], 0⟩
    else if g == TokenTag.datatype then
      match loader.resolveDatatypeHandle modId n.idx with
      | none => return ⟨{ st with err := StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR }, ⟨#[], 0⟩, nextI⟩
      | some did =>
        let r := computeFormula loader true did 0 #[] 0 st
        st := r.st
        if st.err != 0 then return ⟨st, ⟨#[], 0⟩, nextI⟩
        resF := r.formula
    else if g == TokenTag.datatypeInstantiation then
      let mut argFs : Array DepthFormula := Array.emptyWithCapacity n.arity
      let mut cur := nextI
      for _ in [0:n.arity] do
        let ra := computeFormula loader false 0 modId tok cur st
        st := ra.st
        if st.err != 0 then return ⟨st, ⟨#[], 0⟩, ra.nextTokIdx⟩
        argFs := argFs.push ra.formula
        cur := ra.nextTokIdx
      nextI := cur
      match loader.resolveDatatypeHandle modId n.idx with
      | none => return ⟨{ st with err := StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR }, ⟨#[], 0⟩, nextI⟩
      | some did =>
        let rdt := computeFormula loader true did 0 #[] 0 st
        st := rdt.st
        if st.err != 0 then return ⟨st, ⟨#[], 0⟩, nextI⟩
        let df := rdt.formula
        let mut parts : Array DepthFormula := #[⟨#[], df.constant⟩]
        for ti in [0:df.terms.size] do
          let tm := df.terms[ti]!
          if tm.paramIdx >= argFs.size then
            return ⟨{ st with err := StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR }, ⟨#[], 0⟩, nextI⟩
          parts := parts.push (argFs[tm.paramIdx]!.addConst tm.factor)
        resF := normalizeFormulas parts
    st := st.check
    if st.err != 0 then return ⟨st, ⟨#[], 0⟩, nextI⟩
    st := { st with depth := st.depth - 1 }
    return ⟨st, resF, nextI⟩

private structure DepthCheckRes where
  cache : Array (Option DepthFormula)
  depth : UInt64
  err : Nat
  deriving Inhabited

private partial def checkDepthRec (loader : Loader) (cfg : ExecConfig) (cache0 : Array (Option DepthFormula))
    (ty : RuntimeType) (cur maxD : UInt64) : DepthCheckRes := Id.run do
  if ty.size == 0 then return ⟨cache0, cur, StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR⟩
  let n := ty[0]!
  let g := n.tag
  if g == RTTag.vector || g == RTTag.ref || g == RTTag.mutRef then
    let nextCur := u64AddSat cur 1
    if nextCur > maxD then return ⟨cache0, nextCur, Status.VM_MAX_VALUE_DEPTH_REACHED⟩
    return checkDepthRec loader cfg cache0 (rtSlice ty 1 ty.size) nextCur maxD
  else if g == RTTag.datatype then
    let mut cache := cache0
    let mut depths : Array UInt64 := Array.emptyWithCapacity n.arity
    if n.arity > 0 then
      let args := rtDatatypeArgs ty
      for i in [0:args.size] do
        if cur > maxD then return ⟨cache, cur, Status.VM_MAX_VALUE_DEPTH_REACHED⟩
        let ra := checkDepthRec loader cfg cache args[i]! cur maxD
        cache := ra.cache
        if ra.err != 0 then return ⟨cache, ra.depth, ra.err⟩
        depths := depths.push ra.depth
    let maxDFormula : UInt64 :=
      if cfg.legacyVm then MAX_U64
      else match cfg.maxValueDepth with | some m => m | none => 128
    let maxNFormula : UInt64 := if cfg.legacyVm then MAX_U64 else cfg.maxTypeNodes
    let rf := computeFormula loader true n.idx 0 #[] 0 ⟨cache, 0, 0, maxDFormula, maxNFormula, 0⟩
    cache := rf.st.cache
    if rf.st.err != 0 then return ⟨cache, cur, rf.st.err⟩
    match rf.formula.solve depths with
    | none => return ⟨cache, cur, StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR⟩
    | some add =>
      let res := u64AddSat cur add
      if res > maxD then return ⟨cache, res, Status.VM_MAX_VALUE_DEPTH_REACHED⟩
      return ⟨cache, res, 0⟩
  else if g == RTTag.param then
    return ⟨cache0, cur, StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR⟩
  else
    let nextCur := u64AddSat cur 1
    if nextCur > maxD then return ⟨cache0, nextCur, Status.VM_MAX_VALUE_DEPTH_REACHED⟩
    return ⟨cache0, nextCur, 0⟩

-- ============================================================================
-- Type Instantiation Node Checks (`MAX_TYPE_INSTANTIATION_NODES`)
-- ============================================================================

private def substNodes (tok : SignatureToken) (tyNodes : Array UInt64) : UInt64 := Id.run do
  let mut n : UInt64 := tok.size.toUInt64
  if tyNodes.size == 0 then return n
  for i in [0:tok.size] do
    let nd := tok[i]!
    if nd.tag == TokenTag.typeParameter && nd.idx < tyNodes.size then
      n := u64AddSat n tyNodes[nd.idx]!
  return n

private def typeParamCount (tok : SignatureToken) : UInt64 := Id.run do
  let mut n : UInt64 := 0
  for i in [0:tok.size] do
    if tok[i]!.tag == TokenTag.typeParameter then n := n + 1
  return n

private def nodesStatus (cfg : ExecConfig) : Nat :=
  if cfg.legacyVm then Status.TOO_MANY_TYPE_NODES else Status.VM_MAX_TYPE_NODES_REACHED

private def checkSubstLegacy (tok : SignatureToken) (tyNodesSum : UInt64) : Nat :=
  if tok.size > 0 && tok[0]!.tag == TokenTag.datatypeInstantiation then
    if u64AddSat tyNodesSum tok.size.toUInt64 > MAX_TYPE_INSTANTIATION_NODES then
      Status.TOO_MANY_TYPE_NODES
    else 0
  else 0

private def checkSubst (cfg : ExecConfig) (tok : SignatureToken) (tyNodes : Array UInt64)
    (tyNodesSum : UInt64) : Nat :=
  if cfg.legacyVm then
    if tyNodes.size == 0 then 0 else checkSubstLegacy tok tyNodesSum
  else if tok.size == 1 && tyNodes.size == 0 then 0
  else if substNodes tok tyNodes > MAX_TYPE_INSTANTIATION_NODES then
    Status.VM_MAX_TYPE_NODES_REACHED
  else 0

private def checkDatatypeInst (cfg : ExecConfig) (sig : Array SignatureToken)
    (tyNodes : Array UInt64) (tyNodesSum : UInt64) : Nat := Id.run do
  let mut sum : UInt64 := u64AddSat 1 tyNodesSum
  for i in [0:sig.size] do
    sum := u64AddSat sum sig[i]!.size.toUInt64
  if sum > MAX_TYPE_INSTANTIATION_NODES then return nodesStatus cfg
  if cfg.legacyVm then
    for i in [0:sig.size] do
      let e := checkSubstLegacy sig[i]! tyNodesSum
      if e != 0 then return e
    return 0
  for i in [0:sig.size] do
    let e := checkSubst cfg sig[i]! tyNodes tyNodesSum
    if e != 0 then return e
  return 0

private def checkCallInst (cfg : ExecConfig) (sig : Array SignatureToken)
    (tyNodes : Array UInt64) (tyNodesSum : UInt64) : Nat := Id.run do
  let mut sum : UInt64 := u64AddSat 1 tyNodesSum
  let legacy := cfg.legacyVm
  for i in [0:sig.size] do
    let t := sig[i]!
    let n := substNodes t tyNodes
    if legacy then
      let e := checkSubstLegacy t tyNodesSum
      if e != 0 then return e
    else if n > MAX_TYPE_INSTANTIATION_NODES then
      return Status.VM_MAX_TYPE_NODES_REACHED
    sum := u64AddSat sum (n - typeParamCount t)
  if sum > MAX_TYPE_INSTANTIATION_NODES then return nodesStatus cfg
  return 0

-- ============================================================================
-- Call Frame & VM Session
-- ============================================================================

structure Frame where
  fnId : Nat
  pc : Nat
  localsBase : Nat
  localsLen : Nat
  tyArgs : Array RuntimeType
  tyNodes : Array UInt64
  tyNodesSum : UInt64
  deriving Inhabited

private def makeFrame (fnId localsBase localsLen : Nat) (tyArgs : Array RuntimeType) : Frame := Id.run do
  if tyArgs.size == 0 then
    return ⟨fnId, 0, localsBase, localsLen, #[], #[], 0⟩
  let mut nodes : Array UInt64 := Array.emptyWithCapacity tyArgs.size
  let mut sum : UInt64 := 0
  for i in [0:tyArgs.size] do
    let n := tyArgs[i]!.size.toUInt64
    nodes := nodes.push n
    sum := u64AddSat sum n
  return ⟨fnId, 0, localsBase, localsLen, tyArgs, nodes, sum⟩

structure Session where
  loader : Loader
  rootPkgId : Nat
  cfg : ExecConfig
  meter : GasMeter
  heap : Heap
  env : NativeEnv
  stack : Array Value
  frames : Array Frame
  depthCache : Array (Option DepthFormula)
  deriving Inhabited

def Session.init (loader : Loader) (rootPkgId : Nat) (cfg : ExecConfig)
    (meter : GasMeter) (heap : Heap) (env : NativeEnv) : Session :=
  ⟨loader, rootPkgId, cfg, meter, heap, env, Array.emptyWithCapacity 64,
   Array.emptyWithCapacity 16, Array.replicate loader.datatypes.size none⟩

structure RunResult where
  session : Session
  outcome : VmOutcome
  deriving Inhabited

-- ============================================================================
-- Arithmetic, Shift, Comparison & Cast Helpers
-- ============================================================================

private def intMaxU64 (tag : UInt8) : UInt64 :=
  if tag == ValueTag.u8 then 0xff
  else if tag == ValueTag.u16 then 0xffff
  else if tag == ValueTag.u32 then 0xffffffff
  else MAX_U64

private def intBits (tag : UInt8) : Nat :=
  if tag == ValueTag.u8 then 8
  else if tag == ValueTag.u16 then 16
  else if tag == ValueTag.u32 then 32
  else if tag == ValueTag.u64 then 64
  else if tag == ValueTag.u128 then 128
  else 256

private structure OpValRes where
  err : Nat
  heap : Heap
  val : Value
  deriving Inhabited

private def execArith (op : Opcode) (h : Heap) (lhs rhs : Value) : OpValRes :=
  if lhs.tag != rhs.tag then
    ⟨StatusCode.INTERNAL_TYPE_ERROR, h, Value.invalid⟩
  else if lhs.tag == ValueTag.u8 || lhs.tag == ValueTag.u16 ||
          lhs.tag == ValueTag.u32 || lhs.tag == ValueTag.u64 then
    let a := lhs.a
    let b := rhs.a
    let mx := intMaxU64 lhs.tag
    if op == Opcode.add then
      let s := a + b
      if s < a || s > mx then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else ⟨0, h, ⟨lhs.tag, s, 0⟩⟩
    else if op == Opcode.sub then
      if a < b then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else ⟨0, h, ⟨lhs.tag, a - b, 0⟩⟩
    else if op == Opcode.mul then
      if Fast.mulHi a b != 0 then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else
        let p := a * b
        if p > mx then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
        else ⟨0, h, ⟨lhs.tag, p, 0⟩⟩
    else if op == Opcode.div then
      if b == 0 then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else ⟨0, h, ⟨lhs.tag, a / b, 0⟩⟩
    else if op == Opcode.mod then
      if b == 0 then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else ⟨0, h, ⟨lhs.tag, a % b, 0⟩⟩
    else if op == Opcode.bitOr then ⟨0, h, ⟨lhs.tag, a ||| b, 0⟩⟩
    else if op == Opcode.bitAnd then ⟨0, h, ⟨lhs.tag, a &&& b, 0⟩⟩
    else ⟨0, h, ⟨lhs.tag, a ^^^ b, 0⟩⟩
  else if lhs.tag == ValueTag.u128 then
    if op == Opcode.add then
      let r := u128Add lhs.a lhs.b rhs.a rhs.b
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else ⟨0, h, Value.mkU128 r.lo r.hi⟩
    else if op == Opcode.sub then
      let r := u128Sub lhs.a lhs.b rhs.a rhs.b
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else ⟨0, h, Value.mkU128 r.lo r.hi⟩
    else if op == Opcode.mul then
      let r := u128Mul lhs.a lhs.b rhs.a rhs.b
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else ⟨0, h, Value.mkU128 r.lo r.hi⟩
    else if op == Opcode.div then
      let r := u128DivMod lhs.a lhs.b rhs.a rhs.b
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else ⟨0, h, Value.mkU128 r.qLo r.qHi⟩
    else if op == Opcode.mod then
      let r := u128DivMod lhs.a lhs.b rhs.a rhs.b
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else ⟨0, h, Value.mkU128 r.rLo r.rHi⟩
    else if op == Opcode.bitOr then ⟨0, h, Value.mkU128 (lhs.a ||| rhs.a) (lhs.b ||| rhs.b)⟩
    else if op == Opcode.bitAnd then ⟨0, h, Value.mkU128 (lhs.a &&& rhs.a) (lhs.b &&& rhs.b)⟩
    else ⟨0, h, Value.mkU128 (lhs.a ^^^ rhs.a) (lhs.b ^^^ rhs.b)⟩
  else if lhs.tag == ValueTag.u256 then
    let a := h.readU256 lhs.a
    let b := h.readU256 rhs.a
    if op == Opcode.add then
      let r := u256Add a b
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else
        let hv := h.allocU256 r.val.w0 r.val.w1 r.val.w2 r.val.w3
        ⟨0, hv.heap, hv.val⟩
    else if op == Opcode.sub then
      let r := u256Sub a b
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else
        let hv := h.allocU256 r.val.w0 r.val.w1 r.val.w2 r.val.w3
        ⟨0, hv.heap, hv.val⟩
    else if op == Opcode.mul then
      let r := u256Mul a b
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else
        let hv := h.allocU256 r.val.w0 r.val.w1 r.val.w2 r.val.w3
        ⟨0, hv.heap, hv.val⟩
    else if op == Opcode.div then
      let r := u256DivMod a b
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else
        let hv := h.allocU256 r.q.w0 r.q.w1 r.q.w2 r.q.w3
        ⟨0, hv.heap, hv.val⟩
    else if op == Opcode.mod then
      let r := u256DivMod a b
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else
        let hv := h.allocU256 r.r.w0 r.r.w1 r.r.w2 r.r.w3
        ⟨0, hv.heap, hv.val⟩
    else if op == Opcode.bitOr then
      let v := u256BitOr a b
      let hv := h.allocU256 v.w0 v.w1 v.w2 v.w3
      ⟨0, hv.heap, hv.val⟩
    else if op == Opcode.bitAnd then
      let v := u256BitAnd a b
      let hv := h.allocU256 v.w0 v.w1 v.w2 v.w3
      ⟨0, hv.heap, hv.val⟩
    else
      let v := u256BitXor a b
      let hv := h.allocU256 v.w0 v.w1 v.w2 v.w3
      ⟨0, hv.heap, hv.val⟩
  else
    ⟨StatusCode.INTERNAL_TYPE_ERROR, h, Value.invalid⟩

private def execShift (isLeft : Bool) (h : Heap) (lhs rhs : Value) : OpValRes :=
  if rhs.tag != ValueTag.u8 then
    ⟨StatusCode.INTERNAL_TYPE_ERROR, h, Value.invalid⟩
  else
    let sh := rhs.a.toNat
    let bits := intBits lhs.tag
    if sh >= bits then
      ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
    else if lhs.tag == ValueTag.u8 || lhs.tag == ValueTag.u16 ||
            lhs.tag == ValueTag.u32 || lhs.tag == ValueTag.u64 then
      let r := if isLeft then (lhs.a <<< sh.toUInt64) &&& intMaxU64 lhs.tag else lhs.a >>> sh.toUInt64
      ⟨0, h, ⟨lhs.tag, r, 0⟩⟩
    else if lhs.tag == ValueTag.u128 then
      let r := if isLeft then u128Shl lhs.a lhs.b sh else u128Shr lhs.a lhs.b sh
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else ⟨0, h, Value.mkU128 r.lo r.hi⟩
    else if lhs.tag == ValueTag.u256 then
      let a := h.readU256 lhs.a
      let r := if isLeft then u256Shl a sh else u256Shr a sh
      if !r.ok then ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩
      else
        let hv := h.allocU256 r.val.w0 r.val.w1 r.val.w2 r.val.w3
        ⟨0, hv.heap, hv.val⟩
    else
      ⟨StatusCode.INTERNAL_TYPE_ERROR, h, Value.invalid⟩

private def execCompare (op : Opcode) (h : Heap) (lhs rhs : Value) : OpValRes :=
  if lhs.tag != rhs.tag then
    ⟨StatusCode.INTERNAL_TYPE_ERROR, h, Value.invalid⟩
  else
    let c : UInt8 :=
      if lhs.tag == ValueTag.u8 || lhs.tag == ValueTag.u16 ||
         lhs.tag == ValueTag.u32 || lhs.tag == ValueTag.u64 then
        if lhs.a < rhs.a then 0 else if lhs.a > rhs.a then 2 else 1
      else if lhs.tag == ValueTag.u128 then
        u128Cmp lhs.a lhs.b rhs.a rhs.b
      else if lhs.tag == ValueTag.u256 then
        u256Cmp (h.readU256 lhs.a) (h.readU256 rhs.a)
      else 99
    if c == 99 then ⟨StatusCode.INTERNAL_TYPE_ERROR, h, Value.invalid⟩
    else
      let b :=
        if op == Opcode.lt then c == 0
        else if op == Opcode.gt then c == 2
        else if op == Opcode.le then c <= 1
        else c >= 1
      ⟨0, h, Value.mkBool b⟩

private def execCast (targetTag : UInt8) (h : Heap) (v : Value) : OpValRes :=
  let x := intToU256 h v
  match h.u256ToInt targetTag x with
  | some hv => ⟨0, hv.heap, hv.val⟩
  | none => ⟨StatusCode.ARITHMETIC_ERROR, h, Value.invalid⟩

-- ============================================================================
-- Interpreter Loop (`Session.run`)
-- ============================================================================

private def popFrameLocals (h : Heap) (targetLen : Nat) : Heap :=
  h.popLocalsTo targetLen

private def failAtFull (s : Session) (modId fdef pc major : Nat) (hasSub : Bool)
    (sub : UInt64) (rawErr : Bool) : RunResult :=
  let e : VmError := ⟨major, hasSub, sub, some modId, true, fdef, pc⟩
  ⟨s, .err (finalizeExecutionError s.cfg rawErr e)⟩

private def failAt (s : Session) (modId fdef pc major : Nat) : RunResult :=
  failAtFull s modId fdef pc major false 0 false

private def failAtSub (s : Session) (modId fdef pc major : Nat) (sub : UInt64) : RunResult :=
  failAtFull s modId fdef pc major true sub false

private def runNativeHelper (s0 : Session) (targetFnId : Nat) (tyArgs : Array RuntimeType) : RunResult := Id.run do
  let fn := s0.loader.functions[targetFnId]!
  let mod := s0.loader.modules[fn.modId]!
  let pkg := s0.loader.packages[mod.pkgId]!
  let n := fn.params.size
  if s0.stack.size < n then
    return failAt s0 fn.modId fn.defIdx 0 StatusCode.EMPTY_VALUE_STACK
  let base := s0.stack.size - n
  let mut args : Array Value := Array.emptyWithCapacity n
  for i in [0:n] do
    args := args.push s0.stack[base + i]!
  let mut stk := s0.stack
  for _ in [0:n] do
    stk := stk.pop
  -- Capture gas budget BEFORE pre-execution charge (exact Rust NativeContext semantics)
  let budget := s0.meter.remainingGas
  let meter1 := s0.meter.chargeNativeFunctionBeforeExecution n.toUInt64
  if !meter1.ok then
    let s1 := { s0 with meter := meter1, stack := stk }
    return failAt s1 fn.modId fn.defIdx 0 meter1.err
  match Natives.dispatch s0.loader s0.env budget s0.heap pkg.originalId mod.name fn.name tyArgs args with
  | .unimplemented addr mn fnm =>
    let s1 := { s0 with meter := meter1, stack := stk }
    return ⟨s1, .unimplementedNative addr mn fnm⟩
  | .vmErr major hasSub sub h1 env1 =>
    let s1 := { s0 with meter := meter1, heap := h1, env := env1, stack := stk }
    return failAtFull s1 fn.modId fn.defIdx 0 major hasSub sub false
  | .abort cost code h1 env1 =>
    let meter2 := meter1.chargeNativeFunction cost 0 0
    let s1 := { s0 with meter := meter2, heap := h1, env := env1, stack := stk }
    if !meter2.ok then
      return failAt s1 fn.modId fn.defIdx 0 meter2.err
    return failAtSub s1 fn.modId fn.defIdx 0 StatusCode.ABORTED code
  | .ok cost rets h1 env1 =>
    let mut retSize : UInt64 := 0
    for i in [0:rets.size] do
      retSize := u64AddSat retSize (abstractMemorySize h1 rets[i]! meter1.plain)
    let meter2 := meter1.chargeNativeFunction cost rets.size.toUInt64 retSize
    if !meter2.ok then
      let s1 := { s0 with meter := meter2, heap := h1, env := env1, stack := stk }
      return failAt s1 fn.modId fn.defIdx 0 meter2.err
    if rets.size != fn.returns.size then
      let s1 := { s0 with meter := meter2, heap := h1, env := env1, stack := stk }
      return failAt s1 fn.modId fn.defIdx 0 StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR
    for i in [0:rets.size] do
      if stk.size >= OPERAND_STACK_SIZE_LIMIT then
        let s1 := { s0 with meter := meter2, heap := h1, env := env1, stack := stk }
        return failAt s1 fn.modId fn.defIdx 0 StatusCode.EXECUTION_STACK_OVERFLOW
      stk := stk.push rets[i]!
    let s1 := { s0 with meter := meter2, heap := h1, env := env1, stack := stk }
    return ⟨s1, .ok #[]⟩

private def refContainerId (h : Heap) (r : Value) : Option Nat :=
  if !(Value.isSlotRef r) then none
  else
    match h.readSlotRef r with
    | some v => if v.tag == ValueTag.container then some v.a.toNat else none
    | none => none

@[inline] private def refContainerIdLoc (h : Heap) (hLocals : Array Value) (r : Value) : Option Nat :=
  if r.tag == ValueTag.refLocal then
    let v := hLocals[r.a.toNat]!
    if v.tag == ValueTag.container then some v.a.toNat else none
  else
    refContainerId h r

@[inline] private def optNextU64 (o : Option UInt64) : UInt64 :=
  match o with | some x => x | none => MAX_U64

private def syncMeterScalars (m : GasMeter) (gasLeft insExec shCur shHwm ssCur ssHwm : UInt64) : GasMeter :=
  { m with
    gasLeft := gasLeft,
    instructionsExecuted := insExec,
    stackHeightCurrent := shCur,
    stackHeightHwm := shHwm,
    stackSizeCurrent := ssCur,
    stackSizeHwm := ssHwm }

private def syncHeapLocals (h : Heap) (locs : Array Value) : Heap :=
  let ⟨c, b, r, _⟩ := h
  ⟨c, b, r, locs⟩

private def syncFramesPc (frames : Array Frame) (pc : Nat) : Array Frame :=
  if frames.size == 0 then frames
  else
    let i := frames.size - 1
    frames.set! i { frames[i]! with pc := pc }

private def syncSession (loader : Loader) (rootPkgId : Nat) (cfg : ExecConfig)
    (meter : GasMeter) (gasLeft insExec shCur shHwm ssCur ssHwm : UInt64)
    (heap : Heap) (hLocals : Array Value) (env : NativeEnv)
    (stack : Array Value) (frames : Array Frame) (pc : Nat)
    (depthCache : Array (Option DepthFormula)) : Session :=
  ⟨loader, rootPkgId, cfg,
   syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm,
   syncHeapLocals heap hLocals, env, stack, syncFramesPc frames pc, depthCache⟩

/-- Execute function `fnId` with `tyArgs` and `args` (`execute_function_bypass_visibility`). -/
def Session.run (s0 : Session) (fnId : Nat) (tyArgs : Array RuntimeType)
    (args : Array Value) : RunResult := Id.run do
  let fn0 := s0.loader.functions[fnId]!
  if fn0.isNative then
    if args.size != fn0.params.size then
      return failAt s0 fn0.modId fn0.defIdx 0 StatusCode.EMPTY_VALUE_STACK
    let mut stk : Array Value := Array.emptyWithCapacity args.size
    for i in [0:args.size] do
      if stk.size >= OPERAND_STACK_SIZE_LIMIT then
        return ⟨{ s0 with stack := stk }, .err (finalizeExecutionError s0.cfg false (VmError.mkSimple StatusCode.EXECUTION_STACK_OVERFLOW))⟩
      stk := stk.push args[i]!
    let nr := runNativeHelper { s0 with stack := stk, frames := #[] } fnId tyArgs
    match nr.outcome with
    | .ok _ => return ⟨nr.session, .ok nr.session.stack⟩
    | other => return ⟨nr.session, other⟩

  if args.size != fn0.params.size then
    let e : VmError := ⟨Status.NUMBER_OF_ARGUMENTS_MISMATCH, false, 0, some fn0.modId, false, 0, 0⟩
    return ⟨s0, .err e⟩

  -- Consume `s0` upfront so `heap` and `hLocals` have unique ownership (RC=1) inside the loop.
  let ⟨loader, rootPkgId, cfg, meter0, heap0, env0, _, _, depthCache0⟩ := s0
  let ⟨hc0, hb0, hr0, hl0⟩ := heap0
  let locsBase0 := hl0.size
  let mut hLocals : Array Value := hl0
  for i in [0:args.size] do
    hLocals := hLocals.push args[i]!
  for _ in [args.size:fn0.nLocals] do
    hLocals := hLocals.push Value.invalid
  let mut heap : Heap := ⟨hc0, hb0, hr0, #[]⟩
  let mut env := env0
  let mut stack : Array Value := Array.emptyWithCapacity 64
  let fr0 := makeFrame fnId locsBase0 fn0.nLocals tyArgs
  let mut frames : Array Frame := #[fr0]
  let mut depthCache := depthCache0

  -- Hoist current frame state into local registers/variables (synced only on Call/Ret/error).
  let mut pc : Nat := Fast.hotNat 0
  let mut localsBase : Nat := Fast.hotNat locsBase0
  let mut curFn := fn0
  let mut curCode := fn0.code
  let mut codeLen : Nat := fn0.code.size
  let mut curMod := loader.modules[fn0.modId]!
  let mut curCm := curMod.cm
  let mut curTyArgs := tyArgs
  let mut curTyNodes := fr0.tyNodes
  let mut curTyNodesSum : UInt64 := fr0.tyNodesSum

  -- Hoist hot GasMeter scalars into CPU registers (exact fallback to GasMeter.charge on tier/overflow/OOG).
  let mut meter := meter0
  let mut gasLeft : UInt64 := Fast.hot meter0.gasLeft
  let mut insExec : UInt64 := Fast.hot meter0.instructionsExecuted
  let mut shCur : UInt64 := Fast.hot meter0.stackHeightCurrent
  let mut shHwm : UInt64 := meter0.stackHeightHwm
  let mut ssCur : UInt64 := meter0.stackSizeCurrent
  let mut ssHwm : UInt64 := meter0.stackSizeHwm
  let mut shNext : UInt64 := optNextU64 meter0.stackHeightNextTierStart
  let mut shMult : UInt64 := meter0.stackHeightCurrentTierMult
  let mut ssNext : UInt64 := optNextU64 meter0.stackSizeNextTierStart
  let mut ssMult : UInt64 := meter0.stackSizeCurrentTierMult
  let mut insNext : UInt64 := optNextU64 meter0.instructionsNextTierStart
  let mut insMult : UInt64 := meter0.instructionsCurrentTierMult
  let chargeEnabled := meter0.chargeEnabled
  let gmVer := meter0.gasModelVersion
  let plainFine := meter0.plain.fineGrained

  -- Main bytecode execution loop
  while true do
    if pc >= codeLen then
      let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
      return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.PC_OVERFLOW

    let ins := curCode[pc]!
    let op := ins.op

    -- 2-level range dispatch for low branch depth on hot opcodes
    if op <= 0x15 then
      -- ---- Locals (hottest in tight loops) ----
      if op == Opcode.copyLoc then
        let v := hLocals[localsBase + ins.idx]!
        let vt := v.tag
        if vt == ValueTag.invalid then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR
        let isScalar := vt <= ValueTag.u128 || vt == ValueTag.bool
        let mut sz : UInt64 := 0
        if isScalar then
          sz := if !plainFine then LEGACY_CONST_SIZE else if vt == ValueTag.u128 then U128_SIZE else PRIMITIVE_SIZE
        else if v.isRef then
          let hTmp := syncHeapLocals heap hLocals
          hLocals := #[]
          sz := abstractMemorySize hTmp v meter.plain
          let ⟨c1, b1, r1, l1⟩ := hTmp
          hLocals := l1
          heap := ⟨c1, b1, r1, #[]⟩
        else
          sz := abstractMemorySize heap v meter.plain
        -- Inline gas charge (1, pushes=1, pops=0, incr=sz)
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + sz
        let p2 := ssMult * sz
        let s1 := insMult + p2
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns >= ssCur && ns <= ssNext && Fast.mulHi ssMult sz == 0 &&
           s1 >= insMult && amt >= s1 && (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := nh
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 0 sz
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size >= OPERAND_STACK_SIZE_LIMIT then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
        if isScalar || v.isRef then
          stack := stack.push v
        else
          let rc := heap.deepCopy v
          heap := rc.heap
          stack := stack.push rc.val
        pc := pc + 1
        continue

      else if op == Opcode.stLoc then
        let sp := stack.size
        if sp == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let v := stack[sp - 1]!
        stack := stack.pop
        -- Inline gas charge (1, pushes=0, pops=1, incr=0)
        let ni := insExec + 1
        if ni > insExec && ni <= insNext && (!chargeEnabled || gasLeft >= insMult) then
          if chargeEnabled then gasLeft := gasLeft - insMult
          insExec := ni
          if shCur > 0 then shCur := shCur - 1
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 0 1 0
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        hLocals := hLocals.set! (localsBase + ins.idx) v
        pc := pc + 1
        continue

      else if op == Opcode.moveLoc then
        let slotIdx := localsBase + ins.idx
        let v := hLocals[slotIdx]!
        let vt := v.tag
        if vt == ValueTag.invalid then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR
        hLocals := hLocals.set! slotIdx Value.invalid
        let mut sz : UInt64 := REFERENCE_SIZE
        if gmVer <= 10 then
          if vt <= ValueTag.u128 || vt == ValueTag.bool then
            sz := if !plainFine then LEGACY_CONST_SIZE else if vt == ValueTag.u128 then U128_SIZE else PRIMITIVE_SIZE
          else if v.isRef then
            let hTmp := syncHeapLocals heap hLocals
            hLocals := #[]
            sz := abstractMemorySize hTmp v meter.plain
            let ⟨c1, b1, r1, l1⟩ := hTmp
            hLocals := l1
            heap := ⟨c1, b1, r1, #[]⟩
          else
            sz := abstractMemorySize heap v meter.plain
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + sz
        let p2 := ssMult * sz
        let s1 := insMult + p2
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns >= ssCur && ns <= ssNext && Fast.mulHi ssMult sz == 0 &&
           s1 >= insMult && amt >= s1 && (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := nh
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 0 sz
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size >= OPERAND_STACK_SIZE_LIMIT then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
        stack := stack.push v
        pc := pc + 1
        continue

      else if op == Opcode.ldU64 || op == Opcode.ldTrue || op == Opcode.ldFalse then
        -- Inline gas charge (1, pushes=1, pops=0, incr=1)
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + 1
        let s1 := insMult + ssMult
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns > ssCur && ns <= ssNext && s1 >= insMult && amt >= s1 &&
           (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := nh
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 0 PRIM_TYPE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size >= OPERAND_STACK_SIZE_LIMIT then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
        if op == Opcode.ldU64 then stack := stack.push (Value.mkU64 ins.imm)
        else if op == Opcode.ldTrue then stack := stack.push (Value.mkBool true)
        else stack := stack.push (Value.mkBool false)
        pc := pc + 1
        continue

      else if op == Opcode.brFalse || op == Opcode.brTrue then
        -- Inline gas charge (1, pushes=0, pops=1, incr=0)
        let ni := insExec + 1
        if ni > insExec && ni <= insNext && (!chargeEnabled || gasLeft >= insMult) then
          if chargeEnabled then gasLeft := gasLeft - insMult
          insExec := ni
          if shCur > 0 then shCur := shCur - 1
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 0 1 0
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        let sp := stack.size
        if sp == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let v := stack[sp - 1]!
        stack := stack.pop
        if v.tag != ValueTag.bool then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        let take := (v.a != 0) == (op == Opcode.brTrue)
        pc := if take then ins.idx else pc + 1
        continue

      else if op == Opcode.branch then
        -- Inline gas charge (1, pushes=0, pops=0, incr=0)
        let ni := insExec + 1
        if ni > insExec && ni <= insNext && (!chargeEnabled || gasLeft >= insMult) then
          if chargeEnabled then gasLeft := gasLeft - insMult
          insExec := ni
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 0 0 0
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        pc := ins.idx
        continue

      else if op == Opcode.ret then
        let ni := insExec + 1
        if ni > insExec && ni <= insNext && (!chargeEnabled || gasLeft >= insMult) then
          if chargeEnabled then gasLeft := gasLeft - insMult
          insExec := ni
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 0 0 0
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        while hLocals.size > localsBase do
          hLocals := hLocals.pop
        if frames.size == 1 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return ⟨sEnd, .ok stack⟩
        frames := frames.pop
        let caller := frames[frames.size - 1]!
        curFn := loader.functions[caller.fnId]!
        curCode := curFn.code
        codeLen := curCode.size
        curMod := loader.modules[curFn.modId]!
        curCm := curMod.cm
        localsBase := caller.localsBase
        curTyArgs := caller.tyArgs
        curTyNodes := caller.tyNodes
        curTyNodesSum := caller.tyNodesSum
        pc := caller.pc + 1
        continue

      else if op == Opcode.mutBorrowLoc || op == Opcode.immBorrowLoc then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + REFERENCE_SIZE
        let p2 := ssMult * REFERENCE_SIZE
        let s1 := insMult + p2
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns >= ssCur && ns <= ssNext && Fast.mulHi ssMult REFERENCE_SIZE == 0 &&
           s1 >= insMult && amt >= s1 && (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := nh
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 0 REFERENCE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size >= OPERAND_STACK_SIZE_LIMIT then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
        stack := stack.push (Value.mkRefLocal (localsBase + ins.idx).toUInt64)
        pc := pc + 1
        continue

      else if op == Opcode.call then
        let mut targetFnId : Nat := 0
        match loader.resolveCall rootPkgId curFn.modId ins.idx with
        | some tid => targetFnId := tid
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc Status.LINKER_ERROR
        let targetFn := loader.functions[targetFnId]!
        let nArgs := targetFn.params.size
        if stack.size < nArgs then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let ni := insExec + 1
        if ni > insExec && ni <= insNext && (!chargeEnabled || gasLeft >= insMult) then
          if chargeEnabled then gasLeft := gasLeft - insMult
          insExec := ni
          shCur := u64SubSat shCur nArgs.toUInt64
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeCall nArgs.toUInt64
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if targetFn.isNative then
          let sCur := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          hLocals := #[]
          let nr := runNativeHelper sCur targetFnId #[]
          match nr.outcome with
          | .ok _ =>
            meter := nr.session.meter
            gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
            shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
            ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
            shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
            ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
            insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
            let ⟨c1, b1, r1, l1⟩ := nr.session.heap
            hLocals := l1
            heap := ⟨c1, b1, r1, #[]⟩
            env := nr.session.env
            stack := nr.session.stack
            pc := pc + 1
            continue
          | other =>
            return ⟨nr.session, other⟩
        else
          if frames.size - 1 >= CALL_STACK_SIZE_LIMIT then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            if cfg.legacyVm then
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.CALL_STACK_OVERFLOW
            else
              return failAt sEnd targetFn.modId targetFn.defIdx 0 StatusCode.CALL_STACK_OVERFLOW
          let argBase := stack.size - nArgs
          let newLocsBase := hLocals.size
          for i in [0:nArgs] do
            hLocals := hLocals.push stack[argBase + i]!
          for _ in [nArgs:targetFn.nLocals] do
            hLocals := hLocals.push Value.invalid
          for _ in [0:nArgs] do
            stack := stack.pop
          let fIdx := frames.size - 1
          frames := frames.set! fIdx { frames[fIdx]! with pc := pc }
          frames := frames.push ⟨targetFnId, 0, newLocsBase, targetFn.nLocals, #[], #[], 0⟩
          curFn := targetFn
          curCode := targetFn.code
          codeLen := curCode.size
          curMod := loader.modules[targetFn.modId]!
          curCm := curMod.cm
          localsBase := newLocsBase
          curTyArgs := #[]
          curTyNodes := #[]
          curTyNodesSum := 0
          pc := 0
          continue

      else if op == Opcode.immBorrowField || op == Opcode.mutBorrowField then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + REFERENCE_SIZE
        let p2 := ssMult * REFERENCE_SIZE
        let s1 := insMult + p2
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns >= ssCur && ns <= ssNext && Fast.mulHi ssMult REFERENCE_SIZE == 0 &&
           s1 >= insMult && amt >= s1 && (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := if nh > 0 then nh - 1 else 0
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 1 REFERENCE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let r := stack[stack.size - 1]!
        let fieldOff := curCm.fieldHandles[ins.idx]!.field
        match refContainerIdLoc heap hLocals r with
        | none =>
          stack := stack.pop
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        | some cid =>
          if fieldOff >= heap.containers[cid]!.len then
            stack := stack.pop
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR
          stack := stack.set! (stack.size - 1) (Value.mkRefField cid.toUInt64 fieldOff.toUInt64)
        pc := pc + 1
        continue

      else if op == Opcode.readRef then
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let r := stack[stack.size - 1]!
        stack := stack.pop
        if !r.isRef then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        if r.tag == ValueTag.refLocal then
          let inner := hLocals[r.a.toNat]!
          let it := inner.tag
          let isScalar := it <= ValueTag.u128 || it == ValueTag.bool
          let sz : UInt64 :=
            if isScalar then
              if !plainFine then LEGACY_CONST_SIZE else if it == ValueTag.u128 then U128_SIZE else PRIMITIVE_SIZE
            else if gmVer > 10 then abstractMemorySize heap inner meter.traversal
            else abstractMemorySize heap inner meter.plain
          let nh := shCur + 1
          let ni := insExec + 1
          let ns := ssCur + sz
          let p2 := ssMult * sz
          let s1 := insMult + p2
          let amt := s1 + shMult
          if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
             ns >= ssCur && ns <= ssNext && Fast.mulHi ssMult sz == 0 &&
             s1 >= insMult && amt >= s1 && (!chargeEnabled || gasLeft >= amt) then
            if chargeEnabled then gasLeft := gasLeft - amt
            if nh > shHwm then shHwm := nh
            shCur := if nh > 0 then nh - 1 else 0
            insExec := ni
            if ns > ssHwm then ssHwm := ns
            ssCur := ns
          else
            meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 1 sz
            if !meter.ok then
              let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc meter.err
            gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
            shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
            ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
            shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
            ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
            insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
          if isScalar then
            stack := stack.push inner
          else
            let rc := heap.deepCopy inner
            heap := rc.heap
            stack := stack.push rc.val
        else
          let sp := referentMemorySize heap r meter.plain
          let st := referentMemorySize heap r meter.traversal
          let sz := if gmVer > 10 then st else sp
          let nh := shCur + 1
          let ni := insExec + 1
          let ns := ssCur + sz
          let p2 := ssMult * sz
          let s1 := insMult + p2
          let amt := s1 + shMult
          if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
             ns >= ssCur && ns <= ssNext && Fast.mulHi ssMult sz == 0 &&
             s1 >= insMult && amt >= s1 && (!chargeEnabled || gasLeft >= amt) then
            if chargeEnabled then gasLeft := gasLeft - amt
            if nh > shHwm then shHwm := nh
            shCur := if nh > 0 then nh - 1 else 0
            insExec := ni
            if ns > ssHwm then ssHwm := ns
            ssCur := ns
          else
            meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeReadRef sp st
            if !meter.ok then
              let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc meter.err
            gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
            shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
            ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
            shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
            ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
            insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
          if r.tag == ValueTag.refPrimElem then
            let rv := heap.readPrimElem r.a.toNat r.b.toNat
            heap := rv.heap
            stack := stack.push rv.val
          else
            match heap.readSlotRef r with
            | none =>
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
            | some inner =>
              if inner.tag <= ValueTag.u128 || inner.tag == ValueTag.bool then
                stack := stack.push inner
              else
                let rc := heap.deepCopy inner
                heap := rc.heap
                stack := stack.push rc.val
        pc := pc + 1
        continue

      else if op == Opcode.writeRef then
        if stack.size < 2 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let r := stack[stack.size - 1]!
        let v := stack[stack.size - 2]!
        stack := stack.pop.pop
        if !r.isRef then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        let vt := v.tag
        let sz : UInt64 :=
          if vt <= ValueTag.u128 || vt == ValueTag.bool then
            if !plainFine then LEGACY_CONST_SIZE else if vt == ValueTag.u128 then U128_SIZE else PRIMITIVE_SIZE
          else
            abstractMemorySize heap v meter.plain
        let pushes : UInt64 := if gmVer > 10 then 0 else 1
        let nh := shCur + pushes
        let ni := insExec + 1
        let ns := ssCur + sz
        let p2 := ssMult * sz
        let p3 := if pushes == 0 then 0 else shMult
        let s1 := insMult + p2
        let amt := s1 + p3
        if nh >= shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns >= ssCur && ns <= ssNext && Fast.mulHi ssMult sz == 0 &&
           s1 >= insMult && amt >= s1 && (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := u64SubSat nh 2
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeWriteRef sz
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        env := env.noteWrite r
        if r.tag == ValueTag.refLocal then
          hLocals := hLocals.set! r.a.toNat v
        else
          heap := heap.writeRef r v
        pc := pc + 1
        continue

      else if op == Opcode.pop then
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        stack := stack.pop
        let ni := insExec + 1
        if ni > insExec && ni <= insNext && (!chargeEnabled || gasLeft >= insMult) then
          if chargeEnabled then gasLeft := gasLeft - insMult
          insExec := ni
          if shCur > 0 then shCur := shCur - 1
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargePop
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        pc := pc + 1
        continue

      else if op == Opcode.ldConst then
        let k := curMod.constants[ins.idx]!
        let sz := if cfg.ldConstAbstractSize then k.abstractSize else k.byteLen
        meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeLdConst sz
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
        shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
        ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
        shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
        ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
        insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size >= OPERAND_STACK_SIZE_LIMIT then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
        let rc := Loader.copyFromHeap loader.constHeap heap k.val
        heap := rc.heap
        stack := stack.push rc.val
        pc := pc + 1
        continue

      else if op == Opcode.pack then
        let dtId := curMod.structDtIds[ins.idx]!
        match cfg.maxValueDepth with
        | some maxD =>
          let rd := checkDepthRec loader cfg depthCache #[⟨RTTag.datatype, dtId, 0⟩] 0 maxD
          depthCache := rd.cache
          if rd.err != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc rd.err
        | none => ()
        let nFields := loader.datatypes[dtId]!.fields.size
        meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargePack nFields.toUInt64
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
        shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
        ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
        shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
        ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
        insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size < nFields then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let base := stack.size - nFields
        let mut fields : Array Value := Array.emptyWithCapacity nFields
        for i in [0:nFields] do fields := fields.push stack[base + i]!
        for _ in [0:nFields] do stack := stack.pop
        if stack.size >= OPERAND_STACK_SIZE_LIMIT then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
        let cid := heap.containers.size.toUInt64
        heap := heap.pushContainer ⟨ContainerKind.struct_, 0, fields.size, fields, ByteArray.empty⟩
        stack := stack.push (Value.mkContainer cid)
        pc := pc + 1
        continue

      else if op == Opcode.unpack then
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let v := stack[stack.size - 1]!
        stack := stack.pop
        if v.tag != ValueTag.container then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        let c := heap.containers[v.a.toNat]!
        meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeUnpack c.len.toUInt64
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
        shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
        ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
        shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
        ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
        insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        for i in [0:c.len] do
          if stack.size >= OPERAND_STACK_SIZE_LIMIT then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
          stack := stack.push c.vals[i]!
        pc := pc + 1
        continue

      else
        let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
        return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNREACHABLE

    else if op <= 0x28 then
      -- ---- Arithmetic, Bitwise, Comparisons, Logic, Abort, Nop ----
      if op <= Opcode.xor then
        -- add=0x16 .. xor=0x1D: inline gas charge (1, pushes=1, pops=2, incr=1)
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + 1
        let s1 := insMult + ssMult
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns > ssCur && ns <= ssNext && s1 >= insMult && amt >= s1 &&
           (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := if nh < 2 then 0 else nh - 2
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 2 PRIM_TYPE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        let sp := stack.size
        if sp < 2 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let rhs := stack[sp - 1]!
        let lhs := stack[sp - 2]!
        if lhs.tag == ValueTag.u64 && rhs.tag == ValueTag.u64 then
          let a := lhs.a
          let b := rhs.a
          if op == Opcode.add then
            let s := a + b
            if s < a then
              stack := stack.pop.pop
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.ARITHMETIC_ERROR
            stack := stack.pop.set! (sp - 2) ⟨ValueTag.u64, s, 0⟩
          else if op == Opcode.sub then
            if a < b then
              stack := stack.pop.pop
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.ARITHMETIC_ERROR
            stack := stack.pop.set! (sp - 2) ⟨ValueTag.u64, a - b, 0⟩
          else if op == Opcode.mul then
            if Fast.mulHi a b != 0 then
              stack := stack.pop.pop
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.ARITHMETIC_ERROR
            stack := stack.pop.set! (sp - 2) ⟨ValueTag.u64, a * b, 0⟩
          else if op == Opcode.div then
            if b == 0 then
              stack := stack.pop.pop
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.ARITHMETIC_ERROR
            stack := stack.pop.set! (sp - 2) ⟨ValueTag.u64, a / b, 0⟩
          else if op == Opcode.mod then
            if b == 0 then
              stack := stack.pop.pop
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.ARITHMETIC_ERROR
            stack := stack.pop.set! (sp - 2) ⟨ValueTag.u64, a % b, 0⟩
          else if op == Opcode.bitOr then
            stack := stack.pop.set! (sp - 2) ⟨ValueTag.u64, a ||| b, 0⟩
          else if op == Opcode.bitAnd then
            stack := stack.pop.set! (sp - 2) ⟨ValueTag.u64, a &&& b, 0⟩
          else
            stack := stack.pop.set! (sp - 2) ⟨ValueTag.u64, a ^^^ b, 0⟩
        else
          stack := stack.pop.pop
          let res := execArith op heap lhs rhs
          heap := res.heap
          if res.err != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc res.err
          stack := stack.push res.val
        pc := pc + 1
        continue

      else if op == Opcode.lt || op == Opcode.gt || op == Opcode.le || op == Opcode.ge then
        -- Inline gas charge (1, pushes=1, pops=2, incr=1)
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + 1
        let s1 := insMult + ssMult
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns > ssCur && ns <= ssNext && s1 >= insMult && amt >= s1 &&
           (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := if nh < 2 then 0 else nh - 2
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 2 PRIM_TYPE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        let sp := stack.size
        if sp < 2 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let rhs := stack[sp - 1]!
        let lhs := stack[sp - 2]!
        if lhs.tag == rhs.tag && (lhs.tag == ValueTag.u64 || lhs.tag == ValueTag.u8 ||
                                  lhs.tag == ValueTag.u16 || lhs.tag == ValueTag.u32) then
          let b :=
            if op == Opcode.lt then lhs.a < rhs.a
            else if op == Opcode.gt then lhs.a > rhs.a
            else if op == Opcode.le then lhs.a <= rhs.a
            else lhs.a >= rhs.a
          stack := stack.pop.set! (sp - 2) (Value.mkBool b)
        else
          stack := stack.pop.pop
          let res := execCompare op heap lhs rhs
          if res.err != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc res.err
          stack := stack.push res.val
        pc := pc + 1
        continue

      else if op == Opcode.eq || op == Opcode.neq then
        if stack.size < 2 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let lhs := stack[stack.size - 1]!
        let rhs := stack[stack.size - 2]!
        stack := stack.pop.pop
        let mut sa : UInt64 := 0
        let mut sb : UInt64 := 0
        let mut eq : Bool := false
        if lhs.isRef || rhs.isRef then
          let hTmp := syncHeapLocals heap hLocals
          hLocals := #[]
          sa := abstractMemorySize hTmp lhs meter.traversal
          sb := abstractMemorySize hTmp rhs meter.traversal
          eq := valueEq hTmp lhs rhs
          let ⟨c1, b1, r1, l1⟩ := hTmp
          hLocals := l1
          heap := ⟨c1, b1, r1, #[]⟩
        else
          sa := abstractMemorySize heap lhs meter.traversal
          sb := abstractMemorySize heap rhs meter.traversal
          eq := valueEq heap lhs rhs
        meter :=
          if op == Opcode.eq then (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeEq sa sb
          else (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeNeq sa sb
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
        shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
        ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
        shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
        ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
        insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        stack := stack.push (Value.mkBool (if op == Opcode.eq then eq else !eq))
        pc := pc + 1
        continue

      else if op == Opcode.or || op == Opcode.and then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + 1
        let s1 := insMult + ssMult
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns > ssCur && ns <= ssNext && s1 >= insMult && amt >= s1 &&
           (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := if nh < 2 then 0 else nh - 2
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 2 PRIM_TYPE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        let sp := stack.size
        if sp < 2 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let rhs := stack[sp - 1]!
        let lhs := stack[sp - 2]!
        if lhs.tag != ValueTag.bool || rhs.tag != ValueTag.bool then
          stack := stack.pop.pop
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        let r := if op == Opcode.or then (lhs.a ||| rhs.a) != 0 else (lhs.a &&& rhs.a) != 0
        stack := stack.pop.set! (sp - 2) (Value.mkBool r)
        pc := pc + 1
        continue

      else if op == Opcode.not then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + 1
        let s1 := insMult + ssMult
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns > ssCur && ns <= ssNext && s1 >= insMult && amt >= s1 &&
           (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := if nh > 0 then nh - 1 else 0
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 1 PRIM_TYPE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        let sp := stack.size
        if sp == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let v := stack[sp - 1]!
        if v.tag != ValueTag.bool then
          stack := stack.pop
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        stack := stack.set! (sp - 1) (Value.mkBool (v.a == 0))
        pc := pc + 1
        continue

      else if op == Opcode.nop then
        let ni := insExec + 1
        if ni > insExec && ni <= insNext && (!chargeEnabled || gasLeft >= insMult) then
          if chargeEnabled then gasLeft := gasLeft - insMult
          insExec := ni
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 0 0 0
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        pc := pc + 1
        continue

      else if op == Opcode.abort then
        meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 0 1 0
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let v := stack[stack.size - 1]!
        stack := stack.pop
        let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
        if v.tag != ValueTag.u64 then
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        return failAtSub sEnd curFn.modId curFn.defIdx pc StatusCode.ABORTED v.a

      else
        let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
        return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNREACHABLE

    else if op <= 0x3A then
      if op == Opcode.ldU8 || op == Opcode.ldU128 then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + 1
        let s1 := insMult + ssMult
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns > ssCur && ns <= ssNext && s1 >= insMult && amt >= s1 &&
           (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := nh
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 0 PRIM_TYPE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size >= OPERAND_STACK_SIZE_LIMIT then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
        if op == Opcode.ldU8 then
          stack := stack.push (Value.mkU8 ins.imm)
        else
          let w := curCm.wide[ins.imm.toNat]!
          stack := stack.push (Value.mkU128 (Fast.le64 w 0) (Fast.le64 w 8))
        pc := pc + 1
        continue

      else if op == Opcode.shl || op == Opcode.shr then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + 1
        let s1 := insMult + ssMult
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns > ssCur && ns <= ssNext && s1 >= insMult && amt >= s1 &&
           (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := if nh < 2 then 0 else nh - 2
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 2 PRIM_TYPE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size < 2 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let rhs := stack[stack.size - 1]!
        let lhs := stack[stack.size - 2]!
        stack := stack.pop.pop
        let res := execShift (op == Opcode.shl) heap lhs rhs
        heap := res.heap
        if res.err != 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc res.err
        stack := stack.push res.val
        pc := pc + 1
        continue

      else if op == Opcode.callGeneric then
        let fi := curCm.functionInstantiations[ins.idx]!
        let sig := curCm.signatures[fi.typeParameters]!
        let instErr := checkCallInst cfg sig curTyNodes curTyNodesSum
        if instErr != 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAtFull sEnd curFn.modId curFn.defIdx pc instErr false 0 cfg.legacyVm
        let mut callTyArgs : Array RuntimeType := #[]
        match instantiateAll loader curFn.modId sig curTyArgs with
        | some targs => callTyArgs := targs
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc Status.LINKER_ERROR
        let mut targetFnId : Nat := 0
        match loader.resolveCall rootPkgId curFn.modId fi.handle with
        | some tid => targetFnId := tid
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc Status.LINKER_ERROR
        let targetFn := loader.functions[targetFnId]!
        let nArgs := targetFn.params.size
        if stack.size < nArgs then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeCall nArgs.toUInt64
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
        shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
        ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
        shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
        ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
        insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if targetFn.isNative then
          let sCur := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          hLocals := #[]
          let nr := runNativeHelper sCur targetFnId callTyArgs
          match nr.outcome with
          | .ok _ =>
            meter := nr.session.meter
            gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
            shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
            ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
            shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
            ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
            insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
            let ⟨c1, b1, r1, l1⟩ := nr.session.heap
            hLocals := l1
            heap := ⟨c1, b1, r1, #[]⟩
            env := nr.session.env
            stack := nr.session.stack
            pc := pc + 1
            continue
          | other =>
            return ⟨nr.session, other⟩
        else
          if frames.size - 1 >= CALL_STACK_SIZE_LIMIT then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            if cfg.legacyVm then
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.CALL_STACK_OVERFLOW
            else
              return failAt sEnd targetFn.modId targetFn.defIdx 0 StatusCode.CALL_STACK_OVERFLOW
          let argBase := stack.size - nArgs
          let newLocsBase := hLocals.size
          for i in [0:nArgs] do
            hLocals := hLocals.push stack[argBase + i]!
          for _ in [nArgs:targetFn.nLocals] do
            hLocals := hLocals.push Value.invalid
          for _ in [0:nArgs] do
            stack := stack.pop
          let fIdx := frames.size - 1
          frames := frames.set! fIdx { frames[fIdx]! with pc := pc }
          let newFr := makeFrame targetFnId newLocsBase targetFn.nLocals callTyArgs
          frames := frames.push newFr
          curFn := targetFn
          curCode := targetFn.code
          codeLen := curCode.size
          curMod := loader.modules[targetFn.modId]!
          curCm := curMod.cm
          localsBase := newLocsBase
          curTyArgs := newFr.tyArgs
          curTyNodes := newFr.tyNodes
          curTyNodesSum := newFr.tyNodesSum
          pc := 0
          continue

      else if op == Opcode.freezeRef then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + REFERENCE_SIZE
        let p2 := ssMult * REFERENCE_SIZE
        let s1 := insMult + p2
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns >= ssCur && ns <= ssNext && Fast.mulHi ssMult REFERENCE_SIZE == 0 &&
           s1 >= insMult && amt >= s1 && (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := if nh > 0 then nh - 1 else 0
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 1 REFERENCE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        pc := pc + 1
        continue

      else if op == Opcode.immBorrowFieldGeneric || op == Opcode.mutBorrowFieldGeneric then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + REFERENCE_SIZE
        let p2 := ssMult * REFERENCE_SIZE
        let s1 := insMult + p2
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns >= ssCur && ns <= ssNext && Fast.mulHi ssMult REFERENCE_SIZE == 0 &&
           s1 >= insMult && amt >= s1 && (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := if nh > 0 then nh - 1 else 0
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 1 REFERENCE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let r := stack[stack.size - 1]!
        let fhIdx := curCm.fieldInstantiations[ins.idx]!.handle
        let fieldOff := curCm.fieldHandles[fhIdx]!.field
        match refContainerIdLoc heap hLocals r with
        | none =>
          stack := stack.pop
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        | some cid =>
          if fieldOff >= heap.containers[cid]!.len then
            stack := stack.pop
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR
          stack := stack.set! (stack.size - 1) (Value.mkRefField cid.toUInt64 fieldOff.toUInt64)
        pc := pc + 1
        continue

      else if op == Opcode.castU8 || op == Opcode.castU64 || op == Opcode.castU128 then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + 1
        let s1 := insMult + ssMult
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns > ssCur && ns <= ssNext && s1 >= insMult && amt >= s1 &&
           (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := if nh > 0 then nh - 1 else 0
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 1 PRIM_TYPE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let v := stack[stack.size - 1]!
        stack := stack.pop
        let targetTag :=
          if op == Opcode.castU8 then ValueTag.u8
          else if op == Opcode.castU64 then ValueTag.u64
          else ValueTag.u128
        let res := execCast targetTag heap v
        heap := res.heap
        if res.err != 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc res.err
        stack := stack.push res.val
        pc := pc + 1
        continue

      else if op == Opcode.packGeneric then
        let sdi := curCm.structDefInstantiations[ins.idx]!
        let dtId := curMod.structDtIds[sdi.def_]!
        let sig := curCm.signatures[sdi.typeParameters]!
        let instErr := checkDatatypeInst cfg sig curTyNodes curTyNodesSum
        if instErr != 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc instErr
        let mut ty : RuntimeType := #[]
        match instantiateAll loader curFn.modId sig curTyArgs with
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR
        | some targs =>
          let mut nodes : Array RTNode := #[⟨RTTag.datatype, dtId, targs.size⟩]
          for i in [0:targs.size] do
            let a := targs[i]!
            for j in [0:a.size] do nodes := nodes.push a[j]!
          ty := nodes
        match cfg.maxValueDepth with
        | some maxD =>
          let rd := checkDepthRec loader cfg depthCache ty 0 maxD
          depthCache := rd.cache
          if rd.err != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc rd.err
        | none => ()
        let nFields := loader.datatypes[dtId]!.fields.size
        meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargePack nFields.toUInt64
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
        shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
        ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
        shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
        ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
        insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size < nFields then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let base := stack.size - nFields
        let mut fields : Array Value := Array.emptyWithCapacity nFields
        for i in [0:nFields] do fields := fields.push stack[base + i]!
        for _ in [0:nFields] do stack := stack.pop
        if stack.size >= OPERAND_STACK_SIZE_LIMIT then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
        let cid := heap.containers.size.toUInt64
        heap := heap.pushContainer ⟨ContainerKind.struct_, 0, fields.size, fields, ByteArray.empty⟩
        stack := stack.push (Value.mkContainer cid)
        pc := pc + 1
        continue

      else if op == Opcode.unpackGeneric then
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let v := stack[stack.size - 1]!
        stack := stack.pop
        if v.tag != ValueTag.container then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        let c := heap.containers[v.a.toNat]!
        meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeUnpack c.len.toUInt64
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
        shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
        ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
        shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
        ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
        insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        for i in [0:c.len] do
          if stack.size >= OPERAND_STACK_SIZE_LIMIT then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
          stack := stack.push c.vals[i]!
        pc := pc + 1
        continue

      else
        let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
        return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNREACHABLE

    else
      -- ---- Vector opcodes, ldU16/32/256, castU16/32/256, Enums/Variants (v7) ----
      if op == Opcode.vecPack then
        let n := ins.imm.toNat
        let elemTok := curCm.signatures[ins.idx]![0]!
        let subErr := checkSubst cfg elemTok curTyNodes curTyNodesSum
        if subErr != 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc subErr
        match instantiateToken loader curFn.modId elemTok curTyArgs with
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR
        | some elemTy =>
          match cfg.maxValueDepth with
          | some maxD =>
            let rd := checkDepthRec loader cfg depthCache elemTy 0 maxD
            depthCache := rd.cache
            if rd.err != 0 then
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc rd.err
          | none => ()
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeVecPack ins.imm
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
          if stack.size < n then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
          let base := stack.size - n
          let k := rtVecKind elemTy
          if ContainerKind.isPrimVec k then
            let cid := heap.containers.size
            heap := heap.pushContainer ⟨k, 0, 0, #[], ByteArray.empty⟩
            for i in [0:n] do
              heap := heap.vecPushBack cid stack[base + i]!
            for _ in [0:n] do stack := stack.pop
            if stack.size >= OPERAND_STACK_SIZE_LIMIT then
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
            stack := stack.push (Value.mkContainer cid.toUInt64)
          else
            let mut elems : Array Value := Array.emptyWithCapacity n
            for i in [0:n] do elems := elems.push stack[base + i]!
            for _ in [0:n] do stack := stack.pop
            if stack.size >= OPERAND_STACK_SIZE_LIMIT then
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
            let cid := heap.containers.size.toUInt64
            heap := heap.pushContainer ⟨ContainerKind.vec, 0, n, elems, ByteArray.empty⟩
            stack := stack.push (Value.mkContainer cid)
        pc := pc + 1
        continue

      else if op == Opcode.vecLen then
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let r := stack[stack.size - 1]!
        stack := stack.pop
        match refContainerIdLoc heap hLocals r with
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        | some cid =>
          let subErr := checkSubst cfg curCm.signatures[ins.idx]![0]! curTyNodes curTyNodesSum
          if subErr != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc subErr
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeVecLen
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
          stack := stack.push (Value.mkU64 heap.containers[cid]!.len.toUInt64)
        pc := pc + 1
        continue

      else if op == Opcode.vecImmBorrow || op == Opcode.vecMutBorrow then
        if stack.size < 2 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let idx := stack[stack.size - 1]!
        let r := stack[stack.size - 2]!
        stack := stack.pop.pop
        match refContainerIdLoc heap hLocals r with
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        | some cid =>
          let c := heap.containers[cid]!
          let inBounds := idx.a < c.len.toUInt64
          let subErr := checkSubst cfg curCm.signatures[ins.idx]![0]! curTyNodes curTyNodesSum
          if subErr != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc subErr
          meter :=
            if op == Opcode.vecImmBorrow then (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeVecImmBorrow
            else (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeVecMutBorrow
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
          if !inBounds then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAtSub sEnd curFn.modId curFn.defIdx pc StatusCode.VECTOR_OPERATION_ERROR VEC_INDEX_OUT_OF_BOUNDS
          let rv :=
            if ContainerKind.isPrimVec c.kind then Value.mkRefPrimElem cid.toUInt64 idx.a
            else Value.mkRefField cid.toUInt64 idx.a
          stack := stack.push rv
        pc := pc + 1
        continue

      else if op == Opcode.vecPushBack then
        if stack.size < 2 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let e := stack[stack.size - 1]!
        let r := stack[stack.size - 2]!
        stack := stack.pop.pop
        match refContainerIdLoc heap hLocals r with
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        | some cid =>
          let subErr := checkSubst cfg curCm.signatures[ins.idx]![0]! curTyNodes curTyNodesSum
          if subErr != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc subErr
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeVecPushBack
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
          if heap.containers[cid]!.len.toUInt64 >= cfg.vectorLenMax then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAtSub sEnd curFn.modId curFn.defIdx pc StatusCode.VECTOR_OPERATION_ERROR VEC_SIZE_LIMIT_REACHED
          env := env.noteWriteContainer cid
          heap := heap.vecPushBack cid e
        pc := pc + 1
        continue

      else if op == Opcode.vecPopBack then
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let r := stack[stack.size - 1]!
        stack := stack.pop
        match refContainerIdLoc heap hLocals r with
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        | some cid =>
          let subErr := checkSubst cfg curCm.signatures[ins.idx]![0]! curTyNodes curTyNodesSum
          if subErr != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc subErr
          let mut popped := Value.invalid
          let cLen := heap.containers[cid]!.len
          if cLen > 0 then
            let cKind := heap.containers[cid]!.kind
            if !(ContainerKind.isPrimVec cKind) then
              popped := heap.containers[cid]!.vals[cLen - 1]!
              heap := heap.vecPopDrop cid
            else if cKind == ContainerKind.vecU256 || cKind == ContainerKind.vecAddress then
              let bIdx := (heap.boxes.size / 32).toUInt64
              heap := heap.vecPopPrimBox32 cid
              popped := if cKind == ContainerKind.vecU256 then Value.mkU256 bIdx else Value.mkAddress bIdx
            else
              let w := ContainerKind.elemWidth cKind
              let off := (cLen - 1) * w
              let cb := heap.containers[cid]!.bytes
              if cKind == ContainerKind.vecU8 then popped := Value.mkU8 cb[off]!.toUInt64
              else if cKind == ContainerKind.vecBool then popped := Value.mkBool (cb[off]! != 0)
              else if cKind == ContainerKind.vecU16 then popped := Value.mkU16 (Fast.le16 cb off)
              else if cKind == ContainerKind.vecU32 then popped := Value.mkU32 (Fast.le32 cb off)
              else if cKind == ContainerKind.vecU64 then popped := Value.mkU64 (Fast.le64 cb off)
              else popped := Value.mkU128 (Fast.le64 cb off) (Fast.le64 cb (off + 8))
              heap := heap.vecPopDrop cid
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeVecPopBack
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
          if popped.tag == ValueTag.invalid then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAtSub sEnd curFn.modId curFn.defIdx pc StatusCode.VECTOR_OPERATION_ERROR VEC_POP_EMPTY
          env := env.noteWriteContainer cid
          stack := stack.push popped
        pc := pc + 1
        continue

      else if op == Opcode.vecUnpack then
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let v := stack[stack.size - 1]!
        stack := stack.pop
        if v.tag != ValueTag.container then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        let cid := v.a.toNat
        let subErr := checkSubst cfg curCm.signatures[ins.idx]![0]! curTyNodes curTyNodesSum
        if subErr != 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc subErr
        meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeVecUnpack ins.imm
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
        shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
        ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
        shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
        ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
        insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        let cLen := heap.containers[cid]!.len
        if cLen.toUInt64 != ins.imm then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAtSub sEnd curFn.modId curFn.defIdx pc StatusCode.VECTOR_OPERATION_ERROR VEC_UNPACK_PARITY_MISMATCH
        if ContainerKind.isPrimVec heap.containers[cid]!.kind then
          for i in [0:cLen] do
            if stack.size >= OPERAND_STACK_SIZE_LIMIT then
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
            let re := heap.readPrimElem cid i
            heap := re.heap
            stack := stack.push re.val
        else
          let vals := heap.containers[cid]!.vals
          for i in [0:cLen] do
            if stack.size >= OPERAND_STACK_SIZE_LIMIT then
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
            stack := stack.push vals[i]!
        pc := pc + 1
        continue

      else if op == Opcode.vecSwap then
        if stack.size < 3 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let idx2 := stack[stack.size - 1]!
        let idx1 := stack[stack.size - 2]!
        let r := stack[stack.size - 3]!
        stack := stack.pop.pop.pop
        match refContainerIdLoc heap hLocals r with
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        | some cid =>
          let subErr := checkSubst cfg curCm.signatures[ins.idx]![0]! curTyNodes curTyNodesSum
          if subErr != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc subErr
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeVecSwap
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
          let len := heap.containers[cid]!.len.toUInt64
          if idx1.a >= len || idx2.a >= len then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAtSub sEnd curFn.modId curFn.defIdx pc StatusCode.VECTOR_OPERATION_ERROR VEC_INDEX_OUT_OF_BOUNDS
          env := env.noteWriteContainer cid
          heap := heap.vecSwap cid idx1.a.toNat idx2.a.toNat
        pc := pc + 1
        continue

      else if op == Opcode.ldU16 || op == Opcode.ldU32 || op == Opcode.ldU256 then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + 1
        let s1 := insMult + ssMult
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns > ssCur && ns <= ssNext && s1 >= insMult && amt >= s1 &&
           (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := nh
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 0 PRIM_TYPE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size >= OPERAND_STACK_SIZE_LIMIT then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
        if op == Opcode.ldU16 then stack := stack.push (Value.mkU16 ins.imm)
        else if op == Opcode.ldU32 then stack := stack.push (Value.mkU32 ins.imm)
        else
          let w := curCm.wide[ins.imm.toNat]!
          let bIdx := (heap.boxes.size / 32).toUInt64
          heap := heap.pushBox32At w 0
          stack := stack.push (Value.mkU256 bIdx)
        pc := pc + 1
        continue

      else if op == Opcode.castU16 || op == Opcode.castU32 || op == Opcode.castU256 then
        let nh := shCur + 1
        let ni := insExec + 1
        let ns := ssCur + 1
        let s1 := insMult + ssMult
        let amt := s1 + shMult
        if nh > shCur && nh <= shNext && ni > insExec && ni <= insNext &&
           ns > ssCur && ns <= ssNext && s1 >= insMult && amt >= s1 &&
           (!chargeEnabled || gasLeft >= amt) then
          if chargeEnabled then gasLeft := gasLeft - amt
          if nh > shHwm then shHwm := nh
          shCur := if nh > 0 then nh - 1 else 0
          insExec := ni
          if ns > ssHwm then ssHwm := ns
          ssCur := ns
        else
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).charge 1 1 1 PRIM_TYPE_SIZE
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let v := stack[stack.size - 1]!
        stack := stack.pop
        let targetTag :=
          if op == Opcode.castU16 then ValueTag.u16
          else if op == Opcode.castU32 then ValueTag.u32
          else ValueTag.u256
        let res := execCast targetTag heap v
        heap := res.heap
        if res.err != 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc res.err
        stack := stack.push res.val
        pc := pc + 1
        continue

      else if op == Opcode.variantSwitch then
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let r := stack[stack.size - 1]!
        stack := stack.pop
        match refContainerIdLoc heap hLocals r with
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        | some cid =>
          let vtag := heap.containers[cid]!.variantTag
          let ni := insExec + 1
          if ni > insExec && ni <= insNext && (!chargeEnabled || gasLeft >= insMult) then
            if chargeEnabled then gasLeft := gasLeft - insMult
            insExec := ni
            if shCur > 0 then shCur := shCur - 1
          else
            meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeVariantSwitch
            if !meter.ok then
              let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc meter.err
            gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
            shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
            ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
            shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
            ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
            insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
          let jt := curFn.jumpTables[ins.idx]!
          if vtag >= jt.offsets.size then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR
          pc := jt.offsets[vtag]!
          continue

      else if op == Opcode.packVariant || op == Opcode.packVariantGeneric then
        let mut dtId : Nat := 0
        let mut vtag : Nat := 0
        let mut ty : RuntimeType := #[]
        if op == Opcode.packVariant then
          let vh := curCm.variantHandles[ins.idx]!
          dtId := curMod.enumDtIds[vh.enumDef]!
          vtag := vh.variant
          ty := #[⟨RTTag.datatype, dtId, 0⟩]
        else
          let vih := curCm.variantInstantiationHandles[ins.idx]!
          let edi := curCm.enumDefInstantiations[vih.enumDef]!
          dtId := curMod.enumDtIds[edi.def_]!
          vtag := vih.variant
          let sig := curCm.signatures[edi.typeParameters]!
          let instErr := checkDatatypeInst cfg sig curTyNodes curTyNodesSum
          if instErr != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc instErr
          match instantiateAll loader curFn.modId sig curTyArgs with
          | none =>
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR
          | some targs =>
            let mut nodes : Array RTNode := #[⟨RTTag.datatype, dtId, targs.size⟩]
            for i in [0:targs.size] do
              let a := targs[i]!
              for j in [0:a.size] do nodes := nodes.push a[j]!
            ty := nodes
        match cfg.maxValueDepth with
        | some maxD =>
          let rd := checkDepthRec loader cfg depthCache ty 0 maxD
          depthCache := rd.cache
          if rd.err != 0 then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc rd.err
        | none => ()
        let nFields := loader.datatypes[dtId]!.variants[vtag]!.fields.size
        meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargePackVariant nFields.toUInt64
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
        shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
        ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
        shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
        ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
        insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if stack.size < nFields then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let base := stack.size - nFields
        let mut fields : Array Value := Array.emptyWithCapacity nFields
        for i in [0:nFields] do fields := fields.push stack[base + i]!
        for _ in [0:nFields] do stack := stack.pop
        if stack.size >= OPERAND_STACK_SIZE_LIMIT then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
        let cid := heap.containers.size.toUInt64
        heap := heap.pushContainer ⟨ContainerKind.variant, vtag, fields.size, fields, ByteArray.empty⟩
        stack := stack.push (Value.mkContainer cid)
        pc := pc + 1
        continue

      else if op == Opcode.unpackVariant || op == Opcode.unpackVariantGeneric then
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let v := stack[stack.size - 1]!
        stack := stack.pop
        if v.tag != ValueTag.container then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        let expected :=
          if op == Opcode.unpackVariant then curCm.variantHandles[ins.idx]!.variant
          else curCm.variantInstantiationHandles[ins.idx]!.variant
        let c := heap.containers[v.a.toNat]!
        meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeUnpackVariant c.len.toUInt64
        if !meter.ok then
          let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc meter.err
        gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
        shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
        ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
        shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
        ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
        insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
        if c.variantTag != expected then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.VARIANT_TAG_MISMATCH
        for i in [0:c.len] do
          if stack.size >= OPERAND_STACK_SIZE_LIMIT then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
          stack := stack.push c.vals[i]!
        pc := pc + 1
        continue

      else if op == Opcode.unpackVariantImmRef || op == Opcode.unpackVariantMutRef ||
              op == Opcode.unpackVariantGenericImmRef || op == Opcode.unpackVariantGenericMutRef then
        if stack.size == 0 then
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EMPTY_VALUE_STACK
        let r := stack[stack.size - 1]!
        stack := stack.pop
        let expected :=
          if op == Opcode.unpackVariantImmRef || op == Opcode.unpackVariantMutRef then
            curCm.variantHandles[ins.idx]!.variant
          else
            curCm.variantInstantiationHandles[ins.idx]!.variant
        match refContainerIdLoc heap hLocals r with
        | none =>
          let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
          return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.INTERNAL_TYPE_ERROR
        | some cid =>
          let c := heap.containers[cid]!
          if c.variantTag != expected then
            let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.VARIANT_TAG_MISMATCH
          meter := (syncMeterScalars meter gasLeft insExec shCur shHwm ssCur ssHwm).chargeUnpackVariant c.len.toUInt64
          if !meter.ok then
            let sEnd := syncSession loader rootPkgId cfg meter meter.gasLeft meter.instructionsExecuted meter.stackHeightCurrent meter.stackHeightHwm meter.stackSizeCurrent meter.stackSizeHwm heap hLocals env stack frames pc depthCache
            return failAt sEnd curFn.modId curFn.defIdx pc meter.err
          gasLeft := meter.gasLeft; insExec := meter.instructionsExecuted
          shCur := meter.stackHeightCurrent; shHwm := meter.stackHeightHwm
          ssCur := meter.stackSizeCurrent; ssHwm := meter.stackSizeHwm
          shNext := optNextU64 meter.stackHeightNextTierStart; shMult := meter.stackHeightCurrentTierMult
          ssNext := optNextU64 meter.stackSizeNextTierStart; ssMult := meter.stackSizeCurrentTierMult
          insNext := optNextU64 meter.instructionsNextTierStart; insMult := meter.instructionsCurrentTierMult
          for i in [0:c.len] do
            if stack.size >= OPERAND_STACK_SIZE_LIMIT then
              let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
              return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.EXECUTION_STACK_OVERFLOW
            stack := stack.push (Value.mkRefField cid.toUInt64 i.toUInt64)
        pc := pc + 1
        continue

      else
        let sEnd := syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache
        return failAt sEnd curFn.modId curFn.defIdx pc StatusCode.UNREACHABLE

  return ⟨syncSession loader rootPkgId cfg meter gasLeft insExec shCur shHwm ssCur ssHwm heap hLocals env stack frames pc depthCache, .err (VmError.mkSimple StatusCode.UNREACHABLE)⟩

end Vm
end Move
