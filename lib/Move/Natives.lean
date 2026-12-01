import Fast
import Encoding.Bcs
import Encoding.Hex
import Crypto.Sha256
import Crypto.Keccak
import Crypto.Blake2b
import Crypto.Ed25519Zip215
import Crypto.Groth16
import Crypto.ZkLogin
import Move.Format
import Move.Gas
import Move.Value
import Move.Loader
import Move.ObjectRuntime
import Move.NativeCrypto
import Move.NativeValidator
import Move.NativeNitro
import Sui.Protocol

/-!
# Full Sui Move Native Dispatch (`0x1::*`, `0x2::*`, `0x3::validator`)

Exact port of `zui/src/natives/{abi,stdlib,sui,objnatives,crypto,nitro,validator,table}.zig`
covering:
* Move stdlib (`0x1::bcs`, `0x1::debug`, `0x1::hash`, `0x1::string`, `0x1::type_name`, `0x1::vector`)
* Sui framework (`0x2::address`, `0x2::hash`, `0x2::hmac`, `0x2::tx_context`, `0x2::types`,
  `0x2::protocol_config`, `0x2::object`, `0x2::clock`, `0x2::transfer`, `0x2::event`,
  `0x2::dynamic_field`, `0x2::accumulator`, `0x2::accumulator_settlement`,
  `0x2::funds_accumulator`, `0x2::config`, `0x2::package`, `0x2::scratch`)
* Sui crypto (`0x2::ed25519`, `0x2::ecdsa_k1`, `0x2::ecdsa_r1`, `0x2::bls12381`, `0x2::ecvrf`,
  `0x2::poseidon`, `0x2::groth16`, `0x2::group_ops`, `0x2::zklogin_verified_id`,
  `0x2::zklogin_verified_issuer`, `0x2::nitro_attestation`, `0x2::vdf`, `0x2::rangeproofs`)
* Sui system (`0x3::validator::validate_metadata_bcs`)

Exposes both `dispatch` (called by `Move.Vm` with `Loader` + `RuntimeType`) and `dispatchTy`
(direct native invocation with `TyArgInfo` for standalone native testing & conformance).
-/

namespace Move
namespace Natives

open Move.Format
open Move.Gas
open Move.Value
open Move.Loader
open Move.ObjectRuntime

def NFE_OUT_OF_GAS : UInt64 := 1
def NFE_BCS_SERIALIZATION_FAILURE : UInt64 := 0x1C5

def VEC_INDEX_OUT_OF_BOUNDS : UInt64 := 1
def VEC_POP_EMPTY : UInt64 := 2
def VEC_UNPACK_PARITY_MISMATCH : UInt64 := 3
def VEC_SIZE_LIMIT_REACHED : UInt64 := 4

/-- Execution environment threaded through native calls. -/
structure NativeEnv where
  protocolVersion : Nat
  gasModelVersion : UInt64
  executionVersion : UInt64
  vectorLenMax : UInt64
  maxValueDepth : Nat
  maxTypeNodes : Nat
  legacyLayoutCount : Bool
  hardenedOtwCheck : Bool
  -- Transaction context fields
  txSender : ByteArray
  txDigest : ByteArray
  txEpoch : UInt64
  txEpochTimestampMs : UInt64
  txRgp : UInt64
  txGasPrice : UInt64
  txGasBudget : UInt64
  txSponsor : Option ByteArray
  txIdsCreated : UInt64
  -- Object runtime state
  rt : ObjectRuntime
  deriving Inhabited

def NativeEnv.fromProtocol (pv : Nat) : NativeEnv :=
  let gasCfg := Sui.Protocol.gasConfig pv
  let lim := Sui.Protocol.execLimits pv
  let ev : UInt64 := match lim.executionVersion with | some v => v | none => 0
  let maxDepth : Nat := match lim.maxMoveValueDepth with | some v => v.toNat | none => 128
  let maxNodes : Nat := match lim.maxTypeToLayoutNodes with | some v => v.toNat | none => 256
  let hasVariantNodes : Bool := match Sui.Protocol.lookupFeature pv "variant_nodes" with | some b => b | none => false
  let legacyLay : Bool := ev < 4 && (ev < 3 || !hasVariantNodes)
  let hardenedOtw : Bool := match Sui.Protocol.lookupFeature pv "hardened_otw_check" with | some b => b | none => false
  let zero32 := Fast.zeroed 32 32
  ⟨pv, gasCfg.gasModelVersion, ev, lim.maxMoveVectorLen, maxDepth, maxNodes, legacyLay, hardenedOtw,
   zero32, zero32, 0, 0, 1000, 1000, 50000000, none, 0, ObjectRuntime.empty 0 true⟩

def NativeEnv.withTxContext (env : NativeEnv) (sender digest : ByteArray)
    (epoch epochTsMs rgp gasPrice gasBudget : UInt64) (sponsor : Option ByteArray)
    (idsCreated : UInt64) : NativeEnv :=
  { env with
    txSender := sender, txDigest := digest, txEpoch := epoch,
    txEpochTimestampMs := epochTsMs, txRgp := rgp, txGasPrice := gasPrice,
    txGasBudget := gasBudget, txSponsor := sponsor, txIdsCreated := idsCreated,
    rt := { env.rt with epoch := epoch } }

def NativeEnv.withRuntime (env : NativeEnv) (rt : ObjectRuntime) : NativeEnv :=
  { env with rt := rt }

def NativeEnv.noteWrite (env : NativeEnv) (r : Value) : NativeEnv :=
  if env.rt.watchedRoots.size == 0 then env
  else { env with rt := env.rt.noteWrite r }

def NativeEnv.noteWriteContainer (env : NativeEnv) (cid : Nat) : NativeEnv :=
  if env.rt.watchedRoots.size == 0 then env
  else { env with rt := env.rt.noteWriteContainer cid }

inductive NativeResult where
  | ok (cost : UInt64) (rets : Array Value) (heap : Heap) (env : NativeEnv)
  | abort (cost : UInt64) (code : UInt64) (heap : Heap) (env : NativeEnv)
  | vmErr (major : Nat) (hasSub : Bool) (sub : UInt64) (heap : Heap) (env : NativeEnv)
  | unimplemented (addr : ByteArray) (modName : String) (fnName : String)
  deriving Inhabited

-- ============================================================================
-- Native gas charging, protocol lookups & value helpers
-- ============================================================================

private structure NativeGas where
  budget : UInt64
  left : UInt64
  ok : Bool
  deriving Inhabited

private def NativeGas.init (budget : UInt64) : NativeGas := ⟨budget, budget, true⟩

private def NativeGas.charge (g : NativeGas) (amount : UInt64) : NativeGas :=
  if !g.ok then g
  else if g.left < amount then { g with ok := false }
  else { g with left := g.left - amount }

/-- Charge ignoring failure (used for `bcs_failure_cost` / `crypto_invalid_arguments_cost`). -/
private def NativeGas.chargeTry (g : NativeGas) (amount : UInt64) : NativeGas :=
  if g.left < amount then g else { g with left := g.left - amount }

@[inline] private def NativeGas.used (g : NativeGas) : UInt64 :=
  g.budget - g.left

private def stdlibParam (env : NativeEnv) (name : String) : UInt64 :=
  if env.executionVersion < 3 then 0
  else
    match Sui.Protocol.nativeCost env.protocolVersion name with
    | some v => v
    | none => 0

private def paramOpt (env : NativeEnv) (name : String) : Option UInt64 :=
  Sui.Protocol.nativeCost env.protocolVersion name

private def param (env : NativeEnv) (name : String) : UInt64 :=
  match Sui.Protocol.nativeCost env.protocolVersion name with
  | some v => v
  | none => 0

private def flag (env : NativeEnv) (name : String) : Bool :=
  match Sui.Protocol.lookupFeature env.protocolVersion name with
  | some b => b
  | none => false

private def isqrtIter (n lo hi : UInt64) : UInt64 × UInt64 :=
  if lo + 1 >= hi then (lo, hi)
  else
    let mid := (lo + hi) >>> 1
    if mid * mid <= n then (mid, hi) else (lo, mid)

private def isqrtIter4 (n lo hi : UInt64) : UInt64 × UInt64 :=
  let (lo, hi) := isqrtIter n lo hi
  let (lo, hi) := isqrtIter n lo hi
  let (lo, hi) := isqrtIter n lo hi
  isqrtIter n lo hi

private def isqrtIter16 (n lo hi : UInt64) : UInt64 × UInt64 :=
  let (lo, hi) := isqrtIter4 n lo hi
  let (lo, hi) := isqrtIter4 n lo hi
  let (lo, hi) := isqrtIter4 n lo hi
  isqrtIter4 n lo hi

/-- Exact integer floor square root of a `UInt64` (`0 ≤ result ≤ 2^32 - 1`).
Because `hi ≤ 2^32` and `lo + 1 < hi`, `mid ≤ 2^32 - 1` so `mid * mid < 2^64` never overflows. -/
def isqrtU64 (n : UInt64) : UInt64 :=
  let (lo, hi) := isqrtIter16 n 0 4294967296
  (isqrtIter16 n lo hi).1

/-- Protocol 143 (`#28678`) `NativeContext::charge_type_layout` gas units:
`nodes + excess * floor(sqrt(excess))` where `excess = max(nodes - threshold, 0)`. -/
def layoutChargeUnits (nodes threshold : UInt64) : UInt64 :=
  let excess := u64SubSat nodes threshold
  u64AddSat nodes (u64MulSat excess (isqrtU64 excess))

/-- Protocol 143 (`#28678`) `NativeContext::charge_type_layout` total gas cost for `nodes`
under protocol version `pv` and execution version `ev`. Zero for `ev < 5` or missing params. -/
def layoutNodeGasCost (pv : Nat) (ev : UInt64) (nodes : UInt64) : UInt64 :=
  if ev < 5 then 0
  else
    match Sui.Protocol.nativeCost pv "layout_node_cost",
          Sui.Protocol.nativeCost pv "layout_node_cost_large_layout_threshold" with
    | some coeff, some thresh => u64MulSat coeff (layoutChargeUnits nodes thresh)
    | _, _ => 0

private def chargeLayoutNodes (env : NativeEnv) (g : NativeGas) (nodes : UInt64) : NativeGas :=
  if env.executionVersion < 5 then g
  else
    match paramOpt env "layout_node_cost", paramOpt env "layout_node_cost_large_layout_threshold" with
    | some coeff, some thresh => g.charge (u64MulSat coeff (layoutChargeUnits nodes thresh))
    | _, _ => g

private def chargeLayout (env : NativeEnv) (g : NativeGas) (t : TyArgInfo) : NativeGas :=
  chargeLayoutNodes env g t.effectiveLayoutNodes

private def maxAccumulatorTypeNodes (pv : Nat) : Option UInt64 :=
  if pv >= 133 then some 16 else none

private def groupOpsMsmMaxLen (pv : Nat) : Option UInt64 :=
  if pv >= 41 then some 32 else none

private def groupOpsUncompressedG1SumMaxTerms (pv : Nat) : Option UInt64 :=
  if pv < 68 then none
  else if pv < 70 then some 2000
  else some 1200

private def u64Max (a b : UInt64) : UInt64 := if a >= b then a else b

private def blocksCount (len block : Nat) : UInt64 :=
  ((len + block - 1) / block).toUInt64

private def msgCost (perByte perBlock : UInt64) (len block : Nat) : UInt64 :=
  u64AddSat (u64MulSat perByte len.toUInt64) (u64MulSat perBlock (blocksCount len block))

private def shortAddr (addr : ByteArray) : Option Nat := Id.run do
  if addr.size != 32 then return none
  for i in [0:30] do
    if addr[i]! != 0 then return none
  return some (addr[30]!.toNat * 256 + addr[31]!.toNat)

private def mkShortAddr (n : Nat) : ByteArray :=
  ((Fast.zeroed 30 32).push (n / 256).toUInt8).push (n % 256).toUInt8

private def refContainerId (h : Heap) (v : Value) : Option Nat :=
  if v.tag == ValueTag.container then some v.a.toNat
  else
    match h.readSlotRef v with
    | some inner => if inner.tag == ValueTag.container then some inner.a.toNat else none
    | none => none

private def readByteVec (h : Heap) (v : Value) : Option ByteArray :=
  match refContainerId h v with
  | none => none
  | some cid =>
    let c := h.containers[cid]!
    if c.kind == ContainerKind.vecU8 then
      some (c.bytes.extract 0 c.len)
    else if c.kind == ContainerKind.vec then
      let out := Id.run do
        let mut b := ByteArray.emptyWithCapacity c.len
        for i in [0:c.len] do
          b := b.push c.vals[i]!.a.toUInt8
        return b
      some out
    else
      none

private def readVecOfByteVecs (h : Heap) (v : Value) : Option (Array ByteArray) := Id.run do
  match refContainerId h v with
  | none => return none
  | some cid =>
    let c := h.containers[cid]!
    if c.kind != ContainerKind.vec then return none
    let mut out : Array ByteArray := Array.emptyWithCapacity c.len
    for i in [0:c.len] do
      match readByteVec h c.vals[i]! with
      | none => return none
      | some b => out := out.push b
    return some out

private def readAddrVal (h : Heap) (v : Value) : Option ByteArray :=
  if v.tag == ValueTag.address then some (h.readBox32 v.a)
  else
    match h.readSlotRef v with
    | some inner => if inner.tag == ValueTag.address then some (h.readBox32 inner.a) else none
    | none => none

private def readU256Le (h : Heap) (v : Value) : Option ByteArray :=
  if v.tag == ValueTag.u256 then some (h.readBox32 v.a)
  else
    match h.readSlotRef v with
    | some inner => if inner.tag == ValueTag.u256 then some (h.readBox32 inner.a) else none
    | none => none

private def reverse32 (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    out := out.push b[31 - i]!
  return out

private def u256FromLeBytes (b : ByteArray) : U256 :=
  ⟨Fast.le64 b 0, Fast.le64 b 8, Fast.le64 b 16, Fast.le64 b 24⟩

private def rtErrRes (e : RtError) (h : Heap) (env : NativeEnv) : NativeResult :=
  .vmErr e.major e.hasSub e.sub h env

private def deriveIdBytes (digest : ByteArray) (n : UInt64) : ByteArray :=
  let pre := (ByteArray.emptyWithCapacity 41).push 0xf1
  let buf := Fast.push64 (pre ++ digest) n
  Blake2b.hash256 buf

private def indexOfBytes (haystack needle : ByteArray) : Nat := Id.run do
  let n := haystack.size
  let m := needle.size
  if m == 0 then return 0
  if m > n then return n
  let limit := n - m + 1
  let first := needle[0]!
  for i in [0:limit] do
    if haystack[i]! == first then
      if Fast.sameAt haystack i needle 0 m then
        return i
  return n

-- ============================================================================
-- 0x1::hash
-- ============================================================================

private def nativeHash (isSha3 : Bool) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  match readByteVec h args[0]! with
  | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  | some data =>
    let base := stdlibParam env (if isSha3 then "hash_sha3_256_base_cost" else "hash_sha2_256_base_cost")
    let perB := stdlibParam env (if isSha3 then "hash_sha3_256_per_byte_cost" else "hash_sha2_256_per_byte_cost")
    let minL := stdlibParam env (if isSha3 then "hash_sha3_256_legacy_min_input_len_cost" else "hash_sha2_256_legacy_min_input_len_cost")
    let cost := u64AddSat base (u64MulSat perB (u64Max data.size.toUInt64 minL))
    let g := (NativeGas.init budget).charge cost
    if !g.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let digest := if isSha3 then Keccak.sha3_256 data else Sha256.hash data
      let r := h.allocBytesVec digest
      .ok g.used #[r.val] r.heap env

-- ============================================================================
-- 0x1::bcs::to_bytes
-- ============================================================================

private def nativeBcsToBytes (loader : Loader) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (tyArgs : Array RuntimeType) (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  let ty := tyArgs[0]!
  let gL := chargeLayoutNodes env g0 (Loader.typeLayoutNodes loader ty)
  if !gL.ok then .abort budget NFE_OUT_OF_GAS h env
  else if !(Loader.layoutFits loader ty env.maxValueDepth env.maxTypeNodes env.legacyLayoutCount) then
    let g1 := gL.chargeTry (stdlibParam env "bcs_failure_cost")
    .abort g1.used NFE_BCS_SERIALIZATION_FAILURE h env
  else
    let gIn :=
      match paramOpt env "bcs_per_input_abstract_unit_cost" with
      | some perIn =>
        let sz :=
          if Value.isRef args[0]! then abstractMemorySize h args[0]! ⟨true, true, true⟩
          else u64AddSat Move.Gas.REFERENCE_SIZE (abstractMemorySize h args[0]! ⟨false, true, true⟩)
        gL.charge (u64MulSat perIn sz)
      | none => gL
    if !gIn.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let rv := h.deref args[0]!
      match Loader.serializeValue loader rv.heap ty rv.val with
      | none =>
        let g1 := gIn.chargeTry (stdlibParam env "bcs_failure_cost")
        .abort g1.used NFE_BCS_SERIALIZATION_FAILURE rv.heap env
      | some bytes =>
        let perB := stdlibParam env "bcs_per_byte_serialized_cost"
        let minOut := stdlibParam env "bcs_legacy_min_output_size_cost"
        let cost := u64MulSat perB (u64Max bytes.size.toUInt64 minOut)
        let g1 := gIn.charge cost
        if !g1.ok then .abort budget NFE_OUT_OF_GAS rv.heap env
        else
          let r := rv.heap.allocBytesVec bytes
          .ok g1.used #[r.val] r.heap env

private def nativeBcsToBytesTy (env : NativeEnv) (budget : UInt64) (h : Heap)
    (ty : TyArgInfo) (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  let gL := chargeLayout env g0 ty
  if !gL.ok then .abort budget NFE_OUT_OF_GAS h env
  else if !ty.hasLayout then
    let g1 := gL.chargeTry (stdlibParam env "bcs_failure_cost")
    .abort g1.used NFE_BCS_SERIALIZATION_FAILURE h env
  else
    let gIn :=
      match paramOpt env "bcs_per_input_abstract_unit_cost" with
      | some perIn =>
        let sz :=
          if Value.isRef args[0]! then abstractMemorySize h args[0]! ⟨true, true, true⟩
          else u64AddSat Move.Gas.REFERENCE_SIZE (abstractMemorySize h args[0]! ⟨false, true, true⟩)
        gL.charge (u64MulSat perIn sz)
      | none => gL
    if !gIn.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let rv := h.deref args[0]!
      match layoutSerialize rv.heap ty.layout rv.val with
      | none =>
        let g1 := gIn.chargeTry (stdlibParam env "bcs_failure_cost")
        .abort g1.used NFE_BCS_SERIALIZATION_FAILURE rv.heap env
      | some bytes =>
        let perB := stdlibParam env "bcs_per_byte_serialized_cost"
        let minOut := stdlibParam env "bcs_legacy_min_output_size_cost"
        let cost := u64MulSat perB (u64Max bytes.size.toUInt64 minOut)
        let g1 := gIn.charge cost
        if !g1.ok then .abort budget NFE_OUT_OF_GAS rv.heap env
        else
          let r := rv.heap.allocBytesVec bytes
          .ok g1.used #[r.val] r.heap env

-- ============================================================================
-- 0x1::string
-- ============================================================================

private def isCharBoundary (s : ByteArray) (i : UInt64) : Bool :=
  if i == 0 then true
  else if i >= s.size.toUInt64 then i == s.size.toUInt64
  else (s[i.toNat]! &&& 0xC0) != 0x80

private def nativeString (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "internal_check_utf8" then
    match readByteVec h args[0]! with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some s =>
      let base := stdlibParam env "string_check_utf8_base_cost"
      let perB := stdlibParam env "string_check_utf8_per_byte_cost"
      let g1 := g0.charge (u64AddSat base (u64MulSat perB s.size.toUInt64))
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else .ok g1.used #[Value.mkBool (Bcs.utf8Valid s 0 s.size)] h env
  else if fnName == "internal_is_char_boundary" then
    let g1 := g0.charge (stdlibParam env "string_is_char_boundary_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some s =>
        .ok g1.used #[Value.mkBool (isCharBoundary s args[1]!.a)] h env
  else if fnName == "internal_sub_string" then
    let i := args[1]!.a
    let j := args[2]!.a
    let base := stdlibParam env "string_sub_string_base_cost"
    let g1 := g0.charge base
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else if j < i then .abort g1.used 1 h env
    else
      let again := if env.executionVersion < 4 then base else 0
      let perB := stdlibParam env "string_sub_string_per_byte_cost"
      let g2 := g1.charge (u64AddSat again (u64MulSat perB (j - i)))
      if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readByteVec h args[0]! with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some s =>
          if j > s.size.toUInt64 then
            .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
          else
            let sub := s.extract i.toNat j.toNat
            let r := h.allocBytesVec sub
            .ok g2.used #[r.val] r.heap env
  else if fnName == "internal_index_of" then
    let g1 := g0.charge (stdlibParam env "string_index_of_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[1]!, readByteVec h args[0]! with
      | some pat, some hay =>
        let g2 := g1.charge (u64MulSat (stdlibParam env "string_index_of_per_byte_pattern_cost") pat.size.toUInt64)
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let legacy := env.executionVersion < 4
          let perS := stdlibParam env "string_index_of_per_byte_searched_cost"
          let g3 := if !legacy then g2.charge (u64MulSat perS hay.size.toUInt64) else g2
          if !g3.ok then .abort budget NFE_OUT_OF_GAS h env
          else
            let pos := indexOfBytes hay pat
            let g4 := if legacy then g3.charge (u64MulSat perS pos.toUInt64) else g3
            if !g4.ok then .abort budget NFE_OUT_OF_GAS h env
            else .ok g4.used #[Value.mkU64 pos.toUInt64] h env
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 1) "string" fnName

-- ============================================================================
-- 0x1::type_name
-- ============================================================================

private def nativeTypeName (fnName : String) (loader : Loader) (env : NativeEnv)
    (budget : UInt64) (h : Heap) (tyArgs : Array RuntimeType) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "get" || fnName == "with_defining_ids" ||
     fnName == "get_with_original_ids" || fnName == "with_original_ids" then
    let original := fnName == "with_original_ids" || fnName == "get_with_original_ids"
    let g1 := g0.charge (stdlibParam env "type_name_get_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let nameBytes := Loader.canonicalTypeBytes loader tyArgs[0]! original false
      let g2 := g1.charge (u64MulSat (stdlibParam env "type_name_get_per_byte_cost") nameBytes.size.toUInt64)
      if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        let rVec := h.allocBytesVec nameBytes
        let rStr := rVec.heap.allocStruct #[rVec.val]
        let rTn := rStr.heap.allocStruct #[rStr.val]
        .ok g2.used #[rTn.val] rTn.heap env
  else if fnName == "defining_id" || fnName == "original_id" then
    let original := fnName == "original_id"
    match Sui.Protocol.nativeCost env.protocolVersion "type_name_id_base_cost" with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some base =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        let ty := tyArgs[0]!
        if ty.size > 0 && ty[0]!.tag == RTTag.datatype then
          let dt := loader.datatypes[ty[0]!.idx]!
          let m := loader.modules[dt.modId]!
          let addr := if original then loader.packages[m.pkgId]!.originalId else dt.definingId
          let ra := h.allocAddress addr
          .ok g1.used #[ra.val] ra.heap env
        else
          .abort g1.used 0 h env
  else
    .unimplemented (mkShortAddr 1) "type_name" fnName

private def nativeTypeNameTy (fnName : String) (env : NativeEnv)
    (budget : UInt64) (h : Heap) (ty : TyArgInfo) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "get" || fnName == "with_defining_ids" ||
     fnName == "get_with_original_ids" || fnName == "with_original_ids" then
    let original := fnName == "with_original_ids" || fnName == "get_with_original_ids"
    let g1 := g0.charge (stdlibParam env "type_name_get_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let tagBcs := if original then ty.runtimeTagBcs else ty.tagBcs
      let nameBytes := canonicalBytesFromTypeTag tagBcs false
      let g2 := g1.charge (u64MulSat (stdlibParam env "type_name_get_per_byte_cost") nameBytes.size.toUInt64)
      if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        let rVec := h.allocBytesVec nameBytes
        let rStr := rVec.heap.allocStruct #[rVec.val]
        let rTn := rStr.heap.allocStruct #[rStr.val]
        .ok g2.used #[rTn.val] rTn.heap env
  else if fnName == "defining_id" || fnName == "original_id" then
    let original := fnName == "original_id"
    match Sui.Protocol.nativeCost env.protocolVersion "type_name_id_base_cost" with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some base =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        let tagBcs := if original then ty.runtimeTagBcs else ty.tagBcs
        match parseStructTagHeader tagBcs with
        | some hdr =>
          let ra := h.allocAddress hdr.addr
          .ok g1.used #[ra.val] ra.heap env
        | none => .abort g1.used 0 h env
  else
    .unimplemented (mkShortAddr 1) "type_name" fnName

-- ============================================================================
-- 0x1::vector
-- ============================================================================

private def vecKeepRangeInPlace (h : Heap) (cid start stop : Nat) : Heap := Id.run do
  let c := h.containers[cid]!
  let h0 := { h with containers := h.containers.set! cid emptyContainer }
  let newLen := stop - start
  if ContainerKind.isPrimVec c.kind then
    let w := ContainerKind.elemWidth c.kind
    let mut b := c.bytes
    if start > 0 then
      let nBytes := newLen * w
      let srcOff := start * w
      for k in [0:nBytes] do
        b := b.set! k b[srcOff + k]!
    let c1 := { c with len := newLen, bytes := b }
    return { h0 with containers := h0.containers.set! cid c1 }
  else
    let mut vals : Array Value := Array.emptyWithCapacity newLen
    for k in [start:stop] do
      vals := vals.push c.vals[k]!
    let c1 := { c with len := newLen, vals := vals }
    return { h0 with containers := h0.containers.set! cid c1 }

private def vecCopyRangeNew (h : Heap) (cid start stop : Nat) : HeapVal := Id.run do
  let c := h.containers[cid]!
  let n := stop - start
  if ContainerKind.isPrimVec c.kind then
    let w := ContainerKind.elemWidth c.kind
    let slice := c.bytes.extract (start * w) (stop * w)
    let r := h.allocContainer ⟨c.kind, 0, n, #[], slice⟩
    return ⟨r.heap, Value.mkContainer r.idx⟩
  else
    let mut hCur := h
    let mut vals : Array Value := Array.emptyWithCapacity n
    for k in [start:stop] do
      let elem := hCur.containers[cid]!.vals[k]!
      let rc := hCur.deepCopy elem
      hCur := rc.heap
      vals := vals.push rc.val
    let r := hCur.allocContainer ⟨ContainerKind.vec, 0, n, vals, ByteArray.empty⟩
    return ⟨r.heap, Value.mkContainer r.idx⟩

private def vecReplaceRangeInPlace (h : Heap) (cid start stop otherCid : Nat) : HeapVal := Id.run do
  let c := h.containers[cid]!
  let other := h.containers[otherCid]!
  let remLen := stop - start
  let newLen := c.len - remLen + other.len
  if ContainerKind.isPrimVec c.kind then
    let w := ContainerKind.elemWidth c.kind
    let remBytes := c.bytes.extract (start * w) (stop * w)
    let newBytes :=
      (c.bytes.extract 0 (start * w)) ++
      (other.bytes.extract 0 (other.len * w)) ++
      (c.bytes.extract (stop * w) (c.len * w))
    let h1 := { h with containers := h.containers.set! cid ⟨c.kind, 0, newLen, #[], newBytes⟩ }
    let r := h1.allocContainer ⟨c.kind, 0, remLen, #[], remBytes⟩
    return ⟨r.heap, Value.mkContainer r.idx⟩
  else
    let mut remVals : Array Value := Array.emptyWithCapacity remLen
    for k in [start:stop] do
      remVals := remVals.push c.vals[k]!
    let mut newVals : Array Value := Array.emptyWithCapacity newLen
    for k in [0:start] do
      newVals := newVals.push c.vals[k]!
    for k in [0:other.len] do
      newVals := newVals.push other.vals[k]!
    for k in [stop:c.len] do
      newVals := newVals.push c.vals[k]!
    let h1 := { h with containers := h.containers.set! cid ⟨ContainerKind.vec, 0, newLen, newVals, ByteArray.empty⟩ }
    let r := h1.allocContainer ⟨ContainerKind.vec, 0, remLen, remVals, ByteArray.empty⟩
    return ⟨r.heap, Value.mkContainer r.idx⟩

private def nativeVectorWithKind (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (emptyKind : UInt8) (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "empty" then
    let g1 := g0.charge (stdlibParam env "vector_empty_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let r := h.allocEmptyVec emptyKind
      .ok g1.used #[r.val] r.heap env
  else if fnName == "length" then
    let g1 := g0.charge (stdlibParam env "vector_length_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match refContainerId h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some cid => .ok g1.used #[Value.mkU64 h.containers[cid]!.len.toUInt64] h env
  else if fnName == "borrow" || fnName == "borrow_mut" then
    let g1 := g0.charge (stdlibParam env "vector_borrow_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match refContainerId h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some cid =>
        let c := h.containers[cid]!
        let idx := args[1]!.a
        if idx >= c.len.toUInt64 then .abort g1.used VEC_INDEX_OUT_OF_BOUNDS h env
        else
          let rv :=
            if ContainerKind.isPrimVec c.kind then Value.mkRefPrimElem cid.toUInt64 idx
            else Value.mkRefField cid.toUInt64 idx
          .ok g1.used #[rv] h env
  else if fnName == "push_back" then
    let g1 := g0.charge (stdlibParam env "vector_push_back_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let leg := stdlibParam env "vector_push_back_legacy_per_abstract_memory_unit_cost"
      let g2 :=
        if leg != 0 then
          let szCfg : SizeCfg := ⟨false, false, env.executionVersion >= 4⟩
          let sz := abstractMemorySize h args[1]! szCfg
          g1.charge (u64MulSat leg (u64Max sz 1))
        else g1
      if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match refContainerId h args[0]! with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some cid =>
          if h.containers[cid]!.len.toUInt64 >= env.vectorLenMax then
            .vmErr StatusCode.VECTOR_OPERATION_ERROR true VEC_SIZE_LIMIT_REACHED h env
          else
            let env1 := env.noteWriteContainer cid
            let h1 := h.vecPushBack cid args[1]!
            .ok g2.used #[] h1 env1
  else if fnName == "pop_back" then
    let g1 := g0.charge (stdlibParam env "vector_pop_back_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match refContainerId h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some cid =>
        if h.containers[cid]!.len == 0 then .abort g1.used VEC_POP_EMPTY h env
        else
          let env1 := env.noteWriteContainer cid
          let rp := h.vecPopBack cid
          .ok g1.used #[rp.val] rp.heap env1
  else if fnName == "destroy_empty" then
    let g1 := g0.charge (stdlibParam env "vector_destroy_empty_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match refContainerId h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some cid =>
        if h.containers[cid]!.len != 0 then .abort g1.used VEC_UNPACK_PARITY_MISMATCH h env
        else .ok g1.used #[] h env
  else if fnName == "swap" then
    let g1 := g0.charge (stdlibParam env "vector_swap_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match refContainerId h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some cid =>
        let len := h.containers[cid]!.len.toUInt64
        let i := args[1]!.a
        let j := args[2]!.a
        if i >= len || j >= len then .abort g1.used VEC_INDEX_OUT_OF_BOUNDS h env
        else
          let env1 := env.noteWriteContainer cid
          let h1 := h.vecSwap cid i.toNat j.toNat
          .ok g1.used #[] h1 env1
  else if fnName == "reverse" then
    let g1 := g0.charge (stdlibParam env "vector_reverse_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match refContainerId h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some cid =>
        let len := h.containers[cid]!.len.toUInt64
        let g2 := g1.charge (u64MulSat (stdlibParam env "vector_reverse_per_elem_cost") len)
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let env1 := env.noteWriteContainer cid
          let h1 := h.vecReverse cid
          .ok g2.used #[] h1 env1
  else if fnName == "keep_range" then
    let g1 := g0.charge (stdlibParam env "vector_keep_range_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match refContainerId h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some cid =>
        let len := h.containers[cid]!.len.toUInt64
        let start := args[1]!.a
        let stop := args[2]!.a
        let valid := start <= stop && stop <= len
        let dropped := if valid then len - (stop - start) else 0
        let moved := if valid && start != 0 then stop - start else 0
        let g2 := g1.charge (u64MulSat (stdlibParam env "vector_keep_range_per_dropped_elem_cost") dropped)
        let g3 := g2.charge (u64MulSat (stdlibParam env "vector_keep_range_per_moved_elem_cost") moved)
        if !g3.ok then .abort budget NFE_OUT_OF_GAS h env
        else if !valid then .abort g3.used VEC_INDEX_OUT_OF_BOUNDS h env
        else
          let env1 := env.noteWriteContainer cid
          let h1 := vecKeepRangeInPlace h cid start.toNat stop.toNat
          .ok g3.used #[] h1 env1
  else if fnName == "copy_range" then
    let g1 := g0.charge (stdlibParam env "vector_copy_range_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match refContainerId h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some cid =>
        let c := h.containers[cid]!
        let len := c.len.toUInt64
        let i := args[1]!.a
        let j := args[2]!.a
        let valid := i <= j && j <= len
        let g2 :=
          if !valid then g1
          else
            match paramOpt env "vector_copy_range_per_abstract_memory_unit_cost" with
            | some perUnit =>
              let sz : UInt64 :=
                if ContainerKind.isPrimVec c.kind then
                  u64AddSat Move.Gas.STRUCT_SIZE (u64MulSat (j - i) (ContainerKind.elemWidth c.kind).toUInt64)
                else Id.run do
                  let mut acc : UInt64 := Move.Gas.STRUCT_SIZE
                  for k in [i.toNat:j.toNat] do
                    acc := u64AddSat acc (abstractMemorySize h c.vals[k]! ⟨false, true, true⟩)
                  return acc
              g1.charge (u64MulSat perUnit sz)
            | none => g1
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else if !valid then .abort g2.used VEC_INDEX_OUT_OF_BOUNDS h env
        else
          let r := vecCopyRangeNew h cid i.toNat j.toNat
          .ok g2.used #[r.val] r.heap env
  else if fnName == "replace_range" then
    let g1 := g0.charge (stdlibParam env "vector_replace_range_base_cost")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match refContainerId h args[0]!, refContainerId h args[3]! with
      | some cid, some otherCid =>
        let len := h.containers[cid]!.len.toUInt64
        let nIn := h.containers[otherCid]!.len.toUInt64
        let i := args[1]!.a
        let j := args[2]!.a
        let valid := i <= j && j <= len
        let count := if valid then u64AddSat nIn (if nIn == j - i then 0 else len - j) else 0
        let g2 := g1.charge (u64MulSat (stdlibParam env "vector_replace_range_per_elem_cost") count)
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else if !valid then .abort g2.used VEC_INDEX_OUT_OF_BOUNDS h env
        else
          let newLen := len - (j - i) + nIn
          if newLen > env.vectorLenMax then .abort g2.used VEC_SIZE_LIMIT_REACHED h env
          else
            let env1 := env.noteWriteContainer cid
            let r := vecReplaceRangeInPlace h cid i.toNat j.toNat otherCid
            .ok g2.used #[r.val] r.heap env1
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 1) "vector" fnName

-- ============================================================================
-- 0x2::address, 0x2::hash, 0x2::hmac, 0x2::tx_context, 0x2::types, 0x2::protocol_config
-- ============================================================================

private def nativeAddress (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "from_bytes" then
    let g1 := g0.charge (param env "address_from_bytes_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some b =>
        if b.size != 32 then .abort g1.used 0 h env
        else
          let r := h.allocAddress b
          .ok g1.used #[r.val] r.heap env
  else if fnName == "to_u256" then
    let g1 := g0.charge (param env "address_to_u256_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readAddrVal h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some a =>
        let le := reverse32 a
        let r := h.allocU256 (Fast.le64 le 0) (Fast.le64 le 8) (Fast.le64 le 16) (Fast.le64 le 24)
        .ok g1.used #[r.val] r.heap env
  else if fnName == "from_u256" then
    let g1 := g0.charge (param env "address_from_u256_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readU256Le h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some u =>
        let r := h.allocAddress (reverse32 u)
        .ok g1.used #[r.val] r.heap env
  else
    .unimplemented (mkShortAddr 2) "address" fnName

private def nativeSuiHash (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "blake2b256" then
    let g1 := g0.charge (param env "hash_blake2b256_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some m =>
        let c := msgCost (param env "hash_blake2b256_data_cost_per_byte")
                         (param env "hash_blake2b256_data_cost_per_block") m.size 128
        let g2 := g1.charge c
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let r := h.allocBytesVec (Blake2b.hash256 m)
          .ok g2.used #[r.val] r.heap env
  else if fnName == "keccak256" then
    let g1 := g0.charge (param env "hash_keccak256_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some m =>
        let c := msgCost (param env "hash_keccak256_data_cost_per_byte")
                         (param env "hash_keccak256_data_cost_per_block") m.size 136
        let g2 := g1.charge c
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let r := h.allocBytesVec (Keccak.hash m)
          .ok g2.used #[r.val] r.heap env
  else
    .unimplemented (mkShortAddr 2) "hash" fnName

private def nativeHmac (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "hmac_sha3_256" then .unimplemented (mkShortAddr 2) "hmac" fnName
  else
    let g0 := NativeGas.init budget
    let g1 := g0.charge (param env "hmac_hmac_sha3_256_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]!, readByteVec h args[1]! with
      | some key, some msg =>
        let n := msg.size + key.size
        let blks : UInt64 := ((n + 2 * 136 - 2) / 136).toUInt64
        let c := u64AddSat (u64MulSat (param env "hmac_hmac_sha3_256_input_cost_per_byte") n.toUInt64)
                           (u64MulSat (param env "hmac_hmac_sha3_256_input_cost_per_block") blks)
        let g2 := g1.charge c
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let r := h.allocBytesVec (NativeCrypto.hmacSha3_256 key msg)
          .ok g2.used #[r.val] r.heap env
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env

private def nativeTxContext (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "derive_id" then
    let g1 := g0.charge (param env "tx_context_derive_id_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some d =>
        if d.size != 32 then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        else
          let id := deriveIdBytes d args[1]!.a
          let (rt1, errOpt) := env.rt.newId env.protocolVersion id
          match errOpt with
          | some e => rtErrRes e h { env with rt := rt1 }
          | none =>
            let r := h.allocAddress id
            .ok g1.used #[r.val] r.heap { env with rt := rt1 }
  else if fnName == "fresh_id" then
    let g1 := g0.charge (param env "tx_context_fresh_id_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let id := deriveIdBytes env.txDigest env.txIdsCreated
      let env1 := { env with txIdsCreated := env.txIdsCreated + 1 }
      let (rt1, errOpt) := env1.rt.newId env.protocolVersion id
      match errOpt with
      | some e => rtErrRes e h { env1 with rt := rt1 }
      | none =>
        let r := h.allocAddress id
        .ok g1.used #[r.val] r.heap { env1 with rt := rt1 }
  else if fnName == "last_created_id" then
    let g1 := g0.charge (param env "tx_context_derive_id_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else if env.txIdsCreated == 0 then .abort g1.used 1 h env
    else
      let id := deriveIdBytes env.txDigest (env.txIdsCreated - 1)
      let (rt1, errOpt) := env.rt.newId env.protocolVersion id
      match errOpt with
      | some e => rtErrRes e h { env with rt := rt1 }
      | none =>
        let r := h.allocAddress id
        .ok g1.used #[r.val] r.heap { env with rt := rt1 }
  else if fnName == "native_sender" then
    let g1 := g0.charge (param env "tx_context_sender_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let r := h.allocAddress env.txSender
      .ok g1.used #[r.val] r.heap env
  else if fnName == "native_epoch" then
    let g1 := g0.charge (param env "tx_context_epoch_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else .ok g1.used #[Value.mkU64 env.txEpoch] h env
  else if fnName == "native_epoch_timestamp_ms" then
    let g1 := g0.charge (param env "tx_context_epoch_timestamp_ms_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else .ok g1.used #[Value.mkU64 env.txEpochTimestampMs] h env
  else if fnName == "native_sponsor" then
    let g1 := g0.charge (param env "tx_context_sponsor_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match env.txSponsor with
      | some s =>
        let r := h.allocContainer ⟨ContainerKind.vecAddress, 0, 1, #[], s⟩
        .ok g1.used #[Value.mkContainer r.idx] r.heap env
      | none =>
        let r := h.allocEmptyVec ContainerKind.vecAddress
        .ok g1.used #[r.val] r.heap env
  else if fnName == "native_rgp" then
    let base := match paramOpt env "tx_context_rgp_cost_base" with | some v => v | none => 10
    let g1 := g0.charge base
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else .ok g1.used #[Value.mkU64 env.txRgp] h env
  else if fnName == "native_gas_price" then
    let g1 := g0.charge (param env "tx_context_gas_price_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else .ok g1.used #[Value.mkU64 env.txGasPrice] h env
  else if fnName == "native_gas_budget" then
    let g1 := g0.charge (param env "tx_context_gas_budget_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else .ok g1.used #[Value.mkU64 env.txGasBudget] h env
  else if fnName == "native_ids_created" then
    let g1 := g0.charge (param env "tx_context_ids_created_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else .ok g1.used #[Value.mkU64 env.txIdsCreated] h env
  else
    .unimplemented (mkShortAddr 2) "tx_context" fnName

private def asciiUpperByte (c : UInt8) : UInt8 :=
  if c >= 97 && c <= 122 then c - 32 else c

private def nativeTypes (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (tyArgs : Array TyArgInfo) : NativeResult :=
  if fnName != "is_one_time_witness" then .unimplemented (mkShortAddr 2) "types" fnName
  else
    let g0 := NativeGas.init budget
    let g1 := g0.charge (param env "types_is_one_time_witness_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let ty := tyArgs[0]!
      let g2 := g1.charge (u64MulSat (param env "types_is_one_time_witness_type_cost_per_byte") ty.typeSize)
      if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        let g3 := g2.charge (u64MulSat (param env "types_is_one_time_witness_type_tag_cost_per_byte") ty.tagAbstractSize)
        if !g3.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let g4 := chargeLayout env g3 ty
          if !g4.ok then .abort budget NFE_OUT_OF_GAS h env
          else if !ty.hasLayout || !ty.isStruct || ty.layout.size < 2 then
            .ok g4.used #[Value.mkBool false] h env
          else
            let oneBool := ty.layout[0]!.tag == LTag.struct_ && ty.layout[0]!.arity == 1 &&
                           ty.layout[1]!.tag == LTag.bool
            if !oneBool then .ok g4.used #[Value.mkBool false] h env
            else
              match parseStructTagHeader ty.tagBcs with
              | none => .ok g4.used #[Value.mkBool false] h env
              | some hdr =>
                let nameOk := Id.run do
                  if hdr.structName.size != hdr.modName.size then return false
                  for i in [0:hdr.modName.size] do
                    if hdr.structName[i]! != asciiUpperByte hdr.modName[i]! then return false
                  return true
                let paramsOk := !env.hardenedOtwCheck || hdr.arity == 0
                .ok g4.used #[Value.mkBool (nameOk && paramsOk)] h env

private def nativeProtocolConfig (fnName : String) (env : NativeEnv) (_budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "is_feature_enabled" then .unimplemented (mkShortAddr 2) "protocol_config" fnName
  else
    match readByteVec h args[0]! with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some nameBytes =>
      let on :=
        if Bcs.utf8Valid nameBytes 0 nameBytes.size then
          match Sui.Protocol.lookupFeature env.protocolVersion (String.fromUTF8! nameBytes) with
          | some b => b
          | none => false
        else false
      .ok 0 #[Value.mkBool on] h env

-- ============================================================================
-- 0x2::object & 0x2::clock
-- ============================================================================

private def nativeObject (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "borrow_uid" then
    let g1 := g0.charge (param env "object_borrow_uid_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match refContainerId h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some cid => .ok g1.used #[Value.mkRefField cid.toUInt64 0] h env
  else if fnName == "delete_impl" then
    let g1 := g0.charge (param env "object_delete_impl_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readAddrVal h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some id =>
        let (rt1, errOpt) := env.rt.deleteId env.protocolVersion id
        match errOpt with
        | some e => rtErrRes e h { env with rt := rt1 }
        | none => .ok g1.used #[] h { env with rt := rt1 }
  else if fnName == "record_new_uid" then
    let g1 := g0.charge (param env "object_record_new_uid_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readAddrVal h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some id =>
        let (rt1, errOpt) := env.rt.newId env.protocolVersion id
        match errOpt with
        | some e => rtErrRes e h { env with rt := rt1 }
        | none => .ok g1.used #[] h { env with rt := rt1 }
  else if fnName == "record_new_uid_from_hash" then
    match paramOpt env "object_record_new_uid_from_hash_cost_base" with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some base =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readAddrVal h args[0]!, readAddrVal h args[1]! with
        | some parent, some id =>
          let (rt1, errOpt) := env.rt.newIdFromHash env.protocolVersion parent id
          match errOpt with
          | some e => rtErrRes e h { env with rt := rt1 }
          | none => .ok g1.used #[] h { env with rt := rt1 }
        | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "is_shared_input_impl" then
    match paramOpt env "object_is_shared_input_cost_base" with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some base =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readAddrVal h args[0]! with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some id =>
          let isShared := match env.rt.inputOwner id with
            | some (Owner.shared _) => true
            | _ => false
          .ok g1.used #[Value.mkBool isShared] h env
  else
    .unimplemented (mkShortAddr 2) "object" fnName

private def nativeClock (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap) : NativeResult :=
  if fnName != "native_borrow" then .unimplemented (mkShortAddr 2) "clock" fnName
  else
    let g0 := NativeGas.init budget
    match paramOpt env "clock_borrow_cost_base" with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some base =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        let r := env.rt.borrowClock h
        match r.err with
        | some e => rtErrRes e r.heap { env with rt := r.rt }
        | none => .ok g1.used #[Value.mkRefRoot r.rootIdx.toUInt64] r.heap { env with rt := r.rt }

-- ============================================================================
-- 0x2::transfer
-- ============================================================================

private def E_SHARED_NON_NEW_OBJECT : UInt64 := 0
private def E_BCS_SERIALIZATION_FAILURE_T : UInt64 := 1
private def E_RECEIVING_OBJECT_TYPE_MISMATCH : UInt64 := 2
private def E_UNABLE_TO_RECEIVE_OBJECT : UInt64 := 3
private def E_NOT_SUPPORTED_T : UInt64 := 5

private def doTransferHelper (env : NativeEnv) (h : Heap) (owner : Owner) (ty : TyArgInfo)
    (obj : Value) : DoTransferRes :=
  if !ty.isStruct || ty.layout.size == 0 then
    ⟨env.rt, .ownerChanged, some RtError.invariant⟩
  else
    match valueObjectId h obj with
    | none => ⟨env.rt, .ownerChanged, some RtError.invariant⟩
    | some id =>
      match layoutSerialize h ty.layout obj with
      | none => ⟨env.rt, .ownerChanged, some RtError.invariant⟩
      | some bcs => env.rt.transfer env.protocolVersion owner id ty.tagBcs bcs false

private def nativeTransfer (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (tyArgs : Array TyArgInfo) (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "transfer_impl" then
    let g1 := g0.charge (param env "transfer_transfer_internal_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readAddrVal h args[1]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some recip =>
        let r := doTransferHelper env h (Owner.address recip) tyArgs[0]! args[0]!
        match r.err with
        | some e => rtErrRes e h { env with rt := r.rt }
        | none => .ok g1.used #[] h { env with rt := r.rt }
  else if fnName == "party_transfer_impl" then
    if !(flag env "enable_party_transfer") then .abort g0.used E_NOT_SUPPORTED_T h env
    else
      match paramOpt env "transfer_party_transfer_internal_cost_base" with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some base =>
        let g1 := g0.charge base
        if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let defPerm := args[1]!.a
          match refContainerId h args[2]!, refContainerId h args[3]! with
          | some addrCid, some permCid =>
            let ac := h.containers[addrCid]!
            let pc := h.containers[permCid]!
            if pc.len != 1 || ac.len != 1 || defPerm != 0 then
              .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
            else
              let perm0 : UInt64 :=
                if pc.kind == ContainerKind.vecU64 then Fast.le64 pc.bytes 0
                else if pc.kind == ContainerKind.vec then pc.vals[0]!.a
                else 0
              if perm0 != 15 then
                .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
              else
                let addr0 : ByteArray :=
                  if ac.kind == ContainerKind.vecAddress then ac.bytes.extract 0 32
                  else h.readBox32 ac.vals[0]!.a
                let r := doTransferHelper env h (Owner.consensus 0 addr0) tyArgs[0]! args[0]!
                match r.err with
                | some e => rtErrRes e h { env with rt := r.rt }
                | none => .ok g1.used #[] h { env with rt := r.rt }
          | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "freeze_object_impl" then
    let g1 := g0.charge (param env "transfer_freeze_object_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let r := doTransferHelper env h Owner.immutable tyArgs[0]! args[0]!
      match r.err with
      | some e => rtErrRes e h { env with rt := r.rt }
      | none => .ok g1.used #[] h { env with rt := r.rt }
  else if fnName == "share_object_impl" then
    let g1 := g0.charge (param env "transfer_share_object_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let r := doTransferHelper env h (Owner.shared 0) tyArgs[0]! args[0]!
      match r.err with
      | some e => rtErrRes e h { env with rt := r.rt }
      | none =>
        match r.result with
        | .ownerChanged => .abort g1.used E_SHARED_NON_NEW_OBJECT h { env with rt := r.rt }
        | _ => .ok g1.used #[] h { env with rt := r.rt }
  else if fnName == "receive_impl" then
    let g1 := g0.charge (param env "transfer_receive_object_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let ty := tyArgs[0]!
      let g2 := g1.charge (u64MulSat (param env "transfer_receive_object_type_cost_per_byte") ty.typeSize)
      if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readAddrVal h args[0]!, idStructAddress h args[1]! with
        | some parent, some childId =>
          let version := args[2]!.a
          if !ty.isStruct then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
          else
            let g2a := chargeLayout env g2 ty
            if !g2a.ok then .abort budget NFE_OUT_OF_GAS h env
            else if !ty.hasLayout then .abort g2a.used E_BCS_SERIALIZATION_FAILURE_T h env
            else
              let g2b := chargeLayout env g2a ty
              if !g2b.ok then .abort budget NFE_OUT_OF_GAS h env
              else if !ty.hasAnnotated then .abort g2b.used E_BCS_SERIALIZATION_FAILURE_T h env
              else
                let rr := env.rt.receiveObject h env.protocolVersion parent childId version ty.layout ty.layout ty.tagBcs
                match rr.kind with
                | .err => rtErrRes rr.err rr.heap { env with rt := rr.rt }
                | .none => .abort g2b.used E_UNABLE_TO_RECEIVE_OBJECT rr.heap { env with rt := rr.rt }
                | .mismatched => .abort g2b.used E_RECEIVING_OBJECT_TYPE_MISMATCH rr.heap { env with rt := rr.rt }
                | .loaded =>
                  let sz := modernAbstractSize rr.heap rr.val
                  let g3 := g2b.charge (u64MulSat (param env "transfer_receive_object_cost_per_byte") sz)
                  if !g3.ok then .abort budget NFE_OUT_OF_GAS rr.heap { env with rt := rr.rt }
                  else .ok g3.used #[rr.val] rr.heap { env with rt := rr.rt }
        | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "transfer" fnName

-- ============================================================================
-- 0x2::event
-- ============================================================================

private def emitImpl (env : NativeEnv) (budget : UInt64) (h : Heap) (ty : TyArgInfo) (ev : Value)
    (hasStream : Bool) (accId streamId headTagBcs : ByteArray) : NativeResult :=
  let g0 := NativeGas.init budget
  let g1 := g0.charge (param env "event_emit_cost_base")
  if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
  else if ty.layout.size == 0 then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    let valSize := objectRuntimeValueSize env.protocolVersion env.executionVersion h ev
    let g2 := g1.charge (u64MulSat (param env "event_emit_value_size_derivation_cost_per_byte") valSize)
    if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
    else if !ty.isStruct then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    else
      let tagSize := ty.structAbstractSize
      let g3 := g2.charge (u64MulSat (param env "event_emit_tag_size_derivation_cost_per_byte") tagSize)
      if !g3.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        let (g4, authOk) :=
          if !hasStream then (g3, true)
          else
            match paramOpt env "event_emit_auth_stream_cost" with
            | none => (g3, false)
            | some ac => (g3.charge ac, true)
        if !authOk then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        else if !g4.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let lim := Sui.Protocol.execLimits env.protocolVersion
          let evSize := u64AddSat tagSize valSize
          if evSize > lim.maxEventEmitSize then
            .vmErr STATUS_MEMORY_LIMIT_EXCEEDED true Mem.EVENT_SIZE h env
          else
            let totalCheck := match lim.maxEventEmitSizeTotal with
              | some tmax =>
                let tot := u64AddSat env.rt.totalEventsSize evSize
                if tot > tmax then (false, tot) else (true, tot)
              | none => (true, env.rt.totalEventsSize)
            if !totalCheck.1 then
              .vmErr STATUS_MEMORY_LIMIT_EXCEEDED true Mem.TOTAL_EVENT_SIZE h env
            else
              let rt0 := { env.rt with totalEventsSize := totalCheck.2 }
              let g5 := g4.charge (u64MulSat (param env "event_emit_output_cost_per_byte") evSize)
              if !g5.ok then .abort budget NFE_OUT_OF_GAS h { env with rt := rt0 }
              else
                match layoutSerialize h ty.layout ev with
                | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h { env with rt := rt0 }
                | some bcs =>
                  let (rt1, err1) := rt0.emitEvent env.protocolVersion ty.tagBcs bcs
                  match err1 with
                  | some e => rtErrRes e h { env with rt := rt1 }
                  | none =>
                    if !hasStream then .ok g5.used #[] h { env with rt := rt1 }
                    else if rt1.totalEventsEmitted == 0 then
                      .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h { env with rt := rt1 }
                    else
                      let idx := rt1.totalEventsEmitted - 1
                      let (rt2, err2) := rt1.emitAccumulatorEvent env.protocolVersion accId 0 streamId headTagBcs true idx
                      match err2 with
                      | some e => rtErrRes e h { env with rt := rt2 }
                      | none => .ok g5.used #[] h { env with rt := rt2 }

private def nativeEvent (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (tyArgs : Array TyArgInfo) (args : Array Value) : NativeResult :=
  if fnName == "emit" then
    emitImpl env budget h tyArgs[0]! args[0]! false ByteArray.empty ByteArray.empty ByteArray.empty
  else if fnName == "emit_authenticated_impl" then
    if !(flag env "enable_authenticated_event_streams") then .abort 0 0 h env
    else
      match readAddrVal h args[0]!, readAddrVal h args[1]! with
      | some accId, some streamId =>
        emitImpl env budget h tyArgs[1]! args[2]! true accId streamId tyArgs[0]!.tagBcs
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "event" fnName

-- ============================================================================
-- 0x2::dynamic_field
-- ============================================================================

private def E_KEY_DOES_NOT_EXIST : UInt64 := 1
private def E_FIELD_TYPE_MISMATCH : UInt64 := 2
private def E_DF_BCS_SERIALIZATION_FAILURE : UInt64 := 3
private def PRE_EXISTING_ABSTRACT_SIZE : UInt64 := 2
private def BORROW_ABSTRACT_SIZE : UInt64 := 8
private def REFERENCE_SIZE : UInt64 := 8
private def LEGACY_REFERENCE_SIZE : UInt64 := 8

private def chargeCacheOrLoad (env : NativeEnv) (g : NativeGas) (info : CacheInfo) : NativeGas :=
  match info with
  | .cachedObject => g
  | .cachedValue => g
  | .loaded lenOpt =>
    if !(flag env "object_runtime_charge_cache_load_gas") then g
    else
      let n := match lenOpt with | some v => v | none => 0
      g.charge (u64Max n 1)

private def nativeDynamicField (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (tyArgs : Array TyArgInfo) (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "hash_type_and_key" then
    let g1 := g0.charge (param env "dynamic_field_hash_type_and_key_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let ty := tyArgs[0]!
      if ty.layout.size == 0 then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      else
        match readAddrVal h args[0]! with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some parent =>
          let k := args[1]!
          let vsize := objectRuntimeValueSize env.protocolVersion env.executionVersion h k
          let c1 := u64AddSat
            (u64MulSat (param env "dynamic_field_hash_type_and_key_type_cost_per_byte") ty.typeSize)
            (u64MulSat (param env "dynamic_field_hash_type_and_key_value_cost_per_byte") vsize)
          let g2 := g1.charge c1
          if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
          else
            let g3 := g2.charge (u64MulSat (param env "dynamic_field_hash_type_and_key_type_tag_cost_per_byte") ty.tagAbstractSize)
            if !g3.ok then .abort budget NFE_OUT_OF_GAS h env
            else
              let g4 := chargeLayout env g3 ty
              if !g4.ok then .abort budget NFE_OUT_OF_GAS h env
              else if !ty.hasLayout then .abort g4.used E_DF_BCS_SERIALIZATION_FAILURE h env
              else
                match layoutSerialize h ty.layout k with
                | none => .abort g4.used E_DF_BCS_SERIALIZATION_FAILURE h env
                | some kb =>
                  let buf := Fast.push64 (((ByteArray.emptyWithCapacity (41 + kb.size + ty.tagBcs.size)).push 0xf0) ++ parent) kb.size.toUInt64
                  let id := Blake2b.hash256 (buf ++ kb ++ ty.tagBcs)
                  let r := h.allocAddress id
                  .ok g4.used #[r.val] r.heap env
  else if fnName == "add_child_object" then
    let g1 := g0.charge (param env "dynamic_field_add_child_object_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let ty := tyArgs[0]!
      let child := args[1]!
      let addSize :=
        if useLegacyObjectSizes env.protocolVersion env.executionVersion then
          if ty.layout.size == 0 then 0 else legacyValueSize h child
        else PRE_EXISTING_ABSTRACT_SIZE
      if useLegacyObjectSizes env.protocolVersion env.executionVersion && ty.layout.size == 0 then
        .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      else
        let g2 := g1.charge (u64MulSat (param env "dynamic_field_add_child_object_value_cost_per_byte") addSize)
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          match readAddrVal h args[0]!, valueObjectId h child with
          | some parent, some childId =>
            let g3 := g2.charge (u64MulSat (param env "dynamic_field_add_child_object_type_cost_per_byte") ty.typeSize)
            if !g3.ok then .abort budget NFE_OUT_OF_GAS h env
            else if !ty.isStruct then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
            else
              let g4 := g3.charge (u64MulSat (param env "dynamic_field_add_child_object_struct_tag_cost_per_byte") ty.structAbstractSize)
              if !g4.ok then .abort budget NFE_OUT_OF_GAS h env
              else
                let g5 := chargeLayout env g4 ty
                if !g5.ok then .abort budget NFE_OUT_OF_GAS h env
                else
                  let (rt1, h1, errOpt) := env.rt.addChild h env.protocolVersion parent childId ty.tagBcs ty.layout child
                  match errOpt with
                  | some e => rtErrRes e h1 { env with rt := rt1 }
                  | none => .ok g5.used #[] h1 { env with rt := rt1 }
          | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "borrow_child_object" || fnName == "borrow_child_object_mut" then
    let isMut := fnName == "borrow_child_object_mut"
    let g1 := g0.charge (param env "dynamic_field_borrow_child_object_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match uidAddress h args[0]!, readAddrVal h args[1]! with
      | some parent, some childId =>
        let ty := tyArgs[0]!
        let g2 := g1.charge (u64MulSat (param env "dynamic_field_borrow_child_object_type_cost_per_byte") ty.typeSize)
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else if !ty.isStruct then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        else
          let g2a := chargeLayout env g2 ty
          if !g2a.ok then .abort budget NFE_OUT_OF_GAS h env
          else if !ty.hasLayout then .abort g2a.used E_DF_BCS_SERIALIZATION_FAILURE h env
          else
            let g2b := chargeLayout env g2a ty
            if !g2b.ok then .abort budget NFE_OUT_OF_GAS h env
            else if !ty.hasAnnotated then .abort g2b.used E_DF_BCS_SERIALIZATION_FAILURE h env
            else
              let fr := env.rt.getOrFetch h env.protocolVersion parent childId ty.tagBcs ty.layout ty.layout
              match fr.kind with
              | .err => rtErrRes fr.err fr.heap { env with rt := fr.rt }
              | .mismatched => .abort g2b.used E_FIELD_TYPE_MISMATCH fr.heap { env with rt := fr.rt }
              | .loaded =>
                let co := fr.rt.storeEntries[fr.childIdx]!
                if !co.exists_ then .abort g2b.used E_KEY_DOES_NOT_EXIST fr.heap { env with rt := fr.rt }
                else
                  let g3 := chargeCacheOrLoad env g2b fr.info
                  if !g3.ok then .abort budget NFE_OUT_OF_GAS fr.heap { env with rt := fr.rt }
                  else
                    let sz :=
                      if useLegacyObjectSizes env.protocolVersion env.executionVersion then LEGACY_REFERENCE_SIZE
                      else
                        match fr.info with
                        | .cachedValue => BORROW_ABSTRACT_SIZE
                        | .cachedObject => u64AddSat REFERENCE_SIZE (modernAbstractSize fr.heap fr.heap.roots[co.rootIdx]!)
                        | .loaded _ => u64AddSat REFERENCE_SIZE (modernAbstractSize fr.heap fr.heap.roots[co.rootIdx]!)
                    let g4 := g3.charge (u64MulSat (param env "dynamic_field_borrow_child_object_child_ref_cost_per_byte") sz)
                    if !g4.ok then .abort budget NFE_OUT_OF_GAS fr.heap { env with rt := fr.rt }
                    else
                      let rt2 :=
                        if isMut && legacyDirty env.protocolVersion then
                          fr.rt.watchRoot fr.heap co.rootIdx
                        else fr.rt
                      .ok g4.used #[Value.mkRefRoot co.rootIdx.toUInt64] fr.heap { env with rt := rt2 }
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "remove_child_object" then
    let g1 := g0.charge (param env "dynamic_field_remove_child_object_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readAddrVal h args[0]!, readAddrVal h args[1]! with
      | some parent, some childId =>
        let ty := tyArgs[0]!
        let g2 := g1.charge (u64MulSat (param env "dynamic_field_remove_child_object_type_cost_per_byte") ty.typeSize)
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else if !ty.isStruct then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        else
          let g2a := chargeLayout env g2 ty
          if !g2a.ok then .abort budget NFE_OUT_OF_GAS h env
          else if !ty.hasLayout then .abort g2a.used E_DF_BCS_SERIALIZATION_FAILURE h env
          else
            let g2b := chargeLayout env g2a ty
            if !g2b.ok then .abort budget NFE_OUT_OF_GAS h env
            else if !ty.hasAnnotated then .abort g2b.used E_DF_BCS_SERIALIZATION_FAILURE h env
            else
              let fr := env.rt.getOrFetch h env.protocolVersion parent childId ty.tagBcs ty.layout ty.layout
              match fr.kind with
              | .err => rtErrRes fr.err fr.heap { env with rt := fr.rt }
              | .mismatched => .abort g2b.used E_FIELD_TYPE_MISMATCH fr.heap { env with rt := fr.rt }
              | .loaded =>
                let co := fr.rt.storeEntries[fr.childIdx]!
                if !co.exists_ then .abort g2b.used E_KEY_DOES_NOT_EXIST fr.heap { env with rt := fr.rt }
                else
                  let v := fr.heap.roots[co.rootIdx]!
                  let rt2 := fr.rt.markChildRemoved fr.childIdx
                  let g3 := chargeCacheOrLoad env g2b fr.info
                  if !g3.ok then .abort budget NFE_OUT_OF_GAS fr.heap { env with rt := rt2 }
                  else
                    let sz :=
                      if useLegacyObjectSizes env.protocolVersion env.executionVersion then legacyValueSize fr.heap v
                      else
                        match fr.info with
                        | .cachedValue => PRE_EXISTING_ABSTRACT_SIZE
                        | .cachedObject => modernAbstractSize fr.heap v
                        | .loaded _ => modernAbstractSize fr.heap v
                    let g4 := g3.charge (u64MulSat (param env "dynamic_field_remove_child_object_child_cost_per_byte") sz)
                    if !g4.ok then .abort budget NFE_OUT_OF_GAS fr.heap { env with rt := rt2 }
                    else .ok g4.used #[v] fr.heap { env with rt := rt2 }
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "has_child_object" then
    let g1 := g0.charge (param env "dynamic_field_has_child_object_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readAddrVal h args[0]!, readAddrVal h args[1]! with
      | some parent, some childId =>
        let r := env.rt.childExists env.protocolVersion parent childId
        match r.err with
        | some e => rtErrRes e h { env with rt := r.rt }
        | none =>
          let g2 := chargeCacheOrLoad env g1 r.info
          if !g2.ok then .abort budget NFE_OUT_OF_GAS h { env with rt := r.rt }
          else .ok g2.used #[Value.mkBool r.exists_] h { env with rt := r.rt }
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "has_child_object_with_ty" then
    let g1 := g0.charge (param env "dynamic_field_has_child_object_with_ty_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readAddrVal h args[0]!, readAddrVal h args[1]! with
      | some parent, some childId =>
        let ty := tyArgs[0]!
        let g2 := g1.charge (u64MulSat (param env "dynamic_field_has_child_object_with_ty_type_cost_per_byte") ty.typeSize)
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else if !ty.isStruct then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        else
          let g3 := g2.charge (u64MulSat (param env "dynamic_field_has_child_object_with_ty_type_tag_cost_per_byte") ty.structAbstractSize)
          if !g3.ok then .abort budget NFE_OUT_OF_GAS h env
          else
            let r := env.rt.childExistsWithType env.protocolVersion parent childId ty.tagBcs
            match r.err with
            | some e => rtErrRes e h { env with rt := r.rt }
            | none =>
              let g4 := chargeCacheOrLoad env g3 r.info
              if !g4.ok then .abort budget NFE_OUT_OF_GAS h { env with rt := r.rt }
              else .ok g4.used #[Value.mkBool r.exists_] h { env with rt := r.rt }
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "dynamic_field" fnName

-- ============================================================================
-- 0x2::accumulator, 0x2::accumulator_settlement, 0x2::funds_accumulator
-- ============================================================================

private def E_ACC_OVERFLOW : UInt64 := 0
private def E_ADDRESS_BALANCE_NOT_ENABLED : UInt64 := 1
private def E_ACCUMULATOR_TYPE_TOO_LARGE : UInt64 := 4
private def E_OBJECT_FUNDS_INSUFFICIENT : UInt64 := 5

private def typeInAccBounds (env : NativeEnv) (ty : TyArgInfo) : Bool :=
  match maxAccumulatorTypeNodes env.protocolVersion with
  | none => true
  | some mx => ty.typeSize <= mx

private def nativeAccumulator (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (tyArgs : Array TyArgInfo) (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "emit_deposit_event" || fnName == "emit_withdraw_event" then
    let action : UInt8 := if fnName == "emit_deposit_event" then 0 else 1
    let g1 := g0.charge (param env "event_emit_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readAddrVal h args[0]!, readAddrVal h args[1]! with
      | some acc, some recip =>
        let amount := args[2]!.a
        let (rt1, errOpt) := env.rt.emitAccumulatorEvent env.protocolVersion acc action recip tyArgs[0]!.tagBcs false amount
        match errOpt with
        | some e => rtErrRes e h { env with rt := rt1 }
        | none => .ok g1.used #[] h { env with rt := rt1 }
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "accumulator" fnName

private def nativeAccSettlement (fnName : String) (env : NativeEnv) (_budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "record_settlement_sui_conservation" then
    .unimplemented (mkShortAddr 2) "accumulator_settlement" fnName
  else
    let rt1 := env.rt.recordSettlement args[0]!.a args[1]!.a
    .ok 0 #[] h { env with rt := rt1 }

private def nativeFundsAccumulator (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (tyArgs : Array TyArgInfo) (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "add_to_accumulator_address" then
    let g1 := g0.charge (param env "event_emit_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let ty := tyArgs[0]!
      if args[2]!.tag != ValueTag.container then
        .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      else
        let c := h.containers[args[2]!.a.toNat]!
        if c.len != 1 || c.vals[0]!.tag != ValueTag.u64 then
          .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        else
          match readAddrVal h args[0]!, readAddrVal h args[1]! with
          | some acc, some recip =>
            if !(flag env "enable_accumulators") then .abort g1.used E_ADDRESS_BALANCE_NOT_ENABLED h env
            else if !(typeInAccBounds env ty) then .abort g1.used E_ACCUMULATOR_TYPE_TOO_LARGE h env
            else
              let (rt1, errOpt) := env.rt.emitAccumulatorEvent env.protocolVersion acc 0 recip ty.tagBcs false c.vals[0]!.a
              match errOpt with
              | some e => rtErrRes e h { env with rt := rt1 }
              | none => .ok g1.used #[] h { env with rt := rt1 }
          | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "withdraw_from_accumulator_address" then
    let g1 := g0.charge (param env "event_emit_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      let ty := tyArgs[0]!
      match readAddrVal h args[0]!, readAddrVal h args[1]!, readU256Le h args[2]! with
      | some acc, some owner, some uBytes =>
        let u := u256FromLeBytes uBytes
        if u.w1 != 0 || u.w2 != 0 || u.w3 != 0 then .abort g1.used E_ACC_OVERFLOW h env
        else if !(typeInAccBounds env ty) then .abort g1.used E_ACCUMULATOR_TYPE_TOO_LARGE h env
        else
          let (rt1, errOpt) := env.rt.emitAccumulatorEvent env.protocolVersion acc 1 owner ty.tagBcs false u.w0
          match errOpt with
          | some e => rtErrRes e h { env with rt := rt1 }
          | none =>
            let r := h.allocStruct #[Value.mkU64 u.w0]
            .ok g1.used #[r.val] r.heap { env with rt := rt1 }
      | _, _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "reserve_object_funds_for_withdrawal" then
    if !(flag env "check_object_funds_withdraw_in_execution") then .ok 0 #[] h env
    else
      match paramOpt env "reserve_object_funds_for_withdrawal_cost_base" with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some base =>
        let g1 := g0.charge base
        if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let ty := tyArgs[0]!
          match readAddrVal h args[0]!, readU256Le h args[1]! with
          | some owner, some uBytes =>
            let limit := u256FromLeBytes uBytes
            let (g2, coldOk) :=
              if env.rt.fundsNeedsStoreRead owner ty.tagBcs limit then
                match paramOpt env "reserve_object_funds_for_withdrawal_cold_read_cost" with
                | none => (g1, false)
                | some cold => (g1.charge cold, true)
              else (g1, true)
            if !coldOk then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
            else if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
            else
              let (rt1, suf) := env.rt.checkFundsSufficiency owner ty.tagBcs limit
              match suf with
              | .sufficient => .ok g2.used #[] h { env with rt := rt1 }
              | .insufficient => .abort g2.used E_OBJECT_FUNDS_INSUFFICIENT h { env with rt := rt1 }
              | .overflow => .abort g2.used E_ACC_OVERFLOW h { env with rt := rt1 }
              | .loadError => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h { env with rt := rt1 }
          | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "funds_accumulator" fnName

-- ============================================================================
-- 0x2::config, 0x2::package, 0x2::scratch
-- ============================================================================

private def nativeConfig (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (tyArgs : Array TyArgInfo) (args : Array Value) : NativeResult :=
  if fnName != "read_setting_impl" then .unimplemented (mkShortAddr 2) "config" fnName
  else
    let g0 := NativeGas.init budget
    match paramOpt env "config_read_setting_impl_cost_base", paramOpt env "config_read_setting_impl_cost_per_byte" with
    | some base, some perByte =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        let fieldTy := tyArgs[0]!
        let valTy := tyArgs[3]!
        if !fieldTy.isStruct then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        else
          let g1a := chargeLayout env g1 fieldTy
          if !g1a.ok then .abort budget NFE_OUT_OF_GAS h env
          else if !fieldTy.hasLayout then .abort g1a.used 2 h env
          else if valTy.layout.size == 0 then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
          else
            match readAddrVal h args[0]!, readAddrVal h args[1]! with
            | some cfgAddr, some name =>
              let curEpoch := args[2]!.a
              let (rt1, h1, fieldOpt) := env.rt.configRead h cfgAddr name fieldTy.layout fieldTy.tagBcs
              let (h2, resVal, invErr) := Id.run do
                let rVec := h1.allocEmptyVec (layoutVecKind valTy.layout[0]!.tag)
                let rNone := rVec.heap.allocStruct #[rVec.val]
                match fieldOpt with
                | none => return (rNone.heap, rNone.val, false)
                | some field =>
                  if field.tag != ValueTag.container then return (rNone.heap, rNone.val, true)
                  let f := rNone.heap.containers[field.a.toNat]!
                  if f.len != 3 || f.vals[2]!.tag != ValueTag.container then return (rNone.heap, rNone.val, true)
                  let setting := rNone.heap.containers[f.vals[2]!.a.toNat]!
                  if setting.len != 1 || setting.vals[0]!.tag != ValueTag.container then return (rNone.heap, rNone.val, true)
                  let dataOpt := rNone.heap.containers[setting.vals[0]!.a.toNat]!
                  if dataOpt.len != 1 || dataOpt.vals[0]!.tag != ValueTag.container then return (rNone.heap, rNone.val, true)
                  let dataVec := rNone.heap.containers[dataOpt.vals[0]!.a.toNat]!
                  if dataVec.len == 0 then return (rNone.heap, rNone.val, false)
                  if dataVec.vals[0]!.tag != ValueTag.container then return (rNone.heap, rNone.val, true)
                  let data := rNone.heap.containers[dataVec.vals[0]!.a.toNat]!
                  if data.len != 3 then return (rNone.heap, rNone.val, true)
                  let newerEpoch := data.vals[0]!.a
                  let chosen := if curEpoch > newerEpoch then data.vals[1]! else data.vals[2]!
                  return (rNone.heap, chosen, false)
              if invErr then .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h2 { env with rt := rt1 }
              else
                let sz := objectRuntimeValueSize env.protocolVersion env.executionVersion h2 resVal
                let g2 := g1a.charge (u64MulSat perByte sz)
                if !g2.ok then .abort budget NFE_OUT_OF_GAS h2 { env with rt := rt1 }
                else .ok g2.used #[resVal] h2 { env with rt := rt1 }
            | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env

private def nativePackage (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "original_package_id_impl" then .unimplemented (mkShortAddr 2) "package" fnName
  else
    let g0 := NativeGas.init budget
    match paramOpt env "package_original_package_id_impl_cost_base", paramOpt env "package_original_package_id_impl_cost_per_byte" with
    | some base, some perByte =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readAddrVal h args[0]! with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some id =>
          let version := args[1]!.a
          match env.rt.packageAt id version with
          | none => .abort g1.used 6 h env
          | some info =>
            let g2 := g1.charge (u64MulSat perByte info.size)
            if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
            else
              let r := h.allocAddress info.originalId
              .ok g2.used #[r.val] r.heap env
    | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env

private def E_SCRATCH_ALREADY_EXISTS : UInt64 := 0
private def E_SCRATCH_DOES_NOT_EXIST : UInt64 := 1
private def E_SCRATCH_TYPE_MISMATCH : UInt64 := 2

private def nativeScratch (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (tyArgs : Array TyArgInfo) (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "add_impl" then
    match paramOpt env "scratch_add_cost_base" with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some base =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readAddrVal h args[0]! with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some key =>
          let ty := tyArgs[0]!
          let (rt1, res) := env.rt.scratchAdd env.protocolVersion key ty.runtimeTagBcs args[1]! ty.layout (ty.layout.size > 0)
          match res with
          | .inserted => .ok g1.used #[] h { env with rt := rt1 }
          | .duplicate => .abort g1.used E_SCRATCH_ALREADY_EXISTS h { env with rt := rt1 }
          | .limitExceeded => .vmErr STATUS_MEMORY_LIMIT_EXCEEDED true Mem.SCRATCH_SIZE h { env with rt := rt1 }
  else if fnName == "read_impl" then
    match paramOpt env "scratch_read_cost_base", paramOpt env "scratch_read_value_cost" with
    | some base, some per =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readAddrVal h args[0]! with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some key =>
          match env.rt.scratchGet key with
          | none => .abort g1.used E_SCRATCH_DOES_NOT_EXIST h env
          | some e =>
            if !(idEq e.runtimeTagBcs tyArgs[0]!.runtimeTagBcs) then
              .abort g1.used E_SCRATCH_TYPE_MISMATCH h env
            else if !e.hasLayout then
              .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
            else
              let sz := modernAbstractSize h e.val
              let g2 := g1.charge (u64MulSat per sz)
              if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
              else
                let rc := h.deepCopy e.val
                .ok g2.used #[rc.val] rc.heap env
    | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "remove_impl" then
    match paramOpt env "scratch_remove_cost_base" with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some base =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readAddrVal h args[0]! with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some key =>
          let (rt1, eOpt) := env.rt.scratchRemove key
          match eOpt with
          | none => .abort g1.used E_SCRATCH_DOES_NOT_EXIST h { env with rt := rt1 }
          | some e =>
            if !(idEq e.runtimeTagBcs tyArgs[0]!.runtimeTagBcs) then
              .abort g1.used E_SCRATCH_TYPE_MISMATCH h { env with rt := rt1 }
            else
              .ok g1.used #[e.val] h { env with rt := rt1 }
  else if fnName == "exists_impl" then
    match paramOpt env "scratch_exists_cost_base" with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some base =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readAddrVal h args[0]! with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some key =>
          .ok g1.used #[Value.mkBool (env.rt.scratchGet key).isSome] h env
  else if fnName == "exists_with_type_impl" then
    match paramOpt env "scratch_exists_with_type_cost_base", paramOpt env "scratch_exists_with_type_type_cost" with
    | some base, some per =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        let g2 := g1.charge (u64MulSat per tyArgs[0]!.typeSize)
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          match readAddrVal h args[0]! with
          | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
          | some key =>
            let has := match env.rt.scratchGet key with
              | some e => idEq e.runtimeTagBcs tyArgs[0]!.runtimeTagBcs
              | none => false
            .ok g2.used #[Value.mkBool has] h env
    | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "scratch" fnName

-- ============================================================================
-- 0x2::ed25519, 0x2::ecdsa_k1, 0x2::ecdsa_r1, 0x2::bls12381, 0x2::ecvrf
-- ============================================================================

private def nativeEd25519 (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "ed25519_verify" then .unimplemented (mkShortAddr 2) "ed25519" fnName
  else
    let g0 := NativeGas.init budget
    let g1 := g0.charge (param env "ed25519_ed25519_verify_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]!, readByteVec h args[1]!, readByteVec h args[2]! with
      | some s, some pk, some msg =>
        let c := msgCost (param env "ed25519_ed25519_verify_msg_cost_per_byte")
                         (param env "ed25519_ed25519_verify_msg_cost_per_block") msg.size 128
        let g2 := g1.charge c
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let ok := s.size == 64 && pk.size == 32 && Ed25519Zip215.verify pk msg s == 0
          .ok g2.used #[Value.mkBool ok] h env
      | _, _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env

private def nativeEcdsa (isK1 : Bool) (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if isK1 && fnName == "decompress_pubkey" then
    let g1 := g0.charge (param env "ecdsa_k1_decompress_pubkey_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some pk =>
        match NativeCrypto.k1DecompressPubkey pk with
        | none => .abort g1.used 2 h env
        | some out =>
          let r := h.allocBytesVec out
          .ok g1.used #[r.val] r.heap env
  else if (isK1 && fnName == "secp256k1_ecrecover") || (!isK1 && fnName == "secp256r1_ecrecover") then
    let hashType := args[2]!.a
    if hashType != 0 && hashType != 1 then
      let g1 := g0.chargeTry (param env "crypto_invalid_arguments_cost")
      .abort g1.used 0 h env
    else
      let isKeccak := hashType == 0
      let base := param env (if isK1 then (if isKeccak then "ecdsa_k1_ecrecover_keccak256_cost_base" else "ecdsa_k1_ecrecover_sha256_cost_base")
                             else (if isKeccak then "ecdsa_r1_ecrecover_keccak256_cost_base" else "ecdsa_r1_ecrecover_sha256_cost_base"))
      let perB := param env (if isK1 then (if isKeccak then "ecdsa_k1_ecrecover_keccak256_msg_cost_per_byte" else "ecdsa_k1_ecrecover_sha256_msg_cost_per_byte")
                             else (if isKeccak then "ecdsa_r1_ecrecover_keccak256_msg_cost_per_byte" else "ecdsa_r1_ecrecover_sha256_msg_cost_per_byte"))
      let perBlk := param env (if isK1 then (if isKeccak then "ecdsa_k1_ecrecover_keccak256_msg_cost_per_block" else "ecdsa_k1_ecrecover_sha256_msg_cost_per_block")
                               else (if isKeccak then "ecdsa_r1_ecrecover_keccak256_msg_cost_per_block" else "ecdsa_r1_ecrecover_sha256_msg_cost_per_block"))
      let blkSize := if isKeccak then 136 else 64
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readByteVec h args[0]!, readByteVec h args[1]! with
        | some s, some msg =>
          let g2 := g1.charge (msgCost perB perBlk msg.size blkSize)
          if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
          else
            let strict := !isK1 && flag env "secp256r1_ecrecover_checks_x_below_p"
            let (code, pk) :=
              if isK1 then NativeCrypto.k1Recover s msg isKeccak
              else NativeCrypto.r1Recover s msg isKeccak strict
            if code == 0 then
              let r := h.allocBytesVec pk
              .ok g2.used #[r.val] r.heap env
            else if code == 1 then .abort g2.used 1 h env
            else .abort g2.used 0 h env
        | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if (isK1 && fnName == "secp256k1_verify") || (!isK1 && fnName == "secp256r1_verify") then
    let hashType := args[3]!.a
    if hashType != 0 && hashType != 1 then
      let g1 := g0.chargeTry (param env "crypto_invalid_arguments_cost")
      .ok g1.used #[Value.mkBool false] h env
    else
      let isKeccak := hashType == 0
      let base := param env (if isK1 then (if isKeccak then "ecdsa_k1_secp256k1_verify_keccak256_cost_base" else "ecdsa_k1_secp256k1_verify_sha256_cost_base")
                             else (if isKeccak then "ecdsa_r1_secp256r1_verify_keccak256_cost_base" else "ecdsa_r1_secp256r1_verify_sha256_cost_base"))
      let perB := param env (if isK1 then (if isKeccak then "ecdsa_k1_secp256k1_verify_keccak256_msg_cost_per_byte" else "ecdsa_k1_secp256k1_verify_sha256_msg_cost_per_byte")
                             else (if isKeccak then "ecdsa_r1_secp256r1_verify_keccak256_msg_cost_per_byte" else "ecdsa_r1_secp256r1_verify_sha256_msg_cost_per_byte"))
      let perBlk := param env (if isK1 then (if isKeccak then "ecdsa_k1_secp256k1_verify_keccak256_msg_cost_per_block" else "ecdsa_k1_secp256k1_verify_sha256_msg_cost_per_block")
                               else (if isKeccak then "ecdsa_r1_secp256r1_verify_keccak256_msg_cost_per_block" else "ecdsa_r1_secp256r1_verify_sha256_msg_cost_per_block"))
      let blkSize := if isKeccak then 136 else 64
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readByteVec h args[0]!, readByteVec h args[1]!, readByteVec h args[2]! with
        | some s, some pk, some msg =>
          let g2 := g1.charge (msgCost perB perBlk msg.size blkSize)
          if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
          else
            let ok := if isK1 then NativeCrypto.k1Verify s pk msg isKeccak else NativeCrypto.r1Verify s pk msg isKeccak
            .ok g2.used #[Value.mkBool ok] h env
        | _, _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) (if isK1 then "ecdsa_k1" else "ecdsa_r1") fnName

private def nativeBls12381 (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "bls12381_min_sig_verify" || fnName == "bls12381_min_pk_verify" then
    let isMinSig := fnName == "bls12381_min_sig_verify"
    let base := param env (if isMinSig then "bls12381_bls12381_min_sig_verify_cost_base" else "bls12381_bls12381_min_pk_verify_cost_base")
    let perB := param env (if isMinSig then "bls12381_bls12381_min_sig_verify_msg_cost_per_byte" else "bls12381_bls12381_min_pk_verify_msg_cost_per_byte")
    let perBlk := param env (if isMinSig then "bls12381_bls12381_min_sig_verify_msg_cost_per_block" else "bls12381_bls12381_min_pk_verify_msg_cost_per_block")
    let g1 := g0.charge base
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]!, readByteVec h args[1]!, readByteVec h args[2]! with
      | some s, some pk, some msg =>
        let g2 := g1.charge (msgCost perB perBlk msg.size 64)
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let ok := if isMinSig then NativeCrypto.blsMinSigVerify s pk msg else NativeCrypto.blsMinPkVerify s pk msg
          .ok g2.used #[Value.mkBool ok] h env
      | _, _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "bls12381" fnName

private def nativeEcvrf (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "ecvrf_verify" then .unimplemented (mkShortAddr 2) "ecvrf" fnName
  else
    let g0 := NativeGas.init budget
    let g1 := g0.charge (param env "ecvrf_ecvrf_verify_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]!, readByteVec h args[1]!, readByteVec h args[2]!, readByteVec h args[3]! with
      | some hashBytes, some alpha, some pk, some proof =>
        let c := msgCost (param env "ecvrf_ecvrf_verify_alpha_string_cost_per_byte")
                         (param env "ecvrf_ecvrf_verify_alpha_string_cost_per_block") alpha.size 128
        let g2 := g1.charge c
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let res := NativeCrypto.ecvrfVerifyNative hashBytes alpha pk proof
          if res == 0 then .ok g2.used #[Value.mkBool true] h env
          else if res == 1 then .ok g2.used #[Value.mkBool false] h env
          else .abort g2.used (res - 1).toUInt64 h env
      | _, _, _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env

-- ============================================================================
-- 0x2::poseidon, 0x2::groth16
-- ============================================================================

private def nativePoseidon (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "poseidon_bn254_internal" then .unimplemented (mkShortAddr 2) "poseidon" fnName
  else
    let g0 := NativeGas.init budget
    if !(flag env "enable_poseidon") then .abort g0.used 1 h env
    else
      match paramOpt env "poseidon_bn254_cost_base" with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some base =>
        let g1 := g0.charge base
        if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          match readVecOfByteVecs h args[0]! with
          | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
          | some inputs =>
            if inputs.size > 16 then .abort g1.used 2 h env
            else
              match paramOpt env "poseidon_bn254_cost_per_block" with
              | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
              | some per =>
                let g2 := g1.charge (u64MulSat per inputs.size.toUInt64)
                if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
                else
                  let (fail, digest) := ZkLogin.poseidonBytes inputs
                  if !fail.isNone then .abort g2.used 0 h env
                  else
                    let r := h.allocBytesVec digest
                    .ok g2.used #[r.val] r.heap env

private def pvkStruct (h0 : Heap) (parts : Array ByteArray) : HeapVal :=
  let r0 := h0.allocBytesVec parts[0]!
  let r1 := r0.heap.allocBytesVec parts[1]!
  let r2 := r1.heap.allocBytesVec parts[2]!
  let r3 := r2.heap.allocBytesVec parts[3]!
  r3.heap.allocStruct #[r0.val, r1.val, r2.val, r3.val]

private def nativeGroth16 (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  if fnName == "prepare_verifying_key_internal" then
    match readByteVec h args[1]! with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some vk =>
      let curve := args[0]!.a
      if curve != 0 && curve != 1 then
        let g1 := g0.chargeTry (param env "crypto_invalid_arguments_cost")
        .abort g1.used 1 h env
      else
        let base := param env (if curve == 0 then "groth16_prepare_verifying_key_bls12381_cost_base"
                               else "groth16_prepare_verifying_key_bn254_cost_base")
        let g1 := g0.charge base
        if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let limitInputs := flag env "limit_groth16_pvk_inputs"
          if curve == 0 then
            let (rc, parts) := NativeCrypto.groth16BlsPrepare vk limitInputs
            if rc == 99 then
              let rv := pvkStruct h parts
              .ok g1.used #[rv.val] rv.heap env
            else if rc == 2 then .abort g1.used 2 h env
            else .abort g1.used 0 h env
          else
            if limitInputs then
              match Groth16.publicInputsNum vk.size with
              | none => .abort g1.used 0 h env
              | some n =>
                if n > 8 then .abort g1.used 2 h env
                else
                  let (ok, parts) := Groth16.prepareBytes vk
                  if !ok then .abort g1.used 0 h env
                  else
                    let rv := pvkStruct h parts
                    .ok g1.used #[rv.val] rv.heap env
            else
              let (ok, parts) := Groth16.prepareBytes vk
              if !ok then .abort g1.used 0 h env
              else
                let rv := pvkStruct h parts
                .ok g1.used #[rv.val] rv.heap env
  else if fnName == "verify_groth16_proof_internal" then
    match readByteVec h args[1]!, readByteVec h args[2]!, readByteVec h args[3]!,
          readByteVec h args[4]!, readByteVec h args[5]!, readByteVec h args[6]! with
    | some gammaAbc, some alphaBeta, some gamma, some delta, some inputs, some proof =>
      let curve := args[0]!.a
      if curve != 0 && curve != 1 then
        let g1 := g0.chargeTry (param env "crypto_invalid_arguments_cost")
        let cost := if flag env "native_charging_v2" then g1.used else budget
        .abort cost 1 h env
      else
        let base := param env (if curve == 0 then "groth16_verify_groth16_proof_internal_bls12381_cost_base"
                               else "groth16_verify_groth16_proof_internal_bn254_cost_base")
        let perIn := param env (if curve == 0 then "groth16_verify_groth16_proof_internal_bls12381_cost_per_public_input"
                                else "groth16_verify_groth16_proof_internal_bn254_cost_per_public_input")
        let g1 := g0.charge base
        if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let nInputs := blocksCount inputs.size 32
          let perB := param env "groth16_verify_groth16_proof_internal_public_input_cost_per_byte"
          let g2 := g1.charge (u64AddSat (u64MulSat perIn nInputs) (u64MulSat perB inputs.size.toUInt64))
          if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
          else if inputs.size > 32 * 8 then .abort g2.used 2 h env
          else
            let pvkLenBad :=
              if flag env "check_groth16_pvk_length" then
                let g1Len : UInt64 := if curve == 0 then 48 else 32
                gammaAbc.size.toUInt64 != (nInputs + 1) * g1Len
              else false
            if pvkLenBad then .abort g2.used 0 h env
            else
              let ok :=
                if curve == 0 then
                  NativeCrypto.groth16BlsVerify gammaAbc alphaBeta gamma delta inputs proof
                else
                  let (err, b) := Groth16.verifyBytes gammaAbc alphaBeta gamma delta inputs proof
                  err == "" && b
              .ok g2.used #[Value.mkBool ok] h env
    | _, _, _, _, _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "groth16" fnName

-- ============================================================================
-- 0x2::group_ops
-- ============================================================================

private def G_NOT_SUPPORTED : UInt64 := 0
private def G_INVALID_INPUT : UInt64 := 1
private def G_INPUT_TOO_LONG : UInt64 := 2

private def groupV2Cost (env : NativeEnv) (g : NativeGas) (entryCost : UInt64) : UInt64 :=
  if flag env "native_charging_v2" then g.used else entryCost

private def msmNumOfAdditions (n : UInt64) : UInt64 := Id.run do
  let mut wbits : UInt64 := 0
  let mut x := n
  while x > 1 do
    x := x >>> 1
    wbits := wbits + 1
  let window : UInt64 :=
    if wbits == 0 then 1
    else if wbits <= 4 then 2
    else if wbits <= 12 then wbits - 2
    else wbits - 3
  let windows : UInt64 := 255 / window + (if 255 % window == 0 then 0 else 1)
  return windows * (n + ((1 : UInt64) <<< window) + 1)

private def groupBinaryCostName (op : UInt8) (g : UInt8) : String :=
  if op == 0 then
    if g == 0 then "group_ops_bls12381_scalar_add_cost"
    else if g == 1 then "group_ops_bls12381_g1_add_cost"
    else if g == 2 then "group_ops_bls12381_g2_add_cost"
    else if g == 3 then "group_ops_bls12381_gt_add_cost"
    else if g == 5 then "group_ops_ristretto_scalar_add_cost"
    else "group_ops_ristretto_point_add_cost"
  else if op == 1 then
    if g == 0 then "group_ops_bls12381_scalar_sub_cost"
    else if g == 1 then "group_ops_bls12381_g1_sub_cost"
    else if g == 2 then "group_ops_bls12381_g2_sub_cost"
    else if g == 3 then "group_ops_bls12381_gt_sub_cost"
    else if g == 5 then "group_ops_ristretto_scalar_sub_cost"
    else "group_ops_ristretto_point_sub_cost"
  else if op == 2 then
    if g == 0 then "group_ops_bls12381_scalar_mul_cost"
    else if g == 1 then "group_ops_bls12381_g1_mul_cost"
    else if g == 2 then "group_ops_bls12381_g2_mul_cost"
    else if g == 3 then "group_ops_bls12381_gt_mul_cost"
    else if g == 5 then "group_ops_ristretto_scalar_mul_cost"
    else "group_ops_ristretto_point_mul_cost"
  else
    if g == 0 then "group_ops_bls12381_scalar_div_cost"
    else if g == 1 then "group_ops_bls12381_g1_div_cost"
    else if g == 2 then "group_ops_bls12381_g2_div_cost"
    else if g == 3 then "group_ops_bls12381_gt_div_cost"
    else if g == 5 then "group_ops_ristretto_scalar_div_cost"
    else "group_ops_ristretto_point_div_cost"

private def nativeGroupBinary (op : UInt8) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  let entryCost := g0.used
  if !(flag env "enable_group_ops_native_functions") then .abort g0.used G_NOT_SUPPORTED h env
  else
    match readByteVec h args[1]!, readByteVec h args[2]! with
    | some e1, some e2 =>
      let grp := args[0]!.a.toUInt8
      let validGrp := grp == 0 || grp == 1 || grp == 2 || grp == 3 || grp == 5 || grp == 6
      if !validGrp then
        .abort (groupV2Cost env g0 entryCost) G_INVALID_INPUT h env
      else if (grp == 5 || grp == 6) && !(flag env "enable_ristretto255_group_ops") then
        .abort entryCost G_NOT_SUPPORTED h env
      else
        match paramOpt env (groupBinaryCostName op grp) with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some amt =>
          let g1 := g0.charge amt
          if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
          else
            let resOpt :=
              if grp == 5 || grp == 6 then NativeCrypto.ristrettoOp grp op e1 e2
              else if op == 0 then NativeCrypto.blsGroupAdd grp e1 e2
              else if op == 1 then NativeCrypto.blsGroupSub grp e1 e2
              else if op == 2 then NativeCrypto.blsGroupMul grp e1 e2
              else NativeCrypto.blsGroupDiv grp e1 e2
            match resOpt with
            | none => .abort (groupV2Cost env g1 entryCost) G_INVALID_INPUT h env
            | some out =>
              let r := h.allocBytesVec out
              .ok (groupV2Cost env g1 entryCost) #[r.val] r.heap env
    | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env

private def nativeGroupOps (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  let g0 := NativeGas.init budget
  let entryCost := g0.used
  if fnName == "internal_add" then nativeGroupBinary 0 env budget h args
  else if fnName == "internal_sub" then nativeGroupBinary 1 env budget h args
  else if fnName == "internal_mul" then nativeGroupBinary 2 env budget h args
  else if fnName == "internal_div" then nativeGroupBinary 3 env budget h args
  else if fnName == "internal_validate" then
    if !(flag env "enable_group_ops_native_functions") then .abort g0.used G_NOT_SUPPORTED h env
    else
      match readByteVec h args[1]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some b =>
        let grp := args[0]!.a.toUInt8
        let pname :=
          if grp == 0 then "group_ops_bls12381_decode_scalar_cost"
          else if grp == 1 then "group_ops_bls12381_decode_g1_cost"
          else if grp == 2 then "group_ops_bls12381_decode_g2_cost"
          else if grp == 5 then "group_ops_ristretto_decode_scalar_cost"
          else if grp == 6 then "group_ops_ristretto_decode_point_cost"
          else ""
        if pname == "" then
          .ok (groupV2Cost env g0 entryCost) #[Value.mkBool false] h env
        else if (grp == 5 || grp == 6) && !(flag env "enable_ristretto255_group_ops") then
          .abort entryCost G_NOT_SUPPORTED h env
        else
          match paramOpt env pname with
          | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
          | some amt =>
            let g1 := g0.charge amt
            if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
            else
              let res :=
                if grp == 5 || grp == 6 then NativeCrypto.ristrettoValidate grp b
                else NativeCrypto.blsGroupValidate grp b
              .ok (groupV2Cost env g1 entryCost) #[Value.mkBool res] h env
  else if fnName == "internal_hash_to" then
    if !(flag env "enable_group_ops_native_functions") then .abort g0.used G_NOT_SUPPORTED h env
    else
      match readByteVec h args[1]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some m =>
        let grp := args[0]!.a.toUInt8
        if m.size == 0 then .abort entryCost G_INVALID_INPUT h env
        else if grp != 1 && grp != 2 then
          .abort (groupV2Cost env g0 entryCost) G_INVALID_INPUT h env
        else
          let baseOpt := paramOpt env (if grp == 1 then "group_ops_bls12381_g1_hash_to_base_cost" else "group_ops_bls12381_g2_hash_to_base_cost")
          let pbOpt := paramOpt env (if grp == 1 then "group_ops_bls12381_g1_hash_to_cost_per_byte" else "group_ops_bls12381_g2_hash_to_cost_per_byte")
          match baseOpt, pbOpt with
          | some b, some pb =>
            let g1 := g0.charge (u64AddSat b (u64MulSat pb m.size.toUInt64))
            if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
            else
              match NativeCrypto.blsGroupHashTo grp m with
              | none => .abort (groupV2Cost env g1 entryCost) G_INVALID_INPUT h env
              | some out =>
                let r := h.allocBytesVec out
                .ok (groupV2Cost env g1 entryCost) #[r.val] r.heap env
          | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "internal_multi_scalar_mul" then
    if !(flag env "enable_group_ops_native_function_msm") then .abort g0.used G_NOT_SUPPORTED h env
    else
      match readByteVec h args[1]!, readByteVec h args[2]! with
      | some scalars, some points =>
        let grp := args[0]!.a.toUInt8
        match groupOpsMsmMaxLen env.protocolVersion with
        | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | some maxLen =>
          if grp != 1 && grp != 2 then
            .abort (groupV2Cost env g0 entryCost) G_INVALID_INPUT h env
          else
            let plen := if grp == 1 then 48 else 96
            if points.size == 0 || scalars.size == 0 || scalars.size % 32 != 0 ||
               points.size % plen != 0 || points.size / plen != scalars.size / 32 then
              .abort g0.used G_INVALID_INPUT h env
            else
              let n := (points.size / plen).toUInt64
              if n > maxLen then .abort g0.used G_INPUT_TOO_LONG h env
              else
                let decScOpt := paramOpt env "group_ops_bls12381_decode_scalar_cost"
                let decPtOpt := paramOpt env (if grp == 1 then "group_ops_bls12381_decode_g1_cost" else "group_ops_bls12381_decode_g2_cost")
                let baseOpt := paramOpt env (if grp == 1 then "group_ops_bls12381_g1_msm_base_cost" else "group_ops_bls12381_g2_msm_base_cost")
                let perAddOpt := paramOpt env (if grp == 1 then "group_ops_bls12381_g1_msm_base_cost_per_input" else "group_ops_bls12381_g2_msm_base_cost_per_input")
                match decScOpt with
                | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
                | some dSc =>
                  let g1 := g0.charge (u64MulSat dSc n)
                  if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
                  else
                    match decPtOpt with
                    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
                    | some dPt =>
                      let g2 := g1.charge (u64MulSat dPt n)
                      if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
                      else
                        match NativeCrypto.blsGroupMsmDecode grp scalars points with
                        | none => .abort g2.used G_INVALID_INPUT h env
                        | some msmIn =>
                          match baseOpt, perAddOpt with
                          | some b, some pa =>
                            let g3 := g2.charge (u64AddSat b (u64MulSat pa (msmNumOfAdditions n)))
                            if !g3.ok then .abort budget NFE_OUT_OF_GAS h env
                            else
                              let out := NativeCrypto.blsGroupMsmEval msmIn
                              let r := h.allocBytesVec out
                              .ok g3.used #[r.val] r.heap env
                          | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "internal_pairing" then
    if !(flag env "enable_group_ops_native_functions") then .abort g0.used G_NOT_SUPPORTED h env
    else
      match readByteVec h args[1]!, readByteVec h args[2]! with
      | some e1, some e2 =>
        let grp := args[0]!.a.toUInt8
        if grp != 1 then .abort (groupV2Cost env g0 entryCost) G_INVALID_INPUT h env
        else
          match paramOpt env "group_ops_bls12381_pairing_cost" with
          | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
          | some amt =>
            let g1 := g0.charge amt
            if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
            else
              match NativeCrypto.blsGroupPairing grp e1 e2 with
              | none => .abort (groupV2Cost env g1 entryCost) G_INVALID_INPUT h env
              | some out =>
                let r := h.allocBytesVec out
                .ok (groupV2Cost env g1 entryCost) #[r.val] r.heap env
      | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else if fnName == "internal_convert" then
    if !(flag env "uncompressed_g1_group_elements") then .abort g0.used G_NOT_SUPPORTED h env
    else
      match readByteVec h args[2]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some e =>
        let fromG := args[0]!.a.toUInt8
        let toG := args[1]!.a.toUInt8
        let costOpt :=
          if fromG == 4 && toG == 1 then paramOpt env "group_ops_bls12381_uncompressed_g1_to_g1_cost"
          else if fromG == 1 && toG == 4 then paramOpt env "group_ops_bls12381_g1_to_uncompressed_g1_cost"
          else none
        if !((fromG == 4 && toG == 1) || (fromG == 1 && toG == 4)) then
          .abort (groupV2Cost env g0 entryCost) G_INVALID_INPUT h env
        else
          match costOpt with
          | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
          | some amt =>
            let g1 := g0.charge amt
            if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
            else
              match NativeCrypto.blsGroupConvert fromG toG e with
              | none => .abort (groupV2Cost env g1 entryCost) G_INVALID_INPUT h env
              | some out =>
                let r := h.allocBytesVec out
                .ok (groupV2Cost env g1 entryCost) #[r.val] r.heap env
  else if fnName == "internal_sum" then
    if !(flag env "uncompressed_g1_group_elements") then .abort g0.used G_NOT_SUPPORTED h env
    else
      let grp := args[0]!.a.toUInt8
      match readVecOfByteVecs h args[1]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some terms =>
        if grp != 4 then .abort (groupV2Cost env g0 entryCost) G_INVALID_INPUT h env
        else
          match groupOpsUncompressedG1SumMaxTerms env.protocolVersion with
          | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
          | some maxTerms =>
            let n := terms.size.toUInt64
            if n > maxTerms then .abort entryCost G_INPUT_TOO_LONG h env
            else
              match paramOpt env "group_ops_bls12381_uncompressed_g1_sum_base_cost",
                    paramOpt env "group_ops_bls12381_uncompressed_g1_sum_cost_per_term" with
              | some b, some pt =>
                let g1 := g0.charge (u64AddSat b (u64MulSat pt n))
                if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
                else
                  match NativeCrypto.blsGroupSum grp terms with
                  | none => .abort (groupV2Cost env g1 entryCost) G_INVALID_INPUT h env
                  | some out =>
                    let r := h.allocBytesVec out
                    .ok (groupV2Cost env g1 entryCost) #[r.val] r.heap env
              | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "group_ops" fnName

-- ============================================================================
-- 0x2::zklogin_verified_id, 0x2::zklogin_verified_issuer
-- ============================================================================

private def zkloginAddressMatches (addr : ByteArray) (seedFr : Mont.Num) (iss : ByteArray) : Bool :=
  let be := ZkLogin.frBe seedFr
  let got := ZkLogin.address iss be true
  idEq got addr

private def nativeZkLoginId (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "check_zklogin_id_internal" then .unimplemented (mkShortAddr 2) "zklogin_verified_id" fnName
  else
    let g0 := NativeGas.init budget
    match paramOpt env "check_zklogin_id_cost_base" with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some base =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readAddrVal h args[0]!, readByteVec h args[1]!, readByteVec h args[2]!,
              readByteVec h args[3]!, readByteVec h args[4]!, readU256Le h args[5]! with
        | some addr, some name, some val, some iss, some aud, some saltLe =>
          if !(Bcs.utf8Valid name 0 name.size && Bcs.utf8Valid val 0 val.size &&
               Bcs.utf8Valid iss 0 iss.size && Bcs.utf8Valid aud 0 aud.size) then
            .abort g1.used 0 h env
          else
            let saltFr := ZkLogin.frOfBe (reverse32 saltLe)
            let (fail, seed) := ZkLogin.addressSeedWithSaltHash saltFr name val aud
            if !fail.isNone then .abort g1.used 0 h env
            else .ok g1.used #[Value.mkBool (zkloginAddressMatches addr seed iss)] h env
        | _, _, _, _, _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env

private def nativeZkLoginIssuer (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "check_zklogin_issuer_internal" then .unimplemented (mkShortAddr 2) "zklogin_verified_issuer" fnName
  else
    let g0 := NativeGas.init budget
    match paramOpt env "check_zklogin_issuer_cost_base" with
    | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
    | some base =>
      let g1 := g0.charge base
      if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
      else
        match readAddrVal h args[0]!, readU256Le h args[1]!, readByteVec h args[2]! with
        | some addr, some seedLe, some iss =>
          if !(Bcs.utf8Valid iss 0 iss.size) then .abort g1.used 0 h env
          else
            let seedFr := ZkLogin.frOfBe (reverse32 seedLe)
            .ok g1.used #[Value.mkBool (zkloginAddressMatches addr seedFr iss)] h env
        | _, _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env

-- ============================================================================
-- 0x2::nitro_attestation
-- ============================================================================

private def allocOptionBytes (h0 : Heap) (opt : Option ByteArray) : HeapVal :=
  match opt with
  | none =>
    let rv := h0.allocEmptyVec ContainerKind.vec
    rv.heap.allocStruct #[rv.val]
  | some b =>
    let rb := h0.allocBytesVec b
    let rv := rb.heap.allocContainer ⟨ContainerKind.vec, 0, 1, #[rb.val], ByteArray.empty⟩
    rv.heap.allocStruct #[Value.mkContainer rv.idx]

private def nativeNitro (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "load_nitro_attestation_internal" then .unimplemented (mkShortAddr 2) "nitro_attestation" fnName
  else
    let g0 := NativeGas.init budget
    if !(flag env "enable_nitro_attestation") then .abort g0.used 0 h env
    else
      match readByteVec h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some bytes =>
        let now := args[1]!.a
        match paramOpt env "nitro_attestation_parse_base_cost", paramOpt env "nitro_attestation_parse_cost_per_byte" with
        | some pb, some pp =>
          let g1 := g0.charge (u64AddSat pb (u64MulSat pp bytes.size.toUInt64))
          if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
          else
            let upgraded := flag env "enable_nitro_attestation_upgraded_parsing"
            let allNonzero := flag env "enable_nitro_attestation_all_nonzero_pcrs_parsing"
            let alwaysReq := flag env "enable_nitro_attestation_always_include_required_pcrs_parsing"
            let simplify := flag env "simplify_nitro_header_validation"
            let pr := NativeNitro.nitroParseWith bytes upgraded allNonzero alwaysReq simplify
            if !pr.ok then .abort g1.used 1 h env
            else
              match paramOpt env "nitro_attestation_verify_base_cost", paramOpt env "nitro_attestation_verify_cost_per_cert" with
              | some vb, some vc =>
                let g2 := g1.charge (u64AddSat vb (u64MulSat vc pr.cabundleLen))
                if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
                else
                  let (errCode, doc) := NativeNitro.nitroVerifyAndBuild pr now upgraded
                  if errCode != 0 then .abort g2.used errCode.toUInt64 h env
                  else Id.run do
                    let mut hc := h
                    let rMod := hc.allocBytesVec doc.moduleId; hc := rMod.heap
                    let rDig := hc.allocBytesVec doc.digest; hc := rDig.heap
                    let mut pcrVals : Array Value := Array.emptyWithCapacity doc.pcrs.size
                    for i in [0:doc.pcrs.size] do
                      let p := doc.pcrs[i]!
                      let rPv := hc.allocBytesVec p.value; hc := rPv.heap
                      let rPe := hc.allocStruct #[Value.mkU8 p.index.toUInt64, rPv.val]; hc := rPe.heap
                      pcrVals := pcrVals.push rPe.val
                    let rPcrs := hc.allocContainer ⟨ContainerKind.vec, 0, pcrVals.size, pcrVals, ByteArray.empty⟩
                    hc := rPcrs.heap
                    let rPk := allocOptionBytes hc doc.publicKey; hc := rPk.heap
                    let rUd := allocOptionBytes hc doc.userData; hc := rUd.heap
                    let rNn := allocOptionBytes hc doc.nonce; hc := rNn.heap
                    let rDoc := hc.allocStruct #[rMod.val, Value.mkU64 doc.timestamp, rDig.val,
                                                 Value.mkContainer rPcrs.idx, rPk.val, rUd.val, rNn.val]
                    return .ok g2.used #[rDoc.val] rDoc.heap env
              | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
        | _, _ => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env

-- ============================================================================
-- 0x2::vdf, 0x2::rangeproofs, 0x3::validator
-- ============================================================================

private def nativeVdf (fnName : String) (env : NativeEnv) (_budget : UInt64) (h : Heap) : NativeResult :=
  if fnName == "vdf_verify_internal" || fnName == "hash_to_input_internal" then
    if !(flag env "enable_vdf") then .abort 0 1 h env
    else .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "vdf" fnName

private def nativeRangeproofs (fnName : String) (env : NativeEnv) (_budget : UInt64) (h : Heap) : NativeResult :=
  if fnName == "verify_bulletproofs_ristretto255_internal" then
    .abort 0 0 h env
  else if fnName == "verify_bulletproofs_with_dst_ristretto255_internal" then
    if !(flag env "enable_verify_bulletproofs_ristretto255") then .abort 0 0 h env
    else .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
  else
    .unimplemented (mkShortAddr 2) "rangeproofs" fnName

private def nativeValidator (fnName : String) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (args : Array Value) : NativeResult :=
  if fnName != "validate_metadata_bcs" then .unimplemented (mkShortAddr 3) "validator" fnName
  else
    let g0 := NativeGas.init budget
    let g1 := g0.charge (param env "validator_validate_metadata_cost_base")
    if !g1.ok then .abort budget NFE_OUT_OF_GAS h env
    else
      match readByteVec h args[0]! with
      | none => .vmErr StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR false 0 h env
      | some bytes =>
        let g2 := g1.charge (u64MulSat (param env "validator_validate_metadata_data_cost_per_byte") bytes.size.toUInt64)
        if !g2.ok then .abort budget NFE_OUT_OF_GAS h env
        else
          let metaV2 := env.executionVersion != 3 || flag env "validator_metadata_verify_v2"
          let rc := NativeValidator.validateMetadataBcs bytes metaV2
          if rc == 100 then .ok g2.used #[] h env
          else if rc == 99 then .vmErr StatusCode.MALFORMED false 0 h env
          else .abort g2.used rc.toUInt64 h env

-- ============================================================================
-- Top-level Native Dispatch (`dispatchTy` & `dispatch`)
-- ============================================================================

private def dispatchSui2 (env : NativeEnv) (budget : UInt64) (h : Heap)
    (modName fnName : String) (tyArgs : Array TyArgInfo) (args : Array Value) : NativeResult :=
  if modName == "address" then nativeAddress fnName env budget h args
  else if modName == "hash" then nativeSuiHash fnName env budget h args
  else if modName == "hmac" then nativeHmac fnName env budget h args
  else if modName == "tx_context" then nativeTxContext fnName env budget h args
  else if modName == "types" then nativeTypes fnName env budget h tyArgs
  else if modName == "protocol_config" then nativeProtocolConfig fnName env budget h args
  else if modName == "object" then nativeObject fnName env budget h args
  else if modName == "clock" then nativeClock fnName env budget h
  else if modName == "transfer" then nativeTransfer fnName env budget h tyArgs args
  else if modName == "event" then nativeEvent fnName env budget h tyArgs args
  else if modName == "dynamic_field" then nativeDynamicField fnName env budget h tyArgs args
  else if modName == "accumulator" then nativeAccumulator fnName env budget h tyArgs args
  else if modName == "accumulator_settlement" then nativeAccSettlement fnName env budget h args
  else if modName == "funds_accumulator" then nativeFundsAccumulator fnName env budget h tyArgs args
  else if modName == "config" then nativeConfig fnName env budget h tyArgs args
  else if modName == "package" then nativePackage fnName env budget h args
  else if modName == "scratch" then nativeScratch fnName env budget h tyArgs args
  else if modName == "ed25519" then nativeEd25519 fnName env budget h args
  else if modName == "ecdsa_k1" then nativeEcdsa true fnName env budget h args
  else if modName == "ecdsa_r1" then nativeEcdsa false fnName env budget h args
  else if modName == "bls12381" then nativeBls12381 fnName env budget h args
  else if modName == "ecvrf" then nativeEcvrf fnName env budget h args
  else if modName == "poseidon" then nativePoseidon fnName env budget h args
  else if modName == "groth16" then nativeGroth16 fnName env budget h args
  else if modName == "group_ops" then nativeGroupOps fnName env budget h args
  else if modName == "zklogin_verified_id" then nativeZkLoginId fnName env budget h args
  else if modName == "zklogin_verified_issuer" then nativeZkLoginIssuer fnName env budget h args
  else if modName == "nitro_attestation" then nativeNitro fnName env budget h args
  else if modName == "vdf" then nativeVdf fnName env budget h
  else if modName == "rangeproofs" then nativeRangeproofs fnName env budget h
  else .unimplemented (mkShortAddr 2) modName fnName

/-- Direct native dispatch taking pre-built `TyArgInfo` descriptors (no `Loader` required). -/
def dispatchTy (env : NativeEnv) (budget : UInt64) (h : Heap)
    (addr : Nat) (modName fnName : String)
    (tyArgs : Array TyArgInfo) (args : Array Value) : NativeResult :=
  if addr == 1 then
    if modName == "hash" then
      if fnName == "sha2_256" then nativeHash false env budget h args
      else if fnName == "sha3_256" then nativeHash true env budget h args
      else .unimplemented (mkShortAddr 1) modName fnName
    else if modName == "bcs" then
      if fnName == "to_bytes" then nativeBcsToBytesTy env budget h tyArgs[0]! args
      else .unimplemented (mkShortAddr 1) modName fnName
    else if modName == "string" then
      nativeString fnName env budget h args
    else if modName == "type_name" then
      nativeTypeNameTy fnName env budget h tyArgs[0]!
    else if modName == "vector" then
      let ek := if fnName == "empty" && tyArgs.size > 0 && tyArgs[0]!.layout.size > 0 then
                  layoutVecKind tyArgs[0]!.layout[0]!.tag
                else ContainerKind.vec
      nativeVectorWithKind fnName env budget h ek args
    else if modName == "debug" then
      if fnName == "print" then .ok (stdlibParam env "debug_print_base_cost") #[] h env
      else if fnName == "print_stack_trace" then .ok (stdlibParam env "debug_print_stack_trace_base_cost") #[] h env
      else .unimplemented (mkShortAddr 1) modName fnName
    else
      .unimplemented (mkShortAddr 1) modName fnName
  else if addr == 2 then
    dispatchSui2 env budget h modName fnName tyArgs args
  else if addr == 3 then
    if modName == "validator" then nativeValidator fnName env budget h args
    else .unimplemented (mkShortAddr 3) modName fnName
  else
    .unimplemented (mkShortAddr addr) modName fnName

/-- VM native dispatch called by `Move.Vm` with `Loader` and `RuntimeType` type arguments. -/
def dispatch (loader : Loader) (env : NativeEnv) (budget : UInt64) (h : Heap)
    (origAddr : ByteArray) (modName fnName : String)
    (tyArgs : Array RuntimeType) (args : Array Value) : NativeResult :=
  match shortAddr origAddr with
  | some 1 =>
    if modName == "hash" then
      if fnName == "sha2_256" then nativeHash false env budget h args
      else if fnName == "sha3_256" then nativeHash true env budget h args
      else .unimplemented origAddr modName fnName
    else if modName == "bcs" then
      if fnName == "to_bytes" then nativeBcsToBytes loader env budget h tyArgs args
      else .unimplemented origAddr modName fnName
    else if modName == "string" then
      nativeString fnName env budget h args
    else if modName == "type_name" then
      nativeTypeName fnName loader env budget h tyArgs
    else if modName == "vector" then
      let ek := if fnName == "empty" && tyArgs.size > 0 then Loader.rtVecKind tyArgs[0]! else ContainerKind.vec
      nativeVectorWithKind fnName env budget h ek args
    else if modName == "debug" then
      if fnName == "print" then .ok (stdlibParam env "debug_print_base_cost") #[] h env
      else if fnName == "print_stack_trace" then .ok (stdlibParam env "debug_print_stack_trace_base_cost") #[] h env
      else .unimplemented origAddr modName fnName
    else
      .unimplemented origAddr modName fnName
  | some 2 =>
    let tyInfos := Id.run do
      let mut out : Array TyArgInfo := Array.emptyWithCapacity tyArgs.size
      for i in [0:tyArgs.size] do
        out := out.push (TyArgInfo.fromRuntimeType loader tyArgs[i]! env.maxValueDepth env.maxTypeNodes env.legacyLayoutCount)
      return out
    dispatchSui2 env budget h modName fnName tyInfos args
  | some 3 =>
    if modName == "validator" then nativeValidator fnName env budget h args
    else .unimplemented origAddr modName fnName
  | _ =>
    .unimplemented origAddr modName fnName

end Natives
end Move
