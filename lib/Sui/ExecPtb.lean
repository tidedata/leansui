import Fast
import Encoding.Bcs
import Encoding.Hex
import Crypto.Blake2b
import Sui.Types
import Sui.Protocol
import Sui.ExecGas
import Move.Format
import Move.Gas
import Move.Value
import Move.Loader
import Move.ObjectRuntime
import Move.Natives
import Move.Vm

/-!
# Sui Programmable Transaction Block (PTB) Executor

Modeled on `zui/src/exec/ptb/{root,typing,borrow,run,deny,compat}.zig` and `zui/src/exec/coin_ptb.zig`:
* Input loading (`Pure`, `ImmOrOwnedObject`, `SharedObject`, `Receiving`, `FundsWithdrawal`),
  gas coin smashing & ephemeral address-balance gas payment.
* Exact `sizeForGasMetering`, input read gas charging, static PTB translation & typing &
  live-reference gas metering, and borrow/reference safety verification.
* All 7 PTB commands (`MoveCall`, `TransferObjects`, `SplitCoins`, `MergeCoins`, `MakeMoveVec`,
  `Publish`, `Upgrade`) executed over `Move.Vm` + `Move.Loader` + `Move.Natives` + `Move.ObjectRuntime`.
* Package upgrade compatibility checking (`COMPATIBLE`, `ADDITIVE`, `DEP_ONLY`), module `init`
  execution, coin deny list v2 checking, `ObjectRuntime.finishFor`, storage rebate & fee
  accounting, atomic error rollback preserving gas payment, and Effects V1 & V2 encoding.
-/

namespace Sui
namespace Exec

open Move.Format
open Move.Gas
open Move.Value
open Move.Loader
open Move.ObjectRuntime
open Move.Natives
open Move.Vm

-- ============================================================================
-- PTB Execution Input & Output Structures
-- ============================================================================

structure PtbEnv where
  pv : Nat
  epoch : UInt64
  epochStartMs : UInt64
  rgp : UInt64
  pkgs : PackageCache
  deriving Inhabited

structure PtbInputs where
  objs : ObjectTable
  /-- Extra packages local to this tx/vector (e.g. published in a prior tx of a test). -/
  extraPkgs : Array ByteArray
  /-- Certified effects hints (shared input versions, modified runtime loads, etc.). -/
  hints : CertifiedEffectsHints
  /-- Optional `unchanged_loaded_runtime_objects` `(id, version)` from archive/synth vector. -/
  unchangedLoaded : Array InputVersion
  /-- True if scheduler signalled `InsufficientFundsForWithdraw` early error. -/
  insufficientFunds : Bool
  /-- Optional transaction digest override (for synthetic vectors with fixed digest). -/
  txDigestOverride : Option ByteArray
  deriving Inhabited

structure PtbOutput where
  effectsBcs : ByteArray
  eventsBcs : Option ByteArray
  written : Array WrittenObject
  status : ExecutionStatus
  gasUsed : GasCostSummary
  missing : MissingDeps
  deriving Inhabited

inductive PtbOutcome where
  | done (out : PtbOutput)
  | unsupported (reason : String) (missing : MissingDeps)
  deriving Inhabited

private def ptbUnsup (reason : String) : PtbOutcome :=
  .unsupported reason MissingDeps.empty

-- ============================================================================
-- Exact `Object::object_size_for_gas_metering`
-- ============================================================================

def sizeForGasMetering (v : ObjectView) : UInt64 :=
  let metaSz : UInt64 := 80 -- 40 + 32 + 8
  if !v.isPackage then
    let typeSize : UInt64 := if v.versionAt >= 2 then (v.versionAt - 2).toUInt64 else 0
    metaSz + v.contentsLen.toUInt64 + typeSize + 1 + 8
  else
    match MovePackageView.parseFromObject v.raw with
    | none => metaSz + v.raw.size.toUInt64
    | some p => Id.run do
      let mut sz : UInt64 := 8
      for i in [0:p.modules.size] do
        let m := p.modules[i]!
        sz := sz + m.name.toUTF8.size.toUInt64 + m.bytes.size.toUInt64
      for i in [0:p.typeOrigins.size] do
        let o := p.typeOrigins[i]!
        sz := sz + o.moduleName.toUTF8.size.toUInt64 + o.typeName.toUTF8.size.toUInt64 + 32
      sz := sz + p.linkage.size.toUInt64 * 72
      return metaSz + sz

private def moveWriteSizeForGas (header contents : ByteArray) : UInt64 :=
  let metaSz : UInt64 := 80
  let typeSize : UInt64 := if header.size >= 2 then (header.size - 2).toUInt64 else 0
  metaSz + contents.size.toUInt64 + typeSize + 1 + 8

private def pkgSizeForGas (p : MovePackageView) : UInt64 := Id.run do
  let mut sz : UInt64 := 8
  for i in [0:p.modules.size] do
    let m := p.modules[i]!
    sz := sz + m.name.toUTF8.size.toUInt64 + m.bytes.size.toUInt64
  for i in [0:p.typeOrigins.size] do
    let o := p.typeOrigins[i]!
    sz := sz + o.moduleName.toUTF8.size.toUInt64 + o.typeName.toUTF8.size.toUInt64 + 32
  sz := sz + p.linkage.size.toUInt64 * 72
  return 80 + sz

-- ============================================================================
-- Canonical TypeTag String Formatting (without `0x`, for Deny List v2)
-- ============================================================================

private partial def canonicalTypeTagRec (b : ByteArray) (pos : Nat) : String × Nat := Id.run do
  if pos >= b.size then return ("", pos)
  let t := b[pos]!.toNat
  let p := pos + 1
  if t == 0 then return ("bool", p)
  else if t == 1 then return ("u8", p)
  else if t == 2 then return ("u64", p)
  else if t == 3 then return ("u128", p)
  else if t == 4 then return ("address", p)
  else if t == 5 then return ("signer", p)
  else if t == 8 then return ("u16", p)
  else if t == 9 then return ("u32", p)
  else if t == 10 then return ("u256", p)
  else if t == 6 then
    let (inner, p1) := canonicalTypeTagRec b p
    return ("vector<" ++ inner ++ ">", p1)
  else if t == 7 then
    if p + 32 > b.size then return ("", b.size)
    let addrHex := Hex.encode (b.extract p (p + 32))
    let rMod := readString b (Bcs.start (p + 32))
    let rName := readString b rMod.cur
    let n := Bcs.length b rName.cur
    let mut curPos := n.cur.pos
    let mut out := addrHex ++ "::" ++ rMod.val ++ "::" ++ rName.val
    if n.val > 0 then
      out := out ++ "<"
      for i in [0:n.val] do
        if i > 0 then out := out ++ ","
        let (argS, nxt) := canonicalTypeTagRec b curPos
        out := out ++ argS
        curPos := nxt
      out := out ++ ">"
    return (out, curPos)
  else
    return ("", p)

def canonicalTypeTagString (typeTagBcs : ByteArray) : String :=
  (canonicalTypeTagRec typeTagBcs 0).1

-- ============================================================================
-- Coin Deny List v2 (`zui/src/exec/ptb/deny.zig`)
-- ============================================================================

structure DenyPair where
  tyStr : String
  owner : ByteArray
  deriving Inhabited

private def denyPairLt (a b : DenyPair) : Bool :=
  if a.tyStr == b.tyStr then bytesLt a.owner b.owner
  else bytesLt a.tyStr.toUTF8 b.tyStr.toUTF8

private def addDenyPairUnique (arr : Array DenyPair) (tyStr : String) (owner : ByteArray) : Array DenyPair := Id.run do
  for i in [0:arr.size] do
    if arr[i]!.tyStr == tyStr && bytesEq arr[i]!.owner owner then return arr
  return arr.push ⟨tyStr, owner⟩

private def sortDenyPairs (arr0 : Array DenyPair) : Array DenyPair := Id.run do
  let mut arr := arr0
  for i in [1:arr.size] do
    let key := arr[i]!
    let mut j := i
    while j > 0 && denyPairLt key arr[j - 1]! do
      arr := arr.set! j arr[j - 1]!
      j := j - 1
    arr := arr.set! j key
  return arr

private def denyFieldId (parent keyTypeBcs key : ByteArray) : ByteArray :=
  let pre := Fast.push64 ((ByteArray.empty.push 0xf0) ++ parent) key.size.toUInt64
  Blake2b.hash256 (pre ++ key ++ keyTypeBcs)

private def denyMoveContents (objs : ObjectTable) (id : ByteArray) : Option ByteArray :=
  match objs.getLatest id with
  | none => none
  | some raw =>
    match ObjectView.parse raw with
    | none => none
    | some v => if v.isPackage then none else some v.contents

private def denyConfigOf (objs : ObjectTable) (tyStr : String) : Option ByteArray :=
  let tyBytes := tyStr.toUTF8
  let key := pushBytes (Fast.push64 ByteArray.empty 0) tyBytes
  let innerTag := structTagBcs idSuiFramework "deny_list" "ConfigKey" #[]
  let keyType := structTagBcs idSuiFramework "dynamic_object_field" "Wrapper" #[innerTag]
  let fid := denyFieldId idDenyList keyType key
  match denyMoveContents objs fid with
  | none => none
  | some c =>
    if c.size != 32 + key.size + 32 then none
    else if !(Fast.sameAt c 32 key 0 key.size) then none
    else some (c.extract (32 + key.size) (32 + key.size + 32))

private def readBoolOptAt (b : ByteArray) (pos : Nat) : Option (Option Bool × Nat) :=
  if pos >= b.size then none
  else
    let tag := b[pos]!
    if tag == 0 then some (none, pos + 1)
    else if tag == 1 then
      if pos + 1 >= b.size then none
      else
        let v := b[pos + 1]!
        if v > 1 then none else some (some (v == 1), pos + 2)
    else none

private def denySetting (objs : ObjectTable) (configId : ByteArray) (keyName : String)
    (key : ByteArray) (epoch : UInt64) : Bool :=
  let keyType := structTagBcs idSuiFramework "deny_list" keyName #[]
  let fid := denyFieldId configId keyType key
  match denyMoveContents objs fid with
  | none => false
  | some c =>
    let off := 32 + key.size
    if c.size < off + 1 || !(Fast.sameAt c 32 key 0 key.size) then false
    else
      let has := c[off]!
      if has == 0 then false
      else if has != 1 || c.size < off + 9 then false
      else
        let newerEpoch := Fast.le64 c (off + 1)
        match readBoolOptAt c (off + 9) with
        | none => false
        | some (newerOpt, p1) =>
          match readBoolOptAt c p1 with
          | none => false
          | some (olderOpt, p2) =>
            if p2 != c.size then false
            else
              let chosen := if epoch > newerEpoch then newerOpt else olderOpt
              match chosen with
              | some b => b
              | none => false

def checkCoinDenyListV2 (objs : ObjectTable) (epoch : UInt64) (pairs0 : Array DenyPair) : Option ExecutionErrorKind := Id.run do
  if pairs0.size == 0 then return none
  let pairs := sortDenyPairs pairs0
  let mut i : Nat := 0
  while i < pairs.size do
    let ty := pairs[i]!.tyStr
    let mut j := i
    while j < pairs.size && pairs[j]!.tyStr == ty do
      j := j + 1
    match denyConfigOf objs ty with
    | none => ()
    | some cfgId =>
      if denySetting objs cfgId "GlobalPauseKey" (ByteArray.empty.push 0) epoch then
        return some (.coinTypeGlobalPause ty)
      for k in [i:j] do
        let addr := pairs[k]!.owner
        if denySetting objs cfgId "AddressKey" addr epoch then
          return some (.addressDeniedForCoin addr ty)
    i := j
  return none

-- ============================================================================
-- Package Upgrade Compatibility (`zui/src/exec/ptb/compat.zig`)
-- ============================================================================

def UPGRADE_COMPATIBLE : UInt8 := 0
def UPGRADE_ADDITIVE : UInt8 := 128
def UPGRADE_DEP_ONLY : UInt8 := 192

private def natArrEq (a b : Array Nat) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if a[i]! != b[i]! then return false
  return true

private def cmSelfName (m : CompiledModule) : String :=
  if m.selfModuleHandleIdx < m.moduleHandles.size then
    let mh := m.moduleHandles[m.selfModuleHandleIdx]!
    if mh.name < m.identifiers.size then String.fromUTF8! m.identifiers[mh.name]! else ""
  else ""

private def cmSelfAddr (m : CompiledModule) : ByteArray :=
  if m.selfModuleHandleIdx < m.moduleHandles.size then
    let mh := m.moduleHandles[m.selfModuleHandleIdx]!
    if mh.address < m.addressIdentifiers.size then m.addressIdentifiers[mh.address]! else zero32
  else zero32

private def cmIdent (m : CompiledModule) (i : Nat) : ByteArray :=
  if i < m.identifiers.size then m.identifiers[i]! else ByteArray.empty

private def cmDtKeyEq (ma : CompiledModule) (ha : Nat) (mb : CompiledModule) (hb : Nat) : Bool :=
  let dha := ma.datatypeHandles[ha]!
  let dhb := mb.datatypeHandles[hb]!
  let mha := ma.moduleHandles[dha.module]!
  let mhb := mb.moduleHandles[dhb.module]!
  bytesEq ma.addressIdentifiers[mha.address]! mb.addressIdentifiers[mhb.address]! &&
  bytesEq (cmIdent ma mha.name) (cmIdent mb mhb.name) &&
  bytesEq (cmIdent ma dha.name) (cmIdent mb dhb.name)

private def cmTokEq (ma : CompiledModule) (a : SignatureToken) (mb : CompiledModule) (b : SignatureToken) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    let x := a[i]!; let y := b[i]!
    if x.tag != y.tag || x.arity != y.arity then return false
    if x.tag == TokenTag.datatype || x.tag == TokenTag.datatypeInstantiation then
      if !(cmDtKeyEq ma x.idx mb y.idx) then return false
    else if x.tag == TokenTag.typeParameter then
      if x.idx != y.idx then return false
  return true

private def cmSigEq (ma : CompiledModule) (a : Array SignatureToken) (mb : CompiledModule) (b : Array SignatureToken) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if !(cmTokEq ma a[i]! mb b[i]!) then return false
  return true

private def cmOptSigEq (ma : CompiledModule) (a : Option Nat) (mb : CompiledModule) (b : Option Nat) : Bool :=
  let sa : Array SignatureToken := match a with | some i => ma.signatures[i]! | none => #[]
  let sb : Array SignatureToken := match b with | some i => mb.signatures[i]! | none => #[]
  cmSigEq ma sa mb sb

private def cmFieldsEq (ma : CompiledModule) (a : Array FieldDefinition) (mb : CompiledModule) (b : Array FieldDefinition) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    let x := a[i]!; let y := b[i]!
    if !(bytesEq (cmIdent ma x.name) (cmIdent mb y.name)) then return false
    if !(cmTokEq ma x.signature mb y.signature) then return false
  return true

private def cmTypeParamsCompat (a b : Array DatatypeTyParameter) (exact : Bool) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    let x := a[i]!; let y := b[i]!
    if x.isPhantom != y.isPhantom then return false
    if exact then
      if x.constraints != y.constraints then return false
    else
      -- New constraints must be a subset of old constraints (can only weaken)
      if !(AbilitySet.isSubset y.constraints x.constraints) then return false
  return true

private def cmAbilitiesCompat (a b : AbilitySet) (exact : Bool) : Bool :=
  if exact then a == b else AbilitySet.isSubset a b

private def cmFindStruct (m : CompiledModule) (name : ByteArray) : Option Nat := Id.run do
  for i in [0:m.structDefs.size] do
    let dh := m.datatypeHandles[m.structDefs[i]!.structHandle]!
    if bytesEq (cmIdent m dh.name) name then return some i
  return none

private def cmFindEnum (m : CompiledModule) (name : ByteArray) : Option Nat := Id.run do
  for i in [0:m.enumDefs.size] do
    let dh := m.datatypeHandles[m.enumDefs[i]!.enumHandle]!
    if bytesEq (cmIdent m dh.name) name then return some i
  return none

private def cmFindFunc (m : CompiledModule) (name : ByteArray) : Option Nat := Id.run do
  for i in [0:m.functionDefs.size] do
    let fh := m.functionHandles[m.functionDefs[i]!.function]!
    if bytesEq (cmIdent m fh.name) name then return some i
  return none

private def cmStructFields (m : CompiledModule) (defIdx : Nat) : Array FieldDefinition :=
  m.structDefs[defIdx]!.fields

private def cmNormOp (op : Opcode) : Opcode :=
  if op == Opcode.callGeneric then Opcode.call
  else if op == Opcode.packGeneric then Opcode.pack
  else if op == Opcode.unpackGeneric then Opcode.unpack
  else if op == Opcode.mutBorrowFieldGeneric then Opcode.mutBorrowField
  else if op == Opcode.immBorrowFieldGeneric then Opcode.immBorrowField
  else if op == Opcode.packVariantGeneric then Opcode.packVariant
  else if op == Opcode.unpackVariantGeneric then Opcode.unpackVariant
  else if op == Opcode.unpackVariantGenericImmRef then Opcode.unpackVariantImmRef
  else if op == Opcode.unpackVariantGenericMutRef then Opcode.unpackVariantMutRef
  else op

private def cmInstrEq (ma : CompiledModule) (fa : FunctionDefinition) (a : Bytecode)
    (mb : CompiledModule) (fb : FunctionDefinition) (b : Bytecode) : Bool :=
  let op := cmNormOp a.op
  if op != cmNormOp b.op then false
  else if op == Opcode.brTrue || op == Opcode.brFalse || op == Opcode.branch ||
          op == Opcode.copyLoc || op == Opcode.moveLoc || op == Opcode.stLoc ||
          op == Opcode.mutBorrowLoc || op == Opcode.immBorrowLoc then
    a.idx == b.idx
  else if op == Opcode.ldU8 || op == Opcode.ldU16 || op == Opcode.ldU32 || op == Opcode.ldU64 then
    a.imm == b.imm
  else if op == Opcode.ldU128 || op == Opcode.ldU256 then
    bytesEq ma.wide[a.imm.toNat]! mb.wide[b.imm.toNat]!
  else if op == Opcode.ldConst then
    let x := ma.constantPool[a.idx]!; let y := mb.constantPool[b.idx]!
    cmTokEq ma x.type_ mb y.type_ && bytesEq x.data y.data
  else if op == Opcode.call then
    let (haIdx, sa) := if a.op == Opcode.callGeneric then
      let fi := ma.functionInstantiations[a.idx]!; (fi.handle, some fi.typeParameters)
      else (a.idx, none)
    let (hbIdx, sb) := if b.op == Opcode.callGeneric then
      let fi := mb.functionInstantiations[b.idx]!; (fi.handle, some fi.typeParameters)
      else (b.idx, none)
    let ha := ma.functionHandles[haIdx]!; let hb := mb.functionHandles[hbIdx]!
    let mha := ma.moduleHandles[ha.module]!; let mhb := mb.moduleHandles[hb.module]!
    bytesEq ma.addressIdentifiers[mha.address]! mb.addressIdentifiers[mhb.address]! &&
    bytesEq (cmIdent ma mha.name) (cmIdent mb mhb.name) &&
    bytesEq (cmIdent ma ha.name) (cmIdent mb hb.name) &&
    cmOptSigEq ma sa mb sb
  else if op == Opcode.pack || op == Opcode.unpack then
    let (da, sa) := if a.op == Opcode.packGeneric || a.op == Opcode.unpackGeneric then
      let si := ma.structDefInstantiations[a.idx]!; (si.def_, some si.typeParameters)
      else (a.idx, none)
    let (db, sb) := if b.op == Opcode.packGeneric || b.op == Opcode.unpackGeneric then
      let si := mb.structDefInstantiations[b.idx]!; (si.def_, some si.typeParameters)
      else (b.idx, none)
    let na := cmIdent ma ma.datatypeHandles[ma.structDefs[da]!.structHandle]!.name
    let nb := cmIdent mb mb.datatypeHandles[mb.structDefs[db]!.structHandle]!.name
    bytesEq na nb && cmOptSigEq ma sa mb sb
  else if op == Opcode.mutBorrowField || op == Opcode.immBorrowField then
    let (ha, sa) := if a.op == Opcode.mutBorrowFieldGeneric || a.op == Opcode.immBorrowFieldGeneric then
      let fi := ma.fieldInstantiations[a.idx]!; (fi.handle, some fi.typeParameters)
      else (a.idx, none)
    let (hb, sb) := if b.op == Opcode.mutBorrowFieldGeneric || b.op == Opcode.immBorrowFieldGeneric then
      let fi := mb.fieldInstantiations[b.idx]!; (fi.handle, some fi.typeParameters)
      else (b.idx, none)
    let fha := ma.fieldHandles[ha]!; let fhb := mb.fieldHandles[hb]!
    let ona := cmIdent ma ma.datatypeHandles[ma.structDefs[fha.owner]!.structHandle]!.name
    let onb := cmIdent mb mb.datatypeHandles[mb.structDefs[fhb.owner]!.structHandle]!.name
    let ffa := cmStructFields ma fha.owner; let ffb := cmStructFields mb fhb.owner
    bytesEq ona onb && fha.field < ffa.size && fhb.field < ffb.size &&
    bytesEq (cmIdent ma ffa[fha.field]!.name) (cmIdent mb ffb[fhb.field]!.name) &&
    cmOptSigEq ma sa mb sb
  else if op == Opcode.vecPack || op == Opcode.vecUnpack then
    a.imm == b.imm && cmTokEq ma ma.signatures[a.idx]![0]! mb mb.signatures[b.idx]![0]!
  else if op == Opcode.vecLen || op == Opcode.vecImmBorrow || op == Opcode.vecMutBorrow ||
          op == Opcode.vecPushBack || op == Opcode.vecPopBack || op == Opcode.vecSwap then
    cmTokEq ma ma.signatures[a.idx]![0]! mb mb.signatures[b.idx]![0]!
  else if op == Opcode.packVariant || op == Opcode.unpackVariant ||
          op == Opcode.unpackVariantImmRef || op == Opcode.unpackVariantMutRef then
    let (da, va, sa) :=
      if a.op == Opcode.packVariantGeneric || a.op == Opcode.unpackVariantGeneric ||
         a.op == Opcode.unpackVariantGenericImmRef || a.op == Opcode.unpackVariantGenericMutRef then
        let vih := ma.variantInstantiationHandles[a.idx]!
        let ei := ma.enumDefInstantiations[vih.enumDef]!
        (ei.def_, vih.variant, some ei.typeParameters)
      else
        let vh := ma.variantHandles[a.idx]!
        (vh.enumDef, vh.variant, none)
    let (db, vb, sb) :=
      if b.op == Opcode.packVariantGeneric || b.op == Opcode.unpackVariantGeneric ||
         b.op == Opcode.unpackVariantGenericImmRef || b.op == Opcode.unpackVariantGenericMutRef then
        let vih := mb.variantInstantiationHandles[b.idx]!
        let ei := mb.enumDefInstantiations[vih.enumDef]!
        (ei.def_, vih.variant, some ei.typeParameters)
      else
        let vh := mb.variantHandles[b.idx]!
        (vh.enumDef, vh.variant, none)
    let ena := cmIdent ma ma.datatypeHandles[ma.enumDefs[da]!.enumHandle]!.name
    let enb := cmIdent mb mb.datatypeHandles[mb.enumDefs[db]!.enumHandle]!.name
    let vna := cmIdent ma ma.enumDefs[da]!.variants[va]!.variantName
    let vnb := cmIdent mb mb.enumDefs[db]!.variants[vb]!.variantName
    bytesEq ena enb && bytesEq vna vnb && cmOptSigEq ma sa mb sb
  else if op == Opcode.variantSwitch then
    match fa.code, fb.code with
    | some ca, some cb =>
      let ja := ca.jumpTables[a.idx]!
      let jb := cb.jumpTables[b.idx]!
      let ena := cmIdent ma ma.datatypeHandles[ma.enumDefs[ja.headEnum]!.enumHandle]!.name
      let enb := cmIdent mb mb.datatypeHandles[mb.enumDefs[jb.headEnum]!.enumHandle]!.name
      bytesEq ena enb && natArrEq ja.offsets jb.offsets
    | _, _ => false
  else true

private def cmFriendsEq (ma mb : CompiledModule) (exact : Bool) : Bool := Id.run do
  -- `exact`: same set of friend modules; `!exact`: ma.friends subset of mb.friends
  if exact && ma.friendDecls.size != mb.friendDecls.size then return false
  for i in [0:ma.friendDecls.size] do
    let fa := ma.friendDecls[i]!
    let addrA := ma.addressIdentifiers[fa.address]!
    let nameA := cmIdent ma fa.name
    let mut found := false
    for j in [0:mb.friendDecls.size] do
      let fb := mb.friendDecls[j]!
      if bytesEq addrA mb.addressIdentifiers[fb.address]! && bytesEq nameA (cmIdent mb fb.name) then
        found := true; break
    if !found then return false
  return true

private def cmModuleCompatible (cur new : CompiledModule) : Bool := Id.run do
  -- Structs: every old struct must exist in new with EXACT abilities, type params, and fields
  for i in [0:cur.structDefs.size] do
    let sOld := cur.structDefs[i]!
    let dhOld := cur.datatypeHandles[sOld.structHandle]!
    let name := cmIdent cur dhOld.name
    match cmFindStruct new name with
    | none => return false
    | some ni =>
      let sNew := new.structDefs[ni]!
      let dhNew := new.datatypeHandles[sNew.structHandle]!
      if !(cmAbilitiesCompat dhOld.abilities dhNew.abilities true) then return false
      if !(cmTypeParamsCompat dhOld.typeParameters dhNew.typeParameters true) then return false
      if !(cmFieldsEq cur sOld.fields new sNew.fields) then return false
  -- Enums: every old enum must exist in new, EXACT abilities/tparams/variants (no new variants!)
  for i in [0:cur.enumDefs.size] do
    let eOld := cur.enumDefs[i]!
    let dhOld := cur.datatypeHandles[eOld.enumHandle]!
    let name := cmIdent cur dhOld.name
    match cmFindEnum new name with
    | none => return false
    | some ni =>
      let eNew := new.enumDefs[ni]!
      let dhNew := new.datatypeHandles[eNew.enumHandle]!
      if !(cmAbilitiesCompat dhOld.abilities dhNew.abilities true) then return false
      if !(cmTypeParamsCompat dhOld.typeParameters dhNew.typeParameters true) then return false
      if eNew.variants.size != eOld.variants.size then return false
      for vi in [0:eOld.variants.size] do
        let vo := eOld.variants[vi]!; let vn := eNew.variants[vi]!
        if !(bytesEq (cmIdent cur vo.variantName) (cmIdent new vn.variantName)) then return false
        if !(cmFieldsEq cur vo.fields new vn.fields) then return false
  -- Functions: public functions must remain public with matching signature & weakened/equal constraints (entry ignored)
  for i in [0:cur.functionDefs.size] do
    let fOld := cur.functionDefs[i]!
    let fhOld := cur.functionHandles[fOld.function]!
    let isPub := fOld.visibility == Visibility.publicVis
    if !isPub then continue
    let name := cmIdent cur fhOld.name
    match cmFindFunc new name with
    | none => return false
    | some ni =>
      let fNew := new.functionDefs[ni]!
      let fhNew := new.functionHandles[fNew.function]!
      if fNew.visibility != Visibility.publicVis then return false
      if fhOld.typeParameters.size != fhNew.typeParameters.size then return false
      for ti in [0:fhOld.typeParameters.size] do
        if !(AbilitySet.isSubset fhNew.typeParameters[ti]! fhOld.typeParameters[ti]!) then return false
      if !(cmSigEq cur cur.signatures[fhOld.parameters]! new new.signatures[fhNew.parameters]!) then return false
      if !(cmSigEq cur cur.signatures[fhOld.return_]! new new.signatures[fhNew.return_]!) then return false
  return true

private def cmModuleInclusion (cur new : CompiledModule) (exact : Bool) : Bool := Id.run do
  -- `exact = true` => DEP_ONLY; `exact = false` => ADDITIVE
  if exact then
    if cur.structDefs.size != new.structDefs.size then return false
    if cur.enumDefs.size != new.enumDefs.size then return false
    if cur.functionDefs.size != new.functionDefs.size then return false
  if !(cmFriendsEq cur new exact) then return false
  -- Structs
  for i in [0:cur.structDefs.size] do
    let sOld := cur.structDefs[i]!
    let dhOld := cur.datatypeHandles[sOld.structHandle]!
    match cmFindStruct new (cmIdent cur dhOld.name) with
    | none => return false
    | some ni =>
      let sNew := new.structDefs[ni]!
      let dhNew := new.datatypeHandles[sNew.structHandle]!
      if !(cmAbilitiesCompat dhOld.abilities dhNew.abilities true) then return false
      if !(cmTypeParamsCompat dhOld.typeParameters dhNew.typeParameters true) then return false
      if !(cmFieldsEq cur sOld.fields new sNew.fields) then return false
  -- Enums
  for i in [0:cur.enumDefs.size] do
    let eOld := cur.enumDefs[i]!
    let dhOld := cur.datatypeHandles[eOld.enumHandle]!
    match cmFindEnum new (cmIdent cur dhOld.name) with
    | none => return false
    | some ni =>
      let eNew := new.enumDefs[ni]!
      let dhNew := new.datatypeHandles[eNew.enumHandle]!
      if !(cmAbilitiesCompat dhOld.abilities dhNew.abilities true) then return false
      if !(cmTypeParamsCompat dhOld.typeParameters dhNew.typeParameters true) then return false
      if eOld.variants.size != eNew.variants.size then return false
      for vi in [0:eOld.variants.size] do
        let vo := eOld.variants[vi]!; let vn := eNew.variants[vi]!
        if !(bytesEq (cmIdent cur vo.variantName) (cmIdent new vn.variantName)) then return false
        if !(cmFieldsEq cur vo.fields new vn.fields) then return false
  -- Functions (must match visibility, isEntry, signature, locals, and exact bytecode!)
  for i in [0:cur.functionDefs.size] do
    let fOld := cur.functionDefs[i]!
    let fhOld := cur.functionHandles[fOld.function]!
    match cmFindFunc new (cmIdent cur fhOld.name) with
    | none => return false
    | some ni =>
      let fNew := new.functionDefs[ni]!
      let fhNew := new.functionHandles[fNew.function]!
      if fOld.visibility != fNew.visibility || fOld.isEntry != fNew.isEntry || fOld.isNative != fNew.isNative then
        return false
      if !(natArrEq fhOld.typeParameters fhNew.typeParameters) then return false
      if !(cmSigEq cur cur.signatures[fhOld.parameters]! new new.signatures[fhNew.parameters]!) then return false
      if !(cmSigEq cur cur.signatures[fhOld.return_]! new new.signatures[fhNew.return_]!) then return false
      match fOld.code, fNew.code with
      | some co, some cn =>
        if !(cmSigEq cur cur.signatures[co.locals]! new new.signatures[cn.locals]!) then return false
        if co.code.size != cn.code.size then return false
        for pc in [0:co.code.size] do
          if !(cmInstrEq cur fOld co.code[pc]! new fNew cn.code[pc]!) then return false
      | none, none => ()
      | _, _ => return false
  return true

def checkUpgradeCompatibility (existing upgrading : Array CompiledModule) (policy : UInt8) : Option PackageUpgradeError := Id.run do
  if policy != UPGRADE_COMPATIBLE && policy != UPGRADE_ADDITIVE && policy != UPGRADE_DEP_ONLY then
    return some (.unknownUpgradePolicy policy)
  if policy == UPGRADE_DEP_ONLY && existing.size != upgrading.size then
    return some .incompatibleUpgrade
  for i in [0:existing.size] do
    let cur := existing[i]!
    let cName := cmSelfName cur
    let mut foundNew : Option CompiledModule := none
    for j in [0:upgrading.size] do
      if cmSelfName upgrading[j]! == cName then
        foundNew := some upgrading[j]!; break
    match foundNew with
    | none => return some .incompatibleUpgrade
    | some nw =>
      let ok :=
        if policy == UPGRADE_COMPATIBLE then cmModuleCompatible cur nw
        else if policy == UPGRADE_ADDITIVE then cmModuleInclusion cur nw false
        else cmModuleInclusion cur nw true
      if !ok then return some .incompatibleUpgrade
  return none

-- ============================================================================
-- Helper: Module Digest, BCS Map Name Order, Accumulator ID
-- ============================================================================

private def deriveFreshId (txDigest : ByteArray) (n : UInt64) : ByteArray :=
  let pre := (ByteArray.emptyWithCapacity 41).push 0xf1
  Blake2b.hash256 (Fast.push64 (pre ++ txDigest) n)

/-- BCS order of `BTreeMap<String, _>`: compare ULEB128 length prefixes then UTF-8 bytes. -/
private def bcsNameLt (a b : String) : Bool :=
  let pa := pushUleb ByteArray.empty a.toUTF8.size
  let pb := pushUleb ByteArray.empty b.toUTF8.size
  if bytesEq pa pb then bytesLt a.toUTF8 b.toUTF8 else bytesLt pa pb

/-- `MovePackage::compute_digest_for_modules_and_deps(modules, deps)` (exact Sui formula):
BLAKE2b-256 of sorted 32-byte digests of each module + each dependency ID. -/
def computePackageDigest (modules : Array ByteArray) (deps : Array ByteArray) : ByteArray := Id.run do
  let mut items : Array ByteArray := Array.emptyWithCapacity (modules.size + deps.size)
  for i in [0:modules.size] do
    items := items.push (Blake2b.hash256 modules[i]!)
  for i in [0:deps.size] do
    items := items.push deps[i]!
  let sorted := Move.ObjectRuntime.sortIds items
  let mut buf := ByteArray.emptyWithCapacity (sorted.size * 32)
  for i in [0:sorted.size] do
    buf := buf ++ sorted[i]!
  return Blake2b.hash256 buf

private def balanceAccumulatorId (addr : ByteArray) : ByteArray :=
  let key := structTagBcs idSuiFramework "accumulator" "Key" #[suiBalanceTagBcs]
  let pre := Fast.push64 ((ByteArray.empty.push 0xf0) ++ idAccumulatorRoot) 32
  Blake2b.hash256 (pre ++ addr ++ key)

private def setCoinValueContents (contents : ByteArray) (val : UInt64) : ByteArray :=
  Fast.push64 (contents.extract 0 32) val

private def getCoinValueContents (contents : ByteArray) : UInt64 :=
  if contents.size >= 40 then Fast.le64 contents 32 else 0

private def isCoinTypeTag (typeTagBcs : ByteArray) : Option ByteArray :=
  let p := parseStructTypeTag typeTagBcs
  if p.ok && bytesEq p.addr idSuiFramework && p.modName == "coin" && p.name == "Coin" && p.typeArgs.size == 1 then
    some p.typeArgs[0]!
  else none

private def isBalanceTypeTag (typeTagBcs : ByteArray) : Option ByteArray :=
  let p := parseStructTypeTag typeTagBcs
  if p.ok && bytesEq p.addr idSuiFramework && p.modName == "balance" && p.name == "Balance" && p.typeArgs.size == 1 then
    some p.typeArgs[0]!
  else none

private def isTxContextRT (l : Loader) (t : RuntimeType) : Bool :=
  let inner := rtStripRef t
  if inner.size == 0 || inner[0]!.tag != RTTag.datatype then false
  else
    let dt := l.datatypes[inner[0]!.idx]!
    let m := l.modules[dt.modId]!
    let p := l.packages[m.pkgId]!
    bytesEq p.originalId idSuiFramework && m.name == "tx_context" && dt.name == "TxContext"

private def isReceivingRT (l : Loader) (t : RuntimeType) : Option RuntimeType :=
  if t.size == 0 || t[0]!.tag != RTTag.datatype || t[0]!.arity != 1 then none
  else
    let dt := l.datatypes[t[0]!.idx]!
    let m := l.modules[dt.modId]!
    let p := l.packages[m.pkgId]!
    if bytesEq p.originalId idSuiFramework && m.name == "transfer" && dt.name == "Receiving" then
      let args := rtDatatypeArgs t
      if args.size == 1 then some args[0]! else none
    else none

private def isCoinRT (l : Loader) (t : RuntimeType) : Option RuntimeType :=
  let inner := rtStripRef t
  if inner.size == 0 || inner[0]!.tag != RTTag.datatype || inner[0]!.arity != 1 then none
  else
    let dt := l.datatypes[inner[0]!.idx]!
    let m := l.modules[dt.modId]!
    let p := l.packages[m.pkgId]!
    if bytesEq p.originalId idSuiFramework && m.name == "coin" && dt.name == "Coin" then
      let args := rtDatatypeArgs inner
      if args.size == 1 then some args[0]! else none
    else none

private def rtEq (a b : RuntimeType) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if a[i]!.tag != b[i]!.tag || a[i]!.idx != b[i]!.idx || a[i]!.arity != b[i]!.arity then return false
  return true

/-- Compare two `RuntimeType`s by Move's canonical datatype identity
`(originalId, moduleName, dtName)` so upgraded package versions match types defined in earlier versions. -/
private def rtSameType (l : Loader) (a b : RuntimeType) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    let na := a[i]!
    let nb := b[i]!
    if na.tag != nb.tag || na.arity != nb.arity then return false
    if na.idx != nb.idx then
      if na.tag != RTTag.datatype then return false
      let dta := l.datatypes[na.idx]!
      let dtb := l.datatypes[nb.idx]!
      if dta.name != dtb.name then return false
      let ma := l.modules[dta.modId]!
      let mb := l.modules[dtb.modId]!
      if ma.name != mb.name then return false
      let pa := l.packages[ma.pkgId]!
      let pb := l.packages[mb.pkgId]!
      if !(bytesEq pa.originalId pb.originalId) then return false
  return true

/-- Check whether two PTB command arguments refer to the same slot. -/
private def argAliases (a b : Argument) : Bool :=
  match a, b with
  | .gasCoin, .gasCoin => true
  | .input i, .input j => i == j
  | .result i, .result j => i == j
  | .nestedResult i s1, .nestedResult j s2 => i == j && s1 == s2
  | .result i, .nestedResult j 0 => i == j
  | .nestedResult i 0, .result j => i == j
  | _, _ => false

private def loaderCoversPkgId (l : Loader) (pid : ByteArray) : Bool := Id.run do
  for pi in [0:l.packages.size] do
    let p := l.packages[pi]!
    if bytesEq p.versionId pid || bytesEq p.originalId pid then return true
    for oi in [0:p.typeOrigins.size] do
      if bytesEq p.typeOrigins[oi]!.definingId pid then return true
  return false

/-- Rewrite BCS `TypeInput` struct addresses from `versionId` to canonical `definingId` (if the
package is loaded in `l`), so `parseTypeTagBytes` resolves types named via upgraded package IDs! -/
private partial def normalizeTypeInputBcs (l : Loader) (b : ByteArray) : ByteArray := Id.run do
  if b.size == 0 then return b
  let tag := b[0]!
  if tag == 6 then
    return (ByteArray.empty.push 6) ++ normalizeTypeInputBcs l (b.extract 1 b.size)
  else if tag == 7 then
    let p := parseStructTypeTag b
    if !p.ok then return b
    let mut defAddr := p.addr
    if (l.findDatatypeByDefiningId p.addr p.modName p.name).isNone then
      match l.findPackageId p.addr with
      | some pi =>
        let pkg := l.packages[pi]!
        let mut foundDef := false
        for oi in [0:pkg.typeOrigins.size] do
          let o := pkg.typeOrigins[oi]!
          if o.moduleName == p.modName && o.typeName == p.name then
            defAddr := o.definingId; foundDef := true; break
        if !foundDef then defAddr := pkg.originalId
      | none => ()
    let mut normArgs : Array ByteArray := Array.emptyWithCapacity p.typeArgs.size
    for i in [0:p.typeArgs.size] do
      normArgs := normArgs.push (normalizeTypeInputBcs l p.typeArgs[i]!)
    return structTagBcs defAddr p.modName p.name normArgs
  else
    return b

private def resolveTypeInputBytes (l : Loader) (b : ByteArray) : Option RuntimeType :=
  match parseTypeTagBytes l b with
  | some t => some t
  | none => parseTypeTagBytes l (normalizeTypeInputBcs l b)

/-- Check if a `RuntimeType` is allowed as a `Pure` PTB argument. -/
private partial def isValidPureRT (l : Loader) (t : RuntimeType) : Bool := Id.run do
  if t.size == 0 then return false
  let g := t[0]!.tag
  if g == RTTag.bool || g == RTTag.u8 || g == RTTag.u16 || g == RTTag.u32 ||
     g == RTTag.u64 || g == RTTag.u128 || g == RTTag.u256 || g == RTTag.address then
    return true
  else if g == RTTag.vector then
    return isValidPureRT l (rtSlice t 1 t.size)
  else if g == RTTag.datatype then
    let dt := l.datatypes[t[0]!.idx]!
    let m := l.modules[dt.modId]!
    let p := l.packages[m.pkgId]!
    if bytesEq p.originalId idMoveStdlib then
      if (m.name == "string" && dt.name == "String") || (m.name == "ascii" && dt.name == "String") then
        return true
      if m.name == "option" && dt.name == "Option" then
        let args := rtDatatypeArgs t
        return args.size == 1 && isValidPureRT l args[0]!
    else if bytesEq p.originalId idSuiFramework then
      if m.name == "object" && dt.name == "ID" then return true
    return false
  else return false

/-- Convert a `VmError` into a Sui `ExecutionErrorKind` (matching `run.zig::convertStatus`). -/
private def vmErrToExecKind (l : Loader) (pv : Nat) (err : VmError) : ExecutionErrorKind :=
  if err.major == StatusCode.EXECUTED then .vmInvariantViolation
  else if err.major == StatusCode.OUT_OF_GAS then .insufficientGas
  else if err.major == StatusCode.ABORTED then
    match err.modId with
    | some mid =>
      if err.hasOff && err.hasSub then
        let m := l.modules[mid]!
        let p := l.packages[m.pkgId]!
        let relocate := match Sui.Protocol.lookupFeature pv "resolve_abort_locations_to_package_id" with | some b => b | none => false
        let mAddr := if relocate then p.versionId else p.originalId
        let cm := m.cm
        let fName := if err.offFdef < cm.functionDefs.size then
          some (String.fromUTF8! cm.identifiers[cm.functionHandles[cm.functionDefs[err.offFdef]!.function]!.name]!)
          else none
        .moveAbort ⟨mAddr, m.name, err.offFdef.toUInt16, err.offPc.toUInt16, fName⟩ err.sub
      else .vmInvariantViolation
    | none => .vmInvariantViolation
  else if err.major >= 4000 && err.major < 5000 then
    let locOpt : Option MoveLocation :=
      match err.modId with
      | some mid =>
        let m := l.modules[mid]!
        let p := l.packages[m.pkgId]!
        let cm := m.cm
        let fdef := if err.hasOff then err.offFdef else 0
        let pc := if err.hasOff then err.offPc else 0
        let fName := if fdef < cm.functionDefs.size then
          some (String.fromUTF8! cm.identifiers[cm.functionHandles[cm.functionDefs[fdef]!.function]!.name]!)
          else none
        some ⟨p.originalId, m.name, fdef.toUInt16, pc.toUInt16, fName⟩
      | none => none
    .movePrimitiveRuntimeError locOpt
  else if err.major >= 2000 && err.major < 3000 then
    .vmInvariantViolation
  else
    .vmVerificationOrDeserializationError

-- ============================================================================
-- TemporaryStore for Metered PTB Execution (`zui/src/exec/ptb/root.zig`)
-- ============================================================================

private structure PtbInputEntry where
  id : ByteArray
  view : ObjectView
  ownerBcs : ByteArray
  owner : Move.ObjectRuntime.Owner
  isShared : Bool
  sharedMutable : Bool
  gasSize : UInt64
  deriving Inhabited

private structure PtbWriteEntry where
  id : ByteArray
  header : ByteArray
  contents : ByteArray
  ownerBcs : ByteArray
  storageRebate : UInt64
  bytes : ByteArray
  isPackage : Bool
  pkgView : Option MovePackageView
  deriving Inhabited

private structure PtbAccEntry where
  id : ByteArray
  addr : ByteArray
  typeTagBcs : ByteArray
  isSplit : Bool
  val : AccValue
  deriving Inhabited

private structure PtbLoadedMeta where
  id : ByteArray
  version : UInt64
  digest : ByteArray
  ownerBcs : ByteArray
  rebate : UInt64
  prevTx : ByteArray
  deriving Inhabited

private structure PtbStore where
  pv : Nat
  epoch : UInt64
  txDigest : ByteArray
  sender : ByteArray
  budget : UInt64
  gas : TxGasStatus
  inputs : Array PtbInputEntry
  mutableIds : Array ByteArray
  gasIds : Array ByteArray
  -- Address-balance / ephemeral gas & coin reservations
  payer : Option ByteArray
  abPresent : Bool
  abOwner : ByteArray
  abAmount : UInt64
  totalSmashed : UInt64
  chargeCoin : Option ByteArray
  chargeAddr : ByteArray
  gasless : Bool
  -- Execution results (dropped on rollback)
  written : Array PtbWriteEntry
  modified : Array ByteArray
  created : Array ByteArray
  deleted : Array ByteArray
  acc : Array PtbAccEntry
  ptbAccStart : Nat
  ptbAccEnd : Nat
  events : Array TxEvent
  -- Runtime loaded objects
  loaded : Array PtbLoadedMeta
  -- Per-epoch deny list, implicit system reads & cancelled consensus
  perEpochDenyList : Bool
  clockRead : Option ObjRef
  accRootRead : Option ObjRef
  cancelledShared : Array (ByteArray × UInt8 × UInt64)
  deriving Inhabited

private def idIn (arr : Array ByteArray) (id : ByteArray) : Bool := Id.run do
  for i in [0:arr.size] do
    if bytesEq arr[i]! id then return true
  return false

private def pushUniqueId (arr : Array ByteArray) (id : ByteArray) : Array ByteArray :=
  if idIn arr id then arr else arr.push id

private def PtbStore.findInput (st : PtbStore) (id : ByteArray) : Option Nat := Id.run do
  for i in [0:st.inputs.size] do
    if bytesEq st.inputs[i]!.id id then return some i
  return none

private def PtbStore.findWritten (st : PtbStore) (id : ByteArray) : Option Nat := Id.run do
  for i in [0:st.written.size] do
    if bytesEq st.written[i]!.id id then return some i
  return none

private def PtbStore.findLoaded (st : PtbStore) (id : ByteArray) : Option Nat := Id.run do
  for i in [0:st.loaded.size] do
    if bytesEq st.loaded[i]!.id id then return some i
  return none

private def PtbStore.putWritten (st : PtbStore) (w : PtbWriteEntry) : PtbStore :=
  match st.findWritten w.id with
  | some idx => { st with written := st.written.set! idx w }
  | none => { st with written := st.written.push w }

private def PtbStore.inputAsWrite (inp : PtbInputEntry) : PtbWriteEntry :=
  ⟨inp.id, inp.view.header, inp.view.contents, inp.ownerBcs, inp.view.storageRebate, ByteArray.empty, inp.view.isPackage, none⟩

private def PtbStore.modifiedAt (st : PtbStore) (id : ByteArray) : Option PtbLoadedMeta :=
  if !(idIn st.modified id) then none
  else
    match st.findInput id with
    | some idx =>
      let inp := st.inputs[idx]!
      some ⟨inp.id, inp.view.version, inp.view.digest, inp.ownerBcs, inp.view.storageRebate, inp.view.prevTx⟩
    | none =>
      match st.findLoaded id with
      | some li => some st.loaded[li]!
      | none => none

private def PtbStore.oldRebate (st : PtbStore) (id : ByteArray) : UInt64 :=
  match st.modifiedAt id with
  | some m => m.rebate
  | none => 0

private def PtbStore.smashGas (st0 : PtbStore) : Option PtbStore := Id.run do
  if st0.gasless then return some st0
  let mut st := st0
  let mut total : UInt64 := st.abAmount
  for i in [0:st.gasIds.size] do
    let gid := st.gasIds[i]!
    match st.findInput gid with
    | none => return none
    | some ii =>
      let inp := st.inputs[ii]!
      if inp.view.isPackage || inp.view.moveObjTypeTag != 1 then return none
      let bal := getCoinValueContents inp.view.contents
      let nt := total + bal
      if nt < total then return none
      total := nt
  st := { st with totalSmashed := total }
  match st.payer with
  | some payer =>
    st := { st with chargeCoin := none, chargeAddr := payer }
    for i in [0:st.gasIds.size] do
      let gid := st.gasIds[i]!
      st := { st with modified := pushUniqueId st.modified gid, deleted := pushUniqueId st.deleted gid }
    let deposit := total - st.abAmount
    if deposit != 0 then
      st := { st with acc := st.acc.push ⟨balanceAccumulatorId payer, payer, suiBalanceTagBcs, false, .integer deposit⟩ }
    return some st
  | none =>
    if st.gasIds.size == 0 then return none
    let primary := st.gasIds[0]!
    st := { st with chargeCoin := some primary }
    for i in [1:st.gasIds.size] do
      let gid := st.gasIds[i]!
      st := { st with modified := pushUniqueId st.modified gid, deleted := pushUniqueId st.deleted gid }
    if st.abPresent && st.abAmount != 0 then
      st := { st with acc := st.acc.push ⟨balanceAccumulatorId st.abOwner, st.abOwner, suiBalanceTagBcs, true, .integer st.abAmount⟩ }
    match st.findInput primary with
    | none => return none
    | some pi =>
      let w0 := PtbStore.inputAsWrite st.inputs[pi]!
      let w1 := { w0 with contents := setCoinValueContents w0.contents total }
      st := st.putWritten w1
      st := { st with modified := pushUniqueId st.modified primary }
      return some st

private def PtbStore.ensureActiveInputsMutated (st0 : PtbStore) : PtbStore := Id.run do
  let mut st := st0
  for i in [0:st.mutableIds.size] do
    let mid := st.mutableIds[i]!
    if !(idIn st.modified mid) then
      match st.findInput mid with
      | some ii =>
        st := st.putWritten (PtbStore.inputAsWrite st.inputs[ii]!)
        st := { st with modified := pushUniqueId st.modified mid }
      | none => ()
  return st

private def PtbStore.collectRebateOnly (st0 : PtbStore) : Option PtbStore := Id.run do
  let mut st := st0
  for i in [0:st.modified.size] do
    let mid := st.modified[i]!
    if (st.findWritten mid).isNone then
      let reb := st.oldRebate mid
      let (g1, okOpt) := st.gas.trackStorageMutation mid 0 reb
      if okOpt.isNone then return none
      st := { st with gas := g1 }
  return some st

private def PtbStore.collectStorageAndRebate (st0 : PtbStore) : Option PtbStore := Id.run do
  let mut st := st0
  let mut wsNew : Array PtbWriteEntry := Array.emptyWithCapacity st.written.size
  for i in [0:st.written.size] do
    let w := st.written[i]!
    let sz : UInt64 :=
      if w.isPackage then
        match w.pkgView with | some pv => pkgSizeForGas pv | none => 80 + w.bytes.size.toUInt64
      else moveWriteSizeForGas w.header w.contents
    let reb := st.oldRebate w.id
    let (g1, newRebOpt) := st.gas.trackStorageMutation w.id sz reb
    match newRebOpt with
    | none => return none
    | some nr =>
      st := { st with gas := g1 }
      wsNew := wsNew.push { w with storageRebate := nr }
  st := { st with written := wsNew }
  return st.collectRebateOnly

private def PtbStore.reset (st0 : PtbStore) : Option PtbStore :=
  let st1 := { st0 with
    written := #[], modified := #[], created := #[], deleted := #[],
    acc := #[], ptbAccStart := 0, ptbAccEnd := 0, events := #[],
    gas := st0.gas.resetStorage }
  match st1.smashGas with
  | none => none
  | some st2 => some st2.ensureActiveInputsMutated

private def PtbStore.meterStorage (st0 : PtbStore) : Option (PtbStore × Bool) :=
  let st1 := st0.ensureActiveInputsMutated
  match st1.collectStorageAndRebate with
  | none => none
  | some st2 => some (st2, st2.gas.chargeStorageAndRebate)

private def PtbStore.handleErrorV3 (st0 : PtbStore) : Option PtbStore :=
  match st0.reset with
  | none => none
  | some st1 =>
    match st1.meterStorage with
    | none => none
    | some (st2, ok) =>
      if ok then some st2
      else
        match st2.reset with
        | none => none
        | some st3 =>
          let st4 := { st3 with gas := st3.gas.adjustComputationOnOutOfGas }
          st4.collectRebateOnly

private def PtbStore.applyPayment (st0 : PtbStore) (summary : GasCostSummary) : Option PtbStore :=
  let (isNeg, mag) := summary.netGasSigned
  match st0.chargeCoin with
  | none =>
    if mag == 0 then some st0
    else
      -- net > 0 => Split from payer; net < 0 => Merge to payer
      let isSplit := !isNeg
      some { st0 with acc := st0.acc.push ⟨balanceAccumulatorId st0.chargeAddr, st0.chargeAddr, suiBalanceTagBcs, isSplit, .integer mag⟩ }
  | some coinId =>
    let w0 : Option PtbWriteEntry :=
      match st0.findWritten coinId with
      | some wi => some st0.written[wi]!
      | none =>
        match st0.findInput coinId with
        | some ii => some (PtbStore.inputAsWrite st0.inputs[ii]!)
        | none => none
    match w0 with
    | none => none
    | some w =>
      let bal := getCoinValueContents w.contents
      let newBalOpt : Option UInt64 :=
        if !isNeg then (if bal >= mag then some (bal - mag) else none)
        else (let s := bal + mag; if s < bal then none else some s)
      match newBalOpt with
      | none => none
      | some newBal =>
        let w1 := { w with contents := setCoinValueContents w.contents newBal }
        let st1 := st0.putWritten w1
        some { st1 with modified := pushUniqueId st1.modified coinId }

-- ============================================================================
-- Helper: Extract all package IDs referenced in a TypeInput / Command
-- ============================================================================

private partial def collectTypeTagPackagesRec (b : ByteArray) (pos : Nat) (acc0 : Array ByteArray) : Array ByteArray × Nat := Id.run do
  if pos >= b.size then return (acc0, pos)
  let t := b[pos]!.toNat
  let p := pos + 1
  if t == 6 then
    return collectTypeTagPackagesRec b p acc0
  else if t == 7 then
    if p + 32 > b.size then return (acc0, b.size)
    let addr := b.extract p (p + 32)
    let mut acc := pushUniqueId acc0 addr
    let rMod := readString b (Bcs.start (p + 32))
    let rName := readString b rMod.cur
    let n := Bcs.length b rName.cur
    let mut curPos := n.cur.pos
    for _ in [0:n.val] do
      let (a1, nxt) := collectTypeTagPackagesRec b curPos acc
      acc := a1
      curPos := nxt
    return (acc, curPos)
  else
    return (acc0, p)

private def collectTypeTagPackages (tb : ByteArray) (acc : Array ByteArray) : Array ByteArray :=
  (collectTypeTagPackagesRec tb 0 acc).1

-- ============================================================================
-- Runtime Slot Value Tracking for PTB Execution
-- ============================================================================

private structure PtbSlot where
  hasVal : Bool
  rootIdx : Nat
  ty : RuntimeType
  isObject : Bool
  objId : ByteArray
  objOwner : Move.ObjectRuntime.Owner
  objMutable : Bool
  isSharedByValue : Bool
  isPure : Bool
  pureBytes : ByteArray
  isReceiving : Bool
  recvRef : ObjRef
  isRefVal : Bool
  isMutRef : Bool
  /-- Borrow root origins for reference alias checking: each `UInt64` encodes `(kind << 32) | idx`. -/
  refOrigins : Array UInt64
  moved : Bool
  deriving Inhabited

private def PtbSlot.empty : PtbSlot :=
  ⟨false, 0, #[], false, zero32, .immutable, false, false, false, ByteArray.empty, false, ⟨zero32, 0, zero32⟩, false, false, #[], false⟩

private def u64InArr (arr : Array UInt64) (x : UInt64) : Bool := Id.run do
  for i in [0:arr.size] do
    if arr[i]! == x then return true
  return false

private def u64ArrMerge (a b : Array UInt64) : Array UInt64 := Id.run do
  let mut out := a
  for i in [0:b.size] do
    if !(u64InArr out b[i]!) then out := out.push b[i]!
  return out

private def u64ArrOverlap (a b : Array UInt64) : Bool := Id.run do
  for i in [0:a.size] do
    if u64InArr b a[i]! then return true
  return false

private def cmHasInit (m : CompiledModule) : Bool :=
  (cmFindFunc m "init".toUTF8).isSome

private def argUsesResult (arg : Argument) (rci sub : Nat) : Bool :=
  match arg with
  | .result r => r == rci && sub == 0
  | .nestedResult r s => r == rci && s == sub
  | _ => false

private def cmdUsesResult (cmd : Command) (rci sub : Nat) : Bool := Id.run do
  match cmd with
  | .moveCall _ _ _ _ args =>
    for i in [0:args.size] do if argUsesResult args[i]! rci sub then return true
  | .transferObjects objs rec =>
    if argUsesResult rec rci sub then return true
    for i in [0:objs.size] do if argUsesResult objs[i]! rci sub then return true
  | .splitCoins c amts =>
    if argUsesResult c rci sub then return true
    for i in [0:amts.size] do if argUsesResult amts[i]! rci sub then return true
  | .mergeCoins d srcs =>
    if argUsesResult d rci sub then return true
    for i in [0:srcs.size] do if argUsesResult srcs[i]! rci sub then return true
  | .makeMoveVec _ elems =>
    for i in [0:elems.size] do if argUsesResult elems[i]! rci sub then return true
  | .upgrade _ _ _ tk =>
    if argUsesResult tk rci sub then return true
  | .publish _ _ => ()
  return false

/-- Last command index `>= rci + 1` that uses `(rci, sub)`, or `0` if never used. -/
private def lastUseOfResult (cmds : Array Command) (rci sub : Nat) : Nat := Id.run do
  let mut last : Nat := 0
  for ci in [rci + 1:cmds.size] do
    if cmdUsesResult cmds[ci]! rci sub then last := ci
  return last

-- ============================================================================
-- FundsWithdrawal, Coin-Reservation Types & Post-Execution Conservation Checks
-- (`zui/src/exec/ptb/conservation.zig`, `typing.zig`)
-- ============================================================================

private structure WdInfo where
  inputIdx : Nat
  owner : ByteArray
  amount : UInt64
  innerCoinTypeBcs : ByteArray
  allowance : Option ByteArray
  isCompat : Bool
  accFieldId : ByteArray
  wdTy : RuntimeType
  deriving Inhabited

/-- Collect every struct `TypeTag` sub-expression inside a BCS `TypeTag` / `TypeInput`
(candidate coin types for resolving coin-reservation accumulator IDs). -/
private partial def collectStructTagCandidatesRec (b : ByteArray) (pos : Nat)
    (acc0 : Array ByteArray) : Array ByteArray × Nat := Id.run do
  if pos >= b.size then return (acc0, pos)
  let t := b[pos]!.toNat
  let p := pos + 1
  if t == 6 then
    return collectStructTagCandidatesRec b p acc0
  else if t == 7 then
    let cEnd := Sui.typeTag b (Bcs.start pos)
    if cEnd.err != 0 then return (acc0, b.size)
    let full := b.extract pos cEnd.pos
    let mut acc := acc0
    let mut seen := false
    for i in [0:acc.size] do if bytesEq acc[i]! full then seen := true; break
    if !seen then acc := acc.push full
    if p + 32 > b.size then return (acc, cEnd.pos)
    let rMod := readString b (Bcs.start (p + 32))
    let rName := readString b rMod.cur
    let n := Bcs.length b rName.cur
    let mut curPos := n.cur.pos
    for _ in [0:n.val] do
      let (a1, nxt) := collectStructTagCandidatesRec b curPos acc
      acc := a1
      curPos := nxt
    return (acc, cEnd.pos)
  else
    return (acc0, p)

private def collectStructTagCandidates (tb : ByteArray) (acc : Array ByteArray) : Array ByteArray :=
  (collectStructTagCandidatesRec tb 0 acc).1

private structure AccBudget where
  addr : ByteArray
  balTypeBcs : ByteArray
  amount : UInt64
  deriving Inhabited

private def addAccBudget (list : Array AccBudget) (addr balTypeBcs : ByteArray) (amt : UInt64) : Array AccBudget := Id.run do
  for i in [0:list.size] do
    let b := list[i]!
    if bytesEq b.addr addr && bytesEq b.balTypeBcs balTypeBcs then
      let s := b.amount + amt
      let sat := if s < b.amount then Move.Gas.MAX_U64 else s
      return list.set! i { b with amount := sat }
  return list.push ⟨addr, balTypeBcs, amt⟩

/-- `temporary_store.rs` `compute_input_reservations` (`zui/src/exec/ptb/conservation.zig`). -/
private def computeInputReservations (data : TransactionDataV1) (wds : Array WdInfo)
    (enableGasless : Bool) : Array AccBudget := Id.run do
  let mut list : Array AccBudget := #[]
  for i in [0:wds.size] do
    let w := wds[i]!
    if w.innerCoinTypeBcs.size > 0 then
      let balTy := structTagBcs idSuiFramework "balance" "Balance" #[w.innerCoinTypeBcs]
      list := addAccBudget list w.owner balTy w.amount
  let abGas := data.gasData.payment.size == 0
  let gasless := enableGasless && abGas && data.gasData.price == 0
  if !gasless && abGas then
    list := addAccBudget list data.gasData.owner suiBalanceTagBcs data.gasData.budget
  for gi in [0:data.gasData.payment.size] do
    let r := data.gasData.payment[gi]!
    if isCoinReservationDigest r.digest then
      list := addAccBudget list data.gasData.owner suiBalanceTagBcs (coinReservationAmount r.digest)
  return list

private structure AccNet where
  addr : ByteArray
  balTypeBcs : ByteArray
  mergeSum : Nat
  splitSum : Nat
  ptbSplit : Bool
  ptbMerge : Bool
  deriving Inhabited

/-- `invariants.rs` `check_address_balance_changes` (`zui/src/exec/ptb/conservation.zig`). -/
private def checkAddressBalanceChanges (events : Array PtbAccEntry) (ptbStart ptbEnd : Nat)
    (budgets : Array AccBudget) : Bool := Id.run do
  if events.size == 0 then return true
  let mut nets : Array AccNet := #[]
  for idx in [0:events.size] do
    let ev := events[idx]!
    let isBal := (isBalanceTypeTag ev.typeTagBcs).isSome
    match ev.val with
    | .integer v =>
      if !isBal then continue
      let isPtb := idx >= ptbStart && idx < ptbEnd
      let mut found : Option Nat := none
      for ni in [0:nets.size] do
        if bytesEq nets[ni]!.addr ev.addr && bytesEq nets[ni]!.balTypeBcs ev.typeTagBcs then
          found := some ni; break
      let mut ni : Nat := 0
      match found with
      | some i => ni := i
      | none =>
        nets := nets.push ⟨ev.addr, ev.typeTagBcs, 0, 0, false, false⟩
        ni := nets.size - 1
      let n := nets[ni]!
      if ev.isSplit then
        nets := nets.set! ni { n with splitSum := n.splitSum + v.toNat, ptbSplit := n.ptbSplit || isPtb }
      else
        nets := nets.set! ni { n with mergeSum := n.mergeSum + v.toNat, ptbMerge := n.ptbMerge || isPtb }
    | _ =>
      if isBal then return false
  for ni in [0:nets.size] do
    let n := nets[ni]!
    let mut budgetOpt : Option UInt64 := none
    for bi in [0:budgets.size] do
      let b := budgets[bi]!
      if bytesEq b.addr n.addr && bytesEq b.balTypeBcs n.balTypeBcs then
        budgetOpt := some b.amount; break
    match budgetOpt with
    | some b =>
      if n.splitSum > n.mergeSum then
        let withdrawn := n.splitSum - n.mergeSum
        if withdrawn > b.toNat then return false
    | none =>
      if n.ptbSplit then
        -- Move authorized the PTB's Split against the balance
        ()
      else if n.ptbMerge then
        if n.splitSum > n.mergeSum then return false
      else
        return false
  return true

/-- `invariants.rs` `check_sui_conserved` (`simple_conservation_checks`). -/
private def checkSuiConserved (st : PtbStore) (summary : GasCostSummary) : Bool := Id.run do
  let mut totalIn : Nat := 0
  let mut totalOut : Nat := 0
  for i in [0:st.modified.size] do
    totalIn := totalIn + (st.oldRebate st.modified[i]!).toNat
  for i in [0:st.written.size] do
    totalOut := totalOut + st.written[i]!.storageRebate.toNat
  let rebates : Nat := summary.storageRebate.toNat + summary.nonRefundableStorageFee.toNat
  if summary.storageCost == 0 then
    totalIn == totalOut + rebates
  else
    totalIn == rebates && summary.storageCost.toNat == totalOut

/-- Run a single `ProgrammableTransaction` end-to-end! -/
def executePtb (env : PtbEnv) (txDataRaw : ByteArray) (data : TransactionDataV1)
    (pt : ProgrammableTransaction) (inp : PtbInputs) : PtbOutcome := Id.run do
  let pv := env.pv
  let gc := Sui.Protocol.gasConfig pv
  let ef := Sui.Protocol.execFeatures pv
  let lim := Sui.Protocol.execLimits pv
  let gm := gc.gasModelVersion
  let ev := Move.ObjectRuntime.execVer pv
  let bumpOnly := Sui.Protocol.bumpOnlyEnabled gm
  let gasless := data.gasData.payment.size == 0 && data.gasData.price == 0 && (bumpOnly || gc.enableGasless)
  if data.gasData.price == 0 && !gasless then
    return ptbUnsup "zero gas price"
  let rgpEff : UInt64 := if env.rgp > 0 then env.rgp else 1
  let gasPrice : UInt64 := if gasless then rgpEff else data.gasData.price
  let gasBudget : UInt64 := if gasless then 5000 * rgpEff else data.gasData.budget
  let txDig := match inp.txDigestOverride with | some d => d | none => txDataDigest txDataRaw

  let gasStatus0 := TxGasStatus.initWithBudget pv gasBudget gasPrice env.rgp
  let mut st : PtbStore := ⟨pv, env.epoch, txDig, data.sender, gasBudget, gasStatus0,
    #[], #[], #[], none, false, data.gasData.owner, 0, 0, none, zero32, gasless,
    #[], #[], #[], #[], #[], 0, 0, #[], #[], false, none, none, #[]⟩

  let mut maxVer : UInt64 := 0
  let mut deps : Array ByteArray := #[]
  let mut receivingRefs : Array ObjRef := #[]
  let mut cancelReason : Option UInt64 := none
  let mut cancelledIds : Array ByteArray := #[]
  let mut withdrawals : Array WdInfo := #[]
  let mut missing : MissingDeps := MissingDeps.empty
  let mut missingWhy : String := ""

  -- 1. Load transaction inputs
  -- Track per-input index mapping to PtbStore.inputs / pure / receiving / withdrawal
  let mut inputObjIdx : Array (Option Nat) := Array.replicate pt.inputs.size none
  let mut allPkgIds : Array ByteArray := #[idMoveStdlib, idSuiFramework]

  for ii in [0:pt.inputs.size] do
    match pt.inputs[ii]! with
    | .pure _ => ()
    | .fundsWithdrawal fw =>
      if !ef.enableAccumulators then
        return ptbUnsup "FundsWithdrawal before enable_accumulators"
      let mut wdOwner := data.sender
      let mut wdAllow : Option ByteArray := none
      if fw.withdrawFromTag == 1 then
        if bytesEq data.gasData.owner data.sender then
          return ptbUnsup "sponsor withdrawal without sponsor"
        wdOwner := data.gasData.owner
      else if fw.withdrawFromTag == 2 then
        wdOwner := fw.funder
        wdAllow := some fw.allowance
      else if fw.withdrawFromTag == 3 then
        return ptbUnsup "frozen address withdrawal"
      allPkgIds := collectTypeTagPackages fw.typeTagBcs allPkgIds
      withdrawals := withdrawals.push ⟨ii, wdOwner, fw.reservationAmount, fw.typeTagBcs, wdAllow, false, zero32, #[]⟩
    | .object oa =>
      match oa with
      | .immOrOwned r =>
        if isCoinReservationDigest r.digest then
          if !ef.enableCoinReservationObjRefs then
            return ptbUnsup "coin reservation input before enable_coin_reservation_obj_refs"
          let accId := unmaskCoinReservationId r.id mainnetChainId
          let amt := coinReservationAmount r.digest
          withdrawals := withdrawals.push ⟨ii, data.sender, amt, ByteArray.empty, none, true, accId, #[]⟩
          continue
        match inp.objs.get r.id r.version with
        | none =>
          missing := missing.addObject ⟨r.id, some r.version, r.version, some r.digest⟩
          if missingWhy == "" then missingWhy := "owned/imm input object not available"
        | some raw =>
          match ObjectView.parse raw with
          | none => return ptbUnsup "invalid owned/imm input object"
          | some ov =>
            let ob := ov.ownerBytes
            let own := ov.owner
            let gsz := sizeForGasMetering ov
            if !ov.isPackage && ov.version > maxVer then maxVer := ov.version
            deps := deps.push ov.prevTx
            if !ov.isPackage then
              allPkgIds := collectTypeTagPackages ov.typeTagBcs allPkgIds
            let idx := st.inputs.size
            st := { st with inputs := st.inputs.push ⟨ov.id, ov, ob, own, false, false, gsz⟩ }
            match own with
            | .immutable => ()
            | _ => st := { st with mutableIds := pushUniqueId st.mutableIds ov.id }
            inputObjIdx := inputObjIdx.set! ii (some idx)
      | .shared sid _ mutab =>
        -- Check if cancelled in hints
        let mut isCanc := false
        for ci in [0:inp.hints.cancelledConsensus.size] do
          let (cid, ckind, cver) := inp.hints.cancelledConsensus[ci]!
          if bytesEq cid sid then
            isCanc := true
            st := { st with cancelledShared := st.cancelledShared.push (cid, ckind, cver) }
            if cver == 0x8000000000000001 || cver == 0x8000000000000002 then
              cancelReason := some cver
              cancelledIds := cancelledIds.push cid
            break
        if isCanc then continue
        if mutab == 2 then return ptbUnsup "non-exclusive write input in user PTB"
        -- Lookup consensus-assigned shared version from hints or latest
        let mut svOpt : Option UInt64 := none
        for vi in [0:inp.hints.inputVersions.size] do
          if bytesEq inp.hints.inputVersions[vi]!.id sid then
            svOpt := some inp.hints.inputVersions[vi]!.version; break
        let rawOpt := match svOpt with
          | some v => inp.objs.get sid v
          | none => inp.objs.getLatest sid
        match rawOpt with
        | none =>
          let expDig := match inp.hints.findInputDigest sid svOpt with
            | some r => some r.digest
            | none => none
          let bound := match svOpt with | some v => v | none => Move.ObjectRuntime.SEQUENCE_NUMBER_MAX
          missing := missing.addObject ⟨sid, svOpt, bound, expDig⟩
          if missingWhy == "" then missingWhy := "shared input object not available"
        | some raw =>
          match ObjectView.parse raw with
          | none => return ptbUnsup "invalid shared input object"
          | some ov =>
            let ob := ov.ownerBytes
            let own := ov.owner
            let gsz := sizeForGasMetering ov
            let isMut := mutab == 1
            if !ov.isPackage && ov.version > maxVer then maxVer := ov.version
            deps := deps.push ov.prevTx
            if !ov.isPackage then
              allPkgIds := collectTypeTagPackages ov.typeTagBcs allPkgIds
            let idx := st.inputs.size
            st := { st with inputs := st.inputs.push ⟨ov.id, ov, ob, own, true, isMut, gsz⟩ }
            if isMut then st := { st with mutableIds := pushUniqueId st.mutableIds ov.id }
            inputObjIdx := inputObjIdx.set! ii (some idx)
      | .receiving r =>
        if r.version > maxVer then maxVer := r.version
        receivingRefs := receivingRefs.push r

  -- 2. Load gas payment coins (concrete coins, coin-reservation refs, and/or pure address-balance gas)
  if gasless then
    st := { st with payer := some data.gasData.owner }
  else
    if data.gasData.payment.size == 0 then
      -- Pure address-balance gas payment
      if !gc.enableAddressBalanceGasPayments then
        return ptbUnsup "address-balance gas payment before feature"
      st := { st with payer := some data.gasData.owner, abPresent := true, abOwner := data.gasData.owner, abAmount := gasBudget }
    else
      for gi in [0:data.gasData.payment.size] do
        let gr := data.gasData.payment[gi]!
        if isCoinReservationDigest gr.digest then
          if !ef.enableCoinReservationObjRefs then
            return ptbUnsup "coin reservation gas payment before feature"
          let amt := coinReservationAmount gr.digest
          let nextAb := st.abAmount + amt
          if nextAb < st.abAmount then
            return ptbUnsup "coin reservation gas overflow"
          st := { st with
            abPresent := true,
            abOwner := data.gasData.owner,
            abAmount := nextAb,
            payer := if gi == 0 then some data.gasData.owner else st.payer }
          continue
        match inp.objs.get gr.id gr.version with
        | none =>
          missing := missing.addObject ⟨gr.id, some gr.version, gr.version, some gr.digest⟩
          if missingWhy == "" then missingWhy := "gas coin object not available"
        | some raw =>
          match ObjectView.parse raw with
          | none => return ptbUnsup "invalid gas coin object"
          | some ov =>
            let ob := ov.ownerBytes
            let own := ov.owner
            let gsz := sizeForGasMetering ov
            if ov.version > maxVer then maxVer := ov.version
            deps := deps.push ov.prevTx
            st := { st with
              inputs := st.inputs.push ⟨ov.id, ov, ob, own, false, false, gsz⟩,
              mutableIds := pushUniqueId st.mutableIds ov.id,
              gasIds := st.gasIds.push ov.id }

  -- 3. Collect command packages & add them to inputs (for package read gas + dependencies)
  for ci in [0:pt.commands.size] do
    match pt.commands[ci]! with
    | .moveCall pkg _ _ tyArgs _ =>
      allPkgIds := pushUniqueId allPkgIds pkg
      for ti in [0:tyArgs.size] do
        allPkgIds := collectTypeTagPackages tyArgs[ti]! allPkgIds
    | .makeMoveVec optTy _ =>
      match optTy with
      | some tb => allPkgIds := collectTypeTagPackages tb allPkgIds
      | none => ()
    | .publish _ pDeps =>
      for di in [0:pDeps.size] do allPkgIds := pushUniqueId allPkgIds pDeps[di]!
    | .upgrade _ pDeps pkgId _ =>
      allPkgIds := pushUniqueId allPkgIds pkgId
      for di in [0:pDeps.size] do allPkgIds := pushUniqueId allPkgIds pDeps[di]!
    | _ => ()

  -- Add command-referenced packages (including type argument packages) to st.inputs (for read gas & deps)
  let mut directCmdPkgs : Array ByteArray := #[]
  for ci in [0:pt.commands.size] do
    match pt.commands[ci]! with
    | .moveCall pkg _ _ tyArgs _ =>
      directCmdPkgs := pushUniqueId directCmdPkgs pkg
      for ti in [0:tyArgs.size] do
        directCmdPkgs := collectTypeTagPackages tyArgs[ti]! directCmdPkgs
    | .makeMoveVec optTy _ =>
      match optTy with
      | some tb => directCmdPkgs := collectTypeTagPackages tb directCmdPkgs
      | none => ()
    | .publish _ pDeps =>
      for di in [0:pDeps.size] do directCmdPkgs := pushUniqueId directCmdPkgs pDeps[di]!
    | .upgrade _ pDeps pkgId _ =>
      directCmdPkgs := pushUniqueId directCmdPkgs pkgId
      for di in [0:pDeps.size] do directCmdPkgs := pushUniqueId directCmdPkgs pDeps[di]!
    | _ => ()

  -- Also collect any missing packages alongside missing inputs so HistoryFetch resolves everything in one batch
  if !missing.isEmpty then
    for pi in [0:allPkgIds.size] do
      let pid := allPkgIds[pi]!
      let mut hasPkg := (env.pkgs.get pid env.epoch).isSome
      if !hasPkg then
        for ei in [0:inp.extraPkgs.size] do
          match ObjectView.parse inp.extraPkgs[ei]! with
          | some v => if v.isPackage && bytesEq v.id pid then hasPkg := true; break
          | none => ()
      if !hasPkg then missing := missing.addPackage pid
    return .unsupported missingWhy missing

  for pi in [0:directCmdPkgs.size] do
    let pid := directCmdPkgs[pi]!
    if (st.findInput pid).isNone then
      let mut rawOpt : Option ByteArray := none
      for ei in [0:inp.extraPkgs.size] do
        match ObjectView.parse inp.extraPkgs[ei]! with
        | some v => if v.isPackage && bytesEq v.id pid then rawOpt := some inp.extraPkgs[ei]!; break
        | none => ()
      if rawOpt.isNone then rawOpt := env.pkgs.get pid env.epoch
      match rawOpt with
      | some praw =>
        match ObjectView.parse praw with
        | some ov =>
          deps := deps.push ov.prevTx
          let gsz := sizeForGasMetering ov
          st := { st with inputs := st.inputs.push ⟨ov.id, ov, ov.ownerBytes, ov.owner, false, false, gsz⟩ }
        | none => ()
      | none => ()

  -- 4. Smash gas coins
  match st.smashGas with
  | none => return ptbUnsup "gas smash failed"
  | some st1 => st := st1

  -- Early IFFW short-circuit (`Outcome::BumpOnly`: no gas, no gas object, mutable inputs bumped)
  let earlyExitIffw := match Sui.Protocol.lookupFeature pv "early_exit_on_iffw" with | some b => b | none => false
  let iffwShortCircuit := inp.insufficientFunds && (bumpOnly || earlyExitIffw)

  -- 5. Pre-execution package publish charge (Protocol 143+) & input object read charging
  let mut execErr : Option (ExecutionErrorKind × Option UInt64) := none
  let mut isMoveAbort := false
  let mut preExecOk := true
  if iffwShortCircuit then
    execErr := some (.insufficientFundsForWithdraw, none)
  else
    if bumpOnly && Sui.Protocol.packagePublishChargeEnabled pv then
      let preCharge := computePublishPreCharge pv pt.commands
      let (gPre, okPre) := st.gas.settlePreExecution preCharge
      st := { st with gas := gPre }
      if !okPre then
        preExecOk := false
        execErr := some (.insufficientGas, none)
    if execErr.isNone then
      if !bumpOnly then
        let mut totalSz : UInt64 := 0
        for i in [0:st.inputs.size] do
          let x := st.inputs[i]!
          if !(isSystemPackage x.id) then totalSz := totalSz + x.gasSize
        let (g1, ok) := st.gas.chargeStorageRead totalSz
        st := { st with gas := g1 }
        if !ok then execErr := some (.insufficientGas, none)
      else
        let mut inIds : Array ByteArray := Array.emptyWithCapacity st.inputs.size
        for i in [0:st.inputs.size] do inIds := inIds.push st.inputs[i]!.id
        let sortedInIds := sortUniqueIds inIds
        for i in [0:sortedInIds.size] do
          let id := sortedInIds[i]!
          if isSystemPackage id then continue
          match st.findInput id with
          | none => ()
          | some ii =>
            let x := st.inputs[ii]!
            let (g1, ok) :=
              if x.view.isPackage then st.gas.chargePackageObjectRead x.gasSize
              else st.gas.chargeStorageRead x.gasSize
            st := { st with gas := g1 }
            if !ok then
              execErr := some (.insufficientGas, none)
              break

  -- Early cancellation errors
  if execErr.isNone then
    match cancelReason with
    | some 0x8000000000000001 =>
      execErr := some (.executionCancelledDueToSharedObjectCongestion cancelledIds, none)
    | some 0x8000000000000002 =>
      execErr := some (.executionCancelledDueToRandomnessUnavailable, none)
    | _ =>
      if inp.insufficientFunds then
        execErr := some (.insufficientFundsForWithdraw, none)

  -- 6. Execute PTB commands via Move VM + ObjectRuntime
  let mut ranPtb := false
  let mut denyPairs : Array DenyPair := #[]
  let mut newPackages : Array (ByteArray × MovePackageView) := #[]

  if execErr.isNone then
    ranPtb := true
    let binCfg := Sui.Protocol.binaryConfig pv none
    -- Load command-referenced packages first (so upgraded versions take precedence over v1
    -- defining IDs referenced by input object TypeTags!), then any remaining type-tag packages.
    let unifyLink := match Sui.Protocol.lookupFeature pv "enable_unified_linkage" with | some b => b | none => false
    let mut cmdRoots : Array ByteArray := #[idMoveStdlib, idSuiFramework]
    for pi in [0:directCmdPkgs.size] do
      cmdRoots := pushUniqueId cmdRoots directCmdPkgs[pi]!
    let (loaderCmd, pkgOk1, missPkgs1) := loadPackageClosureMissing (Loader.init binCfg false false) env.pkgs env.epoch cmdRoots inp.extraPkgs unifyLink
    let mut remRoots : Array ByteArray := #[]
    for pi in [0:allPkgIds.size] do
      let pid := allPkgIds[pi]!
      if !(loaderCoversPkgId loaderCmd pid) then
        remRoots := pushUniqueId remRoots pid
    let (loader0, pkgOk2, missPkgs2) :=
      if remRoots.size == 0 then (loaderCmd, true, #[])
      else loadPackageClosureMissing loaderCmd env.pkgs env.epoch remRoots inp.extraPkgs unifyLink
    let pkgOk := pkgOk1 && pkgOk2
    let mut loader := loader0
    if !pkgOk then
      for mi in [0:missPkgs1.size] do missing := missing.addPackage missPkgs1[mi]!
      for mi in [0:missPkgs2.size] do missing := missing.addPackage missPkgs2[mi]!
      let mut hasPubOrUpg := false
      for ci in [0:pt.commands.size] do
        match pt.commands[ci]! with
        | .publish _ _ => hasPubOrUpg := true
        | .upgrade _ _ _ _ => hasPubOrUpg := true
        | _ => ()
      if hasPubOrUpg && (env.pkgs.get idSuiFramework env.epoch).isSome &&
         (inp.hints.lamportVersion == 0 || inp.hints.failed) then
        execErr := some (.publishUpgradeMissingDependency, none)
      else
        return .unsupported "package not available in cache" missing

    -- Resolve withdrawal runtime types (including compat coin-reservation inner coin types `T`)
    if execErr.isNone && withdrawals.size > 0 then
      -- Build candidate inner coin TypeTag BCS list for compat coin reservations
      let mut candCoinTags : Array ByteArray := #[suiCoinTypeTagBcs]
      let mut hasCompat := false
      for wi in [0:withdrawals.size] do
        if withdrawals[wi]!.isCompat then hasCompat := true; break
      if hasCompat then
        for ci in [0:pt.commands.size] do
          match pt.commands[ci]! with
          | .moveCall _ _ _ tys _ =>
            for ti in [0:tys.size] do
              candCoinTags := collectStructTagCandidates (normalizeTypeInputBcs loader tys[ti]!) candCoinTags
          | .makeMoveVec optTy _ =>
            match optTy with
            | some tb => candCoinTags := collectStructTagCandidates (normalizeTypeInputBcs loader tb) candCoinTags
            | none => ()
          | _ => ()
        for si in [0:st.inputs.size] do
          let ov := st.inputs[si]!.view
          if !ov.isPackage then
            candCoinTags := collectStructTagCandidates ov.typeTagBcs candCoinTags
        for ai in [0:inp.hints.accTypes.size] do
          match isBalanceTypeTag inp.hints.accTypes[ai]! with
          | some innerT => candCoinTags := collectStructTagCandidates innerT candCoinTags
          | none => ()
      for wi in [0:withdrawals.size] do
        let mut wd := withdrawals[wi]!
        if wd.isCompat then
          -- First check if accumulator field object is directly present in inp.objs
          match inp.objs.getLatest wd.accFieldId with
          | some rawAcc =>
            match ObjectView.parse rawAcc with
            | some ovAcc =>
              match ovAcc.parseBalanceAccumulatorField with
              | some (_, balTyBcs, _, _) =>
                match isBalanceTypeTag balTyBcs with
                | some innerT => wd := { wd with innerCoinTypeBcs := innerT }
                | none => ()
              | none => ()
            | none => ()
          | none => ()
          if wd.innerCoinTypeBcs.size == 0 then
            for ci in [0:candCoinTags.size] do
              let cand := candCoinTags[ci]!
              if bytesEq (balanceAccumulatorFieldId wd.owner cand) wd.accFieldId then
                wd := { wd with innerCoinTypeBcs := cand }; break
          if wd.innerCoinTypeBcs.size == 0 then
            return .unsupported "coin reservation of unknown coin type"
              (missing.addObject ⟨wd.accFieldId, none, Move.ObjectRuntime.SEQUENCE_NUMBER_MAX, none⟩)
        let normInner := normalizeTypeInputBcs loader wd.innerCoinTypeBcs
        let balTagBcs := structTagBcs idSuiFramework "balance" "Balance" #[normInner]
        let wdTagBcs := match wd.allowance with
          | none => structTagBcs idSuiFramework "funds_accumulator" "Withdrawal" #[balTagBcs]
          | some _ => structTagBcs idSuiFramework "allowance" "AllowanceWithdrawal" #[balTagBcs]
        match resolveTypeInputBytes loader wdTagBcs with
        | none => return ptbUnsup "failed to load Withdrawal type"
        | some wTy =>
          withdrawals := withdrawals.set! wi { wd with innerCoinTypeBcs := normInner, wdTy := wTy }

    let mut meter := st.gas.meter

    -- Pre-translation, loading & typing metering (static PTB executor: pv >= 104)
    if gc.translationPerCommandBaseCharge.isSome && execErr.isNone then
      let perIn := match gc.translationPerInputBaseCharge with | some v => v | none => 0
      let perPure := match gc.translationPureInputPerByteCharge with | some v => v | none => 0
      let perCmd := match gc.translationPerCommandBaseCharge with | some v => v | none => 0
      let perNode := match gc.translationPerTypeNodeCharge with | some v => v | none => 0
      let perRef := match gc.translationPerReferenceNodeCharge with | some v => v | none => 0
      let perLink := match gc.translationPerLinkageEntryCharge with | some v => v | none => 0
      let inCount : UInt64 := if pt.inputs.size > 0 then pt.inputs.size.toUInt64 else 1
      meter := meter.deductGas (inCount * perIn)
      if meter.ok then
        for ii in [0:pt.inputs.size] do
          match pt.inputs[ii]! with
          | .pure b =>
            let blen : UInt64 := if b.size > 0 then b.size.toUInt64 else 1
            meter := meter.deductGas (blen * perPure)
            if !meter.ok then break
          | _ => ()
      if meter.ok then
        for ci in [0:pt.commands.size] do
          let nArgs : Nat := match pt.commands[ci]! with
            | .moveCall _ _ _ tys args => tys.size + args.size
            | .transferObjects objs _ => objs.size + 1
            | .splitCoins _ amts => amts.size + 1
            | .mergeCoins _ srcs => srcs.size + 1
            | .publish mods deps => mods.size + deps.size
            | .makeMoveVec _ elems => elems.size + 1
            | .upgrade mods deps _ _ => mods.size + deps.size + 2
          let nc : UInt64 := if nArgs > 0 then nArgs.toUInt64 else 1
          meter := meter.deductGas (nc * perCmd)
          if !meter.ok then break
      -- Loading meter: object & withdrawal input type nodes, MoveCall ty_args/params/returns/linkage, MakeMoveVec elemTy
      let mut typingNodes : UInt64 := 0
      let mut typingRefs : UInt64 := 0
      if meter.ok && perNode > 0 then
        for ii in [0:pt.inputs.size] do
          match pt.inputs[ii]! with
          | .object (.immOrOwned ref) =>
            if isCoinReservationDigest ref.digest then
              for wi in [0:withdrawals.size] do
                if withdrawals[wi]!.inputIdx == ii then
                  let t := withdrawals[wi]!.wdTy
                  let nc : UInt64 := if t.size > 0 then t.size.toUInt64 else 1
                  meter := meter.deductGas (nc * perNode)
                  typingNodes := typingNodes + nc
                  break
            else
              match st.findInput ref.id with
              | some si =>
                match parseTypeTagBytes loader st.inputs[si]!.view.typeTagBcs with
                | some t =>
                  let nc : UInt64 := if t.size > 0 then t.size.toUInt64 else 1
                  meter := meter.deductGas (nc * perNode)
                  typingNodes := typingNodes + nc
                | none => ()
              | none => ()
          | .fundsWithdrawal _ =>
            for wi in [0:withdrawals.size] do
              if withdrawals[wi]!.inputIdx == ii then
                let t := withdrawals[wi]!.wdTy
                let nc : UInt64 := if t.size > 0 then t.size.toUInt64 else 1
                meter := meter.deductGas (nc * perNode)
                typingNodes := typingNodes + nc
                break
          | .object (.shared id _ _) =>
            match st.findInput id with
            | some si =>
              match parseTypeTagBytes loader st.inputs[si]!.view.typeTagBcs with
              | some t =>
                let nc : UInt64 := if t.size > 0 then t.size.toUInt64 else 1
                meter := meter.deductGas (nc * perNode)
                typingNodes := typingNodes + nc
              | none => ()
            | none => ()
          | .pure _ =>
            typingNodes := typingNodes + 1
          | .object (.receiving _) =>
            typingNodes := typingNodes + 2
      if meter.ok && (perNode > 0 || perLink > 0) then
        -- Collect per-command call/vec types and linkage entry charges
        for ci in [0:pt.commands.size] do
          match pt.commands[ci]! with
          | .moveCall pkg modName fnName tyArgsBcs args =>
            match loader.findValidPackageId pkg with
            | none => ()
            | some rpid =>
              let origId := loader.packages[rpid]!.originalId
              match loader.resolveFunction rpid origId modName fnName with
              | none => ()
              | some fid =>
                let fn := loader.functions[fid]!
                let mut tArgs : Array RuntimeType := Array.emptyWithCapacity tyArgsBcs.size
                let mut okT := true
                for ti in [0:tyArgsBcs.size] do
                  match resolveTypeInputBytes loader tyArgsBcs[ti]! with
                  | some t => tArgs := tArgs.push t
                  | none => okT := false; break
                if okT then
                  for ti in [0:tArgs.size] do
                    let nc : UInt64 := if tArgs[ti]!.size > 0 then tArgs[ti]!.size.toUInt64 else 1
                    meter := meter.deductGas (nc * perNode)
                    typingNodes := typingNodes + nc
                  for pi in [0:fn.params.size] do
                    match instantiateToken loader fn.modId fn.params[pi]! tArgs with
                    | some t =>
                      let nc : UInt64 := if t.size > 0 then t.size.toUInt64 else 1
                      meter := meter.deductGas (nc * perNode)
                      -- Params appear in call.params AND c.args (except implicit TxContext)
                      typingNodes := typingNodes + nc
                      let isCtx := isTxContextRT loader t
                      if rtIsRef t && !isCtx then typingRefs := typingRefs + 1
                      if !isCtx then
                        typingNodes := typingNodes + nc
                        if rtIsRef t then typingRefs := typingRefs + 1
                    | none => ()
                  for ri in [0:fn.returns.size] do
                    match instantiateToken loader fn.modId fn.returns[ri]! tArgs with
                    | some t =>
                      let nc : UInt64 := if t.size > 0 then t.size.toUInt64 else 1
                      meter := meter.deductGas (nc * perNode)
                      -- Returns appear in call.returns AND c.results
                      typingNodes := typingNodes + nc + nc
                      if rtIsRef t then typingRefs := typingRefs + 2
                    | none => ()
                  let _ := args
          | .makeMoveVec optTyBcs elems =>
            match optTyBcs with
            | some tb =>
              match resolveTypeInputBytes loader tb with
              | some t =>
                let nc : UInt64 := if t.size > 0 then t.size.toUInt64 else 1
                meter := meter.deductGas (nc * perNode)
                typingNodes := typingNodes + nc * (elems.size.toUInt64 + 2) + 1
              | none => ()
            | none => ()
          | .transferObjects objs _ =>
            -- address (1 node) + each object arg (approx 1 node)
            typingNodes := typingNodes + 1 + objs.size.toUInt64
          | .splitCoins _ amts =>
            -- &mut Coin<T> (4 nodes) + amts * u64 (1 node) + Coin<T> result (3 nodes) * amts
            typingNodes := typingNodes + 4 + amts.size.toUInt64 * 4 + 3
            typingRefs := typingRefs + 1
          | .mergeCoins _ srcs =>
            typingNodes := typingNodes + 4 + srcs.size.toUInt64 * 3 + 3
            typingRefs := typingRefs + 1
          | _ => ()
          if !meter.ok then break
        -- Linkage entry charges (one per MoveCall / Publish / Upgrade)
        if meter.ok && perLink > 0 then
          for ci in [0:pt.commands.size] do
            match pt.commands[ci]! with
            | .moveCall pkg _ _ tyArgsBcs _ =>
              -- Compute transitive linkage table size (`withNatives`: 0x1, 0x2, 0x3 + pkg + tyArgs)
              let mut lIds : Array ByteArray := #[idMoveStdlib, idSuiFramework, idSuiSystem, pkg]
              for ti in [0:tyArgsBcs.size] do lIds := collectTypeTagPackages tyArgsBcs[ti]! lIds
              let mut seen : Array ByteArray := #[]
              let mut qi : Nat := 0
              while qi < lIds.size do
                let pid := lIds[qi]!; qi := qi + 1
                if idIn seen pid then continue
                seen := seen.push pid
                match loader.findValidPackageId pid with
                | some lpi =>
                  let lp := loader.packages[lpi]!
                  for li in [0:lp.linkage.size] do
                    let dep := lp.linkage[li]!.versionId
                    if !(idIn seen dep) then lIds := lIds.push dep
                | none => ()
              let lc : UInt64 := seen.size.toUInt64 * perLink
              meter := meter.deductGas (if lc > 0 then lc else 1)
            | .publish _ pDeps =>
              let mut lIds : Array ByteArray := pDeps
              let mut seen : Array ByteArray := #[]
              let mut qi : Nat := 0
              while qi < lIds.size do
                let pid := lIds[qi]!; qi := qi + 1
                if idIn seen pid then continue
                seen := seen.push pid
                match loader.findValidPackageId pid with
                | some lpi =>
                  let lp := loader.packages[lpi]!
                  for li in [0:lp.linkage.size] do
                    let dep := lp.linkage[li]!.versionId
                    if !(idIn seen dep) then lIds := lIds.push dep
                | none => ()
              let lc : UInt64 := seen.size.toUInt64 * perLink
              meter := meter.deductGas (if lc > 0 then lc else 1)
            | .upgrade _ pDeps pkgId _ =>
              let mut lIds : Array ByteArray := pDeps.push pkgId
              let mut seen : Array ByteArray := #[]
              let mut qi : Nat := 0
              while qi < lIds.size do
                let pid := lIds[qi]!; qi := qi + 1
                if idIn seen pid then continue
                seen := seen.push pid
                match loader.findValidPackageId pid with
                | some lpi =>
                  let lp := loader.packages[lpi]!
                  for li in [0:lp.linkage.size] do
                    let dep := lp.linkage[li]!.versionId
                    if !(idIn seen dep) then lIds := lIds.push dep
                | none => ()
              let lc : UInt64 := seen.size.toUInt64 * perLink
              meter := meter.deductGas (if lc > 0 then lc else 1)
            | _ => ()
            if !meter.ok then break
        -- Typing meter totals (node charge + quadratic reference node charge)
        if meter.ok then
          let tn : UInt64 := if typingNodes > 0 then typingNodes else 1
          meter := meter.deductGas (tn * perNode)
          if meter.ok then
            let tr : UInt64 := if typingRefs > 0 then typingRefs else 1
            meter := meter.deductGas ((tr * (tr + 1) / 2) * perRef)
      if !meter.ok then
        execErr := some (.insufficientGas, none)

    -- Initialize Heap, ObjectRuntime, NativeEnv, GasCoin, Input slots, TxContext
    let mut heap := Heap.empty
    let mut rt := ObjectRuntime.empty env.epoch true
    -- Populate ObjectRuntime world objects (children, received, latest/config, balances, clock)
    if inp.objs.idKeys.size <= 4096 then
      for i in [0:inp.objs.idKeys.size] do
        let kid := inp.objs.idKeys[i]!
        let mut picked : Option ByteArray := none
        for ui in [0:inp.unchangedLoaded.size] do
          if bytesEq inp.unchangedLoaded[ui]!.id kid then
            picked := inp.objs.get kid inp.unchangedLoaded[ui]!.version; break
        if picked.isNone then
          for vi in [0:inp.hints.inputVersions.size] do
            if bytesEq inp.hints.inputVersions[vi]!.id kid then
              picked := inp.objs.get kid inp.hints.inputVersions[vi]!.version; break
        if picked.isNone then
          picked := inp.objs.getAtOrBelow kid (if maxVer == 0 then SEQUENCE_NUMBER_MAX else maxVer)
        match picked with
        | some raw =>
          match ObjectView.parse raw with
          | some ov =>
            if !ov.isPackage then
              rt := rt.addWorldObject ov.toStoredObject
              match ov.parseBalanceAccumulatorField with
              | some (bOwn, bTy, bLo, bHi) =>
                rt := rt.addWorldBalance ⟨bOwn, bTy, bLo, bHi⟩
              | none => ()
              if bytesEq ov.id idClock then
                rt := rt.setClockBytes (some ov.contents)
          | none => ()
        | none => ()
    else
      for ui in [0:inp.unchangedLoaded.size] do
        let iv := inp.unchangedLoaded[ui]!
        match inp.objs.get iv.id iv.version with
        | some raw =>
          match ObjectView.parse raw with
          | some ov =>
            if !ov.isPackage then
              rt := rt.addWorldObject ov.toStoredObject
              match ov.parseBalanceAccumulatorField with
              | some (bOwn, bTy, bLo, bHi) => rt := rt.addWorldBalance ⟨bOwn, bTy, bLo, bHi⟩
              | none => ()
          | none => ()
        | none => ()
      for vi in [0:inp.hints.inputVersions.size] do
        let iv := inp.hints.inputVersions[vi]!
        match inp.objs.get iv.id iv.version with
        | some raw =>
          match ObjectView.parse raw with
          | some ov =>
            if !ov.isPackage then
              rt := rt.addWorldObject ov.toStoredObject
              match ov.parseBalanceAccumulatorField with
              | some (bOwn, bTy, bLo, bHi) => rt := rt.addWorldBalance ⟨bOwn, bTy, bLo, bHi⟩
              | none => ()
              if bytesEq ov.id idClock then rt := rt.setClockBytes (some ov.contents)
          | none => ()
        | none => ()
      for ii in [0:pt.inputs.size] do
        match pt.inputs[ii]! with
        | .object (.immOrOwned ref) =>
          match inp.objs.get ref.id ref.version with
          | some raw =>
            match ObjectView.parse raw with
            | some ov => if !ov.isPackage then rt := rt.addWorldObject ov.toStoredObject
            | none => ()
          | none => ()
        | .object (.receiving ref) =>
          match inp.objs.get ref.id ref.version with
          | some raw =>
            match ObjectView.parse raw with
            | some ov => if !ov.isPackage then rt := rt.addWorldObject ov.toStoredObject
            | none => ()
          | none => ()
        | _ => ()
    if inp.objs.latestVals.size <= 4096 then
      for i in [0:inp.objs.latestVals.size] do
        match ObjectView.parse inp.objs.latestVals[i]! with
        | some ov =>
          if !ov.isPackage then
            rt := rt.addWorldObject ov.toStoredObject
            match ov.parseBalanceAccumulatorField with
            | some (bOwn, bTy, bLo, bHi) => rt := rt.addWorldBalance ⟨bOwn, bTy, bLo, bHi⟩
            | none => ()
            if bytesEq ov.id idClock && rt.clockBytes.isNone then
              rt := rt.setClockBytes (some ov.contents)
        | none => ()
    -- Also capture implicit 0x6 Clock reference metadata if present in hints/inputs
    match inp.hints.findInputDigest idClock none with
    | some cRef =>
      st := { st with clockRead := some cRef }
      match inp.objs.get idClock cRef.version with
      | some raw =>
        match ObjectView.parse raw with
        | some ov => if !ov.isPackage then rt := rt.setClockBytes (some ov.contents)
        | none => ()
      | none => ()
    | none =>
      match inp.objs.getLatest idClock with
      | some raw =>
        match ObjectView.parse raw with
        | some ov =>
          if !ov.isPackage then
            if rt.clockBytes.isNone then rt := rt.setClockBytes (some ov.contents)
            st := { st with clockRead := some ⟨ov.id, ov.version, ov.digest⟩ }
        | none => ()
      | none => ()
    match inp.hints.findInputDigest idAccumulatorRoot none with
    | some aRef => st := { st with accRootRead := some aRef }
    | none => ()
    -- Populate world packages
    for i in [0:loader.packages.size] do
      let lp := loader.packages[i]!
      rt := rt.addWorldPackage ⟨lp.versionId, lp.version, lp.originalId, 0⟩

    let sponsorOpt : Option ByteArray :=
      if bytesEq data.gasData.owner data.sender then none else some data.gasData.owner
    let mut nEnv := (NativeEnv.fromProtocol pv).withTxContext data.sender txDig env.epoch env.epochStartMs env.rgp gasPrice data.gasData.budget sponsorOpt 0
    nEnv := nEnv.withRuntime rt
    let ecfg := ExecConfig.fromProtocol pv

    -- Helper to get gas coin type (`0x2::coin::Coin<0x2::sui::SUI>`)
    let gasTyOpt := parseTypeTagBytes loader gasCoinTypeTagBcs
    let gasTy : RuntimeType := match gasTyOpt with | some t => t | none => #[]
    let txCtxTyOpt := parseTypeTagBytes loader (structTagBcs idSuiFramework "tx_context" "TxContext" #[])
    let txCtxTy : RuntimeType := match txCtxTyOpt with | some t => t | none => #[]

    -- Build TxContext root slot
    let mut ctxRootIdx : Nat := 0
    if execErr.isNone && txCtxTy.size > 0 then
      let ctxSender := if ev >= 4 then zero32 else data.sender
      let ctxEp : UInt64 := if ev >= 4 then 0 else env.epoch
      let ctxTs : UInt64 := if ev >= 4 then 0 else env.epochStartMs
      let ctxBcs := Fast.push64 (Fast.push64 (Fast.push64 (pushDigest ctxSender txDig) ctxEp) ctxTs) 0
      match deserializeArg loader heap txCtxTy ctxBcs with
      | some hv =>
        let rr := hv.heap.allocRoot hv.val
        heap := rr.heap
        ctxRootIdx := rr.idx.toNat
      | none => ()

    -- Load object & withdrawal inputs into slots (`Context::new`: objects, withdrawals, then gas coin)
    let mut inSlots : Array PtbSlot := Array.replicate pt.inputs.size PtbSlot.empty
    if execErr.isNone then
      for ii in [0:pt.inputs.size] do
        match pt.inputs[ii]! with
        | .pure b =>
          inSlots := inSlots.set! ii { PtbSlot.empty with isPure := true, pureBytes := b }
        | .object oa =>
          match oa with
          | .receiving r =>
            inSlots := inSlots.set! ii { PtbSlot.empty with isReceiving := true, recvRef := r }
          | _ =>
            match inputObjIdx[ii]! with
            | none => ()
            | some idx =>
              let inpE := st.inputs[idx]!
              if inpE.view.isPackage then
                execErr := some (.commandArgumentError ii.toUInt16 .typeMismatch, none)
                break
              match parseTypeTagBytes loader inpE.view.typeTagBcs with
              | none => return ptbUnsup "input object type not loaded"
              | some objTy =>
                match deserializeArg loader heap objTy inpE.view.contents with
                | none => return ptbUnsup "input object contents failed to deserialize"
                | some hv =>
                  heap := hv.heap
                  let sz := abstractMemorySize heap hv.val meter.plain
                  meter := meter.chargeCopyLoc sz
                  if meter.ok then meter := meter.chargeStLoc
                  if !meter.ok then
                    execErr := some (.insufficientGas, none)
                    break
                  let lay := match buildLayoutFromRT loader objTy with | some ml => ml | none => #[]
                  let uids := layoutAllUids heap lay hv.val
                  nEnv := nEnv.withRuntime (nEnv.rt.addInput ⟨inpE.id, inpE.view.version, inpE.owner, uids⟩)
                  let rr := heap.allocRoot hv.val
                  heap := rr.heap
                  let isMut := if inpE.isShared then inpE.sharedMutable else
                    match inpE.owner with | .immutable => false | _ => true
                  inSlots := inSlots.set! ii ⟨true, rr.idx.toNat, objTy, true, inpE.id, inpE.owner, isMut, false, false, ByteArray.empty, false, ⟨zero32, 0, zero32⟩, false, false, #[], false⟩
        | .fundsWithdrawal _ => ()

    -- Load withdrawal inputs (`load_withdrawal_arg`: `Withdrawal { owner, limit }` or `AllowanceWithdrawal`)
    if execErr.isNone then
      for wi in [0:withdrawals.size] do
        let wd := withdrawals[wi]!
        let rAddr := heap.allocAddress wd.owner
        let rLim := rAddr.heap.allocU256 wd.amount 0 0 0
        let rWd0 := rLim.heap.allocStruct #[rAddr.val, rLim.val]
        let rFinal := match wd.allowance with
          | none => rWd0
          | some aid =>
            let rAAddr := rWd0.heap.allocAddress aid
            let rAId := rAAddr.heap.allocStruct #[rAAddr.val]
            rAId.heap.allocStruct #[rAId.val, Value.mkBool false, rWd0.val]
        heap := rFinal.heap
        let sz := abstractMemorySize heap rFinal.val meter.plain
        meter := meter.chargeCopyLoc sz
        if meter.ok then meter := meter.chargeStLoc
        if !meter.ok then
          execErr := some (.insufficientGas, none)
          break
        let rr := heap.allocRoot rFinal.val
        heap := rr.heap
        inSlots := inSlots.set! wd.inputIdx
          ⟨true, rr.idx.toNat, wd.wdTy, false, zero32, .address wd.owner, true, false, false, ByteArray.empty, false, ⟨zero32, 0, zero32⟩, false, false, #[], false⟩

    -- Build GasCoin slot (subtract budget upfront, refund in finish_gas_coin!)
    let mut gasSlot := PtbSlot.empty
    let mut gasEphemeralId := zero32
    let mut gasMoved := false
    let mut gasSendTo : Option ByteArray := none
    if execErr.isNone && !st.gasless && gasTy.size > 0 then
      if st.payer.isSome then
        -- Ephemeral gas coin for address-balance / coin-reservation payment (no copy/store gas charge)
        let fid := deriveFreshId txDig nEnv.txIdsCreated
        nEnv := { nEnv with txIdsCreated := nEnv.txIdsCreated + 1 }
        gasEphemeralId := fid
        let (rt1, idErr) := nEnv.rt.newId pv fid
        nEnv := nEnv.withRuntime rt1
        if idErr.isSome then
          execErr := some (.insufficientGas, none)
        else if st.totalSmashed < st.budget then
          return ptbUnsup "address-balance payment below budget"
        else
          let rem := st.totalSmashed - st.budget
          let gcBcs := Fast.push64 fid rem
          match deserializeArg loader heap gasTy gcBcs with
          | none => return ptbUnsup "failed to construct ephemeral gas coin"
          | some hv =>
            let rr := hv.heap.allocRoot hv.val
            heap := rr.heap
            let payerAddr := match st.payer with | some a => a | none => data.sender
            gasSlot := ⟨true, rr.idx.toNat, gasTy, true, fid, .address payerAddr, true, false, false, ByteArray.empty, false, ⟨zero32, 0, zero32⟩, false, false, #[], false⟩
      else if st.gasIds.size > 0 then
        let gid := st.gasIds[0]!
        match st.findWritten gid, st.findInput gid with
        | some wi, some ii =>
          let w := st.written[wi]!
          let inpE := st.inputs[ii]!
          let bal := getCoinValueContents w.contents
          if bal < st.budget then
            return ptbUnsup "gas coin below budget"
          let gcBcs := setCoinValueContents w.contents (bal - st.budget)
          match deserializeArg loader heap gasTy gcBcs with
          | none => return ptbUnsup "failed to deserialize gas coin"
          | some hv =>
            heap := hv.heap
            let sz := abstractMemorySize heap hv.val meter.plain
            meter := meter.chargeCopyLoc sz
            if meter.ok then meter := meter.chargeStLoc
            if !meter.ok then execErr := some (.insufficientGas, none)
            else
              let lay := match buildLayoutFromRT loader gasTy with | some ml => ml | none => #[]
              let uids := layoutAllUids heap lay hv.val
              nEnv := nEnv.withRuntime (nEnv.rt.addInput ⟨gid, inpE.view.version, inpE.owner, uids⟩)
              let rr := heap.allocRoot hv.val
              heap := rr.heap
              gasSlot := ⟨true, rr.idx.toNat, gasTy, true, gid, inpE.owner, true, false, false, ByteArray.empty, false, ⟨zero32, 0, zero32⟩, false, false, #[], false⟩
        | _, _ => return ptbUnsup "missing smashed gas coin"

    -- Front compatibility conversion for coin-reservation inputs (`0x2::coin::redeem_funds<T>`)
    if execErr.isNone then
      for wi in [0:withdrawals.size] do
        let wd := withdrawals[wi]!
        if wd.isCompat then
          let convEnabled := match Sui.Protocol.lookupFeature pv "convert_withdrawal_compatibility_ptb_arguments" with | some b => b | none => false
          if !convEnabled then
            return ptbUnsup "coin reservation input without compatibility conversion"
          match loader.findValidPackageId idSuiFramework with
          | none => return ptbUnsup "0x2 framework not loaded for coin::redeem_funds"
          | some fwPid =>
            match loader.resolveFunction fwPid idSuiFramework "coin" "redeem_funds" with
            | none => return ptbUnsup "0x2::coin::redeem_funds not found"
            | some redeemFnId =>
              match resolveTypeInputBytes loader wd.innerCoinTypeBcs with
              | none => return ptbUnsup "failed to resolve compat coin inner type"
              | some innerT =>
                let sl := inSlots[wd.inputIdx]!
                let wdVal := heap.roots[sl.rootIdx]!
                meter := meter.chargeMoveLoc (abstractMemorySize heap wdVal meter.plain)
                if meter.ok then meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
                if !meter.ok then
                  execErr := some (.insufficientGas, some 0); break
                let sess0 := Session.init loader fwPid ecfg meter heap nEnv
                let rr := sess0.run redeemFnId #[innerT] #[wdVal, Value.mkRefRoot ctxRootIdx.toUInt64]
                meter := rr.session.meter
                heap := rr.session.heap
                nEnv := rr.session.env
                match rr.outcome with
                | .ok retVals =>
                  if retVals.size != 1 then
                    return ptbUnsup "coin::redeem_funds returned unexpected arity"
                  let fn := loader.functions[redeemFnId]!
                  match instantiateToken loader fn.modId fn.returns[0]! #[innerT] with
                  | none => return ptbUnsup "failed to instantiate coin::redeem_funds return type"
                  | some coinTy =>
                    let rrCoin := heap.allocRoot retVals[0]!
                    heap := rrCoin.heap
                    -- charge_command for lifted redeem_funds (2 args + 1 return)
                    meter := meter.charge 1 0 3 0
                    if !meter.ok then
                      execErr := some (.insufficientGas, some 0); break
                    inSlots := inSlots.set! wd.inputIdx
                      ⟨true, rrCoin.idx.toNat, coinTy, false, zero32, .address wd.owner, true, false, false, ByteArray.empty, false, ⟨zero32, 0, zero32⟩, false, false, #[], false⟩
                | .err vmErr =>
                  let ek := vmErrToExecKind loader pv vmErr
                  isMoveAbort := vmErr.major == StatusCode.ABORTED
                  execErr := some (ek, some 0); break
                | .unimplementedNative _ mn fnm =>
                  return ptbUnsup ("unimplemented native in redeem_funds: " ++ mn ++ "::" ++ fnm)

    -- Execute commands sequentially
    let mut cmdResults : Array (Array PtbSlot) := Array.emptyWithCapacity pt.commands.size
    let mut allEvents : Array TxEvent := #[]
    let mut eventsTaken : Nat := 0
    let mut totalRetRefs : UInt64 := 0
    -- Live reference tracking: parallel arrays of (lastUseCmdIdx, alive) for returned refs
    let mut liveRefLastUse : Array Nat := #[]
    let mut liveRefAlive : Array Bool := #[]
    let mut liveRefCount : UInt64 := 0
    let maxLiveRefs : UInt64 := match lim.maxPtbLiveReferences with | some v => v | none => Move.Gas.MAX_U64
    let perLiveRefCharge : UInt64 := match gc.translationPerLiveReferenceCharge with | some v => v | none => 0

    -- Count remaining uses of each input and each command result (for static PTB last-use Move vs Copy)
    let mut inRemUses : Array Nat := Array.replicate pt.inputs.size 0
    let mut resRemUses : Array Nat := Array.replicate pt.commands.size 0
    for cci in [0:pt.commands.size] do
      let mut cArgs : Array Argument := #[]
      match pt.commands[cci]! with
      | .moveCall _ _ _ _ a => cArgs := a
      | .transferObjects os r => cArgs := os.push r
      | .splitCoins c amts =>
        cArgs := #[c]
        for ai in [0:amts.size] do cArgs := cArgs.push amts[ai]!
      | .mergeCoins d ss =>
        cArgs := #[d]
        for si in [0:ss.size] do cArgs := cArgs.push ss[si]!
      | .makeMoveVec _ es => cArgs := es
      | .upgrade _ _ _ tk => cArgs := #[tk]
      | .publish _ _ => ()
      for aai in [0:cArgs.size] do
        match cArgs[aai]! with
        | .input idx => if idx < inRemUses.size then inRemUses := inRemUses.set! idx (inRemUses[idx]! + 1)
        | .result rci => if rci < resRemUses.size then resRemUses := resRemUses.set! rci (resRemUses[rci]! + 1)
        | .nestedResult rci _ => if rci < resRemUses.size then resRemUses := resRemUses.set! rci (resRemUses[rci]! + 1)
        | .gasCoin => ()

    for ci in [0:pt.commands.size] do
      if execErr.isSome then break
      let cmd := pt.commands[ci]!
      let mut outSlots : Array PtbSlot := #[]
      let mut nCmdArgs : UInt64 := 0
      let mut isCallCmd := false

      -- Local helper to resolve an Argument into a (Value, RuntimeType) for a target expected type
      match cmd with
      | .transferObjects objArgs recipArg =>
        nCmdArgs := (objArgs.size + 1).toUInt64
        -- Resolve objects (moved by value)
        let mut objVals : Array Value := Array.emptyWithCapacity objArgs.size
        let mut objTys : Array RuntimeType := Array.emptyWithCapacity objArgs.size
        for ai in [0:objArgs.size] do
          let arg := objArgs[ai]!
          match arg with
          | .gasCoin =>
            if !gasSlot.hasVal || gasSlot.moved then
              execErr := some (.commandArgumentError ai.toUInt16 .argumentWithoutValue, some ci.toUInt64); break
            let v := heap.roots[gasSlot.rootIdx]!
            gasSlot := { gasSlot with moved := true }
            gasMoved := true
            meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
            if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
            objVals := objVals.push v
            objTys := objTys.push gasSlot.ty
          | .input idx =>
            if idx >= inSlots.size then
              execErr := some (.commandArgumentError ai.toUInt16 (.indexOutOfBounds idx.toUInt16), some ci.toUInt64); break
            let sl := inSlots[idx]!
            if !sl.hasVal || sl.moved then
              execErr := some (.commandArgumentError ai.toUInt16 .argumentWithoutValue, some ci.toUInt64); break
            if !sl.objMutable then
              execErr := some (.commandArgumentError ai.toUInt16 .invalidObjectByValue, some ci.toUInt64); break
            if !(rtHasKey loader sl.ty && rtHasStore loader sl.ty) then
              execErr := some (.commandArgumentError ai.toUInt16 .invalidTransferObject, some ci.toUInt64); break
            let v := heap.roots[sl.rootIdx]!
            inSlots := inSlots.set! idx { sl with moved := true, isSharedByValue := sl.objOwner.isShared }
            meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
            if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
            objVals := objVals.push v
            objTys := objTys.push sl.ty
          | .result rci =>
            if rci >= cmdResults.size then
              execErr := some (.commandArgumentError ai.toUInt16 (.indexOutOfBounds rci.toUInt16), some ci.toUInt64); break
            let res := cmdResults[rci]!
            if res.size != 1 then
              execErr := some (.commandArgumentError ai.toUInt16 (.invalidResultArity rci.toUInt16), some ci.toUInt64); break
            let sl := res[0]!
            if !sl.hasVal || sl.moved then
              execErr := some (.commandArgumentError ai.toUInt16 .argumentWithoutValue, some ci.toUInt64); break
            if !(rtHasKey loader sl.ty && rtHasStore loader sl.ty) then
              execErr := some (.commandArgumentError ai.toUInt16 .invalidTransferObject, some ci.toUInt64); break
            let v := heap.roots[sl.rootIdx]!
            cmdResults := cmdResults.set! rci (res.set! 0 { sl with moved := true })
            meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
            if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
            objVals := objVals.push v
            objTys := objTys.push sl.ty
          | .nestedResult rci sub =>
            if rci >= cmdResults.size then
              execErr := some (.commandArgumentError ai.toUInt16 (.indexOutOfBounds rci.toUInt16), some ci.toUInt64); break
            let res := cmdResults[rci]!
            if sub >= res.size then
              execErr := some (.commandArgumentError ai.toUInt16 (.secondaryIndexOutOfBounds rci.toUInt16 sub.toUInt16), some ci.toUInt64); break
            let sl := res[sub]!
            if !sl.hasVal || sl.moved then
              execErr := some (.commandArgumentError ai.toUInt16 .argumentWithoutValue, some ci.toUInt64); break
            if !(rtHasKey loader sl.ty && rtHasStore loader sl.ty) then
              execErr := some (.commandArgumentError ai.toUInt16 .invalidTransferObject, some ci.toUInt64); break
            let v := heap.roots[sl.rootIdx]!
            cmdResults := cmdResults.set! rci (res.set! sub { sl with moved := true })
            meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
            if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
            objVals := objVals.push v
            objTys := objTys.push sl.ty

        -- Resolve recipient address
        let mut recipAddr := zero32
        if execErr.isNone then
          let rArgIdx := objArgs.size.toUInt16
          match recipArg with
          | .input idx =>
            if idx >= inSlots.size then
              execErr := some (.commandArgumentError rArgIdx (.indexOutOfBounds idx.toUInt16), some ci.toUInt64)
            else
              let sl := inSlots[idx]!
              if sl.isPure then
                if sl.pureBytes.size != 32 then
                  execErr := some (.commandArgumentError rArgIdx .invalidBcsBytes, some ci.toUInt64)
                else
                  if !sl.hasVal || !(rtEq sl.ty rtAddress) then
                    let rv := heap.allocBox32At sl.pureBytes 0
                    let av := Value.mkAddress rv.idx
                    let rr := rv.heap.allocRoot av
                    heap := rr.heap
                    meter := meter.chargeCopyLoc (abstractMemorySize heap av meter.plain)
                    if meter.ok then meter := meter.chargeStLoc
                    inSlots := inSlots.set! idx { sl with hasVal := true, rootIdx := rr.idx.toNat, ty := rtAddress }
                  let sl1 := inSlots[idx]!
                  let av := heap.roots[sl1.rootIdx]!
                  meter := meter.chargeCopyLoc (abstractMemorySize heap av meter.plain)
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)
                  else recipAddr := sl.pureBytes
              else
                execErr := some (.commandArgumentError rArgIdx .typeMismatch, some ci.toUInt64)
          | .result rci =>
            if rci < cmdResults.size && cmdResults[rci]!.size == 1 && rtEq cmdResults[rci]![0]!.ty rtAddress then
              let sl := cmdResults[rci]![0]!
              let av := heap.roots[sl.rootIdx]!
              meter := meter.chargeCopyLoc (abstractMemorySize heap av meter.plain)
              if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)
              else recipAddr := heap.readBox32 av.a
            else execErr := some (.commandArgumentError rArgIdx .typeMismatch, some ci.toUInt64)
          | .nestedResult rci sub =>
            if rci < cmdResults.size && sub < cmdResults[rci]!.size && rtEq cmdResults[rci]![sub]!.ty rtAddress then
              let sl := cmdResults[rci]![sub]!
              let av := heap.roots[sl.rootIdx]!
              meter := meter.chargeCopyLoc (abstractMemorySize heap av meter.plain)
              if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)
              else recipAddr := heap.readBox32 av.a
            else execErr := some (.commandArgumentError rArgIdx .typeMismatch, some ci.toUInt64)
          | .gasCoin =>
            execErr := some (.commandArgumentError rArgIdx .typeMismatch, some ci.toUInt64)

        -- Execute transfers into ObjectRuntime
        if execErr.isNone then
          for oi in [0:objVals.size] do
            let v := objVals[oi]!
            let ty := objTys[oi]!
            match valueObjectId heap v, serializeValue loader heap ty v with
            | some oid, some bcsBytes =>
              let tagBcs := encodeTypeTagBcs loader ty false
              let trRes := nEnv.rt.transfer pv (.address recipAddr) oid tagBcs bcsBytes false
              nEnv := nEnv.withRuntime trRes.rt
              match trRes.err with
              | some re =>
                execErr := some (if re.major == STATUS_MEMORY_LIMIT_EXCEEDED then .insufficientGas else .vmInvariantViolation, some ci.toUInt64)
                break
              | none => ()
            | _, _ => return ptbUnsup "failed to serialize transferred object"

      | .splitCoins coinArg amtArgs =>
        nCmdArgs := (amtArgs.size + 1).toUInt64
        -- Borrow coin mutably
        let mut coinRootIdx : Nat := 0
        let mut coinTy : RuntimeType := #[]
        match coinArg with
        | .gasCoin =>
          if !gasSlot.hasVal || gasSlot.moved then
            execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
          else
            coinRootIdx := gasSlot.rootIdx; coinTy := gasSlot.ty
            meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
        | .input idx =>
          if idx >= inSlots.size then
            execErr := some (.commandArgumentError 0 (.indexOutOfBounds idx.toUInt16), some ci.toUInt64)
          else
            let sl := inSlots[idx]!
            if !sl.hasVal || sl.moved then
              execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
            else if !sl.objMutable then
              execErr := some (.commandArgumentError 0 .invalidObjectByMutRef, some ci.toUInt64)
            else if (isCoinRT loader sl.ty).isNone then
              execErr := some (.commandArgumentError 0 .typeMismatch, some ci.toUInt64)
            else
              coinRootIdx := sl.rootIdx; coinTy := sl.ty
              meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
        | .result rci =>
          if rci >= cmdResults.size || cmdResults[rci]!.size != 1 then
            execErr := some (.commandArgumentError 0 (.indexOutOfBounds rci.toUInt16), some ci.toUInt64)
          else
            let sl := cmdResults[rci]![0]!
            if !sl.hasVal || sl.moved then
              execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
            else if (isCoinRT loader sl.ty).isNone then
              execErr := some (.commandArgumentError 0 .typeMismatch, some ci.toUInt64)
            else
              coinRootIdx := sl.rootIdx; coinTy := sl.ty
              meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
        | .nestedResult rci sub =>
          if rci >= cmdResults.size || sub >= cmdResults[rci]!.size then
            execErr := some (.commandArgumentError 0 (.indexOutOfBounds rci.toUInt16), some ci.toUInt64)
          else
            let sl := cmdResults[rci]![sub]!
            if !sl.hasVal || sl.moved then
              execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
            else if (isCoinRT loader sl.ty).isNone then
              execErr := some (.commandArgumentError 0 .typeMismatch, some ci.toUInt64)
            else
              coinRootIdx := sl.rootIdx; coinTy := sl.ty
              meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
        if execErr.isNone && !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)

        -- Load amounts (u64)
        let mut amounts : Array UInt64 := Array.emptyWithCapacity amtArgs.size
        if execErr.isNone then
          for ai in [0:amtArgs.size] do
            let aIdx := (ai + 1).toUInt16
            match amtArgs[ai]! with
            | .input idx =>
              if idx >= inSlots.size then
                execErr := some (.commandArgumentError aIdx (.indexOutOfBounds idx.toUInt16), some ci.toUInt64); break
              let sl := inSlots[idx]!
              if !sl.isPure || sl.pureBytes.size != 8 then
                execErr := some (.commandArgumentError aIdx .invalidBcsBytes, some ci.toUInt64); break
              let amt := Fast.le64 sl.pureBytes 0
              if !sl.hasVal || !(rtEq sl.ty rtU64) then
                let uv := Value.mkU64 amt
                let rr := heap.allocRoot uv
                heap := rr.heap
                meter := meter.chargeCopyLoc (abstractMemorySize heap uv meter.plain)
                if meter.ok then meter := meter.chargeStLoc
                inSlots := inSlots.set! idx { sl with hasVal := true, rootIdx := rr.idx.toNat, ty := rtU64 }
              let uv := Value.mkU64 amt
              meter := meter.chargeCopyLoc (abstractMemorySize heap uv meter.plain)
              if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
              amounts := amounts.push amt
            | .result rci =>
              if rci >= cmdResults.size || cmdResults[rci]!.size != 1 then
                execErr := some (.commandArgumentError aIdx (.indexOutOfBounds rci.toUInt16), some ci.toUInt64); break
              let sl := cmdResults[rci]![0]!
              if !sl.hasVal || sl.moved then
                execErr := some (.commandArgumentError aIdx .argumentWithoutValue, some ci.toUInt64); break
              if !(rtEq sl.ty rtU64) then
                execErr := some (.commandArgumentError aIdx .typeMismatch, some ci.toUInt64); break
              let uv := heap.roots[sl.rootIdx]!
              meter := meter.chargeCopyLoc (abstractMemorySize heap uv meter.plain)
              if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
              amounts := amounts.push uv.a
            | .nestedResult rci sub =>
              if rci >= cmdResults.size || sub >= cmdResults[rci]!.size then
                execErr := some (.commandArgumentError aIdx (.indexOutOfBounds rci.toUInt16), some ci.toUInt64); break
              let sl := cmdResults[rci]![sub]!
              if !sl.hasVal || sl.moved then
                execErr := some (.commandArgumentError aIdx .argumentWithoutValue, some ci.toUInt64); break
              if !(rtEq sl.ty rtU64) then
                execErr := some (.commandArgumentError aIdx .typeMismatch, some ci.toUInt64); break
              let uv := heap.roots[sl.rootIdx]!
              meter := meter.chargeCopyLoc (abstractMemorySize heap uv meter.plain)
              if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
              amounts := amounts.push uv.a
            | .gasCoin => execErr := some (.commandArgumentError aIdx .typeMismatch, some ci.toUInt64); break

        -- Perform SplitCoins
        let mut total : UInt64 := 0
        if execErr.isNone then
          for ai in [0:amounts.size] do
            let nt := total + amounts[ai]!
            if nt < total then
              execErr := some (.coinBalanceOverflow, some ci.toUInt64); break
            total := nt
        if execErr.isNone then
          -- copyRef(coin): chargeCopyLoc(REFERENCE_SIZE) + chargePop
          meter := meter.chargeCopyLoc REFERENCE_SIZE
          if meter.ok then meter := meter.chargePop
          if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)
          else
            -- Mutate coin balance in heap: Coin { UID, Balance { u64 } }
            let coinVal := heap.roots[coinRootIdx]!
            let cCoin := heap.containers[coinVal.a.toNat]!
            let balCid := cCoin.vals[1]!.a.toNat
            let cBal := heap.containers[balCid]!
            let curBal := cBal.vals[0]!.a
            if curBal < total then
              execErr := some (.insufficientCoinBalance, some ci.toUInt64)
            else
              let newBal := curBal - total
              heap := { heap with containers := heap.containers.set! balCid { cBal with vals := cBal.vals.set! 0 (Value.mkU64 newBal) } }
              -- Mint each new Coin<T>
              for ai in [0:amounts.size] do
                let newId := deriveFreshId txDig nEnv.txIdsCreated
                nEnv := { nEnv with txIdsCreated := nEnv.txIdsCreated + 1 }
                let (rt1, idErr) := nEnv.rt.newId pv newId
                nEnv := nEnv.withRuntime rt1
                if idErr.isSome then
                  execErr := some (.insufficientGas, some ci.toUInt64); break
                let rb := heap.allocBox32At newId 0
                let rId := rb.heap.allocStruct #[Value.mkAddress rb.idx]
                let rUid := rId.heap.allocStruct #[rId.val]
                let rBal := rUid.heap.allocStruct #[Value.mkU64 amounts[ai]!]
                let rCoin := rBal.heap.allocStruct #[rUid.val, rBal.val]
                let rr := rCoin.heap.allocRoot rCoin.val
                heap := rr.heap
                outSlots := outSlots.push { PtbSlot.empty with hasVal := true, rootIdx := rr.idx.toNat, ty := coinTy, isObject := true, objId := newId }

      | .mergeCoins dstArg srcArgs =>
        nCmdArgs := (srcArgs.size + 1).toUInt64
        -- Borrow target coin mutably
        let mut dstRootIdx : Nat := 0
        let mut dstTy : RuntimeType := #[]
        match dstArg with
        | .gasCoin =>
          if !gasSlot.hasVal || gasSlot.moved then
            execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
          else
            dstRootIdx := gasSlot.rootIdx; dstTy := gasSlot.ty
            meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
        | .input idx =>
          if idx >= inSlots.size then
            execErr := some (.commandArgumentError 0 (.indexOutOfBounds idx.toUInt16), some ci.toUInt64)
          else
            let sl := inSlots[idx]!
            if !sl.hasVal || sl.moved then execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
            else if !sl.objMutable then execErr := some (.commandArgumentError 0 .invalidObjectByMutRef, some ci.toUInt64)
            else if (isCoinRT loader sl.ty).isNone then execErr := some (.commandArgumentError 0 .typeMismatch, some ci.toUInt64)
            else
              dstRootIdx := sl.rootIdx; dstTy := sl.ty
              meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
        | .result rci =>
          if rci >= cmdResults.size || cmdResults[rci]!.size != 1 then
            execErr := some (.commandArgumentError 0 (.indexOutOfBounds rci.toUInt16), some ci.toUInt64)
          else
            let sl := cmdResults[rci]![0]!
            if !sl.hasVal || sl.moved then execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
            else if (isCoinRT loader sl.ty).isNone then execErr := some (.commandArgumentError 0 .typeMismatch, some ci.toUInt64)
            else
              dstRootIdx := sl.rootIdx; dstTy := sl.ty
              meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
        | .nestedResult rci sub =>
          if rci >= cmdResults.size || sub >= cmdResults[rci]!.size then
            execErr := some (.commandArgumentError 0 (.indexOutOfBounds rci.toUInt16), some ci.toUInt64)
          else
            let sl := cmdResults[rci]![sub]!
            if !sl.hasVal || sl.moved then execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
            else if (isCoinRT loader sl.ty).isNone then execErr := some (.commandArgumentError 0 .typeMismatch, some ci.toUInt64)
            else
              dstRootIdx := sl.rootIdx; dstTy := sl.ty
              meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
        if execErr.isNone && !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)

        -- Move source coins
        let mut srcVals : Array Value := Array.emptyWithCapacity srcArgs.size
        if execErr.isNone then
          for ai in [0:srcArgs.size] do
            let aIdx := (ai + 1).toUInt16
            let srcArg := srcArgs[ai]!
            match srcArg with
            | .gasCoin =>
              execErr := some (.commandArgumentError aIdx .invalidGasCoinUsage, some ci.toUInt64); break
            | _ =>
              if argAliases dstArg srcArg then
                execErr := some (.commandArgumentError aIdx .cannotMoveBorrowedValue, some ci.toUInt64); break
              match srcArg with
              | .gasCoin =>
                execErr := some (.commandArgumentError aIdx .invalidGasCoinUsage, some ci.toUInt64); break
              | .input idx =>
                if idx >= inSlots.size then
                  execErr := some (.commandArgumentError aIdx (.indexOutOfBounds idx.toUInt16), some ci.toUInt64); break
                let sl := inSlots[idx]!
                if !sl.hasVal || sl.moved then execErr := some (.commandArgumentError aIdx .argumentWithoutValue, some ci.toUInt64); break
                if !(rtSameType loader sl.ty dstTy) then execErr := some (.commandArgumentError aIdx .typeMismatch, some ci.toUInt64); break
                let v := heap.roots[sl.rootIdx]!
                inSlots := inSlots.set! idx { sl with moved := true }
                meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                srcVals := srcVals.push v
              | .result rci =>
                if rci >= cmdResults.size || cmdResults[rci]!.size != 1 then
                  execErr := some (.commandArgumentError aIdx (.indexOutOfBounds rci.toUInt16), some ci.toUInt64); break
                let res := cmdResults[rci]!
                let sl := res[0]!
                if !sl.hasVal || sl.moved then execErr := some (.commandArgumentError aIdx .argumentWithoutValue, some ci.toUInt64); break
                if !(rtSameType loader sl.ty dstTy) then execErr := some (.commandArgumentError aIdx .typeMismatch, some ci.toUInt64); break
                let v := heap.roots[sl.rootIdx]!
                cmdResults := cmdResults.set! rci (res.set! 0 { sl with moved := true })
                meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                srcVals := srcVals.push v
              | .nestedResult rci sub =>
                if rci >= cmdResults.size || sub >= cmdResults[rci]!.size then
                  execErr := some (.commandArgumentError aIdx (.indexOutOfBounds rci.toUInt16), some ci.toUInt64); break
                let res := cmdResults[rci]!
                let sl := res[sub]!
                if !sl.hasVal || sl.moved then execErr := some (.commandArgumentError aIdx .argumentWithoutValue, some ci.toUInt64); break
                if !(rtSameType loader sl.ty dstTy) then execErr := some (.commandArgumentError aIdx .typeMismatch, some ci.toUInt64); break
                let v := heap.roots[sl.rootIdx]!
                cmdResults := cmdResults.set! rci (res.set! sub { sl with moved := true })
                meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                srcVals := srcVals.push v

        -- Delete source coins & add balances into destination coin
        if execErr.isNone then
          let mut addSum : UInt64 := 0
          let mut overflow := false
          for si in [0:srcVals.size] do
            let sv := srcVals[si]!
            match valueObjectId heap sv with
            | none => return ptbUnsup "bad source coin id"
            | some sid =>
              let (rt1, dErr) := nEnv.rt.deleteId pv sid
              nEnv := nEnv.withRuntime rt1
              if dErr.isSome then
                execErr := some (.insufficientGas, some ci.toUInt64); break
              let cSrc := heap.containers[sv.a.toNat]!
              let cSrcBal := heap.containers[cSrc.vals[1]!.a.toNat]!
              let x := cSrcBal.vals[0]!.a
              if !overflow then
                let ns := addSum + x
                if ns < addSum then overflow := true else addSum := ns
          if execErr.isNone then
            if overflow then execErr := some (.coinBalanceOverflow, some ci.toUInt64)
            else
              meter := meter.chargeCopyLoc REFERENCE_SIZE
              if meter.ok then meter := meter.chargePop
              if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)
              else
                let dstVal := heap.roots[dstRootIdx]!
                let cDst := heap.containers[dstVal.a.toNat]!
                let balCid := cDst.vals[1]!.a.toNat
                let cBal := heap.containers[balCid]!
                let curBal := cBal.vals[0]!.a
                let nb := curBal + addSum
                if nb < curBal then execErr := some (.coinBalanceOverflow, some ci.toUInt64)
                else
                  heap := { heap with containers := heap.containers.set! balCid { cBal with vals := cBal.vals.set! 0 (Value.mkU64 nb) } }

      | .makeMoveVec optTyBcs elemArgs =>
        nCmdArgs := elemArgs.size.toUInt64
        -- Determine element RuntimeType
        let mut elemTy : RuntimeType := #[]
        match optTyBcs with
        | some tb =>
          match resolveTypeInputBytes loader tb with
          | some t => elemTy := t
          | none => execErr := some (.typeArgumentError 0 false, some ci.toUInt64)
        | none =>
          if elemArgs.size == 0 then
            execErr := some (.commandArgumentError 0 .invalidArgumentArity, some ci.toUInt64)
          else
            -- Infer from first element
            match elemArgs[0]! with
            | .gasCoin =>
              if !gasSlot.hasVal || gasSlot.moved then
                execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
              else elemTy := gasSlot.ty
            | .input idx =>
              if idx < inSlots.size && inSlots[idx]!.hasVal && !inSlots[idx]!.moved then elemTy := inSlots[idx]!.ty
              else execErr := some (.commandArgumentError 0 .invalidMakeMoveVecNonObjectArgument, some ci.toUInt64)
            | .result rci =>
              if rci < cmdResults.size && cmdResults[rci]!.size == 1 then
                let sl0 := cmdResults[rci]![0]!
                if !sl0.hasVal || sl0.moved then
                  execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
                else elemTy := sl0.ty
              else execErr := some (.commandArgumentError 0 .typeMismatch, some ci.toUInt64)
            | .nestedResult rci sub =>
              if rci < cmdResults.size && sub < cmdResults[rci]!.size then
                let sl0 := cmdResults[rci]![sub]!
                if !sl0.hasVal || sl0.moved then
                  execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
                else elemTy := sl0.ty
              else execErr := some (.commandArgumentError 0 .typeMismatch, some ci.toUInt64)

        if execErr.isNone && elemArgs.size.toUInt64 > ecfg.vectorLenMax then
          execErr := some (.movePrimitiveRuntimeError none, some ci.toUInt64)

        if execErr.isNone then
          let canCopy := rtHasCopy loader elemTy
          let vk := rtVecKind elemTy
          let mut elemVals : Array Value := Array.emptyWithCapacity elemArgs.size
          for ai in [0:elemArgs.size] do
            let arg := elemArgs[ai]!
            match arg with
            | .gasCoin =>
              execErr := some (.commandArgumentError ai.toUInt16 .invalidGasCoinUsage, some ci.toUInt64); break
            | .input idx =>
              if idx >= inSlots.size then execErr := some (.commandArgumentError ai.toUInt16 (.indexOutOfBounds idx.toUInt16), some ci.toUInt64); break
              let sl := inSlots[idx]!
              if sl.isPure then
                if !sl.hasVal || !(rtEq sl.ty elemTy) then
                  match deserializeArg loader heap elemTy sl.pureBytes with
                  | none => execErr := some (.commandArgumentError ai.toUInt16 .invalidBcsBytes, some ci.toUInt64); break
                  | some hv =>
                    let rr := hv.heap.allocRoot hv.val
                    heap := rr.heap
                    meter := meter.chargeCopyLoc (abstractMemorySize heap hv.val meter.plain)
                    if meter.ok then meter := meter.chargeStLoc
                    inSlots := inSlots.set! idx { sl with hasVal := true, rootIdx := rr.idx.toNat, ty := elemTy }
                let sl1 := inSlots[idx]!
                let rem := if idx < inRemUses.size && inRemUses[idx]! > 0 then inRemUses[idx]! - 1 else 0
                if idx < inRemUses.size then inRemUses := inRemUses.set! idx rem
                let v := heap.roots[sl1.rootIdx]!
                if rem == 0 && gc.translationPerCommandBaseCharge.isSome then
                  inSlots := inSlots.set! idx { sl1 with moved := true }
                  meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  elemVals := elemVals.push v
                else
                  let vc := heap.deepCopy v
                  heap := vc.heap
                  meter := meter.chargeCopyLoc (abstractMemorySize heap v meter.plain)
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  elemVals := elemVals.push vc.val
              else
                if !sl.hasVal || sl.moved then execErr := some (.commandArgumentError ai.toUInt16 .argumentWithoutValue, some ci.toUInt64); break
                if !(rtSameType loader sl.ty elemTy) then execErr := some (.commandArgumentError ai.toUInt16 .typeMismatch, some ci.toUInt64); break
                let v := heap.roots[sl.rootIdx]!
                if canCopy then
                  let vc := heap.deepCopy v
                  heap := vc.heap
                  meter := meter.chargeCopyLoc (abstractMemorySize heap v meter.plain)
                  elemVals := elemVals.push vc.val
                else
                  inSlots := inSlots.set! idx { sl with moved := true, isSharedByValue := sl.objOwner.isShared }
                  meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                  elemVals := elemVals.push v
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
            | .result rci =>
              if rci >= cmdResults.size || cmdResults[rci]!.size != 1 then
                execErr := some (.commandArgumentError ai.toUInt16 (.indexOutOfBounds rci.toUInt16), some ci.toUInt64); break
              let res := cmdResults[rci]!
              let sl := res[0]!
              if !sl.hasVal || sl.moved then execErr := some (.commandArgumentError ai.toUInt16 .argumentWithoutValue, some ci.toUInt64); break
              if !(rtSameType loader sl.ty elemTy) then execErr := some (.commandArgumentError ai.toUInt16 .typeMismatch, some ci.toUInt64); break
              let v := heap.roots[sl.rootIdx]!
              if canCopy then
                let vc := heap.deepCopy v; heap := vc.heap
                meter := meter.chargeCopyLoc (abstractMemorySize heap v meter.plain)
                elemVals := elemVals.push vc.val
              else
                cmdResults := cmdResults.set! rci (res.set! 0 { sl with moved := true })
                meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                elemVals := elemVals.push v
              if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
            | .nestedResult rci sub =>
              if rci >= cmdResults.size || sub >= cmdResults[rci]!.size then
                execErr := some (.commandArgumentError ai.toUInt16 (.indexOutOfBounds rci.toUInt16), some ci.toUInt64); break
              let res := cmdResults[rci]!
              let sl := res[sub]!
              if !sl.hasVal || sl.moved then execErr := some (.commandArgumentError ai.toUInt16 .argumentWithoutValue, some ci.toUInt64); break
              if !(rtSameType loader sl.ty elemTy) then execErr := some (.commandArgumentError ai.toUInt16 .typeMismatch, some ci.toUInt64); break
              let v := heap.roots[sl.rootIdx]!
              if canCopy then
                let vc := heap.deepCopy v; heap := vc.heap
                meter := meter.chargeCopyLoc (abstractMemorySize heap v meter.plain)
                elemVals := elemVals.push vc.val
              else
                cmdResults := cmdResults.set! rci (res.set! sub { sl with moved := true })
                meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                elemVals := elemVals.push v
              if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
          if execErr.isNone then
            -- Pack into container (primitive or general)
            let rv :=
              if vk == ContainerKind.vec then
                heap.allocContainer ⟨ContainerKind.vec, 0, elemVals.size, elemVals, ByteArray.empty⟩
              else Id.run do
                let w := ContainerKind.elemWidth vk
                let mut bytes := ByteArray.emptyWithCapacity (elemVals.size * w)
                for ei in [0:elemVals.size] do
                  let ev_ := elemVals[ei]!
                  if vk == ContainerKind.vecU8 || vk == ContainerKind.vecBool then bytes := bytes.push ev_.a.toUInt8
                  else if vk == ContainerKind.vecU16 then bytes := pushU16 bytes ev_.a.toUInt16
                  else if vk == ContainerKind.vecU32 then bytes := Fast.push32 bytes ev_.a
                  else if vk == ContainerKind.vecU64 then bytes := Fast.push64 bytes ev_.a
                  else if vk == ContainerKind.vecU128 then bytes := Fast.push64 (Fast.push64 bytes ev_.a) ev_.b
                  else bytes := bytes ++ heap.readBox32 ev_.a
                return heap.allocContainer ⟨vk, 0, elemVals.size, #[], bytes⟩
            let vecVal := Value.mkContainer rv.idx
            let rr := rv.heap.allocRoot vecVal
            heap := rr.heap
            let mut vecTy : RuntimeType := Array.emptyWithCapacity (1 + elemTy.size)
            vecTy := vecTy.push ⟨RTTag.vector, 0, 1⟩
            for ei in [0:elemTy.size] do vecTy := vecTy.push elemTy[ei]!
            outSlots := #[{ PtbSlot.empty with hasVal := true, rootIdx := rr.idx.toNat, ty := vecTy }]

      | .moveCall pkg modName fnName tyArgsBcs args =>
        isCallCmd := true
        nCmdArgs := args.size.toUInt64
        let mut rootPid : Nat := 0
        match loader.findValidPackageId pkg with
        | some p => rootPid := p
        | none =>
          execErr := some (.invalidLinkage, some ci.toUInt64)
        let mut fnId : Nat := 0
        if execErr.isNone then
          let origId := loader.packages[rootPid]!.originalId
          match loader.resolveFunction rootPid origId modName fnName with
          | some f => fnId := f
          | none => execErr := some (.functionNotFound, some ci.toUInt64)
        -- Check visibility & internal function bans
        if execErr.isNone then
          let fn := loader.functions[fnId]!
          let m := loader.modules[fn.modId]!
          let fd := m.cm.functionDefs[fn.defIdx]!
          let origId := loader.packages[m.pkgId]!.originalId
          let isInternal :=
            (bytesEq origId idMoveStdlib && modName == "internal" && fnName == "permit") ||
            (bytesEq origId idSuiFramework && modName == "event" && (fnName == "emit" || fnName == "emit_authenticated")) ||
            (bytesEq origId idSuiFramework && modName == "coin_registry" && fnName == "new_currency") ||
            (bytesEq origId idSuiFramework && modName == "transfer" &&
              (fnName == "transfer" || fnName == "freeze_object" || fnName == "share_object" || fnName == "receive" || fnName == "party_transfer"))
          if isInternal || (fd.visibility != Visibility.publicVis && !fd.isEntry) then
            execErr := some (.nonEntryFunctionInvoked, some ci.toUInt64)
        -- Parse type arguments
        let mut tyArgs : Array RuntimeType := Array.emptyWithCapacity tyArgsBcs.size
        if execErr.isNone then
          let fn := loader.functions[fnId]!
          if tyArgsBcs.size != fn.nTypeParams then
            execErr := some (.typeArityMismatch, some ci.toUInt64)
          else
            for ti in [0:tyArgsBcs.size] do
              match resolveTypeInputBytes loader tyArgsBcs[ti]! with
              | some rtTy => tyArgs := tyArgs.push rtTy
              | none =>
                execErr := some (.typeArgumentError ti.toUInt16 false, some ci.toUInt64); break
        -- Instantiate params & check TxContext
        let mut paramTys : Array RuntimeType := #[]
        if execErr.isNone then
          let fn := loader.functions[fnId]!
          for pi in [0:fn.params.size] do
            match instantiateToken loader fn.modId fn.params[pi]! tyArgs with
            | some pt => paramTys := paramTys.push pt
            | none => execErr := some (.vmVerificationOrDeserializationError, some ci.toUInt64); break
        -- Build call arguments (with borrow-conflict & live-reference checks!)
        let mut callArgs : Array Value := Array.emptyWithCapacity paramTys.size
        let mut callRefOrigins : Array (Array UInt64) := #[]
        let mut callRefIsMut : Array Bool := #[]
        let mut callRefArgIdx : Array UInt16 := #[]
        let mut mergedRefOrigins : Array UInt64 := #[]
        let mut callHeldRefs : UInt64 := 0
        let mut callMovedGasCoin := false
        let isSendFundsCall :=
          if execErr.isNone then
            let fn := loader.functions[fnId]!
            let m := loader.modules[fn.modId]!
            bytesEq (loader.packages[m.pkgId]!.originalId) idSuiFramework && modName == "coin" && fnName == "send_funds"
          else false
        if execErr.isNone then
          let mut ai : Nat := 0
          for pi in [0:paramTys.size] do
            let pt := paramTys[pi]!
            if isTxContextRT loader pt then
              callArgs := callArgs.push (Value.mkRefRoot ctxRootIdx.toUInt64)
              continue
            if ai >= args.size then
              execErr := some (.arityMismatch, some ci.toUInt64); break
            let arg := args[ai]!
            let argIdxU16 := ai.toUInt16
            ai := ai + 1
            let isRef := rtIsRef pt
            let isMut := rtIsMutRef pt
            let inner := rtStripRef pt
            let canCopy := rtHasCopy loader inner
            match arg with
            | .gasCoin =>
              if !gasSlot.hasVal || gasSlot.moved then
                execErr := some (.commandArgumentError argIdxU16 .argumentWithoutValue, some ci.toUInt64); break
              if !(rtSameType loader inner gasSlot.ty) then
                execErr := some (.commandArgumentError argIdxU16 .typeMismatch, some ci.toUInt64); break
              if isRef then
                let origs : Array UInt64 := #[1]
                callRefOrigins := callRefOrigins.push origs
                callRefIsMut := callRefIsMut.push isMut
                callRefArgIdx := callRefArgIdx.push argIdxU16
                mergedRefOrigins := u64ArrMerge mergedRefOrigins origs
                callHeldRefs := callHeldRefs + 1
                if liveRefCount + callHeldRefs > maxLiveRefs then
                  execErr := some (.insufficientGas, some ci.toUInt64); break
                meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                callArgs := callArgs.push (Value.mkRefRoot gasSlot.rootIdx.toUInt64)
              else
                if !(ef.enableAccumulators && isSendFundsCall) then
                  execErr := some (.commandArgumentError argIdxU16 .invalidGasCoinUsage, some ci.toUInt64); break
                let v := heap.roots[gasSlot.rootIdx]!
                gasSlot := { gasSlot with moved := true }; gasMoved := true
                callMovedGasCoin := true
                meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                callArgs := callArgs.push v
            | .input idx =>
              if idx >= inSlots.size then
                execErr := some (.commandArgumentError argIdxU16 (.indexOutOfBounds idx.toUInt16), some ci.toUInt64); break
              let sl := inSlots[idx]!
              if sl.isPure then
                if !(isValidPureRT loader inner) then
                  execErr := some (.commandArgumentError argIdxU16 .invalidUsageOfPureArg, some ci.toUInt64); break
                if !sl.hasVal || !(rtEq sl.ty inner) then
                  match deserializeArg loader heap inner sl.pureBytes with
                  | none => execErr := some (.commandArgumentError argIdxU16 .invalidBcsBytes, some ci.toUInt64); break
                  | some hv =>
                    let rr := hv.heap.allocRoot hv.val
                    heap := rr.heap
                    meter := meter.chargeCopyLoc (abstractMemorySize heap hv.val meter.plain)
                    if meter.ok then meter := meter.chargeStLoc
                    inSlots := inSlots.set! idx { sl with hasVal := true, rootIdx := rr.idx.toNat, ty := inner }
                let sl1 := inSlots[idx]!
                if isRef then
                  let origs : Array UInt64 := #[((2 : UInt64) <<< 32) ||| idx.toUInt64]
                  callRefOrigins := callRefOrigins.push origs
                  callRefIsMut := callRefIsMut.push isMut
                  callRefArgIdx := callRefArgIdx.push argIdxU16
                  mergedRefOrigins := u64ArrMerge mergedRefOrigins origs
                  callHeldRefs := callHeldRefs + 1
                  if liveRefCount + callHeldRefs > maxLiveRefs then
                    execErr := some (.insufficientGas, some ci.toUInt64); break
                  meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  callArgs := callArgs.push (Value.mkRefRoot sl1.rootIdx.toUInt64)
                else
                  let rem := if idx < inRemUses.size && inRemUses[idx]! > 0 then inRemUses[idx]! - 1 else 0
                  if idx < inRemUses.size then inRemUses := inRemUses.set! idx rem
                  let v := heap.roots[sl1.rootIdx]!
                  if rem == 0 && gc.translationPerCommandBaseCharge.isSome then
                    inSlots := inSlots.set! idx { sl1 with moved := true }
                    meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                    if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                    callArgs := callArgs.push v
                  else
                    let vc := heap.deepCopy v; heap := vc.heap
                    meter := meter.chargeCopyLoc (abstractMemorySize heap v meter.plain)
                    if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                    callArgs := callArgs.push vc.val
              else if sl.isReceiving then
                match isReceivingRT loader inner with
                | none => execErr := some (.commandArgumentError argIdxU16 .typeMismatch, some ci.toUInt64); break
                | some _ =>
                  if !sl.hasVal then
                    let rb := heap.allocBox32At sl.recvRef.id 0
                    let rId := rb.heap.allocStruct #[Value.mkAddress rb.idx]
                    let rRec := rId.heap.allocStruct #[rId.val, Value.mkU64 sl.recvRef.version]
                    let rr := rRec.heap.allocRoot rRec.val
                    heap := rr.heap
                    meter := meter.chargeCopyLoc (abstractMemorySize heap rRec.val meter.plain)
                    if meter.ok then meter := meter.chargeStLoc
                    inSlots := inSlots.set! idx { sl with hasVal := true, rootIdx := rr.idx.toNat, ty := inner }
                  let sl1 := inSlots[idx]!
                  if isRef then
                    let origs : Array UInt64 := #[((2 : UInt64) <<< 32) ||| idx.toUInt64]
                    callRefOrigins := callRefOrigins.push origs
                    callRefIsMut := callRefIsMut.push isMut
                    callRefArgIdx := callRefArgIdx.push argIdxU16
                    mergedRefOrigins := u64ArrMerge mergedRefOrigins origs
                    callHeldRefs := callHeldRefs + 1
                    if liveRefCount + callHeldRefs > maxLiveRefs then
                      execErr := some (.insufficientGas, some ci.toUInt64); break
                    meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
                    if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                    callArgs := callArgs.push (Value.mkRefRoot sl1.rootIdx.toUInt64)
                  else
                    let v := heap.roots[sl1.rootIdx]!
                    inSlots := inSlots.set! idx { sl1 with moved := true }
                    meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                    if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                    callArgs := callArgs.push v
              else
                -- Object input
                if !sl.hasVal || sl.moved then
                  execErr := some (.commandArgumentError argIdxU16 .argumentWithoutValue, some ci.toUInt64); break
                if !(rtSameType loader inner sl.ty) then
                  execErr := some (.commandArgumentError argIdxU16 .typeMismatch, some ci.toUInt64); break
                if isRef then
                  if isMut && !sl.objMutable then
                    execErr := some (.commandArgumentError argIdxU16 .invalidObjectByMutRef, some ci.toUInt64); break
                  let origs : Array UInt64 := #[((2 : UInt64) <<< 32) ||| idx.toUInt64]
                  callRefOrigins := callRefOrigins.push origs
                  callRefIsMut := callRefIsMut.push isMut
                  callRefArgIdx := callRefArgIdx.push argIdxU16
                  mergedRefOrigins := u64ArrMerge mergedRefOrigins origs
                  callHeldRefs := callHeldRefs + 1
                  if liveRefCount + callHeldRefs > maxLiveRefs then
                    execErr := some (.insufficientGas, some ci.toUInt64); break
                  meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  callArgs := callArgs.push (Value.mkRefRoot sl.rootIdx.toUInt64)
                else
                  if !sl.objMutable then
                    execErr := some (.commandArgumentError argIdxU16 .invalidObjectByValue, some ci.toUInt64); break
                  let v := heap.roots[sl.rootIdx]!
                  inSlots := inSlots.set! idx { sl with moved := true, isSharedByValue := sl.objOwner.isShared }
                  meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  callArgs := callArgs.push v
            | .result rci =>
              if rci >= cmdResults.size then
                execErr := some (.commandArgumentError argIdxU16 (.indexOutOfBounds rci.toUInt16), some ci.toUInt64); break
              let res := cmdResults[rci]!
              if res.size != 1 then
                execErr := some (.commandArgumentError argIdxU16 (.invalidResultArity rci.toUInt16), some ci.toUInt64); break
              let sl := res[0]!
              if !sl.hasVal || sl.moved then
                execErr := some (.commandArgumentError argIdxU16 .argumentWithoutValue, some ci.toUInt64); break
              let slInner := rtStripRef sl.ty
              if !(rtSameType loader inner slInner) then
                execErr := some (.commandArgumentError argIdxU16 .typeMismatch, some ci.toUInt64); break
              if sl.isRefVal then
                let rv := heap.roots[sl.rootIdx]!
                if isRef then
                  if isMut && !sl.isMutRef then
                    execErr := some (.commandArgumentError argIdxU16 .typeMismatch, some ci.toUInt64); break
                  callRefOrigins := callRefOrigins.push sl.refOrigins
                  callRefIsMut := callRefIsMut.push isMut
                  callRefArgIdx := callRefArgIdx.push argIdxU16
                  mergedRefOrigins := u64ArrMerge mergedRefOrigins sl.refOrigins
                  meter := meter.chargeCopyLoc REFERENCE_SIZE
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  callArgs := callArgs.push rv
                else
                  -- ReadRef from returned reference (requires copy ability)
                  if !canCopy then
                    execErr := some (.commandArgumentError argIdxU16 .typeMismatch, some ci.toUInt64); break
                  meter := meter.chargeCopyLoc REFERENCE_SIZE
                  if meter.ok then
                    let pSz := referentMemorySize heap rv meter.plain
                    let tSz := referentMemorySize heap rv meter.traversal
                    meter := meter.chargeReadRef pSz tSz
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  if rv.tag == ValueTag.refPrimElem then
                    let re := heap.readPrimElem rv.a.toNat rv.b.toNat
                    heap := re.heap
                    callArgs := callArgs.push re.val
                  else
                    match heap.readSlotRef rv with
                    | some v0 =>
                      let vc := heap.deepCopy v0; heap := vc.heap
                      callArgs := callArgs.push vc.val
                    | none => return ptbUnsup "failed to read returned ref"
              else if isRef then
                let origs : Array UInt64 := #[((3 : UInt64) <<< 32) ||| (rci.toUInt64 <<< 16)]
                callRefOrigins := callRefOrigins.push origs
                callRefIsMut := callRefIsMut.push isMut
                callRefArgIdx := callRefArgIdx.push argIdxU16
                mergedRefOrigins := u64ArrMerge mergedRefOrigins origs
                callHeldRefs := callHeldRefs + 1
                if liveRefCount + callHeldRefs > maxLiveRefs then
                  execErr := some (.insufficientGas, some ci.toUInt64); break
                meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                callArgs := callArgs.push (Value.mkRefRoot sl.rootIdx.toUInt64)
              else if canCopy then
                let rem := if rci < resRemUses.size && resRemUses[rci]! > 0 then resRemUses[rci]! - 1 else 0
                if rci < resRemUses.size then resRemUses := resRemUses.set! rci rem
                let v := heap.roots[sl.rootIdx]!
                if rem == 0 && gc.translationPerCommandBaseCharge.isSome then
                  cmdResults := cmdResults.set! rci (res.set! 0 { sl with moved := true })
                  meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  callArgs := callArgs.push v
                else
                  let vc := heap.deepCopy v; heap := vc.heap
                  meter := meter.chargeCopyLoc (abstractMemorySize heap v meter.plain)
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  callArgs := callArgs.push vc.val
              else
                let v := heap.roots[sl.rootIdx]!
                cmdResults := cmdResults.set! rci (res.set! 0 { sl with moved := true })
                meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                callArgs := callArgs.push v
            | .nestedResult rci sub =>
              if rci >= cmdResults.size then
                execErr := some (.commandArgumentError argIdxU16 (.indexOutOfBounds rci.toUInt16), some ci.toUInt64); break
              let res := cmdResults[rci]!
              if sub >= res.size then
                execErr := some (.commandArgumentError argIdxU16 (.secondaryIndexOutOfBounds rci.toUInt16 sub.toUInt16), some ci.toUInt64); break
              let sl := res[sub]!
              if !sl.hasVal || sl.moved then
                execErr := some (.commandArgumentError argIdxU16 .argumentWithoutValue, some ci.toUInt64); break
              let slInner := rtStripRef sl.ty
              if !(rtSameType loader inner slInner) then
                execErr := some (.commandArgumentError argIdxU16 .typeMismatch, some ci.toUInt64); break
              if sl.isRefVal then
                let rv := heap.roots[sl.rootIdx]!
                if isRef then
                  if isMut && !sl.isMutRef then
                    execErr := some (.commandArgumentError argIdxU16 .typeMismatch, some ci.toUInt64); break
                  callRefOrigins := callRefOrigins.push sl.refOrigins
                  callRefIsMut := callRefIsMut.push isMut
                  callRefArgIdx := callRefArgIdx.push argIdxU16
                  mergedRefOrigins := u64ArrMerge mergedRefOrigins sl.refOrigins
                  meter := meter.chargeCopyLoc REFERENCE_SIZE
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  callArgs := callArgs.push rv
                else
                  if !canCopy then
                    execErr := some (.commandArgumentError argIdxU16 .typeMismatch, some ci.toUInt64); break
                  meter := meter.chargeCopyLoc REFERENCE_SIZE
                  if meter.ok then
                    let pSz := referentMemorySize heap rv meter.plain
                    let tSz := referentMemorySize heap rv meter.traversal
                    meter := meter.chargeReadRef pSz tSz
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  if rv.tag == ValueTag.refPrimElem then
                    let re := heap.readPrimElem rv.a.toNat rv.b.toNat
                    heap := re.heap
                    callArgs := callArgs.push re.val
                  else
                    match heap.readSlotRef rv with
                    | some v0 =>
                      let vc := heap.deepCopy v0; heap := vc.heap
                      callArgs := callArgs.push vc.val
                    | none => return ptbUnsup "failed to read returned ref"
              else if isRef then
                let origs : Array UInt64 := #[((3 : UInt64) <<< 32) ||| (rci.toUInt64 <<< 16) ||| sub.toUInt64]
                callRefOrigins := callRefOrigins.push origs
                callRefIsMut := callRefIsMut.push isMut
                callRefArgIdx := callRefArgIdx.push argIdxU16
                mergedRefOrigins := u64ArrMerge mergedRefOrigins origs
                callHeldRefs := callHeldRefs + 1
                if liveRefCount + callHeldRefs > maxLiveRefs then
                  execErr := some (.insufficientGas, some ci.toUInt64); break
                meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                callArgs := callArgs.push (Value.mkRefRoot sl.rootIdx.toUInt64)
              else if canCopy then
                let rem := if rci < resRemUses.size && resRemUses[rci]! > 0 then resRemUses[rci]! - 1 else 0
                if rci < resRemUses.size then resRemUses := resRemUses.set! rci rem
                let v := heap.roots[sl.rootIdx]!
                if rem == 0 && gc.translationPerCommandBaseCharge.isSome then
                  cmdResults := cmdResults.set! rci (res.set! sub { sl with moved := true })
                  meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  callArgs := callArgs.push v
                else
                  let vc := heap.deepCopy v; heap := vc.heap
                  meter := meter.chargeCopyLoc (abstractMemorySize heap v meter.plain)
                  if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                  callArgs := callArgs.push vc.val
              else
                let v := heap.roots[sl.rootIdx]!
                cmdResults := cmdResults.set! rci (res.set! sub { sl with moved := true })
                meter := meter.chargeMoveLoc (abstractMemorySize heap v meter.plain)
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                callArgs := callArgs.push v
          if execErr.isNone && ai != args.size then
            execErr := some (.arityMismatch, some ci.toUInt64)
          -- Borrow alias conflict check across call reference arguments
          if execErr.isNone && callRefOrigins.size >= 2 then
            for ri in [0:callRefOrigins.size] do
              for rj in [ri + 1:callRefOrigins.size] do
                if (callRefIsMut[ri]! || callRefIsMut[rj]!) &&
                   u64ArrOverlap callRefOrigins[ri]! callRefOrigins[rj]! then
                  let badIdx := if callRefIsMut[ri]! then callRefArgIdx[ri]! else callRefArgIdx[rj]!
                  execErr := some (.commandArgumentError badIdx .invalidReferenceArgument, some ci.toUInt64)
                  break
              if execErr.isSome then break

        -- Execute Move function via Move.Vm.Session.run!
        if execErr.isNone then
          if callMovedGasCoin && isSendFundsCall && callArgs.size == 2 then
            gasSendTo := some (heap.readBox32 callArgs[1]!.a)
          let sess0 := Session.init loader rootPid ecfg meter heap nEnv
          let rr := sess0.run fnId tyArgs callArgs
          meter := rr.session.meter
          heap := rr.session.heap
          nEnv := rr.session.env
          match rr.outcome with
          | .ok retVals =>
            -- Collect events emitted by this call
            let newEvCount := nEnv.rt.events.size
            if allEvents.size.toUInt64 + (newEvCount - eventsTaken).toUInt64 > lim.maxNumEventEmit then
              execErr := some (.insufficientGas, some ci.toUInt64)
            else
              while eventsTaken < newEvCount do
                let evItem := nEnv.rt.events[eventsTaken]!
                let stBcs := if evItem.typeTagBcs.size > 1 && evItem.typeTagBcs[0]! == 7 then
                  evItem.typeTagBcs.extract 1 evItem.typeTagBcs.size else evItem.typeTagBcs
                allEvents := allEvents.push ⟨pkg, modName, data.sender, stBcs, evItem.bcs⟩
                eventsTaken := eventsTaken + 1
              -- Store return values as result slots
              let fn := loader.functions[fnId]!
              let mut retRefCount : UInt64 := 0
              for ri in [0:retVals.size] do
                match instantiateToken loader fn.modId fn.returns[ri]! tyArgs with
                | none => return ptbUnsup "failed to instantiate return type"
                | some rTy =>
                  let isRefR := rtIsRef rTy
                  if isRefR then
                    retRefCount := retRefCount + 1
                    totalRetRefs := totalRetRefs + 1
                  let rrSlot := heap.allocRoot retVals[ri]!
                  heap := rrSlot.heap
                  outSlots := outSlots.push { PtbSlot.empty with
                    hasVal := true, rootIdx := rrSlot.idx.toNat, ty := rTy,
                    isRefVal := isRefR, isMutRef := rtIsMutRef rTy,
                    refOrigins := if isRefR then mergedRefOrigins else #[] }
                  if isRefR then
                    let lu := lastUseOfResult pt.commands ci ri
                    if lu > ci then
                      liveRefLastUse := liveRefLastUse.push lu
                      liveRefAlive := liveRefAlive.push true
                      liveRefCount := liveRefCount + 1
              -- Live references limit & cubic charge (`liveReferences`)
              if liveRefCount + callHeldRefs > maxLiveRefs then
                execErr := some (.insufficientGas, some ci.toUInt64)
              -- Release references whose last use was this command `ci`
              for lri in [0:liveRefAlive.size] do
                if liveRefAlive[lri]! && liveRefLastUse[lri]! == ci then
                  liveRefAlive := liveRefAlive.set! lri false
                  if liveRefCount > 0 then liveRefCount := liveRefCount - 1
              if execErr.isNone && perLiveRefCharge > 0 && liveRefCount > 0 then
                let amt := (liveRefCount * (liveRefCount + 1) * (liveRefCount + 2)) / 6 * perLiveRefCharge
                meter := meter.deductGas amt
                if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)
              match lim.maxPtbReturnedReferences with
              | some mx => if retRefCount > mx then execErr := some (.insufficientGas, some ci.toUInt64)
              | none => ()
              match lim.maxPtbTotalReturnedReferences with
              | some mx => if totalRetRefs > mx then execErr := some (.insufficientGas, some ci.toUInt64)
              | none => ()
          | .err vmErr =>
            let ek := vmErrToExecKind loader pv vmErr
            isMoveAbort := vmErr.major == StatusCode.ABORTED
            execErr := some (ek, some ci.toUInt64)
          | .unimplementedNative _ mn fnm =>
            return ptbUnsup ("unimplemented native: " ++ mn ++ "::" ++ fnm)

      | .publish modBytesArr depIds =>
        nCmdArgs := 0
        -- Charge publish bytes
        let mut totalModBytes : UInt64 := 0
        for mi in [0:modBytesArr.size] do totalModBytes := totalModBytes + modBytesArr[mi]!.size.toUInt64
        meter := meter.chargeBytes totalModBytes gc.packagePublishCostPerByte
        if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)
        else
          -- Fresh package ID
          let newPkgId := deriveFreshId txDig nEnv.txIdsCreated
          nEnv := { nEnv with txIdsCreated := nEnv.txIdsCreated + 1 }
          -- Deserialize, check zero self-address, substitute package ID, re-serialize
          let mut namedMods : Array NamedModule := #[]
          let mut origins : Array Move.Loader.TypeOrigin := #[]
          let mut immediateDeps : Array ByteArray := #[]
          let mut cms : Array CompiledModule := #[]
          for mi in [0:modBytesArr.size] do
            match Move.Format.deserialize modBytesArr[mi]! binCfg with
            | .err _ => execErr := some (.vmVerificationOrDeserializationError, some ci.toUInt64); break
            | .ok cm0 =>
              let mh := cm0.moduleHandles[cm0.selfModuleHandleIdx]!
              if mh.address >= cm0.addressIdentifiers.size || !(isZero32 cm0.addressIdentifiers[mh.address]!) then
                execErr := some (.publishErrorNonZeroAddress, some ci.toUInt64); break
              let addrs1 := cm0.addressIdentifiers.set! mh.address newPkgId
              let cm := { cm0 with addressIdentifiers := addrs1 }
              let mName := cmSelfName cm
              for hi in [0:cm.moduleHandles.size] do
                if hi != cm.selfModuleHandleIdx then
                  immediateDeps := pushUniqueId immediateDeps cm.addressIdentifiers[cm.moduleHandles[hi]!.address]!
              for si in [0:cm.structDefs.size] do
                let dh := cm.datatypeHandles[cm.structDefs[si]!.structHandle]!
                origins := origins.push ⟨mName, String.fromUTF8! cm.identifiers[dh.name]!, newPkgId⟩
              for ei in [0:cm.enumDefs.size] do
                let dh := cm.datatypeHandles[cm.enumDefs[ei]!.enumHandle]!
                origins := origins.push ⟨mName, String.fromUTF8! cm.identifiers[dh.name]!, newPkgId⟩
              match Move.Format.serialize cm cm.version with
              | .err => return ptbUnsup "published module failed to serialize"
              | .ok serBytes =>
                namedMods := namedMods.push ⟨mName, serBytes⟩
                cms := cms.push cm
          -- Build linkage table & verify deps
          if execErr.isNone then
            let mut linkItems : Array LinkageItem := #[]
            let mut depViews : Array MovePackageView := #[]
            for di in [0:depIds.size] do
              let did := depIds[di]!
              let mut depRawOpt : Option ByteArray := none
              -- Check packages published earlier in this tx!
              for pi in [0:newPackages.size] do
                if bytesEq newPackages[pi]!.1 did then
                  depRawOpt := some (newPackages[pi]!.2.encodeObjectBcs txDig 0); break
              if depRawOpt.isNone then
                for ei in [0:inp.extraPkgs.size] do
                  match ObjectView.parse inp.extraPkgs[ei]! with
                  | some v => if v.isPackage && bytesEq v.id did then depRawOpt := some inp.extraPkgs[ei]!; break
                  | none => ()
              if depRawOpt.isNone then depRawOpt := env.pkgs.get did env.epoch
              match depRawOpt with
              | none => execErr := some (.publishUpgradeMissingDependency, some ci.toUInt64); break
              | some draw =>
                match MovePackageView.parseFromObject draw with
                | none => execErr := some (.publishUpgradeMissingDependency, some ci.toUInt64); break
                | some dpv =>
                  let dOrig := dpv.originalId binCfg
                  let mut dup := false
                  for li in [0:linkItems.size] do
                    if bytesEq linkItems[li]!.originalId dOrig then dup := true; break
                  if dup then execErr := some (.invalidLinkage, some ci.toUInt64); break
                  linkItems := linkItems.push ⟨dOrig, ⟨dpv.id, dpv.version⟩⟩
                  depViews := depViews.push dpv
            if execErr.isNone then
              -- Verify all immediate deps (except self) are in linkage
              for idi in [0:immediateDeps.size] do
                let im := immediateDeps[idi]!
                if bytesEq im newPkgId then continue
                let mut found := false
                for li in [0:linkItems.size] do
                  if bytesEq linkItems[li]!.originalId im then found := true; break
                if !found then execErr := some (.publishUpgradeMissingDependency, some ci.toUInt64); break
            if execErr.isNone then
              -- Verify transitive deps and no downgrade
              for dvi in [0:depViews.size] do
                let dv := depViews[dvi]!
                for tli in [0:dv.linkage.size] do
                  let tl := dv.linkage[tli]!
                  let mut foundVer : Option UInt64 := none
                  for li in [0:linkItems.size] do
                    if bytesEq linkItems[li]!.originalId tl.originalId then
                      foundVer := some linkItems[li]!.info.upgradedVersion; break
                  match foundVer with
                  | none => execErr := some (.publishUpgradeMissingDependency, some ci.toUInt64); break
                  | some ov =>
                    if ov < tl.info.upgradedVersion then
                      execErr := some (.publishUpgradeDependencyDowngrade, some ci.toUInt64); break
                if execErr.isSome then break
            if execErr.isNone then
              -- Sort namedMods by BCS name order
              let mut sortedMods := namedMods
              for mi in [1:sortedMods.size] do
                let key := sortedMods[mi]!
                let mut j := mi
                while j > 0 && bcsNameLt key.name sortedMods[j - 1]!.name do
                  sortedMods := sortedMods.set! j sortedMods[j - 1]!
                  j := j - 1
                sortedMods := sortedMods.set! j key
              let mpv : MovePackageView := ⟨newPkgId, 1, sortedMods, origins, linkItems⟩
              let pkgSz := pkgSizeForGas mpv - 80
              if pkgSz > lim.maxMovePackageSize then
                execErr := some (.movePackageTooBig pkgSz lim.maxMovePackageSize, some ci.toUInt64)
              else
                -- Load new package into Loader & run `init` functions
                loader := (loader.addPackage (mpv.toPackageInput binCfg)).linkAllDatatypes
                let newRootPid := match loader.findPackageId newPkgId with | some p => p | none => 0
                for mi in [0:cms.size] do
                  let cm := cms[mi]!
                  let mn := cmSelfName cm
                  match loader.resolveFunction newRootPid newPkgId mn "init" with
                  | none => ()
                  | some initFnId =>
                    let initFn := loader.functions[initFnId]!
                    let nParams := initFn.params.size
                    meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
                    if meter.ok then meter := meter.chargeStLoc
                    if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                    let mut initArgs : Array Value := #[]
                    if nParams == 2 then
                      let rOtw := heap.allocStruct #[Value.mkBool true]
                      heap := rOtw.heap
                      initArgs := #[rOtw.val, Value.mkRefRoot ctxRootIdx.toUInt64]
                    else
                      initArgs := #[Value.mkRefRoot ctxRootIdx.toUInt64]
                    let sess0 := Session.init loader newRootPid ecfg meter heap nEnv
                    let rr := sess0.run initFnId #[] initArgs
                    meter := rr.session.meter; heap := rr.session.heap; nEnv := rr.session.env
                    match rr.outcome with
                    | .ok _ =>
                      let newEvCount := nEnv.rt.events.size
                      if allEvents.size.toUInt64 + (newEvCount - eventsTaken).toUInt64 > lim.maxNumEventEmit then
                        execErr := some (.insufficientGas, some ci.toUInt64); break
                      while eventsTaken < newEvCount do
                        let evItem := nEnv.rt.events[eventsTaken]!
                        let stBcs := if evItem.typeTagBcs.size > 1 && evItem.typeTagBcs[0]! == 7 then
                          evItem.typeTagBcs.extract 1 evItem.typeTagBcs.size else evItem.typeTagBcs
                        allEvents := allEvents.push ⟨newPkgId, mn, data.sender, stBcs, evItem.bcs⟩
                        eventsTaken := eventsTaken + 1
                    | .err vmErr =>
                      isMoveAbort := vmErr.major == StatusCode.ABORTED
                      execErr := some (vmErrToExecKind loader pv vmErr, some ci.toUInt64); break
                    | .unimplementedNative _ mnm fnm =>
                      return ptbUnsup ("unimplemented native in init: " ++ mnm ++ "::" ++ fnm)
                if execErr.isNone then
                  newPackages := newPackages.push (newPkgId, mpv)
                  -- Mint UpgradeCap { id: UID, package: ID, version: u64 = 1, policy: u8 = 0 }
                  let capId := deriveFreshId txDig nEnv.txIdsCreated
                  nEnv := { nEnv with txIdsCreated := nEnv.txIdsCreated + 1 }
                  let (rt1, idErr) := nEnv.rt.newId pv capId
                  nEnv := nEnv.withRuntime rt1
                  if idErr.isSome then execErr := some (.insufficientGas, some ci.toUInt64)
                  else
                    let rCapBox := heap.allocBox32At capId 0
                    let rCapId := rCapBox.heap.allocStruct #[Value.mkAddress rCapBox.idx]
                    let rCapUid := rCapId.heap.allocStruct #[rCapId.val]
                    let rPkgBox := rCapUid.heap.allocBox32At newPkgId 0
                    let rPkgId := rPkgBox.heap.allocStruct #[Value.mkAddress rPkgBox.idx]
                    let rCap := rPkgId.heap.allocStruct #[rCapUid.val, rPkgId.val, Value.mkU64 1, Value.mkU8 0]
                    let rrCap := rCap.heap.allocRoot rCap.val
                    heap := rrCap.heap
                    let capTy := match parseTypeTagBytes loader (structTagBcs idSuiFramework "package" "UpgradeCap" #[]) with | some t => t | none => #[]
                    outSlots := #[{ PtbSlot.empty with hasVal := true, rootIdx := rrCap.idx.toNat, ty := capTy, isObject := true, objId := capId }]

      | .upgrade modBytesArr depIds curPkgId ticketArg =>
        nCmdArgs := 1
        let mut totalModBytes : UInt64 := 0
        for mi in [0:modBytesArr.size] do totalModBytes := totalModBytes + modBytesArr[mi]!.size.toUInt64
        meter := meter.chargeBytes totalModBytes gc.packagePublishCostPerByte
        if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)
        else
          -- Move UpgradeTicket { cap: ID, package: ID, policy: u8, digest: vector<u8> }
          let mut ticketVal := Value.invalid
          match ticketArg with
          | .result rci =>
            if rci < cmdResults.size && cmdResults[rci]!.size == 1 && !cmdResults[rci]![0]!.moved then
              let res := cmdResults[rci]!
              let sl := res[0]!
              ticketVal := heap.roots[sl.rootIdx]!
              cmdResults := cmdResults.set! rci (res.set! 0 { sl with moved := true })
              meter := meter.chargeMoveLoc (abstractMemorySize heap ticketVal meter.plain)
            else execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
          | .nestedResult rci sub =>
            if rci < cmdResults.size && sub < cmdResults[rci]!.size && !cmdResults[rci]![sub]!.moved then
              let res := cmdResults[rci]!
              let sl := res[sub]!
              ticketVal := heap.roots[sl.rootIdx]!
              cmdResults := cmdResults.set! rci (res.set! sub { sl with moved := true })
              meter := meter.chargeMoveLoc (abstractMemorySize heap ticketVal meter.plain)
            else execErr := some (.commandArgumentError 0 .argumentWithoutValue, some ci.toUInt64)
          | _ => execErr := some (.commandArgumentError 0 .typeMismatch, some ci.toUInt64)

          if execErr.isNone && !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)
          if execErr.isNone then
            let cT := heap.containers[ticketVal.a.toNat]!
            let capId := heap.readBox32 heap.containers[cT.vals[0]!.a.toNat]!.vals[0]!.a
            let ticketPkg := heap.readBox32 heap.containers[cT.vals[1]!.a.toNat]!.vals[0]!.a
            let policy := cT.vals[2]!.a.toUInt8
            let digC := heap.containers[cT.vals[3]!.a.toNat]!
            let ticketDigest := digC.bytes.extract 0 digC.len
            let computedDigest := computePackageDigest modBytesArr depIds
            if !(bytesEq curPkgId ticketPkg) then
              execErr := some (.packageUpgradeError (.packageIdDoesNotMatch curPkgId ticketPkg), some ci.toUInt64)
            else if !(bytesEq computedDigest ticketDigest) then
              execErr := some (.packageUpgradeError (.digestDoesNotMatch computedDigest), some ci.toUInt64)
            else
              -- Fetch existing package
              let mut prevRawOpt : Option ByteArray := none
              for pi in [0:newPackages.size] do
                if bytesEq newPackages[pi]!.1 curPkgId then
                  prevRawOpt := some (newPackages[pi]!.2.encodeObjectBcs txDig 0); break
              if prevRawOpt.isNone then
                for ei in [0:inp.extraPkgs.size] do
                  match ObjectView.parse inp.extraPkgs[ei]! with
                  | some v => if v.isPackage && bytesEq v.id curPkgId then prevRawOpt := some inp.extraPkgs[ei]!; break
                  | none => ()
              if prevRawOpt.isNone then prevRawOpt := env.pkgs.get curPkgId env.epoch
              match prevRawOpt with
              | none => execErr := some (.publishUpgradeMissingDependency, some ci.toUInt64)
              | some prevRaw =>
                match MovePackageView.parseFromObject prevRaw with
                | none => execErr := some (.publishUpgradeMissingDependency, some ci.toUInt64)
                | some prevPkg =>
                  let origId := prevPkg.originalId binCfg
                  let newStorageId := deriveFreshId txDig nEnv.txIdsCreated
                  nEnv := { nEnv with txIdsCreated := nEnv.txIdsCreated + 1 }
                  let newVersion := prevPkg.version + 1
                  -- Deserialize old modules for compatibility check
                  let mut oldCms : Array CompiledModule := #[]
                  for omi in [0:prevPkg.modules.size] do
                    match Move.Format.deserialize prevPkg.modules[omi]!.bytes binCfg with
                    | .ok cm => oldCms := oldCms.push cm
                    | .err _ => ()
                  -- Deserialize & substitute originalId on new modules
                  let mut namedMods : Array NamedModule := #[]
                  let mut newCms : Array CompiledModule := #[]
                  let mut immediateDeps : Array ByteArray := #[]
                  for mi in [0:modBytesArr.size] do
                    match Move.Format.deserialize modBytesArr[mi]! binCfg with
                    | .err _ => execErr := some (.vmVerificationOrDeserializationError, some ci.toUInt64); break
                    | .ok cm0 =>
                      let mh := cm0.moduleHandles[cm0.selfModuleHandleIdx]!
                      if mh.address >= cm0.addressIdentifiers.size || !(isZero32 cm0.addressIdentifiers[mh.address]!) then
                        execErr := some (.publishErrorNonZeroAddress, some ci.toUInt64); break
                      let cm := { cm0 with addressIdentifiers := cm0.addressIdentifiers.set! mh.address origId }
                      let mName := cmSelfName cm
                      for hi in [0:cm.moduleHandles.size] do
                        if hi != cm.selfModuleHandleIdx then
                          immediateDeps := pushUniqueId immediateDeps cm.addressIdentifiers[cm.moduleHandles[hi]!.address]!
                      match Move.Format.serialize cm cm.version with
                      | .err => return ptbUnsup "upgraded module failed to serialize"
                      | .ok serBytes =>
                        namedMods := namedMods.push ⟨mName, serBytes⟩
                        newCms := newCms.push cm
                  -- Build upgraded type origin table in newCms order (matching `run.zig:868`)
                  let mut origins : Array Move.Loader.TypeOrigin := #[]
                  let mut usedOldOrigins : Array Bool := Array.replicate prevPkg.typeOrigins.size false
                  if execErr.isNone then
                    for mi in [0:newCms.size] do
                      let cm := newCms[mi]!
                      let mName := cmSelfName cm
                      for si in [0:cm.structDefs.size] do
                        let tName := String.fromUTF8! cm.identifiers[cm.datatypeHandles[cm.structDefs[si]!.structHandle]!.name]!
                        let mut defId := newStorageId
                        for oi in [0:prevPkg.typeOrigins.size] do
                          if prevPkg.typeOrigins[oi]!.moduleName == mName && prevPkg.typeOrigins[oi]!.typeName == tName then
                            defId := prevPkg.typeOrigins[oi]!.definingId
                            usedOldOrigins := usedOldOrigins.set! oi true
                            break
                        origins := origins.push ⟨mName, tName, defId⟩
                      for ei in [0:cm.enumDefs.size] do
                        let tName := String.fromUTF8! cm.identifiers[cm.datatypeHandles[cm.enumDefs[ei]!.enumHandle]!.name]!
                        let mut defId := newStorageId
                        for oi in [0:prevPkg.typeOrigins.size] do
                          if prevPkg.typeOrigins[oi]!.moduleName == mName && prevPkg.typeOrigins[oi]!.typeName == tName then
                            defId := prevPkg.typeOrigins[oi]!.definingId
                            usedOldOrigins := usedOldOrigins.set! oi true
                            break
                        origins := origins.push ⟨mName, tName, defId⟩
                    -- Check existing module did not gain a new `init` function (`analyzeUpgrade`)
                    let enableInitUpg := match Sui.Protocol.lookupFeature pv "enable_init_on_upgrade" with | some b => b | none => false
                    if enableInitUpg then
                      for mi in [0:newCms.size] do
                        let cm := newCms[mi]!
                        if cmHasInit cm then
                          let mName := cmSelfName cm
                          for omi in [0:oldCms.size] do
                            if cmSelfName oldCms[omi]! == mName && !(cmHasInit oldCms[omi]!) then
                              execErr := some (.packageUpgradeError .incompatibleUpgrade, some ci.toUInt64)
                              break
                        if execErr.isSome then break
                  -- Build linkage table & verify deps (including no downgrade vs prevPkg.linkage)
                  let mut linkItems : Array LinkageItem := #[]
                  let mut depViews : Array MovePackageView := #[]
                  if execErr.isNone then
                    for di in [0:depIds.size] do
                      let did := depIds[di]!
                      let mut depRawOpt : Option ByteArray := none
                      for pi in [0:newPackages.size] do
                        if bytesEq newPackages[pi]!.1 did then
                          depRawOpt := some (newPackages[pi]!.2.encodeObjectBcs txDig 0); break
                      if depRawOpt.isNone then
                        for ei in [0:inp.extraPkgs.size] do
                          match ObjectView.parse inp.extraPkgs[ei]! with
                          | some v => if v.isPackage && bytesEq v.id did then depRawOpt := some inp.extraPkgs[ei]!; break
                          | none => ()
                      if depRawOpt.isNone then depRawOpt := env.pkgs.get did env.epoch
                      match depRawOpt with
                      | none => execErr := some (.publishUpgradeMissingDependency, some ci.toUInt64); break
                      | some draw =>
                        match MovePackageView.parseFromObject draw with
                        | none => execErr := some (.publishUpgradeMissingDependency, some ci.toUInt64); break
                        | some dpv =>
                          let dOrig := dpv.originalId binCfg
                          let mut dup := false
                          for li in [0:linkItems.size] do
                            if bytesEq linkItems[li]!.originalId dOrig then dup := true; break
                          if dup then execErr := some (.invalidLinkage, some ci.toUInt64); break
                          linkItems := linkItems.push ⟨dOrig, ⟨dpv.id, dpv.version⟩⟩
                          depViews := depViews.push dpv
                  if execErr.isNone then
                    for idi in [0:immediateDeps.size] do
                      let im := immediateDeps[idi]!
                      if bytesEq im origId then continue
                      let mut found := false
                      for li in [0:linkItems.size] do
                        if bytesEq linkItems[li]!.originalId im then found := true; break
                      if !found then execErr := some (.publishUpgradeMissingDependency, some ci.toUInt64); break
                  if execErr.isNone then
                    for dvi in [0:depViews.size] do
                      let dv := depViews[dvi]!
                      for tli in [0:dv.linkage.size] do
                        let tl := dv.linkage[tli]!
                        let mut foundVer : Option UInt64 := none
                        for li in [0:linkItems.size] do
                          if bytesEq linkItems[li]!.originalId tl.originalId then
                            foundVer := some linkItems[li]!.info.upgradedVersion; break
                        match foundVer with
                        | none => execErr := some (.publishUpgradeMissingDependency, some ci.toUInt64); break
                        | some ov =>
                          if ov < tl.info.upgradedVersion then
                            execErr := some (.publishUpgradeDependencyDowngrade, some ci.toUInt64); break
                      if execErr.isSome then break
                  if execErr.isNone then
                    -- Check upgrade compatibility!
                    match checkUpgradeCompatibility oldCms newCms policy with
                    | some uErr => execErr := some (.packageUpgradeError uErr, some ci.toUInt64)
                    | none =>
                      let mut sortedMods := namedMods
                      for mi in [1:sortedMods.size] do
                        let key := sortedMods[mi]!
                        let mut j := mi
                        while j > 0 && bcsNameLt key.name sortedMods[j - 1]!.name do
                          sortedMods := sortedMods.set! j sortedMods[j - 1]!
                          j := j - 1
                        sortedMods := sortedMods.set! j key
                      let mpv : MovePackageView := ⟨newStorageId, newVersion, sortedMods, origins, linkItems⟩
                      let pkgSz := pkgSizeForGas mpv - 80
                      if pkgSz > lim.maxMovePackageSize then
                        execErr := some (.movePackageTooBig pkgSz lim.maxMovePackageSize, some ci.toUInt64)
                      else
                        loader := (loader.addPackage (mpv.toPackageInput binCfg)).linkAllDatatypes
                        let newRootPid := match loader.findPackageId newStorageId with | some p => p | none => 0
                        -- Run init only for newly added modules
                        for mi in [0:newCms.size] do
                          let cm := newCms[mi]!
                          let mn := cmSelfName cm
                          let mut wasInOld := false
                          for omi in [0:prevPkg.modules.size] do
                            if prevPkg.modules[omi]!.name == mn then wasInOld := true; break
                          if wasInOld then continue
                          match loader.resolveFunction newRootPid origId mn "init" with
                          | none => ()
                          | some initFnId =>
                            let enableInitUpg := match Sui.Protocol.lookupFeature pv "enable_init_on_upgrade" with | some b => b | none => false
                            if !enableInitUpg then
                              execErr := some (.featureNotYetSupported, some ci.toUInt64); break
                            let initFn := loader.functions[initFnId]!
                            meter := meter.chargeSimpleInstr Opcode.mutBorrowLoc
                            if meter.ok then meter := meter.chargeStLoc
                            if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64); break
                            let mut initArgs : Array Value := #[]
                            if initFn.params.size == 2 then
                              let rOtw := heap.allocStruct #[Value.mkBool true]
                              heap := rOtw.heap
                              initArgs := #[rOtw.val, Value.mkRefRoot ctxRootIdx.toUInt64]
                            else
                              initArgs := #[Value.mkRefRoot ctxRootIdx.toUInt64]
                            let sess0 := Session.init loader newRootPid ecfg meter heap nEnv
                            let rr := sess0.run initFnId #[] initArgs
                            meter := rr.session.meter; heap := rr.session.heap; nEnv := rr.session.env
                            match rr.outcome with
                            | .ok _ =>
                              let newEvCount := nEnv.rt.events.size
                              while eventsTaken < newEvCount do
                                let evItem := nEnv.rt.events[eventsTaken]!
                                let stBcs := if evItem.typeTagBcs.size > 1 && evItem.typeTagBcs[0]! == 7 then
                                  evItem.typeTagBcs.extract 1 evItem.typeTagBcs.size else evItem.typeTagBcs
                                allEvents := allEvents.push ⟨newStorageId, mn, data.sender, stBcs, evItem.bcs⟩
                                eventsTaken := eventsTaken + 1
                            | .err vmErr =>
                              isMoveAbort := vmErr.major == StatusCode.ABORTED
                              execErr := some (vmErrToExecKind loader pv vmErr, some ci.toUInt64); break
                            | .unimplementedNative _ mnm fnm =>
                              return ptbUnsup ("unimplemented native in upgrade init: " ++ mnm ++ "::" ++ fnm)
                        if execErr.isNone then
                          newPackages := newPackages.push (newStorageId, mpv)
                          -- Return UpgradeReceipt { cap: ID, package: ID }
                          let rCapBox := heap.allocBox32At capId 0
                          let rCapId := rCapBox.heap.allocStruct #[Value.mkAddress rCapBox.idx]
                          let rPkgBox := rCapId.heap.allocBox32At newStorageId 0
                          let rPkgId := rPkgBox.heap.allocStruct #[Value.mkAddress rPkgBox.idx]
                          let rRec := rPkgId.heap.allocStruct #[rCapId.val, rPkgId.val]
                          let rrRec := rRec.heap.allocRoot rRec.val
                          heap := rrRec.heap
                          let recTy := match parseTypeTagBytes loader (structTagBcs idSuiFramework "package" "UpgradeReceipt" #[]) with | some t => t | none => #[]
                          outSlots := #[{ PtbSlot.empty with hasVal := true, rootIdx := rrRec.idx.toNat, ty := recTy }]

      -- charge_command: pop arguments (and a call's returns)
      if execErr.isNone then
        let pops : UInt64 := nCmdArgs + (if isCallCmd then outSlots.size.toUInt64 else 0)
        meter := meter.charge 1 0 pops 0
        if !meter.ok then execErr := some (.insufficientGas, some ci.toUInt64)
      cmdResults := cmdResults.push outSlots

    -- Return unused compat-converted withdrawal coins (`0x2::coin::send_funds<T>(coin, owner)`)
    if execErr.isNone then
      for wi in [0:withdrawals.size] do
        let wd := withdrawals[wi]!
        if wd.isCompat then
          let sl := inSlots[wd.inputIdx]!
          if sl.hasVal && !sl.moved then
            match loader.findValidPackageId idSuiFramework with
            | none => return ptbUnsup "0x2 framework not loaded for coin::send_funds"
            | some fwPid =>
              match loader.resolveFunction fwPid idSuiFramework "coin" "send_funds" with
              | none => return ptbUnsup "0x2::coin::send_funds not found"
              | some sendFnId =>
                match resolveTypeInputBytes loader wd.innerCoinTypeBcs with
                | none => return ptbUnsup "failed to resolve compat coin inner type for send_funds"
                | some innerT =>
                  let coinVal := heap.roots[sl.rootIdx]!
                  inSlots := inSlots.set! wd.inputIdx { sl with moved := true }
                  let rOwn := heap.allocAddress wd.owner
                  heap := rOwn.heap
                  meter := meter.chargeMoveLoc (abstractMemorySize heap coinVal meter.plain)
                  if meter.ok then meter := meter.chargeMoveLoc (abstractMemorySize heap rOwn.val meter.plain)
                  let lastCmdOpt : Option UInt64 :=
                    if pt.commands.size > 0 then some (pt.commands.size - 1).toUInt64 else some 0
                  if !meter.ok then
                    execErr := some (.insufficientGas, lastCmdOpt); break
                  let sess0 := Session.init loader fwPid ecfg meter heap nEnv
                  let rr := sess0.run sendFnId #[innerT] #[coinVal, rOwn.val]
                  meter := rr.session.meter
                  heap := rr.session.heap
                  nEnv := rr.session.env
                  match rr.outcome with
                  | .ok _ =>
                    meter := meter.charge 1 0 2 0
                    if !meter.ok then
                      execErr := some (.insufficientGas, lastCmdOpt); break
                  | .err vmErr =>
                    let ek := vmErrToExecKind loader pv vmErr
                    isMoveAbort := vmErr.major == StatusCode.ABORTED
                    execErr := some (ek, lastCmdOpt); break
                  | .unimplementedNative _ mn fnm =>
                    return ptbUnsup ("unimplemented native in send_funds: " ++ mn ++ "::" ++ fnm)

    -- Check unused non-drop command results
    if execErr.isNone then
      for rci in [0:cmdResults.size] do
        let res := cmdResults[rci]!
        for sub in [0:res.size] do
          let sl := res[sub]!
          if sl.hasVal && !sl.moved && !(rtHasDrop loader sl.ty) then
            execErr := some (.unusedValueWithoutDrop rci.toUInt16 sub.toUInt16, none)
            break
        if execErr.isSome then break

    -- Capture world-store misses from ObjectRuntime (for on-demand verified historical child fetch)
    for mi in [0:nEnv.rt.missedObjects.size] do
      let mo := nEnv.rt.missedObjects[mi]!
      let vOpt : Option UInt64 := if mo.exactVersion then some mo.versionBound else
        match inp.hints.findInputDigest mo.id none with
        | some r => some r.version
        | none => none
      let expDig : Option ByteArray := match inp.hints.findInputDigest mo.id vOpt with
        | some r => some r.digest
        | none => none
      missing := missing.addObject ⟨mo.id, vOpt, mo.versionBound, expDig⟩
    for mi in [0:nEnv.rt.missedBalances.size] do
      let (bOwn, bTy) := nEnv.rt.missedBalances[mi]!
      missing := missing.addBalance bOwn bTy
      let accFieldId := accumulatorFieldIdForType bOwn bTy
      missing := missing.addObject ⟨accFieldId, none, Move.ObjectRuntime.SEQUENCE_NUMBER_MAX, none⟩

    let usedImplicitClock := nEnv.rt.clockRootIdx.isSome
    let usedImplicitAccRoot := nEnv.rt.funds.size > 0

    -- Post-command Context::finish + ObjectRuntime.finishFor + finish_gas_coin
    if execErr.isNone then
      -- Write back unmoved mutable input objects
      let mut byValShared : Array ByteArray := #[]
      for ii in [0:inSlots.size] do
        let sl := inSlots[ii]!
        if sl.isObject && sl.objMutable then
          if sl.hasVal && !sl.moved then
            let v := heap.roots[sl.rootIdx]!
            match serializeValue loader heap sl.ty v with
            | none => return ptbUnsup "failed to serialize unmoved input object"
            | some bcsBytes =>
              let tagBcs := encodeTypeTagBcs loader sl.ty false
              let trRes := nEnv.rt.transfer pv sl.objOwner sl.objId tagBcs bcsBytes true
              nEnv := nEnv.withRuntime trRes.rt
              if trRes.err.isSome then
                execErr := some (.vmInvariantViolation, none); break
          else if sl.isSharedByValue then
            byValShared := byValShared.push sl.objId
      -- Write back unmoved GasCoin
      if execErr.isNone && !st.gasless && gasSlot.hasVal && !gasSlot.moved then
        let v := heap.roots[gasSlot.rootIdx]!
        match serializeValue loader heap gasSlot.ty v with
        | none => return ptbUnsup "failed to serialize gas coin"
        | some bcsBytes =>
          let trRes := nEnv.rt.transfer pv gasSlot.objOwner gasSlot.objId gasCoinTypeTagBcs bcsBytes true
          nEnv := nEnv.withRuntime trRes.rt
          if trRes.err.isSome then execErr := some (.vmInvariantViolation, none)

      -- Finish ObjectRuntime
      if execErr.isNone then
        match nEnv.rt.finishFor heap pv with
        | .err fe =>
          match fe with
          | .circular cid => execErr := some (.circularObjectOwnership cid, none)
          | .invariant => execErr := some (.vmInvariantViolation, none)
        | .ok fr =>
          -- Record loaded runtime objects
          for li in [0:fr.loaded.size] do
            let lc := fr.loaded[li]!
            match inp.objs.get lc.id lc.version with
            | some raw =>
              match ObjectView.parse raw with
              | some ov =>
                st := { st with loaded := st.loaded.push ⟨ov.id, ov.version, ov.digest, ov.ownerBytes, ov.storageRebate, ov.prevTx⟩ }
                if lc.modified then st := { st with modified := pushUniqueId st.modified ov.id }
              | none => ()
            | none => ()

          -- Refund gas budget to gas coin write (or to recipient's balance on `coin::send_funds`)
          let mut writes := fr.writes
          let mut createdIds := fr.created
          let mut gasBalChangeNeg := false
          let mut gasBalChangeMag : UInt64 := 0
          let mut gasRefundEv : Option (ByteArray × UInt64) := none
          if !st.gasless then
            match gasSendTo with
            | some rcpt =>
              -- `coin::send_funds(GasCoin, rcpt)`: refund budget to recipient's address balance
              gasRefundEv := some (rcpt, st.budget)
              if st.payer.isSome then
                gasBalChangeNeg := true; gasBalChangeMag := st.totalSmashed
              st := { st with chargeCoin := none, chargeAddr := rcpt }
            | none =>
              let targetGasId := if st.payer.isSome then gasEphemeralId else st.gasIds[0]!
              let mut foundWi : Option Nat := none
              for wi in [0:writes.size] do
                if bytesEq writes[wi]!.id targetGasId then foundWi := some wi; break
              match foundWi with
              | none => return ptbUnsup "gas coin wrapped or destroyed"
              | some wi =>
                let gw := writes[wi]!
                let curB := getCoinValueContents gw.bcs
                let nb := curB + st.budget
                if nb < curB then execErr := some (.coinBalanceOverflow, none)
                else
                  let gw1 := { gw with bcs := setCoinValueContents gw.bcs nb }
                  writes := writes.set! wi gw1
                  if st.payer.isSome then
                    if gasMoved then
                      gasBalChangeNeg := true; gasBalChangeMag := st.totalSmashed
                      st := { st with chargeCoin := some gasEphemeralId }
                    else
                      -- Left in place: settle difference back to payer balance, drop ephemeral coin write
                      if nb >= st.totalSmashed then
                        gasBalChangeNeg := false; gasBalChangeMag := nb - st.totalSmashed
                      else
                        gasBalChangeNeg := true; gasBalChangeMag := st.totalSmashed - nb
                      let mut ws2 : Array Move.ObjectRuntime.Transfer := Array.emptyWithCapacity (writes.size - 1)
                      for k in [0:writes.size] do if k != wi then ws2 := ws2.push writes[k]!
                      writes := ws2
                      let mut cr2 : Array ByteArray := Array.emptyWithCapacity createdIds.size
                      for k in [0:createdIds.size] do if !(bytesEq createdIds[k]! gasEphemeralId) then cr2 := cr2.push createdIds[k]!
                      createdIds := cr2

          -- Record all Move writes, check max_move_object_size & collect coin deny list pairs
          if execErr.isNone then
            for wi in [0:writes.size] do
              let w := writes[wi]!
              if w.bcs.size.toUInt64 > lim.maxMoveObjectSize then
                execErr := some (.moveObjectTooBig w.bcs.size.toUInt64 lim.maxMoveObjectSize, none); break
              let tyRT := match parseTypeTagBytes loader w.typeTagBcs with | some t => t | none => #[]
              let hdr := moveObjectHeader w.typeTagBcs (rtHasStore loader tyRT)
              st := st.putWritten ⟨w.id, hdr, w.bcs, w.owner.encodeBcs, 0, ByteArray.empty, false, none⟩
              if (st.findInput w.id).isSome || (st.findLoaded w.id).isSome then
                st := { st with modified := pushUniqueId st.modified w.id }
              -- Deny list v2 pair collection for non-SUI Coin<T>
              match isCoinTypeTag w.typeTagBcs with
              | some innerT =>
                if !(bytesEq innerT suiCoinTypeTagBcs) then
                  let partyOwner := ev >= 4 || (match Sui.Protocol.lookupFeature pv "use_coin_party_owner" with | some b => b | none => false)
                  let oAddrOpt : Option ByteArray := match w.owner with
                    | .address a => some a
                    | .object a => if partyOwner then some a else none
                    | .consensus _ a => if partyOwner then some a else none
                    | _ => none
                  match oAddrOpt with
                  | some a => denyPairs := addDenyPairUnique denyPairs (canonicalTypeTagString innerT) a
                  | none => ()
              | none => ()

          -- Record created, deleted, published packages, accumulator events, and events
          if execErr.isNone then
            for k in [0:createdIds.size] do st := { st with created := pushUniqueId st.created createdIds[k]! }
            for k in [0:fr.deleted.size] do
              let did := fr.deleted[k]!
              st := { st with deleted := pushUniqueId st.deleted did }
              if (st.findInput did).isSome || (st.findLoaded did).isSome then
                st := { st with modified := pushUniqueId st.modified did }
            for pi in [0:newPackages.size] do
              let (pid, mpv) := newPackages[pi]!
              st := st.putWritten ⟨pid, ByteArray.empty, ByteArray.empty, ByteArray.empty.push 3, 0, ByteArray.empty, true, some mpv⟩
              st := { st with created := pushUniqueId st.created pid }
            -- Accumulator events (track PTB-emitted slice `[ptbAccStart, ptbAccEnd)` for conservation)
            let accStart := st.acc.size
            for ai in [0:fr.accEvents.size] do
              let ae := fr.accEvents[ai]!
              let accVal : AccValue :=
                if ae.isEventRef then
                  let idx := ae.val.toNat
                  if idx < allEvents.size then
                    let evOne := encodeTransactionEvents #[allEvents[idx]!]
                    -- Skip the 1-byte vec length prefix to hash single Event
                    let evRaw := evOne.extract 1 evOne.size
                    .eventDigest #[(ae.val, hashWithPrefix "Event::" evRaw)]
                  else .eventDigest #[]
                else .integer ae.val
              st := { st with acc := st.acc.push ⟨ae.accumulatorId, ae.targetAddr, ae.targetTypeTagBcs, ae.action == 1, accVal⟩ }
              match isBalanceTypeTag ae.targetTypeTagBcs with
              | some innerT =>
                if !(bytesEq innerT suiCoinTypeTagBcs) then
                  denyPairs := addDenyPairUnique denyPairs (canonicalTypeTagString innerT) ae.targetAddr
              | none => ()
            match gasRefundEv with
            | some (rcpt, amt) =>
              if amt != 0 then
                st := { st with acc := st.acc.push ⟨balanceAccumulatorId rcpt, rcpt, suiBalanceTagBcs, false, .integer amt⟩ }
            | none => ()
            if gasBalChangeMag != 0 then
              match st.payer with
              | some payer =>
                st := { st with acc := st.acc.push ⟨balanceAccumulatorId payer, payer, suiBalanceTagBcs, gasBalChangeNeg, .integer gasBalChangeMag⟩ }
              | none => ()
            st := { st with ptbAccStart := accStart, ptbAccEnd := st.acc.size }
            -- Shared-by-value check: must remain Shared or be Deleted
            for bi in [0:byValShared.size] do
              let sid := byValShared[bi]!
              match st.findWritten sid with
              | some wi =>
                let ob := st.written[wi]!.ownerBcs
                if ob.size != 9 || ob[0]! != 2 then
                  execErr := some (.sharedObjectOperationNotAllowed, none); break
              | none =>
                if !(idIn st.deleted sid) then
                  execErr := some (.sharedObjectOperationNotAllowed, none); break
            st := { st with events := allEvents }

    -- Sync meter back to st.gas
    st := { st with gas := { st.gas with meter := meter } }
    if !usedImplicitClock then st := { st with clockRead := none }
    if !usedImplicitAccRoot then st := { st with accRootRead := none }

  -- 7. Coin deny list v2 charge & check
  if execErr.isNone && denyPairs.size > 0 then
    let costPerByte := match Sui.Protocol.nativeCost pv "dynamic_field_borrow_child_object_type_cost_per_byte" with
      | some v => v | none => 0
    let (g1, ok) := st.gas.chargeStorageRead (Move.Gas.u64MulSat (Move.Gas.u64MulSat 1000 costPerByte) denyPairs.size.toUInt64)
    st := { st with gas := g1 }
    if !ok then execErr := some (.insufficientGas, none)
    if (st.findInput idDenyList).isNone then
      st := { st with perEpochDenyList := true }
    if execErr.isNone then
      match checkCoinDenyListV2 inp.objs env.epoch denyPairs with
      | some dErr => execErr := some (dErr, none)
      | none => ()

  -- 8. Gas rounding, storage metering, and error rollback
  if iffwShortCircuit then
    st := { st.ensureActiveInputsMutated with chargeCoin := none, payer := some data.gasData.owner }
  else if !bumpOnly then
    -- Legacy V2 gas charging path
    let (g1, compOk) := st.gas.bucketizeComputation isMoveAbort
    st := { st with gas := g1 }
    if !compOk && execErr.isNone then execErr := some (.insufficientGas, none)
    if execErr.isSome then
      match st.reset with
      | some st1 => st := st1
      | none => return ptbUnsup "legacy reset failed"
    st := st.ensureActiveInputsMutated
    match st.collectStorageAndRebate with
    | none => return ptbUnsup "legacy collectStorage failed"
    | some st1 => st := st1
    if !st.gas.chargeStorageAndRebate then
      match st.reset with
      | none => return ptbUnsup "legacy storage oog reset failed"
      | some st2 =>
        st := st2.ensureActiveInputsMutated
        if gm < 4 then
          st := { st with gas := st.gas.adjustComputationOnOutOfGas }
          match st.collectRebateOnly with
          | some st3 => st := st3
          | none => return ptbUnsup "legacy v1 collectRebate failed"
          if execErr.isNone then execErr := some (.insufficientGas, none)
        else
          match st.collectStorageAndRebate with
          | none => return ptbUnsup "legacy retry collectStorage failed"
          | some st3 =>
            st := st3
            if !st.gas.chargeStorageAndRebate then
              match st.reset with
              | none => return ptbUnsup "legacy second reset failed"
              | some st4 =>
                st := { st4.ensureActiveInputsMutated with gas := st4.gas.adjustComputationOnOutOfGas }
                match st.collectRebateOnly with
                | some st5 => st := st5
                | none => return ptbUnsup "legacy second collectRebate failed"
            if execErr.isNone then execErr := some (.insufficientGas, none)
  else
    -- Bump-only V3 gas charging path
    if ranPtb || (st.gas.preExecution > 0 && preExecOk) then
      let (g1, compOk) := st.gas.bucketizeComputation isMoveAbort
      st := { st with gas := g1 }
      if !compOk && execErr.isNone then execErr := some (.insufficientGas, none)
    if execErr.isNone then
      match st.meterStorage with
      | none => return ptbUnsup "meterStorage overflow"
      | some (st1, storOk) =>
        st := st1
        if !storOk then execErr := some (.insufficientGas, none)
    if execErr.isSome then
      match st.handleErrorV3 with
      | none => return ptbUnsup "handleErrorV3 failed"
      | some st1 => st := st1

  -- 9. Compute GasCostSummary & apply payment
  let mut summary := if iffwShortCircuit then GasCostSummary.zero else st.gas.summary
  if iffwShortCircuit then
    ()
  else if st.gasless then
    summary := if execErr.isSome then GasCostSummary.zero
      else ⟨summary.storageRebate, 0, summary.storageRebate, summary.nonRefundableStorageFee⟩
  else
    match st.applyPayment summary with
    | none => return ptbUnsup "applyPayment failed"
    | some st1 => st := st1

  -- 9b. Post-execution conservation checks (`zui/src/exec/ptb/conservation.zig`)
  if ev >= 4 && !iffwShortCircuit then
    let simpleCons := match Sui.Protocol.lookupFeature pv "simple_conservation_checks" with | some b => b | none => false
    let suiOk := !simpleCons || checkSuiConserved st summary
    let abBudgets := computeInputReservations data withdrawals gc.enableGasless
    let abOk := checkAddressBalanceChanges st.acc st.ptbAccStart st.ptbAccEnd abBudgets
    if !(suiOk && abOk) then
      if bumpOnly then
        st := { st with
          written := #[], modified := #[], created := #[], deleted := #[],
          acc := #[], ptbAccStart := 0, ptbAccEnd := 0, events := #[],
          chargeCoin := none, payer := some data.gasData.owner }
        st := st.ensureActiveInputsMutated
        summary := GasCostSummary.zero
        execErr := some (.vmInvariantViolation, none)
      else
        execErr := some (.vmInvariantViolation, none)

  -- 10. Finalize written objects (lamport version, shared initial version, prev_tx, storage_rebate)
  let lamport : UInt64 := maxVer + 1
  let reshareSame := match Sui.Protocol.lookupFeature pv "reshare_at_same_initial_version" with | some b => b | none => false
  let mut wsFinal : Array PtbWriteEntry := Array.emptyWithCapacity st.written.size
  for i in [0:st.written.size] do
    let mut w := st.written[i]!
    if w.isPackage then
      match w.pkgView with
      | none => return ptbUnsup "missing package view"
      | some mpv =>
        let rawObj := mpv.encodeObjectBcs txDig w.storageRebate
        wsFinal := wsFinal.push { w with bytes := rawObj }
    else
      if w.ownerBcs.size == 9 && w.ownerBcs[0]! == 2 then
        if idIn st.created w.id then
          w := { w with ownerBcs := Fast.push64 (ByteArray.empty.push 2) lamport }
        else if reshareSame then
          match st.findInput w.id with
          | some ii =>
            let io := st.inputs[ii]!.ownerBcs
            if io.size == 9 && io[0]! == 2 then w := { w with ownerBcs := io }
          | none => ()
      let rawObj := encodeMoveObjectBcs w.header lamport w.contents w.ownerBcs txDig w.storageRebate
      wsFinal := wsFinal.push { w with bytes := rawObj }
  st := { st with written := wsFinal }

  -- 11. Dependencies (receiving objects actually loaded + input prev_tx, sorted unique, no zero32)
  let disableDeps := match Sui.Protocol.lookupFeature pv "disable_effects_tx_dependencies" with | some b => b | none => false
  let mut finalDeps : Array ByteArray := #[]
  if !disableDeps then
    for ri in [0:receivingRefs.size] do
      let rc := receivingRefs[ri]!
      match st.findLoaded rc.id with
      | some li =>
        let lm := st.loaded[li]!
        if lm.version == rc.version && bytesEq lm.digest rc.digest && lm.ownerBcs.size > 0 && lm.ownerBcs[0]! == 0 then
          deps := deps.push lm.prevTx
      | none => ()
    let mut nonZeroDeps : Array ByteArray := #[]
    for i in [0:deps.size] do
      if !(isZero32 deps[i]!) then nonZeroDeps := nonZeroDeps.push deps[i]!
    finalDeps := sortUniqueIds nonZeroDeps

  let status : ExecutionStatus := match execErr with
    | none => .success
    | some (ek, cmdOpt) => .failure ek cmdOpt

  let eventsBcsOpt : Option ByteArray :=
    if st.events.size == 0 then none else some (encodeTransactionEvents st.events)
  let evDigOpt : Option ByteArray :=
    match eventsBcsOpt with | some e => some (evDigest e) | none => none

  let mut outWritten : Array WrittenObject := Array.emptyWithCapacity st.written.size
  for i in [0:st.written.size] do
    outWritten := outWritten.push ⟨st.written[i]!.id, st.written[i]!.bytes⟩

  -- 12. Encode TransactionEffects (V2 or V1)
  if ef.enableEffectsV2 then
    -- Collect all changed IDs (written, modified, created, deleted, accumulator writes)
    let mut allChIdsRaw : Array ByteArray := #[]
    for i in [0:st.written.size] do allChIdsRaw := allChIdsRaw.push st.written[i]!.id
    for i in [0:st.modified.size] do allChIdsRaw := allChIdsRaw.push st.modified[i]!
    for i in [0:st.created.size] do allChIdsRaw := allChIdsRaw.push st.created[i]!
    for i in [0:st.deleted.size] do allChIdsRaw := allChIdsRaw.push st.deleted[i]!
    for i in [0:st.acc.size] do allChIdsRaw := allChIdsRaw.push st.acc[i]!.id
    let allChIds := sortUniqueIds allChIdsRaw

    let mut changes : Array ChangedObjectV2 := Array.emptyWithCapacity allChIds.size
    let mut gasObjIdx : Option UInt32 := none
    for i in [0:allChIds.size] do
      let id := allChIds[i]!
      if st.payer.isNone && st.gasIds.size > 0 && bytesEq st.gasIds[0]! id then
        gasObjIdx := some i.toUInt32
      -- Check if accumulator write (merge all events for the same accumulator id)
      let mut accMatch : Option PtbAccEntry := none
      let mut accCount : Nat := 0
      let mut accMergeSum : UInt64 := 0
      let mut accSplitSum : UInt64 := 0
      let mut accEvItems : Array (UInt64 × ByteArray) := #[]
      let mut accIsEv := false
      for ai in [0:st.acc.size] do
        let ae := st.acc[ai]!
        if bytesEq ae.id id then
          if accCount == 0 then accMatch := some ae
          accCount := accCount + 1
          match ae.val with
          | .integer v =>
            if ae.isSplit then accSplitSum := accSplitSum + v
            else accMergeSum := accMergeSum + v
          | .eventDigest items =>
            accIsEv := true
            for ei in [0:items.size] do accEvItems := accEvItems.push items[ei]!
          | _ => ()
      if accCount > 1 then
        match accMatch with
        | some first =>
          if accIsEv then
            accMatch := some { first with isSplit := false, val := .eventDigest accEvItems }
          else
            let isSp := accSplitSum > accMergeSum
            let netV := if isSp then accSplitSum - accMergeSum else accMergeSum - accSplitSum
            accMatch := some { first with isSplit := isSp, val := .integer netV }
        | none => ()
      let inSt : ObjectIn :=
        match st.modifiedAt id with
        | some m => .exist m.version m.digest m.ownerBcs
        | none => .notExist
      let outSt : ObjectOut :=
        match accMatch with
        | some ae => .accumulatorWriteV1 ae.addr ae.typeTagBcs ae.isSplit ae.val
        | none =>
          match st.findWritten id with
          | some wi =>
            let w := st.written[wi]!
            if w.isPackage then
              let pVer := match w.pkgView with | some pv => pv.version | none => 1
              .packageWrite pVer (objDigest w.bytes)
            else
              .objectWrite (objDigest w.bytes) w.ownerBcs
          | none => .notExist
      let idOp : UInt8 :=
        if idIn st.created id then 1
        else if idIn st.deleted id then 2
        else 0
      changes := changes.push ⟨id, inSt, outSt, idOp⟩

    -- Unchanged consensus objects (shared read-only + cancelled + per-epoch deny list + implicit 0x6 / 0xacc)
    let mut unch : Array UnchangedConsensusEntry := #[]
    for i in [0:st.inputs.size] do
      let x := st.inputs[i]!
      if x.isShared && !(idIn allChIds x.id) then
        unch := unch.push ⟨x.id, .readOnlyRoot x.view.version x.view.digest⟩
    for i in [0:st.cancelledShared.size] do
      let (cid, ckind, cver) := st.cancelledShared[i]!
      let ck : UnchangedConsensusKind :=
        if ckind == 1 then .mutateConsensusStreamEnded cver
        else if ckind == 2 then .readConsensusStreamEnded cver
        else .cancelled cver
      unch := unch.push ⟨cid, ck⟩
    if st.perEpochDenyList then
      unch := unch.push ⟨idDenyList, .perEpochConfig⟩
    match st.clockRead with
    | some cr =>
      let mut hasC := idIn allChIds idClock
      for ui in [0:unch.size] do if bytesEq unch[ui]!.id idClock then hasC := true; break
      if !hasC then unch := unch.push ⟨idClock, .readOnlyRoot cr.version cr.digest⟩
    | none => ()
    match st.accRootRead with
    | some ar =>
      let mut hasA := idIn allChIds idAccumulatorRoot
      for ui in [0:unch.size] do if bytesEq unch[ui]!.id idAccumulatorRoot then hasA := true; break
      if !hasA then unch := unch.push ⟨idAccumulatorRoot, .readOnlyRoot ar.version ar.digest⟩
    | none => ()

    let fx2 : EffectsV2 := ⟨status, env.epoch, summary, txDig, gasObjIdx, evDigOpt,
      finalDeps, lamport, changes, unch, none⟩
    return .done ⟨fx2.encodeBcs, eventsBcsOpt, outWritten, status, summary, missing⟩
  else
    -- Effects V1
    let mut wIdsRaw : Array ByteArray := Array.emptyWithCapacity st.written.size
    for i in [0:st.written.size] do wIdsRaw := wIdsRaw.push st.written[i]!.id
    let wIds := sortUniqueIds wIdsRaw

    let mut dIdsRaw : Array ByteArray := #[]
    for i in [0:st.modified.size] do
      let mid := st.modified[i]!
      if (st.findWritten mid).isNone then dIdsRaw := dIdsRaw.push mid
    for i in [0:st.deleted.size] do
      let did := st.deleted[i]!
      if !(idIn st.modified did) then dIdsRaw := dIdsRaw.push did
    let dIds := sortUniqueIds dIdsRaw

    let delDig := Id.run do
      let mut b := ByteArray.emptyWithCapacity 32
      for _ in [0:32] do b := b.push 99
      return b
    let wrapDig := Id.run do
      let mut b := ByteArray.emptyWithCapacity 32
      for _ in [0:32] do b := b.push 88
      return b

    let mut mav : Array (ByteArray × UInt64) := #[]
    let mut createdArr : Array RefOwner := #[]
    let mut mutatedArr : Array RefOwner := #[]
    let mut unwrappedArr : Array RefOwner := #[]
    let mut gasObjV1 := zeroGasObjectV1
    for i in [0:wIds.size] do
      let id := wIds[i]!
      let wi := match st.findWritten id with | some x => x | none => 0
      let w := st.written[wi]!
      let ver := if w.isPackage then (match w.pkgView with | some pv => pv.version | none => 1) else lamport
      let ro : RefOwner := ⟨⟨id, ver, objDigest w.bytes⟩, w.ownerBcs⟩
      match st.chargeCoin with
      | some cid => if bytesEq cid id then gasObjV1 := ro
      | none => ()
      if idIn st.modified id then
        match st.modifiedAt id with
        | some m => mav := mav.push (id, m.version)
        | none => ()
        mutatedArr := mutatedArr.push ro
      else if idIn st.created id then
        createdArr := createdArr.push ro
      else
        unwrappedArr := unwrappedArr.push ro

    let mut deletedArr : Array ObjRef := #[]
    let mut unwrappedDelArr : Array ObjRef := #[]
    let mut wrappedArr : Array ObjRef := #[]
    for i in [0:dIds.size] do
      let id := dIds[i]!
      if idIn st.modified id then
        match st.modifiedAt id with
        | some m => mav := mav.push (id, m.version)
        | none => ()
        if idIn st.deleted id then deletedArr := deletedArr.push ⟨id, lamport, delDig⟩
        else wrappedArr := wrappedArr.push ⟨id, lamport, wrapDig⟩
      else
        unwrappedDelArr := unwrappedDelArr.push ⟨id, lamport, delDig⟩

    let mut sharedArr : Array ObjRef := #[]
    for i in [0:st.inputs.size] do
      let x := st.inputs[i]!
      if x.isShared then sharedArr := sharedArr.push ⟨x.id, x.view.version, x.view.digest⟩

    let fx1 : EffectsV1 := ⟨status, env.epoch, summary, mav, sharedArr, txDig,
      createdArr, mutatedArr, unwrappedArr, deletedArr, unwrappedDelArr, wrappedArr,
      gasObjV1, evDigOpt, finalDeps⟩
    return .done ⟨fx1.encodeBcs, eventsBcsOpt, outWritten, status, summary, missing⟩

end Exec
end Sui
