import Fast

/-!
# Move Binary Format (v1–v7): Deserializer, Bounds Checker, and Serializer

Exact port of Mysten's `move-binary-format` (Sui 1.83.1 / 1.84.0) modeled closely on
`zui/src/move/format/{status,file_format,deserializer,check_bounds,serializer}.zig`.

Layout choices (first-order Lean 4 for both `leanc` and official Lean 4.36.0):
* Signature tokens (`SignatureToken`) are flat preorder arrays of `TokenNode`s (no recursion,
  no polymorphic lists). Preorder traversal is a linear loop; sub-tokens are index ranges or
  slices.
* Instructions (`Bytecode`) are flat records `{ op, idx, imm }`; `LdU128` and `LdU256` store
  their 32-byte little-endian immediates in `CompiledModule.wide`.
* Every error returns the exact `StatusCode`, optional `subStatus`, `IndexEntry` trail, and
  `OffsetEntry` trail produced by Rust `CompiledModule::deserialize_with_config`.
-/

namespace Move
namespace Format

-- ============================================================================
-- StatusCode (move-core-types vm_status::StatusCode)
-- ============================================================================

abbrev StatusCode := Nat

namespace StatusCode

def UNKNOWN_VALIDATION_STATUS : StatusCode := 0
def UNKNOWN_VERIFICATION_ERROR : StatusCode := 1000
def INDEX_OUT_OF_BOUNDS : StatusCode := 1001
def INVALID_SIGNATURE_TOKEN : StatusCode := 1003
def RECURSIVE_DATATYPE_DEFINITION : StatusCode := 1005
def FIELD_MISSING_TYPE_ABILITY : StatusCode := 1006
def INVALID_FALL_THROUGH : StatusCode := 1007
def NEGATIVE_STACK_SIZE_WITHIN_BLOCK : StatusCode := 1009
def INVALID_MAIN_FUNCTION_SIGNATURE : StatusCode := 1011
def DUPLICATE_ELEMENT : StatusCode := 1012
def INVALID_MODULE_HANDLE : StatusCode := 1013
def UNIMPLEMENTED_HANDLE : StatusCode := 1014
def LOOKUP_FAILED : StatusCode := 1017
def TYPE_MISMATCH : StatusCode := 1020
def MISSING_DEPENDENCY : StatusCode := 1021
def POP_WITHOUT_DROP_ABILITY : StatusCode := 1023
def NO_MODULE_HANDLES : StatusCode := 1068
def NUMBER_OF_TYPE_ARGUMENTS_MISMATCH : StatusCode := 1076
def TOO_MANY_LOCALS : StatusCode := 1089
def INVALID_ENUM_SWITCH : StatusCode := 1133
def UNKNOWN_INVARIANT_VIOLATION_ERROR : StatusCode := 2000
def EMPTY_VALUE_STACK : StatusCode := 2003
def PC_OVERFLOW : StatusCode := 2005
def VERIFICATION_ERROR : StatusCode := 2006
def STORAGE_ERROR : StatusCode := 2008
def INTERNAL_TYPE_ERROR : StatusCode := 2009
def UNREACHABLE : StatusCode := 2011
def UNKNOWN_BINARY_ERROR : StatusCode := 3000
def MALFORMED : StatusCode := 3001
def BAD_MAGIC : StatusCode := 3002
def UNKNOWN_VERSION : StatusCode := 3003
def UNKNOWN_TABLE_TYPE : StatusCode := 3004
def UNKNOWN_SIGNATURE_TYPE : StatusCode := 3005
def UNKNOWN_SERIALIZED_TYPE : StatusCode := 3006
def UNKNOWN_OPCODE : StatusCode := 3007
def BAD_HEADER_TABLE : StatusCode := 3008
def UNEXPECTED_SIGNATURE_TYPE : StatusCode := 3009
def DUPLICATE_TABLE : StatusCode := 3010
def UNKNOWN_ABILITY : StatusCode := 3013
def UNKNOWN_NATIVE_STRUCT_FLAG : StatusCode := 3014
def BAD_U16 : StatusCode := 3017
def BAD_U32 : StatusCode := 3018
def BAD_U64 : StatusCode := 3019
def BAD_U128 : StatusCode := 3020
def BAD_U256 : StatusCode := 3021
def VALUE_SERIALIZATION_ERROR : StatusCode := 3022
def VALUE_DESERIALIZATION_ERROR : StatusCode := 3023
def CODE_DESERIALIZATION_ERROR : StatusCode := 3024
def INVALID_FLAG_BITS : StatusCode := 3025
def TRAILING_BYTES : StatusCode := 3026
def UNKNOWN_ENUM_FLAG : StatusCode := 3027
def UNKNOWN_JUMP_TABLE_FLAG : StatusCode := 3028
def DEPRECATED_BYTECODE_FORMAT : StatusCode := 3029
def EMPTY_PACKAGE : StatusCode := 3030
def UNKNOWN_RUNTIME_STATUS : StatusCode := 4000
def EXECUTED : StatusCode := 4001
def OUT_OF_GAS : StatusCode := 4002
def ABORTED : StatusCode := 4016
def ARITHMETIC_ERROR : StatusCode := 4017
def VECTOR_OPERATION_ERROR : StatusCode := 4018
def EXECUTION_STACK_OVERFLOW : StatusCode := 4020
def CALL_STACK_OVERFLOW : StatusCode := 4021
def VARIANT_TAG_MISMATCH : StatusCode := 4030

def name (s : StatusCode) : String :=
  if s == INDEX_OUT_OF_BOUNDS then "INDEX_OUT_OF_BOUNDS"
  else if s == NO_MODULE_HANDLES then "NO_MODULE_HANDLES"
  else if s == NUMBER_OF_TYPE_ARGUMENTS_MISMATCH then "NUMBER_OF_TYPE_ARGUMENTS_MISMATCH"
  else if s == TOO_MANY_LOCALS then "TOO_MANY_LOCALS"
  else if s == INVALID_ENUM_SWITCH then "INVALID_ENUM_SWITCH"
  else if s == UNKNOWN_INVARIANT_VIOLATION_ERROR then "UNKNOWN_INVARIANT_VIOLATION_ERROR"
  else if s == MALFORMED then "MALFORMED"
  else if s == BAD_MAGIC then "BAD_MAGIC"
  else if s == UNKNOWN_VERSION then "UNKNOWN_VERSION"
  else if s == UNKNOWN_TABLE_TYPE then "UNKNOWN_TABLE_TYPE"
  else if s == UNKNOWN_SIGNATURE_TYPE then "UNKNOWN_SIGNATURE_TYPE"
  else if s == UNKNOWN_SERIALIZED_TYPE then "UNKNOWN_SERIALIZED_TYPE"
  else if s == UNKNOWN_OPCODE then "UNKNOWN_OPCODE"
  else if s == BAD_HEADER_TABLE then "BAD_HEADER_TABLE"
  else if s == UNEXPECTED_SIGNATURE_TYPE then "UNEXPECTED_SIGNATURE_TYPE"
  else if s == DUPLICATE_TABLE then "DUPLICATE_TABLE"
  else if s == UNKNOWN_ABILITY then "UNKNOWN_ABILITY"
  else if s == UNKNOWN_NATIVE_STRUCT_FLAG then "UNKNOWN_NATIVE_STRUCT_FLAG"
  else if s == BAD_U16 then "BAD_U16"
  else if s == BAD_U32 then "BAD_U32"
  else if s == BAD_U64 then "BAD_U64"
  else if s == BAD_U128 then "BAD_U128"
  else if s == BAD_U256 then "BAD_U256"
  else if s == INVALID_FLAG_BITS then "INVALID_FLAG_BITS"
  else if s == TRAILING_BYTES then "TRAILING_BYTES"
  else if s == UNKNOWN_ENUM_FLAG then "UNKNOWN_ENUM_FLAG"
  else if s == UNKNOWN_JUMP_TABLE_FLAG then "UNKNOWN_JUMP_TABLE_FLAG"
  else if s == DEPRECATED_BYTECODE_FORMAT then "DEPRECATED_BYTECODE_FORMAT"
  else if s == EXECUTED then "EXECUTED"
  else if s == OUT_OF_GAS then "OUT_OF_GAS"
  else if s == ABORTED then "ABORTED"
  else if s == ARITHMETIC_ERROR then "ARITHMETIC_ERROR"
  else if s == VECTOR_OPERATION_ERROR then "VECTOR_OPERATION_ERROR"
  else "STATUS_" ++ toString s

end StatusCode

-- ============================================================================
-- Binary format constants (file_format_common.rs)
-- ============================================================================

def VERSION_1 : Nat := 1
def VERSION_2 : Nat := 2
def VERSION_3 : Nat := 3
def VERSION_4 : Nat := 4
def VERSION_5 : Nat := 5
def VERSION_6 : Nat := 6
def VERSION_7 : Nat := 7
def VERSION_MAX : Nat := VERSION_7
def VERSION_MIN : Nat := VERSION_5

def SUI_FLAVOR : Nat := 0x05

def TABLE_COUNT_MAX : UInt64 := 255
def TABLE_OFFSET_MAX : UInt64 := 0xffffffff
def TABLE_SIZE_MAX : UInt64 := 0xffffffff
def TABLE_INDEX_MAX : UInt64 := 65535
def BYTECODE_COUNT_MAX : UInt64 := 65535
def BYTECODE_INDEX_MAX : UInt64 := 65535
def LOCAL_INDEX_MAX : UInt64 := 255
def IDENTIFIER_SIZE_MAX : UInt64 := 65535
def CONSTANT_SIZE_MAX : UInt64 := 65535
def METADATA_KEY_SIZE_MAX : UInt64 := 1023
def METADATA_VALUE_SIZE_MAX : UInt64 := 65535
def SIGNATURE_SIZE_MAX : UInt64 := 255
def ACQUIRES_COUNT_MAX : UInt64 := 255
def FIELD_COUNT_MAX : UInt64 := 255
def FIELD_OFFSET_MAX : UInt64 := 255
def VARIANT_COUNT_MAX : UInt64 := 127
def VARIANT_TAG_MAX_VALUE : UInt64 := 126
def JUMP_TABLE_INDEX_MAX : UInt64 := 127
def VARIANT_HANDLE_INDEX_MAX : UInt64 := 1024
def VARIANT_INSTANTIATION_HANDLE_INDEX_MAX : UInt64 := 1024
def TYPE_PARAMETER_COUNT_MAX : UInt64 := 255
def TYPE_PARAMETER_INDEX_MAX : UInt64 := 65536
def SIGNATURE_TOKEN_DEPTH_MAX : Nat := 256

def encodeVersion (v : Nat) : Nat :=
  if v <= VERSION_6 then v else (SUI_FLAVOR <<< 24) ||| v

-- ============================================================================
-- Table types
-- ============================================================================

abbrev TableType := Nat

namespace TableType

def MODULE_HANDLES : TableType := 0x01
def DATATYPE_HANDLES : TableType := 0x02
def FUNCTION_HANDLES : TableType := 0x03
def FUNCTION_INST : TableType := 0x04
def SIGNATURES : TableType := 0x05
def CONSTANT_POOL : TableType := 0x06
def IDENTIFIERS : TableType := 0x07
def ADDRESS_IDENTIFIERS : TableType := 0x08
def STRUCT_DEFS : TableType := 0x0A
def STRUCT_DEF_INST : TableType := 0x0B
def FUNCTION_DEFS : TableType := 0x0C
def FIELD_HANDLE : TableType := 0x0D
def FIELD_INST : TableType := 0x0E
def FRIEND_DECLS : TableType := 0x0F
def METADATA : TableType := 0x10
def ENUM_DEFS : TableType := 0x11
def ENUM_DEF_INST : TableType := 0x12
def VARIANT_HANDLES : TableType := 0x13
def VARIANT_INST_HANDLES : TableType := 0x14

def isValid (t : TableType) : Bool :=
  (t >= 0x01 && t <= 0x08) || (t >= 0x0A && t <= 0x14)

end TableType

-- ============================================================================
-- Opcodes & Bytecode instructions
-- ============================================================================

abbrev Opcode := Nat

namespace Opcode

def pop : Opcode := 0x01
def ret : Opcode := 0x02
def brTrue : Opcode := 0x03
def brFalse : Opcode := 0x04
def branch : Opcode := 0x05
def ldU64 : Opcode := 0x06
def ldConst : Opcode := 0x07
def ldTrue : Opcode := 0x08
def ldFalse : Opcode := 0x09
def copyLoc : Opcode := 0x0A
def moveLoc : Opcode := 0x0B
def stLoc : Opcode := 0x0C
def mutBorrowLoc : Opcode := 0x0D
def immBorrowLoc : Opcode := 0x0E
def mutBorrowField : Opcode := 0x0F
def immBorrowField : Opcode := 0x10
def call : Opcode := 0x11
def pack : Opcode := 0x12
def unpack : Opcode := 0x13
def readRef : Opcode := 0x14
def writeRef : Opcode := 0x15
def add : Opcode := 0x16
def sub : Opcode := 0x17
def mul : Opcode := 0x18
def mod : Opcode := 0x19
def div : Opcode := 0x1A
def bitOr : Opcode := 0x1B
def bitAnd : Opcode := 0x1C
def xor : Opcode := 0x1D
def or : Opcode := 0x1E
def and : Opcode := 0x1F
def not : Opcode := 0x20
def eq : Opcode := 0x21
def neq : Opcode := 0x22
def lt : Opcode := 0x23
def gt : Opcode := 0x24
def le : Opcode := 0x25
def ge : Opcode := 0x26
def abort : Opcode := 0x27
def nop : Opcode := 0x28
def existsDeprecated : Opcode := 0x29
def mutBorrowGlobalDeprecated : Opcode := 0x2A
def immBorrowGlobalDeprecated : Opcode := 0x2B
def moveFromDeprecated : Opcode := 0x2C
def moveToDeprecated : Opcode := 0x2D
def freezeRef : Opcode := 0x2E
def shl : Opcode := 0x2F
def shr : Opcode := 0x30
def ldU8 : Opcode := 0x31
def ldU128 : Opcode := 0x32
def castU8 : Opcode := 0x33
def castU64 : Opcode := 0x34
def castU128 : Opcode := 0x35
def mutBorrowFieldGeneric : Opcode := 0x36
def immBorrowFieldGeneric : Opcode := 0x37
def callGeneric : Opcode := 0x38
def packGeneric : Opcode := 0x39
def unpackGeneric : Opcode := 0x3A
def existsGenericDeprecated : Opcode := 0x3B
def mutBorrowGlobalGenericDeprecated : Opcode := 0x3C
def immBorrowGlobalGenericDeprecated : Opcode := 0x3D
def moveFromGenericDeprecated : Opcode := 0x3E
def moveToGenericDeprecated : Opcode := 0x3F
def vecPack : Opcode := 0x40
def vecLen : Opcode := 0x41
def vecImmBorrow : Opcode := 0x42
def vecMutBorrow : Opcode := 0x43
def vecPushBack : Opcode := 0x44
def vecPopBack : Opcode := 0x45
def vecUnpack : Opcode := 0x46
def vecSwap : Opcode := 0x47
def ldU16 : Opcode := 0x48
def ldU32 : Opcode := 0x49
def ldU256 : Opcode := 0x4A
def castU16 : Opcode := 0x4B
def castU32 : Opcode := 0x4C
def castU256 : Opcode := 0x4D
def packVariant : Opcode := 0x4E
def packVariantGeneric : Opcode := 0x4F
def unpackVariant : Opcode := 0x50
def unpackVariantImmRef : Opcode := 0x51
def unpackVariantMutRef : Opcode := 0x52
def unpackVariantGeneric : Opcode := 0x53
def unpackVariantGenericImmRef : Opcode := 0x54
def unpackVariantGenericMutRef : Opcode := 0x55
def variantSwitch : Opcode := 0x56

def isValid (op : Opcode) : Bool := op >= 0x01 && op <= 0x56

def isConditionalBranch (op : Opcode) : Bool := op == brTrue || op == brFalse

def isUnconditionalBranch (op : Opcode) : Bool :=
  op == ret || op == abort || op == branch || op == variantSwitch

def isBranch (op : Opcode) : Bool := isConditionalBranch op || isUnconditionalBranch op

def hasOffset (op : Opcode) : Bool := op == brTrue || op == brFalse || op == branch

def isDeprecatedGlobal (op : Opcode) : Bool :=
  (op >= 0x29 && op <= 0x2D) || (op >= 0x3B && op <= 0x3F)

end Opcode

/-- One Move bytecode instruction. `idx` holds table index / local index / branch offset /
jump-table index; `imm` holds `LdU8`/`16`/`32`/`64` immediate, `VecPack`/`VecUnpack` count, or
index into `CompiledModule.wide` for `LdU128`/`LdU256`. -/
structure Bytecode where
  op : Opcode
  idx : Nat
  imm : UInt64
  deriving Inhabited

-- ============================================================================
-- Abilities
-- ============================================================================

abbrev AbilitySet := Nat

namespace AbilitySet

def empty : AbilitySet := 0x0
def copyBit : AbilitySet := 0x1
def dropBit : AbilitySet := 0x2
def storeBit : AbilitySet := 0x4
def keyBit : AbilitySet := 0x8
def all : AbilitySet := 0xF
def primitives : AbilitySet := 0x7
def references : AbilitySet := 0x3
def signer : AbilitySet := 0x2
def vector : AbilitySet := 0x7

def hasCopy (s : AbilitySet) : Bool := (s &&& copyBit) != 0
def hasDrop (s : AbilitySet) : Bool := (s &&& dropBit) != 0
def hasStore (s : AbilitySet) : Bool := (s &&& storeBit) != 0
def hasKey (s : AbilitySet) : Bool := (s &&& keyBit) != 0
def unite (a b : AbilitySet) : AbilitySet := a ||| b
def intersect (a b : AbilitySet) : AbilitySet := a &&& b
def isSubset (a b : AbilitySet) : Bool := (a &&& b) == a

def requiredBy (ab : AbilitySet) : AbilitySet :=
  if ab == copyBit then copyBit
  else if ab == dropBit then dropBit
  else if ab == storeBit then storeBit ||| keyBit
  else empty

end AbilitySet

-- ============================================================================
-- Signature tokens (flat preorder representation)
-- ============================================================================

abbrev TokenTag := Nat

namespace TokenTag

def bool : TokenTag := 0x01
def u8 : TokenTag := 0x02
def u64 : TokenTag := 0x03
def u128 : TokenTag := 0x04
def address : TokenTag := 0x05
def reference : TokenTag := 0x06
def mutableReference : TokenTag := 0x07
def datatype : TokenTag := 0x08
def typeParameter : TokenTag := 0x09
def vector : TokenTag := 0x0A
def datatypeInstantiation : TokenTag := 0x0B
def signer : TokenTag := 0x0C
def u16 : TokenTag := 0x0D
def u32 : TokenTag := 0x0E
def u256 : TokenTag := 0x0F

end TokenTag

/-- One preorder node of a `SignatureToken`.
`datatype`: `idx` = datatype handle.
`datatypeInstantiation`: `idx` = datatype handle, `arity` = type argument count (1..255).
`typeParameter`: `idx` = type parameter index.
`vector` / `reference` / `mutableReference`: one child subtree follows. -/
structure TokenNode where
  tag : TokenTag
  arity : Nat
  idx : Nat
  deriving Inhabited

def TokenNode.childCount (n : TokenNode) : Nat :=
  if n.tag == TokenTag.vector || n.tag == TokenTag.reference || n.tag == TokenTag.mutableReference then 1
  else if n.tag == TokenTag.datatypeInstantiation then n.arity
  else 0

def TokenNode.beq (a b : TokenNode) : Bool :=
  a.tag == b.tag && a.arity == b.arity && a.idx == b.idx

abbrev SignatureToken := Array TokenNode

def tokenEql (a b : SignatureToken) : Bool := Id.run do
  if a.size != b.size then
    return false
  for i in [0:a.size] do
    if !(TokenNode.beq a[i]! b[i]!) then
      return false
  return true

/-- Length in preorder nodes of the subtree starting at index `start` in `t`. -/
def subtreeLenAt (t : SignatureToken) (start : Nat) : Nat := Id.run do
  let mut need : Nat := 1
  let mut i : Nat := start
  while need > 0 && i < t.size do
    need := need - 1 + t[i]!.childCount
    i := i + 1
  return i - start

/-- Maximum nesting depth of a signature token (root = 1). -/
def tokenMaxDepth (t : SignatureToken) : Nat := Id.run do
  let mut openArr : Array Nat := Array.replicate 512 0
  let mut sp : Nat := 0
  let mut mx : Nat := 0
  for i in [0:t.size] do
    let n := t[i]!
    let depth := sp + 1
    if depth > mx then
      mx := depth
    let c := n.childCount
    if c > 0 then
      if sp == 512 then
        return depth
      openArr := openArr.set! sp c
      sp := sp + 1
    else
      while sp > 0 do
        let rem := openArr[sp - 1]! - 1
        openArr := openArr.set! (sp - 1) rem
        if rem > 0 then
          break
        sp := sp - 1
  return mx

def tokenIsReference (t : SignatureToken) : Bool :=
  t.size > 0 && (t[0]!.tag == TokenTag.reference || t[0]!.tag == TokenTag.mutableReference)

def tokenIsMutableReference (t : SignatureToken) : Bool :=
  t.size > 0 && t[0]!.tag == TokenTag.mutableReference

def tokenIsInteger (t : SignatureToken) : Bool :=
  if t.size == 0 then false
  else
    let g := t[0]!.tag
    g == TokenTag.u8 || g == TokenTag.u16 || g == TokenTag.u32 ||
    g == TokenTag.u64 || g == TokenTag.u128 || g == TokenTag.u256

def tokenIsSigner (t : SignatureToken) : Bool :=
  t.size > 0 && t[0]!.tag == TokenTag.signer

-- ============================================================================
-- Module table records
-- ============================================================================

structure ModuleHandle where
  address : Nat
  name : Nat
  deriving Inhabited

structure DatatypeTyParameter where
  constraints : AbilitySet
  isPhantom : Bool
  deriving Inhabited

structure DatatypeHandle where
  module : Nat
  name : Nat
  abilities : AbilitySet
  typeParameters : Array DatatypeTyParameter
  deriving Inhabited

structure FunctionHandle where
  module : Nat
  name : Nat
  parameters : Nat
  return_ : Nat
  typeParameters : Array AbilitySet
  deriving Inhabited

structure FieldHandle where
  owner : Nat
  field : Nat
  deriving Inhabited

structure StructDefInstantiation where
  def_ : Nat
  typeParameters : Nat
  deriving Inhabited

structure FunctionInstantiation where
  handle : Nat
  typeParameters : Nat
  deriving Inhabited

structure FieldInstantiation where
  handle : Nat
  typeParameters : Nat
  deriving Inhabited

structure FieldDefinition where
  name : Nat
  signature : SignatureToken
  deriving Inhabited

structure StructDefinition where
  structHandle : Nat
  native : Bool
  fields : Array FieldDefinition
  deriving Inhabited

structure VariantDefinition where
  variantName : Nat
  fields : Array FieldDefinition
  deriving Inhabited

structure EnumDefinition where
  enumHandle : Nat
  variants : Array VariantDefinition
  deriving Inhabited

structure EnumDefInstantiation where
  def_ : Nat
  typeParameters : Nat
  deriving Inhabited

structure VariantHandle where
  enumDef : Nat
  variant : Nat
  deriving Inhabited

structure VariantInstantiationHandle where
  enumDef : Nat
  variant : Nat
  deriving Inhabited

abbrev Visibility := Nat

namespace Visibility

def privateVis : Visibility := 0x0
def publicVis : Visibility := 0x1
def deprecatedScript : Visibility := 0x2
def friendVis : Visibility := 0x3

end Visibility

def FUNC_DEPRECATED_PUBLIC_BIT : Nat := 0x1
def FUNC_NATIVE_BIT : Nat := 0x2
def FUNC_ENTRY_BIT : Nat := 0x4

structure JumpTable where
  headEnum : Nat
  offsets : Array Nat
  deriving Inhabited

structure CodeUnit where
  locals : Nat
  code : Array Bytecode
  jumpTables : Array JumpTable
  deriving Inhabited

structure FunctionDefinition where
  function : Nat
  visibility : Visibility
  isEntry : Bool
  acquires : Array Nat
  code : Option CodeUnit
  deriving Inhabited

def FunctionDefinition.isNative (f : FunctionDefinition) : Bool :=
  match f.code with
  | none => true
  | some _ => false

structure Constant where
  type_ : SignatureToken
  data : ByteArray
  deriving Inhabited

structure Metadata where
  key : ByteArray
  value : ByteArray
  deriving Inhabited

structure CompiledModule where
  version : Nat
  publishable : Bool
  selfModuleHandleIdx : Nat
  moduleHandles : Array ModuleHandle
  datatypeHandles : Array DatatypeHandle
  functionHandles : Array FunctionHandle
  fieldHandles : Array FieldHandle
  friendDecls : Array ModuleHandle
  structDefInstantiations : Array StructDefInstantiation
  functionInstantiations : Array FunctionInstantiation
  fieldInstantiations : Array FieldInstantiation
  signatures : Array (Array SignatureToken)
  identifiers : Array ByteArray
  addressIdentifiers : Array ByteArray
  constantPool : Array Constant
  metadata : Array Metadata
  structDefs : Array StructDefinition
  functionDefs : Array FunctionDefinition
  enumDefs : Array EnumDefinition
  enumDefInstantiations : Array EnumDefInstantiation
  variantHandles : Array VariantHandle
  variantInstantiationHandles : Array VariantInstantiationHandle
  /-- Little-endian 32-byte immediates for `LdU128` (zero-extended) and `LdU256`. -/
  wide : Array ByteArray
  deriving Inhabited

def CompiledModule.empty (version : Nat) (publishable : Bool) (selfIdx : Nat) : CompiledModule :=
  ⟨version, publishable, selfIdx, #[], #[], #[], #[], #[], #[], #[], #[], #[], #[], #[], #[],
   #[], #[], #[], #[], #[], #[], #[], #[]⟩

def CompiledModule.selfHandle (m : CompiledModule) : ModuleHandle :=
  m.moduleHandles[m.selfModuleHandleIdx]!

def CompiledModule.selfNameBytes (m : CompiledModule) : ByteArray :=
  m.identifiers[m.selfHandle.name]!

def CompiledModule.selfName (m : CompiledModule) : String :=
  String.fromUTF8! m.selfNameBytes

def CompiledModule.selfAddress (m : CompiledModule) : ByteArray :=
  m.addressIdentifiers[m.selfHandle.address]!

def CompiledModule.identifierStr (m : CompiledModule) (i : Nat) : String :=
  String.fromUTF8! m.identifiers[i]!

def CompiledModule.totalCodeLen (m : CompiledModule) : Nat := Id.run do
  let mut n : Nat := 0
  for i in [0:m.functionDefs.size] do
    match m.functionDefs[i]!.code with
    | some cu => n := n + cu.code.size
    | none => ()
  return n

-- ============================================================================
-- Error model (move-binary-format errors.rs)
-- ============================================================================

abbrev IndexKind := Nat

namespace IndexKind

def moduleHandle : IndexKind := 0
def datatypeHandle : IndexKind := 1
def functionHandle : IndexKind := 2
def fieldHandle : IndexKind := 3
def friendDeclaration : IndexKind := 4
def functionInstantiation : IndexKind := 5
def fieldInstantiation : IndexKind := 6
def structDefinition : IndexKind := 7
def structDefInstantiation : IndexKind := 8
def functionDefinition : IndexKind := 9
def fieldDefinition : IndexKind := 10
def signature : IndexKind := 11
def identifier : IndexKind := 12
def addressIdentifier : IndexKind := 13
def constantPool : IndexKind := 14
def localPool : IndexKind := 15
def codeDefinition : IndexKind := 16
def typeParameter : IndexKind := 17
def memberCount : IndexKind := 18
def enumDefinition : IndexKind := 19
def enumDefInstantiation : IndexKind := 20
def variantHandle : IndexKind := 21
def variantInstantiationHandle : IndexKind := 22
def variantJumpTable : IndexKind := 23
def variantTag : IndexKind := 24

def name (k : IndexKind) : String :=
  if k == moduleHandle then "ModuleHandle"
  else if k == datatypeHandle then "DatatypeHandle"
  else if k == functionHandle then "FunctionHandle"
  else if k == fieldHandle then "FieldHandle"
  else if k == friendDeclaration then "FriendDeclaration"
  else if k == functionInstantiation then "FunctionInstantiation"
  else if k == fieldInstantiation then "FieldInstantiation"
  else if k == structDefinition then "StructDefinition"
  else if k == structDefInstantiation then "StructDefInstantiation"
  else if k == functionDefinition then "FunctionDefinition"
  else if k == fieldDefinition then "FieldDefinition"
  else if k == signature then "Signature"
  else if k == identifier then "Identifier"
  else if k == addressIdentifier then "AddressIdentifier"
  else if k == constantPool then "ConstantPool"
  else if k == localPool then "LocalPool"
  else if k == codeDefinition then "CodeDefinition"
  else if k == typeParameter then "TypeParameter"
  else if k == memberCount then "MemberCount"
  else if k == enumDefinition then "EnumDefinition"
  else if k == enumDefInstantiation then "EnumDefInstantiation"
  else if k == variantHandle then "VariantHandle"
  else if k == variantInstantiationHandle then "VariantInstantiationHandle"
  else if k == variantJumpTable then "VariantJumpTable"
  else if k == variantTag then "VariantTag"
  else "UnknownIndexKind"

end IndexKind

structure IndexEntry where
  kind : IndexKind
  idx : Nat
  deriving Inhabited

structure OffsetEntry where
  fdef : Nat
  offset : Nat
  deriving Inhabited

structure PartialVmError where
  major : StatusCode
  hasSubStatus : Bool
  subStatus : UInt64
  indices : Array IndexEntry
  offsets : Array OffsetEntry
  deriving Inhabited

def PartialVmError.mkMajor (major : StatusCode) : PartialVmError :=
  ⟨major, false, 0, #[], #[]⟩

def PartialVmError.atIndex (e : PartialVmError) (kind : IndexKind) (idx : Nat) : PartialVmError :=
  if e.indices.size < 8 then { e with indices := e.indices.push ⟨kind, idx⟩ } else e

def PartialVmError.atCodeOffset (e : PartialVmError) (fdef offset : Nat) : PartialVmError :=
  if e.offsets.size < 8 then { e with offsets := e.offsets.push ⟨fdef, offset⟩ } else e

def boundsError (kind : IndexKind) (idx : Nat) : PartialVmError :=
  (PartialVmError.mkMajor StatusCode.INDEX_OUT_OF_BOUNDS).atIndex kind idx

def verificationError (status : StatusCode) (kind : IndexKind) (idx : Nat) : PartialVmError :=
  (PartialVmError.mkMajor status).atIndex kind idx

-- ============================================================================
-- Configuration (TableConfig & BinaryConfig)
-- ============================================================================

structure TableConfig where
  moduleHandles : Nat
  datatypeHandles : Nat
  functionHandles : Nat
  functionInstantiations : Nat
  signatures : Nat
  constantPool : Nat
  identifiers : Nat
  addressIdentifiers : Nat
  structDefs : Nat
  structDefInstantiations : Nat
  functionDefs : Nat
  fieldHandles : Nat
  fieldInstantiations : Nat
  friendDecls : Nat
  enumDefs : Nat
  enumDefInstantiations : Nat
  variantHandles : Nat
  variantInstantiationHandles : Nat
  deriving Inhabited

def TableConfig.default : TableConfig :=
  ⟨65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535,
   65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535⟩

structure BinaryConfig where
  maxBinaryFormatVersion : Nat
  minBinaryFormatVersion : Nat
  checkNoExtraneousBytes : Bool
  deprecateGlobalStorageOps : Bool
  tableConfig : TableConfig
  allowUnpublishable : Bool
  /-- `BinaryFormatLimits::type_parameter_index_max`: 65536 (LEGACY) or 65535 (V1, pv >= 142). -/
  typeParameterIndexMax : UInt64
  deriving Inhabited

def BinaryConfig.default : BinaryConfig :=
  ⟨VERSION_MAX, VERSION_1, true, true, TableConfig.default, false, TYPE_PARAMETER_INDEX_MAX⟩

inductive DeserializeResult where
  | ok (mod : CompiledModule)
  | err (error : PartialVmError)
  deriving Inhabited

inductive SerializeResult where
  | ok (bytes : ByteArray)
  | err
  deriving Inhabited

-- ============================================================================
-- Low-level binary reader helpers
-- ============================================================================

private structure UlebRes where
  ok : Bool
  val : UInt64
  pos : Nat
  deriving Inhabited

/-- Exact mirror of `file_format_common::read_uleb128_as_u64`. -/
private def readUleb (b : ByteArray) (pos0 stop : Nat) : UlebRes := Id.run do
  let mut pos := pos0
  let mut value : UInt64 := 0
  let mut shift : Nat := 0
  while pos < stop do
    let byte := b[pos]!
    pos := pos + 1
    let cur : UInt64 := (byte &&& 0x7f).toUInt64
    let sh : UInt64 := shift.toUInt64
    if ((cur <<< sh) >>> sh) != cur then
      return ⟨false, 0, pos⟩
    value := value ||| (cur <<< sh)
    if (byte &&& 0x80) == 0 then
      if shift > 0 && cur == 0 then
        return ⟨false, 0, pos⟩
      return ⟨true, value, pos⟩
    shift := shift + 7
    if shift > 64 then
      return ⟨false, 0, pos⟩
  return ⟨false, 0, pos⟩

private def readUlebMax (b : ByteArray) (pos stop : Nat) (maxVal : UInt64) : UlebRes :=
  let r := readUleb b pos stop
  if !r.ok || r.val > maxVal then ⟨false, 0, r.pos⟩ else r

private def readLe16 (b : ByteArray) (pos : Nat) : UInt64 :=
  b[pos]!.toUInt64 ||| (b[pos + 1]!.toUInt64 <<< 8)

private def readLe32 (b : ByteArray) (pos : Nat) : UInt64 :=
  b[pos]!.toUInt64 ||| (b[pos + 1]!.toUInt64 <<< 8) |||
  (b[pos + 2]!.toUInt64 <<< 16) ||| (b[pos + 3]!.toUInt64 <<< 24)

private def readLe64 (b : ByteArray) (pos : Nat) : UInt64 :=
  Fast.le64 b pos

private def isAsciiAlpha (c : UInt8) : Bool :=
  (c >= 65 && c <= 90) || (c >= 97 && c <= 122)

private def isAsciiAlnum (c : UInt8) : Bool :=
  isAsciiAlpha c || (c >= 48 && c <= 57)

/-- Rust `Identifier::is_valid`. -/
def isValidIdentifier (b : ByteArray) (off len : Nat) : Bool := Id.run do
  if len == 0 then
    return false
  let first := b[off]!
  if isAsciiAlpha first then
    ()
  else if first == 95 && len > 1 then
    ()
  else
    return false
  for i in [1:len] do
    let ch := b[off + i]!
    if !(ch == 95 || isAsciiAlnum ch) then
      return false
  return true

-- ============================================================================
-- Deserializer
-- ============================================================================

private structure TableHeader where
  kind : TableType
  offset : Nat
  count : Nat
  deriving Inhabited

private structure TokenRes where
  err : StatusCode
  pos : Nat
  tok : SignatureToken
  deriving Inhabited

private structure NextFrameRes where
  err : StatusCode
  pos : Nat
  saturated : Bool
  left : Nat
  nodes : Array TokenNode
  deriving Inhabited

private def readNextTokenNode (b : ByteArray) (pos0 stop version : Nat) (tpMax : UInt64)
    (nodes0 : Array TokenNode) : NextFrameRes := Id.run do
  if pos0 >= stop then
    return ⟨StatusCode.MALFORMED, pos0, true, 0, nodes0⟩
  let tag := b[pos0]!.toNat
  let pos := pos0 + 1
  if tag < 0x01 || tag > 0x0F then
    return ⟨StatusCode.UNKNOWN_SERIALIZED_TYPE, pos, true, 0, nodes0⟩
  if (tag == 0x0D || tag == 0x0E || tag == 0x0F) && version < VERSION_6 then
    return ⟨StatusCode.MALFORMED, pos, true, 0, nodes0⟩
  if tag == 0x01 || tag == 0x02 || tag == 0x03 || tag == 0x04 || tag == 0x05 ||
     tag == 0x0C || tag == 0x0D || tag == 0x0E || tag == 0x0F then
    return ⟨0, pos, true, 0, nodes0.push ⟨tag, 0, 0⟩⟩
  else if tag == 0x06 || tag == 0x07 || tag == 0x0A then
    return ⟨0, pos, false, 1, nodes0.push ⟨tag, 0, 0⟩⟩
  else if tag == 0x08 then
    let r := readUlebMax b pos stop TABLE_INDEX_MAX
    if !r.ok then
      return ⟨StatusCode.MALFORMED, r.pos, true, 0, nodes0⟩
    return ⟨0, r.pos, true, 0, nodes0.push ⟨tag, 0, r.val.toNat⟩⟩
  else if tag == 0x0B then
    let ri := readUlebMax b pos stop TABLE_INDEX_MAX
    if !ri.ok then
      return ⟨StatusCode.MALFORMED, ri.pos, true, 0, nodes0⟩
    let ra := readUlebMax b ri.pos stop TYPE_PARAMETER_COUNT_MAX
    if !ra.ok || ra.val == 0 then
      return ⟨StatusCode.MALFORMED, ra.pos, true, 0, nodes0⟩
    let arity := ra.val.toNat
    return ⟨0, ra.pos, false, arity, nodes0.push ⟨tag, arity, ri.val.toNat⟩⟩
  else
    -- 0x09 TypeParameter
    let rx := readUlebMax b pos stop tpMax
    if !rx.ok then
      return ⟨StatusCode.MALFORMED, rx.pos, true, 0, nodes0⟩
    if rx.val > 65535 then
      return ⟨StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR, rx.pos, true, 0, nodes0⟩
    return ⟨0, rx.pos, true, 0, nodes0.push ⟨tag, 0, rx.val.toNat⟩⟩

/-- Exact port of `load_signature_token` with the same builder stack depth limit. -/
private def loadToken (b : ByteArray) (pos0 stop version : Nat) (tpMax : UInt64) : TokenRes := Id.run do
  let mut nodes : Array TokenNode := #[]
  let mut stackSat : Array Bool := Array.replicate 260 false
  let mut stackLeft : Array Nat := Array.replicate 260 0
  let first := readNextTokenNode b pos0 stop version tpMax nodes
  if first.err != 0 then
    return ⟨first.err, first.pos, #[]⟩
  let mut pos := first.pos
  nodes := first.nodes
  if first.saturated then
    return ⟨0, pos, nodes⟩
  stackSat := stackSat.set! 0 first.saturated
  stackLeft := stackLeft.set! 0 first.left
  let mut sp : Nat := 1
  while true do
    if sp > SIGNATURE_TOKEN_DEPTH_MAX then
      return ⟨StatusCode.MALFORMED, pos, #[]⟩
    if stackSat[sp - 1]! then
      sp := sp - 1
      if sp == 0 then
        return ⟨0, pos, nodes⟩
      let rem := stackLeft[sp - 1]! - 1
      stackLeft := stackLeft.set! (sp - 1) rem
      if rem == 0 then
        stackSat := stackSat.set! (sp - 1) true
    else
      let nxt := readNextTokenNode b pos stop version tpMax nodes
      if nxt.err != 0 then
        return ⟨nxt.err, nxt.pos, #[]⟩
      pos := nxt.pos
      nodes := nxt.nodes
      stackSat := stackSat.set! sp nxt.saturated
      stackLeft := stackLeft.set! sp nxt.left
      sp := sp + 1
  return ⟨StatusCode.MALFORMED, pos, #[]⟩

private structure AbilityRes where
  err : StatusCode
  pos : Nat
  val : AbilitySet
  deriving Inhabited

-- posKind: 0 = function_type_parameters, 1 = datatype_ty_parameters, 2 = datatype_handle
private def loadAbilitySet (b : ByteArray) (pos0 stop version posKind : Nat) : AbilityRes := Id.run do
  if version < 2 then
    if pos0 >= stop then
      return ⟨StatusCode.MALFORMED, pos0, 0⟩
    let byte := b[pos0]!.toNat
    let pos := pos0 + 1
    if posKind == 2 then
      if byte == 0x1 then return ⟨0, pos, 0x4 ||| 0x8⟩
      else if byte == 0x2 then return ⟨0, pos, 0x4 ||| 0x1 ||| 0x2⟩
      else return ⟨StatusCode.UNKNOWN_ABILITY, pos, 0⟩
    else
      let base : AbilitySet :=
        if byte == 0x1 then 0x0
        else if byte == 0x2 then 0x1 ||| 0x2
        else if byte == 0x3 then 0x8
        else 0xFF
      if base == 0xFF then
        return ⟨StatusCode.UNKNOWN_ABILITY, pos, 0⟩
      let res := if posKind == 0 then base ||| AbilitySet.storeBit else base
      return ⟨0, pos, res⟩
  let r := readUlebMax b pos0 stop 0xF
  if !r.ok then
    return ⟨StatusCode.MALFORMED, r.pos, 0⟩
  return ⟨0, r.pos, r.val.toNat⟩

private structure FieldsRes where
  err : StatusCode
  pos : Nat
  fields : Array FieldDefinition
  deriving Inhabited

private def loadFieldDefs (b : ByteArray) (pos0 stop version : Nat) (tpMax : UInt64) : FieldsRes := Id.run do
  let rn := readUlebMax b pos0 stop FIELD_COUNT_MAX
  if !rn.ok then
    return ⟨StatusCode.MALFORMED, rn.pos, #[]⟩
  let n := rn.val.toNat
  let mut pos := rn.pos
  let mut out : Array FieldDefinition := #[]
  for _ in [0:n] do
    let rname := readUlebMax b pos stop TABLE_INDEX_MAX
    if !rname.ok then
      return ⟨StatusCode.MALFORMED, rname.pos, #[]⟩
    let rtok := loadToken b rname.pos stop version tpMax
    if rtok.err != 0 then
      return ⟨rtok.err, rtok.pos, #[]⟩
    pos := rtok.pos
    out := out.push ⟨rname.val.toNat, rtok.tok⟩
  return ⟨0, pos, out⟩

private structure InstrRes where
  err : StatusCode
  pos : Nat
  ins : Bytecode
  wide : Array ByteArray
  deriving Inhabited

private def loadInstr (b : ByteArray) (pos0 stop version : Nat) (deprecateGlobal : Bool)
    (wide0 : Array ByteArray) : InstrRes := Id.run do
  if pos0 >= stop then
    return ⟨StatusCode.MALFORMED, pos0, ⟨0, 0, 0⟩, wide0⟩
  let op := b[pos0]!.toNat
  let pos := pos0 + 1
  if !Opcode.isValid op then
    return ⟨StatusCode.UNKNOWN_OPCODE, pos, ⟨0, 0, 0⟩, wide0⟩
  if op >= 0x40 && op <= 0x47 && version < VERSION_4 then
    return ⟨StatusCode.MALFORMED, pos, ⟨0, 0, 0⟩, wide0⟩
  if op >= 0x48 && op <= 0x4D && version < VERSION_6 then
    return ⟨StatusCode.MALFORMED, pos, ⟨0, 0, 0⟩, wide0⟩
  -- Zero-operand instructions
  if op == Opcode.pop || op == Opcode.ret || op == Opcode.castU8 || op == Opcode.castU64 ||
     op == Opcode.castU128 || op == Opcode.ldTrue || op == Opcode.ldFalse || op == Opcode.readRef ||
     op == Opcode.writeRef || (op >= Opcode.add && op <= Opcode.nop) || op == Opcode.freezeRef ||
     op == Opcode.shl || op == Opcode.shr || op == Opcode.castU16 || op == Opcode.castU32 ||
     op == Opcode.castU256 then
    return ⟨0, pos, ⟨op, 0, 0⟩, wide0⟩
  else if op == Opcode.brTrue || op == Opcode.brFalse || op == Opcode.branch then
    let r := readUlebMax b pos stop BYTECODE_INDEX_MAX
    if !r.ok then
      return ⟨StatusCode.MALFORMED, r.pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, r.pos, ⟨op, r.val.toNat, 0⟩, wide0⟩
  else if op == Opcode.ldU8 then
    if pos >= stop then
      return ⟨StatusCode.MALFORMED, pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, pos + 1, ⟨op, 0, b[pos]!.toUInt64⟩, wide0⟩
  else if op == Opcode.ldU16 then
    if stop - pos < 2 then
      return ⟨StatusCode.BAD_U16, pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, pos + 2, ⟨op, 0, readLe16 b pos⟩, wide0⟩
  else if op == Opcode.ldU32 then
    if stop - pos < 4 then
      return ⟨StatusCode.BAD_U32, pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, pos + 4, ⟨op, 0, readLe32 b pos⟩, wide0⟩
  else if op == Opcode.ldU64 then
    if stop - pos < 8 then
      return ⟨StatusCode.BAD_U64, pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, pos + 8, ⟨op, 0, readLe64 b pos⟩, wide0⟩
  else if op == Opcode.ldU128 then
    if stop - pos < 16 then
      return ⟨StatusCode.BAD_U128, pos, ⟨0, 0, 0⟩, wide0⟩
    let mut w := ByteArray.emptyWithCapacity 32
    for i in [0:16] do
      w := w.push b[pos + i]!
    for _ in [0:16] do
      w := w.push 0
    let wi := wide0.size.toUInt64
    return ⟨0, pos + 16, ⟨op, 0, wi⟩, wide0.push w⟩
  else if op == Opcode.ldU256 then
    if stop - pos < 32 then
      return ⟨StatusCode.BAD_U256, pos, ⟨0, 0, 0⟩, wide0⟩
    let w := b.extract pos (pos + 32)
    let wi := wide0.size.toUInt64
    return ⟨0, pos + 32, ⟨op, 0, wi⟩, wide0.push w⟩
  else if op >= Opcode.copyLoc && op <= Opcode.immBorrowLoc then
    let r := readUlebMax b pos stop LOCAL_INDEX_MAX
    if !r.ok then
      return ⟨StatusCode.MALFORMED, r.pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, r.pos, ⟨op, r.val.toNat, 0⟩, wide0⟩
  else if op == Opcode.vecPack || op == Opcode.vecUnpack then
    let r := readUlebMax b pos stop TABLE_INDEX_MAX
    if !r.ok then
      return ⟨StatusCode.MALFORMED, r.pos, ⟨0, 0, 0⟩, wide0⟩
    if stop - r.pos < 8 then
      return ⟨StatusCode.BAD_U64, r.pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, r.pos + 8, ⟨op, r.val.toNat, readLe64 b r.pos⟩, wide0⟩
  else if op == Opcode.packVariant || op == Opcode.unpackVariant ||
          op == Opcode.unpackVariantImmRef || op == Opcode.unpackVariantMutRef then
    if version < VERSION_7 then
      return ⟨StatusCode.MALFORMED, pos, ⟨0, 0, 0⟩, wide0⟩
    let r := readUlebMax b pos stop VARIANT_HANDLE_INDEX_MAX
    if !r.ok then
      return ⟨StatusCode.MALFORMED, r.pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, r.pos, ⟨op, r.val.toNat, 0⟩, wide0⟩
  else if op == Opcode.packVariantGeneric || op == Opcode.unpackVariantGeneric ||
          op == Opcode.unpackVariantGenericImmRef || op == Opcode.unpackVariantGenericMutRef then
    if version < VERSION_7 then
      return ⟨StatusCode.MALFORMED, pos, ⟨0, 0, 0⟩, wide0⟩
    let r := readUlebMax b pos stop VARIANT_INSTANTIATION_HANDLE_INDEX_MAX
    if !r.ok then
      return ⟨StatusCode.MALFORMED, r.pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, r.pos, ⟨op, r.val.toNat, 0⟩, wide0⟩
  else if op == Opcode.variantSwitch then
    if version < VERSION_7 then
      return ⟨StatusCode.MALFORMED, pos, ⟨0, 0, 0⟩, wide0⟩
    let r := readUlebMax b pos stop JUMP_TABLE_INDEX_MAX
    if !r.ok then
      return ⟨StatusCode.MALFORMED, r.pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, r.pos, ⟨op, r.val.toNat, 0⟩, wide0⟩
  else if Opcode.isDeprecatedGlobal op then
    if deprecateGlobal then
      return ⟨StatusCode.DEPRECATED_BYTECODE_FORMAT, pos, ⟨0, 0, 0⟩, wide0⟩
    let r := readUlebMax b pos stop TABLE_INDEX_MAX
    if !r.ok then
      return ⟨StatusCode.MALFORMED, r.pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, r.pos, ⟨op, r.val.toNat, 0⟩, wide0⟩
  else
    -- Single table index operand (LdConst, BorrowField*, Call*, Pack*, Unpack*, VecLen/Borrow/Push/Pop/Swap)
    let r := readUlebMax b pos stop TABLE_INDEX_MAX
    if !r.ok then
      return ⟨StatusCode.MALFORMED, r.pos, ⟨0, 0, 0⟩, wide0⟩
    return ⟨0, r.pos, ⟨op, r.val.toNat, 0⟩, wide0⟩

private structure CodeUnitRes where
  err : StatusCode
  pos : Nat
  cu : CodeUnit
  wide : Array ByteArray
  deriving Inhabited

private def loadCodeUnit (b : ByteArray) (pos0 stop version : Nat) (deprecateGlobal : Bool)
    (wide0 : Array ByteArray) : CodeUnitRes := Id.run do
  let rloc := readUlebMax b pos0 stop TABLE_INDEX_MAX
  if !rloc.ok then
    return ⟨StatusCode.MALFORMED, rloc.pos, ⟨0, #[], #[]⟩, wide0⟩
  let rcnt := readUlebMax b rloc.pos stop BYTECODE_COUNT_MAX
  if !rcnt.ok then
    return ⟨StatusCode.MALFORMED, rcnt.pos, ⟨0, #[], #[]⟩, wide0⟩
  let count := rcnt.val.toNat
  let mut pos := rcnt.pos
  let mut code : Array Bytecode := #[]
  let mut wide := wide0
  for _ in [0:count] do
    let ir := loadInstr b pos stop version deprecateGlobal wide
    if ir.err != 0 then
      return ⟨ir.err, ir.pos, ⟨0, #[], #[]⟩, wide⟩
    pos := ir.pos
    code := code.push ir.ins
    wide := ir.wide
  let mut jts : Array JumpTable := #[]
  if version >= VERSION_7 then
    let rn := readUlebMax b pos stop JUMP_TABLE_INDEX_MAX
    if !rn.ok then
      return ⟨StatusCode.MALFORMED, rn.pos, ⟨0, #[], #[]⟩, wide⟩
    let n := rn.val.toNat
    pos := rn.pos
    for _ in [0:n] do
      let rhead := readUlebMax b pos stop TABLE_INDEX_MAX
      if !rhead.ok then
        return ⟨StatusCode.MALFORMED, rhead.pos, ⟨0, #[], #[]⟩, wide⟩
      let rbr := readUlebMax b rhead.pos stop VARIANT_COUNT_MAX
      if !rbr.ok then
        return ⟨StatusCode.MALFORMED, rbr.pos, ⟨0, #[], #[]⟩, wide⟩
      let branches := rbr.val.toNat
      pos := rbr.pos
      if pos >= stop then
        return ⟨StatusCode.MALFORMED, pos, ⟨0, #[], #[]⟩, wide⟩
      let flag := b[pos]!.toNat
      pos := pos + 1
      if flag != 0x01 then
        return ⟨StatusCode.UNKNOWN_JUMP_TABLE_FLAG, pos, ⟨0, #[], #[]⟩, wide⟩
      let mut offs : Array Nat := #[]
      for _ in [0:branches] do
        let ro := readUlebMax b pos stop BYTECODE_INDEX_MAX
        if !ro.ok then
          return ⟨StatusCode.MALFORMED, ro.pos, ⟨0, #[], #[]⟩, wide⟩
        pos := ro.pos
        offs := offs.push ro.val.toNat
      jts := jts.push ⟨rhead.val.toNat, offs⟩
  return ⟨0, pos, ⟨rloc.val.toNat, code, jts⟩, wide⟩

private def visibilityFrom (x : Nat) : Option Visibility :=
  if x == 0x0 then some Visibility.privateVis
  else if x == 0x1 then some Visibility.publicVis
  else if x == 0x3 then some Visibility.friendVis
  else none

private structure ModStepRes where
  err : StatusCode
  mod : CompiledModule
  deriving Inhabited

/-- Deserialize a `CompiledModule` without running `checkBounds` (Rust
`deserialize_no_check_bounds` with config). -/
def deserializeNoCheckBounds (bin : ByteArray) (cfg : BinaryConfig) : DeserializeResult := Id.run do
  -- 1. Magic
  if bin.size < 4 then
    return .err (PartialVmError.mkMajor StatusCode.BAD_MAGIC)
  let m0 := bin[0]!.toNat
  let m1 := bin[1]!.toNat
  let m2 := bin[2]!.toNat
  let m3 := bin[3]!.toNat
  let mut publishable := true
  if m0 == 0xA1 && m1 == 0x1C && m2 == 0xEB && m3 == 0x0B then
    publishable := true
  else if m0 == 0xDE && m1 == 0xAD && m2 == 0xC0 && m3 == 0xDE then
    if !cfg.allowUnpublishable then
      return .err (PartialVmError.mkMajor StatusCode.BAD_MAGIC)
    publishable := false
  else
    return .err (PartialVmError.mkMajor StatusCode.BAD_MAGIC)

  -- 2. Version & flavor
  if bin.size < 8 then
    return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
  let flavored := (readLe32 bin 4).toNat
  let version := if flavored <= VERSION_6 then flavored else flavored &&& 0x00FFFFFF
  let hasFlavor := flavored > VERSION_6
  let flavor := flavored >>> 24
  let maxAllowed := if cfg.maxBinaryFormatVersion < VERSION_MAX then cfg.maxBinaryFormatVersion else VERSION_MAX
  if version < cfg.minBinaryFormatVersion || version > maxAllowed then
    return .err (PartialVmError.mkMajor StatusCode.UNKNOWN_VERSION)
  if version >= VERSION_7 && (!hasFlavor || flavor != SUI_FLAVOR) then
    return .err (PartialVmError.mkMajor StatusCode.UNKNOWN_VERSION)

  -- 3. Table headers
  let rtc := readUlebMax bin 8 bin.size TABLE_COUNT_MAX
  if !rtc.ok then
    return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
  let tableCount := rtc.val.toNat
  let mut pos := rtc.pos
  let mut tables : Array TableHeader := #[]
  for _ in [0:tableCount] do
    if pos >= bin.size then
      return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
    let kind := bin[pos]!.toNat
    pos := pos + 1
    let roff := readUlebMax bin pos bin.size TABLE_OFFSET_MAX
    if !roff.ok then
      return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
    let rcnt := readUlebMax bin roff.pos bin.size TABLE_SIZE_MAX
    if !rcnt.ok then
      return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
    pos := rcnt.pos
    if !TableType.isValid kind then
      return .err (PartialVmError.mkMajor StatusCode.UNKNOWN_TABLE_TYPE)
    tables := tables.push ⟨kind, roff.val.toNat, rcnt.val.toNat⟩

  -- Stable insertion sort by offset
  for i in [1:tables.size] do
    let key := tables[i]!
    let mut j := i
    while j > 0 && key.offset < tables[j - 1]!.offset do
      tables := tables.set! j tables[j - 1]!
      j := j - 1
    tables := tables.set! j key

  -- check_tables
  let mut current : UInt64 := 0
  let mut seen : Array Bool := Array.replicate 256 false
  for i in [0:tables.size] do
    let t := tables[i]!
    if t.offset.toUInt64 != current then
      return .err (PartialVmError.mkMajor StatusCode.BAD_HEADER_TABLE)
    if t.count == 0 then
      return .err (PartialVmError.mkMajor StatusCode.BAD_HEADER_TABLE)
    let nextCur := current + t.count.toUInt64
    if nextCur > 0xffffffff then
      return .err (PartialVmError.mkMajor StatusCode.BAD_HEADER_TABLE)
    current := nextCur
    if seen[t.kind]! then
      return .err (PartialVmError.mkMajor StatusCode.DUPLICATE_TABLE)
    seen := seen.set! t.kind true
    if current.toNat > bin.size then
      return .err (PartialVmError.mkMajor StatusCode.BAD_HEADER_TABLE)

  let tableSize := current.toNat
  if tableSize > bin.size - pos then
    return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
  let dataOffset := pos

  -- 4. Self module handle index (after table contents)
  let rself := readUlebMax bin (dataOffset + tableSize) bin.size TABLE_INDEX_MAX
  if !rself.ok then
    return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
  let endPos := rself.pos

  let mut m := CompiledModule.empty version publishable rself.val.toNat
  let tc := cfg.tableConfig
  let tpMax := cfg.typeParameterIndexMax

  -- 5. Pass 1: buildCommonTables
  for ti in [0:tables.size] do
    let t := tables[ti]!
    let start := dataOffset + t.offset
    let stop := start + t.count
    let k := t.kind
    if k == TableType.MODULE_HANDLES then
      let mut p := start
      let mut out : Array ModuleHandle := #[]
      while p < stop do
        let ra := readUlebMax bin p stop TABLE_INDEX_MAX
        if !ra.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rn := readUlebMax bin ra.pos stop TABLE_INDEX_MAX
        if !rn.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rn.pos
        out := out.push ⟨ra.val.toNat, rn.val.toNat⟩
      if out.size > tc.moduleHandles then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with moduleHandles := out }
    else if k == TableType.DATATYPE_HANDLES then
      let mut p := start
      let mut out : Array DatatypeHandle := #[]
      while p < stop do
        let rm := readUlebMax bin p stop TABLE_INDEX_MAX
        if !rm.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rn := readUlebMax bin rm.pos stop TABLE_INDEX_MAX
        if !rn.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rab := loadAbilitySet bin rn.pos stop version 2
        if rab.err != 0 then return .err (PartialVmError.mkMajor rab.err)
        let rcnt := readUlebMax bin rab.pos stop TYPE_PARAMETER_COUNT_MAX
        if !rcnt.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rcnt.pos
        let mut tps : Array DatatypeTyParameter := #[]
        for _ in [0:rcnt.val.toNat] do
          let rc := loadAbilitySet bin p stop version 1
          if rc.err != 0 then return .err (PartialVmError.mkMajor rc.err)
          p := rc.pos
          let mut isPh := false
          if version >= VERSION_3 then
            let rph := readUlebMax bin p stop 1
            if !rph.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
            p := rph.pos
            isPh := rph.val != 0
          tps := tps.push ⟨rc.val, isPh⟩
        out := out.push ⟨rm.val.toNat, rn.val.toNat, rab.val, tps⟩
      if out.size > tc.datatypeHandles then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with datatypeHandles := out }
    else if k == TableType.FUNCTION_HANDLES then
      let mut p := start
      let mut out : Array FunctionHandle := #[]
      while p < stop do
        let rm := readUlebMax bin p stop TABLE_INDEX_MAX
        if !rm.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rn := readUlebMax bin rm.pos stop TABLE_INDEX_MAX
        if !rn.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rp := readUlebMax bin rn.pos stop TABLE_INDEX_MAX
        if !rp.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rr := readUlebMax bin rp.pos stop TABLE_INDEX_MAX
        if !rr.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rcnt := readUlebMax bin rr.pos stop TYPE_PARAMETER_COUNT_MAX
        if !rcnt.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rcnt.pos
        let mut tps : Array AbilitySet := #[]
        for _ in [0:rcnt.val.toNat] do
          let ra := loadAbilitySet bin p stop version 0
          if ra.err != 0 then return .err (PartialVmError.mkMajor ra.err)
          p := ra.pos
          tps := tps.push ra.val
        out := out.push ⟨rm.val.toNat, rn.val.toNat, rp.val.toNat, rr.val.toNat, tps⟩
      if out.size > tc.functionHandles then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with functionHandles := out }
    else if k == TableType.FUNCTION_INST then
      let mut p := start
      let mut out : Array FunctionInstantiation := #[]
      while p < stop do
        let rh := readUlebMax bin p stop TABLE_INDEX_MAX
        if !rh.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rt := readUlebMax bin rh.pos stop TABLE_INDEX_MAX
        if !rt.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rt.pos
        out := out.push ⟨rh.val.toNat, rt.val.toNat⟩
      if out.size > tc.functionInstantiations then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with functionInstantiations := out }
    else if k == TableType.SIGNATURES then
      let mut p := start
      let mut out : Array (Array SignatureToken) := #[]
      while p < stop do
        let rlen := readUlebMax bin p stop SIGNATURE_SIZE_MAX
        if !rlen.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rlen.pos
        let mut sig : Array SignatureToken := #[]
        for _ in [0:rlen.val.toNat] do
          let rtok := loadToken bin p stop version tpMax
          if rtok.err != 0 then return .err (PartialVmError.mkMajor rtok.err)
          p := rtok.pos
          sig := sig.push rtok.tok
        out := out.push sig
      if out.size > tc.signatures then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with signatures := out }
    else if k == TableType.CONSTANT_POOL then
      let mut p := start
      let mut out : Array Constant := #[]
      while p < stop do
        let rtok := loadToken bin p stop version tpMax
        if rtok.err != 0 then return .err (PartialVmError.mkMajor rtok.err)
        let rsz := readUlebMax bin rtok.pos stop CONSTANT_SIZE_MAX
        if !rsz.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let sz := rsz.val.toNat
        if stop - rsz.pos < sz then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let data := bin.extract rsz.pos (rsz.pos + sz)
        p := rsz.pos + sz
        out := out.push ⟨rtok.tok, data⟩
      if out.size > tc.constantPool then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with constantPool := out }
    else if k == TableType.METADATA then
      if cfg.checkNoExtraneousBytes || version < VERSION_5 then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      let mut p := start
      let mut out : Array Metadata := #[]
      while p < stop do
        let rks := readUlebMax bin p stop METADATA_KEY_SIZE_MAX
        if !rks.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let ksz := rks.val.toNat
        if stop - rks.pos < ksz then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let key := bin.extract rks.pos (rks.pos + ksz)
        let p1 := rks.pos + ksz
        let rvs := readUlebMax bin p1 stop METADATA_VALUE_SIZE_MAX
        if !rvs.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let vsz := rvs.val.toNat
        if stop - rvs.pos < vsz then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let val := bin.extract rvs.pos (rvs.pos + vsz)
        p := rvs.pos + vsz
        out := out.push ⟨key, val⟩
      m := { m with metadata := out }
    else if k == TableType.IDENTIFIERS then
      let mut p := start
      let mut out : Array ByteArray := #[]
      while p < stop do
        let rsz := readUlebMax bin p stop IDENTIFIER_SIZE_MAX
        if !rsz.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let sz := rsz.val.toNat
        if stop - rsz.pos < sz then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        if !isValidIdentifier bin rsz.pos sz then
          return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        out := out.push (bin.extract rsz.pos (rsz.pos + sz))
        p := rsz.pos + sz
      if out.size > tc.identifiers then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with identifiers := out }
    else if k == TableType.ADDRESS_IDENTIFIERS then
      if t.count % 32 != 0 then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      let cnt := t.count / 32
      if cnt > tc.addressIdentifiers then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      let mut out : Array ByteArray := #[]
      for ai in [0:cnt] do
        let o := start + ai * 32
        out := out.push (bin.extract o (o + 32))
      m := { m with addressIdentifiers := out }
    else if k == TableType.ENUM_DEFS || k == TableType.ENUM_DEF_INST ||
            k == TableType.VARIANT_HANDLES || k == TableType.VARIANT_INST_HANDLES then
      if version < VERSION_7 then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
    else if k == TableType.FRIEND_DECLS then
      if version < VERSION_2 then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)

  -- 6. Pass 2: buildModuleTables
  for ti in [0:tables.size] do
    let t := tables[ti]!
    let start := dataOffset + t.offset
    let stop := start + t.count
    let k := t.kind
    if k == TableType.ENUM_DEFS then
      if t.count > 0 && version < VERSION_7 then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      let mut p := start
      let mut out : Array EnumDefinition := #[]
      while p < stop do
        let rh := readUlebMax bin p stop TABLE_INDEX_MAX
        if !rh.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rh.pos
        if p >= stop then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let flag := bin[p]!.toNat
        p := p + 1
        if flag != 0x02 then
          return .err (PartialVmError.mkMajor StatusCode.UNKNOWN_ENUM_FLAG)
        let rn := readUlebMax bin p stop VARIANT_COUNT_MAX
        if !rn.ok || rn.val == 0 then
          return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rn.pos
        let mut variants : Array VariantDefinition := #[]
        for _ in [0:rn.val.toNat] do
          let rvname := readUlebMax bin p stop TABLE_INDEX_MAX
          if !rvname.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
          let rfs := loadFieldDefs bin rvname.pos stop version tpMax
          if rfs.err != 0 then return .err (PartialVmError.mkMajor rfs.err)
          p := rfs.pos
          variants := variants.push ⟨rvname.val.toNat, rfs.fields⟩
        out := out.push ⟨rh.val.toNat, variants⟩
      if out.size > tc.enumDefs then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with enumDefs := out }
    else if k == TableType.ENUM_DEF_INST then
      if version < VERSION_7 then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      let mut p := start
      let mut out : Array EnumDefInstantiation := #[]
      while p < stop do
        let rd := readUlebMax bin p stop TABLE_INDEX_MAX
        if !rd.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rt := readUlebMax bin rd.pos stop TABLE_INDEX_MAX
        if !rt.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rt.pos
        out := out.push ⟨rd.val.toNat, rt.val.toNat⟩
      if out.size > tc.enumDefInstantiations then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with enumDefInstantiations := out }
    else if k == TableType.STRUCT_DEFS then
      let mut p := start
      let mut out : Array StructDefinition := #[]
      while p < stop do
        let rh := readUlebMax bin p stop TABLE_INDEX_MAX
        if !rh.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rh.pos
        if p >= stop then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let flag := bin[p]!.toNat
        p := p + 1
        if flag == 0x01 then
          out := out.push ⟨rh.val.toNat, true, #[]⟩
        else if flag == 0x02 then
          let rfs := loadFieldDefs bin p stop version tpMax
          if rfs.err != 0 then return .err (PartialVmError.mkMajor rfs.err)
          p := rfs.pos
          out := out.push ⟨rh.val.toNat, false, rfs.fields⟩
        else
          return .err (PartialVmError.mkMajor StatusCode.UNKNOWN_NATIVE_STRUCT_FLAG)
      if out.size > tc.structDefs then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with structDefs := out }
    else if k == TableType.STRUCT_DEF_INST then
      let mut p := start
      let mut out : Array StructDefInstantiation := #[]
      while p < stop do
        let rd := readUlebMax bin p stop TABLE_INDEX_MAX
        if !rd.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rt := readUlebMax bin rd.pos stop TABLE_INDEX_MAX
        if !rt.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rt.pos
        out := out.push ⟨rd.val.toNat, rt.val.toNat⟩
      if out.size > tc.structDefInstantiations then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with structDefInstantiations := out }
    else if k == TableType.FUNCTION_DEFS then
      let mut p := start
      let mut out : Array FunctionDefinition := #[]
      let mut wide : Array ByteArray := #[]
      while p < stop do
        let rfn := readUlebMax bin p stop TABLE_INDEX_MAX
        if !rfn.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rfn.pos
        if p >= stop then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let mut flags := bin[p]!.toNat
        p := p + 1
        let mut vis : Visibility := Visibility.privateVis
        let mut isEntry := false
        let mut extra : Nat := 0
        if version == VERSION_1 then
          if (flags &&& FUNC_DEPRECATED_PUBLIC_BIT) != 0 then
            flags := flags ^^^ FUNC_DEPRECATED_PUBLIC_BIT
            vis := Visibility.publicVis
          extra := flags
        else if version < VERSION_5 then
          if flags == Visibility.deprecatedScript then
            vis := Visibility.publicVis
            isEntry := true
          else
            match visibilityFrom flags with
            | some v => vis := v
            | none => return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
          if p >= stop then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
          extra := bin[p]!.toNat
          p := p + 1
        else
          match visibilityFrom flags with
          | some v => vis := v
          | none => return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
          if p >= stop then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
          extra := bin[p]!.toNat
          p := p + 1
          if (extra &&& FUNC_ENTRY_BIT) != 0 then
            isEntry := true
            extra := extra ^^^ FUNC_ENTRY_BIT
        let rnacq := readUlebMax bin p stop ACQUIRES_COUNT_MAX
        if !rnacq.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rnacq.pos
        let nAcq := rnacq.val.toNat
        let mut acquires : Array Nat := #[]
        for _ in [0:nAcq] do
          let ra := readUlebMax bin p stop TABLE_INDEX_MAX
          if !ra.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
          p := ra.pos
          acquires := acquires.push ra.val.toNat
        if nAcq != 0 && cfg.deprecateGlobalStorageOps then
          return .err (PartialVmError.mkMajor StatusCode.DEPRECATED_BYTECODE_FORMAT)
        let mut codeOpt : Option CodeUnit := none
        if (extra &&& FUNC_NATIVE_BIT) != 0 then
          extra := extra ^^^ FUNC_NATIVE_BIT
        else
          let rcu := loadCodeUnit bin p stop version cfg.deprecateGlobalStorageOps wide
          if rcu.err != 0 then return .err (PartialVmError.mkMajor rcu.err)
          p := rcu.pos
          wide := rcu.wide
          codeOpt := some rcu.cu
        if extra != 0 then
          return .err (PartialVmError.mkMajor StatusCode.INVALID_FLAG_BITS)
        out := out.push ⟨rfn.val.toNat, vis, isEntry, acquires, codeOpt⟩
      if out.size > tc.functionDefs then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with functionDefs := out, wide := wide }
    else if k == TableType.FIELD_HANDLE then
      let mut p := start
      let mut out : Array FieldHandle := #[]
      while p < stop do
        let ro := readUlebMax bin p stop TABLE_INDEX_MAX
        if !ro.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rf := readUlebMax bin ro.pos stop FIELD_OFFSET_MAX
        if !rf.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rf.pos
        out := out.push ⟨ro.val.toNat, rf.val.toNat⟩
      if out.size > tc.fieldHandles then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with fieldHandles := out }
    else if k == TableType.FIELD_INST then
      let mut p := start
      let mut out : Array FieldInstantiation := #[]
      while p < stop do
        let rh := readUlebMax bin p stop TABLE_INDEX_MAX
        if !rh.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rt := readUlebMax bin rh.pos stop TABLE_INDEX_MAX
        if !rt.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rt.pos
        out := out.push ⟨rh.val.toNat, rt.val.toNat⟩
      if out.size > tc.fieldInstantiations then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with fieldInstantiations := out }
    else if k == TableType.FRIEND_DECLS then
      let mut p := start
      let mut out : Array ModuleHandle := #[]
      while p < stop do
        let ra := readUlebMax bin p stop TABLE_INDEX_MAX
        if !ra.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rn := readUlebMax bin ra.pos stop TABLE_INDEX_MAX
        if !rn.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rn.pos
        out := out.push ⟨ra.val.toNat, rn.val.toNat⟩
      if out.size > tc.friendDecls then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with friendDecls := out }
    else if k == TableType.VARIANT_HANDLES then
      if version < VERSION_7 then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      let mut p := start
      let mut out : Array VariantHandle := #[]
      while p < stop do
        let re := readUlebMax bin p stop TABLE_INDEX_MAX
        if !re.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rv := readUlebMax bin re.pos stop VARIANT_TAG_MAX_VALUE
        if !rv.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rv.pos
        out := out.push ⟨re.val.toNat, rv.val.toNat⟩
      if out.size > tc.variantHandles then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with variantHandles := out }
    else if k == TableType.VARIANT_INST_HANDLES then
      if version < VERSION_7 then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      let mut p := start
      let mut out : Array VariantInstantiationHandle := #[]
      while p < stop do
        let re := readUlebMax bin p stop TABLE_INDEX_MAX
        if !re.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        let rv := readUlebMax bin re.pos stop VARIANT_TAG_MAX_VALUE
        if !rv.ok then return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
        p := rv.pos
        out := out.push ⟨re.val.toNat, rv.val.toNat⟩
      if out.size > tc.variantInstantiationHandles then
        return .err (PartialVmError.mkMajor StatusCode.MALFORMED)
      m := { m with variantInstantiationHandles := out }

  -- 7. Trailing bytes check
  if cfg.checkNoExtraneousBytes && endPos < bin.size then
    return .err (PartialVmError.mkMajor StatusCode.TRAILING_BYTES)

  return .ok m

-- ============================================================================
-- Bounds Checker (check_bounds.rs)
-- ============================================================================

private structure CheckTypeRes where
  err : Option PartialVmError
  hasMaxTp : Bool
  maxTp : Nat
  deriving Inhabited

private def checkType (m : CompiledModule) (ty : SignatureToken) : CheckTypeRes := Id.run do
  let mut hasMx := false
  let mut mx : Nat := 0
  for i in [0:ty.size] do
    let n := ty[i]!
    if n.tag == TokenTag.typeParameter then
      if !hasMx || n.idx > mx then
        hasMx := true
        mx := n.idx
    else if n.tag == TokenTag.datatype then
      if n.idx >= m.datatypeHandles.size then
        return ⟨some (boundsError IndexKind.datatypeHandle n.idx), false, 0⟩
      if m.datatypeHandles[n.idx]!.typeParameters.size != 0 then
        return ⟨some (PartialVmError.mkMajor StatusCode.NUMBER_OF_TYPE_ARGUMENTS_MISMATCH), false, 0⟩
    else if n.tag == TokenTag.datatypeInstantiation then
      if n.idx >= m.datatypeHandles.size then
        return ⟨some (boundsError IndexKind.datatypeHandle n.idx), false, 0⟩
      if m.datatypeHandles[n.idx]!.typeParameters.size != n.arity then
        return ⟨some (PartialVmError.mkMajor StatusCode.NUMBER_OF_TYPE_ARGUMENTS_MISMATCH), false, 0⟩
  return ⟨none, hasMx, mx⟩

private def checkTypeParameter (ty : SignatureToken) (count : Nat) : Option PartialVmError := Id.run do
  for i in [0:ty.size] do
    let n := ty[i]!
    if n.tag == TokenTag.typeParameter && n.idx >= count then
      return some (boundsError IndexKind.typeParameter n.idx)
  return none

private def checkSigTypeParams (m : CompiledModule) (sigHasTp : Array Bool) (sigMaxTp : Array Nat)
    (sigIdx count : Nat) : Option PartialVmError := Id.run do
  if sigIdx >= sigMaxTp.size then
    return some (PartialVmError.mkMajor StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR)
  if !sigHasTp[sigIdx]! then
    return none
  if sigMaxTp[sigIdx]! < count then
    return none
  let sig := m.signatures[sigIdx]!
  for i in [0:sig.size] do
    match checkTypeParameter sig[i]! count with
    | some e => return some e
    | none => ()
  return some (PartialVmError.mkMajor StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR)

private def checkModuleHandle (m : CompiledModule) (mh : ModuleHandle) : Option PartialVmError :=
  if mh.address >= m.addressIdentifiers.size then
    some (boundsError IndexKind.addressIdentifier mh.address)
  else if mh.name >= m.identifiers.size then
    some (boundsError IndexKind.identifier mh.name)
  else none

private def codeOob (fdef off : Nat) : PartialVmError :=
  (PartialVmError.mkMajor StatusCode.INDEX_OUT_OF_BOUNDS).atCodeOffset fdef off

/-- Exact port of `move-binary-format/src/check_bounds.rs`.
Returns `none` when all indices and references are in bounds, else the first `PartialVmError`. -/
def checkBounds (m : CompiledModule) (deprecateGlobalStorageOps : Bool) : Option PartialVmError := Id.run do
  if m.moduleHandles.size == 0 then
    return some (verificationError StatusCode.NO_MODULE_HANDLES IndexKind.moduleHandle 0)

  -- Signatures (memoize max type parameter index per signature)
  let mut sigHasTp : Array Bool := Array.replicate m.signatures.size false
  let mut sigMaxTp : Array Nat := Array.replicate m.signatures.size 0
  for i in [0:m.signatures.size] do
    let sig := m.signatures[i]!
    let mut hasMx := false
    let mut mx : Nat := 0
    for j in [0:sig.size] do
      let r := checkType m sig[j]!
      match r.err with
      | some e => return some e
      | none =>
        if r.hasMaxTp then
          if !hasMx || r.maxTp > mx then
            hasMx := true
            mx := r.maxTp
    sigHasTp := sigHasTp.set! i hasMx
    sigMaxTp := sigMaxTp.set! i mx

  -- Constant pool
  for i in [0:m.constantPool.size] do
    let r := checkType m m.constantPool[i]!.type_
    match r.err with
    | some e => return some e
    | none => ()

  -- Module handles & self handle
  for i in [0:m.moduleHandles.size] do
    match checkModuleHandle m m.moduleHandles[i]! with
    | some e => return some e
    | none => ()
  if m.selfModuleHandleIdx >= m.moduleHandles.size then
    return some (boundsError IndexKind.moduleHandle m.selfModuleHandleIdx)

  -- Datatype handles
  for i in [0:m.datatypeHandles.size] do
    let h := m.datatypeHandles[i]!
    if h.module >= m.moduleHandles.size then
      return some (boundsError IndexKind.moduleHandle h.module)
    if h.name >= m.identifiers.size then
      return some (boundsError IndexKind.identifier h.name)

  -- Function handles
  for i in [0:m.functionHandles.size] do
    let h := m.functionHandles[i]!
    if h.module >= m.moduleHandles.size then
      return some (boundsError IndexKind.moduleHandle h.module)
    if h.name >= m.identifiers.size then
      return some (boundsError IndexKind.identifier h.name)
    if h.parameters >= m.signatures.size then
      return some (boundsError IndexKind.signature h.parameters)
    if h.return_ >= m.signatures.size then
      return some (boundsError IndexKind.signature h.return_)
    match checkSigTypeParams m sigHasTp sigMaxTp h.parameters h.typeParameters.size with
    | some e => return some e
    | none => ()
    match checkSigTypeParams m sigHasTp sigMaxTp h.return_ h.typeParameters.size with
    | some e => return some e
    | none => ()

  -- Field handles
  for i in [0:m.fieldHandles.size] do
    let h := m.fieldHandles[i]!
    if h.owner >= m.structDefs.size then
      return some (boundsError IndexKind.structDefinition h.owner)
    let sd := m.structDefs[h.owner]!
    let n := if sd.native then 0 else sd.fields.size
    if h.field >= n then
      return some (boundsError IndexKind.memberCount h.field)

  -- Friend declarations
  for i in [0:m.friendDecls.size] do
    match checkModuleHandle m m.friendDecls[i]! with
    | some e => return some e
    | none => ()

  -- Struct def instantiations
  for i in [0:m.structDefInstantiations.size] do
    let si := m.structDefInstantiations[i]!
    if si.def_ >= m.structDefs.size then
      return some (boundsError IndexKind.structDefinition si.def_)
    if si.typeParameters >= m.signatures.size then
      return some (boundsError IndexKind.signature si.typeParameters)

  -- Function instantiations
  for i in [0:m.functionInstantiations.size] do
    let fi := m.functionInstantiations[i]!
    if fi.handle >= m.functionHandles.size then
      return some (boundsError IndexKind.functionHandle fi.handle)
    if fi.typeParameters >= m.signatures.size then
      return some (boundsError IndexKind.signature fi.typeParameters)

  -- Field instantiations
  for i in [0:m.fieldInstantiations.size] do
    let fi := m.fieldInstantiations[i]!
    if fi.handle >= m.fieldHandles.size then
      return some (boundsError IndexKind.fieldHandle fi.handle)
    if fi.typeParameters >= m.signatures.size then
      return some (boundsError IndexKind.signature fi.typeParameters)

  -- Struct definitions
  for i in [0:m.structDefs.size] do
    let sd := m.structDefs[i]!
    if sd.structHandle >= m.datatypeHandles.size then
      return some (boundsError IndexKind.datatypeHandle sd.structHandle)
    if !sd.native then
      let tpc := m.datatypeHandles[sd.structHandle]!.typeParameters.size
      for j in [0:sd.fields.size] do
        let f := sd.fields[j]!
        if f.name >= m.identifiers.size then
          return some (boundsError IndexKind.identifier f.name)
        let r := checkType m f.signature
        match r.err with
        | some e => return some e
        | none => ()
        match checkTypeParameter f.signature tpc with
        | some e => return some e
        | none => ()

  -- Enum definitions
  for i in [0:m.enumDefs.size] do
    let ed := m.enumDefs[i]!
    if ed.enumHandle >= m.datatypeHandles.size then
      return some (boundsError IndexKind.datatypeHandle ed.enumHandle)
    let tpc := m.datatypeHandles[ed.enumHandle]!.typeParameters.size
    for vi in [0:ed.variants.size] do
      let v := ed.variants[vi]!
      if v.variantName >= m.identifiers.size then
        return some (boundsError IndexKind.identifier v.variantName)
      for fi in [0:v.fields.size] do
        let f := v.fields[fi]!
        if f.name >= m.identifiers.size then
          return some (boundsError IndexKind.identifier f.name)
        let r := checkType m f.signature
        match r.err with
        | some e => return some e
        | none => ()
        match checkTypeParameter f.signature tpc with
        | some e => return some e
        | none => ()

  -- Enum def instantiations
  for i in [0:m.enumDefInstantiations.size] do
    let ei := m.enumDefInstantiations[i]!
    if ei.def_ >= m.enumDefs.size then
      return some (boundsError IndexKind.enumDefinition ei.def_)
    if ei.typeParameters >= m.signatures.size then
      return some (boundsError IndexKind.signature ei.typeParameters)

  -- Variant handles
  for i in [0:m.variantHandles.size] do
    let vh := m.variantHandles[i]!
    if vh.enumDef >= m.enumDefs.size then
      return some (boundsError IndexKind.enumDefinition vh.enumDef)
    if vh.variant >= m.enumDefs[vh.enumDef]!.variants.size then
      return some (boundsError IndexKind.variantTag vh.variant)

  -- Variant instantiation handles
  for i in [0:m.variantInstantiationHandles.size] do
    let vh := m.variantInstantiationHandles[i]!
    if vh.enumDef >= m.enumDefInstantiations.size then
      return some (boundsError IndexKind.enumDefInstantiation vh.enumDef)
    let ei := m.enumDefInstantiations[vh.enumDef]!
    if vh.variant >= m.enumDefs[ei.def_]!.variants.size then
      return some (boundsError IndexKind.variantTag vh.variant)

  -- Function definitions
  for fi in [0:m.functionDefs.size] do
    let fd := m.functionDefs[fi]!
    if fd.function >= m.functionHandles.size then
      return some (boundsError IndexKind.functionHandle fd.function)
    for ai in [0:fd.acquires.size] do
      let a := fd.acquires[ai]!
      if a >= m.structDefs.size then
        return some (boundsError IndexKind.structDefinition a)
    match fd.code with
    | none => ()
    | some cu =>
      let fh := m.functionHandles[fd.function]!
      if fh.parameters >= m.signatures.size then
        return some (verificationError StatusCode.INDEX_OUT_OF_BOUNDS IndexKind.functionDefinition fi)
      let params := m.signatures[fh.parameters]!
      if cu.locals >= m.signatures.size then
        return some (boundsError IndexKind.signature cu.locals)
      let locals := m.signatures[cu.locals]!
      let localsCount := locals.size + params.size
      if localsCount > 255 then
        return some (verificationError StatusCode.TOO_MANY_LOCALS IndexKind.functionDefinition fi)
      let tpc := fh.typeParameters.size
      match checkSigTypeParams m sigHasTp sigMaxTp cu.locals tpc with
      | some e => return some e
      | none => ()
      let codeLen := cu.code.size
      for off in [0:codeLen] do
        let ins := cu.code[off]!
        let op := ins.op
        if op == Opcode.ldConst then
          if ins.idx >= m.constantPool.size then return some (codeOob fi off)
        else if op == Opcode.mutBorrowField || op == Opcode.immBorrowField then
          if ins.idx >= m.fieldHandles.size then return some (codeOob fi off)
        else if op == Opcode.mutBorrowFieldGeneric || op == Opcode.immBorrowFieldGeneric then
          if ins.idx >= m.fieldInstantiations.size then return some (codeOob fi off)
          match checkSigTypeParams m sigHasTp sigMaxTp m.fieldInstantiations[ins.idx]!.typeParameters tpc with
          | some e => return some e
          | none => ()
        else if op == Opcode.call then
          if ins.idx >= m.functionHandles.size then return some (codeOob fi off)
        else if op == Opcode.callGeneric then
          if ins.idx >= m.functionInstantiations.size then return some (codeOob fi off)
          match checkSigTypeParams m sigHasTp sigMaxTp m.functionInstantiations[ins.idx]!.typeParameters tpc with
          | some e => return some e
          | none => ()
        else if op == Opcode.pack || op == Opcode.unpack then
          if ins.idx >= m.structDefs.size then return some (codeOob fi off)
        else if op >= 0x29 && op <= 0x2D then
          if deprecateGlobalStorageOps then
            return some (PartialVmError.mkMajor StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR)
          if ins.idx >= m.structDefs.size then return some (codeOob fi off)
        else if op == Opcode.packGeneric || op == Opcode.unpackGeneric then
          if ins.idx >= m.structDefInstantiations.size then return some (codeOob fi off)
          match checkSigTypeParams m sigHasTp sigMaxTp m.structDefInstantiations[ins.idx]!.typeParameters tpc with
          | some e => return some e
          | none => ()
        else if op >= 0x3B && op <= 0x3F then
          if deprecateGlobalStorageOps then
            return some (PartialVmError.mkMajor StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR)
          if ins.idx >= m.structDefInstantiations.size then return some (codeOob fi off)
          match checkSigTypeParams m sigHasTp sigMaxTp m.structDefInstantiations[ins.idx]!.typeParameters tpc with
          | some e => return some e
          | none => ()
        else if op == Opcode.brTrue || op == Opcode.brFalse || op == Opcode.branch then
          if ins.idx >= codeLen then return some (codeOob fi off)
        else if op >= Opcode.copyLoc && op <= Opcode.immBorrowLoc then
          if ins.idx >= localsCount then return some (codeOob fi off)
        else if op >= 0x40 && op <= 0x47 then
          if ins.idx >= m.signatures.size then return some (codeOob fi off)
          match checkSigTypeParams m sigHasTp sigMaxTp ins.idx tpc with
          | some e => return some e
          | none => ()
        else if op == Opcode.packVariant || op == Opcode.unpackVariant ||
                op == Opcode.unpackVariantImmRef || op == Opcode.unpackVariantMutRef then
          if ins.idx >= m.variantHandles.size then return some (codeOob fi off)
        else if op == Opcode.packVariantGeneric || op == Opcode.unpackVariantGeneric ||
                op == Opcode.unpackVariantGenericImmRef || op == Opcode.unpackVariantGenericMutRef then
          if ins.idx >= m.variantInstantiationHandles.size then return some (codeOob fi off)
          let h := m.variantInstantiationHandles[ins.idx]!
          match checkSigTypeParams m sigHasTp sigMaxTp m.enumDefInstantiations[h.enumDef]!.typeParameters tpc with
          | some e => return some e
          | none => ()
        else if op == Opcode.variantSwitch then
          if ins.idx >= cu.jumpTables.size then return some (codeOob fi off)
      for jti in [0:cu.jumpTables.size] do
        let jt := cu.jumpTables[jti]!
        if jt.headEnum >= m.enumDefs.size then
          return some (boundsError IndexKind.enumDefinition jt.headEnum)
        let nv := m.enumDefs[jt.headEnum]!.variants.size
        if jt.offsets.size != nv then
          return some (verificationError StatusCode.INVALID_ENUM_SWITCH IndexKind.variantTag jt.offsets.size)
        for oi in [0:jt.offsets.size] do
          let o := jt.offsets[oi]!
          if o >= codeLen then
            return some (boundsError IndexKind.codeDefinition o)

  return none

/-- `CompiledModule::deserialize_with_config`: deserialize and bounds-check. -/
def deserialize (bytes : ByteArray) (cfg : BinaryConfig) : DeserializeResult :=
  match deserializeNoCheckBounds bytes cfg with
  | .err e => .err e
  | .ok m =>
    match checkBounds m cfg.deprecateGlobalStorageOps with
    | some e => .err e
    | none => .ok m

-- ============================================================================
-- Serializer (serializer.rs `serialize_with_version`)
-- ============================================================================

private def pushUleb (buf : ByteArray) (v0 : UInt64) : ByteArray := Id.run do
  let mut out := buf
  let mut v := v0
  while true do
    let cur := v &&& 0x7f
    if cur != v then
      out := out.push (cur ||| 0x80).toUInt8
      v := v >>> 7
    else
      out := out.push cur.toUInt8
      return out
  return out

private def pushLe16 (buf : ByteArray) (v : UInt64) : ByteArray :=
  (buf.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8

private def pushLe32 (buf : ByteArray) (v : UInt64) : ByteArray :=
  (((buf.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).push
    ((v >>> 16) &&& 0xff).toUInt8).push ((v >>> 24) &&& 0xff).toUInt8

private def pushLe64 (buf : ByteArray) (v : UInt64) : ByteArray :=
  Fast.push64 buf v

private def pushBytes (dst src : ByteArray) : ByteArray := Id.run do
  let mut out := dst
  for i in [0:src.size] do
    out := out.push src[i]!
  return out

private def pushBytesRange (dst src : ByteArray) (off len : Nat) : ByteArray := Id.run do
  let mut out := dst
  for i in [0:len] do
    out := out.push src[off + i]!
  return out

private structure SerBuf where
  ok : Bool
  buf : ByteArray
  deriving Inhabited

private def serUlebMax (sb : SerBuf) (v maxVal : UInt64) : SerBuf :=
  if !sb.ok || v > maxVal then ⟨false, sb.buf⟩
  else ⟨true, pushUleb sb.buf v⟩

private def serToken (sb0 : SerBuf) (tok : SignatureToken) : SerBuf := Id.run do
  if !sb0.ok || tokenMaxDepth tok > SIGNATURE_TOKEN_DEPTH_MAX then
    return ⟨false, sb0.buf⟩
  let mut sb := sb0
  for i in [0:tok.size] do
    let n := tok[i]!
    sb := ⟨true, sb.buf.push n.tag.toUInt8⟩
    if n.tag == TokenTag.datatype then
      sb := ⟨true, pushUleb sb.buf n.idx.toUInt64⟩
    else if n.tag == TokenTag.typeParameter then
      sb := serUlebMax sb n.idx.toUInt64 TYPE_PARAMETER_INDEX_MAX
      if !sb.ok then return sb
    else if n.tag == TokenTag.datatypeInstantiation then
      sb := ⟨true, pushUleb sb.buf n.idx.toUInt64⟩
      sb := serUlebMax sb n.arity.toUInt64 SIGNATURE_SIZE_MAX
      if !sb.ok then return sb
  return sb

private def serFieldDefs (sb0 : SerBuf) (fields : Array FieldDefinition) : SerBuf := Id.run do
  let mut sb := serUlebMax sb0 fields.size.toUInt64 FIELD_COUNT_MAX
  if !sb.ok then return sb
  for i in [0:fields.size] do
    let f := fields[i]!
    sb := ⟨true, pushUleb sb.buf f.name.toUInt64⟩
    sb := serToken sb f.signature
    if !sb.ok then return sb
  return sb

private def serInstr (sb0 : SerBuf) (m : CompiledModule) (version : Nat) (ins : Bytecode) : SerBuf := Id.run do
  if !sb0.ok then return sb0
  let op := ins.op
  if op >= 0x48 && op <= 0x4D && version < VERSION_6 then
    return ⟨false, sb0.buf⟩
  if op >= 0x4E && op <= 0x56 && version < VERSION_7 then
    return ⟨false, sb0.buf⟩
  let mut sb : SerBuf := ⟨true, sb0.buf.push op.toUInt8⟩
  if op == Opcode.brTrue || op == Opcode.brFalse || op == Opcode.branch then
    return serUlebMax sb ins.idx.toUInt64 BYTECODE_INDEX_MAX
  else if op == Opcode.ldU8 then
    return ⟨true, sb.buf.push ins.imm.toUInt8⟩
  else if op == Opcode.ldU16 then
    return ⟨true, pushLe16 sb.buf ins.imm⟩
  else if op == Opcode.ldU32 then
    return ⟨true, pushLe32 sb.buf ins.imm⟩
  else if op == Opcode.ldU64 then
    return ⟨true, pushLe64 sb.buf ins.imm⟩
  else if op == Opcode.ldU128 then
    let w := m.wide[ins.imm.toNat]!
    return ⟨true, pushBytesRange sb.buf w 0 16⟩
  else if op == Opcode.ldU256 then
    let w := m.wide[ins.imm.toNat]!
    return ⟨true, pushBytesRange sb.buf w 0 32⟩
  else if op >= Opcode.copyLoc && op <= Opcode.immBorrowLoc then
    return serUlebMax sb ins.idx.toUInt64 LOCAL_INDEX_MAX
  else if op == Opcode.vecPack || op == Opcode.vecUnpack then
    sb := ⟨true, pushUleb sb.buf ins.idx.toUInt64⟩
    return ⟨true, pushLe64 sb.buf ins.imm⟩
  else if op == Opcode.packVariant || op == Opcode.unpackVariant ||
          op == Opcode.unpackVariantImmRef || op == Opcode.unpackVariantMutRef then
    return serUlebMax sb ins.idx.toUInt64 VARIANT_HANDLE_INDEX_MAX
  else if op == Opcode.packVariantGeneric || op == Opcode.unpackVariantGeneric ||
          op == Opcode.unpackVariantGenericImmRef || op == Opcode.unpackVariantGenericMutRef then
    return serUlebMax sb ins.idx.toUInt64 VARIANT_INSTANTIATION_HANDLE_INDEX_MAX
  else if op == Opcode.variantSwitch then
    return serUlebMax sb ins.idx.toUInt64 JUMP_TABLE_INDEX_MAX
  else if op == Opcode.pop || op == Opcode.ret || op == Opcode.castU8 || op == Opcode.castU64 ||
          op == Opcode.castU128 || op == Opcode.ldTrue || op == Opcode.ldFalse ||
          op == Opcode.readRef || op == Opcode.writeRef ||
          (op >= Opcode.add && op <= Opcode.nop) || op == Opcode.freezeRef ||
          op == Opcode.shl || op == Opcode.shr || op == Opcode.castU16 ||
          op == Opcode.castU32 || op == Opcode.castU256 then
    return sb
  else
    return ⟨true, pushUleb sb.buf ins.idx.toUInt64⟩

private def serTableOrder : Array TableType := #[
  TableType.MODULE_HANDLES, TableType.DATATYPE_HANDLES, TableType.FUNCTION_HANDLES,
  TableType.FUNCTION_INST, TableType.SIGNATURES, TableType.IDENTIFIERS,
  TableType.ADDRESS_IDENTIFIERS, TableType.CONSTANT_POOL, TableType.METADATA,
  TableType.STRUCT_DEFS, TableType.STRUCT_DEF_INST, TableType.FUNCTION_DEFS,
  TableType.FIELD_HANDLE, TableType.FIELD_INST, TableType.FRIEND_DECLS,
  TableType.ENUM_DEFS, TableType.ENUM_DEF_INST, TableType.VARIANT_HANDLES,
  TableType.VARIANT_INST_HANDLES
]

/-- Serialize `m` at bytecode `version` (exact mirror of Rust `serialize_with_version`). -/
def serialize (m : CompiledModule) (version : Nat) : SerializeResult := Id.run do
  if version < VERSION_MIN || version > VERSION_MAX then
    return .err
  let mut sb : SerBuf := ⟨true, ByteArray.emptyWithCapacity 512⟩
  let mut entries : Array TableHeader := #[]
  for ti in [0:serTableOrder.size] do
    let k := serTableOrder[ti]!
    let start := sb.buf.size
    let mut wrote := false
    if k == TableType.MODULE_HANDLES then
      if m.moduleHandles.size > 0 then
        wrote := true
        for i in [0:m.moduleHandles.size] do
          let h := m.moduleHandles[i]!
          sb := ⟨true, pushUleb (pushUleb sb.buf h.address.toUInt64) h.name.toUInt64⟩
    else if k == TableType.DATATYPE_HANDLES then
      if m.datatypeHandles.size > 0 then
        wrote := true
        for i in [0:m.datatypeHandles.size] do
          let h := m.datatypeHandles[i]!
          sb := ⟨true, pushUleb (pushUleb sb.buf h.module.toUInt64) h.name.toUInt64⟩
          sb := serUlebMax sb h.abilities.toUInt64 0xF
          sb := serUlebMax sb h.typeParameters.size.toUInt64 TYPE_PARAMETER_COUNT_MAX
          if !sb.ok then return .err
          for j in [0:h.typeParameters.size] do
            let tp := h.typeParameters[j]!
            sb := serUlebMax sb tp.constraints.toUInt64 0xF
            let ph : UInt64 := if tp.isPhantom then 1 else 0
            sb := serUlebMax sb ph 1
            if !sb.ok then return .err
    else if k == TableType.FUNCTION_HANDLES then
      if m.functionHandles.size > 0 then
        wrote := true
        for i in [0:m.functionHandles.size] do
          let h := m.functionHandles[i]!
          let b0 := pushUleb (pushUleb (pushUleb (pushUleb sb.buf h.module.toUInt64) h.name.toUInt64)
            h.parameters.toUInt64) h.return_.toUInt64
          sb := serUlebMax ⟨true, b0⟩ h.typeParameters.size.toUInt64 TYPE_PARAMETER_COUNT_MAX
          if !sb.ok then return .err
          for j in [0:h.typeParameters.size] do
            sb := serUlebMax sb h.typeParameters[j]!.toUInt64 0xF
            if !sb.ok then return .err
    else if k == TableType.FUNCTION_INST then
      if m.functionInstantiations.size > 0 then
        wrote := true
        for i in [0:m.functionInstantiations.size] do
          let x := m.functionInstantiations[i]!
          sb := ⟨true, pushUleb (pushUleb sb.buf x.handle.toUInt64) x.typeParameters.toUInt64⟩
    else if k == TableType.SIGNATURES then
      if m.signatures.size > 0 then
        wrote := true
        for i in [0:m.signatures.size] do
          let sig := m.signatures[i]!
          sb := serUlebMax sb sig.size.toUInt64 SIGNATURE_SIZE_MAX
          if !sb.ok then return .err
          for j in [0:sig.size] do
            sb := serToken sb sig[j]!
            if !sb.ok then return .err
    else if k == TableType.IDENTIFIERS then
      if m.identifiers.size > 0 then
        wrote := true
        for i in [0:m.identifiers.size] do
          let s := m.identifiers[i]!
          sb := serUlebMax sb s.size.toUInt64 IDENTIFIER_SIZE_MAX
          if !sb.ok then return .err
          sb := ⟨true, pushBytes sb.buf s⟩
    else if k == TableType.ADDRESS_IDENTIFIERS then
      if m.addressIdentifiers.size > 0 then
        wrote := true
        for i in [0:m.addressIdentifiers.size] do
          sb := ⟨true, pushBytes sb.buf m.addressIdentifiers[i]!⟩
    else if k == TableType.CONSTANT_POOL then
      if m.constantPool.size > 0 then
        wrote := true
        for i in [0:m.constantPool.size] do
          let c := m.constantPool[i]!
          sb := serToken sb c.type_
          sb := serUlebMax sb c.data.size.toUInt64 CONSTANT_SIZE_MAX
          if !sb.ok then return .err
          sb := ⟨true, pushBytes sb.buf c.data⟩
    else if k == TableType.METADATA then
      if version >= VERSION_5 && m.metadata.size > 0 then
        wrote := true
        for i in [0:m.metadata.size] do
          let md := m.metadata[i]!
          sb := serUlebMax sb md.key.size.toUInt64 METADATA_KEY_SIZE_MAX
          if !sb.ok then return .err
          sb := ⟨true, pushBytes sb.buf md.key⟩
          sb := serUlebMax sb md.value.size.toUInt64 METADATA_VALUE_SIZE_MAX
          if !sb.ok then return .err
          sb := ⟨true, pushBytes sb.buf md.value⟩
    else if k == TableType.STRUCT_DEFS then
      if m.structDefs.size > 0 then
        wrote := true
        for i in [0:m.structDefs.size] do
          let sd := m.structDefs[i]!
          sb := ⟨true, pushUleb sb.buf sd.structHandle.toUInt64⟩
          if sd.native then
            sb := ⟨true, sb.buf.push 0x01⟩
          else
            sb := serFieldDefs ⟨true, sb.buf.push 0x02⟩ sd.fields
            if !sb.ok then return .err
    else if k == TableType.STRUCT_DEF_INST then
      if m.structDefInstantiations.size > 0 then
        wrote := true
        for i in [0:m.structDefInstantiations.size] do
          let x := m.structDefInstantiations[i]!
          sb := ⟨true, pushUleb (pushUleb sb.buf x.def_.toUInt64) x.typeParameters.toUInt64⟩
    else if k == TableType.FUNCTION_DEFS then
      if m.functionDefs.size > 0 then
        wrote := true
        for i in [0:m.functionDefs.size] do
          let fd := m.functionDefs[i]!
          sb := ⟨true, pushUleb sb.buf fd.function.toUInt64⟩
          let mut flags : Nat := 0
          if version < VERSION_5 then
            let vis := if fd.visibility == Visibility.publicVis && fd.isEntry then Visibility.deprecatedScript else fd.visibility
            sb := ⟨true, sb.buf.push vis.toUInt8⟩
          else
            sb := ⟨true, sb.buf.push fd.visibility.toUInt8⟩
            if fd.isEntry then
              flags := flags ||| FUNC_ENTRY_BIT
          if fd.isNative then
            flags := flags ||| FUNC_NATIVE_BIT
          sb := ⟨true, sb.buf.push flags.toUInt8⟩
          sb := serUlebMax sb fd.acquires.size.toUInt64 ACQUIRES_COUNT_MAX
          if !sb.ok then return .err
          for ai in [0:fd.acquires.size] do
            sb := ⟨true, pushUleb sb.buf fd.acquires[ai]!.toUInt64⟩
          match fd.code with
          | none => ()
          | some cu =>
            sb := ⟨true, pushUleb sb.buf cu.locals.toUInt64⟩
            sb := serUlebMax sb cu.code.size.toUInt64 BYTECODE_COUNT_MAX
            if !sb.ok then return .err
            for ci in [0:cu.code.size] do
              sb := serInstr sb m version cu.code[ci]!
              if !sb.ok then return .err
            if version < VERSION_7 then
              if cu.jumpTables.size != 0 then return .err
            else
              sb := serUlebMax sb (cu.jumpTables.size % 256).toUInt64 JUMP_TABLE_INDEX_MAX
              if !sb.ok then return .err
              for jti in [0:cu.jumpTables.size] do
                let jt := cu.jumpTables[jti]!
                sb := ⟨true, pushUleb sb.buf jt.headEnum.toUInt64⟩
                sb := serUlebMax sb jt.offsets.size.toUInt64 VARIANT_COUNT_MAX
                if !sb.ok then return .err
                sb := ⟨true, sb.buf.push 0x01⟩
                for oi in [0:jt.offsets.size] do
                  sb := serUlebMax sb jt.offsets[oi]!.toUInt64 BYTECODE_INDEX_MAX
                  if !sb.ok then return .err
    else if k == TableType.FIELD_HANDLE then
      if m.fieldHandles.size > 0 then
        wrote := true
        for i in [0:m.fieldHandles.size] do
          let h := m.fieldHandles[i]!
          sb := ⟨true, pushUleb sb.buf h.owner.toUInt64⟩
          sb := serUlebMax sb h.field.toUInt64 FIELD_OFFSET_MAX
          if !sb.ok then return .err
    else if k == TableType.FIELD_INST then
      if m.fieldInstantiations.size > 0 then
        wrote := true
        for i in [0:m.fieldInstantiations.size] do
          let x := m.fieldInstantiations[i]!
          sb := ⟨true, pushUleb (pushUleb sb.buf x.handle.toUInt64) x.typeParameters.toUInt64⟩
    else if k == TableType.FRIEND_DECLS then
      if m.friendDecls.size > 0 then
        wrote := true
        for i in [0:m.friendDecls.size] do
          let h := m.friendDecls[i]!
          sb := ⟨true, pushUleb (pushUleb sb.buf h.address.toUInt64) h.name.toUInt64⟩
    else if k == TableType.ENUM_DEFS then
      if m.enumDefs.size > 0 then
        if version < VERSION_7 then return .err
        wrote := true
        for i in [0:m.enumDefs.size] do
          let ed := m.enumDefs[i]!
          sb := ⟨true, (pushUleb sb.buf ed.enumHandle.toUInt64).push 0x02⟩
          sb := serUlebMax sb ed.variants.size.toUInt64 VARIANT_COUNT_MAX
          if !sb.ok then return .err
          for vi in [0:ed.variants.size] do
            let v := ed.variants[vi]!
            sb := ⟨true, pushUleb sb.buf v.variantName.toUInt64⟩
            sb := serFieldDefs sb v.fields
            if !sb.ok then return .err
    else if k == TableType.ENUM_DEF_INST then
      if m.enumDefInstantiations.size > 0 then
        if version < VERSION_7 then return .err
        wrote := true
        for i in [0:m.enumDefInstantiations.size] do
          let x := m.enumDefInstantiations[i]!
          sb := ⟨true, pushUleb (pushUleb sb.buf x.def_.toUInt64) x.typeParameters.toUInt64⟩
    else if k == TableType.VARIANT_HANDLES then
      if m.variantHandles.size > 0 then
        if version < VERSION_7 then return .err
        wrote := true
        for i in [0:m.variantHandles.size] do
          let h := m.variantHandles[i]!
          sb := ⟨true, pushUleb sb.buf h.enumDef.toUInt64⟩
          sb := serUlebMax sb h.variant.toUInt64 VARIANT_TAG_MAX_VALUE
          if !sb.ok then return .err
    else if k == TableType.VARIANT_INST_HANDLES then
      if m.variantInstantiationHandles.size > 0 then
        if version < VERSION_7 then return .err
        wrote := true
        for i in [0:m.variantInstantiationHandles.size] do
          let h := m.variantInstantiationHandles[i]!
          sb := ⟨true, pushUleb sb.buf h.enumDef.toUInt64⟩
          sb := serUlebMax sb h.variant.toUInt64 VARIANT_TAG_MAX_VALUE
          if !sb.ok then return .err
    if wrote then
      entries := entries.push ⟨k, start, sb.buf.size - start⟩

  if sb.buf.size.toUInt64 > 0xffffffff then
    return .err

  let mut out := ByteArray.emptyWithCapacity (sb.buf.size + 64)
  if m.publishable then
    out := (((out.push 0xA1).push 0x1C).push 0xEB).push 0x0B
  else
    out := (((out.push 0xDE).push 0xAD).push 0xC0).push 0xDE
  out := pushLe32 out (encodeVersion version).toUInt64
  if entries.size.toUInt64 > TABLE_COUNT_MAX then
    return .err
  out := pushUleb out entries.size.toUInt64
  for i in [0:entries.size] do
    let e := entries[i]!
    if e.count != 0 then
      if e.offset.toUInt64 > TABLE_OFFSET_MAX || e.count.toUInt64 > TABLE_SIZE_MAX then
        return .err
      out := out.push e.kind.toUInt8
      out := pushUleb out e.offset.toUInt64
      out := pushUleb out e.count.toUInt64
  out := pushBytes out sb.buf
  out := pushUleb out m.selfModuleHandleIdx.toUInt64
  return .ok out

end Format
end Move
