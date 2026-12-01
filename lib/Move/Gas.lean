import Fast
import Move.Format
import Sui.Protocol

/-!
# Move VM Gas Meter (`SuiGasMeter` / `GasStatus`)

Exact port of `zui/src/move/vm/gas.zig` (`sui-adapter-latest` `gas_meter.rs` over
`sui-types::gas_model::tables::GasStatus`) for gas model versions 1–15+.
-/

namespace Move
namespace Gas

-- Additional Move/Sui VM status codes beyond `Move.Format.StatusCode`
namespace Status
def LINKER_ERROR : Nat := 1081
def DUPLICATE_MODULE_NAME : Nat := 1095
def NUMBER_OF_ARGUMENTS_MISMATCH : Nat := 1098
def FAILED_TO_DESERIALIZE_ARGUMENT : Nat := 1100
def TOO_MANY_TYPE_NODES : Nat := 1116
def MISMATCHED_MODULE_IDS_IN_PACKAGE : Nat := 1137
def VERIFIER_INVARIANT_VIOLATION : Nat := 2016
def UNEXPECTED_VERIFIER_ERROR : Nat := 2017
def UNEXPECTED_DESERIALIZATION_ERROR : Nat := 2018
def ARITHMETIC_OVERFLOW : Nat := 2023
def VM_MAX_TYPE_DEPTH_REACHED : Nat := 4024
def VM_MAX_VALUE_DEPTH_REACHED : Nat := 4025
def VM_MAX_TYPE_NODES_REACHED : Nat := 4029
end Status

def REFERENCE_SIZE : UInt64 := 8
def STRUCT_SIZE : UInt64 := 2
def VEC_SIZE : UInt64 := 8
def PRIM_TYPE_SIZE : UInt64 := 1
def INTERNAL_UNIT_MULTIPLIER : UInt64 := 1000
def MAX_U64 : UInt64 := 0xffffffffffffffff

/-- `SizeConfig` for `ValueView::abstract_memory_size`. -/
structure SizeCfg where
  traverseReferences : Bool
  includeVectorSize : Bool
  fineGrained : Bool
  deriving Inhabited

/-- `size_config_for_gas_model_version`. -/
def sizeConfig (gm : UInt64) (traverse : Bool) : SizeCfg :=
  let fine := gm > 10
  if Sui.Protocol.useLegacyAbstractSize gm then
    ⟨false, false, false⟩
  else if traverse then
    ⟨gm > 9, true, fine⟩
  else
    ⟨false, true, fine⟩

@[inline] def u64AddSat (a b : UInt64) : UInt64 :=
  let s := a + b
  if s < a then MAX_U64 else s

@[inline] def u64SubSat (a b : UInt64) : UInt64 :=
  if a < b then 0 else a - b

@[inline] def u64MulSat (a b : UInt64) : UInt64 :=
  if Fast.mulHi a b != 0 then MAX_U64 else a * b

structure GasMeter where
  gasModelVersion : UInt64
  table : Sui.Protocol.CostTable
  gasLeft : UInt64
  gasPrice : UInt64
  initialBudget : UInt64
  chargeEnabled : Bool
  stackHeightHwm : UInt64
  stackHeightCurrent : UInt64
  stackHeightNextTierStart : Option UInt64
  stackHeightCurrentTierMult : UInt64
  stackSizeHwm : UInt64
  stackSizeCurrent : UInt64
  stackSizeNextTierStart : Option UInt64
  stackSizeCurrentTierMult : UInt64
  instructionsExecuted : UInt64
  instructionsNextTierStart : Option UInt64
  instructionsCurrentTierMult : UInt64
  numNativeCalls : UInt64
  err : Nat
  plain : SizeCfg
  traversal : SizeCfg
  deriving Inhabited

@[inline] def GasMeter.ok (m : GasMeter) : Bool :=
  m.err == Move.Format.StatusCode.EXECUTED

/-- `GasStatus::new(cost_table_for_version(gm), budget, gas_price, gm)`. -/
def GasMeter.init (gasModelVersion budget gasPrice : UInt64) : GasMeter :=
  let table := Sui.Protocol.costTableForVersion gasModelVersion
  let gp := if gasPrice == 0 then 1 else gasPrice
  let gasLeft := (budget / gp) * INTERNAL_UNIT_MULTIPLIER
  let h := table.stackHeightTier 0
  let s := table.stackSizeTier 0
  let i := table.instructionTier 0
  ⟨gasModelVersion, table, gasLeft, gp, gasLeft, true,
   0, 0, h.next, h.mult,
   0, 0, s.next, s.mult,
   0, i.next, i.mult,
   0, Move.Format.StatusCode.EXECUTED,
   sizeConfig gasModelVersion false, sizeConfig gasModelVersion true⟩

/-- `GasStatus::new_unmetered()`. -/
def GasMeter.unmetered : GasMeter :=
  ⟨11, Sui.Protocol.zeroCostSchedule, 0, 1, 0, false,
   0, 0, none, 0,
   0, 0, none, 0,
   0, none, 0,
   0, Move.Format.StatusCode.EXECUTED,
   sizeConfig 11 false, sizeConfig 11 true⟩

@[inline] def GasMeter.fail (m : GasMeter) (status : Nat) : GasMeter :=
  { m with err := status }

def GasMeter.pushStack (m : GasMeter) (pushes : UInt64) : GasMeter :=
  let nh := m.stackHeightCurrent + pushes
  if nh < m.stackHeightCurrent then
    m.fail Status.ARITHMETIC_OVERFLOW
  else
    let hwm := if nh > m.stackHeightHwm then nh else m.stackHeightHwm
    match m.stackHeightNextTierStart with
    | some nxt =>
      if nh > nxt then
        let t := m.table.stackHeightTier nh
        { m with
          stackHeightCurrent := nh,
          stackHeightHwm := hwm,
          stackHeightCurrentTierMult := t.mult,
          stackHeightNextTierStart := t.next }
      else
        { m with stackHeightCurrent := nh, stackHeightHwm := hwm }
    | none =>
      { m with stackHeightCurrent := nh, stackHeightHwm := hwm }

@[inline] def GasMeter.popStack (m : GasMeter) (pops : UInt64) : GasMeter :=
  { m with stackHeightCurrent := u64SubSat m.stackHeightCurrent pops }

def GasMeter.increaseInstructionCount (m : GasMeter) (amount : UInt64) : GasMeter :=
  let ni := m.instructionsExecuted + amount
  if ni < m.instructionsExecuted then
    m.fail Move.Format.StatusCode.PC_OVERFLOW
  else
    match m.instructionsNextTierStart with
    | some nxt =>
      if ni > nxt then
        let t := m.table.instructionTier ni
        { m with
          instructionsExecuted := ni,
          instructionsCurrentTierMult := t.mult,
          instructionsNextTierStart := t.next }
      else
        { m with instructionsExecuted := ni }
    | none =>
      { m with instructionsExecuted := ni }

def GasMeter.increaseStackSize (m : GasMeter) (amount : UInt64) : GasMeter :=
  let ns := m.stackSizeCurrent + amount
  if ns < m.stackSizeCurrent then
    m.fail Status.ARITHMETIC_OVERFLOW
  else
    let hwm := if ns > m.stackSizeHwm then ns else m.stackSizeHwm
    match m.stackSizeNextTierStart with
    | some nxt =>
      if ns > nxt then
        let t := m.table.stackSizeTier ns
        { m with
          stackSizeCurrent := ns,
          stackSizeHwm := hwm,
          stackSizeCurrentTierMult := t.mult,
          stackSizeNextTierStart := t.next }
      else
        { m with stackSizeCurrent := ns, stackSizeHwm := hwm }
    | none =>
      { m with stackSizeCurrent := ns, stackSizeHwm := hwm }

/-- `GasStatus::deduct_gas`. -/
def GasMeter.deductGas (m : GasMeter) (amount : UInt64) : GasMeter :=
  if !m.chargeEnabled then m
  else if m.gasLeft >= amount then
    { m with gasLeft := m.gasLeft - amount }
  else
    { m with gasLeft := 0, err := Move.Format.StatusCode.OUT_OF_GAS }

/-- `GasStatus::charge(num_instructions, pushes, pops, incr_size, _decr_size)`. -/
def GasMeter.charge (m : GasMeter) (numInstructions pushes pops incrSize : UInt64) : GasMeter := Id.run do
  -- 1. pushStack
  let nh := m.stackHeightCurrent + pushes
  if nh < m.stackHeightCurrent then
    return { m with err := Status.ARITHMETIC_OVERFLOW }
  let hHwm := if nh > m.stackHeightHwm then nh else m.stackHeightHwm
  let mut hMult := m.stackHeightCurrentTierMult
  let mut hNext := m.stackHeightNextTierStart
  match hNext with
  | some nxt =>
    if nh > nxt then
      let t := m.table.stackHeightTier nh
      hMult := t.mult
      hNext := t.next
  | none => ()

  -- 2. increaseInstructionCount
  let ni := m.instructionsExecuted + numInstructions
  if ni < m.instructionsExecuted then
    return { m with
      stackHeightCurrent := nh, stackHeightHwm := hHwm,
      stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
      err := Move.Format.StatusCode.PC_OVERFLOW }
  let mut iMult := m.instructionsCurrentTierMult
  let mut iNext := m.instructionsNextTierStart
  match iNext with
  | some nxt =>
    if ni > nxt then
      let t := m.table.instructionTier ni
      iMult := t.mult
      iNext := t.next
  | none => ()

  -- 3. increaseStackSize
  let ns := m.stackSizeCurrent + incrSize
  if ns < m.stackSizeCurrent then
    return { m with
      stackHeightCurrent := nh, stackHeightHwm := hHwm,
      stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
      instructionsExecuted := ni, instructionsCurrentTierMult := iMult, instructionsNextTierStart := iNext,
      err := Status.ARITHMETIC_OVERFLOW }
  let sHwm := if ns > m.stackSizeHwm then ns else m.stackSizeHwm
  let mut sMult := m.stackSizeCurrentTierMult
  let mut sNext := m.stackSizeNextTierStart
  match sNext with
  | some nxt =>
    if ns > nxt then
      let t := m.table.stackSizeTier ns
      sMult := t.mult
      sNext := t.next
  | none => ()

  -- 4. Checked tier multiplications and additions
  if Fast.mulHi iMult numInstructions != 0 || Fast.mulHi sMult incrSize != 0 || Fast.mulHi hMult pushes != 0 then
    return { m with
      stackHeightCurrent := nh, stackHeightHwm := hHwm,
      stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
      instructionsExecuted := ni, instructionsCurrentTierMult := iMult, instructionsNextTierStart := iNext,
      stackSizeCurrent := ns, stackSizeHwm := sHwm,
      stackSizeCurrentTierMult := sMult, stackSizeNextTierStart := sNext,
      err := Status.ARITHMETIC_OVERFLOW }

  let p1 := iMult * numInstructions
  let p2 := sMult * incrSize
  let p3 := hMult * pushes
  let s1 := p1 + p2
  let amount := s1 + p3
  if s1 < p1 || amount < s1 then
    return { m with
      stackHeightCurrent := nh, stackHeightHwm := hHwm,
      stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
      instructionsExecuted := ni, instructionsCurrentTierMult := iMult, instructionsNextTierStart := iNext,
      stackSizeCurrent := ns, stackSizeHwm := sHwm,
      stackSizeCurrentTierMult := sMult, stackSizeNextTierStart := sNext,
      err := Status.ARITHMETIC_OVERFLOW }

  -- 5. deductGas (on OOG, pops are NOT applied)
  let mut gl := m.gasLeft
  if m.chargeEnabled then
    if gl >= amount then
      gl := gl - amount
    else
      return { m with
        gasLeft := 0,
        stackHeightCurrent := nh, stackHeightHwm := hHwm,
        stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
        instructionsExecuted := ni, instructionsCurrentTierMult := iMult, instructionsNextTierStart := iNext,
        stackSizeCurrent := ns, stackSizeHwm := sHwm,
        stackSizeCurrentTierMult := sMult, stackSizeNextTierStart := sNext,
        err := Move.Format.StatusCode.OUT_OF_GAS }

  -- 6. popStack
  let finalH := u64SubSat nh pops
  return { m with
    gasLeft := gl,
    stackHeightCurrent := finalH, stackHeightHwm := hHwm,
    stackHeightCurrentTierMult := hMult, stackHeightNextTierStart := hNext,
    instructionsExecuted := ni, instructionsCurrentTierMult := iMult, instructionsNextTierStart := iNext,
    stackSizeCurrent := ns, stackSizeHwm := sHwm,
    stackSizeCurrentTierMult := sMult, stackSizeNextTierStart := sNext }

/-- `GasStatus::gas_used_pre_gas_price`. -/
def GasMeter.gasUsedPreGasPrice (m : GasMeter) : UInt64 :=
  let used := if m.initialBudget >= m.gasLeft then m.initialBudget - m.gasLeft else m.initialBudget
  used / INTERNAL_UNIT_MULTIPLIER

/-- `GasMeter::remaining_gas` of `SuiGasMeter`. -/
def GasMeter.remainingGas (m : GasMeter) : UInt64 :=
  if !m.chargeEnabled then MAX_U64 else m.gasLeft

/-- `GasStatus::charge_bytes`. -/
def GasMeter.chargeBytes (m : GasMeter) (size costPerByte : UInt64) : GasMeter :=
  if Sui.Protocol.chargeInputAsMemory m.gasModelVersion then
    let m1 := m.increaseStackSize size
    if !m1.ok then m1
    else m1.deductGas (u64MulSat (u64MulSat m1.stackSizeCurrentTierMult size) costPerByte)
  else
    m.deductGas (u64MulSat size costPerByte)

-- ============================================================================
-- SuiGasMeter instruction hooks
-- ============================================================================

/-- Charge a simple instruction given `(pops, pushes, incr)`. -/
@[inline] def GasMeter.chargeSimpleInstrS (m : GasMeter) (pops pushes incr : UInt64) : GasMeter :=
  m.charge 1 pushes pops incr

/-- Charge a simple instruction by `Move.Format.Opcode`. -/
def GasMeter.chargeSimpleInstr (m : GasMeter) (op : Move.Format.Opcode) : GasMeter :=
  if op == Move.Format.Opcode.nop || op == Move.Format.Opcode.ret || op == Move.Format.Opcode.branch then
    m.charge 1 0 0 0
  else if op == Move.Format.Opcode.brTrue || op == Move.Format.Opcode.brFalse || op == Move.Format.Opcode.abort then
    m.charge 1 0 1 0
  else if op == Move.Format.Opcode.ldU8 || op == Move.Format.Opcode.ldU16 ||
          op == Move.Format.Opcode.ldU32 || op == Move.Format.Opcode.ldU64 ||
          op == Move.Format.Opcode.ldU128 || op == Move.Format.Opcode.ldU256 ||
          op == Move.Format.Opcode.ldTrue || op == Move.Format.Opcode.ldFalse then
    m.charge 1 1 0 PRIM_TYPE_SIZE
  else if op == Move.Format.Opcode.immBorrowLoc || op == Move.Format.Opcode.mutBorrowLoc then
    m.charge 1 1 0 REFERENCE_SIZE
  else if op == Move.Format.Opcode.freezeRef ||
          op == Move.Format.Opcode.immBorrowField || op == Move.Format.Opcode.mutBorrowField ||
          op == Move.Format.Opcode.immBorrowFieldGeneric || op == Move.Format.Opcode.mutBorrowFieldGeneric then
    m.charge 1 1 1 REFERENCE_SIZE
  else if op == Move.Format.Opcode.castU8 || op == Move.Format.Opcode.castU16 ||
          op == Move.Format.Opcode.castU32 || op == Move.Format.Opcode.castU64 ||
          op == Move.Format.Opcode.castU128 || op == Move.Format.Opcode.castU256 ||
          op == Move.Format.Opcode.not then
    m.charge 1 1 1 PRIM_TYPE_SIZE
  else
    -- Binary arithmetic, bitwise, shift, logic, comparison: pops=2, pushes=1, incr=1
    m.charge 1 1 2 PRIM_TYPE_SIZE

@[inline] def GasMeter.chargePop (m : GasMeter) : GasMeter :=
  m.charge 1 0 1 0

@[inline] def GasMeter.chargeLdConst (m : GasMeter) (sz : UInt64) : GasMeter :=
  m.charge 1 1 0 sz

@[inline] def GasMeter.chargeCopyLoc (m : GasMeter) (sz : UInt64) : GasMeter :=
  m.charge 1 1 0 sz

@[inline] def GasMeter.moveLocNeedsSize (m : GasMeter) : Bool :=
  m.gasModelVersion <= 10

@[inline] def GasMeter.chargeMoveLoc (m : GasMeter) (sz : UInt64) : GasMeter :=
  m.charge 1 1 0 (if m.gasModelVersion > 10 then REFERENCE_SIZE else sz)

@[inline] def GasMeter.chargeStLoc (m : GasMeter) : GasMeter :=
  m.charge 1 0 1 0

@[inline] def GasMeter.chargeCall (m : GasMeter) (nArgs : UInt64) : GasMeter :=
  m.charge 1 0 nArgs 0

@[inline] def GasMeter.chargeCallGeneric (m : GasMeter) (nArgs : UInt64) : GasMeter :=
  m.charge 1 0 nArgs 0

@[inline] def GasMeter.chargePack (m : GasMeter) (nFields : UInt64) : GasMeter :=
  m.charge 1 1 nFields STRUCT_SIZE

@[inline] def GasMeter.chargeUnpack (m : GasMeter) (nFields : UInt64) : GasMeter :=
  m.charge 1 nFields 1 0

@[inline] def GasMeter.chargePackVariant (m : GasMeter) (nFields : UInt64) : GasMeter :=
  m.charge 1 1 nFields STRUCT_SIZE

@[inline] def GasMeter.chargeUnpackVariant (m : GasMeter) (nFields : UInt64) : GasMeter :=
  m.charge 1 nFields 1 0

@[inline] def GasMeter.chargeVariantSwitch (m : GasMeter) : GasMeter :=
  m.charge 1 0 1 0

@[inline] def GasMeter.chargeReadRef (m : GasMeter) (sizePlain sizeTraversal : UInt64) : GasMeter :=
  m.charge 1 1 1 (if m.gasModelVersion > 10 then sizeTraversal else sizePlain)

@[inline] def GasMeter.chargeWriteRef (m : GasMeter) (newSize : UInt64) : GasMeter :=
  m.charge 1 (if m.gasModelVersion > 10 then 0 else 1) 2 newSize

@[inline] def GasMeter.chargeEq (m : GasMeter) (lhs rhs : UInt64) : GasMeter :=
  let red := u64AddSat lhs rhs
  m.charge 1 1 2 (u64AddSat PRIM_TYPE_SIZE red)

@[inline] def GasMeter.chargeNeq (m : GasMeter) (lhs rhs : UInt64) : GasMeter :=
  let red := u64AddSat lhs rhs
  let incr := if m.gasModelVersion > 9 then u64AddSat PRIM_TYPE_SIZE red else PRIM_TYPE_SIZE
  m.charge 1 1 2 incr

@[inline] def GasMeter.chargeVecPack (m : GasMeter) (n : UInt64) : GasMeter :=
  m.charge 1 1 n VEC_SIZE

@[inline] def GasMeter.chargeVecLen (m : GasMeter) : GasMeter :=
  m.charge 1 1 1 PRIM_TYPE_SIZE

@[inline] def GasMeter.chargeVecImmBorrow (m : GasMeter) : GasMeter :=
  m.charge 1 1 2 REFERENCE_SIZE

@[inline] def GasMeter.chargeVecMutBorrow (m : GasMeter) : GasMeter :=
  m.charge 1 1 2 REFERENCE_SIZE

@[inline] def GasMeter.chargeVecPushBack (m : GasMeter) : GasMeter :=
  m.charge 1 0 2 0

@[inline] def GasMeter.chargeVecPopBack (m : GasMeter) : GasMeter :=
  m.charge 1 1 1 0

@[inline] def GasMeter.chargeVecUnpack (m : GasMeter) (expect : UInt64) : GasMeter :=
  m.charge 1 expect 1 0

@[inline] def GasMeter.chargeVecSwap (m : GasMeter) : GasMeter :=
  if m.gasModelVersion > 10 then m.charge 1 0 3 0 else m.charge 1 1 1 0

/-- `charge_native_function_before_execution`. -/
def GasMeter.chargeNativeFunctionBeforeExecution (m : GasMeter) (nArgs : UInt64) : GasMeter :=
  if Sui.Protocol.legacyChargeNativePopsArgs m.gasModelVersion then
    m.charge 1 0 nArgs 0
  else
    m.charge 1 0 0 0

/-- `charge_native_function(amount, ret_vals)`. Pass `retCount = 0, retSize = 0` on abort. -/
def GasMeter.chargeNativeFunction (m : GasMeter) (amount retCount retSize : UInt64) : GasMeter :=
  let nCalls := u64AddSat m.numNativeCalls 1
  let m0 := { m with numNativeCalls := nCalls }
  if Sui.Protocol.nativeFunctionThresholdExceeded m0.gasModelVersion nCalls then
    m0.charge amount retCount 0 retSize
  else
    let m1 := m0.charge 0 retCount 0 retSize
    if !m1.ok then m1 else m1.deductGas amount

end Gas
end Move
