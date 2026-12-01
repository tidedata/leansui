import Move.Format

/-!
# Sui Protocol Configuration (Mainnet v1–v144) & Gas Schedule

Exact mirror of `sui-protocol-config` (Mainnet versions `1..144`) and `sui-types::gas_model`
(Sui 1.83.1–1.85.1), modeled on `zui/src/protocol/{gas,derived,gen_data,root}.zig`.

Includes:
* Move binary format config (`binaryConfig`) for `Move.Format.deserialize`
* Move bytecode verifier config (`verifierConfig`)
* Gas cost tables (`zero`, `unit`, `v1..v5`), tier lookups, `costTableForVersion`, all 9
  gas-model predicates, computation buckets, and `halfDigitsRounding`
* Transaction/storage/translation gas parameters (`GasConfig`) and all 217 native gas costs
  (`nativeCost`) across Mainnet `v = 1..144`
* Execution/PTB/Move/object-runtime limits (`ExecLimits`), core execution feature flags
  (`ExecFeatures`), all 194 boolean feature flags (`lookupFeature`), and derived getters.
-/

namespace Sui
namespace Protocol

def minProtocolVersion : Nat := 1
def maxProtocolVersion : Nat := 144

-- ============================================================================
-- Gas schedule tables, predicates, buckets, and rounding (gas_model)
-- ============================================================================

structure Tier where
  start : UInt64
  mult : UInt64
  deriving Inhabited

structure TierLookup where
  mult : UInt64
  next : Option UInt64
  deriving Inhabited

structure CostTable where
  instructionTiers : Array Tier
  stackHeightTiers : Array Tier
  stackSizeTiers : Array Tier
  deriving Inhabited

def tierDefault : UInt64 := 1

/-- Rust `CostTable::get_current_and_future_tier`: largest tier start <= current, else 1;
next is the smallest start > current, if any. -/
def tierAt (tiers : Array Tier) (current : UInt64) : TierLookup := Id.run do
  let mut mult : UInt64 := tierDefault
  let mut nxt : Option UInt64 := none
  for i in [0:tiers.size] do
    let tr := tiers[i]!
    if tr.start <= current then
      mult := tr.mult
    else
      nxt := some tr.start
      break
  return ⟨mult, nxt⟩

def CostTable.instructionTier (t : CostTable) (instrCount : UInt64) : TierLookup :=
  tierAt t.instructionTiers instrCount

def CostTable.stackHeightTier (t : CostTable) (h : UInt64) : TierLookup :=
  tierAt t.stackHeightTiers h

def CostTable.stackSizeTier (t : CostTable) (s : UInt64) : TierLookup :=
  tierAt t.stackSizeTiers s

def zeroCostSchedule : CostTable :=
  ⟨#[⟨0, 0⟩], #[⟨0, 0⟩], #[⟨0, 0⟩]⟩

def unitCostSchedule : CostTable :=
  ⟨#[⟨0, 1⟩], #[⟨0, 1⟩], #[⟨0, 1⟩]⟩

def initialCostScheduleV1 : CostTable :=
  ⟨#[⟨0, 1⟩, ⟨3000, 2⟩, ⟨6000, 3⟩, ⟨8000, 5⟩, ⟨9000, 9⟩, ⟨9500, 16⟩, ⟨10000, 29⟩, ⟨10500, 50⟩],
   #[⟨0, 1⟩, ⟨400, 2⟩, ⟨800, 3⟩, ⟨1200, 5⟩, ⟨1500, 9⟩, ⟨1800, 16⟩, ⟨2000, 29⟩, ⟨2200, 50⟩],
   #[⟨0, 1⟩, ⟨2000, 2⟩, ⟨5000, 3⟩, ⟨8000, 5⟩, ⟨10000, 9⟩, ⟨11000, 16⟩, ⟨11500, 50⟩]⟩

def initialCostScheduleV2 : CostTable :=
  ⟨#[⟨0, 1⟩, ⟨3000, 2⟩, ⟨6000, 3⟩, ⟨8000, 5⟩, ⟨9000, 9⟩, ⟨9500, 16⟩, ⟨10000, 29⟩, ⟨10500, 50⟩, ⟨12000, 150⟩, ⟨15000, 250⟩],
   #[⟨0, 1⟩, ⟨400, 2⟩, ⟨800, 3⟩, ⟨1200, 5⟩, ⟨1500, 9⟩, ⟨1800, 16⟩, ⟨2000, 29⟩, ⟨2200, 50⟩, ⟨3000, 150⟩, ⟨5000, 250⟩],
   #[⟨0, 1⟩, ⟨2000, 2⟩, ⟨5000, 3⟩, ⟨8000, 5⟩, ⟨10000, 9⟩, ⟨11000, 16⟩, ⟨11500, 50⟩, ⟨15000, 150⟩, ⟨20000, 250⟩]⟩

def initialCostScheduleV3 : CostTable :=
  ⟨#[⟨0, 1⟩, ⟨3000, 2⟩, ⟨6000, 3⟩, ⟨8000, 5⟩, ⟨9000, 9⟩, ⟨9500, 16⟩, ⟨10000, 29⟩, ⟨10500, 50⟩, ⟨15000, 100⟩],
   #[⟨0, 1⟩, ⟨400, 2⟩, ⟨800, 3⟩, ⟨1200, 5⟩, ⟨1500, 9⟩, ⟨1800, 16⟩, ⟨2000, 29⟩, ⟨2200, 50⟩, ⟨5000, 100⟩],
   #[⟨0, 1⟩, ⟨2000, 2⟩, ⟨5000, 3⟩, ⟨8000, 5⟩, ⟨10000, 9⟩, ⟨11000, 16⟩, ⟨11500, 50⟩, ⟨20000, 100⟩]⟩

def initialCostScheduleV4 : CostTable :=
  ⟨#[⟨0, 1⟩, ⟨20000, 2⟩, ⟨50000, 10⟩, ⟨100000, 50⟩, ⟨200000, 100⟩],
   #[⟨0, 1⟩, ⟨1000, 2⟩, ⟨10000, 10⟩],
   #[⟨0, 1⟩, ⟨100000, 2⟩, ⟨500000, 5⟩, ⟨1000000, 100⟩]⟩

def initialCostScheduleV5 : CostTable :=
  ⟨#[⟨0, 1⟩, ⟨20000, 2⟩, ⟨50000, 10⟩, ⟨100000, 50⟩, ⟨200000, 100⟩, ⟨10000000, 1000⟩],
   #[⟨0, 1⟩, ⟨1000, 2⟩, ⟨10000, 10⟩],
   #[⟨0, 1⟩, ⟨100000, 2⟩, ⟨500000, 5⟩, ⟨1000000, 100⟩, ⟨100000000, 1000⟩]⟩

/-- Rust `gas_predicates::cost_table_for_version`. -/
def costTableForVersion (gasModel : UInt64) : CostTable :=
  if gasModel <= 3 then initialCostScheduleV1
  else if gasModel == 4 then initialCostScheduleV2
  else if gasModel == 5 then initialCostScheduleV3
  else if gasModel <= 7 then initialCostScheduleV4
  else initialCostScheduleV5

-- Gas model version predicates (`gas_predicates.rs`)
def dontChargeBudgetOnStorageOog (gm : UInt64) : Bool := gm >= 4
def checkForGasPriceTooHigh (gm : UInt64) : Bool := gm >= 4
def chargeInputAsMemory (gm : UInt64) : Bool := gm == 4
def useLegacyAbstractSize (gm : UInt64) : Bool := gm <= 7
def chargeUpgrades (gm : UInt64) : Bool := gm >= 7
def legacyChargeNativePopsArgs (gm : UInt64) : Bool := gm <= 13
def refreshGasPaymentLocation (gm : UInt64) : Bool := gm >= 13
def bumpOnlyEnabled (gm : UInt64) : Bool := gm >= 15
def v2NativeFunctionCallThreshold : UInt64 := 700
def nativeFunctionThresholdExceeded (gm numNativeCalls : UInt64) : Bool :=
  gm > 8 && numNativeCalls > v2NativeFunctionCallThreshold

structure ComputationBucket where
  min : UInt64
  max : UInt64
  cost : UInt64
  deriving Inhabited

/-- Rust `gas_v2::computation_bucket(max_bucket_cost)`. -/
def computationBucket (maxBucketCost : UInt64) : Array ComputationBucket :=
  #[⟨0, 1000, 1000⟩, ⟨1000, 5000, 5000⟩, ⟨5000, 10000, 10000⟩, ⟨10000, 20000, 20000⟩,
    ⟨20000, 50000, 50000⟩, ⟨50000, 200000, 200000⟩, ⟨200000, 1000000, 1000000⟩,
    ⟨1000000, maxBucketCost, maxBucketCost⟩]

/-- Rust `gas_v2::get_bucket_cost`. -/
def bucketCost (table : Array ComputationBucket) (computationCost : UInt64) : UInt64 := Id.run do
  for i in [0:table.size] do
    if table[i]!.max >= computationCost then
      return table[i]!.cost
  if table.size == 0 then return 5000000
  return table[table.size - 1]!.cost

/-- Rust `gas_common::half_digits_rounding`. -/
def halfDigitsRounding (n : UInt64) : UInt64 := Id.run do
  if n < 1000 then
    return 1000
  let mut digits : Nat := 0
  let mut t := n
  while t >= 10 do
    t := t / 10
    digits := digits + 1
  let drop := digits / 2
  let mut base : UInt64 := 1
  for _ in [0:drop] do
    base := base * 10
  let rem : UInt64 := if n % base != 0 then 1 else 0
  let dc := n / base + rem
  let maxU64 : UInt64 := 0xffffffffffffffff
  if dc > maxU64 / base then
    return maxU64
  return dc * base

inductive LimitThresholdCrossed where
  | none
  | soft (val : UInt64) (limit : UInt64)
  | hard (val : UInt64) (limit : UInt64)
  deriving Inhabited

/-- Rust `check_limit_in_range(x, soft_limit, hard_limit)`. -/
def checkLimitInRange (x softLimit hardLimit : UInt64) : LimitThresholdCrossed :=
  if x >= hardLimit then .hard x hardLimit
  else if x < softLimit then .none
  else .soft x softLimit

-- ============================================================================
-- Move BinaryConfig (Mainnet v1..142)
-- ============================================================================

/-- `ProtocolConfig::binary_config(override_deprecate_global_storage_ops)` for Mainnet `v`. -/
def binaryConfig (v : Nat) (overrideDeprecateGlobal : Option Bool) : Move.Format.BinaryConfig :=
  let maxV : Nat := if v >= 55 then 7 else 6
  let minV : Nat := if v >= 45 then 6 else 1
  let noExt : Bool := v >= 9
  let defaultDep : Bool := v >= 102
  let dep : Bool := match overrideDeprecateGlobal with | some b => b | none => defaultDep
  let tpMax : UInt64 := if v >= 142 then 65535 else 65536
  let tc : Move.Format.TableConfig :=
    if v >= 128 then ⟨100, 300, 1500, 750, 1000, 4000, 10000, 100, 200, 100, 1000, 500, 250, 100, 200, 100, 1024, 1024⟩
    else if v >= 109 then ⟨100, 300, 1500, 750, 1000, 4000, 10000, 100, 200, 100, 1000, 500, 250, 100, 65535, 65535, 1024, 1024⟩
    else if v >= 38 then ⟨100, 300, 1500, 750, 1000, 4000, 10000, 100, 200, 100, 1000, 500, 250, 100, 65535, 65535, 65535, 65535⟩
    else ⟨65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535⟩
  ⟨maxV, minV, noExt, dep, tc, false, tpMax⟩

-- ============================================================================
-- Move VerifierConfig (Mainnet v1..142)
-- ============================================================================

structure VerifierConfig where
  maxLoopDepth : Option Nat
  maxFunctionParameters : Option Nat
  maxGenericInstantiationLength : Option Nat
  maxBasicBlocks : Option Nat
  maxValueStackSize : Nat
  maxTypeNodes : Option Nat
  maxPushSize : Option Nat
  maxDependencyDepth : Option Nat
  maxDataDefinitions : Option Nat
  maxFieldsInStruct : Option Nat
  maxFunctionDefinitions : Option Nat
  maxConstantVectorLen : Option UInt64
  maxBackEdgesPerFunction : Option Nat
  maxBackEdgesPerModule : Option Nat
  maxBasicBlocksInScript : Option Nat
  maxIdentifierLen : Option UInt64
  disallowSelfIdentifier : Bool
  allowReceivingObjectId : Bool
  rejectMutableRandomOnEntryFunctions : Bool
  bytecodeVersion : Nat
  maxVariantsInEnum : Option UInt64
  additionalBorrowChecks : Bool
  betterLoaderErrors : Bool
  privateGenericsVerifierV2 : Bool
  sanityCheckWithRegexReferenceSafety : Option UInt64
  deprecateGlobalStorageOps : Bool
  disableEntryPointSignatureCheck : Bool
  switchToRegexReferenceSafety : Bool
  frameworkTxContextMutRestrictions : Bool
  disallowJumpOrphans : Bool
  maxGenericInstantiationTypeNodesPerFunction : Option Nat
  maxGenericInstantiationTypeNodesPerModule : Option Nat
  includeFunctionSignaturesInInstantiationLimits : Bool
  disableIdLeakVerifier : Bool
  deriving Inhabited

structure SigningLimits where
  maxBackEdgesPerFunction : Nat
  maxBackEdgesPerModule : Nat
  sanityCheckWithRegexReferenceSafety : UInt64
  deriving Inhabited

def verifierConfig (v : Nat) (signing : Option SigningLimits) : VerifierConfig :=
  let isSigning : Bool := match signing with | some _ => true | none => false
  let bFn : Option Nat := match signing with | some s => some s.maxBackEdgesPerFunction | none => none
  let bMod : Option Nat := match signing with | some s => some s.maxBackEdgesPerModule | none => none
  let regexS : Option UInt64 := match signing with | some s => some s.sanityCheckWithRegexReferenceSafety | none => none
  let maxLoopDepth : Option Nat := some 5
  let maxFunctionParameters : Option Nat := some 128
  let maxGenericInstantiationLength : Option Nat := some 32
  let maxBasicBlocks : Option Nat := some 1024
  let maxTypeNodes : Option Nat := some 256
  let maxPushSize : Option Nat := some 10000
  let maxDependencyDepth : Option Nat := some 100
  let maxDataDefinitions : Option Nat := some 200
  let maxFieldsInStruct : Option Nat := some 32
  let maxFunctionDefinitions : Option Nat := some 1000
  let maxGenFn : Option Nat := if v >= 128 then some 10000 else none
  let maxGenMod : Option Nat := if v >= 128 then some 500000 else none
  let maxValueStackSize : Nat := 1024
  let maxConstantVectorLen : Option UInt64 := some (262144 : UInt64)
  let maxIdentifierLen : Option UInt64 := if v >= 9 then some (128 : UInt64) else none
  let maxVariantsInEnum : Option UInt64 := if v >= 86 then some (127 : UInt64) else none
  let bytecodeVersion : Nat := if v >= 55 then 7 else 6
  let disallowSelf : Bool := v >= 85
  let allowRecv : Bool := v >= 33
  let rejectMutRand : Bool := v >= 37
  let addBorrow : Bool := v >= 97
  let betterLoader : Bool := v >= 98
  let privGenV2 : Bool := v >= 100
  let depGlob : Bool := v >= 102
  let disEntrySig : Bool := v >= 108
  let fwTxCtxMut : Bool := v >= 131
  let disJumpOrph : Bool := v >= 120
  let incFnSig : Bool := v >= 133
  let disIdLeak : Bool := v >= 140
  ⟨maxLoopDepth, maxFunctionParameters, maxGenericInstantiationLength, maxBasicBlocks,
   maxValueStackSize, maxTypeNodes, maxPushSize, maxDependencyDepth, maxDataDefinitions,
   maxFieldsInStruct, maxFunctionDefinitions, maxConstantVectorLen, bFn, bMod, none,
   maxIdentifierLen, disallowSelf, allowRecv, rejectMutRand, bytecodeVersion, maxVariantsInEnum,
   isSigning || addBorrow, betterLoader, privGenV2, regexS, isSigning || depGlob, disEntrySig,
   false, fwTxCtxMut, disJumpOrph, maxGenFn, maxGenMod, incFnSig, disIdLeak⟩

-- ============================================================================
-- Gas & Storage Configuration (Mainnet v1..142)
-- ============================================================================

structure GasConfig where
  gasModelVersion : UInt64
  maxTxGas : UInt64
  maxGasPrice : UInt64
  maxGasComputationBucket : UInt64
  baseTxCostFixed : UInt64
  baseTxCostPerByte : UInt64
  packagePublishCostFixed : UInt64
  packagePublishCostPerByte : UInt64
  objAccessCostReadPerByte : UInt64
  objAccessCostMutatePerByte : UInt64
  objAccessCostDeletePerByte : UInt64
  objAccessCostVerifyPerByte : UInt64
  objDataCostRefundable : UInt64
  objMetadataCostNonRefundable : UInt64
  storageRebateRate : UInt64
  storageFundReinvestRate : UInt64
  rewardSlashingRate : UInt64
  storageGasPrice : UInt64
  maxGasPriceRgpFactorForAbortedTransactions : Option UInt64
  gasRoundingStep : Option UInt64
  objAccessCostReadPerPackageKb : Option UInt64
  accumulatorObjectStorageCost : Option UInt64
  translationPerCommandBaseCharge : Option UInt64
  translationPerInputBaseCharge : Option UInt64
  translationPureInputPerByteCharge : Option UInt64
  translationPerTypeNodeCharge : Option UInt64
  translationPerReferenceNodeCharge : Option UInt64
  translationPerLinkageEntryCharge : Option UInt64
  translationPerLiveReferenceCharge : Option UInt64
  txnBaseCostAsMultiplier : Bool
  correctGasPaymentLimitCheck : Bool
  nativeChargingV2 : Bool
  abstractSizeInObjectRuntime : Bool
  objectRuntimeChargeCacheLoadGas : Bool
  chargeLdConstAbstractSize : Bool
  gasRoundingHalveDigits : Bool
  enableAddressBalanceGasPayments : Bool
  enableGasless : Bool
  deriving Inhabited

def gasConfig (v : Nat) : GasConfig :=
  let gasModelVersion : UInt64 := if v >= 138 then 15 else if v >= 124 then 14 else if v >= 123 then 13 else if v >= 104 then 11 else if v >= 78 then 10 else if v >= 70 then 9 else if v >= 27 then 8 else if v >= 26 then 7 else if v >= 14 then 6 else if v >= 6 then 5 else if v >= 5 then 4 else if v >= 4 then 3 else if v >= 3 then 2 else 1
  let maxTxGas : UInt64 := if v >= 72 then 50000000000000 else if v >= 3 then 50000000000 else 10000000000
  let maxGasPrice : UInt64 := if v >= 72 then 50000000000 else 100000
  let maxGasComputationBucket : UInt64 := 5000000
  let baseTxCostFixed : UInt64 := if v >= 18 then 1000 else if v >= 3 then 2000 else 110000
  let baseTxCostPerByte : UInt64 := 0
  let packagePublishCostFixed : UInt64 := 1000
  let packagePublishCostPerByte : UInt64 := 80
  let objAccessCostReadPerByte : UInt64 := 15
  let objAccessCostMutatePerByte : UInt64 := 40
  let objAccessCostDeletePerByte : UInt64 := 40
  let objAccessCostVerifyPerByte : UInt64 := 200
  let objDataCostRefundable : UInt64 := 100
  let objMetadataCostNonRefundable : UInt64 := 50
  let storageRebateRate : UInt64 := if v >= 138 then 9999 else 9900
  let storageFundReinvestRate : UInt64 := 500
  let rewardSlashingRate : UInt64 := if v >= 4 then 10000 else 5000
  let storageGasPrice : UInt64 := if v >= 3 then 76 else 1
  let maxGasPriceRgpFactorForAbortedTransactions : Option UInt64 := if v >= 90 then some (100 : UInt64) else none
  let gasRoundingStep : Option UInt64 := if v >= 14 then some (1000 : UInt64) else none
  let objAccessCostReadPerPackageKb : Option UInt64 := if v >= 139 then some (154 : UInt64) else none
  let accumulatorObjectStorageCost : Option UInt64 := if v >= 106 then some (7600 : UInt64) else none
  let translationPerCommandBaseCharge : Option UInt64 := if v >= 104 then some (1 : UInt64) else none
  let translationPerInputBaseCharge : Option UInt64 := if v >= 104 then some (1 : UInt64) else none
  let translationPureInputPerByteCharge : Option UInt64 := if v >= 104 then some (1 : UInt64) else none
  let translationPerTypeNodeCharge : Option UInt64 := if v >= 104 then some (1 : UInt64) else none
  let translationPerReferenceNodeCharge : Option UInt64 := if v >= 104 then some (1 : UInt64) else none
  let translationPerLinkageEntryCharge : Option UInt64 := if v >= 104 then some (10 : UInt64) else none
  let translationPerLiveReferenceCharge : Option UInt64 := if v >= 136 then some (1 : UInt64) else none
  let txnBaseCostAsMultiplier : Bool := v >= 18
  let correctGasPaymentLimitCheck : Bool := v >= 96
  let nativeChargingV2 : Bool := v >= 70
  let abstractSizeInObjectRuntime : Bool := v >= 104
  let objectRuntimeChargeCacheLoadGas : Bool := v >= 104
  let chargeLdConstAbstractSize : Bool := v >= 137
  let gasRoundingHalveDigits : Bool := v >= 108
  let enableAddressBalanceGasPayments : Bool := v >= 124
  let enableGasless : Bool := v >= 124
  ⟨gasModelVersion, maxTxGas, maxGasPrice, maxGasComputationBucket, baseTxCostFixed, baseTxCostPerByte, packagePublishCostFixed, packagePublishCostPerByte, objAccessCostReadPerByte, objAccessCostMutatePerByte, objAccessCostDeletePerByte, objAccessCostVerifyPerByte, objDataCostRefundable, objMetadataCostNonRefundable, storageRebateRate, storageFundReinvestRate, rewardSlashingRate, storageGasPrice, maxGasPriceRgpFactorForAbortedTransactions, gasRoundingStep, objAccessCostReadPerPackageKb, accumulatorObjectStorageCost, translationPerCommandBaseCharge, translationPerInputBaseCharge, translationPureInputPerByteCharge, translationPerTypeNodeCharge, translationPerReferenceNodeCharge, translationPerLinkageEntryCharge, translationPerLiveReferenceCharge, txnBaseCostAsMultiplier, correctGasPaymentLimitCheck, nativeChargingV2, abstractSizeInObjectRuntime, objectRuntimeChargeCacheLoadGas, chargeLdConstAbstractSize, gasRoundingHalveDigits, enableAddressBalanceGasPayments, enableGasless⟩

def GasConfig.costTable (g : GasConfig) : CostTable :=
  costTableForVersion g.gasModelVersion

-- ============================================================================
-- Execution & Object Runtime Limits (Mainnet v1..142)
-- ============================================================================

structure ExecLimits where
  maxTxSizeBytes : UInt64
  maxInputObjects : UInt64
  maxSerializedTxEffectsSizeBytes : UInt64
  maxGasPaymentObjects : UInt64
  maxModulesInPublish : UInt64
  maxArguments : UInt64
  maxTypeArguments : UInt64
  maxTypeArgumentDepth : UInt64
  maxPureArgumentSize : UInt64
  maxProgrammableTxCommands : UInt64
  maxMoveObjectSize : UInt64
  maxMovePackageSize : UInt64
  maxNumEventEmit : UInt64
  maxNumNewMoveObjectIds : UInt64
  maxNumDeletedMoveObjectIds : UInt64
  maxNumTransferredMoveObjectIds : UInt64
  maxEventEmitSize : UInt64
  maxMoveVectorLen : UInt64
  objectRuntimeMaxNumCachedObjects : UInt64
  objectRuntimeMaxNumStoreEntries : UInt64
  maxTransactionsPerCheckpoint : UInt64
  maxCheckpointSizeBytes : UInt64
  executionVersion : Option UInt64
  maxSizeWrittenObjects : Option UInt64
  maxSizeWrittenObjectsSystemTx : Option UInt64
  maxSerializedTxEffectsSizeBytesSystemTx : Option UInt64
  maxPackageDependencies : Option UInt64
  maxPublishOrUpgradePerPtb : Option UInt64
  maxMoveIdentifierLen : Option UInt64
  maxMoveValueDepth : Option UInt64
  maxMoveEnumVariants : Option UInt64
  maxPtbValueSize : Option UInt64
  maxTypeToLayoutNodes : Option UInt64
  maxNumAccumulatorEvents : Option UInt64
  maxNumNewMoveObjectIdsSystemTx : Option UInt64
  maxNumDeletedMoveObjectIdsSystemTx : Option UInt64
  maxNumTransferredMoveObjectIdsSystemTx : Option UInt64
  maxEventEmitSizeTotal : Option UInt64
  objectRuntimeMaxNumCachedObjectsSystemTx : Option UInt64
  objectRuntimeMaxNumStoreEntriesSystemTx : Option UInt64
  packageArenaSizeInBytes : Option UInt64
  maxPtbLiveReferences : Option UInt64
  maxPtbReturnedReferences : Option UInt64
  maxPtbTotalReturnedReferences : Option UInt64
  maxScratchPadSize : Option UInt64
  maxUpdatesPerSettlementTxn : Option UInt64
  maxVerifierMeterTicksPerFunction : Option UInt64
  maxMeterTicksPerModule : Option UInt64
  maxMeterTicksPerPackage : Option UInt64
  maxBackEdgesPerFunction : Option UInt64
  maxBackEdgesPerModule : Option UInt64
  maxAccumulatorTypeNodes : Option UInt64
  deriving Inhabited

def execLimits (v : Nat) : ExecLimits :=
  let maxTxSizeBytes : UInt64 := 131072
  let maxInputObjects : UInt64 := 2048
  let maxSerializedTxEffectsSizeBytes : UInt64 := 524288
  let maxGasPaymentObjects : UInt64 := 256
  let maxModulesInPublish : UInt64 := if v >= 38 then 64 else 128
  let maxArguments : UInt64 := 512
  let maxTypeArguments : UInt64 := 16
  let maxTypeArgumentDepth : UInt64 := 16
  let maxPureArgumentSize : UInt64 := 16384
  let maxProgrammableTxCommands : UInt64 := 1024
  let maxMoveObjectSize : UInt64 := 256000
  let maxMovePackageSize : UInt64 := 102400
  let maxNumEventEmit : UInt64 := if v >= 19 then 1024 else 256
  let maxNumNewMoveObjectIds : UInt64 := 2048
  let maxNumDeletedMoveObjectIds : UInt64 := 2048
  let maxNumTransferredMoveObjectIds : UInt64 := 2048
  let maxEventEmitSize : UInt64 := 256000
  let maxMoveVectorLen : UInt64 := 262144
  let objectRuntimeMaxNumCachedObjects : UInt64 := 1000
  let objectRuntimeMaxNumStoreEntries : UInt64 := 1000
  let maxTransactionsPerCheckpoint : UInt64 := if v >= 95 then 20000 else 10000
  let maxCheckpointSizeBytes : UInt64 := 31457280
  let executionVersion : Option UInt64 := if v >= 143 then some (5 : UInt64) else if v >= 119 then some (4 : UInt64) else if v >= 38 then some (3 : UInt64) else if v >= 31 then some (2 : UInt64) else if v >= 18 then some (1 : UInt64) else none
  let maxSizeWrittenObjects : Option UInt64 := if v >= 3 then some (5000000 : UInt64) else none
  let maxSizeWrittenObjectsSystemTx : Option UInt64 := if v >= 3 then some (50000000 : UInt64) else none
  let maxSerializedTxEffectsSizeBytesSystemTx : Option UInt64 := some (8388608 : UInt64)
  let maxPackageDependencies : Option UInt64 := if v >= 38 then some (32 : UInt64) else none
  let maxPublishOrUpgradePerPtb : Option UInt64 := if v >= 24 then some (5 : UInt64) else none
  let maxMoveIdentifierLen : Option UInt64 := if v >= 9 then some (128 : UInt64) else none
  let maxMoveValueDepth : Option UInt64 := if v >= 11 then some (128 : UInt64) else none
  let maxMoveEnumVariants : Option UInt64 := if v >= 86 then some (127 : UInt64) else none
  let maxPtbValueSize : Option UInt64 := if v >= 80 then some (1048576 : UInt64) else none
  let maxTypeToLayoutNodes : Option UInt64 := if v >= 60 then some (512 : UInt64) else none
  let maxNumAccumulatorEvents : Option UInt64 := if v >= 141 then some (1024 : UInt64) else none
  let maxNumNewMoveObjectIdsSystemTx : Option UInt64 := some (32768 : UInt64)
  let maxNumDeletedMoveObjectIdsSystemTx : Option UInt64 := some (32768 : UInt64)
  let maxNumTransferredMoveObjectIdsSystemTx : Option UInt64 := some (32768 : UInt64)
  let maxEventEmitSizeTotal : Option UInt64 := if v >= 19 then some (65536000 : UInt64) else none
  let objectRuntimeMaxNumCachedObjectsSystemTx : Option UInt64 := some (16000 : UInt64)
  let objectRuntimeMaxNumStoreEntriesSystemTx : Option UInt64 := some (16000 : UInt64)
  let packageArenaSizeInBytes : Option UInt64 := if v >= 143 then some (20000000 : UInt64) else if v >= 136 then some (10000000 : UInt64) else none
  let maxPtbLiveReferences : Option UInt64 := if v >= 136 then some (64 : UInt64) else none
  let maxPtbReturnedReferences : Option UInt64 := if v >= 136 then some (16 : UInt64) else none
  let maxPtbTotalReturnedReferences : Option UInt64 := if v >= 136 then some (256 : UInt64) else none
  let maxScratchPadSize : Option UInt64 := if v >= 130 then some (16384 : UInt64) else none
  let maxUpdatesPerSettlementTxn : Option UInt64 := if v >= 101 then some (100 : UInt64) else none
  let maxVerifierMeterTicksPerFunction : Option UInt64 := if v >= 10 then some (16000000 : UInt64) else some (6000000 : UInt64)
  let maxMeterTicksPerModule : Option UInt64 := if v >= 10 then some (16000000 : UInt64) else some (6000000 : UInt64)
  let maxMeterTicksPerPackage : Option UInt64 := if v >= 43 then some (16000000 : UInt64) else none
  let maxBackEdgesPerFunction : Option UInt64 := some (10000 : UInt64)
  let maxBackEdgesPerModule : Option UInt64 := some (10000 : UInt64)
  let maxAccumulatorTypeNodes : Option UInt64 := if v >= 133 then some (16 : UInt64) else none
  ⟨maxTxSizeBytes, maxInputObjects, maxSerializedTxEffectsSizeBytes, maxGasPaymentObjects, maxModulesInPublish, maxArguments, maxTypeArguments, maxTypeArgumentDepth, maxPureArgumentSize, maxProgrammableTxCommands, maxMoveObjectSize, maxMovePackageSize, maxNumEventEmit, maxNumNewMoveObjectIds, maxNumDeletedMoveObjectIds, maxNumTransferredMoveObjectIds, maxEventEmitSize, maxMoveVectorLen, objectRuntimeMaxNumCachedObjects, objectRuntimeMaxNumStoreEntries, maxTransactionsPerCheckpoint, maxCheckpointSizeBytes, executionVersion, maxSizeWrittenObjects, maxSizeWrittenObjectsSystemTx, maxSerializedTxEffectsSizeBytesSystemTx, maxPackageDependencies, maxPublishOrUpgradePerPtb, maxMoveIdentifierLen, maxMoveValueDepth, maxMoveEnumVariants, maxPtbValueSize, maxTypeToLayoutNodes, maxNumAccumulatorEvents, maxNumNewMoveObjectIdsSystemTx, maxNumDeletedMoveObjectIdsSystemTx, maxNumTransferredMoveObjectIdsSystemTx, maxEventEmitSizeTotal, objectRuntimeMaxNumCachedObjectsSystemTx, objectRuntimeMaxNumStoreEntriesSystemTx, packageArenaSizeInBytes, maxPtbLiveReferences, maxPtbReturnedReferences, maxPtbTotalReturnedReferences, maxScratchPadSize, maxUpdatesPerSettlementTxn, maxVerifierMeterTicksPerFunction, maxMeterTicksPerModule, maxMeterTicksPerPackage, maxBackEdgesPerFunction, maxBackEdgesPerModule, maxAccumulatorTypeNodes⟩

-- ============================================================================
-- Key Execution Feature Flags (Mainnet v1..142)
-- ============================================================================

structure ExecFeatures where
  packageUpgrades : Bool
  banEntryInit : Bool
  noExtraneousModuleBytes : Bool
  zkloginAuth : Bool
  passkeyAuth : Bool
  mldsa65Auth : Bool
  simplifiedUnwrapThenDelete : Bool
  upgradedMultisigSupported : Bool
  sharedObjectDeletion : Bool
  receiveObjects : Bool
  randomBeacon : Bool
  bridge : Bool
  enableEffectsV2 : Bool
  allowReceivingObjectId : Bool
  enablePoseidon : Bool
  enableCoinDenyList : Bool
  enableCoinDenyListV2 : Bool
  enableGroupOpsNativeFunctions : Bool
  enableGroupOpsNativeFunctionMsm : Bool
  enableRistretto255GroupOps : Bool
  enableVerifyBulletproofsRistretto255 : Bool
  enableNitroAttestation : Bool
  enableVdf : Bool
  enablePartyTransfer : Bool
  enableAccumulators : Bool
  enableCoinReservationObjRefs : Bool
  enableAuthenticatedEventStreams : Bool
  enablePtbExecutionV2 : Bool
  enableCoinRegistry : Bool
  enableDisplayRegistry : Bool
  enableAllowances : Bool
  allowReferencesInPtbs : Bool
  deprecateGlobalStorageOps : Bool
  deprecateGlobalStorageOpsDuringDeserialization : Bool
  normalizePtbArguments : Bool
  maxPtbValueSizeV2 : Bool
  enableObjectFundsWithdraw : Bool
  enableUnifiedLinkage : Bool
  enableNonExclusiveWrites : Bool
  flexibleTxContextPositions : Bool
  secp256r1EcrecoverChecksXBelowP : Bool
  checkGroth16PvkLength : Bool
  deriving Inhabited

def execFeatures (v : Nat) : ExecFeatures :=
  let packageUpgrades : Bool := v >= 3
  let banEntryInit : Bool := v >= 7
  let noExtraneousModuleBytes : Bool := v >= 9
  let zkloginAuth : Bool := v >= 25
  let passkeyAuth : Bool := v >= 90
  let mldsa65Auth : Bool := false
  let simplifiedUnwrapThenDelete : Bool := v >= 16
  let upgradedMultisigSupported : Bool := v >= 17
  let sharedObjectDeletion : Bool := v >= 36
  let receiveObjects : Bool := v >= 33
  let randomBeacon : Bool := v >= 54
  let bridge : Bool := v >= 56
  let enableEffectsV2 : Bool := v >= 33
  let allowReceivingObjectId : Bool := v >= 33
  let enablePoseidon : Bool := v >= 108
  let enableCoinDenyList : Bool := v >= 35
  let enableCoinDenyListV2 : Bool := v >= 52
  let enableGroupOpsNativeFunctions : Bool := v >= 41
  let enableGroupOpsNativeFunctionMsm : Bool := false
  let enableRistretto255GroupOps : Bool := false
  let enableVerifyBulletproofsRistretto255 : Bool := false
  let enableNitroAttestation : Bool := v >= 84
  let enableVdf : Bool := false
  let enablePartyTransfer : Bool := v >= 94
  let enableAccumulators : Bool := v >= 124
  let enableCoinReservationObjRefs : Bool := v >= 124
  let enableAuthenticatedEventStreams : Bool := v >= 124
  let enablePtbExecutionV2 : Bool := v >= 104
  let enableCoinRegistry : Bool := v >= 96
  let enableDisplayRegistry : Bool := v >= 116
  let enableAllowances : Bool := v >= 138
  let allowReferencesInPtbs : Bool := v >= 140
  let deprecateGlobalStorageOps : Bool := v >= 102
  let deprecateGlobalStorageOpsDuringDeserialization : Bool := false
  let normalizePtbArguments : Bool := v >= 79
  let maxPtbValueSizeV2 : Bool := v >= 82
  let enableObjectFundsWithdraw : Bool := v >= 124
  let enableUnifiedLinkage : Bool := v >= 129
  let enableNonExclusiveWrites : Bool := false
  let flexibleTxContextPositions : Bool := v >= 108
  let secp256r1EcrecoverChecksXBelowP : Bool := v >= 142
  let checkGroth16PvkLength : Bool := v >= 142
  ⟨packageUpgrades, banEntryInit, noExtraneousModuleBytes, zkloginAuth, passkeyAuth, mldsa65Auth, simplifiedUnwrapThenDelete, upgradedMultisigSupported, sharedObjectDeletion, receiveObjects, randomBeacon, bridge, enableEffectsV2, allowReceivingObjectId, enablePoseidon, enableCoinDenyList, enableCoinDenyListV2, enableGroupOpsNativeFunctions, enableGroupOpsNativeFunctionMsm, enableRistretto255GroupOps, enableVerifyBulletproofsRistretto255, enableNitroAttestation, enableVdf, enablePartyTransfer, enableAccumulators, enableCoinReservationObjRefs, enableAuthenticatedEventStreams, enablePtbExecutionV2, enableCoinRegistry, enableDisplayRegistry, enableAllowances, allowReferencesInPtbs, deprecateGlobalStorageOps, deprecateGlobalStorageOpsDuringDeserialization, normalizePtbArguments, maxPtbValueSizeV2, enableObjectFundsWithdraw, enableUnifiedLinkage, enableNonExclusiveWrites, flexibleTxContextPositions, secp256r1EcrecoverChecksXBelowP, checkGroth16PvkLength⟩

-- ============================================================================
-- All 191 Boolean Feature Flags (`ProtocolConfig::lookup_feature`)
-- ============================================================================

private def lookupFeatureAD (v : Nat) (name : String) : Option Bool :=
  if name == "abstract_size_in_object_runtime" then some (v >= 104)
  else if name == "accept_passkey_in_multisig" then some (v >= 90)
  else if name == "accept_zklogin_in_multisig" then some (v >= 45)
  else if name == "additional_borrow_checks" then some (v >= 97)
  else if name == "additional_consensus_digest_indirect_state" then some (v >= 90)
  else if name == "additional_multisig_checks" then some (v >= 89)
  else if name == "address_aliases" then some (v >= 116)
  else if name == "address_balance_gas_check_rgp_at_signing" then some (v >= 113)
  else if name == "address_balance_gas_reject_gas_coin_arg" then some (v >= 114 && v < 119)
  else if name == "advance_epoch_start_time_in_safe_mode" then some (v >= 2)
  else if name == "advance_to_highest_supported_protocol_version" then some (v >= 9)
  else if name == "allow_dkg_completion_after_timeout" then some (false)
  else if name == "allow_private_accumulator_entrypoints" then some (false)
  else if name == "allow_receiving_object_id" then some (v >= 33)
  else if name == "allow_references_in_ptbs" then some (v >= 140)
  else if name == "allow_unbounded_system_objects" then some (v >= 84)
  else if name == "allowed_proposers" then some (v >= 137)
  else if name == "always_advance_dkg_to_resolution" then some (v >= 127)
  else if name == "authority_capabilities_v2" then some (v >= 96)
  else if name == "ban_entry_init" then some (v >= 7)
  else if name == "better_adapter_type_resolution_errors" then some (v >= 87)
  else if name == "better_loader_errors" then some (v >= 98)
  else if name == "bridge" then some (v >= 56)
  else if name == "cancel_for_failed_dkg_early" then some (v >= 96)
  else if name == "charge_ld_const_abstract_size" then some (v >= 137)
  else if name == "check_for_init_during_upgrade" then some (v >= 90)
  else if name == "check_groth16_pvk_length" then some (v >= 142)
  else if name == "check_object_funds_withdraw_in_execution" then some (v >= 140)
  else if name == "commit_root_state_digest" then some (v >= 20)
  else if name == "complete_effects_size_estimate" then some (v >= 141)
  else if name == "consensus_always_accept_system_transactions" then some (v >= 110)
  else if name == "consensus_batched_block_sync" then some (v >= 84)
  else if name == "consensus_checkpoint_signature_key_includes_digest" then some (v >= 93)
  else if name == "consensus_distributed_vote_scoring_strategy" then some ((if v >= 67 then true else (if v >= 66 then false else (if v >= 65 then true else false))))
  else if name == "consensus_linearize_subdag_v2" then some (v >= 79)
  else if name == "consensus_median_based_commit_timestamp" then some (v >= 81)
  else if name == "consensus_order_end_of_epoch_last" then some (v >= 6)
  else if name == "consensus_round_prober" then some (v >= 59)
  else if name == "consensus_round_prober_probe_accepted_rounds" then some (v >= 73)
  else if name == "consensus_skip_gced_accept_votes" then some (v >= 104)
  else if name == "consensus_skip_gced_blocks_in_direct_finalization" then some (v >= 107)
  else if name == "consensus_slim_block_propagation" then some (false)
  else if name == "consensus_smart_ancestor_selection" then some (v >= 73)
  else if name == "consensus_zstd_compression" then some (v >= 74)
  else if name == "convert_type_argument_error" then some (v >= 72)
  else if name == "convert_withdrawal_compatibility_ptb_arguments" then some (v >= 124)
  else if name == "correct_gas_payment_limit_check" then some (v >= 96)
  else if name == "create_forwarding_address_registry" then some (false)
  else if name == "create_root_accumulator_object" then some (v >= 101)
  else if name == "debug_fatal_on_move_invariant_violation" then some (v >= 90)
  else if name == "defer_owned_object_double_spend" then some (v >= 142)
  else if name == "defer_unpaid_amplification" then some (v >= 122 && v < 134)
  else if name == "dependency_linkage_error" then some (v >= 89)
  else if name == "deprecate_global_storage_ops" then some (v >= 102)
  else if name == "deprecate_global_storage_ops_during_deserialization" then some (false)
  else if name == "disable_effects_tx_dependencies" then some (v >= 140)
  else if name == "disable_entry_point_signature_check" then some (v >= 108)
  else if name == "disable_id_leak_verifier" then some (v >= 140)
  else if name == "disable_invariant_violation_check_in_swap_loc" then some (v >= 7)
  else if name == "disable_preconsensus_locking" then some (v >= 105)
  else if name == "disallow_adding_abilities_on_upgrade" then some (v >= 7)
  else if name == "disallow_change_struct_type_params_on_upgrade" then some (v >= 8)
  else if name == "disallow_jump_orphans" then some (v >= 120)
  else if name == "disallow_new_modules_in_deps_only_packages" then some (v >= 68)
  else if name == "disallow_self_identifier" then some (v >= 85)
  else none

private def lookupFeatureEL (v : Nat) (name : String) : Option Bool :=
  if name == "early_exit_on_iffw" then some (v >= 126)
  else if name == "early_return_receive_object_mismatched_type" then some (v >= 121)
  else if name == "enable_accumulators" then some (v >= 124)
  else if name == "enable_address_balance_gas_payments" then some (v >= 124)
  else if name == "enable_allowances" then some (v >= 138)
  else if name == "enable_authenticated_event_streams" then some (v >= 124)
  else if name == "enable_coin_deny_list" then some (v >= 35)
  else if name == "enable_coin_deny_list_v2" then some (v >= 52)
  else if name == "enable_coin_registry" then some (v >= 96)
  else if name == "enable_coin_reservation_obj_refs" then some (v >= 124)
  else if name == "enable_display_registry" then some (v >= 116)
  else if name == "enable_effects_v2" then some (v >= 33)
  else if name == "enable_forwarding_addresses" then some (false)
  else if name == "enable_gasless" then some (v >= 124)
  else if name == "enable_group_ops_native_function_msm" then some (false)
  else if name == "enable_group_ops_native_functions" then some (v >= 41)
  else if name == "enable_init_on_upgrade" then some (v >= 130)
  else if name == "enable_jwk_consensus_updates" then some (v >= 25)
  else if name == "enable_multi_epoch_transaction_expiration" then some (v >= 105)
  else if name == "enable_nitro_attestation" then some (v >= 84)
  else if name == "enable_nitro_attestation_all_nonzero_pcrs_parsing" then some (v >= 110)
  else if name == "enable_nitro_attestation_always_include_required_pcrs_parsing" then some (v >= 110)
  else if name == "enable_nitro_attestation_upgraded_parsing" then some (v >= 84)
  else if name == "enable_non_exclusive_writes" then some (false)
  else if name == "enable_object_funds_withdraw" then some (v >= 124)
  else if name == "enable_order_independent_upgrade_init_linkage" then some (v >= 132)
  else if name == "enable_party_transfer" then some (v >= 94)
  else if name == "enable_poseidon" then some (v >= 108)
  else if name == "enable_ptb_execution_v2" then some (v >= 104)
  else if name == "enable_ristretto255_group_ops" then some (false)
  else if name == "enable_timestamp_transaction_expiration" then some (false)
  else if name == "enable_unified_linkage" then some (v >= 129)
  else if name == "enable_vdf" then some (false)
  else if name == "enable_verify_bulletproofs_ristretto255" then some (false)
  else if name == "end_of_epoch_transaction_supported" then some (v >= 24)
  else if name == "enforce_address_balance_change_invariant" then some (false)
  else if name == "enforce_checkpoint_timestamp_monotonicity" then some (v >= 81)
  else if name == "fix_checkpoint_signature_mapping" then some (v >= 110)
  else if name == "fix_ptb_generated_reads" then some (v >= 137)
  else if name == "flexible_tx_context_positions" then some (v >= 108)
  else if name == "framework_tx_context_mut_restrictions" then some (v >= 131)
  else if name == "fresh_vm_on_framework_upgrade" then some (v >= 49)
  else if name == "gas_rounding_halve_digits" then some (v >= 108)
  else if name == "gasless_transaction_drop_safety" then some (v >= 116)
  else if name == "gasless_verify_remaining_balance" then some (v >= 122)
  else if name == "generate_df_type_layouts" then some (v >= 98)
  else if name == "granular_post_execution_checks" then some (v >= 125)
  else if name == "harden_linkage_consistency" then some (v >= 136)
  else if name == "hardened_otw_check" then some (v >= 33)
  else if name == "ignore_execution_time_observations_after_certs_closed" then some (v >= 88)
  else if name == "include_cancelled_randomness_txns_in_prologue" then some (v >= 104)
  else if name == "include_checkpoint_artifacts_digest_in_summary" then some (v >= 124)
  else if name == "include_consensus_digest_in_prologue" then some (v >= 44)
  else if name == "include_function_signatures_in_instantiation_limits" then some (v >= 133)
  else if name == "limit_groth16_pvk_inputs" then some (v >= 124)
  else if name == "loaded_child_object_format" then some (v >= 22)
  else if name == "loaded_child_object_format_type" then some (v >= 23)
  else if name == "loaded_child_objects_fixed" then some (v >= 3)
  else none

private def lookupFeatureMR (v : Nat) (name : String) : Option Bool :=
  if name == "max_ptb_value_size_v2" then some (v >= 82)
  else if name == "memory_safety_invariant_check_v2" then some (v >= 137)
  else if name == "merge_colliding_deferrals" then some (v >= 138)
  else if name == "merge_randomness_into_checkpoint" then some (v >= 119)
  else if name == "minimize_child_object_mutations" then some (v >= 76)
  else if name == "missing_type_is_compatibility_error" then some (v >= 5)
  else if name == "mldsa65_auth" then some (false)
  else if name == "move_native_context" then some (v >= 78)
  else if name == "mysticeti_fastpath" then some (v >= 96)
  else if name == "mysticeti_leader_scoring_and_schedule" then some (v >= 52)
  else if name == "mysticeti_use_committed_subdag_digest" then some (v >= 48)
  else if name == "narwhal_certificate_v2" then some (v >= 32)
  else if name == "narwhal_new_leader_election_schedule" then some (v >= 23)
  else if name == "narwhal_versioned_metadata" then some (v >= 12)
  else if name == "native_charging_v2" then some (v >= 70)
  else if name == "no_extraneous_module_bytes" then some (v >= 9)
  else if name == "normalize_depth_formula" then some (v >= 115)
  else if name == "normalize_ptb_arguments" then some (v >= 79)
  else if name == "object_runtime_charge_cache_load_gas" then some (v >= 104)
  else if name == "package_digest_hash_module" then some (v >= 7)
  else if name == "package_publish_charge" then some (v >= 143)
  else if name == "package_upgrades" then some (v >= 3)
  else if name == "passkey_auth" then some (v >= 90)
  else if name == "per_command_shared_object_transfer_rules" then some (v >= 91 && v < 92)
  else if name == "prepend_prologue_tx_in_consensus_commit_in_checkpoints" then some (v >= 53)
  else if name == "private_generics_verifier_v2" then some (v >= 100)
  else if name == "ptb_tx_context_restrictions" then some (v >= 136)
  else if name == "random_beacon" then some (v >= 54)
  else if name == "randomize_checkpoint_tx_limit_in_tests" then some (v >= 114)
  else if name == "receive_objects" then some (v >= 33)
  else if name == "recompute_has_public_transfer_in_execution" then some (v >= 30)
  else if name == "record_additional_state_digest_in_prologue" then some (v >= 84)
  else if name == "record_consensus_determined_version_assignments_in_prologue" then some (v >= 53)
  else if name == "record_consensus_determined_version_assignments_in_prologue_v2" then some (v >= 85)
  else if name == "record_net_unsettled_object_withdraws" then some (v >= 130)
  else if name == "record_time_estimate_processed" then some (v >= 87)
  else if name == "reject_mutable_random_on_entry_functions" then some (v >= 37)
  else if name == "relax_valid_during_for_owned_inputs" then some (v >= 116)
  else if name == "relocate_event_module" then some (v >= 62)
  else if name == "reshare_at_same_initial_version" then some (v >= 46)
  else if name == "resolve_abort_locations_to_package_id" then some (v >= 48)
  else if name == "resolve_type_input_ids_to_defining_id" then some (v >= 84)
  else if name == "restrict_hot_or_not_entry_functions" then some (v >= 109)
  else if name == "rethrow_serialization_type_layout_errors" then some (v >= 55)
  else none

private def lookupFeatureSZ (v : Nat) (name : String) : Option Bool :=
  if name == "scoring_decision_with_validity_cutoff" then some (v >= 5)
  else if name == "secp256r1_ecrecover_checks_x_below_p" then some (v >= 142)
  else if name == "share_transaction_deny_config_in_consensus" then some (v >= 131)
  else if name == "shared_object_deletion" then some (v >= 36)
  else if name == "shuffle_consensus_commit_blocks" then some (false)
  else if name == "simple_conservation_checks" then some (v >= 24)
  else if name == "simplified_unwrap_then_delete" then some (v >= 16)
  else if name == "simplify_nitro_header_validation" then some (v >= 143)
  else if name == "soft_bundle" then some (v >= 54)
  else if name == "split_checkpoints_in_consensus_handler" then some (v >= 124)
  else if name == "staggered_submission_signal" then some (v >= 144)
  else if name == "throughput_aware_consensus_submission" then some (false)
  else if name == "timestamp_based_epoch_close" then some (v >= 127)
  else if name == "txn_base_cost_as_multiplier" then some (v >= 18)
  else if name == "type_tags_in_object_runtime" then some (v >= 86)
  else if name == "uncompressed_g1_group_elements" then some (v >= 77)
  else if name == "upgraded_multisig_supported" then some (v >= 17)
  else if name == "use_coin_party_owner" then some (v >= 118)
  else if name == "use_mfp_txns_in_load_initial_object_debts" then some (v >= 96)
  else if name == "use_new_commit_handler" then some (v >= 99)
  else if name == "validate_identifier_inputs" then some (v >= 60)
  else if name == "validate_ptb_argument_indices" then some (v >= 137)
  else if name == "validate_zklogin_public_identifier" then some (v >= 110)
  else if name == "validator_metadata_verify_v2" then some (v >= 111)
  else if name == "variant_nodes" then some (v >= 72)
  else if name == "verify_legacy_zklogin_address" then some (v >= 29)
  else if name == "zklogin_auth" then some (v >= 25)
  else none

/-- Exact mirror of Rust `ProtocolConfig::lookup_feature` for Mainnet `v = 1..142`. -/
def lookupFeature (v : Nat) (name : String) : Option Bool :=
  if v < minProtocolVersion || v > maxProtocolVersion then none
  else
    let b := name.toUTF8
    if b.size == 0 then none
    else
      let c := b[0]!.toNat
      if c <= 100 then lookupFeatureAD v name
      else if c <= 108 then lookupFeatureEL v name
      else if c <= 114 then lookupFeatureMR v name
      else lookupFeatureSZ v name

-- ============================================================================
-- All 213 Native Function Gas Cost Parameters (Mainnet v1..142)
-- ============================================================================

private def nativeCostAD (v : Nat) (name : String) : Option UInt64 :=
  if name == "address_from_bytes_cost_base" then (some (52 : UInt64))
  else if name == "address_from_u256_cost_base" then (some (52 : UInt64))
  else if name == "address_to_u256_cost_base" then (some (52 : UInt64))
  else if name == "bcs_failure_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "bcs_legacy_min_output_size_cost" then (if v >= 53 then some (1 : UInt64) else none)
  else if name == "bcs_per_byte_serialized_cost" then (if v >= 53 then some (2 : UInt64) else none)
  else if name == "bcs_per_input_abstract_unit_cost" then (if v >= 143 then some (20 : UInt64) else none)
  else if name == "bls12381_bls12381_min_pk_verify_cost_base" then (if v >= 70 then some (49282 : UInt64) else some (52 : UInt64))
  else if name == "bls12381_bls12381_min_pk_verify_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "bls12381_bls12381_min_pk_verify_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "bls12381_bls12381_min_sig_verify_cost_base" then (if v >= 70 then some (44064 : UInt64) else some (52 : UInt64))
  else if name == "bls12381_bls12381_min_sig_verify_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "bls12381_bls12381_min_sig_verify_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "check_zklogin_id_cost_base" then (if v >= 28 then some (200 : UInt64) else none)
  else if name == "check_zklogin_issuer_cost_base" then (if v >= 28 then some (200 : UInt64) else none)
  else if name == "clock_borrow_cost_base" then (if v >= 142 then some (52 : UInt64) else none)
  else if name == "config_read_setting_impl_cost_base" then (if v >= 52 then some (100 : UInt64) else none)
  else if name == "config_read_setting_impl_cost_per_byte" then (if v >= 52 then some (40 : UInt64) else none)
  else if name == "crypto_invalid_arguments_cost" then (some (100 : UInt64))
  else if name == "debug_print_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "debug_print_stack_trace_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "dynamic_field_add_child_object_cost_base" then (if v >= 104 then some (52 : UInt64) else some (100 : UInt64))
  else if name == "dynamic_field_add_child_object_struct_tag_cost_per_byte" then (some (10 : UInt64))
  else if name == "dynamic_field_add_child_object_type_cost_per_byte" then (some (10 : UInt64))
  else if name == "dynamic_field_add_child_object_value_cost_per_byte" then (if v >= 104 then some (1 : UInt64) else some (10 : UInt64))
  else if name == "dynamic_field_borrow_child_object_child_ref_cost_per_byte" then (if v >= 104 then some (1 : UInt64) else some (10 : UInt64))
  else if name == "dynamic_field_borrow_child_object_cost_base" then (if v >= 104 then some (52 : UInt64) else some (100 : UInt64))
  else if name == "dynamic_field_borrow_child_object_type_cost_per_byte" then (some (10 : UInt64))
  else if name == "dynamic_field_has_child_object_cost_base" then (if v >= 104 then some (52 : UInt64) else some (100 : UInt64))
  else if name == "dynamic_field_has_child_object_with_ty_cost_base" then (if v >= 104 then some (52 : UInt64) else some (100 : UInt64))
  else if name == "dynamic_field_has_child_object_with_ty_type_cost_per_byte" then (some (2 : UInt64))
  else if name == "dynamic_field_has_child_object_with_ty_type_tag_cost_per_byte" then (some (2 : UInt64))
  else if name == "dynamic_field_hash_type_and_key_cost_base" then (if v >= 104 then some (52 : UInt64) else some (100 : UInt64))
  else if name == "dynamic_field_hash_type_and_key_type_cost_per_byte" then (some (2 : UInt64))
  else if name == "dynamic_field_hash_type_and_key_type_tag_cost_per_byte" then (some (2 : UInt64))
  else if name == "dynamic_field_hash_type_and_key_value_cost_per_byte" then (some (2 : UInt64))
  else if name == "dynamic_field_remove_child_object_child_cost_per_byte" then (if v >= 104 then some (1 : UInt64) else some (2 : UInt64))
  else if name == "dynamic_field_remove_child_object_cost_base" then (if v >= 104 then some (52 : UInt64) else some (100 : UInt64))
  else if name == "dynamic_field_remove_child_object_type_cost_per_byte" then (some (2 : UInt64))
  else none

private def nativeCostEG (v : Nat) (name : String) : Option UInt64 :=
  if name == "ecdsa_k1_decompress_pubkey_cost_base" then (some (52 : UInt64))
  else if name == "ecdsa_k1_ecrecover_keccak256_cost_base" then (if v >= 70 then some (500 : UInt64) else some (52 : UInt64))
  else if name == "ecdsa_k1_ecrecover_keccak256_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "ecdsa_k1_ecrecover_keccak256_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "ecdsa_k1_ecrecover_sha256_cost_base" then (if v >= 70 then some (500 : UInt64) else some (52 : UInt64))
  else if name == "ecdsa_k1_ecrecover_sha256_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "ecdsa_k1_ecrecover_sha256_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "ecdsa_k1_secp256k1_verify_keccak256_cost_base" then (if v >= 70 then some (1470 : UInt64) else some (52 : UInt64))
  else if name == "ecdsa_k1_secp256k1_verify_keccak256_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "ecdsa_k1_secp256k1_verify_keccak256_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "ecdsa_k1_secp256k1_verify_sha256_cost_base" then (if v >= 70 then some (1470 : UInt64) else some (52 : UInt64))
  else if name == "ecdsa_k1_secp256k1_verify_sha256_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "ecdsa_k1_secp256k1_verify_sha256_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "ecdsa_r1_ecrecover_keccak256_cost_base" then (if v >= 70 then some (1173 : UInt64) else some (52 : UInt64))
  else if name == "ecdsa_r1_ecrecover_keccak256_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "ecdsa_r1_ecrecover_keccak256_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "ecdsa_r1_ecrecover_sha256_cost_base" then (if v >= 70 then some (1173 : UInt64) else some (52 : UInt64))
  else if name == "ecdsa_r1_ecrecover_sha256_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "ecdsa_r1_ecrecover_sha256_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "ecdsa_r1_secp256r1_verify_keccak256_cost_base" then (if v >= 70 then some (4225 : UInt64) else some (52 : UInt64))
  else if name == "ecdsa_r1_secp256r1_verify_keccak256_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "ecdsa_r1_secp256r1_verify_keccak256_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "ecdsa_r1_secp256r1_verify_sha256_cost_base" then (if v >= 70 then some (4225 : UInt64) else some (52 : UInt64))
  else if name == "ecdsa_r1_secp256r1_verify_sha256_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "ecdsa_r1_secp256r1_verify_sha256_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "ecvrf_ecvrf_verify_alpha_string_cost_per_block" then (some (2 : UInt64))
  else if name == "ecvrf_ecvrf_verify_alpha_string_cost_per_byte" then (some (2 : UInt64))
  else if name == "ecvrf_ecvrf_verify_cost_base" then (if v >= 70 then some (4848 : UInt64) else some (52 : UInt64))
  else if name == "ed25519_ed25519_verify_cost_base" then (if v >= 70 then some (1802 : UInt64) else some (52 : UInt64))
  else if name == "ed25519_ed25519_verify_msg_cost_per_block" then (some (2 : UInt64))
  else if name == "ed25519_ed25519_verify_msg_cost_per_byte" then (some (2 : UInt64))
  else if name == "event_emit_auth_stream_cost" then (if v >= 98 then some (52 : UInt64) else none)
  else if name == "event_emit_cost_base" then (some (52 : UInt64))
  else if name == "event_emit_output_cost_per_byte" then (some (10 : UInt64))
  else if name == "event_emit_tag_size_derivation_cost_per_byte" then (some (5 : UInt64))
  else if name == "event_emit_value_size_derivation_cost_per_byte" then (some (2 : UInt64))
  else if name == "groth16_prepare_verifying_key_bls12381_cost_base" then (if v >= 70 then some (53838 : UInt64) else some (52 : UInt64))
  else if name == "groth16_prepare_verifying_key_bn254_cost_base" then (if v >= 70 then some (82010 : UInt64) else some (52 : UInt64))
  else if name == "groth16_verify_groth16_proof_internal_bls12381_cost_base" then (if v >= 70 then some (72090 : UInt64) else some (52 : UInt64))
  else if name == "groth16_verify_groth16_proof_internal_bls12381_cost_per_public_input" then (if v >= 70 then some (8213 : UInt64) else some (2 : UInt64))
  else if name == "groth16_verify_groth16_proof_internal_bn254_cost_base" then (if v >= 70 then some (115502 : UInt64) else some (52 : UInt64))
  else if name == "groth16_verify_groth16_proof_internal_bn254_cost_per_public_input" then (if v >= 70 then some (9484 : UInt64) else some (2 : UInt64))
  else if name == "groth16_verify_groth16_proof_internal_public_input_cost_per_byte" then (some (2 : UInt64))
  else if name == "group_ops_bls12381_decode_g1_cost" then (if v >= 70 then some (2848 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_decode_g2_cost" then (if v >= 70 then some (3770 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_decode_gt_cost" then (if v >= 70 then some (3068 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_decode_scalar_cost" then (if v >= 70 then some (7 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g1_add_cost" then (if v >= 70 then some (1556 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g1_div_cost" then (if v >= 70 then some (5091 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g1_hash_to_base_cost" then (if v >= 70 then some (2962 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g1_hash_to_cost_per_byte" then (if v >= 41 then some (2 : UInt64) else none)
  else if name == "group_ops_bls12381_g1_msm_base_cost" then (if v >= 70 then some (62648 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g1_msm_base_cost_per_input" then (if v >= 70 then some (1333 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g1_mul_cost" then (if v >= 70 then some (4842 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g1_sub_cost" then (if v >= 70 then some (1550 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g1_to_uncompressed_g1_cost" then (if v >= 70 then some (2099 : UInt64) else if v >= 68 then some (26 : UInt64) else none)
  else if name == "group_ops_bls12381_g2_add_cost" then (if v >= 70 then some (3048 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g2_div_cost" then (if v >= 70 then some (9206 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g2_hash_to_base_cost" then (if v >= 70 then some (8688 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g2_hash_to_cost_per_byte" then (if v >= 41 then some (2 : UInt64) else none)
  else if name == "group_ops_bls12381_g2_msm_base_cost" then (if v >= 70 then some (131192 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g2_msm_base_cost_per_input" then (if v >= 70 then some (3216 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g2_mul_cost" then (if v >= 70 then some (9108 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_g2_sub_cost" then (if v >= 70 then some (3019 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_gt_add_cost" then (if v >= 70 then some (188 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_gt_div_cost" then (if v >= 70 then some (27804 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_gt_mul_cost" then (if v >= 70 then some (27490 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_gt_sub_cost" then (if v >= 70 then some (497 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_pairing_cost" then (if v >= 70 then some (26897 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_scalar_add_cost" then (if v >= 70 then some (10 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_scalar_div_cost" then (if v >= 70 then some (91 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_scalar_mul_cost" then (if v >= 70 then some (11 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_scalar_sub_cost" then (if v >= 70 then some (10 : UInt64) else if v >= 41 then some (52 : UInt64) else none)
  else if name == "group_ops_bls12381_uncompressed_g1_sum_base_cost" then (if v >= 70 then some (77 : UInt64) else if v >= 68 then some (26 : UInt64) else none)
  else if name == "group_ops_bls12381_uncompressed_g1_sum_cost_per_term" then (if v >= 70 then some (26 : UInt64) else if v >= 68 then some (13 : UInt64) else none)
  else if name == "group_ops_bls12381_uncompressed_g1_to_g1_cost" then (if v >= 70 then some (677 : UInt64) else if v >= 68 then some (52 : UInt64) else none)
  else if name == "group_ops_ristretto_decode_point_cost" then (if v >= 127 then some (216 : UInt64) else if v >= 112 then some (200 : UInt64) else none)
  else if name == "group_ops_ristretto_decode_scalar_cost" then (if v >= 127 then some (5 : UInt64) else if v >= 112 then some (7 : UInt64) else none)
  else if name == "group_ops_ristretto_point_add_cost" then (if v >= 127 then some (8 : UInt64) else if v >= 112 then some (500 : UInt64) else none)
  else if name == "group_ops_ristretto_point_div_cost" then (if v >= 127 then some (2244 : UInt64) else if v >= 112 then some (2500 : UInt64) else none)
  else if name == "group_ops_ristretto_point_mul_cost" then (if v >= 127 then some (1763 : UInt64) else if v >= 112 then some (1200 : UInt64) else none)
  else if name == "group_ops_ristretto_point_sub_cost" then (if v >= 127 then some (8 : UInt64) else if v >= 112 then some (500 : UInt64) else none)
  else if name == "group_ops_ristretto_scalar_add_cost" then (if v >= 127 then some (2 : UInt64) else if v >= 112 then some (10 : UInt64) else none)
  else if name == "group_ops_ristretto_scalar_div_cost" then (if v >= 127 then some (557 : UInt64) else if v >= 112 then some (151 : UInt64) else none)
  else if name == "group_ops_ristretto_scalar_mul_cost" then (if v >= 127 then some (5 : UInt64) else if v >= 112 then some (11 : UInt64) else none)
  else if name == "group_ops_ristretto_scalar_sub_cost" then (if v >= 127 then some (2 : UInt64) else if v >= 112 then some (10 : UInt64) else none)
  else none

private def nativeCostHR (v : Nat) (name : String) : Option UInt64 :=
  if name == "hash_blake2b256_cost_base" then (if v >= 70 then some (10 : UInt64) else some (52 : UInt64))
  else if name == "hash_blake2b256_data_cost_per_block" then (some (2 : UInt64))
  else if name == "hash_blake2b256_data_cost_per_byte" then (some (2 : UInt64))
  else if name == "hash_keccak256_cost_base" then (if v >= 70 then some (10 : UInt64) else some (52 : UInt64))
  else if name == "hash_keccak256_data_cost_per_block" then (some (2 : UInt64))
  else if name == "hash_keccak256_data_cost_per_byte" then (some (2 : UInt64))
  else if name == "hash_sha2_256_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "hash_sha2_256_legacy_min_input_len_cost" then (if v >= 53 then some (1 : UInt64) else none)
  else if name == "hash_sha2_256_per_byte_cost" then (if v >= 53 then some (2 : UInt64) else none)
  else if name == "hash_sha3_256_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "hash_sha3_256_legacy_min_input_len_cost" then (if v >= 53 then some (1 : UInt64) else none)
  else if name == "hash_sha3_256_per_byte_cost" then (if v >= 53 then some (2 : UInt64) else none)
  else if name == "hmac_hmac_sha3_256_cost_base" then (some (52 : UInt64))
  else if name == "hmac_hmac_sha3_256_input_cost_per_block" then (some (2 : UInt64))
  else if name == "hmac_hmac_sha3_256_input_cost_per_byte" then (some (2 : UInt64))
  else if name == "layout_node_cost" then (if v >= 143 then some (16 : UInt64) else none)
  else if name == "layout_node_cost_large_layout_threshold" then (if v >= 143 then some (64 : UInt64) else none)
  else if name == "nitro_attestation_parse_base_cost" then (if v >= 74 then some (2650 : UInt64) else none)
  else if name == "nitro_attestation_parse_cost_per_byte" then (if v >= 74 then some (50 : UInt64) else none)
  else if name == "nitro_attestation_verify_base_cost" then (if v >= 74 then some (2481600 : UInt64) else none)
  else if name == "nitro_attestation_verify_cost_per_cert" then (if v >= 74 then some (2618450 : UInt64) else none)
  else if name == "object_borrow_uid_cost_base" then (some (52 : UInt64))
  else if name == "object_delete_impl_cost_base" then (some (52 : UInt64))
  else if name == "object_is_shared_input_cost_base" then (if v >= 142 then some (52 : UInt64) else none)
  else if name == "object_record_new_uid_cost_base" then (some (52 : UInt64))
  else if name == "object_record_new_uid_from_hash_cost_base" then (if v >= 132 then some (1 : UInt64) else none)
  else if name == "package_original_package_id_impl_cost_base" then (if v >= 135 then some (52 : UInt64) else none)
  else if name == "package_original_package_id_impl_cost_per_byte" then (if v >= 135 then some (15 : UInt64) else none)
  else if name == "poseidon_bn254_cost_base" then (if v >= 104 then some (260 : UInt64) else none)
  else if name == "poseidon_bn254_cost_per_block" then (if v >= 70 then some (388 : UInt64) else none)
  else if name == "reserve_object_funds_for_withdrawal_cold_read_cost" then (if v >= 137 then some (184 : UInt64) else none)
  else if name == "reserve_object_funds_for_withdrawal_cost_base" then (if v >= 137 then some (52 : UInt64) else none)
  else none

private def nativeCostSZ (v : Nat) (name : String) : Option UInt64 :=
  if name == "scratch_add_cost_base" then (if v >= 130 then some (13 : UInt64) else none)
  else if name == "scratch_exists_cost_base" then (if v >= 130 then some (13 : UInt64) else none)
  else if name == "scratch_exists_with_type_cost_base" then (if v >= 130 then some (13 : UInt64) else none)
  else if name == "scratch_exists_with_type_type_cost" then (if v >= 130 then some (1 : UInt64) else none)
  else if name == "scratch_read_cost_base" then (if v >= 130 then some (13 : UInt64) else none)
  else if name == "scratch_read_value_cost" then (if v >= 130 then some (1 : UInt64) else none)
  else if name == "scratch_remove_cost_base" then (if v >= 130 then some (13 : UInt64) else none)
  else if name == "string_check_utf8_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "string_check_utf8_per_byte_cost" then (if v >= 53 then some (2 : UInt64) else none)
  else if name == "string_index_of_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "string_index_of_per_byte_pattern_cost" then (if v >= 53 then some (2 : UInt64) else none)
  else if name == "string_index_of_per_byte_searched_cost" then (if v >= 53 then some (2 : UInt64) else none)
  else if name == "string_is_char_boundary_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "string_sub_string_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "string_sub_string_per_byte_cost" then (if v >= 53 then some (2 : UInt64) else none)
  else if name == "transfer_freeze_object_cost_base" then (some (52 : UInt64))
  else if name == "transfer_party_transfer_internal_cost_base" then (if v >= 84 then some (52 : UInt64) else none)
  else if name == "transfer_receive_object_cost_base" then (if v >= 33 then some (52 : UInt64) else none)
  else if name == "transfer_receive_object_cost_per_byte" then (if v >= 119 then some (1 : UInt64) else none)
  else if name == "transfer_receive_object_type_cost_per_byte" then (if v >= 119 then some (2 : UInt64) else none)
  else if name == "transfer_share_object_cost_base" then (some (52 : UInt64))
  else if name == "transfer_transfer_internal_cost_base" then (some (52 : UInt64))
  else if name == "tx_context_derive_id_cost_base" then (some (52 : UInt64))
  else if name == "tx_context_epoch_cost_base" then (if v >= 78 then some (30 : UInt64) else none)
  else if name == "tx_context_epoch_timestamp_ms_cost_base" then (if v >= 78 then some (30 : UInt64) else none)
  else if name == "tx_context_fresh_id_cost_base" then (if v >= 78 then some (52 : UInt64) else none)
  else if name == "tx_context_gas_budget_cost_base" then (if v >= 78 then some (30 : UInt64) else none)
  else if name == "tx_context_gas_price_cost_base" then (if v >= 78 then some (30 : UInt64) else none)
  else if name == "tx_context_ids_created_cost_base" then (if v >= 78 then some (30 : UInt64) else none)
  else if name == "tx_context_replace_cost_base" then (if v >= 78 then some (30 : UInt64) else none)
  else if name == "tx_context_rgp_cost_base" then (if v >= 88 then some (30 : UInt64) else none)
  else if name == "tx_context_sender_cost_base" then (if v >= 78 then some (30 : UInt64) else none)
  else if name == "tx_context_sponsor_cost_base" then (if v >= 78 then some (30 : UInt64) else none)
  else if name == "type_name_get_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "type_name_get_per_byte_cost" then (if v >= 53 then some (2 : UInt64) else none)
  else if name == "type_name_id_base_cost" then (if v >= 95 then some (52 : UInt64) else none)
  else if name == "types_is_one_time_witness_cost_base" then (some (52 : UInt64))
  else if name == "types_is_one_time_witness_type_cost_per_byte" then (some (2 : UInt64))
  else if name == "types_is_one_time_witness_type_tag_cost_per_byte" then (some (2 : UInt64))
  else if name == "validator_validate_metadata_cost_base" then (if v >= 70 then some (20000 : UInt64) else some (52 : UInt64))
  else if name == "validator_validate_metadata_data_cost_per_byte" then (some (2 : UInt64))
  else if name == "vector_borrow_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "vector_copy_range_base_cost" then (if v >= 140 then some (52 : UInt64) else none)
  else if name == "vector_copy_range_per_abstract_memory_unit_cost" then (if v >= 143 then some (1 : UInt64) else none)
  else if name == "vector_destroy_empty_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "vector_empty_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "vector_keep_range_base_cost" then (if v >= 140 then some (52 : UInt64) else none)
  else if name == "vector_keep_range_per_dropped_elem_cost" then (if v >= 140 then some (1 : UInt64) else none)
  else if name == "vector_keep_range_per_moved_elem_cost" then (if v >= 140 then some (8 : UInt64) else none)
  else if name == "vector_length_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "vector_pop_back_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "vector_push_back_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "vector_push_back_legacy_per_abstract_memory_unit_cost" then (if v >= 53 then some (2 : UInt64) else none)
  else if name == "vector_replace_range_base_cost" then (if v >= 140 then some (52 : UInt64) else none)
  else if name == "vector_replace_range_per_elem_cost" then (if v >= 140 then some (8 : UInt64) else none)
  else if name == "vector_reverse_base_cost" then (if v >= 140 then some (52 : UInt64) else none)
  else if name == "vector_reverse_per_elem_cost" then (if v >= 140 then some (8 : UInt64) else none)
  else if name == "vector_swap_base_cost" then (if v >= 53 then some (52 : UInt64) else none)
  else if name == "verify_bulletproofs_ristretto255_base_cost" then (if v >= 127 then some (23866 : UInt64) else if v >= 122 then some (30000 : UInt64) else none)
  else if name == "verify_bulletproofs_ristretto255_cost_per_bit_and_commitment" then (if v >= 137 then some (621 : UInt64) else if v >= 127 then some (1324 : UInt64) else if v >= 122 then some (6500 : UInt64) else none)
  else none

/-- Lookup any of the 213 Move/Sui native gas cost parameters for Mainnet `v = 1..142`. -/
def nativeCost (v : Nat) (name : String) : Option UInt64 :=
  if v < minProtocolVersion || v > maxProtocolVersion then none
  else
    let b := name.toUTF8
    if b.size == 0 then none
    else
      let c := b[0]!.toNat
      if c <= 100 then nativeCostAD v name
      else if c <= 103 then nativeCostEG v name
      else if c <= 114 then nativeCostHR v name
      else nativeCostSZ v name

-- ============================================================================
-- Derived Protocol Getters (Mainnet v1..144)
-- ============================================================================

def checkPackageUpgradesSupported (v : Nat) : Bool := v >= 3
def enableJwkConsensusUpdates (v : Nat) : Bool := v >= 25
def staggeredSubmissionSignal (v : Nat) : Bool := v >= 144
def staggeredSubmissionSignalWindowCommits (v : Nat) : Option UInt64 := if v >= 144 then some (600 : UInt64) else none
def staggeredSubmissionSignalMinConsensusUserTxs (v : Nat) : Option UInt64 := if v >= 144 then some (1000 : UInt64) else none
def packagePublishChargeEnabled (v : Nat) : Bool := v >= 143
def packagePublishChargeFixed (v : Nat) : Option UInt64 := if v >= 143 then some (1000000000 : UInt64) else none
def packagePublishChargePerModule (v : Nat) : Option UInt64 := if v >= 143 then some (10000000 : UInt64) else none
def packagePublishChargePerDependency (v : Nat) : Option UInt64 := if v >= 143 then some (10000000 : UInt64) else none
def simplifyNitroHeaderValidation (v : Nat) : Bool := v >= 143
def objectRuntimeMaxLoadedChildValueSize (v : Nat) : Option UInt64 := if v >= 144 then some (5000000 : UInt64) else none
def enableTimestampTransactionExpiration (_v : Nat) : Bool := false
def endOfEpochTransactionSupported (v : Nat) : Bool := v >= 24
def bridgeEnabled (v : Nat) : Bool := v >= 56
def shouldTryToFinalizeBridgeCommittee (v : Nat) : Bool := v >= 58
def enableAllowances (v : Nat) : Bool := v >= 138
def enableCoinReservationObjRefs (v : Nat) : Bool := v >= 124
def enableAuthenticatedEventStreams (v : Nat) : Bool := v >= 124
def consensusLinearizeSubdagV2 (v : Nat) : Bool := v >= 79
def consensusMedianBasedCommitTimestamp (v : Nat) : Bool := v >= 81
def addressAliasesEnabled (v : Nat) : Bool := v >= 116
def newVmEnabled (v : Nat) : Bool := v >= 119
def zkloginCircuitMode (_v : Nat) : UInt64 := 0
def dkgVersion (_v : Nat) : UInt64 := 1
def maxTransactionSizeBytes (_v : Nat) : UInt64 := 262144
def maxTransactionsInBlockBytes (v : Nat) : UInt64 := if v >= 135 then 294912 else if v >= 55 then 524288 else if v >= 36 then 6291456 else 524288
def maxNumTransactionsInBlock (v : Nat) : UInt64 := if v >= 135 then 128 else 512
def gcDepth (v : Nat) : UInt64 := if v >= 79 then 60 else 0
def consensusCommitRateEstimationWindowSize (v : Nat) : UInt64 := if v >= 84 then 10 else 0
def consensusNumRequestedPriorCommitsAtStartup (v : Nat) : UInt64 := if v >= 84 then 10 else 0
def gaslessMaxUnusedInputs (v : Nat) : UInt64 := if v >= 119 then 1 else 18446744073709551615
def gaslessMaxPureInputBytes (v : Nat) : UInt64 := if v >= 119 then 32 else 18446744073709551615
def gaslessMaxTxSizeBytes (v : Nat) : UInt64 := if v >= 122 then 16384 else 18446744073709551615
def zkloginMaxEpochUpperBoundDelta (v : Nat) : Option UInt64 := if v >= 43 then some (30 : UInt64) else none
def mysticetiNumLeadersPerRound (v : Nat) : Option UInt64 := if v >= 50 then some (1 : UInt64) else none

-- ============================================================================
-- Top-level Mainnet ProtocolConfig
-- ============================================================================

structure ProtocolConfig where
  version : Nat
  binary : Move.Format.BinaryConfig
  verifier : VerifierConfig
  gas : GasConfig
  limits : ExecLimits
  features : ExecFeatures
  deriving Inhabited

/-- Mainnet `ProtocolConfig` for protocol version `v` (`1 <= v <= 142`). -/
def mainnet (v : Nat) : Option ProtocolConfig :=
  if v < minProtocolVersion || v > maxProtocolVersion then none
  else some ⟨v, binaryConfig v none, verifierConfig v none, gasConfig v, execLimits v, execFeatures v⟩

end Protocol
end Sui
