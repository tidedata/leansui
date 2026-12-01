import Sui.Protocol
import Move.Format

/-!
# Sui Protocol Configuration (Mainnet v1..144) & Gas Schedule Tests

Exercises `Sui.Protocol` across mainnet version boundaries, binary/verifier configs, gas cost
tables and tier lookups, gas model predicates, computation buckets, `halfDigitsRounding`,
`checkLimitInRange`, `lookupFeature`, `nativeCost`, and derived getters.
-/

open Sui.Protocol

def optU64Str (x : Option UInt64) : String :=
  match x with
  | none => "none"
  | some v => toString v

def optBoolStr (x : Option Bool) : String :=
  match x with
  | none => "none"
  | some b => if b then "true" else "false"

def limitStr (r : LimitThresholdCrossed) : String :=
  match r with
  | .none => "none"
  | .soft v l => s!"soft({v},{l})"
  | .hard v l => s!"hard({v},{l})"

def main : IO Unit := do
  IO.println "version range:"
  let o0 := match mainnet 0 with | none => "none" | some _ => "some"
  let o1 := match mainnet 1 with | none => "none" | some _ => "some"
  let o144 := match mainnet 144 with | none => "none" | some _ => "some"
  let o145 := match mainnet 145 with | none => "none" | some _ => "some"
  IO.println s!"  v0={o0} v1={o1} v144={o144} v145={o145}"

  IO.println "mainnet milestones:"
  let vs : Array Nat := #[1, 3, 9, 14, 18, 25, 38, 45, 55, 70, 72, 102, 109, 119, 128, 138, 141, 142, 143, 144]
  for i in [0:vs.size] do
    let v := vs[i]!
    match mainnet v with
    | none => IO.println s!"  v{v}: missing"
    | some c =>
      let tc := c.binary.tableConfig
      IO.println s!"  v{v}: bin=[{c.binary.minBinaryFormatVersion}..{c.binary.maxBinaryFormatVersion}] noExt={c.binary.checkNoExtraneousBytes} depG={c.binary.deprecateGlobalStorageOps} tpMax={c.binary.typeParameterIndexMax} tbl=({tc.moduleHandles},{tc.enumDefs},{tc.variantHandles}) gm={c.gas.gasModelVersion} sgp={c.gas.storageGasPrice} maxGas={c.gas.maxTxGas} execV={optU64Str c.limits.executionVersion}"

  IO.println "binaryConfig override:"
  let b102t := binaryConfig 102 (some true)
  let b102f := binaryConfig 102 (some false)
  let b102n := binaryConfig 102 none
  IO.println s!"  v102: none={b102n.deprecateGlobalStorageOps} true={b102t.deprecateGlobalStorageOps} false={b102f.deprecateGlobalStorageOps}"

  IO.println "verifierConfig signing:"
  let vn := verifierConfig 1 none
  let vsign := verifierConfig 1 (some ⟨100, 200, 300⟩)
  IO.println s!"  v1 none: depG={vn.deprecateGlobalStorageOps} addBorrow={vn.additionalBorrowChecks} regex={optU64Str vn.sanityCheckWithRegexReferenceSafety}"
  IO.println s!"  v1 sign: depG={vsign.deprecateGlobalStorageOps} addBorrow={vsign.additionalBorrowChecks} regex={optU64Str vsign.sanityCheckWithRegexReferenceSafety}"

  IO.println "gas cost tables & tiers:"
  let t1 := initialCostScheduleV1
  let r0 := t1.instructionTier 0
  let r3k := t1.instructionTier 3000
  let rBig := t1.instructionTier 1000000
  IO.println s!"  v1 instr(0)=({r0.mult},{optU64Str r0.next}) instr(3000)=({r3k.mult},{optU64Str r3k.next}) instr(1e6)=({rBig.mult},{optU64Str rBig.next})"
  for gm in [0:16] do
    let ct := costTableForVersion gm.toUInt64
    IO.println s!"  gm={gm}: tiers=({ct.instructionTiers.size},{ct.stackHeightTiers.size},{ct.stackSizeTiers.size}) oog={dontChargeBudgetOnStorageOog gm.toUInt64} legacyAbs={useLegacyAbstractSize gm.toUInt64} upg={chargeUpgrades gm.toUInt64} bump={bumpOnlyEnabled gm.toUInt64} nat701={nativeFunctionThresholdExceeded gm.toUInt64 701}"

  IO.println "computation buckets:"
  let buckets := computationBucket 5000000
  let bProbes : Array UInt64 := #[0, 1, 1000, 1001, 50000, 1000000, 5000000, 9999999]
  for i in [0:bProbes.size] do
    let p := bProbes[i]!
    IO.println s!"  cost({p}) -> {bucketCost buckets p}"

  IO.println "halfDigitsRounding:"
  let hCases : Array UInt64 := #[
    0, 1, 999, 1000, 1001, 1050, 1999, 20000, 20001, 20500, 29999,
    300000, 300001, 305500, 305501, 999999, 1000000, 1000001, 1005000, 1005001,
    1999999, 10000001, 100000001, 0xffffffffffffffff
  ]
  for i in [0:hCases.size] do
    let x := hCases[i]!
    IO.println s!"  round({x}) = {halfDigitsRounding x}"

  IO.println "checkLimitInRange:"
  IO.println s!"  (1, 100, 10000) -> {limitStr (checkLimitInRange 1 100 10000)}"
  IO.println s!"  (255, 100, 10000) -> {limitStr (checkLimitInRange 255 100 10000)}"
  IO.println s!"  (2550000, 100, 10000) -> {limitStr (checkLimitInRange 2550000 100 10000)}"
  IO.println s!"  (10000, 10000, 10000) -> {limitStr (checkLimitInRange 10000 10000 10000)}"

  IO.println "lookupFeature & nativeCost & derived:"
  IO.println s!"  package_upgrades: v1={optBoolStr (lookupFeature 1 "package_upgrades")} v3={optBoolStr (lookupFeature 3 "package_upgrades")}"
  IO.println s!"  enable_accumulators: v1={optBoolStr (lookupFeature 1 "enable_accumulators")} v142={optBoolStr (lookupFeature 142 "enable_accumulators")}"
  IO.println s!"  non-bool feature: {optBoolStr (lookupFeature 142 "zklogin_circuit_mode")}"
  IO.println s!"  bls_decode_g1: v1={optU64Str (nativeCost 1 "group_ops_bls12381_decode_g1_cost")} v41={optU64Str (nativeCost 41 "group_ops_bls12381_decode_g1_cost")} v70={optU64Str (nativeCost 70 "group_ops_bls12381_decode_g1_cost")}"
  IO.println s!"  clock_borrow: v141={optU64Str (nativeCost 141 "clock_borrow_cost_base")} v142={optU64Str (nativeCost 142 "clock_borrow_cost_base")}"
  IO.println s!"  newVmEnabled: v118={newVmEnabled 118} v119={newVmEnabled 119} allow: v137={enableAllowances 137} v138={enableAllowances 138}"
