import Sui.QuorumDriver
import Sui.RpcExec
import Encoding.Hex

/-!
Comprehensive runnable test suite for Workstream E (Wave 2):
- `Sui.QuorumDriver`: Deny List v2, Congestion Control, Pre-flight validation, and Stake-Weighted
  Validator Quorum Driver (BLS12-381 aggregation, duplicate rejection, Byzantine fault isolation,
  early abort at ≥ 3334 non-retriable stake, stake-weighted failover, and 4-validator E2E).
- `Sui.RpcExec`: Automatic Gas-Coin Selection (`selectGasCoins` incl. input exclusion & 256-cap),
  Gas Budget Estimation (`estimateGasBudget`), `SimulateTransaction` (`simulateWithGasSelection`),
  and `DevInspectTransactionBlock` (`devInspect` bypassing signatures + virtual sponsor gas coin
  + read-only store immutability).
-/

open Sui
open Sui.ValidatorKeys
open Sui.ValidatorAuthority
open Sui.QuorumDriver
open Sui.Exec
open Sui.RpcExec

def check (name : String) (cond : Bool) : IO Bool := do
  if cond then
    IO.println s!"PASS  {name}"
    return true
  else
    IO.println s!"FAIL  {name}"
    return false

def mkId (tag : String) : ByteArray :=
  Blake2b.hash256 tag.toUTF8

def main : IO Unit := do
  let mut allOk := true
  let seed := Blake2b.hash256 "zui-quorum-exec-test-seed-2026".toUTF8

  -- ==========================================================================
  -- 1. Deny List v2 Tests (Coin global pause, address deny, package deny, object deny)
  -- ==========================================================================
  let sender := mkId "alice"
  let bob := mkId "bob"
  let pkgGood := mkId "pkg-good"
  let pkgBad := mkId "pkg-bad"
  let objGood := mkId "obj-good"
  let objBad := mkId "obj-bad"
  let usdcType := "0000000000000000000000000000000000000000000000000000000000000002::usdc::USDC"
  let eurcType := "0000000000000000000000000000000000000000000000000000000000000002::eurc::EURC"

  let dl := DenyList.empty
    |>.addPackage pkgBad
    |>.addObject objBad
    |>.addCoinRule ⟨usdcType, true, #[]⟩
    |>.addCoinRule ⟨eurcType, false, #[bob]⟩

  let cleanInp : DenyCheckInput :=
    ⟨sender, sender, #[pkgGood], #[objGood], #[⟨eurcType, sender⟩], false, false, false⟩
  let pausedCoinInp : DenyCheckInput :=
    ⟨sender, sender, #[pkgGood], #[objGood], #[⟨usdcType, sender⟩], false, false, false⟩
  let deniedAddrCoinInp : DenyCheckInput :=
    ⟨sender, sender, #[pkgGood], #[objGood], #[⟨eurcType, bob⟩], false, false, false⟩
  let deniedPkgInp : DenyCheckInput :=
    ⟨sender, sender, #[pkgGood, pkgBad], #[objGood], #[], false, false, false⟩
  let deniedObjInp : DenyCheckInput :=
    ⟨sender, sender, #[pkgGood], #[objGood, objBad], #[], false, false, false⟩

  let denyOk :=
    (checkDenyList dl cleanInp).isNone &&
    (match checkDenyList dl pausedCoinInp with | some (.coinGloballyPaused ct) => ct == usdcType | _ => false) &&
    (match checkDenyList dl deniedAddrCoinInp with | some (.coinAddressDenied ct a) => ct == eurcType && a == bob | _ => false) &&
    (match checkDenyList dl deniedPkgInp with | some (.deniedPackage p) => p == pkgBad | _ => false) &&
    (match checkDenyList dl deniedObjInp with | some (.deniedObject o) => o == objBad | _ => false)
  allOk := (← check "deny_list_v2_coin_pause_addr_pkg_obj" denyOk) && allOk

  -- ==========================================================================
  -- 2. Shared-Object Congestion Control Tests
  -- ==========================================================================
  let sh1 := mkId "shared-pool-1"
  let sh2 := mkId "shared-pool-2"
  let ct0 := CongestionTracker.init 10 1000000
  let (v1, ct1) := recordExecution ct0 #[sh1, sh2] 600000 1000
  let (v2, ct2) := recordExecution ct1 #[sh1] 400000 1200
  let (v3, ct3) := recordExecution ct2 #[sh1] 1 2500
  -- After commit reset, cost is cleared to 0, tx passes, and clearing price was tracked
  let ctReset := ct3.resetCommit 11
  let (v4, ct4) := recordExecution ctReset #[sh1] 500000 3000
  let congOk :=
    v1.isAllowed && ct1.costOf sh1 == 600000 && ct1.costOf sh2 == 600000 &&
    v2.isAllowed && ct2.costOf sh1 == 1000000 &&
    !(v3.isAllowed) && ct3.costOf sh1 == 1000000 &&
    (match ct3.suggestedGasPrice #[sh1] with | some p => p == 2500 | none => false) &&
    ctReset.costOf sh1 == 0 && ctReset.costOf sh2 == 0 &&
    v4.isAllowed && ct4.costOf sh1 == 500000
  allOk := (← check "congestion_control_budget_cap_defer_and_commit_reset" congOk) && allOk

  -- ==========================================================================
  -- 3. Pre-flight Validation (`precheckTx`)
  -- ==========================================================================
  let userKp := Ed25519KeyPair.fromSeed (Blake2b.hash256 (seed ++ "user-1".toUTF8))
  let userAddr := suiAddressOfEd25519 userKp.pubkey
  let gasCoinId := mkId "user-gas-coin-1"
  let gasCoinDig := mkId "user-gas-coin-1-dig"
  let inObjId := mkId "user-input-obj-1"
  let inObjDig := mkId "user-input-obj-1-dig"
  let txBcs := buildSimpleTransferTxBcs userAddr #[(gasCoinId, 5, gasCoinDig)] 1000 5000000 "precheck-tx".toUTF8
  let userSig := signUserTxEd25519 userKp txBcs
  let badUserSig := userSig.set! 10 (userSig[10]! ^^^ 0xFF)
  let knownObjs : Array InputObjectState := #[
    ⟨gasCoinId, 5, gasCoinDig, some 10000000, false⟩,
    ⟨inObjId, 2, inObjDig, none, false⟩
  ]
  let pcfg := { PrecheckConfig.defaultFor 0 1000 with denyList := dl }
  let goodReq : PrecheckTxRequest :=
    ⟨0, txBcs, #[userSig], userAddr, userAddr, 1000, 5000000,
     #[⟨gasCoinId, 5, gasCoinDig⟩], 0, #[⟨inObjId, 2, inObjDig⟩], #[sh2],
     cleanInp, 200000, true⟩
  let preOk :=
    (precheckTx pcfg knownObjs ct1 goodReq).isOk &&
    (match precheckTx pcfg knownObjs ct1 { goodReq with epoch := 1 } with | .err (.epochMismatch 0 1) => true | _ => false) &&
    (match precheckTx pcfg knownObjs ct1 { goodReq with gasPrice := 999 } with | .err (.gasPriceUnderRgp 1000 999) => true | _ => false) &&
    (match precheckTx pcfg knownObjs ct1 { goodReq with gasBudget := 500 } with | .err (.gasBudgetTooLow 2000 500) => true | _ => false) &&
    (match precheckTx pcfg knownObjs ct1 { goodReq with gasBudget := 20000000 } with | .err (.insufficientGasBalance 20000000 10000000) => true | _ => false) &&
    (match precheckTx pcfg knownObjs ct1 { goodReq with userSignatures := #[badUserSig] } with | .err (.invalidUserSignature _) => true | _ => false) &&
    (match precheckTx pcfg knownObjs ct1 { goodReq with ownedInputs := #[⟨inObjId, 1, inObjDig⟩] } with | .err (.inputObjectStaleVersion _ 2 1) => true | _ => false) &&
    (match precheckTx pcfg knownObjs ct1 { goodReq with denyInput := deniedPkgInp } with | .err (.denied (.deniedPackage _)) => true | _ => false) &&
    (match precheckTx pcfg knownObjs ct2 { goodReq with sharedInputs := #[sh1], estimatedTxCost := 100 } with | .err (.congested _) => true | _ => false) &&
    -- Address-balance gas reservation passes when payment is empty & balance covers budget
    (precheckTx pcfg knownObjs ct1 { goodReq with gasPayment := #[], addressBalanceGasAvailable := 8000000 }).isOk
  allOk := (← check "preflight_validation_all_checks_and_addr_balance_gas" preOk) && allOk

  -- ==========================================================================
  -- 4. Stake-Weighted Validator Quorum Driver (weighted selection, dup, Byzantine, early-abort, failover, E2E BLS)
  -- ==========================================================================
  let ks0 := ValidatorKeySet.derive seed 0
  let ks1 := ValidatorKeySet.derive seed 1
  let ks2 := ValidatorKeySet.derive seed 2
  let ks3 := ValidatorKeySet.derive seed 3
  -- Unequal stakes summing to 10,000 so we test stake-weighted priority selection too!
  let rawKeys := #[ks0.authorityName, ks1.authorityName, ks2.authorityName, ks3.authorityName]
  let rawStakes : Array UInt64 := #[1500, 3500, 2000, 3000]
  let commRes := Committee.new 0 rawKeys rawStakes
  let comm := commRes.committee

  -- Verify stake-weighted selection orders strictly by descending stake!
  let drvSel0 := QuorumDriverState.init comm txBcs
  let (top2, drvSel1) := submit drvSel0 2
  let (next2, _) := submit drvSel1 2
  let weightedSelOk :=
    commRes.err == 0 && top2.size == 2 && next2.size == 2 &&
    comm.stakes[top2[0]!]! == 3500 && comm.stakes[top2[1]!]! == 3000 &&
    comm.stakes[next2[0]!]! == 2000 && comm.stakes[next2[1]!]! == 1500
  allOk := (← check "quorum_driver_stake_weighted_validator_selection" weightedSelOk) && allOk

  -- Map sorted committee indices back to each ValidatorKeySet and initialize AuthorityGates
  let allKs := #[ks0, ks1, ks2, ks3]
  let mut gates : Array AuthorityGate := #[]
  for ci in [0:comm.keys.size] do
    let pk := comm.keys[ci]!
    let mut matchedKs := ks0
    for k in allKs do
      if k.authorityName == pk then matchedKs := k
    gates := gates.push (AuthorityGate.init 0 ci 1000 matchedKs)

  let txSub : TxSubmission := ⟨0, txBcs, #[userSig], 1000, #[⟨inObjId, 2⟩]⟩

  -- Test duplicate vote rejection + Byzantine invalid BLS sig ignored + quorum at >= 6667
  let mut dMan := QuorumDriverState.init comm txBcs
  let (initBatch, dMan1) := submit dMan 3
  dMan := dMan1
  -- Get real votes from all 4 gates
  let mut votes : Array TxVote := #[]
  for ci in [0:4] do
    match (gates[ci]!).submitTx txSub with
    | .voted v _ _ => votes := votes.push v
    | .rejected _ _ => allOk := false

  -- Deliver Byzantine corrupted vote from initBatch[0] -> must NOT increase validStake!
  let v0 := votes[initBatch[0]!]!
  let badV0 : TxVote := { v0 with signature := v0.signature.set! 3 (v0.signature[3]! ^^^ 0xAA) }
  let (rByz, dMan2) := onVoteReply dMan badV0 true
  let byzIgnoredOk := dMan2.validStake == 0 && dMan2.byzantineStake == comm.stakes[initBatch[0]!]! &&
                      (match rByz with | .needsFailover _ _ nxt => nxt.size == 1 | _ => false)

  -- Deliver valid vote from initBatch[1] (3000) and then DUPLICATE vote from initBatch[1] -> no double-count!
  let v1 := votes[initBatch[1]!]!
  let (_, dMan3) := onVoteReply dMan2 v1 true
  let stakeAfter1 := dMan3.validStake
  let (_, dMan3Dup) := onVoteReply dMan3 v1 true
  let dupRejectedOk := dMan3Dup.validStake == stakeAfter1 && dMan3Dup.validSigners.size == 1
  allOk := (← check "quorum_driver_byzantine_ignored_and_duplicate_rejected" (byzIgnoredOk && dupRejectedOk)) && allOk

  -- Test early abort immediately at nonRetriableStake >= 3334 (top validator has 3500 >= 3334!)
  let dAbort0 := QuorumDriverState.init comm txBcs
  let (rAbort, dAbort1) := onErrorReply dAbort0 top2[0]! (.objectLocked inObjId (mkId "other-tx"))
  let earlyAbortOk :=
    dAbort1.aborted && dAbort1.nonRetriableStake == 3500 &&
    (match rAbort with | .abortedNonRetriable st errs => st >= validityThreshold && errs.size == 1 | _ => false)
  allOk := (← check "quorum_driver_early_abort_at_3334_non_retriable_stake" earlyAbortOk) && allOk

  -- Test end-to-end 4-validator BLS quorum submission (with 1 validator timing out -> failover -> certified + effects certified!)
  -- Equal-stake committee (2500 each) so 3 of 4 reach 7500 >= 6667 even after 1 timeout failover!
  let eqComm := (Committee.new 0 rawKeys #[2500, 2500, 2500, 2500]).committee
  let mut eqGates : Array AuthorityGate := #[]
  for ci in [0:eqComm.keys.size] do
    let pk := eqComm.keys[ci]!
    let mut matchedKs := ks0
    for k in allKs do
      if k.authorityName == pk then matchedKs := k
    eqGates := eqGates.push (AuthorityGate.init 0 ci 1000 matchedKs)
  let effectsBcs := encodeMinimalEffectsV2 0 ⟨1000, 500, 0, 0⟩ (Sui.ValidatorAuthority.txDataDigest txBcs) 6
  let e2eFailover := runInProcessQuorumSubmission eqComm eqGates txSub effectsBcs (some 1) none
  let e2eByzantine := runInProcessQuorumSubmission eqComm eqGates txSub effectsBcs none (some 0)
  let e2eOk :=
    e2eFailover.ok && e2eFailover.certBlsVerified && e2eFailover.effectsBlsVerified &&
    e2eFailover.validStake == 7500 && e2eFailover.retriableStake == 2500 &&
    e2eByzantine.ok && e2eByzantine.certBlsVerified && e2eByzantine.effectsBlsVerified &&
    e2eByzantine.validStake == 7500 && e2eByzantine.byzantineStake == 2500
  allOk := (← check "quorum_driver_4validator_bls_e2e_failover_and_byzantine" e2eOk) && allOk

  -- ==========================================================================
  -- 5. Automatic Gas-Coin Selection (`selectGasCoins`) & Budget Estimation (`estimateGasBudget`)
  -- ==========================================================================
  let cId1 := mkId "coin-1"
  let cId2 := mkId "coin-2"
  let cId3 := mkId "coin-3"
  let cId4 := mkId "coin-4"
  let cOther := mkId "coin-other"
  let sampleCoins : Array OwnedGasCoin := #[
    ⟨cId1, 1, mkId "d1", userAddr, 1000000⟩,
    ⟨cId2, 1, mkId "d2", userAddr, 5000000⟩, -- largest, will test excluding it!
    ⟨cId3, 1, mkId "d3", userAddr, 3000000⟩,
    ⟨cId3, 1, mkId "d3", userAddr, 3000000⟩, -- duplicate entry must be deduplicated!
    ⟨cId4, 1, mkId "d4", userAddr, 2500000⟩,
    ⟨cOther, 1, mkId "do", bob, 99999999⟩    -- belongs to bob, must be ignored!
  ]
  -- Without exclusion, budget 4_000_000 selects only cId2 (5_000_000) -> minimal count = 1!
  let selMinOk := match selectGasCoins userAddr sampleCoins #[] 4000000 256 with
    | .ok s => s.coins.size == 1 && s.coins[0]!.objectId == cId2 && s.totalBalance == 5000000
    | .err _ => false
  -- With cId2 excluded as non-gas input, budget 5_000_000 selects cId3 (3M) + cId4 (2.5M) = 5.5M!
  let selExclOk := match selectGasCoins userAddr sampleCoins #[cId2] 5000000 256 with
    | .ok s => s.coins.size == 2 && s.coins[0]!.objectId == cId3 && s.coins[1]!.objectId == cId4 && s.totalBalance == 5500000
    | .err _ => false
  -- Insufficient balance rejected (sender's unique total is 11.5M; requesting 20M fails despite bob's 99M)
  let selInsuffOk := match selectGasCoins userAddr sampleCoins #[] 20000000 256 with
    | .err (.insufficientGasBalance 20000000 11500000) => true
    | _ => false
  -- Hard 256-coin cap test: 260 coins of 1000 each -> budget 256_000 succeeds with 256 coins; budget 257_000 fails with maxCoinsExceeded 256!
  let mut manyCoins : Array OwnedGasCoin := Array.emptyWithCapacity 260
  for i in [0:260] do
    let cid := Blake2b.hash256 (Fast.push32 "many-coin".toUTF8 i.toUInt64)
    manyCoins := manyCoins.push ⟨cid, 1, cid, userAddr, 1000⟩
  let selCapOk :=
    (match selectGasCoins userAddr manyCoins #[] 256000 500 with
     | .ok s => s.coins.size == 256 && s.totalBalance == 256000
     | .err _ => false) &&
    (match selectGasCoins userAddr manyCoins #[] 257000 500 with
     | .err (.maxCoinsExceeded 256 257000 256000) => true
     | _ => false)
  allOk := (← check "select_gas_coins_minimal_exclusion_dedup_insuff_and_256cap"
    (selMinOk && selExclOk && selInsuffOk && selCapOk)) && allOk

  let estCfg := defaultGasEstimateConfig 1000 2000 50000000000
  let estLow := estimateGasBudget estCfg ⟨0, 0, 0, 0⟩ 0
  let estMid := estimateGasBudget estCfg ⟨1000000, 2000000, 500000, 5000⟩ 2
  let estHigh := estimateGasBudget estCfg ⟨60000000000, 1000000000, 0, 0⟩ 0
  let estOk :=
    estLow >= estCfg.minGasBudget && estLow <= estCfg.maxGasBudget &&
    estMid >= estCfg.minGasBudget && estMid <= estCfg.maxGasBudget && estMid > 2500000 &&
    estHigh == estCfg.maxGasBudget
  allOk := (← check "estimate_gas_budget_bounds_and_margin" estOk) && allOk

  -- ==========================================================================
  -- 6. `SimulateTransaction` (`simulateWithGasSelection`) & `DevInspectTransactionBlock` (`devInspect`)
  -- ==========================================================================
  let chk0 ← IO.FS.readBinFile "tests/fixtures/chk/0.chk"
  let simCoinBig := mkId "sim-gas-coin-big"
  let simCoinInput := mkId "sim-input-coin"
  let simCoinSmall := mkId "sim-gas-coin-small"
  let snap0 := StoreSnapshot.init 141 100 1700000000000 1000
    |>.withPackagesFromCheckpoint chk0
    |>.addGasCoin simCoinBig userAddr 1 500000000 988000
    |>.addGasCoin simCoinInput userAddr 1 800000000 988000
    |>.addGasCoin simCoinSmall userAddr 1 50000000 988000
  let inputCoinRaw := match snap0.objs.get simCoinInput 1 with | some r => r | none => ByteArray.empty
  let inputCoinRef : ObjRef := ⟨simCoinInput, 1, Sui.Exec.objDigest inputCoinRaw⟩

  -- Build a real PTB: SplitCoins(inputCoin, [100_000_000]) -> TransferObjects([Result(0)], bob)
  let amtBcs := Fast.push64 ByteArray.empty 100000000
  let ptSplitTransfer : ProgrammableTransaction :=
    ⟨#[.object (.immOrOwned inputCoinRef), .pure amtBcs, .pure bob],
     #[.splitCoins (.input 0) #[.input 1],
       .transferObjects #[.result 0] (.input 2)]⟩

  -- SimulateTransaction with automatic gas-coin selection (omitted gasPayment & gasBudget!)
  -- Note: simCoinInput (800M) is larger than simCoinBig (500M), so auto-selection MUST exclude
  -- simCoinInput and pick simCoinBig!
  let simReq : SimulateRequest :=
    ⟨ByteArray.empty, userAddr, some ptSplitTransfer, none, none, none, #[], true, true, #[]⟩
  let (simOut, snapAfterSim) := simulateOnStore snap0 simReq
  let bobCredited := Id.run do
    for bc in simOut.balanceChanges do
      if bc.owner == bob && !bc.isNegative && bc.magnitude == 100000000 then
        return true
    return false
  let simOk :=
    simOut.ok && simOut.status.isSuccess &&
    simOut.selectedGasCoins.size == 1 &&
    simOut.selectedGasCoins[0]!.objectId == simCoinBig &&
    simOut.estimatedGasBudget >= snap0.minGasBudget &&
    simOut.estimatedGasBudget <= snap0.maxGasBudget &&
    simOut.returnValues.size == 2 &&
    simOut.returnValues[0]!.returnValues.size == 1 &&
    bobCredited &&
    -- Verify committed store snapshot is completely unchanged after simulation!
    snapAfterSim.ownedCoins.size == snap0.ownedCoins.size &&
    (snapAfterSim.objs.get mockGasCoinId 1).isNone &&
    (match snapAfterSim.objs.get simCoinBig 1 with
     | some r => match ObjectView.parse r with
       | some v => match v.coinBalance with | some b => b == 500000000 | none => false
       | none => false
     | none => false)
  allOk := (← check "simulate_with_auto_gas_selection_real_ptb_and_immutability" simOk) && allOk

  -- Verify Deny List v2 blocks SimulateTransaction
  let snapDenied := snap0.withDenyList (DenyList.empty.addObject simCoinInput)
  let simDeniedOut := simulateWithGasSelection snapDenied simReq
  allOk := (← check "simulate_rejects_denied_object" (!simDeniedOut.ok)) && allOk

  -- DevInspectTransactionBlock: NO user signature, EMPTY gasPayment -> synthesizes virtual sponsor gas coin!
  let devReq : DevInspectRequest :=
    ⟨userAddr, ptSplitTransfer, none, none, none, #[]⟩
  let (devOut, snapAfterDev) := devInspectOnStore snap0 devReq
  -- Also test DevInspect with a dummy non-existent gas coin ref -> still falls back to virtual gas coin!
  let devDummyReq : DevInspectRequest :=
    ⟨userAddr, ptSplitTransfer, some 1000, some 10000000, some bob, #[⟨mkId "dummy-gas", 1, mkId "dummy-dig"⟩]⟩
  let devDummyOut := devInspect snap0 devDummyReq
  let devOk :=
    devOut.ok && devOut.status.isSuccess && devOut.usedVirtualGasCoin &&
    devOut.results.size == 2 && devOut.results[0]!.returnValues.size == 1 &&
    devOut.gasUsed.computationCost > 0 &&
    devDummyOut.ok && devDummyOut.status.isSuccess && devDummyOut.usedVirtualGasCoin &&
    -- Verify committed store snapshot is bit-for-bit unchanged (no mock coin leaked, balances unchanged!)
    (snapAfterDev.objs.get mockGasCoinId 1).isNone &&
    snapAfterDev.ownedCoins.size == 3 &&
    (match snapAfterDev.objs.get simCoinInput 1 with
     | some r => r == inputCoinRaw
     | none => false)
  allOk := (← check "dev_inspect_no_sig_virtual_gas_coin_and_store_unchanged" devOk) && allOk

  -- DevInspect with real MoveCall into 0x2::coin::split + MakeMoveVec + 0x2::transfer::public_transfer
  -- bypassing user signatures and spending directly from the synthesized virtual sponsor gas coin!
  let ptMoveCall : ProgrammableTransaction :=
    ⟨#[.pure (Fast.push64 ByteArray.empty 777000), .pure bob],
     #[.moveCall idSuiFramework "coin" "split" #[suiCoinTypeTagBcs] #[.gasCoin, .input 0],
       .makeMoveVec (some (ByteArray.empty.push 2)) #[.input 0],
       .moveCall idSuiFramework "transfer" "public_transfer" #[gasCoinTypeTagBcs] #[.result 0, .input 1]]⟩
  let (devMoveOut, snapAfterMove) := devInspectOnStore snap0 ⟨userAddr, ptMoveCall, none, none, none, #[]⟩
  let devMoveOk :=
    devMoveOut.ok && devMoveOut.status.isSuccess && devMoveOut.usedVirtualGasCoin &&
    devMoveOut.results.size == 3 &&
    devMoveOut.results[0]!.returnValues.size == 1 &&
    devMoveOut.results[1]!.returnValues.size == 1 &&
    devMoveOut.writtenObjects.size == 2 &&
    (snapAfterMove.objs.get mockGasCoinId 1).isNone
  allOk := (← check "dev_inspect_real_0x2_movecall_and_makemovevec" devMoveOk) && allOk

  if allOk then
    IO.println "ALL ZUI QUORUM & RPC EXEC TESTS PASSED"
  else
    IO.println "SOME ZUI QUORUM & RPC EXEC TESTS FAILED"
    IO.Process.exit 1
