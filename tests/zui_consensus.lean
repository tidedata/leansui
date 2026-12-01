import Sui.ConsensusTypes
import Sui.ConsensusDag
import Sui.ConsensusCommitter
import Sui.ConsensusCore

/-!
# Runnable Mysticeti DAG Consensus Test Suite (`leanc` + Lean 4.36.0)

Exercises committee thresholds, BLAKE2b-256 block digests, Ed25519 signing/verification,
`ThresholdClock`, `BlockManager` out-of-order suspension & cascading unsuspension,
Mysticeti direct commit / direct skip / indirect commit, deterministic `Linearizer`,
`CommitFinalizer` rejection voting, `LeaderScoring` / `LeaderSwapTable`, `validateBlock`,
and 4-node & 7-node multi-validator simulations (honest, silent leader, active Byzantine
equivocator, and delayed out-of-order delivery).
-/

open Sui.Consensus

def check (name : String) (cond : Bool) : IO Nat := do
  if cond then
    IO.println s!"PASS: {name}"
    return 0
  else
    IO.println s!"FAIL: {name}"
    return 1

def mkEqualCommittee (epoch : Epoch) (n : Nat) (withKeys : Bool) :
    ConsensusCommittee × Array ByteArray × Array ByteArray := Id.run do
  let mut seeds : Array ByteArray := Array.emptyWithCapacity n
  let mut pks : Array ByteArray := Array.emptyWithCapacity n
  let mut auths : Array AuthorityInfo := Array.emptyWithCapacity n
  for i in [0:n] do
    let s := simSeed i
    let pk := if withKeys then Ed25519.publicKey s else s
    seeds := seeds.push s
    pks := pks.push pk
    auths := auths.push ⟨1, pk⟩
  let c := match ConsensusCommittee.new epoch auths with
    | some c => c
    | none => ⟨epoch, auths, n.toUInt64⟩
  return (c, seeds, pks)

def mkFullRoundBlocks (c : ConsensusCommittee) (round : Round) (prevRefs : Array BlockRef)
    (ts : TimestampMs) (skipAuthor : Option AuthorityIndex) : Array VerifiedBlock := Id.run do
  let mut out : Array VerifiedBlock := #[]
  for i in [0:c.size] do
    let a := i.toUInt32
    let skip := match skipAuthor with
      | some sa => sa == a
      | none => false
    if skip then
      continue
    -- Place own ancestor at index 0, followed by all other ancestors.
    let mut ancs : Array BlockRef := #[]
    for r in prevRefs do
      if r.author == a then
        ancs := ancs.push r
    for r in prevRefs do
      if r.author != a then
        ancs := ancs.push r
    let blk : Block := ⟨c.epoch, round, a, ts + i.toUInt64, ancs,
      #[⟨("tx-" ++ toString round ++ "-" ++ toString i).toUTF8⟩], #[], #[], ByteArray.empty⟩
    out := out.push (makeVerifiedBlock blk)
  return out

def refsOf (bs : Array VerifiedBlock) : Array BlockRef := Id.run do
  let mut out : Array BlockRef := Array.emptyWithCapacity bs.size
  for b in bs do
    out := out.push b.ref
  return out

def main : IO Unit := do
  let mut fails : Nat := 0

  -- 1. Committee thresholds & StakeTracker deduplication
  let c4Tuple := mkEqualCommittee 1 4 true
  let c4 := c4Tuple.1
  let seeds4 := c4Tuple.2.1
  let pks4 := c4Tuple.2.2
  let c7 := (mkEqualCommittee 1 7 false).1
  let mainAuths : Array AuthorityInfo := #[⟨9997, zeroDigest⟩, ⟨1, zeroDigest⟩, ⟨1, zeroDigest⟩, ⟨1, zeroDigest⟩]
  let cMain : ConsensusCommittee := match ConsensusCommittee.new 1 mainAuths with
    | some c => c
    | none => c4
  let emptyComm := ConsensusCommittee.new 1 #[]
  let zeroComm := ConsensusCommittee.new 1 #[⟨0, zeroDigest⟩]
  let ovfComm := ConsensusCommittee.new 1 #[⟨0xFFFFFFFFFFFFFFFF, zeroDigest⟩, ⟨1, zeroDigest⟩]
  fails := fails + (← check "committee 4/7/10000 thresholds"
    (c4.quorumThreshold == 3 && c4.validityThreshold == 2 &&
     c7.quorumThreshold == 5 && c7.validityThreshold == 3 &&
     cMain.quorumThreshold == 6667 && cMain.validityThreshold == 3334 &&
     emptyComm.isNone && zeroComm.isNone && ovfComm.isNone))

  let st0 := StakeTracker.empty 4
  let st1 := st0.add c4 0
  let st2 := st1.add c4 0 -- duplicate author must not double-count
  let st3 := st2.add c4 1
  let st4 := st3.add c4 2
  fails := fails + (← check "StakeTracker deduplication & quorum"
    (st1.stake == 1 && st2.stake == 1 && !(c4.reachedQuorum st3.stake) && c4.reachedQuorum st4.stake))

  -- 2. Block digest & Ed25519 signing/verification
  let dag4Init := DagState.init c4 60 1000
  let gRefs4 := refsOf dag4Init.genesis
  let rawB1 : Block := ⟨1, 1, 0, 1100, gRefs4, #[⟨"hello-mysticeti".toUTF8⟩], #[], #[], ByteArray.empty⟩
  let signedB1 := signBlock seeds4[0]! pks4[0]! rawB1
  let vb1 := makeVerifiedBlock signedB1
  let sigMsg := blockSigningMessage rawB1
  let badSigB1 := { signedB1 with signature := signedB1.signature.set! 0 (signedB1.signature[0]! ^^^ 1) }
  let badAuthorB1 := { signedB1 with author := 1 }
  let mutatedB1 := { signedB1 with timestampMs := 1101 }
  fails := fails + (← check "BLAKE2b-256 digest & Ed25519 sign/verify"
    (vb1.digest.size == 32 && sigMsg.size == 35 &&
     sigMsg[0]! == 8 && sigMsg[1]! == 0 && sigMsg[2]! == 2 &&
     verifyBlockSig c4 signedB1 &&
     !(verifyBlockSig c4 badSigB1) &&
     !(verifyBlockSig c4 badAuthorB1) &&
     !(verifyBlockSig c4 mutatedB1)))

  -- 3. ThresholdClock
  let tc0 := ThresholdClock.init c4 0 0
  let t1 := tc0.addBlock c4 ⟨0, 0, zeroDigest⟩ 10
  let t2 := t1.1.addBlock c4 ⟨0, 0, zeroDigest⟩ 11 -- duplicate
  let t3 := t2.1.addBlock c4 ⟨0, 1, zeroDigest⟩ 12
  let t4 := t3.1.addBlock c4 ⟨0, 2, zeroDigest⟩ 13 -- reaches quorum 3 -> round 1
  let t5 := t4.1.addBlock c4 ⟨5, 3, zeroDigest⟩ 14 -- jump to round 5
  let t6 := t5.1.addBlock c4 ⟨4, 0, zeroDigest⟩ 15 -- stale round ignored
  fails := fails + (← check "ThresholdClock quorum advance & jump"
    (!t1.2 && !t2.2 && !t3.2 && t4.2 && t4.1.round == 1 &&
     t5.2 && t5.1.round == 5 && !t6.2 && t6.1.round == 5))

  -- 4. BlockManager out-of-order suspension & cascading unsuspension
  let c4Fast := (mkEqualCommittee 1 4 false).1
  let mut bmDag := DagState.init c4Fast 60 1000
  let r1Blocks := mkFullRoundBlocks c4Fast 1 (refsOf bmDag.genesis) 1100 none
  let r2Blocks := mkFullRoundBlocks c4Fast 2 (refsOf r1Blocks) 1200 none
  let r3Blocks := mkFullRoundBlocks c4Fast 3 (refsOf r2Blocks) 1300 none
  let mut bm := BlockManager.empty
  -- Feed round 3 first, then round 2: all 8 must be suspended!
  let bmS1 := bm.tryAcceptBlocks bmDag r3Blocks 1300
  bm := bmS1.1; bmDag := bmS1.2.1
  let acc1 := bmS1.2.2.1.size
  let suspAfterR3 := bm.suspendedCount
  let bmS2 := bm.tryAcceptBlocks bmDag r2Blocks 1200
  bm := bmS2.1; bmDag := bmS2.2.1
  let acc2 := bmS2.2.2.1.size
  let suspAfterR2 := bm.suspendedCount
  let missingCount := bm.missingBlocks.size
  -- Now feed round 1: cascade must unsuspend ALL 8 suspended blocks + accept 4 round-1 = 12 total!
  let bmS3 := bm.tryAcceptBlocks bmDag r1Blocks 1100
  bm := bmS3.1; bmDag := bmS3.2.1
  let acc3 := bmS3.2.2.1.size
  fails := fails + (← check "BlockManager out-of-order suspend & cascading unsuspend"
    (acc1 == 0 && suspAfterR3 == 4 && acc2 == 0 && suspAfterR2 == 8 &&
     missingCount == 4 && acc3 == 12 && bm.suspendedCount == 0 &&
     bmDag.highestAcceptedRound == 3))

  -- 5a. Direct Commit rule
  let ls4 := LeaderSchedule.init c4Fast .roundRobin 1
  let uc4 := UniversalCommitter.init ls4 true
  let bcR1 : BaseCommitter := ⟨3, 0, 1⟩ -- wave 0 leader round = 1, decision round = 3
  let leader1Slot : Slot := ⟨1, ls4.electLeader 1 0⟩
  let directCommitStatus := bcR1.tryDirectDecide bmDag leader1Slot
  let directDecided := uc4.decideLeaders bmDag ⟨0, 0⟩
  fails := fails + (← check "Mysticeti Direct Commit (round 1 via round 2 votes + round 3 certs)"
    (directCommitStatus.isCommit && directDecided.size == 1 &&
     match directDecided[0]! with
     | .commit blk isDir => isDir && blk.block.round == 1 && blk.block.author == leader1Slot.authority
     | .skip _ => false))

  -- 5b. Direct Skip rule (leader of round 1 = authority 1 is absent; round 2 blocks omit authority 1)
  let mut skipDag := DagState.init c4Fast 60 1000
  let skipR1 := mkFullRoundBlocks c4Fast 1 (refsOf skipDag.genesis) 1100 (some leader1Slot.authority)
  let skipR2 := mkFullRoundBlocks c4Fast 2 (refsOf skipR1) 1200 (some leader1Slot.authority)
  let skipR3 := mkFullRoundBlocks c4Fast 3 (refsOf skipR2) 1300 (some leader1Slot.authority)
  let mut skipBm := BlockManager.empty
  let sAcc1 := skipBm.tryAcceptBlocks skipDag skipR1 1100
  skipBm := sAcc1.1; skipDag := sAcc1.2.1
  let sAcc2 := skipBm.tryAcceptBlocks skipDag skipR2 1200
  skipBm := sAcc2.1; skipDag := sAcc2.2.1
  let sAcc3 := skipBm.tryAcceptBlocks skipDag skipR3 1300
  skipBm := sAcc3.1; skipDag := sAcc3.2.1
  let directSkipStatus := bcR1.tryDirectDecide skipDag leader1Slot
  fails := fails + (← check "Mysticeti Direct Skip (quorum blames absent round-1 leader)"
    (directSkipStatus.isSkip && Slot.beq directSkipStatus.slot leader1Slot))

  -- 5c. Indirect Commit rule:
  -- Round 1 leader L1 (author 1) gets 3 votes at round 2, ONLY 1 certifying block at round 3
  -- (other round-3 blocks cite round-1 ancestors instead so they don't certify L1 -> NOT enough direct support!).
  -- Then Round 4 leader L4 (author 0) cites that 1 certifying round-3 block and gets directly committed at round 6!
  let mut indDag := DagState.init c4Fast 60 1000
  let indR1 := mkFullRoundBlocks c4Fast 1 (refsOf indDag.genesis) 1100 none
  -- Build round 3: ONLY author 0 cites all round-2 blocks (forming a certificate for L1);
  -- authors 1, 2, 3 cite ONLY their own round-2 block + 2 round-2 blocks WITHOUT L1? Wait:
  -- to make authors 1, 2, 3 NOT certify L1, let's give round-2 authors 2 and 3 NO link to L1?
  -- Wait: if only 2 round-2 blocks omit L1, that's stake 2 (< quorum 3), so NOT direct skip!
  -- And if round-2 authors 0, 1, 2 DO cite L1 (3 votes -> quorum!), while round-2 author 3 omits L1,
  -- then at round 3:
  --   author 0 cites round-2 {0, 1, 2} -> 3 votes for L1 -> IS a certificate for L1!
  --   authors 1, 2, 3 cite round-2 {1, 2, 3} -> only 2 votes for L1 -> NOT certificates for L1!
  -- Result at round 3: support stake for L1 is 1 (< quorum 3), blame stake at round 2 is 1 (< quorum 3) -> UNDECIDED directly!
  -- Then at rounds 4, 5, 6 all 4 authors link normally (all citing round-3 author 0!), so round-4 leader L4
  -- directly commits at round 6 and its causal ancestors at round 3 include author 0's certificate -> INDIRECT COMMIT of L1!
  let mut indR2Custom : Array VerifiedBlock := #[]
  let indR1Refs := refsOf indR1
  for i in [0:4] do
    let a := i.toUInt32
    let mut ancs : Array BlockRef := #[]
    ancs := ancs.push indR1Refs[i]!
    for j in [0:4] do
      if j != i then
        -- author 3 omits leader 1 at round 1
        if !(i == 3 && j == 1) then
          ancs := ancs.push indR1Refs[j]!
    indR2Custom := indR2Custom.push (makeVerifiedBlock ⟨1, 2, a, 1200 + i.toUInt64, ancs, #[], #[], #[], ByteArray.empty⟩)
  let indR2Refs := refsOf indR2Custom
  let mut indR3Custom : Array VerifiedBlock := #[]
  -- Author 0 certifies L1 by referencing round-2 blocks 0, 1, 2 (3 votes for L1!)
  indR3Custom := indR3Custom.push (makeVerifiedBlock
    ⟨1, 3, 0, 1300, #[indR2Refs[0]!, indR2Refs[1]!, indR2Refs[2]!], #[], #[], #[], ByteArray.empty⟩)
  -- Authors 1, 2, 3 reference round-2 blocks {1, 2, 3} (only 2 votes for L1 -> NOT certificates!)
  indR3Custom := indR3Custom.push (makeVerifiedBlock
    ⟨1, 3, 1, 1301, #[indR2Refs[1]!, indR2Refs[2]!, indR2Refs[3]!], #[], #[], #[], ByteArray.empty⟩)
  indR3Custom := indR3Custom.push (makeVerifiedBlock
    ⟨1, 3, 2, 1302, #[indR2Refs[2]!, indR2Refs[1]!, indR2Refs[3]!], #[], #[], #[], ByteArray.empty⟩)
  indR3Custom := indR3Custom.push (makeVerifiedBlock
    ⟨1, 3, 3, 1303, #[indR2Refs[3]!, indR2Refs[1]!, indR2Refs[2]!], #[], #[], #[], ByteArray.empty⟩)
  let indR4 := mkFullRoundBlocks c4Fast 4 (refsOf indR3Custom) 1400 none
  let indR5 := mkFullRoundBlocks c4Fast 5 (refsOf indR4) 1500 none
  let indR6 := mkFullRoundBlocks c4Fast 6 (refsOf indR5) 1600 none
  let mut indBm := BlockManager.empty
  for batch in #[indR1, indR2Custom, indR3Custom, indR4, indR5, indR6] do
    let st := indBm.tryAcceptBlocks indDag batch 1500
    indBm := st.1; indDag := st.2.1
  let r1Direct := bcR1.tryDirectDecide indDag leader1Slot
  let indDecisions := uc4.decideLeaders indDag ⟨0, 0⟩
  let r1IndirectOk :=
    indDecisions.size >= 4 &&
    match indDecisions[0]! with
    | .commit blk isDir => (!isDir) && blk.block.round == 1 && blk.block.author == leader1Slot.authority
    | .skip _ => false
  fails := fails + (← check "Mysticeti Indirect Commit (round 1 undecided directly, committed via round 4 anchor)"
    (!(r1Direct.isDecided) && r1IndirectOk))

  -- 6. Linearizer determinism, causal topological order, deduplication & CommitFinalizer rejection votes
  let r1LeaderBlk := indR1[1]!
  let lin1 := linearizeCommit indDag r1LeaderBlk
  let linDag1 := lin1.1
  let emptySd : CommittedSubDag := ⟨⟨0, 0, zeroDigest⟩, #[], 0, ⟨0, zeroDigest⟩, zeroDigest, #[], 0, 0⟩
  let sd1 : CommittedSubDag := match lin1.2 with
    | some s => s
    | none => emptySd
  -- Check linearizeCommit on round 4 leader after round 1 is already committed: no duplicate blocks!
  let r4LeaderBlk := indR4[0]!
  let lin2 := linearizeCommit linDag1 r4LeaderBlk
  let sd2 : CommittedSubDag := match lin2.2 with
    | some s => s
    | none => emptySd
  let mut topoOk := true
  for i in [0:sd2.blocks.size] do
    if i + 1 < sd2.blocks.size then
      if !(BlockRef.lt sd2.blocks[i]!.ref sd2.blocks[i + 1]!.ref) then
        topoOk := false
    if BlockRef.beq sd2.blocks[i]!.ref r1LeaderBlk.ref then
      topoOk := false -- must not re-commit round-1 leader!
  let medEntries : Array TimedStake := #[⟨30, 1⟩, ⟨10, 1⟩, ⟨20, 1⟩, ⟨40, 1⟩]
  fails := fails + (← check "Linearizer topological order, deduplication & stake-weighted median"
    (sd1.blocks.size == 1 && sd1.commitRef.index == 1 &&
     sd2.blocks.size > 1 && sd2.commitRef.index == 2 &&
     sd2.previousCommitDigest == sd1.commitRef.digest &&
     topoOk && medianByStake medEntries 4 == 30))

  -- 7. CommitFinalizer rejection voting & clean accepted/rejected partition
  let targetBlk := makeVerifiedBlock ⟨1, 1, 0, 1100, gRefs4,
    #[⟨"tx0".toUTF8⟩, ⟨"tx1".toUTF8⟩, ⟨"tx2".toUTF8⟩, ⟨"tx3".toUTF8⟩], #[], #[], ByteArray.empty⟩
  let voteBlk0 := makeVerifiedBlock ⟨1, 2, 0, 1200, #[targetBlk.ref], #[], #[⟨targetBlk.ref, #[1, 3]⟩], #[], ByteArray.empty⟩
  let voteBlk1 := makeVerifiedBlock ⟨1, 2, 1, 1201, #[targetBlk.ref], #[], #[⟨targetBlk.ref, #[1, 2, 3]⟩], #[], ByteArray.empty⟩
  let voteBlk2 := makeVerifiedBlock ⟨1, 2, 2, 1202, #[targetBlk.ref], #[], #[⟨targetBlk.ref, #[1, 3]⟩], #[], ByteArray.empty⟩
  let testSd : CommittedSubDag :=
    ⟨voteBlk0.ref, #[targetBlk, voteBlk0, voteBlk1, voteBlk2], 1200,
     ⟨1, computeCommitDigest 1 zeroDigest 1200 voteBlk0.ref #[targetBlk.ref]⟩, zeroDigest, #[], 4, 0⟩
  let cf0 := CommitFinalizer.init c4Fast
  let cfRes := cf0.finalizeCommit testSd
  let cf1 := cfRes.1
  let fc1 := cfRes.2
  let p0 := fc1.partitions[0]!
  fails := fails + (← check "CommitFinalizer quorum rejection votes & accepted/rejected partition"
    (cf1.lastFinalizedIndex == 1 && cf1.finalizedCount == 1 &&
     fc1.subDag.acceptedTxCount == 2 && fc1.subDag.rejectedTxCount == 2 &&
     p0.acceptedIndices.size == 2 && p0.rejectedIndices.size == 2 &&
     p0.acceptedIndices[0]! == 0 && p0.acceptedIndices[1]! == 2 &&
     p0.rejectedIndices[0]! == 1 && p0.rejectedIndices[1]! == 3))

  -- 8. LeaderScoring & LeaderSwapTable
  let repScores : ReputationScores := ⟨#[0, 1, 2, 3], 1, 10⟩
  let swapTbl := LeaderSwapTable.build c4Fast 33 repScores
  let lsSwapped := ls4.updateSwapTable 33 repScores
  let scoring0 := ScoringSubdag.empty.addSubdag c4Fast sd1
  let scoring1 := scoring0.addSubdag c4Fast sd2
  let computedRep := scoring1.calculateScores c4Fast
  fails := fails + (← check "LeaderScoring & LeaderSwapTable bad-node swap"
    (swapTbl.goodNodes.size == 1 && swapTbl.goodNodes[0]! == 3 &&
     swapTbl.badNodes.size == 1 && swapTbl.isBad 0 &&
     swapTbl.swap 0 1 0 == 3 && swapTbl.swap 1 1 0 == 1 &&
     lsSwapped.electLeader 4 0 == 3 && computedRep.scores.size == 4))

  -- 9. Block validation (`validateBlock`) negative & positive checks
  let vOk := validateBlock c4 dag4Init signedB1 true true
  let vEpoch := validateBlock c4 dag4Init { signedB1 with epoch := 99 } false false
  let vGen := validateBlock c4 dag4Init { signedB1 with round := 0 } false false
  let vAuth := validateBlock c4 dag4Init { signedB1 with author := 9 } false false
  let vSig := validateBlock c4 dag4Init badSigB1 true false
  let vEmpty := validateBlock c4 dag4Init { signedB1 with ancestors := #[] } false false
  let vDup := validateBlock c4 dag4Init { signedB1 with ancestors := #[gRefs4[0]!, gRefs4[1]!, gRefs4[1]!] } false false
  let vLowStake := validateBlock c4 dag4Init { signedB1 with ancestors := #[gRefs4[0]!, gRefs4[1]!] } false false
  let vTs := validateBlock c4 dag4Init { signedB1 with timestampMs := 500 } false false
  let dagWithB1 := (dag4Init.acceptBlock vb1 1100).1
  let equivB1 := { signedB1 with transactions := #[⟨"conflict".toUTF8⟩] }
  let vEquiv := validateBlock c4 dagWithB1 equivB1 false true
  fails := fails + (← check "validateBlock positive & negative fault checks"
    (vOk.isOk && vEpoch.name == "wrong_epoch" && vGen.name == "genesis_block" &&
     vAuth.name == "invalid_author" && vSig.name == "invalid_signature" &&
     vEmpty.name == "empty_ancestors" && vDup.name == "duplicate_ancestor_author" &&
     vLowStake.name == "insufficient_parent_stake" && vTs.name == "non_monotonic_timestamp" &&
     vEquiv.name == "equivocation"))

  -- 10. Multi-validator simulations (4-node & 7-node, real Ed25519 signatures!)
  let sim4Honest := runSim ⟨4, 12, .honest, true, .roundRobin⟩
  IO.println s!"  sim4 honest (Ed25519): agree={sim4Honest.allHonestAgree} commits={sim4Honest.minCommits}..{sim4Honest.maxCommits} proposed={sim4Honest.totalBlocksProposed} txs={sim4Honest.finalizedTxsTotal}"
  fails := fails + (← check "4-node honest simulation (real Ed25519)"
    (sim4Honest.allHonestAgree && sim4Honest.commitDigestsMatch &&
     sim4Honest.minCommits >= 8 && sim4Honest.minCommits == sim4Honest.maxCommits))

  let sim4Stake := runSim ⟨4, 12, .honest, true, .stakeWeighted⟩
  IO.println s!"  sim4 stake-weighted (Ed25519): agree={sim4Stake.allHonestAgree} commits={sim4Stake.minCommits}..{sim4Stake.maxCommits}"
  fails := fails + (← check "4-node stake-weighted honest simulation (real Ed25519)"
    (sim4Stake.allHonestAgree && sim4Stake.commitDigestsMatch &&
     sim4Stake.minCommits >= 8 && sim4Stake.minCommits == sim4Stake.maxCommits))

  let sim4Silent := runSim ⟨4, 14, .silentLeader, true, .roundRobin⟩
  IO.println s!"  sim4 silent leader (f=1 < 4/3, Ed25519): agree={sim4Silent.allHonestAgree} honest={sim4Silent.honestCount} commits={sim4Silent.minCommits}..{sim4Silent.maxCommits}"
  fails := fails + (← check "4-node silent Byzantine leader simulation (real Ed25519)"
    (sim4Silent.allHonestAgree && sim4Silent.commitDigestsMatch &&
     sim4Silent.honestCount == 3 && sim4Silent.minCommits >= 6 &&
     sim4Silent.minCommits == sim4Silent.maxCommits))

  let sim4Equiv := runSim ⟨4, 12, .byzantineEquivocator, true, .roundRobin⟩
  IO.println s!"  sim4 Byzantine equivocator (f=1 < 4/3, Ed25519): agree={sim4Equiv.allHonestAgree} honest={sim4Equiv.honestCount} commits={sim4Equiv.minCommits}..{sim4Equiv.maxCommits}"
  fails := fails + (← check "4-node active Byzantine equivocator simulation (real Ed25519)"
    (sim4Equiv.allHonestAgree && sim4Equiv.commitDigestsMatch &&
     sim4Equiv.honestCount == 3 && sim4Equiv.minCommits >= 5 &&
     sim4Equiv.minCommits == sim4Equiv.maxCommits))

  let sim4Delayed := runSim ⟨4, 12, .delayedOutOfOrder, true, .roundRobin⟩
  IO.println s!"  sim4 delayed out-of-order (Ed25519): agree={sim4Delayed.allHonestAgree} commits={sim4Delayed.minCommits}..{sim4Delayed.maxCommits} maxSuspended={sim4Delayed.maxSuspendedObserved}"
  fails := fails + (← check "4-node delayed out-of-order BlockManager simulation (real Ed25519)"
    (sim4Delayed.allHonestAgree && sim4Delayed.commitDigestsMatch &&
     sim4Delayed.maxSuspendedObserved > 0 && sim4Delayed.minCommits >= 8 &&
     sim4Delayed.minCommits == sim4Delayed.maxCommits))

  let sim7Honest := runSim ⟨7, 10, .honest, true, .stakeWeighted⟩
  IO.println s!"  sim7 honest stake-weighted (Ed25519): agree={sim7Honest.allHonestAgree} commits={sim7Honest.minCommits}..{sim7Honest.maxCommits} proposed={sim7Honest.totalBlocksProposed}"
  fails := fails + (← check "7-node honest stake-weighted simulation (real Ed25519)"
    (sim7Honest.allHonestAgree && sim7Honest.commitDigestsMatch &&
     sim7Honest.minCommits >= 6 && sim7Honest.minCommits == sim7Honest.maxCommits))

  let sim7Silent := runSim ⟨7, 10, .silentLeader, true, .roundRobin⟩
  IO.println s!"  sim7 silent leader (f=1 < 7/3, Ed25519): agree={sim7Silent.allHonestAgree} honest={sim7Silent.honestCount} commits={sim7Silent.minCommits}..{sim7Silent.maxCommits}"
  fails := fails + (← check "7-node silent Byzantine leader simulation (real Ed25519)"
    (sim7Silent.allHonestAgree && sim7Silent.commitDigestsMatch &&
     sim7Silent.honestCount == 6 && sim7Silent.minCommits >= 5 &&
     sim7Silent.minCommits == sim7Silent.maxCommits))

  let sim7Equiv := runSim ⟨7, 10, .byzantineEquivocator, true, .roundRobin⟩
  IO.println s!"  sim7 Byzantine equivocator (f=1 < 7/3, Ed25519): agree={sim7Equiv.allHonestAgree} honest={sim7Equiv.honestCount} commits={sim7Equiv.minCommits}..{sim7Equiv.maxCommits}"
  fails := fails + (← check "7-node active Byzantine equivocator simulation (real Ed25519)"
    (sim7Equiv.allHonestAgree && sim7Equiv.commitDigestsMatch &&
     sim7Equiv.honestCount == 6 && sim7Equiv.minCommits >= 5 &&
     sim7Equiv.minCommits == sim7Equiv.maxCommits))

  if fails == 0 then
    IO.println "ALL ZUI MYSTICETI CONSENSUS TESTS PASSED!"
  else
    IO.println s!"FAILED {fails} TEST(S)!"
    IO.Process.exit 1
