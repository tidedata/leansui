import Sui.ConsensusTypes
import Sui.ConsensusDag
import Sui.ConsensusCommitter

/-!
# Mysticeti Consensus Core State Machine & Multi-Validator Simulator

Implements:
* `BlockVerdict` & `validateBlock` (`zui/src/consensus/verifier.zig`): full block validation
  checking epoch, non-genesis round, author bounds, Ed25519 signature, ancestor bounds/order/
  uniqueness/genesis-match, `≥ quorumThreshold` round-`(r-1)` parent stake, timestamp monotonicity,
  and optional equivocation rejection.
* `ConsensusCore` (`zui/src/consensus/core.zig`): sans-I/O validator state machine combining
  `BlockManager`, `DagState`, `ThresholdClock`, `LeaderSchedule`, `UniversalCommitter`,
  `Linearizer`, `CommitFinalizer`, and `ScoringSubdag`. Enforces an own-proposal round watermark
  so an honest validator never equivocates.
* `runSim` (`zui/src/consensus/sim.zig`): deterministic multi-validator network simulator supporting
  honest execution, silent Byzantine leader (`f < n/3`), active Byzantine equivocator sending
  conflicting blocks to split validator halves, and delayed out-of-order delivery exercising
  `BlockManager` suspension & cascading unsuspension.
-/

namespace Sui.Consensus

-- ------------------------------------------------------------------ block validation

/-- Outcome of `validateBlock` (exact peer-fault classification). -/
inductive BlockVerdict where
  | ok
  | wrongEpoch
  | genesisBlock
  | invalidAuthor
  | invalidSignature
  | emptyAncestors
  | tooManyAncestors
  | invalidAncestorAuthor
  | invalidAncestorPosition
  | invalidAncestorRound
  | invalidGenesisAncestor
  | duplicateAncestorAuthor
  | insufficientParentStake
  | nonMonotonicTimestamp
  | equivocation
  deriving Inhabited

def BlockVerdict.isOk (v : BlockVerdict) : Bool :=
  match v with
  | .ok => true
  | _ => false

def BlockVerdict.name (v : BlockVerdict) : String :=
  match v with
  | .ok => "ok"
  | .wrongEpoch => "wrong_epoch"
  | .genesisBlock => "genesis_block"
  | .invalidAuthor => "invalid_author"
  | .invalidSignature => "invalid_signature"
  | .emptyAncestors => "empty_ancestors"
  | .tooManyAncestors => "too_many_ancestors"
  | .invalidAncestorAuthor => "invalid_ancestor_author"
  | .invalidAncestorPosition => "invalid_ancestor_position"
  | .invalidAncestorRound => "invalid_ancestor_round"
  | .invalidGenesisAncestor => "invalid_genesis_ancestor"
  | .duplicateAncestorAuthor => "duplicate_ancestor_author"
  | .insufficientParentStake => "insufficient_parent_stake"
  | .nonMonotonicTimestamp => "non_monotonic_timestamp"
  | .equivocation => "equivocation"

/-- Validates an incoming consensus `Block` against committee `c` and local `dag`.
Checks epoch, round > 0, author bounds, Ed25519 signature (when `checkSig`), ancestor shape,
parent stake quorum at `round - 1`, timestamp monotonicity against known ancestors, and optional
slot equivocation rejection. -/
def validateBlock (c : ConsensusCommittee) (dag : DagState) (b : Block)
    (checkSig : Bool) (rejectEquivocation : Bool) : BlockVerdict := Id.run do
  if b.epoch != c.epoch then
    return .wrongEpoch
  if b.round == genesisRound then
    return .genesisBlock
  if !(c.isValidIndex b.author) then
    return .invalidAuthor
  if checkSig then
    if !(verifyBlockSig c b) then
      return .invalidSignature
  if b.ancestors.size == 0 then
    return .emptyAncestors
  if b.ancestors.size > c.size then
    return .tooManyAncestors
  let mut seen : Array Bool := Array.replicate c.size false
  let mut parentStake : Stake := 0
  let mut maxParentTs : TimestampMs := 0
  let parentRound := b.round - 1
  for i in [0:b.ancestors.size] do
    let a := b.ancestors[i]!
    if !(c.isValidIndex a.author) then
      return .invalidAncestorAuthor
    if (i == 0 && a.author != b.author) || (i > 0 && a.author == b.author) then
      return .invalidAncestorPosition
    if a.round >= b.round then
      return .invalidAncestorRound
    if a.round == genesisRound then
      if !(dag.containsBlock a) then
        return .invalidGenesisAncestor
    let ai := a.author.toNat
    if seen[ai]! then
      return .duplicateAncestorAuthor
    seen := seen.set! ai true
    if a.round == parentRound then
      parentStake := parentStake + c.stakeOf a.author
    match dag.getBlock a with
    | some pb =>
      if pb.block.timestampMs > maxParentTs then
        maxParentTs := pb.block.timestampMs
    | none => pure ()
  if !(c.reachedQuorum parentStake) then
    return .insufficientParentStake
  if b.timestampMs < maxParentTs then
    return .nonMonotonicTimestamp
  if rejectEquivocation then
    let digest := computeBlockDigest b
    let existing := dag.blocksAtSlot b.slot
    for eb in existing do
      if eb.digest != digest then
        return .equivocation
  return .ok

-- ------------------------------------------------------------------ ConsensusCore state machine

/-- Outputs emitted by one step of `ConsensusCore`. -/
structure CoreOutput where
  accepted : Array VerifiedBlock
  missing : Array BlockRef
  proposed : Array VerifiedBlock
  committed : Array CommittedSubDag
  finalized : Array FinalizedCommit
  deriving Inhabited

def CoreOutput.empty : CoreOutput := ⟨#[], #[], #[], #[], #[]⟩

/-- Sans-I/O Mysticeti validator core state machine. -/
structure ConsensusCore where
  ownIndex : AuthorityIndex
  seed : ByteArray
  publicKey : ByteArray
  dag : DagState
  blockManager : BlockManager
  schedule : LeaderSchedule
  committer : UniversalCommitter
  finalizer : CommitFinalizer
  scoring : ScoringSubdag
  lastDecidedLeader : Slot
  lastProposedRound : Round
  verifySignatures : Bool
  commitsPerSchedule : Nat
  pendingTxs : Array ConsensusTx
  pendingTxVotes : Array BlockTxVotes
  deriving Inhabited

def ConsensusCore.init (c : ConsensusCommittee) (ownIndex : AuthorityIndex)
    (seed : ByteArray) (publicKey : ByteArray) (mode : ElectionMode)
    (numLeaders : UInt32) (verifySigs : Bool) (gcDepth : Round)
    (commitsPerSchedule : Nat) (epochStartMs : TimestampMs) : ConsensusCore :=
  let dag := DagState.init c gcDepth epochStartMs
  let sched := LeaderSchedule.init c mode numLeaders
  let comm := UniversalCommitter.init sched true
  let fin := CommitFinalizer.init c
  ⟨ownIndex, seed, publicKey, dag, BlockManager.empty, sched, comm, fin,
    ScoringSubdag.empty, ⟨genesisRound, 0⟩, genesisRound, verifySigs,
    commitsPerSchedule, #[], #[]⟩

def ConsensusCore.submitTx (core : ConsensusCore) (tx : ConsensusTx) : ConsensusCore :=
  { core with pendingTxs := core.pendingTxs.push tx }

def ConsensusCore.submitTxRejectVote (core : ConsensusCore) (tv : BlockTxVotes) : ConsensusCore :=
  { core with pendingTxVotes := core.pendingTxVotes.push tv }

/-- Gathers own ancestor (index 0) and peer highest blocks strictly below `targetRound`.
Returns `(ancestors, maxAncestorTs, parentRoundStake)`. -/
def ConsensusCore.gatherAncestors (core : ConsensusCore) (targetRound : Round) :
    Array BlockRef × TimestampMs × Stake := Id.run do
  if targetRound == genesisRound then
    return (#[], 0, 0)
  let c := core.dag.committee
  let parentRound := targetRound - 1
  let mut ancestors : Array BlockRef := #[]
  let mut maxTs : TimestampMs := 0
  let mut parentStake : Stake := 0
  match core.dag.highestBlockForAuthor core.ownIndex targetRound with
  | none => return (#[], 0, 0)
  | some ownPrev =>
    ancestors := ancestors.push ownPrev.ref
    if ownPrev.block.timestampMs > maxTs then
      maxTs := ownPrev.block.timestampMs
    if ownPrev.block.round == parentRound then
      parentStake := parentStake + c.stakeOf core.ownIndex
  for i in [0:c.size] do
    let a := i.toUInt32
    if a == core.ownIndex then
      continue
    match core.dag.highestBlockForAuthor a targetRound with
    | some pb =>
      ancestors := ancestors.push pb.ref
      if pb.block.timestampMs > maxTs then
        maxTs := pb.block.timestampMs
      if pb.block.round == parentRound then
        parentStake := parentStake + c.stakeOf a
    | none => pure ()
  return (ancestors, maxTs, parentStake)

/-- Proposes a new block at `core.dag.clock.round` if strictly above `lastProposedRound`
and a quorum of round-`(r-1)` parents is present. Enforces watermark equivocation safety. -/
def ConsensusCore.tryPropose (core : ConsensusCore) (nowMs : TimestampMs) :
    ConsensusCore × Option VerifiedBlock := Id.run do
  let targetRound := core.dag.clock.round
  if targetRound == genesisRound || targetRound <= core.lastProposedRound then
    return (core, none)
  let c := core.dag.committee
  if !(c.isValidIndex core.ownIndex) then
    return (core, none)
  let gathered := core.gatherAncestors targetRound
  let ancestors := gathered.1
  let maxTs := gathered.2.1
  let parentStake := gathered.2.2
  if ancestors.size == 0 || !(c.reachedQuorum parentStake) then
    return (core, none)
  let ts := if nowMs >= maxTs then nowMs else maxTs
  let commitVotes : Array CommitRef :=
    if core.dag.lastCommitIndex > 0 then #[⟨core.dag.lastCommitIndex, core.dag.lastCommitDigest⟩]
    else #[]
  let unsignedBlk : Block :=
    ⟨c.epoch, targetRound, core.ownIndex, ts, ancestors, core.pendingTxs,
      core.pendingTxVotes, commitVotes, ByteArray.empty⟩
  let signedBlk :=
    if core.verifySignatures then signBlock core.seed core.publicKey unsignedBlk
    else unsignedBlk
  let vb := makeVerifiedBlock signedBlk
  let acc := core.dag.acceptBlock vb nowMs
  if !acc.2 then
    return (core, none)
  let core' : ConsensusCore :=
    { core with
      dag := acc.1,
      lastProposedRound := targetRound,
      pendingTxs := #[],
      pendingTxVotes := #[] }
  return (core', some vb)

/-- Runs the Universal Committer, deterministic Linearizer, CommitFinalizer, LeaderScoring update,
and GC eviction. Emits newly finalized `CommittedSubDag`s and `FinalizedCommit`s. -/
def ConsensusCore.tryCommit (core0 : ConsensusCore) (nowMs : TimestampMs) :
    ConsensusCore × Array CommittedSubDag × Array FinalizedCommit := Id.run do
  let decided := core0.committer.decideLeaders core0.dag core0.lastDecidedLeader
  if decided.size == 0 then
    return (core0, #[], #[])
  let lastDecided := decided[decided.size - 1]!.slot
  let mut leaders : Array VerifiedBlock := #[]
  for d in decided do
    match d with
    | .commit blk _ => leaders := leaders.push blk
    | .skip _ => pure ()
  if leaders.size == 0 then
    return ({ core0 with lastDecidedLeader := lastDecided }, #[], #[])
  let lin := linearizeLeaders core0.dag leaders
  let mut dag := lin.1
  let rawSubDags := lin.2
  let mut fin := core0.finalizer
  let mut scoring := core0.scoring
  let mut sched := core0.schedule
  let mut comm := core0.committer
  let mut committedOut : Array CommittedSubDag := Array.emptyWithCapacity rawSubDags.size
  let mut finalizedOut : Array FinalizedCommit := Array.emptyWithCapacity rawSubDags.size
  for sd in rawSubDags do
    let fStep := fin.finalizeCommit sd
    fin := fStep.1
    let fc := fStep.2
    committedOut := committedOut.push fc.subDag
    finalizedOut := finalizedOut.push fc
    scoring := scoring.addSubdag dag.committee fc.subDag
    if core0.commitsPerSchedule > 0 && scoring.count >= core0.commitsPerSchedule then
      let scores := scoring.calculateScores dag.committee
      sched := sched.updateSwapTable 30 scores
      comm := UniversalCommitter.init sched comm.pipeline
      scoring := ScoringSubdag.empty
  let mut bm := core0.blockManager
  let lastLeaderRound := leaders[leaders.size - 1]!.block.round
  if dag.gcDepth > 0 && lastLeaderRound > dag.gcDepth then
    dag := dag.gcBelow (lastLeaderRound - dag.gcDepth)
    let gcStep := bm.gcUnsuspend dag nowMs
    bm := gcStep.1
    dag := gcStep.2.1
  let core' : ConsensusCore :=
    { core0 with
      dag := dag,
      blockManager := bm,
      schedule := sched,
      committer := comm,
      finalizer := fin,
      scoring := scoring,
      lastDecidedLeader := lastDecided }
  return (core', committedOut, finalizedOut)

/-- Validates and ingests incoming peer `blocks`, unsuspends ready children, commits newly decided
leaders, and optionally proposes if `autoPropose` is true and the threshold clock advanced. -/
def ConsensusCore.receiveBlocksWith (core0 : ConsensusCore) (blocks : Array Block)
    (nowMs : TimestampMs) (autoPropose : Bool) : ConsensusCore × CoreOutput := Id.run do
  let mut valid : Array VerifiedBlock := #[]
  for b in blocks do
    let v := validateBlock core0.dag.committee core0.dag b core0.verifySignatures false
    if v.isOk then
      valid := valid.push (makeVerifiedBlock b)
  let accStep := core0.blockManager.tryAcceptBlocks core0.dag valid nowMs
  let mut core : ConsensusCore :=
    { core0 with
      blockManager := accStep.1,
      dag := accStep.2.1 }
  let accepted := accStep.2.2.1
  let missing := accStep.2.2.2
  let mut proposed : Array VerifiedBlock := #[]
  let mut committed : Array CommittedSubDag := #[]
  let mut finalized : Array FinalizedCommit := #[]
  if accepted.size > 0 then
    let c1 := core.tryCommit nowMs
    core := c1.1
    for sd in c1.2.1 do committed := committed.push sd
    for fc in c1.2.2 do finalized := finalized.push fc
    if autoPropose then
      let pStep := core.tryPropose nowMs
      core := pStep.1
      match pStep.2 with
      | some pb =>
        proposed := proposed.push pb
        let c2 := core.tryCommit nowMs
        core := c2.1
        for sd in c2.2.1 do committed := committed.push sd
        for fc in c2.2.2 do finalized := finalized.push fc
      | none => pure ()
  return (core, ⟨accepted, missing, proposed, committed, finalized⟩)

/-- Validates and ingests incoming peer `blocks`, commits, and auto-proposes on clock advance. -/
def ConsensusCore.receiveBlocks (core0 : ConsensusCore) (blocks : Array Block)
    (nowMs : TimestampMs) : ConsensusCore × CoreOutput :=
  core0.receiveBlocksWith blocks nowMs true

/-- Attempts to propose on the current threshold clock round and run any triggered commits. -/
def ConsensusCore.stepPropose (core0 : ConsensusCore) (nowMs : TimestampMs) :
    ConsensusCore × CoreOutput := Id.run do
  let pStep := core0.tryPropose nowMs
  let mut core := pStep.1
  match pStep.2 with
  | none => return (core, CoreOutput.empty)
  | some pb =>
    let cStep := core.tryCommit nowMs
    core := cStep.1
    return (core, ⟨#[pb], #[], #[pb], cStep.2.1, cStep.2.2⟩)

-- ------------------------------------------------------------------ Deterministic Multi-Validator Simulator

/-- Simulation fault/delivery scenario for `runSim`. -/
inductive SimScenario where
  | honest
  | silentLeader
  | byzantineEquivocator
  | delayedOutOfOrder
  deriving Inhabited

/-- Configuration for deterministic multi-validator Mysticeti simulation. -/
structure SimConfig where
  numValidators : Nat
  rounds : Nat
  scenario : SimScenario
  verifySignatures : Bool
  mode : ElectionMode
  deriving Inhabited

/-- Summary & safety invariants checked across all honest validators in `runSim`. -/
structure SimResult where
  allHonestAgree : Bool
  honestCount : Nat
  minCommits : Nat
  maxCommits : Nat
  totalBlocksProposed : Nat
  maxSuspendedObserved : Nat
  commitDigestsMatch : Bool
  finalizedTxsTotal : Nat
  rejectedTxsTotal : Nat
  deriving Inhabited

/-- Deterministic 32-byte Ed25519 seed for simulated authority `idx`. -/
def simSeed (idx : Nat) : ByteArray :=
  Blake2b.hash256 (("zui-mysticeti-validator-seed-" ++ toString idx).toUTF8)

/-- Checks bit-for-bit equality of two `CommittedSubDag` values (index, digest, leader, ts, blocks). -/
def subDagsEqual (a b : CommittedSubDag) : Bool := Id.run do
  if !(CommitRef.beq a.commitRef b.commitRef) then
    return false
  if !(BlockRef.beq a.leader b.leader) then
    return false
  if a.timestampMs != b.timestampMs || a.blocks.size != b.blocks.size then
    return false
  for i in [0:a.blocks.size] do
    if !(BlockRef.beq a.blocks[i]!.ref b.blocks[i]!.ref) then
      return false
  return true

/-- Runs a deterministic multi-validator Mysticeti consensus simulation over `cfg.rounds` rounds.
Supports honest, silent-leader (`f < n/3`), active Byzantine equivocator (sending conflicting signed
blocks to split halves), and delayed out-of-order delivery exercising `BlockManager`. -/
def runSim (cfg : SimConfig) : SimResult := Id.run do
  let n := cfg.numValidators
  if n == 0 then
    return ⟨false, 0, 0, 0, 0, 0, false, 0, 0⟩
  let mut seeds : Array ByteArray := Array.emptyWithCapacity n
  let mut pks : Array ByteArray := Array.emptyWithCapacity n
  let mut auths : Array AuthorityInfo := Array.emptyWithCapacity n
  for i in [0:n] do
    let s := simSeed i
    let pk := if cfg.verifySignatures then Ed25519.publicKey s else s
    seeds := seeds.push s
    pks := pks.push pk
    auths := auths.push ⟨1, pk⟩
  let commOpt := ConsensusCommittee.new 1 auths
  let committee := match commOpt with
    | some c => c
    | none => ⟨1, auths, n.toUInt64⟩
  let honestCount :=
    match cfg.scenario with
    | .honest => n
    | .delayedOutOfOrder => n
    | .silentLeader => if n > 1 then n - 1 else n
    | .byzantineEquivocator => if n > 1 then n - 1 else n
  let mut cores : Array ConsensusCore := Array.emptyWithCapacity n
  let mut commitLogs : Array (Array CommittedSubDag) := Array.emptyWithCapacity n
  let mut delayedBuf : Array (Array Block) := Array.replicate n #[]
  for i in [0:n] do
    cores := cores.push (ConsensusCore.init committee i.toUInt32 seeds[i]! pks[i]!
      cfg.mode 1 cfg.verifySignatures 120 0 1000)
    commitLogs := commitLogs.push #[]
  let mut totalProposed : Nat := 0
  let mut maxSuspended : Nat := 0
  let mut allSentBlocks : Array Block := #[]
  -- Simulate rounds 1 .. cfg.rounds
  for rStep in [0:cfg.rounds] do
    let nowMs : TimestampMs := 1000 + ((rStep + 1) * 100).toUInt64
    let mut roundBlocks : Array (Nat × Block) := #[]
    -- 1. Honest nodes propose
    for i in [0:honestCount] do
      let txData := ("tx-r" ++ toString (rStep + 1) ++ "-v" ++ toString i).toUTF8
      let c0 := cores[i]!.submitTx ⟨txData⟩
      let step := c0.stepPropose nowMs
      cores := cores.set! i step.1
      for sd in step.2.committed do
        commitLogs := commitLogs.set! i (commitLogs[i]!.push sd)
      for pb in step.2.proposed do
        totalProposed := totalProposed + 1
        roundBlocks := roundBlocks.push (i, pb.block)
        allSentBlocks := allSentBlocks.push pb.block
    -- 2. Byzantine equivocator (node n - 1) creates TWO conflicting valid blocks at the same round
    match cfg.scenario with
    | .byzantineEquivocator =>
      if n > 1 then
        let byz := n - 1
        let targetRound := cores[byz]!.dag.clock.round
        let gathered := cores[byz]!.gatherAncestors targetRound
        let ancs := gathered.1
        let maxTs := gathered.2.1
        let pStake := gathered.2.2
        if targetRound > genesisRound && ancs.size > 0 && committee.reachedQuorum pStake then
          let ts := if nowMs >= maxTs then nowMs else maxTs
          let rawA : Block := ⟨committee.epoch, targetRound, byz.toUInt32, ts, ancs,
            #[⟨("byz-equiv-A-r" ++ toString targetRound).toUTF8⟩], #[], #[], ByteArray.empty⟩
          let rawB : Block := ⟨committee.epoch, targetRound, byz.toUInt32, ts, ancs,
            #[⟨("byz-equiv-B-r" ++ toString targetRound).toUTF8⟩], #[], #[], ByteArray.empty⟩
          let blkA := if cfg.verifySignatures then signBlock seeds[byz]! pks[byz]! rawA else rawA
          let blkB := if cfg.verifySignatures then signBlock seeds[byz]! pks[byz]! rawB else rawB
          totalProposed := totalProposed + 2
          allSentBlocks := allSentBlocks.push blkA
          allSentBlocks := allSentBlocks.push blkB
          let split := honestCount / 2
          for dst in [0:honestCount] do
            let chosen := if dst < split then blkA else blkB
            let rStepRes := cores[dst]!.receiveBlocksWith #[chosen] nowMs false
            cores := cores.set! dst rStepRes.1
            for sd in rStepRes.2.committed do
              commitLogs := commitLogs.set! dst (commitLogs[dst]!.push sd)
          -- Advance Byzantine node's own DAG with blkA so its clock keeps up
          let bRes := cores[byz]!.receiveBlocksWith #[blkA] nowMs false
          cores := cores.set! byz bRes.1
    | _ => pure ()
    -- 3. Deliver roundBlocks according to scenario
    match cfg.scenario with
    | .delayedOutOfOrder =>
      -- Deliver normally to nodes 0 .. n-2; for node n-1, hold even-index rounds until after next round!
      let delayedNode := n - 1
      for dst in [0:n] do
        let mut inbox : Array Block := #[]
        for pair in roundBlocks do
          if pair.1 != dst then
            inbox := inbox.push pair.2
        if dst == delayedNode && rStep % 2 == 0 && rStep + 1 < cfg.rounds then
          -- Hold this round's blocks so next round arrives out-of-order first!
          let mut held := delayedBuf[dst]!
          for b in inbox do held := held.push b
          delayedBuf := delayedBuf.set! dst held
        else
          -- Deliver current round FIRST (exercising BlockManager suspension on delayedNode!),
          -- then release held parent blocks so BlockManager unsuspends recursively!
          let r1 := cores[dst]!.receiveBlocksWith inbox nowMs false
          cores := cores.set! dst r1.1
          if cores[dst]!.blockManager.suspendedCount > maxSuspended then
            maxSuspended := cores[dst]!.blockManager.suspendedCount
          for sd in r1.2.committed do
            commitLogs := commitLogs.set! dst (commitLogs[dst]!.push sd)
          let held := delayedBuf[dst]!
          if held.size > 0 then
            delayedBuf := delayedBuf.set! dst #[]
            let r2 := cores[dst]!.receiveBlocksWith held nowMs false
            cores := cores.set! dst r2.1
            for sd in r2.2.committed do
              commitLogs := commitLogs.set! dst (commitLogs[dst]!.push sd)
    | _ =>
      -- Normal broadcast to all validators (and repair missing blocks requested by BlockManager)
      for dst in [0:n] do
        let mut inbox : Array Block := #[]
        for pair in roundBlocks do
          if pair.1 != dst then
            inbox := inbox.push pair.2
        if inbox.size > 0 then
          let r1 := cores[dst]!.receiveBlocksWith inbox nowMs false
          cores := cores.set! dst r1.1
          if cores[dst]!.blockManager.suspendedCount > maxSuspended then
            maxSuspended := cores[dst]!.blockManager.suspendedCount
          for sd in r1.2.committed do
            commitLogs := commitLogs.set! dst (commitLogs[dst]!.push sd)
          -- Synchronizer step: if dst has missing refs (e.g. from equivocation), deliver them!
          if r1.2.missing.size > 0 then
            let mut fetched : Array Block := #[]
            for mref in r1.2.missing do
              for sb in allSentBlocks do
                if sb.round == mref.round && sb.author == mref.author then
                  if computeBlockDigest sb == mref.digest then
                    fetched := fetched.push sb
            if fetched.size > 0 then
              let r2 := cores[dst]!.receiveBlocksWith fetched nowMs false
              cores := cores.set! dst r2.1
              for sd in r2.2.committed do
                commitLogs := commitLogs.set! dst (commitLogs[dst]!.push sd)
  -- Final gossip/sync pass across honest nodes so every honest node has the full DAG view
  let finalTs : TimestampMs := 1000 + ((cfg.rounds + 2) * 100).toUInt64
  for _ in [0:2] do
    for dst in [0:honestCount] do
      let rSync := cores[dst]!.receiveBlocksWith allSentBlocks finalTs false
      cores := cores.set! dst rSync.1
      for sd in rSync.2.committed do
        commitLogs := commitLogs.set! dst (commitLogs[dst]!.push sd)
  -- Verify consensus safety & liveness across all honest validators
  let refLog := commitLogs[0]!
  let mut minC := refLog.size
  let mut maxC := refLog.size
  let mut allAgree := true
  let mut digestsMatch := true
  for i in [1:honestCount] do
    let logI := commitLogs[i]!
    if logI.size < minC then minC := logI.size
    if logI.size > maxC then maxC := logI.size
    let common := if refLog.size < logI.size then refLog.size else logI.size
    for k in [0:common] do
      if !(subDagsEqual refLog[k]! logI[k]!) then
        allAgree := false
        digestsMatch := false
  let mut finalizedTxs : Nat := 0
  let mut rejectedTxs : Nat := 0
  for sd in refLog do
    finalizedTxs := finalizedTxs + sd.acceptedTxCount
    rejectedTxs := rejectedTxs + sd.rejectedTxCount
  return ⟨allAgree, honestCount, minC, maxC, totalProposed, maxSuspended,
    digestsMatch, finalizedTxs, rejectedTxs⟩

end Sui.Consensus
