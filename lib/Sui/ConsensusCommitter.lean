import Sui.ConsensusTypes
import Sui.ConsensusDag

/-!
# Mysticeti Universal Committer, Deterministic Linearizer & Commit Finalizer

Implements:
* `BaseCommitter` & `UniversalCommitter` (`zui/src/consensus/committer.zig`):
  - Direct Commit rule: `≥ quorumThreshold` round-`r+2` decision blocks each certify
    (`≥ quorumThreshold` round-`r+1` votes) the leader block `B` at round `r`.
  - Direct Skip rule: `≥ quorumThreshold` round-`r+1` voting blocks blame/omit `slot(r, leader)`.
  - Indirect Decision rule: follows the earliest committed anchor at round `r' ≥ r + waveLength`
    and checks whether any round-`r+2` causal ancestor of the anchor certifies `B`.
* `Linearizer` (`zui/src/consensus/linearizer.zig`): collects all uncommitted causal ancestors
  above `gcRound`, deduplicates via `DagState.setCommitted`, sorts deterministically by
  `(round, author, digest)` (a valid topological order), computes stake-weighted median timestamp
  clamped below by `lastCommitTimestampMs`, and chains `CommitDigest`.
* `CommitFinalizer` (`zui/src/consensus/commit_finalizer.zig`): tracks per-transaction rejection
  vote stakes across committed sub-DAGs, cleanly partitions every committed block's transactions
  into accepted vs rejected indices, and monotonically advances commit index & digest.

All functions are total (bounded `for` loops, zero `while`, zero `partial def`).
-/

namespace Sui.Consensus

-- ------------------------------------------------------------------ Mysticeti vote / blame / cert rules

/-- Returns `true` iff `potentialVote` casts a vote supporting `leaderBlock`
(`findSupportedBlock` at `leaderBlock.slot` resolves to `leaderBlock.ref`). -/
def isVote (dag : DagState) (potentialVote : VerifiedBlock) (leaderBlock : VerifiedBlock) : Bool :=
  match findSupportedBlock dag leaderBlock.slot potentialVote with
  | some r => BlockRef.beq r leaderBlock.ref
  | none => false

/-- Returns `true` iff `votingBlock` blames/skips `leaderSlot` (cites NO ancestor at `leaderSlot`). -/
def isBlame (votingBlock : VerifiedBlock) (leaderSlot : Slot) : Bool := Id.run do
  for anc in votingBlock.block.ancestors do
    if anc.round == leaderSlot.round && anc.author == leaderSlot.authority then
      return false
  return true

/-- Accumulates stake of distinct ancestors of `potentialCert` that vote for `leaderBlock`. -/
def collectVoteTracker (dag : DagState) (potentialCert : VerifiedBlock)
    (leaderBlock : VerifiedBlock) : StakeTracker := Id.run do
  let mut st := StakeTracker.empty dag.committee.size
  for ancRef in potentialCert.block.ancestors do
    if ancRef.round > leaderBlock.block.round then
      match dag.getBlock ancRef with
      | some pv =>
        if isVote dag pv leaderBlock then
          st := StakeTracker.add st dag.committee ancRef.author
      | none => pure ()
  return st

/-- `potentialCert` certifies `leaderBlock` iff it references `≥ quorumThreshold` stake of votes. -/
def isCertificate (dag : DagState) (potentialCert : VerifiedBlock)
    (leaderBlock : VerifiedBlock) : Bool :=
  dag.committee.reachedQuorum (collectVoteTracker dag potentialCert leaderBlock).stake

/-- Accumulates stake of distinct `votingRound` blocks blaming `leaderSlot`. -/
def collectBlameTracker (dag : DagState) (votingRound : Round) (leaderSlot : Slot) : StakeTracker := Id.run do
  let votingBlocks := dag.blocksAtRound votingRound
  let mut st := StakeTracker.empty dag.committee.size
  for vb in votingBlocks do
    if isBlame vb leaderSlot then
      st := StakeTracker.add st dag.committee vb.block.author
  return st

/-- Direct Skip condition: `≥ quorumThreshold` stake at `votingRound` blames `leaderSlot`. -/
def enoughLeaderBlame (dag : DagState) (votingRound : Round) (leaderSlot : Slot) : Bool :=
  dag.committee.reachedQuorum (collectBlameTracker dag votingRound leaderSlot).stake

/-- Accumulates stake of distinct `decisionRound` blocks certifying `leaderBlock`. -/
def collectSupportTracker (dag : DagState) (decisionRound : Round)
    (leaderBlock : VerifiedBlock) : StakeTracker := Id.run do
  let decisionBlocks := dag.blocksAtRound decisionRound
  let mut st := StakeTracker.empty dag.committee.size
  for db in decisionBlocks do
    if isCertificate dag db leaderBlock then
      st := StakeTracker.add st dag.committee db.block.author
  return st

/-- Direct Commit condition: `≥ quorumThreshold` stake at `decisionRound` certifies `leaderBlock`. -/
def enoughLeaderSupport (dag : DagState) (decisionRound : Round)
    (leaderBlock : VerifiedBlock) : Bool :=
  dag.committee.reachedQuorum (collectSupportTracker dag decisionRound leaderBlock).stake

-- ------------------------------------------------------------------ BaseCommitter & UniversalCommitter

/-- One pipeline stage & leader offset of the Mysticeti Universal Committer. -/
structure BaseCommitter where
  waveLength : Round
  leaderOffset : UInt32
  roundOffset : Round
  deriving Inhabited

def BaseCommitter.waveNumber (bc : BaseCommitter) (r : Round) : Round :=
  if bc.waveLength == 0 || r < bc.roundOffset then 0
  else (r - bc.roundOffset) / bc.waveLength

def BaseCommitter.leaderRound (bc : BaseCommitter) (wave : Round) : Round :=
  wave * bc.waveLength + bc.roundOffset

def BaseCommitter.decisionRound (bc : BaseCommitter) (wave : Round) : Round :=
  if bc.waveLength == 0 then bc.roundOffset
  else wave * bc.waveLength + (bc.waveLength - 1) + bc.roundOffset

def BaseCommitter.electLeader (bc : BaseCommitter) (ls : LeaderSchedule) (r : Round) : Option Slot :=
  let wave := bc.waveNumber r
  if bc.leaderRound wave != r then none
  else some ⟨r, ls.electLeader r bc.leaderOffset⟩

/-- Direct decision rule for `leader`:
1. If `≥ quorum` round-`(r+1)` blocks blame `leader` ⇒ `.skip leader`.
2. Else if some block `B` at `leader` has `≥ quorum` certifying blocks at `decisionRound` ⇒ `.commit B`.
3. Otherwise ⇒ `.undecided leader`. -/
def BaseCommitter.tryDirectDecide (bc : BaseCommitter) (dag : DagState) (leader : Slot) : LeaderStatus := Id.run do
  let votingRound := roundInc leader.round
  if enoughLeaderBlame dag votingRound leader then
    return .skip leader
  let wave := bc.waveNumber leader.round
  let decRound := bc.decisionRound wave
  let leaderBlocks := dag.blocksAtSlot leader
  for lb in leaderBlocks do
    if enoughLeaderSupport dag decRound lb then
      return .commit lb
  return .undecided leader

/-- Indirect decision of `leaderSlot` via a committed `anchor` at a later round. -/
def BaseCommitter.decideLeaderFromAnchor (bc : BaseCommitter) (dag : DagState)
    (anchor : VerifiedBlock) (leaderSlot : Slot) : LeaderStatus := Id.run do
  let wave := bc.waveNumber leaderSlot.round
  let decRound := bc.decisionRound wave
  let potential := dag.ancestorsAtRound anchor decRound
  let leaderBlocks := dag.blocksAtSlot leaderSlot
  for lb in leaderBlocks do
    for pc in potential do
      if isCertificate dag pc lb then
        return .commit lb
  return .skip leaderSlot

/-- Indirect decision rule: scans `leaders` (ascending round order) for the first anchor
at round `≥ leaderSlot.round + waveLength`. Stops at an undecided anchor. -/
def BaseCommitter.tryIndirectDecide (bc : BaseCommitter) (dag : DagState)
    (leaderSlot : Slot) (leaders : Array LeaderStatus) : LeaderStatus := Id.run do
  for anchor in leaders do
    if leaderSlot.round + bc.waveLength > anchor.round then
      continue
    match anchor with
    | .commit a => return bc.decideLeaderFromAnchor dag a leaderSlot
    | .skip _ => continue
    | .undecided _ => break
  return .undecided leaderSlot

/-- Pipelined multi-leader Universal Committer (`zui/src/consensus/committer.zig`). -/
structure UniversalCommitter where
  schedule : LeaderSchedule
  committers : Array BaseCommitter
  pipeline : Bool
  deriving Inhabited

def UniversalCommitter.init (ls : LeaderSchedule) (pipeline : Bool) : UniversalCommitter := Id.run do
  let waveLen := minimumWaveLength
  let stages : Nat := if pipeline then waveLen.toNat else 1
  let nLeaders : Nat := if ls.numLeadersPerRound.toNat == 0 then 1 else ls.numLeadersPerRound.toNat
  let mut cs : Array BaseCommitter := Array.emptyWithCapacity (stages * nLeaders)
  for rOff in [0:stages] do
    for lOff in [0:nLeaders] do
      cs := cs.push ⟨waveLen, lOff.toUInt32, rOff.toUInt32⟩
  return ⟨ls, cs, pipeline⟩

/-- Decides a single leader `slot` using direct rule first, falling back to indirect anchor rule. -/
def UniversalCommitter.decideLeader (bc : BaseCommitter) (dag : DagState)
    (slot : Slot) (anchorsAsc : Array LeaderStatus) : LeaderStatus × Bool :=
  let direct := bc.tryDirectDecide dag slot
  if direct.isDecided then
    (direct, true)
  else
    (bc.tryIndirectDecide dag slot anchorsAsc, false)

/-- Reverses an `Array LeaderStatus` (used to present anchors in ascending round order). -/
def reverseStatuses (arr : Array LeaderStatus) : Array LeaderStatus := Id.run do
  let n := arr.size
  let mut out : Array LeaderStatus := Array.emptyWithCapacity n
  for i in [0:n] do
    out := out.push arr[n - 1 - i]!
  return out

/-- Decides the longest contiguous prefix of leader slots after `lastDecided`. -/
def UniversalCommitter.decideLeaders (uc : UniversalCommitter) (dag : DagState)
    (lastDecided : Slot) : Array DecidedLeader := Id.run do
  let highest := dag.highestAcceptedRound
  if highest < 2 then
    return #[]
  let top := highest - 2
  let lastRound : Round :=
    if uc.schedule.numLeadersPerRound <= 1 then roundInc lastDecided.round
    else lastDecided.round
  if lastRound > top then
    return #[]
  let mut pushedStatus : Array LeaderStatus := #[]
  let mut pushedDirect : Array Bool := #[]
  let roundCount := (top - lastRound).toNat + 1
  let mut stopped := false
  for step in [0:roundCount] do
    if stopped then
      break
    let r := top - step.toUInt32
    let nc := uc.committers.size
    for ciRev in [0:nc] do
      let ci := nc - 1 - ciRev
      let bc := uc.committers[ci]!
      match bc.electLeader uc.schedule r with
      | none => continue
      | some slot =>
        if Slot.beq slot lastDecided then
          stopped := true
          break
        let anchorsAsc := reverseStatuses pushedStatus
        let res := UniversalCommitter.decideLeader bc dag slot anchorsAsc
        pushedStatus := pushedStatus.push res.1
        pushedDirect := pushedDirect.push res.2
  let mut decided : Array DecidedLeader := #[]
  let total := pushedStatus.size
  for k in [0:total] do
    let idx := total - 1 - k
    let st := pushedStatus[idx]!
    let isDir := pushedDirect[idx]!
    if st.round == genesisRound then
      continue
    match st with
    | .commit blk => decided := decided.push (.commit blk isDir)
    | .skip sl => decided := decided.push (.skip sl)
    | .undecided _ => break
  return decided

-- ------------------------------------------------------------------ Deterministic Linearizer

/-- Stake-weighted timestamp pair for median commit timestamp calculation. -/
structure TimedStake where
  ts : TimestampMs
  stake : Stake
  deriving Inhabited

/-- Computes stake-weighted median of `entries` (sorted by ascending `ts`). -/
def medianByStake (entries : Array TimedStake) (totalStake : Stake) : TimestampMs := Id.run do
  if entries.size == 0 then
    return 0
  let mut sorted : Array TimedStake := Array.emptyWithCapacity entries.size
  for i in [0:entries.size] do
    let item := entries[i]!
    sorted := sorted.push item
    let mut j := sorted.size - 1
    for _ in [0:i] do
      if j == 0 then
        break
      let prev := sorted[j - 1]!
      if item.ts < prev.ts then
        sorted := sorted.set! j prev
        sorted := sorted.set! (j - 1) item
        j := j - 1
      else
        break
  let half := totalStake / 2
  let mut cumulative : Stake := 0
  for e in sorted do
    cumulative := cumulative + e.stake
    if cumulative > half then
      return e.ts
  return sorted[sorted.size - 1]!.ts

/-- Stake-weighted median timestamp of `leader`'s round-`(r-1)` parents, clamped by `lastCommitTs`. -/
def calculateCommitTimestamp (dag : DagState) (leader : VerifiedBlock)
    (lastCommitTs : TimestampMs) : TimestampMs := Id.run do
  if leader.block.round == genesisRound then
    return lastCommitTs
  let parentRound := leader.block.round - 1
  let mut entries : Array TimedStake := #[]
  let mut total : Stake := 0
  for anc in leader.block.ancestors do
    if anc.round == parentRound then
      match dag.getBlock anc with
      | some pb =>
        let s := dag.committee.stakeOf pb.block.author
        entries := entries.push ⟨pb.block.timestampMs, s⟩
        total := total + s
      | none => pure ()
  if entries.size == 0 then
    return if leader.block.timestampMs > lastCommitTs then leader.block.timestampMs else lastCommitTs
  let med := medianByStake entries total
  return if med > lastCommitTs then med else lastCommitTs

/-- Collects `leader` and all uncommitted causal ancestors above `dag.gcRound`, marking each
committed via `DagState.setCommitted` (guaranteeing exact deduplication) and returning them in
deterministic `(round, author, digest)` topological order. -/
def linearizeSubDag (dag0 : DagState) (leader : VerifiedBlock) : DagState × Array VerifiedBlock := Id.run do
  let gc := dag0.gcRound
  if leader.block.round <= gc then
    return (dag0, #[])
  let markLeader := dag0.setCommitted leader.ref
  if !markLeader.2 then
    return (dag0, #[])
  let mut dag := markLeader.1
  let mut work : Array VerifiedBlock := #[leader]
  let mut collected : Array VerifiedBlock := #[leader]
  let maxSteps := dag0.entries.size + 1
  for _ in [0:maxSteps] do
    if work.size == 0 then
      break
    let cur := work[work.size - 1]!
    work := work.pop
    for anc in cur.block.ancestors do
      if anc.round <= gc then
        continue
      if dag.isCommitted anc then
        continue
      match dag.getBlock anc with
      | some b =>
        let mark := dag.setCommitted anc
        dag := mark.1
        if mark.2 then
          work := work.push b
          collected := collected.push b
      | none => pure ()
  return (dag, sortVerifiedBlocks collected)

/-- Counts total transactions across an array of blocks. -/
def countBlockTxs (blocks : Array VerifiedBlock) : Nat := Id.run do
  let mut total := 0
  for b in blocks do
    total := total + b.block.transactions.size
  return total

/-- Linearizes one committed leader block and updates `dag`'s commit chain state. -/
def linearizeCommit (dag0 : DagState) (leader : VerifiedBlock) : DagState × Option CommittedSubDag := Id.run do
  let lin := linearizeSubDag dag0 leader
  let dag1 := lin.1
  let blocks := lin.2
  if blocks.size == 0 then
    return (dag0, none)
  let ts := calculateCommitTimestamp dag1 leader dag1.lastCommitTimestampMs
  let idx := commitInc dag1.lastCommitIndex
  let prevDigest := dag1.lastCommitDigest
  let mut refs : Array BlockRef := Array.emptyWithCapacity blocks.size
  for b in blocks do
    refs := refs.push b.ref
  let digest := computeCommitDigest idx prevDigest ts leader.ref refs
  let dag2 : DagState :=
    { dag1 with
      lastCommitIndex := idx,
      lastCommitDigest := digest,
      lastCommitTimestampMs := ts }
  let totalTxs := countBlockTxs blocks
  let sd : CommittedSubDag :=
    ⟨leader.ref, blocks, ts, ⟨idx, digest⟩, prevDigest, #[], totalTxs, 0⟩
  return (dag2, some sd)

/-- Linearizes a sequence of committed leader blocks in order. -/
def linearizeLeaders (dag0 : DagState) (leaders : Array VerifiedBlock) :
    DagState × Array CommittedSubDag := Id.run do
  let mut dag := dag0
  let mut out : Array CommittedSubDag := #[]
  for leader in leaders do
    let step := linearizeCommit dag leader
    dag := step.1
    match step.2 with
    | some sd => out := out.push sd
    | none => pure ()
  return (dag, out)

-- ------------------------------------------------------------------ CommitFinalizer

/-- Tracks accumulated rejection vote stake for one `(blockRef, txIndex)`. -/
structure TxRejectionTally where
  blockRef : BlockRef
  txIndex : TransactionIndex
  tracker : StakeTracker
  deriving Inhabited

/-- Exact accepted / rejected partition of one committed block's transaction indices. -/
structure FinalizedTxPartition where
  blockRef : BlockRef
  acceptedIndices : Array TransactionIndex
  rejectedIndices : Array TransactionIndex
  deriving Inhabited

/-- One finalized commit together with its per-block accepted/rejected transaction partitions. -/
structure FinalizedCommit where
  subDag : CommittedSubDag
  partitions : Array FinalizedTxPartition
  deriving Inhabited

/-- Tracks fast-path transaction rejection votes across committed sub-DAGs and emits finalized
commits with monotonically advancing commit index & deterministic commit digest. -/
structure CommitFinalizer where
  committee : ConsensusCommittee
  lastFinalizedIndex : CommitIndex
  lastFinalizedDigest : CommitDigest
  rejectionTallies : Array TxRejectionTally
  finalizedCount : Nat
  deriving Inhabited

def CommitFinalizer.init (c : ConsensusCommittee) : CommitFinalizer :=
  ⟨c, 0, zeroDigest, #[], 0⟩

/-- Records a rejection vote from `voter` against `(targetRef, txIdx)` (deduplicated per voter). -/
def CommitFinalizer.recordRejectVote (cf : CommitFinalizer) (voter : AuthorityIndex)
    (targetRef : BlockRef) (txIdx : TransactionIndex) : CommitFinalizer := Id.run do
  for i in [0:cf.rejectionTallies.size] do
    let t := cf.rejectionTallies[i]!
    if BlockRef.beq t.blockRef targetRef && t.txIndex == txIdx then
      let tr' := StakeTracker.add t.tracker cf.committee voter
      return { cf with rejectionTallies := cf.rejectionTallies.set! i ⟨t.blockRef, t.txIndex, tr'⟩ }
  let tr := StakeTracker.add (StakeTracker.empty cf.committee.size) cf.committee voter
  return { cf with rejectionTallies := cf.rejectionTallies.push ⟨targetRef, txIdx, tr⟩ }

/-- Total deduplicated stake that has voted to reject `(targetRef, txIdx)`. -/
def CommitFinalizer.rejectStakeFor (cf : CommitFinalizer) (targetRef : BlockRef)
    (txIdx : TransactionIndex) : Stake := Id.run do
  for t in cf.rejectionTallies do
    if BlockRef.beq t.blockRef targetRef && t.txIndex == txIdx then
      return t.tracker.stake
  return 0

/-- Returns `true` iff `(targetRef, txIdx)` has accumulated `≥ quorumThreshold` reject stake. -/
def CommitFinalizer.isTxRejected (cf : CommitFinalizer) (targetRef : BlockRef)
    (txIdx : TransactionIndex) : Bool :=
  cf.committee.reachedQuorum (cf.rejectStakeFor targetRef txIdx)

/-- Absorbs all `txVotes` embedded in block `b` into `cf`'s rejection tallies. -/
def CommitFinalizer.absorbBlockVotes (cf0 : CommitFinalizer) (b : VerifiedBlock) : CommitFinalizer := Id.run do
  let mut cf := cf0
  for tv in b.block.txVotes do
    for txIdx in tv.rejects do
      cf := cf.recordRejectVote b.block.author tv.blockRef txIdx
  return cf

/-- Partitions every transaction index `0 .. b.block.transactions.size - 1` into accepted vs rejected. -/
def partitionBlockTxs (cf : CommitFinalizer) (b : VerifiedBlock) : FinalizedTxPartition := Id.run do
  let n := b.block.transactions.size
  let mut acc : Array TransactionIndex := #[]
  let mut rej : Array TransactionIndex := #[]
  for i in [0:n] do
    let idx := i.toUInt16
    if cf.isTxRejected b.ref idx then
      rej := rej.push idx
    else
      acc := acc.push idx
  return ⟨b.ref, acc, rej⟩

/-- Finalizes a `CommittedSubDag`: absorbs its blocks' reject votes, partitions all committed
transactions cleanly into accepted vs rejected, and advances commit index & deterministic digest. -/
def CommitFinalizer.finalizeCommit (cf0 : CommitFinalizer) (sd : CommittedSubDag) :
    CommitFinalizer × FinalizedCommit := Id.run do
  let mut cf := cf0
  for b in sd.blocks do
    cf := cf.absorbBlockVotes b
  let mut partitions : Array FinalizedTxPartition := Array.emptyWithCapacity sd.blocks.size
  let mut rejectedByBlock : Array RejectedInBlock := #[]
  let mut acceptedTotal : Nat := 0
  let mut rejectedTotal : Nat := 0
  for b in sd.blocks do
    let part := partitionBlockTxs cf b
    partitions := partitions.push part
    acceptedTotal := acceptedTotal + part.acceptedIndices.size
    rejectedTotal := rejectedTotal + part.rejectedIndices.size
    if part.rejectedIndices.size > 0 then
      rejectedByBlock := rejectedByBlock.push ⟨b.ref, part.rejectedIndices⟩
  let nextIdx :=
    if sd.commitRef.index > cf.lastFinalizedIndex then sd.commitRef.index
    else commitInc cf.lastFinalizedIndex
  let sd' : CommittedSubDag :=
    { sd with
      commitRef := ⟨nextIdx, sd.commitRef.digest⟩,
      rejectedByBlock := rejectedByBlock,
      acceptedTxCount := acceptedTotal,
      rejectedTxCount := rejectedTotal }
  let cf' : CommitFinalizer :=
    { cf with
      lastFinalizedIndex := nextIdx,
      lastFinalizedDigest := sd.commitRef.digest,
      finalizedCount := cf.finalizedCount + 1 }
  return (cf', ⟨sd', partitions⟩)

end Sui.Consensus
