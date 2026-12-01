import Sui.ConsensusTypes

/-!
# Mysticeti DAG State, Threshold Clock, Block Manager & Leader Schedule

Implements:
* `ThresholdClock` (`zui/src/consensus/threshold_clock.zig`): advances the round once
  `≥ quorumThreshold` distinct stake reaches the current round (or jumps on higher-round blocks).
* `DagState` (`zui/src/consensus/dag_state.zig`): round-0 genesis blocks, accepted DAG store,
  commitment tracking, GC below `gcRound`, and total fuel-bounded causal ancestor reachability
  (`strongLink`, `isLinked`, `weakLink`, `findSupportedBlock`, `ancestorsAtRound`).
* `BlockManager` (`zui/src/consensus/block_manager.zig`): suspends blocks with missing causal
  ancestors and recursively unsuspends waiting children in causal order when ancestors arrive.
* `LeaderScoring` & `LeaderSchedule` (`zui/src/consensus/leader_scoring.zig`, `leader_schedule.zig`):
  distributed vote reputation scoring, bad-validator swap table, and round-robin / stake-weighted
  multi-leader election.

Every loop is bounded (zero `while`, zero `partial def`) so all definitions remain total and
transparent to the Lean 4.36.0 kernel while compiling natively under `leanc`.
-/

namespace Sui.Consensus

-- ------------------------------------------------------------------ small Array BlockRef set helpers

def refArrayContains (arr : Array BlockRef) (r : BlockRef) : Bool := Id.run do
  for x in arr do
    if BlockRef.beq x r then
      return true
  return false

def refArrayAddUnique (arr : Array BlockRef) (r : BlockRef) : Array BlockRef :=
  if refArrayContains arr r then arr else arr.push r

def refArrayRemove (arr : Array BlockRef) (r : BlockRef) : Array BlockRef := Id.run do
  let mut out : Array BlockRef := Array.emptyWithCapacity arr.size
  for x in arr do
    if !(BlockRef.beq x r) then
      out := out.push x
  return out

def refArrayFindIdx (arr : Array BlockRef) (r : BlockRef) : Option Nat := Id.run do
  for i in [0:arr.size] do
    if BlockRef.beq arr[i]! r then
      return some i
  return none

/-- Deterministic insertion sort of `VerifiedBlock` by ascending `(round, author, digest)`. -/
def sortVerifiedBlocks (blocks : Array VerifiedBlock) : Array VerifiedBlock := Id.run do
  let mut out : Array VerifiedBlock := Array.emptyWithCapacity blocks.size
  for i in [0:blocks.size] do
    let item := blocks[i]!
    out := out.push item
    let mut j := out.size - 1
    for _ in [0:i] do
      if j == 0 then
        break
      let prev := out[j - 1]!
      if BlockRef.lt item.ref prev.ref then
        out := out.set! j prev
        out := out.set! (j - 1) item
        j := j - 1
      else
        break
  return out

-- ------------------------------------------------------------------ ThresholdClock

/-- Tracks stake at the current round and advances once a quorum (`≥ quorumThreshold`) arrives. -/
structure ThresholdClock where
  round : Round
  seen : Array Bool
  stake : Stake
  quorumTsMs : TimestampMs
  deriving Inhabited

def ThresholdClock.init (c : ConsensusCommittee) (startRound : Round) (nowMs : TimestampMs) : ThresholdClock :=
  ⟨startRound, Array.replicate c.size false, 0, nowMs⟩

/-- Adds an accepted block reference; returns `(updatedClock, advanced)`. -/
def ThresholdClock.addBlock (tc : ThresholdClock) (c : ConsensusCommittee) (ref : BlockRef)
    (nowMs : TimestampMs) : ThresholdClock × Bool :=
  if ref.round < tc.round then
    (tc, false)
  else if ref.round == tc.round then
    let st := StakeTracker.add ⟨tc.seen, tc.stake⟩ c ref.author
    if c.reachedQuorum st.stake then
      (⟨roundInc ref.round, Array.replicate c.size false, 0, nowMs⟩, true)
    else
      (⟨tc.round, st.seen, st.stake, tc.quorumTsMs⟩, false)
  else
    -- Block at a strictly higher round jumps the threshold clock forward.
    let st := StakeTracker.add (StakeTracker.empty c.size) c ref.author
    if c.reachedQuorum st.stake then
      (⟨roundInc ref.round, Array.replicate c.size false, 0, nowMs⟩, true)
    else
      (⟨ref.round, st.seen, st.stake, nowMs⟩, true)

-- ------------------------------------------------------------------ DagState

/-- One stored non-genesis block in the in-memory DAG window. -/
structure DagEntry where
  block : VerifiedBlock
  committed : Bool
  deriving Inhabited

/-- In-memory Mysticeti DAG store with genesis blocks, commitment tracking, threshold clock, and GC. -/
structure DagState where
  committee : ConsensusCommittee
  genesis : Array VerifiedBlock
  entries : Array DagEntry
  highestRound : Round
  gcRound : Round
  gcDepth : Round
  clock : ThresholdClock
  lastCommitIndex : CommitIndex
  lastCommitDigest : CommitDigest
  lastCommitTimestampMs : TimestampMs
  lastCommittedRounds : Array Round
  deriving Inhabited

def DagState.init (c : ConsensusCommittee) (gcDepth : Round) (epochStartMs : TimestampMs) : DagState :=
  ⟨c, genesisBlocks c epochStartMs, #[], genesisRound, genesisRound, gcDepth,
    ThresholdClock.init c 1 epochStartMs, 0, zeroDigest, epochStartMs, Array.replicate c.size 0⟩

def DagState.getBlock (dag : DagState) (ref : BlockRef) : Option VerifiedBlock := Id.run do
  if ref.round == genesisRound then
    let idx := ref.author.toNat
    if idx < dag.genesis.size then
      let g := dag.genesis[idx]!
      if BlockRef.beq g.ref ref then
        return some g
    return none
  for e in dag.entries do
    if BlockRef.beq e.block.ref ref then
      return some e.block
  return none

def DagState.containsBlock (dag : DagState) (ref : BlockRef) : Bool :=
  (dag.getBlock ref).isSome

def DagState.isCommitted (dag : DagState) (ref : BlockRef) : Bool := Id.run do
  if ref.round == genesisRound || ref.round <= dag.gcRound then
    return true
  for e in dag.entries do
    if BlockRef.beq e.block.ref ref then
      return e.committed
  return false

/-- Marks `ref` committed if present and not yet committed; updates `lastCommittedRounds`. -/
def DagState.setCommitted (dag : DagState) (ref : BlockRef) : DagState × Bool := Id.run do
  for i in [0:dag.entries.size] do
    let e := dag.entries[i]!
    if BlockRef.beq e.block.ref ref then
      if e.committed then
        return (dag, false)
      let entries' := dag.entries.set! i ⟨e.block, true⟩
      let aIdx := ref.author.toNat
      let lcr' :=
        if aIdx < dag.lastCommittedRounds.size && ref.round > dag.lastCommittedRounds[aIdx]! then
          dag.lastCommittedRounds.set! aIdx ref.round
        else
          dag.lastCommittedRounds
      return ({ dag with entries := entries', lastCommittedRounds := lcr' }, true)
  return (dag, false)

/-- Accepts a verified non-genesis block above `gcRound` if not already present; advances `clock`. -/
def DagState.acceptBlock (dag : DagState) (vb : VerifiedBlock) (nowMs : TimestampMs) : DagState × Bool :=
  if vb.block.round == genesisRound || vb.block.round <= dag.gcRound then
    (dag, false)
  else if dag.containsBlock vb.ref then
    (dag, false)
  else
    let entries' := dag.entries.push ⟨vb, false⟩
    let hi' := if vb.block.round > dag.highestRound then vb.block.round else dag.highestRound
    let clock' := (dag.clock.addBlock dag.committee vb.ref nowMs).1
    ({ dag with entries := entries', highestRound := hi', clock := clock' }, true)

def DagState.blocksAtRound (dag : DagState) (r : Round) : Array VerifiedBlock := Id.run do
  if r == genesisRound then
    return dag.genesis
  let mut out : Array VerifiedBlock := #[]
  for e in dag.entries do
    if e.block.block.round == r then
      out := out.push e.block
  return out

def DagState.blocksAtSlot (dag : DagState) (s : Slot) : Array VerifiedBlock := Id.run do
  if s.round == genesisRound then
    let idx := s.authority.toNat
    if idx < dag.genesis.size then
      return #[dag.genesis[idx]!]
    return #[]
  let mut out : Array VerifiedBlock := #[]
  for e in dag.entries do
    if e.block.block.round == s.round && e.block.block.author == s.authority then
      out := out.push e.block
  return out

def DagState.uncommittedBlocks (dag : DagState) : Array VerifiedBlock := Id.run do
  let mut out : Array VerifiedBlock := #[]
  for e in dag.entries do
    if !e.committed then
      out := out.push e.block
  return out

def DagState.uncommittedBlocksAtRound (dag : DagState) (r : Round) : Array VerifiedBlock := Id.run do
  let mut out : Array VerifiedBlock := #[]
  for e in dag.entries do
    if !e.committed && e.block.block.round == r then
      out := out.push e.block
  return out

def DagState.uncommittedBlocksAtSlot (dag : DagState) (s : Slot) : Array VerifiedBlock := Id.run do
  let mut out : Array VerifiedBlock := #[]
  for e in dag.entries do
    if !e.committed && e.block.block.round == s.round && e.block.block.author == s.authority then
      out := out.push e.block
  return out

def DagState.highestAcceptedRound (dag : DagState) : Round :=
  dag.highestRound

/-- Advances `gcRound` monotonically and evicts all non-genesis blocks at `round ≤ newGcRound`. -/
def DagState.gcBelow (dag : DagState) (newGcRound : Round) : DagState := Id.run do
  let gc' := if newGcRound > dag.gcRound then newGcRound else dag.gcRound
  let mut kept : Array DagEntry := Array.emptyWithCapacity dag.entries.size
  for e in dag.entries do
    if e.block.block.round > gc' then
      kept := kept.push e
  return { dag with gcRound := gc', entries := kept }

/-- Highest-round accepted block by `author` strictly below `belowRound` (falls back to genesis). -/
def DagState.highestBlockForAuthor (dag : DagState) (author : AuthorityIndex)
    (belowRound : Round) : Option VerifiedBlock := Id.run do
  let mut best : Option VerifiedBlock := none
  let idx := author.toNat
  if belowRound > genesisRound && idx < dag.genesis.size then
    best := some dag.genesis[idx]!
  for e in dag.entries do
    if e.block.block.author == author && e.block.block.round < belowRound then
      match best with
      | none => best := some e.block
      | some cur =>
        if e.block.block.round > cur.block.round then
          best := some e.block
  return best

-- ------------------------------------------------------------------ causal reachability

/-- Direct 1-hop ancestor reference (`target` appears in `fromBlock.block.ancestors`). -/
def strongLink (fromBlock : VerifiedBlock) (target : BlockRef) : Bool :=
  refArrayContains fromBlock.block.ancestors target

/-- Reflexive-transitive causal reachability from `fromBlock` down to `target` in `dag`
(total bounded DFS with visited deduplication). -/
def isLinked (dag : DagState) (fromBlock : VerifiedBlock) (target : BlockRef) : Bool := Id.run do
  if BlockRef.beq fromBlock.ref target then
    return true
  if fromBlock.block.round <= target.round then
    return false
  let mut work : Array VerifiedBlock := #[fromBlock]
  let mut visited : Array BlockRef := #[fromBlock.ref]
  let maxSteps := dag.entries.size + 2
  for _ in [0:maxSteps] do
    if work.size == 0 then
      break
    let cur := work[work.size - 1]!
    work := work.pop
    for anc in cur.block.ancestors do
      if BlockRef.beq anc target then
        return true
      if anc.round > target.round && !(refArrayContains visited anc) then
        visited := visited.push anc
        match dag.getBlock anc with
        | some b => work := work.push b
        | none => pure ()
  return false

/-- Proper causal reachability (`fromBlock` is at a strictly higher round and reaches `target`). -/
def weakLink (dag : DagState) (fromBlock : VerifiedBlock) (target : BlockRef) : Bool :=
  fromBlock.block.round > target.round && isLinked dag fromBlock target

/-- `find_supported_block` matching `zui/src/consensus/committer.zig`:
returns the first block ref at `leaderSlot` supported by `fromBlock` in ancestor order
(total bounded DFS with visited deduplication). -/
def findSupportedBlock (dag : DagState) (leaderSlot : Slot) (fromBlock : VerifiedBlock) : Option BlockRef := Id.run do
  if fromBlock.block.round <= leaderSlot.round then
    return none
  let mut work : Array VerifiedBlock := #[fromBlock]
  let mut visited : Array BlockRef := #[fromBlock.ref]
  let maxSteps := dag.entries.size + 2
  for _ in [0:maxSteps] do
    if work.size == 0 then
      break
    let cur := work[work.size - 1]!
    work := work.pop
    for anc in cur.block.ancestors do
      if anc.round == leaderSlot.round && anc.author == leaderSlot.authority then
        return some anc
      if anc.round > leaderSlot.round && !(refArrayContains visited anc) then
        visited := visited.push anc
        match dag.getBlock anc with
        | some b => work := work.push b
        | none => pure ()
  return none

/-- Collects all unique blocks at `targetRound` causally reachable from `anchor`. -/
def DagState.ancestorsAtRound (dag : DagState) (anchor : VerifiedBlock) (targetRound : Round) : Array VerifiedBlock := Id.run do
  if anchor.block.round < targetRound then
    return #[]
  if anchor.block.round == targetRound then
    return #[anchor]
  let mut visited : Array BlockRef := #[anchor.ref]
  let mut work : Array VerifiedBlock := #[anchor]
  let mut out : Array VerifiedBlock := #[]
  let maxSteps := dag.entries.size + 2
  for _ in [0:maxSteps] do
    if work.size == 0 then
      break
    let cur := work[work.size - 1]!
    work := work.pop
    for anc in cur.block.ancestors do
      if anc.round < targetRound then
        continue
      if refArrayContains visited anc then
        continue
      visited := visited.push anc
      match dag.getBlock anc with
      | some b =>
        if anc.round == targetRound then
          out := out.push b
        else
          work := work.push b
      | none => pure ()
  return out

-- ------------------------------------------------------------------ BlockManager

/-- A verified block suspended until every ref in `missing` is accepted into `DagState`. -/
structure SuspendedBlock where
  block : VerifiedBlock
  missing : Array BlockRef
  deriving Inhabited

/-- Suspends out-of-order blocks with missing ancestors and unsuspends them recursively once ready. -/
structure BlockManager where
  suspended : Array SuspendedBlock
  missingBlocks : Array BlockRef
  deriving Inhabited

def BlockManager.empty : BlockManager := ⟨#[], #[]⟩

def BlockManager.suspendedCount (bm : BlockManager) : Nat :=
  bm.suspended.size

def BlockManager.isSuspended (bm : BlockManager) (ref : BlockRef) : Bool := Id.run do
  for s in bm.suspended do
    if BlockRef.beq s.block.ref ref then
      return true
  return false

/-- Removes `acceptedRef` from every suspended block's `missing` list; splits out newly ready blocks. -/
def BlockManager.unsuspendStep (bm : BlockManager) (acceptedRef : BlockRef) :
    BlockManager × Array VerifiedBlock := Id.run do
  let mut stillSuspended : Array SuspendedBlock := Array.emptyWithCapacity bm.suspended.size
  let mut ready : Array VerifiedBlock := #[]
  for s in bm.suspended do
    let m' := refArrayRemove s.missing acceptedRef
    if m'.size == 0 then
      ready := ready.push s.block
    else
      stillSuspended := stillSuspended.push ⟨s.block, m'⟩
  let missing' := refArrayRemove bm.missingBlocks acceptedRef
  return (⟨stillSuspended, missing'⟩, ready)

/-- Recursively unsuspends waiting descendants after `initialRef` is accepted into `dag`. -/
def BlockManager.unsuspendCascade (bm0 : BlockManager) (dag0 : DagState) (initialRef : BlockRef)
    (nowMs : TimestampMs) : BlockManager × DagState × Array VerifiedBlock := Id.run do
  let mut bm := bm0
  let mut dag := dag0
  let mut queue : Array BlockRef := #[initialRef]
  let mut newlyAccepted : Array VerifiedBlock := #[]
  let limit := bm0.suspended.size + 1
  for _ in [0:limit] do
    if queue.size == 0 then
      break
    let r := queue[queue.size - 1]!
    queue := queue.pop
    let step := bm.unsuspendStep r
    bm := step.1
    let readySorted := sortVerifiedBlocks step.2
    for b in readySorted do
      let acc := dag.acceptBlock b nowMs
      dag := acc.1
      if acc.2 then
        newlyAccepted := newlyAccepted.push b
        queue := queue.push b.ref
  return (bm, dag, newlyAccepted)

/-- Tries to accept a batch of verified blocks in ascending round order, suspending blocks with
missing ancestors and recursively unsuspending any children that become ready.
Returns `(bm', dag', acceptedBlocks, newlyMissingRefs)`. -/
def BlockManager.tryAcceptBlocks (bm0 : BlockManager) (dag0 : DagState) (blocks : Array VerifiedBlock)
    (nowMs : TimestampMs) : BlockManager × DagState × Array VerifiedBlock × Array BlockRef := Id.run do
  let sorted := sortVerifiedBlocks blocks
  let mut bm := bm0
  let mut dag := dag0
  let mut accepted : Array VerifiedBlock := #[]
  let mut newlyMissing : Array BlockRef := #[]
  for blk in sorted do
    let ref := blk.ref
    if blk.block.round == genesisRound || blk.block.round <= dag.gcRound then
      continue
    if dag.containsBlock ref || bm.isSuspended ref then
      continue
    let mut missing : Array BlockRef := #[]
    for anc in blk.block.ancestors do
      if anc.round == genesisRound || anc.round > dag.gcRound then
        if !(dag.containsBlock anc) then
          missing := refArrayAddUnique missing anc
    if missing.size == 0 then
      let acc := dag.acceptBlock blk nowMs
      dag := acc.1
      bm := ⟨bm.suspended, refArrayRemove bm.missingBlocks ref⟩
      if acc.2 then
        accepted := accepted.push blk
        let casc := bm.unsuspendCascade dag ref nowMs
        bm := casc.1
        dag := casc.2.1
        for ub in casc.2.2 do
          accepted := accepted.push ub
    else
      let mut mb := refArrayRemove bm.missingBlocks ref
      for m in missing do
        if !(bm.isSuspended m) then
          mb := refArrayAddUnique mb m
          newlyMissing := refArrayAddUnique newlyMissing m
      bm := ⟨bm.suspended.push ⟨blk, missing⟩, mb⟩
  return (bm, dag, accepted, newlyMissing)

/-- Drops missing-ancestor dependencies at `round ≤ dag.gcRound` and unsuspends ready blocks. -/
def BlockManager.gcUnsuspend (bm0 : BlockManager) (dag0 : DagState) (nowMs : TimestampMs) :
    BlockManager × DagState × Array VerifiedBlock := Id.run do
  let gc := dag0.gcRound
  let mut stillSuspended : Array SuspendedBlock := #[]
  let mut ready : Array VerifiedBlock := #[]
  for s in bm0.suspended do
    if s.block.block.round <= gc then
      continue
    let mut m' : Array BlockRef := #[]
    for anc in s.missing do
      if anc.round > gc then
        m' := m'.push anc
    if m'.size == 0 then
      ready := ready.push s.block
    else
      stillSuspended := stillSuspended.push ⟨s.block, m'⟩
  let mut mb : Array BlockRef := #[]
  for m in bm0.missingBlocks do
    if m.round > gc then
      mb := mb.push m
  let mut bm : BlockManager := ⟨stillSuspended, mb⟩
  let mut dag := dag0
  let mut accepted : Array VerifiedBlock := #[]
  for b in sortVerifiedBlocks ready do
    let acc := dag.acceptBlock b nowMs
    dag := acc.1
    if acc.2 then
      accepted := accepted.push b
      let casc := bm.unsuspendCascade dag b.ref nowMs
      bm := casc.1
      dag := casc.2.1
      for ub in casc.2.2 do
        accepted := accepted.push ub
  return (bm, dag, accepted)

-- ------------------------------------------------------------------ LeaderScoring & LeaderSchedule

/-- Reputation scores per authority computed over a range of committed sub-DAGs. -/
structure ReputationScores where
  scores : Array UInt64
  startCommit : CommitIndex
  endCommit : CommitIndex
  deriving Inhabited

/-- Distributed vote scoring accumulator (`zui/src/consensus/leader_scoring.zig`). -/
structure ScoringSubdag where
  leaders : Array BlockRef
  voteRefs : Array BlockRef
  voteTrackers : Array StakeTracker
  startCommit : CommitIndex
  endCommit : CommitIndex
  count : Nat
  deriving Inhabited

def ScoringSubdag.empty : ScoringSubdag := ⟨#[], #[], #[], 0, 0, 0⟩

/-- Absorbs one committed sub-DAG into the distributed vote scorer. -/
def ScoringSubdag.addSubdag (ss : ScoringSubdag) (c : ConsensusCommittee) (sd : CommittedSubDag) : ScoringSubdag := Id.run do
  let idx := sd.commitRef.index
  let startC := if ss.count == 0 then idx else ss.startCommit
  let endC := if idx > ss.endCommit then idx else ss.endCommit
  let mut leaders := refArrayAddUnique ss.leaders sd.leader
  let mut voteRefs := ss.voteRefs
  let mut voteTrackers := ss.voteTrackers
  for blk in sd.blocks do
    let r := blk.block.round
    if r == genesisRound then
      continue
    for anc in blk.block.ancestors do
      if anc.round + 1 != r then
        continue
      if refArrayContains leaders anc then
        if !(refArrayContains voteRefs blk.ref) then
          voteRefs := voteRefs.push blk.ref
          voteTrackers := voteTrackers.push (StakeTracker.empty c.size)
      match refArrayFindIdx voteRefs anc with
      | some vi =>
        let tr := StakeTracker.add voteTrackers[vi]! c blk.block.author
        voteTrackers := voteTrackers.set! vi tr
      | none => pure ()
  return ⟨leaders, voteRefs, voteTrackers, startC, endC, ss.count + 1⟩

/-- Computes per-authority reputation scores by summing vote certificate stakes. -/
def ScoringSubdag.calculateScores (ss : ScoringSubdag) (c : ConsensusCommittee) : ReputationScores := Id.run do
  let mut scores : Array UInt64 := Array.replicate c.size 0
  for i in [0:ss.voteRefs.size] do
    let a := ss.voteRefs[i]!.author.toNat
    if a < scores.size then
      scores := scores.set! a (scores[a]! + ss.voteTrackers[i]!.stake)
  return ⟨scores, ss.startCommit, ss.endCommit⟩

/-- Good/bad leader swap table built from `ReputationScores` (`zui/src/consensus/leader_schedule.zig`). -/
structure LeaderSwapTable where
  goodNodes : Array AuthorityIndex
  badNodes : Array AuthorityIndex
  scores : ReputationScores
  deriving Inhabited

def LeaderSwapTable.empty : LeaderSwapTable := ⟨#[], #[], ⟨#[], 0, 0⟩⟩

def LeaderSwapTable.isBad (tbl : LeaderSwapTable) (a : AuthorityIndex) : Bool := Id.run do
  for b in tbl.badNodes do
    if b == a then
      return true
  return false

/-- Builds a `LeaderSwapTable` swapping up to `swapThresholdPct` (≤ 33%) worst-scoring stake
with the highest-scoring authorities. -/
def LeaderSwapTable.build (c : ConsensusCommittee) (swapThresholdPct : UInt64)
    (scores : ReputationScores) : LeaderSwapTable := Id.run do
  let pct := if swapThresholdPct > 33 then 33 else swapThresholdPct
  if scores.scores.size != c.size || c.size == 0 || pct == 0 then
    return ⟨#[], #[], scores⟩
  -- Build authority indices sorted by descending score (tie-break by ascending index).
  let mut order : Array Nat := Array.emptyWithCapacity c.size
  for i in [0:c.size] do
    order := order.push i
    let mut j := order.size - 1
    for _ in [0:i] do
      if j == 0 then
        break
      let cur := order[j]!
      let prev := order[j - 1]!
      let curS := scores.scores[cur]!
      let prevS := scores.scores[prev]!
      if curS > prevS || (curS == prevS && cur < prev) then
        order := order.set! j prev
        order := order.set! (j - 1) cur
        j := j - 1
      else
        break
  let cutoff : Nat := (pct.toNat * c.totalStake.toNat) / 100
  let mut good : Array AuthorityIndex := #[]
  let mut goodStake : Nat := 0
  for i in [0:order.size] do
    let a := order[i]!
    let s := c.authorities[a]!.stake.toNat
    if goodStake + s > cutoff then
      break
    goodStake := goodStake + s
    good := good.push a.toUInt32
  let mut bad : Array AuthorityIndex := #[]
  let mut badStake : Nat := 0
  for k in [0:order.size] do
    let a := order[order.size - 1 - k]!
    let s := c.authorities[a]!.stake.toNat
    if badStake + s > cutoff then
      break
    badStake := badStake + s
    bad := bad.push a.toUInt32
  return ⟨good, bad, scores⟩

/-- Deterministic swap of a bad leader to a good authority using BLAKE2b-256 `(round, offset)`. -/
def LeaderSwapTable.swap (tbl : LeaderSwapTable) (leader : AuthorityIndex)
    (round : Round) (offset : UInt32) : AuthorityIndex :=
  if offset != 0 || tbl.goodNodes.size == 0 || !(tbl.isBad leader) then
    leader
  else
    let seed := Fast.push32 (Fast.push32 ByteArray.empty round.toUInt64) offset.toUInt64
    let h := Blake2b.hash256 seed
    let pick := (Fast.le64 h 0).toNat % tbl.goodNodes.size
    tbl.goodNodes[pick]!

/-- Leader election policy: deterministic round-robin or BLAKE2b stake-weighted election. -/
inductive ElectionMode where
  | roundRobin
  | stakeWeighted
  deriving Inhabited

structure LeaderSchedule where
  committee : ConsensusCommittee
  mode : ElectionMode
  numLeadersPerRound : UInt32
  swapTable : LeaderSwapTable
  deriving Inhabited

def LeaderSchedule.init (c : ConsensusCommittee) (mode : ElectionMode)
    (numLeadersPerRound : UInt32) : LeaderSchedule :=
  let n := if numLeadersPerRound == 0 then 1 else numLeadersPerRound
  ⟨c, mode, n, LeaderSwapTable.empty⟩

/-- Elects the raw (pre-swap) leader for `(round, leaderOffset)`. -/
def LeaderSchedule.electRawLeader (ls : LeaderSchedule) (round : Round)
    (leaderOffset : UInt32) : AuthorityIndex := Id.run do
  let n := ls.committee.size
  if n == 0 then
    return 0
  match ls.mode with
  | .roundRobin =>
    return ((round.toNat + leaderOffset.toNat) % n).toUInt32
  | .stakeWeighted =>
    -- Deterministic stake-weighted selection without replacement up to `leaderOffset`.
    let steps := if leaderOffset.toNat < n then leaderOffset.toNat else n - 1
    let mut chosen : Array Bool := Array.replicate n false
    let mut result : Nat := 0
    for step in [0:steps + 1] do
      let mut remStake : Nat := 0
      for i in [0:n] do
        if !chosen[i]! then
          remStake := remStake + ls.committee.authorities[i]!.stake.toNat
      if remStake == 0 then
        break
      let seed := Fast.push32 (Fast.push32 ByteArray.empty round.toUInt64) step.toUInt64
      let h := Blake2b.hash256 seed
      let target := (Fast.le64 h 0).toNat % remStake
      let mut acc : Nat := 0
      let mut picked : Nat := 0
      for i in [0:n] do
        if !chosen[i]! then
          acc := acc + ls.committee.authorities[i]!.stake.toNat
          if acc > target then
            picked := i
            break
      chosen := chosen.set! picked true
      result := picked
    return result.toUInt32

/-- Elects the effective leader for `(round, leaderOffset)`, applying the bad-node swap table. -/
def LeaderSchedule.electLeader (ls : LeaderSchedule) (round : Round)
    (leaderOffset : UInt32) : AuthorityIndex :=
  let raw := ls.electRawLeader round leaderOffset
  ls.swapTable.swap raw round leaderOffset

def LeaderSchedule.updateSwapTable (ls : LeaderSchedule) (swapThresholdPct : UInt64)
    (scores : ReputationScores) : LeaderSchedule :=
  { ls with swapTable := LeaderSwapTable.build ls.committee swapThresholdPct scores }

end Sui.Consensus
