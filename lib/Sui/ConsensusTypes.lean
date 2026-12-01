import Fast
import Crypto.Blake2b
import Crypto.Ed25519

/-!
# Mysticeti Consensus Core Types, Committee & Block Signing

Pure Lean 4 data types, committee quorum arithmetic, canonical block/commit
serialization, BLAKE2b-256 digests, and Ed25519 block signing/verification
matching `zui/src/consensus/types.zig`, `committee.zig`, and `digest.zig`
(Mysten Sui Mysticeti v2).

Dual-compatible with both `build/leanc-host` and official Lean 4.36.0.
-/

namespace Sui.Consensus

abbrev AuthorityIndex := UInt32
abbrev Round := UInt32
abbrev Epoch := UInt64
abbrev Stake := UInt64
abbrev TimestampMs := UInt64
abbrev CommitIndex := UInt32
abbrev TransactionIndex := UInt16
abbrev BlockDigest := ByteArray
abbrev CommitDigest := ByteArray

def genesisRound : Round := 0
def minimumWaveLength : Round := 3
def digestLength : Nat := 32
def maxRound : Round := 0xFFFFFFFF
def maxCommitIndex : CommitIndex := 0xFFFFFFFF

/-- Saturating increment for `Round` (prevents `UInt32` wraparound). -/
def roundInc (r : Round) : Round :=
  if r < maxRound then r + 1 else r

/-- Saturating increment for `CommitIndex` (prevents `UInt32` wraparound). -/
def commitInc (idx : CommitIndex) : CommitIndex :=
  if idx < maxCommitIndex then idx + 1 else idx

/-- 32 zero bytes (genesis/initial commit previous digest). -/
def zeroDigest : ByteArray := Fast.zeroed digestLength digestLength

/-- `Intent { scope = ConsensusBlock (8), version = V0 (0), app = Consensus (2) }`. -/
def consensusBlockIntent : ByteArray :=
  ((ByteArray.empty.push 8).push 0).push 2

/-- Strict lexicographic byte order on `ByteArray` (proper prefix is smaller). -/
def bytesLess (a b : ByteArray) : Bool := Id.run do
  let n := if a.size < b.size then a.size else b.size
  for i in [0:n] do
    if a[i]! < b[i]! then
      return true
    if a[i]! > b[i]! then
      return false
  return a.size < b.size

-- ------------------------------------------------------------------ DAG references & slots

/-- `consensus_types::block::BlockRef`, ordered by `(round, author, digest)`. -/
structure BlockRef where
  round : Round
  author : AuthorityIndex
  digest : BlockDigest
  deriving Inhabited

def BlockRef.beq (a b : BlockRef) : Bool :=
  a.round == b.round && a.author == b.author && a.digest == b.digest

def BlockRef.lt (a b : BlockRef) : Bool :=
  if a.round != b.round then a.round < b.round
  else if a.author != b.author then a.author < b.author
  else bytesLess a.digest b.digest

/-- One `(round, authority)` position in the Mysticeti DAG. -/
structure Slot where
  round : Round
  authority : AuthorityIndex
  deriving Inhabited

def Slot.beq (a b : Slot) : Bool :=
  a.round == b.round && a.authority == b.authority

def Slot.lt (a b : Slot) : Bool :=
  if a.round != b.round then a.round < b.round
  else a.authority < b.authority

-- ------------------------------------------------------------------ transactions, votes & commits

/-- An opaque consensus transaction payload. -/
structure ConsensusTx where
  data : ByteArray
  deriving Inhabited

/-- Fast-path reject votes cast by a block on an earlier block's transactions. -/
structure BlockTxVotes where
  blockRef : BlockRef
  rejects : Array TransactionIndex
  deriving Inhabited

/-- Reference to a finalized/linearized commit `(index, digest)`. -/
structure CommitRef where
  index : CommitIndex
  digest : CommitDigest
  deriving Inhabited

def CommitRef.beq (a b : CommitRef) : Bool :=
  a.index == b.index && a.digest == b.digest

/-- A Mysticeti consensus block (header, causal ancestors, transactions, votes, Ed25519 signature). -/
structure Block where
  epoch : Epoch
  round : Round
  author : AuthorityIndex
  timestampMs : TimestampMs
  ancestors : Array BlockRef
  transactions : Array ConsensusTx
  txVotes : Array BlockTxVotes
  commitVotes : Array CommitRef
  signature : ByteArray
  deriving Inhabited

def Block.slot (b : Block) : Slot :=
  ⟨b.round, b.author⟩

/-- A block bundled with its canonical 32-byte BLAKE2b-256 digest. -/
structure VerifiedBlock where
  block : Block
  digest : BlockDigest
  deriving Inhabited

def VerifiedBlock.ref (vb : VerifiedBlock) : BlockRef :=
  ⟨vb.block.round, vb.block.author, vb.digest⟩

def VerifiedBlock.slot (vb : VerifiedBlock) : Slot :=
  vb.block.slot

/-- Per-block rejected transaction indices emitted by `CommitFinalizer`. -/
structure RejectedInBlock where
  blockRef : BlockRef
  indices : Array TransactionIndex
  deriving Inhabited

/-- Output of Mysticeti consensus linearization & finalization for one committed leader. -/
structure CommittedSubDag where
  leader : BlockRef
  blocks : Array VerifiedBlock
  timestampMs : TimestampMs
  commitRef : CommitRef
  previousCommitDigest : CommitDigest
  rejectedByBlock : Array RejectedInBlock
  acceptedTxCount : Nat
  rejectedTxCount : Nat
  deriving Inhabited

/-- The committer's status for one leader slot. -/
inductive LeaderStatus where
  | commit (block : VerifiedBlock)
  | skip (slot : Slot)
  | undecided (slot : Slot)
  deriving Inhabited

def LeaderStatus.round (s : LeaderStatus) : Round :=
  match s with
  | .commit b => b.block.round
  | .skip sl => sl.round
  | .undecided sl => sl.round

def LeaderStatus.slot (s : LeaderStatus) : Slot :=
  match s with
  | .commit b => b.slot
  | .skip sl => sl
  | .undecided sl => sl

def LeaderStatus.isDecided (s : LeaderStatus) : Bool :=
  match s with
  | .undecided _ => false
  | _ => true

def LeaderStatus.isCommit (s : LeaderStatus) : Bool :=
  match s with
  | .commit _ => true
  | _ => false

def LeaderStatus.isSkip (s : LeaderStatus) : Bool :=
  match s with
  | .skip _ => true
  | _ => false

/-- A decided leader slot emitted by `UniversalCommitter.decideLeaders`. -/
inductive DecidedLeader where
  | commit (block : VerifiedBlock) (direct : Bool)
  | skip (slot : Slot)
  deriving Inhabited

def DecidedLeader.slot (d : DecidedLeader) : Slot :=
  match d with
  | .commit b _ => b.slot
  | .skip sl => sl

-- ------------------------------------------------------------------ committee & stake thresholds

/-- One authority entry in a Mysticeti consensus committee. -/
structure AuthorityInfo where
  stake : Stake
  protocolKey : ByteArray
  deriving Inhabited

/-- Overflow-free quorum threshold: for `total > 0`, equals `2 * total / 3 + 1 = total - (total - 1) / 3`. -/
def quorumThresholdOf (total : Stake) : Stake :=
  if total == 0 then 0 else total - (total - 1) / 3

/-- Overflow-free validity threshold: for `total > 0`, equals `total / 3 + 1`. -/
def validityThresholdOf (total : Stake) : Stake :=
  if total == 0 then 0 else total / 3 + 1

/-- Mysticeti committee for one epoch with total stake and BFT quorum/validity thresholds. -/
structure ConsensusCommittee where
  epoch : Epoch
  authorities : Array AuthorityInfo
  totalStake : Stake
  deriving Inhabited

/-- Builds a validated `ConsensusCommittee` (non-empty, positive total stake, no `UInt64` overflow). -/
def ConsensusCommittee.new (epoch : Epoch) (authorities : Array AuthorityInfo) : Option ConsensusCommittee := Id.run do
  if authorities.size == 0 then
    return none
  let mut total : Stake := 0
  for a in authorities do
    let next := total + a.stake
    if next < total then
      return none
    total := next
  if total == 0 then
    return none
  return some ⟨epoch, authorities, total⟩

def ConsensusCommittee.size (c : ConsensusCommittee) : Nat :=
  c.authorities.size

def ConsensusCommittee.isValidIndex (c : ConsensusCommittee) (idx : AuthorityIndex) : Bool :=
  idx.toNat < c.authorities.size

def ConsensusCommittee.stakeOf (c : ConsensusCommittee) (idx : AuthorityIndex) : Stake :=
  if idx.toNat < c.authorities.size then c.authorities[idx.toNat]!.stake else 0

def ConsensusCommittee.keyOf (c : ConsensusCommittee) (idx : AuthorityIndex) : ByteArray :=
  if idx.toNat < c.authorities.size then c.authorities[idx.toNat]!.protocolKey else ByteArray.empty

def ConsensusCommittee.quorumThreshold (c : ConsensusCommittee) : Stake :=
  quorumThresholdOf c.totalStake

def ConsensusCommittee.validityThreshold (c : ConsensusCommittee) : Stake :=
  validityThresholdOf c.totalStake

def ConsensusCommittee.reachedQuorum (c : ConsensusCommittee) (s : Stake) : Bool :=
  c.totalStake > 0 && s >= c.quorumThreshold

def ConsensusCommittee.reachedValidity (c : ConsensusCommittee) (s : Stake) : Bool :=
  c.totalStake > 0 && s >= c.validityThreshold

/-- Deduplicating per-authority stake accumulator (counts each validator's stake at most once). -/
structure StakeTracker where
  seen : Array Bool
  stake : Stake
  deriving Inhabited

def StakeTracker.empty (n : Nat) : StakeTracker :=
  ⟨Array.replicate n false, 0⟩

def StakeTracker.hasSeen (st : StakeTracker) (idx : AuthorityIndex) : Bool :=
  if idx.toNat < st.seen.size then st.seen[idx.toNat]! else false

def StakeTracker.add (st : StakeTracker) (c : ConsensusCommittee) (idx : AuthorityIndex) : StakeTracker :=
  let i := idx.toNat
  if i < c.authorities.size && i < st.seen.size then
    if st.seen[i]! then st
    else ⟨st.seen.set! i true, st.stake + c.authorities[i]!.stake⟩
  else st

-- ------------------------------------------------------------------ canonical encoding, digests & Ed25519

/-- Appends exactly 32 bytes from `d` (zero-padded if shorter, truncated if longer). -/
def pushFixed32 (out : ByteArray) (d : ByteArray) : ByteArray := Id.run do
  let mut b := out
  let n := if d.size < digestLength then d.size else digestLength
  for i in [0:n] do
    b := b.push d[i]!
  if n < digestLength then
    b := Fast.pushZeros b (digestLength - n)
  return b

/-- Appends a canonical length-prefixed byte string (`u32 LE length || bytes`). -/
def pushLenBytes (out : ByteArray) (bs : ByteArray) : ByteArray :=
  Fast.push32 out bs.size.toUInt64 ++ bs

/-- Canonical encoding of a `BlockRef` (`round:u32 || author:u32 || digest:32B`). -/
def encodeBlockRef (out : ByteArray) (r : BlockRef) : ByteArray :=
  pushFixed32 (Fast.push32 (Fast.push32 out r.round.toUInt64) r.author.toUInt64) r.digest

/-- Canonical encoding of a `CommitRef` (`index:u32 || digest:32B`). -/
def encodeCommitRef (out : ByteArray) (cr : CommitRef) : ByteArray :=
  pushFixed32 (Fast.push32 out cr.index.toUInt64) cr.digest

/-- Canonical inner encoding of a `Block` (everything except `signature`). -/
def encodeBlockInner (b : Block) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 128
  out := out.push 2 -- BlockV2 tag
  out := Fast.push64 out b.epoch
  out := Fast.push32 out b.round.toUInt64
  out := Fast.push32 out b.author.toUInt64
  out := Fast.push64 out b.timestampMs
  out := Fast.push32 out b.ancestors.size.toUInt64
  for a in b.ancestors do
    out := encodeBlockRef out a
  out := Fast.push32 out b.transactions.size.toUInt64
  for tx in b.transactions do
    out := pushLenBytes out tx.data
  out := Fast.push32 out b.txVotes.size.toUInt64
  for tv in b.txVotes do
    out := encodeBlockRef out tv.blockRef
    out := Fast.push32 out tv.rejects.size.toUInt64
    for idx in tv.rejects do
      out := Fast.push16 out idx.toUInt64
  out := Fast.push32 out b.commitVotes.size.toUInt64
  for cv in b.commitVotes do
    out := encodeCommitRef out cv
  return out

/-- `InnerBlockDigest = Blake2b256(encodeBlockInner b)`. -/
def innerBlockDigest (b : Block) : BlockDigest :=
  Blake2b.hash256 (encodeBlockInner b)

/-- The exact 35-byte message signed by the block author: `[8, 0, 2] ++ InnerBlockDigest`. -/
def blockSigningMessage (b : Block) : ByteArray :=
  consensusBlockIntent ++ innerBlockDigest b

/-- Canonical signed block wire bytes: `encodeBlockInner b || len(sig):u32 || sig`. -/
def encodeSignedBlock (b : Block) : ByteArray :=
  pushLenBytes (encodeBlockInner b) b.signature

/-- `BlockDigest = Blake2b256(encodeSignedBlock b)` (always 32 bytes). -/
def computeBlockDigest (b : Block) : BlockDigest :=
  Blake2b.hash256 (encodeSignedBlock b)

/-- Signs a block using the author's 32-byte Ed25519 seed and public key. -/
def signBlock (seed pk : ByteArray) (b : Block) : Block :=
  let msg := blockSigningMessage b
  { b with signature := Ed25519.sign seed pk msg }

/-- Verifies a block's Ed25519 signature against its author's committee protocol key. -/
def verifyBlockSig (c : ConsensusCommittee) (b : Block) : Bool :=
  if !(c.isValidIndex b.author) then false
  else
    let pk := c.keyOf b.author
    Ed25519.verify pk b.signature (blockSigningMessage b)

/-- Wraps a block together with its computed BLAKE2b-256 `BlockDigest`. -/
def makeVerifiedBlock (b : Block) : VerifiedBlock :=
  ⟨b, computeBlockDigest b⟩

/-- Deterministic genesis block (round 0, empty ancestors/txs/signature) for one authority. -/
def genesisBlock (epoch : Epoch) (author : AuthorityIndex) (timestampMs : TimestampMs) : VerifiedBlock :=
  makeVerifiedBlock ⟨epoch, genesisRound, author, timestampMs, #[], #[], #[], #[], ByteArray.empty⟩

/-- Deterministic genesis blocks for all authorities in `c`, indexed `0 .. c.size - 1`. -/
def genesisBlocks (c : ConsensusCommittee) (timestampMs : TimestampMs) : Array VerifiedBlock := Id.run do
  let mut out : Array VerifiedBlock := Array.emptyWithCapacity c.size
  for i in [0:c.size] do
    out := out.push (genesisBlock c.epoch i.toUInt32 timestampMs)
  return out

/-- Canonical encoding of a `CommitV1` for computing its `CommitDigest`. -/
def encodeCommit (index : CommitIndex) (prevDigest : CommitDigest) (timestampMs : TimestampMs)
    (leader : BlockRef) (blocks : Array BlockRef) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 128
  out := out.push 1 -- CommitV1 tag
  out := Fast.push32 out index.toUInt64
  out := pushFixed32 out prevDigest
  out := Fast.push64 out timestampMs
  out := encodeBlockRef out leader
  out := Fast.push32 out blocks.size.toUInt64
  for r in blocks do
    out := encodeBlockRef out r
  return out

/-- `CommitDigest = Blake2b256(encodeCommit ...)` (always 32 bytes). -/
def computeCommitDigest (index : CommitIndex) (prevDigest : CommitDigest) (timestampMs : TimestampMs)
    (leader : BlockRef) (blocks : Array BlockRef) : CommitDigest :=
  Blake2b.hash256 (encodeCommit index prevDigest timestampMs leader blocks)

end Sui.Consensus
