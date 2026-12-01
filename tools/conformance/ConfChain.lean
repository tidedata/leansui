import ConfCommittees

/-!
# Suites `corpus-chain` and `corpus` (epoch index)

`corpus-chain` (zui CONTRACTS.md 3.3): for every adjacent pair `seq, seq + 1` in the corpus, the
later summary links to the earlier one: `Sui.chainStep` (the next sequence number,
`previous_digest` equal to the earlier summary's `CheckpointSummary::` digest, the epoch the same
or, only after an end-of-epoch checkpoint, the next) and `network_total_transactions` grows by
exactly the later checkpoint's transaction count.

`corpus`'s cross-check of the epoch index (`epochs.jsonl`, `GetEpoch` from Mysten's archive)
against the blobs, read by the client: every checkpoint's sequence number lies in its epoch's
range, it is end-of-epoch exactly when it is its epoch's last, and an end-of-epoch checkpoint's
next protocol version is the next epoch's; and every completed epoch's first and last checkpoint
is in the corpus (the open epoch's first).
-/

namespace Conf.Chain
open Sui

/-- `x` is an element of the ascending array `a`. -/
def contains (a : Array Nat) (x : Nat) : Bool := Id.run do
  let mut lo := 0
  let mut hi := a.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if a[mid]! == x then
      return true
    if a[mid]! < x then
      lo := mid + 1
    else
      hi := mid
  return false

structure Counts where
  pairs : Nat
  pairsDiffer : Nat
  blobs : Nat
  blobsDiffer : Nat
  epochs : Nat
  epochsDiffer : Nat
  deriving Inhabited

/-- The summary span of a blob (`0x01 ++ BCS(CheckpointData)`), or an empty span when it does
not decode. -/
def summarySpan (b : ByteArray) : Bcs.Span :=
  if b.size == 0 || b[0]! != 1 then ⟨0, 0⟩
  else
    let c := checkpointSummary b (Bcs.enter (Bcs.start 1))
    if c.err != 0 then ⟨0, 0⟩ else ⟨1, c.pos - 1⟩

/-- Runs over `seqs` (every checkpoint of the corpus, ascending). Pairs are checked whose later
member is in `seqs[from_, to_)`, and the epoch index for those blobs, so shards can split the work;
the epoch presence items run in the shard with `from_ == 0`. -/
def run (st : Store) (seqs : Array Nat) (from_ to_ : Nat) : IO Counts := do
  let mut c : Counts := ⟨0, 0, 0, 0, 0, 0⟩
  let mut prevSeq := 0
  let mut prev : Option Prev := none
  let mut prevNtt : UInt64 := 0
  let start := if from_ > 0 then from_ - 1 else 0
  for k in [start:to_] do
    let seq := seqs[k]!
    let b ← IO.FS.readBinFile s!"{st.corpus}/chk/{seq}.chk"
    let sp := summarySpan b
    let s := Summary.parse b sp
    if k >= from_ then
      -- the epoch index
      c := { c with blobs := c.blobs + 1 }
      let e := s.epoch.toNat
      let mut d := ""
      if sp.len == 0 || !s.ok then
        d := "the summary does not decode"
      else if s.sequenceNumber.toNat != seq then
        d := s!"the summary says sequence {s.sequenceNumber}"
      else if e >= st.first.size then
        d := s!"epoch {e} is not in epochs.jsonl"
      else
        let inRange := seq >= st.first[e]! && (!st.hasLast[e]! || seq <= st.last[e]!)
        let isLast := st.hasLast[e]! && seq == st.last[e]!
        if !inRange then
          d := s!"outside epoch {e}'s range"
        else if s.endOfEpoch != isLast then
          d := s!"end of epoch {s.endOfEpoch}, epoch {e}'s last is {st.last[e]!}"
        else if s.endOfEpoch && e + 1 < st.pv.size && s.nextProtocolVersion.toNat != st.pv[e + 1]! then
          d := s!"next protocol version {s.nextProtocolVersion}, epoch {e + 1} has {st.pv[e + 1]!}"
      if d != "" then
        c := { c with blobsDiffer := c.blobsDiffer + 1 }
        IO.println s!"DIFF corpus {seq}: {d}"
      -- the pair (seq - 1, seq)
      match prev with
      | none => pure ()
      | some p =>
        if prevSeq + 1 == seq then
          c := { c with pairs := c.pairs + 1 }
          let r := index b
          let mut why := ""
          if r.err != 0 then
            why := "the later checkpoint does not decode"
          else if !chainStep s b p then
            why := "chain step fails"
          else if s.networkTotalTransactions != prevNtt + r.idx.txs.size.toUInt64 then
            why := s!"network_total_transactions {s.networkTotalTransactions}, expected {prevNtt} + {r.idx.txs.size}"
          if why != "" then
            c := { c with pairsDiffer := c.pairsDiffer + 1 }
            IO.println s!"DIFF corpus-chain {prevSeq}->{seq}: {why}"
    if sp.len == 0 then
      prev := none
    else
      prev := some ⟨summaryDigest b sp, s.sequenceNumber, s.epoch, s.endOfEpoch⟩
    prevSeq := seq
    prevNtt := s.networkTotalTransactions
  if from_ == 0 then
    for e in [0:st.first.size] do
      c := { c with epochs := c.epochs + 1 }
      let mut d := ""
      if !contains seqs st.first[e]! then
        d := s!"first checkpoint {st.first[e]!} missing"
      else if st.hasLast[e]! && !contains seqs st.last[e]! then
        d := s!"last checkpoint {st.last[e]!} missing"
      if d != "" then
        c := { c with epochsDiffer := c.epochsDiffer + 1 }
        IO.println s!"DIFF corpus epoch/{e}: {d}"
  return c

end Conf.Chain
