import Sui.Types

/-!
# A checkpoint blob, indexed in place

The archive's checkpoint blob is `0x01 ++ BCS(CheckpointData)`:

```
CheckpointData {
  checkpoint_summary: CertifiedCheckpointSummary = Envelope { data: CheckpointSummary,
                                                             auth_signature: AuthorityStrongQuorumSignInfo },
  checkpoint_contents: CheckpointContents,
  transactions: Vec<CheckpointTransaction {
    transaction: Envelope<SenderSignedData, EmptySignInfo>,
    effects: TransactionEffects,
    events: Option<TransactionEvents>,
    input_objects: Vec<Object>,
    output_objects: Vec<Object>,
  }>,
}
```

`index` validates every byte of it with Rust's decode rules (`Sui.Types`) in one pass and
records where each value lies, as zui's `types.indexCheckpointData` does: the summary, the
certificate, the contents, and per transaction its envelope, its `TransactionData` (the bytes
after the one-element vector length and the 3 intent bytes), each user signature (with its
length prefix), the effects, the events and every input and output object. Digests are then
taken over those ranges directly (`Sui.Digest`), and fields are read in place (`Summary.parse`,
`SigInfo.parse`).
-/

namespace Sui
open Bcs

structure TxIndex where
  /-- The `Transaction` envelope (`SenderSignedData` and its empty signature info). -/
  transaction : Span
  /-- `TransactionData`. -/
  data : Span
  /-- Signatures `sigs[sigFirst, sigFirst + sigCount)`, each with its length prefix. -/
  sigFirst : Nat
  sigCount : Nat
  effects : Span
  hasEvents : Bool
  /-- `TransactionEvents` (meaningful when `hasEvents`). -/
  events : Span
  /-- Input objects `objs[inFirst, inFirst + inCount)`, outputs after them. -/
  inFirst : Nat
  inCount : Nat
  outFirst : Nat
  outCount : Nat
  deriving Inhabited

structure Index where
  /-- `CheckpointSummary`. -/
  summary : Span
  /-- `AuthorityStrongQuorumSignInfo`. -/
  sig : Span
  contents : Span
  txs : Array TxIndex
  sigs : Array Span
  objs : Array Span
  deriving Inhabited

/-- The result of `index`: `err` is 0 when the blob is a valid `CheckpointData`; otherwise a
`Bcs` error code and `at_` where it was found. -/
structure Indexed where
  err : Nat
  at_ : Nat
  idx : Index
  deriving Inhabited

def spanFrom (start : Nat) (c : Cur) : Span := ⟨start, c.pos - start⟩

def emptySpan : Span := ⟨0, 0⟩

/-- Validates `blob` (`0x01 ++ BCS(CheckpointData)`) completely and indexes it. -/
def index (blob : ByteArray) : Indexed := Id.run do
  let b := blob
  let mut idx : Index := ⟨emptySpan, emptySpan, emptySpan, #[], #[], #[]⟩
  if b.size == 0 then
    return ⟨errEnd, 0, idx⟩
  if b[0]! != 1 then
    return ⟨errTag, 0, idx⟩
  let mut c := enter (start 1)
  let mut s := c.pos
  c := checkpointSummary b c
  idx := { idx with summary := spanFrom s c }
  s := c.pos
  c := quorumSignInfo b c
  idx := { idx with sig := spanFrom s c }
  c := leave c
  s := c.pos
  c := checkpointContents b c
  idx := { idx with contents := spanFrom s c }
  let n := length b c
  c := n.cur
  if c.err != 0 then
    return ⟨c.err, c.pos, idx⟩
  let mut txs : Array TxIndex := #[]
  let mut sigs : Array Span := #[]
  let mut objs : Array Span := #[]
  for _ in [0:n.val] do
    -- CheckpointTransaction; Envelope; SenderSignedData; its one-element vector
    c := enter c
    let txStart := c.pos
    c := enter (enter c)
    let count := length b c
    c := count.cur
    if c.err != 0 then
      break
    if count.val != 1 then
      -- Rust reads the elements before it checks the length
      for _ in [0:count.val] do
        c := enter c
        let st := c.pos
        c := vecGenericSig b (leave (transactionData b (take b (enter c) 3)))
        c := leave c
        if c.err == 0 && !(b[st]! == 0 && b[st + 1]! == 0 && b[st + 2]! == 0) then
          c := fail c errValue
        if c.err != 0 then
          break
      c := fail c errValue
      break
    -- SenderSignedTransaction { intent_message: IntentMessage { intent, value }, tx_signatures }
    c := enter (enter c)
    let intentAt := c.pos
    -- Intent { scope, version, app_id }: three enum bytes (checked below as 00 00 00)
    c := leave (take b (enter c) 3)
    s := c.pos
    c := transactionData b c
    let data := spanFrom s c
    c := leave c
    let ns := length b c
    c := ns.cur
    let sigFirst := sigs.size
    for _ in [0:ns.val] do
      s := c.pos
      c := genericSig b c
      if c.err != 0 then
        break
      sigs := sigs.push (spanFrom s c)
    c := leave c
    -- Rust's SenderSignedTransaction checks the intent after the whole struct
    if c.err == 0 && !(b[intentAt]! == 0 && b[intentAt + 1]! == 0 && b[intentAt + 2]! == 0) then
      c := fail c errValue
    c := leave c
    -- EmptySignInfo, then out of the envelope
    c := leave (leave (enter c))
    let transaction := spanFrom txStart c
    s := c.pos
    c := effects b c
    let eff := spanFrom s c
    let ev := option b c
    c := ev.cur
    let mut evSpan := emptySpan
    if ev.val == 1 then
      s := c.pos
      c := events b c
      evSpan := spanFrom s c
    let ni := length b c
    c := ni.cur
    let inFirst := objs.size
    for _ in [0:ni.val] do
      s := c.pos
      c := object b c
      if c.err != 0 then
        break
      objs := objs.push (spanFrom s c)
    let no := length b c
    c := no.cur
    let outFirst := objs.size
    for _ in [0:no.val] do
      s := c.pos
      c := object b c
      if c.err != 0 then
        break
      objs := objs.push (spanFrom s c)
    c := leave c
    if c.err != 0 then
      break
    txs := txs.push ⟨transaction, data, sigFirst, sigs.size - sigFirst, eff, ev.val == 1, evSpan,
      inFirst, ni.val, outFirst, no.val⟩
  c := finish b c
  return ⟨c.err, c.pos, { idx with txs := txs, sigs := sigs, objs := objs }⟩

-- ------------------------------------------------------------------ the summary's fields

/-- The fields of a `CheckpointSummary` the verifier reads. Digests are offsets of their 32
bytes in the blob. -/
structure Summary where
  span : Span
  epoch : UInt64
  sequenceNumber : UInt64
  networkTotalTransactions : UInt64
  contentDigest : Nat
  hasPrevious : Bool
  previousDigest : Nat
  /-- `epoch_rolling_gas_cost_summary`: computation, storage, rebate, non-refundable fee. -/
  computationCost : UInt64
  storageCost : UInt64
  storageRebate : UInt64
  nonRefundableStorageFee : UInt64
  timestampMs : UInt64
  /-- `checkpoint_commitments` (the whole vector). -/
  commitments : Span
  endOfEpoch : Bool
  /-- Next epoch's committee: `committeeCount` entries of 105 bytes from `committeeAt`, each a
  length byte 96, the BLS key (compressed G2) and the stake (u64). -/
  committeeAt : Nat
  committeeCount : Nat
  nextProtocolVersion : UInt64
  /-- `epochCommitments` of the end-of-epoch data. -/
  epochCommitments : Span
  versionSpecificData : Span
  /-- false when the bytes are not a summary (they must have been validated by `index`). -/
  ok : Bool
  deriving Inhabited

def committeeEntry : Nat := 1 + 96 + 8

/-- Reads the fields of the summary at `s` (a span `index` produced). -/
def Summary.parse (b : ByteArray) (s : Span) : Summary := Id.run do
  let mut out : Summary := ⟨s, 0, 0, 0, 0, false, 0, 0, 0, 0, 0, 0, emptySpan, false, 0, 0, 0,
    emptySpan, emptySpan, false⟩
  let o := s.off
  if s.len < 8 * 3 + 33 + 1 then
    return out
  out := { out with epoch := u64At b o, sequenceNumber := u64At b (o + 8),
                    networkTotalTransactions := u64At b (o + 16), contentDigest := o + 25 }
  let mut c := start (o + 57)
  if u8At b (o + 57) == 1 then
    out := { out with hasPrevious := true, previousDigest := o + 59 }
    c := take b c 34
  else
    c := take b c 1
  let g := c.pos
  out := { out with computationCost := u64At b g, storageCost := u64At b (g + 8),
                    storageRebate := u64At b (g + 16), nonRefundableStorageFee := u64At b (g + 24),
                    timestampMs := u64At b (g + 32) }
  c := take b c 40
  let cs := c.pos
  c := vecCommitment b c
  out := { out with commitments := spanFrom cs c }
  let t := option b c
  c := t.cur
  if t.val == 1 then
    let n := length b c
    out := { out with endOfEpoch := true, committeeAt := n.cur.pos, committeeCount := n.val }
    c := fixedItems b n.cur n.val committeeEntry
    out := { out with nextProtocolVersion := u64At b c.pos }
    c := u64 b c
    let es := c.pos
    c := vecCommitment b c
    out := { out with epochCommitments := spanFrom es c }
  let vs := c.pos
  c := bytes b c
  out := { out with versionSpecificData := spanFrom vs c }
  return { out with ok := c.err == 0 && c.pos == s.stop }

/-- The BLS key of committee entry `i` of an end-of-epoch summary. -/
def Summary.committeeKey (s : Summary) (b : ByteArray) (i : Nat) : ByteArray :=
  b.extract (s.committeeAt + committeeEntry * i + 1) (s.committeeAt + committeeEntry * i + 97)

def Summary.committeeStake (s : Summary) (b : ByteArray) (i : Nat) : UInt64 :=
  u64At b (s.committeeAt + committeeEntry * i + 97)

/-- `AuthorityStrongQuorumSignInfo { epoch, signature: [u8; 48], signers_map }`. -/
structure SigInfo where
  epoch : UInt64
  /-- Offset of the 48-byte aggregate signature (compressed G1). -/
  signature : Nat
  /-- The serialized roaring bitmap of signer indices (without its length prefix). -/
  bitmap : Span
  deriving Inhabited

def SigInfo.parse (b : ByteArray) (s : Span) : SigInfo :=
  let n := length b (start (s.off + 56))
  ⟨u64At b s.off, s.off + 8, ⟨n.cur.pos, n.val⟩⟩

-- ------------------------------------------------------------------ per-transaction facts

/-- The `TransactionKind` variant names, as the truth files print them. -/
def kindName (k : Nat) : String :=
  if k == 0 then "ProgrammableTransaction" else if k == 1 then "ChangeEpoch"
  else if k == 2 then "Genesis" else if k == 3 then "ConsensusCommitPrologue"
  else if k == 4 then "AuthenticatorStateUpdate" else if k == 5 then "EndOfEpochTransaction"
  else if k == 6 then "RandomnessStateUpdate" else if k == 7 then "ConsensusCommitPrologueV2"
  else if k == 8 then "ConsensusCommitPrologueV3" else if k == 9 then "ConsensusCommitPrologueV4"
  else if k == 10 then "ProgrammableSystemTransaction" else "?"

/-- The `TransactionKind` variant of validated `TransactionData` at `s` (after the `V1` tag). -/
def txKind (b : ByteArray) (s : Span) : Nat := (uleb32 b (start (s.off + 1))).val

/-- True when the effects at `s` say the transaction failed (`ExecutionStatus::Failure`). -/
def txFailed (b : ByteArray) (s : Span) : Bool := u8At b (s.off + 1) == 1

/-- The effects version: 0 for V1, 1 for V2. -/
def effectsVersion (b : ByteArray) (s : Span) : Nat := u8At b s.off

end Sui
