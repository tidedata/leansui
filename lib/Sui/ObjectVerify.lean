import Sui.Bundle
import Encoding.Protobuf
import Encoding.Base58

/-!
# Light-Mode Sui Object Verification API

Pure, zero-I/O cryptographic verification of Sui objects against a trusted validator committee
chain anchored at genesis (`data/epochs/mainnet.epochs`).

Given:
1. A persistable `TrustedCommittee` for epoch `E` (derived by walking `Bundle` from the hard-coded
   mainnet genesis anchor `mainnetGenesisDigest` and advancing across end-of-epoch checkpoints via
   BLS12-381 quorum certificates),
2. A checkpoint's `CheckpointSummary` BCS, `AuthorityStrongQuorumSignInfo` BCS, and
   `CheckpointContents` BCS (or a raw `sui.rpc.v2.GetCheckpointResponse` / `Checkpoint` protobuf),
3. The `TransactionEffects` BCS of the transaction that produced the object, and
4. The `Object` BCS bytes,

`verifyObject` proves the complete chain:
1. `CheckpointSummary` + `AuthorityStrongQuorumSignInfo` validate under Rust/BCS rules, belong to
   `TrustedCommittee.epoch`, and carry a valid BLS12-381 aggregate signature from >= 2/3 stake.
2. `BLAKE2b-256("CheckpointContents::" ++ contentsBcs)` equals `summary.content_digest`.
3. `contentsBcs` validates as `CheckpointContents` (V1 or V2) and contains the `(txDigest,
   effectsDigest)` pair matching `BLAKE2b-256("TransactionEffects::" ++ effectsBcs)`.
4. `effectsBcs` validates as `TransactionEffects` (V1 or V2) and its `transaction_digest` matches
   the certified `txDigest`.
5. `effectsBcs` lists the object `(id, version, objectDigest, owner)` as a created, mutated, or
   unwrapped output.
6. `objectBcs` validates as `Object`, `BLAKE2b-256("Object::" ++ objectBcs)` equals the effects'
   `objectDigest`, and `(id, version, owner, previous_transaction)` all match.

Also exposes raw-bytes ABI entrypoints (`bootstrapCommitteeBytes`, `advanceCommitteeBytes`,
`verifyObjectBundleBytes`) so wasm32 host exports can invoke the exact same pure Lean code.
-/

namespace Sui
open Bcs

-- ------------------------------------------------------------------ error & result types

/-- Explicit refusal reason returned when object verification or committee advancement fails. -/
inductive ObjectVerifyError where
  | parseError (detail : String)
  | epochMismatch (committeeEpoch : UInt64) (checkpointEpoch : UInt64)
  | badCertificate (verdict : Verdict)
  | notEndOfEpoch (checkpointSeq : UInt64)
  | badNextCommittee (errCode : Nat)
  | invalidCommitteeKey (epoch : UInt64)
  | contentDigestMismatch
  | txNotInCheckpoint
  | effectsDigestMismatch
  | effectsTxMismatch
  | objectNotInEffects
  | versionMismatch (expected : UInt64) (actual : UInt64)
  | objectIdMismatch
  | objectDigestMismatch
  | prevTxMismatch
  | ownerMismatch
  deriving Inhabited

/-- Stable numeric error code (non-zero) for the raw-bytes / wasm32 ABI. -/
def ObjectVerifyError.code (e : ObjectVerifyError) : UInt8 :=
  match e with
  | .parseError _ => 1
  | .epochMismatch _ _ => 2
  | .badCertificate _ => 3
  | .notEndOfEpoch _ => 4
  | .badNextCommittee _ => 5
  | .invalidCommitteeKey _ => 6
  | .contentDigestMismatch => 7
  | .txNotInCheckpoint => 8
  | .effectsDigestMismatch => 9
  | .effectsTxMismatch => 10
  | .objectNotInEffects => 11
  | .versionMismatch _ _ => 12
  | .objectIdMismatch => 13
  | .objectDigestMismatch => 14
  | .prevTxMismatch => 15
  | .ownerMismatch => 16

/-- Short symbolic name of a refusal reason. -/
def ObjectVerifyError.name (e : ObjectVerifyError) : String :=
  match e with
  | .parseError _ => "ParseError"
  | .epochMismatch _ _ => "EpochMismatch"
  | .badCertificate _ => "BadCertificate"
  | .notEndOfEpoch _ => "NotEndOfEpoch"
  | .badNextCommittee _ => "BadNextCommittee"
  | .invalidCommitteeKey _ => "InvalidCommitteeKey"
  | .contentDigestMismatch => "ContentDigestMismatch"
  | .txNotInCheckpoint => "TxNotInCheckpoint"
  | .effectsDigestMismatch => "EffectsDigestMismatch"
  | .effectsTxMismatch => "EffectsTxMismatch"
  | .objectNotInEffects => "ObjectNotInEffects"
  | .versionMismatch _ _ => "VersionMismatch"
  | .objectIdMismatch => "ObjectIdMismatch"
  | .objectDigestMismatch => "ObjectDigestMismatch"
  | .prevTxMismatch => "PrevTxMismatch"
  | .ownerMismatch => "OwnerMismatch"

/-- Human-readable description of a refusal reason. -/
def ObjectVerifyError.describe (e : ObjectVerifyError) : String :=
  match e with
  | .parseError d => s!"ParseError: {d}"
  | .epochMismatch ce pe => s!"EpochMismatch: committee epoch {ce}, checkpoint epoch {pe}"
  | .badCertificate v => s!"BadCertificate: {v.name}"
  | .notEndOfEpoch seq => s!"NotEndOfEpoch: checkpoint {seq} has no end_of_epoch_data"
  | .badNextCommittee code => s!"BadNextCommittee: Committee.new error {code}"
  | .invalidCommitteeKey ep => s!"InvalidCommitteeKey: epoch {ep} committee contains non-curve G2 key"
  | .contentDigestMismatch => "ContentDigestMismatch: CheckpointContents digest does not match summary"
  | .txNotInCheckpoint => "TxNotInCheckpoint: transaction is not present in CheckpointContents"
  | .effectsDigestMismatch => "EffectsDigestMismatch: TransactionEffects digest does not match CheckpointContents"
  | .effectsTxMismatch => "EffectsTxMismatch: TransactionEffects.transaction_digest does not match checkpoint entry"
  | .objectNotInEffects => "ObjectNotInEffects: object ID is not a created/mutated/unwrapped output of effects"
  | .versionMismatch exp act => s!"VersionMismatch: expected version {exp}, got {act}"
  | .objectIdMismatch => "ObjectIdMismatch: object ID does not match expected object ID"
  | .objectDigestMismatch => "ObjectDigestMismatch: Object:: digest does not match effects output digest"
  | .prevTxMismatch => "PrevTxMismatch: Object.previous_transaction does not match certified transaction digest"
  | .ownerMismatch => "OwnerMismatch: Object.owner does not match effects output owner"

/-- Structured Sui object owner. -/
inductive VerifiedOwner where
  | addressOwner (addr : ByteArray)
  | objectOwner (id : ByteArray)
  | shared (initialSharedVersion : UInt64)
  | immutable
  | consensusAddressOwner (startVersion : UInt64) (addr : ByteArray)
  | party (startVersion : UInt64) (raw : ByteArray)
  deriving Inhabited

def VerifiedOwner.describe (o : VerifiedOwner) : String :=
  match o with
  | .addressOwner a => s!"AddressOwner(0x{Hex.encode a})"
  | .objectOwner id => s!"ObjectOwner(0x{Hex.encode id})"
  | .shared v => s!"Shared(initial_shared_version={v})"
  | .immutable => "Immutable"
  | .consensusAddressOwner v a => s!"ConsensusAddressOwner(start_version={v}, owner=0x{Hex.encode a})"
  | .party v _ => s!"Party(start_version={v})"

/-- A cryptographically verified Sui object anchored to a certified checkpoint. -/
structure VerifiedObject where
  id : ByteArray
  version : UInt64
  digest : ByteArray
  owner : VerifiedOwner
  ownerBcs : ByteArray
  typeTag : String
  bcsContents : ByteArray
  previousTransaction : ByteArray
  storageRebate : UInt64
  hasPublicTransfer : Bool
  isPackage : Bool
  checkpointSeq : UInt64
  epoch : UInt64
  deriving Inhabited

/-- Outcome of `verifyObject` / `verifyObjectFromProto`. -/
inductive ObjectVerifyResult where
  | ok (obj : VerifiedObject)
  | err (reason : ObjectVerifyError)
  deriving Inhabited

def ObjectVerifyResult.isOk (r : ObjectVerifyResult) : Bool :=
  match r with
  | .ok _ => true
  | .err _ => false

-- ------------------------------------------------------------------ persistable TrustedCommittee

/-- A verified Sui validator committee for one epoch, ready for BLS12-381 certificate checks and
persistable to/from compact binary state (`SUITC001`). -/
structure TrustedCommittee where
  prepared : PreparedCommittee
  /-- Sequence number of the end-of-epoch checkpoint (or 0 for genesis) that certified this committee. -/
  certifiedAtSeq : UInt64
  /-- 32-byte summary digest of that certifying checkpoint (or `mainnetGenesisDigest`). -/
  certifiedAtDigest : ByteArray
  deriving Inhabited

def TrustedCommittee.epoch (tc : TrustedCommittee) : UInt64 :=
  tc.prepared.committee.epoch

def TrustedCommittee.memberCount (tc : TrustedCommittee) : Nat :=
  tc.prepared.committee.keys.size

/-- Outcome of constructing or advancing a `TrustedCommittee`. -/
inductive CommitteeStepResult where
  | ok (committee : TrustedCommittee)
  | err (reason : ObjectVerifyError)
  deriving Inhabited

def CommitteeStepResult.isOk (r : CommitteeStepResult) : Bool :=
  match r with
  | .ok _ => true
  | .err _ => false

def trustedCommitteeMagic : ByteArray := "SUITC001".toUTF8

/-- Serializes a `TrustedCommittee` to compact binary format:
`SUITC001 (8) ++ epoch (u64 LE) ++ certifiedAtSeq (u64 LE) ++ certifiedAtDigest (32) ++
 memberCount (u32 LE) ++ memberCount * (pubkey96 ++ stake64LE)`. -/
def TrustedCommittee.encode (tc : TrustedCommittee) : ByteArray := Id.run do
  let c := tc.prepared.committee
  let n := c.keys.size
  let mut out := ByteArray.emptyWithCapacity (60 + n * 104)
  out := out ++ trustedCommitteeMagic
  out := Fast.push64 out c.epoch
  out := Fast.push64 out tc.certifiedAtSeq
  if tc.certifiedAtDigest.size == 32 then
    out := out ++ tc.certifiedAtDigest
  else
    for _ in [0:32] do
      out := out.push 0
  out := Fast.push32 out n.toUInt64
  for i in [0:n] do
    out := out ++ c.keys[i]!
    out := Fast.push64 out c.stakes[i]!
  return out

/-- Deserializes a `TrustedCommittee` from `SUITC001` bytes, validating total voting power == 10,000
and decompressing every BLS12-381 G2 validator key on the curve. -/
def TrustedCommittee.decode (b : ByteArray) : Option TrustedCommittee := Id.run do
  if b.size < 60 || !Fast.sameAt b 0 trustedCommitteeMagic 0 8 then
    return none
  let epoch := u64At b 8
  let certSeq := u64At b 16
  let certDigest := b.extract 24 56
  let count := u32At b 56
  if count == 0 || b.size != 60 + count * 104 then
    return none
  let mut keys : Array ByteArray := Array.emptyWithCapacity count
  let mut stakes : Array UInt64 := Array.emptyWithCapacity count
  for i in [0:count] do
    let off := 60 + i * 104
    keys := keys.push (b.extract off (off + 96))
    stakes := stakes.push (u64At b (off + 96))
  let nc := Committee.new epoch keys stakes
  if nc.err != 0 then
    return none
  match prepare nc.committee with
  | none => return none
  | some pc => return some ⟨pc, certSeq, certDigest⟩

/-- Walks an epoch bundle `bd` from the anchored genesis checkpoint (`anchor`) up to `targetEpoch`
(verifying every BLS12-381 certificate along the way) and returns the verified `TrustedCommittee`
for `targetEpoch`. `targetEpoch` must be `<= bd.entries.size`. -/
def TrustedCommittee.fromBundleAtEpoch (bd : Bundle) (anchor : ByteArray) (targetEpoch : UInt64) : CommitteeStepResult := Id.run do
  if bd.err != "" then
    return .err (.parseError s!"bundle: {bd.err}")
  if targetEpoch.toNat > bd.entries.size then
    return .err (.parseError s!"requested epoch {targetEpoch} exceeds bundle max epoch {bd.entries.size}")
  let mut w := Walk.genesis bd anchor
  if w.err != "" then
    return .err (.parseError w.err)
  while w.epoch < targetEpoch && !(Walk.done bd w) do
    w := Walk.step bd w
    if w.err != "" then
      return .err (.parseError w.err)
  if w.epoch != targetEpoch then
    return .err (.epochMismatch targetEpoch w.epoch)
  return .ok ⟨w.committee, w.last.sequenceNumber, w.last.digest⟩

/-- Walks the entire epoch bundle `bd` from `anchor` to its newest epoch (`bd.entries.size`). -/
def TrustedCommittee.fromBundle (bd : Bundle) (anchor : ByteArray) : CommitteeStepResult :=
  TrustedCommittee.fromBundleAtEpoch bd anchor bd.entries.size.toUInt64

-- ------------------------------------------------------------------ BCS & protobuf helpers

/-- Encodes a `Nat` as canonical ULEB128. -/
def pushUleb (b : ByteArray) (n0 : Nat) : ByteArray := Id.run do
  let mut out := b
  let mut n := n0
  while true do
    let byte := (n &&& 0x7f).toUInt8
    n := n >>> 7
    if n == 0 then
      out := out.push byte
      break
    else
      out := out.push (byte ||| 0x80)
  return out

/-- Builds canonical BCS `AuthorityStrongQuorumSignInfo` from protobuf `ValidatorAggregatedSignature`
fields (`epoch`, 48-byte `signature`, roaring `bitmap`). -/
def encodeQuorumSignInfoBcs (epoch : UInt64) (sig48 bitmap : ByteArray) : ByteArray :=
  let b := Fast.push64 (ByteArray.emptyWithCapacity (56 + bitmap.size + 5)) epoch ++ sig48
  (pushUleb b bitmap.size) ++ bitmap

/-- Extracted BCS components from a `sui.rpc.v2.GetCheckpointResponse` or `Checkpoint` protobuf. -/
structure ProtoCheckpointParts where
  ok : Bool
  err : String
  sequenceNumber : UInt64
  summaryBcs : ByteArray
  sigBcs : ByteArray
  contentsBcs : ByteArray
  hasContents : Bool
  deriving Inhabited

private def parseBcsHolder (b : ByteArray) (off len : Nat) : Option ByteArray := Id.run do
  let mut r := Protobuf.Reader.over b off len
  let mut found := false
  let mut val := ByteArray.empty
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none =>
      if r.bad || !found then return none
      return some val
    | some x =>
      if x.number == 1 then
        if x.wire != 2 then return none
        -- Bcs { 1: name, 2: value }
        let mut br := Protobuf.Reader.over b x.off x.len
        while true do
          let (br2, bf) := Protobuf.next b br
          br := br2
          match bf with
          | none =>
            if br.bad then return none
            break
          | some bx =>
            if bx.number == 2 then
              if bx.wire != 2 then return none
              val := b.extract bx.off (bx.off + bx.len)
              found := true
  return none

private def failProtoParts (m : String) : ProtoCheckpointParts :=
  ⟨false, m, 0, ByteArray.empty, ByteArray.empty, ByteArray.empty, false⟩

private def parseCheckpointMessage (b : ByteArray) (off len : Nat) : ProtoCheckpointParts := Id.run do
  let mut r := Protobuf.Reader.over b off len
  let mut seq : UInt64 := 0
  let mut hasSummary := false
  let mut summaryBcs := ByteArray.empty
  let mut hasSig := false
  let mut sigEpoch : UInt64 := 0
  let mut sigBytes := ByteArray.empty
  let mut sigBitmap := ByteArray.empty
  let mut hasContents := false
  let mut contentsBcs := ByteArray.empty
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none =>
      if r.bad then return failProtoParts "malformed protobuf in Checkpoint"
      if !hasSummary then return failProtoParts "missing summary.bcs in Checkpoint"
      if !hasSig || sigBytes.size != 48 then return failProtoParts "missing or bad signature in Checkpoint"
      let sigBcs := encodeQuorumSignInfoBcs sigEpoch sigBytes sigBitmap
      return ⟨true, "", seq, summaryBcs, sigBcs, contentsBcs, hasContents⟩
    | some x =>
      if x.number == 1 && x.wire == 0 then
        seq := x.varint
      else if x.number == 3 then
        if x.wire != 2 then return failProtoParts "bad summary wire type"
        match parseBcsHolder b x.off x.len with
        | some v =>
          summaryBcs := v
          hasSummary := true
        | none => return failProtoParts "missing summary.bcs.value"
      else if x.number == 4 then
        if x.wire != 2 then return failProtoParts "bad signature wire type"
        hasSig := true
        let mut sr := Protobuf.Reader.over b x.off x.len
        while true do
          let (sr2, sf) := Protobuf.next b sr
          sr := sr2
          match sf with
          | none =>
            if sr.bad then return failProtoParts "malformed ValidatorAggregatedSignature"
            break
          | some sx =>
            if sx.number == 1 && sx.wire == 0 then
              sigEpoch := sx.varint
            else if sx.number == 2 && sx.wire == 2 then
              sigBytes := b.extract sx.off (sx.off + sx.len)
            else if sx.number == 3 && sx.wire == 2 then
              sigBitmap := b.extract sx.off (sx.off + sx.len)
      else if x.number == 5 then
        if x.wire != 2 then return failProtoParts "bad contents wire type"
        match parseBcsHolder b x.off x.len with
        | some v =>
          contentsBcs := v
          hasContents := true
        | none => return failProtoParts "missing contents.bcs.value"
  return failProtoParts "unreachable"

/-- Unwraps either a `sui.rpc.v2.GetCheckpointResponse` (field 1 = `Checkpoint`, wire type 2) or a
raw `sui.rpc.v2.Checkpoint` message (field 1 = `sequence_number`, wire type 0) into BCS parts. -/
def unwrapCheckpointProto (b : ByteArray) : ProtoCheckpointParts := Id.run do
  let mut r := Protobuf.Reader.over b 0 b.size
  let mut wrappedOff := 0
  let mut wrappedLen := 0
  let mut isResponse := false
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none =>
      if r.bad then return failProtoParts "malformed protobuf"
      break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        isResponse := true
        wrappedOff := x.off
        wrappedLen := x.len
  if isResponse then
    return parseCheckpointMessage b wrappedOff wrappedLen
  else
    return parseCheckpointMessage b 0 b.size

/-- Unwraps `sui.rpc.v2.GetObjectResponse` or `Object` into raw `Object` BCS bytes (`bcs.value`). -/
def unwrapObjectProto (b : ByteArray) : Option ByteArray := Id.run do
  -- Distinguish GetObjectResponse (field 1 = Object, whose field 1 = Bcs) from Object directly
  -- by trying field 1 as Object (containing Bcs) first, falling back to parseBcsHolder on `b`.
  let mut r := Protobuf.Reader.over b 0 b.size
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        match parseBcsHolder b x.off x.len with
        | some v => return some v
        | none => pure ()
  return parseBcsHolder b 0 b.size

/-- Unwraps `sui.rpc.v2.GetTransactionResponse` or `ExecutedTransaction` into
`(checkpointSeq, effectsBcs)`. -/
private def parseExecTxProto (b : ByteArray) (off len : Nat) : Option (UInt64 × ByteArray) := Id.run do
  let mut r := Protobuf.Reader.over b off len
  let mut hasCkpt := false
  let mut ckpt : UInt64 := 0
  let mut hasEff := false
  let mut eff := ByteArray.empty
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none =>
      if r.bad || !hasCkpt || !hasEff then return none
      return some (ckpt, eff)
    | some x =>
      if x.number == 6 && x.wire == 0 then
        ckpt := x.varint
        hasCkpt := true
      else if x.number == 4 && x.wire == 2 then
        match parseBcsHolder b x.off x.len with
        | some v =>
          eff := v
          hasEff := true
        | none => return none
  return none

def unwrapTransactionProto (b : ByteArray) : Option (UInt64 × ByteArray) := Id.run do
  -- GetTransactionResponse has field 1 = ExecutedTransaction (wire 2); ExecutedTransaction has
  -- field 1 = digest (string, wire 2) and field 4 = effects (message, wire 2).
  match parseExecTxProto b 0 b.size with
  | some res => return some res
  | none =>
    let mut r := Protobuf.Reader.over b 0 b.size
    while true do
      let (r2, f) := Protobuf.next b r
      r := r2
      match f with
      | none => return none
      | some x =>
        if x.number == 1 && x.wire == 2 then
          match parseExecTxProto b x.off x.len with
          | some res => return some res
          | none => pure ()
    return none

-- ------------------------------------------------------------------ advancing TrustedCommittee

/-- Advances a `TrustedCommittee` from epoch `E` to epoch `E + 1` using an end-of-epoch
`CheckpointSummary` BCS and `AuthorityStrongQuorumSignInfo` BCS, verified via real BLS12-381
aggregate pairing against >= 2/3 stake of `tc`. -/
def TrustedCommittee.advance (tc : TrustedCommittee) (summaryBcs sigBcs : ByteArray) : CommitteeStepResult := Id.run do
  let cs := checkpointSummary summaryBcs (start 0)
  if cs.err != 0 || cs.pos != summaryBcs.size then
    return .err (.parseError "invalid CheckpointSummary BCS")
  let cq := quorumSignInfo sigBcs (start 0)
  if cq.err != 0 || cq.pos != sigBcs.size then
    return .err (.parseError "invalid AuthorityStrongQuorumSignInfo BCS")
  let sumSpan : Span := ⟨0, summaryBcs.size⟩
  let s := Summary.parse summaryBcs sumSpan
  if !s.ok then
    return .err (.parseError "failed to parse CheckpointSummary fields")
  if s.epoch != tc.epoch then
    return .err (.epochMismatch tc.epoch s.epoch)
  if !s.endOfEpoch then
    return .err (.notEndOfEpoch s.sequenceNumber)
  if tc.certifiedAtSeq != 0 && s.sequenceNumber <= tc.certifiedAtSeq then
    return .err (.parseError s!"end-of-epoch checkpoint {s.sequenceNumber} is not after {tc.certifiedAtSeq}")
  let combined := summaryBcs ++ sigBcs
  let sigSpan : Span := ⟨summaryBcs.size, sigBcs.size⟩
  let v := checkCertificate tc.prepared combined sumSpan sigSpan
  if !v.isOk then
    match v with
    | .epochMismatch =>
      let si := SigInfo.parse sigBcs ⟨0, sigBcs.size⟩
      return .err (.epochMismatch tc.epoch si.epoch)
    | _ => return .err (.badCertificate v)
  let nc := Committee.ofSummary summaryBcs s
  if nc.err != 0 then
    return .err (.badNextCommittee nc.err)
  match prepare nc.committee with
  | none => return .err (.invalidCommitteeKey (s.epoch + 1))
  | some pc =>
    let dig := summaryDigest summaryBcs sumSpan
    return .ok ⟨pc, s.sequenceNumber, dig⟩

/-- Advances `TrustedCommittee` by one epoch directly from a `GetCheckpointResponse` or `Checkpoint`
protobuf. -/
def TrustedCommittee.advanceFromProto (tc : TrustedCommittee) (protoBytes : ByteArray) : CommitteeStepResult :=
  let p := unwrapCheckpointProto protoBytes
  if !p.ok then .err (.parseError p.err)
  else tc.advance p.summaryBcs p.sigBcs

-- ------------------------------------------------------------------ Move type & Object parsing

private def readUtf8Str (b : ByteArray) (c : Cur) : String × Cur :=
  let n := length b c
  let d := take b n.cur n.val
  if d.err != 0 then ("", d)
  else (String.fromUTF8! (b.extract n.cur.pos d.pos), d)

private partial def formatTypeTag (b : ByteArray) (c0 : Cur) : String × Cur :=
  let t := tag b (enter c0) 11
  if t.cur.err != 0 then ("", t.cur)
  else if t.val == 0 then ("bool", leave t.cur)
  else if t.val == 1 then ("u8", leave t.cur)
  else if t.val == 2 then ("u64", leave t.cur)
  else if t.val == 3 then ("u128", leave t.cur)
  else if t.val == 4 then ("address", leave t.cur)
  else if t.val == 5 then ("signer", leave t.cur)
  else if t.val == 6 then
    let (inner, c1) := formatTypeTag b t.cur
    (s!"vector<{inner}>", leave c1)
  else if t.val == 7 then
    Id.run do
      let mut c := enter t.cur
      let addrPos := c.pos
      c := address b c
      if c.err != 0 then return ("", leave (leave c))
      let addrHex := Hex.encode (b.extract addrPos (addrPos + 32))
      let (modName, c1) := readUtf8Str b c
      let (tyName, c2) := readUtf8Str b c1
      let n := length b c2
      c := n.cur
      let mut out := s!"0x{addrHex}::{modName}::{tyName}"
      if n.val > 0 then
        out := out ++ "<"
        for i in [0:n.val] do
          let (argStr, cNext) := formatTypeTag b c
          c := cNext
          if i > 0 then out := out ++ ", "
          out := out ++ argStr
          if c.err != 0 then break
        out := out ++ ">"
      return (out, leave (leave c))
  else if t.val == 8 then ("u16", leave t.cur)
  else if t.val == 9 then ("u32", leave t.cur)
  else ("u256", leave t.cur)

private def formatStructTag (b : ByteArray) (c0 : Cur) : String × Cur := Id.run do
  let mut c := enter c0
  let addrPos := c.pos
  c := address b c
  if c.err != 0 then return ("", leave c)
  let addrHex := Hex.encode (b.extract addrPos (addrPos + 32))
  let (modName, c1) := readUtf8Str b c
  let (tyName, c2) := readUtf8Str b c1
  let n := length b c2
  c := n.cur
  let mut out := s!"0x{addrHex}::{modName}::{tyName}"
  if n.val > 0 then
    out := out ++ "<"
    for i in [0:n.val] do
      let (argStr, cNext) := formatTypeTag b c
      c := cNext
      if i > 0 then out := out ++ ", "
      out := out ++ argStr
      if c.err != 0 then break
    out := out ++ ">"
  return (out, leave c)

private def suiFrameworkHex : String :=
  "0000000000000000000000000000000000000000000000000000000000000002"

private def suiSystemHex : String :=
  "0000000000000000000000000000000000000000000000000000000000000003"

private def formatMoveObjectType (b : ByteArray) (c0 : Cur) : String × Cur :=
  let k := tag b (enter (enter c0)) 6
  if k.cur.err != 0 then ("", k.cur)
  else if k.val == 0 then
    let (s, c1) := formatStructTag b k.cur
    (s, leave (leave c1))
  else if k.val == 1 then
    (s!"0x{suiFrameworkHex}::coin::Coin<0x{suiFrameworkHex}::sui::SUI>", leave (leave k.cur))
  else if k.val == 2 then
    (s!"0x{suiSystemHex}::staking_pool::StakedSui", leave (leave k.cur))
  else if k.val == 3 then
    let (s, c1) := formatTypeTag b k.cur
    (s!"0x{suiFrameworkHex}::coin::Coin<{s}>", leave (leave c1))
  else if k.val == 4 then
    (s!"0x{suiFrameworkHex}::dynamic_field::Field<0x{suiFrameworkHex}::accumulator::Key<0x{suiFrameworkHex}::balance::Balance<0x{suiFrameworkHex}::sui::SUI>>, 0x{suiFrameworkHex}::accumulator::U128>",
      leave (leave k.cur))
  else
    let (s, c1) := formatTypeTag b k.cur
    (s!"0x{suiFrameworkHex}::dynamic_field::Field<0x{suiFrameworkHex}::accumulator::Key<0x{suiFrameworkHex}::balance::Balance<{s}>>, 0x{suiFrameworkHex}::accumulator::U128>",
      leave (leave c1))

private def parseOwnerAt (b : ByteArray) (c0 : Cur) : Option (VerifiedOwner × ByteArray × Cur) :=
  let startPos := c0.pos
  let cEnd := owner b c0
  if cEnd.err != 0 then none
  else
    let raw := b.extract startPos cEnd.pos
    let t := u8At b startPos
    if t == 0 then
      some (.addressOwner (b.extract (startPos + 1) (startPos + 33)), raw, cEnd)
    else if t == 1 then
      some (.objectOwner (b.extract (startPos + 1) (startPos + 33)), raw, cEnd)
    else if t == 2 then
      some (.shared (u64At b (startPos + 1)), raw, cEnd)
    else if t == 3 then
      some (.immutable, raw, cEnd)
    else if t == 4 then
      some (.consensusAddressOwner (u64At b (startPos + 1)) (b.extract (startPos + 9) (startPos + 41)), raw, cEnd)
    else if t == 5 then
      some (.party (u64At b (startPos + 1)) (b.extract (startPos + 9) cEnd.pos), raw, cEnd)
    else
      none

/-- Fields parsed from a validated Sui `Object` BCS blob. -/
structure ParsedObject where
  id : ByteArray
  version : UInt64
  owner : VerifiedOwner
  ownerBcs : ByteArray
  typeTag : String
  bcsContents : ByteArray
  previousTransaction : ByteArray
  storageRebate : UInt64
  hasPublicTransfer : Bool
  isPackage : Bool
  deriving Inhabited

/-- Strictly validates `objectBcs` as a Sui `Object` and extracts all fields. -/
def parseObjectBcs (objectBcs : ByteArray) : Option ParsedObject := Id.run do
  let full := object objectBcs (start 0)
  if full.err != 0 || full.pos != objectBcs.size then
    return none
  let mut c := enter (start 0)
  let t := tag objectBcs (enter c) 2
  if t.cur.err != 0 then return none
  let mut isPkg := false
  let mut tyStr := ""
  let mut pubTransfer := false
  let mut version : UInt64 := 0
  let mut objId := ByteArray.empty
  let mut contents := ByteArray.empty
  if t.val == 0 then
    -- Data::Move(MoveObject { type_, has_public_transfer, version, contents })
    let mut mc := enter t.cur
    let (ts, mc1) := formatMoveObjectType objectBcs mc
    mc := mc1
    if mc.err != 0 then return none
    tyStr := ts
    pubTransfer := u8At objectBcs mc.pos != 0
    mc := bool objectBcs mc
    version := u64At objectBcs mc.pos
    mc := u64Nt objectBcs mc
    let n := length objectBcs mc
    if n.cur.err != 0 || n.val < 32 then return none
    contents := objectBcs.extract n.cur.pos (n.cur.pos + n.val)
    objId := contents.extract 0 32
    mc := take objectBcs n.cur n.val
    c := leave (leave mc)
  else
    -- Data::Package(MovePackage { id, version, ... })
    isPkg := true
    tyStr := "package"
    let pkgStart := t.cur.pos
    objId := objectBcs.extract pkgStart (pkgStart + 32)
    version := u64At objectBcs (pkgStart + 32)
    c := objData objectBcs (enter (start 0))
    if c.err != 0 then return none
    contents := objectBcs.extract pkgStart c.pos
  match parseOwnerAt objectBcs c with
  | none => return none
  | some (own, ownBcs, cAfterOwner) =>
    -- previous_transaction: TransactionDigest (0x20 ++ 32 bytes)
    let ptPos := cAfterOwner.pos
    let cAfterPt := digestNt objectBcs cAfterOwner
    if cAfterPt.err != 0 then return none
    let prevTx := objectBcs.extract (ptPos + 1) (ptPos + 33)
    let rebate := u64At objectBcs cAfterPt.pos
    let cEnd := leave (u64 objectBcs cAfterPt)
    if cEnd.err != 0 || cEnd.pos != objectBcs.size then return none
    return some ⟨objId, version, own, ownBcs, tyStr, contents, prevTx, rebate, pubTransfer, isPkg⟩

-- ------------------------------------------------------------------ CheckpointContents & Effects helpers

/-- Searches validated `CheckpointContents` (V1 or V2) for a transaction whose `effects_digest`
matches `targetEffectsDigest`. Returns `some txDigest` if found. -/
private def findTxByEffectsDigest (b : ByteArray) (targetEffectsDigest : ByteArray) : Option ByteArray := Id.run do
  let variant := uleb32 b (start 0)
  let n := length b variant.cur
  if n.cur.err != 0 || variant.val > 1 then return none
  let mut c := n.cur
  for _ in [0:n.val] do
    let dg := c.pos
    c := take b c 66
    if c.err != 0 then return none
    if Fast.sameAt b (dg + 34) targetEffectsDigest 0 32 then
      return some (b.extract (dg + 1) (dg + 33))
    if variant.val == 1 then
      let k := length b c
      c := k.cur
      for _ in [0:k.val] do
        c := bytes b c
        let o := option b c
        c := if o.val == 1 then u64 b o.cur else o.cur
      if c.err != 0 then return none
  return none

/-- Searches validated `CheckpointContents` (V1 or V2) for `targetTxDigest`. Returns
`some expectedEffectsDigest` if found. -/
private def findEffectsByTxDigest (b : ByteArray) (targetTxDigest : ByteArray) : Option ByteArray := Id.run do
  let variant := uleb32 b (start 0)
  let n := length b variant.cur
  if n.cur.err != 0 || variant.val > 1 then return none
  let mut c := n.cur
  for _ in [0:n.val] do
    let dg := c.pos
    c := take b c 66
    if c.err != 0 then return none
    if Fast.sameAt b (dg + 1) targetTxDigest 0 32 then
      return some (b.extract (dg + 34) (dg + 66))
    if variant.val == 1 then
      let k := length b c
      c := k.cur
      for _ in [0:k.val] do
        c := bytes b c
        let o := option b c
        c := if o.val == 1 then u64 b o.cur else o.cur
      if c.err != 0 then return none
  return none

/-- One created, mutated, or unwrapped output object entry from `TransactionEffects` (V1 or V2). -/
structure EffectsOutput where
  objectId : ByteArray
  version : UInt64
  digest : ByteArray
  /-- True for Move objects (`ObjectWrite` in V2, all entries in V1); false for V2 `PackageWrite`
  (packages are always `Owner::Immutable`). -/
  hasOwner : Bool
  ownerBcs : ByteArray
  deriving Inhabited

/-- Extracts all created/mutated/unwrapped output entries from validated `TransactionEffects`
(handling both V1 and V2). -/
def effectsOutputs (b : ByteArray) : Array EffectsOutput := Id.run do
  let mut out : Array EffectsOutput := #[]
  let v1 := u8At b 0 == 0
  let mut c := u64Struct b (u64 b (executionStatus b (start 1))) 4
  if v1 then
    -- V1: modified_at_versions, shared_objects, transaction_digest, then created/mutated/unwrapped
    c := digestNt b (vecObjRef b (vecFixed b c 40))
    for _ in [0:3] do
      let n := length b c
      c := n.cur
      for _ in [0:n.val] do
        let at_ := c.pos
        let oid := b.extract at_ (at_ + 32)
        let ver := u64At b (at_ + 32)
        let dig := b.extract (at_ + 41) (at_ + 73)
        c := objRef b c
        let ownStart := c.pos
        c := owner b c
        let ownBcs := b.extract ownStart c.pos
        out := out.push ⟨oid, ver, dig, true, ownBcs⟩
    return out
  -- V2: transaction_digest, gas_object_index, events_digest, dependencies, lamport_version
  c := digestNt b c
  let g := option b c
  c := if g.val == 1 then u32 b g.cur else g.cur
  c := vecDigestNt b (optDigestNt b c)
  let lamport := u64At b c.pos
  c := u64 b c
  let n := length b c
  c := n.cur
  for _ in [0:n.val] do
    let idPos := c.pos
    c := objectId b c
    let inExist := u8At b c.pos == 1
    c := objectIn b c
    let kind := u8At b c.pos
    let outStart := c.pos
    let mut ver : UInt64 := 0
    let mut dig := ByteArray.empty
    let mut hasOwn := false
    let mut ownBcs := ByteArray.empty
    if kind == 1 then
      -- ObjectWrite(ObjectDigest, Owner)
      ver := lamport
      dig := b.extract (outStart + 2) (outStart + 34)
      let ownPos := outStart + 34
      let cOwnEnd := owner b (start ownPos)
      hasOwn := true
      ownBcs := b.extract ownPos cOwnEnd.pos
    else if kind == 2 then
      -- PackageWrite(SequenceNumber, ObjectDigest)
      ver := u64At b (outStart + 1)
      dig := b.extract (outStart + 10) (outStart + 42)
      hasOwn := false
    c := objectOut b c
    let op := u8At b c.pos
    c := take b c 1
    let wrote := kind == 1 || kind == 2
    if wrote && (inExist || op == 1 || (op == 0 && kind == 1)) then
      let oid := b.extract idPos (idPos + 32)
      out := out.push ⟨oid, ver, dig, hasOwn, ownBcs⟩
  return out

-- ------------------------------------------------------------------ core object verification

/-- Full cryptographic light-mode verification of a Sui object under a `TrustedCommittee`.
Optionally checks `expectedObjectId` (32 bytes) and/or `expectedVersion`. -/
def verifyObject
    (tc : TrustedCommittee)
    (summaryBcs sigBcs contentsBcs effectsBcs objectBcs : ByteArray)
    (expectedObjectId : Option ByteArray)
    (expectedVersion : Option UInt64) : ObjectVerifyResult := Id.run do
  -- Step 1: Validate CheckpointSummary & AuthorityStrongQuorumSignInfo, check epoch & BLS12-381 quorum
  let cs := checkpointSummary summaryBcs (start 0)
  if cs.err != 0 || cs.pos != summaryBcs.size then
    return .err (.parseError "invalid CheckpointSummary BCS")
  let cq := quorumSignInfo sigBcs (start 0)
  if cq.err != 0 || cq.pos != sigBcs.size then
    return .err (.parseError "invalid AuthorityStrongQuorumSignInfo BCS")
  let sumSpan : Span := ⟨0, summaryBcs.size⟩
  let s := Summary.parse summaryBcs sumSpan
  if !s.ok then
    return .err (.parseError "failed to parse CheckpointSummary")
  if s.epoch != tc.epoch then
    return .err (.epochMismatch tc.epoch s.epoch)
  let si := SigInfo.parse sigBcs ⟨0, sigBcs.size⟩
  if si.epoch != s.epoch then
    return .err (.epochMismatch tc.epoch si.epoch)
  let certBuf := summaryBcs ++ sigBcs
  let certVerdict := checkCertificate tc.prepared certBuf sumSpan ⟨summaryBcs.size, sigBcs.size⟩
  if !certVerdict.isOk then
    return .err (.badCertificate certVerdict)

  -- Step 2: Check CheckpointContents digest before parsing contents
  let actualContentsDigest := contentsDigest contentsBcs ⟨0, contentsBcs.size⟩
  if !digestAt summaryBcs s.contentDigest actualContentsDigest then
    return .err .contentDigestMismatch
  let cc := checkpointContents contentsBcs (start 0)
  if cc.err != 0 || cc.pos != contentsBcs.size then
    return .err (.parseError "invalid CheckpointContents BCS")

  -- Step 3 & 4: Authenticate effectsBcs against CheckpointContents
  let actualEffectsDigest := effectsDigest effectsBcs ⟨0, effectsBcs.size⟩
  let mut certifiedTxDigest := ByteArray.empty
  match findTxByEffectsDigest contentsBcs actualEffectsDigest with
  | some td => certifiedTxDigest := td
  | none =>
    -- Distinguish EffectsDigestMismatch (tx is in checkpoint, but effects hash differs)
    -- from TxNotInCheckpoint (tx is not in this checkpoint at all).
    let effCheck := effects effectsBcs (start 0)
    if effCheck.err == 0 && effCheck.pos == effectsBcs.size then
      let er := effectsRefs effectsBcs ⟨0, effectsBcs.size⟩
      let effTx := effectsBcs.extract er.txDigest (er.txDigest + 32)
      if (findEffectsByTxDigest contentsBcs effTx).isSome then
        return .err .effectsDigestMismatch
    match parseObjectBcs objectBcs with
    | some po =>
      if (findEffectsByTxDigest contentsBcs po.previousTransaction).isSome then
        return .err .effectsDigestMismatch
    | none => pure ()
    return .err .txNotInCheckpoint

  let ce := effects effectsBcs (start 0)
  if ce.err != 0 || ce.pos != effectsBcs.size then
    return .err (.parseError "invalid TransactionEffects BCS")
  let er := effectsRefs effectsBcs ⟨0, effectsBcs.size⟩
  if !digestAt effectsBcs er.txDigest certifiedTxDigest then
    return .err .effectsTxMismatch

  -- Step 5: Parse and validate Object BCS
  let mut parsed : ParsedObject := default
  match parseObjectBcs objectBcs with
  | some po => parsed := po
  | none => return .err (.parseError "invalid Object BCS")
  match expectedObjectId with
  | some wantId =>
    if wantId.size != 32 || parsed.id != wantId then
      return .err .objectIdMismatch
  | none => pure ()
  match expectedVersion with
  | some wantVer =>
    if parsed.version != wantVer then
      return .err (.versionMismatch wantVer parsed.version)
  | none => pure ()

  -- Step 6: Match object (id, version, digest, owner, previous_transaction) against effects outputs
  let outputs := effectsOutputs effectsBcs
  let mut matchedIdx : Nat := outputs.size
  for i in [0:outputs.size] do
    if outputs[i]!.objectId == parsed.id then
      matchedIdx := i
      if outputs[i]!.version == parsed.version then
        break
  if matchedIdx >= outputs.size then
    return .err .objectNotInEffects
  let out := outputs[matchedIdx]!
  if parsed.version != out.version then
    return .err (.versionMismatch out.version parsed.version)
  let actualObjDigest := objectDigest objectBcs ⟨0, objectBcs.size⟩
  if actualObjDigest != out.digest then
    return .err .objectDigestMismatch
  if parsed.previousTransaction != certifiedTxDigest then
    return .err .prevTxMismatch
  if out.hasOwner then
    if parsed.ownerBcs != out.ownerBcs then
      return .err .ownerMismatch
  else
    -- PackageWrite: Move packages are always Owner::Immutable (BCS tag 3)
    if parsed.ownerBcs.size != 1 || parsed.ownerBcs[0]! != 3 then
      return .err .ownerMismatch

  return .ok ⟨
    parsed.id,
    parsed.version,
    actualObjDigest,
    parsed.owner,
    parsed.ownerBcs,
    parsed.typeTag,
    parsed.bcsContents,
    parsed.previousTransaction,
    parsed.storageRebate,
    parsed.hasPublicTransfer,
    parsed.isPackage,
    s.sequenceNumber,
    s.epoch
  ⟩

/-- Convenience wrapper accepting a raw `sui.rpc.v2.GetCheckpointResponse` or `Checkpoint` protobuf
alongside `effectsBcs` and `objectBcs`. -/
def verifyObjectFromProto
    (tc : TrustedCommittee)
    (checkpointProto effectsBcs objectBcs : ByteArray)
    (expectedObjectId : Option ByteArray)
    (expectedVersion : Option UInt64) : ObjectVerifyResult :=
  let p := unwrapCheckpointProto checkpointProto
  if !p.ok then .err (.parseError p.err)
  else if !p.hasContents then .err (.parseError "missing contents.bcs in Checkpoint proto")
  else verifyObject tc p.summaryBcs p.sigBcs p.contentsBcs effectsBcs objectBcs expectedObjectId expectedVersion

-- ------------------------------------------------------------------ Raw-bytes ABI (wasm32 ready)

def verifyBundleMagic : ByteArray := "SUIOV001".toUTF8
def advanceBundleMagic : ByteArray := "SUICA001".toUTF8

private def encodeErrResponse (e : ObjectVerifyError) : ByteArray :=
  let msg := e.describe.toUTF8
  let out := (ByteArray.emptyWithCapacity (5 + msg.size)).push e.code
  Fast.push32 out msg.size.toUInt64 ++ msg

private def readLenPrefixed (b : ByteArray) (off : Nat) : Option (ByteArray × Nat) :=
  if off + 4 > b.size then none
  else
    let n := u32At b off
    if off + 4 + n > b.size then none
    else some (b.extract (off + 4) (off + 4 + n), off + 4 + n)

private def pushLenPrefixed (out chunk : ByteArray) : ByteArray :=
  Fast.push32 out chunk.size.toUInt64 ++ chunk

/-- Encodes a `verifyObjectBundleBytes` request buffer (`SUIOV001`). -/
def encodeVerifyObjectBundleRequest
    (committeeBytes summaryBytes sigBytes contentsBytes effectsBytes objectBytes : ByteArray)
    (checkpointIsProto : Bool)
    (expectedObjectId : Option ByteArray)
    (expectedVersion : Option UInt64) : ByteArray := Id.run do
  let mut flags : UInt8 := 0
  if expectedObjectId.isSome then flags := flags ||| 1
  if expectedVersion.isSome then flags := flags ||| 2
  if checkpointIsProto then flags := flags ||| 4
  let mut out := verifyBundleMagic.push flags
  out := pushLenPrefixed out committeeBytes
  out := pushLenPrefixed out summaryBytes
  out := pushLenPrefixed out sigBytes
  out := pushLenPrefixed out contentsBytes
  out := pushLenPrefixed out effectsBytes
  out := pushLenPrefixed out objectBytes
  match expectedObjectId with
  | some id => out := out ++ id
  | none => pure ()
  match expectedVersion with
  | some v => out := Fast.push64 out v
  | none => pure ()
  return out

/-- Raw-bytes ABI entrypoint for wasm32 / FFI: decodes a `SUIOV001` verification bundle, runs
`verifyObject` / `verifyObjectFromProto`, and encodes either `0x00 ++ VerifiedObject` or
`errCode ++ u32le(msgLen) ++ msgUTF8`. -/
def verifyObjectBundleBytes (input : ByteArray) : ByteArray := Id.run do
  if input.size < 9 || !Fast.sameAt input 0 verifyBundleMagic 0 8 then
    return encodeErrResponse (.parseError "bad SUIOV001 header")
  let flags := input[8]!
  let hasExpId := (flags &&& 1) != 0
  let hasExpVer := (flags &&& 2) != 0
  let isProto := (flags &&& 4) != 0
  let mut off := 9
  let mut comBytes := ByteArray.empty
  match readLenPrefixed input off with
  | some (v, nxt) => comBytes := v; off := nxt
  | none => return encodeErrResponse (.parseError "truncated committeeBytes")
  let mut sumBytes := ByteArray.empty
  match readLenPrefixed input off with
  | some (v, nxt) => sumBytes := v; off := nxt
  | none => return encodeErrResponse (.parseError "truncated summaryBytes")
  let mut sigBytes := ByteArray.empty
  match readLenPrefixed input off with
  | some (v, nxt) => sigBytes := v; off := nxt
  | none => return encodeErrResponse (.parseError "truncated sigBytes")
  let mut conBytes := ByteArray.empty
  match readLenPrefixed input off with
  | some (v, nxt) => conBytes := v; off := nxt
  | none => return encodeErrResponse (.parseError "truncated contentsBytes")
  let mut effBytes := ByteArray.empty
  match readLenPrefixed input off with
  | some (v, nxt) => effBytes := v; off := nxt
  | none => return encodeErrResponse (.parseError "truncated effectsBytes")
  let mut objBytes := ByteArray.empty
  match readLenPrefixed input off with
  | some (v, nxt) => objBytes := v; off := nxt
  | none => return encodeErrResponse (.parseError "truncated objectBytes")
  let mut expId : Option ByteArray := none
  if hasExpId then
    if off + 32 > input.size then
      return encodeErrResponse (.parseError "truncated expectedObjectId")
    expId := some (input.extract off (off + 32))
    off := off + 32
  let mut expVer : Option UInt64 := none
  if hasExpVer then
    if off + 8 > input.size then
      return encodeErrResponse (.parseError "truncated expectedVersion")
    expVer := some (u64At input off)
    off := off + 8
  if off != input.size then
    return encodeErrResponse (.parseError "trailing bytes in SUIOV001 bundle")
  let mut tc : TrustedCommittee := default
  match TrustedCommittee.decode comBytes with
  | some c => tc := c
  | none => return encodeErrResponse (.parseError "invalid TrustedCommittee state")
  let res :=
    if isProto then verifyObjectFromProto tc sumBytes effBytes objBytes expId expVer
    else verifyObject tc sumBytes sigBytes conBytes effBytes objBytes expId expVer
  match res with
  | .err e => return encodeErrResponse e
  | .ok v =>
    let tyBytes := v.typeTag.toUTF8
    let mut out := ByteArray.emptyWithCapacity (128 + v.ownerBcs.size + tyBytes.size + v.bcsContents.size)
    out := out.push 0
    out := out ++ v.id
    out := Fast.push64 out v.version
    out := out ++ v.digest
    out := Fast.push64 out v.checkpointSeq
    out := Fast.push64 out v.epoch
    out := out ++ v.previousTransaction
    out := Fast.push64 out v.storageRebate
    let oflags : UInt8 := (if v.isPackage then 1 else 0) ||| (if v.hasPublicTransfer then 2 else 0)
    out := out.push oflags
    out := pushLenPrefixed out v.ownerBcs
    out := pushLenPrefixed out tyBytes
    out := pushLenPrefixed out v.bcsContents
    return out

/-- Decoded view of a `verifyObjectBundleBytes` response buffer. -/
structure DecodedBundleResponse where
  status : UInt8
  errMsg : String
  obj : VerifiedObject
  deriving Inhabited

private def badDecodedResponse (m : String) : DecodedBundleResponse := ⟨1, m, default⟩

def decodeVerifyObjectBundleResponse (b : ByteArray) : DecodedBundleResponse := Id.run do
  if b.size == 0 then return badDecodedResponse "empty response"
  let st := b[0]!
  if st != 0 then
    match readLenPrefixed b 1 with
    | some (msg, _) => return ⟨st, String.fromUTF8! msg, default⟩
    | none => return ⟨st, "truncated error message", default⟩
  if b.size < 130 then return badDecodedResponse "truncated VerifiedObject response"
  let id := b.extract 1 33
  let ver := u64At b 33
  let dig := b.extract 41 73
  let ckpt := u64At b 73
  let ep := u64At b 81
  let prevTx := b.extract 89 121
  let rebate := u64At b 121
  let oflags := b[129]!
  let isPkg := (oflags &&& 1) != 0
  let pubTr := (oflags &&& 2) != 0
  let mut off := 130
  let mut ownBcs := ByteArray.empty
  match readLenPrefixed b off with
  | some (v, nxt) => ownBcs := v; off := nxt
  | none => return badDecodedResponse "truncated ownerBcs"
  let mut tyBytes := ByteArray.empty
  match readLenPrefixed b off with
  | some (v, nxt) => tyBytes := v; off := nxt
  | none => return badDecodedResponse "truncated typeTag"
  let mut contents := ByteArray.empty
  match readLenPrefixed b off with
  | some (v, nxt) => contents := v; off := nxt
  | none => return badDecodedResponse "truncated bcsContents"
  if off != b.size then return badDecodedResponse "trailing bytes in response"
  let own := match parseOwnerAt ownBcs (start 0) with
    | some (o, _, _) => o
    | none => .immutable
  return ⟨0, "", ⟨id, ver, dig, own, ownBcs, String.fromUTF8! tyBytes, contents, prevTx, rebate, pubTr, isPkg, ckpt, ep⟩⟩

/-- Encodes an `advanceCommitteeBytes` request (`SUICA001`). -/
def encodeAdvanceCommitteeRequest (committeeBytes summaryBytes sigBytes : ByteArray) (checkpointIsProto : Bool) : ByteArray :=
  let flags : UInt8 := if checkpointIsProto then 1 else 0
  let out := advanceBundleMagic.push flags
  pushLenPrefixed (pushLenPrefixed (pushLenPrefixed out committeeBytes) summaryBytes) sigBytes

/-- Raw-bytes ABI entrypoint for advancing a `TrustedCommittee` by one epoch (`SUICA001`).
Returns `0x00 ++ u32le(len) ++ newCommitteeBytes`, or `errCode ++ u32le(msgLen) ++ msgUTF8`. -/
def advanceCommitteeBytes (input : ByteArray) : ByteArray := Id.run do
  if input.size < 9 || !Fast.sameAt input 0 advanceBundleMagic 0 8 then
    return encodeErrResponse (.parseError "bad SUICA001 header")
  let isProto := (input[8]! &&& 1) != 0
  let mut off := 9
  let mut comBytes := ByteArray.empty
  match readLenPrefixed input off with
  | some (v, nxt) => comBytes := v; off := nxt
  | none => return encodeErrResponse (.parseError "truncated committeeBytes")
  let mut sumBytes := ByteArray.empty
  match readLenPrefixed input off with
  | some (v, nxt) => sumBytes := v; off := nxt
  | none => return encodeErrResponse (.parseError "truncated summaryBytes")
  let mut sigBytes := ByteArray.empty
  match readLenPrefixed input off with
  | some (v, nxt) => sigBytes := v; off := nxt
  | none => return encodeErrResponse (.parseError "truncated sigBytes")
  if off != input.size then
    return encodeErrResponse (.parseError "trailing bytes in SUICA001")
  let mut tc : TrustedCommittee := default
  match TrustedCommittee.decode comBytes with
  | some c => tc := c
  | none => return encodeErrResponse (.parseError "invalid TrustedCommittee state")
  let res := if isProto then tc.advanceFromProto sumBytes else tc.advance sumBytes sigBytes
  match res with
  | .err e => return encodeErrResponse e
  | .ok nextTc =>
    let enc := nextTc.encode
    return pushLenPrefixed ((ByteArray.emptyWithCapacity (5 + enc.size)).push 0) enc

/-- Raw-bytes ABI entrypoint: verifies a `mainnet.epochs` bundle from `mainnetGenesisDigest` to its
latest epoch and returns `0x00 ++ u32le(len) ++ trustedCommitteeBytes` (or an error frame). -/
def bootstrapCommitteeBytes (bundleBytes : ByteArray) : ByteArray :=
  let bd := Bundle.parse bundleBytes
  match TrustedCommittee.fromBundle bd mainnetGenesisDigest with
  | .err e => encodeErrResponse e
  | .ok tc =>
    let enc := tc.encode
    pushLenPrefixed ((ByteArray.emptyWithCapacity (5 + enc.size)).push 0) enc

end Sui
