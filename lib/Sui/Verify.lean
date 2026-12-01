import Sui.Committee

/-!
# Verifying a checkpoint

What a full node checks before it trusts a checkpoint and its contents, in the order Mysten's
code checks it (port of zui `src/checkpoint/verify.zig` and `objects.zig`, which are proven
against sui-types by zui's `checkpoint-verify` suite):

1. **decode**: the blob is a valid `CheckpointData` (`Sui.index`), and the aggregate signature
   decodes as a curve point;
2. **chain step** (`verify_checkpoint_with_committee`), when the previous checkpoint is given:
   the next sequence number, `previous_digest` equal to the previous summary's digest, and the
   epoch either the same or, only after an end-of-epoch checkpoint, the next one;
3. **certificate** (`verify_authority_signatures`): the summary's and the certificate's epoch
   are the committee's; every signer of the bitmap is a member with stake; the signers' stake
   reaches the quorum of 6,667; the BLS aggregate signature verifies under the sum of their keys;
4. **contents**: `CheckpointContents::` digest equals the summary's `content_digest`;
5. **transactions**: as many as the contents list; per transaction, the `TransactionData::`
   digest, the effects' own `transaction_digest`, the `TransactionEffects::` digest and the
   events' digest (against the effects' `events_digest`) agree with the contents.

Apply mode adds `verifyOutputObjects`: per transaction, the set of output object references
`(id, version, Object:: digest)` equals the set of objects the effects say were mutated,
created or unwrapped.

**The BLS pairing is not done here.** `verifyCheckpoint` takes its outcome as `BlsCheck`
(whether the 48 signature bytes decode as a G1 point, and whether the aggregate verifies);
`certRequest` says what to verify (the signers' keys, the signed message, the signature).
`Sui.VerifyBls` does both with `Crypto.Bls12381`.
-/

namespace Sui
open Bcs

/-- What a digest mismatch is about. -/
inductive What where
  | contents
  | txCount
  | transaction
  | effectsTx
  | effects
  | events
  | outputObject
  | missingOutput
  deriving Inhabited

def What.name (w : What) : String :=
  match w with
  | .contents => "contents"
  | .txCount => "tx_count"
  | .transaction => "transaction"
  | .effectsTx => "effects_tx"
  | .effects => "effects"
  | .events => "events"
  | .outputObject => "output_object"
  | .missingOutput => "missing_output"

inductive Verdict where
  | ok
  /-- The blob is not a valid `CheckpointData`, or the signature is not a curve point. -/
  | decode
  | badSignature
  | insufficientStake
  | badBitmap
  | epochMismatch
  | digestMismatch (what : What) (index : Nat)
  | chainBreak
  deriving Inhabited

/-- The verdict as zui's suites and the truth files print it. -/
def Verdict.name (v : Verdict) : String :=
  match v with
  | .ok => "ok"
  | .decode => "decode"
  | .badSignature => "bad_signature"
  | .insufficientStake => "insufficient_stake"
  | .badBitmap => "bad_bitmap"
  | .epochMismatch => "epoch_mismatch"
  | .digestMismatch w i => "digest_mismatch/" ++ w.name ++ "/" ++ toString i
  | .chainBreak => "chain_break"

def Verdict.isOk (v : Verdict) : Bool :=
  match v with
  | .ok => true
  | _ => false

/-- The previous checkpoint, as the chain step needs it. -/
structure Prev where
  digest : ByteArray
  sequenceNumber : UInt64
  epoch : UInt64
  endOfEpoch : Bool
  deriving Inhabited

/-- The outcome of the BLS part of the certificate check, computed by the caller. -/
structure BlsCheck where
  /-- The 48 signature bytes decode as a point of G1 (blst `from_bytes`). -/
  sigDecodes : Bool
  /-- The aggregate signature verifies over `certRequest`'s message under its keys. -/
  valid : Bool
  deriving Inhabited

/-- What the BLS check must verify for a certificate. -/
structure CertRequest where
  /-- Committee indices of the signers, ascending. -/
  signers : Array Nat
  /-- Their public keys (empty when a signer is not in the committee). -/
  keys : Array ByteArray
  /-- `02 00 00 ++ CheckpointSummary ++ epoch`. -/
  message : ByteArray
  /-- The 48-byte aggregate signature. -/
  signature : ByteArray
  deriving Inhabited

/-- The previous-checkpoint record of an indexed blob, for verifying the next one. -/
def Prev.ofIndex (b : ByteArray) (ix : Index) : Prev :=
  let s := Summary.parse b ix.summary
  ⟨summaryDigest b ix.summary, s.sequenceNumber, s.epoch, s.endOfEpoch⟩

/-- The certificate's BLS request (from an indexed blob). -/
def certRequest (c : Committee) (b : ByteArray) (ix : Index) : CertRequest := Id.run do
  let si := SigInfo.parse b ix.sig
  let signers := Bitmap.members b si.bitmap.off
  let mut keys : Array ByteArray := #[]
  for i in signers do
    if i >= c.keys.size then
      return ⟨signers, #[], checkpointSignedMessage b ix.summary si.epoch, b.extract si.signature (si.signature + 48)⟩
    keys := keys.push c.keys[i]!
  return ⟨signers, keys, checkpointSignedMessage b ix.summary si.epoch, b.extract si.signature (si.signature + 48)⟩

def chainStep (s : Summary) (b : ByteArray) (p : Prev) : Bool :=
  if p.sequenceNumber == 0xFFFFFFFFFFFFFFFF || s.sequenceNumber != p.sequenceNumber + 1 then false
  else if !s.hasPrevious then false
  else if p.digest.size != 32 || !Fast.sameAt b s.previousDigest p.digest 0 32 then false
  else
    let next := p.epoch + 1
    if s.epoch != p.epoch && s.epoch != next then false
    else if s.epoch == next && !p.endOfEpoch then false
    else true

/-- Step 3 without the pairing. -/
def certify (c : Committee) (b : ByteArray) (s : Summary) (si : SigInfo) (bls : BlsCheck) : Verdict := Id.run do
  if s.epoch != si.epoch then
    return .epochMismatch
  if si.epoch != c.epoch then
    return .epochMismatch
  let signers := Bitmap.members b si.bitmap.off
  let mut weight : UInt64 := 0
  for i in signers do
    if i >= c.stakes.size then
      return .badBitmap
    let st := c.stakes[i]!
    if st == 0 then
      return .badBitmap
    -- Rust's `weight += voting_rights` wraps in the release build
    weight := weight + st
  if weight < quorumThreshold then
    return .insufficientStake
  if signers.size == 0 then
    return .badSignature
  if !bls.valid then
    return .badSignature
  return .ok

/-- Offset of the effects' `transaction_digest` (its 32 bytes), and of the `events_digest`'s 32
bytes (0 when it is `None`), for validated effects at `e`. -/
structure EffectsRefs where
  txDigest : Nat
  hasEvents : Bool
  eventsDigest : Nat
  deriving Inhabited

def effectsRefs (b : ByteArray) (e : Span) : EffectsRefs := Id.run do
  let v1 := u8At b e.off == 0
  let mut c := u64Struct b (u64 b (executionStatus b (start (e.off + 1)))) 4
  if v1 then
    c := vecObjRef b (vecFixed b c 40)
    let td := c.pos + 1
    c := digestNt b c
    c := vecRefOwner b (vecRefOwner b (vecRefOwner b c))
    c := vecObjRef b (vecObjRef b (vecObjRef b c))
    c := owner b (objRef b c)
    let has := u8At b c.pos == 1
    return ⟨td, has, if has then c.pos + 2 else 0⟩
  else
    let td := c.pos + 1
    c := digestNt b c
    let g := option b c
    c := if g.val == 1 then u32 b g.cur else g.cur
    let has := u8At b c.pos == 1
    return ⟨td, has, if has then c.pos + 2 else 0⟩

/-- `Digest` bytes `d` equal the 32 bytes at `o`. -/
def digestAt (b : ByteArray) (o : Nat) (d : ByteArray) : Bool := Fast.sameAt b o d 0 32

/-- Steps 4 and 5 (contents digest already checked): the contents against the transactions.

The contents are read first, as far as they decode; then every digest those transactions need is
computed in one `Blake2b.hash256Many` (eight at a time on x86-64 with AVX-512); then the checks run
in the order Mysten's code runs them, so the verdict is the one a transaction-by-transaction pass
gives: the first mismatch, or `decode` at the first entry that does not decode. -/
def verifyTransactions (b : ByteArray) (ix : Index) : Verdict := Id.run do
  let variant := uleb32 b (start ix.contents.off)
  let n := length b variant.cur
  if n.cur.err != 0 then
    return .decode
  if n.val != ix.txs.size then
    return .digestMismatch .txCount ix.txs.size
  if variant.val > 1 then
    return .decode
  -- where each entry's two digests are, up to the first entry that does not decode
  let mut c := n.cur
  let mut entries : Array Nat := Array.emptyWithCapacity n.val
  for _ in [0:n.val] do
    -- V1 lists every transaction's digests first; V2 follows each with its signatures
    let dg := c.pos
    c := take b c 66
    if variant.val == 1 then
      let k := length b c
      c := k.cur
      for _ in [0:k.val] do
        c := bytes b c
        let o := option b c
        c := if o.val == 1 then u64 b o.cur else o.cur
    if c.err != 0 then
      break
    entries := entries.push dg
  -- the digests of those transactions' data, effects and events
  let mut msgs : Array ByteArray := Array.emptyWithCapacity (3 * entries.size)
  let mut first : Array Nat := Array.emptyWithCapacity entries.size
  for i in [0:entries.size] do
    let tx := ix.txs[i]!
    first := first.push msgs.size
    msgs := msgs.push (digestInput "TransactionData" b tx.data)
    msgs := msgs.push (digestInput "TransactionEffects" b tx.effects)
    if tx.hasEvents then
      msgs := msgs.push (digestInput "TransactionEvents" b tx.events)
  let ds := Blake2b.hash256Many msgs
  for i in [0:entries.size] do
    let tx := ix.txs[i]!
    let dg := entries[i]!
    let k := first[i]!
    let tdig := ds[k]!
    if !digestAt b (dg + 1) tdig then
      return .digestMismatch .transaction i
    let refs := effectsRefs b tx.effects
    if !digestAt b refs.txDigest tdig then
      return .digestMismatch .effectsTx i
    if !digestAt b (dg + 34) ds[k + 1]! then
      return .digestMismatch .effects i
    if tx.hasEvents then
      if !refs.hasEvents || !digestAt b refs.eventsDigest ds[k + 2]! then
        return .digestMismatch .events i
    else if refs.hasEvents then
      return .digestMismatch .events i
  if entries.size < n.val then
    return .decode
  return .ok

/-- Every check of an indexed blob, the pairing taken from `bls`. -/
def verifyIndexed (c : Committee) (b : ByteArray) (ix : Index) (prev : Option Prev) (bls : BlsCheck) : Verdict := Id.run do
  let s := Summary.parse b ix.summary
  if !s.ok then
    return .decode
  let si := SigInfo.parse b ix.sig
  if !bls.sigDecodes then
    return .decode
  let chainOk := match prev with
    | some p => chainStep s b p
    | none => true
  if !chainOk then
    return .chainBreak
  let cv := certify c b s si bls
  if !cv.isOk then
    return cv
  if !digestAt b s.contentDigest (contentsDigest b ix.contents) then
    return .digestMismatch .contents 0
  return verifyTransactions b ix

/-- Decodes and verifies `blob` (`0x01 ++ BCS(CheckpointData)`) under committee `c`: chain step
when `prev` is given, certificate, contents, every transaction. The BLS pairing's outcome is
`bls` (see `certRequest`, `Sui.VerifyBls`). -/
def verifyCheckpoint (c : Committee) (blob : ByteArray) (prev : Option Prev) (bls : BlsCheck) : Verdict :=
  let r := index blob
  if r.err != 0 then .decode else verifyIndexed c blob r.idx prev bls

-- ------------------------------------------------------------------ output objects

/-- id (32) ++ version (u64 LE) ++ digest (32). -/
def mkRef (b : ByteArray) (id : Nat) (version : UInt64) (dg : Nat) : ByteArray :=
  (Fast.push64 (b.extract id (id + 32)) version) ++ b.extract dg (dg + 32)

/-- The reference of an output object (`Object` bytes at `o`, whose digest is `d`): its id (a Move
object's contents start with it; a package's first field is it), version and digest. `none` when a
Move object's contents are shorter than an id. -/
def outputRefWith (b : ByteArray) (o : Span) (d : ByteArray) : Option ByteArray :=
  if u8At b o.off == 0 then
    let k := tag b (enter (enter (enter (start (o.off + 1))))) 6
    let c := if k.val == 0 then structTag b k.cur
      else if k.val == 3 || k.val == 5 then typeTag b k.cur else k.cur
    let version := u64At b (c.pos + 1)
    let n := length b (take b c 9)
    if n.cur.err != 0 || n.val < 32 then none
    else some ((Fast.push64 (b.extract n.cur.pos (n.cur.pos + 32)) version) ++ d)
  else
    some ((Fast.push64 (b.extract (o.off + 1) (o.off + 33)) (u64At b (o.off + 33))) ++ d)

def outputRef (b : ByteArray) (o : Span) : Option ByteArray := outputRefWith b o (objectDigest b o)

/-- References of the objects the effects at `e` mutated, created or unwrapped. -/
def changedRefs (b : ByteArray) (e : Span) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let v1 := u8At b e.off == 0
  let mut c := u64Struct b (u64 b (executionStatus b (start (e.off + 1)))) 4
  if v1 then
    -- modified_at_versions, shared_objects, transaction_digest, then created, mutated, unwrapped
    c := digestNt b (vecObjRef b (vecFixed b c 40))
    for _ in [0:3] do
      let n := length b c
      c := n.cur
      for _ in [0:n.val] do
        let at_ := c.pos
        out := out.push (mkRef b at_ (u64At b (at_ + 32)) (at_ + 41))
        c := owner b (objRef b c)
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
    let id := c.pos
    c := objectId b c
    -- EffectsObjectChange { input_state, output_state, id_operation }
    let inExist := u8At b c.pos == 1
    c := objectIn b c
    let kind := u8At b c.pos
    let mut ref := ByteArray.empty
    if kind == 1 then
      ref := mkRef b id lamport (c.pos + 2)
    else if kind == 2 then
      ref := mkRef b id (u64At b (c.pos + 1)) (c.pos + 10)
    c := objectOut b c
    let op := u8At b c.pos
    c := take b c 1
    let wrote := kind == 1 || kind == 2
    if wrote && (inExist || op == 1 || (op == 0 && kind == 1)) then
      out := out.push ref
  return out

/-- Sorts byte strings ascending (bottom-up merge sort). -/
def sortBytes (a : Array ByteArray) : Array ByteArray := Id.run do
  let n := a.size
  let mut src := a
  let mut width := 1
  while width < n do
    let mut dst : Array ByteArray := Array.emptyWithCapacity n
    let mut lo := 0
    while lo < n do
      let mid := if lo + width < n then lo + width else n
      let hi := if lo + 2 * width < n then lo + 2 * width else n
      let mut i := lo
      let mut j := mid
      while i < mid || j < hi do
        if j >= hi || (i < mid && !bytesLess src[j]! src[i]!) then
          dst := dst.push src[i]!
          i := i + 1
        else
          dst := dst.push src[j]!
          j := j + 1
      lo := hi
    src := dst
    width := 2 * width
  return src

/-- Compares two sorted lists as multisets (matching zui's `objects.zig` and `zui-sync-truth`,
so duplicate output objects are refused): (something in `outs` is not matched in `changed`,
something in `changed` is not matched in `outs`). -/
def compareSets (outs changed : Array ByteArray) : Bool × Bool := Id.run do
  let mut i := 0
  let mut j := 0
  let mut oc := false
  let mut co := false
  while i < outs.size || j < changed.size do
    if i < outs.size && j < changed.size then
      if outs[i]! == changed[j]! then
        i := i + 1
        j := j + 1
      else if bytesLess outs[i]! changed[j]! then
        oc := true
        i := i + 1
      else
        co := true
        j := j + 1
    else if i < outs.size then
      oc := true
      i := i + 1
    else
      co := true
      j := j + 1
    if oc && co then
      break
  return (oc, co)

/-- Apply mode: every transaction's output objects against its effects. -/
def verifyOutputObjects (b : ByteArray) (ix : Index) : Verdict := Id.run do
  -- every output object's digest first, in one `Blake2b.hash256Many` (the checks below then run in
  -- their order, so the verdict is unchanged)
  let mut msgs : Array ByteArray := #[]
  for i in [0:ix.txs.size] do
    let tx := ix.txs[i]!
    for k in [0:tx.outCount] do
      msgs := msgs.push (if tx.outFirst + k < ix.objs.size then digestInput "Object" b ix.objs[tx.outFirst + k]! else ByteArray.empty)
  let ds := Blake2b.hash256Many msgs
  let mut at_ := 0
  for i in [0:ix.txs.size] do
    let tx := ix.txs[i]!
    let changed := sortBytes (changedRefs b tx.effects)
    let mut outs : Array ByteArray := #[]
    for k in [0:tx.outCount] do
      match outputRefWith b ix.objs[tx.outFirst + k]! ds[at_ + k]! with
      | none => return .decode
      | some r => outs := outs.push r
    at_ := at_ + tx.outCount
    let (oc, co) := compareSets (sortBytes outs) changed
    if oc then
      return .digestMismatch .outputObject i
    if co then
      return .digestMismatch .missingOutput i
  return .ok

end Sui
