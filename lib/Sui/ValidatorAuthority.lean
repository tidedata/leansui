import Sui.ValidatorKeys
import Sui.VerifyBls
import Sui.UserSig
import Sui.Committee
import Sui.Digest
import Sui.Bitmap
import Crypto.Blake2b
import Fast

/-!
# Validator Transaction Intake Gate, Object Lock Manager, Checkpoint Builder & JWK Voting

Implements the authority core matching `zui/src/validator/authority/`,
`zui/src/validator/checkpoints/`, and `zui/src/validator/jwk/`:

* **`ObjectLockTable`**: tracks `(ObjectID, SequenceNumber) → TxDigest` locks per epoch with
  strict **idempotent re-sign** (same `txDigest` returns `.alreadyOurs`) and **equivocation
  refusal** (distinct `txDigest'` strictly returns `.lockConflict`, leaving state untouched),
  plus atomic all-or-nothing batch acquisition (`acquireBatch`).
* **`AuthorityGate`**: checks epoch match, gas price ≥ reference gas price (RGP), user
  signature validity via `Sui.UserSig.verifyTransaction`, and owned object locks before emitting
  a BLS-signed `TxVote`.
* **`TxCertAggregator`**: aggregates distinct validator votes into a `TxCertificate` once
  `stake ≥ quorumThreshold` (`6667`), strictly refusing duplicate signers, out-of-bounds
  signers, zero-stake signers, wrong epoch, wrong digest, or invalid signatures.
* **`CheckpointBuilder` & BLS Certification**: deterministically orders executed transactions
  into `CheckpointContents` + `CheckpointSummary` (strictly chaining `sequenceNumber = prev + 1`,
  `previousDigest = some prevDigest`, non-decreasing `epochRollingGasCostSummary`, and
  `EndOfEpochData`), encodes canonical BCS `CheckpointData` + portable `RoaringBitmap`, and
  aggregates validator BLS signatures into a `CertifiedCheckpoint` verifiable directly by
  `Sui.verifyCheckpointBls`!
* **`JwkObservationAggregator`**: tracks per-validator OIDC JWK votes (capped at 240/epoch,
  max 4096 bytes) without double-counting and emits an `AuthenticatorStateUpdate` once a JWK
  reaches `quorumThreshold` (`6667`).
-/

namespace Sui
namespace ValidatorAuthority

open Sui.ValidatorKeys

-- ------------------------------------------------------------------ Object Lock Table

/-- Owned object lock key: `(ObjectID, SequenceNumber)`. -/
structure ObjectLockKey where
  objectId : ByteArray
  version : UInt64
  deriving Inhabited

def ObjectLockKey.eq (a b : ObjectLockKey) : Bool :=
  a.objectId == b.objectId && a.version == b.version

/-- One recorded lock binding `(ObjectID, SequenceNumber)` to a single `TxDigest`. -/
structure ObjectLockEntry where
  key : ObjectLockKey
  txDigest : ByteArray
  deriving Inhabited

/-- Per-epoch owned-object lock table (`owned_object_locked_transactions`). -/
structure ObjectLockTable where
  epoch : UInt64
  entries : Array ObjectLockEntry
  deriving Inhabited

def ObjectLockTable.empty (epoch : UInt64) : ObjectLockTable := ⟨epoch, #[]⟩

/-- Returns the `TxDigest` holding `key`, if locked. -/
def ObjectLockTable.lookup (t : ObjectLockTable) (key : ObjectLockKey) : Option ByteArray := Id.run do
  for e in t.entries do
    if e.key.eq key then
      return some e.txDigest
  return none

/-- Outcome status of attempting to acquire an owned-object lock. -/
inductive LockAcquireStatus where
  | acquired
  | alreadyOurs
  | lockConflict (existingTx : ByteArray)
  deriving Inhabited

def LockAcquireStatus.isConflict (s : LockAcquireStatus) : Bool :=
  match s with
  | .lockConflict _ => true
  | _ => false

/-- Result of acquiring one or more locks: status plus resulting lock table. -/
structure AcquireOutcome where
  status : LockAcquireStatus
  table : ObjectLockTable
  deriving Inhabited

/-- Acquires a single owned-object lock for `txDigest`:
* already locked by the same `txDigest` → `.alreadyOurs` (idempotent, table unchanged);
* already locked by a different `txDigest'` → `.lockConflict txDigest'` (table unchanged);
* unlocked → `.acquired` (appends lock entry). -/
def ObjectLockTable.acquire (t : ObjectLockTable) (key : ObjectLockKey) (txDigest : ByteArray) : AcquireOutcome :=
  match t.lookup key with
  | some existing =>
    if existing == txDigest then ⟨.alreadyOurs, t⟩
    else ⟨.lockConflict existing, t⟩
  | none =>
    ⟨.acquired, { t with entries := t.entries.push ⟨key, txDigest⟩ }⟩

/-- Checks whether any key in `keys` is already locked by a transaction other than `txDigest`.
Returns `some (key, existingTx)` for the first conflict, or `none`. -/
def ObjectLockTable.findConflict (t : ObjectLockTable) (keys : Array ObjectLockKey) (txDigest : ByteArray) :
    Option (ObjectLockKey × ByteArray) := Id.run do
  for k in keys do
    match t.lookup k with
    | some existing =>
      if existing != txDigest then
        return some (k, existing)
    | none => pure ()
  return none

/-- Atomically acquires locks for all `keys` for `txDigest` (all-or-nothing, matching
`zui/src/validator/authority/locks.zig`). If any key conflicts with a distinct `txDigest'`,
returns `.lockConflict txDigest'` with the table completely unchanged. -/
def ObjectLockTable.acquireBatch (t : ObjectLockTable) (keys : Array ObjectLockKey) (txDigest : ByteArray) :
    AcquireOutcome := Id.run do
  match t.findConflict keys txDigest with
  | some (_, existing) => return ⟨.lockConflict existing, t⟩
  | none =>
    let mut cur := t
    let mut allOurs := keys.size != 0
    for k in keys do
      let r := cur.acquire k txDigest
      cur := r.table
      match r.status with
      | .alreadyOurs => pure ()
      | _ => allOurs := false
    return ⟨if allOurs then .alreadyOurs else .acquired, cur⟩

-- ------------------------------------------------------------------ Transaction Intake Gate

/-- A user transaction submitted to a validator's authority intake gate. -/
structure TxSubmission where
  epoch : UInt64
  /-- Canonical BCS bytes of `TransactionData::V1`. -/
  txDataBcs : ByteArray
  /-- User `GenericSignature` byte strings (e.g. `0x00 || sig64 || pk32`). -/
  userSignatures : Array ByteArray
  gasPrice : UInt64
  /-- Owned object inputs `(ObjectID, SequenceNumber)` that must be exclusively locked. -/
  ownedInputs : Array ObjectLockKey
  deriving Inhabited

/-- A validator's signed vote for a transaction (`SignedTransaction` authority signature). -/
structure TxVote where
  epoch : UInt64
  txDigest : ByteArray
  validatorIndex : Nat
  authorityName : AuthorityName
  /-- 48-byte BLS12-381 G1 signature over `authoritySigningMessage .transactionData txDataBcs epoch`. -/
  signature : ByteArray
  deriving Inhabited

/-- Why `AuthorityGate.submitTx` refused a transaction. -/
inductive GateError where
  | epochMismatch (expected got : UInt64)
  | gasPriceTooLow (minPrice got : UInt64)
  | invalidUserSignature (verdict : Nat)
  | lockConflict (objectId : ByteArray) (version : UInt64) (existingTx : ByteArray)
  | inactiveValidator
  deriving Inhabited

/-- Validator transaction intake state for one epoch. -/
structure AuthorityGate where
  epoch : UInt64
  validatorIndex : Nat
  referenceGasPrice : UInt64
  keys : ValidatorKeySet
  locks : ObjectLockTable
  issuedVotes : Array TxVote
  sigEnv : Sui.UserSig.Env
  deriving Inhabited

/-- Result of submitting a transaction to `AuthorityGate`. -/
inductive GateResult where
  | voted (vote : TxVote) (gate : AuthorityGate) (idempotent : Bool)
  | rejected (err : GateError) (gate : AuthorityGate)
  deriving Inhabited

/-- Default `Sui.UserSig.Env` for an epoch (Ed25519 / ECDSA / MultiSig / Passkey active). -/
def defaultSigEnv (epoch : UInt64) : Sui.UserSig.Env :=
  ⟨epoch, Sui.UserSig.Flags.none, false, ZkLogin.Jwks.empty, false⟩

def AuthorityGate.init (epoch : UInt64) (validatorIndex : Nat) (referenceGasPrice : UInt64)
    (keys : ValidatorKeySet) : AuthorityGate :=
  ⟨epoch, validatorIndex, referenceGasPrice, keys, ObjectLockTable.empty epoch, #[], defaultSigEnv epoch⟩

/-- Computes the canonical Sui `TransactionData::` digest of raw `txDataBcs`. -/
def txDataDigest (txDataBcs : ByteArray) : ByteArray :=
  Blake2b.hash256 ("TransactionData::".toUTF8 ++ txDataBcs)

private def findIssuedVote (votes : Array TxVote) (txDigest : ByteArray) : Option TxVote := Id.run do
  for v in votes do
    if v.txDigest == txDigest then
      return some v
  return none

/-- Verifies a user transaction submission (epoch, gas price ≥ RGP, real `Sui.UserSig` check,
and owned-object locks) and emits an idempotent, equivocation-free BLS-signed `TxVote`. -/
def AuthorityGate.submitTx (g : AuthorityGate) (sub : TxSubmission) : GateResult :=
  if sub.epoch != g.epoch then
    .rejected (.epochMismatch g.epoch sub.epoch) g
  else if sub.gasPrice < g.referenceGasPrice then
    .rejected (.gasPriceTooLow g.referenceGasPrice sub.gasPrice) g
  else
    let intentMsg := intentMessage (Intent.suiApp .transactionData) sub.txDataBcs
    let sigRes := Sui.UserSig.verifyTransaction g.sigEnv intentMsg 0 intentMsg.size sub.userSignatures #[]
    if sigRes.verdict != Sui.UserSig.valid then
      .rejected (.invalidUserSignature sigRes.verdict) g
    else
      let digest := txDataDigest sub.txDataBcs
      match g.locks.findConflict sub.ownedInputs digest with
      | some (k, existing) =>
        .rejected (.lockConflict k.objectId k.version existing) g
      | none =>
        let acq := g.locks.acquireBatch sub.ownedInputs digest
        match acq.status with
        | .lockConflict existing =>
          .rejected (.lockConflict ByteArray.empty 0 existing) g
        | .alreadyOurs =>
          match findIssuedVote g.issuedVotes digest with
          | some prevVote => .voted prevVote { g with locks := acq.table } true
          | none =>
            let sig := g.keys.signTransaction sub.txDataBcs g.epoch
            let vote : TxVote := ⟨g.epoch, digest, g.validatorIndex, g.keys.authorityName, sig⟩
            .voted vote { g with locks := acq.table, issuedVotes := g.issuedVotes.push vote } true
        | .acquired =>
          match findIssuedVote g.issuedVotes digest with
          | some prevVote => .voted prevVote { g with locks := acq.table } true
          | none =>
            let sig := g.keys.signTransaction sub.txDataBcs g.epoch
            let vote : TxVote := ⟨g.epoch, digest, g.validatorIndex, g.keys.authorityName, sig⟩
            .voted vote { g with locks := acq.table, issuedVotes := g.issuedVotes.push vote } false

/-- Verifies an individual validator `TxVote` against `committee` and `txDataBcs`. -/
def verifyTxVote (c : Committee) (txDataBcs : ByteArray) (v : TxVote) : Bool :=
  if v.epoch != c.epoch || v.validatorIndex >= c.keys.size then false
  else if c.keys[v.validatorIndex]! != v.authorityName then false
  else if v.txDigest != txDataDigest txDataBcs then false
  else blsVerifyG1 v.authorityName (authoritySigningMessage .transactionData txDataBcs v.epoch) v.signature

-- ------------------------------------------------------------------ Transaction Certificate Aggregator

/-- A certified transaction carrying a strong quorum (`≥ 6667` stake) aggregate BLS signature. -/
structure TxCertificate where
  epoch : UInt64
  txDigest : ByteArray
  /-- Strictly ascending committee indices of distinct signers. -/
  signerIndices : Array Nat
  totalStake : UInt64
  /-- 48-byte aggregated BLS12-381 G1 signature. -/
  aggregateSig : ByteArray
  deriving Inhabited

/-- Status returned by `TxCertAggregator.addVote`. -/
inductive AddVoteStatus where
  | added
  | certified
  | wrongEpoch
  | wrongTxDigest
  | unknownSigner
  | zeroStake
  | duplicateSigner
  | badSignature
  deriving Inhabited

/-- Stake-weighted transaction vote aggregator enforcing duplicate-freedom and `≥ 6667` quorum. -/
structure TxCertAggregator where
  epoch : UInt64
  txDigest : ByteArray
  committee : Committee
  /-- Per-validator bitmap preventing any validator from voting twice. -/
  seen : Array Bool
  signers : Array Nat
  sigs : Array ByteArray
  stake : UInt64
  certified : Bool
  deriving Inhabited

def TxCertAggregator.init (committee : Committee) (txDigest : ByteArray) : TxCertAggregator :=
  ⟨committee.epoch, txDigest, committee, Array.replicate committee.stakes.size false, #[], #[], 0, false⟩

/-- Saturating `UInt64` addition preventing wrap-around in stake/gas sums. -/
def satAdd64 (a b : UInt64) : UInt64 :=
  if a > 0xFFFFFFFFFFFFFFFF - b then 0xFFFFFFFFFFFFFFFF else a + b

/-- Inserts a validator vote into the certificate aggregator.
Rejects wrong epoch, wrong digest, unknown signer, zero stake, duplicate signer, and (when
`verifySig = true`) invalid BLS signature. Marks `certified = true` iff `stake ≥ 6667`. -/
def TxCertAggregator.addVote (agg : TxCertAggregator) (vote : TxVote)
    (verifySig : Bool) (txDataBcs : ByteArray) : AddVoteStatus × TxCertAggregator :=
  if vote.epoch != agg.epoch then
    (.wrongEpoch, agg)
  else if vote.txDigest != agg.txDigest then
    (.wrongTxDigest, agg)
  else if vote.validatorIndex >= agg.committee.stakes.size || vote.validatorIndex >= agg.seen.size then
    (.unknownSigner, agg)
  else if agg.seen[vote.validatorIndex]! then
    (.duplicateSigner, agg)
  else
    let st := agg.committee.stakes[vote.validatorIndex]!
    if st == 0 then
      (.zeroStake, agg)
    else if verifySig && !(verifyTxVote agg.committee txDataBcs vote) then
      (.badSignature, agg)
    else
      let newSeen := agg.seen.set! vote.validatorIndex true
      let newSigners := agg.signers.push vote.validatorIndex
      let newSigs := agg.sigs.push vote.signature
      let newStake := satAdd64 agg.stake st
      let isCert := newStake >= quorumThreshold
      let next : TxCertAggregator :=
        { agg with seen := newSeen, signers := newSigners, sigs := newSigs, stake := newStake, certified := isCert }
      (if isCert then .certified else .added, next)

/-- Sorts an array of `Nat` indices strictly ascending (insertion sort). -/
def sortNats (a : Array Nat) : Array Nat := Id.run do
  let mut out := a
  for i in [1:out.size] do
    let key := out[i]!
    let mut j := i
    while j > 0 && out[j - 1]! > key do
      out := out.set! j out[j - 1]!
      j := j - 1
    out := out.set! j key
  return out

/-- Finalizes a `TxCertificate` once `agg.certified` holds (`stake ≥ 6667`). -/
def TxCertAggregator.toCertificate (agg : TxCertAggregator) : Option TxCertificate :=
  if !(agg.certified) || agg.stake < quorumThreshold || agg.sigs.size == 0 then none
  else
    match blsAggregateSigs agg.sigs with
    | none => none
    | some aggSig =>
      some ⟨agg.epoch, agg.txDigest, sortNats agg.signers, agg.stake, aggSig⟩

/-- Verifies a `TxCertificate` against `committee` and `txDataBcs` (epoch, duplicate-free
ascending signers, stake `≥ 6667`, and real BLS aggregate pairing). -/
def verifyTxCertificate (c : Committee) (txDataBcs : ByteArray) (cert : TxCertificate) : Bool := Id.run do
  if cert.epoch != c.epoch || cert.txDigest != txDataDigest txDataBcs then
    return false
  if cert.signerIndices.size == 0 then
    return false
  let mut weight : UInt64 := 0
  let mut pks : Array ByteArray := Array.emptyWithCapacity cert.signerIndices.size
  for k in [0:cert.signerIndices.size] do
    let idx := cert.signerIndices[k]!
    if k > 0 && idx <= cert.signerIndices[k - 1]! then
      return false
    if idx >= c.stakes.size || idx >= c.keys.size then
      return false
    let st := c.stakes[idx]!
    if st == 0 then
      return false
    weight := satAdd64 weight st
    pks := pks.push c.keys[idx]!
  if weight < quorumThreshold || weight != cert.totalStake then
    return false
  return blsVerifyAggregate pks (authoritySigningMessage .transactionData txDataBcs cert.epoch) cert.aggregateSig

-- ------------------------------------------------------------------ Canonical BCS Encoders (Sui-compatible)

/-- Encodes sorted distinct validator indices `< 65536` into portable RoaringBitmap bytes
(`cookie = 12346`), accepted by `Bitmap.validate` and decoded identically by `Bitmap.members`. -/
def encodeRoaringBitmap (sortedSigners : Array Nat) : ByteArray := Id.run do
  if sortedSigners.size == 0 then
    return Fast.push32 (Fast.push32 (ByteArray.emptyWithCapacity 8) 12346) 0
  let mut out := ByteArray.emptyWithCapacity (16 + 2 * sortedSigners.size)
  out := Fast.push32 out 12346                      -- SERIAL_COOKIE_NO_RUNCONTAINER
  out := Fast.push32 out 1                          -- 1 container (key = 0)
  out := Fast.push16 out 0                          -- container key 0
  out := Fast.push16 out (sortedSigners.size - 1).toUInt64  -- cardinality - 1
  out := Fast.push32 out 16                         -- offset of container 0
  for s in sortedSigners do
    out := Fast.push16 out s.toUInt64
  return out

private def pushDigest (out : ByteArray) (d : ByteArray) : ByteArray :=
  (out.push 32) ++ d

private def pushBcsBytes (out : ByteArray) (b : ByteArray) : ByteArray :=
  pushUleb out b.size ++ b

/-- Builds a valid canonical BCS `TransactionData::V1` (`ProgrammableTransaction`) with optional
gas object refs and a pure payload tag, verifiable by `Sui.Types.transactionData` and `Sui.UserSig`. -/
def buildSimpleTransferTxBcs (sender : ByteArray) (gasPayments : Array (ByteArray × UInt64 × ByteArray))
    (gasPrice budget : UInt64) (purePayload : ByteArray) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 256
  b := b.push 0   -- TransactionData::V1
  b := b.push 0   -- TransactionKind::ProgrammableTransaction
  -- inputs: 1 Pure(purePayload)
  b := b.push 1   -- Vec len = 1
  b := b.push 0   -- CallArg::Pure
  b := pushBcsBytes b purePayload
  -- commands: 0
  b := b.push 0
  -- sender (32 bytes)
  b := b ++ sender
  -- gas_data: { payment: Vec<ObjectRef>, owner: SuiAddress, price: u64, budget: u64 }
  b := pushUleb b gasPayments.size
  for gp in gasPayments do
    b := b ++ gp.1
    b := Fast.push64 b gp.2.1
    b := pushDigest b gp.2.2
  b := b ++ sender
  b := Fast.push64 b gasPrice
  b := Fast.push64 b budget
  -- expiration: TransactionExpiration::None
  b := b.push 0
  return b

/-- Produces a Sui Ed25519 `GenericSignature` (`0x00 || sig64 || pk32`) over `txDataBcs`. -/
def signUserTxEd25519 (kp : Ed25519KeyPair) (txDataBcs : ByteArray) : ByteArray :=
  let intentMsg := intentMessage (Intent.suiApp .transactionData) txDataBcs
  let digest := Blake2b.hash256 intentMsg
  let sig := kp.sign digest
  (ByteArray.emptyWithCapacity 97 |>.push 0) ++ sig ++ kp.pubkey

-- ------------------------------------------------------------------ Checkpoint Builder & BLS Certification

/-- Rolling epoch gas cost summary (`GasCostSummary`). -/
structure GasCostSummary where
  computationCost : UInt64
  storageCost : UInt64
  storageRebate : UInt64
  nonRefundableStorageFee : UInt64
  deriving Inhabited

def GasCostSummary.zero : GasCostSummary := ⟨0, 0, 0, 0⟩

/-- Componentwise saturating addition (guarantees monotonicity `a ≤ a.add b`). -/
def GasCostSummary.add (a b : GasCostSummary) : GasCostSummary :=
  ⟨satAdd64 a.computationCost b.computationCost,
   satAdd64 a.storageCost b.storageCost,
   satAdd64 a.storageRebate b.storageRebate,
   satAdd64 a.nonRefundableStorageFee b.nonRefundableStorageFee⟩

/-- End-of-epoch committee handoff data placed into the final checkpoint summary of an epoch. -/
structure EndOfEpochInfo where
  nextCommittee : Committee
  nextProtocolVersion : UInt64
  rootStateDigest : ByteArray
  deriving Inhabited

/-- One executed transaction ready for inclusion in a checkpoint. -/
structure ExecutedTxEntry where
  txDataBcs : ByteArray
  userSignatures : Array ByteArray
  effectsBcs : ByteArray
  txDigest : ByteArray
  effectsDigest : ByteArray
  gas : GasCostSummary
  deriving Inhabited

/-- Builds a valid canonical BCS `TransactionEffects::V2` (`ExecutionStatus::Success`) for `txDigest`. -/
def encodeMinimalEffectsV2 (epoch : UInt64) (gas : GasCostSummary) (txDigest : ByteArray)
    (lamportVersion : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 128
  b := b.push 1   -- TransactionEffects::V2
  b := b.push 0   -- ExecutionStatus::Success
  b := Fast.push64 b epoch
  b := Fast.push64 b gas.computationCost
  b := Fast.push64 b gas.storageCost
  b := Fast.push64 b gas.storageRebate
  b := Fast.push64 b gas.nonRefundableStorageFee
  b := pushDigest b txDigest
  b := b.push 0   -- gas_object_index: None
  b := b.push 0   -- events_digest: None
  b := b.push 0   -- dependencies: []
  b := Fast.push64 b lamportVersion
  b := b.push 0   -- changed_objects: []
  b := b.push 0   -- unchanged_consensus_objects: []
  b := b.push 0   -- aux_data_digest: None
  return b

/-- Constructs an `ExecutedTxEntry` with canonical `TransactionData::` and `TransactionEffects::` digests. -/
def mkExecutedTx (epoch : UInt64) (txDataBcs : ByteArray) (userSignatures : Array ByteArray)
    (gas : GasCostSummary) (lamportVersion : UInt64) : ExecutedTxEntry :=
  let tdig := txDataDigest txDataBcs
  let effBcs := encodeMinimalEffectsV2 epoch gas tdig lamportVersion
  let edig := Blake2b.hash256 ("TransactionEffects::".toUTF8 ++ effBcs)
  ⟨txDataBcs, userSignatures, effBcs, tdig, edig, gas⟩

/-- Deterministically orders executed transactions ascending by `txDigest` (`Sui.bytesLess`). -/
def sortExecutedTxs (txs : Array ExecutedTxEntry) : Array ExecutedTxEntry := Id.run do
  let mut out := txs
  for i in [1:out.size] do
    let key := out[i]!
    let mut j := i
    while j > 0 && Sui.bytesLess key.txDigest out[j - 1]!.txDigest do
      out := out.set! j out[j - 1]!
      j := j - 1
    out := out.set! j key
  return out

/-- Structured `CheckpointSummary` model matching Sui's BCS schema. -/
structure CheckpointSummaryModel where
  epoch : UInt64
  sequenceNumber : UInt64
  networkTotalTransactions : UInt64
  contentDigest : ByteArray
  previousDigest : Option ByteArray
  epochRollingGasCostSummary : GasCostSummary
  timestampMs : UInt64
  endOfEpochData : Option EndOfEpochInfo
  deriving Inhabited

/-- Encodes `CheckpointContents::V1` in canonical BCS. -/
def encodeCheckpointContentsV1 (txs : Array ExecutedTxEntry) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (8 + 80 * txs.size)
  b := b.push 0   -- CheckpointContents::V1
  b := pushUleb b txs.size
  for tx in txs do
    b := pushDigest b tx.txDigest
    b := pushDigest b tx.effectsDigest
  b := pushUleb b txs.size
  for tx in txs do
    b := pushUleb b tx.userSignatures.size
    for s in tx.userSignatures do
      b := pushBcsBytes b s
  return b

/-- Encodes `CheckpointSummary` in canonical BCS matching `Sui.Types.checkpointSummary` and `Sui.Summary.parse`. -/
def encodeCheckpointSummary (s : CheckpointSummaryModel) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 256
  b := Fast.push64 b s.epoch
  b := Fast.push64 b s.sequenceNumber
  b := Fast.push64 b s.networkTotalTransactions
  b := pushDigest b s.contentDigest
  match s.previousDigest with
  | none => b := b.push 0
  | some prev =>
    b := b.push 1
    b := pushDigest b prev
  b := Fast.push64 b s.epochRollingGasCostSummary.computationCost
  b := Fast.push64 b s.epochRollingGasCostSummary.storageCost
  b := Fast.push64 b s.epochRollingGasCostSummary.storageRebate
  b := Fast.push64 b s.epochRollingGasCostSummary.nonRefundableStorageFee
  b := Fast.push64 b s.timestampMs
  b := b.push 0   -- checkpoint_commitments: []
  match s.endOfEpochData with
  | none => b := b.push 0
  | some eoe =>
    b := b.push 1
    let n := if eoe.nextCommittee.keys.size < eoe.nextCommittee.stakes.size
             then eoe.nextCommittee.keys.size else eoe.nextCommittee.stakes.size
    b := pushUleb b n
    for i in [0:n] do
      b := b.push 96
      b := b ++ eoe.nextCommittee.keys[i]!
      b := Fast.push64 b eoe.nextCommittee.stakes[i]!
    b := Fast.push64 b eoe.nextProtocolVersion
    if eoe.rootStateDigest.size == 32 then
      b := b.push 1
      b := b.push 0   -- ECMHLiveObjectSetDigest
      b := pushDigest b eoe.rootStateDigest
    else
      b := b.push 0
  b := b.push 0   -- version_specific_data: []
  return b

/-- Encodes `AuthorityStrongQuorumSignInfo` in canonical BCS matching `Sui.Types.quorumSignInfo`. -/
def encodeQuorumSignInfo (epoch : UInt64) (aggSig48 : ByteArray) (sortedSigners : Array Nat) : ByteArray :=
  let bm := encodeRoaringBitmap sortedSigners
  let head := Fast.push64 (ByteArray.emptyWithCapacity (56 + 4 + bm.size)) epoch ++ aggSig48
  pushBcsBytes head bm

/-- Encodes one `CheckpointTransaction` in canonical BCS matching `Sui.index`. -/
def encodeCheckpointTransaction (tx : ExecutedTxEntry) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (tx.txDataBcs.size + tx.effectsBcs.size + 128)
  -- Envelope<SenderSignedData, EmptySignInfo>
  b := b.push 1   -- 1-element Vec<SenderSignedTransaction>
  b := b.push 0   -- IntentScope::TransactionData
  b := b.push 0   -- IntentVersion::V0
  b := b.push 0   -- AppId::Sui
  b := b ++ tx.txDataBcs
  b := pushUleb b tx.userSignatures.size
  for s in tx.userSignatures do
    b := pushBcsBytes b s
  -- EmptySignInfo = 0 bytes
  b := b ++ tx.effectsBcs
  b := b.push 0   -- events: None
  b := b.push 0   -- input_objects: []
  b := b.push 0   -- output_objects: []
  return b

/-- Encodes a complete Sui archive `CheckpointData` blob (`0x01 ++ BCS(CheckpointData)`),
directly verifiable by `Sui.index` and `Sui.verifyCheckpointBls`. -/
def encodeCheckpointDataBlob (summaryBcs signInfoBcs contentsBcs : ByteArray)
    (txs : Array ExecutedTxEntry) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (1 + summaryBcs.size + signInfoBcs.size + contentsBcs.size + 64)
  b := b.push 1   -- archive blob version byte
  b := b ++ summaryBcs
  b := b ++ signInfoBcs
  b := b ++ contentsBcs
  b := pushUleb b txs.size
  for tx in txs do
    b := b ++ encodeCheckpointTransaction tx
  return b

/-- A built (unsigned) checkpoint with canonical BCS and digests. -/
structure BuiltCheckpoint where
  summary : CheckpointSummaryModel
  summaryBcs : ByteArray
  summaryDigest : ByteArray
  contentsBcs : ByteArray
  contentsDigest : ByteArray
  txs : Array ExecutedTxEntry
  deriving Inhabited

/-- Stateful checkpoint chain builder enforcing strict sequence numbering, digest chaining,
non-decreasing gas accumulation, and epoch-boundary rules. -/
structure CheckpointBuilder where
  epoch : UInt64
  lastSummary : Option CheckpointSummaryModel
  lastDigest : Option ByteArray
  lastEndOfEpoch : Bool
  deriving Inhabited

def CheckpointBuilder.empty (epoch : UInt64) : CheckpointBuilder :=
  ⟨epoch, none, none, false⟩

/-- Sums gas cost summaries across an array of executed transactions. -/
def sumBatchGas (txs : Array ExecutedTxEntry) : GasCostSummary := Id.run do
  let mut g := GasCostSummary.zero
  for tx in txs do
    g := g.add tx.gas
  return g

/-- Builds checkpoint 0 (genesis checkpoint) and initializes the builder state. -/
def CheckpointBuilder.buildGenesis (epoch timestampMs : UInt64)
    (txs : Array ExecutedTxEntry) (eoe : Option EndOfEpochInfo) : BuiltCheckpoint × CheckpointBuilder :=
  let ordered := sortExecutedTxs txs
  let contentsBcs := encodeCheckpointContentsV1 ordered
  let contentsDig := Blake2b.hash256 ("CheckpointContents::".toUTF8 ++ contentsBcs)
  let gas := sumBatchGas ordered
  let summary : CheckpointSummaryModel :=
    ⟨epoch, 0, ordered.size.toUInt64, contentsDig, none, gas, timestampMs, eoe⟩
  let summaryBcs := encodeCheckpointSummary summary
  let summaryDig := Blake2b.hash256 ("CheckpointSummary::".toUTF8 ++ summaryBcs)
  let built : BuiltCheckpoint := ⟨summary, summaryBcs, summaryDig, contentsBcs, contentsDig, ordered⟩
  let nextBuilder : CheckpointBuilder := ⟨epoch, some summary, some summaryDig, eoe.isSome⟩
  (built, nextBuilder)

/-- Builds the next checkpoint strictly chained from `b.lastSummary` and `b.lastDigest`:
* `sequenceNumber = prev.sequenceNumber + 1`
* `previousDigest = some prevDigest`
* `epoch = if b.lastEndOfEpoch then prev.epoch + 1 else prev.epoch`
* `epochRollingGasCostSummary`: resets on new epoch, monotonically accumulates within an epoch. -/
def CheckpointBuilder.buildNext (b : CheckpointBuilder) (timestampMs : UInt64)
    (txs : Array ExecutedTxEntry) (eoe : Option EndOfEpochInfo) : Option (BuiltCheckpoint × CheckpointBuilder) :=
  match b.lastSummary, b.lastDigest with
  | some prev, some prevDig =>
    if prev.sequenceNumber == 0xFFFFFFFFFFFFFFFF then none
    else
      let ordered := sortExecutedTxs txs
      let contentsBcs := encodeCheckpointContentsV1 ordered
      let contentsDig := Blake2b.hash256 ("CheckpointContents::".toUTF8 ++ contentsBcs)
      let batchGas := sumBatchGas ordered
      let nextEpoch := if b.lastEndOfEpoch then prev.epoch + 1 else prev.epoch
      let nextSeq := prev.sequenceNumber + 1
      let rollingGas := if b.lastEndOfEpoch then batchGas else prev.epochRollingGasCostSummary.add batchGas
      let totalTxs := satAdd64 prev.networkTotalTransactions ordered.size.toUInt64
      let summary : CheckpointSummaryModel :=
        ⟨nextEpoch, nextSeq, totalTxs, contentsDig, some prevDig, rollingGas, timestampMs, eoe⟩
      let summaryBcs := encodeCheckpointSummary summary
      let summaryDig := Blake2b.hash256 ("CheckpointSummary::".toUTF8 ++ summaryBcs)
      let built : BuiltCheckpoint := ⟨summary, summaryBcs, summaryDig, contentsBcs, contentsDig, ordered⟩
      let nextBuilder : CheckpointBuilder := ⟨nextEpoch, some summary, some summaryDig, eoe.isSome⟩
      some (built, nextBuilder)
  | _, _ => none

/-- One validator's BLS checkpoint signature vote. -/
structure CheckpointVote where
  epoch : UInt64
  sequenceNumber : UInt64
  summaryDigest : ByteArray
  validatorIndex : Nat
  /-- 48-byte BLS12-381 G1 signature over `authoritySigningMessage .checkpointSummary summaryBcs epoch`. -/
  signature : ByteArray
  deriving Inhabited

/-- A BLS-certified checkpoint ready for `Sui.verifyCheckpointBls`. -/
structure CertifiedCheckpoint where
  built : BuiltCheckpoint
  signerIndices : Array Nat
  totalStake : UInt64
  aggregateSig : ByteArray
  /-- Full `0x01 ++ BCS(CheckpointData)` archive blob verifiable by `Sui.verifyCheckpointBls`. -/
  blob : ByteArray
  deriving Inhabited

/-- Extracts `Sui.Prev` from a `CertifiedCheckpoint` for verifying the next checkpoint via `Sui.verifyCheckpointBls`. -/
def CertifiedCheckpoint.toPrev (c : CertifiedCheckpoint) : Sui.Prev :=
  ⟨c.built.summaryDigest, c.built.summary.sequenceNumber, c.built.summary.epoch, c.built.summary.endOfEpochData.isSome⟩

/-- Aggregates verified validator checkpoint votes into a `CertifiedCheckpoint` once
distinct signers hold `≥ quorumThreshold` (`6667`) stake. -/
def certifyCheckpoint (committee : Committee) (built : BuiltCheckpoint)
    (votes : Array CheckpointVote) : Option CertifiedCheckpoint := Id.run do
  if built.summary.epoch != committee.epoch then
    return none
  let msg := authoritySigningMessage .checkpointSummary built.summaryBcs built.summary.epoch
  let mut seen : Array Bool := Array.replicate committee.stakes.size false
  let mut signers : Array Nat := #[]
  let mut sigs : Array ByteArray := #[]
  let mut stake : UInt64 := 0
  for v in votes do
    if v.epoch == committee.epoch && v.sequenceNumber == built.summary.sequenceNumber &&
       v.summaryDigest == built.summaryDigest && v.validatorIndex < committee.stakes.size &&
       v.validatorIndex < committee.keys.size then
      if !(seen[v.validatorIndex]!) then
        let st := committee.stakes[v.validatorIndex]!
        if st != 0 && blsVerifyG1 committee.keys[v.validatorIndex]! msg v.signature then
          seen := seen.set! v.validatorIndex true
          signers := signers.push v.validatorIndex
          sigs := sigs.push v.signature
          stake := satAdd64 stake st
  if stake < quorumThreshold || signers.size == 0 then
    return none
  match blsAggregateSigs sigs with
  | none => return none
  | some aggSig =>
    let sortedSigners := sortNats signers
    let signInfoBcs := encodeQuorumSignInfo built.summary.epoch aggSig sortedSigners
    let blob := encodeCheckpointDataBlob built.summaryBcs signInfoBcs built.contentsBcs built.txs
    return some ⟨built, sortedSigners, stake, aggSig, blob⟩

-- ------------------------------------------------------------------ JWK Observation Aggregator

def maxTotalJwkSize : Nat := 4096
def maxJwkVotesPerValidator : Nat := 240

/-- OIDC JWK identifier `(iss, kid)`. -/
structure JwkId where
  iss : String
  kid : String
  deriving Inhabited

def JwkId.eq (a b : JwkId) : Bool := a.iss == b.iss && a.kid == b.kid

/-- OIDC JSON Web Key (`kty`, `e`, `n`, `alg`). -/
structure JwkRecord where
  kty : String
  e : String
  n : String
  alg : String
  deriving Inhabited

def JwkRecord.eq (a b : JwkRecord) : Bool :=
  a.kty == b.kty && a.e == b.e && a.n == b.n && a.alg == b.alg

def checkTotalJwkSize (id : JwkId) (jwk : JwkRecord) : Bool :=
  id.iss.utf8ByteSize + id.kid.utf8ByteSize + jwk.kty.utf8ByteSize +
    jwk.e.utf8ByteSize + jwk.n.utf8ByteSize + jwk.alg.utf8ByteSize <= maxTotalJwkSize

/-- An active JWK promoted by strong quorum in `epoch`. -/
structure ActiveJwk where
  jwkId : JwkId
  jwk : JwkRecord
  epoch : UInt64
  deriving Inhabited

/-- System transaction payload emitted once a JWK reaches strong quorum (`≥ 6667` stake). -/
structure AuthenticatorStateUpdate where
  epoch : UInt64
  round : UInt64
  newActiveJwks : Array ActiveJwk
  deriving Inhabited

/-- Outcome of recording one validator's JWK observation. -/
inductive JwkVoteOutcome where
  | ignoredUnknown
  | ignoredTooLarge
  | ignoredVoteLimit
  | ignoredDuplicate
  | recorded
  | becameActive
  deriving Inhabited

/-- Per-(JwkId, JwkRecord) vote tally. -/
structure JwkTally where
  jwkId : JwkId
  jwk : JwkRecord
  voters : Array Bool
  totalStake : UInt64
  active : Bool
  deriving Inhabited

/-- Collects OIDC JWK observations across validators and emits `AuthenticatorStateUpdate`
when a JWK reaches `quorumThreshold` (`6667` stake). -/
structure JwkObservationAggregator where
  epoch : UInt64
  committee : Committee
  maxVotesPerValidator : Nat
  votesPerValidator : Array Nat
  tallies : Array JwkTally
  activeJwks : Array ActiveJwk
  deriving Inhabited

def JwkObservationAggregator.init (epoch : UInt64) (committee : Committee) : JwkObservationAggregator :=
  ⟨epoch, committee, maxJwkVotesPerValidator, Array.replicate committee.stakes.size 0, #[], #[]⟩

def findJwkTally (tallies : Array JwkTally) (id : JwkId) (jwk : JwkRecord) : Option Nat := Id.run do
  for i in [0:tallies.size] do
    let t := tallies[i]!
    if t.jwkId.eq id && t.jwk.eq jwk then
      return some i
  return none

/-- Records validator `validatorIndex`'s observation of `(id, jwk)` at consensus `round`.
Enforces size cap, per-validator vote cap, duplicate-freedom, and emits `some AuthenticatorStateUpdate`
the exact instant `(id, jwk)` crosses `quorumThreshold` (`6667`). -/
def JwkObservationAggregator.recordVote (agg : JwkObservationAggregator)
    (validatorIndex : Nat) (id : JwkId) (jwk : JwkRecord) (round : UInt64) :
    JwkVoteOutcome × Option AuthenticatorStateUpdate × JwkObservationAggregator :=
  if validatorIndex >= agg.committee.stakes.size || validatorIndex >= agg.votesPerValidator.size then
    (.ignoredUnknown, none, agg)
  else if !(checkTotalJwkSize id jwk) then
    (.ignoredTooLarge, none, agg)
  else if agg.votesPerValidator[validatorIndex]! >= agg.maxVotesPerValidator then
    (.ignoredVoteLimit, none, agg)
  else
    let st := agg.committee.stakes[validatorIndex]!
    if st == 0 then
      (.ignoredUnknown, none, agg)
    else
      match findJwkTally agg.tallies id jwk with
      | some idx =>
        let t := agg.tallies[idx]!
        if validatorIndex >= t.voters.size || t.voters[validatorIndex]! then
          (.ignoredDuplicate, none, agg)
        else
          let newVoters := t.voters.set! validatorIndex true
          let newStake := satAdd64 t.totalStake st
          let newlyActive := !(t.active) && newStake >= quorumThreshold
          let t' : JwkTally := { t with voters := newVoters, totalStake := newStake, active := t.active || newlyActive }
          let tallies' := agg.tallies.set! idx t'
          let votes' := agg.votesPerValidator.set! validatorIndex (agg.votesPerValidator[validatorIndex]! + 1)
          if newlyActive then
            let aj : ActiveJwk := ⟨id, jwk, agg.epoch⟩
            let upd : AuthenticatorStateUpdate := ⟨agg.epoch, round, #[aj]⟩
            (.becameActive, some upd,
              { agg with tallies := tallies', votesPerValidator := votes', activeJwks := agg.activeJwks.push aj })
          else
            (.recorded, none, { agg with tallies := tallies', votesPerValidator := votes' })
      | none =>
        let voters := (Array.replicate agg.committee.stakes.size false).set! validatorIndex true
        let newlyActive := st >= quorumThreshold
        let t : JwkTally := ⟨id, jwk, voters, st, newlyActive⟩
        let tallies' := agg.tallies.push t
        let votes' := agg.votesPerValidator.set! validatorIndex (agg.votesPerValidator[validatorIndex]! + 1)
        if newlyActive then
          let aj : ActiveJwk := ⟨id, jwk, agg.epoch⟩
          let upd : AuthenticatorStateUpdate := ⟨agg.epoch, round, #[aj]⟩
          (.becameActive, some upd,
            { agg with tallies := tallies', votesPerValidator := votes', activeJwks := agg.activeJwks.push aj })
        else
          (.recorded, none, { agg with tallies := tallies', votesPerValidator := votes' })

end ValidatorAuthority
end Sui
