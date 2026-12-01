import Sui.ValidatorKeys
import Sui.ValidatorRandomness
import Sui.ValidatorAuthority
import Sui.VerifyBls
import Crypto.X25519
import Crypto.Blake2b

/-!
# Sui Validator Node Lifecycle, Seat Activation & 4-Validator Localnet Harness

Brings together keys (`ValidatorKeys`), threshold randomness DKG/beacon (`ValidatorRandomness`),
authority intake / object locks / checkpoint builder / JWK voting (`ValidatorAuthority`), and
the existing `Sui.VerifyBls` / `Sui.UserSig` verifier stack into a complete validator node state
machine matching `zui/src/validator/node.zig` and `zui/src/validator/seat.zig`:

* **`ValidatorSeat`**: `Active (index, stake)` / `Pending (targetEpoch)` / `Inactive`.
* **`ValidatorNode`**: handles transaction submissions (active validators only), certified
  transaction execution, watermarked checkpoint construction & BLS signing, JWK voting,
  randomness partial signing, and **atomic epoch reconfiguration** advancing the committee,
  updating seat activation, preserving signing watermarks & checkpoint sequence continuity,
  and clearing stale old-epoch object locks.
* **`runLocalnetDemo`**: end-to-end in-process 4-validator localnet (10,000 stake) executing
  PoP verification, 3-of-4 Feldman VSS DKG + X25519/ChaCha20-Poly1305 ECIES share exchange,
  threshold randomness beacon round, user-signed Ed25519 transaction intake + double-spend
  equivocation refusal + TxCertificate quorum aggregation, checkpoint chain building & BLS
  certification (verified directly by `Sui.verifyCheckpointBls` & `Sui.UserSig.verifyCheckpoint`),
  JWK quorum voting, end-of-epoch committee extraction (`Sui.Committee.ofSummary`), atomic epoch
  reconfiguration, and Epoch 1 checkpoint continuation!
-/

namespace Sui
namespace ValidatorNode

open Sui.ValidatorKeys
open Sui.ValidatorRandomness
open Sui.ValidatorAuthority

-- ------------------------------------------------------------------ ValidatorSeat

/-- Lifecycle activation status of a validator within the current committee. -/
inductive ValidatorSeat where
  | active (validatorIndex : Nat) (stake : UInt64)
  | pending (targetEpoch : UInt64)
  | inactive
  deriving Inhabited

def ValidatorSeat.isActive (s : ValidatorSeat) : Bool :=
  match s with
  | .active _ _ => true
  | _ => false

def ValidatorSeat.index (s : ValidatorSeat) : Option Nat :=
  match s with
  | .active i _ => some i
  | _ => none

/-- Resolves a validator's seat inside `committee` by matching its 96-byte `AuthorityName`
with positive stake. -/
def ValidatorSeat.activate (committee : Committee) (authorityName : AuthorityName) : ValidatorSeat := Id.run do
  let n := if committee.keys.size < committee.stakes.size then committee.keys.size else committee.stakes.size
  for i in [0:n] do
    if committee.keys[i]! == authorityName then
      let st := committee.stakes[i]!
      if st != 0 then
        return .active i st
      else
        return .inactive
  return .inactive

-- ------------------------------------------------------------------ ValidatorNode State Machine

/-- Complete in-memory state of one Sui validator node across epochs. -/
structure ValidatorNode where
  keys : ValidatorKeySet
  /-- 32-byte X25519 private key for randomness DKG ECIES decryption. -/
  encSk : ByteArray
  /-- 32-byte X25519 public key for randomness DKG ECIES encryption. -/
  encPk : ByteArray
  epoch : UInt64
  committee : Committee
  seat : ValidatorSeat
  gate : AuthorityGate
  watermarks : SigningWatermarks
  checkpointBuilder : CheckpointBuilder
  jwkAggregator : JwkObservationAggregator
  dkgOutput : Option DkgOutput
  executedTxs : Array ExecutedTxEntry
  certifiedCheckpoints : Array CertifiedCheckpoint
  deriving Inhabited

/-- Initializes a `ValidatorNode` for `committee.epoch` and reference gas price `rgp`. -/
def ValidatorNode.init (keys : ValidatorKeySet) (committee : Committee) (rgp : UInt64) : ValidatorNode :=
  let encSk := Blake2b.hash256 ("sui-dkg-x25519-v1".toUTF8 ++ keys.protocolSk.toBytesBE)
  let encPk := X25519.publicKey encSk
  let seat := ValidatorSeat.activate committee keys.authorityName
  let idx := match seat with
    | .active i _ => i
    | _ => 0
  ⟨keys, encSk, encPk, committee.epoch, committee, seat,
   AuthorityGate.init committee.epoch idx rgp keys,
   SigningWatermarks.empty,
   CheckpointBuilder.empty committee.epoch,
   JwkObservationAggregator.init committee.epoch committee,
   none, #[], #[]⟩

/-- Handles a user transaction submission through `AuthorityGate`.
Inactive or pending validators strictly refuse to vote. -/
def ValidatorNode.handleTxSubmission (node : ValidatorNode) (sub : TxSubmission) :
    GateResult × ValidatorNode :=
  if !(node.seat.isActive) then
    (.rejected .inactiveValidator node.gate, node)
  else
    let res := node.gate.submitTx sub
    match res with
    | .voted _ g' _ => (res, { node with gate := g' })
    | .rejected _ g' => (res, { node with gate := g' })

/-- Executes a certified transaction (verifying its quorum certificate against `node.committee`)
and queues its `ExecutedTxEntry` for the next checkpoint. -/
def ValidatorNode.executeCertifiedTx (node : ValidatorNode) (cert : TxCertificate)
    (sub : TxSubmission) (gasUsed : GasCostSummary) (lamportVersion : UInt64) :
    Option (ExecutedTxEntry × ValidatorNode) :=
  if cert.epoch != node.epoch then none
  else if !(verifyTxCertificate node.committee sub.txDataBcs cert) then none
  else
    let entry := mkExecutedTx node.epoch sub.txDataBcs sub.userSignatures gasUsed lamportVersion
    some (entry, { node with executedTxs := node.executedTxs.push entry })

/-- Watermark-checked BLS signing of a built checkpoint summary. -/
def ValidatorNode.signCheckpointSummary (node : ValidatorNode) (built : BuiltCheckpoint) :
    Option (CheckpointVote × ValidatorNode) :=
  match node.seat with
  | .active idx _ =>
    if built.summary.epoch != node.epoch then none
    else if !(node.watermarks.allowCheckpoint built.summary.epoch built.summary.sequenceNumber built.summaryDigest) then none
    else
      let wm' := node.watermarks.recordCheckpoint built.summary.epoch built.summary.sequenceNumber built.summaryDigest
      let sig := node.keys.signCheckpoint built.summaryBcs built.summary.epoch
      let vote : CheckpointVote := ⟨built.summary.epoch, built.summary.sequenceNumber, built.summaryDigest, idx, sig⟩
      some (vote, { node with watermarks := wm' })
  | _ => none

/-- Builds the genesis or next checkpoint from queued `executedTxs`, enforces signing watermarks,
BLS-signs the checkpoint summary, and clears the executed transaction buffer. -/
def ValidatorNode.buildAndSignCheckpoint (node : ValidatorNode) (timestampMs : UInt64)
    (eoe : Option EndOfEpochInfo) : Option (BuiltCheckpoint × CheckpointVote × ValidatorNode) :=
  match node.seat with
  | .active idx _ =>
    match node.checkpointBuilder.lastSummary with
    | none =>
      let (built, builder') := CheckpointBuilder.buildGenesis node.epoch timestampMs node.executedTxs eoe
      if !(node.watermarks.allowCheckpoint built.summary.epoch built.summary.sequenceNumber built.summaryDigest) then none
      else
        let wm' := node.watermarks.recordCheckpoint built.summary.epoch built.summary.sequenceNumber built.summaryDigest
        let sig := node.keys.signCheckpoint built.summaryBcs built.summary.epoch
        let vote : CheckpointVote := ⟨built.summary.epoch, built.summary.sequenceNumber, built.summaryDigest, idx, sig⟩
        some (built, vote, { node with watermarks := wm', checkpointBuilder := builder', executedTxs := #[] })
    | some _ =>
      match node.checkpointBuilder.buildNext timestampMs node.executedTxs eoe with
      | none => none
      | some (built, builder') =>
        if built.summary.epoch != node.epoch then none
        else if !(node.watermarks.allowCheckpoint built.summary.epoch built.summary.sequenceNumber built.summaryDigest) then none
        else
          let wm' := node.watermarks.recordCheckpoint built.summary.epoch built.summary.sequenceNumber built.summaryDigest
          let sig := node.keys.signCheckpoint built.summaryBcs built.summary.epoch
          let vote : CheckpointVote := ⟨built.summary.epoch, built.summary.sequenceNumber, built.summaryDigest, idx, sig⟩
          some (built, vote, { node with watermarks := wm', checkpointBuilder := builder', executedTxs := #[] })
  | _ => none

/-- Appends a finalized `CertifiedCheckpoint` to the node's checkpoint log. -/
def ValidatorNode.recordCertifiedCheckpoint (node : ValidatorNode) (cp : CertifiedCheckpoint) : ValidatorNode :=
  { node with certifiedCheckpoints := node.certifiedCheckpoints.push cp }

/-- Records an observed OIDC JWK vote and returns any emitted `AuthenticatorStateUpdate`. -/
def ValidatorNode.observeJwk (node : ValidatorNode) (validatorIndex : Nat)
    (id : JwkId) (jwk : JwkRecord) (round : UInt64) :
    JwkVoteOutcome × Option AuthenticatorStateUpdate × ValidatorNode :=
  let (outcome, upd, agg') := node.jwkAggregator.recordVote validatorIndex id jwk round
  (outcome, upd, { node with jwkAggregator := agg' })

/-- Installs the finalized `DkgOutput` for `node.epoch`. -/
def ValidatorNode.installDkgOutput (node : ValidatorNode) (out : DkgOutput) : Option ValidatorNode :=
  if out.epoch != node.epoch then none
  else some { node with dkgOutput := some out }

/-- Produces this validator's threshold randomness partial signature for `(node.epoch, round)`. -/
def ValidatorNode.signRandomnessPartial (node : ValidatorNode) (round : UInt64) : Option PartialSig :=
  match node.seat, node.dkgOutput with
  | .active idx _, some out =>
    if out.epoch != node.epoch then none
    else some (signPartial node.epoch round idx out.ownShare)
  | _, _ => none

/-- Atomically reconfigures a validator node from `node.epoch` to `node.epoch + 1`:
* verifies `nextCommittee.epoch == node.epoch + 1` and non-empty aligned committee arrays;
* installs `nextCommittee` and updates `seat` activation;
* resets `AuthorityGate` for the new epoch (**clearing all stale old-epoch object locks**);
* resets `JwkObservationAggregator`, `dkgOutput`, and `executedTxs`;
* **preserves** `watermarks` (never regresses!) and `checkpointBuilder` (continuous chain!). -/
def ValidatorNode.reconfigure (node : ValidatorNode) (nextCommittee : Committee)
    (newRgp : UInt64) : Option ValidatorNode :=
  if nextCommittee.epoch != node.epoch + 1 then none
  else if nextCommittee.keys.size == 0 || nextCommittee.keys.size != nextCommittee.stakes.size then none
  else
    let nextEpoch := node.epoch + 1
    let nextSeat := ValidatorSeat.activate nextCommittee node.keys.authorityName
    let nextIdx := match nextSeat with
      | .active i _ => i
      | _ => 0
    some { node with
      epoch := nextEpoch,
      committee := nextCommittee,
      seat := nextSeat,
      gate := AuthorityGate.init nextEpoch nextIdx newRgp node.keys,
      jwkAggregator := JwkObservationAggregator.init nextEpoch nextCommittee,
      dkgOutput := none,
      executedTxs := #[] }

-- ------------------------------------------------------------------ 4-Validator Localnet Demo Harness

/-- Structured summary returned by `runLocalnetDemo`. -/
structure LocalnetResult where
  ok : Bool
  errMsg : String
  popAllValid : Bool
  dkgThreshold : Nat
  dkgPubkeysMatch : Bool
  beaconOutputHexLen : Nat
  beaconSubsetsAgree : Bool
  tx1Certified : Bool
  tx1Idempotent : Bool
  doubleSpendRejectedAll4 : Bool
  dupVoteRejected : Bool
  jwkQuorumReached : Bool
  cp0Verified : Bool
  cp1Verified : Bool
  cp1UserSigVerified : Bool
  cp2EoeVerified : Bool
  epoch1CommitteeExtracted : Bool
  reconfiguredEpoch : UInt64
  reconfiguredLocksCleared : Bool
  cp3Epoch1Verified : Bool
  deriving Inhabited

private def failLocalnet (msg : String) : LocalnetResult :=
  ⟨false, msg, false, 0, false, 0, false, false, false, false, false, false,
   false, false, false, false, false, 0, false, false⟩

/-- Sorts an array of `ValidatorKeySet`s to match the canonical order of `committee.keys`. -/
private def alignKeySets (committee : Committee) (raw : Array ValidatorKeySet) : Array ValidatorKeySet := Id.run do
  let mut out : Array ValidatorKeySet := Array.emptyWithCapacity committee.keys.size
  for pk in committee.keys do
    for ks in raw do
      if ks.authorityName == pk then
        out := out.push ks
  return out

/-- End-to-end 4-validator Sui localnet simulation in pure Lean 4:
1. Derives 4 validator keysets (BLS12-381 + Ed25519) & verifies all 4 Proofs of Possession.
2. Forms a 10,000-stake committee (4 × 2500) & prepares `Sui.PreparedCommittee`.
3. Runs 3-of-4 Feldman VSS DKG with X25519 + HKDF-SHA256 + ChaCha20-Poly1305 encrypted shares
   and executes Randomness Beacon round 1 (checking 3-of-4 subset agreement).
4. Submits a valid Ed25519 user-signed tx, verifies idempotent re-sign, verifies 4/4 double-spend
   object-lock equivocation rejection, and aggregates a `TxCertificate` (rejecting duplicate votes).
5. Builds & BLS-certifies Checkpoints 0, 1 (with user-signed tx), and 2 (EndOfEpoch) and verifies
   all 3 directly with `Sui.verifyCheckpointBls` + `Sui.UserSig.verifyCheckpoint`.
6. Aggregates JWK observations to quorum and emits `AuthenticatorStateUpdate`.
7. Extracts epoch 1 committee via `Sui.Committee.ofSummary`, reconfigures all 4 validators to
   epoch 1 (verifying stale lock cleanup), and builds & verifies Checkpoint 3 in epoch 1! -/
def runLocalnetDemo (masterSeed : ByteArray) : LocalnetResult := Id.run do
  -- 1. Derive 4 validator keysets and verify every PoP
  let mut rawKeys : Array ValidatorKeySet := Array.emptyWithCapacity 4
  let mut pkBytes : Array ByteArray := Array.emptyWithCapacity 4
  let mut stakes : Array UInt64 := #[2500, 2500, 2500, 2500]
  let mut popAllValid := true
  for i in [0:4] do
    let ks := ValidatorKeySet.derive masterSeed i.toUInt32
    if !(verifyPoP ks.authorityName ks.suiAddress ks.pop) then
      popAllValid := false
    rawKeys := rawKeys.push ks
    pkBytes := pkBytes.push ks.authorityName
  if !popAllValid then
    return failLocalnet "PoP verification failed"

  -- 2. Build epoch 0 committee (sorted canonically by BLS pubkey) and prepare BLS verifier
  let nc0 := Committee.new 0 pkBytes stakes
  if nc0.err != 0 then
    return failLocalnet "Committee.new epoch 0 failed"
  let comm0 := nc0.committee
  let mut prep0 : Sui.PreparedCommittee := Inhabited.default
  match Sui.prepare comm0 with
  | none => return failLocalnet "Sui.prepare epoch 0 failed"
  | some p => prep0 := p

  let keySets := alignKeySets comm0 rawKeys
  if keySets.size != 4 then
    return failLocalnet "alignKeySets failed"

  let mut nodes : Array ValidatorNode := Array.emptyWithCapacity 4
  let mut encPks : Array ByteArray := Array.emptyWithCapacity 4
  for i in [0:4] do
    let nd := ValidatorNode.init keySets[i]! comm0 1000
    nodes := nodes.push nd
    encPks := encPks.push nd.encPk

  -- 3. Threshold Randomness DKG (n = 4, t = 3) + Randomness Beacon round 1
  let threshold : Nat := 3
  let mut deals : Array DkgDeal := Array.emptyWithCapacity 4
  for i in [0:4] do
    let dSeed := Blake2b.hash256 (Fast.push32 (masterSeed ++ "dkg".toUTF8) i.toUInt64)
    match createDeal 0 i threshold dSeed encPks with
    | none => return failLocalnet "createDeal failed"
    | some d => deals := deals.push d

  let mut dkgOutputs : Array DkgOutput := Array.emptyWithCapacity 4
  for i in [0:4] do
    let mut st := DkgState.init 0 i 4 threshold nodes[i]!.encSk encPks
    for d in deals do
      st := st.processDeal d
    match st.finalize with
    | none => return failLocalnet "DkgState.finalize failed"
    | some out =>
      dkgOutputs := dkgOutputs.push out
      match nodes[i]!.installDkgOutput out with
      | none => return failLocalnet "installDkgOutput failed"
      | some nd' => nodes := nodes.set! i nd'

  let beaconPk0 := dkgOutputs[0]!.beaconPubkey
  let mut dkgPubkeysMatch := true
  for i in [1:4] do
    if dkgOutputs[i]!.beaconPubkey != beaconPk0 then
      dkgPubkeysMatch := false
  if !dkgPubkeysMatch then
    return failLocalnet "DKG beacon pubkeys diverged"

  -- Partial randomness signatures on (epoch = 0, round = 1)
  let mut partials : Array PartialSig := Array.emptyWithCapacity 4
  for i in [0:4] do
    match nodes[i]!.signRandomnessPartial 1 with
    | none => return failLocalnet "signRandomnessPartial failed"
    | some ps => partials := partials.push ps

  let mut rrA := RandomnessRound.init 0 1 threshold dkgOutputs[0]!.vssCommitments
  rrA := rrA.addPartial partials[0]!
  rrA := rrA.addPartial partials[1]!
  rrA := rrA.addPartial partials[2]!
  let mut beaconA : RandomnessBeacon := Inhabited.default
  match rrA.combine with
  | none => return failLocalnet "RandomnessRound.combine subset A failed"
  | some b => beaconA := b

  let mut rrB := RandomnessRound.init 0 1 threshold dkgOutputs[0]!.vssCommitments
  rrB := rrB.addPartial partials[1]!
  rrB := rrB.addPartial partials[2]!
  rrB := rrB.addPartial partials[3]!
  let mut beaconB : RandomnessBeacon := Inhabited.default
  match rrB.combine with
  | none => return failLocalnet "RandomnessRound.combine subset B failed"
  | some b => beaconB := b
  let beaconSubsetsAgree := beaconA.signature == beaconB.signature && beaconA.output == beaconB.output
  if !beaconSubsetsAgree || beaconA.output.size != 32 then
    return failLocalnet "Beacon subset agreement failed"

  -- 4. User-signed transaction intake, idempotent re-sign, double-spend rejection & TxCertificate
  let userKp := Ed25519KeyPair.fromSeed (Blake2b.hash256 (masterSeed ++ "user0".toUTF8))
  let userAddr := suiAddressOfEd25519 userKp.pubkey
  let objIdA := Blake2b.hash256 (masterSeed ++ "objA".toUTF8)
  let objDigA := Blake2b.hash256 (masterSeed ++ "objDigA".toUTF8)
  let lockKeyA : ObjectLockKey := ⟨objIdA, 1⟩

  let tx1Bcs := buildSimpleTransferTxBcs userAddr #[(objIdA, 1, objDigA)] 1000 1000000 "pay-alice".toUTF8
  let tx1Sig := signUserTxEd25519 userKp tx1Bcs
  let sub1 : TxSubmission := ⟨0, tx1Bcs, #[tx1Sig], 1000, #[lockKeyA]⟩

  let tx2Bcs := buildSimpleTransferTxBcs userAddr #[(objIdA, 1, objDigA)] 1000 1000000 "double-spend-bob".toUTF8
  let tx2Sig := signUserTxEd25519 userKp tx2Bcs
  let sub2 : TxSubmission := ⟨0, tx2Bcs, #[tx2Sig], 1000, #[lockKeyA]⟩

  let mut txVotes : Array TxVote := Array.emptyWithCapacity 4
  let mut tx1Idempotent := true
  let mut doubleSpendRejectedAll4 := true
  for i in [0:4] do
    let (res1, nd1) := nodes[i]!.handleTxSubmission sub1
    match res1 with
    | .voted v _ isIdem =>
      if isIdem then tx1Idempotent := false
      txVotes := txVotes.push v
      nodes := nodes.set! i nd1
    | .rejected _ _ => return failLocalnet "Valid tx1 rejected"
    -- Idempotent re-submission of tx1 must return same signature with idempotent = true
    let (resRe, ndRe) := nodes[i]!.handleTxSubmission sub1
    match resRe with
    | .voted v2 _ isIdem2 =>
      if !isIdem2 || v2.signature != txVotes[i]!.signature then
        tx1Idempotent := false
      nodes := nodes.set! i ndRe
    | .rejected _ _ => tx1Idempotent := false
    -- Conflicting double-spend tx2 on same (objIdA, 1) must be strictly rejected
    let (res2, nd2) := nodes[i]!.handleTxSubmission sub2
    match res2 with
    | .rejected (.lockConflict _ _ _) _ => nodes := nodes.set! i nd2
    | _ => doubleSpendRejectedAll4 := false

  -- Aggregate 3 votes (7500 >= 6667) and verify duplicate rejection
  let mut certAgg := TxCertAggregator.init comm0 (txDataDigest tx1Bcs)
  let (st0, certAgg1) := certAgg.addVote txVotes[0]! true tx1Bcs
  let (stDup, certAggDup) := certAgg1.addVote txVotes[0]! true tx1Bcs
  let dupVoteRejected := match stDup with | .duplicateSigner => true | _ => false
  let (_, certAgg2) := certAggDup.addVote txVotes[1]! true tx1Bcs
  let (stCert, certAgg3) := certAgg2.addVote txVotes[2]! true tx1Bcs
  let _ := st0
  let mut tx1Cert : TxCertificate := Inhabited.default
  match certAgg3.toCertificate with
  | none => return failLocalnet "TxCertAggregator.toCertificate failed"
  | some c => tx1Cert := c
  let tx1Certified := (match stCert with | .certified => true | _ => false) &&
                      verifyTxCertificate comm0 tx1Bcs tx1Cert

  -- 5. Checkpoint 0 (genesis, 0 txs) -> BLS certify -> verify with Sui.verifyCheckpointBls
  let mut cp0Votes : Array CheckpointVote := Array.emptyWithCapacity 4
  let mut built0 : BuiltCheckpoint := Inhabited.default
  for i in [0:4] do
    match nodes[i]!.buildAndSignCheckpoint 1700000000000 none with
    | none => return failLocalnet "buildAndSignCheckpoint cp0 failed"
    | some (b, v, nd') =>
      built0 := b
      cp0Votes := cp0Votes.push v
      nodes := nodes.set! i nd'
  let mut cp0 : CertifiedCheckpoint := Inhabited.default
  match certifyCheckpoint comm0 built0 cp0Votes with
  | none => return failLocalnet "certifyCheckpoint cp0 failed"
  | some c => cp0 := c
  let cp0Verified := (Sui.verifyCheckpointBls prep0 cp0.blob none).isOk
  for i in [0:4] do
    nodes := nodes.set! i (nodes[i]!.recordCertifiedCheckpoint cp0)

  -- 6. Execute certified tx1 on all 4 nodes -> Checkpoint 1 -> verify BLS + UserSig
  let gas1 : GasCostSummary := ⟨1000, 500, 100, 10⟩
  for i in [0:4] do
    match nodes[i]!.executeCertifiedTx tx1Cert sub1 gas1 2 with
    | none => return failLocalnet "executeCertifiedTx failed"
    | some (_, nd') => nodes := nodes.set! i nd'

  let mut cp1Votes : Array CheckpointVote := Array.emptyWithCapacity 4
  let mut built1 : BuiltCheckpoint := Inhabited.default
  for i in [0:4] do
    match nodes[i]!.buildAndSignCheckpoint 1700000001000 none with
    | none => return failLocalnet "buildAndSignCheckpoint cp1 failed"
    | some (b, v, nd') =>
      built1 := b
      cp1Votes := cp1Votes.push v
      nodes := nodes.set! i nd'
  let mut cp1 : CertifiedCheckpoint := Inhabited.default
  match certifyCheckpoint comm0 built1 cp1Votes with
  | none => return failLocalnet "certifyCheckpoint cp1 failed"
  | some c => cp1 := c
  let cp1Verified := (Sui.verifyCheckpointBls prep0 cp1.blob (some cp0.toPrev)).isOk
  let cp1Idx := Sui.index cp1.blob
  let cp1UserSigRes := Sui.UserSig.verifyCheckpoint (defaultSigEnv 0) cp1.blob cp1Idx.idx
  let cp1UserSigVerified := cp1Idx.err == 0 && cp1UserSigRes.1 == Sui.UserSig.valid && cp1UserSigRes.2 == 1

  -- 7. JWK observation quorum (3 of 4 validators)
  let jwkId : JwkId := ⟨"https://accounts.google.com", "kid-2026-a"⟩
  let jwkRec : JwkRecord := ⟨"RSA", "AQAB", "modulus-sample-base64url", "RS256"⟩
  let (_, _, n0a) := nodes[0]!.observeJwk 0 jwkId jwkRec 10
  let (_, _, n0b) := n0a.observeJwk 1 jwkId jwkRec 10
  let (jwkOut, jwkUpd, n0c) := n0b.observeJwk 2 jwkId jwkRec 10
  nodes := nodes.set! 0 n0c
  let jwkQuorumReached := match jwkOut, jwkUpd with
    | .becameActive, some u => u.newActiveJwks.size == 1 && u.epoch == 0
    | _, _ => false

  -- 8. End-of-Epoch Checkpoint 2 (advancing to epoch 1 committee) -> verify via Sui.verifyCheckpointBls
  let comm1Desired : Committee := ⟨1, comm0.keys, comm0.stakes⟩
  let rootStateDig := Blake2b.hash256 (masterSeed ++ "epoch0-root".toUTF8)
  let eoeInfo : EndOfEpochInfo := ⟨comm1Desired, 70, rootStateDig⟩
  let mut cp2Votes : Array CheckpointVote := Array.emptyWithCapacity 4
  let mut built2 : BuiltCheckpoint := Inhabited.default
  for i in [0:4] do
    match nodes[i]!.buildAndSignCheckpoint 1700000002000 (some eoeInfo) with
    | none => return failLocalnet "buildAndSignCheckpoint cp2 EoE failed"
    | some (b, v, nd') =>
      built2 := b
      cp2Votes := cp2Votes.push v
      nodes := nodes.set! i nd'
  let mut cp2 : CertifiedCheckpoint := Inhabited.default
  match certifyCheckpoint comm0 built2 cp2Votes with
  | none => return failLocalnet "certifyCheckpoint cp2 EoE failed"
  | some c => cp2 := c
  let cp2EoeVerified := (Sui.verifyCheckpointBls prep0 cp2.blob (some cp1.toPrev)).isOk

  -- 9. Extract epoch 1 committee directly from cp2's BCS summary using Sui.Committee.ofSummary!
  let cp2Idx := Sui.index cp2.blob
  if cp2Idx.err != 0 then
    return failLocalnet "Sui.index cp2 failed"
  let cp2Summary := Sui.Summary.parse cp2.blob cp2Idx.idx.summary
  let nc1 := Committee.ofSummary cp2.blob cp2Summary
  let epoch1CommitteeExtracted := cp2Summary.ok && cp2Summary.endOfEpoch && nc1.err == 0 && nc1.committee.epoch == 1
  if !epoch1CommitteeExtracted then
    return failLocalnet "Committee.ofSummary epoch 1 failed"
  let comm1 := nc1.committee
  let mut prep1 : Sui.PreparedCommittee := Inhabited.default
  match Sui.prepare comm1 with
  | none => return failLocalnet "Sui.prepare epoch 1 failed"
  | some p => prep1 := p

  -- 10. Atomic epoch reconfiguration across all 4 validators (epoch -> 1, old locks cleared!)
  let mut reconfiguredLocksCleared := true
  for i in [0:4] do
    match nodes[i]!.reconfigure comm1 1000 with
    | none => return failLocalnet "ValidatorNode.reconfigure failed"
    | some nd' =>
      if nd'.gate.locks.entries.size != 0 || nd'.epoch != 1 then
        reconfiguredLocksCleared := false
      nodes := nodes.set! i nd'

  -- 11. Checkpoint 3 in Epoch 1 -> BLS certify under epoch 1 committee -> verify against cp2!
  let mut cp3Votes : Array CheckpointVote := Array.emptyWithCapacity 4
  let mut built3 : BuiltCheckpoint := Inhabited.default
  for i in [0:4] do
    match nodes[i]!.buildAndSignCheckpoint 1700000003000 none with
    | none => return failLocalnet "buildAndSignCheckpoint cp3 epoch 1 failed"
    | some (b, v, nd') =>
      built3 := b
      cp3Votes := cp3Votes.push v
      nodes := nodes.set! i nd'
  let mut cp3 : CertifiedCheckpoint := Inhabited.default
  match certifyCheckpoint comm1 built3 cp3Votes with
  | none => return failLocalnet "certifyCheckpoint cp3 epoch 1 failed"
  | some c => cp3 := c
  let cp3Epoch1Verified := (Sui.verifyCheckpointBls prep1 cp3.blob (some cp2.toPrev)).isOk

  let allOk := popAllValid && dkgPubkeysMatch && beaconSubsetsAgree && tx1Certified &&
               tx1Idempotent && doubleSpendRejectedAll4 && dupVoteRejected && jwkQuorumReached &&
               cp0Verified && cp1Verified && cp1UserSigVerified && cp2EoeVerified &&
               epoch1CommitteeExtracted && reconfiguredLocksCleared && cp3Epoch1Verified
  return ⟨allOk, if allOk then "" else "one or more localnet checks failed",
          popAllValid, threshold, dkgPubkeysMatch, beaconA.output.size, beaconSubsetsAgree,
          tx1Certified, tx1Idempotent, doubleSpendRejectedAll4, dupVoteRejected, jwkQuorumReached,
          cp0Verified, cp1Verified, cp1UserSigVerified, cp2EoeVerified,
          epoch1CommitteeExtracted, nodes[0]!.epoch, reconfiguredLocksCleared, cp3Epoch1Verified⟩

end ValidatorNode
end Sui
