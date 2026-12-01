import Crypto.Bls12381
import Crypto.Ed25519
import Crypto.Blake2b
import Crypto.Mont
import Fast

/-!
# Sui Validator Key Management, BLS12-381 Fr Arithmetic & Intent-Scoped Signing

Implements the validator signing core matching `zui/src/validator/signer.zig` and
`zui/src/validator/keys/material.zig`:

* **BLS12-381 scalar field `Fr`** modulo `r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`,
  built on `Crypto.Mont` (8 × 32-bit limbs, dual-compatible with `leanc`'s 64-bit `Nat` and official Lean).
* **Sui `Intent` & `IntentScope`** (all 11 canonical scopes `0..10`), 3-byte prefix `scope || version || appId`,
  and epoch-bound authority signing messages `intent || bcsPayload || u64le(epoch)`.
* **Deterministic min-sig BLS12-381** key derivation, G1 signing (`blsSignG1`), G2 verification (`blsVerifyG1`),
  signature & public-key aggregation (`blsAggregateSigs`, `blsAggregatePubkeys`), and Sui
  **Proof of Possession (`PoP`)** generation & verification preventing rogue-key attacks.
* **Ed25519** network / worker / account keypairs, deterministic `ValidatorKeySet.derive`,
  and anti-equivocation `SigningWatermarks` for consensus blocks and checkpoints.
-/

namespace Sui
namespace ValidatorKeys

-- ------------------------------------------------------------------ BLS12-381 scalar field Fr

/-- Prime order `r` of BLS12-381 G1/G2 subgroups as 8 × 32-bit limbs, least-significant first:
`r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`. -/
def blsR : Mont.Num :=
  #[0x00000001, 0xFFFFFFFF, 0xFFFE5BFE, 0x53BDA402,
    0x09A1D805, 0x3339D808, 0x299D7D48, 0x73EDA753]

/-- Montgomery field context for BLS12-381 `Fr`. -/
def frField : Mont.Field := Mont.Field.make blsR

/-- An element of the BLS12-381 scalar field `Fr` in canonical plain representation (`0 ≤ val < r`). -/
structure Fr where
  limbs : Mont.Num
  deriving Inhabited

def Fr.zero : Fr := ⟨Mont.zero⟩
def Fr.one : Fr := ⟨#[1, 0, 0, 0, 0, 0, 0, 0]⟩

def Fr.ofU64 (x : UInt64) : Fr :=
  ⟨#[x &&& 0xFFFFFFFF, x >>> 32, 0, 0, 0, 0, 0, 0]⟩

def Fr.isZero (a : Fr) : Bool := Mont.isZero a.limbs
def Fr.eq (a b : Fr) : Bool := Mont.same a.limbs b.limbs

def Fr.add (a b : Fr) : Fr := ⟨Mont.addMod blsR a.limbs b.limbs⟩
def Fr.sub (a b : Fr) : Fr := ⟨Mont.subMod blsR a.limbs b.limbs⟩
def Fr.neg (a : Fr) : Fr := ⟨Mont.subMod blsR Mont.zero a.limbs⟩

/-- Multiplication in `Fr`: `enter a` multiplies by `R mod r`, then `Mont.mul` computes
`(a·R) · b · R⁻¹ = a·b mod r` directly in plain canonical form. -/
def Fr.mul (a b : Fr) : Fr :=
  ⟨Mont.mul frField (frField.enter a.limbs) b.limbs⟩

/-- Multiplicative inverse in `Fr`, or `none` for zero. -/
def Fr.inv (a : Fr) : Option Fr :=
  if Mont.isZero a.limbs then none
  else some ⟨frField.leave (Mont.inv frField (frField.enter a.limbs))⟩

/-- Decodes 32 big-endian bytes as a canonical scalar `< r`. -/
def Fr.fromBytesBE (b : ByteArray) : Option Fr :=
  if b.size != 32 then none
  else
    let n := Mont.ofBytes b 0 true
    if Mont.atLeast n blsR then none else some ⟨n⟩

/-- Encodes a canonical scalar as 32 big-endian bytes. -/
def Fr.toBytesBE (a : Fr) : ByteArray :=
  Mont.toBytes a.limbs true

/-- Converts a canonical scalar into 4 × 64-bit little-endian words for `Bls.G1.scale` / `Bls.G2.scale`. -/
def Fr.toWords4 (a : Fr) : Array UInt64 :=
  #[a.limbs[0]! ||| (a.limbs[1]! <<< 32),
    a.limbs[2]! ||| (a.limbs[3]! <<< 32),
    a.limbs[4]! ||| (a.limbs[5]! <<< 32),
    a.limbs[6]! ||| (a.limbs[7]! <<< 32)]

/-- Deterministically derives a non-zero canonical `Fr` scalar (`1 ≤ s < r`) from arbitrary seed bytes. -/
def Fr.fromSeed (seed : ByteArray) : Fr := Id.run do
  for ctr in [0:256] do
    let raw := if ctr == 0 then Blake2b.hash256 seed
               else Blake2b.hash256 (Fast.push32 seed ctr.toUInt64)
    let masked := raw.set! 0 (raw[0]! &&& 0x3F)
    let n := Mont.ofBytes masked 0 true
    if !(Mont.isZero n) && !(Mont.atLeast n blsR) then
      return ⟨n⟩
  return Fr.one

-- ------------------------------------------------------------------ Sui Intents

/-- Canonical Sui `IntentScope` variants (matching `shared_crypto::intent::IntentScope`). -/
inductive IntentScope where
  | transactionData
  | transactionEffects
  | checkpointSummary
  | personalMessage
  | senderSignedTransaction
  | proofOfPossession
  | headerDigest
  | bridgeEventUnused
  | consensusBlock
  | discoveryPeers
  | randomnessDkg
  deriving Inhabited

/-- Exact BCS discriminant byte of each `IntentScope`. -/
def IntentScope.toByte (s : IntentScope) : UInt8 :=
  match s with
  | .transactionData => 0
  | .transactionEffects => 1
  | .checkpointSummary => 2
  | .personalMessage => 3
  | .senderSignedTransaction => 4
  | .proofOfPossession => 5
  | .headerDigest => 6
  | .bridgeEventUnused => 7
  | .consensusBlock => 8
  | .discoveryPeers => 9
  | .randomnessDkg => 10

def IntentScope.eq (a b : IntentScope) : Bool := a.toByte == b.toByte

/-- Sui `Intent { scope, version, appId }`. -/
structure Intent where
  scope : IntentScope
  version : UInt8
  appId : UInt8
  deriving Inhabited

/-- `Intent::sui_app(scope)` (`IntentVersion::V0 = 0`, `AppId::Sui = 0`). -/
def Intent.suiApp (scope : IntentScope) : Intent := ⟨scope, 0, 0⟩

/-- Exact 3-byte BCS serialization of an `Intent`. -/
def Intent.toBytes (i : Intent) : ByteArray :=
  ((ByteArray.emptyWithCapacity 3 |>.push i.scope.toByte).push i.version).push i.appId

/-- `BCS(IntentMessage { intent, value })` = `intent.toBytes ++ bcsPayload`. -/
def intentMessage (intent : Intent) (bcsPayload : ByteArray) : ByteArray :=
  intent.toBytes ++ bcsPayload

/-- Exact bytes an authority BLS-signs in Sui (`AuthoritySignInfo::new_secure`):
`intent(scope, 0, 0) ++ bcsPayload ++ epoch (u64 LE)`. -/
def authoritySigningMessage (scope : IntentScope) (bcsPayload : ByteArray) (epoch : UInt64) : ByteArray :=
  Fast.push64 (intentMessage (Intent.suiApp scope) bcsPayload) epoch

-- ------------------------------------------------------------------ BLS12-381 min-sig operations

/-- Authority public key bytes (96-byte compressed BLS12-381 G2 point). -/
abbrev AuthorityName := ByteArray

/-- Derives the affine G2 public key `[sk] G₂` for secret scalar `sk`. -/
def blsPublicKeyG2 (sk : Fr) : Bls.G2A :=
  Bls.G2.toAffine (Bls.G2.scale (Bls.G2.ofAffine Bls.G2A.generator) sk.toWords4)

/-- Derives the 96-byte compressed G2 public key for secret scalar `sk`. -/
def blsPublicKeyBytes (sk : Fr) : AuthorityName :=
  Bls.g2Compress (blsPublicKeyG2 sk)

/-- Computes the affine G1 signature `[sk] H(msg)` under Sui's min-sig DST. -/
def blsSignG1Point (sk : Fr) (msg : ByteArray) : Bls.G1A :=
  Bls.G1.toAffine (Bls.G1.scale (Bls.hashToG1 msg Bls.minSigDst) sk.toWords4)

/-- Computes the 48-byte compressed G1 signature on `msg` using secret scalar `sk`. -/
def blsSignG1 (sk : Fr) (msg : ByteArray) : ByteArray :=
  Bls.g1Compress (blsSignG1Point sk msg)

/-- Verifies a 48-byte min-sig BLS12-381 signature `sig` on `msg` under 96-byte key `pk`. -/
def blsVerifyG1 (pk msg sig : ByteArray) : Bool :=
  Bls.verify pk msg sig

/-- Aggregates one or more 48-byte G1 signatures into a single 48-byte compressed G1 signature. -/
def blsAggregateSigs (sigs : Array ByteArray) : Option ByteArray := Id.run do
  if sigs.size == 0 then
    return none
  let mut acc := Bls.G1.infinity
  for s in sigs do
    if s.size != 48 then
      return none
    match Bls.signatureOfBytes s with
    | none => return none
    | some p => acc := Bls.G1.addAffine acc p
  return some (Bls.g1Compress (Bls.G1.toAffine acc))

/-- Aggregates one or more 96-byte G2 public keys into a single 96-byte compressed G2 key.
Returns `none` if empty, any key fails to decode, or the sum is infinity. -/
def blsAggregatePubkeys (pks : Array ByteArray) : Option ByteArray := Id.run do
  if pks.size == 0 then
    return none
  let mut pts : Array Bls.G2A := Array.emptyWithCapacity pks.size
  for k in pks do
    if k.size != 96 then
      return none
    match Bls.publicKeyOfBytes k with
    | none => return none
    | some p => pts := pts.push p
  let agg := Bls.aggregateKeys pts
  if Bls.G2A.isInf agg then return none
  return some (Bls.g2Compress agg)

/-- Verifies an aggregate signature on a single message under a set of 96-byte public keys. -/
def blsVerifyAggregate (pks : Array ByteArray) (msg sig : ByteArray) : Bool :=
  Bls.verifyAggregate pks msg sig

-- ------------------------------------------------------------------ Proof of Possession (PoP)

/-- Encodes a `Nat` as canonical ULEB128 appended to `out`. -/
def pushUleb (out : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut b := out
  let mut v := n
  while v >= 0x80 do
    b := b.push ((v % 128) + 128).toUInt8
    v := v / 128
  return b.push v.toUInt8

/-- Exact Sui Proof-of-Possession signing message (`sui-types::crypto::generate_proof_of_possession`):
`Intent(ProofOfPossession, 0, 0) ++ BCS(Vec<u8>(protocolPubkey ++ suiAddress)) ++ epoch(0u64 LE)`. -/
def popMessage (protocolPubkey : AuthorityName) (suiAddress : ByteArray) : ByteArray :=
  let payload := pushUleb ByteArray.empty (protocolPubkey.size + suiAddress.size) ++ protocolPubkey ++ suiAddress
  authoritySigningMessage .proofOfPossession payload 0

/-- Generates the 48-byte BLS Proof of Possession binding `sk` to `suiAddress`. -/
def generatePoP (sk : Fr) (suiAddress : ByteArray) : ByteArray :=
  blsSignG1 sk (popMessage (blsPublicKeyBytes sk) suiAddress)

/-- Verifies a BLS Proof of Possession: enforces exact lengths, valid G2 subgroup membership
(`Bls.publicKeyValid`, defeating rogue-key attacks), and BLS signature verification. -/
def verifyPoP (protocolPubkey : AuthorityName) (suiAddress : ByteArray) (popSig : ByteArray) : Bool :=
  if protocolPubkey.size != 96 || suiAddress.size != 32 || popSig.size != 48 then false
  else
    match Bls.publicKeyOfBytes protocolPubkey with
    | none => false
    | some pk =>
      if !(Bls.publicKeyValid pk) then false
      else Bls.verify protocolPubkey (popMessage protocolPubkey suiAddress) popSig

-- ------------------------------------------------------------------ Ed25519 & ValidatorKeySet

/-- An Ed25519 keypair: 32-byte seed and 32-byte public key. -/
structure Ed25519KeyPair where
  seed : ByteArray
  pubkey : ByteArray
  deriving Inhabited

def Ed25519KeyPair.fromSeed (seed : ByteArray) : Ed25519KeyPair :=
  ⟨seed, Ed25519.publicKey seed⟩

def Ed25519KeyPair.sign (kp : Ed25519KeyPair) (msg : ByteArray) : ByteArray :=
  Ed25519.sign kp.seed kp.pubkey msg

def Ed25519KeyPair.verify (pk sig msg : ByteArray) : Bool :=
  Ed25519.verify pk sig msg

/-- Sui account address derived from an Ed25519 public key: `Blake2b256(0x00 || pk)`. -/
def suiAddressOfEd25519 (pk : ByteArray) : ByteArray :=
  Blake2b.hash256 ((ByteArray.emptyWithCapacity 33 |>.push 0) ++ pk)

/-- Complete validator key material (matching `zui/src/validator/keys/material.zig`). -/
structure ValidatorKeySet where
  /-- BLS12-381 authority (protocol) secret scalar. -/
  protocolSk : Fr
  /-- 96-byte compressed BLS12-381 G2 public key (`AuthorityName`). -/
  authorityName : AuthorityName
  /-- Ed25519 network keypair (TLS / P2P identity). -/
  networkKey : Ed25519KeyPair
  /-- Ed25519 worker / consensus protocol keypair (signs consensus blocks). -/
  workerKey : Ed25519KeyPair
  /-- Ed25519 validator account keypair. -/
  accountKey : Ed25519KeyPair
  /-- 32-byte validator Sui address (`suiAddressOfEd25519 accountKey.pubkey`). -/
  suiAddress : ByteArray
  /-- 48-byte Proof of Possession binding `authorityName` to `suiAddress`. -/
  pop : ByteArray
  deriving Inhabited

private def deriveRoleSeed (masterSeed : ByteArray) (index : UInt32) (role : String) : ByteArray :=
  let m := "zui-localnet-key-v1".toUTF8 ++ masterSeed
  Blake2b.hash256 (Fast.push32 m index.toUInt64 ++ role.toUTF8)

/-- Deterministically derives a complete `ValidatorKeySet` for validator `index` from `masterSeed`. -/
def ValidatorKeySet.derive (masterSeed : ByteArray) (index : UInt32) : ValidatorKeySet :=
  let authSeed := deriveRoleSeed masterSeed index "authority"
  let protocolSk := Fr.fromSeed authSeed
  let authorityName := blsPublicKeyBytes protocolSk
  let networkKey := Ed25519KeyPair.fromSeed (deriveRoleSeed masterSeed index "network")
  let workerKey := Ed25519KeyPair.fromSeed (deriveRoleSeed masterSeed index "worker")
  let accountKey := Ed25519KeyPair.fromSeed (deriveRoleSeed masterSeed index "account")
  let suiAddress := suiAddressOfEd25519 accountKey.pubkey
  let pop := generatePoP protocolSk suiAddress
  ⟨protocolSk, authorityName, networkKey, workerKey, accountKey, suiAddress, pop⟩

/-- BLS-signs a BCS-encoded `CheckpointSummary` for `epoch` using `IntentScope.checkpointSummary`. -/
def ValidatorKeySet.signCheckpoint (ks : ValidatorKeySet) (summaryBcs : ByteArray) (epoch : UInt64) : ByteArray :=
  blsSignG1 ks.protocolSk (authoritySigningMessage .checkpointSummary summaryBcs epoch)

/-- BLS-signs BCS-encoded `TransactionEffects` for `epoch` using `IntentScope.transactionEffects`. -/
def ValidatorKeySet.signEffects (ks : ValidatorKeySet) (effectsBcs : ByteArray) (epoch : UInt64) : ByteArray :=
  blsSignG1 ks.protocolSk (authoritySigningMessage .transactionEffects effectsBcs epoch)

/-- BLS-signs BCS-encoded `TransactionData` for `epoch` using `IntentScope.transactionData`. -/
def ValidatorKeySet.signTransaction (ks : ValidatorKeySet) (txDataBcs : ByteArray) (epoch : UInt64) : ByteArray :=
  blsSignG1 ks.protocolSk (authoritySigningMessage .transactionData txDataBcs epoch)

/-- Ed25519-signs a consensus block payload using the worker key and `IntentScope.consensusBlock`. -/
def ValidatorKeySet.signConsensusBlock (ks : ValidatorKeySet) (blockBcs : ByteArray) : ByteArray :=
  let msg := intentMessage (Intent.suiApp .consensusBlock) blockBcs
  ks.workerKey.sign (Blake2b.hash256 msg)

/-- Verifies an Ed25519 consensus block signature under `workerPk`. -/
def verifyConsensusBlock (workerPk blockBcs sig : ByteArray) : Bool :=
  let msg := intentMessage (Intent.suiApp .consensusBlock) blockBcs
  Ed25519.verify workerPk sig (Blake2b.hash256 msg)

/-- Verifies an authority Ed25519 discovery/network signature under `networkPk`. -/
def ValidatorKeySet.signDiscovery (ks : ValidatorKeySet) (peerPayload : ByteArray) : ByteArray :=
  let msg := intentMessage (Intent.suiApp .discoveryPeers) peerPayload
  ks.networkKey.sign (Blake2b.hash256 msg)

def verifyDiscovery (networkPk peerPayload sig : ByteArray) : Bool :=
  let msg := intentMessage (Intent.suiApp .discoveryPeers) peerPayload
  Ed25519.verify networkPk sig (Blake2b.hash256 msg)

-- ------------------------------------------------------------------ Anti-equivocation watermarks

/-- Last consensus block signed by a validator (matching `zui/src/validator/signer.zig`). -/
structure BlockWatermark where
  epoch : UInt64
  round : UInt32
  deriving Inhabited

/-- Last checkpoint summary signed by a validator. -/
structure CheckpointWatermark where
  epoch : UInt64
  sequenceNumber : UInt64
  summaryDigest : ByteArray
  deriving Inhabited

/-- High-water marks preventing a validator from double-signing a consensus round or
signing two different summaries for the same checkpoint sequence number. -/
structure SigningWatermarks where
  lastBlock : Option BlockWatermark
  lastCheckpoint : Option CheckpointWatermark
  deriving Inhabited

def SigningWatermarks.empty : SigningWatermarks := ⟨none, none⟩

/-- Block signing rule: `(epoch, round)` must be strictly greater than the last signed slot. -/
def SigningWatermarks.allowBlock (w : SigningWatermarks) (epoch : UInt64) (round : UInt32) : Bool :=
  match w.lastBlock with
  | none => true
  | some last =>
    if epoch != last.epoch then epoch > last.epoch
    else round > last.round

def SigningWatermarks.recordBlock (w : SigningWatermarks) (epoch : UInt64) (round : UInt32) : SigningWatermarks :=
  { w with lastBlock := some ⟨epoch, round⟩ }

/-- Checkpoint signing rule: `(epoch, seq)` must advance, or re-sign the exact same summary digest. -/
def SigningWatermarks.allowCheckpoint (w : SigningWatermarks) (epoch seq : UInt64) (digest : ByteArray) : Bool :=
  match w.lastCheckpoint with
  | none => true
  | some last =>
    if epoch != last.epoch then epoch > last.epoch
    else if seq != last.sequenceNumber then seq > last.sequenceNumber
    else digest == last.summaryDigest

def SigningWatermarks.recordCheckpoint (w : SigningWatermarks) (epoch seq : UInt64) (digest : ByteArray) : SigningWatermarks :=
  { w with lastCheckpoint := some ⟨epoch, seq, digest⟩ }

end ValidatorKeys
end Sui
