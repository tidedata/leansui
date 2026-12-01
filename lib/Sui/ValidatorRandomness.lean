import Sui.ValidatorKeys
import Crypto.X25519
import Crypto.Hmac
import Crypto.ChaChaPoly
import Crypto.Blake2b
import Crypto.Bls12381
import Fast

/-!
# Threshold Randomness DKG & Randomness Beacon

Implements Sui validator threshold randomness in pure Lean 4 (matching `zui/src/validator/randomness/`):

* **ECIES share encryption** using X25519 Diffie-Hellman (`Crypto.X25519`) + HKDF-SHA256
  (`Crypto.Hmac`) + ChaCha20-Poly1305 AEAD (`Crypto.ChaChaPoly`) with domain-separated AAD
  binding `(epoch, dealerIndex, recipientIndex, ephemeralPub, recipientPub)`.
* **Feldman Verifiable Secret Sharing (VSS) over BLS12-381 `Fr` & `G2`**:
  degree-`(t-1)` dealer polynomials, G2 polynomial commitments, encrypted share distribution,
  VSS share verification, complaint handling / dealer disqualification, and threshold aggregation
  into `DkgOutput` (beacon public key + party's aggregate secret share).
* **Threshold Randomness Beacon (`RandomnessRound`, `PartialSig`, `RandomnessBeacon`)**:
  partial BLS signatures on `(epoch, round)`, partial verification against the VSS commitment
  polynomial, Lagrange interpolation at `0` over `Fr`, threshold signature verification under
  the beacon public key, and 32-byte randomness output `BLAKE2b-256(sig)`.
-/

namespace Sui
namespace ValidatorRandomness

open Sui.ValidatorKeys

-- ------------------------------------------------------------------ ECIES (X25519 + HKDF-SHA256 + ChaCha20-Poly1305)

/-- Authenticated ECIES ciphertext encrypting a DKG share for a single recipient. -/
structure EciesCiphertext where
  /-- 32-byte ephemeral X25519 public key. -/
  ephemeralPub : ByteArray
  /-- 12-byte ChaCha20-Poly1305 nonce derived via HKDF-SHA256. -/
  nonce : ByteArray
  /-- Ciphertext bytes followed by 16-byte Poly1305 authentication tag. -/
  ciphertext : ByteArray
  deriving Inhabited

def eciesKeyInfo : ByteArray := "sui-dkg-ecies-key-v1".toUTF8
def eciesNonceInfo : ByteArray := "sui-dkg-ecies-nonce-v1".toUTF8

/-- Domain-separated AAD binding an encrypted share to epoch, dealer, recipient, and keys. -/
def eciesAad (epoch : UInt64) (dealerIdx receiverIdx : Nat) (ephemeralPub recipientPub : ByteArray) : ByteArray :=
  let b := Fast.push64 "sui-dkg-aad-v1".toUTF8 epoch
  let b := Fast.push32 (Fast.push32 b dealerIdx.toUInt64) receiverIdx.toUInt64
  b ++ ephemeralPub ++ recipientPub

/-- Derives the 32-byte ChaCha20-Poly1305 key from the X25519 shared secret and salt via HKDF-SHA256. -/
def eciesDeriveKey (sharedSecret salt : ByteArray) : ByteArray :=
  Hkdf.expand (Hkdf.extract salt sharedSecret) eciesKeyInfo 32

/-- Derives the 12-byte ChaCha20-Poly1305 nonce from the X25519 shared secret and salt via HKDF-SHA256. -/
def eciesDeriveNonce (sharedSecret salt : ByteArray) : ByteArray :=
  Hkdf.expand (Hkdf.extract salt sharedSecret) eciesNonceInfo 12

/-- Seals `plaintext` given an already-computed X25519 shared secret and ephemeral public key. -/
def eciesSealWithShared (sharedSecret ephemeralPub plaintext aad : ByteArray) : Option EciesCiphertext :=
  if ephemeralPub.size != 32 || sharedSecret.size != 32 || X25519.isZero sharedSecret then none
  else
    let key := eciesDeriveKey sharedSecret ephemeralPub
    let nonce := eciesDeriveNonce sharedSecret ephemeralPub
    if key.size != 32 || nonce.size != 12 then none
    else
      let ct := ChaChaPoly.encrypt key nonce aad plaintext
      some ⟨ephemeralPub, nonce, ct⟩

/-- Opens `ct` given an already-computed X25519 shared secret and AAD. -/
def eciesOpenWithShared (sharedSecret : ByteArray) (ct : EciesCiphertext) (aad : ByteArray) : Option ByteArray :=
  if ct.ephemeralPub.size != 32 || ct.nonce.size != 12 || ct.ciphertext.size < 16 ||
     sharedSecret.size != 32 || X25519.isZero sharedSecret then none
  else
    let key := eciesDeriveKey sharedSecret ct.ephemeralPub
    if key.size != 32 then none
    else ChaChaPoly.decrypt key ct.nonce aad ct.ciphertext

/-- Encrypts `plaintext` to `recipientPub` (32-byte X25519 key) using `ephemeralSk` (32 bytes) and `aad`. -/
def eciesEncrypt (ephemeralSk recipientPub plaintext aad : ByteArray) : Option EciesCiphertext :=
  if ephemeralSk.size != 32 || recipientPub.size != 32 then none
  else
    let ephemeralPub := X25519.publicKey ephemeralSk
    let shared := X25519.x25519 ephemeralSk recipientPub
    eciesSealWithShared shared ephemeralPub plaintext aad

/-- Decrypts `ct` using `recipientSk` (32-byte X25519 key) and `aad`. Returns `none` on authentication failure. -/
def eciesDecrypt (recipientSk : ByteArray) (ct : EciesCiphertext) (aad : ByteArray) : Option ByteArray :=
  if recipientSk.size != 32 || ct.ephemeralPub.size != 32 || ct.nonce.size != 12 || ct.ciphertext.size < 16 then none
  else
    let shared := X25519.x25519 recipientSk ct.ephemeralPub
    eciesOpenWithShared shared ct aad

-- ------------------------------------------------------------------ Feldman VSS over Fr & G2

/-- Evaluates a polynomial `coeffs[0] + coeffs[1]·x + ...` at `x` in `Fr` via Horner's method. -/
def evalPolyFr (coeffs : Array Fr) (x : UInt64) : Fr := Id.run do
  let xf := Fr.ofU64 x
  let mut acc := Fr.zero
  let mut k := coeffs.size
  while k > 0 do
    k := k - 1
    acc := Fr.add (Fr.mul acc xf) coeffs[k]!
  return acc

/-- Commits to a private polynomial in G2: `C_k = [coeffs[k]] · G₂`. -/
def commitPolyG2 (coeffs : Array Fr) : Array Bls.G2A := Id.run do
  let mut out : Array Bls.G2A := Array.emptyWithCapacity coeffs.size
  for c in coeffs do
    out := out.push (blsPublicKeyG2 c)
  return out

/-- Evaluates a public G2 commitment polynomial at `x` via Horner's method: `∑ x^k · C_k`. -/
def evalPolyG2 (commitments : Array Bls.G2A) (x : UInt64) : Bls.G2A := Id.run do
  let mut acc := Bls.G2.infinity
  let mut k := commitments.size
  while k > 0 do
    k := k - 1
    acc := Bls.G2.addAffine (Bls.G2.scale acc #[x]) commitments[k]!
  return Bls.G2.toAffine acc

/-- Verifies Feldman VSS share `(shareIdx, shareVal)` against `commitments`:
`[shareVal] · G₂ == ∑ shareIdx^k · commitments[k]`. Rejects index 0 or empty commitments. -/
def verifyVssShare (commitments : Array Bls.G2A) (shareIdx : UInt64) (shareVal : Fr) : Bool :=
  if shareIdx == 0 || commitments.size == 0 then false
  else Bls.G2A.eq (blsPublicKeyG2 shareVal) (evalPolyG2 commitments shareIdx)

-- ------------------------------------------------------------------ DKG types & state machine

/-- One party's secret share `(index, value)` where `index ≥ 1` is the 1-based evaluation point. -/
structure DkgShare where
  index : UInt64
  value : Fr
  deriving Inhabited

/-- One encrypted share addressed to `recipientIndex` inside a `DkgDeal`. -/
structure DkgEncryptedShare where
  recipientIndex : Nat
  shareIndex : UInt64
  ct : EciesCiphertext
  deriving Inhabited

/-- A dealer's Feldman VSS broadcast message for `epoch`. -/
structure DkgDeal where
  epoch : UInt64
  dealerIndex : Nat
  /-- G2 commitments `C_0 .. C_{threshold-1}` (length equals `threshold`). -/
  commitments : Array Bls.G2A
  /-- ECIES-encrypted shares, one per committee party. -/
  encryptedShares : Array DkgEncryptedShare
  deriving Inhabited

def complaintDecryptFailed : Nat := 1
def complaintVssMismatch : Nat := 2
def complaintBadDegree : Nat := 3

/-- A complaint accusing `accusedDealerIndex` of dealing a malformed or inconsistent share. -/
structure DkgComplaint where
  epoch : UInt64
  complainantIndex : Nat
  accusedDealerIndex : Nat
  reason : Nat
  deriving Inhabited

/-- Local DKG state for one participating validator during `epoch`. -/
structure DkgState where
  epoch : UInt64
  partyIndex : Nat
  numParties : Nat
  threshold : Nat
  /-- 32-byte X25519 decryption private key. -/
  encSk : ByteArray
  /-- Committee X25519 encryption public keys (length `numParties`). -/
  encPubkeys : Array ByteArray
  acceptedDeals : Array DkgDeal
  decryptedShares : Array DkgShare
  complaints : Array DkgComplaint
  disqualifiedDealers : Array Nat
  deriving Inhabited

/-- Finalized epoch DKG output for one validator. -/
structure DkgOutput where
  epoch : UInt64
  threshold : Nat
  /-- Aggregated public VSS polynomial commitments (`vssCommitments.size == threshold`). -/
  vssCommitments : Array Bls.G2A
  /-- 96-byte compressed G2 threshold beacon public key (`vssCommitments[0]`). -/
  beaconPubkey : ByteArray
  /-- This party's aggregated secret share at `index = partyIndex + 1`. -/
  ownShare : DkgShare
  /-- Indices of qualified dealers included in the output. -/
  qualifiedDealers : Array Nat
  deriving Inhabited

def DkgState.init (epoch : UInt64) (partyIndex numParties threshold : Nat)
    (encSk : ByteArray) (encPubkeys : Array ByteArray) : DkgState :=
  ⟨epoch, partyIndex, numParties, threshold, encSk, encPubkeys, #[], #[], #[], #[]⟩

private def arrayContainsNat (arr : Array Nat) (x : Nat) : Bool := Id.run do
  for a in arr do
    if a == x then
      return true
  return false

def DkgState.hasDealFrom (st : DkgState) (dealerIdx : Nat) : Bool := Id.run do
  for d in st.acceptedDeals do
    if d.dealerIndex == dealerIdx then
      return true
  return false

def DkgState.isDisqualified (st : DkgState) (dealerIdx : Nat) : Bool :=
  arrayContainsNat st.disqualifiedDealers dealerIdx

/-- Deterministically creates a Feldman VSS `DkgDeal` for `dealerIndex` from `seed`. -/
def createDeal (epoch : UInt64) (dealerIndex threshold : Nat)
    (seed : ByteArray) (encPubkeys : Array ByteArray) : Option DkgDeal := Id.run do
  if threshold == 0 || encPubkeys.size == 0 || threshold > encPubkeys.size || dealerIndex >= encPubkeys.size then
    return none
  let mut coeffs : Array Fr := Array.emptyWithCapacity threshold
  for k in [0:threshold] do
    let m := Fast.push32 (Fast.push32 (Fast.push64 ("sui-dkg-poly-v1".toUTF8 ++ seed) epoch) dealerIndex.toUInt64) k.toUInt64
    coeffs := coeffs.push (Fr.fromSeed m)
  let commitments := commitPolyG2 coeffs
  let mut encShares : Array DkgEncryptedShare := Array.emptyWithCapacity encPubkeys.size
  for j in [0:encPubkeys.size] do
    let shareIdx : UInt64 := (j + 1).toUInt64
    let shareVal := evalPolyFr coeffs shareIdx
    let pt := shareVal.toBytesBE
    let ephSeed := Fast.push32 (Fast.push32 (Fast.push64 ("sui-dkg-eph-v1".toUTF8 ++ seed) epoch) dealerIndex.toUInt64) j.toUInt64
    let ephSk := Blake2b.hash256 ephSeed
    let ephPub := X25519.publicKey ephSk
    let rcPub := encPubkeys[j]!
    let aad := eciesAad epoch dealerIndex j ephPub rcPub
    match eciesEncrypt ephSk rcPub pt aad with
    | none => return none
    | some ct => encShares := encShares.push ⟨j, shareIdx, ct⟩
  return some ⟨epoch, dealerIndex, commitments, encShares⟩

private def findEncryptedShare (shares : Array DkgEncryptedShare) (recipientIdx : Nat) : Option DkgEncryptedShare := Id.run do
  for s in shares do
    if s.recipientIndex == recipientIdx then
      return some s
  return none

private def recordDisqualification (st : DkgState) (dealerIdx reason : Nat) : DkgState :=
  let c : DkgComplaint := ⟨st.epoch, st.partyIndex, dealerIdx, reason⟩
  let disq := if st.isDisqualified dealerIdx then st.disqualifiedDealers
              else st.disqualifiedDealers.push dealerIdx
  { st with complaints := st.complaints.push c, disqualifiedDealers := disq }

/-- Processes an incoming `DkgDeal`: validates epoch, degree, ECIES decryption, and Feldman VSS
commitment consistency; accepts valid deals or files a complaint and disqualifies faulty dealers. -/
def DkgState.processDeal (st : DkgState) (deal : DkgDeal) : DkgState :=
  if deal.epoch != st.epoch || deal.dealerIndex >= st.numParties || st.partyIndex >= st.encPubkeys.size then st
  else if st.isDisqualified deal.dealerIndex || st.hasDealFrom deal.dealerIndex then st
  else if deal.commitments.size != st.threshold || st.threshold == 0 then
    recordDisqualification st deal.dealerIndex complaintBadDegree
  else
    match findEncryptedShare deal.encryptedShares st.partyIndex with
    | none => recordDisqualification st deal.dealerIndex complaintDecryptFailed
    | some encShare =>
      let wantIdx : UInt64 := (st.partyIndex + 1).toUInt64
      if encShare.shareIndex != wantIdx then
        recordDisqualification st deal.dealerIndex complaintVssMismatch
      else
        let aad := eciesAad st.epoch deal.dealerIndex st.partyIndex encShare.ct.ephemeralPub st.encPubkeys[st.partyIndex]!
        match eciesDecrypt st.encSk encShare.ct aad with
        | none => recordDisqualification st deal.dealerIndex complaintDecryptFailed
        | some pt =>
          match Fr.fromBytesBE pt with
          | none => recordDisqualification st deal.dealerIndex complaintDecryptFailed
          | some shareVal =>
            if !(verifyVssShare deal.commitments wantIdx shareVal) then
              recordDisqualification st deal.dealerIndex complaintVssMismatch
            else
              { st with
                acceptedDeals := st.acceptedDeals.push deal,
                decryptedShares := st.decryptedShares.push ⟨wantIdx, shareVal⟩ }

/-- Applies a verified complaint against a faulty dealer, removing their deal/share if present. -/
def DkgState.applyComplaint (st : DkgState) (complaint : DkgComplaint) : DkgState := Id.run do
  if complaint.epoch != st.epoch || complaint.accusedDealerIndex >= st.numParties then
    return st
  let accused := complaint.accusedDealerIndex
  let mut deals : Array DkgDeal := #[]
  let mut shares : Array DkgShare := #[]
  let n := if st.acceptedDeals.size < st.decryptedShares.size then st.acceptedDeals.size else st.decryptedShares.size
  for i in [0:n] do
    let d := st.acceptedDeals[i]!
    if d.dealerIndex != accused then
      deals := deals.push d
      shares := shares.push st.decryptedShares[i]!
  let disq := if st.isDisqualified accused then st.disqualifiedDealers
              else st.disqualifiedDealers.push accused
  return { st with
    acceptedDeals := deals,
    decryptedShares := shares,
    complaints := st.complaints.push complaint,
    disqualifiedDealers := disq }

/-- Finalizes the DKG once at least `threshold` valid deals have been accepted.
Aggregates VSS commitments coefficient-by-coefficient and sums this party's decrypted shares mod `r`. -/
def DkgState.finalize (st : DkgState) : Option DkgOutput := Id.run do
  if st.threshold == 0 || st.acceptedDeals.size < st.threshold || st.acceptedDeals.size != st.decryptedShares.size then
    return none
  for d in st.acceptedDeals do
    if d.commitments.size != st.threshold then
      return none
  let mut aggJac : Array Bls.G2 := Array.replicate st.threshold Bls.G2.infinity
  let mut qualified : Array Nat := Array.emptyWithCapacity st.acceptedDeals.size
  for d in st.acceptedDeals do
    qualified := qualified.push d.dealerIndex
    for k in [0:st.threshold] do
      aggJac := aggJac.set! k (Bls.G2.addAffine aggJac[k]! d.commitments[k]!)
  let mut aggAff : Array Bls.G2A := Array.emptyWithCapacity st.threshold
  for k in [0:st.threshold] do
    aggAff := aggAff.push (Bls.G2.toAffine aggJac[k]!)
  if Bls.G2A.isInf aggAff[0]! then
    return none
  let mut shareSum := Fr.zero
  for s in st.decryptedShares do
    shareSum := Fr.add shareSum s.value
  let ownShare : DkgShare := ⟨(st.partyIndex + 1).toUInt64, shareSum⟩
  return some ⟨st.epoch, st.threshold, aggAff, Bls.g2Compress aggAff[0]!, ownShare, qualified⟩

-- ------------------------------------------------------------------ Lagrange interpolation & Randomness Beacon

/-- Computes the `i`-th Lagrange basis coefficient at `0` over `Fr`:
`L_i(0) = ∏_{j ≠ i} x_j · (x_j - x_i)⁻¹ mod r`.
Returns `none` if `i` is out of bounds, any evaluation point is `0`, or two points collide. -/
def lagrangeCoeffAtZero (indices : Array UInt64) (i : Nat) : Option Fr := Id.run do
  if i >= indices.size then
    return none
  let xi := indices[i]!
  if xi == 0 then
    return none
  let xiF := Fr.ofU64 xi
  let mut num := Fr.one
  let mut den := Fr.one
  for j in [0:indices.size] do
    if j != i then
      let xj := indices[j]!
      if xj == 0 || xj == xi then
        return none
      let xjF := Fr.ofU64 xj
      num := Fr.mul num xjF
      den := Fr.mul den (Fr.sub xjF xiF)
  match Fr.inv den with
  | none => return none
  | some denInv => return some (Fr.mul num denInv)

/-- Computes all Lagrange coefficients `L_0(0) .. L_{k-1}(0)` for distinct non-zero `indices`. -/
def lagrangeCoeffsAtZero (indices : Array UInt64) : Option (Array Fr) := Id.run do
  if indices.size == 0 then
    return none
  let mut out : Array Fr := Array.emptyWithCapacity indices.size
  for i in [0:indices.size] do
    match lagrangeCoeffAtZero indices i with
    | none => return none
    | some c => out := out.push c
  return some out

/-- Recovers the constant term `f(0)` of a degree `< shares.size` polynomial in `Fr` from shares. -/
def recoverSecretFr (shares : Array DkgShare) : Option Fr := Id.run do
  if shares.size == 0 then
    return none
  let mut idxs : Array UInt64 := Array.emptyWithCapacity shares.size
  for s in shares do
    idxs := idxs.push s.index
  match lagrangeCoeffsAtZero idxs with
  | none => return none
  | some coeffs =>
    let mut acc := Fr.zero
    for i in [0:shares.size] do
      acc := Fr.add acc (Fr.mul shares[i]!.value coeffs[i]!)
    return some acc

/-- Domain-separated randomness beacon signing message binding `(epoch, round)`. -/
def roundMessage (epoch round : UInt64) : ByteArray :=
  Fast.push64 (Fast.push64 "random_beacon_v1".toUTF8 epoch) round

/-- A single validator's partial threshold BLS signature on `(epoch, round)`. -/
structure PartialSig where
  epoch : UInt64
  round : UInt64
  signerIndex : Nat
  /-- 1-based share index (`≥ 1`). -/
  shareIndex : UInt64
  /-- 48-byte compressed G1 partial signature `[share] · H(roundMessage epoch round)`. -/
  signature : ByteArray
  deriving Inhabited

/-- Produces a partial BLS signature for `(epoch, round)` from a validator's DKG share. -/
def signPartial (epoch round : UInt64) (signerIndex : Nat) (share : DkgShare) : PartialSig :=
  ⟨epoch, round, signerIndex, share.index, blsSignG1 share.value (roundMessage epoch round)⟩

/-- Verifies a partial BLS signature against the epoch's aggregated VSS commitment polynomial. -/
def verifyPartial (vssCommitments : Array Bls.G2A) (ps : PartialSig) : Bool :=
  if ps.shareIndex == 0 || vssCommitments.size == 0 || ps.signature.size != 48 then false
  else
    let pkI := Bls.g2Compress (evalPolyG2 vssCommitments ps.shareIndex)
    Bls.verify pkI (roundMessage ps.epoch ps.round) ps.signature

/-- Verified randomness beacon output for `(epoch, round)`. -/
structure RandomnessBeacon where
  epoch : UInt64
  round : UInt64
  /-- 48-byte compressed G1 threshold BLS signature verified under the epoch beacon public key. -/
  signature : ByteArray
  /-- 32-byte randomness output `BLAKE2b-256(signature)`. -/
  output : ByteArray
  deriving Inhabited

/-- Collector state for one randomness beacon round. -/
structure RandomnessRound where
  epoch : UInt64
  round : UInt64
  threshold : Nat
  vssCommitments : Array Bls.G2A
  partials : Array PartialSig
  deriving Inhabited

def RandomnessRound.init (epoch round : UInt64) (threshold : Nat) (vssCommitments : Array Bls.G2A) : RandomnessRound :=
  ⟨epoch, round, threshold, vssCommitments, #[]⟩

def RandomnessRound.hasShareIndex (rr : RandomnessRound) (idx : UInt64) : Bool := Id.run do
  for p in rr.partials do
    if p.shareIndex == idx then
      return true
  return false

/-- Adds a partial signature after checking epoch/round match, duplicate rejection, and pairing verification. -/
def RandomnessRound.addPartial (rr : RandomnessRound) (ps : PartialSig) : RandomnessRound :=
  if ps.epoch != rr.epoch || ps.round != rr.round then rr
  else if rr.hasShareIndex ps.shareIndex then rr
  else if !(verifyPartial rr.vssCommitments ps) then rr
  else { rr with partials := rr.partials.push ps }

/-- Combines `threshold` verified partial signatures via Lagrange interpolation over `Fr` in `G1`,
verifies the combined signature against the beacon public key `vssCommitments[0]`, and returns
the 32-byte beacon output `BLAKE2b-256(sig)`. -/
def RandomnessRound.combine (rr : RandomnessRound) : Option RandomnessBeacon := Id.run do
  if rr.threshold == 0 || rr.partials.size < rr.threshold || rr.vssCommitments.size == 0 then
    return none
  let mut idxs : Array UInt64 := Array.emptyWithCapacity rr.threshold
  let mut pts : Array Bls.G1 := Array.emptyWithCapacity rr.threshold
  for i in [0:rr.threshold] do
    let p := rr.partials[i]!
    if p.signature.size != 48 then
      return none
    match Bls.signatureOfBytes p.signature with
    | none => return none
    | some g1a =>
      idxs := idxs.push p.shareIndex
      pts := pts.push (Bls.G1.ofAffine g1a)
  match lagrangeCoeffsAtZero idxs with
  | none => return none
  | some coeffs =>
    let mut acc := Bls.G1.infinity
    for i in [0:rr.threshold] do
      let term := Bls.G1.scale pts[i]! coeffs[i]!.toWords4
      acc := Bls.G1.add acc term
    let sigBytes := Bls.g1Compress (Bls.G1.toAffine acc)
    let beaconPk := Bls.g2Compress rr.vssCommitments[0]!
    if !(Bls.verify beaconPk (roundMessage rr.epoch rr.round) sigBytes) then
      return none
    let out := Blake2b.hash256 sigBytes
    if out.size != 32 then
      return none
    return some ⟨rr.epoch, rr.round, sigBytes, out⟩

end ValidatorRandomness
end Sui
