import Crypto.Bls12381.HashToCurve
import Crypto.Bls12381.Pairing

/-!
# BLS signatures as Sui uses them

Sui's validators sign checkpoints with BLS12-381 in the *min-sig* variant (fastcrypto
`bls12381::min_sig`, over blst): a signature is a point of G1 (48 bytes compressed), a public key
a point of G2 (96 bytes), the message is hashed to G1 with the DST
`BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_`, and a signature `σ` on `m` under key `pk` is good
when `e(H(m), pk) = e(σ, g₂)`. A checkpoint certificate carries one *aggregate* signature (the
sum of the signers' signatures) and a bitmap of signers; it is checked against the sum of their
keys.

Every accept/reject rule is the one zui implements to match Mysten's path (zui
`src/crypto/bls/sig.zig`, proven against fastcrypto and blst by its `bls12381` and `bls-cert`
suites):

* decoding is blst's `from_bytes`: on the curve, **no** subgroup check, for keys and signatures;
* the signature is checked to be in G1 at verification, except the point at infinity, which
  passes that check (the pairing check then fails it unless the hashed message were infinity);
* public keys are **never** checked to be in G2: on chain they come with a proof of possession,
  and fastcrypto's verification does not check them either; an aggregate key equal to the point
  at infinity is refused;
* aggregation is a plain sum, duplicates in a certificate's signer list count once;
* the check is `e(H(m), pk)·e(−σ, g₂) = 1`, one two-pair Miller loop and one final
  exponentiation.
-/

namespace Bls

def minSigDst : ByteArray := "BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_".toUTF8

/-- A public key from its bytes (blst `PublicKey::from_bytes`: on the curve, not subgroup checked). -/
def publicKeyOfBytes (b : ByteArray) : Option G2A := g2FromBytes b

/-- fastcrypto `BLS12381PublicKey::validate`: not infinity, and in G2. -/
def publicKeyValid (pk : G2A) : Bool := !(G2A.isInf pk) && G2.inGroup (G2.ofAffine pk)

/-- A signature from its bytes (blst `Signature::from_bytes`: on the curve, not subgroup checked). -/
def signatureOfBytes (b : ByteArray) : Option G1A := g1FromBytes b

/-- The check behind every verification, for an already aggregated key and a decoded signature. -/
def coreVerify (pk : G2A) (msg : ByteArray) (sig : G1A) : Bool :=
  if G2A.isInf pk then false
  else if !(G1A.isInf sig) && !(G1.inGroup (G1.ofAffine sig)) then false
  else
    let h := G1.toAffine (hashToG1 msg minSigDst)
    Fp12.isOne (finalExp (millerLoop #[h] #[pk] #[G1A.neg sig]))

/-- fastcrypto `BLS12381PublicKey::verify` on bytes. -/
def verify (pk : ByteArray) (msg : ByteArray) (sig : ByteArray) : Bool :=
  match publicKeyOfBytes pk, signatureOfBytes sig with
  | some k, some s => coreVerify k msg s
  | _, _ => false

/-- The sum of public keys (blst `AggregatePublicKey::aggregate(_, false)`: no validation). -/
def aggregateKeys (pks : Array G2A) : G2A := Id.run do
  let mut acc := G2.infinity
  for k in pks do
    acc := G2.addAffine acc k
  return G2.toAffine acc

/-- Verifies an aggregate signature on one message under the keys of everyone who signed
(fastcrypto `BLS12381AggregateSignature::verify`, blst `fast_aggregate_verify` with the signature
group-checked): false if a key or the signature does not decode, if there are no keys, if the
keys sum to infinity, if the signature is not in G1, or if the pairing check fails. -/
def verifyAggregate (pubkeys : Array ByteArray) (msg : ByteArray) (sig : ByteArray) : Bool := Id.run do
  if pubkeys.size == 0 then
    return false
  match signatureOfBytes sig with
  | none => return false
  | some s =>
    let mut keys : Array G2A := Array.emptyWithCapacity pubkeys.size
    for b in pubkeys do
      match publicKeyOfBytes b with
      | none => return false
      | some k => keys := keys.push k
    return coreVerify (aggregateKeys keys) msg s

/-- Verifies one aggregate signature over a different message per key (fastcrypto
`verify_different_msg`, blst `aggregate_verify` with the signature group-checked):
`e(σ, g₂) = ∏ e(H(mᵢ), pkᵢ)`, keys refused only when infinite. -/
def aggregateVerify (pubkeys : Array ByteArray) (msgs : Array ByteArray) (sig : ByteArray) : Bool := Id.run do
  if pubkeys.size == 0 || pubkeys.size != msgs.size then
    return false
  match signatureOfBytes sig with
  | none => return false
  | some s =>
    let mut hs : Array G1A := Array.emptyWithCapacity msgs.size
    let mut keys : Array G2A := Array.emptyWithCapacity pubkeys.size
    for b in pubkeys do
      match publicKeyOfBytes b with
      | none => return false
      | some k =>
        if G2A.isInf k then
          return false
        keys := keys.push k
    if !(G1A.isInf s) && !(G1.inGroup (G1.ofAffine s)) then
      return false
    for m in msgs do
      hs := hs.push (G1.toAffine (hashToG1 m minSigDst))
    return Fp12.isOne (finalExp (millerLoop hs keys #[G1A.neg s]))

-- ----------------------------------------------------------------------------- committees

/-- A committee's keys decoded once per epoch, in committee index order (the order certificate
signer bitmaps index), with their sum for the complement trick. -/
structure Committee where
  keys : Array G2A
  total : G2
  deriving Inhabited

/-- Decodes every key (zui `PreparedCommittee.init`, as Sui's `Committee::new`: on the curve, no
subgroup check); `none` if one does not decode. -/
def Committee.ofBytes (pubkeys : Array ByteArray) : Option Committee := Id.run do
  let mut keys : Array G2A := Array.emptyWithCapacity pubkeys.size
  let mut total := G2.infinity
  for b in pubkeys do
    match publicKeyOfBytes b with
    | none => return none
    | some k =>
      keys := keys.push k
      total := G2.addAffine total k
  return some ⟨keys, total⟩

/-- Where a certificate check stops, in the order Mysten's path can fail. -/
inductive Verdict where
  | ok
  -- the aggregate signature does not decode
  | sigDecode
  -- a signer index outside the committee
  | unknownSigner
  -- no signers, an infinite aggregate key, a signature outside G1, or a failed pairing check
  | invalid
  deriving Inhabited

def Verdict.name (v : Verdict) : String :=
  match v with
  | .ok => "ok"
  | .sigDecode => "decode"
  | .unknownSigner => "unknown-signer"
  | .invalid => "invalid"

/-- The signers' aggregate key and how many distinct signers there were. -/
structure AggregateKey where
  key : G2A
  signers : Nat
  deriving Inhabited

/-- The signers' aggregate key, duplicates counted once; `none` for an unknown signer, infinity
for no signers. With more than half the committee signing, the total minus the others: fewer
additions, the same point. -/
def Committee.aggregateKey (c : Committee) (signers : Array Nat) : Option AggregateKey := Id.run do
  let mut seen : Array Bool := Array.replicate c.keys.size false
  let mut count := 0
  for s in signers do
    if s >= c.keys.size then
      return none
    if !seen[s]! then
      seen := seen.set! s true
      count := count + 1
  if count == 0 then
    return some ⟨G2A.infinity, 0⟩
  let mut acc := G2.infinity
  if 2 * count > c.keys.size then
    let mut miss := G2.infinity
    for i in [0:c.keys.size] do
      if !seen[i]! then
        miss := G2.addAffine miss c.keys[i]!
    acc := G2.add c.total (G2.neg miss)
  else
    for i in [0:c.keys.size] do
      if seen[i]! then
        acc := G2.addAffine acc c.keys[i]!
  return some ⟨G2.toAffine acc, count⟩

/-- A certificate's BLS check (zui `PreparedCommittee.verifyAggregateVerdict`, the BLS part of
Sui's `AuthorityQuorumSignInfo::verify_secure`): decode the aggregate signature, aggregate the
signers' keys, verify over `msg`. Stake and quorum are the caller's. The certificate's signature
field is a fixed 48-byte array, so anything else does not decode. -/
def Committee.verifyCertificate (c : Committee) (signers : Array Nat) (msg : ByteArray) (sig : ByteArray) : Verdict :=
  match (if sig.size == 48 then signatureOfBytes sig else none) with
  | none => .sigDecode
  | some s =>
    match c.aggregateKey signers with
    | none => .unknownSigner
    | some agg =>
      if agg.signers == 0 then .invalid
      else if coreVerify agg.key msg s then .ok else .invalid

end Bls
