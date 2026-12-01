import Sui.Verify
import Crypto.Bls12381

/-!
# Checkpoint verification with the BLS check

`Sui.verifyCheckpoint` with the pairing done by `Crypto.Bls12381` (min-sig BLS12-381 as
fastcrypto/blst: signatures in G1, keys in G2, the DST `BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_`).

A committee's keys are decoded once per epoch (`prepare`; that is also `Committee::new`'s
"every key decodes" rule). The pairing (the costly part) runs only when the verdict depends on it:
not for a blob that fails to decode, breaks the chain, or fails the epoch, signer or stake checks.
-/

namespace Sui

/-- A committee with its keys decoded. -/
structure PreparedCommittee where
  committee : Committee
  bls : Bls.Committee
  deriving Inhabited

/-- Decodes every key; `none` when one is not a curve point (Rust's `Committee::new` panics). -/
def prepare (c : Committee) : Option PreparedCommittee :=
  match Bls.Committee.ofBytes c.keys with
  | none => none
  | some k => some ⟨c, k⟩

/-- The BLS outcome for an indexed blob under a prepared committee. -/
def blsCheck (p : PreparedCommittee) (b : ByteArray) (ix : Index) : BlsCheck :=
  let si := SigInfo.parse b ix.sig
  let sig := b.extract si.signature (si.signature + 48)
  match Bls.signatureOfBytes sig with
  | none => ⟨false, false⟩
  | some _ =>
    let signers := Bitmap.members b si.bitmap.off
    let msg := checkpointSignedMessage b ix.summary si.epoch
    match p.bls.verifyCertificate signers msg sig with
    | .ok => ⟨true, true⟩
    | _ => ⟨true, false⟩

/-- True when `v` was reached without the pairing (so it does not depend on it). -/
def beforePairing (v : Verdict) : Bool :=
  match v with
  | .decode => true
  | .chainBreak => true
  | .epochMismatch => true
  | .badBitmap => true
  | .insufficientStake => true
  | _ => false

/-- The whole verification of `blob`, the BLS pairing included. -/
def verifyCheckpointBls (p : PreparedCommittee) (blob : ByteArray) (prev : Option Prev) : Verdict :=
  let r := index blob
  if r.err != 0 then .decode
  else
    let si := SigInfo.parse blob r.idx.sig
    let decodes := (Bls.signatureOfBytes (blob.extract si.signature (si.signature + 48))).isSome
    -- everything but the pairing, assuming it passes
    let v := verifyIndexed p.committee blob r.idx prev ⟨decodes, true⟩
    if beforePairing v then v
    else
      let bls := blsCheck p blob r.idx
      if bls.valid then v else .badSignature

end Sui
