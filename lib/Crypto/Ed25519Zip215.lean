import Crypto.Ed25519

/-!
# Ed25519 as Sui verifies it (ZIP-215)

fastcrypto's `Ed25519PublicKey::verify` runs ed25519-consensus 2.1 over curve25519-dalek 4.1, whose
acceptance rules are ZIP-215's (zui `src/crypto/sig/ed25519.zig`):

- A and R are decoded the dalek way: the low 255 bits are y (values at or above p are accepted and
  used as given), x is the root of u/v with the sign bit's parity, and "negative zero" (x = 0 with
  the sign bit set) is accepted. A failing A is a bad public key; a failing R a bad signature.
  `Ed25519.Point.decode` already decodes exactly this way.
- s must be canonical (s < l).
- k = SHA-512(R bytes || A bytes || msg) mod l, over the bytes as given.
- accept iff [8](R − ([s]B − [k]A)) is the identity: the cofactored equation, so that single and
  batch verification agree on every input. Small-order A and R are allowed.

This differs from `Ed25519.verify` (Solana's `verify_strict`), which rejects small-order points
and checks the cofactorless equation.
-/

namespace Ed25519Zip215
open Ed25519

/-- The cofactored check for a decoded A and R, with s canonical. -/
def equation (a r : Point) (rBytes pk sBytes msg : ByteArray) : Bool :=
  let k := scReduce (Sha512.hash (rBytes ++ pk ++ msg))
  let sbka := doubleScalarMul sBytes baseTable k (Point.table (Point.neg a))
  Point.isSmallOrder (Point.add r (Point.neg sbka))

/-- The verify step for a public key A already decoded: false when R does not decode, s is not
canonical or the equation fails (zui `verifyDecoded`). -/
def verifyDecoded (a : Point) (pk msg sig : ByteArray) : Bool :=
  if sig.size != 64 then false
  else
    let sBytes := sig.extract 32 64
    if !(scIsCanonical sBytes) then false
    else
      let rBytes := sig.extract 0 32
      match Point.decode rBytes with
      | none => false
      | some r => equation a r rBytes pk sBytes msg

/-- fastcrypto from_bytes + verify over a 32-byte key and a 64-byte signature. Verdict codes as
`Ecdsa`: 0 valid, 1 pk:InvalidInput (A does not decode), 4 verify:InvalidSignature. -/
def verify (pk msg sig : ByteArray) : Nat :=
  match Point.decode pk with
  | none => 1
  | some a => if verifyDecoded a pk msg sig then 0 else 4

/-- The same over slices of any length: a key that is not 32 bytes is pk:InvalidInput, a
signature that is not 64 bytes sig:InvalidInput (2) once the key decodes. -/
def verifySlices (pk msg sig : ByteArray) : Nat :=
  if pk.size != 32 then 1
  else if sig.size != 64 then
    match Point.decode pk with
    | none => 1
    | some _ => 2
  else verify pk msg sig

/-- Batch verification with ed25519-consensus semantics: valid iff every item is (the batch
equation accepts exactly the inputs single verification does, up to probability 2^-128). An empty
batch, or key, message and signature arrays of different lengths, are verify:InvalidInput (5)
before any item is looked at (fastcrypto `verify_batch_empty_fail_different_msg`); any failure
verify:InvalidSignature (4). Items are checked one by one here; this is where a batched
multi-scalar multiplication (or SIMD lanes) would slot in. -/
def verifyBatch (pks msgs sigs : Array ByteArray) : Nat := Id.run do
  if sigs.size == 0 || pks.size != sigs.size || pks.size != msgs.size then
    return 5
  for i in [0:pks.size] do
    if verify pks[i]! msgs[i]! sigs[i]! != 0 then
      return 4
  return 0

end Ed25519Zip215
