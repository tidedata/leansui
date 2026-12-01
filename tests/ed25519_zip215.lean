import Crypto.Ed25519Zip215

/-! Ed25519 the ZIP-215 way: single verdicts and the batch interface. The batch's input checks are
fastcrypto `verify_batch_empty_fail_different_msg` (ed25519.rs, da61cd4): an empty batch, or
key, message and signature arrays of different lengths, are verify:InvalidInput (5) before any
item is looked at. -/

def report (name : String) (code : Nat) : IO Unit :=
  IO.println (name ++ ": " ++ toString code)

def main : IO Unit := do
  -- RFC 8032 tests 1 and 2.
  let pk1 := Hex.decode "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
  let msg1 := Hex.decode ""
  let sig1 := Hex.decode "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
  let pk2 := Hex.decode "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"
  let msg2 := Hex.decode "72"
  let sig2 := Hex.decode "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
  let bad2 := sig2.set! 5 (sig2[5]! ^^^ 1)
  report "verify 1" (Ed25519Zip215.verify pk1 msg1 sig1)
  report "verify 2" (Ed25519Zip215.verify pk2 msg2 sig2)
  report "verify 2 tampered" (Ed25519Zip215.verify pk2 msg2 bad2)
  report "verify short sig" (Ed25519Zip215.verifySlices pk1 msg1 (sig1.extract 0 63))
  report "batch valid" (Ed25519Zip215.verifyBatch #[pk1, pk2] #[msg1, msg2] #[sig1, sig2])
  report "batch one bad" (Ed25519Zip215.verifyBatch #[pk1, pk2] #[msg1, msg2] #[sig1, bad2])
  report "batch empty" (Ed25519Zip215.verifyBatch #[] #[] #[])
  report "batch fewer msgs" (Ed25519Zip215.verifyBatch #[pk1, pk2] #[msg1] #[sig1, sig2])
  report "batch fewer sigs" (Ed25519Zip215.verifyBatch #[pk1, pk2] #[msg1, msg2] #[sig1])
  report "batch fewer pks" (Ed25519Zip215.verifyBatch #[pk1] #[msg1, msg2] #[sig1, sig2])
  report "batch more msgs" (Ed25519Zip215.verifyBatch #[pk1] #[msg1, msg2] #[sig1])
  report "batch no sigs" (Ed25519Zip215.verifyBatch #[pk1] #[msg1] #[])
  report "batch no pks" (Ed25519Zip215.verifyBatch #[] #[msg1] #[sig1])
  -- The length check comes before any item: a bad item does not turn it into InvalidSignature.
  report "batch bad item, fewer msgs" (Ed25519Zip215.verifyBatch #[pk1, pk2] #[msg1] #[bad2, sig2])
