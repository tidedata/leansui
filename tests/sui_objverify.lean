import Sui.ObjectVerify

/-!
# Light-mode Sui object verification tests (positive + negative)

Exercises `Sui.ObjectVerify` against real Sui Mainnet cryptographic artifacts:
* Genesis checkpoint (`0.chk` in `data/epochs/mainnet.epochs`, Effects V1, system state `0x5`),
* End-of-epoch BLS12-381 committee handoffs (BCS epoch 0 -> 1, and protobuf epoch 1324 -> 1325 -> 1326),
* Persistable `TrustedCommittee` (`SUITC001`) encode/decode + corruption refusal,
* Live-captured Mainnet Effects V2 proofs (Computer NFT, Shared Vault, Walrus Blob),
* Every typed refusal reason (`ObjectDigestMismatch`, `VersionMismatch`, `ObjectIdMismatch`,
  `ObjectNotInEffects`, `EffectsDigestMismatch`, `TxNotInCheckpoint`, `ContentDigestMismatch`,
  `BadCertificate`, `EpochMismatch`, `NotEndOfEpoch`, `ParseError`),
* Raw-bytes wasm32 ABI (`verifyObjectBundleBytes`, `advanceCommitteeBytes`).
-/

open Sui

private def flipBit (b : ByteArray) (pos : Nat) (mask : UInt8) : ByteArray :=
  b.set! pos (b[pos]! ^^^ mask)

private def showRes (label : String) (r : ObjectVerifyResult) : String :=
  match r with
  | .ok v =>
    s!"{label}: OK id=0x{Hex.encode v.id} v={v.version} ckpt={v.checkpointSeq} ep={v.epoch} type={v.typeTag} owner={v.owner.describe} contents={v.bcsContents.size}B"
  | .err e =>
    s!"{label}: ERR({e.code}) {e.name}"

private def showStep (label : String) (r : CommitteeStepResult) : String :=
  match r with
  | .ok tc =>
    s!"{label}: OK epoch={tc.epoch} members={tc.memberCount} certSeq={tc.certifiedAtSeq}"
  | .err e =>
    s!"{label}: ERR({e.code}) {e.name}"

/-- Finds the offset of the `version` u64 inside a validated `Data::Move` `Object` BCS blob. -/
private def moveObjectVersionOffset (b : ByteArray) : Nat :=
  let k := Bcs.tag b (Bcs.enter (Bcs.enter (Bcs.enter (Bcs.start 1)))) 6
  let c := if k.val == 0 then structTag b k.cur
    else if k.val == 3 || k.val == 5 then typeTag b k.cur else k.cur
  -- c.pos points at has_public_transfer (1 byte), followed immediately by version (8 bytes)
  c.pos + 1

/-- Finds the offset of the first byte after the 32-byte UID inside a `Data::Move` `Object`'s
`contents` vector. -/
private def moveObjectPayloadOffset (b : ByteArray) : Nat :=
  let vOff := moveObjectVersionOffset b
  let n := Bcs.length b (Bcs.start (vOff + 8))
  n.cur.pos + 32

/-- Builds a valid roaring bitmap containing only signer index 0 (1 validator << 2/3 stake). -/
private def singleSignerBitmap : ByteArray :=
  -- Roaring serialized format (without run containers):
  -- cookie = 12346 (u32 LE), num_containers = 1 (u32 LE),
  -- key = 0 (u16 LE), cardinality-1 = 0 (u16 LE),
  -- offset = 16 (u32 LE), value = 0 (u16 LE)
  let b := Fast.push32 (Fast.push32 ByteArray.empty 12346) 1
  let b := Fast.push16 (Fast.push16 b 0) 0
  let b := Fast.push32 b 16
  Fast.push16 b 0

def main : IO Unit := do
  -- ------------------------------------------------------------------ 1. Genesis & Effects V1
  let bundleRaw ← IO.FS.readBinFile "data/epochs/mainnet.epochs"
  let bd := Bundle.parse bundleRaw
  let tc0Res := TrustedCommittee.fromBundleAtEpoch bd mainnetGenesisDigest 0
  IO.println (showStep "genesis committee 0" tc0Res)
  let mut tc0 : TrustedCommittee := default
  match tc0Res with
  | .ok c => tc0 := c
  | .err e => IO.println s!"FATAL: {e.describe}"; return

  -- Extract genesis checkpoint (0.chk) parts and verify system state 0x5 (Effects V1!)
  let gBlob := bd.genesis.bytes bd.data
  let gIdx := (index gBlob).idx
  let gSummary := gIdx.summary.bytes gBlob
  let gSig := gIdx.sig.bytes gBlob
  let gContents := gIdx.contents.bytes gBlob
  let gTx0 := gIdx.txs[0]!
  let gEffects := gTx0.effects.bytes gBlob
  let mut fiveId := ByteArray.empty
  for _ in [0:31] do fiveId := fiveId.push 0
  fiveId := fiveId.push 5
  let mut obj0x5 := ByteArray.empty
  for k in [0:gTx0.outCount] do
    let ob := gIdx.objs[gTx0.outFirst + k]!.bytes gBlob
    match parseObjectBcs ob with
    | some po =>
      if po.id == fiveId then
        obj0x5 := ob
    | none => pure ()
  IO.println (showRes "genesis V1 object 0x5" (verifyObject tc0 gSummary gSig gContents gEffects obj0x5 (some fiveId) (some 1)))
  let obj0x5BadPayload := flipBit obj0x5 (moveObjectPayloadOffset obj0x5) 1
  IO.println (showRes "genesis V1 tampered payload" (verifyObject tc0 gSummary gSig gContents gEffects obj0x5BadPayload (some fiveId) none))
  let obj0x5BadVer := flipBit obj0x5 (moveObjectVersionOffset obj0x5) 2
  IO.println (showRes "genesis V1 wrong version" (verifyObject tc0 gSummary gSig gContents gEffects obj0x5BadVer (some fiveId) none))

  -- ------------------------------------------------------------------ 2. Committee persistence & epoch advancement
  match bd.certified 0 with
  | none => IO.println "FATAL: missing entry 0"; return
  | some c0 =>
    let step1 := tc0.advance (c0.summary.bytes c0.bytes) (c0.sig.bytes c0.bytes)
    IO.println (showStep "advance BCS 0->1" step1)
    match step1 with
    | .ok tc1 =>
      let enc := tc1.encode
      let rtOk := match TrustedCommittee.decode enc with
        | some d => d.epoch == tc1.epoch && d.memberCount == tc1.memberCount && d.certifiedAtSeq == tc1.certifiedAtSeq && d.certifiedAtDigest == tc1.certifiedAtDigest
        | none => false
      IO.println s!"SUITC001 round-trip epoch 1: {rtOk} ({enc.size} bytes)"
      IO.println s!"SUITC001 bad magic refused: {(TrustedCommittee.decode (flipBit enc 0 1)).isNone}"
      IO.println s!"SUITC001 truncated refused: {(TrustedCommittee.decode (enc.extract 0 (enc.size - 1))).isNone}"
      -- Corrupt member 0 stake (at offset 60 + 96 = 156) so total != 10,000
      IO.println s!"SUITC001 bad total stake refused: {(TrustedCommittee.decode (flipBit enc 156 1)).isNone}"
      -- Corrupt member 0 G2 key so curve decompression fails (set high compression bit invalid / non-point)
      let mut badKey := enc
      for j in [0:96] do badKey := badKey.set! (60 + j) 0xff
      IO.println s!"SUITC001 bad G2 key refused: {(TrustedCommittee.decode badKey).isNone}"
    | .err e => IO.println s!"FATAL: {e.describe}"; return

  -- Advance live mainnet committee 1324 -> 1325 -> 1326 from protobufs (and verify byte equality with fixture)
  let mut tc1324 : TrustedCommittee := default
  match bd.nextCommittee 1323 with
  | none => IO.println "FATAL: missing entry 1323"; return
  | some (com1324, prev1323) =>
    match prepare com1324 with
    | none => IO.println "FATAL: bad key in 1324"; return
    | some pc => tc1324 := ⟨pc, prev1323.sequenceNumber, prev1323.digest⟩

  let eoe1324 ← IO.FS.readBinFile "tests/fixtures/objverify/eoe_1324.pb"
  let eoe1325 ← IO.FS.readBinFile "tests/fixtures/objverify/eoe_1325.pb"
  let saved1326 ← IO.FS.readBinFile "tests/fixtures/objverify/committee_1326.bin"

  let step1325 := tc1324.advanceFromProto eoe1324
  IO.println (showStep "advance proto 1324->1325" step1325)
  let mut tc1325 : TrustedCommittee := default
  match step1325 with
  | .ok c => tc1325 := c
  | .err e => IO.println s!"FATAL: {e.describe}"; return

  -- Advance 1325 -> 1326 through the raw-bytes wasm32 ABI (`advanceCommitteeBytes`)
  let advReq := encodeAdvanceCommitteeRequest tc1325.encode eoe1325 ByteArray.empty true
  let advResp := advanceCommitteeBytes advReq
  let advOk := advResp.size > 5 && advResp[0]! == 0
  let advBytes := if advOk then advResp.extract 5 advResp.size else ByteArray.empty
  IO.println s!"advance ABI 1325->1326 ok={advOk} matches_fixture={advBytes == saved1326}"

  let mut tc1326 : TrustedCommittee := default
  match TrustedCommittee.decode saved1326 with
  | some c => tc1326 := c
  | none => IO.println "FATAL: cannot decode committee_1326.bin"; return

  -- Negative committee advancement checks
  let compProto ← IO.FS.readBinFile "tests/fixtures/objverify/computer/checkpoint.pb"
  IO.println (showStep "advance non-eoe checkpoint" (tc1326.advanceFromProto compProto))
  IO.println (showStep "advance wrong-epoch proto" (tc1326.advanceFromProto eoe1324))
  let eoe1324Parts := unwrapCheckpointProto eoe1324
  let badEoeSig := flipBit eoe1324Parts.sigBcs 12 0x04
  IO.println (showStep "advance bad BLS sig" (tc1324.advance eoe1324Parts.summaryBcs badEoeSig))

  -- ------------------------------------------------------------------ 3. Positive Effects V2 verifications
  let compSum ← IO.FS.readBinFile "tests/fixtures/objverify/computer/summary.bcs"
  let compSig ← IO.FS.readBinFile "tests/fixtures/objverify/computer/sig.bcs"
  let compCon ← IO.FS.readBinFile "tests/fixtures/objverify/computer/contents.bcs"
  let compEff ← IO.FS.readBinFile "tests/fixtures/objverify/computer/effects.bcs"
  let compObj ← IO.FS.readBinFile "tests/fixtures/objverify/computer/object.bcs"
  let compId := Hex.decode "9ca5cd4b906a533ede9945dc5c3c3f1f2212b8d7dc9eabe9dd6a7c6e2e811e41"

  let vaultProto ← IO.FS.readBinFile "tests/fixtures/objverify/vault/checkpoint.pb"
  let vaultEff ← IO.FS.readBinFile "tests/fixtures/objverify/vault/effects.bcs"
  let vaultObj ← IO.FS.readBinFile "tests/fixtures/objverify/vault/object.bcs"
  let vaultId := Hex.decode "af54cc9a36cd0d905ee658ed155670128dba6d73caff0f3fe192db84a9e82281"

  let blobProto ← IO.FS.readBinFile "tests/fixtures/objverify/blob/checkpoint.pb"
  let blobEff ← IO.FS.readBinFile "tests/fixtures/objverify/blob/effects.bcs"
  let blobObj ← IO.FS.readBinFile "tests/fixtures/objverify/blob/object.bcs"
  let blobId := Hex.decode "b522627722d305ec354f22aaf5fd1d2c7a269fe0bf6da6ed41e14014baf27235"

  IO.println (showRes "mainnet Computer (BCS)" (verifyObject tc1326 compSum compSig compCon compEff compObj (some compId) (some 1115932447)))
  IO.println (showRes "mainnet Computer (proto)" (verifyObjectFromProto tc1326 compProto compEff compObj (some compId) none))
  IO.println (showRes "mainnet Vault (proto)" (verifyObjectFromProto tc1326 vaultProto vaultEff vaultObj (some vaultId) (some 1115932932)))
  IO.println (showRes "mainnet Blob (proto)" (verifyObjectFromProto tc1326 blobProto blobEff blobObj (some blobId) (some 1115865218)))

  -- Raw-bytes ABI positive check (both BCS mode and proto mode)
  let abiBcsReq := encodeVerifyObjectBundleRequest saved1326 compSum compSig compCon compEff compObj false (some compId) (some 1115932447)
  let abiBcsDec := decodeVerifyObjectBundleResponse (verifyObjectBundleBytes abiBcsReq)
  IO.println s!"ABI Computer (BCS): status={abiBcsDec.status} id=0x{Hex.encode abiBcsDec.obj.id} v={abiBcsDec.obj.version} ckpt={abiBcsDec.obj.checkpointSeq}"

  let abiProtoReq := encodeVerifyObjectBundleRequest saved1326 blobProto ByteArray.empty ByteArray.empty blobEff blobObj true (some blobId) none
  let abiProtoDec := decodeVerifyObjectBundleResponse (verifyObjectBundleBytes abiProtoReq)
  IO.println s!"ABI Blob (proto): status={abiProtoDec.status} id=0x{Hex.encode abiProtoDec.obj.id} v={abiProtoDec.obj.version} type={abiProtoDec.obj.typeTag}"

  -- ------------------------------------------------------------------ 4. Comprehensive Negative Tests
  -- (a) Tampered object payload bytes -> ObjectDigestMismatch
  let badObjPayload := flipBit compObj (moveObjectPayloadOffset compObj + 5) 0x01
  IO.println (showRes "neg tampered object payload" (verifyObject tc1326 compSum compSig compCon compEff badObjPayload (some compId) none))

  -- (b) Tampered object storage_rebate (last 8 bytes of Object BCS) -> ObjectDigestMismatch
  let badObjRebate := flipBit compObj (compObj.size - 2) 0x01
  IO.println (showRes "neg tampered object rebate" (verifyObject tc1326 compSum compSig compCon compEff badObjRebate (some compId) none))

  -- (c) Wrong version inside object BCS -> VersionMismatch
  let badObjVer := flipBit compObj (moveObjectVersionOffset compObj) 0x01
  IO.println (showRes "neg tampered object version" (verifyObject tc1326 compSum compSig compCon compEff badObjVer (some compId) none))

  -- (d) Wrong expectedVersion parameter -> VersionMismatch
  IO.println (showRes "neg wrong expectedVersion" (verifyObject tc1326 compSum compSig compCon compEff compObj (some compId) (some 1115932448)))

  -- (e) Wrong expectedObjectId parameter -> ObjectIdMismatch
  IO.println (showRes "neg wrong expectedObjectId" (verifyObject tc1326 compSum compSig compCon compEff compObj (some vaultId) none))

  -- (f1) Real cross-version mismatch (Vault v1115932932 paired with Computer's creation tx where Vault was v1115932447) -> VersionMismatch
  IO.println (showRes "neg cross-tx wrong version" (verifyObject tc1326 compSum compSig compCon compEff vaultObj none none))

  -- (f2) Object not in effects (Walrus Blob object paired with Computer checkpoint & effects) -> ObjectNotInEffects
  IO.println (showRes "neg object not in effects" (verifyObject tc1326 compSum compSig compCon compEff blobObj none none))

  -- (g) Tampered effects bytes -> EffectsDigestMismatch
  let badEff := flipBit compEff (compEff.size - 10) 0x01
  IO.println (showRes "neg tampered effects" (verifyObject tc1326 compSum compSig compCon badEff compObj (some compId) none))

  -- (h) Effects from another checkpoint (Vault effects + Vault object vs Computer checkpoint) -> TxNotInCheckpoint
  IO.println (showRes "neg tx not in checkpoint" (verifyObject tc1326 compSum compSig compCon vaultEff vaultObj none none))

  -- (i) Wrong effects for a tx that IS in this checkpoint (Vault effects + Computer object vs Computer checkpoint) -> EffectsDigestMismatch
  IO.println (showRes "neg wrong effects for tx in ckpt" (verifyObject tc1326 compSum compSig compCon vaultEff compObj none none))

  -- (j) Tampered checkpoint contents -> ContentDigestMismatch
  let badCon := flipBit compCon 10 0x01
  IO.println (showRes "neg tampered contents" (verifyObject tc1326 compSum compSig badCon compEff compObj (some compId) none))

  -- (k) Bad BLS certificate (flipped bit in 48-byte signature) -> BadCertificate
  let badSig := flipBit compSig 16 0x01
  IO.println (showRes "neg bad BLS signature" (verifyObject tc1326 compSum badSig compCon compEff compObj (some compId) none))

  -- (l) Bad BLS certificate (tampered checkpoint summary timestamp/field) -> BadCertificate
  let badSum := flipBit compSum 20 0x01
  IO.println (showRes "neg tampered summary" (verifyObject tc1326 badSum compSig compCon compEff compObj (some compId) none))

  -- (m) Bad BLS certificate (insufficient stake: 1 signer bitmap) -> BadCertificate
  let lowStakeSig := encodeQuorumSignInfoBcs 1326 (compSig.extract 8 56) singleSignerBitmap
  IO.println (showRes "neg insufficient stake" (verifyObject tc1326 compSum lowStakeSig compCon compEff compObj (some compId) none))

  -- (n) Wrong-epoch committee (epoch 1324 committee verifying epoch 1326 checkpoint) -> EpochMismatch
  IO.println (showRes "neg wrong-epoch committee" (verifyObject tc1324 compSum compSig compCon compEff compObj (some compId) none))

  -- (o) Corrupt / truncated BCS inputs -> ParseError
  IO.println (showRes "neg truncated object BCS" (verifyObject tc1326 compSum compSig compCon compEff (compObj.extract 0 12) none none))
  IO.println (showRes "neg truncated summary BCS" (verifyObject tc1326 (compSum.extract 0 12) compSig compCon compEff compObj none none))

  -- (p) Raw-bytes ABI negative status codes parity
  let rBadHdr := verifyObjectBundleBytes ByteArray.empty
  let rObjDig := verifyObjectBundleBytes (encodeVerifyObjectBundleRequest saved1326 compSum compSig compCon compEff badObjPayload false none none)
  let rEpoch := verifyObjectBundleBytes (encodeVerifyObjectBundleRequest tc1324.encode compSum compSig compCon compEff compObj false none none)
  IO.println s!"ABI negative codes: badHdr={rBadHdr[0]!} objDigest={rObjDig[0]!} epoch={rEpoch[0]!}"
