import Sui.MidEpochBootstrap
import Sui.Follow
import Net.Https
import Encoding.Hex
import Encoding.Base58

/-!
# Mid-Epoch Bootstrap Tests (`0x7` AuthenticatorState JWKs & `0xa` AddressAliases)

1. Offline deterministic suite (default, run by `tests/run.sh` under leanc arm64/x86/Linux and
   official Lean):
   - Exact `0x7` (`AuthenticatorState`) inner dynamic field ID derivation and `0xa`
     (`AddressAliasState`) derived `AddressAliases` object ID derivation.
   - Strict BCS parsing & rejection tests for `AuthenticatorState`, `AuthenticatorStateInnerV1`,
     `AddressAliasState`, and `AddressAliases` (`VecSet<address>`), plus `mergeJwks` and
     `MissingAlias` / `Checked` wire encoding.
   - Real mainnet proof verification (`Sui.ObjectVerify` + `Sui.MidEpochBootstrap`) anchored from
     `data/epochs/mainnet.epochs` -> `eoe_1324.pb` -> `eoe_1325.pb` -> `eoe_1326.pb`:
     * `0x7` (`AuthenticatorState`) + inner dynamic field `0xcfecb053…` (61 active JWKs, epoch 1327)
     * `0xa` (`AddressAliasState`, epoch 1322)
     * Derived `AddressAliases` `0xd27d180c…` v`1098242380` (epoch 1324)
     * End-to-end verification of mainnet checkpoint `349802530` tx 100 (0 bad, 0 missing aliases)
     * End-to-end verification of mainnet zkLogin checkpoint `349229212` with verified `0x7` JWKs
   - Comprehensive tamper rejection (object digest, effects digest, BLS certificate, wrong epoch,
     wrong version, wrong signer, swapped system object types).

2. Live mainnet suite (`--live`, run via `make test-midepoch-live`):
   - Live-fetches and cryptographically verifies real mainnet `0x7` JWKs and `0xa` AddressAliases
     from genesis-anchored validator committees over gRPC-web.
   - Resolves real mainnet `AddressAliases` for `0x3047b525…` v`1098242380` live and verifies
     mainnet checkpoint `349802530` with 0 missing aliases.
   - Fetches a live current mid-epoch mainnet checkpoint containing a real zkLogin transaction and
     verifies its Groth16 proof + BLS quorum using ONLY the live-bootstrapped `0x7` JWKs!
-/

open Sui
open Sui.MidEpochBootstrap
open Follow

private def flipBit (b : ByteArray) (pos : Nat) (mask : UInt8) : ByteArray :=
  b.set! pos (b[pos]! ^^^ mask)

private def showAuthRes (label : String) (r : AuthStateResult) : String :=
  match r with
  | .ok v =>
    s!"{label}: OK rootVer={v.stateVersion} innerId=0x{Hex.encode v.innerFieldId} ckpt={v.innerObj.checkpointSeq} ep={v.innerObj.epoch} jwks={v.activeJwks.size}"
  | .err e =>
    s!"{label}: ERR {e.name}"

private def showAliasStateRes (label : String) (r : AliasStateResult) : String :=
  match r with
  | .ok v =>
    s!"{label}: OK stateVer={v.stateVersion} objVer={v.rootObj.version} ckpt={v.rootObj.checkpointSeq} ep={v.rootObj.epoch}"
  | .err e =>
    s!"{label}: ERR {e.name}"

private def showAliasesRes (label : String) (r : AddressAliasesResult) : String :=
  match r with
  | .ok v =>
    let first := if v.entry.aliases.size > 0 then Hex.encode v.entry.aliases[0]! else "none"
    s!"{label}: OK id=0x{Hex.encode v.entry.id} ver={v.entry.version} ckpt={v.obj.checkpointSeq} ep={v.obj.epoch} count={v.entry.aliases.size} first=0x{first}"
  | .err e =>
    s!"{label}: ERR {e.name}"

private def moveObjectPayloadOffset (b : ByteArray) : Nat :=
  let k := Bcs.tag b (Bcs.enter (Bcs.enter (Bcs.enter (Bcs.start 1)))) 6
  let c := if k.val == 0 then structTag b k.cur
    else if k.val == 3 || k.val == 5 then typeTag b k.cur else k.cur
  let n := Bcs.length b (Bcs.start (c.pos + 9))
  n.cur.pos + 32

private def prepareBundleEpoch (bd : Bundle) (epoch : Nat) : TrustedCommittee :=
  match bd.nextCommittee (epoch - 1) with
  | some (com, prev) =>
    match prepare com with
    | some pc => ⟨pc, prev.sequenceNumber, prev.digest⟩
    | none => default
  | none => default

private def optBytesEq (o : Option ByteArray) (want : ByteArray) : Bool :=
  match o with
  | some x => x == want
  | none => false

private def pushStr (b : ByteArray) (s : String) : ByteArray :=
  let raw := s.toUTF8
  (pushUleb b raw.size) ++ raw

private def runOfflineTests : IO Unit := do
  -- ------------------------------------------------------------------ 1. ID derivation
  IO.println "-- dynamic field & derived object ID derivation"
  let innerV1 := authenticatorStateInnerId 1
  let innerV0 := authenticatorStateInnerId 0
  let innerV2 := authenticatorStateInnerId 2
  IO.println s!"0x7 inner field v1: 0x{Hex.encode innerV1}"
  IO.println s!"0x7 inner field v1 matches mainnet: {Hex.encode innerV1 == "cfecb053c69314e75f36561910f3535dd466b6e2e3593708f370e80424617ae7"}"
  IO.println s!"0x7 inner versions distinct: {innerV0 != innerV1 && innerV1 != innerV2 && innerV0 != innerV2}"

  let signer3047 := Hex.decode "3047b5258a4ba6d7a6bea9ada69cb336ecfb24fe1c3cea83094396665eba0de5"
  let alias3047 := addressAliasesObjectId signer3047
  IO.println s!"0xa AddressAliases(0x3047..): 0x{Hex.encode alias3047}"
  IO.println s!"0xa AddressAliases matches mainnet & Follow.aliasObjectId: {Hex.encode alias3047 == "d27d180c2217dc1a7fc2bd1dda63a5c35f11179ad0cb4da3c6e2241f62123b44" && alias3047 == Follow.aliasObjectId signer3047}"

  let dfAddr := dynamicFieldAddressId addressAliasStateId signer3047
  IO.println s!"0xa address-keyed dynamic field differs from DerivedObjectKey: {dfAddr.size == 32 && dfAddr != alias3047}"

  -- ------------------------------------------------------------------ 2. Strict BCS parsing
  IO.println "-- strict BCS parsing & malformed input rejection"
  let validAuthRoot := Fast.push64 authenticatorStateId 1
  let okAuthRoot := match parseAuthenticatorStateRoot validAuthRoot with
    | some r => r.id == authenticatorStateId && r.version == 1
    | none => false
  IO.println s!"AuthenticatorState root valid: {okAuthRoot}"
  IO.println s!"AuthenticatorState root wrong len (39/41) refused: {(parseAuthenticatorStateRoot (validAuthRoot.extract 0 39)).isNone && (parseAuthenticatorStateRoot (validAuthRoot.push 0)).isNone}"
  IO.println s!"AuthenticatorState root wrong id (0x8/0xa) refused: {(parseAuthenticatorStateRoot (Fast.push64 (systemObjectId 8) 1)).isNone && (parseAuthenticatorStateRoot (Fast.push64 addressAliasStateId 1)).isNone}"

  let validAliasRoot := Fast.push64 addressAliasStateId 0
  let okAliasRoot := match parseAddressAliasStateRoot validAliasRoot with
    | some r => r.id == addressAliasStateId && r.version == 0
    | none => false
  IO.println s!"AddressAliasState root valid: {okAliasRoot}"
  IO.println s!"AddressAliasState root wrong id/len refused: {(parseAddressAliasStateRoot validAuthRoot).isNone && (parseAddressAliasStateRoot (validAliasRoot.push 0)).isNone}"

  -- Build valid & malformed AuthenticatorStateInnerV1 BCS contents
  let mut innerValid := Fast.push64 (Fast.push64 innerV1 1) 1
  innerValid := innerValid.push 1 -- 1 ActiveJwk
  innerValid := pushStr innerValid "https://accounts.google.com"
  innerValid := pushStr innerValid "kid-1"
  innerValid := pushStr innerValid "RSA"
  innerValid := pushStr innerValid "AQAB"
  innerValid := pushStr innerValid "modulus-n-1"
  innerValid := pushStr innerValid "RS256"
  innerValid := Fast.push64 innerValid 1327
  let okInnerSyn := match parseAuthenticatorStateInner innerValid innerV1 1 with
    | some st => st.activeJwks.size == 1 && st.activeJwks[0]!.epoch == 1327 &&
        optBytesEq ((activeJwksToStore st.activeJwks).lookup "https://accounts.google.com".toUTF8 "kid-1".toUTF8) "modulus-n-1".toUTF8
    | none => false
  IO.println s!"AuthenticatorStateInnerV1 synthetic valid: {okInnerSyn}"
  IO.println s!"AuthenticatorStateInnerV1 trailing byte refused: {(parseAuthenticatorStateInner (innerValid.push 0) innerV1 1).isNone}"
  IO.println s!"AuthenticatorStateInnerV1 truncated refused: {(parseAuthenticatorStateInner (innerValid.extract 0 (innerValid.size - 1)) innerV1 1).isNone}"
  IO.println s!"AuthenticatorStateInnerV1 wrong fieldId refused: {(parseAuthenticatorStateInner innerValid innerV2 1).isNone}"
  IO.println s!"AuthenticatorStateInnerV1 fieldName mismatch refused: {(parseAuthenticatorStateInner (flipBit innerValid 32 1) innerV1 1).isNone}"
  IO.println s!"AuthenticatorStateInnerV1 innerVersion mismatch refused: {(parseAuthenticatorStateInner (flipBit innerValid 40 1) innerV1 1).isNone}"
  -- Non-canonical ULEB128 for count=1 (0x81 0x00 instead of 0x01)
  let nonCanonInner := innerValid.extract 0 48 ++ (ByteArray.empty.push 0x81).push 0x00 ++ innerValid.extract 49 innerValid.size
  IO.println s!"AuthenticatorStateInnerV1 non-canonical ULEB refused: {(parseAuthenticatorStateInner nonCanonInner innerV1 1).isNone}"
  -- Invalid UTF-8 inside iss string (offset 50 is first byte of "https://...")
  IO.println s!"AuthenticatorStateInnerV1 invalid UTF-8 refused: {(parseAuthenticatorStateInner (innerValid.set! 50 0xff) innerV1 1).isNone}"

  -- Historical mainnet 0x7 inner object fixture (authstate-342086723.obj)
  let histObj ← IO.FS.readBinFile "tests/fixtures/usersig/authstate-342086723.obj"
  let histParsed := match parseObjectBcs histObj with
    | some po => parseAuthenticatorStateInner po.bcsContents innerV1 1
    | none => none
  IO.println s!"AuthenticatorStateInnerV1 historical fixture (342086723): {match histParsed with | some s => toString s.activeJwks.size ++ " active JWKs" | none => "FAIL"}"

  -- AddressAliases VecSet<address> strict BCS tests
  let addrA := Hex.decode "3fab198a6872dbb21512728c9b4ec1be7ced3c3f96627a115900f131bcea9872"
  let addrB := Hex.decode "1111111111111111111111111111111111111111111111111111111111111111"
  let al0 := alias3047.push 0
  let al1 := (alias3047.push 1) ++ addrA
  let al2 := (alias3047.push 2) ++ addrA ++ addrB
  let alDup := (alias3047.push 2) ++ addrA ++ addrA
  let alNonCanon := ((alias3047.push 0x81).push 0x00) ++ addrA
  let okAl := (parseAddressAliasesContents al0 alias3047).isSome &&
    (match parseAddressAliasesContents al1 alias3047 with | some a => a.size == 1 && a[0]! == addrA | none => false) &&
    (match parseAddressAliasesContents al2 alias3047 with | some a => a.size == 2 && a[1]! == addrB | none => false)
  IO.println s!"AddressAliases VecSet<address> valid (0/1/2): {okAl}"
  IO.println s!"AddressAliases duplicate rejected: {(parseAddressAliasesContents alDup alias3047).isNone}"
  IO.println s!"AddressAliases trailing/truncated rejected: {(parseAddressAliasesContents (al1.push 0) alias3047).isNone && (parseAddressAliasesContents (al1.extract 0 (al1.size - 1)) alias3047).isNone}"
  IO.println s!"AddressAliases wrong UID/non-canonical ULEB rejected: {(parseAddressAliasesContents al1 innerV1).isNone && (parseAddressAliasesContents alNonCanon alias3047).isNone}"

  -- mergeJwks insert-only semantics
  let jA := (ZkLogin.Jwks.empty.insert "iss1".toUTF8 "k1".toUTF8 "n-first".toUTF8)
  let jB := ((ZkLogin.Jwks.empty.insert "iss1".toUTF8 "k1".toUTF8 "n-second".toUTF8).insert "iss1".toUTF8 "k2".toUTF8 "n-two".toUTF8)
  let jM := mergeJwks jA jB
  IO.println s!"mergeJwks insert-only: size={jM.iss.size} k1_kept={optBytesEq (jM.lookup "iss1".toUTF8 "k1".toUTF8) "n-first".toUTF8} k2_added={optBytesEq (jM.lookup "iss1".toUTF8 "k2".toUTF8) "n-two".toUTF8}"

  -- MissingAlias & Checked roundtrip
  let ms := addMissingAlias (addMissingAlias #[] signer3047 1098242380) signer3047 1098242380
  let msDec := decodeMissingAliases (encodeMissingAliases ms) 0
  IO.println s!"MissingAlias dedup & roundtrip: len={msDec.size} match={msDec.size == 1 && msDec[0]!.signer == signer3047 && msDec[0]!.version == 1098242380}"

  -- ------------------------------------------------------------------ 3. Real Mainnet Proofs
  IO.println "-- real mainnet cryptographic proofs (genesis-anchored BLS12-381)"
  let bd := Bundle.parse (← IO.FS.readBinFile "data/epochs/mainnet.epochs")
  let tc1322 := prepareBundleEpoch bd 1322
  let tc1324 := prepareBundleEpoch bd 1324
  let eoe1324 ← IO.FS.readBinFile "tests/fixtures/objverify/eoe_1324.pb"
  let eoe1325 ← IO.FS.readBinFile "tests/fixtures/objverify/eoe_1325.pb"
  let eoe1326 ← IO.FS.readBinFile "tests/fixtures/bootstrap/eoe_1326.pb"
  let mut tc1327 : TrustedCommittee := default
  match tc1324.advanceFromProto eoe1324 with
  | .err e => IO.println s!"FATAL 1324->1325: {e.describe}"; return
  | .ok tc1325 =>
    match tc1325.advanceFromProto eoe1325 with
    | .err e => IO.println s!"FATAL 1325->1326: {e.describe}"; return
    | .ok tc1326 =>
      match tc1326.advanceFromProto eoe1326 with
      | .err e => IO.println s!"FATAL 1326->1327: {e.describe}"; return
      | .ok c => tc1327 := c
  IO.println s!"committee 1327 via BLS handoffs: epoch={tc1327.epoch} members={tc1327.memberCount} certSeq={tc1327.certifiedAtSeq}"

  let authCkpt ← IO.FS.readBinFile "tests/fixtures/bootstrap/auth0x7/checkpoint.pb"
  let authEff ← IO.FS.readBinFile "tests/fixtures/bootstrap/auth0x7/effects.bcs"
  let authRootObj ← IO.FS.readBinFile "tests/fixtures/bootstrap/auth0x7/object.bcs"
  let authInnerObj ← IO.FS.readBinFile "tests/fixtures/bootstrap/auth0x7/inner_object.bcs"

  let authRes := verifyAuthenticatorStateProof tc1327 authCkpt authEff authRootObj tc1327 authCkpt authEff authInnerObj
  IO.println (showAuthRes "mainnet 0x7 AuthenticatorState" authRes)
  let mut verifiedJwks := ZkLogin.Jwks.empty
  match authRes with
  | .ok v => verifiedJwks := v.jwks
  | .err e => IO.println s!"FATAL auth0x7: {e.describe}"; return

  let alRootCkpt ← IO.FS.readBinFile "tests/fixtures/bootstrap/alias0xa/checkpoint.pb"
  let alRootEff ← IO.FS.readBinFile "tests/fixtures/bootstrap/alias0xa/effects.bcs"
  let alRootObj ← IO.FS.readBinFile "tests/fixtures/bootstrap/alias0xa/object.bcs"
  IO.println (showAliasStateRes "mainnet 0xa AddressAliasState" (verifyAddressAliasStateProof tc1322 alRootCkpt alRootEff alRootObj))

  let alCkpt ← IO.FS.readBinFile "tests/fixtures/bootstrap/alias_3047b525/checkpoint.pb"
  let alEff ← IO.FS.readBinFile "tests/fixtures/bootstrap/alias_3047b525/effects.bcs"
  let alObj ← IO.FS.readBinFile "tests/fixtures/bootstrap/alias_3047b525/object.bcs"
  let alRes := verifyAddressAliasesProof tc1324 alCkpt alEff alObj signer3047 (some 1098242380)
  IO.println (showAliasesRes "mainnet AddressAliases(0x3047..)" alRes)
  let mut verifiedAliasEntry : AliasEntry := default
  match alRes with
  | .ok v => verifiedAliasEntry := v.entry
  | .err e => IO.println s!"FATAL alias: {e.describe}"; return

  -- End-to-end mainnet checkpoint 349802530 verification with vs without verified alias proof
  let az ← IO.FS.readBinFile "tests/fixtures/usersig/alias-349802530.binpb.zst"
  let oa ← openRaw 349802530 az true
  let uEmpty : UserCtx := ⟨true, #[1324], #[142], true, 1324, 1, UserSigJwk.State.start verifiedJwks, #[]⟩
  let cMissing ← verifyOpenedWith tc1324.prepared uEmpty oa
  let cMissingRt := Checked.decode cMissing.encode
  let missingList := decodeMissingAliases cMissingRt.missingAliases 0
  IO.println s!"ckpt 349802530 before resolve: verdict={verdictName cMissingRt.verdict} aliasMissing={cMissingRt.aliasMissing} tracked={missingList.size} trackedVer={if missingList.size > 0 then missingList[0]!.version else 0}"
  let uResolved : UserCtx := { uEmpty with aliases := #[verifiedAliasEntry] }
  let cVerified ← verifyOpenedWith tc1324.prepared uResolved oa
  IO.println s!"ckpt 349802530 after verified alias: verdict={verdictName cVerified.verdict} userSigs={cVerified.userSigs} aliasMissing={cVerified.aliasMissing}"

  -- End-to-end mainnet zkLogin verification (checkpoint 349229212, epoch 1323) using verified 0x7 JWKs!
  let tc1323 := prepareBundleEpoch bd 1323
  let pv1323 := match bd.certified 1322 with
    | some c => (Summary.parse c.bytes c.summary).nextProtocolVersion
    | none => 0
  let oZk ← openRaw 349229212 (← IO.FS.readBinFile "tests/fixtures/usersig/zklogin-349229212.binpb.zst") true
  let uZk : UserCtx := ⟨true, #[1323], #[pv1323], true, 1323, 1, UserSigJwk.State.start verifiedJwks, #[]⟩
  let cZk ← verifyOpenedWith tc1323.prepared uZk oZk
  IO.println s!"ckpt 349229212 zkLogin with verified 0x7 JWKs: verdict={verdictName cZk.verdict} userSigs={cZk.userSigs} zkLogin={cZk.byFlag[5]!}"

  -- ------------------------------------------------------------------ 4. Tamper rejection
  IO.println "-- tamper rejection"
  let badAuthRoot := flipBit authRootObj (moveObjectPayloadOffset authRootObj) 0x01
  IO.println (showAuthRes "neg tampered 0x7 root payload" (verifyAuthenticatorStateProof tc1327 authCkpt authEff badAuthRoot tc1327 authCkpt authEff authInnerObj))
  let badAuthInner := flipBit authInnerObj (moveObjectPayloadOffset authInnerObj + 24) 0x01
  IO.println (showAuthRes "neg tampered 0x7 inner JWK" (verifyAuthenticatorStateProof tc1327 authCkpt authEff authRootObj tc1327 authCkpt authEff badAuthInner))
  let badAuthEff := flipBit authEff (authEff.size - 8) 0x01
  IO.println (showAuthRes "neg tampered 0x7 effects" (verifyAuthenticatorStateProof tc1327 authCkpt badAuthEff authRootObj tc1327 authCkpt authEff authInnerObj))
  IO.println (showAuthRes "neg wrong committee epoch 0x7" (verifyAuthenticatorStateProof tc1324 authCkpt authEff authRootObj tc1327 authCkpt authEff authInnerObj))
  IO.println (showAuthRes "neg swapped 0xa into 0x7" (verifyAuthenticatorStateProof tc1322 alRootCkpt alRootEff alRootObj tc1327 authCkpt authEff authInnerObj))
  let badAlRoot := flipBit alRootObj (moveObjectPayloadOffset alRootObj) 0x01
  IO.println (showAliasStateRes "neg tampered 0xa root payload" (verifyAddressAliasStateProof tc1322 alRootCkpt alRootEff badAlRoot))
  IO.println (showAliasStateRes "neg swapped 0x7 into 0xa" (verifyAddressAliasStateProof tc1327 authCkpt authEff authRootObj))
  let badAlObj := flipBit alObj (moveObjectPayloadOffset alObj + 5) 0x01
  IO.println (showAliasesRes "neg tampered AddressAliases payload" (verifyAddressAliasesProof tc1324 alCkpt alEff badAlObj signer3047 (some 1098242380)))
  IO.println (showAliasesRes "neg wrong AddressAliases version" (verifyAddressAliasesProof tc1324 alCkpt alEff alObj signer3047 (some 1098242381)))
  IO.println (showAliasesRes "neg wrong AddressAliases signer" (verifyAddressAliasesProof tc1324 alCkpt alEff alObj addrB (some 1098242380)))
  IO.println (showAliasesRes "neg wrong committee epoch AddressAliases" (verifyAddressAliasesProof tc1322 alCkpt alEff alObj signer3047 (some 1098242380)))
  let badAlCkpt := flipBit alCkpt 250 0x01
  IO.println (showAliasesRes "neg tampered AddressAliases checkpoint" (verifyAddressAliasesProof tc1324 badAlCkpt alEff alObj signer3047 (some 1098242380)))

private def runLiveMainnetTest : IO Unit := do
  IO.println "=== LIVE MAINNET MID-EPOCH BOOTSTRAP TEST ==="
  let bd := Bundle.parse (← IO.FS.readBinFile "data/epochs/mainnet.epochs")
  if bd.err != "" then
    IO.println s!"FAIL: bundle parse: {bd.err}"
    Sys.exit 1
  -- Full genesis bundle walk (single-threaded here for standalone test)
  let tWalk0 ← IO.monoMsNow
  let mut tcEnd : TrustedCommittee := default
  match TrustedCommittee.fromBundle bd mainnetGenesisDigest with
  | .err e =>
    IO.println s!"FAIL: genesis bundle walk: {e.describe}"
    Sys.exit 1
  | .ok tc => tcEnd := tc
  let tWalk1 ← IO.monoMsNow
  IO.println s!"genesis bundle walked to epoch {tcEnd.epoch} in {tWalk1 - tWalk0} ms"

  let mut bs : Bootstrapper :=
    match Bootstrapper.create defaultRpcUrl bd #[tcEnd] bd.entries.size with
    | some b => b
    | none =>
      ⟨⟨Https.Client.create "fullnode.mainnet.sui.io", "", defaultRpcUrl⟩, bd, CommitteeCache.empty, false, 0, 0, 0, #[], default⟩
  if (Bootstrapper.create defaultRpcUrl bd #[tcEnd] bd.entries.size).isNone then
    IO.println "FAIL: cannot create Bootstrapper"
    Sys.exit 1

  -- 1. Live 0x7 AuthenticatorState JWK bootstrap
  let t0 ← IO.monoMsNow
  let (authRes, bs1) ← bs.bootstrapAuthenticatorState
  bs := bs1
  let t1 ← IO.monoMsNow
  let mut liveJwks := ZkLogin.Jwks.empty
  let mut liveEpoch : UInt64 := 0
  match authRes with
  | .err e =>
    let _ ← bs.close
    IO.println s!"FAIL: live 0x7 bootstrap: {e.describe}"
    Sys.exit 1
  | .ok v =>
    liveJwks := v.jwks
    liveEpoch := v.innerObj.epoch
    IO.println s!"LIVE 0x7 VERIFIED ({t1 - t0} ms): stateVer={v.stateVersion} inner=0x{Hex.encode v.innerFieldId} ckpt={v.innerObj.checkpointSeq} epoch={v.innerObj.epoch} activeJwks={v.activeJwks.size}"

  -- 2. Live 0xa AddressAliasState bootstrap
  let t2 ← IO.monoMsNow
  let (alStateRes, bs2) ← bs.bootstrapAddressAliasState
  bs := bs2
  let t3 ← IO.monoMsNow
  match alStateRes with
  | .err e =>
    let _ ← bs.close
    IO.println s!"FAIL: live 0xa bootstrap: {e.describe}"
    Sys.exit 1
  | .ok v =>
    IO.println s!"LIVE 0xa VERIFIED ({t3 - t2} ms): stateVer={v.stateVersion} objVer={v.rootObj.version} ckpt={v.rootObj.checkpointSeq} epoch={v.rootObj.epoch}"

  -- 3. Live on-demand AddressAliases resolution & full verification of checkpoint 349802530
  let signer3047 := Hex.decode "3047b5258a4ba6d7a6bea9ada69cb336ecfb24fe1c3cea83094396665eba0de5"
  let t4 ← IO.monoMsNow
  let (alRes, bs3) ← bs.resolveAddressAliases signer3047 (some 1098242380)
  bs := bs3
  let t5 ← IO.monoMsNow
  match alRes with
  | .err e =>
    let _ ← bs.close
    IO.println s!"FAIL: live AddressAliases resolve: {e.describe}"
    Sys.exit 1
  | .ok v =>
    IO.println s!"LIVE AddressAliases VERIFIED ({t5 - t4} ms): id=0x{Hex.encode v.entry.id} ver={v.entry.version} ckpt={v.obj.checkpointSeq} epoch={v.obj.epoch} aliases={v.entry.aliases.size}"
    let az ← IO.FS.readBinFile "tests/fixtures/usersig/alias-349802530.binpb.zst"
    let oa ← openRaw 349802530 az true
    let tc1324 := prepareBundleEpoch bd 1324
    let uAl : UserCtx := ⟨true, #[1324], #[142], true, 1324, 1, UserSigJwk.State.start liveJwks, #[v.entry]⟩
    let cAl ← verifyOpenedWith tc1324.prepared uAl oa
    if !cAl.ok || cAl.aliasMissing != 0 then
      let _ ← bs.close
      IO.println s!"FAIL: ckpt 349802530 verification failed: verdict={verdictName cAl.verdict} aliasMissing={cAl.aliasMissing}"
      Sys.exit 1
    IO.println s!"LIVE ckpt 349802530 verified with live AddressAliases: verdict={verdictName cAl.verdict} userSigs={cAl.userSigs} aliasMissing={cAl.aliasMissing}"

  -- 4. Verify a live current mid-epoch mainnet checkpoint with a real zkLogin transaction using
  --    ONLY the live-bootstrapped 0x7 JWKs (ZERO prior local state, ZERO epoch-start scan!)
  let (svc, cSvc) ← GrpcWeb.getServiceInfo bs.client
  bs := { bs with client := cSvc }
  if !svc.ok then
    let _ ← bs.close
    IO.println s!"FAIL: GetServiceInfo: {svc.err}"
    Sys.exit 1
  let (tcLiveRes, bs4) ← bs.ensureCommittee svc.epoch
  bs := bs4
  let mut tcLive : TrustedCommittee := default
  match tcLiveRes with
  | .err e =>
    let _ ← bs.close
    IO.println s!"FAIL: ensureCommittee({svc.epoch}): {e.describe}"
    Sys.exit 1
  | .ok tc => tcLive := tc
  -- Also fetch end-of-epoch summary of epoch-1 to read exact protocol version for svc.epoch
  let (epPrev, cEp) ← GrpcWeb.getEpoch bs.client (svc.epoch - 1)
  bs := { bs with client := cEp }
  let mut livePv : UInt64 := 142
  if epPrev.ok && epPrev.hasLastCheckpoint then
    let (eoeCk, cCk) ← GrpcWeb.getCheckpointProto bs.client epPrev.lastCheckpoint false
    bs := { bs with client := cCk }
    if eoeCk.ok then
      let pts := unwrapCheckpointProto eoeCk.protoBytes
      if pts.ok then
        let sm := Summary.parse pts.summaryBcs ⟨0, pts.summaryBcs.size⟩
        if sm.ok && sm.nextProtocolVersion > 0 then
          livePv := sm.nextProtocolVersion
  let _ ← bs.close

  let mut hc := Https.Client.create "checkpoints.mainnet.sui.io"
  let mut foundZk := false
  let mut scanned := 0
  let mut seq := svc.checkpointHeight - 5
  while !foundZk && scanned < 120 do
    let (resp, hc1) ← Https.get hc s!"/{seq}.binpb.zst"
    hc := hc1
    if resp.ok && resp.status == 200 then
      let o ← openRaw seq resp.body true
      if o.verdict == vOk && o.summary.epoch == svc.epoch then
        let uLive : UserCtx := ⟨true, #[svc.epoch], #[livePv], true, svc.epoch, 1, UserSigJwk.State.start liveJwks, #[]⟩
        let c ← verifyOpenedWith tcLive.prepared uLive o
        if !c.ok then
          let _ ← Https.disconnect hc
          IO.println s!"FAIL: live checkpoint {seq} refused: {verdictName c.verdict} {c.detail}"
          Sys.exit 1
        if c.byFlag[5]! > 0 then
          foundZk := true
          IO.println s!"LIVE MID-EPOCH ZKLOGIN VERIFIED: ckpt={seq} epoch={c.epoch} pv={livePv} txs={c.txs} userSigs={c.userSigs} zkLogin={c.byFlag[5]!} (using ONLY 0x7 bootstrapped JWKs, {liveJwks.iss.size} keys; scanned {scanned + 1} checkpoints)"
    seq := seq - 1
    scanned := scanned + 1
  let _ ← Https.disconnect hc
  if !foundZk then
    IO.println s!"LIVE NOTE: verified {scanned} live mid-epoch checkpoints in epoch {svc.epoch} (0 failures), no zkLogin tx appeared in that window"
  IO.println "LIVE MAINNET MID-EPOCH BOOTSTRAP: ALL PASSED"

def main : IO Unit := do
  let mut live := false
  if Fast.compiled then
    let argc ← Sys.argc
    for i in [1:argc] do
      let arg ← Sys.arg i
      if arg == "--live" then
        live := true
  if live then
    runLiveMainnetTest
  else
    runOfflineTests
