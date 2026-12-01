import Sui.ObjectVerify
import Sui.Follow
import Net.GrpcWeb
import Encoding.Hex
import Encoding.Base58

/-!
# Cryptographically Verified Mid-Epoch Bootstrap (`0x7` JWKs & `0xa` AddressAliases)

Eliminates the "mid-epoch JWKs & pre-startup AddressAliases" gap when starting `leansui follow` or
`leansui checkpoint` mid-epoch with zero prior local state:

1. **Verified `0x7` (`AuthenticatorState`) JWK Bootstrap:**
   - Fetches Sui system object `0x0000...0007` (`0x2::authenticator_state::AuthenticatorState`) and
     cryptographically verifies it via `Sui.ObjectVerify` (genesis-anchored BLS12-381 quorum
     certificate → `CheckpointContents` → `TransactionEffects` → `Object` digest & owner).
   - Strictly parses `AuthenticatorState { id: UID, version: u64 }` in BCS.
   - Derives the exact inner dynamic field object ID:
     `Blake2b256(0xf0 || 0x00..07 || u64le(8) || u64le(version) || 0x02)`
     (`0x02` = `BCS(TypeTag::U64)`).
   - Fetches and cryptographically verifies that dynamic field object via `Sui.ObjectVerify`,
     checking its `ObjectOwner(0x7)` ownership and exact type
     `0x2::dynamic_field::Field<u64, 0x2::authenticator_state::AuthenticatorStateInner>`.
   - Strictly parses `Field<u64, AuthenticatorStateInner>` (`AuthenticatorStateInnerV1 { version,
     active_jwks: Vec<ActiveJwk> }`) in BCS (exact byte consumption, canonical ULEB128, valid UTF-8)
     and loads every `ActiveJwk` into `ZkLogin.Jwks` before the first mid-epoch checkpoint is
     verified.

2. **Verified `0xa` (`AddressAliasState`) Bootstrap & On-Demand `AddressAliases` Resolution:**
   - On Sui mainnet, `0x0000...000a` is `0x2::address_alias::AddressAliasState` (note: `0x0000...0008`
     is `0x2::random::Random`). Each account's `AddressAliases` object is a derived object under
     `0xa` keyed by `DerivedObjectKey<0x2::address_alias::AliasKey>(signer_address)`:
     `Blake2b256(0xf0 || 0x00..0a || u64le(32) || signer_address || BCS(TypeTag))`.
   - Fetches and verifies `0xa` via `Sui.ObjectVerify` and strictly parses
     `AddressAliasState { id: UID, version: u64 }`.
   - On demand for any signer whose `CheckpointContentsV2` pins an `AddressAliases` version not yet
     in the follower's in-memory alias cache, derives the exact derived object ID for `(0xa, signer)`,
     fetches that object at the exact pinned version, cryptographically verifies it against a
     BLS12-381 certified checkpoint via `Sui.ObjectVerify` (enforcing exact object ID, exact
     version, type `0x2::address_alias::AddressAliases`, and owner matching `signer`), strictly
     parses `AddressAliases { id: UID, aliases: VecSet<address> }` (rejecting duplicates and
     trailing bytes), caches it, and returns the verified `Follow.AliasEntry` + raw `Object` BCS.

Every pure parsing and verification function has zero network I/O and runs identically under
`leanc` (native / wasm32) and official Lean. Any tampered or unverified proof is refused cleanly.
-/

namespace Sui
namespace MidEpochBootstrap

open Bcs

-- ------------------------------------------------------------------ constants & IDs

def defaultRpcUrl : String := "https://fullnode.mainnet.sui.io"

def suiFrameworkHex : String :=
  "0000000000000000000000000000000000000000000000000000000000000002"

def authenticatorStateTypeTag : String :=
  s!"0x{suiFrameworkHex}::authenticator_state::AuthenticatorState"

def authenticatorStateInnerFieldTypeTag : String :=
  s!"0x{suiFrameworkHex}::dynamic_field::Field<u64, 0x{suiFrameworkHex}::authenticator_state::AuthenticatorStateInner>"

def addressAliasStateTypeTag : String :=
  s!"0x{suiFrameworkHex}::address_alias::AddressAliasState"

def addressAliasesTypeTag : String :=
  s!"0x{suiFrameworkHex}::address_alias::AddressAliases"

/-- Short Sui system object ID: 31 zero bytes followed by `last`. -/
def systemObjectId (last : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for _ in [0:31] do
    b := b.push 0
  return b.push last

/-- `0x0000...0002` (`sui` framework package address). -/
def frameworkAddress : ByteArray := systemObjectId 0x02

/-- `0x0000...0007` (`0x2::authenticator_state::AuthenticatorState`). -/
def authenticatorStateId : ByteArray := systemObjectId 0x07

/-- `0x0000...000a` (`0x2::address_alias::AddressAliasState`). -/
def addressAliasStateId : ByteArray := systemObjectId 0x0a

private def pushBcsStr (b : ByteArray) (s : String) : ByteArray :=
  let raw := s.toUTF8
  (pushUleb b raw.size) ++ raw

/-- Sui dynamic field / derived object ID derivation:
`Blake2b256(0xf0 || parent(32) || u64le(key.size) || key || keyTypeTagBcs)`. -/
def dynamicFieldId (parent key keyTypeTagBcs : ByteArray) : ByteArray :=
  let pre := ByteArray.emptyWithCapacity (1 + parent.size + 8 + key.size + keyTypeTagBcs.size)
  let pre := pre.push 0xf0 ++ parent
  let pre := Fast.push64 pre key.size.toUInt64 ++ key ++ keyTypeTagBcs
  Blake2b.hash256 pre

/-- Dynamic field ID for a `u64` key under `parent`:
`Blake2b256(0xf0 || parent || u64le(8) || u64le(key) || 0x02)` (`TypeTag::U64 = 0x02`). -/
def dynamicFieldU64Id (parent : ByteArray) (key : UInt64) : ByteArray :=
  dynamicFieldId parent (Fast.push64 (ByteArray.emptyWithCapacity 8) key) (ByteArray.empty.push 2)

/-- Dynamic field ID for an `address` key under `parent`:
`Blake2b256(0xf0 || parent || u64le(32) || addr || 0x04)` (`TypeTag::Address = 0x04`). -/
def dynamicFieldAddressId (parent addr : ByteArray) : ByteArray :=
  dynamicFieldId parent addr (ByteArray.empty.push 4)

/-- Exact inner dynamic field ID of `0x7` (`AuthenticatorState`) for inner state `version`:
`Blake2b256(0xf0 || 0x00..07 || u64le(8) || u64le(version) || type_tag(u64))`. -/
def authenticatorStateInnerId (version : UInt64) : ByteArray :=
  dynamicFieldU64Id authenticatorStateId version

/-- BCS of `TypeTag::Struct(0x2::derived_object::DerivedObjectKey<0x2::address_alias::AliasKey>)`. -/
def derivedAliasKeyTypeTagBcs : ByteArray := Id.run do
  -- TypeTag::Struct (tag 7), address 0x2, module "derived_object", name "DerivedObjectKey"
  let mut t := (ByteArray.emptyWithCapacity 128).push 7 ++ frameworkAddress
  t := pushBcsStr (pushBcsStr t "derived_object") "DerivedObjectKey"
  -- 1 type arg: TypeTag::Struct (tag 7), address 0x2, module "address_alias", name "AliasKey", 0 type args
  t := (t.push 1).push 7 ++ frameworkAddress
  t := (pushBcsStr (pushBcsStr t "address_alias") "AliasKey").push 0
  return t

/-- Derived `AddressAliases` object ID under `parent` (normally `0xa`) for `signerAddr` (32 bytes):
`Blake2b256(0xf0 || parent || u64le(32) || signerAddr || BCS(TypeTag::Struct(DerivedObjectKey<AliasKey>)))`. -/
def addressAliasesObjectIdWithParent (parent signerAddr : ByteArray) : ByteArray :=
  dynamicFieldId parent signerAddr derivedAliasKeyTypeTagBcs

/-- Canonical mainnet `AddressAliases` object ID for `signerAddr` under `0xa`
(identical to `sui-types::address_aliases_object_id` and `Follow.aliasObjectId`). -/
def addressAliasesObjectId (signerAddr : ByteArray) : ByteArray :=
  addressAliasesObjectIdWithParent addressAliasStateId signerAddr

-- ------------------------------------------------------------------ error & result types

inductive BootstrapError where
  | verifyError (stage : String) (err : ObjectVerifyError)
  | unexpectedType (stage expected actual : String)
  | unexpectedOwner (stage detail : String)
  | badBcsLayout (stage detail : String)
  | versionMismatch (stage expected actual : UInt64)
  | rpcError (stage detail : String)
  | committeeError (detail : String)
  deriving Inhabited

def BootstrapError.isCryptoRefusal (e : BootstrapError) : Bool :=
  match e with
  | .rpcError _ _ => false
  | _ => true

def BootstrapError.name (e : BootstrapError) : String :=
  match e with
  | .verifyError _ ve => s!"VerifyError({ve.name})"
  | .unexpectedType _ _ _ => "UnexpectedType"
  | .unexpectedOwner _ _ => "UnexpectedOwner"
  | .badBcsLayout _ _ => "BadBcsLayout"
  | .versionMismatch _ _ _ => "VersionMismatch"
  | .rpcError _ _ => "RpcError"
  | .committeeError _ => "CommitteeError"

def BootstrapError.describe (e : BootstrapError) : String :=
  match e with
  | .verifyError st ve => s!"{st}: {ve.describe}"
  | .unexpectedType st exp act => s!"{st}: unexpected Move type (expected {exp}, got {act})"
  | .unexpectedOwner st det => s!"{st}: unexpected owner ({det})"
  | .badBcsLayout st det => s!"{st}: invalid BCS layout ({det})"
  | .versionMismatch st exp act => s!"{st}: version mismatch (expected {exp}, got {act})"
  | .rpcError st det => s!"{st}: RPC error ({det})"
  | .committeeError det => s!"committee error: {det}"

/-- One `0x2::authenticator_state::ActiveJwk` entry parsed strictly from BCS. -/
structure ActiveJwk where
  iss : ByteArray
  kid : ByteArray
  kty : ByteArray
  e : ByteArray
  n : ByteArray
  alg : ByteArray
  epoch : UInt64
  deriving Inhabited

/-- Cryptographically verified `0x7` (`AuthenticatorState`) + inner dynamic field JWKs. -/
structure VerifiedAuthenticatorState where
  rootObj : VerifiedObject
  rootObjectBcs : ByteArray
  innerObj : VerifiedObject
  innerObjectBcs : ByteArray
  stateVersion : UInt64
  innerFieldId : ByteArray
  activeJwks : Array ActiveJwk
  jwks : ZkLogin.Jwks
  deriving Inhabited

/-- Cryptographically verified `0xa` (`AddressAliasState`) root object. -/
structure VerifiedAddressAliasState where
  rootObj : VerifiedObject
  rootObjectBcs : ByteArray
  stateVersion : UInt64
  deriving Inhabited

/-- Cryptographically verified `AddressAliases` derived object for one signer. -/
structure VerifiedAddressAliases where
  obj : VerifiedObject
  rawObjectBcs : ByteArray
  signer : ByteArray
  entry : Follow.AliasEntry
  deriving Inhabited

inductive AuthStateResult where
  | ok (val : VerifiedAuthenticatorState)
  | err (reason : BootstrapError)
  deriving Inhabited

def AuthStateResult.isOk (r : AuthStateResult) : Bool :=
  match r with
  | .ok _ => true
  | .err _ => false

inductive AliasStateResult where
  | ok (val : VerifiedAddressAliasState)
  | err (reason : BootstrapError)
  deriving Inhabited

def AliasStateResult.isOk (r : AliasStateResult) : Bool :=
  match r with
  | .ok _ => true
  | .err _ => false

inductive AddressAliasesResult where
  | ok (val : VerifiedAddressAliases)
  | err (reason : BootstrapError)
  deriving Inhabited

def AddressAliasesResult.isOk (r : AddressAliasesResult) : Bool :=
  match r with
  | .ok _ => true
  | .err _ => false

inductive CommitteeEnsureResult where
  | ok (committee : TrustedCommittee)
  | err (reason : BootstrapError)
  deriving Inhabited

private inductive ProofMaterialsResult where
  | ok (tc : TrustedCommittee) (ckptProto effectsBcs objBcs : ByteArray)
  | err (reason : BootstrapError)
  deriving Inhabited

-- ------------------------------------------------------------------ strict BCS parsers

/-- `0x2::authenticator_state::AuthenticatorState { id: UID, version: u64 }`. -/
structure AuthenticatorStateRoot where
  id : ByteArray
  version : UInt64
  deriving Inhabited

/-- Strictly parses `0x7` (`AuthenticatorState`) Move object contents (must be exactly 40 bytes,
with `id == 0x00..07`). -/
def parseAuthenticatorStateRoot (contents : ByteArray) : Option AuthenticatorStateRoot :=
  if contents.size != 40 then none
  else
    let id := contents.extract 0 32
    if id != authenticatorStateId then none
    else some ⟨id, u64At contents 32⟩

/-- `0x2::dynamic_field::Field<u64, 0x2::authenticator_state::AuthenticatorStateInner>`. -/
structure AuthenticatorStateInner where
  fieldId : ByteArray
  fieldName : UInt64
  innerVersion : UInt64
  activeJwks : Array ActiveJwk
  deriving Inhabited

private def readUtf8Field (b : ByteArray) (c0 : Cur) : Option (ByteArray × Cur) :=
  let l := length b c0
  if l.cur.err != 0 then none
  else
    let d := take b l.cur l.val
    if d.err != 0 then none
    else if !(utf8Valid b l.cur.pos d.pos) then none
    else some (b.extract l.cur.pos d.pos, d)

/-- Strictly parses `Field<u64, AuthenticatorStateInner>` Move object contents:
`field_id (32B) || name (u64 LE) || inner_version (u64 LE) || Vec<ActiveJwk>`.
Checks exact `fieldId`, exact `fieldName == expectedVersion`, `innerVersion == expectedVersion`,
canonical ULEB128 lengths, valid UTF-8 on all six JWK string fields, and zero trailing bytes. -/
def parseAuthenticatorStateInner (contents expectedFieldId : ByteArray) (expectedVersion : UInt64) :
    Option AuthenticatorStateInner := Id.run do
  if expectedFieldId.size != 32 || contents.size < 48 then
    return none
  let fid := contents.extract 0 32
  if fid != expectedFieldId then
    return none
  let fname := u64At contents 32
  let iver := u64At contents 40
  if fname != expectedVersion || iver != expectedVersion then
    return none
  let nLen := length contents (start 48)
  if nLen.cur.err != 0 then
    return none
  let mut c := nLen.cur
  let mut out : Array ActiveJwk := Array.emptyWithCapacity nLen.val
  for _ in [0:nLen.val] do
    let mut strs : Array ByteArray := Array.emptyWithCapacity 6
    for _ in [0:6] do
      match readUtf8Field contents c with
      | none => return none
      | some (s, cNext) =>
        strs := strs.push s
        c := cNext
    if c.pos + 8 > contents.size then
      return none
    let ep := u64At contents c.pos
    c := take contents c 8
    if c.err != 0 then
      return none
    out := out.push ⟨strs[0]!, strs[1]!, strs[2]!, strs[3]!, strs[4]!, strs[5]!, ep⟩
  if c.err != 0 || c.pos != contents.size then
    return none
  return some ⟨fid, fname, iver, out⟩

/-- Converts parsed `ActiveJwk` entries into `ZkLogin.Jwks` (insert-only, first key per `(iss, kid)` wins). -/
def activeJwksToStore (entries : Array ActiveJwk) : ZkLogin.Jwks := Id.run do
  let mut out := ZkLogin.Jwks.empty
  for j in entries do
    out := out.insert j.iss j.kid j.n
  return out

/-- Merges `extra` into `base` with insert-only semantics (existing `(iss, kid)` in `base` kept). -/
def mergeJwks (base extra : ZkLogin.Jwks) : ZkLogin.Jwks := Id.run do
  let mut out := base
  for i in [0:extra.iss.size] do
    out := out.insert extra.iss[i]! extra.kid[i]! extra.n[i]!
  return out

/-- `0x2::address_alias::AddressAliasState { id: UID, version: u64 }`. -/
structure AddressAliasStateRoot where
  id : ByteArray
  version : UInt64
  deriving Inhabited

/-- Strictly parses `0xa` (`AddressAliasState`) Move object contents (must be exactly 40 bytes,
with `id == 0x00..0a`). -/
def parseAddressAliasStateRoot (contents : ByteArray) : Option AddressAliasStateRoot :=
  if contents.size != 40 then none
  else
    let id := contents.extract 0 32
    if id != addressAliasStateId then none
    else some ⟨id, u64At contents 32⟩

/-- Strictly parses `0x2::address_alias::AddressAliases { id: UID, aliases: VecSet<address> }`:
`id (32B) || uleb128(count) || count * address(32B)`.
Enforces `id == expectedObjectId`, canonical ULEB128, exact byte consumption (no trailing bytes),
and uniqueness of addresses in the `VecSet<address>`. -/
def parseAddressAliasesContents (contents expectedObjectId : ByteArray) : Option (Array ByteArray) := Id.run do
  if expectedObjectId.size != 32 || contents.size < 33 then
    return none
  let oid := contents.extract 0 32
  if oid != expectedObjectId then
    return none
  let k := length contents (start 32)
  if k.cur.err != 0 then
    return none
  let startOff := k.cur.pos
  if k.val > (contents.size - startOff) / 32 then
    return none
  if startOff + k.val * 32 != contents.size then
    return none
  let mut aliases : Array ByteArray := Array.emptyWithCapacity k.val
  for i in [0:k.val] do
    let a := contents.extract (startOff + 32 * i) (startOff + 32 * i + 32)
    -- VecSet<address> invariant: all entries are distinct
    for prev in aliases do
      if prev == a then
        return none
    aliases := aliases.push a
  return some aliases

-- ------------------------------------------------------------------ pure cryptographic proof verifiers

/-- Pure cryptographic verification of `0x7` (`AuthenticatorState`) and its inner dynamic field
`Field<u64, AuthenticatorStateInner>` against BLS12-381 certified checkpoints via `Sui.ObjectVerify`.
Accepts `GetCheckpointResponse` / `Checkpoint` protobuf bytes for both proofs. -/
def verifyAuthenticatorStateProof
    (tcRoot : TrustedCommittee) (rootCkptProto rootEffectsBcs rootObjBcs : ByteArray)
    (tcInner : TrustedCommittee) (innerCkptProto innerEffectsBcs innerObjBcs : ByteArray) :
    AuthStateResult := Id.run do
  -- 1. Cryptographically verify 0x7 root object
  let mut rootObj : VerifiedObject := default
  match verifyObjectFromProto tcRoot rootCkptProto rootEffectsBcs rootObjBcs (some authenticatorStateId) none with
  | .err e => return .err (.verifyError "0x7 AuthenticatorState" e)
  | .ok v => rootObj := v
  if rootObj.typeTag != authenticatorStateTypeTag then
    return .err (.unexpectedType "0x7 AuthenticatorState" authenticatorStateTypeTag rootObj.typeTag)
  match rootObj.owner with
  | .shared _ => pure ()
  | other => return .err (.unexpectedOwner "0x7 AuthenticatorState" s!"expected Shared, got {other.describe}")
  let mut rootParsed : AuthenticatorStateRoot := default
  match parseAuthenticatorStateRoot rootObj.bcsContents with
  | none => return .err (.badBcsLayout "0x7 AuthenticatorState" "expected 40-byte { id: 0x7, version: u64 }")
  | some r => rootParsed := r

  -- 2. Derive exact inner dynamic field ID and cryptographically verify it
  let fieldId := authenticatorStateInnerId rootParsed.version
  let mut innerObj : VerifiedObject := default
  match verifyObjectFromProto tcInner innerCkptProto innerEffectsBcs innerObjBcs (some fieldId) none with
  | .err e => return .err (.verifyError "0x7 AuthenticatorStateInner field" e)
  | .ok v => innerObj := v
  if innerObj.typeTag != authenticatorStateInnerFieldTypeTag then
    return .err (.unexpectedType "0x7 AuthenticatorStateInner field" authenticatorStateInnerFieldTypeTag innerObj.typeTag)
  match innerObj.owner with
  | .objectOwner parent =>
    if parent != authenticatorStateId then
      return .err (.unexpectedOwner "0x7 AuthenticatorStateInner field" s!"expected ObjectOwner(0x7), got ObjectOwner(0x{Hex.encode parent})")
  | other => return .err (.unexpectedOwner "0x7 AuthenticatorStateInner field" s!"expected ObjectOwner(0x7), got {other.describe}")

  -- 3. Strictly parse Field<u64, AuthenticatorStateInner> BCS contents
  match parseAuthenticatorStateInner innerObj.bcsContents fieldId rootParsed.version with
  | none => return .err (.badBcsLayout "0x7 AuthenticatorStateInner field" "malformed Field<u64, AuthenticatorStateInner> BCS")
  | some inner =>
    let jwks := activeJwksToStore inner.activeJwks
    return .ok ⟨rootObj, rootObjBcs, innerObj, innerObjBcs, rootParsed.version, fieldId, inner.activeJwks, jwks⟩

/-- Pure cryptographic verification of `0xa` (`AddressAliasState`) root object against a BLS12-381
certified checkpoint via `Sui.ObjectVerify`. -/
def verifyAddressAliasStateProof
    (tcRoot : TrustedCommittee) (rootCkptProto rootEffectsBcs rootObjBcs : ByteArray) :
    AliasStateResult := Id.run do
  let mut rootObj : VerifiedObject := default
  match verifyObjectFromProto tcRoot rootCkptProto rootEffectsBcs rootObjBcs (some addressAliasStateId) none with
  | .err e => return .err (.verifyError "0xa AddressAliasState" e)
  | .ok v => rootObj := v
  if rootObj.typeTag != addressAliasStateTypeTag then
    return .err (.unexpectedType "0xa AddressAliasState" addressAliasStateTypeTag rootObj.typeTag)
  match rootObj.owner with
  | .shared _ => pure ()
  | other => return .err (.unexpectedOwner "0xa AddressAliasState" s!"expected Shared, got {other.describe}")
  match parseAddressAliasStateRoot rootObj.bcsContents with
  | none => return .err (.badBcsLayout "0xa AddressAliasState" "expected 40-byte { id: 0xa, version: u64 }")
  | some r => return .ok ⟨rootObj, rootObjBcs, r.version⟩

/-- Checks that an `AddressAliases` object's verified owner matches `signerAddr`. -/
private def aliasOwnerMatches (o : VerifiedOwner) (signerAddr : ByteArray) : Bool :=
  match o with
  | .consensusAddressOwner _ addr => addr == signerAddr
  | .addressOwner addr => addr == signerAddr
  | _ => false

/-- Pure cryptographic verification of a signer's derived `AddressAliases` object against a
BLS12-381 certified checkpoint via `Sui.ObjectVerify`. -/
def verifyAddressAliasesProof
    (tc : TrustedCommittee) (ckptProto effectsBcs objBcs : ByteArray)
    (signerAddr : ByteArray) (expectedVersion : Option UInt64) :
    AddressAliasesResult := Id.run do
  if signerAddr.size != 32 then
    return .err (.badBcsLayout "AddressAliases" s!"invalid signer address length ({signerAddr.size})")
  let derivedId := addressAliasesObjectId signerAddr
  let mut obj : VerifiedObject := default
  match verifyObjectFromProto tc ckptProto effectsBcs objBcs (some derivedId) expectedVersion with
  | .err e => return .err (.verifyError "AddressAliases" e)
  | .ok v => obj := v
  if obj.typeTag != addressAliasesTypeTag then
    return .err (.unexpectedType "AddressAliases" addressAliasesTypeTag obj.typeTag)
  if !aliasOwnerMatches obj.owner signerAddr then
    return .err (.unexpectedOwner "AddressAliases" s!"expected owner 0x{Hex.encode signerAddr}, got {obj.owner.describe}")
  match parseAddressAliasesContents obj.bcsContents derivedId with
  | none => return .err (.badBcsLayout "AddressAliases" "malformed AddressAliases { id, aliases: VecSet<address> } BCS")
  | some aliases =>
    return .ok ⟨obj, objBcs, signerAddr, ⟨derivedId, obj.version, aliases⟩⟩

-- ------------------------------------------------------------------ committee cache (genesis-anchored)

/-- Cache of genesis-anchored `TrustedCommittee`s by epoch, plus the highest epoch up to which the
epoch bundle `bd` has already been BLS-verified from `mainnetGenesisDigest`. -/
structure CommitteeCache where
  committees : Array TrustedCommittee
  /-- Highest epoch `E <= bd.entries.size` whose bundle chain `0 .. E-1` is already verified. -/
  verifiedBundleUpTo : Nat
  deriving Inhabited

def CommitteeCache.empty : CommitteeCache := ⟨#[], 0⟩

def CommitteeCache.find (cc : CommitteeCache) (epoch : UInt64) : Option TrustedCommittee := Id.run do
  for tc in cc.committees do
    if tc.epoch == epoch then
      return some tc
  return none

def CommitteeCache.insert (cc : CommitteeCache) (tc : TrustedCommittee) : CommitteeCache :=
  if (cc.find tc.epoch).isSome then cc
  else { cc with committees := cc.committees.push tc }

/-- Highest cached committee with `tc.epoch <= maxEpoch` (if any). -/
def CommitteeCache.highestAtMost (cc : CommitteeCache) (maxEpoch : UInt64) : Option TrustedCommittee := Id.run do
  let mut best : Option TrustedCommittee := none
  for tc in cc.committees do
    if tc.epoch <= maxEpoch then
      match best with
      | none => best := some tc
      | some b =>
        if tc.epoch > b.epoch then
          best := some tc
  return best

/-- Prepares the committee for `epoch <= bd.entries.size` from an ALREADY-verified bundle prefix. -/
private def prepareFromVerifiedBundle (bd : Bundle) (epoch : UInt64) : Option TrustedCommittee :=
  let e := epoch.toNat
  if e == 0 then
    let w := Walk.genesis bd mainnetGenesisDigest
    if w.err != "" then none
    else some ⟨w.committee, w.last.sequenceNumber, w.last.digest⟩
  else if e <= bd.entries.size then
    match bd.nextCommittee (e - 1) with
    | none => none
    | some (com, prev) =>
      match prepare com with
      | none => none
      | some pc => some ⟨pc, prev.sequenceNumber, prev.digest⟩
  else none

-- ------------------------------------------------------------------ live gRPC-web bootstrapper

/-- Cached `(txDigest, ckptProto, effectsBcs)` from the last object fetch so verifying `0x7` and
its inner dynamic field written in the same transaction reuses the already-fetched checkpoint and
effects while still running full `Sui.ObjectVerify` on both objects. -/
structure LastTxProof where
  txDigest : ByteArray
  ckptSeq : UInt64
  ckptEpoch : UInt64
  ckptProto : ByteArray
  effectsBcs : ByteArray
  deriving Inhabited

/-- Stateful gRPC-web bootstrapper maintaining a keep-alive client, a genesis-anchored
`CommitteeCache`, verified `0xa` status, and verified `AddressAliases` cache. -/
structure Bootstrapper where
  client : GrpcWeb.Client
  bundle : Bundle
  cache : CommitteeCache
  hasAliasRoot : Bool
  aliasStateVersion : UInt64
  aliasRootCheckpoint : UInt64
  aliasRootEpoch : UInt64
  aliases : Array Follow.AliasEntry
  lastTx : LastTxProof

def Bootstrapper.create
    (rpcUrl : String) (bd : Bundle)
    (initialCommittees : Array TrustedCommittee) (verifiedBundleUpTo : Nat) :
    Option Bootstrapper := Id.run do
  match GrpcWeb.Client.create rpcUrl with
  | none => return none
  | some c =>
    let mut cc : CommitteeCache := ⟨#[], verifiedBundleUpTo⟩
    for tc in initialCommittees do
      cc := cc.insert tc
    return some ⟨c, bd, cc, false, 0, 0, 0, #[], default⟩

def Bootstrapper.close (bs : Bootstrapper) : IO Bootstrapper := do
  let c1 ← bs.client.close
  return { bs with client := c1 }

/-- Ensures a genesis-anchored `TrustedCommittee` for `targetEpoch` is in `bs.cache`, walking
unverified bundle entries or advancing live end-of-epoch checkpoints via BLS12-381 `GetEpoch` +
`GetCheckpoint` + `TrustedCommittee.advanceFromProto` as needed. -/
partial def Bootstrapper.ensureCommittee (bs0 : Bootstrapper) (targetEpoch : UInt64) :
    IO (CommitteeEnsureResult × Bootstrapper) := do
  let mut bs := bs0
  match bs.cache.find targetEpoch with
  | some tc => return (.ok tc, bs)
  | none => pure ()

  let n := bs.bundle.entries.size
  -- Case 1: targetEpoch lies within the bundle
  if targetEpoch.toNat <= n then
    if targetEpoch.toNat <= bs.cache.verifiedBundleUpTo then
      match prepareFromVerifiedBundle bs.bundle targetEpoch with
      | some tc =>
        bs := { bs with cache := bs.cache.insert tc }
        return (.ok tc, bs)
      | none => return (.err (.committeeError s!"cannot prepare epoch {targetEpoch} from bundle"), bs)
    -- Walk and BLS-verify bundle entries from genesis up to targetEpoch
    match TrustedCommittee.fromBundleAtEpoch bs.bundle mainnetGenesisDigest targetEpoch with
    | .err e => return (.err (.committeeError s!"bundle walk to epoch {targetEpoch}: {e.describe}"), bs)
    | .ok tc =>
      let newUpTo := if targetEpoch.toNat > bs.cache.verifiedBundleUpTo then targetEpoch.toNat else bs.cache.verifiedBundleUpTo
      bs := { bs with cache := { bs.cache.insert tc with verifiedBundleUpTo := newUpTo } }
      return (.ok tc, bs)

  -- Case 2: targetEpoch is beyond the bundle; start from highest cached committee >= n (or bundle end)
  let mut curTc : TrustedCommittee := default
  let mut haveCur := false
  match bs.cache.highestAtMost targetEpoch with
  | some tc =>
    if tc.epoch.toNat >= n then
      curTc := tc
      haveCur := true
  | none => pure ()
  if !haveCur then
    let (rBase, bs1) ← bs.ensureCommittee n.toUInt64
    bs := bs1
    match rBase with
    | .err e => return (.err e, bs)
    | .ok tc => curTc := tc

  -- Advance epoch-by-epoch via BLS12-381 quorum-verified end-of-epoch checkpoints
  while curTc.epoch < targetEpoch do
    let curEpoch := curTc.epoch
    let (epInfo, c1) ← GrpcWeb.getEpoch bs.client curEpoch
    bs := { bs with client := c1 }
    if !epInfo.ok then
      return (.err (.rpcError s!"GetEpoch({curEpoch})" epInfo.err), bs)
    if !epInfo.hasLastCheckpoint then
      return (.err (.committeeError s!"GetEpoch({curEpoch}) returned no last_checkpoint"), bs)
    let (ckResp, c2) ← GrpcWeb.getCheckpointProto bs.client epInfo.lastCheckpoint false
    bs := { bs with client := c2 }
    if !ckResp.ok then
      return (.err (.rpcError s!"GetCheckpoint({epInfo.lastCheckpoint})" ckResp.err), bs)
    match curTc.advanceFromProto ckResp.protoBytes with
    | .err e => return (.err (.verifyError s!"advance epoch {curEpoch}->{curEpoch + 1}" e), bs)
    | .ok nextTc =>
      curTc := nextTc
      bs := { bs with cache := bs.cache.insert nextTc }
  return (.ok curTc, bs)

/-- Fetches untrusted `(objBcs, effectsBcs, ckptProto)` + `TrustedCommittee` for `(objectId,
expectedVersion)` over gRPC-web. Reuses `bs.lastTx` if the object shares `previous_transaction`
with the immediately preceding object fetch. -/
private def fetchObjectProofMaterials
    (bs0 : Bootstrapper) (stage : String) (objectId : ByteArray) (expectedVersion : Option UInt64) :
    IO (ProofMaterialsResult × Bootstrapper) := do
  let mut bs := bs0
  let idHex := s!"0x{Hex.encode objectId}"
  let (objResp, c1) ← GrpcWeb.getObjectBcs bs.client idHex expectedVersion
  bs := { bs with client := c1 }
  if !objResp.ok then
    return (.err (.rpcError s!"{stage} GetObject({idHex})" objResp.err), bs)
  let objectBcs := objResp.objectBcs

  -- Parse untrusted Object BCS solely as a routing hint for previous_transaction
  let mut hintPrevTx := ByteArray.empty
  match parseObjectBcs objectBcs with
  | none => return (.err (.verifyError stage (.parseError "GetObject returned invalid Object BCS")), bs)
  | some po => hintPrevTx := po.previousTransaction

  let mut ckptProto := ByteArray.empty
  let mut effectsBcs := ByteArray.empty
  let mut targetEpoch : UInt64 := 0

  if bs.lastTx.txDigest.size == 32 && bs.lastTx.txDigest == hintPrevTx then
    ckptProto := bs.lastTx.ckptProto
    effectsBcs := bs.lastTx.effectsBcs
    targetEpoch := bs.lastTx.ckptEpoch
  else
    let prevTxB58 := Base58.encode hintPrevTx
    let (txResp, c2) ← GrpcWeb.getTransactionEffects bs.client prevTxB58
    bs := { bs with client := c2 }
    if !txResp.ok then
      return (.err (.rpcError s!"{stage} GetTransaction({prevTxB58})" txResp.err), bs)
    let ckptSeq := txResp.checkpoint
    effectsBcs := txResp.effectsBcs
    let (ckResp, c3) ← GrpcWeb.getCheckpointProto bs.client ckptSeq true
    bs := { bs with client := c3 }
    if !ckResp.ok then
      return (.err (.rpcError s!"{stage} GetCheckpoint({ckptSeq})" ckResp.err), bs)
    ckptProto := ckResp.protoBytes
    let parts := unwrapCheckpointProto ckptProto
    if !parts.ok then
      return (.err (.verifyError stage (.parseError parts.err)), bs)
    let csCheck := checkpointSummary parts.summaryBcs (start 0)
    if csCheck.err != 0 || csCheck.pos != parts.summaryBcs.size then
      return (.err (.verifyError stage (.parseError "invalid CheckpointSummary BCS")), bs)
    let sumHint := Summary.parse parts.summaryBcs ⟨0, parts.summaryBcs.size⟩
    if !sumHint.ok then
      return (.err (.verifyError stage (.parseError "failed to parse CheckpointSummary")), bs)
    targetEpoch := sumHint.epoch
    bs := { bs with lastTx := ⟨hintPrevTx, ckptSeq, targetEpoch, ckptProto, effectsBcs⟩ }

  let (tcRes, bs1) ← bs.ensureCommittee targetEpoch
  bs := bs1
  match tcRes with
  | .err e => return (.err e, bs)
  | .ok tc => return (.ok tc ckptProto effectsBcs objectBcs, bs)

/-- Live mid-epoch bootstrap of `0x7` (`AuthenticatorState`) and its inner dynamic field
`Field<u64, AuthenticatorStateInner>`. Both objects are cryptographically verified via
`Sui.ObjectVerify` against genesis-anchored BLS12-381 checkpoint certificates. -/
def Bootstrapper.bootstrapAuthenticatorState (bs0 : Bootstrapper) :
    IO (AuthStateResult × Bootstrapper) := do
  let mut bs := bs0
  -- 1. Fetch + verify 0x7 root object to learn its certified inner version
  let (rRootMat, bs1) ← fetchObjectProofMaterials bs "0x7 AuthenticatorState" authenticatorStateId none
  bs := bs1
  let mut tcRoot : TrustedCommittee := default
  let mut rootCkpt := ByteArray.empty
  let mut rootEff := ByteArray.empty
  let mut rootObjBcs := ByteArray.empty
  match rRootMat with
  | .err e => return (.err e, bs)
  | .ok tc ck eff obj =>
    tcRoot := tc
    rootCkpt := ck
    rootEff := eff
    rootObjBcs := obj

  -- Pre-verify 0x7 root BEFORE deriving the dynamic field ID (refuses any forged version!)
  let mut rootVer : UInt64 := 0
  match verifyObjectFromProto tcRoot rootCkpt rootEff rootObjBcs (some authenticatorStateId) none with
  | .err e => return (.err (.verifyError "0x7 AuthenticatorState" e), bs)
  | .ok rv =>
    if rv.typeTag != authenticatorStateTypeTag then
      return (.err (.unexpectedType "0x7 AuthenticatorState" authenticatorStateTypeTag rv.typeTag), bs)
    match parseAuthenticatorStateRoot rv.bcsContents with
    | none => return (.err (.badBcsLayout "0x7 AuthenticatorState" "expected 40-byte { id: 0x7, version: u64 }"), bs)
    | some parsed => rootVer := parsed.version

  -- 2. Derive exact inner dynamic field ID and fetch + verify it
  let fieldId := authenticatorStateInnerId rootVer
  let (rInnerMat, bs2) ← fetchObjectProofMaterials bs "0x7 AuthenticatorStateInner field" fieldId none
  bs := bs2
  match rInnerMat with
  | .err e => return (.err e, bs)
  | .ok tcInner innerCkpt innerEff innerObjBcs =>
    let res := verifyAuthenticatorStateProof tcRoot rootCkpt rootEff rootObjBcs tcInner innerCkpt innerEff innerObjBcs
    return (res, bs)

/-- Live verification of `0xa` (`AddressAliasState`) root object against a BLS12-381 certified
checkpoint via `Sui.ObjectVerify`. -/
def Bootstrapper.bootstrapAddressAliasState (bs0 : Bootstrapper) :
    IO (AliasStateResult × Bootstrapper) := do
  let mut bs := bs0
  let (rMat, bs1) ← fetchObjectProofMaterials bs "0xa AddressAliasState" addressAliasStateId none
  bs := bs1
  match rMat with
  | .err e => return (.err e, bs)
  | .ok tc ckptProto effBcs objBcs =>
    match verifyAddressAliasStateProof tc ckptProto effBcs objBcs with
    | .err e => return (.err e, bs)
    | .ok v =>
      bs := { bs with
        hasAliasRoot := true,
        aliasStateVersion := v.stateVersion,
        aliasRootCheckpoint := v.rootObj.checkpointSeq,
        aliasRootEpoch := v.rootObj.epoch }
      return (.ok v, bs)

/-- On-demand verified resolution of a signer's `AddressAliases` derived object at `pinnedVersion`
(or latest if `none`). Verifies `0xa` root first if not yet verified, derives the exact object ID
under `0xa`, fetches and cryptographically verifies the `AddressAliases` object against a
BLS12-381 certified checkpoint via `Sui.ObjectVerify`, parses `VecSet<address>`, and caches it. -/
def Bootstrapper.resolveAddressAliases
    (bs0 : Bootstrapper) (signerAddr : ByteArray) (pinnedVersion : Option UInt64) :
    IO (AddressAliasesResult × Bootstrapper) := do
  let mut bs := bs0
  if signerAddr.size != 32 then
    return (.err (.badBcsLayout "AddressAliases" s!"invalid signer address length ({signerAddr.size})"), bs)
  -- Ensure 0xa root has been verified at least once
  if !bs.hasAliasRoot then
    let (rRoot, bs1) ← bs.bootstrapAddressAliasState
    bs := bs1
    match rRoot with
    | .err e => return (.err e, bs)
    | .ok _ => pure ()

  let derivedId := addressAliasesObjectId signerAddr
  let stage := s!"AddressAliases(0x{Hex.encode signerAddr})"
  let (rMat, bs2) ← fetchObjectProofMaterials bs stage derivedId pinnedVersion
  bs := bs2
  match rMat with
  | .err e => return (.err e, bs)
  | .ok tc ckptProto effBcs objBcs =>
    match verifyAddressAliasesProof tc ckptProto effBcs objBcs signerAddr pinnedVersion with
    | .err e => return (.err e, bs)
    | .ok v =>
      bs := { bs with aliases := Follow.addAliases bs.aliases #[v.entry] }
      return (.ok v, bs)

end MidEpochBootstrap
end Sui
