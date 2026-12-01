import Sui.Types
import Sui.Checkpoint
import Crypto.Ed25519Zip215
import Crypto.Ecdsa
import Crypto.Passkey
import Crypto.ZkLogin
import Crypto.Blake2b
import Encoding.JwtBase64

/-!
# User signatures

Every user signature of a transaction, checked with sui-node's verdicts: sui-types
mainnet-v1.83.1 `GenericSignature::from_bytes`, `SuiAddress::try_from`, `verify_authenticator`
and `verify_sender_signed_data_message_signatures`, over fastcrypto da61cd4. Ported from zui
`src/crypto/sig/{user,ed25519,ecdsa,verdict}.zig` and `src/crypto/zk/zklogin.zig`, and held to
their conformance suites (`sig-vectors`, `sig-corpus`, `zklogin`).

Every scheme signs the same 32 bytes: Blake2b-256 of the intent message, which for a
transaction is the intent `00 00 00` followed by `BCS(TransactionData)`. In a checkpoint blob
those bytes are contiguous: the three intent bytes sit right before the `TransactionData` span
that `Sui.index` records (`intentOf`).

| flag | scheme | checks |
|---|---|---|
| 0 | Ed25519 | ZIP-215 (`Ed25519Zip215`): A must decode, s canonical, cofactored equation |
| 1 | secp256k1 | SHA-256 of the digest; low s; key SEC1 (hybrid allowed) |
| 2 | secp256r1 | SHA-256 of the digest; low s; key SEC1 or compact |
| 3 | MultiSig (and the legacy roaring-bitmap form) | weights, threshold, members by bitmap |
| 5 | zkLogin | JWT header and `iss`; JWK by (iss, kid); Groth16 over BN254; max epoch |
| 6 | Passkey | WebAuthn challenge = digest; P-256 over the authenticator data |
| 7 | ML-DSA-65 | parsed; rejected unless the protocol accepts it (it does not on mainnet) |

## Verdicts

`Verdict` codes follow zui's `Reason` (`verdict.zig`), and `reasonName` gives the exact string
the Rust truth tool writes ("ok", "verify:InvalidSignature", "IncorrectSigner", ...).

## What the follower supplies (the interface with `Sui.Follow` and the epoch bundle)

`verifyTxSignatures` needs, besides the checkpoint blob and its index:

1. `Env.epoch`: the checkpoint's epoch (zkLogin max-epoch checks).
2. `Env.flags`: the protocol config's signature flags for the epoch's protocol version
   (`Sui.UserSigConfig.flagsFor pv`).
3. `Env.jwks`: the JWK map sui-node's `SignatureVerifier` held, kept by `Sui.UserSigJwk.State`:
   at each epoch start it is the content of the authenticator state (object 0x7's dynamic field
   `Field<u64, 0x2::authenticator_state::AuthenticatorStateInner>`); during the epoch it grows by
   the `new_active_jwks` of each `AuthenticatorStateUpdate` transaction (`State.afterTx`, applied
   after the transaction). The authenticator state itself is followed from output objects: the
   update transactions and the end-of-epoch `AuthenticatorStateExpire` write new versions of the
   field object there.
   At startup the follower needs the field object as it stood at the end of the epoch before
   the first checkpoint it verifies. The certified data of an end-of-epoch checkpoint does not
   commit to it when the expiry changes nothing (it is only read), so the bundle has to carry,
   per epoch boundary, the newest version of the field object (its `Object` BCS) together with
   the checkpoint whose transaction wrote it (the object's `previous_transaction`), so that its
   bytes are authenticated by that checkpoint's certificate and output-object digest. With
   `hasJwks` false, zkLogin signatures come out `unsupported` (fail closed).
4. Address aliases (`AliasSet`): only for signers that have an AddressAliases object; the
   contents V2 pin its version per signature. Empty means every signer signs for itself.
-/

namespace Sui
namespace UserSig

-- ------------------------------------------------------------------ verdicts

def valid : Nat := 0
def pkInvalidInput : Nat := 1
def sigInvalidInput : Nat := 2
def sigInputLengthWrong : Nat := 3
def verifyInvalidSignature : Nat := 4
def verifyInvalidInput : Nat := 5
def verifyGeneralError : Nat := 6
def recoverGeneralOpaqueError : Nat := 7
def parseInvalidInput : Nat := 10
def parseInvalidSignature : Nat := 11
def parseInputTooShort : Nat := 12
def parseInputTooLong : Nat := 13
def parseInputLengthWrong : Nat := 14
def parseInvalidProof : Nat := 15
def parseGeneralError : Nat := 16
def invalidSignature : Nat := 17
def incorrectSigner : Nat := 18
def invalidAddress : Nat := 19
def keyConversionError : Nat := 20
def signerSignatureNumberMismatch : Nat := 22
def signerSignatureAbsent : Nat := 23
/-- Not a verdict: the check cannot be made here (a zkLogin signature with no JWK set, or
ML-DSA-65 accepted by the protocol). Fail closed. -/
def unsupported : Nat := 99
/-- Not a verdict: the transaction bytes are not one `TransactionData` (or the intent is not
`00 00 00`). -/
def badTransaction : Nat := 98

def reasonName (r : Nat) : String :=
  if r == 0 then "ok" else if r == 1 then "pk:InvalidInput" else if r == 2 then "sig:InvalidInput"
  else if r == 3 then "sig:InputLengthWrong" else if r == 4 then "verify:InvalidSignature"
  else if r == 5 then "verify:InvalidInput" else if r == 6 then "verify:GeneralError"
  else if r == 7 then "recover:GeneralOpaqueError" else if r == 8 then "recover:InvalidSignature"
  else if r == 9 then "recover:InvalidInput" else if r == 10 then "parse:InvalidInput"
  else if r == 11 then "parse:InvalidSignature" else if r == 12 then "parse:InputTooShort"
  else if r == 13 then "parse:InputTooLong" else if r == 14 then "parse:InputLengthWrong"
  else if r == 15 then "parse:InvalidProof" else if r == 16 then "parse:GeneralError"
  else if r == 17 then "InvalidSignature" else if r == 18 then "IncorrectSigner"
  else if r == 19 then "InvalidAddress" else if r == 20 then "KeyConversionError"
  else if r == 21 then "UnsupportedFeatureError" else if r == 22 then "SignerSignatureNumberMismatch"
  else if r == 23 then "SignerSignatureAbsent" else if r == 24 then "UserInputError"
  else if r == 98 then "BadTransaction" else "Unsupported"

-- ------------------------------------------------------------------ environment

/-- `OIDCProvider::from_iss` for the providers a protocol's `zklogin_supported_providers` can
name: their index in `providerNames`, or 99. -/
def providerNames : Array String := #["Google", "Twitch", "Facebook", "Kakao", "Apple", "Slack",
  "TestIssuer", "TestIssuerKey8192", "Microsoft", "KarrierOne", "Credenza3", "Playtron", "Threedos",
  "Onefc", "FanTV", "Arden", "EveFrontier", "TestEveFrontier"]

def providerIssuers : Array String := #["https://accounts.google.com", "https://id.twitch.tv/oauth2",
  "https://www.facebook.com", "https://kauth.kakao.com", "https://appleid.apple.com", "https://slack.com",
  "https://oauth.sui.io", "https://jwt-tester.mystenlabs.com", "", "https://accounts.karrier.one/",
  "https://accounts.credenza3.com", "https://oauth2.playtron.one", "https://auth.3dos.io",
  "https://login.onepassport.onefc.com/de3ee5c1-5644-4113-922d-e8336569a462/v2.0/",
  "https://accounts.fantv.world", "https://oidc.arden.cc", "auth.evefrontier.com", "test.auth.evefrontier.com"]

def providerOfIss (iss : ByteArray) : Nat := Id.run do
  for k in [0:providerIssuers.size] do
    if k != 8 && iss == providerIssuers[k]!.toUTF8 then
      return k
  let pre := "https://login.microsoftonline.com/".toUTF8
  let suf := "/v2.0".toUTF8
  if iss.size >= pre.size && iss.size >= suf.size && iss.extract 0 pre.size == pre &&
     iss.extract (iss.size - suf.size) iss.size == suf then
    return 8
  return 99

def providerOfName (name : String) : Nat := Id.run do
  for k in [0:providerNames.size] do
    if providerNames[k]! == name then
      return k
  return 99

/-- The protocol config's signature flags (sui-core `SignatureVerifier`'s `VerifyParams`). -/
structure Flags where
  acceptZkloginInMultisig : Bool
  acceptPasskeyInMultisig : Bool
  acceptMldsa65InMultisig : Bool
  additionalMultisigChecks : Bool
  validateZkloginPublicIdentifier : Bool
  verifyLegacyZkloginAddress : Bool
  hasMaxEpochDelta : Bool
  maxEpochDelta : UInt64
  /-- `zklogin_supported_providers` as `providerNames` indices; empty: no provider check -/
  providers : Array Nat
  /-- `zklogin_circuit_mode`: 0 v1 only, 1 both, 2 v2 only -/
  circuitMode : Nat
  deriving Inhabited

def Flags.none : Flags := ⟨false, false, false, false, false, false, false, 0, #[], 0⟩

structure Env where
  epoch : UInt64
  flags : Flags
  /-- false: zkLogin signatures are `unsupported` (no JWK set known) -/
  hasJwks : Bool
  jwks : ZkLogin.Jwks
  /-- the mainnet verifying key (false: the insecure test keys) -/
  prodKey : Bool
  deriving Inhabited

def Env.zk (env : Env) : ZkLogin.Env := ⟨env.jwks, env.flags.circuitMode, env.prodKey⟩

-- ------------------------------------------------------------------ helpers

def addressOf (flag : UInt8) (pk : ByteArray) : ByteArray :=
  Blake2b.hash256 ((ByteArray.emptyWithCapacity (1 + pk.size)).push flag ++ pk)

def intentDigest (intentMsg : ByteArray) : ByteArray := Blake2b.hash256 intentMsg

def mldsaSigBytes : Nat := 3309
def mldsaPkBytes : Nat := 1952

/-- `Signature::from_bytes` total length by flag (0: not a single-key scheme). -/
def singleLen (flag : UInt8) : Nat :=
  if flag == 0 then 97 else if flag == 1 || flag == 2 then 98 else if flag == 7 then 1 + mldsaSigBytes + mldsaPkBytes else 0

-- ------------------------------------------------------------------ multisig

/-- A `PublicKey` member: kind 0 ed25519, 1 secp256k1, 2 secp256r1, 3 zkLogin, 4 passkey,
5 ML-DSA-65. `b64`: a legacy ML-DSA-65 key kept as its base64 text (flag byte included). -/
structure Pk where
  kind : Nat
  bytes : ByteArray
  b64 : Bool
  deriving Inhabited

def Pk.flag (p : Pk) : UInt8 :=
  if p.kind == 3 then 5 else if p.kind == 4 then 6 else if p.kind == 5 then 7 else p.kind.toUInt8

def Pk.same (a b : Pk) : Bool := a.kind == b.kind && a.b64 == b.b64 && a.bytes == b.bytes

/-- A `CompressedSignature`: kind as `Pk` (zkLogin and passkey hold their whole signature). -/
structure Cs where
  kind : Nat
  bytes : ByteArray
  deriving Inhabited

structure MultiSig where
  sigs : Array Cs
  bitmap : Nat
  pks : Array Pk
  weights : Array Nat
  threshold : Nat
  legacy : Bool
  deriving Inhabited

/-- `MultiSigPublicKey::validate`. -/
def MultiSig.validPk (m : MultiSig) : Bool := Id.run do
  if m.threshold == 0 || m.pks.size == 0 || m.pks.size > 10 then
    return false
  let mut sum := 0
  for w in m.weights do
    if w == 0 then
      return false
    sum := sum + w
  if sum < m.threshold then
    return false
  for i in [0:m.pks.size] do
    for j in [i + 1:m.pks.size] do
      if m.pks[i]!.same m.pks[j]! then
        return false
  return true

/-- `SuiAddress::from(&MultiSigPublicKey)`. -/
def MultiSig.address (m : MultiSig) : ByteArray := Id.run do
  let mut pre := ((ByteArray.emptyWithCapacity 400).push 3).push (m.threshold % 256).toUInt8
  pre := pre.push (m.threshold / 256 % 256).toUInt8
  for i in [0:m.pks.size] do
    let pk := m.pks[i]!
    if pk.b64 then
      match JwtBase64.decodeAll pk.bytes false with
      | some raw => pre := pre ++ raw
      | none => pure ()
    else
      pre := pre.push pk.flag ++ pk.bytes
    pre := pre.push m.weights[i]!.toUInt8
  return Blake2b.hash256 pre

/-- A BCS cursor over `b[_, stop)`. -/
def within (c : Bcs.Cur) (stop : Nat) : Bcs.Cur :=
  if c.err == 0 && c.pos > stop then { c with err := Bcs.errEnd } else c

def readCs (b : ByteArray) (c0 : Bcs.Cur) (stop : Nat) : Bcs.Cur × Cs :=
  let t := Bcs.uleb32 b c0
  if t.cur.err != 0 then (t.cur, default)
  else if t.val <= 2 then
    let c := within (Bcs.take b t.cur 64) stop
    (c, ⟨t.val, b.extract t.cur.pos c.pos⟩)
  else if t.val == 3 || t.val == 4 then
    let l := Bcs.length b t.cur
    let c := within (Bcs.take b l.cur l.val) stop
    (c, ⟨t.val, b.extract l.cur.pos c.pos⟩)
  else if t.val == 5 then
    let c := within (Bcs.take b t.cur mldsaSigBytes) stop
    (c, ⟨5, b.extract t.cur.pos c.pos⟩)
  else (Bcs.fail t.cur Bcs.errTag, default)

def readPk (b : ByteArray) (c0 : Bcs.Cur) (stop : Nat) : Bcs.Cur × Pk :=
  let t := Bcs.uleb32 b c0
  if t.cur.err != 0 then (t.cur, default)
  else if t.val == 3 then
    let l := Bcs.length b t.cur
    let c := within (Bcs.take b l.cur l.val) stop
    (c, ⟨3, b.extract l.cur.pos c.pos, false⟩)
  else if t.val <= 5 then
    let n := if t.val == 0 then 32 else if t.val == 5 then mldsaPkBytes else 33
    let c := within (Bcs.take b t.cur n) stop
    (c, ⟨t.val, b.extract t.cur.pos c.pos, false⟩)
  else (Bcs.fail t.cur Bcs.errTag, default)

def readU16 (b : ByteArray) (c : Bcs.Cur) (stop : Nat) : Bcs.Cur × Nat :=
  let d := within (Bcs.take b c 2) stop
  (d, if d.err == 0 then Bcs.u16At b c.pos else 0)

/-- roaring 0.11.4 `RoaringBitmap::deserialize_from` + `deserialize_sui_bitmap` +
`bitmap_to_u16` (trailing bytes ignored). 0x10000 when it fails. -/
def roaringToU16 (b : ByteArray) : Nat := Id.run do
  let bad := 0x10000
  if b.size < 4 then
    return bad
  let cookie := Bcs.u32At b 0
  let mut pos := 4
  let mut size := 0
  let mut hasOffsets := false
  let mut hasRuns := false
  if cookie == 12346 then
    if b.size < 8 then
      return bad
    size := Bcs.u32At b 4
    pos := 8
    hasOffsets := true
  else if cookie % 65536 == 12347 then
    size := cookie / 65536 + 1
    hasOffsets := size >= 4
    hasRuns := true
  else
    return bad
  let mut runAt := pos
  if hasRuns then
    let n := (size + 7) / 8
    if b.size - pos < n then
      return bad
    pos := pos + n
  if size > 65536 then
    return bad
  if b.size - pos < size * 4 then
    return bad
  let desc := pos
  pos := pos + size * 4
  if hasOffsets then
    if b.size - pos < size * 4 then
      return bad
    pos := pos + size * 4
  let mut out := 0
  let mut over := false
  let mut card := 0
  let mut lastKey := 0
  for i in [0:size] do
    let key := Bcs.u16At b (desc + 4 * i)
    if i > 0 && key <= lastKey then
      return bad
    lastKey := key
    let cardinality := Bcs.u16At b (desc + 4 * i + 2) + 1
    let isRun := hasRuns && (b[runAt + i / 8]!.toNat >>> (i % 8)) % 2 == 1
    if isRun then
      if b.size - pos < 2 then
        return bad
      let runs := Bcs.u16At b pos
      pos := pos + 2
      if runs == 0 then
        return bad
      if b.size - pos < runs * 4 then
        return bad
      let iv := pos
      pos := pos + runs * 4
      let mut lastEnd := 0
      for k in [0:runs] do
        let s := Bcs.u16At b (iv + 4 * k)
        let l := Bcs.u16At b (iv + 4 * k + 2)
        let e := s + l
        if e > 65535 then
          return bad
        if k > 0 && s <= lastEnd + 1 then
          return bad
        lastEnd := e
        card := card + l + 1
        if key == 0 then
          let mut v := s
          while v <= e && v < 16 do
            if v < 10 then
              out := out ||| (1 <<< v)
            else
              over := true
            v := v + 1
          if e >= 10 then
            over := true
        else
          over := true
    else if cardinality <= 4096 then
      if b.size - pos < cardinality * 2 then
        return bad
      let vals := pos
      pos := pos + cardinality * 2
      for k in [0:cardinality] do
        let v := Bcs.u16At b (vals + 2 * k)
        if k > 0 && v <= Bcs.u16At b (vals + 2 * (k - 1)) then
          return bad
        if key == 0 && v < 10 then
          out := out ||| (1 <<< v)
        else
          over := true
      card := card + cardinality
    else
      if b.size - pos < 8192 then
        return bad
      let words := pos
      pos := pos + 8192
      let mut pop := 0
      for k in [0:1024] do
        let w := Bcs.u64At b (words + 8 * k)
        let mut x := w
        while x != 0 do
          pop := pop + (x &&& 1).toNat
          x := x >>> 1
        if w != 0 then
          if key != 0 || k != 0 || w >= 1024 then
            over := true
          else
            out := out ||| w.toNat
      if pop != cardinality then
        return bad
      card := card + cardinality
  if card > 150 then
    return bad
  if over then
    return bad
  return out

/-- `MultiSig::from_bytes` on the payload `b[o, stop)`: BCS, then `init_and_validate`. -/
def parseMultiSig (b : ByteArray) (o stop : Nat) : Option MultiSig := Id.run do
  let ns := Bcs.length b (Bcs.start o)
  if ns.cur.err != 0 || ns.val > 10 then
    return none
  let mut c := ns.cur
  let mut sigs : Array Cs := #[]
  for _ in [0:ns.val] do
    let (c1, s) := readCs b c stop
    c := c1
    if c.err != 0 then
      return none
    sigs := sigs.push s
  let (c2, bitmap) := readU16 b c stop
  if c2.err != 0 then
    return none
  let np := Bcs.length b c2
  if np.cur.err != 0 || np.val > 10 then
    return none
  c := np.cur
  let mut pks : Array Pk := #[]
  let mut weights : Array Nat := #[]
  for _ in [0:np.val] do
    let (c3, pk) := readPk b c stop
    c := within (Bcs.take b c3 1) stop
    if c.err != 0 then
      return none
    pks := pks.push pk
    weights := weights.push b[c3.pos]!.toNat
  let (c4, threshold) := readU16 b c stop
  if c4.err != 0 || c4.pos != stop then
    return none
  let m : MultiSig := ⟨sigs, bitmap, pks, weights, threshold, false⟩
  if sigs.size > pks.size || sigs.size == 0 || bitmap > 0x3FF then
    return none
  if !m.validPk then
    return none
  return some m

/-- `<PublicKey as EncodeDecodeBase64>::decode_base64` of a legacy multisig key string. -/
def decodeLegacyPk (s : ByteArray) : Option Pk := Id.run do
  match JwtBase64.decodeAll s false with
  | none => return none
  | some raw =>
    if raw.size == 0 then
      return none
    if raw.size > 66 then
      if raw[0]! != 7 || raw.size != 1 + mldsaPkBytes then
        return none
      return some ⟨5, s, true⟩
    let body := raw.extract 1 raw.size
    let f := raw[0]!
    if f == 0 then
      if body.size != 32 || (Ed25519.Point.decode body).isNone then
        return none
      return some ⟨0, body, false⟩
    if f == 1 then
      match Ecdsa.K1.parse body with
      | none => return none
      | some q => return some ⟨1, Ecdsa.K1.compressed q, false⟩
    if f == 2 || f == 6 then
      match Ecdsa.R1.parse body with
      | none => return none
      | some q => return some ⟨if f == 2 then 2 else 4, if body.size == 33 then body else Ecdsa.R1.compressed q, false⟩
    return none

/-- `MultiSigLegacy::from_bytes`: a roaring bitmap and base64 key strings, then validation. -/
def parseLegacy (b : ByteArray) (o stop : Nat) : Option MultiSig := Id.run do
  let ns := Bcs.length b (Bcs.start o)
  if ns.cur.err != 0 || ns.val > 10 then
    return none
  let mut c := ns.cur
  let mut sigs : Array Cs := #[]
  for _ in [0:ns.val] do
    let (c1, s) := readCs b c stop
    c := c1
    if c.err != 0 then
      return none
    sigs := sigs.push s
  let bl := Bcs.length b c
  let c2 := within (Bcs.take b bl.cur bl.val) stop
  if c2.err != 0 then
    return none
  let bitmap := roaringToU16 (b.extract bl.cur.pos c2.pos)
  if bitmap == 0x10000 then
    return none
  let np := Bcs.length b c2
  if np.cur.err != 0 || np.val > 10 then
    return none
  c := np.cur
  let mut pks : Array Pk := #[]
  let mut weights : Array Nat := #[]
  for _ in [0:np.val] do
    let sl := Bcs.length b c
    let c3 := within (Bcs.take b sl.cur sl.val) stop
    if c3.err != 0 then
      return none
    if !(Bcs.utf8Valid b sl.cur.pos c3.pos) then
      return none
    match decodeLegacyPk (b.extract sl.cur.pos c3.pos) with
    | none => return none
    | some pk =>
      c := within (Bcs.take b c3 1) stop
      if c.err != 0 then
        return none
      pks := pks.push pk
      weights := weights.push b[c3.pos]!.toNat
  let (c4, threshold) := readU16 b c stop
  if c4.err != 0 || c4.pos != stop then
    return none
  let m : MultiSig := ⟨sigs, bitmap, pks, weights, threshold, true⟩
  if sigs.size > pks.size || sigs.size == 0 then
    return none
  if !m.validPk then
    return none
  return some m

-- ------------------------------------------------------------------ GenericSignature

/-- A parsed `GenericSignature`. `kind`: 0 single key (`scheme` 0, 1, 2 or 7), 1 multisig,
2 passkey, 3 zkLogin. -/
structure Parsed where
  kind : Nat
  scheme : UInt8
  sig : ByteArray
  pk : ByteArray
  ms : MultiSig
  pa : Passkey.Authenticator
  zk : ZkLogin.Authenticator
  deriving Inhabited

/-- The parse reason for a `FastCryptoError` from `ZkLoginAuthenticator::from_bytes`. -/
def zkParseReason (f : ZkFail.Fail) : Nat :=
  if f.kind == 1 then parseInvalidInput else if f.kind == 2 then parseInvalidProof
  else if f.kind == 3 then parseInvalidSignature else if f.kind == 4 then parseInputLengthWrong
  else if f.kind == 5 then parseInputTooShort else if f.kind == 6 then parseInputTooLong
  else parseGeneralError

/-- `ZkLoginAuthenticator::from_bytes` of a whole signature (flag included). -/
def parseZk (bytes : ByteArray) : ZkFail.Fail × ZkLogin.Authenticator :=
  if bytes.size == 0 || bytes[0]! != 5 then (ZkFail.invalidInput, default)
  else ZkLogin.parse bytes 1 (bytes.size - 1)

/-- `GenericSignature::from_bytes`: the parsed signature, or the parse reason (code > 0). -/
def parse (bytes : ByteArray) : Nat × Parsed := Id.run do
  if bytes.size == 0 then
    return (parseInputTooShort, default)
  let flag := bytes[0]!
  if flag == 0 || flag == 1 || flag == 2 || flag == 7 then
    if bytes.size != singleLen flag then
      return (parseInvalidSignature, default)
    let sl := if flag == 7 then mldsaSigBytes else 64
    return (0, ⟨0, flag, bytes.extract 1 (1 + sl), bytes.extract (1 + sl) bytes.size, default, default, default⟩)
  if flag == 3 then
    match parseMultiSig bytes 1 bytes.size with
    | some m => return (0, ⟨1, 0, ByteArray.empty, ByteArray.empty, m, default, default⟩)
    | none =>
      match parseLegacy bytes 1 bytes.size with
      | some m => return (0, ⟨1, 0, ByteArray.empty, ByteArray.empty, m, default, default⟩)
      | none => return (parseInvalidInput, default)
  if flag == 5 then
    let (f, a) := parseZk bytes
    if !f.isNone then
      return (zkParseReason f, default)
    return (0, ⟨3, 0, ByteArray.empty, ByteArray.empty, default, default, a⟩)
  if flag == 6 then
    match Passkey.parse bytes 1 (bytes.size - 1) with
    | none => return (parseInvalidSignature, default)
    | some a => return (0, ⟨2, 0, ByteArray.empty, ByteArray.empty, default, a, default⟩)
  return (parseInvalidInput, default)

/-- fastcrypto `PublicKey::try_from_bytes` for a single-key signature's key. -/
def pkValid (scheme : UInt8) (pk : ByteArray) : Bool :=
  if scheme == 0 then pk.size == 32 && (Ed25519.Point.decode pk).isSome
  else if scheme == 1 then (Ecdsa.K1.parse pk).isSome
  else if scheme == 2 then (Ecdsa.R1.parse pk).isSome
  else if scheme == 7 then pk.size == mldsaPkBytes
  else false

/-- `SuiAddress::try_from(&GenericSignature)` (zkLogin: unpadded): the address, or
(`invalidSignature`, empty) when the key does not parse. -/
def address (p : Parsed) : Nat × ByteArray :=
  if p.kind == 0 then
    if !(pkValid p.scheme p.pk) then (invalidSignature, ByteArray.empty)
    else (0, addressOf p.scheme p.pk)
  else if p.kind == 1 then (0, p.ms.address)
  else if p.kind == 2 then (0, Passkey.address p.pa)
  else (0, ZkLogin.address p.zk.iss p.zk.seed false)

-- ------------------------------------------------------------------ verification

def be32 (b : ByteArray) (o : Nat) : Mont.Num := Ecdsa.be b o

/-- `Signature::verify_claims` → `verify_secure`: the key first, then the signature, then the
author (skipped for a zkLogin ephemeral signature, `checkAuthor` false). -/
def verifySingle (env : Env) (scheme : UInt8) (sig pk digest author : ByteArray) (checkAuthor : Bool) : Nat := Id.run do
  if scheme == 7 && !env.flags.acceptMldsa65InMultisig then
    return invalidSignature
  if scheme == 0 then
    if pk.size != 32 then
      return keyConversionError
    match Ed25519.Point.decode pk with
    | none => return keyConversionError
    | some a =>
      if checkAuthor && author != addressOf 0 pk then
        return incorrectSigner
      return if Ed25519Zip215.verifyDecoded a pk digest sig then valid else invalidSignature
  if scheme == 1 then
    match Ecdsa.K1.parse pk with
    | none => return keyConversionError
    | some q =>
      if Mont.atLeast (be32 sig 0) Ecdsa.K1.n || Mont.atLeast (be32 sig 32) Ecdsa.K1.n then
        return invalidSignature
      if checkAuthor && author != addressOf 1 pk then
        return incorrectSigner
      return if Ecdsa.K1.verifyParsed q (Sha256.hash digest) sig == 0 then valid else invalidSignature
  if scheme == 2 then
    match Ecdsa.R1.parse pk with
    | none => return keyConversionError
    | some q =>
      let r := be32 sig 0
      let s := be32 sig 32
      if Mont.isZero r || Mont.isZero s || Mont.atLeast r Ecdsa.R1.n || Mont.atLeast s Ecdsa.R1.n then
        return invalidSignature
      if checkAuthor && author != addressOf 2 pk then
        return incorrectSigner
      return if Ecdsa.R1.verifyParsed q (Sha256.hash digest) sig == 0 then valid else invalidSignature
  if scheme == 7 then
    if !(pkValid 7 pk) then
      return keyConversionError
    return unsupported
  return invalidSignature

/-- The zkLogin max-epoch check. -/
def epochOk (env : Env) (maxEpoch : UInt64) : Bool :=
  ZkLogin.checkEpoch maxEpoch env.epoch env.flags.hasMaxEpochDelta env.flags.maxEpochDelta

/-- `ZkLoginAuthenticator::verify_claims`. `proofOk`: the Groth16 side already verified for these
inputs (Rust caches it; the transaction check may verify one signature under two addresses).
Returns the verdict and whether the proof is now known good. -/
def verifyZkClaims (env : Env) (z : ZkLogin.Authenticator) (digest author : ByteArray) (proofOk : Bool) : Nat × Bool := Id.run do
  if author != ZkLogin.address z.iss z.seed false then
    if !env.flags.verifyLegacyZkloginAddress || author != ZkLogin.address z.iss z.seed true then
      return (invalidAddress, proofOk)
  if env.flags.providers.size != 0 then
    let p := providerOfIss z.iss
    let mut listed := false
    for q in env.flags.providers do
      if q == p then
        listed := true
    if p == 99 || !listed then
      return (invalidSignature, proofOk)
  let us := z.userSignature
  let scheme := us[0]!
  if scheme > 2 then
    return (invalidSignature, proofOk)
  let v := verifySingle env scheme (us.extract 1 65) (us.extract 65 us.size) digest author false
  if v != valid then
    return (v, proofOk)
  if proofOk then
    return (valid, true)
  if !env.hasJwks then
    return (unsupported, false)
  if !(ZkLogin.verify env.zk z).isNone then
    return (invalidSignature, false)
  return (valid, true)

/-- `ZkLoginPublicIdentifier::validate`. -/
def zkLoginPkValid (b : ByteArray) : Bool :=
  if b.size == 0 then false
  else
    let issLen := b[0]!.toNat
    if b.size < 1 + issLen then false
    else if !(Bcs.utf8Valid b 1 (1 + issLen)) then false
    else b.size - (1 + issLen) <= 32

/-- `MultiSig::verify_user_authenticator_epoch` + `verify_claims` (legacy converted first). -/
def verifyMultiSig (env : Env) (m : MultiSig) (digest author : ByteArray) : Nat := Id.run do
  let bad := invalidSignature
  -- every zkLogin member must parse, then each one's max epoch is checked
  for s in m.sigs do
    if s.kind == 3 && !(parseZk s.bytes).1.isNone then
      return bad
  for s in m.sigs do
    if s.kind == 3 && !(epochOk env (parseZk s.bytes).2.maxEpoch) then
      return bad
  if !m.validPk then
    return bad
  if env.flags.validateZkloginPublicIdentifier then
    for pk in m.pks do
      if pk.kind == 3 && !(zkLoginPkValid pk.bytes) then
        return bad
  if author != m.address then
    return bad
  let mut hasZk := false
  let mut hasPasskey := false
  let mut hasMldsa := false
  for s in m.sigs do
    if s.kind == 3 then
      hasZk := true
    if s.kind == 4 then
      hasPasskey := true
  for pk in m.pks do
    if pk.kind == 5 then
      hasMldsa := true
  if hasZk && !env.flags.acceptZkloginInMultisig then
    return bad
  if hasPasskey && !env.flags.acceptPasskeyInMultisig then
    return bad
  if hasMldsa && !env.flags.acceptMldsa65InMultisig then
    return bad
  let strict := env.flags.additionalMultisigChecks
  let mut weight := 0
  let mut bit := 0
  for s in m.sigs do
    while bit < 10 && (m.bitmap >>> bit) % 2 == 0 do
      bit := bit + 1
    if bit >= 10 then
      break
    let idx := bit
    bit := bit + 1
    if idx >= m.pks.size then
      return bad
    let pk := m.pks[idx]!
    let mut ok := false
    if s.kind == 0 then
      if strict && pk.kind != 0 then
        return bad
      if pk.bytes.size != 32 then
        return bad
      match Ed25519.Point.decode pk.bytes with
      | none => return bad
      | some a => ok := Ed25519Zip215.verifyDecoded a pk.bytes digest s.bytes
    else if s.kind == 1 then
      if strict && pk.kind != 1 then
        return bad
      match Ecdsa.K1.parse pk.bytes with
      | none => return bad
      | some q =>
        if Mont.atLeast (be32 s.bytes 0) Ecdsa.K1.n || Mont.atLeast (be32 s.bytes 32) Ecdsa.K1.n then
          return bad
        ok := Ecdsa.K1.verifyParsed q (Sha256.hash digest) s.bytes == 0
    else if s.kind == 2 then
      if strict && pk.kind != 2 then
        return bad
      match Ecdsa.R1.parse pk.bytes with
      | none => return bad
      | some q =>
        let r := be32 s.bytes 0
        let sv := be32 s.bytes 32
        if Mont.isZero r || Mont.isZero sv || Mont.atLeast r Ecdsa.R1.n || Mont.atLeast sv Ecdsa.R1.n then
          return bad
        ok := Ecdsa.R1.verifyParsed q (Sha256.hash digest) s.bytes == 0
    else if s.kind == 5 then
      if strict && pk.kind != 5 then
        return bad
      if pk.bytes.size != mldsaPkBytes then
        return bad
      return unsupported
    else if s.kind == 3 then
      if strict && pk.kind != 3 then
        return bad
      let (f, z) := parseZk s.bytes
      if !f.isNone then
        return bad
      let (v, _) := verifyZkClaims env z digest (addressOf pk.flag pk.bytes) false
      if v == unsupported then
        return unsupported
      ok := v == valid
    else
      if s.bytes.size == 0 || s.bytes[0]! != 6 then
        return bad
      match Passkey.parse s.bytes 1 (s.bytes.size - 1) with
      | none => return bad
      | some pa => ok := Passkey.verify pa digest (addressOf pk.flag pk.bytes)
    if !ok then
      return bad
    weight := weight + m.weights[idx]!
  return if weight >= m.threshold then valid else bad

/-- `verify_user_authenticator_epoch` + `verify_claims` for a parsed signature over the intent
digest, for `author`. -/
def verifyParsed (env : Env) (p : Parsed) (digest author : ByteArray) : Nat :=
  if p.kind == 0 then verifySingle env p.scheme p.sig p.pk digest author true
  else if p.kind == 1 then verifyMultiSig env p.ms digest author
  else if p.kind == 2 then (if Passkey.verify p.pa digest author then valid else invalidSignature)
  else if !(epochOk env p.zk.maxEpoch) then invalidSignature
  else (verifyZkClaims env p.zk digest author false).1

/-- `GenericSignature::from_bytes` then `verify_authenticator` for one signature. -/
def verifyUserSignature (env : Env) (digest sender sigBytes : ByteArray) : Nat :=
  let (r, p) := parse sigBytes
  if r != 0 then r else verifyParsed env p digest sender

-- ------------------------------------------------------------------ transactions

/-- Who must sign a transaction (`TransactionData::required_signers`): the sender, then the gas
owner when it differs, and whether its kind is a system one (anything but a programmable
transaction). `ok` false when the bytes are not one whole `TransactionData` V1. -/
structure Signers where
  ok : Bool
  signers : Array ByteArray
  isSystem : Bool
  deriving Inhabited

def txSigners (b : ByteArray) (o stop : Nat) : Signers := Id.run do
  let bad : Signers := ⟨false, #[], false⟩
  let t := Bcs.tag b (Bcs.enter (Bcs.start o)) 1
  if t.cur.err != 0 then
    return bad
  let k := Bcs.uleb32 b t.cur
  if k.cur.err != 0 then
    return bad
  let mut c := Bcs.enter t.cur
  c := Sui.transactionKind b c
  let senderAt := c.pos
  c := Sui.address b c
  c := Bcs.enter c
  let n := Bcs.length b c
  c := n.cur
  for _ in [0:n.val] do
    c := Sui.objRef b c
    if c.err != 0 then
      break
  let ownerAt := c.pos
  c := Bcs.leave (Bcs.u64 b (Bcs.u64 b (Sui.address b c)))
  c := Sui.expiration b c
  c := Bcs.leave (Bcs.leave c)
  if c.err != 0 || c.pos != stop then
    return bad
  let sender := b.extract senderAt (senderAt + 32)
  let owner := b.extract ownerAt (ownerAt + 32)
  let signers := if owner == sender then #[sender] else #[sender, owner]
  return ⟨true, signers, k.val != 0⟩

/-- One signer's allowed addresses (the AddressAliases object's `aliases`, in order). -/
structure AliasSet where
  signer : ByteArray
  aliases : Array ByteArray
  deriving Inhabited

/-- A transaction's result: the verdict and, when valid, each required signer's signature index. -/
structure TxResult where
  verdict : Nat
  indices : Array Nat
  deriving Inhabited

/-- Byte-wise `a < b` for 32-byte addresses. -/
def lessBytes (a b : ByteArray) : Bool := Id.run do
  for i in [0:a.size] do
    if a[i]! != b[i]! then
      return a[i]! < b[i]!
  return false

/-- `verify_sender_signed_data_message_signatures` over the intent digest. -/
def verifyTransactionSignatures (env : Env) (digest : ByteArray) (signers : Array ByteArray) (isSystem : Bool)
    (sigs : Array ByteArray) (aliases : Array AliasSet) : TxResult := Id.run do
  -- 0. every signature is decoded with the transaction, before any other check
  let mut parsed : Array Parsed := Array.emptyWithCapacity sigs.size
  for s in sigs do
    let (r, p) := parse s
    if r != 0 then
      return ⟨r, #[]⟩
    parsed := parsed.push p
  -- 1. one signature per signer
  if sigs.size != signers.size then
    return ⟨signerSignatureNumberMismatch, #[]⟩
  -- 2. system transactions keep their dummy signatures
  if isSystem then
    let mut idx : Array Nat := #[]
    for i in [0:signers.size] do
      idx := idx.push i
    return ⟨valid, idx⟩
  -- 3. address -> signature index (a later insert of the same address wins)
  let mut addrs : Array ByteArray := #[]
  let mut owners : Array Nat := #[]
  for i in [0:sigs.size] do
    let p := parsed[i]!
    let mut keys : Array ByteArray := #[]
    if p.kind == 3 && env.flags.verifyLegacyZkloginAddress then
      keys := keys.push (ZkLogin.address p.zk.iss p.zk.seed true)
    let (r, a) := address p
    if r != 0 then
      return ⟨r, #[]⟩
    keys := keys.push a
    for a in keys do
      let mut slot := addrs.size
      for k in [0:addrs.size] do
        if addrs[k]! == a then
          slot := k
      if slot == addrs.size then
        addrs := addrs.push a
        owners := owners.push i
      else
        owners := owners.set! slot i
  -- 4. each signer is satisfied by the first of its aliases that signed
  let mut indices : Array Nat := #[]
  for signer in signers do
    let mut set : Array ByteArray := #[signer]
    for al in aliases do
      if al.signer == signer then
        if al.aliases.size != 0 then
          set := al.aliases
        break
    let mut found := sigs.size
    for alias in set do
      if found == sigs.size then
        for k in [0:addrs.size] do
          if found == sigs.size && addrs[k]! == alias then
            found := owners[k]!
    if found == sigs.size then
      return ⟨signerSignatureAbsent, #[]⟩
    indices := indices.push found
  -- 5. every signature is checked, in address order
  -- selection sort: a transaction has at most a few entries
  let mut order : Array Nat := #[]
  let mut taken : Array Bool := Array.replicate addrs.size false
  for _ in [0:addrs.size] do
    let mut best := addrs.size
    for k in [0:addrs.size] do
      if !taken[k]! && (best == addrs.size || lessBytes addrs[k]! addrs[best]!) then
        best := k
    taken := taken.set! best true
    order := order.push best
  let mut proofOk : Array Bool := Array.replicate sigs.size false
  for k in order do
    let si := owners[k]!
    let p := parsed[si]!
    if p.kind == 3 then
      if !(epochOk env p.zk.maxEpoch) then
        return ⟨invalidSignature, #[]⟩
      let (v, good) := verifyZkClaims env p.zk digest addrs[k]! proofOk[si]!
      proofOk := proofOk.set! si good
      if v != valid then
        return ⟨v, #[]⟩
    else
      let v := verifyParsed env p digest addrs[k]!
      if v != valid then
        return ⟨v, #[]⟩
  return ⟨valid, indices⟩

/-- `verifyTransactionSignatures` with the signers and the system flag read from the intent
message `b[o, stop)` (3 intent bytes, then the BCS `TransactionData`). -/
def verifyTransaction (env : Env) (b : ByteArray) (o stop : Nat) (sigs : Array ByteArray) (aliases : Array AliasSet) : TxResult :=
  if stop < o + 3 || b[o]! != 0 || b[o + 1]! != 0 || b[o + 2]! != 0 then ⟨badTransaction, #[]⟩
  else
    let t := txSigners b (o + 3) stop
    if !t.ok then ⟨badTransaction, #[]⟩
    else verifyTransactionSignatures env (intentDigest (b.extract o stop)) t.signers t.isSystem sigs aliases

-- ------------------------------------------------------------------ over a checkpoint

/-- The signature bytes of span `s` (a `Vec<u8>` with its length prefix) in the blob. -/
def sigBytes (blob : ByteArray) (s : Bcs.Span) : ByteArray :=
  let l := Bcs.length blob (Bcs.start s.off)
  blob.extract l.cur.pos (l.cur.pos + l.val)

/-- `verifyTxSignatures`: every user signature of transaction `tx` of an indexed checkpoint blob.
The intent message is the 3 intent bytes before `tx.data` and the data itself. -/
def verifyTxSignatures (env : Env) (blob : ByteArray) (ix : Index) (tx : TxIndex) (aliases : Array AliasSet) : TxResult := Id.run do
  let mut sigs : Array ByteArray := Array.emptyWithCapacity tx.sigCount
  for j in [0:tx.sigCount] do
    sigs := sigs.push (sigBytes blob ix.sigs[tx.sigFirst + j]!)
  return verifyTransaction env blob (tx.data.off - 3) tx.data.stop sigs aliases

/-- The batch form: every user transaction of a checkpoint, in order; the first failure stops it.
Returns (verdict, index of the failing transaction or the transaction count).

System transactions (every kind but `ProgrammableTransaction`) carry no user signature to check:
validators create them, sui-node never runs the user-signature check on them, and the
end-of-epoch transaction has no signature at all (`verify_sender_signed_data_message_signatures`
would call that `SignerSignatureNumberMismatch`, as `verifyTxSignatures` does). Their signatures
are still decoded, by `Sui.index` (`GenericSignature::from_bytes` is part of the transaction's
BCS), so here they are skipped.

This is where a batched Ed25519 check over all of a checkpoint's plain signatures would slot in:
parse and map every signature first, then verify the plain Ed25519 ones together
(`Ed25519Zip215.verifyBatch` has the interface). `jwks`: see `Sui.UserSigJwk.State`; the map must
be current at each transaction, so a caller whose checkpoint runs an `AuthenticatorStateUpdate`
calls `verifyTxSignatures` per transaction with `State.afterTx` in between. -/
def verifyCheckpoint (env : Env) (blob : ByteArray) (ix : Index) : Nat × Nat := Id.run do
  for i in [0:ix.txs.size] do
    let tx := ix.txs[i]!
    let t := txSigners blob tx.data.off tx.data.stop
    if !t.ok then
      return (badTransaction, i)
    if t.isSystem then
      continue
    let r := verifyTxSignatures env blob ix tx #[]
    if r.verdict != valid then
      return (r.verdict, i)
  return (valid, ix.txs.size)

end UserSig
end Sui
