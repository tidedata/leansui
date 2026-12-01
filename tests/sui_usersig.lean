import Sui.UserSig
import Sui.UserSigJwk
import Sui.UserSigConfig
import Encoding.Hex

/-! Every user signature of every transaction in the checkpoint fixtures, with sui-node's verdicts.

For each fixture in `tests/fixtures/chk/`, the blob is indexed (`Sui.index`) and each transaction's
signatures are checked over its raw ranges (`UserSig.verifyTxSignatures`): the epoch from the
summary, the protocol version's flags (`UserSigConfig.flagsFor`, from `data/epochs.tsv`), and the
JWK map started from the authenticator state object in `tests/fixtures/usersig/` and kept the way
the validators keep theirs (`UserSigJwk.State`: grown by `AuthenticatorStateUpdate`s, reset from
the authenticator state at each epoch change). Every transaction is valid on mainnet, so every verdict must be "ok" with
the signer-to-signature mapping, except the end-of-epoch transaction, which has no signature at
all: `verify_sender_signed_data_message_signatures` says SignerSignatureNumberMismatch for it, as
zui's truth does, and the batch form skips system transactions as sui-node does. Then mutations of real transactions must give the verdicts Rust
gives for them (zui's sig-corpus truth for the same mutations), and the batch form must agree. -/

open Sui
open Sui.UserSig

def fixtures : Array String := #["0", "9769", "9770", "342451157", "342451158", "342451159",
  "342451160", "342451161"]

/-- The protocol version of `epoch`, from data/epochs.tsv (`epoch first last protocol_version`). -/
def protocolOf (tsv : ByteArray) (epoch : Nat) : Nat := Id.run do
  let mut field := 0
  let mut num := 0
  let mut first := 0
  let mut header := true
  for c in tsv do
    if header then
      if c == 10 then
        header := false
      continue
    if c == 10 then
      if first == epoch && field == 3 then
        return num
      field := 0
      num := 0
    else if c == 9 then
      if field == 0 then
        first := num
      field := field + 1
      num := 0
    else if c >= 48 && c <= 57 then
      num := num * 10 + (c - 48).toNat
  return 0

def schemeOf (sig : ByteArray) : String :=
  if sig.size == 0 then "empty" else
    let f := sig[0]!
    if f == 0 then "ed25519" else if f == 1 then "secp256k1" else if f == 2 then "secp256r1"
    else if f == 3 then "multisig" else if f == 5 then "zklogin" else if f == 6 then "passkey" else "other"

def idxText (r : TxResult) : String := Id.run do
  let mut s := ""
  for i in [0:r.indices.size] do
    s := s ++ (if i > 0 then "," else "") ++ toString r.indices[i]!
  return s

def sigsOf (blob : ByteArray) (ix : Index) (tx : TxIndex) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  for j in [0:tx.sigCount] do
    out := out.push (sigBytes blob ix.sigs[tx.sigFirst + j]!)
  return out

def xorByte (b : ByteArray) (i : Nat) (x : UInt8) : ByteArray := b.set! i (b[i]! ^^^ x)

/-- A short BCS string (under 128 bytes: one length byte). -/
def pushStr (b : ByteArray) (s : String) : ByteArray :=
  let w := s.toUTF8
  b.push w.size.toUInt8 ++ w

def pushU64 (b : ByteArray) (v : Nat) : ByteArray := Id.run do
  let mut o := b
  for i in [0:8] do
    o := o.push ((v >>> (8 * i)) % 256).toUInt8
  return o

/-- `TransactionData::V1` of kind `AuthenticatorStateUpdate` (4) whose `new_active_jwks` are
(google, kids[i], RSA, AQAB, ns[i], RS256, epoch 1). -/
def jwkUpdate (kids ns : Array String) : ByteArray := Id.run do
  let mut b := (ByteArray.empty.push 0).push 4
  b := pushU64 (pushU64 b 1) 7
  b := b.push kids.size.toUInt8
  for i in [0:kids.size] do
    b := pushStr b "https://accounts.google.com"
    b := pushStr b kids[i]!
    b := pushStr b "RSA"
    b := pushStr b "AQAB"
    b := pushStr b ns[i]!
    b := pushStr b "RS256"
    b := pushU64 b 1
  return pushU64 b 1

def showKey (j : ZkLogin.Jwks) (kid : String) : String :=
  match j.lookup "https://accounts.google.com".toUTF8 kid.toUTF8 with
  | none => "none"
  | some n => String.fromUTF8! n

def main : IO Unit := do
  let tsv ← IO.FS.readBinFile "data/epochs.tsv"
  let obj ← IO.FS.readBinFile "tests/fixtures/usersig/authstate-342086723.obj"
  let mut st : UserSigJwk.State := UserSigJwk.State.start ZkLogin.Jwks.empty
  match UserSigJwk.ofObject obj ⟨0, obj.size⟩ with
  | none => IO.println "authenticator state: not the field object"
  | some j =>
    st := UserSigJwk.State.start j
    IO.println s!"authenticator state 342086723: {j.iss.size} JWKs, first {String.fromUTF8! j.iss[0]!} {String.fromUTF8! j.kid[0]!}"
  let mut lastEpoch : UInt64 := 0
  let mut total := 0
  let mut good := 0
  for name in fixtures do
    let blob ← IO.FS.readBinFile s!"tests/fixtures/chk/{name}.chk"
    let r := index blob
    if r.err != 0 then
      IO.println s!"{name}: index error {r.err}"
      continue
    let ix := r.idx
    let sm := Summary.parse blob ix.summary
    let pv := protocolOf tsv sm.epoch.toNat
    let flags := UserSigConfig.flagsFor pv
    if sm.epoch != lastEpoch then
      st := st.newEpoch
      lastEpoch := sm.epoch
    IO.println s!"checkpoint {name}: epoch {sm.epoch}, protocol {pv}, {ix.txs.size} transactions, flags zkms={flags.acceptZkloginInMultisig} pkms={flags.acceptPasskeyInMultisig} strict={flags.additionalMultisigChecks} legacy={flags.verifyLegacyZkloginAddress} delta={flags.maxEpochDelta}"
    for t in [0:ix.txs.size] do
      let tx := ix.txs[t]!
      let env : Env := ⟨sm.epoch, flags, true, st.active, true⟩
      let res := verifyTxSignatures env blob ix tx #[]
      let sigs := sigsOf blob ix tx
      let mut schemes := ""
      for s in sigs do
        schemes := schemes ++ (if schemes == "" then "" else "+") ++ schemeOf s
      let t2 := txSigners blob tx.data.off tx.data.stop
      let kind := kindName (txKind blob tx.data)
      if !t2.isSystem then
        total := total + 1
        if res.verdict == valid then
          good := good + 1
      -- print what is not a plain single-signer Ed25519 programmable transaction in full
      if res.verdict != valid || t2.signers.size > 1 || schemes != "ed25519" || kind != "ProgrammableTransaction" then
        IO.println s!"  tx {t} {kind} signers {t2.signers.size} sigs {schemes}: {reasonName res.verdict} [{idxText res}]"
      let before := st.base.iss.size
      let beforeActive := st.active.iss.size
      st := st.afterTx blob ix t
      if st.base.iss.size != before || st.active.iss.size != beforeActive then
        IO.println s!"  tx {t} changed the JWKs: authenticator state {st.base.iss.size}, map {st.active.iss.size}"
    let env : Env := ⟨sm.epoch, flags, true, st.active, true⟩
    let (bv, at_) := verifyCheckpoint env blob ix
    IO.println s!"  batch: {reasonName bv} after {at_} transactions"
  IO.println s!"{good} of {total} user transactions valid"
  -- mutations, each with the verdict Rust gives (zui sig-corpus truth for these checkpoints)
  let blob ← IO.FS.readBinFile "tests/fixtures/chk/342451158.chk"
  let ix := (index blob).idx
  let sm := Summary.parse blob ix.summary
  let env : Env := ⟨sm.epoch, UserSigConfig.flagsFor 140, true, st.active, true⟩
  for t in [0:ix.txs.size] do
    let tx := ix.txs[t]!
    let t2 := txSigners blob tx.data.off tx.data.stop
    if t2.isSystem then
      continue
    let sigs := sigsOf blob ix tx
    let msg := blob.extract (tx.data.off - 3) tx.data.stop
    let digest := intentDigest msg
    let s0 := sigs[0]!
    let sender := t2.signers[0]!
    IO.println s!"tx {t} ({schemeOf s0}):"
    IO.println s!"  as stored          {reasonName (verifyUserSignature env digest sender s0)}"
    IO.println s!"  s flipped          {reasonName (verifyUserSignature env digest sender (xorByte s0 40 1))}"
    IO.println s!"  key flipped        {reasonName (verifyUserSignature env digest sender (xorByte s0 (s0.size - 1) 1))}"
    IO.println s!"  flag 0 -> 2        {reasonName (verifyUserSignature env digest sender (s0.set! 0 2))}"
    IO.println s!"  truncated          {reasonName (verifyUserSignature env digest sender (s0.extract 0 (s0.size - 1)))}"
    IO.println s!"  message flipped    {reasonName (verifyUserSignature env (intentDigest (xorByte msg 10 1)) sender s0)}"
    IO.println s!"  other author       {reasonName (verifyUserSignature env digest (xorByte sender 0 1) s0)}"
    let noSigs := verifyTransaction env msg 0 msg.size #[] #[]
    let twice := verifyTransaction env msg 0 msg.size (sigs.push s0) #[]
    IO.println s!"  no signatures      {reasonName noSigs.verdict}"
    IO.println s!"  one too many       {reasonName twice.verdict}"
    if t2.signers.size == 2 then
      let swapped := verifyTransaction env msg 0 msg.size #[sigs[1]!, sigs[0]!] #[]
      IO.println s!"  sponsored, swapped {reasonName swapped.verdict} [{idxText swapped}]"
      let onlyOne := verifyTransaction env msg 0 msg.size #[sigs[0]!, sigs[0]!] #[]
      IO.println s!"  sponsor missing    {reasonName onlyOne.verdict}"
  -- An existing JWK id keeps its key (sui-core `SignatureVerifier::insert_jwk`; the Move
  -- `update_authenticator_state` keeps the old JWK too): a rotation under the same kid, and
  -- two keys for one kid in a single update, where the first wins.
  let st0 := UserSigJwk.State.start (ZkLogin.Jwks.empty.insert "https://accounts.google.com".toUTF8 "k1".toUTF8 "nOld".toUTF8)
  let u1 := jwkUpdate #["k1", "k2", "k2"] #["nNew", "nA", "nB"]
  let a1 := UserSigJwk.insertUpdate st0.active u1 ⟨0, u1.size⟩
  IO.println s!"jwk update: k1 {showKey a1 "k1"}, k2 {showKey a1 "k2"}, {a1.iss.size} keys"
