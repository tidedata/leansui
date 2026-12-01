import Sui.UserSig
import Sui.UserSigJwk
import Encoding.Hex
import Sys

/-!
# Suites `sig-vectors`, `sig-corpus`, `zklogin`, `poseidon`, `groth16`, compiled by leanc

The item logic of `tools/usersig/Conf.lean` (the `usersigconf` runner official Lean builds),
copied unchanged into namespace `Conf.Sigs`, with a `main` loop leanc can compile: it reads
standard input through `Sys.read` (leanc has no `IO.getStdin`) and splits it into lines itself.
Input: the items `tools/usersig/flatten.py` writes from zui's truth files; output: `DIFF id field
want got` per disagreement, then `RESULT usersig items N agree A disagree D ms T skipped S`. The `ajwk` lines (the JWK set
`Sui.UserSigJwk` extracts, against a sig-corpus header; an extra check of tools/usersig, not a zui
item) are counted apart, in a `RESULT usersig-ajwk` line, and do not set the exit status.

Keep the item logic in step with `tools/usersig/Conf.lean`.
-/

namespace Conf.Sigs
open Sui
open Sui.UserSig


def splitBy (l : ByteArray) (sep : UInt8) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut s := 0
  for i in [0:l.size] do
    if l[i]! == sep then
      out := out.push (l.extract s i)
      s := i + 1
  out := out.push (l.extract s l.size)
  return out

def isDash (b : ByteArray) : Bool := b.size == 1 && b[0]! == 45

def hexVal (c : UInt8) : UInt8 :=
  if c >= 48 && c <= 57 then c - 48 else if c >= 97 && c <= 102 then c - 87 else if c >= 65 && c <= 70 then c - 55 else 0

/-- Hex to bytes; `-` is empty. -/
def unhex (b : ByteArray) : ByteArray := Id.run do
  if isDash b then
    return ByteArray.empty
  let mut out := ByteArray.emptyWithCapacity (b.size / 2)
  for i in [0:b.size / 2] do
    out := out.push ((hexVal b[2 * i]! <<< 4) ||| hexVal b[2 * i + 1]!)
  return out

def str (b : ByteArray) : String := String.fromUTF8! b

/-- A hex-encoded string field (`-`: "null"). -/
def txt (b : ByteArray) : String := if isDash b then "null" else String.fromUTF8! (unhex b)

/-- A plain field (`-`: "null"). -/
def plain (b : ByteArray) : String := if isDash b then "null" else String.fromUTF8! b

def natOf (b : ByteArray) : Nat := Id.run do
  let mut n := 0
  for c in b do
    if c >= 48 && c <= 57 then
      n := n * 10 + (c - 48).toNat
  return n

def boolText (x : Bool) : String := if x then "true" else "false"

/-- `zm,pm,mm,amc,vzpi,vlza,delta,mode,providers` -/
def flagsOf (b : ByteArray) : Flags := Id.run do
  let p := splitBy b 44
  let mut provs : Array Nat := #[]
  if p[8]!.size > 0 then
    for name in splitBy p[8]! 59 do
      provs := provs.push (providerOfName (str name))
  return ⟨p[0]! == "1".toUTF8, p[1]! == "1".toUTF8, p[2]! == "1".toUTF8, p[3]! == "1".toUTF8,
    p[4]! == "1".toUTF8, p[5]! == "1".toUTF8, !(isDash p[6]!), (natOf p[6]!).toUInt64, provs, natOf p[7]!⟩

def aliasesOf (b : ByteArray) : Array AliasSet := Id.run do
  if isDash b then
    return #[]
  let mut out : Array AliasSet := #[]
  for part in splitBy b 59 do
    let kv := splitBy part 58
    let mut al : Array ByteArray := #[]
    if kv[1]!.size > 0 then
      for a in splitBy kv[1]! 44 do
        al := al.push (unhex a)
    out := out.push ⟨unhex kv[0]!, al⟩
  return out

def idxText (r : TxResult) : String := Id.run do
  let mut s := ""
  for i in [0:r.indices.size] do
    if i > 0 then
      s := s ++ ","
    s := s ++ toString r.indices[i]!
  return s

structure Check where
  field : String
  want : String
  got : String

/-- One user signature as zui's `checkUserSig` sees it: parse, address, verify. -/
def checkUserSig (env : Env) (sig msg author : ByteArray) (wantV wantAddr : String) : Array Check := Id.run do
  let digest := intentDigest msg
  let (r, p) := parse sig
  if r != 0 then
    let mut out : Array Check := #[⟨"verdict", wantV, reasonName r⟩]
    if wantAddr != "null" then
      out := out.push ⟨"address", wantAddr, "parse failed"⟩
    return out
  let (ar, a) := address p
  let addrText := if ar == 0 then Hex.encode a else "err:" ++ reasonName ar
  let v := verifyParsed env p digest author
  return #[⟨"address", wantAddr, addrText⟩, ⟨"verdict", wantV, reasonName v⟩]

def envOf (epoch : UInt64) (f : Flags) (hasJwks : Bool) (jwks : ZkLogin.Jwks) : Env :=
  ⟨epoch, f, hasJwks, jwks, true⟩

def debugOr (f : ZkFail.Fail) (okText : String) : String := if f.isNone then okText else f.debug

def frDecHex (s : ByteArray) : String :=
  match Groth16.fromDecimal ZkLogin.fr s with
  | none => "null"
  | some x => Hex.encode (ZkLogin.frBe x)

/-- The checkpoint being worked on (sig-corpus). -/
structure Ckpt where
  blob : ByteArray
  ix : Index
  env : Env
  deriving Inhabited

/-- The intent message of transaction `t`: the 3 intent bytes before its data, and the data. -/
def intentOf (c : Ckpt) (t : Nat) : ByteArray :=
  let tx := c.ix.txs[t]!
  c.blob.extract (tx.data.off - 3) tx.data.stop

def sigOf (c : Ckpt) (t j : Nat) : ByteArray :=
  let tx := c.ix.txs[t]!
  sigBytes c.blob c.ix.sigs[tx.sigFirst + j]!

def xorAt (b : ByteArray) (off : Nat) (x : UInt8) : ByteArray := b.set! off (b[off]! ^^^ x)

def hexNat (b : ByteArray) : Nat := Id.run do
  let mut n := 0
  for c in b do
    n := n * 16 + (hexVal c).toNat
  return n

/-- The groth16 suite's prepare item: the four parts, or the error, and the input count. -/
def checkPrepare (vk : ByteArray) (pvk : ByteArray) (err : String) (nin : ByteArray) (ninErr : String) : Array Check := Id.run do
  let (ok, parts) := Groth16.prepareBytes vk
  let mut out : Array Check := #[]
  if ok then
    if isDash pvk then
      out := out.push ⟨"prepare", "error " ++ err, "ok"⟩
    else
      let want := splitBy pvk 44
      for i in [0:4] do
        out := out.push ⟨"pvk" ++ toString i, str want[i]!, Hex.encode parts[i]!⟩
  else
    out := out.push ⟨"err", err, "InvalidInput"⟩
  let n := Groth16.publicInputsNum vk.size
  if isDash nin then
    out := out.push ⟨"nin_err", ninErr, if n.isNone then "InvalidInput" else "ok"⟩
  else
    out := out.push ⟨"nin", str nin, match n with | none => "none" | some k => toString k⟩
  return out

def verifyText (pvk inputs proof : ByteArray) : String :=
  let parts := splitBy pvk 44
  let (e, ok) := Groth16.verifyBytes (unhex parts[0]!) (unhex parts[1]!) (unhex parts[2]!) (unhex parts[3]!) inputs proof
  if e != "" then e else boolText ok

/-- `#[x] ++ a` (leanc has `++` only on strings and byte arrays). -/
def prepend (x : ByteArray) (a : Array ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[x]
  for y in a do
    out := out.push y
  return out

/-- The checks of one item, or `none` when the line is not an item. -/
def run (p : Array ByteArray) (jwks gjwks : ZkLogin.Jwks) (ck : Ckpt) : Array Check := Id.run do
  let op := str p[0]!
  if op == "ed_verify" then
    return #[⟨"verdict", str p[5]!, reasonName (Ed25519Zip215.verifySlices (unhex p[2]!) (unhex p[3]!) (unhex p[4]!))⟩]
  if op == "ed_sign" then
    let sk := unhex p[2]!
    return #[⟨"signature", str p[4]!, Hex.encode (Ed25519.sign sk (Ed25519.publicKey sk) (unhex p[3]!))⟩]
  if op == "ed_batch" then
    let mut pks : Array ByteArray := #[]
    let mut msgs : Array ByteArray := #[]
    let mut sigs : Array ByteArray := #[]
    if !(isDash p[3]!) then
      for it in splitBy p[3]! 59 do
        let t := splitBy it 44
        pks := pks.push (unhex t[0]!)
        msgs := msgs.push (unhex t[1]!)
        sigs := sigs.push (unhex t[2]!)
    return #[⟨"verdict", str p[2]!, reasonName (Ed25519Zip215.verifyBatch pks msgs sigs)⟩]
  if op == "ec_verify" then
    let k1 := p[2]! == "k".toUTF8
    let keccak := p[3]! == "k".toUTF8
    return #[⟨"verdict", str p[7]!, reasonName (Ecdsa.verifyMsg k1 (unhex p[4]!) (unhex p[5]!) (unhex p[6]!) keccak)⟩]
  if op == "ec_recover" then
    let k1 := p[2]! == "k".toUTF8
    let keccak := p[3]! == "k".toUTF8
    let (code, key) := if k1 then Ecdsa.K1.recover (unhex p[4]!) (unhex p[5]!) keccak
      else Ecdsa.R1.recover (unhex p[4]!) (unhex p[5]!) keccak
    let mut out : Array Check := #[⟨"verdict", str p[6]!, reasonName code⟩]
    out := out.push ⟨"recovered key", plain p[7]!, if code == 0 then Hex.encode key else "null"⟩
    return out
  if op == "user_sig" then
    let env := envOf (natOf p[3]!).toUInt64 (flagsOf p[2]!) (p[4]! == "1".toUTF8) jwks
    return checkUserSig env (unhex p[6]!) (unhex p[7]!) (unhex p[5]!) (str p[8]!) (plain p[9]!)
  if op == "user_tx" then
    let env := envOf 0 (flagsOf p[2]!) false ZkLogin.Jwks.empty
    let msg := unhex p[3]!
    let mut sigs : Array ByteArray := #[]
    if !(isDash p[4]!) then
      for s in splitBy p[4]! 44 do
        sigs := sigs.push (unhex s)
    let r := verifyTransaction env msg 0 msg.size sigs (aliasesOf p[5]!)
    let mut out : Array Check := #[⟨"verdict", str p[6]!, reasonName r.verdict⟩]
    if !(isDash p[7]!) && r.verdict == valid then
      out := out.push ⟨"indices", if p[7]! == "*".toUTF8 then "" else str p[7]!, idxText r⟩
    return out
  if op == "pos" then
    let mut ins : Array ByteArray := #[]
    if !(isDash p[3]!) then
      for s in splitBy p[3]! 44 do
        ins := ins.push (unhex s)
    let (f, outBytes) := if p[2]! == "bytes".toUTF8 then ZkLogin.poseidonBytes ins else ZkLogin.poseidonMerkle ins
    return #[⟨"out", plain p[4]!, if f.isNone then Hex.encode outBytes else "null"⟩,
      ⟨"err", txt p[5]!, if f.isNone then "null" else f.debug⟩]
  if op == "zk_ascii" then
    let (f, h) := ZkLogin.hashAscii (unhex p[2]!) (natOf p[3]!)
    return #[⟨"out", plain p[4]!, if f.isNone then Hex.encode (ZkLogin.frLe h) else "null"⟩,
      ⟨"err", txt p[5]!, if f.isNone then "null" else f.debug⟩]
  if op == "zk_dec" then
    let s := unhex p[2]!
    let frv := Groth16.fromDecimal ZkLogin.fr s
    let fqv := Groth16.fromDecimal Bn254.fq s
    return #[⟨"fr", plain p[3]!, frDecHex s⟩, ⟨"fr_err", txt p[4]!, if frv.isNone then "InvalidInput" else "null"⟩,
      ⟨"fq", txt p[5]!, match fqv with | none => "null" | some x => Groth16.toDecimal (Bn254.fq.leave x)⟩,
      ⟨"fq_err", txt p[6]!, if fqv.isNone then "InvalidInput" else "null"⟩]
  if op == "zk_addr" then
    let seed := match Groth16.fromDecimal ZkLogin.fr (unhex p[2]!) with
      | none => ByteArray.empty
      | some x => ZkLogin.frBe x
    let iss := unhex p[3]!
    return #[⟨"padded", str p[4]!, Hex.encode (ZkLogin.address iss seed true)⟩,
      ⟨"unpadded", str p[5]!, Hex.encode (ZkLogin.address iss seed false)⟩]
  if op == "zk_seed" then
    let (f, h) := ZkLogin.genAddressSeed (unhex p[2]!) (unhex p[3]!) (unhex p[4]!) (unhex p[5]!)
    return #[⟨"out", txt p[6]!, if f.isNone then Groth16.toDecimal (ZkLogin.fr.leave h) else "null"⟩,
      ⟨"err", txt p[7]!, if f.isNone then "null" else f.debug⟩]
  if op == "zk_nonce" then
    let (f, n) := ZkLogin.nonce (unhex p[2]!) (natOf p[3]!).toUInt64 (unhex p[4]!)
    return #[⟨"out", txt p[5]!, if f.isNone then str n else "null"⟩, ⟨"err", txt p[6]!, if f.isNone then "null" else f.debug⟩]
  if op == "zk_checkid" then
    let f := ZkLogin.checkId (unhex p[2]!) (unhex p[3]!) (unhex p[4]!) (unhex p[5]!) (unhex p[6]!) (unhex p[7]!)
    return #[⟨"res", txt p[8]!, debugOr f "true"⟩]
  if op == "zk_checkiss" then
    let f := ZkLogin.checkIss (unhex p[2]!) (unhex p[3]!) (unhex p[4]!)
    return #[⟨"res", txt p[5]!, debugOr f "true"⟩]
  if op == "zk_item" then
    let auth := unhex p[7]!
    let (f, a) := ZkLogin.parse auth 0 auth.size
    if !f.isNone then
      return #[⟨"parse", txt p[8]!, f.debug⟩]
    let mut out : Array Check := #[⟨"parse", txt p[8]!, "ok"⟩, ⟨"iss", txt p[9]!, str a.iss⟩,
      ⟨"kid", txt p[10]!, str a.kid⟩, ⟨"max_epoch", plain p[11]!, toString a.maxEpoch⟩,
      ⟨"eph", plain p[12]!, Hex.encode ((ByteArray.empty.push a.ephFlag) ++ a.ephPk)⟩]
    let unp := ZkLogin.address a.iss a.seed false
    let pad := ZkLogin.address a.iss a.seed true
    out := out.push ⟨"unpadded", plain p[13]!, Hex.encode unp⟩
    out := out.push ⟨"padded", plain p[14]!, Hex.encode pad⟩
    let sender := unhex p[2]!
    let sm := if unp == sender then "unpadded" else if pad == sender then "padded" else "none"
    out := out.push ⟨"sender_match", txt p[15]!, sm⟩
    let epochOk := ZkLogin.checkEpoch a.maxEpoch (natOf p[3]!).toUInt64 (!(isDash p[4]!)) (natOf p[4]!).toUInt64
    out := out.push ⟨"epoch_ok", plain p[16]!, boolText epochOk⟩
    let mut jw := if p[5]! == "1".toUTF8 then gjwks else ZkLogin.Jwks.empty
    if !(isDash p[6]!) then
      let x := splitBy p[6]! 44
      jw := ⟨prepend (unhex x[0]!) jw.iss, prepend (unhex x[1]!) jw.kid, prepend (unhex x[2]!) jw.n⟩
    let names := #["v1", "both", "v2"]
    for m in [0:3] do
      let r := ZkLogin.verify ⟨jw, if m == 0 then 0 else if m == 1 then 1 else 2, true⟩ a
      out := out.push ⟨names[m]!, txt p[17 + m]!, debugOr r "ok"⟩
    return out
  if op == "g16_prepare" then
    return checkPrepare (unhex p[2]!) p[3]! (txt p[4]!) p[5]! (txt p[6]!)
  if op == "g16_verify" then
    return #[⟨"res", txt p[5]!, verifyText p[2]! (unhex p[3]!) (unhex p[4]!)⟩]
  if op == "csig" then
    let t := natOf p[2]!
    let j := natOf p[3]!
    if t >= ck.ix.txs.size || j >= ck.ix.txs[t]!.sigCount then
      return #[⟨"index", "in range", "out of range"⟩]
    let mut sig := sigOf ck t j
    let mut msg := intentOf ck t
    if !(isDash p[4]!) then
      let m := splitBy p[4]! 58
      let off := natOf m[1]!
      let x := (hexNat m[2]!).toUInt8
      if m[0]! == "sig".toUTF8 then
        sig := xorAt sig off x
      else if m[0]! == "msg".toUTF8 then
        msg := xorAt msg off x
    return checkUserSig ck.env sig msg (unhex p[5]!) (str p[6]!) (plain p[7]!)
  if op == "ctx" then
    let t := natOf p[2]!
    if t >= ck.ix.txs.size then
      return #[⟨"index", "in range", "out of range"⟩]
    let tx := ck.ix.txs[t]!
    let d := txSigners ck.blob tx.data.off tx.data.stop
    let mut out : Array Check := #[⟨"system", if p[3]! == "1".toUTF8 then "true" else "false", boolText d.isSystem⟩]
    let mut want := ""
    if !(isDash p[4]!) then
      want := str p[4]!
    let mut got := ""
    for i in [0:d.signers.size] do
      if i > 0 then
        got := got ++ ","
      got := got ++ Hex.encode d.signers[i]!
    out := out.push ⟨"signers", want, got⟩
    let mut sigs : Array ByteArray := #[]
    for j in [0:tx.sigCount] do
      sigs := sigs.push (sigOf ck t j)
    let msg := intentOf ck t
    let r := verifyTransaction ck.env msg 0 msg.size sigs (aliasesOf p[5]!)
    out := out.push ⟨"verdict", str p[6]!, reasonName r.verdict⟩
    if !(isDash p[7]!) && r.verdict == valid then
      out := out.push ⟨"indices", if p[7]! == "*".toUTF8 then "" else str p[7]!, idxText r⟩
    return out
  return #[⟨"op", "known", op⟩]

/-- Is `a` the same set of (iss, kid, n) as `b`? -/
def sameJwks (a b : ZkLogin.Jwks) : Bool := Id.run do
  if a.iss.size != b.iss.size then
    return false
  for k in [0:a.iss.size] do
    match b.lookup a.iss[k]! a.kid[k]! with
    | none => return false
    | some n => if n != a.n[k]! then return false
  return true

/-- `o` is `some n`. -/
def sameN (o : Option ByteArray) (n : ByteArray) : Bool :=
  match o with
  | none => false
  | some x => x == n

/-- Reads items from standard input until it ends; the number of disagreements. -/
def runStdin : IO Nat := do
  let mut items := 0
  let mut agree := 0
  let mut disagree := 0
  let mut skipped := 0
  let mut ajwkItems := 0
  let mut ajwkDiffer := 0
  let mut jwks := ZkLogin.Jwks.empty
  let mut gjwks := ZkLogin.Jwks.empty
  let mut ck : Ckpt := default
  let mut ckOk := false
  let t0 ← IO.monoMsNow
  let mut pending := ByteArray.empty
  let mut going := true
  while going do
    let chunk ← Sys.read 0 (1 <<< 20)
    let mut batch : Array ByteArray := #[]
    if chunk.size == 0 then
      going := false
      if pending.size > 0 then
        batch := batch.push pending
        pending := ByteArray.empty
    else
      let buf := pending ++ chunk
      let mut st := 0
      for i in [0:buf.size] do
        if buf[i]! == 10 then
          batch := batch.push (buf.extract st i)
          st := i + 1
      pending := buf.extract st buf.size
    for line in batch do
        let l := line
        if l.size == 0 then
          continue
        let p := splitBy l 9
        let op := str p[0]!
        if op == "jreset" then
          jwks := ZkLogin.Jwks.empty
          continue
        if op == "jwk" then
          jwks := jwks.insert (unhex p[1]!) (unhex p[2]!) (unhex p[3]!)
          continue
        if op == "gjwk" then
          gjwks := gjwks.insert (unhex p[1]!) (unhex p[2]!) (unhex p[3]!)
          continue
        if op == "skip" then
          skipped := skipped + 1
          continue
        if op == "ajwk" then
          -- the JWK set extracted from the checkpoint that wrote the 0x7 version current here
          -- (not a zui item: counted apart)
          ajwkItems := ajwkItems + 1
          let blob ← IO.FS.readBinFile (str p[1]!)
          let r := index blob
          let got := if r.err != 0 then none else UserSigJwk.lastIn blob r.idx
          match got with
          | none =>
            ajwkDiffer := ajwkDiffer + 1
            IO.println s!"DIFF ajwk {str p[1]!} no authenticator state object"
          | some j =>
            if !(sameJwks j jwks) then
              ajwkDiffer := ajwkDiffer + 1
              IO.println s!"DIFF ajwk {str p[1]!} set differs: {j.iss.size} extracted, {jwks.iss.size} in the header"
              for k in [0:j.iss.size] do
                if !(sameN (jwks.lookup j.iss[k]! j.kid[k]!) j.n[k]!) then
                  IO.println s!"  extracted only: {str j.iss[k]!} {str j.kid[k]!}"
              for k in [0:jwks.iss.size] do
                if !(sameN (j.lookup jwks.iss[k]! jwks.kid[k]!) jwks.n[k]!) then
                  IO.println s!"  header only: {str jwks.iss[k]!} {str jwks.kid[k]!}"
          continue
        if op == "ckpt" then
          let blob ← IO.FS.readBinFile (str p[4]!)
          let r := index blob
          ckOk := r.err == 0
          if !ckOk then
            IO.println s!"DIFF ckpt {str p[1]!} index error {r.err} at {r.at_}"
          ck := ⟨blob, r.idx, envOf (natOf p[2]!).toUInt64 (flagsOf p[3]!) true jwks⟩
          continue
        items := items + 1
        let id := str p[1]!
        if (op == "csig" || op == "ctx") && !ckOk then
          disagree := disagree + 1
          IO.println s!"DIFF {id} checkpoint not indexed"
          continue
        let checks := run p jwks gjwks ck
        let mut ok := true
        for c in checks do
          if c.want != c.got then
            ok := false
            IO.println s!"DIFF {id} {c.field} want={c.want} got={c.got}"
        if ok then
          agree := agree + 1
        else
          disagree := disagree + 1
        if items % 20000 == 0 then
          let tn ← IO.monoMsNow
          IO.eprintln s!"... {items} items, {disagree} disagree, {tn - t0} ms"
  let t1 ← IO.monoMsNow
  IO.println s!"RESULT usersig items {items} agree {agree} disagree {disagree} ms {t1 - t0} skipped {skipped}"
  if ajwkItems > 0 then
    IO.println s!"RESULT usersig-ajwk items {ajwkItems} agree {ajwkItems - ajwkDiffer} disagree {ajwkDiffer} (not zui items: the JWK set extracted from the authenticator state, against the sig-corpus header)"
  return disagree

end Conf.Sigs
