import Sui.Bundle
import Sui.Convert
import Sui.UserSig
import Sui.UserSigJwk
import Sui.UserSigConfig

/-!
# Following the chain: the parts that do not touch the network

`leansui follow` is a pipeline of processes (see `client/Follow*.lean`): fetch tiles download
`<seq>.binpb.zst` from the bucket (or read files), verify tiles decompress, convert and verify
each checkpoint in parallel, and the supervisor commits them in sequence order. Everything here
is the logic those processes run, written so it also runs under official Lean, where
`tests/sui_follow.lean` drives it over the fixtures:

* `checkRaw`: everything a verify tile does to one checkpoint (zstd, conversion, decode,
  certificate, contents, every transaction's digests, the output objects, and every user
  signature under `UserCtx`), timed by stage. The chain link is not part of it: it needs the
  previous checkpoint, which only the committer has.
* `UserCtx`, `userSignatures`: the user-signature check, the JWK set zkLogin needs, and how that
  set follows the chain.
* `Checked`: what a verify tile reports, and its encoding for the rings.
* `Committees`: the prepared committees a verify tile holds, by epoch; the next one is
  installed from an end-of-epoch summary once the committer accepted it.
* `Head`: the committer: the last accepted checkpoint, the chain link (`linkOk`), and the epoch
  handoff.
* `Sched`: which sequence numbers to fetch, a fetch-ahead window, retries with backoff, and the
  order-preserving commit.
* `TipSearch`: finding the newest checkpoint in the bucket with existence probes.
-/

namespace Follow
open Sui

-- ------------------------------------------------------------------ verdicts

/-- Follower-level outcomes beyond `Sui.Verdict`. -/
def vOk : Nat := 0
def vDecode : Nat := 1
def vBadSignature : Nat := 2
def vInsufficientStake : Nat := 3
def vBadBitmap : Nat := 4
def vEpochMismatch : Nat := 5
def vDigestMismatch : Nat := 6
def vChainBreak : Nat := 7
/-- The file or object holds another checkpoint than the one asked for. -/
def vWrongSeq : Nat := 8
/-- zstd or the protobuf conversion failed. -/
def vConvert : Nat := 9
/-- No committee for the checkpoint's epoch (it is not the current or the next one). -/
def vNoCommittee : Nat := 10
/-- Certified, linked and every digest right, but a user signature does not verify. On mainnet
this cannot happen (the validators checked every signature before signing): it is a bug here. -/
def vUserSig : Nat := 11

def verdictCode (v : Verdict) : Nat :=
  match v with
  | .ok => vOk
  | .decode => vDecode
  | .badSignature => vBadSignature
  | .insufficientStake => vInsufficientStake
  | .badBitmap => vBadBitmap
  | .epochMismatch => vEpochMismatch
  | .digestMismatch _ _ => vDigestMismatch
  | .chainBreak => vChainBreak

def verdictName (code : Nat) : String :=
  if code == vOk then "ok" else if code == vDecode then "decode"
  else if code == vBadSignature then "bad_signature"
  else if code == vInsufficientStake then "insufficient_stake"
  else if code == vBadBitmap then "bad_bitmap" else if code == vEpochMismatch then "epoch_mismatch"
  else if code == vDigestMismatch then "digest_mismatch" else if code == vChainBreak then "chain_break"
  else if code == vWrongSeq then "wrong_checkpoint" else if code == vConvert then "convert"
  else if code == vNoCommittee then "no_committee" else if code == vUserSig then "user_signature" else "?"

-- ------------------------------------------------------------------ what a verify tile reports

/-- Stage timings, in microseconds. -/
structure Timing where
  zstdUs : UInt64
  convertUs : UInt64
  indexUs : UInt64
  blsUs : UInt64
  digestsUs : UInt64
  /-- Every user signature (`userSignatures`). -/
  userSigUs : UInt64
  deriving Inhabited

def noTiming : Timing := ⟨0, 0, 0, 0, 0, 0⟩

structure Checked where
  /-- The sequence number that was asked for. -/
  seq : UInt64
  verdict : Nat
  /-- For a digest mismatch: what (`Sui.What` as its name) and which transaction. -/
  detail : String
  epoch : UInt64
  endOfEpoch : Bool
  timestampMs : UInt64
  txs : UInt64
  networkTxs : UInt64
  /-- The summary digest (32 bytes) and `previous_digest` (32, or empty for None). -/
  digest : ByteArray
  previous : ByteArray
  /-- The summary's BCS when it is end-of-epoch: the next committee comes from it. -/
  eoeSummary : ByteArray
  rawBytes : UInt64
  blobBytes : UInt64
  timing : Timing
  /-- User signatures checked, and the transactions whose signatures failed. -/
  userSigs : UInt64
  userSigsBad : UInt64
  /-- The JWK generation the user signatures were checked under (`UserCtx.gen`; 0 when the
  tile's JWK set is not of this checkpoint's epoch, or user signatures are not checked). -/
  jwkGen : UInt64
  /-- The checkpoint changed the JWK state (an `AuthenticatorStateUpdate`, or a new version of
  the authenticator state written); `jwkState` is the state after it (`encodeState`). -/
  jwkChanged : Bool
  jwkState : ByteArray
  /-- After the checkpoint, the tile could check zkLogin signatures: it held a JWK set
  (`UserCtx.hasJwks`), or it held none and the checkpoint wrote the authenticator state, which
  it adopted (see `jwkAfterTx`). -/
  jwkHas : Bool
  /-- User signatures checked by scheme flag (0 Ed25519, 1 secp256k1, 2 secp256r1, 3 MultiSig,
  5 zkLogin, 6 passkey, 7 ML-DSA-65; 4 is unused): 8 counts. -/
  byFlag : Array UInt64
  /-- Signers whose pinned AddressAliases version was not held (`UserSigs.aliasMissing`), the
  AddressAliases versions the checkpoint wrote (`encodeAliases`, empty when none), and the exact
  `(signer, version)` pairs missing (`encodeMissingAliases`, empty when none) for on-demand
  cryptographic bootstrap via `Sui.MidEpochBootstrap`. -/
  aliasMissing : UInt64
  newAliases : ByteArray
  missingAliases : ByteArray
  deriving Inhabited

def Checked.ok (c : Checked) : Bool := c.verdict == vOk

def failedCheck (seq : UInt64) (code : Nat) (detail : String) (raw : Nat) (t : Timing) : Checked :=
  ⟨seq, code, detail, 0, false, 0, 0, 0, ByteArray.empty, ByteArray.empty, ByteArray.empty,
    raw.toUInt64, 0, t, 0, 0, 0, false, ByteArray.empty, false, Array.replicate 8 0, 0, ByteArray.empty, ByteArray.empty⟩

/-- `bytes` with a 32-bit length in front. -/
def putBytes (b : ByteArray) (x : ByteArray) : ByteArray :=
  Fast.push32 b x.size.toUInt64 ++ x

def Checked.encode (c : Checked) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (256 + c.eoeSummary.size + c.jwkState.size + c.missingAliases.size)
  b := Fast.push64 b c.seq
  b := Fast.push64 b c.verdict.toUInt64
  b := Fast.push64 b c.epoch
  b := Fast.push64 b (if c.endOfEpoch then 1 else 0)
  b := Fast.push64 b c.timestampMs
  b := Fast.push64 b c.txs
  b := Fast.push64 b c.networkTxs
  b := Fast.push64 b c.rawBytes
  b := Fast.push64 b c.blobBytes
  b := Fast.push64 b c.timing.zstdUs
  b := Fast.push64 b c.timing.convertUs
  b := Fast.push64 b c.timing.indexUs
  b := Fast.push64 b c.timing.blsUs
  b := Fast.push64 b c.timing.digestsUs
  b := Fast.push64 b c.timing.userSigUs
  b := Fast.push64 b c.userSigs
  b := Fast.push64 b c.userSigsBad
  b := Fast.push64 b c.jwkGen
  b := Fast.push64 b (if c.jwkChanged then 1 else 0)
  for i in [0:8] do
    b := Fast.push64 b (if i < c.byFlag.size then c.byFlag[i]! else 0)
  b := Fast.push64 b c.aliasMissing
  b := Fast.push64 b (if c.jwkHas then 1 else 0)
  b := putBytes b c.digest
  b := putBytes b c.previous
  b := putBytes b c.detail.toUTF8
  b := putBytes b c.eoeSummary
  b := putBytes b c.jwkState
  b := putBytes b c.newAliases
  if c.missingAliases.size > 0 then
    b := putBytes b c.missingAliases
  return b

/-- Reads a length-prefixed field at `o`; the bytes and the offset after them. -/
def getBytes (b : ByteArray) (o : Nat) : ByteArray × Nat :=
  let n := (Fast.le32 b o).toNat
  if o + 4 + n > b.size then (ByteArray.empty, b.size) else (b.extract (o + 4) (o + 4 + n), o + 4 + n)

/-- Word `i` of an encoded `Checked`. -/
def word (b : ByteArray) (i : Nat) : UInt64 := Fast.le64 b (8 * i)

def Checked.decode (b : ByteArray) : Checked := Id.run do
  let t : Timing := ⟨word b 9, word b 10, word b 11, word b 12, word b 13, word b 14⟩
  let mut flags : Array UInt64 := #[]
  for i in [0:8] do
    flags := flags.push (word b (19 + i))
  let (digest, o1) := getBytes b 232
  let (previous, o2) := getBytes b o1
  let (detail, o3) := getBytes b o2
  let (eoe, o4) := getBytes b o3
  let (jwk, o5) := getBytes b o4
  let (al, o6) := getBytes b o5
  let missing := if o6 + 4 <= b.size then (getBytes b o6).1 else ByteArray.empty
  return ⟨word b 0, (word b 1).toNat, String.fromUTF8! detail, word b 2, word b 3 == 1, word b 4,
    word b 5, word b 6, digest, previous, eoe, word b 7, word b 8, t, word b 15, word b 16,
    word b 17, word b 18 == 1, jwk, word b 28 == 1, flags, word b 27, al, missing⟩

-- ------------------------------------------------------------------ committees by epoch

/-- The prepared committees a verify tile can use: the current epoch's and, after an epoch
change, the next one's (older ones are dropped). -/
structure Committees where
  list : Array PreparedCommittee
  deriving Inhabited

def Committees.single (p : PreparedCommittee) : Committees := ⟨#[p]⟩

def Committees.find (cs : Committees) (epoch : UInt64) : Option PreparedCommittee := Id.run do
  for p in cs.list do
    if p.committee.epoch == epoch then
      return some p
  return none

/-- The highest epoch held (0 when empty). -/
def Committees.maxEpoch (cs : Committees) : UInt64 := Id.run do
  let mut m : UInt64 := 0
  for p in cs.list do
    if p.committee.epoch > m then
      m := p.committee.epoch
  return m

/-- Adds a committee, keeping the two newest. -/
def Committees.add (cs : Committees) (p : PreparedCommittee) : Committees := Id.run do
  if (cs.find p.committee.epoch).isSome then
    return cs
  let mut out : Array PreparedCommittee := #[p]
  let mut best := 0
  let mut bestEpoch : UInt64 := 0
  for i in [0:cs.list.size] do
    if cs.list[i]!.committee.epoch >= bestEpoch then
      best := i
      bestEpoch := cs.list[i]!.committee.epoch
  if cs.list.size > 0 then
    out := out.push cs.list[best]!
  return ⟨out⟩

/-- The committee that an accepted end-of-epoch summary (its BCS) installs; `none` if the
summary does not carry a usable one. -/
def committeeOfSummary (summary : ByteArray) : Option PreparedCommittee :=
  let s := Summary.parse summary ⟨0, summary.size⟩
  if !s.ok || !s.endOfEpoch then none
  else
    let nc := Committee.ofSummary summary s
    if nc.err != 0 then none else prepare nc.committee

-- ------------------------------------------------------------------ one checkpoint

/-- A checkpoint taken apart, before its certificate is checked. -/
structure Opened where
  /-- `vOk`, or why it failed. -/
  verdict : Nat
  detail : String
  blob : ByteArray
  idx : Index
  summary : Summary
  timing : Timing
  rawBytes : Nat
  deriving Inhabited

def badOpen (code : Nat) (why : String) (t : Timing) (raw : Nat) : Opened :=
  ⟨code, why, ByteArray.empty, default, default, t, raw⟩

def nanosToUs (a b : Nat) : UInt64 := ((b - a) / 1000).toUInt64

/-- Decompresses and converts (when `proto`) and indexes `raw`, which should hold checkpoint
`seq`. -/
def openRaw (seq : UInt64) (raw : ByteArray) (proto : Bool) : IO Opened := do
  let mut t := noTiming
  let mut blob := raw
  if proto then
    let t0 ← IO.monoNanosNow
    let (p, why) := Zstd.decompress raw
    let t1 ← IO.monoNanosNow
    t := { t with zstdUs := nanosToUs t0 t1 }
    if why != "" then
      return badOpen vConvert s!"zstd: {why}" t raw.size
    let r := protoToBlob p
    let t2 ← IO.monoNanosNow
    t := { t with convertUs := nanosToUs t1 t2 }
    if r.err != "" then
      return badOpen vConvert r.err t raw.size
    blob := r.blob
  let t0 ← IO.monoNanosNow
  let r := index blob
  let s := Summary.parse blob r.idx.summary
  let t1 ← IO.monoNanosNow
  t := { t with indexUs := nanosToUs t0 t1 }
  if r.err != 0 || !s.ok then
    return ⟨vDecode, s!"{Bcs.errName r.err} at {r.at_}", blob, r.idx, s, t, raw.size⟩
  if s.sequenceNumber != seq then
    return ⟨vWrongSeq, s!"holds checkpoint {s.sequenceNumber}", blob, r.idx, s, t, raw.size⟩
  return ⟨vOk, "", blob, r.idx, s, t, raw.size⟩

-- ------------------------------------------------------------------ user signatures

/-! ## User signatures

Every user transaction's signatures are checked with sui-node's rules (`Sui.UserSig`): the
signature flags of the epoch's protocol version (`Sui.UserSigConfig`), the epoch for zkLogin's
max-epoch rule, and the JWK set sui-node's `SignatureVerifier` held (`Sui.UserSigJwk.State`).
A certified checkpoint whose user signature fails here is refused like any other failure, and
it is a bug here, not on mainnet: two thirds of the stake checked those signatures before
signing (SUI-SPEC §10).

The JWK set follows the chain, so it depends on the order of checkpoints while verify tiles work
in parallel. Each tile holds the set as of the last checkpoint the supervisor committed, with a
generation number (`UserCtx.gen`), and applies the checkpoint's own updates transaction by
transaction (`jwkAfterTx`). Its result says which generation it used and, when the checkpoint
changed the set, the set after it. The supervisor commits in order and knows the current
generation: a result made under an older one that failed a user signature, or that changed the
set, is verified again (`commitReverify`) once the tiles have the current set. Within an epoch
the set only grows, so a result that passed under an older generation stands. At an end of
epoch the supervisor starts the next epoch's set (`State.newEpoch`) and sends it before the next
committee, and a tile verifies nothing of the next epoch before that committee arrives. -/

/-- A JWK set for the rings: the count, then each (iss, kid, n) with a 32-bit length. -/
def encodeJwks (b0 : ByteArray) (j : ZkLogin.Jwks) : ByteArray := Id.run do
  let mut b := Fast.push64 b0 j.iss.size.toUInt64
  for k in [0:j.iss.size] do
    b := putBytes b j.iss[k]!
    b := putBytes b j.kid[k]!
    b := putBytes b j.n[k]!
  return b

def decodeJwks (b : ByteArray) (o0 : Nat) : ZkLogin.Jwks × Nat := Id.run do
  if o0 + 8 > b.size then
    return (ZkLogin.Jwks.empty, b.size)
  let n := (Fast.le64 b o0).toNat
  let mut o := o0 + 8
  let mut iss : Array ByteArray := #[]
  let mut kid : Array ByteArray := #[]
  let mut ns : Array ByteArray := #[]
  for _ in [0:n] do
    if o >= b.size then
      break
    let (a, o1) := getBytes b o
    let (k, o2) := getBytes b o1
    let (m, o3) := getBytes b o2
    iss := iss.push a
    kid := kid.push k
    ns := ns.push m
    o := o3
  return (⟨iss, kid, ns⟩, o)

def encodeState (s : UserSigJwk.State) : ByteArray :=
  encodeJwks (encodeJwks (ByteArray.emptyWithCapacity 65536) s.base) s.active

def decodeState (b : ByteArray) : UserSigJwk.State :=
  let (base, o) := decodeJwks b 0
  let (active, _) := decodeJwks b o
  ⟨base, active⟩

/-! ### Address aliases

Since protocol 1.6x an account can let other addresses sign for it: its `AddressAliases` object
(`0x2::address_alias::AddressAliases { id, aliases: vector<address> }`, a derived object under
0xa keyed by the account's address) lists them, and the contents (V2) pin, per signature, the
version of the signer's object the validators used. The check needs that version's `aliases`.
The follower learns AddressAliases objects from the verified output objects of every checkpoint
it checks (`aliasesIn`), keyed by id and version, so a pinned version written while following is
checked exactly. A version written before the follower started cannot be had from the bucket: the
transaction is then checked with every signature verified and the signer allowed to be satisfied
by any address that signed (`aliasMissing` counts these), and the supervisor reports it and keeps
a copy (see `docs/LIVE.md`). -/

/-- One version of an AddressAliases object. -/
structure AliasEntry where
  id : ByteArray
  version : UInt64
  aliases : Array ByteArray
  deriving Inhabited

/-- The 0x2 address. -/
def frameworkAddress : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for _ in [0:31] do
    b := b.push 0
  return b.push 2

def pushStr (b : ByteArray) (x : String) : ByteArray :=
  (b.push x.toUTF8.size.toUInt8) ++ x.toUTF8

/-- `MoveObjectType::Other(0x2::address_alias::AddressAliases)` as it starts an `Object`:
`Data::Move`, `Other`, then the struct tag with no type arguments. -/
def aliasTypeBytes : ByteArray :=
  (pushStr (pushStr ((ByteArray.empty.push 0).push 0 ++ frameworkAddress) "address_alias") "AddressAliases").push 0

/-- sui-types `address_aliases_object_id`: the derived object under 0xa keyed by
`DerivedObjectKey<0x2::address_alias::AliasKey>(address)`:
`Blake2b256(0xf0 ++ 0xa ++ u64 32 ++ address ++ BCS(TypeTag))`. -/
def aliasObjectId (address : ByteArray) : ByteArray := Id.run do
  let mut parent := ByteArray.emptyWithCapacity 32
  for _ in [0:31] do
    parent := parent.push 0
  parent := parent.push 10
  let mut tag := (ByteArray.empty.push 7) ++ frameworkAddress
  tag := pushStr (pushStr tag "derived_object") "DerivedObjectKey"
  tag := ((tag.push 1).push 7) ++ frameworkAddress
  tag := (pushStr (pushStr tag "address_alias") "AliasKey").push 0
  let m := (ByteArray.empty.push 0xf0) ++ parent
  return Blake2b.hash256 ((Fast.push64 m 32) ++ address ++ tag)

/-- If the object at `o` is an AddressAliases object: its id, version and `aliases`. -/
def aliasesOfObject (b : ByteArray) (o : Bcs.Span) : Option AliasEntry := Id.run do
  let t := aliasTypeBytes
  if o.len < t.size + 9 + 33 || !(Fast.sameAt b o.off t 0 t.size) then
    return none
  -- has_public_transfer, version, contents
  let at_ := o.off + t.size
  let version := Bcs.u64At b (at_ + 1)
  let n := Bcs.length b (Bcs.start (at_ + 9))
  if n.cur.err != 0 || n.val < 33 then
    return none
  let id := b.extract n.cur.pos (n.cur.pos + 32)
  let k := Bcs.length b (Bcs.start (n.cur.pos + 32))
  if k.cur.err != 0 || 32 + (k.cur.pos - n.cur.pos - 32) + 32 * k.val != n.val then
    return none
  let mut aliases : Array ByteArray := #[]
  for i in [0:k.val] do
    aliases := aliases.push (b.extract (k.cur.pos + 32 * i) (k.cur.pos + 32 * i + 32))
  return some ⟨id, version, aliases⟩

/-- The AddressAliases objects written by transaction `t` (its output objects). -/
def aliasesIn (b : ByteArray) (ix : Index) (t : Nat) : Array AliasEntry := Id.run do
  let tx := ix.txs[t]!
  let mut out : Array AliasEntry := #[]
  for k in [0:tx.outCount] do
    match aliasesOfObject b ix.objs[tx.outFirst + k]! with
    | some e => out := out.push e
    | none => pure ()
  return out

def findAlias (es : Array AliasEntry) (id : ByteArray) (version : UInt64) : Option AliasEntry := Id.run do
  for e in es do
    if e.version == version && e.id == id then
      return some e
  return none

/-- Keeps the newest `aliasCap` entries. -/
def aliasCap : Nat := 4096

def addAliases (es : Array AliasEntry) (more : Array AliasEntry) : Array AliasEntry := Id.run do
  let mut out := es
  for e in more do
    if (findAlias out e.id e.version).isNone then
      out := out.push e
  if out.size > aliasCap then
    let mut kept : Array AliasEntry := #[]
    for i in [out.size - aliasCap:out.size] do
      kept := kept.push out[i]!
    return kept
  return out

def encodeAliases (es : Array AliasEntry) : ByteArray := Id.run do
  let mut b := Fast.push64 (ByteArray.emptyWithCapacity 64) es.size.toUInt64
  for e in es do
    b := Fast.push64 (Fast.push64 (b ++ e.id) e.version) e.aliases.size.toUInt64
    for a in e.aliases do
      b := b ++ a
  return b

def decodeAliases (b : ByteArray) (o0 : Nat) : Array AliasEntry := Id.run do
  if o0 + 8 > b.size then
    return #[]
  let n := (Fast.le64 b o0).toNat
  let mut o := o0 + 8
  let mut out : Array AliasEntry := #[]
  for _ in [0:n] do
    if o + 48 > b.size then
      break
    let id := b.extract o (o + 32)
    let v := Fast.le64 b (o + 32)
    let k := (Fast.le64 b (o + 40)).toNat
    o := o + 48
    let mut as : Array ByteArray := #[]
    for _ in [0:k] do
      if o + 32 <= b.size then
        as := as.push (b.extract o (o + 32))
      o := o + 32
    out := out.push ⟨id, v, as⟩
  return out

/-- One signer whose pinned `AddressAliases` version was missing during verification. -/
structure MissingAlias where
  signer : ByteArray
  version : UInt64
  deriving Inhabited

def addMissingAlias (ms : Array MissingAlias) (signer : ByteArray) (version : UInt64) : Array MissingAlias := Id.run do
  for m in ms do
    if m.version == version && m.signer == signer then
      return ms
  return ms.push ⟨signer, version⟩

def encodeMissingAliases (ms : Array MissingAlias) : ByteArray := Id.run do
  let mut b := Fast.push64 (ByteArray.emptyWithCapacity (8 + 40 * ms.size)) ms.size.toUInt64
  for m in ms do
    b := Fast.push64 (b ++ m.signer) m.version
  return b

def decodeMissingAliases (b : ByteArray) (o0 : Nat) : Array MissingAlias := Id.run do
  if o0 + 8 > b.size then
    return #[]
  let n := (Fast.le64 b o0).toNat
  let mut o := o0 + 8
  let mut out : Array MissingAlias := #[]
  for _ in [0:n] do
    if o + 40 > b.size then
      break
    let signer := b.extract o (o + 32)
    let ver := Fast.le64 b (o + 32)
    out := out.push ⟨signer, ver⟩
    o := o + 40
  return out

/-- Contents V2's pinned AddressAliases versions: per transaction, per signature, the version or
`noPin`. Empty lists for V1 contents. -/
def noPin : UInt64 := 0xFFFFFFFFFFFFFFFF

def contentPins (b : ByteArray) (ix : Index) : Array (Array UInt64) := Id.run do
  let variant := Bcs.uleb32 b (Bcs.start ix.contents.off)
  let n := Bcs.length b variant.cur
  let mut out : Array (Array UInt64) := #[]
  if variant.val != 1 || n.cur.err != 0 then
    return out
  let mut c := n.cur
  for _ in [0:n.val] do
    c := Bcs.take b c 66
    let k := Bcs.length b c
    c := k.cur
    let mut pins : Array UInt64 := #[]
    for _ in [0:k.val] do
      c := Bcs.bytes b c
      let op := Bcs.option b c
      if op.val == 1 then
        pins := pins.push (Bcs.u64At b op.cur.pos)
        c := Bcs.u64 b op.cur
      else
        pins := pins.push noPin
        c := op.cur
    if c.err != 0 then
      break
    out := out.push pins
  return out

/-- The first transaction whose envelope signatures are not, byte for byte and in order, the ones
the contents list for it (`ix.txs.size` when all are). No digest covers an envelope's signatures
(the transaction digest is over `TransactionData` only); the contents, which the summary's
`content_digest` covers, hold the signatures the validators certified. A blob made from a
`.binpb.zst` (`Convert`) takes its envelopes' signatures from the contents, as zui's converter
does; a `.chk` file from a source may not. System transactions are left out: their signatures are
never checked (genesis's envelope carries an empty signature its contents do not list). -/
def uncertifiedSigs (b : ByteArray) (ix : Index) : Nat := Id.run do
  let sl := contentSignatures b ix.contents
  if !sl.ok then
    return 0
  for i in [0:ix.txs.size] do
    if i >= sl.lists.size then
      return i
    let tx := ix.txs[i]!
    let l := sl.lists[i]!
    let t := UserSig.txSigners b tx.data.off tx.data.stop
    if t.ok && t.isSystem then
      continue
    if sl.v1 then
      -- the list as it is encoded: the count, then the signatures
      let k := Bcs.length b (Bcs.start l.raw.off)
      let first := if tx.sigCount == 0 then 0 else ix.sigs[tx.sigFirst]!.off
      let stop := if tx.sigCount == 0 then 0 else ix.sigs[tx.sigFirst + tx.sigCount - 1]!.stop
      let n := l.raw.stop - k.cur.pos
      if k.cur.err != 0 || k.val != tx.sigCount || stop - first != n || !(Fast.sameAt b first b k.cur.pos n) then
        return i
    else
      if l.parts.size != tx.sigCount then
        return i
      for j in [0:tx.sigCount] do
        let e := ix.sigs[tx.sigFirst + j]!
        let c := l.parts[j]!
        if e.len != c.len || !(Fast.sameAt b e.off b c.off c.len) then
          return i
  return ix.txs.size

/-- What a verify tile checks user signatures with. -/
structure UserCtx where
  /-- false: user signatures are not checked (the committee handoff of the bundle extension,
  which accepts nothing into the chain, and the tests of the certificate path). -/
  check : Bool
  /-- The protocol version of each epoch known (the newest few). -/
  epochs : Array UInt64
  pvs : Array UInt64
  /-- false: no JWK set is known, and zkLogin signatures fail (closed). -/
  hasJwks : Bool
  /-- The epoch `state` is the verifier's map of, and its generation (from 1). -/
  jwkEpoch : UInt64
  gen : UInt64
  state : UserSigJwk.State
  /-- The AddressAliases object versions known (see "Address aliases"). -/
  aliases : Array AliasEntry
  deriving Inhabited

def UserCtx.off : UserCtx := ⟨false, #[], #[], false, 0, 0, ⟨ZkLogin.Jwks.empty, ZkLogin.Jwks.empty⟩, #[]⟩

def UserCtx.pvOf (u : UserCtx) (epoch : UInt64) : Option UInt64 := Id.run do
  for i in [0:u.epochs.size] do
    if u.epochs[i]! == epoch then
      return some u.pvs[i]!
  return none

/-- Records epoch `epoch`'s protocol version, keeping the newest four. -/
def UserCtx.addEpoch (u : UserCtx) (epoch pv : UInt64) : UserCtx := Id.run do
  if (u.pvOf epoch).isSome then
    return u
  let mut es : Array UInt64 := #[]
  let mut ps : Array UInt64 := #[]
  let skip := if u.epochs.size >= 4 then u.epochs.size - 3 else 0
  for i in [skip:u.epochs.size] do
    es := es.push u.epochs[i]!
    ps := ps.push u.pvs[i]!
  return { u with epochs := es.push epoch, pvs := ps.push pv }

/-- The tile's JWK set replaced by the supervisor's (`jwkMessage`). -/
def UserCtx.setJwks (u : UserCtx) (has : Bool) (epoch gen : UInt64) (s : UserSigJwk.State) : UserCtx :=
  { u with hasJwks := has, jwkEpoch := epoch, gen := gen, state := s }

/-- The supervisor's JWK message: has, epoch, generation, then the state. -/
def jwkMessage (has : Bool) (epoch gen : UInt64) (s : UserSigJwk.State) : ByteArray :=
  Fast.push64 (Fast.push64 (Fast.push64 (ByteArray.emptyWithCapacity 65536) (if has then 1 else 0)) epoch) gen ++ encodeState s

def UserCtx.applyMessage (u : UserCtx) (m : ByteArray) : UserCtx :=
  if m.size < 24 then u
  else u.setJwks (word m 0 == 1) (word m 1) (word m 2) (decodeState (m.extract 24 m.size))

/-- The supervisor's message with newly committed AddressAliases versions: the generation, then
the entries. -/
def aliasMessage (gen : UInt64) (es : Array AliasEntry) : ByteArray :=
  Fast.push64 (ByteArray.emptyWithCapacity 64) gen ++ encodeAliases es

def UserCtx.applyAliases (u : UserCtx) (m : ByteArray) : UserCtx :=
  if m.size < 16 then u
  else { u with gen := word m 0, aliases := addAliases u.aliases (decodeAliases m 8) }

/-- The JWK state after transaction `t`, and whether it changed. Only system transactions can
touch it: an `AuthenticatorStateUpdate` (kind 4) inserts its `new_active_jwks` into the
verifier's map, and the authenticator state object a system transaction writes (the update, or
the end-of-epoch expiry) becomes the new `base`. `adopt`: there is no map so far (none could be
authenticated), so a written state, which its checkpoint's certificate covers, becomes the map
too. -/
def jwkAfterTx (s : UserSigJwk.State) (b : ByteArray) (ix : Index) (t : Nat) (adopt : Bool) : UserSigJwk.State × Bool := Id.run do
  let tx := ix.txs[t]!
  let mut st := s
  let mut changed := false
  if txKind b tx.data == 4 then
    st := { st with active := UserSigJwk.insertUpdate st.active b tx.data }
    changed := true
  for k in [0:tx.outCount] do
    match UserSigJwk.ofObject b ix.objs[tx.outFirst + k]! with
    | none => pure ()
    | some j =>
      st := if adopt then ⟨j, j⟩ else { st with base := j }
      changed := true
  return (st, changed)

/-- Does transaction `t` write the authenticator state (an output object `ofObject` reads)? -/
def jwkWrites (b : ByteArray) (ix : Index) (t : Nat) : Bool := Id.run do
  let tx := ix.txs[t]!
  for k in [0:tx.outCount] do
    if (UserSigJwk.ofObject b ix.objs[tx.outFirst + k]!).isSome then
      return true
  return false

/-- What the user-signature check found in one checkpoint. -/
structure UserSigs where
  /-- Signatures checked, and user transactions. -/
  checked : Nat
  txs : Nat
  /-- User transactions whose signatures failed; the first one and its verdict. -/
  bad : Nat
  firstBad : Nat
  reason : String
  /-- The JWK generation used (see `Checked.jwkGen`), and the state after the checkpoint. -/
  gen : UInt64
  changed : Bool
  state : UserSigJwk.State
  /-- A JWK set is held after the checkpoint (see `Checked.jwkHas`). -/
  has : Bool
  /-- Signatures checked by scheme flag (see `Checked.byFlag`). -/
  byFlag : Array UInt64
  /-- Signers whose pinned AddressAliases version is not held (see "Address aliases"), the
  AddressAliases versions this checkpoint wrote, and the distinct `(signer, version)` pairs
  missing for on-demand cryptographic resolution. -/
  aliasMissing : Nat
  newAliases : Array AliasEntry
  missingAliases : Array MissingAlias
  deriving Inhabited

/-- Every user signature of a verified checkpoint, in transaction order, with the JWK set as it
stands at each transaction. System transactions carry no user signature to check (sui-node never
runs the check on them; `Sui.UserSig.verifyCheckpoint`); they are where the JWK set changes.

With no JWK set (`hasJwks` false: none was found at startup, or what was found is under no
certificate), the first authenticator state a system transaction writes is adopted, and the
transactions after it are checked against it; `has` reports it to the supervisor. -/
def userSignatures (u : UserCtx) (b : ByteArray) (ix : Index) (epoch : UInt64) : UserSigs := Id.run do
  let none8 : Array UInt64 := Array.replicate 8 0
  if !u.check then
    return ⟨0, 0, 0, 0, "", 0, false, u.state, u.hasJwks, none8, 0, #[], #[]⟩
  let gen := if u.jwkEpoch == epoch then u.gen else 0
  match u.pvOf epoch with
  | none => return ⟨0, 0, 1, 0, s!"no protocol version known for epoch {epoch}", gen, false, u.state, u.hasJwks, none8, 0, #[], #[]⟩
  | some pv =>
    let flags := UserSigConfig.flagsFor pv.toNat
    let mut st := u.state
    let mut has := u.hasJwks
    let mut changed := false
    let mut checked := 0
    let mut txs := 0
    let mut bad := 0
    let mut firstBad := 0
    let mut reason := ""
    let mut byFlag := none8
    let pins := contentPins b ix
    let mut aliasMissing := 0
    let mut newAliases : Array AliasEntry := #[]
    let mut missingAliases : Array MissingAlias := #[]
    for i in [0:ix.txs.size] do
      let tx := ix.txs[i]!
      let t := UserSig.txSigners b tx.data.off tx.data.stop
      if !t.ok then
        if bad == 0 then
          firstBad := i
          reason := UserSig.reasonName UserSig.badTransaction
        bad := bad + 1
      else if t.isSystem then
        let (s2, ch) := jwkAfterTx st b ix i (!has)
        st := s2
        changed := changed || ch
        if !has && jwkWrites b ix i then
          has := true
      else
        let env : UserSig.Env := ⟨epoch, flags, has, st.active, true⟩
        -- the signers' AddressAliases, where the contents pin a version
        let mut sets : Array UserSig.AliasSet := #[]
        if i < pins.size then
          let pv := pins[i]!
          for j in [0:t.signers.size] do
            if j < pv.size && pv[j]! != noPin then
              let id := aliasObjectId t.signers[j]!
              match findAlias newAliases id pv[j]! with
              | some e => sets := sets.push ⟨t.signers[j]!, e.aliases⟩
              | none =>
                match findAlias u.aliases id pv[j]! with
                | some e => sets := sets.push ⟨t.signers[j]!, e.aliases⟩
                | none =>
                  -- not held: record `(signer, version)` for on-demand bootstrap; in offline
                  -- fallback mode any address that signed may satisfy it (signature still verified)
                  aliasMissing := aliasMissing + 1
                  missingAliases := addMissingAlias missingAliases t.signers[j]! pv[j]!
                  let mut any : Array ByteArray := #[t.signers[j]!]
                  for k in [0:tx.sigCount] do
                    let (pr, p) := UserSig.parse (UserSig.sigBytes b ix.sigs[tx.sigFirst + k]!)
                    if pr == 0 then
                      let (ar, a) := UserSig.address p
                      if ar == 0 then
                        any := any.push a
                  sets := sets.push ⟨t.signers[j]!, any⟩
        let r := UserSig.verifyTxSignatures env b ix tx sets
        checked := checked + tx.sigCount
        txs := txs + 1
        for j in [0:tx.sigCount] do
          let l := Bcs.length b (Bcs.start ix.sigs[tx.sigFirst + j]!.off)
          if l.val > 0 && l.cur.pos < b.size then
            let fl := b[l.cur.pos]!.toNat
            if fl < 8 then
              byFlag := byFlag.set! fl (byFlag[fl]! + 1)
        if r.verdict != UserSig.valid then
          if bad == 0 then
            firstBad := i
            reason := UserSig.reasonName r.verdict
          bad := bad + 1
      if t.ok then
        let w := aliasesIn b ix i
        if w.size > 0 then
          newAliases := addAliases newAliases w
    return ⟨checked, txs, bad, firstBad, reason, gen, changed, st, has, byFlag, aliasMissing, newAliases, missingAliases⟩

/-- Verifies an opened checkpoint under `p` (its epoch's committee): the certificate (the
pairing only when everything before it passed), contents, transactions, output objects, then
every user signature under `u`. -/
def verifyOpenedWith (p : PreparedCommittee) (u : UserCtx) (o : Opened) : IO Checked := do
  let b := o.blob
  let ix := o.idx
  let s := o.summary
  let si := SigInfo.parse b ix.sig
  let sigOk := (Bls.signatureOfBytes (b.extract si.signature (si.signature + 48))).isSome
  let t0 ← IO.monoNanosNow
  let mut v := verifyIndexed p.committee b ix none ⟨sigOk, true⟩
  if v.isOk then
    v := verifyOutputObjects b ix
  let t1 ← IO.monoNanosNow
  let mut blsUs : UInt64 := 0
  if !beforePairing v then
    let bls := blsCheck p b ix
    let t2 ← IO.monoNanosNow
    blsUs := nanosToUs t1 t2
    if !bls.valid then
      v := .badSignature
  let mut code := verdictCode v
  let mut detail := match v with
    | .digestMismatch w i => s!"{w.name} {i}"
    | _ => ""
  -- user signatures: only on a checkpoint that verified, and only the ones its contents certify
  -- (others are bytes a source changed, not signatures the validators checked)
  let uncertified := if v.isOk && u.check then uncertifiedSigs b ix else ix.txs.size
  if uncertified < ix.txs.size then
    code := vDigestMismatch
    detail := s!"signatures of transaction {uncertified}: not the ones the contents certify"
  let t3 ← IO.monoNanosNow
  let us := if v.isOk && uncertified >= ix.txs.size then userSignatures u b ix s.epoch
    else ⟨0, 0, 0, 0, "", 0, false, u.state, u.hasJwks, Array.replicate 8 0, 0, #[], #[]⟩
  let t4 ← IO.monoNanosNow
  if us.bad > 0 then
    code := vUserSig
    detail := s!"transaction {us.firstBad}: {us.reason}" ++ (if us.bad > 1 then s!" ({us.bad} transactions)" else "")
  let t := { o.timing with blsUs := blsUs, digestsUs := nanosToUs t0 t1, userSigUs := nanosToUs t3 t4 }
  let prev := if s.hasPrevious then b.extract s.previousDigest (s.previousDigest + 32) else ByteArray.empty
  return ⟨s.sequenceNumber, code, detail, s.epoch, s.endOfEpoch, s.timestampMs,
    ix.txs.size.toUInt64, s.networkTotalTransactions, summaryDigest b ix.summary, prev,
    (if s.endOfEpoch then ix.summary.bytes b else ByteArray.empty), o.rawBytes.toUInt64,
    b.size.toUInt64, t, us.checked.toUInt64, us.bad.toUInt64, us.gen, us.changed,
    (if us.changed then encodeState us.state else ByteArray.empty), us.has, us.byFlag, us.aliasMissing.toUInt64,
    (if us.newAliases.size > 0 then encodeAliases us.newAliases else ByteArray.empty),
    (if us.missingAliases.size > 0 then encodeMissingAliases us.missingAliases else ByteArray.empty)⟩

/-- `verifyOpenedWith` without the user signatures. -/
def verifyOpened (p : PreparedCommittee) (o : Opened) : IO Checked := verifyOpenedWith p UserCtx.off o

/-- The whole check of one checkpoint (`raw` is a `.binpb.zst` when `proto`, a blob otherwise)
under the committees held and `u`. A checkpoint of an epoch whose committee is not held yet gets
`vNoCommittee`; a verify tile keeps it until the committee arrives (see `Committees.add` and
`commitNextGen`). -/
def checkRawWith (cs : Committees) (u : UserCtx) (seq : UInt64) (raw : ByteArray) (proto : Bool) : IO Checked := do
  let o ← openRaw seq raw proto
  if o.verdict != vOk then
    return failedCheck seq o.verdict o.detail raw.size o.timing
  match cs.find o.summary.epoch with
  | none =>
    let c := failedCheck seq vNoCommittee s!"epoch {o.summary.epoch}" raw.size o.timing
    return { c with epoch := o.summary.epoch }
  | some p => verifyOpenedWith p u o

/-- Like `checkRawWith`, and also returns the already-decompressed canonical BCS checkpoint blob
(`0x01 ++ BCS(CheckpointData)`) when verification succeeds so callers avoid decoding twice. -/
def checkRawWithBlob (cs : Committees) (u : UserCtx) (seq : UInt64) (raw : ByteArray) (proto : Bool) : IO (Checked × ByteArray) := do
  let o ← openRaw seq raw proto
  if o.verdict != vOk then
    return (failedCheck seq o.verdict o.detail raw.size o.timing, ByteArray.empty)
  match cs.find o.summary.epoch with
  | none =>
    let c := failedCheck seq vNoCommittee s!"epoch {o.summary.epoch}" raw.size o.timing
    return ({ c with epoch := o.summary.epoch }, ByteArray.empty)
  | some p =>
    let c ← verifyOpenedWith p u o
    return (c, if c.ok then o.blob else ByteArray.empty)

/-- `checkRawWith` without the user signatures. -/
def checkRaw (cs : Committees) (seq : UInt64) (raw : ByteArray) (proto : Bool) : IO Checked :=
  checkRawWith cs UserCtx.off seq raw proto

/-- The checks of a checkpoint whose summary digest is already trusted (`digest`: an end of epoch
the bundle walk certified): the summary is that one, and the contents, every transaction and the
output objects follow from it, so no committee is needed. -/
def verifyTrusted (o : Opened) (digest : ByteArray) : Bool :=
  let b := o.blob
  let ix := o.idx
  summaryDigest b ix.summary == digest &&
    digestAt b o.summary.contentDigest (contentsDigest b ix.contents) &&
    (verifyTransactions b ix).isOk && (verifyOutputObjects b ix).isOk

-- ------------------------------------------------------------------ the committer

/-- The chain step between the last accepted checkpoint and a verified one: the next sequence
number, `previous_digest` equal to the last summary's digest, and after an end-of-epoch checkpoint
strictly the next epoch (otherwise the same epoch). -/
def linkOk (p : Prev) (c : Checked) : Bool :=
  p.sequenceNumber != 0xFFFFFFFFFFFFFFFF && c.seq == p.sequenceNumber + 1 &&
    c.previous.size == 32 && c.previous == p.digest &&
    (if p.endOfEpoch then p.epoch != 0xFFFFFFFFFFFFFFFF && c.epoch == p.epoch + 1 else c.epoch == p.epoch)

/-- What the committer knows: the last accepted checkpoint (none before the first), and the
epoch it accepts checkpoints of. -/
structure Head where
  hasPrev : Bool
  prev : Prev
  epoch : UInt64
  accepted : UInt64
  txs : UInt64
  /-- The last accepted checkpoint's timestamp (0 before the first). -/
  timestampMs : UInt64
  deriving Inhabited

def Head.start (epoch : UInt64) : Head := ⟨false, ⟨ByteArray.empty, 0, 0, false⟩, epoch, 0, 0, 0⟩

def Head.ofPrev (p : Prev) : Head := ⟨true, p, if p.endOfEpoch then p.epoch + 1 else p.epoch, 0, 0, 0⟩

/-- Accepts or refuses the next checkpoint in sequence: refused unless it verified, matches the
head's expected epoch, and links to the last one. -/
def Head.accept (h : Head) (c : Checked) : Nat × Head :=
  if !c.ok then (c.verdict, h)
  else if h.hasPrev && !linkOk h.prev c then (vChainBreak, h)
  else if c.epoch != h.epoch then (vEpochMismatch, h)
  else
    (vOk, { h with hasPrev := true, prev := ⟨c.digest, c.seq, c.epoch, c.endOfEpoch⟩,
                   epoch := if c.endOfEpoch then c.epoch + 1 else c.epoch,
                   accepted := h.accepted + 1, txs := h.txs + c.txs, timestampMs := c.timestampMs })

-- ------------------------------------------------------------------ the fetch scheduler

def slotFree : Nat := 0
def slotFetching : Nat := 1
def slotVerifying : Nat := 2
def slotChecked : Nat := 3

/-- One sequence number in the window. -/
structure Slot where
  state : Nat
  /-- Fetch attempts that failed (network) and verifications that failed (bad bytes). -/
  netFails : Nat
  badFails : Nat
  /-- Not to be fetched again before this time (ms), after a failure. -/
  retryAt : Nat
  result : Checked
  /-- When it was last handed to a fetch tile (ms), which tile, and whether a second request
  for it went to another tile (`Sched.hedge`). -/
  assignedAt : Nat
  tile : Nat
  hedged : Bool
  deriving Inhabited

def emptySlot : Slot := ⟨slotFree, 0, 0, 0, default, 0, 0, false⟩

/-- Which sequence numbers to fetch. The window is `[base, base + window)`: `base` is the next to
commit. Below `tip` (the highest known to exist) everything is fetched; above it, `ahead`
sequence numbers, which are polled until they appear.

`ahead` adapts, like a congestion window: it starts at the whole window (a follower that starts
behind the tip fetches in parallel at once), drops to `lookahead` (2, as zui) at the first miss
above the tip (now following the tip: poll only the next two), and doubles whenever a hit lands
at its edge (the archive published a burst, or the follower fell behind), so catching up never
stays limited to two requests at a time. -/
structure Sched where
  base : UInt64
  window : Nat
  lookahead : Nat
  /-- Sequence numbers fetched above the tip now (`lookahead` to `window`). -/
  ahead : Nat
  slots : Array Slot
  /-- Every sequence number in `[base, next)` has been handed out at least once. -/
  tip : UInt64
  hasTip : Bool
  /-- Stop at this sequence number (exclusive); 0 = never. -/
  stop : UInt64
  deriving Inhabited

def Sched.create (base : UInt64) (window lookahead : Nat) : Sched :=
  ⟨base, window, lookahead, window, Array.replicate window emptySlot, 0, false, 0⟩

def Sched.slotOf (s : Sched) (seq : UInt64) : Nat := (seq % s.window.toUInt64).toNat

def Sched.inWindow (s : Sched) (seq : UInt64) : Bool := seq >= s.base && seq < s.base + s.window.toUInt64

def Sched.slot (s : Sched) (seq : UInt64) : Slot := s.slots[s.slotOf seq]!

def Sched.setSlot (s : Sched) (seq : UInt64) (x : Slot) : Sched :=
  { s with slots := s.slots.set! (s.slotOf seq) x }

/-- A checkpoint is known to exist up to `seq`. A hit at the edge of what was asked for above the
tip doubles `ahead`. -/
def Sched.sawTip (s : Sched) (seq : UInt64) : Sched :=
  if !s.hasTip then { s with tip := seq, hasTip := true }
  else if seq <= s.tip then s
  else
    let edge := seq >= s.tip + s.ahead.toUInt64
    { s with tip := seq, ahead := if edge then min s.window (2 * s.ahead) else s.ahead }

/-- The highest sequence number that may be fetched now (exclusive bound). -/
def Sched.limit (s : Sched) : UInt64 := Id.run do
  let mut hi := s.base + s.window.toUInt64
  if s.hasTip && s.tip + 1 + s.ahead.toUInt64 < hi then
    hi := s.tip + 1 + s.ahead.toUInt64
  else if !s.hasTip && s.base + s.ahead.toUInt64 < hi then
    -- nothing known to exist yet: after the first miss, only `lookahead` are polled
    hi := s.base + s.ahead.toUInt64
  if s.stop != 0 && s.stop < hi then
    hi := s.stop
  return hi

/-- The lowest sequence number that should be fetched now, if any. -/
def Sched.wanted (s : Sched) (nowMs : Nat) : Option UInt64 := Id.run do
  let mut q := s.base
  let hi := s.limit
  while q < hi do
    let x := s.slot q
    if x.state == slotFree && x.retryAt <= nowMs then
      return some q
    q := q + 1
  return none

/-- True when `seq` is at or below the newest checkpoint known to exist (a miss there means the
source does not have it, rather than "not yet"). -/
def Sched.known (s : Sched) (seq : UInt64) : Bool := s.hasTip && seq <= s.tip

/-- `seq` was handed to a fetcher. Every transition below applies only from the state it expects,
so a late or repeated report cannot undo a later one. -/
def Sched.assign (s : Sched) (seq : UInt64) : Sched :=
  if !s.inWindow seq || (s.slot seq).state != slotFree then s
  else s.setSlot seq { s.slot seq with state := slotFetching }

/-- `assign`, remembering when and to which fetch tile. -/
def Sched.assignTo (s : Sched) (seq : UInt64) (tile nowMs : Nat) : Sched :=
  if !s.inWindow seq || (s.slot seq).state != slotFree then s
  else s.setSlot seq { s.slot seq with state := slotFetching, assignedAt := nowMs, tile := tile, hedged := false }

/-- The next checkpoint to commit has been with one fetch tile for `afterMs` or more (a stalled
connection: a request normally takes 50 to 300 ms) and is not known to be missing: ask another
tile for it too, once. Whichever answer comes first is used (the later one finds the slot no
longer fetching, or committed, and is ignored). Returns the sequence number and the stalled
tile. Without this, one silent connection holds the whole chain for its 15 s timeout. -/
def Sched.hedge (s : Sched) (nowMs afterMs : Nat) : Option (UInt64 × Nat) :=
  let x := s.slot s.base
  if x.state == slotFetching && !x.hedged && x.assignedAt + afterMs <= nowMs then some (s.base, x.tile) else none

def Sched.markHedged (s : Sched) : Sched := s.setSlot s.base { s.slot s.base with hedged := true }

/-- The bytes arrived; they went to a verify tile. (Its result may come in before this report:
`checked` accepts a slot still marked fetching.) -/
def Sched.fetched (s : Sched) (seq : UInt64) : Sched :=
  if !s.inWindow seq then s
  else if (s.slot seq).state != slotFetching then s.sawTip seq
  else (s.setSlot seq { s.slot seq with state := slotVerifying }).sawTip seq

/-- Exponential backoff: 100 ms doubling to 5 s. -/
def backoffMs (fails : Nat) : Nat :=
  if fails >= 6 then 5000 else min 5000 (100 * (1 <<< fails))

/-- The fetch failed (network error, or a miss below the tip): try again later. -/
def Sched.fetchFailed (s : Sched) (seq : UInt64) (nowMs : Nat) : Sched :=
  if !s.inWindow seq || (s.slot seq).state != slotFetching then s
  else
    let x := s.slot seq
    s.setSlot seq { x with state := slotFree, netFails := x.netFails + 1, retryAt := nowMs + backoffMs x.netFails }

/-- Not there yet (a miss above the tip): poll again after `pollMs`; from now on only `lookahead`
sequence numbers above the tip are asked for. -/
def Sched.notYet (s : Sched) (seq : UInt64) (nowMs pollMs : Nat) : Sched :=
  if !s.inWindow seq || (s.slot seq).state != slotFetching then s
  else { (s.setSlot seq { s.slot seq with state := slotFree, retryAt := nowMs + pollMs }) with ahead := s.lookahead }

/-- A verify tile's report. A `vNoCommittee` result (the tile parked the checkpoint until the
committee of its epoch arrives) is replaced by the tile's later one. -/
def Sched.checked (s : Sched) (c : Checked) : Sched :=
  if !s.inWindow c.seq then s
  else
    let x := s.slot c.seq
    let waiting := x.state == slotChecked && x.result.verdict == vNoCommittee
    if x.state != slotVerifying && x.state != slotFetching && !waiting then s
    else (s.setSlot c.seq { x with state := slotChecked, result := c }).sawTip c.seq

/-- The result for `base`, when it is in. -/
def Sched.ready (s : Sched) : Option Checked :=
  let x := s.slot s.base
  if x.state == slotChecked then some x.result else none

/-- `base` was committed: the window moves on. -/
def Sched.advance (s : Sched) : Sched :=
  { (s.setSlot s.base emptySlot) with base := s.base + 1 }

/-- `base` was refused: fetch it again (from another connection, after a pause). Returns the
number of refusals so far. -/
def Sched.refetch (s : Sched) (nowMs : Nat) : Nat × Sched :=
  let x := s.slot s.base
  let fails := x.badFails + 1
  (fails, s.setSlot s.base { x with state := slotFree, badFails := fails, retryAt := nowMs + backoffMs x.badFails })

/-- `base`'s result was made under an older JWK generation: verify it again, now (no refusal
counted; see `commitReverify`). -/
def Sched.reverify (s : Sched) (nowMs : Nat) : Sched :=
  let x := s.slot s.base
  s.setSlot s.base { x with state := slotFree, retryAt := nowMs }

/-- Sequence numbers handed to the fetchers or verifiers and not committed. -/
def Sched.inFlight (s : Sched) : Nat := Id.run do
  let mut n := 0
  for x in s.slots do
    if x.state == slotFetching || x.state == slotVerifying then
      n := n + 1
  return n

/-- Results waiting for an earlier one before they can be committed. -/
def Sched.waiting (s : Sched) : Nat := Id.run do
  let mut n := 0
  for x in s.slots do
    if x.state == slotChecked then
      n := n + 1
  return n

/-- A miss (the object is not there): above the newest checkpoint known to exist it is "not yet",
polled again after `pollMs`; at or below it the source should have it, so it counts as a failed
fetch and backs off. -/
def Sched.missed (s : Sched) (seq : UInt64) (nowMs pollMs : Nat) : Sched :=
  if s.known seq then s.fetchFailed seq nowMs else s.notYet seq nowMs pollMs

-- ------------------------------------------------------------------ the commit step

/-- Refusals of one sequence number (it verified badly or did not link, every time) after which
the follower stops: the sources keep serving something that does not verify (zui NODE.md:161-165;
network errors, by contrast, are retried forever). -/
def maxRefusals : Nat := 8

def commitNothing : Nat := 0
def commitAccepted : Nat := 1
def commitRefused : Nat := 2
def commitFatal : Nat := 3
/-- The result was made under an older JWK generation and either failed a user signature or
changed the JWK set: it is verified again under the current one (not a refusal). -/
def commitReverify : Nat := 4

/-- One step of the order-preserving commit. -/
structure Step where
  /-- `commitNothing` (the next in sequence is not in yet), `commitAccepted`, `commitRefused` (to be
  fetched again) or `commitFatal` (refused `maxRefusals` times). -/
  kind : Nat
  /-- The verdict code for a refusal. -/
  code : Nat
  refusals : Nat
  checked : Checked
  sched : Sched
  head : Head
  deriving Inhabited

/-- Commits the next checkpoint in sequence if its result is in: accepted when it verified and
links to the last one accepted (`Head.accept`), otherwise fetched again after a pause. `gen` is
the supervisor's JWK generation (0: user signatures are not checked); a result made under
another one is verified again when its user signatures failed or it changed the JWK set.

A checkpoint that waits for the committee of its epoch (`vNoCommittee`, parked by its verify tile)
is waited for only when it claims the epoch the chain is in now: that committee went to every tile
when the chain entered the epoch, and the tile then reports again. Claiming any other epoch, it is
refused like any bad bytes (fetched again, fatal after `maxRefusals`): a source cannot hold the
chain by serving a summary whose epoch is ahead of it. -/
def commitNextGen (s : Sched) (h : Head) (nowMs : Nat) (gen : UInt64) : Step :=
  match s.ready with
  | none => ⟨commitNothing, vOk, 0, default, s, h⟩
  | some c =>
    if c.verdict == vNoCommittee && c.epoch == h.epoch then
      ⟨commitNothing, vOk, 0, default, s, h⟩
    else if gen != 0 && c.jwkGen != gen && (c.verdict == vUserSig || c.jwkChanged || c.aliasMissing > 0) then
      ⟨commitReverify, c.verdict, 0, c, s.reverify nowMs, h⟩
    else
      let (code, h2) := h.accept c
      if code == vOk then ⟨commitAccepted, vOk, 0, c, s.advance, h2⟩
      else
        let (fails, s2) := s.refetch nowMs
        ⟨if fails >= maxRefusals then commitFatal else commitRefused, code, fails, c, s2, h⟩

def commitNext (s : Sched) (h : Head) (nowMs : Nat) : Step := commitNextGen s h nowMs 0

/-- The fetch tile for the next request: the least loaded one with fewer than `cap` requests
outstanding (the lowest index on a tie), or the tile count when all are full. -/
def pickTile (loads : Array Nat) (cap : Nat) : Nat := Id.run do
  let mut best := loads.size
  let mut bestLoad := cap
  for i in [0:loads.size] do
    if loads[i]! < bestLoad then
      best := i
      bestLoad := loads[i]!
  return best

/-- `pickTile` leaving out tile `skip` (a hedged request goes to another connection). -/
def pickTileExcept (loads : Array Nat) (cap skip : Nat) : Nat := Id.run do
  let mut best := loads.size
  let mut bestLoad := cap
  for i in [0:loads.size] do
    if i != skip && loads[i]! < bestLoad then
      best := i
      bestLoad := loads[i]!
  return best

-- ------------------------------------------------------------------ messages between tiles

/-- What a fetch tile reports for one request (the bytes themselves go to a verify tile). -/
def noticeHit : Nat := 0
/-- No source has it (404 everywhere asked). -/
def noticeMiss : Nat := 1
/-- The network failed (after one retry on a fresh connection, and the other sources). -/
def noticeError : Nat := 2

structure Notice where
  seq : UInt64
  kind : Nat
  /-- The fetch tile, and the source that answered. -/
  tile : Nat
  source : Nat
  status : Nat
  bytes : UInt64
  /-- How long the request took, in microseconds. -/
  us : UInt64
  detail : String
  deriving Inhabited

def Notice.encode (n : Notice) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 96
  b := Fast.push64 b n.seq
  b := Fast.push64 b n.kind.toUInt64
  b := Fast.push64 b n.tile.toUInt64
  b := Fast.push64 b n.source.toUInt64
  b := Fast.push64 b n.status.toUInt64
  b := Fast.push64 b n.bytes
  b := Fast.push64 b n.us
  return putBytes b n.detail.toUTF8

def Notice.decode (b : ByteArray) : Notice :=
  let (d, _) := getBytes b 56
  ⟨word b 0, (word b 1).toNat, (word b 2).toNat, (word b 3).toNat, (word b 4).toNat, word b 5, word b 6,
    String.fromUTF8! d⟩

/-- A request to a fetch tile: the sequence number, and how many times it was asked for before
(a refetch after bad bytes goes to the next source, on a fresh connection). -/
def requestBytes (seq : UInt64) (attempt : Nat) : ByteArray :=
  Fast.push64 (Fast.push64 (ByteArray.emptyWithCapacity 16) seq) attempt.toUInt64

/-- Tags of the messages a verify tile sends the supervisor. -/
def tagChecked : UInt64 := 1
/-- The result of a share of the bundle walk (`Sui.WalkShare.encode`). -/
def tagWalk : UInt64 := 2
/-- Tags of the messages the supervisor sends a verify tile. -/
def tagCommittee : UInt64 := 1
def tagWalkJob : UInt64 := 2
/-- The JWK set as of the last committed checkpoint (`jwkMessage`). -/
def tagJwks : UInt64 := 3
/-- AddressAliases versions a committed checkpoint wrote (`aliasMessage`). -/
def tagAliases : UInt64 := 4
/-- Tags of what a fetch tile hands a verify tile: the checkpoint as a `.binpb.zst` (else a
blob), and whether the payload is the path of a file holding it (too large for a ring slot). -/
def tagProto : UInt64 := 1
def tagInFile : UInt64 := 2

/-- A data tag: the sequence number in the low 56 bits, the flags above. -/
def dataTag (seq : UInt64) (flags : UInt64) : UInt64 := (flags <<< 56) ||| (seq &&& 0xFFFFFFFFFFFFFF)

def tagSeq (tag : UInt64) : UInt64 := tag &&& 0xFFFFFFFFFFFFFF

def tagFlags (tag : UInt64) : UInt64 := tag >>> 56

-- ------------------------------------------------------------------ finding the tip

/-- Looks for the newest checkpoint with existence probes: from a first guess, double the step
upward while probes hit (or downward while they miss), then bisect between the last hit and the
first miss, as zui's `source.zig:134-152`. About 2·log2(distance) probes. -/
structure TipSearch where
  /-- 0: first probe; 1: doubling up; 2: doubling down; 3: bisecting; 4: found; 5: failed. -/
  phase : Nat
  lo : UInt64
  hi : UInt64
  step : UInt64
  probe : UInt64
  /-- Never probe below this (the search failed if everything above it misses). -/
  floor : UInt64
  probes : Nat
  deriving Inhabited

def TipSearch.start (guess floor : UInt64) : TipSearch := ⟨0, 0, 0, 1, guess, floor, 0⟩

def TipSearch.done (t : TipSearch) : Bool := t.phase >= 4

def TipSearch.found (t : TipSearch) : Bool := t.phase == 4

/-- The next probe after bisecting state `lo` (hit) and `hi` (miss). -/
def TipSearch.bisect (t : TipSearch) : TipSearch :=
  if t.hi <= t.lo + 1 then { t with phase := 4, probe := t.lo }
  else { t with phase := 3, probe := t.lo + (t.hi - t.lo) / 2 }

/-- Feeds the answer for `t.probe` (does checkpoint `probe` exist?). Guards against `UInt64`
wraparound and bounds total probes so a malicious source cannot loop it forever. -/
def TipSearch.feed (t0 : TipSearch) (hit : Bool) : TipSearch :=
  let t := { t0 with probes := t0.probes + 1 }
  let maxU64 : UInt64 := 0xFFFFFFFFFFFFFFFF
  let halfU64 : UInt64 := 0x4000000000000000
  if t.phase >= 4 then t
  else if t.probes > 200 then { t with phase := 5 }
  else if t.phase == 0 then
    if hit then
      if t.probe == maxU64 then { t with phase := 4, lo := t.probe }
      else { t with phase := 1, lo := t.probe, step := 1, probe := t.probe + 1 }
    else if t.probe <= t.floor then { t with phase := 5 }
    else { t with phase := 2, hi := t.probe, step := 1, probe := t.probe - 1 }
  else if t.phase == 1 then
    if hit then
      if t.probe == maxU64 then { t with phase := 5 }
      else
        let s := if t.step >= halfU64 then 0x7FFFFFFFFFFFFFFF else 2 * t.step
        let p := if t.probe <= maxU64 - s then t.probe + s else maxU64
        { t with lo := t.probe, step := s, probe := p }
    else TipSearch.bisect { t with hi := t.probe }
  else if t.phase == 2 then
    if hit then TipSearch.bisect { t with lo := t.probe }
    else if t.probe <= t.floor then { t with phase := 5 }
    else
      let s := if t.step >= halfU64 then 0x7FFFFFFFFFFFFFFF else 2 * t.step
      let p := if t.probe - t.floor > s then t.probe - s else t.floor
      { t with hi := t.probe, step := s, probe := p }
  else if t.phase == 3 then
    TipSearch.bisect (if hit then { t with lo := t.probe } else { t with hi := t.probe })
  else t

end Follow
