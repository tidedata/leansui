import Sui.Checkpoint
import Crypto.ZkLogin

/-!
# The JWK set zkLogin signatures are checked against

sui-node's `SignatureVerifier` looks a zkLogin signature's (iss, kid) up in its JWK map. The map
is built at the start of each epoch from the authenticator state: the `active_jwks` of
`AuthenticatorStateInner`, held in the dynamic field
`Field<u64, 0x2::authenticator_state::AuthenticatorStateInner>` of object 0x7 (the field object
is owned by 0x7). During the epoch it only grows: when the validators agree through consensus
on a new JWK, they insert it into the map and schedule an `AuthenticatorStateUpdate`
transaction (kind 4) whose `new_active_jwks` carry it. Nothing is removed or replaced until the
next epoch: a JWK whose (iss, kid) the map already holds is ignored (`insert_jwk`), so the first
key for an id stands for the rest of the epoch (`ZkLogin.Jwks.insert`).

The authenticator state itself changes by system transactions whose output objects carry the new
version of the field object: `AuthenticatorStateUpdate` (which also drops JWKs the new ones
supersede) and, in the end-of-epoch transaction, `AuthenticatorStateExpire`.

So a follower keeps two sets, both from verified checkpoint data (`State`):
- `base`: the field object's content as last written (`ofObject` on output objects);
- `active`: the verifier's map for the current epoch: `base` at the epoch's start, plus every
  `new_active_jwks` entry of the epoch's `AuthenticatorStateUpdate` transactions whose id it does
  not hold yet.
`afterTx` applies one transaction; `newEpoch` starts the next epoch's map from `base`. At startup
the follower needs `base` as of the end of the previous epoch: the field object as of the
end-of-epoch checkpoint it starts after (see `Sui.UserSig` for what the bundle should carry).

Note on zui's sig-corpus truth: its per-checkpoint JWK maps were taken from the 0x7 version
GraphQL reports "at" the checkpoint; for 10 of 1,627 checkpoints that is a version written one
to three checkpoints later (the next `AuthenticatorStateUpdate`), which can lack a JWK the
update dropped. The validators' insert-only map is a superset of both, so a certified
transaction is never rejected for a missing JWK.
-/

namespace Sui
namespace UserSigJwk
open Bcs

/-- Does the identifier (a BCS string) at `c` equal `s`? Returns the cursor after it (failed if not). -/
def expectStr (b : ByteArray) (c : Cur) (s : String) : Cur :=
  let w := s.toUTF8
  let l := length b c
  let d := take b l.cur l.val
  if d.err != 0 then d
  else if l.val == w.size && Fast.sameAt b l.cur.pos w 0 w.size then d
  else fail d errValue

/-- 31 zero bytes then `last`: a short system address. -/
def isSystemAddress (b : ByteArray) (o : Nat) (last : UInt8) : Bool := Id.run do
  if b.size < o + 32 then
    return false
  for i in [0:31] do
    if b[o + i]! != 0 then
      return false
  return b[o + 31]! == last

/-- If the object at `s` is the authenticator state's inner field object, the span of its
`contents` (the BCS of the `Field`). -/
def innerContents (b : ByteArray) (s : Span) : Option Span := Id.run do
  let mut c := start s.off
  -- Data::Move, MoveObjectType::Other(StructTag)
  if s.len < 2 || b[c.pos]! != 0 || b[c.pos + 1]! != 0 then
    return none
  c := take b c 2
  -- StructTag { 0x2, "dynamic_field", "Field", [u64, 0x2::authenticator_state::AuthenticatorStateInner] }
  if !(isSystemAddress b c.pos 2) then
    return none
  c := take b c 32
  c := expectStr b c "dynamic_field"
  c := expectStr b c "Field"
  if c.err != 0 || b.size < c.pos + 4 then
    return none
  if b[c.pos]! != 2 || b[c.pos + 1]! != 2 || b[c.pos + 2]! != 7 then
    return none
  c := take b c 3
  if !(isSystemAddress b c.pos 2) then
    return none
  c := take b c 32
  c := expectStr b c "authenticator_state"
  c := expectStr b c "AuthenticatorStateInner"
  if c.err != 0 || c.pos >= b.size || b[c.pos]! != 0 then
    return none
  -- no type arguments, has_public_transfer, version, contents
  c := take b c 1
  c := u64 b (bool b c)
  let l := length b c
  let d := take b l.cur l.val
  if d.err != 0 then
    return none
  -- owned by 0x7
  if d.pos >= b.size || b[d.pos]! != 1 || !(isSystemAddress b (d.pos + 1) 7) then
    return none
  return some ⟨l.cur.pos, l.val⟩

/-- The active JWKs in a `Field<u64, AuthenticatorStateInner>`'s contents: (iss, kid) → n, as
the verifier's map holds them. -/
def parseInner (b : ByteArray) (s : Span) : Option ZkLogin.Jwks := Id.run do
  -- UID, the u64 key, AuthenticatorStateInner { version, active_jwks }
  let mut c := take b (start s.off) (32 + 8 + 8)
  let n := length b c
  c := n.cur
  let mut out := ZkLogin.Jwks.empty
  for _ in [0:n.val] do
    let mut fields : Array ByteArray := #[]
    for _ in [0:6] do
      let l := length b c
      let d := take b l.cur l.val
      if d.err != 0 || !(utf8Valid b l.cur.pos d.pos) then
        return none
      fields := fields.push (b.extract l.cur.pos d.pos)
      c := d
    c := u64 b c
    if c.err != 0 then
      return none
    -- ActiveJwk { jwk_id: { iss, kid }, jwk: { kty, e, n, alg }, epoch }
    out := out.insert fields[0]! fields[1]! fields[4]!
  if c.err != 0 || c.pos != s.off + s.len then
    return none
  return some out

/-- The JWK set held by an object, if it is the authenticator state's inner field object. -/
def ofObject (b : ByteArray) (s : Span) : Option ZkLogin.Jwks :=
  match innerContents b s with
  | none => none
  | some cs => parseInner b cs

/-- The set after transaction `t` of an indexed checkpoint: replaced when the transaction wrote
the field object, unchanged otherwise. -/
def update (cur : ZkLogin.Jwks) (b : ByteArray) (ix : Index) (t : Nat) : ZkLogin.Jwks := Id.run do
  let tx := ix.txs[t]!
  let mut out := cur
  for k in [0:tx.outCount] do
    match ofObject b ix.objs[tx.outFirst + k]! with
    | none => pure ()
    | some j => out := j
  return out

/-- The newest JWK set written anywhere in a checkpoint, if any transaction wrote one. -/
def lastIn (b : ByteArray) (ix : Index) : Option ZkLogin.Jwks := Id.run do
  let mut out : Option ZkLogin.Jwks := none
  for t in [0:ix.txs.size] do
    let tx := ix.txs[t]!
    for k in [0:tx.outCount] do
      match ofObject b ix.objs[tx.outFirst + k]! with
      | none => pure ()
      | some j => out := some j
  return out

/-- The `new_active_jwks` of an `AuthenticatorStateUpdate` transaction (`TransactionData` at
`d`), inserted into `cur`; `cur` unchanged for any other kind. -/
def insertUpdate (cur : ZkLogin.Jwks) (b : ByteArray) (d : Span) : ZkLogin.Jwks := Id.run do
  -- V1 tag, kind tag 4, then { epoch, round, new_active_jwks, initial_shared_version }
  let k := uleb32 b (start (d.off + 1))
  if k.cur.err != 0 || k.val != 4 then
    return cur
  let mut c := take b k.cur 16
  let n := length b c
  c := n.cur
  let mut out := cur
  for _ in [0:n.val] do
    let mut fields : Array ByteArray := #[]
    for _ in [0:6] do
      let l := length b c
      let e := take b l.cur l.val
      if e.err != 0 then
        return cur
      fields := fields.push (b.extract l.cur.pos e.pos)
      c := e
    c := u64 b c
    if c.err != 0 then
      return cur
    out := out.insert fields[0]! fields[1]! fields[4]!
  return out

/-- What a follower keeps (see the module comment). -/
structure State where
  base : ZkLogin.Jwks
  active : ZkLogin.Jwks
  deriving Inhabited

/-- Starting from the field object's content at the end of the previous epoch. -/
def State.start (base : ZkLogin.Jwks) : State := ⟨base, base⟩

/-- After transaction `t` of an indexed checkpoint. -/
def State.afterTx (s : State) (b : ByteArray) (ix : Index) (t : Nat) : State :=
  let tx := ix.txs[t]!
  ⟨update s.base b ix t, insertUpdate s.active b tx.data⟩

/-- At an epoch change: the new epoch's map is the authenticator state as it stands. -/
def State.newEpoch (s : State) : State := ⟨s.base, s.base⟩

end UserSigJwk
end Sui
