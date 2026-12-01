import Sui.Digest

/-!
# Committees

A committee is the set of validators of one epoch: each one's BLS12-381 public key (96 bytes,
compressed G2; also its `AuthorityName`) and its voting power. Votes total 10,000; a certificate
needs 6,667 (quorum). Certificates name their signers by index into the committee *sorted by
key bytes*.

* `Committee.new` is sui-types `Committee::new`: sort by key, a repeated key keeps the last
  listed stake (a `BTreeMap` built from the list), then refuse an empty committee, one with no
  stake at all, or a total other than 10,000 (summed with wrapping, as the release build does).
  Rust also refuses a key that does not decode as a curve point; that needs BLS and is left to
  the caller (`Sui.VerifyBls`).
* `Committee.ofSummary` reads the next epoch's committee from an end-of-epoch checkpoint
  summary (`EndOfEpochData::next_epoch_committee`).
* `Committee.ofGenesis` reads epoch 0's committee from the genesis checkpoint: the active
  validators of the system state object, as `get_sui_system_state(..)
  .get_current_epoch_committee()` does (zui `src/checkpoint/genesis.zig`).
-/

namespace Sui
open Bcs

def totalVotingPower : UInt64 := 10000
def quorumThreshold : UInt64 := 6667
def validityThreshold : UInt64 := 3334

structure Committee where
  epoch : UInt64
  /-- BLS public keys, sorted by their bytes. -/
  keys : Array ByteArray
  stakes : Array UInt64
  deriving Inhabited

/-- Byte-wise order of two byte strings (a proper prefix is smaller). -/
def bytesLess (a c : ByteArray) : Bool := Id.run do
  let n := if a.size < c.size then a.size else c.size
  for i in [0:n] do
    if a[i]! < c[i]! then
      return true
    if a[i]! > c[i]! then
      return false
  return a.size < c.size

/-- Why `Committee.new` refuses its input (0: it does not). -/
def committeeEmpty : Nat := 1
def committeeZeroStake : Nat := 2
def committeeBadTotal : Nat := 3

structure NewCommittee where
  err : Nat
  committee : Committee
  deriving Inhabited

/-- `Committee::new(epoch, voting_rights)`. -/
def Committee.new (epoch : UInt64) (keys : Array ByteArray) (stakes : Array UInt64) : NewCommittee := Id.run do
  let none_ : Committee := ⟨epoch, #[], #[]⟩
  if keys.size == 0 then
    return ⟨committeeEmpty, none_⟩
  -- stable insertion sort of the positions by key
  let mut order : Array Nat := #[]
  for i in [0:keys.size] do
    order := order.push i
    let mut j := order.size - 1
    while j > 0 && bytesLess keys[i]! keys[order[j - 1]!]! do
      order := order.set! j order[j - 1]!
      j := j - 1
    order := order.set! j i
  -- a repeated key: the last listed wins (it is last among equals, the sort being stable)
  let mut ks : Array ByteArray := #[]
  let mut ss : Array UInt64 := #[]
  for p in [0:order.size] do
    let i := order[p]!
    if p + 1 < order.size && keys[order[p + 1]!]! == keys[i]! then
      continue
    ks := ks.push keys[i]!
    ss := ss.push stakes[i]!
  let mut any := false
  let mut total : UInt64 := 0
  for s in ss do
    if s != 0 then
      any := true
    total := total + s
  if !any then
    return ⟨committeeZeroStake, none_⟩
  if total != totalVotingPower then
    return ⟨committeeBadTotal, none_⟩
  return ⟨0, ⟨epoch, ks, ss⟩⟩

/-- The committee of epoch `summary.epoch + 1`, from an end-of-epoch summary. -/
def Committee.ofSummary (b : ByteArray) (s : Summary) : NewCommittee := Id.run do
  let mut keys : Array ByteArray := #[]
  let mut stakes : Array UInt64 := #[]
  for i in [0:s.committeeCount] do
    keys := keys.push (s.committeeKey b i)
    stakes := stakes.push (s.committeeStake b i)
  return Committee.new (s.epoch + 1) keys stakes

-- ------------------------------------------------------------------ genesis

/-- The `contents` of a Move object (`Object` bytes at `o`), or an empty span for a package. -/
def moveContents (b : ByteArray) (o : Span) : Span :=
  if u8At b o.off != 0 then ⟨0, 0⟩
  else
    -- MoveObject { type_: MoveObjectType(MoveObjectType_), has_public_transfer, version, contents }
    let k := tag b (enter (enter (enter (start (o.off + 1))))) 6
    let c := if k.val == 0 then structTag b k.cur
      else if k.val == 3 || k.val == 5 then typeTag b k.cur else k.cur
    let n := length b (take b c 9)
    if n.cur.err != 0 then ⟨0, 0⟩ else ⟨n.cur.pos, n.val⟩

/-- The id of a dynamic field `Field<u64, _>` named `key` under `parent`:
`Blake2b256(0xf0 ++ parent ++ u64 8 ++ key (u64) ++ BCS(TypeTag::u64))`. -/
def dynamicFieldId (parent : ByteArray) (key : UInt64) : ByteArray :=
  let m := (ByteArray.empty.push 0xf0) ++ parent
  Blake2b.hash256 ((Fast.push64 (Fast.push64 m 8) key).push 2)

/-- Skips a `vector<u8>` (or a string). -/
def skipBytes (b : ByteArray) (c : Cur) : Cur := bytes b c

def skipOptBytes (b : ByteArray) (c : Cur) : Cur :=
  let t := option b c
  if t.val == 1 then bytes b t.cur else t.cur

/-- The active validators' `(protocol_pubkey_bytes, voting_power)` from the contents of the
system state field (`Field<u64, SuiSystemStateInnerV1/V2>`: both begin alike). -/
def readValidators (b : ByteArray) (s : Span) (epoch : UInt64) : NewCommittee := Id.run do
  let bad : NewCommittee := ⟨committeeEmpty, ⟨epoch, #[], #[]⟩⟩
  -- Field.id, Field.name, epoch, protocol_version, system_state_version, validators.total_stake
  let mut c := take b (start s.off) (32 + 8 * 5)
  let n := length b c
  c := n.cur
  let mut keys : Array ByteArray := #[]
  let mut stakes : Array UInt64 := #[]
  for _ in [0:n.val] do
    c := take b c 32 -- sui_address
    let pk := length b c
    if pk.val != 96 then
      return bad
    keys := keys.push (b.extract pk.cur.pos (pk.cur.pos + 96))
    c := take b pk.cur 96
    for _ in [0:3 + 8] do
      c := skipBytes b c -- network, worker, proof of possession; name .. worker_address
    for _ in [0:8] do
      c := skipOptBytes b c -- next epoch keys, proof and addresses
    c := take b c 40 -- extra_fields
    stakes := stakes.push (u64At b c.pos)
    c := take b c (8 + 32 + 8) -- voting_power, operation_cap_id, gas_price
    -- StakingPoolV1
    c := take b c 32
    c := optU64 b (optU64 b c)
    c := take b c (24 + 40 + 24 + 40 + 32 + 40)
    if c.err != 0 || c.pos > s.stop then
      return bad
  return Committee.new epoch keys stakes

/-- Epoch 0's committee from the genesis checkpoint (`b`, indexed as `ix`): among the output
objects of its transaction, object 0x5 is the `SuiSystemStateWrapper { id, version }`, and the
system state is the dynamic field named `version` under it. -/
def Committee.ofGenesis (b : ByteArray) (ix : Index) : NewCommittee := Id.run do
  let bad : NewCommittee := ⟨committeeEmpty, ⟨0, #[], #[]⟩⟩
  if ix.txs.size == 0 then
    return bad
  let tx := ix.txs[0]!
  let mut objs : Array Span := #[]
  for k in [0:tx.outCount] do
    objs := objs.push ix.objs[tx.outFirst + k]!
  let mut five := ByteArray.empty
  for _ in [0:31] do
    five := five.push 0
  five := five.push 5
  let mut want := ByteArray.empty
  let mut found := false
  for o in objs do
    let c := moveContents b o
    if c.len >= 40 && Fast.sameAt b c.off five 0 32 then
      let version := u64At b (c.off + 32)
      if version != 1 && version != 2 then
        return bad
      want := dynamicFieldId five version
      found := true
  if !found then
    return bad
  for o in objs do
    let c := moveContents b o
    if c.len >= 40 && Fast.sameAt b c.off want 0 32 then
      return readValidators b c 0
  return bad

end Sui
