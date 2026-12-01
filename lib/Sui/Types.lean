import Encoding.Bcs
import Sui.Bitmap
import Crypto.Ed25519
import Crypto.Ecdsa
import Crypto.ZkLogin
import Crypto.Passkey

/-!
# Sui's types on the wire: strict validating skips

For every type a checkpoint holds, a function `skipT b c` that checks one value of `T` at the
cursor and moves past it, with the rules Mysten's Rust decoder applies (sui-types 1.83.1,
serde + bcs 0.1.6). Nothing is built; the checkpoint index (`Sui.Checkpoint`) records where each
value lies and later code reads fields in place.

The shapes and variant orders are the serde-reflection registry of sui-types 1.83.1, as zui
generates them (`src/types/gen.zig`); the checks that Rust's hand-written `Deserialize`
implementations add are zui's `src/types/hand.zig` and `src/checkpoint/decode.zig`:

* `Digest` (and every `*Digest` newtype) is a byte string that must be 32 bytes long;
  `AuthorityPublicKeyBytes` likewise 96;
* `Identifier` is `[a-zA-Z][a-zA-Z0-9_]*` or `_[a-zA-Z0-9_]+`;
* `SenderSignedData` holds a vector that must have exactly one element, and the intent of its
  transaction must be `(TransactionData, V0, Sui)` = `00 00 00`;
* `GenericSignature` must pass `GenericSignature::from_bytes`: flag 0/1/2/7 with the exact lengths,
  multisig (flag 3, current or legacy, with key point decoding and bitmap rules), zkLogin (5,
  including JWT header and `iss` claim parse), passkey (6, including client data JSON and P-256
  key/signature bounds);
* `SuiBitmap` (roaring) as `Sui.Bitmap.validate`;
* `Party` permissions and member order; `Duration` must not overflow; map keys increase.

Depth: every named struct, newtype and enum counts against bcs's limit of 500 (`Bcs.enter`);
tuples, the payloads of struct variants, options and sequences do not. Below the top few levels
only `TypeTag` and `TypeInput` nest without bound; values of fixed size are skipped in one step
where no limit can be reached inside them.
-/

namespace Sui
open Bcs

-- ------------------------------------------------------------------ small fixed shapes

/-- `Digest`: a newtype around a byte string of exactly `n` bytes. -/
def fixedBytes (b : ByteArray) (c0 : Cur) (n : Nat) : Cur :=
  let c := enter c0
  let l := length b c
  let d := take b l.cur l.val
  leave (check d (l.val == n))

@[inline] def digest (b : ByteArray) (c : Cur) : Cur := fixedBytes b c 32

/-- A newtype around `Digest` (`TransactionDigest`, `ObjectDigest`, ...). -/
@[inline] def digestNt (b : ByteArray) (c : Cur) : Cur := leave (digest b (enter c))

/-- `SuiAddress` / `AccountAddress`: a newtype of 32 bytes. -/
@[inline] def address (b : ByteArray) (c : Cur) : Cur := leave (take b (enter c) 32)

/-- `ObjectID`: newtype of `AccountAddress`. -/
@[inline] def objectId (b : ByteArray) (c : Cur) : Cur := leave (leave (take b (enter (enter c)) 32))

/-- `SequenceNumber`, `ProtocolVersion`, `RandomnessRound`: newtypes of u64. -/
@[inline] def u64Nt (b : ByteArray) (c : Cur) : Cur := leave (u64 b (enter c))

/-- `(ObjectID, SequenceNumber, ObjectDigest)`. -/
def objRef (b : ByteArray) (c : Cur) : Cur := digestNt b (u64Nt b (objectId b c))

/-- `Option<u64>`. -/
def optU64 (b : ByteArray) (c : Cur) : Cur :=
  let t := option b c
  if t.val == 1 then u64 b t.cur else t.cur

/-- `Option<newtype Digest>`. -/
def optDigestNt (b : ByteArray) (c : Cur) : Cur :=
  let t := option b c
  if t.val == 1 then digestNt b t.cur else t.cur

/-- A struct of `n` u64 fields (`GasCostSummary` has 4). -/
def u64Struct (b : ByteArray) (c : Cur) (n : Nat) : Cur := leave (take b (enter c) (8 * n))

/-- An enum all of whose `count` variants are empty. -/
def unitEnum (b : ByteArray) (c : Cur) (count : Nat) : Cur := leave (tag b (enter c) count).cur

/-- `Vec<T>` of a fixed-size `T` that holds `nest` levels of containers (at most 3, never near
the depth limit at the places this is used). -/
def vecFixed (b : ByteArray) (c : Cur) (size : Nat) : Cur := fixedVec b c size

/-- `Vec<ObjectID>`. -/
@[inline] def vecObjectId (b : ByteArray) (c : Cur) : Cur := vecFixed b c 32

/-- `Vec<newtype Digest>`: each element is a length byte 32 and 32 bytes. -/
def vecDigestNt (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    c := digestNt b c
    if c.err != 0 then
      break
  return c

/-- `Vec<Vec<u8>>`. -/
def vecBytes (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    c := bytes b c
    if c.err != 0 then
      break
  return c

/-- `Vec<String>`. -/
def vecString (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    c := string b c
    if c.err != 0 then
      break
  return c

/-- True when `b[start, stop)` is a Move identifier. -/
def identValid (b : ByteArray) (start stop : Nat) : Bool := Id.run do
  if stop <= start then
    return false
  let c0 := b[start]!
  let alpha0 := (c0 >= 65 && c0 <= 90) || (c0 >= 97 && c0 <= 122)
  if !(alpha0 || (c0 == 95 && stop - start > 1)) then
    return false
  for i in [start + 1:stop] do
    let x := b[i]!
    let ok := (x >= 65 && x <= 90) || (x >= 97 && x <= 122) || (x >= 48 && x <= 57) || x == 95
    if !ok then
      return false
  return true

/-- `Identifier`: a string with the identifier rules (not a container). -/
def identifier (b : ByteArray) (c : Cur) : Cur :=
  let n := length b c
  let d := take b n.cur n.val
  if d.err != 0 then d
  else if identValid b n.cur.pos d.pos then d
  else if utf8Valid b n.cur.pos d.pos then { d with err := errValue }
  else { d with err := errUtf8 }

-- ------------------------------------------------------------------ type tags

/-- `TypeTag`: bool u8 u64 u128 address signer vector(TypeTag) struct(StructTag) u16 u32 u256. -/
partial def typeTag (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 11
  if t.cur.err != 0 then t.cur
  else if t.val == 6 then leave (typeTag b t.cur)
  else if t.val == 7 then
    -- StructTag { address, module, name, type_args: Vec<TypeTag> }
    Id.run do
      let mut c := enter t.cur
      c := address b c
      c := identifier b c
      c := identifier b c
      let n := length b c
      c := n.cur
      for _ in [0:n.val] do
        c := typeTag b c
        if c.err != 0 then
          break
      return leave (leave c)
  else leave t.cur

/-- `StructTag` on its own. -/
def structTag (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := enter c0
  c := address b c
  c := identifier b c
  c := identifier b c
  let n := length b c
  c := n.cur
  for _ in [0:n.val] do
    c := typeTag b c
    if c.err != 0 then
      break
  return leave c

/-- `TypeInput`: like `TypeTag`, with `StructInput { address, module: String, name: String,
type_args }` (strings, not identifiers). -/
partial def typeInput (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 11
  if t.cur.err != 0 then t.cur
  else if t.val == 6 then leave (typeInput b t.cur)
  else if t.val == 7 then
    Id.run do
      let mut c := enter t.cur
      c := address b c
      c := string b c
      c := string b c
      let n := length b c
      c := n.cur
      for _ in [0:n.val] do
        c := typeInput b c
        if c.err != 0 then
          break
      return leave (leave c)
  else leave t.cur

def vecTypeInput (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    c := typeInput b c
    if c.err != 0 then
      break
  return c

-- ------------------------------------------------------------------ owners

/-- `ObjectPermissions::new`: only the seven defined bits; mutable bits need mutable usage. -/
def permValid (p : UInt64) : Bool :=
  let mutableBits : UInt64 := 0x7C
  let all : UInt64 := 0x7F
  (p &&& (all ^^^ 0xFFFFFFFFFFFFFFFF)) == 0 && ((p &&& mutableBits) == 0 || (p &&& 2) != 0)

/-- `RawPartySerde { default_permissions, members: Vec<(SuiAddress, permissions)> }` with the
`Party` rules: permissions valid, members strictly increasing by address, and not the shape of a
`ConsensusAddressOwner` (no default permissions, one member with all of them). -/
def party (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := enter c0
  if c.err != 0 then
    return c
  let defAt := c.pos
  c := u64 b c
  c := check c (permValid (u64At b defAt))
  let n := length b c
  c := n.cur
  let first := c.pos
  for _ in [0:n.val] do
    c := address b c
    let pAt := c.pos
    c := u64 b c
    c := check c (permValid (u64At b pAt))
    if c.err != 0 then
      break
  c := leave c
  if c.err != 0 then
    return c
  for k in [1:n.val] do
    let prev := first + 40 * (k - 1)
    let cur := first + 40 * k
    if !(lessAt b prev 32 cur 32) then
      return { c with err := errValue }
  if u64At b defAt == 0 && n.val == 1 && u64At b (first + 32) == 0x7F then
    return { c with err := errValue }
  return c

/-- `Owner`: AddressOwner(SuiAddress) ObjectOwner(SuiAddress) Shared{initial_shared_version}
Immutable ConsensusAddressOwner{start_version, owner} Party{start_version, permissions}. -/
def owner (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 6
  let c := t.cur
  if c.err != 0 then c
  else if t.val == 0 || t.val == 1 then leave (address b c)
  else if t.val == 2 then leave (u64Nt b c)
  else if t.val == 3 then leave c
  else if t.val == 4 then leave (address b (u64Nt b c))
  else leave (party b (u64Nt b c))

-- ------------------------------------------------------------------ signatures

/-- `Signature::from_bytes` lengths: flag, signature, public key. -/
def suiSigValid (b : ByteArray) (o n : Nat) : Bool :=
  if n == 0 then false
  else
    let f := b[o]!
    if f == 0 then n == 1 + 64 + 32
    else if f == 1 || f == 2 then n == 1 + 64 + 33
    else if f == 7 then n == 1 + 3309 + 1952
    else false

/-- `SuiSignature` as a field: a byte string with those lengths. -/
def suiSignature (b : ByteArray) (c : Cur) : Cur :=
  let n := length b c
  let d := take b n.cur n.val
  check d (suiSigValid b n.cur.pos n.val)

/-- `CompressedSignature`: Ed25519/Secp256k1/Secp256r1 [64], ZkLogin(bytes), Passkey(bytes),
MLDSA65 [3309]. -/
def compressedSig (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 6
  let c := t.cur
  if c.err != 0 then c
  else if t.val <= 2 then leave (take b c 64)
  else if t.val <= 4 then leave (leave (bytes b (enter c)))
  else leave (take b c 3309)

/-- `PublicKey`: Ed25519 [32], Secp256k1 [33], Secp256r1 [33], ZkLogin(bytes), Passkey [33],
MLDSA65 [1952]. -/
def publicKey (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 6
  let c := t.cur
  if c.err != 0 then c
  else if t.val == 0 then leave (take b c 32)
  else if t.val == 3 then leave (leave (bytes b (enter c)))
  else if t.val == 5 then leave (take b c 1952)
  else leave (take b c 33)

/-- `MultiSigPublicKey::validate` over keys `b[ko[i], ko[i]+kn[i])` with `weights`. -/
def pkValid (b : ByteArray) (ko kn : Array Nat) (weights : Array Nat) (threshold : Nat) : Bool := Id.run do
  let n := ko.size
  if threshold == 0 || n == 0 || n > 10 then
    return false
  let mut sum := 0
  for w in weights do
    if w == 0 then
      return false
    sum := sum + w
  if sum < threshold then
    return false
  for i in [0:n] do
    for j in [i + 1:n] do
      if kn[i]! == kn[j]! && Fast.sameAt b ko[i]! b ko[j]! kn[i]! then
        return false
  return true

/-- `MultiSig::from_bytes` on `b[o, stop)` (after the flag byte): the strict parse, then
`init_and_validate`. -/
def multiSigOk (b : ByteArray) (o stop : Nat) : Bool := Id.run do
  let ns := length b (start o)
  if ns.cur.err != 0 || ns.val > 10 then
    return false
  let mut c := ns.cur
  for _ in [0:ns.val] do
    c := compressedSig b c
    if c.err != 0 then
      return false
  let bmAt := c.pos
  c := u16 b c
  let np := length b c
  c := np.cur
  let mut ko : Array Nat := #[]
  let mut kn : Array Nat := #[]
  let mut ws : Array Nat := #[]
  for i in [0:np.val] do
    let s := c.pos
    c := publicKey b c
    let wAt := c.pos
    c := u8 b c
    if c.err != 0 || c.pos > stop then
      return false
    if i >= 10 then
      return false
    ko := ko.push s
    kn := kn.push (wAt - s)
    ws := ws.push (u8At b wAt)
  let thAt := c.pos
  c := u16 b c
  c := finishAt c stop
  if c.err != 0 then
    return false
  if ns.val > np.val || ns.val == 0 || u16At b bmAt > 1023 then
    return false
  return pkValid b ko kn ws (u16At b thAt)

/-- Value of a base64 character (standard alphabet), 64 for '=' and 255 for anything else. -/
def b64Value (x : UInt8) : Nat :=
  if x >= 65 && x <= 90 then (x - 65).toNat
  else if x >= 97 && x <= 122 then (x - 71).toNat
  else if x >= 48 && x <= 57 then (x + 4).toNat
  else if x == 43 then 62
  else if x == 47 then 63
  else if x == 61 then 64
  else 255

/-- Strict padded base64 (fastcrypto `Base64`): length a multiple of 4, padding only at the end,
unused bits zero. `none` when refused. -/
def b64Decode (b : ByteArray) (o n : Nat) : Option ByteArray := Id.run do
  if n % 4 != 0 then
    return none
  let mut out := ByteArray.emptyWithCapacity (n / 4 * 3)
  let mut i := 0
  while i < n do
    let v0 := b64Value b[o + i]!
    let v1 := b64Value b[o + i + 1]!
    let v2 := b64Value b[o + i + 2]!
    let v3 := b64Value b[o + i + 3]!
    let last := i + 4 == n
    if v0 >= 64 || v1 >= 64 || v2 == 255 || v3 == 255 then
      return none
    if v2 == 64 then
      -- "xx==": one byte, the low 4 bits of v1 unused
      if !last || v3 != 64 || v1 % 16 != 0 then
        return none
      out := out.push (v0 * 4 + v1 / 16).toUInt8
    else if v3 == 64 then
      if !last || v2 % 4 != 0 then
        return none
      out := out.push (v0 * 4 + v1 / 16).toUInt8
      out := out.push ((v1 % 16) * 16 + v2 / 4).toUInt8
    else
      out := out.push (v0 * 4 + v1 / 16).toUInt8
      out := out.push ((v1 % 16) * 16 + v2 / 4).toUInt8
      out := out.push ((v2 % 4) * 64 + v3).toUInt8
    i := i + 4
  return some out

/-- `PublicKey::decode_base64` as MultiSigLegacy stores keys: flag ++ key re-encoded the way
Rust's parsers keep it (curve points validated; SEC1 uncompressed becomes compressed), or `none`. -/
def legacyKey (b : ByteArray) (o n : Nat) : Option ByteArray :=
  match b64Decode b o n with
  | none => none
  | some d =>
    if d.size == 0 || d.size > 1 + 1952 then none
    else
      let f := d[0]!
      let k := d.size - 1
      if f == 0 then
        if k == 32 && (Ed25519.Point.decode (d.extract 1 33)).isSome then some d else none
      else if f == 1 then
        match Ecdsa.K1.parse (d.extract 1 d.size) with
        | none => none
        | some q => some ((ByteArray.emptyWithCapacity 34).push 1 ++ Ecdsa.K1.compressed q)
      else if f == 2 || f == 6 then
        let body := d.extract 1 d.size
        match Ecdsa.R1.parse body with
        | none => none
        | some q =>
          some ((ByteArray.emptyWithCapacity 34).push f ++ (if body.size == 33 then body else Ecdsa.R1.compressed q))
      else if f == 7 then (if k == 1952 then some d else none)
      else none

/-- `MultiSigLegacy::from_bytes` on `b[o, stop)`: the strict parse, then `validate`. -/
def multiSigLegacyOk (b : ByteArray) (o stop : Nat) : Bool := Id.run do
  let ns := length b (start o)
  if ns.cur.err != 0 || ns.val > 10 then
    return false
  let mut c := ns.cur
  for _ in [0:ns.val] do
    c := compressedSig b c
    if c.err != 0 then
      return false
  let bl := length b c
  let bm := take b bl.cur bl.val
  if bm.err != 0 || bm.pos > stop then
    return false
  let info := Bitmap.validate b bl.cur.pos bm.pos
  if !info.ok then
    return false
  c := bm
  let np := length b c
  c := np.cur
  let mut keys : Array ByteArray := #[]
  let mut ws : Array Nat := #[]
  for i in [0:np.val] do
    if i >= 10 then
      return false
    let sl := length b c
    let s := take b sl.cur sl.val
    if s.err != 0 || s.pos > stop || !utf8Valid b sl.cur.pos s.pos then
      return false
    let wAt := s.pos
    c := u8 b s
    if c.err != 0 || c.pos > stop then
      return false
    match legacyKey b sl.cur.pos sl.val with
    | none => return false
    | some k =>
      keys := keys.push k
      ws := ws.push (u8At b wAt)
  let thAt := c.pos
  c := u16 b c
  c := finishAt c stop
  if c.err != 0 then
    return false
  if info.hasMax && info.max >= 10 then
    return false
  if ns.val > np.val || ns.val == 0 then
    return false
  -- pkValid on the decoded keys
  let threshold := u16At b thAt
  let n := keys.size
  if threshold == 0 || n == 0 || n > 10 then
    return false
  let mut sum := 0
  for w in ws do
    if w == 0 then
      return false
    sum := sum + w
  if sum < threshold then
    return false
  for i in [0:n] do
    for j in [i + 1:n] do
      if keys[i]! == keys[j]! then
        return false
  return true

/-- `ZkLoginAuthenticator::from_bytes` (after flag 5) filling `b[o, stop)` exactly, including
field element bounds, JWT header and `iss` claim parsing. -/
def zkLoginOk (b : ByteArray) (o stop : Nat) : Bool :=
  (ZkLogin.parse b o (stop - o)).1.isNone

/-- `PasskeyAuthenticator::from_bytes` (after flag 6) filling `b[o, stop)` exactly, including
`clientDataJSON`, challenge, and P-256 key/signature validation. -/
def passkeyOk (b : ByteArray) (o stop : Nat) : Bool :=
  (Passkey.parse b o (stop - o)).isSome

/-- Signature schemes, as the truth files name them. -/
def schemeName (k : Nat) : String :=
  if k == 0 then "ED25519" else if k == 1 then "Secp256k1" else if k == 2 then "Secp256r1"
  else if k == 3 then "MultiSig" else if k == 4 then "MultiSigLegacy"
  else if k == 5 then "ZkLoginAuthenticator" else if k == 6 then "PasskeyAuthenticator"
  else if k == 7 then "MLDSA65" else "invalid"

/-- Classifies and validates the signature bytes `b[o, o+n)` (`GenericSignature::from_bytes`):
0 Ed25519, 1 Secp256k1, 2 Secp256r1, 3 MultiSig, 4 MultiSigLegacy, 5 zkLogin, 6 passkey,
7 ML-DSA-65, 255 invalid. -/
def classifySig (b : ByteArray) (o n : Nat) : Nat :=
  if n == 0 then 255
  else
    let f := b[o]!
    if f == 0 || f == 1 || f == 2 || f == 7 then
      if suiSigValid b o n then (if f == 7 then 7 else f.toNat) else 255
    else if f == 3 then
      if multiSigOk b (o + 1) (o + n) then 3
      else if multiSigLegacyOk b (o + 1) (o + n) then 4
      else 255
    else if f == 5 then (if zkLoginOk b (o + 1) (o + n) then 5 else 255)
    else if f == 6 then (if passkeyOk b (o + 1) (o + n) then 6 else 255)
    else 255

/-- `GenericSignature`: a newtype around the signature bytes, which must classify. -/
def genericSig (b : ByteArray) (c0 : Cur) : Cur :=
  let c := enter c0
  let l := length b c
  let d := take b l.cur l.val
  if d.err != 0 then d
  else leave (check d (classifySig b l.cur.pos l.val != 255))

def vecGenericSig (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    c := genericSig b c
    if c.err != 0 then
      break
  return c

-- ------------------------------------------------------------------ checkpoint summary

/-- `CheckpointCommitment`: ECMHLiveObjectSetDigest { digest } | CheckpointArtifactsDigest(Digest). -/
def commitment (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 2
  leave (leave (digest b (enter t.cur)))

def vecCommitment (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    c := commitment b c
    if c.err != 0 then
      break
  return c

/-- `EndOfEpochData { nextEpochCommittee: Vec<(AuthorityPublicKeyBytes, u64)>,
nextEpochProtocolVersion, epochCommitments }`. -/
def endOfEpochData (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := enter c0
  let n := length b c
  c := n.cur
  for _ in [0:n.val] do
    c := u64 b (fixedBytes b c 96)
    if c.err != 0 then
      break
  c := u64Nt b c
  c := vecCommitment b c
  return leave c

/-- `CheckpointSummary`. -/
def checkpointSummary (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := enter c0
  c := u64 b (u64 b (u64 b c))
  c := digestNt b c
  c := optDigestNt b c
  c := u64Struct b c 4
  c := u64 b c
  c := vecCommitment b c
  let t := option b c
  c := if t.val == 1 then endOfEpochData b t.cur else t.cur
  c := bytes b c
  return leave c

/-- `AuthorityQuorumSignInfo { epoch, signature: [u8; 48], signers_map: SuiBitmap }`. -/
def quorumSignInfo (b : ByteArray) (c0 : Cur) : Cur :=
  let c := take b (u64 b (enter c0)) 48
  let n := length b c
  let d := take b n.cur n.val
  if d.err != 0 then d
  else leave (check d (Bitmap.validate b n.cur.pos d.pos).ok)

-- ------------------------------------------------------------------ checkpoint contents

/-- `ExecutionDigests { transaction, effects }`. -/
def executionDigests (b : ByteArray) (c : Cur) : Cur := leave (digestNt b (digestNt b (enter c)))

/-- `CheckpointContents`: V1 { transactions: Vec<ExecutionDigests>, user_signatures:
Vec<Vec<GenericSignature>> } | V2 { transactions: Vec<{ digest, user_signatures:
Vec<(GenericSignature, Option<SequenceNumber>)> }> }. -/
def checkpointContents (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let t := tag b (enter c0) 2
  let mut c := enter t.cur
  if t.val == 0 then
    let n := length b c
    c := n.cur
    for _ in [0:n.val] do
      c := executionDigests b c
      if c.err != 0 then
        break
    let m := length b c
    c := m.cur
    for _ in [0:m.val] do
      c := vecGenericSig b c
      if c.err != 0 then
        break
  else
    let n := length b c
    c := n.cur
    for _ in [0:n.val] do
      c := executionDigests b (enter c)
      let k := length b c
      c := k.cur
      for _ in [0:k.val] do
        c := genericSig b c
        let o := option b c
        c := if o.val == 1 then u64Nt b o.cur else o.cur
        if c.err != 0 then
          break
      c := leave c
      if c.err != 0 then
        break
  return leave (leave c)

-- ------------------------------------------------------------------ transactions

/-- `Argument`: GasCoin | Input(u16) | Result(u16) | NestedResult(u16, u16). -/
def argument (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 4
  if t.val == 0 then leave t.cur
  else if t.val == 3 then leave (take b t.cur 4)
  else leave (take b t.cur 2)

def vecArgument (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    c := argument b c
    if c.err != 0 then
      break
  return c

/-- `ObjectArg`: ImmOrOwnedObject(ref) | SharedObject { id, initial_shared_version, mutability }
| Receiving(ref). -/
def objectArg (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 3
  if t.val == 1 then leave (unitEnum b (u64Nt b (objectId b t.cur)) 3)
  else leave (objRef b t.cur)

/-- `FundsWithdrawalArg { reservation: MaxAmountU64(u64), type_arg: Balance(TypeTag),
withdraw_from: Sender | Sponsor | SenderAllowance { funder, allowance }
| FrozenAddress { seized_from, seize_auth } }`. -/
def fundsWithdrawal (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := enter c0
  c := leave (u64 b (tag b (enter c) 1).cur)
  c := leave (typeTag b (tag b (enter c) 1).cur)
  let w := tag b (enter c) 4
  c := if w.val == 2 || w.val == 3 then objectId b (address b w.cur) else w.cur
  c := leave c
  return leave c

/-- `CallArg`: Pure(bytes) | Object(ObjectArg) | FundsWithdrawal. -/
def callArg (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 3
  if t.val == 0 then leave (bytes b t.cur)
  else if t.val == 1 then leave (objectArg b t.cur)
  else leave (fundsWithdrawal b t.cur)

/-- `Command`. -/
def command (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let t := tag b (enter c0) 7
  let mut c := t.cur
  if t.val == 0 then
    -- ProgrammableMoveCall { package, module, function, type_arguments, arguments }
    c := enter c
    c := string b (string b (objectId b c))
    c := vecArgument b (vecTypeInput b c)
    c := leave c
  else if t.val == 1 then
    c := argument b (vecArgument b c)
  else if t.val == 2 || t.val == 3 then
    c := vecArgument b (argument b c)
  else if t.val == 4 then
    c := vecObjectId b (vecBytes b c)
  else if t.val == 5 then
    let o := option b c
    c := if o.val == 1 then typeInput b o.cur else o.cur
    c := vecArgument b c
  else
    c := argument b (objectId b (vecObjectId b (vecBytes b c)))
  return leave c

/-- `ProgrammableTransaction { inputs: Vec<CallArg>, commands: Vec<Command> }`. -/
def programmable (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := enter c0
  let n := length b c
  c := n.cur
  for _ in [0:n.val] do
    c := callArg b c
    if c.err != 0 then
      break
  let m := length b c
  c := m.cur
  for _ in [0:m.val] do
    c := command b c
    if c.err != 0 then
      break
  return leave c

/-- `ChangeEpoch`. -/
def changeEpoch (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := enter c0
  c := u64Nt b (u64 b c)
  c := take b c 40
  let n := length b c
  c := n.cur
  for _ in [0:n.val] do
    c := vecObjectId b (vecBytes b (u64Nt b c))
    if c.err != 0 then
      break
  return leave c

/-- `Data`: Move(MoveObject) | Package(MovePackage). -/
def objData (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let t := tag b (enter c0) 2
  let mut c := enter t.cur
  if t.val == 0 then
    -- MoveObject { type_: MoveObjectType(MoveObjectType_), has_public_transfer, version, contents }
    let k := tag b (enter (enter c)) 6
    c := k.cur
    if k.val == 0 then
      c := structTag b c
    else if k.val == 3 || k.val == 5 then
      c := typeTag b c
    c := leave (leave c)
    c := bytes b (u64Nt b (bool b c))
  else
    -- MovePackage { id, version, module_map: Map<String, bytes>, type_origin_table, linkage_table }
    c := u64Nt b (objectId b c)
    let n := length b c
    c := n.cur
    let mut prevAt := 0
    let mut prevLen := 0
    for i in [0:n.val] do
      let ks := c.pos
      c := string b c
      if c.err != 0 then
        break
      if i > 0 && !(lessAt b prevAt prevLen ks (c.pos - ks)) then
        c := fail c errOrder
        break
      prevAt := ks
      prevLen := c.pos - ks
      c := bytes b c
    let m := length b c
    c := m.cur
    for _ in [0:m.val] do
      c := leave (objectId b (string b (string b (enter c))))
      if c.err != 0 then
        break
    let l := length b c
    c := l.cur
    for i in [0:l.val] do
      let ks := c.pos
      c := objectId b c
      if c.err != 0 then
        break
      if i > 0 && !(lessAt b prevAt 32 ks 32) then
        c := fail c errOrder
        break
      prevAt := ks
      c := leave (u64Nt b (objectId b (enter c)))
  return leave (leave c)

/-- `Object { data, owner, previous_transaction, storage_rebate }`. -/
def object (b : ByteArray) (c0 : Cur) : Cur :=
  leave (u64 b (digestNt b (owner b (objData b (enter c0)))))

/-- `ConsensusDeterminedVersionAssignments`. -/
def versionAssignments (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let t := tag b (enter c0) 2
  let n := length b t.cur
  let mut c := n.cur
  -- V1 elements: (ObjectID, SequenceNumber); V2: ((ObjectID, SequenceNumber), SequenceNumber)
  let size := if t.val == 0 then 40 else 48
  for _ in [0:n.val] do
    c := vecFixed b (digestNt b c) size
    if c.err != 0 then
      break
  return leave c

/-- `Duration { secs: u64, nanos: u32 }`: `secs + nanos / 10^9` must fit a u64. -/
def duration (b : ByteArray) (c0 : Cur) : Cur :=
  let c := enter c0
  if c.err != 0 then c
  else
    let at_ := c.pos
    let d := u32 b (u64 b c)
    let secs := u64At b at_
    let carry := (u32At b (at_ + 8) / 1000000000).toUInt64
    leave (check d (secs <= 0xFFFFFFFFFFFFFFFF - carry))

/-- `EndOfEpochTransactionKind` (15 variants including `FreezeListCreate`). -/
def endOfEpochKind (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let t := tag b (enter c0) 15
  let mut c := t.cur
  let v := t.val
  if v == 0 then
    c := changeEpoch b c
  else if v == 2 then
    c := leave (u64Nt b (u64 b (enter c)))
  else if v == 5 then
    c := leave (digestNt b (enter c))
  else if v == 6 then
    c := u64Nt b c
  else if v == 7 then
    -- StoredExecutionTimeObservations::V1(Vec<(ExecutionTimeObservationKey,
    --   Vec<(AuthorityPublicKeyBytes, Duration)>)>)
    let s := tag b (enter c) 1
    let n := length b s.cur
    c := n.cur
    for _ in [0:n.val] do
      let k := tag b (enter c) 7
      c := k.cur
      if k.val == 0 then
        c := vecTypeInput b (string b (string b (objectId b c)))
      c := leave c
      let m := length b c
      c := m.cur
      for _ in [0:m.val] do
        c := duration b (fixedBytes b c 96)
        if c.err != 0 then
          break
      if c.err != 0 then
        break
    c := leave c
  else if v == 12 then
    c := u64Struct b c 1
  return leave c

/-- `TransactionKind`. -/
def transactionKind (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let t := tag b (enter c0) 11
  let mut c := t.cur
  let v := t.val
  if v == 0 || v == 10 then
    c := programmable b c
  else if v == 1 then
    c := changeEpoch b c
  else if v == 2 then
    -- GenesisTransaction { objects: Vec<GenesisObject::RawObject { data, owner }> }
    c := enter c
    let n := length b c
    c := n.cur
    for _ in [0:n.val] do
      c := leave (owner b (objData b (tag b (enter c) 1).cur))
      if c.err != 0 then
        break
    c := leave c
  else if v == 3 then
    c := u64Struct b c 3
  else if v == 4 then
    -- AuthenticatorStateUpdate { epoch, round, new_active_jwks, initial_shared_version }
    c := u64 b (u64 b (enter c))
    let n := length b c
    c := n.cur
    for _ in [0:n.val] do
      -- ActiveJwk { jwk_id: JwkId { iss, kid }, jwk: JWK { kty, e, n, alg }, epoch }
      c := enter c
      c := leave (string b (string b (enter c)))
      c := leave (string b (string b (string b (string b (enter c)))))
      c := leave (u64 b c)
      if c.err != 0 then
        break
    c := leave (u64Nt b c)
  else if v == 5 then
    let n := length b c
    c := n.cur
    for _ in [0:n.val] do
      c := endOfEpochKind b c
      if c.err != 0 then
        break
  else if v == 6 then
    -- RandomnessStateUpdate { epoch, randomness_round, random_bytes, initial_shared_version }
    c := leave (u64Nt b (bytes b (u64Nt b (u64 b (enter c)))))
  else if v == 7 then
    c := leave (digestNt b (take b (enter c) 24))
  else
    -- V3 and V4: { epoch, round, sub_dag_index: Option<u64>, commit_timestamp_ms,
    --   consensus_commit_digest, consensus_determined_version_assignments [, additional_state_digest] }
    c := u64 b (u64 b (enter c))
    c := optU64 b c
    c := u64 b c
    c := digestNt b c
    c := versionAssignments b c
    if v == 9 then
      c := digestNt b c
    c := leave c
  return leave c

/-- `TransactionExpiration`: None | Epoch(u64) | ValidDuring {..} | Validity {..}. -/
def expiration (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let t := tag b (enter c0) 4
  let mut c := t.cur
  if t.val == 1 then
    c := u64 b c
  else if t.val >= 2 then
    c := optU64 b (optU64 b (optU64 b (optU64 b c)))
    c := leave (leave (digest b (enter (enter c))))
    c := u32 b c
    if t.val == 3 then
      let o := option b c
      c := o.cur
      if o.val == 1 then
        c := leave (fixedVec b (u64 b (enter c)) 4)
  return leave c

/-- `TransactionData::V1 { kind, sender, gas_data: { payment, owner, price, budget }, expiration }`. -/
def transactionData (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let t := tag b (enter c0) 1
  let mut c := enter t.cur
  c := transactionKind b c
  c := address b c
  c := enter c
  let n := length b c
  c := n.cur
  for _ in [0:n.val] do
    c := objRef b c
    if c.err != 0 then
      break
  c := leave (u64 b (u64 b (address b c)))
  c := expiration b c
  return leave (leave c)

-- ------------------------------------------------------------------ effects and events

/-- `MoveLocation { module: ModuleId { address, name }, function: u16, instruction: u16,
function_name: Option<String> }`. -/
def moveLocation (b : ByteArray) (c0 : Cur) : Cur :=
  let c := leave (identifier b (address b (enter (enter c0))))
  let d := u16 b (u16 b c)
  let o := option b d
  leave (if o.val == 1 then string b o.cur else o.cur)

/-- `ExecutionFailureStatus` (`ExecutionErrorKind`): 43 variants including `TransactionExpired`. -/
def errorKind (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let t := tag b (enter c0) 43
  let mut c := t.cur
  let v := t.val
  if v == 4 || v == 5 || v == 24 || v == 28 || v == 37 || v == 38 then
    c := take b c 16
  else if v == 6 || v == 41 then
    c := objectId b c
  else if v == 11 then
    -- MoveLocationOpt(Option<MoveLocation>)
    let o := option b (enter c)
    c := leave (if o.val == 1 then moveLocation b o.cur else o.cur)
  else if v == 12 then
    c := u64 b (moveLocation b c)
  else if v == 19 then
    -- { arg_idx, kind: CommandArgumentError }
    let k := tag b (enter (u16 b c)) 20
    c := k.cur
    if k.val == 4 || k.val == 6 then
      c := u16 b c
    else if k.val == 5 then
      c := u16 b (u16 b c)
    c := leave c
  else if v == 20 then
    c := unitEnum b (u16 b c) 2
  else if v == 21 then
    c := take b c 4
  else if v == 22 then
    c := u16 b c
  else if v == 27 then
    -- { upgrade_error: PackageUpgradeError }
    let k := tag b (enter c) 6
    c := k.cur
    if k.val == 0 || k.val == 1 then
      c := objectId b c
    else if k.val == 3 then
      c := bytes b c
    else if k.val == 4 then
      c := u8 b c
    else if k.val == 5 then
      c := objectId b (objectId b c)
    c := leave c
  else if v == 33 then
    c := leave (vecObjectId b (enter c))
  else if v == 34 then
    c := string b (address b c)
  else if v == 35 then
    c := string b c
  return leave c

/-- `ExecutionStatus`: Success | Failure { error, command: Option<u64> }. -/
def executionStatus (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 2
  if t.val == 0 then leave t.cur
  else leave (leave (optU64 b (errorKind b (enter t.cur))))

/-- `Vec<ObjectRef>`: each digest's length byte is checked, so no fixed-size shortcut. -/
def vecObjRef (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    c := objRef b c
    if c.err != 0 then
      break
  return c

/-- `Vec<(ObjectRef, Owner)>`. -/
def vecRefOwner (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    c := owner b (objRef b c)
    if c.err != 0 then
      break
  return c

/-- `TransactionEffectsV1`. -/
def effectsV1 (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := enter c0
  c := executionStatus b c
  c := u64Struct b (u64 b c) 4
  c := vecFixed b c 40
  c := vecObjRef b c
  c := digestNt b c
  c := vecRefOwner b (vecRefOwner b (vecRefOwner b c))
  c := vecObjRef b (vecObjRef b (vecObjRef b c))
  c := owner b (objRef b c)
  c := optDigestNt b c
  c := vecDigestNt b c
  return leave c

/-- `ObjectIn`: NotExist | Exist((SequenceNumber, ObjectDigest), Owner). -/
def objectIn (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 2
  if t.val == 0 then leave t.cur else leave (owner b (digestNt b (u64Nt b t.cur)))

/-- `ObjectOut`: NotExist | ObjectWrite(ObjectDigest, Owner) | PackageWrite(SequenceNumber,
ObjectDigest) | AccumulatorWriteV1 { address: { address, ty }, operation, value }. -/
def objectOut (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let t := tag b (enter c0) 4
  let mut c := t.cur
  if t.val == 1 then
    c := owner b (digestNt b c)
  else if t.val == 2 then
    c := digestNt b (u64Nt b c)
  else if t.val == 3 then
    c := enter c
    c := leave (typeTag b (address b (enter c)))
    c := unitEnum b c 2
    let v := tag b (enter c) 3
    c := v.cur
    if v.val == 0 then
      c := u64 b c
    else if v.val == 1 then
      c := u64 b (u64 b c)
    else
      let n := length b c
      c := n.cur
      for _ in [0:n.val] do
        c := digest b (u64 b c)
        if c.err != 0 then
          break
    c := leave (leave c)
  return leave c

/-- `TransactionEffectsV2`. -/
def effectsV2 (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := enter c0
  c := executionStatus b c
  c := u64Struct b (u64 b c) 4
  c := digestNt b c
  let g := option b c
  c := if g.val == 1 then u32 b g.cur else g.cur
  c := optDigestNt b c
  c := vecDigestNt b c
  c := u64Nt b c
  let n := length b c
  c := n.cur
  for _ in [0:n.val] do
    -- (ObjectID, EffectsObjectChange { input_state, output_state, id_operation })
    c := leave (unitEnum b (objectOut b (objectIn b (enter (objectId b c)))) 3)
    if c.err != 0 then
      break
  let m := length b c
  c := m.cur
  for _ in [0:m.val] do
    -- (ObjectID, UnchangedConsensusKind)
    let k := tag b (enter (objectId b c)) 5
    c := k.cur
    if k.val == 0 then
      c := digestNt b (u64Nt b c)
    else if k.val <= 3 then
      c := u64Nt b c
    c := leave c
    if c.err != 0 then
      break
  c := optDigestNt b c
  return leave c

/-- `TransactionEffects`: V1 | V2. -/
def effects (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 2
  leave (if t.val == 0 then effectsV1 b t.cur else effectsV2 b t.cur)

/-- `TransactionEvents { data: Vec<Event { package_id, transaction_module, sender, type_,
contents }> }`. -/
def events (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := enter c0
  let n := length b c
  c := n.cur
  for _ in [0:n.val] do
    c := leave (bytes b (structTag b (address b (identifier b (objectId b (enter c))))))
    if c.err != 0 then
      break
  return leave c

end Sui
