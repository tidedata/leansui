import Sui.FactsBcs
import Sui.ObjectVerify
import Crypto.Blake2b
import Encoding.Hex

/-!
# Objects as the facts ops take them

Every facts op takes the Sui objects it reads in one of two forms (`Obj` below):

* tag 0, `u32 len ++ Object BCS`: an object the caller already had verified (by op 7 or from its
  cache of verified versions). It is parsed strictly here (`Sui.parseObjectBcs`), so its id,
  version, owner, type and contents all come from the one byte string whose digest was proven.
* tag 1, `u32 len ++ SUIOV001 bundle`: the light-mode proof of op 7. It is verified inside the same
  call (committee, BLS certificate, checkpoint contents, effects, object digest), and the facts
  are read from the object it proves.

What is decided here and not by the caller: the exact type of every object (a full type string,
not a suffix), its owner, that its contents name it (the UID is the object id), that a dynamic
field object is the one `(parent, name)` derives (`dfidU64`, Sui's `derive_dynamic_field_id`).
-/

namespace Facts

open Sui

/-- A Sui object read by a facts op. -/
structure Obj where
  id : ByteArray
  version : UInt64
  /-- 0 address, 1 object (a parent UID), 2 shared, 3 immutable, 4 consensus address, 5 party. -/
  ownerKind : Nat
  /-- The owning address or parent id (kinds 0, 1, 4); empty otherwise. -/
  ownerAddr : ByteArray
  /-- Initial shared version (2) or start version (4, 5). -/
  ownerVersion : UInt64
  typeTag : String
  contents : ByteArray
  isPackage : Bool
  previousTx : ByteArray
  /-- Verified in this call (tag 1). -/
  checkedHere : Bool
  /-- The certifying checkpoint (tag 1 only). -/
  checkpoint : UInt64
  deriving Inhabited

inductive ObjR where
  | ok (o : Obj) (next : Nat)
  | bad (msg : String)
  deriving Inhabited

def ownerKindOf (o : VerifiedOwner) : Nat :=
  match o with
  | VerifiedOwner.addressOwner _ => 0
  | VerifiedOwner.objectOwner _ => 1
  | VerifiedOwner.shared _ => 2
  | VerifiedOwner.immutable => 3
  | VerifiedOwner.consensusAddressOwner _ _ => 4
  | VerifiedOwner.party _ _ => 5

def ownerAddrOf (o : VerifiedOwner) : ByteArray :=
  match o with
  | VerifiedOwner.addressOwner a => a
  | VerifiedOwner.objectOwner a => a
  | VerifiedOwner.consensusAddressOwner _ a => a
  | _ => ByteArray.empty

def ownerVersionOf (o : VerifiedOwner) : UInt64 :=
  match o with
  | VerifiedOwner.shared v => v
  | VerifiedOwner.consensusAddressOwner v _ => v
  | VerifiedOwner.party v _ => v
  | _ => 0

def u32le (b : ByteArray) (i : Nat) : Nat := leNat b i 4
def u64le (b : ByteArray) (i : Nat) : Nat := leNat b i 8

/-- `u32 len ++ bytes` at `i`. -/
def readLen32 (b : ByteArray) (i : Nat) : Option (ByteArray × Nat) :=
  if i + 4 ≤ b.size then
    let n := u32le b i
    if i + 4 + n ≤ b.size then some (b.extract (i + 4) (i + 4 + n), i + 4 + n) else none
  else none

/-- `SUIOV001` (docs/OBJECT-VERIFY.md §2) verified: the object it proves. -/
def verifyBundle (input : ByteArray) : Option VerifiedObject := Id.run do
  if input.size < 9 || !Fast.sameAt input 0 verifyBundleMagic 0 8 then
    return none
  let flags := input[8]!.toNat
  let hasExpId := flags % 2 == 1
  let hasExpVer := (flags / 2) % 2 == 1
  let isProto := (flags / 4) % 2 == 1
  let mut off := 9
  let mut parts : Array ByteArray := #[]
  for _ in [0:6] do
    match readLen32 input off with
    | some (v, nxt) =>
      parts := parts.push v
      off := nxt
    | none => return none
  let mut expId : Option ByteArray := none
  if hasExpId then
    if off + 32 > input.size then return none
    expId := some (input.extract off (off + 32))
    off := off + 32
  let mut expVer : Option UInt64 := none
  if hasExpVer then
    if off + 8 > input.size then return none
    expVer := some (u64le input off).toUInt64
    off := off + 8
  if off != input.size then return none
  match TrustedCommittee.decode parts[0]! with
  | none => return none
  | some tc =>
    let res :=
      if isProto then verifyObjectFromProto tc parts[1]! parts[4]! parts[5]! expId expVer
      else verifyObject tc parts[1]! parts[2]! parts[3]! parts[4]! parts[5]! expId expVer
    match res with
    | ObjectVerifyResult.ok v => return some v
    | _ => return none

/-- The refusal reason of a `SUIOV001` bundle (for messages only). -/
def bundleRefusal (input : ByteArray) : String :=
  let r := verifyObjectBundleBytes input
  if r.size > 5 && r[0]! != 0 then String.fromUTF8! (r.extract 5 r.size) else "the proof did not check"

/-- One object at `i` (tag 0 or 1, see the file comment). -/
def readObj (b : ByteArray) (i : Nat) : ObjR :=
  if i < b.size then
    let tag := b[i]!.toNat
    match readLen32 b (i + 1) with
    | none => ObjR.bad "truncated object"
    | some (payload, j) =>
      if tag = 0 then
        match parseObjectBcs payload with
        | none => ObjR.bad "object bytes are not a Sui Object"
        | some p =>
          ObjR.ok ⟨p.id, p.version, ownerKindOf p.owner, ownerAddrOf p.owner, ownerVersionOf p.owner,
            p.typeTag, p.bcsContents, p.isPackage, p.previousTransaction, false, 0⟩ j
      else if tag = 1 then
        match verifyBundle payload with
        | none => ObjR.bad ("object proof refused: " ++ bundleRefusal payload)
        | some v =>
          ObjR.ok ⟨v.id, v.version, ownerKindOf v.owner, ownerAddrOf v.owner, ownerVersionOf v.owner,
            v.typeTag, v.bcsContents, v.isPackage, v.previousTransaction, true, v.checkpointSeq⟩ j
      else ObjR.bad "unknown object tag"
  else ObjR.bad "missing object"

-- ------------------------------------------------------------------ bytes, types, ids

def sameBytes (a c : ByteArray) : Bool := a.size == c.size && Fast.sameAt a 0 c 0 a.size

def hexAddr (a : ByteArray) : String := "0x" ++ Hex.encode a

def stdHex : String := "0x0000000000000000000000000000000000000000000000000000000000000001"
def frameworkHex : String := "0x0000000000000000000000000000000000000000000000000000000000000002"
def systemHex : String := "0x0000000000000000000000000000000000000000000000000000000000000003"

/-- `0x<pkg>::<module>::<name>` as `Sui.ObjectVerify` renders struct tags. -/
def tyName (pkg : ByteArray) (m n : String) : String := hexAddr pkg ++ "::" ++ m ++ "::" ++ n

/-- `0x2::dynamic_field::Field<K, V>`. -/
def fieldTy (k v : String) : String := frameworkHex ++ "::dynamic_field::Field<" ++ k ++ ", " ++ v ++ ">"

/-- Sui `derive_dynamic_field_id(parent, u64, name)`: BLAKE2b-256 of
`0xf0 ‖ parent ‖ u64le(8) ‖ u64le(name) ‖ bcs(TypeTag::U64)`. -/
def dfidU64 (parent : ByteArray) (name : Nat) : ByteArray :=
  let pre := Fast.push64 ((ByteArray.empty.push 0xf0) ++ parent) 8
  Blake2b.hash256 ((Fast.push64 pre name.toUInt64).push 2)

/-- An object of exactly this type, owned as a dynamic field of `parent` (or `none` if so). -/
def checkFieldObj (o : Obj) (parent : ByteArray) (wantType : String) : Option String :=
  if o.isPackage then some "is a package"
  else if o.typeTag != wantType then some ("has type " ++ o.typeTag ++ ", not " ++ wantType)
  else if o.ownerKind != 1 || !sameBytes o.ownerAddr parent then some "is not a field of its parent"
  else none

/-- The UID at the start of the contents is the object's id. -/
def namesItself (o : Obj) : Bool :=
  o.contents.size ≥ 32 && Fast.sameAt o.contents 0 o.id 0 32

-- ------------------------------------------------------------------ results

/-- Status codes as in `VerifyWasm` (0 ok, 1 bad input, 2 refused) and 4: more objects are needed,
the output then lists their ids (`u32 count ++ count × 32 bytes`). -/
structure Res where
  status : UInt32
  out : ByteArray
  deriving Inhabited

def okRes (out : ByteArray) : Res := ⟨0, out⟩
def badRes (msg : String) : Res := ⟨1, msg.toUTF8⟩
def refuseRes (msg : String) : Res := ⟨2, msg.toUTF8⟩

def w8 (out : ByteArray) (x : Nat) : ByteArray := out.push x.toUInt8
def w32 (out : ByteArray) (x : Nat) : ByteArray := Fast.push32 out x.toUInt64
def w64 (out : ByteArray) (x : Nat) : ByteArray := Fast.push64 out x.toUInt64
def wBool (out : ByteArray) (x : Bool) : ByteArray := out.push (if x then 1 else 0)
def wBytes (out x : ByteArray) : ByteArray := Fast.push32 out x.size.toUInt64 ++ x
def wStr (out : ByteArray) (s : String) : ByteArray := wBytes out s.toUTF8

/-- `id(32) version(u64) ownerKind(u8) ownerAddr(32, zero if none) ownerVersion(u64) checkedHere(u8)
checkpoint(u64)`: where a fact came from. -/
def wObjHead (out : ByteArray) (o : Obj) : ByteArray :=
  let out := (out ++ o.id)
  let out := Fast.push64 out o.version
  let out := w8 out o.ownerKind
  let out := if o.ownerAddr.size == 32 then out ++ o.ownerAddr else Fast.pushZeros out 32
  let out := Fast.push64 out o.ownerVersion
  let out := wBool out o.checkedHere
  Fast.push64 out o.checkpoint

end Facts
