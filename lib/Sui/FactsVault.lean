import Sui.FactsObj
import Encoding.Hex
import Sui.FactsMath

/-!
# Facts about WalrusOS and Sui objects (ops 20–23, 25–27)

Every op reads objects in the `Obj` form of `Sui/FactsObj.lean` (verified bytes, or a proof
checked in this call) and decodes their Move contents with the one strict BCS reader
(`Facts.decodeFull`, proven strict in `Sui/FactsBcsProof.lean`). The layouts are below, one per
Move struct. What each op decides is in its comment; the byte encodings are in `docs/FACTS.md`.
-/

namespace Facts

-- ------------------------------------------------------------------ layouts

def s11 (a b c d e f g h i j k : Ty) : Ty := Ty.pair a (s10 b c d e f g h i j k)
def s12 (a b c d e f g h i j k l : Ty) : Ty := Ty.pair a (s11 b c d e f g h i j k l)
def s13 (a b c d e f g h i j k l m : Ty) : Ty := Ty.pair a (s12 b c d e f g h i j k l m)
def s14 (a b c d e f g h i j k l m n : Ty) : Ty := Ty.pair a (s13 b c d e f g h i j k l m n)
def s15 (a b c d e f g h i j k l m n o : Ty) : Ty := Ty.pair a (s14 b c d e f g h i j k l m n o)
def s1 (a : Ty) : Ty := Ty.pair a Ty.unit

def tyIdSize : Ty := s2 Ty.addr Ty.u64
/-- `walrusos::computer::Computer { id, serial, name, art_svg, vault }`. -/
def tyComputer : Ty := s5 Ty.addr Ty.u64 Ty.str Ty.str Ty.addr
/-- `walrusos::vault::Vault`. -/
def tyVault : Ty :=
  s15 Ty.addr Ty.addr Ty.u64 Ty.bytes Ty.addr tyIdSize tyIdSize (Ty.vec (s1 Ty.str)) tyIdSize
    Ty.bytes Ty.u64 Ty.bytes Ty.u64 Ty.u64 Ty.u64
/-- `walrusos::vault::Allowance`. -/
def tyAllowance : Ty := s4 Ty.u64 Ty.u64 Ty.u64 Ty.u64
/-- `walrus::storage_resource::Storage`. -/
def tyStorage : Ty := s4 Ty.addr Ty.u32 Ty.u32 Ty.u64
/-- `walrus::blob::Blob`. -/
def tyBlob : Ty := s8 Ty.addr Ty.u32 Ty.u256 Ty.u64 Ty.u8 (Ty.opt Ty.u32) tyStorage Ty.bool
/-- `walrus::shared_blob::SharedBlob { id, blob, funds: Balance<WAL> }`. -/
def tySharedBlob : Ty := s3 Ty.addr tyBlob Ty.u64

-- ------------------------------------------------------------------ type tags and field ids

def pushUleb (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then b.push n.toUInt8 else pushUleb (b.push (n % 128 + 128).toUInt8) (n / 128)

def addrBytes (hex64 : String) : ByteArray := Hex.decode hex64

/-- BCS `TypeTag::Struct(StructTag { address, module, name, type_params })`; `params` is the
concatenated BCS of `nparams` type tags. -/
def structTag (addr : ByteArray) (m n : String) (nparams : Nat) (params : ByteArray) : ByteArray :=
  let b := (ByteArray.empty.push 7) ++ addr
  let b := pushUleb b m.utf8ByteSize ++ m.toUTF8
  let b := pushUleb b n.utf8ByteSize ++ n.toUTF8
  pushUleb b nparams ++ params

def frameworkAddr : ByteArray := addrBytes "0000000000000000000000000000000000000000000000000000000000000002"
def stdAddr : ByteArray := addrBytes "0000000000000000000000000000000000000000000000000000000000000001"

/-- Sui `derive_dynamic_field_id(parent, key_type_tag, key_bcs)`. -/
def dfid (parent keyBcs typeTag : ByteArray) : ByteArray :=
  let pre := Fast.push64 ((ByteArray.empty.push 0xf0) ++ parent) keyBcs.size.toUInt64
  Blake2b.hash256 (pre ++ keyBcs ++ typeTag)

/-- A coin type `0x<64 hex>::<module>::<Name>` (no type arguments): `(address, module, name)`. -/
def splitCoinType (s : String) : Option (ByteArray × String × String) := Id.run do
  let b := s.toUTF8
  if b.size < 70 || b[0]! != 0x30 || b[1]! != 0x78 then return none
  for k in [2:66] do
    let c := b[k]!.toNat
    if !((c >= 0x30 && c <= 0x39) || (c >= 0x61 && c <= 0x66)) then return none
  if b[66]! != 0x3a || b[67]! != 0x3a then return none
  let mut j := 68
  while j < b.size && b[j]! != 0x3a do
    j := j + 1
  if j + 2 >= b.size || b[j + 1]! != 0x3a then return none
  for k in [68:b.size] do
    let c := b[k]!.toNat
    if !(c == 0x3a || (c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x5a) || (c >= 0x61 && c <= 0x7a) || c == 0x5f) then
      return none
  let m := String.fromUTF8! (b.extract 68 j)
  let n := String.fromUTF8! (b.extract (j + 2) b.size)
  if m.length == 0 || n.length == 0 then return none
  for k in [(j + 2):b.size] do
    if b[k]! == 0x3a then return none
  return some (addrBytes (String.fromUTF8! (b.extract 2 66)), m, n)

/-- `std::type_name::TypeName`'s string (addresses as 64 hex digits without `0x`) in Sui's type
rendering: `0x` before every address, `, ` between type arguments. -/
def typeNameToType (s : String) : String := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.empty
  let mut i := 0
  let mut atStart := true
  while i < b.size do
    let c := b[i]!
    if atStart && i + 66 <= b.size && b[i + 64]! == 0x3a && b[i + 65]! == 0x3a then
      out := (out.push 0x30).push 0x78
    atStart := false
    if c == 0x3c then
      out := out.push c
      atStart := true
    else if c == 0x2c then
      out := (out.push 0x2c).push 0x20
      atStart := true
      if i + 1 < b.size && b[i + 1]! == 0x20 then i := i + 1
    else out := out.push c
    i := i + 1
  return String.fromUTF8! out

/-- BCS `TypeTag` of `0x1::type_name::TypeName`. -/
def typeNameTag : ByteArray := structTag stdAddr "type_name" "TypeName" 0 ByteArray.empty

def typeNameTy : String := stdHex ++ "::type_name::TypeName"

-- ------------------------------------------------------------------ request helpers

def rdStr (b : ByteArray) (i : Nat) : Option (String × Nat) :=
  match readLen32 b i with
  | none => none
  | some (v, j) => if utf8Ok v then some (String.fromUTF8! v, j) else none

def rd32 (b : ByteArray) (i : Nat) : Option (ByteArray × Nat) :=
  if i + 32 ≤ b.size then some (b.extract i (i + 32), i + 32) else none

/-- `u32 n ++ n × Obj` from `i` to the end: the objects, or the reason they can't be read. -/
def rdObjs (b : ByteArray) (i : Nat) : Array Obj × String := Id.run do
  if i + 4 > b.size then return (#[], "truncated object list")
  let n := u32le b i
  let mut j := i + 4
  let mut out : Array Obj := #[]
  for _ in [0:n] do
    match readObj b j with
    | ObjR.ok o nxt =>
      out := out.push o
      j := nxt
    | ObjR.bad m => return (#[], m)
  if j != b.size then return (#[], "bytes after the object list")
  return (out, "")

/-- One object from `i` to the end. -/
def rdOneObj (b : ByteArray) (i : Nat) : Option Obj × String :=
  match readObj b i with
  | ObjR.ok o nxt => if nxt == b.size then (some o, "") else (none, "bytes after the object")
  | ObjR.bad m => (none, m)

def wAddrOrZero (out x : ByteArray) : ByteArray := if x.size == 32 then out ++ x else Fast.pushZeros out 32

def hasPrefix (s pre : String) : Bool :=
  let b := s.toUTF8
  let p := pre.toUTF8
  p.size ≤ b.size && Fast.sameAt b 0 p 0 p.size

def hasSuffix (s suf : String) : Bool :=
  let b := s.toUTF8
  let p := suf.toUTF8
  p.size ≤ b.size && Fast.sameAt b (b.size - p.size) p 0 p.size

/-- Bytes `[i, j)` of a string's UTF-8 (cut at ASCII boundaries only). -/
def cut (s : String) (i j : Nat) : String := String.fromUTF8! (s.toUTF8.extract i j)

def tyFieldNat (v : Ty) : Ty := s3 Ty.addr Ty.u64 v

-- ------------------------------------------------------------------ op 20: Computer

/-- `[32] walrusos package ++ Obj` → `head ++ vault(32) ++ serial(u64) ++ str name ++ str art_svg`.
Decides: the type is exactly `<pkg>::computer::Computer`, the contents are a `Computer` (strict),
its UID is its id. The owner (an address for an NFT in a wallet) is in the head. -/
def opComputer (inp : ByteArray) : Res :=
  match rd32 inp 0 with
  | none => badRes "truncated request"
  | some (pkg, i) =>
    match rdOneObj inp i with
    | (none, m) => refuseRes m
    | (some o, _) =>
      let want := tyName pkg "computer" "Computer"
      if o.isPackage || o.typeTag != want then refuseRes (hexAddr o.id ++ " is a " ++ o.typeTag ++ ", not " ++ want)
      else if !namesItself o then refuseRes (hexAddr o.id ++ ": contents name another object")
      else
        match decodeFull tyComputer o.contents with
        | none => refuseRes (hexAddr o.id ++ ": contents are not a Computer")
        | some v =>
          let out := wObjHead ByteArray.empty o
          let out := out ++ (field v 4).asBytes
          let out := w64 out (field v 1).asNat
          let out := wBytes out (field v 2).asBytes
          okRes (wBytes out (field v 3).asBytes)

-- ------------------------------------------------------------------ op 21: Vault

def wTypeNames (out : ByteArray) (v : V) : ByteArray := Id.run do
  let n := v.count
  let mut o := w32 out n
  for k in [0:n] do
    o := wBytes o (field (v.at k) 0).asBytes
  return o

/-- `[32] walrusos package ++ Obj` → `head ++ computer(32) ++ key_epoch(u64) ++
bytes sealed_master_key ++ session(32) ++ balances bag id(32) size(u64) ++ allowances table
id(32) size(u64) ++ u32 n × str allowance type names ++ objects bag id(32) size(u64) ++
bytes manifest_blob ++ manifest_seq(u64) ++ bytes machine_blob ++ machine_seq(u64) ++
quota_bytes(u64) ++ used_bytes(u64)`. Decides: exact type `<pkg>::vault::Vault`, shared, strict
contents, UID = id. -/
def opVault (inp : ByteArray) : Res :=
  match rd32 inp 0 with
  | none => badRes "truncated request"
  | some (pkg, i) =>
    match rdOneObj inp i with
    | (none, m) => refuseRes m
    | (some o, _) =>
      let want := tyName pkg "vault" "Vault"
      if o.isPackage || o.typeTag != want then refuseRes (hexAddr o.id ++ " is a " ++ o.typeTag ++ ", not " ++ want)
      else if o.ownerKind != 2 then refuseRes (hexAddr o.id ++ " is not shared")
      else if !namesItself o then refuseRes (hexAddr o.id ++ ": contents name another object")
      else
        match decodeFull tyVault o.contents with
        | none => refuseRes (hexAddr o.id ++ ": contents are not a Vault")
        | some v =>
          let out := wObjHead ByteArray.empty o
          let out := out ++ (field v 1).asBytes
          let out := w64 out (field v 2).asNat
          let out := wBytes out (field v 3).asBytes
          let out := out ++ (field v 4).asBytes
          let out := w64 (out ++ (field (field v 5) 0).asBytes) (field (field v 5) 1).asNat
          let out := w64 (out ++ (field (field v 6) 0).asBytes) (field (field v 6) 1).asNat
          let out := wTypeNames out (field v 7)
          let out := w64 (out ++ (field (field v 8) 0).asBytes) (field (field v 8) 1).asNat
          let out := wBytes out (field v 9).asBytes
          let out := w64 out (field v 10).asNat
          let out := wBytes out (field v 11).asBytes
          let out := w64 out (field v 12).asNat
          let out := w64 out (field v 13).asNat
          okRes (w64 out (field v 14).asNat)

-- ------------------------------------------------------------------ op 22: vault bag/table fields

/-- A `Field<TypeName, V>` object under `parent`, named by the `TypeName` in it. -/
def typeNameField (o : Obj) (parent : ByteArray) (valueTy : String) (valueLayout : Ty) : Option V × String :=
  match checkFieldObj o parent (fieldTy typeNameTy valueTy) with
  | some m => (none, "field " ++ hexAddr o.id ++ " " ++ m)
  | none =>
    match decodeFull (s3 Ty.addr (s1 Ty.str) valueLayout) o.contents with
    | none => (none, "field " ++ hexAddr o.id ++ ": contents are not a Field<TypeName, …>")
    | some v =>
      let nameBcs := pushUleb ByteArray.empty (field (field v 1) 0).asBytes.size ++ (field (field v 1) 0).asBytes
      if !sameBytes (field v 0).asBytes o.id || !sameBytes o.id (dfid parent nameBcs typeNameTag) then
        (none, "field " ++ hexAddr o.id ++ " is not the field its name derives")
      else (some v, "")

/-- `allowance.available`: what a session could draw at `now` (a window that has rolled gives the
whole cap). -/
def available (per window start drawn now : Nat) : Nat :=
  if now ≥ start && now - start ≥ window then per else if per > drawn then per - drawn else 0

/-- What has been drawn in the window that holds `now` (0 once the window has rolled). -/
def drawnNow (window start drawn now : Nat) : Nat :=
  if now ≥ start && now - start ≥ window then 0 else drawn

/-- The cap per day, `⌊per × 86 400 000 / window_ms⌋` (0 for a zero window; `u64` max past it). -/
def perDay (per window : Nat) : Nat :=
  if window = 0 then 0
  else
    match U64.mulDiv per 86400000 window with
    | some v => v
    | none => U64.MAX

/-- BCS `TypeTag` of `0x2::dynamic_object_field::Wrapper<K>` for `K` a struct tag's BCS. -/
def wrapperTag (k : ByteArray) : ByteArray := structTag frameworkAddr "dynamic_object_field" "Wrapper" 1 k

def objectIdTag : ByteArray := structTag frameworkAddr "object" "ID" 0 ByteArray.empty

/-- `Field<Wrapper<K>, ID>`, a dynamic object field's own object. -/
def wrapField (k : String) : String :=
  fieldTy (frameworkHex ++ "::dynamic_object_field::Wrapper<" ++ k ++ ">") (frameworkHex ++ "::object::ID")

/-- Op 22. `u8 kind ++ [32] parent ++ [32] walrusos package ++ u64 now_ms ++ str blob type ++ objects`.

* kind 0, balances (`Bag`: `TypeName → Balance<T>`): every object a `Field<TypeName,
  Balance<T>>` under `parent`, named by its `TypeName`, `T` the type that name renders; out
  `u32 n ++ n × (head ++ str type_name ++ str coin type ++ u64 amount)`.
* kind 1, allowances (`Table<TypeName, Allowance>`): out `u32 n ++ n × (head ++ str type_name ++
  str coin type ++ per_window ++ window_ms ++ window_start_ms ++ drawn ++ available ++ drawn_now ++
  per_day)` (u64s; `drawnNow`, `perDay`).
* kind 2, custody (`ObjectBag`): the field objects `Field<Wrapper<K>, ID>` under `parent`
  (`K` = `0x2::object::ID`: deposited by the session; `<pkg>::vault::OwnerKey`: by the owner) and
  their child objects (owned by the field, its id the field's value); children of the given
  Walrus blob type are decoded as `Blob`; out `u32 n ++ n × (object id(32) ++ blob_id(32, u256
  LE) ++ size(u64) ++ end_epoch(u32) ++ storage_size(u64) ++ u8 certified ++ certified_epoch(u32)
  ++ u8 deletable ++ u8 session_key)`. A child not among the inputs: status 4 with its id. -/
def opVaultFields (inp : ByteArray) : Res :=
  if inp.size < 73 then badRes "truncated request"
  else
    let kind := inp[0]!.toNat
    let parent := inp.extract 1 33
    let pkg := inp.extract 33 65
    let now := u64le inp 65
    match rdStr inp 73 with
    | none => badRes "bad blob type"
    | some (blobTy, i) =>
      let ro := rdObjs inp i
      if ro.2 != "" then refuseRes ro.2
      else
        let objs := ro.1
        if kind == 0 || kind == 1 then Id.run do
          let mut out := ByteArray.empty
          let mut n := 0
          for o in objs do
            -- the value type, from the field's own type string: `Field<TypeName, X>`
            let pre := frameworkHex ++ "::dynamic_field::Field<" ++ typeNameTy ++ ", "
            if !(hasPrefix o.typeTag pre) || !(hasSuffix o.typeTag ">") || o.typeTag.utf8ByteSize < pre.utf8ByteSize + 1 then
              return refuseRes ("field " ++ hexAddr o.id ++ " has type " ++ o.typeTag)
            let inner := cut o.typeTag pre.utf8ByteSize (o.typeTag.utf8ByteSize - 1)
            if kind == 0 then
              match typeNameField o parent inner (Ty.u64) with
              | (none, m) => return refuseRes m
              | (some v, _) =>
                let tn := String.fromUTF8! (field (field v 1) 0).asBytes
                let coin := typeNameToType tn
                if inner != frameworkHex ++ "::balance::Balance<" ++ coin ++ ">" then
                  return refuseRes ("field " ++ hexAddr o.id ++ " holds " ++ inner ++ " under the name " ++ tn)
                out := wObjHead out o
                out := wStr out tn
                out := wStr out coin
                out := w64 out (field v 2).asNat
                n := n + 1
            else
              if inner != tyName pkg "vault" "Allowance" then
                return refuseRes ("field " ++ hexAddr o.id ++ " holds " ++ inner ++ ", not an Allowance")
              match typeNameField o parent inner tyAllowance with
              | (none, m) => return refuseRes m
              | (some v, _) =>
                let tn := String.fromUTF8! (field (field v 1) 0).asBytes
                let a := field v 2
                let per := (field a 0).asNat
                let win := (field a 1).asNat
                let st := (field a 2).asNat
                let dr := (field a 3).asNat
                out := wObjHead out o
                out := wStr out tn
                out := wStr out (typeNameToType tn)
                out := w64 (w64 (w64 (w64 out per) win) st) dr
                out := w64 out (available per win st dr now)
                out := w64 out (drawnNow win st dr now)
                out := w64 out (perDay per win)
                n := n + 1
          return okRes (w32 ByteArray.empty n ++ out)
        else if kind == 2 then Id.run do
          let sessKey := frameworkHex ++ "::object::ID"
          let ownerKey := tyName pkg "vault" "OwnerKey"
          let ownerKeyTag := structTag pkg "vault" "OwnerKey" 0 ByteArray.empty
          let mut out := ByteArray.empty
          let mut n := 0
          let mut need : Array ByteArray := #[]
          for o in objs do
            if o.ownerKind == 1 && sameBytes o.ownerAddr parent then
              let isSess := o.typeTag == wrapField sessKey
              let isOwner := o.typeTag == wrapField ownerKey
              if !isSess && !isOwner then
                return refuseRes ("custody field " ++ hexAddr o.id ++ " has type " ++ o.typeTag)
              match decodeFull (s3 Ty.addr Ty.addr Ty.addr) o.contents with
              | none => return refuseRes ("custody field " ++ hexAddr o.id ++ " is not a Field<Wrapper<K>, ID>")
              | some fv =>
                let key := (field fv 1).asBytes
                let tag := wrapperTag (if isSess then objectIdTag else ownerKeyTag)
                if !sameBytes (field fv 0).asBytes o.id || !sameBytes o.id (dfid parent key tag) then
                  return refuseRes ("custody field " ++ hexAddr o.id ++ " is not the field its key derives")
                let childId := (field fv 2).asBytes
                -- the child: owned by the field, its id the field's value
                let mut found := false
                for ch in objs do
                  if sameBytes ch.id childId then
                    found := true
                    if ch.ownerKind != 1 || !sameBytes ch.ownerAddr o.id then
                      return refuseRes ("object " ++ hexAddr ch.id ++ " is not held by its custody field")
                    if ch.typeTag == blobTy && !ch.isPackage then
                      if !namesItself ch then return refuseRes ("blob " ++ hexAddr ch.id ++ ": contents name another object")
                      match decodeFull tyBlob ch.contents with
                      | none => return refuseRes ("blob " ++ hexAddr ch.id ++ " is not a Blob")
                      | some b =>
                        let st := field b 6
                        let cert := field b 5
                        out := out ++ ch.id
                        out := out ++ (field b 2).asBytes
                        out := w64 out (field b 3).asNat
                        out := w32 out (field st 2).asNat
                        out := w64 out (field st 3).asNat
                        match cert with
                        | V.just e => out := w32 (w8 out 1) e.asNat
                        | _ => out := w32 (w8 out 0) 0
                        out := wBool out (field b 7).asBool
                        out := wBool out isSess
                        n := n + 1
                if !found then need := need.push childId
          if need.size > 0 then
            let mut o := w32 ByteArray.empty need.size
            for x in need do
              o := o ++ x
            return ⟨4, o⟩
          return okRes (w32 ByteArray.empty n ++ out)
        else badRes "unknown kind"

-- ------------------------------------------------------------------ op 23: coins

/-- `str coin type ++ [32] owner ++ objects` → `u32 n ++ n × (id(32) ++ version(u64) ++
balance(u64)) ++ total(u64)`. Decides: each object is exactly `0x2::coin::Coin<T>`, owned by the
address (or consensus-owned by it), its UID is its id, the balance is its `Balance.value`; the
total is their sum (refused above `u64`). -/
def opCoins (inp : ByteArray) : Res :=
  match rdStr inp 0 with
  | none => badRes "bad coin type"
  | some (coin, i) =>
    match rd32 inp i with
    | none => badRes "truncated owner"
    | some (owner, j) =>
      let ro := rdObjs inp j
      if ro.2 != "" then refuseRes ro.2
      else Id.run do
        let want := frameworkHex ++ "::coin::Coin<" ++ coin ++ ">"
        let mut out := w32 ByteArray.empty ro.1.size
        let mut total := 0
        for o in ro.1 do
          if o.isPackage || o.typeTag != want then return refuseRes ("coin " ++ hexAddr o.id ++ " is not a " ++ want)
          if !((o.ownerKind == 0 || o.ownerKind == 4) && sameBytes o.ownerAddr owner) then
            return refuseRes ("coin " ++ hexAddr o.id ++ " is not owned by " ++ hexAddr owner)
          if !namesItself o then return refuseRes ("coin " ++ hexAddr o.id ++ ": contents name another object")
          match decodeFull (s2 Ty.addr Ty.u64) o.contents with
          | none => return refuseRes ("coin " ++ hexAddr o.id ++ " is not a Coin")
          | some v =>
            let bal := (field v 1).asNat
            if total > 18446744073709551615 - bal then return refuseRes "coins add up past u64"
            total := total + bal
            out := w64 (Fast.push64 (out ++ o.id) o.version) bal
        return okRes (w64 out total)

-- ------------------------------------------------------------------ op 25: address balance

def accumulatorRoot : ByteArray := addrBytes "0000000000000000000000000000000000000000000000000000000000000acc"

/-- `str coin type ++ [32] owner ++ u8 present ++ (Obj)` → `u128 balance (16 bytes LE)`. The
balance in `Field<accumulator::Key<Balance<T>>, accumulator::U128>` at the id derived from
`(0xacc, Key<Balance<T>>, owner)`. Decides: the object is that id, of exactly that type, its key
is the owner, its contents are 80 bytes (strict). `present = 0` (the caller found no such object;
absence can't be proven): 0. -/
def opAddressBalance (inp : ByteArray) : Res :=
  match rdStr inp 0 with
  | none => badRes "bad coin type"
  | some (coin, i) =>
    match splitCoinType coin with
    | none => badRes "coin type is not 0x<64 hex>::module::Name"
    | some (caddr, cm, cn) =>
      match rd32 inp i with
      | none => badRes "truncated owner"
      | some (owner, j) =>
        if j ≥ inp.size then badRes "truncated request"
        else if inp[j]! == 0 then
          if j + 1 == inp.size then okRes (Fast.pushZeros ByteArray.empty 16) else badRes "bytes after the request"
        else
          match rdOneObj inp (j + 1) with
          | (none, m) => refuseRes m
          | (some o, _) =>
            let coinTag := structTag caddr cm cn 0 ByteArray.empty
            let balTag := structTag frameworkAddr "balance" "Balance" 1 coinTag
            let keyTag := structTag frameworkAddr "accumulator" "Key" 1 balTag
            let want := fieldTy (frameworkHex ++ "::accumulator::Key<" ++ frameworkHex ++ "::balance::Balance<" ++ coin ++ ">>")
              (frameworkHex ++ "::accumulator::U128")
            let id := dfid accumulatorRoot owner keyTag
            if !sameBytes o.id id then refuseRes "the accumulator object isn't the one for this owner and coin"
            else if o.isPackage || o.typeTag != want then refuseRes ("the accumulator object has type " ++ o.typeTag)
            else
              match decodeFull (s3 Ty.addr Ty.addr Ty.u128) o.contents with
              | none => refuseRes "the accumulator object is not a Field<Key, U128>"
              | some v =>
                if !sameBytes (field v 0).asBytes id || !sameBytes (field v 1).asBytes owner then
                  refuseRes "the accumulator object isn't the one for this owner and coin"
                else okRes (field v 2).asBytes

-- ------------------------------------------------------------------ op 26: SharedBlob

/-- `[32] staking object id ++ Obj staking ++ u32 n ++ n × Obj` → `walrus package(32) ++ u32 n ++
n × (head ++ bytes blob_bcs ++ funds(u64))`. Decides: the Walrus package is the one that defines
the verified Staking object (`<pkg>::staking::Staking`, the object the id names); each object is
exactly `<pkg>::shared_blob::SharedBlob`, shared, a strict `SharedBlob { id, blob: Blob, funds }`
whose UID is its id; the Blob's bytes (for leanwalrus `check_blob_object`) and the WAL funds. -/
def opSharedBlobs (inp : ByteArray) : Res :=
  match rd32 inp 0 with
  | none => badRes "truncated request"
  | some (stakingId, i) =>
    match readObj inp i with
    | ObjR.bad m => refuseRes ("Walrus staking object: " ++ m)
    | ObjR.ok st j =>
      let tt := st.typeTag
      let sfx := "::staking::Staking"
      if !sameBytes st.id stakingId || st.isPackage || !(hasSuffix tt sfx) || tt.utf8ByteSize != 66 + sfx.utf8ByteSize then
        refuseRes ("Walrus staking object has type " ++ tt)
      else
        let pkgHex := cut tt 0 66
        let pkg := addrBytes (cut tt 2 66)
        if hexAddr pkg != pkgHex then refuseRes ("Walrus staking object has type " ++ tt)
        else
          let ro := rdObjs inp j
          if ro.2 != "" then refuseRes ro.2
          else Id.run do
            let want := tyName pkg "shared_blob" "SharedBlob"
            let mut out := w32 (ByteArray.empty ++ pkg) ro.1.size
            for o in ro.1 do
              let what := "SharedBlob " ++ hexAddr o.id
              if o.isPackage || o.typeTag != want then return refuseRes (what ++ " has type " ++ o.typeTag)
              if o.ownerKind != 2 then return refuseRes (what ++ " is not a shared object")
              if !namesItself o then return refuseRes (what ++ ": its UID is not its object id")
              match decodeFull tySharedBlob o.contents with
              | none => return refuseRes (what ++ ": contents are not a SharedBlob")
              | some v =>
                out := wObjHead out o
                out := wBytes out (o.contents.extract 32 (o.contents.size - 8))
                out := w64 out (field v 2).asNat
            return okRes out

-- ------------------------------------------------------------------ op 27: Sui system state

def tyBag : Ty := tyIdSize
def tyBalance : Ty := s1 Ty.u64
def tyValidatorMetadata : Ty :=
  Ty.pair Ty.addr (Ty.pair Ty.bytes (Ty.pair Ty.bytes (Ty.pair Ty.bytes (Ty.pair Ty.bytes
  (Ty.pair Ty.str (Ty.pair Ty.str (Ty.pair Ty.str (Ty.pair Ty.str (Ty.pair Ty.str (Ty.pair Ty.str
  (Ty.pair Ty.str (Ty.pair Ty.str
  (Ty.pair (Ty.opt Ty.bytes) (Ty.pair (Ty.opt Ty.bytes) (Ty.pair (Ty.opt Ty.bytes) (Ty.pair (Ty.opt Ty.bytes)
  (Ty.pair (Ty.opt Ty.str) (Ty.pair (Ty.opt Ty.str) (Ty.pair (Ty.opt Ty.str) (Ty.pair (Ty.opt Ty.str)
  (Ty.pair tyBag Ty.unit)))))))))))))))))))))
def tyStakingPool : Ty :=
  s11 Ty.addr (Ty.opt Ty.u64) (Ty.opt Ty.u64) Ty.u64 tyBalance Ty.u64 tyIdSize Ty.u64 Ty.u64 Ty.u64 tyBag
def tyValidator : Ty :=
  s10 tyValidatorMetadata Ty.u64 Ty.addr Ty.u64 tyStakingPool Ty.u64 Ty.u64 Ty.u64 Ty.u64 tyBag
def tyValidatorSet : Ty :=
  s9 Ty.u64 (Ty.vec tyValidator) (s1 tyIdSize) (Ty.vec Ty.u64) tyIdSize tyIdSize tyIdSize
    (s1 (Ty.vec (s2 Ty.addr Ty.u64))) tyBag
/-- `0x3::sui_system_state_inner::SuiSystemStateInnerV2`. -/
def tySystemStateV2 : Ty :=
  s15 Ty.u64 Ty.u64 Ty.u64 tyValidatorSet (s2 tyBalance tyBalance)
    (s9 Ty.u64 Ty.u64 Ty.u64 Ty.u64 Ty.u64 Ty.u64 Ty.u64 Ty.u64 tyBag)
    Ty.u64 (s1 (Ty.vec (s2 Ty.addr (s1 (Ty.vec Ty.addr)))))
    (s6 tyBalance Ty.u64 Ty.u64 Ty.u64 Ty.u16 tyBag)
    Ty.bool tyBalance tyBalance Ty.u64 Ty.u64 (Ty.pair Ty.u64 (Ty.pair tyBag Ty.unit))

def balOf (x : V) : Nat := (field x 0).asNat

def systemStateId : ByteArray := addrBytes "0000000000000000000000000000000000000000000000000000000000000005"

/-- `Obj 0x5 ++ Obj inner field` → the system state facts (u64s unless noted):
`epoch, protocol_version, system_state_version, reference_gas_price, epoch_start_timestamp_ms,
u8 safe_mode, safe_mode_storage_rewards, safe_mode_computation_rewards, safe_mode_storage_rebates,
safe_mode_non_refundable_storage_fee, epoch_duration_ms, stake_subsidy_start_epoch,
max_validator_count, min_validator_joining_stake, validator_low_stake_threshold,
validator_low_stake_grace_period, total_object_storage_rebates, non_refundable_balance,
stake_subsidy balance, distribution_counter, current_distribution_amount,
stake_subsidy_period_length, u16 stake_subsidy_decrease_rate, u32 active validators,
inner field version`. Decides: 0x5 is `0x3::sui_system::SuiSystemState { id, version = 2 }`, the
field is the one `(0x5, version)` derives, of type `Field<u64, SuiSystemStateInnerV2>`, its value
consumed exactly, and its `system_state_version` agrees with the wrapper. -/
def opSystemState (inp : ByteArray) : Res :=
  match readObj inp 0 with
  | ObjR.bad m => refuseRes ("0x5: " ++ m)
  | ObjR.ok w j =>
    if !sameBytes w.id systemStateId || w.typeTag != systemHex ++ "::sui_system::SuiSystemState" then
      refuseRes ("0x5 has type " ++ w.typeTag)
    else
      match decodeFull (s2 Ty.addr Ty.u64) w.contents with
      | none => refuseRes "0x5 is not a SuiSystemState"
      | some wv =>
        let ver := (field wv 1).asNat
        if ver != 2 then refuseRes ("system state version " ++ toString ver ++ " is not the V2 layout this decoder knows")
        else
          match rdOneObj inp j with
          | (none, m) => refuseRes m
          | (some f, _) =>
            let fid := dfidU64 systemStateId ver
            let want := fieldTy "u64" (systemHex ++ "::sui_system_state_inner::SuiSystemStateInnerV2")
            if !sameBytes f.id fid then refuseRes "the system state field isn't the one 0x5 names"
            else
              match checkFieldObj f systemStateId want with
              | some m => refuseRes ("system state field " ++ m)
              | none =>
                match decodeFull (tyFieldNat tySystemStateV2) f.contents with
                | none => refuseRes "system state layout mismatch"
                | some fv =>
                  let s := field fv 2
                  if (field s 2).asNat != ver then refuseRes "system state version disagrees with its wrapper"
                  else
                    let p := field s 5
                    let sf := field s 4
                    let ss := field s 8
                    let out := w64 ByteArray.empty (field s 0).asNat
                    let out := w64 out (field s 1).asNat
                    let out := w64 out (field s 2).asNat
                    let out := w64 out (field s 6).asNat
                    let out := w64 out (field (field s 14) 0).asNat
                    let out := wBool out (field s 9).asBool
                    let out := w64 out (balOf (field s 10))
                    let out := w64 out (balOf (field s 11))
                    let out := w64 out (field s 12).asNat
                    let out := w64 out (field s 13).asNat
                    let out := w64 out (field p 0).asNat
                    let out := w64 out (field p 1).asNat
                    let out := w64 out (field p 3).asNat
                    let out := w64 out (field p 4).asNat
                    let out := w64 out (field p 5).asNat
                    let out := w64 out (field p 7).asNat
                    let out := w64 out (balOf (field sf 0))
                    let out := w64 out (balOf (field sf 1))
                    let out := w64 out (balOf (field ss 0))
                    let out := w64 out (field ss 1).asNat
                    let out := w64 out (field ss 2).asNat
                    let out := w64 out (field ss 3).asNat
                    let out := Fast.push16 out (field ss 4).asNat.toUInt64
                    let out := w32 out (field (field s 3) 1).count
                    okRes (w64 out f.version.toNat)

end Facts

namespace Facts

def runVault (op : Nat) (inp : ByteArray) : Res :=
  if op = 20 then opComputer inp
  else if op = 21 then opVault inp
  else if op = 22 then opVaultFields inp
  else if op = 23 then opCoins inp
  else if op = 25 then opAddressBalance inp
  else if op = 26 then opSharedBlobs inp
  else if op = 27 then opSystemState inp
  else badRes "unknown facts op"

end Facts
