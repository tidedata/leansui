import Fast
import Encoding.Bcs
import Encoding.Hex
import Encoding.Base58
import Encoding.Base64
import Encoding.Protobuf
import Encoding.Json
import Encoding.JwtJson
import Sui.Types
import Sui.Checkpoint
import Sui.Digest
import Sui.ExecGas

/-!
# Sui RPC Wire Codecs: `sui.rpc.v2` Protobuf + JSON-RPC Span Parser + BCS Views

Authoritative wire-compatible encoders and decoders for:
- `sui.rpc.v2` Protobuf messages matching `sui-node 1.83.1` / `zui/src/serve/` field numbers:
  `GetServiceInfoResponse`, `Checkpoint`, `CheckpointSummary`, `CheckpointContents`,
  `Object`, `Owner`, `ExecutedTransaction`, `Transaction`, `TransactionEffects`,
  `TransactionEvents`, `Balance`, `BalanceChange`, `Epoch`, `CoinMetadata`, `CoinTreasury`,
  `SimulateTransactionResponse`, `SubscribeCheckpointsResponse`, `google.rpc.Status`.
- `google.protobuf.FieldMask` path matching and sub-mask projection.
- Whitespace-tolerant, escape-decoding JSON-RPC span reader built over `JwtJson`.
- Canonical and short Sui type-tag formatting and normalization (`0x2::sui::SUI` <-> `0x000...002::sui::SUI`).
- Full BCS `TransactionEffects` (V1 & V2), `TransactionEvents`, and coin balance-change derivation.
-/

namespace Sui.RpcProto

open Bcs

-- ============================================================================
-- Protobuf Wire Encoder
-- ============================================================================

def pushVarint (b : ByteArray) (v0 : UInt64) : ByteArray := Id.run do
  let mut out := b
  let mut v := v0
  while true do
    let byte := (v &&& 0x7f).toUInt8
    v := v >>> 7
    if v == 0 then
      out := out.push byte
      break
    else
      out := out.push (byte ||| 0x80)
  return out

def pbVarint (fieldNo : Nat) (val : UInt64) : ByteArray :=
  let k := (fieldNo.toUInt64 <<< 3) ||| 0
  pushVarint (pushVarint (ByteArray.emptyWithCapacity 12) k) val

def pbBool (fieldNo : Nat) (val : Bool) : ByteArray :=
  pbVarint fieldNo (if val then 1 else 0)

def pbBytes (fieldNo : Nat) (val : ByteArray) : ByteArray :=
  let k := (fieldNo.toUInt64 <<< 3) ||| 2
  let head := pushVarint (pushVarint (ByteArray.emptyWithCapacity (12 + val.size)) k) val.size.toUInt64
  head ++ val

def pbString (fieldNo : Nat) (s : String) : ByteArray :=
  pbBytes fieldNo s.toUTF8

def pbMsg (fieldNo : Nat) (body : ByteArray) : ByteArray :=
  pbBytes fieldNo body

/-- `sui.rpc.v2.Bcs { string name = 1; bytes value = 2; }`. -/
def pbBcs (fieldNo : Nat) (name : String) (raw : ByteArray) : ByteArray :=
  pbMsg fieldNo (pbString 1 name ++ pbBytes 2 raw)

/-- `google.protobuf.Timestamp` from milliseconds (proto3: zero scalars omitted). -/
def pbTimestamp (fieldNo : Nat) (ms : UInt64) : ByteArray :=
  let secs := ms / 1000
  let nanos := (ms % 1000) * 1000000
  let body :=
    (if secs != 0 then pbVarint 1 secs else ByteArray.empty) ++
    (if nanos != 0 then pbVarint 2 nanos else ByteArray.empty)
  pbMsg fieldNo body

/-- `sui.rpc.v2.GasCostSummary`. -/
def pbGasCostSummary (fieldNo : Nat) (comp stor reb nonref : UInt64) : ByteArray :=
  pbMsg fieldNo (pbVarint 1 comp ++ pbVarint 2 stor ++ pbVarint 3 reb ++ pbVarint 4 nonref)

/-- `google.rpc.Status { int32 code = 1; string message = 2; }`. -/
def pbRpcStatus (fieldNo : Nat) (code : Nat) (msg : String) : ByteArray :=
  pbMsg fieldNo (pbVarint 1 code.toUInt64 ++ (if msg != "" then pbString 2 msg else ByteArray.empty))

/-- `google.protobuf.FieldMask { repeated string paths = 1; }`. -/
def pbFieldMask (paths : Array String) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 64
  for i in [0:paths.size] do
    out := out ++ pbString 1 paths[i]!
  return out

-- ============================================================================
-- FieldMask
-- ============================================================================

structure Mask where
  paths : Array String
  deriving Inhabited

private def splitCommas (s : String) : Array String := Id.run do
  let raw := s.toUTF8
  let mut out : Array String := #[]
  let mut start := 0
  for i in [0:raw.size] do
    if raw[i]! == 44 then
      let seg := raw.extract start i
      let mut a := 0
      let mut b := seg.size
      while a < b && (seg[a]! == 32 || seg[a]! == 9) do a := a + 1
      while b > a && (seg[b - 1]! == 32 || seg[b - 1]! == 9) do b := b - 1
      if b > a then out := out.push (String.fromUTF8! (seg.extract a b))
      start := i + 1
  if start <= raw.size then
    let seg := raw.extract start raw.size
    let mut a := 0
    let mut b := seg.size
    while a < b && (seg[a]! == 32 || seg[a]! == 9) do a := a + 1
    while b > a && (seg[b - 1]! == 32 || seg[b - 1]! == 9) do b := b - 1
    if b > a then out := out.push (String.fromUTF8! (seg.extract a b))
  return out

/-- Parses a `google.protobuf.FieldMask` message (`repeated string paths = 1`) into normalized paths. -/
def decodeFieldMask (b : ByteArray) (off len : Nat) : Array String := Id.run do
  let mut r := Protobuf.Reader.over b off len
  let mut out : Array String := #[]
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        let s := String.fromUTF8! (b.extract x.off (x.off + x.len))
        let parts := splitCommas s
        for i in [0:parts.size] do
          out := out.push parts[i]!
  return out

/-- Appends decoded paths from a `FieldMask` message into `dst`. -/
def appendFieldMask (dst : Array String) (b : ByteArray) (off len : Nat) : Array String := Id.run do
  let more := decodeFieldMask b off len
  let mut out := dst
  for i in [0:more.size] do
    out := out.push more[i]!
  return out

def Mask.ofOrDefault (paths : Array String) (defPaths : Array String) : Mask :=
  if paths.size == 0 then ⟨defPaths⟩ else ⟨paths⟩

def Mask.all : Mask := ⟨#["*"]⟩

private def hasPrefixDot (s pfx : String) : Bool :=
  let a := s.toUTF8
  let b := pfx.toUTF8
  a.size > b.size && Fast.sameAt a 0 b 0 b.size && a[b.size]! == 46

def Mask.wants (m : Mask) (field : String) : Bool := Id.run do
  for i in [0:m.paths.size] do
    let p := m.paths[i]!
    if p == "*" || p == field || hasPrefixDot p field then
      return true
  return false

def Mask.sub (m : Mask) (field : String) : Mask := Id.run do
  let mut out : Array String := #[]
  let flen := field.utf8ByteSize
  for i in [0:m.paths.size] do
    let p := m.paths[i]!
    if p == "*" || p == field then
      return ⟨#["*"]⟩
    if hasPrefixDot p field then
      let pb := p.toUTF8
      out := out.push (String.fromUTF8! (pb.extract (flen + 1) pb.size))
  return ⟨out⟩

def Mask.isEmpty (m : Mask) : Bool := m.paths.size == 0

-- ============================================================================
-- Address, Digest, and TypeTag Formatting & Normalization
-- ============================================================================

def formatAddr (a : ByteArray) : String :=
  "0x" ++ Hex.encode a

/-- Short Sui address format (`0x2`, `0x6`, etc.) used in Sui JSON-RPC coin types. -/
def formatAddrShort (a : ByteArray) : String := Id.run do
  let h := (Hex.encode a).toUTF8
  let mut i := 0
  while i + 1 < h.size && h[i]! == 48 do
    i := i + 1
  return "0x" ++ String.fromUTF8! (h.extract i h.size)

private def isHexByte (c : UInt8) : Bool :=
  (c >= 48 && c <= 57) || (c >= 97 && c <= 102) || (c >= 65 && c <= 70)

/-- Parses a Sui address / ObjectID (`[0x]<1..64 hex chars>`, left-padded with zeros to 32 bytes). -/
def parseAddress (text : String) : Option ByteArray := Id.run do
  let raw := text.toUTF8
  let mut off := 0
  if raw.size >= 2 && raw[0]! == 48 && (raw[1]! == 120 || raw[1]! == 88) then
    off := 2
  let hlen := raw.size - off
  if hlen == 0 || hlen > 64 then return none
  for i in [off:raw.size] do
    if !isHexByte raw[i]! then return none
  let pad := 64 - hlen
  let mut hex64 := ByteArray.emptyWithCapacity 64
  for _ in [0:pad] do hex64 := hex64.push 48
  for i in [off:raw.size] do hex64 := hex64.push raw[i]!
  let dec := Hex.decode (String.fromUTF8! hex64)
  if dec.size != 32 then return none
  return some dec

/-- Parses a Base58-encoded 32-byte Sui digest. -/
def parseDigest32 (text : String) : Option ByteArray :=
  if text == "" then none
  else
    let b := Base58.decode text
    if b.size == 32 then some b else none

/-- Formats a BCS `TypeTag` (or bare `StructTag` when `asStruct = true`) starting at `pos`
into `(typeString, nextPos)`. -/
partial def formatTypeTagAux (b : ByteArray) (pos : Nat) (canonical : Bool) (asStruct : Bool) : String × Nat := Id.run do
  if !asStruct then
    if pos >= b.size then return ("", pos)
    let tag := b[pos]!
    let p := pos + 1
    if tag == 0 then return ("bool", p)
    else if tag == 1 then return ("u8", p)
    else if tag == 2 then return ("u64", p)
    else if tag == 3 then return ("u128", p)
    else if tag == 4 then return ("address", p)
    else if tag == 5 then return ("signer", p)
    else if tag == 6 then
      let (inner, p2) := formatTypeTagAux b p canonical false
      return ("vector<" ++ inner ++ ">", p2)
    else if tag == 7 then
      return formatTypeTagAux b p canonical true
    else if tag == 8 then return ("u16", p)
    else if tag == 9 then return ("u32", p)
    else if tag == 10 then return ("u256", p)
    else return ("", p)
  else
    if pos + 32 > b.size then return ("", pos)
    let addr := b.extract pos (pos + 32)
    let mut c := Bcs.start (pos + 32)
    let mLen := Bcs.length b c
    c := mLen.cur
    if c.err != 0 || c.pos + mLen.val > b.size then return ("", pos)
    let modName := String.fromUTF8! (b.extract c.pos (c.pos + mLen.val))
    c := Bcs.take b c mLen.val
    let nLen := Bcs.length b c
    c := nLen.cur
    if c.err != 0 || c.pos + nLen.val > b.size then return ("", pos)
    let name := String.fromUTF8! (b.extract c.pos (c.pos + nLen.val))
    c := Bcs.take b c nLen.val
    let aLen := Bcs.length b c
    c := aLen.cur
    if c.err != 0 then return ("", pos)
    let addrStr := if canonical then formatAddr addr else formatAddrShort addr
    let mut out := addrStr ++ "::" ++ modName ++ "::" ++ name
    if aLen.val > 0 then
      out := out ++ "<"
      let mut p := c.pos
      for i in [0:aLen.val] do
        if i > 0 then out := out ++ ","
        let (ts, pNext) := formatTypeTagAux b p canonical false
        out := out ++ ts
        p := pNext
      out := out ++ ">"
      return (out, p)
    return (out, c.pos)

def formatTypeTagAt (b : ByteArray) (pos : Nat) (canonical : Bool) : String × Nat :=
  formatTypeTagAux b pos canonical false

def formatStructTagAt (b : ByteArray) (pos : Nat) (canonical : Bool) : String × Nat :=
  formatTypeTagAux b pos canonical true

def formatTypeTagBcs (b : ByteArray) (canonical : Bool) : String :=
  (formatTypeTagAt b 0 canonical).1

def formatObjectType (v : Sui.Exec.ObjectView) (canonical : Bool) : String :=
  if v.isPackage then "package"
  else formatTypeTagBcs v.typeTagBcs canonical

/-- Normalizes a user-supplied Move type string (`0x2::sui::SUI`, `0x2::coin::Coin<0x2::sui::SUI>`)
so every address segment is in canonical 64-hex (`canonical=true`) or short (`canonical=false`) form. -/
def normalizeTypeString (s : String) (canonical : Bool) : String := Id.run do
  let raw := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (raw.size + 64)
  let mut i := 0
  while i < raw.size do
    let c := raw[i]!
    if c == 32 || c == 9 || c == 10 || c == 13 then
      i := i + 1
    else if c == 48 && i + 1 < raw.size && (raw[i + 1]! == 120 || raw[i + 1]! == 88) then
      let mut j := i + 2
      while j < raw.size && isHexByte raw[j]! do
        j := j + 1
      let tok := String.fromUTF8! (raw.extract i j)
      match parseAddress tok with
      | some addr =>
        let formatted := if canonical then formatAddr addr else formatAddrShort addr
        out := out ++ formatted.toUTF8
      | none =>
        out := out ++ raw.extract i j
      i := j
    else
      out := out.push c
      i := i + 1
  return String.fromUTF8! out

def canonicalSuiType : String :=
  "0x0000000000000000000000000000000000000000000000000000000000000002::sui::SUI"

def shortSuiType : String := "0x2::sui::SUI"

/-- Checks if an object's canonical type string matches a filter (exact match, or prefix match
before `<` when the filter omits type parameters, e.g. `0x...002::coin::Coin`). -/
def typeMatchesFilter (objTypeCanon filterRaw : String) : Bool :=
  let filt := normalizeTypeString filterRaw true
  if objTypeCanon == filt then true
  else
    let ob := objTypeCanon.toUTF8
    let fb := filt.toUTF8
    ob.size > fb.size && Fast.sameAt ob 0 fb 0 fb.size && ob[fb.size]! == 60

-- ============================================================================
-- Span-Based JSON Reader (built on JwtJson, zero nested inductives)
-- ============================================================================

structure JsonSpan where
  off : Nat
  stop : Nat
  deriving Inhabited

def jsonParseRoot (b : ByteArray) : Option JsonSpan :=
  let s := JwtJson.ws b 0
  if s >= b.size then none
  else
    let r := JwtJson.skipValue b s
    if r == 0 then none
    else
      let stop := r - 1
      if JwtJson.ws b stop != b.size then none
      else some ⟨s, stop⟩

def jsonKind (b : ByteArray) (sp : JsonSpan) : UInt8 :=
  if sp.off < sp.stop then b[sp.off]! else 0

def jsonRaw (b : ByteArray) (sp : JsonSpan) : String :=
  String.fromUTF8! (b.extract sp.off sp.stop)

def jsonAsString (b : ByteArray) (sp : JsonSpan) : Option String :=
  if sp.off >= sp.stop || b[sp.off]! != 34 then none
  else
    let r := JwtJson.str b (sp.off + 1) true
    if r.ok && r.pos == sp.stop then some (String.fromUTF8! r.bytes) else none

def jsonAsBool (b : ByteArray) (sp : JsonSpan) : Option Bool :=
  let raw := jsonRaw b sp
  if raw == "true" then some true
  else if raw == "false" then some false
  else none

def jsonIsNull (b : ByteArray) (sp : JsonSpan) : Bool :=
  sp.off < sp.stop && b[sp.off]! == 110

private def parseU64Ascii (raw : ByteArray) : Option UInt64 := Id.run do
  if raw.size == 0 || raw.size > 20 then return none
  let mut v : UInt64 := 0
  for i in [0:raw.size] do
    let c := raw[i]!
    if c < 48 || c > 57 then return none
    v := v * 10 + (c - 48).toUInt64
  return some v

def jsonAsU64 (b : ByteArray) (sp : JsonSpan) : Option UInt64 :=
  if sp.off >= sp.stop then none
  else if b[sp.off]! == 34 then
    match jsonAsString b sp with
    | some s => parseU64Ascii s.toUTF8
    | none => none
  else
    parseU64Ascii (b.extract sp.off sp.stop)

/-- Looks up a key in a JSON object span (returns the last matching key's value span). -/
def jsonObjField (b : ByteArray) (sp : JsonSpan) (key : String) : Option JsonSpan := Id.run do
  if sp.off >= sp.stop || b[sp.off]! != 123 then return none
  let keyBytes := key.toUTF8
  let mut i := JwtJson.ws b (sp.off + 1)
  if i < sp.stop && b[i]! == 125 then return none
  let mut found : Option JsonSpan := none
  while i < sp.stop do
    i := JwtJson.ws b i
    if i >= sp.stop || b[i]! != 34 then return none
    let k := JwtJson.str b (i + 1) true
    if !k.ok then return none
    i := JwtJson.ws b k.pos
    if i >= sp.stop || b[i]! != 58 then return none
    let vs := JwtJson.ws b (i + 1)
    let r := JwtJson.skipValue b vs
    if r == 0 then return none
    let ve := r - 1
    if k.bytes == keyBytes then
      found := some ⟨vs, ve⟩
    i := JwtJson.ws b ve
    if i >= sp.stop then return none
    if b[i]! == 125 then break
    if b[i]! != 44 then return none
    i := i + 1
  return found

/-- Returns all element spans of a JSON array span. -/
def jsonArrayElems (b : ByteArray) (sp : JsonSpan) : Array JsonSpan := Id.run do
  let mut out : Array JsonSpan := #[]
  if sp.off >= sp.stop || b[sp.off]! != 91 then return out
  let mut i := JwtJson.ws b (sp.off + 1)
  if i < sp.stop && b[i]! == 93 then return out
  while i < sp.stop do
    let vs := JwtJson.ws b i
    let r := JwtJson.skipValue b vs
    if r == 0 then return out
    let ve := r - 1
    out := out.push ⟨vs, ve⟩
    i := JwtJson.ws b ve
    if i >= sp.stop then return out
    if b[i]! == 93 then break
    if b[i]! != 44 then return out
    i := i + 1
  return out

-- ============================================================================
-- Parsed BCS Views: Effects (V1/V2), Events, Balance Changes, Contents
-- ============================================================================

structure ParsedChangedObj where
  id : ByteArray
  inputState : Nat         -- 1 = NOT_EXIST, 2 = EXIST
  inputVersion : Option UInt64
  inputDigest : Option ByteArray
  inputOwner : Option Move.ObjectRuntime.Owner
  outputState : Nat        -- 1 = NOT_EXIST, 2 = OBJECT_WRITE, 3 = PACKAGE_WRITE, 4 = ACCUMULATOR
  outputVersion : Option UInt64
  outputDigest : Option ByteArray
  outputOwner : Option Move.ObjectRuntime.Owner
  idOp : Nat               -- 1 = NONE, 2 = CREATED, 3 = DELETED
  deriving Inhabited

structure ParsedEffects where
  ok : Bool
  version : Nat            -- 1 or 2
  success : Bool
  errorTag : Nat
  executedEpoch : UInt64
  gasUsed : Sui.Exec.GasCostSummary
  txDigest : ByteArray
  eventsDigest : Option ByteArray
  dependencies : Array ByteArray
  lamportVersion : UInt64
  gasObjectIdx : Option Nat
  gasObjectIdV1 : Option ByteArray
  changedObjects : Array ParsedChangedObj
  deriving Inhabited

private def parseOwnerAt (b : ByteArray) (c0 : Cur) : Option Move.ObjectRuntime.Owner × Cur :=
  let c1 := Sui.owner b c0
  if c1.err != 0 then (none, c1)
  else (Move.ObjectRuntime.Owner.decodeBcs (b.extract c0.pos c1.pos), c1)

/-- Decodes BCS `TransactionEffects` (V1 or V2) into structured fields for gRPC & JSON-RPC. -/
def parseEffects (raw : ByteArray) : ParsedEffects := Id.run do
  let empty : ParsedEffects :=
    ⟨false, 0, false, 0, 0, Sui.Exec.GasCostSummary.zero, ByteArray.empty, none, #[], 0, none, none, #[]⟩
  if raw.size < 2 then return empty
  let t := Bcs.tag raw (Bcs.enter (Bcs.start 0)) 2
  if t.cur.err != 0 then return empty
  if t.val == 0 then
    -- TransactionEffectsV1
    let mut c := Bcs.enter t.cur
    let stTag := Bcs.tag raw (Bcs.enter c) 2
    let success := stTag.val == 0
    let errTag := if !success && stTag.cur.pos < raw.size then raw[stTag.cur.pos]!.toNat else 0
    c := Sui.executionStatus raw c
    if c.err != 0 || c.pos + 40 > raw.size then return empty
    let epoch := Bcs.u64At raw c.pos
    let comp := Bcs.u64At raw (c.pos + 8)
    let stor := Bcs.u64At raw (c.pos + 16)
    let reb := Bcs.u64At raw (c.pos + 24)
    let nonref := Bcs.u64At raw (c.pos + 32)
    c := Bcs.take raw c 40
    -- modified_at_versions: Vec<(ObjectID, u64)>
    let nm := Bcs.length raw c
    c := nm.cur
    let mut modIds : Array (ByteArray × UInt64) := #[]
    let mut maxModVer : UInt64 := 0
    for _ in [0:nm.val] do
      if c.pos + 40 > raw.size then return empty
      let id := raw.extract c.pos (c.pos + 32)
      let ver := Bcs.u64At raw (c.pos + 32)
      if ver > maxModVer then maxModVer := ver
      modIds := modIds.push (id, ver)
      c := Bcs.take raw c 40
    -- shared_objects: Vec<ObjectRef>
    c := Sui.vecObjRef raw c
    if c.err != 0 || c.pos + 33 > raw.size then return empty
    let txDig := raw.extract (c.pos + 1) (c.pos + 33)
    c := Sui.digestNt raw c
    let mut changes : Array ParsedChangedObj := #[]
    -- created, mutated, unwrapped: Vec<(ObjectRef, Owner)>
    for grp in [0:3] do
      let n := Bcs.length raw c
      c := n.cur
      for _ in [0:n.val] do
        if c.pos + 73 > raw.size then return empty
        let id := raw.extract c.pos (c.pos + 32)
        let ver := Bcs.u64At raw (c.pos + 32)
        let dig := raw.extract (c.pos + 41) (c.pos + 73)
        c := Sui.objRef raw c
        let (ownOpt, c2) := parseOwnerAt raw c
        c := c2
        let inSt := if grp == 1 then 2 else 1
        let idOp := if grp == 0 then 2 else 1
        changes := changes.push ⟨id, inSt, none, none, none, 2, some ver, some dig, ownOpt, idOp⟩
    -- deleted, unwrapped_then_deleted, wrapped: Vec<ObjectRef>
    for grp in [0:3] do
      let n := Bcs.length raw c
      c := n.cur
      for _ in [0:n.val] do
        if c.pos + 73 > raw.size then return empty
        let id := raw.extract c.pos (c.pos + 32)
        let ver := Bcs.u64At raw (c.pos + 32)
        let dig := raw.extract (c.pos + 41) (c.pos + 73)
        c := Sui.objRef raw c
        let inSt := if grp == 1 then 1 else 2
        let idOp := if grp == 2 then 1 else 3
        changes := changes.push ⟨id, inSt, none, none, none, 1, some ver, some dig, none, idOp⟩
    -- gas_object: (ObjectRef, Owner)
    let mut gasId : Option ByteArray := none
    if c.pos + 73 <= raw.size then
      gasId := some (raw.extract c.pos (c.pos + 32))
    c := Sui.owner raw (Sui.objRef raw c)
    -- events_digest: Option<Digest>
    let evOpt := Bcs.option raw c
    c := evOpt.cur
    let mut evDig : Option ByteArray := none
    if evOpt.val == 1 && c.pos + 33 <= raw.size then
      evDig := some (raw.extract (c.pos + 1) (c.pos + 33))
      c := Sui.digestNt raw c
    -- dependencies: Vec<Digest>
    let nd := Bcs.length raw c
    c := nd.cur
    let mut deps : Array ByteArray := #[]
    for _ in [0:nd.val] do
      if c.pos + 33 > raw.size then break
      deps := deps.push (raw.extract (c.pos + 1) (c.pos + 33))
      c := Sui.digestNt raw c
    return ⟨true, 1, success, errTag, epoch, ⟨comp, stor, reb, nonref⟩, txDig, evDig, deps,
      maxModVer + 1, none, gasId, changes⟩
  else
    -- TransactionEffectsV2
    let mut c := Bcs.enter t.cur
    let stTag := Bcs.tag raw (Bcs.enter c) 2
    let success := stTag.val == 0
    let errTag := if !success && stTag.cur.pos < raw.size then raw[stTag.cur.pos]!.toNat else 0
    c := Sui.executionStatus raw c
    if c.err != 0 || c.pos + 40 > raw.size then return empty
    let epoch := Bcs.u64At raw c.pos
    let comp := Bcs.u64At raw (c.pos + 8)
    let stor := Bcs.u64At raw (c.pos + 16)
    let reb := Bcs.u64At raw (c.pos + 24)
    let nonref := Bcs.u64At raw (c.pos + 32)
    c := Bcs.take raw c 40
    if c.pos + 33 > raw.size then return empty
    let txDig := raw.extract (c.pos + 1) (c.pos + 33)
    c := Sui.digestNt raw c
    -- gas_object_index: Option<u32>
    let gOpt := Bcs.option raw c
    c := gOpt.cur
    let mut gasIdx : Option Nat := none
    if gOpt.val == 1 && c.pos + 4 <= raw.size then
      gasIdx := some (Fast.le32 raw c.pos).toNat
      c := Bcs.u32 raw c
    -- events_digest: Option<Digest>
    let evOpt := Bcs.option raw c
    c := evOpt.cur
    let mut evDig : Option ByteArray := none
    if evOpt.val == 1 && c.pos + 33 <= raw.size then
      evDig := some (raw.extract (c.pos + 1) (c.pos + 33))
      c := Sui.digestNt raw c
    -- dependencies: Vec<Digest>
    let nd := Bcs.length raw c
    c := nd.cur
    let mut deps : Array ByteArray := #[]
    for _ in [0:nd.val] do
      if c.pos + 33 > raw.size then break
      deps := deps.push (raw.extract (c.pos + 1) (c.pos + 33))
      c := Sui.digestNt raw c
    if c.err != 0 || c.pos + 8 > raw.size then return empty
    let lamport := Bcs.u64At raw c.pos
    c := Sui.u64Nt raw c
    -- changed_objects: Vec<(ObjectID, EffectsObjectChange)>
    let nc := Bcs.length raw c
    c := nc.cur
    let mut changes : Array ParsedChangedObj := #[]
    for _ in [0:nc.val] do
      if c.err != 0 || c.pos + 32 > raw.size then break
      let id := raw.extract c.pos (c.pos + 32)
      c := Bcs.enter (Sui.objectId raw c)
      -- input_state
      let inT := Bcs.tag raw (Bcs.enter c) 2
      let mut inSt : Nat := 1
      let mut inVer : Option UInt64 := none
      let mut inDig : Option ByteArray := none
      let mut inOwn : Option Move.ObjectRuntime.Owner := none
      if inT.val == 0 then
        c := Bcs.leave inT.cur
      else
        inSt := 2
        if inT.cur.pos + 41 <= raw.size then
          inVer := some (Bcs.u64At raw inT.cur.pos)
          inDig := some (raw.extract (inT.cur.pos + 9) (inT.cur.pos + 41))
        let c1 := Sui.digestNt raw (Sui.u64Nt raw inT.cur)
        let (ow, c2) := parseOwnerAt raw c1
        inOwn := ow
        c := Bcs.leave c2
      -- output_state
      let outT := Bcs.tag raw (Bcs.enter c) 4
      let mut outSt : Nat := 1
      let mut outVer : Option UInt64 := none
      let mut outDig : Option ByteArray := none
      let mut outOwn : Option Move.ObjectRuntime.Owner := none
      if outT.val == 1 then
        outSt := 2
        outVer := some lamport
        if outT.cur.pos + 33 <= raw.size then
          outDig := some (raw.extract (outT.cur.pos + 1) (outT.cur.pos + 33))
        let c1 := Sui.digestNt raw outT.cur
        let (ow, _) := parseOwnerAt raw c1
        outOwn := ow
      else if outT.val == 2 then
        outSt := 3
        if outT.cur.pos + 41 <= raw.size then
          outVer := some (Bcs.u64At raw outT.cur.pos)
          outDig := some (raw.extract (outT.cur.pos + 9) (outT.cur.pos + 41))
      else if outT.val == 3 then
        outSt := 4
      c := Sui.objectOut raw c
      -- id_operation: 0 None -> 1, 1 Created -> 2, 2 Deleted -> 3
      let idOpT := Bcs.tag raw (Bcs.enter c) 3
      c := Bcs.leave (Bcs.leave idOpT.cur)
      let idOp := idOpT.val + 1
      changes := changes.push ⟨id, inSt, inVer, inDig, inOwn, outSt, outVer, outDig, outOwn, idOp⟩
    return ⟨true, 2, success, errTag, epoch, ⟨comp, stor, reb, nonref⟩, txDig, evDig, deps,
      lamport, gasIdx, none, changes⟩

structure ParsedEvent where
  packageId : ByteArray
  moduleName : String
  sender : ByteArray
  structTagBcs : ByteArray   -- starting with StructTag bytes (no leading 7)
  contents : ByteArray
  deriving Inhabited

/-- Decodes BCS `TransactionEvents { data: Vec<Event> }`. -/
def parseEvents (raw : ByteArray) : Array ParsedEvent := Id.run do
  let mut out : Array ParsedEvent := #[]
  let n := Bcs.length raw (Bcs.start 0)
  let mut c := n.cur
  if c.err != 0 then return out
  for _ in [0:n.val] do
    if c.err != 0 || c.pos + 32 > raw.size then break
    let pkg := raw.extract c.pos (c.pos + 32)
    c := Bcs.take raw c 32
    let ml := Bcs.length raw c
    c := ml.cur
    if c.err != 0 || c.pos + ml.val > raw.size then break
    let modName := String.fromUTF8! (raw.extract c.pos (c.pos + ml.val))
    c := Bcs.take raw c ml.val
    if c.pos + 32 > raw.size then break
    let sender := raw.extract c.pos (c.pos + 32)
    c := Bcs.take raw c 32
    let stStart := c.pos
    c := Sui.structTag raw c
    if c.err != 0 then break
    let stBcs := raw.extract stStart c.pos
    let cl := Bcs.length raw c
    c := cl.cur
    if c.err != 0 || c.pos + cl.val > raw.size then break
    let contents := raw.extract c.pos (c.pos + cl.val)
    c := Bcs.take raw c cl.val
    out := out.push ⟨pkg, modName, sender, stBcs, contents⟩
  return out

structure BalanceDelta where
  address : ByteArray
  coinTypeCanon : String
  coinTypeShort : String
  isNeg : Bool
  mag : UInt64
  deriving Inhabited

private def addSigned (negA : Bool) (magA : UInt64) (negB : Bool) (magB : UInt64) : Bool × UInt64 :=
  if negA == negB then
    (negA, magA + magB)
  else if magA >= magB then
    (negA, magA - magB)
  else
    (negB, magB - magA)

private def addCoinDelta (acc0 : Array BalanceDelta) (raw : ByteArray) (isNeg : Bool) : Array BalanceDelta := Id.run do
  match Sui.Exec.ObjectView.parse raw with
  | none => return acc0
  | some v =>
    match v.coinBalance, v.coinInnerType with
    | some bal, some innerBcs =>
      let ownerAddrOpt :=
        match v.owner with
        | .address a => some a
        | .consensus _ a => some a
        | _ => none
      match ownerAddrOpt with
      | none => return acc0
      | some addr =>
        let ctCanon := formatTypeTagBcs innerBcs true
        let ctShort := formatTypeTagBcs innerBcs false
        for i in [0:acc0.size] do
          let cur := acc0[i]!
          if cur.address == addr && cur.coinTypeCanon == ctCanon then
            let (n2, m2) := addSigned cur.isNeg cur.mag isNeg bal
            return acc0.set! i { cur with isNeg := n2, mag := m2 }
        return acc0.push ⟨addr, ctCanon, ctShort, isNeg, bal⟩
    | _, _ => return acc0

/-- Derives net per-`(address, coinType)` coin balance changes from input & output objects. -/
def deriveBalanceChanges (inObjs outObjs : Array ByteArray) : Array BalanceDelta := Id.run do
  let mut acc : Array BalanceDelta := #[]
  for i in [0:inObjs.size] do
    acc := addCoinDelta acc inObjs[i]! true
  for i in [0:outObjs.size] do
    acc := addCoinDelta acc outObjs[i]! false
  let mut out : Array BalanceDelta := #[]
  for i in [0:acc.size] do
    if acc[i]!.mag != 0 then
      out := out.push acc[i]!
  return out

def BalanceDelta.amountString (d : BalanceDelta) : String :=
  if d.isNeg && d.mag > 0 then "-" ++ toString d.mag else toString d.mag

-- ============================================================================
-- sui.rpc.v2 Protobuf Message Encoders
-- ============================================================================

def encodeOwnerProto (fieldNo : Nat) (o : Move.ObjectRuntime.Owner) : ByteArray :=
  let body :=
    match o with
    | .address a => pbVarint 1 1 ++ pbString 2 (formatAddr a)
    | .object a => pbVarint 1 2 ++ pbString 2 (formatAddr a)
    | .shared v => pbVarint 1 3 ++ pbVarint 3 v
    | .immutable => pbVarint 1 4
    | .consensus start a => pbVarint 1 5 ++ pbString 2 (formatAddr a) ++ pbVarint 3 start
    | .party _ => pbVarint 1 0
  pbMsg fieldNo body

def encodePackageProto (fieldNo : Nat) (raw : ByteArray) : ByteArray := Id.run do
  match Sui.Exec.MovePackageView.parseFromObject raw with
  | none => return ByteArray.empty
  | some pkg =>
    let mut body := ByteArray.empty
    for i in [0:pkg.modules.size] do
      let m := pkg.modules[i]!
      body := body ++ pbMsg 4 (pbString 1 m.name ++ pbBytes 2 m.bytes)
    for i in [0:pkg.typeOrigins.size] do
      let o := pkg.typeOrigins[i]!
      body := body ++ pbMsg 5 (pbString 1 o.moduleName ++ pbString 2 o.typeName ++ pbString 3 (formatAddr o.definingId))
    for i in [0:pkg.linkage.size] do
      let l := pkg.linkage[i]!
      body := body ++ pbMsg 6 (pbString 1 (formatAddr l.originalId) ++
        pbString 2 (formatAddr l.info.upgradedId) ++ pbVarint 3 l.info.upgradedVersion)
    return pbMsg fieldNo body

/-- Encodes a `sui.rpc.v2.Object` message body (matching `render_object.zig` field numbers). -/
def encodeObjectBody (v : Sui.Exec.ObjectView) (m : Mask) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (v.raw.size + 256)
  if m.wants "bcs" then
    out := out ++ pbBcs 1 "Object" v.raw
  -- `object_id` (2) and `version` (3) are always written by sui-node's Object merge
  out := out ++ pbString 2 (formatAddr v.id)
  out := out ++ pbVarint 3 v.version
  if m.wants "digest" then
    out := out ++ pbString 4 (Base58.encode v.digest)
  if m.wants "owner" then
    out := out ++ encodeOwnerProto 5 v.owner
  if v.isPackage then
    if m.wants "object_type" then
      out := out ++ pbString 6 "package"
    if m.wants "package" then
      out := out ++ encodePackageProto 9 v.raw
  else
    let tyStr := formatObjectType v true
    if m.wants "object_type" then
      out := out ++ pbString 6 tyStr
    if m.wants "has_public_transfer" then
      out := out ++ pbBool 7 v.hasPublicTransfer
    if m.wants "contents" then
      out := out ++ pbBcs 8 tyStr v.contents
  if m.wants "previous_transaction" then
    out := out ++ pbString 10 (Base58.encode v.prevTx)
  if m.wants "storage_rebate" then
    out := out ++ pbVarint 11 v.storageRebate
  if m.wants "balance" then
    match v.coinBalance with
    | some bal => out := out ++ pbVarint 101 bal
    | none => pure ()
  return out

def encodeObjectProto (fieldNo : Nat) (v : Sui.Exec.ObjectView) (m : Mask) : ByteArray :=
  pbMsg fieldNo (encodeObjectBody v m)

/-- Encodes `sui.rpc.v2.Balance` (`coin_type=1, balance=3, address_balance=4, coin_balance=5`). -/
def encodeBalanceProto (fieldNo : Nat) (coinType : String) (coinBal addrBal : UInt64) : ByteArray :=
  let total := coinBal + addrBal
  let body := pbString 1 coinType ++ pbVarint 3 total ++
    (if addrBal != 0 then pbVarint 4 addrBal else ByteArray.empty) ++
    (if coinBal != 0 then pbVarint 5 coinBal else ByteArray.empty)
  pbMsg fieldNo body

/-- Encodes `sui.rpc.v2.BalanceChange` (`address=1, coin_type=2, amount=3`). -/
def encodeBalanceChangeProto (fieldNo : Nat) (d : BalanceDelta) : ByteArray :=
  pbMsg fieldNo (pbString 1 (formatAddr d.address) ++ pbString 2 d.coinTypeCanon ++ pbString 3 d.amountString)

/-- Encodes `sui.rpc.v2.CheckpointCommitment` items from a BCS `Vec<CheckpointCommitment>` span. -/
private def encodeCommitmentsProto (fieldNo : Nat) (blob : ByteArray) (sp : Bcs.Span) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  if sp.len == 0 then return out
  let n := Bcs.length blob (Bcs.start sp.off)
  let mut c := n.cur
  if c.err != 0 then return out
  for _ in [0:n.val] do
    if c.pos >= sp.stop then break
    let tag := blob[c.pos]!
    c := Bcs.take blob c 1
    if c.pos + 33 <= sp.stop then
      let dig := blob.extract (c.pos + 1) (c.pos + 33)
      let kind : UInt64 := if tag == 0 then 1 else 2
      out := out ++ pbMsg fieldNo (pbVarint 1 kind ++ pbString 2 (Base58.encode dig))
      c := Bcs.take blob c 33
  return out

/-- Encodes `sui.rpc.v2.CheckpointSummary` body (matching `render_checkpoint.zig`). -/
def encodeCheckpointSummaryBody (blob : ByteArray) (sm : Sui.Summary) (m : Mask) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 512
  let sumBytes := sm.span.bytes blob
  let sumDig := Sui.summaryDigest blob sm.span
  if m.wants "bcs" then
    out := out ++ pbBcs 1 "CheckpointSummary" sumBytes
  if m.wants "digest" then
    out := out ++ pbString 2 (Base58.encode sumDig)
  if m.wants "epoch" then
    out := out ++ pbVarint 3 sm.epoch
  if m.wants "sequence_number" then
    out := out ++ pbVarint 4 sm.sequenceNumber
  if m.wants "total_network_transactions" then
    out := out ++ pbVarint 5 sm.networkTotalTransactions
  if m.wants "content_digest" then
    out := out ++ pbString 6 (Base58.encode (blob.extract sm.contentDigest (sm.contentDigest + 32)))
  if m.wants "previous_digest" && sm.hasPrevious then
    out := out ++ pbString 7 (Base58.encode (blob.extract sm.previousDigest (sm.previousDigest + 32)))
  if m.wants "epoch_rolling_gas_cost_summary" then
    out := out ++ pbGasCostSummary 8 sm.computationCost sm.storageCost sm.storageRebate sm.nonRefundableStorageFee
  if m.wants "timestamp" then
    out := out ++ pbTimestamp 9 sm.timestampMs
  if m.wants "commitments" then
    out := out ++ encodeCommitmentsProto 10 blob sm.commitments
  if m.wants "end_of_epoch_data" && sm.endOfEpoch then
    let mut eoe := ByteArray.empty
    for i in [0:sm.committeeCount] do
      let pk := sm.committeeKey blob i
      let st := sm.committeeStake blob i
      eoe := eoe ++ pbMsg 1 (pbBytes 1 pk ++ pbVarint 2 st)
    eoe := eoe ++ pbVarint 2 sm.nextProtocolVersion
    eoe := eoe ++ encodeCommitmentsProto 3 blob sm.epochCommitments
    out := out ++ pbMsg 11 eoe
  if m.wants "version_specific_data" && sm.versionSpecificData.len > 0 then
    let nl := Bcs.length blob (Bcs.start sm.versionSpecificData.off)
    if nl.cur.err == 0 && nl.cur.pos + nl.val <= sm.versionSpecificData.stop then
      out := out ++ pbBytes 12 (blob.extract nl.cur.pos (nl.cur.pos + nl.val))
  return out

/-- Encodes `sui.rpc.v2.ValidatorAggregatedSignature`. -/
def encodeCheckpointSigProto (fieldNo : Nat) (blob : ByteArray) (sigSpan : Bcs.Span) : ByteArray :=
  let si := Sui.SigInfo.parse blob sigSpan
  let sigBytes := blob.extract si.signature (si.signature + 48)
  let bmpBytes := si.bitmap.bytes blob
  pbMsg fieldNo (pbVarint 1 si.epoch ++ pbBytes 2 sigBytes ++ pbBytes 3 bmpBytes)

/-- Encodes `sui.rpc.v2.CheckpointContents` body. -/
def encodeCheckpointContentsBody (blob : ByteArray) (contentsSpan : Bcs.Span) (idx : Sui.Index) (m : Mask) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 512
  let cb := contentsSpan.bytes blob
  if m.wants "bcs" then
    out := out ++ pbBcs 1 "CheckpointContents" cb
  if m.wants "digest" then
    out := out ++ pbString 2 (Base58.encode (Sui.contentsDigest blob contentsSpan))
  if m.wants "version" then
    let ver : UInt64 := if cb.size > 0 && cb[0]! == 1 then 2 else 1
    out := out ++ pbVarint 3 ver
  if m.wants "transactions" then
    for i in [0:idx.txs.size] do
      let tx := idx.txs[i]!
      let txDig := Sui.transactionDigest blob tx.data
      let efDig := Sui.effectsDigest blob tx.effects
      let mut info := pbString 1 (Base58.encode txDig) ++ pbString 2 (Base58.encode efDig)
      for s in [0:tx.sigCount] do
        let sp := idx.sigs[tx.sigFirst + s]!
        let sb := sp.bytes blob
        let sl := Bcs.length sb (Bcs.start 0)
        let rawSig := if sl.cur.err == 0 && sl.cur.pos + sl.val <= sb.size then sb.extract sl.cur.pos (sl.cur.pos + sl.val) else sb
        info := info ++ pbMsg 3 (pbBcs 1 "UserSignature" rawSig)
      out := out ++ pbMsg 4 info
  return out

/-- Encodes `sui.rpc.v2.Transaction` message. -/
def encodeTransactionProto (fieldNo : Nat) (txDataRaw txDig : ByteArray) (m : Mask) : ByteArray := Id.run do
  let mut body := ByteArray.emptyWithCapacity (txDataRaw.size + 128)
  if m.wants "bcs" then
    body := body ++ pbBcs 1 "TransactionData" txDataRaw
  if m.wants "digest" then
    body := body ++ pbString 2 (Base58.encode txDig)
  if m.wants "version" then
    body := body ++ pbVarint 3 1
  match Sui.Exec.parseTxData txDataRaw with
  | none => pure ()
  | some td =>
    if m.wants "sender" then
      body := body ++ pbString 5 (formatAddr td.sender)
    if m.wants "gas_payment" then
      let mut g := ByteArray.empty
      for i in [0:td.gasData.payment.size] do
        let p := td.gasData.payment[i]!
        g := g ++ pbMsg 1 (pbString 1 (formatAddr p.id) ++ pbVarint 2 p.version ++ pbString 3 (Base58.encode p.digest))
      g := g ++ pbString 2 (formatAddr td.gasData.owner)
      g := g ++ pbVarint 3 td.gasData.price
      g := g ++ pbVarint 4 td.gasData.budget
      body := body ++ pbMsg 6 g
    if m.wants "expiration" then
      -- TransactionExpiration is at the tail of TransactionDataV1 (0x00 = None, 0x01 ++ u64 = Epoch)
      if txDataRaw.size >= 9 && txDataRaw[txDataRaw.size - 9]! == 1 then
        let ep := Bcs.u64At txDataRaw (txDataRaw.size - 8)
        body := body ++ pbMsg 7 (pbVarint 1 2 ++ pbVarint 2 ep)
      else
        body := body ++ pbMsg 7 (pbVarint 1 1)
  return pbMsg fieldNo body

private def encodeChangedObjProto (fieldNo : Nat) (ch : ParsedChangedObj) : ByteArray := Id.run do
  let mut body := pbString 1 (formatAddr ch.id)
  if ch.inputState != 0 then body := body ++ pbVarint 2 ch.inputState.toUInt64
  match ch.inputVersion with | some v => body := body ++ pbVarint 3 v | none => pure ()
  match ch.inputDigest with | some d => body := body ++ pbString 4 (Base58.encode d) | none => pure ()
  match ch.inputOwner with | some o => body := body ++ encodeOwnerProto 5 o | none => pure ()
  if ch.outputState != 0 then body := body ++ pbVarint 6 ch.outputState.toUInt64
  match ch.outputVersion with | some v => body := body ++ pbVarint 7 v | none => pure ()
  match ch.outputDigest with | some d => body := body ++ pbString 8 (Base58.encode d) | none => pure ()
  match ch.outputOwner with | some o => body := body ++ encodeOwnerProto 9 o | none => pure ()
  if ch.idOp != 0 then body := body ++ pbVarint 10 ch.idOp.toUInt64
  return pbMsg fieldNo body

/-- Encodes `sui.rpc.v2.TransactionEffects`. -/
def encodeEffectsProto (fieldNo : Nat) (effRaw : ByteArray) (pe : ParsedEffects) (m : Mask) : ByteArray := Id.run do
  let mut body := ByteArray.emptyWithCapacity (effRaw.size + 256)
  if m.wants "bcs" then
    body := body ++ pbBcs 1 "TransactionEffects" effRaw
  if m.wants "digest" then
    body := body ++ pbString 2 (Base58.encode (Sui.Exec.fxDigest effRaw))
  if pe.ok then
    if m.wants "version" then
      body := body ++ pbVarint 3 pe.version.toUInt64
    if m.wants "status" then
      let stBody :=
        if pe.success then pbBool 1 true
        else pbBool 1 false ++ pbMsg 2 (pbString 1 s!"ExecutionError({pe.errorTag})" ++ pbVarint 3 pe.errorTag.toUInt64)
      body := body ++ pbMsg 4 stBody
    if m.wants "epoch" then
      body := body ++ pbVarint 5 pe.executedEpoch
    if m.wants "gas_used" then
      body := body ++ pbGasCostSummary 6 pe.gasUsed.computationCost pe.gasUsed.storageCost
        pe.gasUsed.storageRebate pe.gasUsed.nonRefundableStorageFee
    if m.wants "transaction_digest" then
      body := body ++ pbString 7 (Base58.encode pe.txDigest)
    if m.wants "gas_object" then
      match pe.gasObjectIdx with
      | some idx =>
        if idx < pe.changedObjects.size then
          body := body ++ encodeChangedObjProto 8 pe.changedObjects[idx]!
      | none =>
        match pe.gasObjectIdV1 with
        | some gid =>
          for i in [0:pe.changedObjects.size] do
            if pe.changedObjects[i]!.id == gid then
              body := body ++ encodeChangedObjProto 8 pe.changedObjects[i]!
              break
        | none => pure ()
    if m.wants "events_digest" then
      match pe.eventsDigest with
      | some ed => body := body ++ pbString 9 (Base58.encode ed)
      | none => pure ()
    if m.wants "dependencies" then
      for i in [0:pe.dependencies.size] do
        body := body ++ pbString 10 (Base58.encode pe.dependencies[i]!)
    if m.wants "lamport_version" then
      body := body ++ pbVarint 11 pe.lamportVersion
    if m.wants "changed_objects" then
      for i in [0:pe.changedObjects.size] do
        body := body ++ encodeChangedObjProto 12 pe.changedObjects[i]!
  return pbMsg fieldNo body

/-- Encodes `sui.rpc.v2.TransactionEvents`. -/
def encodeEventsProto (fieldNo : Nat) (evRaw : ByteArray) (m : Mask) : ByteArray := Id.run do
  let mut body := ByteArray.emptyWithCapacity (evRaw.size + 128)
  if m.wants "bcs" then
    body := body ++ pbBcs 1 "TransactionEvents" evRaw
  if m.wants "digest" then
    body := body ++ pbString 2 (Base58.encode (Sui.Exec.evDigest evRaw))
  let em := m.sub "events"
  if !em.isEmpty then
    let evs := parseEvents evRaw
    for i in [0:evs.size] do
      let e := evs[i]!
      let tyStr := (formatStructTagAt e.structTagBcs 0 true).1
      let mut eb := ByteArray.empty
      if em.wants "package_id" then eb := eb ++ pbString 1 (formatAddr e.packageId)
      if em.wants "module" then eb := eb ++ pbString 2 e.moduleName
      if em.wants "sender" then eb := eb ++ pbString 3 (formatAddr e.sender)
      if em.wants "event_type" then eb := eb ++ pbString 4 tyStr
      if em.wants "contents" then eb := eb ++ pbBcs 5 tyStr e.contents
      body := body ++ pbMsg 3 eb
  return pbMsg fieldNo body

/-- Encodes `sui.rpc.v2.ObjectSet` (`repeated Object objects = 1`). -/
def encodeObjectSetProto (fieldNo : Nat) (raws : Array ByteArray) (m : Mask) : ByteArray := Id.run do
  let om := m.sub "objects"
  if om.isEmpty then return ByteArray.empty
  let mut body := ByteArray.empty
  for i in [0:raws.size] do
    match Sui.Exec.ObjectView.parse raws[i]! with
    | some v => body := body ++ encodeObjectProto 1 v om
    | none => pure ()
  return pbMsg fieldNo body

/-- Encodes `sui.rpc.v2.ExecutedTransaction` body (fields 1..9). -/
def encodeExecutedTxBody (txDataRaw : ByteArray) (sigs : Array ByteArray) (effRaw : ByteArray)
    (evRawOpt : Option ByteArray) (inObjs outObjs : Array ByteArray)
    (hasCheckpoint : Bool) (cpSeq tsMs : UInt64) (m : Mask) : ByteArray := Id.run do
  let txDig := Sui.Exec.txDataDigest txDataRaw
  let mut out := ByteArray.emptyWithCapacity 512
  if m.wants "digest" then
    out := out ++ pbString 1 (Base58.encode txDig)
  let tm := m.sub "transaction"
  if !tm.isEmpty then
    out := out ++ encodeTransactionProto 2 txDataRaw txDig tm
  let sm := m.sub "signatures"
  if !sm.isEmpty then
    for i in [0:sigs.size] do
      out := out ++ pbMsg 3 (pbBcs 1 "UserSignature" sigs[i]!)
  let em := m.sub "effects"
  if !em.isEmpty then
    let pe := parseEffects effRaw
    out := out ++ encodeEffectsProto 4 effRaw pe em
  let evm := m.sub "events"
  if !evm.isEmpty then
    match evRawOpt with
    | some evRaw => out := out ++ encodeEventsProto 5 evRaw evm
    | none => pure ()
  if hasCheckpoint && m.wants "checkpoint" then
    out := out ++ pbVarint 6 cpSeq
  if hasCheckpoint && m.wants "timestamp" then
    out := out ++ pbTimestamp 7 tsMs
  if m.wants "balance_changes" then
    let bcs := deriveBalanceChanges inObjs outObjs
    for i in [0:bcs.size] do
      out := out ++ encodeBalanceChangeProto 8 bcs[i]!
  let osm := m.sub "objects"
  if !osm.isEmpty then
    let mut allObjs := Array.emptyWithCapacity (inObjs.size + outObjs.size)
    for i in [0:inObjs.size] do allObjs := allObjs.push inObjs[i]!
    for i in [0:outObjs.size] do allObjs := allObjs.push outObjs[i]!
    out := out ++ encodeObjectSetProto 9 allObjs osm
  return out

/-- Extracts raw signatures (without length prefix) for tx `ti` from a checkpoint blob. -/
def extractTxSigs (blob : ByteArray) (idx : Sui.Index) (ti : Nat) : Array ByteArray := Id.run do
  let tx := idx.txs[ti]!
  let mut sigs : Array ByteArray := Array.emptyWithCapacity tx.sigCount
  for s in [0:tx.sigCount] do
    let sp := idx.sigs[tx.sigFirst + s]!
    let sb := sp.bytes blob
    let sl := Bcs.length sb (Bcs.start 0)
    let rawSig := if sl.cur.err == 0 && sl.cur.pos + sl.val <= sb.size then sb.extract sl.cur.pos (sl.cur.pos + sl.val) else sb
    sigs := sigs.push rawSig
  return sigs

def extractTxObjects (blob : ByteArray) (idx : Sui.Index) (ti : Nat) : Array ByteArray × Array ByteArray := Id.run do
  let tx := idx.txs[ti]!
  let mut ins : Array ByteArray := Array.emptyWithCapacity tx.inCount
  for k in [0:tx.inCount] do
    let sp := idx.objs[tx.inFirst + k]!
    ins := ins.push (sp.bytes blob)
  let mut outs : Array ByteArray := Array.emptyWithCapacity tx.outCount
  for k in [0:tx.outCount] do
    let sp := idx.objs[tx.outFirst + k]!
    outs := outs.push (sp.bytes blob)
  return (ins, outs)

/-- Encodes a `sui.rpc.v2.Checkpoint` message body (fields 1..7). -/
def encodeCheckpointBody (blob : ByteArray) (idx : Sui.Index) (sm : Sui.Summary) (m : Mask) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 1024
  let sumDig := Sui.summaryDigest blob sm.span
  if m.wants "sequence_number" then
    out := out ++ pbVarint 1 sm.sequenceNumber
  if m.wants "digest" then
    out := out ++ pbString 2 (Base58.encode sumDig)
  let sumM := m.sub "summary"
  if !sumM.isEmpty then
    out := out ++ pbMsg 3 (encodeCheckpointSummaryBody blob sm sumM)
  if m.wants "signature" then
    out := out ++ encodeCheckpointSigProto 4 blob idx.sig
  let contM := m.sub "contents"
  if !contM.isEmpty then
    out := out ++ pbMsg 5 (encodeCheckpointContentsBody blob idx.contents idx contM)
  let txM := m.sub "transactions"
  if !txM.isEmpty then
    for ti in [0:idx.txs.size] do
      let tx := idx.txs[ti]!
      let txDataRaw := tx.data.bytes blob
      let effRaw := tx.effects.bytes blob
      let evOpt := if tx.hasEvents then some (tx.events.bytes blob) else none
      let sigs := extractTxSigs blob idx ti
      let (ins, outs) := extractTxObjects blob idx ti
      let body := encodeExecutedTxBody txDataRaw sigs effRaw evOpt ins outs true sm.sequenceNumber sm.timestampMs txM
      out := out ++ pbMsg 6 body
  let objM := m.sub "objects"
  if !objM.isEmpty then
    let mut allObjs : Array ByteArray := Array.emptyWithCapacity idx.objs.size
    for i in [0:idx.objs.size] do
      let sp := idx.objs[i]!
      allObjs := allObjs.push (sp.bytes blob)
    out := out ++ encodeObjectSetProto 7 allObjs objM
  return out

/-- Encodes `sui.rpc.v2.SubscribeCheckpointsResponse { uint64 cursor = 1; Checkpoint checkpoint = 2; }`. -/
def encodeSubscribeCheckpointResp (blob : ByteArray) (idx : Sui.Index) (sm : Sui.Summary) (m : Mask) : ByteArray :=
  pbVarint 1 sm.sequenceNumber ++ pbMsg 2 (encodeCheckpointBody blob idx sm m)

private def pad2 (n : Nat) : String :=
  if n < 10 then "0" ++ toString n else toString n

private def pad3 (n : Nat) : String :=
  if n < 10 then "00" ++ toString n else if n < 100 then "0" ++ toString n else toString n

private def pad4 (n : Nat) : String :=
  if n < 10 then "000" ++ toString n else if n < 100 then "00" ++ toString n
  else if n < 1000 then "0" ++ toString n else toString n

/-- Formats `ms` (Unix epoch milliseconds) as RFC 3339 UTC (`YYYY-MM-DDTHH:MM:SS.mmmZ`). -/
def formatTimestampUtc (ms : UInt64) : String := Id.run do
  let secs := (ms / 1000).toNat
  let millis := (ms % 1000).toNat
  let days := secs / 86400
  let rem := secs % 86400
  let hh := rem / 3600
  let mm := (rem % 3600) / 60
  let ss := rem % 60
  -- Howard Hinnant civil_from_days algorithm (days since 1970-01-01)
  let z := days + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y0 := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let mo := if mp < 10 then mp + 3 else mp - 9
  let y := if mo <= 2 then y0 + 1 else y0
  let base := s!"{pad4 y}-{pad2 mo}-{pad2 d}T{pad2 hh}:{pad2 mm}:{pad2 ss}"
  if millis == 0 then base ++ "Z" else base ++ "." ++ pad3 millis ++ "Z"

end Sui.RpcProto
