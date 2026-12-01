import Encoding.Protobuf
import Encoding.Zstd
import Sui.Checkpoint

/-!
# From the archive's protobuf to the checkpoint blob

Mysten's checkpoint archive stores each checkpoint as `<seq>.binpb.zst`: a zstd-compressed
`sui.rpc.v2.Checkpoint` message. `protoToBlob` turns it into the blob `0x01 ++
BCS(CheckpointData)` byte for byte as zui's `src/node/convert.zig` does (and as sui-types does with
`Checkpoint::try_from(&proto)`, `CheckpointData::from` and `bcs::to_bytes`):

* the summary, contents, transaction data, effects, events and objects are the proto's `bcs`
  fields, copied as they are;
* the certificate is `epoch (u64) ++ signature (48 bytes) ++ bitmap (as BCS bytes)` from the
  `ValidatorAggregatedSignature`;
* each transaction is `SenderSignedData` = `[1] ++ 00 00 00 ++ TransactionData ++ its user
  signatures`, the signatures taken from the contents;
* input objects follow the effects' `modified_at_versions` (V1: without the unwrapped-then-deleted
  ones) and output objects the effects' `all_changed_objects` (mutated, created, unwrapped), each
  looked up by (id, version) in the checkpoint's object set; a key not in the set is skipped.

Fields used (sui.rpc.v2): `Checkpoint { 1 sequence_number, 3 summary, 4 signature, 5 contents,
6 transactions, 7 objects }`, each value message holding `Bcs { 1 name, 2 value }` in its field 1;
`Checkpoint.digest` (2) and `Bcs.name` are not used but checked as prost decodes them (strings:
length-delimited, UTF-8);
`ValidatorAggregatedSignature { 1 epoch, 2 signature, 3 bitmap }`; `ExecutedTransaction
{ 2 transaction, 4 effects, 5 events }`; `ObjectSet { 1 objects }`. A field that occurs again
replaces a scalar and merges into a message (prost).
-/

namespace Sui
open Bcs

/-- A `bcs` value found in the proto (`set` when present). -/
structure Found where
  set : Bool
  span : Span
  deriving Inhabited

def notFound : Found := ⟨false, ⟨0, 0⟩⟩

/-- `Bcs { name = 1; value = 2 }`: one occurrence merged into `v`. -/
def mergeBcs (b : ByteArray) (v0 : Found) (off len : Nat) : Found × Bool := Id.run do
  let mut v := v0
  let mut r := Protobuf.Reader.over b off len
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none => return (v, !r.bad)
    | some x =>
      if x.number == 1 then
        if x.wire != 2 || !(utf8Valid b x.off (x.off + x.len)) then
          return (v, false)
      else if x.number == 2 then
        if x.wire != 2 then
          return (v, false)
        v := ⟨true, ⟨x.off, x.len⟩⟩
  return (v, false)

/-- A message whose field 1 is a `Bcs` (`CheckpointSummary`, `Transaction`, `Object`, ...). -/
def mergeHolder (b : ByteArray) (v0 : Found) (off len : Nat) : Found × Bool := Id.run do
  let mut v := v0
  let mut r := Protobuf.Reader.over b off len
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none => return (v, !r.bad)
    | some x =>
      if x.number == 1 then
        if x.wire != 2 then
          return (v, false)
        let (v2, ok) := mergeBcs b v x.off x.len
        if !ok then
          return (v, false)
        v := v2
  return (v, false)

structure ProtoTx where
  data : Found
  effects : Found
  hasEvents : Bool
  events : Found
  deriving Inhabited

/-- `ExecutedTransaction`: fields 2 (transaction), 4 (effects; its field 15, the unchanged
loaded runtime objects, must be length-delimited), 5 (events). -/
def mergeTx (b : ByteArray) (t0 : ProtoTx) (off len : Nat) : ProtoTx × Bool := Id.run do
  let mut t := t0
  let mut r := Protobuf.Reader.over b off len
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none => return (t, !r.bad)
    | some x =>
      if x.number == 2 || x.number == 4 || x.number == 5 then
        if x.wire != 2 then
          return (t, false)
      if x.number == 2 then
        let (v, ok) := mergeHolder b t.data x.off x.len
        if !ok then
          return (t, false)
        t := { t with data := v }
      else if x.number == 4 then
        let (v, ok) := mergeHolder b t.effects x.off x.len
        if !ok then
          return (t, false)
        t := { t with effects := v }
        let mut er := Protobuf.Reader.over b x.off x.len
        let mut more := true
        while more do
          let (er2, ef) := Protobuf.next b er
          er := er2
          match ef with
          | none => more := false
          | some y =>
            if y.number == 15 && y.wire != 2 then
              return (t, false)
      else if x.number == 5 then
        let (v, ok) := mergeHolder b t.events x.off x.len
        if !ok then
          return (t, false)
        t := { t with events := v, hasEvents := true }
  return (t, false)

/-- The user signatures of each transaction in the contents, already in the
`Vec<GenericSignature>` encoding: V1 keeps each list's bytes (`raw`), V2 the signatures without
their alias versions (`parts`), to be counted again. -/
structure SigList where
  raw : Span
  parts : Array Span
  deriving Inhabited

structure SigLists where
  ok : Bool
  v1 : Bool
  lists : Array SigList
  deriving Inhabited

def executionDigestsOk (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let mut c := c0
  for _ in [0:2] do
    let n := length b c
    c := take b n.cur 32
    if n.val != 32 then
      c := fail c errValue
  return c

def contentSignatures (b : ByteArray) (s : Span) : SigLists := Id.run do
  let bad : SigLists := ⟨false, false, #[]⟩
  if s.off > b.size || s.stop > b.size || s.len == 0 then
    return bad
  let t := uleb32 b (start s.off)
  let mut c := t.cur
  if c.err != 0 || c.pos > s.stop then
    return bad
  let mut out : Array SigList := #[]
  if t.val == 0 then
    let n := length b c
    c := n.cur
    if c.err != 0 || c.pos > s.stop || n.val > (s.stop - c.pos) / 66 then
      return bad
    for _ in [0:n.val] do
      c := executionDigestsOk b c
      if c.err != 0 || c.pos > s.stop then
        return bad
    let m := length b c
    c := m.cur
    if c.err != 0 || c.pos > s.stop || m.val > s.stop - c.pos then
      return bad
    for _ in [0:m.val] do
      let st := c.pos
      let k := length b c
      c := k.cur
      if c.err != 0 || c.pos > s.stop || k.val > s.stop - c.pos then
        return bad
      for _ in [0:k.val] do
        c := bytes b c
        if c.err != 0 || c.pos > s.stop then
          return bad
      out := out.push ⟨⟨st, c.pos - st⟩, #[]⟩
    if c.pos != s.stop then
      return bad
    -- Rust zips the digests with the signature lists: the shorter decides
    while out.size > n.val do
      out := out.pop
    return ⟨true, true, out⟩
  else if t.val == 1 then
    let n := length b c
    c := n.cur
    if c.err != 0 || c.pos > s.stop || n.val > (s.stop - c.pos) / 67 then
      return bad
    for _ in [0:n.val] do
      c := executionDigestsOk b c
      if c.err != 0 || c.pos > s.stop then
        return bad
      let k := length b c
      c := k.cur
      if c.err != 0 || c.pos > s.stop || k.val > s.stop - c.pos then
        return bad
      let mut parts : Array Span := #[]
      for _ in [0:k.val] do
        let st := c.pos
        c := bytes b c
        if c.err != 0 || c.pos > s.stop then
          return bad
        parts := parts.push ⟨st, c.pos - st⟩
        let o := option b c
        c := if o.val == 1 then u64 b o.cur else o.cur
        if c.err != 0 || c.pos > s.stop then
          return bad
      out := out.push ⟨⟨0, 0⟩, parts⟩
    if c.pos != s.stop then
      return bad
    return ⟨true, false, out⟩
  return bad

/-- (id, version) of `Object` bytes at `s` as 40 bytes, or empty when they are not an object. -/
def objectKey (b : ByteArray) (s : Span) : ByteArray :=
  let c := object b (start s.off)
  if c.err != 0 || c.pos != s.stop then ByteArray.empty
  else if u8At b s.off == 1 then b.extract (s.off + 1) (s.off + 41)
  else
    let k := tag b (start (s.off + 1)) 6
    let d := if k.val == 0 then structTag b k.cur
      else if k.val == 3 || k.val == 5 then typeTag b k.cur else k.cur
    let n := length b (take b d 9)
    if n.cur.err != 0 || n.val < 32 || n.cur.pos + 32 > s.stop then ByteArray.empty
    else Fast.push64 (b.extract n.cur.pos (n.cur.pos + 32)) (u64At b (d.pos + 1))

def key40 (b : ByteArray) (id : Nat) (version : UInt64) : ByteArray :=
  Fast.push64 (b.extract id (id + 32)) version

/-- Byte order of two keys: 0 when `x` comes first, 1 when they are equal, 2 when `y` does. -/
def keyOrder (x y : ByteArray) : Nat := Id.run do
  let n := if x.size < y.size then x.size else y.size
  for i in [0:n] do
    if x[i]! != y[i]! then
      return if x[i]! < y[i]! then 0 else 2
  return if x.size < y.size then 0 else if x.size == y.size then 1 else 2

/-- The indices of `keys` in key order, equal keys in index order (a bottom-up merge sort: the
object set and the effects' lists come from a source unchecked, so no quadratic search). -/
def sortedKeys (keys : Array ByteArray) : Array Nat := Id.run do
  let n := keys.size
  let mut a : Array Nat := Array.emptyWithCapacity n
  for i in [0:n] do
    a := a.push i
  let mut width := 1
  while width < n do
    let mut out : Array Nat := Array.emptyWithCapacity n
    let mut lo := 0
    while lo < n do
      let mid := if lo + width < n then lo + width else n
      let hi := if lo + 2 * width < n then lo + 2 * width else n
      let mut i := lo
      let mut j := mid
      while i < mid && j < hi do
        if keyOrder keys[a[j]!]! keys[a[i]!]! == 0 then
          out := out.push a[j]!
          j := j + 1
        else
          out := out.push a[i]!
          i := i + 1
      while i < mid do
        out := out.push a[i]!
        i := i + 1
      while j < hi do
        out := out.push a[j]!
        j := j + 1
      lo := hi
    a := out
    width := width * 2
  return a

/-- The last index whose key is `k` (`keys.size` when none), `order` being `sortedKeys keys`. -/
def findKey (keys : Array ByteArray) (order : Array Nat) (k : ByteArray) : Nat := Id.run do
  let mut lo := 0
  let mut hi := order.size
  -- the first position whose key comes after `k`
  while lo < hi do
    let mid := (lo + hi) / 2
    if keyOrder keys[order[mid]!]! k != 2 then
      lo := mid + 1
    else
      hi := mid
  if lo > 0 && keyOrder keys[order[lo - 1]!]! k == 1 then
    return order[lo - 1]!
  return keys.size

structure Keys where
  ok : Bool
  ins : Array ByteArray
  outs : Array ByteArray
  deriving Inhabited

/-- Input keys (`modified_at_versions`) and output keys (`all_changed_objects`) of the effects
at `s`, which must be valid effects filling `s`. -/
def effectKeys (b : ByteArray) (s : Span) : Keys := Id.run do
  let bad : Keys := ⟨false, #[], #[]⟩
  let v := effects b (start s.off)
  if v.err != 0 || v.pos != s.stop then
    return bad
  let mut ins : Array ByteArray := #[]
  let mut outs : Array ByteArray := #[]
  let mut c := u64Struct b (u64 b (executionStatus b (start (s.off + 1)))) 4
  if u8At b s.off == 0 then
    let mav := length b c
    c := vecObjRef b (take b mav.cur (40 * mav.val))
    c := digestNt b c
    let mut lists : Array Span := #[]
    for _ in [0:3] do
      let st := c.pos
      c := vecRefOwner b c
      lists := lists.push ⟨st, c.pos - st⟩
    c := vecObjRef b c
    let utd := length b c
    -- modified_at_versions without the unwrapped-then-deleted objects
    let mut gone : Array ByteArray := Array.emptyWithCapacity utd.val
    for j in [0:utd.val] do
      gone := gone.push (b.extract (utd.cur.pos + 73 * j) (utd.cur.pos + 73 * j + 32))
    let goneOrder := sortedKeys gone
    for i in [0:mav.val] do
      let at_ := mav.cur.pos + 40 * i
      if findKey gone goneOrder (b.extract at_ (at_ + 32)) == gone.size then
        ins := ins.push (key40 b at_ (u64At b (at_ + 32)))
    -- mutated (the second list), created (the first), unwrapped (the third)
    for li in #[1, 0, 2] do
      let n := length b (start lists[li]!.off)
      let mut d := n.cur
      for _ in [0:n.val] do
        outs := outs.push (key40 b d.pos (u64At b (d.pos + 32)))
        d := owner b (objRef b d)
    return ⟨true, ins, outs⟩
  c := digestNt b c
  let g := option b c
  c := if g.val == 1 then u32 b g.cur else g.cur
  c := vecDigestNt b (optDigestNt b c)
  let lamport := u64At b c.pos
  c := u64 b c
  let n := length b c
  -- (id, input exists, input version, output kind, package version, id operation)
  let mut ids : Array Nat := #[]
  let mut inEx : Array Bool := #[]
  let mut kinds : Array Nat := #[]
  let mut pkgV : Array UInt64 := #[]
  let mut ops : Array Nat := #[]
  c := n.cur
  for _ in [0:n.val] do
    ids := ids.push c.pos
    c := objectId b c
    let ex := u8At b c.pos == 1
    inEx := inEx.push ex
    if ex then
      ins := ins.push (key40 b ids[ids.size - 1]! (u64At b (c.pos + 1)))
    c := objectIn b c
    kinds := kinds.push (u8At b c.pos)
    pkgV := pkgV.push (u64At b (c.pos + 1))
    c := objectOut b c
    ops := ops.push (u8At b c.pos)
    c := take b c 1
  -- mutated: input exists, written; created: no input, written, id created; unwrapped: no
  -- input, an object written, id operation none
  for pass in [0:3] do
    for i in [0:ids.size] do
      let k := kinds[i]!
      let take_ :=
        if pass == 0 then inEx[i]! && (k == 1 || k == 2)
        else if pass == 1 then !inEx[i]! && ops[i]! == 1 && (k == 1 || k == 2)
        else !inEx[i]! && ops[i]! == 0 && k == 1
      if take_ then
        outs := outs.push (key40 b ids[i]! (if k == 2 then pkgV[i]! else lamport))
  return ⟨true, ins, outs⟩

structure Converted where
  /-- Empty when the conversion succeeded. -/
  err : String
  blob : ByteArray
  deriving Inhabited

def convFail (e : String) : Converted := ⟨e, ByteArray.empty⟩

/-- The largest blob a conversion makes: zui's bound on a checkpoint blob (`max_blob`, 1 GiB,
SUI-SPEC §5). The proto is bounded too (zstd stops at 1 GiB), but the blob is not bounded by it:
the effects may list one object's key any number of times (`changed_objects` is a vector), and
each listing copies the whole object, so a small proto can ask for petabytes. -/
def maxBlob : Nat := 1073741824

/-- Converts a `sui.rpc.v2.Checkpoint` message into the checkpoint blob, refusing it (before
building it) when the blob would be over `limit` bytes. -/
def protoToBlobUpTo (p : ByteArray) (limit : Nat) : Converted := Id.run do
  let mut summary := notFound
  let mut contents := notFound
  let mut epoch : UInt64 := 0
  let mut sig : Span := ⟨0, 0⟩
  let mut bitmap : Span := ⟨0, 0⟩
  let mut txs : Array ProtoTx := #[]
  let mut objs : Array Span := #[]
  let mut r := Protobuf.Reader.over p 0 p.size
  let mut more := true
  while more do
    let (r2, f) := Protobuf.next p r
    r := r2
    match f with
    | none => more := false
    | some x =>
      if x.number == 1 then
        if x.wire != 0 then
          return convFail "sequence_number is not a varint"
      else if x.number == 2 then
        if x.wire != 2 || !(utf8Valid p x.off (x.off + x.len)) then
          return convFail "digest is not a string"
      else if x.number >= 3 && x.number <= 7 then
        if x.wire != 2 then
          return convFail s!"field {x.number} is not length-delimited"
        if x.number == 3 then
          let (v, ok) := mergeHolder p summary x.off x.len
          if !ok then
            return convFail "bad summary"
          summary := v
        else if x.number == 4 then
          let mut sr := Protobuf.Reader.over p x.off x.len
          let mut smore := true
          while smore do
            let (sr2, sf) := Protobuf.next p sr
            sr := sr2
            match sf with
            | none => smore := false
            | some y =>
              if y.number == 1 then
                if y.wire != 0 then
                  return convFail "signature epoch is not a varint"
                epoch := y.varint
              else if y.number == 2 || y.number == 3 then
                if y.wire != 2 then
                  return convFail "bad signature field"
                if y.number == 2 then
                  sig := ⟨y.off, y.len⟩
                else
                  bitmap := ⟨y.off, y.len⟩
          if sr.bad then
            return convFail "bad signature"
        else if x.number == 5 then
          let (v, ok) := mergeHolder p contents x.off x.len
          if !ok then
            return convFail "bad contents"
          contents := v
        else if x.number == 6 then
          let (t, ok) := mergeTx p ⟨notFound, notFound, false, notFound⟩ x.off x.len
          if !ok then
            return convFail "bad transaction"
          txs := txs.push t
        else
          let mut orr := Protobuf.Reader.over p x.off x.len
          let mut omore := true
          while omore do
            let (or2, of) := Protobuf.next p orr
            orr := or2
            match of with
            | none => omore := false
            | some y =>
              if y.number == 1 then
                if y.wire != 2 then
                  return convFail "bad object"
                let (v, ok) := mergeHolder p notFound y.off y.len
                if !ok then
                  return convFail "bad object"
                if !v.set then
                  return convFail "object without bcs"
                objs := objs.push v.span
          if orr.bad then
            return convFail "bad object set"
  if r.bad then
    return convFail "malformed protobuf"
  if !summary.set || !contents.set then
    return convFail "summary or contents missing"
  if sig.len != 48 then
    return convFail "signature is not 48 bytes"
  let sl := contentSignatures p contents.span
  if !sl.ok then
    return convFail "bad contents signatures"
  let ntx := if txs.size < sl.lists.size then txs.size else sl.lists.size
  -- the object set's keys; a repeated key keeps the last object
  let mut okeys : Array ByteArray := #[]
  for o in objs do
    let k := objectKey p o
    if k.size == 0 then
      return convFail "an object does not decode"
    okeys := okeys.push k
  let order := sortedKeys okeys
  let mut out := ByteArray.emptyWithCapacity (p.size + p.size / 8 + 4096)
  out := out.push 1
  out := out ++ summary.span.bytes p
  out := Fast.push64 out epoch
  out := out ++ sig.bytes p
  out := putUleb out bitmap.len
  out := out ++ bitmap.bytes p
  out := out ++ contents.span.bytes p
  out := putUleb out ntx
  for i in [0:ntx] do
    let t := txs[i]!
    if !t.data.set || !t.effects.set || (t.hasEvents && !t.events.set) then
      return convFail "transaction data, effects or events missing"
    out := (((out.push 1).push 0).push 0).push 0
    out := out ++ t.data.span.bytes p
    let s := sl.lists[i]!
    if sl.v1 then
      out := out ++ s.raw.bytes p
    else
      out := putUleb out s.parts.size
      for part in s.parts do
        out := out ++ part.bytes p
    out := out ++ t.effects.span.bytes p
    if t.hasEvents then
      out := out.push 1
      out := out ++ t.events.span.bytes p
    else
      out := out.push 0
    let ks := effectKeys p t.effects.span
    if !ks.ok then
      return convFail "effects do not decode"
    for which in [0:2] do
      let keys := if which == 0 then ks.ins else ks.outs
      let mut found : Array Nat := #[]
      for k in keys do
        let at_ := findKey okeys order k
        if at_ < okeys.size then
          found := found.push at_
      -- the size first: every key may name the same large object
      let mut need := out.size + 10
      for j in found do
        need := need + objs[j]!.len
        if need > limit then
          return convFail s!"the blob would be over {limit} bytes"
      out := putUleb out found.size
      for j in found do
        out := out ++ objs[j]!.bytes p
    if out.size > limit then
      return convFail s!"the blob would be over {limit} bytes"
  if out.size > limit then
    return convFail s!"the blob would be over {limit} bytes"
  return ⟨"", out⟩

/-- `protoToBlobUpTo` with zui's bound on a blob, `maxBlob`. -/
def protoToBlob (p : ByteArray) : Converted := protoToBlobUpTo p maxBlob

/-- `<seq>.binpb.zst` (zstd, then the proto) to the checkpoint blob. -/
def archiveToBlob (z : ByteArray) : Converted :=
  let (p, why) := Zstd.decompress z
  if why != "" then convFail ("zstd: " ++ why) else protoToBlob p

end Sui
