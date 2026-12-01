import Encoding.Bcs
import ConfJson

/-!
# Suite `bcs-codec`: the reader's BCS primitives

zui's `vectors/bcs-codec/vectors.jsonl` (`tools/truth/bcs-types` over crates.io `bcs` 0.1.6, the
codec sui-types links): an input, a probe type, and what `bcs::from_bytes` made of it, either
the re-encoded bytes (`ok`) or the error kind (`err`). The probe types are Rust types of the truth
tool (`main.rs`): integers, `bool`, `Option<u32>`, unit, `[u8; 4]`, a tuple, `Vec<u8>`, `String`,
vectors, an enum `E`, a struct `S`, two `BTreeMap`s, and three recursive types for the depth limit.

The client has no generic decoder: it reads Sui's types with the primitives of `Encoding.Bcs`
(`uleb32`, `length`, `tag`, `option`, `bool`, the fixed-width integers, `bytes`, `string`,
`enter`/`leave` for the container depth, `finish`, `lessAt` for map key order), the way
`Sui.Types` composes them. Each probe type here is that same composition for the probe's Rust
type, as serde's derive drives `bcs` (named containers, that is structs, newtype structs and
enums, count toward the depth of 500; tuples, options, sequences and maps do not). A value is
accepted when it decodes and nothing follows it; since BCS is canonical, Rust's re-encoding must
then be the input itself. A refusal must carry the same error kind (`kind()` in the truth tool).
-/

namespace Conf.Codec
open Bcs

/-- The truth tool's names for the reader's error codes. -/
def kindName (e : Nat) : String :=
  if e == errEnd then "EndOfInput"
  else if e == errUleb then "InvalidUleb"
  else if e == errLength then "LengthTooLarge"
  else if e == errBool then "InvalidBool"
  else if e == errTag then "InvalidEnumTag"
  else if e == errUtf8 then "InvalidUtf8"
  else if e == errDepth then "DepthExceeded"
  else if e == errTrailing then "TrailingBytes"
  else if e == errOrder then "NonCanonical"
  else "Other"

/-- `enum E { A, B(u32), C { x: u8, y: bool }, D(Vec<u8>), F(u8, u16) }`. -/
def enumE (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 5
  let c := t.cur
  let c1 := if t.val == 0 then c
    else if t.val == 1 then u32 b c
    else if t.val == 2 then bool b (u8 b c)
    else if t.val == 3 then bytes b c
    else u16 b (u8 b c)
  leave c1

/-- `n` values read by `one` — a sequence's elements. -/
def vecE (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    c := enumE b c
    if c.err != 0 then
      break
  return c

/-- `struct S { a: u16, b: Option<String>, c: [u8; 4], d: (u8, u16), e: Vec<E> }`. -/
def structS (b : ByteArray) (c0 : Cur) : Cur :=
  let c := u16 b (enter c0)
  let o := option b c
  let c := if o.val == 1 then string b o.cur else o.cur
  let c := u16 b (u8 b (take b c 4))
  leave (vecE b c)

/-- `enum Nest { Nil, Cons(Box<Nest>) }`. -/
partial def nest (b : ByteArray) (c0 : Cur) : Cur :=
  let t := tag b (enter c0) 2
  if t.cur.err != 0 then t.cur
  else if t.val == 0 then leave t.cur
  else leave (nest b t.cur)

/-- `struct NT(Option<Box<NT>>)`. -/
partial def newtypeNest (b : ByteArray) (c0 : Cur) : Cur :=
  let o := option b (enter c0)
  if o.cur.err != 0 then o.cur
  else if o.val == 0 then leave o.cur
  else leave (newtypeNest b o.cur)

/-- `struct Wrapper { v: Vec<Wrapper> }`. -/
partial def wrapperNest (b : ByteArray) (c0 : Cur) : Cur := Id.run do
  let n := length b (enter c0)
  let mut c := n.cur
  for _ in [0:n.val] do
    c := wrapperNest b c
    if c.err != 0 then
      break
  return leave c

/-- A `BTreeMap` whose keys are `u8` (`str` false) or `String` (`str` true) and values `u8`:
the length, then each key, which must sort strictly after the previous one by its encoded bytes
(bcs `MapDeserializer`), then its value. -/
def map (b : ByteArray) (str : Bool) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  let mut prevOff := 0
  let mut prevLen := 0
  for i in [0:n.val] do
    let k := c.pos
    c := if str then string b c else u8 b c
    if c.err != 0 then
      break
    if i > 0 && !(lessAt b prevOff prevLen k (c.pos - k)) then
      c := fail c errOrder
      break
    prevOff := k
    prevLen := c.pos - k
    c := u8 b c
    if c.err != 0 then
      break
  return c

/-- A sequence of `u32`, of `Vec<u8>` or of `Option<u8>` (`what` 0, 1, 2). -/
def vecOf (b : ByteArray) (what : Nat) (c0 : Cur) : Cur := Id.run do
  let n := length b c0
  let mut c := n.cur
  for _ in [0:n.val] do
    if what == 0 then
      c := u32 b c
    else if what == 1 then
      c := bytes b c
    else
      let o := option b c
      c := if o.val == 1 then u8 b o.cur else o.cur
    if c.err != 0 then
      break
  return c

/-- Decodes `b` as probe type `ty`; the error code (0: accepted), or `none` for an unknown type. -/
def probe (ty : String) (b : ByteArray) : Option Nat :=
  let c := start 0
  let r : Option Cur :=
    if ty == "bool" then some (bool b c)
    else if ty == "u8" then some (u8 b c)
    else if ty == "u16" then some (u16 b c)
    else if ty == "u32" then some (u32 b c)
    else if ty == "u64" then some (u64 b c)
    else if ty == "u128" then some (u128 b c)
    else if ty == "opt_u32" then
      let o := option b c
      some (if o.val == 1 then u32 b o.cur else o.cur)
    else if ty == "unit" || ty == "unit_struct" then some c
    else if ty == "array4" then some (take b c 4)
    else if ty == "tuple_u8_bool" then some (bool b (u8 b c))
    else if ty == "bytes" then some (bytes b c)
    else if ty == "string" then some (string b c)
    else if ty == "vec_u32" then some (vecOf b 0 c)
    else if ty == "vec_vec_u8" then some (vecOf b 1 c)
    else if ty == "vec_opt_u8" then some (vecOf b 2 c)
    else if ty == "enum" then some (enumE b c)
    else if ty == "struct" then some (structS b c)
    else if ty == "map_u8_u8" then some (map b false c)
    else if ty == "map_str_u8" then some (map b true c)
    else if ty == "nest" then some (nest b c)
    else if ty == "newtype_nest" then some (newtypeNest b c)
    else if ty == "wrapper_nest" then some (wrapperNest b c)
    else none
  match r with
  | none => none
  | some cur => some (finish b cur).err

/-- Runs every vector of `path`; (items, disagreements). -/
def run (path : String) : IO (Nat × Nat) := do
  let raw ← IO.FS.readBinFile path
  let mut items := 0
  let mut differ := 0
  for l in lines raw do
    let id := strAt l (field l "id")
    let ty := strAt l (field l "type")
    let input := hexAt l (field l "in")
    let okAt := field l "ok"
    let want := if okAt != 0 then "ok " ++ strAt l okAt else "err " ++ strAt l (field l "err")
    items := items + 1
    let got := match probe ty input with
      | none => "unknown probe type"
      | some e => if e == 0 then "ok " ++ Hex.encode input else "err " ++ kindName e
    if got != want then
      differ := differ + 1
      IO.println s!"DIFF bcs-codec {id}: want {want} got {got}"
  return (items, differ)

end Conf.Codec
