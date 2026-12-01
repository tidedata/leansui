import Sui.Verify
import Encoding.Hex

/-! The BCS reader's rules, and damaged checkpoints caught by the check meant for them.

First the reader on its own: ULEB128 in its shortest form only, the 2^31 − 1 length cap, bools
and option tags of 0 or 1, UTF-8 as Rust's `str::from_utf8` takes it, the depth limit of 500 and
trailing bytes. Then real checkpoints (9769, V1 contents and effects; 342451160, V2) damaged in
one place each: the blob must be refused by the decoder for a broken encoding, and by the right
digest or object check when the encoding is fine but a value changed. The certificate is not the
point here (the summary is untouched), so these run without the BLS pairing: `BlsCheck` says
it passed. -/

open Sui
open Bcs

def bytesOf (xs : Array Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for x in xs do
    b := b.push x.toUInt8
  return b

def numText (n : Num) : String :=
  if n.cur.err == 0 then s!"{n.val} ({n.cur.pos} bytes)" else errName n.cur.err

def strOk (xs : Array Nat) : String :=
  let b := bytesOf xs
  let c := string b (start 0)
  if c.err == 0 then "ok" else errName c.err

/-- `Vec<u8>` with a typed length: n then n bytes. -/
def withLen (xs : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[xs.size]
  for x in xs do
    out := out.push x
  return out

def idOk (xs : Array Nat) : String :=
  let c := identifier (bytesOf (withLen xs)) (start 0)
  if c.err == 0 then "ok" else errName c.err

def readerTests : IO Unit := do
  IO.println "ULEB128:"
  IO.println s!"  7f: {numText (uleb32 (bytesOf #[0x7f]) (start 0))}"
  IO.println s!"  80 01: {numText (uleb32 (bytesOf #[0x80, 0x01]) (start 0))}"
  IO.println s!"  ff ff ff ff 0f: {numText (uleb32 (bytesOf #[0xff, 0xff, 0xff, 0xff, 0x0f]) (start 0))}"
  IO.println s!"  80 00 (not shortest): {numText (uleb32 (bytesOf #[0x80, 0x00]) (start 0))}"
  IO.println s!"  ff ff ff ff 10 (over 2^32): {numText (uleb32 (bytesOf #[0xff, 0xff, 0xff, 0xff, 0x10]) (start 0))}"
  IO.println s!"  80 80 80 80 80 (six bytes): {numText (uleb32 (bytesOf #[0x80, 0x80, 0x80, 0x80, 0x80, 0x01]) (start 0))}"
  IO.println s!"  80 (cut short): {numText (uleb32 (bytesOf #[0x80]) (start 0))}"
  IO.println s!"  length 2^31 - 1: {numText (length (bytesOf #[0xff, 0xff, 0xff, 0xff, 0x07]) (start 0))}"
  IO.println s!"  length 2^31: {numText (length (bytesOf #[0x80, 0x80, 0x80, 0x80, 0x08]) (start 0))}"
  IO.println "bool, option, enum tag:"
  IO.println s!"  bool 1: {errName (bool (bytesOf #[1]) (start 0)).err}, bool 2: {errName (bool (bytesOf #[2]) (start 0)).err}"
  IO.println s!"  option tag 2: {numText (option (bytesOf #[2]) (start 0))}"
  IO.println s!"  tag 3 of 3 variants: {numText (tag (bytesOf #[3]) (start 0) 3)}"
  IO.println "UTF-8 (Rust str::from_utf8):"
  IO.println s!"  \"héllo\": {strOk (withLen #[0x68, 0xc3, 0xa9, 0x6c, 0x6c, 0x6f])}"
  IO.println s!"  U+10FFFF: {strOk (withLen #[0xf4, 0x8f, 0xbf, 0xbf])}"
  IO.println s!"  overlong '/' (c0 af): {strOk (withLen #[0xc0, 0xaf])}"
  IO.println s!"  overlong (e0 80 af): {strOk (withLen #[0xe0, 0x80, 0xaf])}"
  IO.println s!"  surrogate U+D800 (ed a0 80): {strOk (withLen #[0xed, 0xa0, 0x80])}"
  IO.println s!"  above U+10FFFF (f4 90 80 80): {strOk (withLen #[0xf4, 0x90, 0x80, 0x80])}"
  IO.println s!"  cut inside a character: {strOk (withLen #[0x61, 0xe2, 0x82])}"
  IO.println s!"  string longer than the input: {strOk #[5, 0x61]}"
  IO.println "identifiers:"
  IO.println s!"  coin: {idOk #[99, 111, 105, 110]}, _x: {idOk #[95, 120]}, _: {idOk #[95]}, 1a: {idOk #[49, 97]}, a-b: {idOk #[97, 45, 98]}"
  IO.println "depth (TypeTag::vector nested):"
  for n in #[498, 499, 500] do
    -- n vectors around a bool: n + 1 enums
    let mut xs : Array Nat := #[]
    for _ in [0:n] do
      xs := xs.push 6
    xs := xs.push 0
    let c := typeTag (bytesOf xs) (start 0)
    IO.println s!"  {n} vectors of bool: {if c.err == 0 then "ok" else errName c.err}"
  IO.println "trailing bytes:"
  let b := bytesOf #[1, 0]
  IO.println s!"  bool then one more byte: {errName (finish b (bool b (start 0))).err}"

-- ------------------------------------------------------------------ damaged checkpoints

def assumeBls : BlsCheck := ⟨true, true⟩

def verdictOf (c : Committee) (b : ByteArray) : String :=
  let r := index b
  if r.err != 0 then s!"decode ({errName r.err} at {r.at_})"
  else
    let v := verifyIndexed c b r.idx none assumeBls
    if !v.isOk then v.name
    else
      let o := verifyOutputObjects b r.idx
      if o.isOk then "ok" else o.name

def flipAt (b : ByteArray) (at_ : Nat) (x : UInt8) : ByteArray := b.set! at_ (b[at_]! ^^^ x)

def setByte (b : ByteArray) (at_ : Nat) (x : UInt8) : ByteArray := b.set! at_ x

/-- The first transaction that has events. -/
def firstWithEvents (ix : Index) : Nat := Id.run do
  for i in [0:ix.txs.size] do
    if ix.txs[i]!.hasEvents then
      return i
  return 0

def damage (name : String) (committee : Committee) : IO Unit := do
  let b ← IO.FS.readBinFile s!"tests/fixtures/chk/{name}.chk"
  let ix := (index b).idx
  IO.println s!"checkpoint {name}:"
  IO.println s!"  as it is: {verdictOf committee b}"
  IO.println s!"  one byte appended: {verdictOf committee (b.push 0)}"
  IO.println s!"  last byte cut: {verdictOf committee (b.extract 0 (b.size - 1))}"
  -- the transaction count written in two bytes, 80|n 00 (not the shortest form)
  let at_ := ix.contents.stop
  let n := ix.txs.size
  let long := ((b.extract 0 at_).push (n.toUInt8 ||| 0x80)).push 0 ++ b.extract (at_ + 1) b.size
  IO.println s!"  transaction count not in shortest form: {verdictOf committee long}"
  let tx := ix.txs[n - 1]!
  -- the intent before the last transaction's data: 00 00 00 must be the transaction intent
  IO.println s!"  intent scope 1 instead of 0: {verdictOf committee (setByte b (tx.data.off - 3) 1)}"
  -- the sender's signature flag set to 4 (BLS, not a user signature)
  let sg := ix.sigs[tx.sigFirst]!
  IO.println s!"  user signature flag 4: {verdictOf committee (setByte b (sg.off + 1) 4)}"
  -- the effects' own transaction digest: its length byte 31 instead of 32
  let refs := effectsRefs b tx.effects
  IO.println s!"  effects' transaction digest of length 31: {verdictOf committee (setByte b (refs.txDigest - 1) 31)}"
  IO.println s!"  effects' transaction digest changed: {verdictOf committee (flipAt b refs.txDigest 1)}"
  -- gas budget of the last transaction (its last 8 bytes before the expiration): a value change
  IO.println s!"  a byte of transaction data changed: {verdictOf committee (flipAt b (tx.data.stop - 2) 0x40)}"
  let si := SigInfo.parse b ix.sig
  IO.println s!"  certificate bitmap cookie changed: {verdictOf committee (flipAt b si.bitmap.off 1)}"
  let e := firstWithEvents ix
  let et := ix.txs[e]!
  if et.hasEvents then
    -- the last byte of the last event's contents (a Vec<u8>): a value change
    IO.println s!"  last byte of tx {e}'s events changed: {verdictOf committee (flipAt b (et.events.stop - 1) 1)}"
    -- the first event's module name: `transaction_module` is an Identifier
    let modAt := (length b (start et.events.off)).cur.pos + 32 + 1
    IO.println s!"  an event's module name made 'a-…': {verdictOf committee (setByte (setByte b modAt 97) (modAt + 1) 45)}"
  -- the last byte of an output object: a value change caught by the object check
  let lastObj := ix.objs[ix.objs.size - 1]!
  IO.println s!"  storage rebate of the last output object changed: {verdictOf committee (flipAt b (lastObj.stop - 1) 1)}"

def main : IO Unit := do
  readerTests
  -- committees for the epoch checks only (the keys are not used without the pairing)
  let e0 ← IO.FS.readBinFile "tests/fixtures/chk/0.chk"
  let gi := (index e0).idx
  let c0 := (Committee.ofGenesis e0 gi).committee
  damage "9769" c0
  -- epoch 1304: the committee from 342451160's end-of-epoch data
  let b ← IO.FS.readBinFile "tests/fixtures/chk/342451161.chk"
  let e1304 ← IO.FS.readBinFile "tests/fixtures/chk/342451160.chk"
  let c1304 := (Committee.ofSummary e1304 (Summary.parse e1304 (index e1304).idx.summary)).committee
  IO.println s!"checkpoint 342451161 under the committee from 342451160 (all but the pairing): {verdictOf c1304 b}"
  damage "342451161" c1304
