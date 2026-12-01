import Fast

/-!
# BCS, read strictly and in place

BCS (Binary Canonical Serialization) is the encoding of every Sui value. It has exactly one
encoding per value, so a node can keep the bytes it was sent and hash them, and never needs to
decode and re-encode. This reader therefore does not build values: it walks the bytes of the
original `ByteArray`, checks them, and reports where things are (offsets). Callers read the
fields they want straight from the buffer.

The rules are those of the `bcs` crate 0.1.6 that Sui uses (and of zui's `src/bcs`, which is
proven against it; its Lean model is `lean/Zui/Bcs`):

* integers are fixed-width little-endian; `bool` is the byte 0 or 1, anything else is refused;
* lengths and enum variant indices are ULEB128 of a `u32`, in the shortest form: no trailing zero
  byte (`80 00` is refused), at most five bytes, value below 2^32;
* a sequence length is at most 2^31 − 1;
* `Option` is a tag byte 0 or 1, then the value;
* strings must be valid UTF-8 (Rust's `str::from_utf8`: no overlong forms, no surrogates,
  nothing above U+10FFFF);
* named containers (structs, newtypes, enums) nest at most 500 deep: `enter` and `leave`
  count that (tuples, options and sequences do not count);
* maps must have strictly increasing keys, compared as serialized bytes;
* a value must use up its input exactly (`finish`).

## The cursor

A `Cur` is a position in the buffer, the depth still allowed, and an error code. Every step
here is *sticky*: given a cursor that has already failed, it returns it unchanged. So a value
made of parts is checked by running the parts one after the other, and looking at `err` once
at the end. A length read from the wire is never trusted for arithmetic before it has been
compared with what is left of the buffer, and the buffer bounds every loop: each element of a
sequence takes at least one byte or fails.
-/

namespace Bcs

-- error codes (0 is "no error")
def errEnd : Nat := 1
def errUleb : Nat := 2
def errLength : Nat := 3
def errBool : Nat := 4
def errTag : Nat := 5
def errUtf8 : Nat := 6
def errDepth : Nat := 7
def errTrailing : Nat := 8
/-- A value that has the right shape but that its Rust type refuses (a digest that is not 32
bytes, a bad identifier, a bad signature, ...). -/
def errValue : Nat := 9
/-- Map keys out of order or repeated. -/
def errOrder : Nat := 10

def errName (e : Nat) : String :=
  if e == 0 then "ok"
  else if e == errEnd then "end of input"
  else if e == errUleb then "bad ULEB128"
  else if e == errLength then "length too large"
  else if e == errBool then "bad bool"
  else if e == errTag then "bad enum tag"
  else if e == errUtf8 then "bad UTF-8"
  else if e == errDepth then "too deep"
  else if e == errTrailing then "trailing bytes"
  else if e == errValue then "invalid value"
  else if e == errOrder then "map keys out of order"
  else "error"

def maxDepth : Nat := 500
def maxLength : Nat := 0x7FFFFFFF

/-- A byte range of the buffer: `off` and `len`. -/
structure Span where
  off : Nat
  len : Nat
  deriving Inhabited

def Span.stop (s : Span) : Nat := s.off + s.len

/-- The bytes of `s` (a copy). -/
def Span.bytes (s : Span) (b : ByteArray) : ByteArray := b.extract s.off (s.off + s.len)

/-- Position, remaining container depth, error code (0: none). -/
structure Cur where
  pos : Nat
  depth : Nat
  err : Nat
  deriving Inhabited

/-- A cursor at `pos` with the full depth allowance. -/
def start (pos : Nat) : Cur := ⟨pos, maxDepth, 0⟩

@[inline] def Cur.ok (c : Cur) : Bool := c.err == 0

/-- Fails `c` with `e`, unless it has already failed. -/
def fail (c : Cur) (e : Nat) : Cur := if c.err != 0 then c else { c with err := e }

/-- Fails `c` with `errValue` when `cond` is false. -/
def check (c : Cur) (cond : Bool) : Cur := if c.err != 0 || cond then c else { c with err := errValue }

/-- Skips `n` bytes. The position never passes the end of the buffer. -/
def take (b : ByteArray) (c : Cur) (n : Nat) : Cur :=
  if c.err != 0 then c
  else if n > b.size - c.pos then { c with err := errEnd }
  else { c with pos := c.pos + n }

/-- A cursor and a number read with it (0 when it failed). -/
structure Num where
  cur : Cur
  val : Nat
  deriving Inhabited

/-- Canonical ULEB128 of a `u32`, exactly as bcs `parse_u32_from_uleb128`. -/
def uleb32 (b : ByteArray) (c : Cur) : Num := Id.run do
  if c.err != 0 then
    return ⟨c, 0⟩
  let mut value : Nat := 0
  let mut shift : Nat := 0
  let mut p := c.pos
  while shift < 32 do
    if p >= b.size then
      return ⟨{ c with pos := p, err := errEnd }, 0⟩
    let byte := b[p]!.toNat
    p := p + 1
    let digit := byte % 128
    value := value + (digit <<< shift)
    if digit == byte then
      if shift > 0 && digit == 0 then
        return ⟨{ c with pos := p, err := errUleb }, 0⟩
      if value > 0xFFFFFFFF then
        return ⟨{ c with pos := p, err := errUleb }, 0⟩
      return ⟨{ c with pos := p }, value⟩
    shift := shift + 7
  return ⟨{ c with pos := p, err := errUleb }, 0⟩

/-- A sequence length: ULEB128, at most 2^31 − 1. -/
def length (b : ByteArray) (c : Cur) : Num :=
  let n := uleb32 b c
  if n.cur.err == 0 && n.val > maxLength then ⟨{ n.cur with err := errLength }, 0⟩ else n

/-- An enum variant index below `count`. -/
def tag (b : ByteArray) (c : Cur) (count : Nat) : Num :=
  let n := uleb32 b c
  if n.cur.err == 0 && n.val >= count then ⟨{ n.cur with err := errTag }, 0⟩ else n

/-- An `Option`'s tag byte: 0 or 1. -/
def option (b : ByteArray) (c : Cur) : Num :=
  if c.err != 0 then ⟨c, 0⟩
  else if c.pos >= b.size then ⟨{ c with err := errEnd }, 0⟩
  else
    let t := b[c.pos]!.toNat
    if t > 1 then ⟨{ c with pos := c.pos + 1, err := errTag }, 0⟩
    else ⟨{ c with pos := c.pos + 1 }, t⟩

def bool (b : ByteArray) (c : Cur) : Cur :=
  if c.err != 0 then c
  else if c.pos >= b.size then { c with err := errEnd }
  else if b[c.pos]! > 1 then { c with pos := c.pos + 1, err := errBool }
  else { c with pos := c.pos + 1 }

-- fixed-width integers
@[inline] def u8 (b : ByteArray) (c : Cur) : Cur := take b c 1
@[inline] def u16 (b : ByteArray) (c : Cur) : Cur := take b c 2
@[inline] def u32 (b : ByteArray) (c : Cur) : Cur := take b c 4
@[inline] def u64 (b : ByteArray) (c : Cur) : Cur := take b c 8
@[inline] def u128 (b : ByteArray) (c : Cur) : Cur := take b c 16
@[inline] def u256 (b : ByteArray) (c : Cur) : Cur := take b c 32

-- values at an offset (the caller has checked the bytes are there)
@[inline] def u8At (b : ByteArray) (o : Nat) : Nat := if o < b.size then b[o]!.toNat else 0
@[inline] def u16At (b : ByteArray) (o : Nat) : Nat := (Fast.le16 b o).toNat
@[inline] def u32At (b : ByteArray) (o : Nat) : Nat := (Fast.le32 b o).toNat
@[inline] def u64At (b : ByteArray) (o : Nat) : UInt64 := Fast.le64 b o

/-- `vector<u8>` / `Vec<u8>`: a length and that many bytes. -/
def bytes (b : ByteArray) (c : Cur) : Cur :=
  let n := length b c
  take b n.cur n.val

/-- `n` items of `size` bytes each, as a sequence of fixed-size elements is skipped. -/
def fixedItems (b : ByteArray) (c : Cur) (n size : Nat) : Cur :=
  if c.err != 0 then c
  else if size > 0 && n > (b.size - c.pos) / size then { c with err := errEnd }
  else take b c (n * size)

/-- A sequence of elements of `size` bytes each. -/
def fixedVec (b : ByteArray) (c : Cur) (size : Nat) : Cur :=
  let n := length b c
  fixedItems b n.cur n.val size

/-- True when `b[start, stop)` is valid UTF-8 (Rust `str::from_utf8`). -/
def utf8Valid (b : ByteArray) (start stop : Nat) : Bool := Id.run do
  let mut i := start
  while i < stop do
    let x := b[i]!
    if x < 0x80 then
      i := i + 1
      continue
    -- the number of continuation bytes, and the range allowed for the first of them
    let mut need := 0
    let mut lo : UInt8 := 0x80
    let mut hi : UInt8 := 0xBF
    if x >= 0xC2 && x <= 0xDF then
      need := 1
    else if x == 0xE0 then
      need := 2
      lo := 0xA0
    else if (x >= 0xE1 && x <= 0xEC) || x == 0xEE || x == 0xEF then
      need := 2
    else if x == 0xED then
      need := 2
      hi := 0x9F
    else if x == 0xF0 then
      need := 3
      lo := 0x90
    else if x >= 0xF1 && x <= 0xF3 then
      need := 3
    else if x == 0xF4 then
      need := 3
      hi := 0x8F
    else
      return false
    if i + need >= stop then
      return false
    let y := b[i + 1]!
    if y < lo || y > hi then
      return false
    for k in [2:need + 1] do
      let z := b[i + k]!
      if z < 0x80 || z > 0xBF then
        return false
    i := i + need + 1
  return true

/-- A UTF-8 string: a length, that many bytes, and the UTF-8 check. Not a container. -/
def string (b : ByteArray) (c : Cur) : Cur :=
  let n := length b c
  let d := take b n.cur n.val
  if d.err != 0 then d
  else if utf8Valid b n.cur.pos d.pos then d
  else { d with err := errUtf8 }

/-- Entering a named container (struct, newtype struct, enum). -/
def enter (c : Cur) : Cur :=
  if c.err != 0 then c
  else if c.depth == 0 then { c with err := errDepth }
  else { c with depth := c.depth - 1 }

def leave (c : Cur) : Cur := { c with depth := c.depth + 1 }

/-- Nothing may follow the value. -/
def finish (b : ByteArray) (c : Cur) : Cur :=
  if c.err != 0 then c
  else if c.pos != b.size then { c with err := errTrailing }
  else c

/-- Ends a value that must stop exactly at `stop` (a value inside a larger buffer). -/
def finishAt (c : Cur) (stop : Nat) : Cur :=
  if c.err != 0 then c
  else if c.pos != stop then { c with err := errTrailing }
  else c

/-- Byte-wise comparison of `b[o1, o1+n1)` with `b[o2, o2+n2)`: true when the first is strictly
smaller (a proper prefix is smaller). BCS orders map keys this way. -/
def lessAt (b : ByteArray) (o1 n1 o2 n2 : Nat) : Bool := Id.run do
  let n := if n1 < n2 then n1 else n2
  for i in [0:n] do
    let x := b[o1 + i]!
    let y := b[o2 + i]!
    if x < y then
      return true
    if x > y then
      return false
  return n1 < n2

/-- ULEB128 encoding of `v`, appended to `out`. -/
def putUleb (out : ByteArray) (v : Nat) : ByteArray := Id.run do
  let mut o := out
  let mut x := v
  while x >= 0x80 do
    o := o.push (x % 128 + 128).toUInt8
    x := x / 128
  return o.push x.toUInt8

/-- Size in bytes of the ULEB128 encoding of `v`. -/
def ulebLen (v : Nat) : Nat := Id.run do
  let mut n := 1
  let mut x := v
  while x >= 0x80 do
    x := x / 128
    n := n + 1
  return n

end Bcs
