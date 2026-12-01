/-!
# Protocol buffers: the wire format, read in place

Just enough of proto3's wire format to take apart a message: a field is a key (varint:
`number << 3 | wire type`) and a value, which is a varint (type 0), 8 bytes (1), a
length-delimited string of bytes (2) or 4 bytes (5); types 3 and 4 open and close a group
(deprecated). Nothing is copied: a field's value is an offset and a length in the original buffer,
and an embedded message is read by starting another `Reader` on its range.

A group is given to the caller as a field of wire type 3, not skipped: prost skips a group only
when its number is unknown to the message, and for a field it decodes (`uint64::merge`,
`string::merge`, `message::merge`, ...) `check_wire_type` refuses StartGroup. So a caller refuses
a field it decodes whose wire type is not the one expected, a group included, and passes over a
number it does not decode, whatever its wire type, as prost passes over unknown fields.

The rules are prost's (`decode_varint`, `decode_key`, `skip_field`): a varint has at most ten
bytes, and the tenth must be 0 or 1 (no bits past the 64th); a key's field number must be 1 to
2^29 − 1, in a group as anywhere else; a length must fit in what is left; groups nest at most 100
deep and must close with their own number; any other wire type is an error. (zui's
`src/node/convert.zig` lets a tenth byte up to 0x7f through, and keys in a group unchecked.) Repeated scalar fields "keep the last", repeated messages "merge": that is the
caller's to do, by visiting every occurrence in order.
-/

namespace Protobuf

/-- A position in `buf[.., stop)` and whether the message is still well-formed. -/
structure Reader where
  pos : Nat
  stop : Nat
  bad : Bool
  deriving Inhabited

/-- One field: its number, wire type, varint value (type 0), or the range of its bytes. -/
structure Field where
  number : Nat
  wire : Nat
  varint : UInt64
  off : Nat
  len : Nat
  deriving Inhabited

def Reader.over (b : ByteArray) (off len : Nat) : Reader :=
  if off + len > b.size then ⟨off, off, true⟩ else ⟨off, off + len, false⟩

def Reader.atEnd (r : Reader) : Bool := r.bad || r.pos >= r.stop

structure Varint where
  r : Reader
  v : UInt64
  deriving Inhabited

def varint (b : ByteArray) (r : Reader) : Varint := Id.run do
  if r.bad then
    return ⟨r, 0⟩
  let mut v : UInt64 := 0
  let mut shift := 0
  let mut p := r.pos
  while true do
    if p >= r.stop || shift > 63 then
      return ⟨{ r with bad := true }, 0⟩
    let x := b[p]!
    p := p + 1
    if shift == 63 && x > 1 then
      -- the tenth byte holds only the 64th bit
      return ⟨{ r with bad := true }, 0⟩
    v := v ||| ((x &&& 0x7f).toUInt64 <<< shift.toUInt64)
    if x < 0x80 then
      return ⟨{ r with pos := p }, v⟩
    shift := shift + 7
  return ⟨{ r with bad := true }, 0⟩

def take (r : Reader) (n : UInt64) : Reader :=
  if r.bad then r
  else if n > (r.stop - r.pos).toUInt64 then { r with bad := true }
  else { r with pos := r.pos + n.toNat }

/-- Skips a group opened with field `number`, up to its end key. -/
partial def skipGroup (b : ByteArray) (r0 : Reader) (number : Nat) (depth : Nat) : Reader := Id.run do
  if depth > 100 then
    return { r0 with bad := true }
  let mut r := r0
  while true do
    let k := varint b r
    r := k.r
    if r.bad then
      return r
    let n := (k.v >>> 3).toNat
    let w := (k.v &&& 7).toNat
    if n == 0 || n > 0x1fffffff then
      return { r with bad := true }
    if w == 0 then
      r := (varint b r).r
    else if w == 1 then
      r := take r 8
    else if w == 2 then
      let l := varint b r
      r := take l.r l.v
    else if w == 5 then
      r := take r 4
    else if w == 3 then
      r := skipGroup b r n (depth + 1)
    else if w == 4 then
      if n != number then
        return { r with bad := true }
      return r
    else
      return { r with bad := true }
    if r.bad then
      return r
  return r

/-- The next field, or `none` at the end of the message (check `bad` afterwards). A group is a
field of wire type 3 whose range is its bytes after the start key, up to and including its end
key. -/
def next (b : ByteArray) (r0 : Reader) : Reader × Option Field := Id.run do
  let mut r := r0
  while true do
    if r.atEnd then
      return (r, none)
    let k := varint b r
    r := k.r
    let n := k.v >>> 3
    if r.bad || n == 0 || n > 0x1fffffff then
      return ({ r with bad := true }, none)
    let w := (k.v &&& 7).toNat
    if w == 0 then
      let v := varint b r
      if v.r.bad then
        return (v.r, none)
      return (v.r, some ⟨n.toNat, 0, v.v, r.pos, v.r.pos - r.pos⟩)
    else if w == 1 || w == 5 then
      let len := if w == 1 then 8 else 4
      let t := take r len.toUInt64
      if t.bad then
        return (t, none)
      return (t, some ⟨n.toNat, w, 0, r.pos, len⟩)
    else if w == 2 then
      let l := varint b r
      let t := take l.r l.v
      if t.bad then
        return (t, none)
      return (t, some ⟨n.toNat, 2, 0, l.r.pos, l.v.toNat⟩)
    else if w == 3 then
      let t := skipGroup b r n.toNat 0
      if t.bad then
        return (t, none)
      return (t, some ⟨n.toNat, 3, 0, r.pos, t.pos - r.pos⟩)
    else
      return ({ r with bad := true }, none)
  return (r, none)

end Protobuf
