import Encoding.Hex
import Fast

/-!
# Reading zui's truth lines

The vectors are JSON lines written by Mysten's code (serde_json, compact). The runners read only
what they compare, with these few functions over the raw bytes of a line: a member of the
top-level object by name (members of nested objects never match), then its number, string,
array of numbers or array of strings. Strings in these files never contain escapes where a value
is read (hex, verdict names, case names), so `strAt` takes the bytes up to the closing quote.
-/

namespace Conf

/-- The lines of `b`, each without its newline; empty lines are dropped. -/
def lines (b : ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut s := 0
  for i in [0:b.size] do
    if b[i]! == 10 then
      if i > s then
        out := out.push (b.extract s i)
      s := i + 1
  if s < b.size then
    out := out.push (b.extract s b.size)
  return out

/-- The end of the string whose opening quote is at `p` (the position of its closing quote). -/
def strEnd (l : ByteArray) (p : Nat) : Nat := Id.run do
  let mut i := p + 1
  while i < l.size && l[i]! != 34 do
    if l[i]! == 92 then
      i := i + 2
    else
      i := i + 1
  return i

/-- The position of the value of member `key` of the top-level object of line `l`, or 0 when
there is none. -/
def field (l : ByteArray) (key : String) : Nat := Id.run do
  let k := key.toUTF8
  let mut depth := 0
  let mut i := 0
  while i < l.size do
    let c := l[i]!
    if c == 34 then
      let e := strEnd l i
      if depth == 1 && e + 1 < l.size && l[e + 1]! == 58 && e - i - 1 == k.size &&
          Fast.sameAt l (i + 1) k 0 k.size then
        return e + 2
      i := e + 1
    else
      if c == 123 || c == 91 then
        depth := depth + 1
      else if c == 125 || c == 93 then
        depth := depth - 1
      i := i + 1
  return 0

/-- The value of member `key` of the object whose `{` is at `p` (nested objects skipped), or 0. -/
def fieldIn (l : ByteArray) (p : Nat) (key : String) : Nat := Id.run do
  let k := key.toUTF8
  let mut depth := 0
  let mut i := p
  while i < l.size do
    let c := l[i]!
    if c == 34 then
      let e := strEnd l i
      if depth == 1 && e + 1 < l.size && l[e + 1]! == 58 && e - i - 1 == k.size &&
          Fast.sameAt l (i + 1) k 0 k.size then
        return e + 2
      i := e + 1
    else
      if c == 123 || c == 91 then
        depth := depth + 1
      else if c == 125 || c == 93 then
        depth := depth - 1
        if depth == 0 then
          return 0
      i := i + 1
  return 0

/-- True when the value at `p` is JSON `null` (or there is no value: `p` is 0). -/
def isNull (l : ByteArray) (p : Nat) : Bool := p == 0 || (p < l.size && l[p]! == 110)

/-- True when the value at `p` is `true`. -/
def isTrue (l : ByteArray) (p : Nat) : Bool := p != 0 && p < l.size && l[p]! == 116

/-- The decimal number at `p` (an unsigned integer, at most 2^64 - 1). -/
def numAt (l : ByteArray) (p : Nat) : Nat := Id.run do
  let mut v := 0
  let mut i := p
  while i < l.size && l[i]! >= 48 && l[i]! <= 57 do
    v := v * 10 + (l[i]! - 48).toNat
    i := i + 1
  return v

/-- The number at `p` as a 64-bit word. -/
def u64At (l : ByteArray) (p : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  let mut i := p
  while i < l.size && l[i]! >= 48 && l[i]! <= 57 do
    v := v * 10 + (l[i]! - 48).toUInt64
    i := i + 1
  return v

/-- The string whose opening quote is at `p`, without its quotes. -/
def strAt (l : ByteArray) (p : Nat) : String :=
  String.fromUTF8! (l.extract (p + 1) (strEnd l p))

/-- The bytes of the string at `p`, without its quotes. -/
def strBytesAt (l : ByteArray) (p : Nat) : ByteArray := l.extract (p + 1) (strEnd l p)

/-- The hex string at `p`, decoded. -/
def hexAt (l : ByteArray) (p : Nat) : ByteArray := Hex.decode (strAt l p)

/-- The position just after the value starting at `p` (a number, string, literal, array or
object). -/
def skipValue (l : ByteArray) (p : Nat) : Nat := Id.run do
  if p >= l.size then
    return p
  let c := l[p]!
  if c == 34 then
    return strEnd l p + 1
  if c == 123 || c == 91 then
    let mut depth := 0
    let mut i := p
    while i < l.size do
      let x := l[i]!
      if x == 34 then
        i := strEnd l i + 1
      else
        if x == 123 || x == 91 then
          depth := depth + 1
        else if x == 125 || x == 93 then
          depth := depth - 1
        i := i + 1
        if depth == 0 then
          return i
    return i
  let mut i := p
  while i < l.size && l[i]! != 44 && l[i]! != 125 && l[i]! != 93 do
    i := i + 1
  return i

/-- The positions of the elements of the array whose `[` is at `p`. -/
def elems (l : ByteArray) (p : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  if p >= l.size || l[p]! != 91 then
    return out
  let mut i := p + 1
  while i < l.size && l[i]! != 93 do
    if l[i]! == 44 || l[i]! == 32 then
      i := i + 1
    else
      out := out.push i
      i := skipValue l i
  return out

/-- The numbers of the array at `p`, every number at any depth, in order. -/
def numsAt (l : ByteArray) (p : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  if p == 0 then
    return out
  let mut i := p + 1
  let mut depth := 1
  while i < l.size && depth > 0 do
    let c := l[i]!
    if c == 91 then
      depth := depth + 1
      i := i + 1
    else if c == 93 then
      depth := depth - 1
      i := i + 1
    else if c >= 48 && c <= 57 then
      out := out.push (numAt l i)
      while i < l.size && l[i]! >= 48 && l[i]! <= 57 do
        i := i + 1
    else
      i := i + 1
  return out

/-- The strings of the array at `p`. -/
def strsAt (l : ByteArray) (p : Nat) : Array String := Id.run do
  let mut out : Array String := #[]
  for e in elems l p do
    out := out.push (strAt l e)
  return out

/-- `s` begins with `pre`. -/
def startsWith (s pre : String) : Bool :=
  let a := s.toUTF8
  let b := pre.toUTF8
  a.size >= b.size && Fast.sameAt a 0 b 0 b.size

/-- The digits of a file name such as `.../123.jsonl` or `123.binpb.zst`, after its last `/`. -/
def seqOfPath (path : String) : Nat := Id.run do
  let b := path.toUTF8
  let mut s := 0
  for i in [0:b.size] do
    if b[i]! == 47 then
      s := i + 1
  return numAt b s

/-- The first offset where `a` and `b` differ (their common length when one is a prefix). -/
def firstDiff (a b : ByteArray) : Nat := Id.run do
  let n := if a.size < b.size then a.size else b.size
  for i in [0:n] do
    if a[i]! != b[i]! then
      return i
  return n

end Conf
