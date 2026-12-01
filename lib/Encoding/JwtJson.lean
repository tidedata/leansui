import Fast
import Encoding.JwtBase64

/-!
# The two JSON reads zkLogin makes

With serde_json 1.0.145's acceptance rules (zui `src/crypto/zk/json.zig`):

- `header`: `serde_json::from_slice::<JWTHeader>` (struct `{alg: String, kid: String,
  typ: Option<String>}`; the object form or the 3-element array form; unknown keys skipped as
  `ignore_value` does, with no depth limit and no UTF-8 check; a duplicate known key is an error).
- `claim`: `serde_json::from_str::<Value>` of `{<claim>}`, then `.get(key).as_str()` (the last
  duplicate wins; nesting limit 127; numbers that overflow f64 are errors).

Strings are unescaped with serde_json's checks: no raw control characters, the escapes
`\" \\ \/ \b \f \n \r \t \uXXXX`, surrogates only as a valid pair, UTF-8 output.
-/

namespace JwtJson

def isWs (c : UInt8) : Bool := c == 32 || c == 9 || c == 10 || c == 13

def ws (s : ByteArray) (i0 : Nat) : Nat := Id.run do
  let mut i := i0
  while i < s.size && isWs s[i]! do
    i := i + 1
  return i

def isDigit (c : UInt8) : Bool := c >= 48 && c <= 57

def hexVal (c : UInt8) : Nat :=
  if c >= 48 && c <= 57 then (c - 48).toNat
  else if c >= 97 && c <= 102 then (c - 87).toNat
  else if c >= 65 && c <= 70 then (c - 55).toNat
  else 16

/-- Four hex digits at `i`, or 65536 when they are not there. -/
def hex4 (s : ByteArray) (i : Nat) : Nat := Id.run do
  if s.size < i + 4 then
    return 65536
  let mut v := 0
  for k in [0:4] do
    let d := hexVal s[i + k]!
    if d == 16 then
      return 65536
    v := v * 16 + d
  return v

/-- The UTF-8 encoding of a code point (not a surrogate). -/
def pushCp (out : ByteArray) (cp : Nat) : ByteArray :=
  if cp < 0x80 then out.push cp.toUInt8
  else if cp < 0x800 then (out.push (0xC0 + cp / 64).toUInt8).push (0x80 + cp % 64).toUInt8
  else if cp < 0x10000 then
    ((out.push (0xE0 + cp / 4096).toUInt8).push (0x80 + (cp / 64) % 64).toUInt8).push (0x80 + cp % 64).toUInt8
  else
    (((out.push (0xF0 + cp / 262144).toUInt8).push (0x80 + (cp / 4096) % 64).toUInt8).push
      (0x80 + (cp / 64) % 64).toUInt8).push (0x80 + cp % 64).toUInt8

/-- A string parse: success, the position after it, the unescaped bytes. -/
structure Str where
  ok : Bool
  pos : Nat
  bytes : ByteArray
  deriving Inhabited

def strFail : Str := ⟨false, 0, ByteArray.empty⟩

/-- A string from just after its opening quote. `decode`: unescape (surrogate pairs checked) and
require UTF-8; otherwise only skip it, as `ignore_str` does (escapes checked for syntax only). -/
def str (s : ByteArray) (i0 : Nat) (decode : Bool) : Str := Id.run do
  let mut i := i0
  let mut out := ByteArray.empty
  while true do
    if i >= s.size then
      return strFail
    let c := s[i]!
    if c == 34 then
      i := i + 1
      break
    else if c == 92 then
      i := i + 1
      if i >= s.size then
        return strFail
      let e := s[i]!
      i := i + 1
      let mut esc : Nat := 256
      if e == 34 || e == 92 || e == 47 then
        esc := e.toNat
      else if e == 98 then
        esc := 8
      else if e == 102 then
        esc := 12
      else if e == 110 then
        esc := 10
      else if e == 114 then
        esc := 13
      else if e == 116 then
        esc := 9
      else if e == 117 then
        let first := hex4 s i
        if first == 65536 then
          return strFail
        i := i + 4
        if decode then
          if first >= 0xDC00 && first <= 0xDFFF then
            return strFail
          if first < 0xD800 || first > 0xDBFF then
            out := pushCp out first
          else
            if i + 1 >= s.size || s[i]! != 92 || s[i + 1]! != 117 then
              return strFail
            let second := hex4 s (i + 2)
            if second == 65536 then
              return strFail
            i := i + 6
            if second < 0xDC00 || second > 0xDFFF then
              return strFail
            out := pushCp out ((first - 0xD800) * 1024 + (second - 0xDC00) + 0x10000)
      else
        return strFail
      if esc < 256 && decode then
        out := out.push esc.toUInt8
    else if c < 32 then
      return strFail
    else
      if decode then
        out := out.push c
      i := i + 1
  if decode && !(JwtBase64.utf8ValidAll out) then
    return strFail
  return ⟨true, i, out⟩

/-- 2^1024 − 2^970: the smallest magnitude a correctly rounded f64 parse turns into infinity. -/
def infDigits : ByteArray :=
  "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792".toUTF8

/-- Does the JSON number `s[start, stop)` parse (correctly rounded) to an infinite f64? -/
def overflows (s : ByteArray) (start stop : Nat) : Bool := Id.run do
  let mut i := start
  if i < stop && s[i]! == 45 then
    i := i + 1
  -- the significant digits, the count before the point, the exponent
  let mut digits := ByteArray.empty
  let mut intLen := 0
  while i < stop && isDigit s[i]! do
    digits := digits.push s[i]!
    intLen := intLen + 1
    i := i + 1
  if i < stop && s[i]! == 46 then
    i := i + 1
    while i < stop && isDigit s[i]! do
      digits := digits.push s[i]!
      i := i + 1
  let mut expPos := 0
  let mut expNeg := 0
  if i < stop && (s[i]! == 101 || s[i]! == 69) then
    i := i + 1
    let mut neg := false
    if i < stop && (s[i]! == 43 || s[i]! == 45) then
      neg := s[i]! == 45
      i := i + 1
    let mut e := 0
    while i < stop && isDigit s[i]! do
      if e < 1000000000000 then
        e := e * 10 + (s[i]! - 48).toNat
      i := i + 1
    if neg then expNeg := e else expPos := e
  let mut first := digits.size
  for k in [0:digits.size] do
    if digits[k]! != 48 then
      first := k
      break
  if first == digits.size then
    return false
  -- value = 0.d… × 10^E with E = intLen − first + exponent
  let p := intLen + expPos
  let q := first + expNeg
  if p > q + 309 then
    return true
  if p < q + 309 then
    return false
  for k in [0:309] do
    let d : UInt8 := if first + k < digits.size then digits[first + k]! else 48
    if d != infDigits[k]! then
      return d > infDigits[k]!
  return true

/-- A number's grammar from `i0`; `valueMode` also rejects one that overflows f64. 0 on failure,
else the position after it plus one. -/
def number (s : ByteArray) (i0 : Nat) (valueMode : Bool) : Nat := Id.run do
  let mut i := i0
  if i < s.size && s[i]! == 45 then
    i := i + 1
  if i >= s.size then
    return 0
  if s[i]! == 48 then
    i := i + 1
    if i < s.size && isDigit s[i]! then
      return 0
  else if isDigit s[i]! then
    while i < s.size && isDigit s[i]! do
      i := i + 1
  else
    return 0
  if i < s.size && s[i]! == 46 then
    i := i + 1
    if i >= s.size || !(isDigit s[i]!) then
      return 0
    while i < s.size && isDigit s[i]! do
      i := i + 1
  if i < s.size && (s[i]! == 101 || s[i]! == 69) then
    i := i + 1
    if i < s.size && (s[i]! == 43 || s[i]! == 45) then
      i := i + 1
    if i >= s.size || !(isDigit s[i]!) then
      return 0
    while i < s.size && isDigit s[i]! do
      i := i + 1
  if valueMode && overflows s i0 i then
    return 0
  return i + 1

/-- `word` at `i`: the position after it plus one, or 0. -/
def ident (s : ByteArray) (i : Nat) (word : String) : Nat :=
  let w := word.toUTF8
  if s.size >= i + w.size && Fast.sameAt s i w 0 w.size then i + w.size + 1 else 0

/-- serde_json `ignore_value`: any value, no depth limit (an explicit stack, as serde_json keeps),
strings not UTF-8 checked. The position after it plus one, or 0. -/
def skipValue (s : ByteArray) (i0 : Nat) : Nat := Id.run do
  let mut i := i0
  let mut stack := ByteArray.empty
  while true do
    i := ws s i
    if i >= s.size then
      return 0
    let c := s[i]!
    let mut opened := false
    if c == 110 || c == 116 || c == 102 then
      let r := ident s i (if c == 110 then "null" else if c == 116 then "true" else "false")
      if r == 0 then
        return 0
      i := r - 1
    else if c == 45 || isDigit c then
      let r := number s i false
      if r == 0 then
        return 0
      i := r - 1
    else if c == 34 then
      let r := str s (i + 1) false
      if !r.ok then
        return 0
      i := r.pos
    else if c == 91 || c == 123 then
      stack := stack.push c
      i := i + 1
      opened := true
    else
      return 0
    if !opened && stack.size == 0 then
      return i + 1
    let mut acceptComma := !opened
    while true do
      let top := stack[stack.size - 1]!
      i := ws s i
      if i >= s.size then
        return 0
      let d := s[i]!
      if acceptComma && d == 44 then
        i := i + 1
        break
      if (top == 91 && d == 93) || (top == 123 && d == 125) then
        i := i + 1
        stack := stack.extract 0 (stack.size - 1)
        if stack.size == 0 then
          return i + 1
        acceptComma := true
        continue
      if acceptComma then
        return 0
      break
    if stack[stack.size - 1]! == 123 then
      i := ws s i
      if i >= s.size || s[i]! != 34 then
        return 0
      let r := str s (i + 1) false
      if !r.ok then
        return 0
      i := ws s r.pos
      if i >= s.size || s[i]! != 58 then
        return 0
      i := i + 1
  return 0

/-- serde_json `Value` parse of one value from `i0` (depth: the remaining nesting allowance).
The position after it plus one, or 0. -/
partial def value (s : ByteArray) (i0 : Nat) (depth : Nat) : Nat := Id.run do
  let i := ws s i0
  if i >= s.size then
    return 0
  let c := s[i]!
  if c == 110 || c == 116 || c == 102 then
    return skipValue s i
  if c == 45 || isDigit c then
    return number s i true
  if c == 34 then
    let r := str s (i + 1) true
    return if r.ok then r.pos + 1 else 0
  if c != 91 && c != 123 then
    return 0
  if depth <= 1 then
    return 0
  let close : UInt8 := if c == 91 then 93 else 125
  let mut j := ws s (i + 1)
  if j < s.size && s[j]! == close then
    return j + 2
  while true do
    if c == 123 then
      j := ws s j
      if j >= s.size || s[j]! != 34 then
        return 0
      let k := str s (j + 1) true
      if !k.ok then
        return 0
      j := ws s k.pos
      if j >= s.size || s[j]! != 58 then
        return 0
      j := j + 1
    let r := value s j (depth - 1)
    if r == 0 then
      return 0
    j := ws s (r - 1)
    if j >= s.size then
      return 0
    let d := s[j]!
    j := j + 1
    if d == close then
      return j + 1
    if d != 44 then
      return 0
  return 0

/-- `serde_json::from_slice::<JWTHeader>`: (ok, alg, kid). -/
def header (s : ByteArray) : Bool × ByteArray × ByteArray := Id.run do
  let bad := (false, ByteArray.empty, ByteArray.empty)
  let mut i := ws s 0
  if i >= s.size then
    return bad
  let c := s[i]!
  let mut alg : Option ByteArray := none
  let mut kid : Option ByteArray := none
  let mut haveTyp := false
  if c == 123 then
    i := ws s (i + 1)
    if i < s.size && s[i]! == 125 then
      i := i + 1
    else
      while true do
        i := ws s i
        if i >= s.size || s[i]! != 34 then
          return bad
        let k := str s (i + 1) true
        if !k.ok then
          return bad
        let key := k.bytes
        let which := if key == "alg".toUTF8 then 1 else if key == "kid".toUTF8 then 2
          else if key == "typ".toUTF8 then 3 else 0
        i := ws s k.pos
        if i >= s.size || s[i]! != 58 then
          return bad
        i := i + 1
        if which == 1 || which == 2 then
          if (which == 1 && alg.isSome) || (which == 2 && kid.isSome) then
            return bad
          i := ws s i
          if i >= s.size || s[i]! != 34 then
            return bad
          let v := str s (i + 1) true
          if !v.ok then
            return bad
          i := v.pos
          if which == 1 then alg := some v.bytes else kid := some v.bytes
        else if which == 3 then
          if haveTyp then
            return bad
          haveTyp := true
          i := ws s i
          if i < s.size && s[i]! == 110 then
            let r := ident s i "null"
            if r == 0 then
              return bad
            i := r - 1
          else
            if i >= s.size || s[i]! != 34 then
              return bad
            let v := str s (i + 1) true
            if !v.ok then
              return bad
            i := v.pos
        else
          let r := skipValue s i
          if r == 0 then
            return bad
          i := r - 1
        i := ws s i
        if i >= s.size then
          return bad
        let d := s[i]!
        i := i + 1
        if d == 125 then
          break
        if d != 44 then
          return bad
  else if c == 91 then
    i := ws s (i + 1)
    if i >= s.size || s[i]! != 34 then
      return bad
    let a := str s (i + 1) true
    if !a.ok then
      return bad
    i := ws s a.pos
    if i >= s.size || s[i]! != 44 then
      return bad
    i := ws s (i + 1)
    if i >= s.size || s[i]! != 34 then
      return bad
    let k := str s (i + 1) true
    if !k.ok then
      return bad
    i := ws s k.pos
    if i >= s.size || s[i]! != 44 then
      return bad
    i := ws s (i + 1)
    if i < s.size && s[i]! == 110 then
      let r := ident s i "null"
      if r == 0 then
        return bad
      i := r - 1
    else
      if i >= s.size || s[i]! != 34 then
        return bad
      let t := str s (i + 1) true
      if !t.ok then
        return bad
      i := t.pos
    i := ws s i
    if i >= s.size || s[i]! != 93 then
      return bad
    i := i + 1
    alg := some a.bytes
    kid := some k.bytes
  else
    return bad
  if ws s i != s.size then
    return bad
  match alg, kid with
  | some a, some k => return (true, a, k)
  | _, _ => return bad

/-- `from_str::<Value>(text)` then `.get(key).as_str()`: 0 and the string when the key holds
one, 1 when it is missing or not a string, 2 when the text is not JSON. -/
def claim (s : ByteArray) (key : ByteArray) : Nat × ByteArray := Id.run do
  let i0 := ws s 0
  if i0 >= s.size || s[i0]! != 123 then
    let r := value s i0 128
    if r == 0 || ws s (r - 1) != s.size then
      return (2, ByteArray.empty)
    return (1, ByteArray.empty)
  -- the top-level object, remembering the last value of `key`
  let mut found := 1
  let mut got := ByteArray.empty
  let mut j := ws s (i0 + 1)
  if j < s.size && s[j]! == 125 then
    j := j + 1
  else
    while true do
      j := ws s j
      if j >= s.size || s[j]! != 34 then
        return (2, ByteArray.empty)
      let k := str s (j + 1) true
      if !k.ok then
        return (2, ByteArray.empty)
      j := ws s k.pos
      if j >= s.size || s[j]! != 58 then
        return (2, ByteArray.empty)
      j := ws s (j + 1)
      if k.bytes == key then
        if j < s.size && s[j]! == 34 then
          let v := str s (j + 1) true
          if !v.ok then
            return (2, ByteArray.empty)
          j := v.pos
          found := 0
          got := v.bytes
        else
          let r := value s j 127
          if r == 0 then
            return (2, ByteArray.empty)
          j := r - 1
          found := 1
      else
        let r := value s j 127
        if r == 0 then
          return (2, ByteArray.empty)
        j := r - 1
      j := ws s j
      if j >= s.size then
        return (2, ByteArray.empty)
      let d := s[j]!
      j := j + 1
      if d == 125 then
        break
      if d != 44 then
        return (2, ByteArray.empty)
  if ws s j != s.size then
    return (2, ByteArray.empty)
  return (found, if found == 0 then got else ByteArray.empty)

end JwtJson
