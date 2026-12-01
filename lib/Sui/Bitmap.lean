import Encoding.Bcs

/-!
# Roaring bitmaps, as Sui carries signer sets

A checkpoint certificate names the validators that signed it with a serialized RoaringBitmap
(the `roaring` crate's portable format) of committee indices; so does a legacy multisig. Sui's
`deserialize_sui_bitmap` accepts exactly what `roaring` 0.11.4 `deserialize_from` accepts, and
then at most 150 members. Port of zui `src/types/roaring.zig`:

* the cookie is 12346 (no run containers: then a u32 container count, and an offset table), or
  12347 in its low 16 bits (the count − 1 in its high 16 bits, then a bitmap of which containers
  are runs; an offset table only with 4 or more containers);
* a descriptive header of (key u16, cardinality − 1 u16) per container; keys strictly increasing;
* an array container (cardinality ≤ 4096) holds sorted, distinct u16 values; a bitmap container
  (more) holds 8192 bytes whose popcount must equal the cardinality; a run container holds a
  count of runs (not zero) and (start, length − 1) pairs, which must not overlap, touch or wrap;
* only a prefix of the input is read: bytes after the bitmap are not an error here.
-/

namespace Bitmap

def maxCardinality : Nat := 150

/-- What `validate` found: `ok`, the number of members, the largest member (when not empty). -/
structure Info where
  ok : Bool
  card : Nat
  hasMax : Bool
  max : Nat
  deriving Inhabited

def bad : Info := ⟨false, 0, false, 0⟩

/-- Validates the bitmap serialized at `b[start, stop)`. -/
def validate (b : ByteArray) (start stop : Nat) : Info := Id.run do
  let mut at_ := start
  if stop - at_ < 4 then
    return bad
  let cookie := Bcs.u32At b at_
  at_ := at_ + 4
  let mut size := 0
  let mut hasOffsets := true
  let mut hasRun := false
  if cookie == 12346 then
    if stop - at_ < 4 then
      return bad
    size := Bcs.u32At b at_
    at_ := at_ + 4
  else if cookie % 65536 == 12347 then
    size := cookie / 65536 + 1
    hasOffsets := size >= 4
    hasRun := true
  else
    return bad
  let runAt := at_
  if hasRun then
    if stop - at_ < (size + 7) / 8 then
      return bad
    at_ := at_ + (size + 7) / 8
  if size > 65536 then
    return bad
  let desc := at_
  if stop - at_ < size * 4 then
    return bad
  at_ := at_ + size * 4
  if hasOffsets then
    if stop - at_ < size * 4 then
      return bad
    at_ := at_ + size * 4
  let mut total := 0
  let mut hasMax := false
  let mut max := 0
  let mut lastKey := 0
  for i in [0:size] do
    let key := Bcs.u16At b (desc + 4 * i)
    if i > 0 && key <= lastKey then
      return bad
    lastKey := key
    let card := Bcs.u16At b (desc + 4 * i + 2) + 1
    let isRun := hasRun && (Bcs.u8At b (runAt + i / 8) >>> (i % 8)) % 2 == 1
    if isRun then
      if stop - at_ < 2 then
        return bad
      let runs := Bcs.u16At b at_
      at_ := at_ + 2
      if runs == 0 then
        return bad
      let mut lastEnd := 0
      for r in [0:runs] do
        if stop - at_ < 4 then
          return bad
        let s := Bcs.u16At b at_
        let len := Bcs.u16At b (at_ + 2)
        at_ := at_ + 4
        let e := s + len
        if e > 65535 then
          return bad
        if r > 0 && s <= lastEnd + 1 then
          return bad
        lastEnd := e
        total := total + len + 1
        hasMax := true
        max := key * 65536 + e
    else if card <= 4096 then
      if stop - at_ < 2 * card then
        return bad
      let mut prev := Bcs.u16At b at_
      for k in [1:card] do
        let cur := Bcs.u16At b (at_ + 2 * k)
        if cur <= prev then
          return bad
        prev := cur
      at_ := at_ + 2 * card
      total := total + card
      hasMax := true
      max := key * 65536 + prev
    else
      if stop - at_ < 8192 then
        return bad
      let mut pop := 0
      let mut top := 0
      let mut any := false
      for k in [0:8192] do
        let x := Bcs.u8At b (at_ + k)
        for j in [0:8] do
          if (x >>> j) % 2 == 1 then
            pop := pop + 1
            top := 8 * k + j
            any := true
      if pop != card then
        return bad
      at_ := at_ + 8192
      total := total + card
      if any then
        hasMax := true
        max := key * 65536 + top
  if total > maxCardinality then
    return bad
  return ⟨true, total, hasMax, max⟩

/-- The members, ascending, of a bitmap that `validate` accepted (at most 150 of them, and
only array and run containers then). -/
def members (b : ByteArray) (start : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut at_ := start
  let cookie := Bcs.u32At b at_
  at_ := at_ + 4
  let mut size := 0
  let mut hasOffsets := true
  let mut hasRun := false
  if cookie == 12346 then
    size := Bcs.u32At b at_
    at_ := at_ + 4
  else
    size := cookie / 65536 + 1
    hasOffsets := size >= 4
    hasRun := true
  let runAt := at_
  if hasRun then
    at_ := at_ + (size + 7) / 8
  let desc := at_
  at_ := at_ + size * 4
  if hasOffsets then
    at_ := at_ + size * 4
  for i in [0:size] do
    let key := Bcs.u16At b (desc + 4 * i)
    let card := Bcs.u16At b (desc + 4 * i + 2) + 1
    let isRun := hasRun && (Bcs.u8At b (runAt + i / 8) >>> (i % 8)) % 2 == 1
    if isRun then
      let runs := Bcs.u16At b at_
      at_ := at_ + 2
      for _ in [0:runs] do
        let s := Bcs.u16At b at_
        let len := Bcs.u16At b (at_ + 2)
        at_ := at_ + 4
        for v in [s:s + len + 1] do
          out := out.push (key * 65536 + v)
    else
      for k in [0:card] do
        out := out.push (key * 65536 + Bcs.u16At b (at_ + 2 * k))
      at_ := at_ + 2 * card
  return out

end Bitmap
