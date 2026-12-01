/-! `ByteArray.validateUTF8` and `String.fromUTF8!` on every one- and two-byte sequence and on three- and
four-byte sequences around each boundary of UTF-8: overlong forms, surrogates, code points past 0x10FFFF,
bad continuation bytes, sequences cut short, and invalid bytes after runs of ASCII of every length up to
40 (the validator may take ASCII several bytes at a time). -/

def ofList (l : Array UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity l.size
  for x in l do
    b := b.push x
  return b

/-- How many of the candidates are valid, and a hash of which. -/
structure Tally where
  valid : Nat
  hash : UInt64

def Tally.add (t : Tally) (i : Nat) (ok : Bool) : Tally :=
  if ok then ⟨t.valid + 1, (t.hash ^^^ i.toUInt64) * 1099511628211⟩ else t

def main : IO Unit := do
  let mut t : Tally := ⟨0, 1469598103934665603⟩
  let mut i : Nat := 0
  for a in [0:256] do
    t := t.add i (ofList #[a.toUInt8]).validateUTF8
    i := i + 1
  IO.println s!"one byte: {t.valid} {t.hash}"
  t := ⟨0, 1469598103934665603⟩
  i := 0
  for a in [0:256] do
    for b in [0:256] do
      t := t.add i (ofList #[a.toUInt8, b.toUInt8]).validateUTF8
      i := i + 1
  IO.println s!"two bytes: {t.valid} {t.hash}"
  let edges : Array UInt8 := #[0x00, 0x41, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xC2, 0xE0, 0xF0, 0xFF]
  t := ⟨0, 1469598103934665603⟩
  i := 0
  for a in [0xC0:0x100] do
    for b in [0:256] do
      for c in edges do
        t := t.add i (ofList #[a.toUInt8, b.toUInt8, c]).validateUTF8
        i := i + 1
  IO.println s!"three bytes: {t.valid} {t.hash}"
  t := ⟨0, 1469598103934665603⟩
  i := 0
  for a in [0xE0:0x100] do
    for b in [0:256] do
      for c in edges do
        for d in edges do
          t := t.add i (ofList #[a.toUInt8, b.toUInt8, c, d]).validateUTF8
          i := i + 1
  IO.println s!"four bytes: {t.valid} {t.hash}"
  -- an invalid byte (or a cut sequence) after n bytes of ASCII, then more ASCII
  let tails : Array (Array UInt8) := #[#[0x80], #[0xFF], #[0xC3], #[0xE2, 0x82], #[0xF0, 0x9F, 0x98], #[0xC3, 0xA9],
    #[0xE2, 0x82, 0xAC], #[0xF0, 0x9F, 0x98, 0x80], #[0xED, 0xA0, 0x80], #[0xF4, 0x90, 0x80, 0x80], #[0xC0, 0x80]]
  let mut ti : Nat := 0
  for tl in tails do
    let mut s := ""
    for n in [0:41] do
      let mut b := ByteArray.emptyWithCapacity 64
      for k in [0:n] do
        b := b.push (0x61 + (k % 26).toUInt8)
      let cut := b ++ ofList tl
      let more := cut ++ "xyz".toUTF8
      s := s ++ (if cut.validateUTF8 then "1" else "0") ++ (if more.validateUTF8 then "1" else "0")
    IO.println s!"tail {ti}: {s}"
    ti := ti + 1
  -- fromUTF8! of valid text gives the same string back
  let txt := "aé€😀 z"
  let back := String.fromUTF8! txt.toUTF8
  IO.println s!"{back} {back.length} {back == txt} {(String.fromUTF8! ByteArray.empty).isEmpty}"
