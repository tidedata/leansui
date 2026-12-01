/-! `String.fromUTF8!` of bytes that are not UTF-8 is a panic in Lean ("invalid UTF-8 string"), which stops
a leanc program; it must not hand back an ill-formed `String`. -/

def bytes (l : Array UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity l.size
  for x in l do
    b := b.push x
  return b

def main : IO Unit := do
  let ok := String.fromUTF8! (bytes #[0x61, 0xC3, 0xA9, 0x62])
  IO.println s!"{ok} {ok.length}"
  let s := String.fromUTF8! (bytes #[0x61, 0xFF, 0x62])
  IO.println s!"len {s.length} bytes {s.utf8ByteSize} eq {s == "a"} empty {s.isEmpty}"
