/-! `ByteArray.copySlice` at offsets and lengths up to 2^64 - 1, where `destOff + len` does not fit in a
word: Lean's result is `dest[0:destOff] ++ src[srcOff:srcOff+len] ++ dest[destOff + min len (src.size - srcOff):]`
with every sum exact, so a destination offset past the end never brings a tail of `dest` back. Shared and
unshared destinations take different paths in the runtime, so both are tried. -/

def mk (n : Nat) (seed : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  let mut x := seed
  for _ in [0:n] do
    x := x * 6364136223846793005 + 1442695040888963407
    b := b.push (x >>> 56).toUInt8
  return b

def disp (b : ByteArray) : String := Id.run do
  let mut h : UInt64 := 1469598103934665603
  for i in [0:b.size] do
    h := (h ^^^ b[i]!.toUInt64) * 1099511628211
  return s!"{b.size}:{h}"

def main : IO Unit := do
  let src := mk 9 5
  let shared := mk 37 4
  let vals : Array Nat := #[0, 1, 5, 8, 9, 10, 36, 37, 38, 100, 9223372036854775807, 9223372036854775808,
    18446744073709551610, 18446744073709551614, 18446744073709551615]
  let mut differ : Nat := 0
  for so in vals do
    for d in vals do
      for l in vals do
        let a := src.copySlice so shared d l
        let b := src.copySlice so (mk 37 4) d l
        if disp a != disp b then
          differ := differ + 1
        IO.println s!"copySlice {so} {d} {l}: {disp a}"
  IO.println s!"shared and unshared differ: {differ}"
  -- an empty destination and an empty source
  IO.println s!"{disp (src.copySlice 0 ByteArray.empty 18446744073709551615 18446744073709551615)}"
  IO.println s!"{disp (ByteArray.empty.copySlice 18446744073709551615 shared 18446744073709551615 3)}"
  IO.println s!"{disp shared}"
