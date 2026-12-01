/-! Nat and Char edge cases where leanc's 64-bit representation must still give Lean's answer:
`0 <<< n` is 0 for every count, however large, and the count may be a variable; `Char.ofNat` of a
surrogate or of a number above 0x10FFFF is '\0'; `String.toNat!` reads the largest 64-bit value. -/

def shl (a b : Nat) : Nat := a <<< b

def shlSum (a b c : Nat) : Nat :=
  let x := a * c
  let y := b + c
  x <<< y

def shlLocal (k : Nat) : Nat := Id.run do
  let mut a : Nat := 0
  let mut b : Nat := 64
  let mut r : Nat := 0
  for _ in [0:k] do
    r := r + (a <<< b)
    b := b + 1
  r := r + (a <<< 200)
  return r

def first (a : Array Nat) : Nat := a[0]!

-- operands that are calls, not registers
def shlCalls (a b : Nat) : Nat := (first #[a]) <<< (first #[b])

def charCode (n : Nat) : Nat := (Char.ofNat n).toNat

def charLen (n : Nat) : Nat := ((String.singleton (Char.ofNat n)).push 'x').utf8ByteSize

def main : IO Unit := do
  IO.println s!"{shl 0 64} {shl 0 65} {shl 0 200} {shl 0 18446744073709551615}"
  IO.println s!"{shl 1 63} {shl 3 62} {shl 5 0} {shl 0 0} {shl 0 63}"
  IO.println s!"{shlSum 0 60 4} {shlSum 0 196 4} {shlSum 1 50 4}"
  IO.println s!"{shlLocal 3}"
  IO.println s!"{shlCalls 0 64} {shlCalls 0 18446744073709551615} {shlCalls 1 63} {shlCalls 0 0}"
  let a : Nat := 0
  let b : Nat := 64
  IO.println s!"{a <<< b} {a <<< (b + 100)}"
  IO.println s!"{charCode 0xD800} {charCode 0xDBFF} {charCode 0xDC00} {charCode 0xDFFF}"
  IO.println s!"{charCode 0xD7FF} {charCode 0xE000} {charCode 0x10FFFF} {charCode 0x110000}"
  IO.println s!"{charCode 0x100000041} {charCode 18446744073709551615} {charCode 0} {charCode 65}"
  IO.println s!"{(Char.ofNat 0xD800).toNat} {(Char.ofNat 0x110000).toNat} {(Char.ofNat 0x100000041).toNat}"
  IO.println s!"{(Char.ofNat 0x41).toNat} {(Char.ofNat 0x1F600).toNat}"
  IO.println s!"{charLen 0xD800} {charLen 0x110000} {charLen 0x100000041} {charLen 0x10FFFF} {charLen 0x7FF}"
  IO.println s!"{"18446744073709551615".toNat!} {"0018446744073709551615".toNat!} {"1844674407370955161".toNat!}"
