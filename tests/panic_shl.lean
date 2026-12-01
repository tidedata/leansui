/-! `1 <<< n` with a variable count of 64 is 2^64: a Nat overflow panic, while `0 <<< 64` is 0. -/

def shl (a b : Nat) : Nat := a <<< b

def main : IO Unit := do
  IO.println s!"{shl 0 64}"
  IO.println s!"{shl 1 64}"
  IO.println "unreachable"
