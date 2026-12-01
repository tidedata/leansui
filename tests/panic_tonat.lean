/-! `String.toNat!` of 2^64 must stop with a Nat overflow panic, not wrap to 0. -/

def main : IO Unit := do
  IO.println s!"{"18446744073709551615".toNat!}"
  IO.println s!"{"18446744073709551616".toNat!}"
  IO.println "unreachable"
