/-! `String.toNat!` of a twenty-digit number must stop with a Nat overflow panic, not wrap. -/

def main : IO Unit := do
  IO.println s!"{"09999999999999999999".toNat!}"
  IO.println s!"{"99999999999999999999".toNat!}"
  IO.println "unreachable"
