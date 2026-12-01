import Sys

/-! Recursion as deep as the command line asks, one frame per level: `deep N` prints N(N+1)/2, or dies
when N levels do not fit on the stack. It must never print a sum it computed past the stack's end. -/

partial def sumTo (n : Nat) : Nat := if n == 0 then 0 else n + sumTo (n - 1)

def main : IO Unit := do
  let n := (← Sys.arg 1).toNat!
  IO.println s!"{sumTo n}"
