import ConfRun
import ConfUserSig
import Sys

/-!
# `conformance`, compiled by leanc

    leanc --target arm64-macos -I rt -I lib -I tools/conformance -o conformance tools/conformance/ConfMain.lean

The commands of `ConfRun` (see there), plus `usersig`, which reads `tools/usersig/flatten.py`'s
items from standard input (`ConfUserSig`). Arguments come through `Sys.arg`; official Lean builds
`MainLean.lean` instead.
-/

def main : IO Unit := do
  let n ← Sys.argc
  let mut args : Array String := #[]
  for i in [1:n] do
    let a ← Sys.arg i
    args := args.push a
  let mut bad := 0
  if args.size >= 1 && args[0]! == "usersig" then
    let r ← Conf.Sigs.runStdin
    bad := r
  else
    let r ← Conf.dispatch args
    bad := r
  if bad != 0 then
    IO.Process.exit 1
