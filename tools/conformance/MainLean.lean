import ConfRun

/-!
# `conformance`, built by official Lean (`lake build conformance`)

The same commands as the leanc build (`ConfMain.lean`), for timing official Lean on the same work;
only this `main`, which takes its arguments as a `List`, is outside leanc's Lean. `usersig` is not
here: official Lean runs those items with `lake build usersigconf` (tools/usersig).
-/

def main (args : List String) : IO UInt32 := do
  let bad ← Conf.dispatch args.toArray
  return if bad == 0 then 0 else 1
