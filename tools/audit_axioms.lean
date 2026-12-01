import Lean
import Lean.Util.CollectAxioms

open Lean

private def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

private def isAllowed (n : Name) : Bool :=
  allowedAxioms.contains n

private def isUserTheorem (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "._").length == 1 && !s.endsWith ".eq_def" && !s.endsWith ".match_1"

private def collectFor (env : Environment) (name : Name) : IO (Array Name) := do
  let (axs, _) ← Core.CoreM.toIO (Lean.collectAxioms name)
    { fileName := "<audit>", fileMap := FileMap.ofString "" }
    { env := env }
  return axs

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "Usage: audit_axioms <ModuleName> [<ModuleName> ...]"
    return 2
  initSearchPath (← findSysroot)
  let imports := args.toArray.map fun s => { module := s.toName : Import }
  let env ← importModules imports {} (trustLevel := 0)
  let mut modIdxs : Std.HashSet Nat := {}
  for s in args do
    match env.getModuleIdx? s.toName with
    | some idx => modIdxs := modIdxs.insert idx
    | none =>
      IO.eprintln s!"ERROR: module {s} not found in environment"
      return 2
  let mut theoremCount : Nat := 0
  let mut badAxioms : Array (Name × Name) := #[]
  let mut usedAxioms : Std.HashSet Name := {}
  for (name, cinfo) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modIdxs.contains idx then
        match cinfo with
        | .thmInfo _ =>
          if isUserTheorem name then
            theoremCount := theoremCount + 1
          let axs ← collectFor env name
          for ax in axs do
            usedAxioms := usedAxioms.insert ax
            if !isAllowed ax then
              badAxioms := badAxioms.push (name, ax)
        | .axiomInfo _ =>
          badAxioms := badAxioms.push (name, name)
        | _ => pure ()
  let axList := usedAxioms.toList.map Name.toString |>.mergeSort (· < ·)
  IO.println s!"MODULES={args.length} THEOREMS={theoremCount} BAD_AXIOMS={badAxioms.size} AXIOMS={axList}"
  for (thm, ax) in badAxioms do
    IO.eprintln s!"FORBIDDEN AXIOM: {thm} depends on {ax}"
  return if badAxioms.isEmpty then 0 else 1
