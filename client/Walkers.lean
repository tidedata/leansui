import Sys
import Sui.Bundle

/-!
# The bundle walk, in parallel

At startup the follower must know that the committee it starts with descends from genesis: every
end-of-epoch certificate in the bundle, from genesis (or from a trusted checkpoint) up to the
epoch it starts in, has to verify (`Sui.walkShare`). The certificates are independent of each
other once the bytes are in hand, so `parts` child processes each check every `parts`-th one and
report on a shared page. The follower starts fetching meanwhile and commits nothing until every
part has passed. A walker that exits without reporting fails the walk (`lost`).

Page layout: part `k` at `k * 1024`: a state word (0 running, 1 reported), the report's length,
then the report (`Sui.WalkShare.encode`).
-/

namespace Walkers

def slotSize : UInt64 := 1024

def maxParts : Nat := 64

def create : IO UInt64 := Sys.mmapShared (slotSize * maxParts.toUInt64)

/-- Forks the walkers for entries `[first, stop)`; returns their pids. Each child exits after
reporting. On `fork` failure, writes an error report into slot `k` and kills prior walkers so
`wait`/`tally` fail cleanly without hanging or passing `-errno` to `kill`. -/
def start (bd : Sui.Bundle) (anchor : ByteArray) (first stop parts : Nat) (page : UInt64) : IO (Array UInt64) := do
  let mut pids : Array UInt64 := #[]
  for k in [0:parts] do
    let pid ← Sys.fork
    if Sys.isErr pid then
      for p in pids do
        Sys.kill p 9
      let b := (⟨s!"fork failed for walker {k} (errno {Sys.errno pid})", 0, 0, 0⟩ : Sui.WalkShare).encode
      let slot := page + k.toUInt64 * slotSize
      let n := if b.size.toUInt64 > slotSize - 16 then slotSize - 16 else b.size.toUInt64
      Mem.copy (slot + 16) (Unsafe.addr b + 24) n
      Mem.store64 (slot + 8) n
      let _ ← Mem.xadd64 slot 1
      return pids
    if pid == 0 then
      let r := Sui.walkShare bd anchor first stop k parts
      let b := r.encode
      let slot := page + k.toUInt64 * slotSize
      let n := if b.size.toUInt64 > slotSize - 16 then slotSize - 16 else b.size.toUInt64
      Mem.copy (slot + 16) (Unsafe.addr b + 24) n
      Mem.store64 (slot + 8) n
      -- the locked add publishes the report after its bytes
      let _ ← Mem.xadd64 slot 1
      Sys.exit 0
      return pids
    pids := pids.push pid
  return pids

/-- Part `k`'s report, once it is in. -/
def report (page : UInt64) (k : Nat) : IO (Option Sui.WalkShare) := do
  let slot := page + k.toUInt64 * slotSize
  let st ← Mem.xadd64 slot 0
  if st == 0 then
    return none
  let n ← Mem.load64 (slot + 8)
  let buf := Sys.scratch n.toNat
  Mem.copy (Unsafe.addr buf + 24) (slot + 16) n
  let buf ← Sys.setSize buf n
  return some (Sui.WalkShare.decode buf)

/-- The walk's outcome so far: (all parts in, the first error or "", certificates, pairings). -/
structure Tally where
  done : Bool
  err : String
  checked : Nat
  pairings : Nat
  deriving Inhabited

def tally (page : UInt64) (parts : Nat) : IO Tally := do
  let mut t : Tally := ⟨true, "", 0, 0⟩
  for k in [0:parts] do
    match (← report page k) with
    | none => t := { t with done := false }
    | some r =>
      t := { t with checked := t.checked + r.checked, pairings := t.pairings + r.pairings }
      if r.err != "" && t.err == "" then
        t := { t with err := r.err }
  return t

/-- What to say when a child that exited (`dead`, reaped) is one of the walkers `pids` and had not
reported: it was killed or crashed (the OOM killer, a signal, a panic), and its part of the walk
was never checked, so the walk has failed. "" when `dead` is not a walker, or it reported. -/
def lost (page : UInt64) (pids : Array UInt64) (dead : UInt64) : IO String := do
  for k in [0:pids.size] do
    if pids[k]! == dead then
      match (← report page k) with
      | some _ => return ""
      | none => return s!"walker {k} (pid {dead}) exited without reporting"
  return ""

/-- Waits until every part has reported or one failed: a part that reports an error, or a walker
that exits without reporting (`lost`). Reaps the walkers that exit, in the process that started
them (which has no other children). -/
def wait (page : UInt64) (parts : Nat) (pids : Array UInt64) : IO Tally := do
  let mut t ← tally page parts
  while !t.done && t.err == "" do
    IO.sleep 5
    let dead ← Sys.reapChild
    if dead != 0 then
      let e ← lost page pids dead
      if e != "" then
        return { t with err := e }
    t ← tally page parts
  return t

/-- Runs the walk and waits for it: the tally, and the time it took in ms. -/
def run (bd : Sui.Bundle) (anchor : ByteArray) (first stop parts : Nat) : IO (Tally × Nat) := do
  let t0 ← IO.monoMsNow
  if stop <= first then
    return (⟨true, "", 0, 0⟩, 0)
  let page ← create
  let pids ← start bd anchor first stop parts page
  let t ← wait page parts pids
  for pid in pids do
    Sys.kill pid 9
  -- (a walker reaped in `wait` is not waited for again: with no child left, waitChild returns)
  for _ in pids do
    let _ ← Sys.waitChild
  let t1 ← IO.monoMsNow
  return (t, t1 - t0)

end Walkers
