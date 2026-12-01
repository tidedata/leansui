import Follower

/-!
# `leansui bundle`: check the epoch bundle and time it

Walks `data/epochs/mainnet.epochs` from the anchored genesis checkpoint to the last finished
epoch, verifying every end-of-epoch certificate under the committee the one before it handed
over, in `--walkers` processes (`Walkers`; 1 walks in order in this process, as `Walk.step`).
-/

open Sui

def bundleUsage : String :=
  "leansui bundle — verify the epoch bundle from genesis and time it\n" ++
  "\n" ++
  "usage: leansui bundle [options]\n" ++
  "  --bundle PATH          the bundle (default data/epochs/mainnet.epochs)\n" ++
  "  --walkers N            processes (default 8; 1 = in order, in this process)\n"

def bundleMain (first : Nat) : IO Unit := do
  let argc ← Sys.argc
  let mut chosen := ""
  let mut walkers := 8
  let mut i := first
  while i < argc do
    let k ← Sys.arg i
    if k == "--help" || k == "-h" then
      IO.print bundleUsage
      return
    if i + 1 >= argc then
      IO.eprint bundleUsage
      Sys.exit 2
    let v ← Sys.arg (i + 1)
    if k == "--bundle" then
      chosen := v
    else if k == "--walkers" then
      walkers := ← Args.number k v
    else
      IO.eprint bundleUsage
      Sys.exit 2
    i := i + 2
  if walkers == 0 || walkers > Walkers.maxParts then
    Args.die s!"--walkers must be between 1 and {Walkers.maxParts}"
  let path ← Startup.bundlePath chosen
  let t0 ← IO.monoMsNow
  let bd := match (← Src.readWhole path) with
    | some b => Bundle.parse b
    | none => badBundle ByteArray.empty s!"cannot read {path}"
  let t1 ← IO.monoMsNow
  if bd.err != "" then
    Args.die s!"{path}: {bd.err}"
  let n := bd.entries.size
  IO.println s!"bundle       {path}: {Fmt.thousands bd.data.size.toUInt64} bytes, read and laid out in {t1 - t0} ms"
  IO.println s!"contents     genesis checkpoint ({Fmt.thousands bd.genesis.len.toUInt64} bytes), {n} end-of-epoch certificates (epochs 0 to {n - 1}), {bd.keyCount} distinct validator keys"
  if n == 0 then
    Args.die "the bundle has no entries"
  let mut checked := 0
  let mut pairings := 0
  let t2 ← IO.monoMsNow
  if walkers == 1 then
    let mut w := Walk.genesis bd mainnetGenesisDigest
    while !(Walk.done bd w) do
      w := Walk.step bd w
    if w.err != "" then
      IO.println s!"result       INVALID: {w.err}"
      Sys.exit 1
    checked := w.next + 1
    pairings := w.pairings
  else
    let (t, _) ← Walkers.run bd mainnetGenesisDigest 0 n walkers
    if t.err != "" then
      IO.println s!"result       INVALID: {t.err}"
      Sys.exit 1
    checked := t.checked
    pairings := t.pairings
  let t3 ← IO.monoMsNow
  let ms := t3 - t2
  IO.println (s!"walk         {checked} certificates (genesis and {n} epoch ends), {pairings} pairings, in {ms} ms with {walkers} {if walkers == 1 then "process, in order" else "processes"}" ++
    (if checked > 0 then s!" ({ms * 1000 / checked} µs each)" else ""))
  match bd.nextCommittee (n - 1) with
  | none => Args.die "the last entry names no committee"
  | some (com, prev) =>
    if (prepare com).isNone then
      IO.println s!"result       INVALID: entry {n - 1}: a key of committee {com.epoch} is not a curve point"
      Sys.exit 1
    IO.println s!"last         epoch {n - 1} ended at checkpoint {prev.sequenceNumber}, digest {Base58.encode prev.digest}"
    IO.println s!"next         committee of epoch {com.epoch}: {com.keys.size} members (the epoch a follower starts in when the bundle is current)"
  IO.println "result       VALID: every committee from genesis to the last epoch is certified by the one before"
