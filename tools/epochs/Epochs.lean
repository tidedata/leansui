import Sui.Bundle
import Sui.Convert

/-!
# `epochs`: the bundle's helper, built by official Lean

    lake build epochs
    .lake/build/bin/epochs info FILE...       seq, epoch, end-of-epoch flag, timestamp of each checkpoint
    .lake/build/bin/epochs extract FILE...    `epoch seq summary-hex sig-hex` of each end-of-epoch one
    .lake/build/bin/epochs walk BUNDLE        verify the bundle from genesis and time it

FILE is a `<seq>.chk` blob or a `<seq>.binpb.zst` archive proto. Official Lean's compiler makes
this a native program on any machine, macOS on arm64 included; `leansui` (leanc) runs the same
walk at startup. Only `main` below steps outside leanc's Lean (it takes a `List`).
-/

open Sui

def isZst (path : String) : Bool := path.endsWith ".zst"

def loadBlob (path : String) : IO (String × ByteArray) := do
  let raw ← IO.FS.readBinFile path
  if isZst path then
    let r := archiveToBlob raw
    return (r.err, r.blob)
  return ("", raw)

def info (paths : Array String) (hex : Bool) : IO UInt32 := do
  let mut bad : UInt32 := 0
  for p in paths do
    let (why, blob) ← loadBlob p
    if why != "" then
      IO.println s!"{p} error {why}"
      bad := 1
      continue
    let r := index blob
    if r.err != 0 then
      IO.println s!"{p} error decode {r.err} at {r.at_}"
      bad := 1
      continue
    let s := Summary.parse blob r.idx.summary
    if hex then
      if s.endOfEpoch then
        IO.println s!"{s.epoch} {s.sequenceNumber} {Hex.encode (r.idx.summary.bytes blob)} {Hex.encode (r.idx.sig.bytes blob)}"
      else
        IO.eprintln s!"{p}: checkpoint {s.sequenceNumber} is not end-of-epoch"
        bad := 1
    else
      IO.println s!"{s.sequenceNumber} {s.epoch} {if s.endOfEpoch then 1 else 0} {s.timestampMs}"
  return bad

def walk (path : String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let bd := Bundle.parse (← IO.FS.readBinFile path)
  if bd.err != "" then
    IO.println s!"{path}: {bd.err}"
    return 1
  IO.println s!"{path}: {bd.data.size} bytes, genesis {bd.genesis.len} bytes, {bd.keyCount} keys, {bd.entries.size} epochs"
  let mut w := Walk.genesis bd mainnetGenesisDigest
  let t1 ← IO.monoMsNow
  IO.println s!"genesis: {if w.err == "" then "anchored, committee 0 has " ++ toString w.committee.committee.keys.size ++ " members" else w.err} ({t1 - t1 + (t1 - t0)} ms)"
  let mut lap := t1
  while !Walk.done bd w do
    w := Walk.step bd w
    if w.next % 100 == 0 && w.err == "" then
      let now ← IO.monoMsNow
      IO.println s!"  epoch {w.epoch}: {now - lap} ms for the last 100, {w.cache.decoded} keys decoded"
      lap := now
  let t2 ← IO.monoMsNow
  if w.err != "" then
    IO.println s!"walk failed: {w.err}"
    return 1
  IO.println s!"walk: committees 0 to {w.epoch} verified, {w.pairings} certificates, {w.cache.decoded} keys decoded, {t2 - t1} ms (genesis {t1 - t0} ms)"
  IO.println s!"last end-of-epoch checkpoint {w.last.sequenceNumber}, digest {Hex.encode w.last.digest}"
  return 0

def run (args : Array String) : IO UInt32 := do
  if args.size >= 2 && args[0]! == "info" then
    return ← info (args.extract 1 args.size) false
  if args.size >= 2 && args[0]! == "extract" then
    return ← info (args.extract 1 args.size) true
  if args.size == 2 && args[0]! == "walk" then
    return ← walk args[1]!
  IO.eprintln "usage: epochs info FILE... | extract FILE... | walk BUNDLE"
  return 2

def main (args : List String) : IO UInt32 := run args.toArray
