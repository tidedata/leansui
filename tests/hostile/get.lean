import Sys
import Source

/-! One `Src.get` (the fetch tile's request) against 127.0.0.1:PORT, with the client's default
limits; prints how it ended and how long it took. -/

def main : IO Unit := do
  let port := (← Sys.arg 1).toNat!
  let c := { Https.Client.create "127.0.0.1" with port := port.toUInt16 }
  let t0 ← IO.monoMsNow
  let a ← Src.get c "/1.binpb.zst" false
  let t1 ← IO.monoMsNow
  IO.println s!"ok {a.resp.ok} err '{a.resp.err}' status {a.resp.status} body {a.resp.body.size} ms {t1 - t0}"
