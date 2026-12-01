import Net.Https
import Encoding.Hex

/-- Live smoke test: three GETs on one connection, then a 404. -/
def main : IO Unit := do
  let mut c := Https.Client.create "checkpoints.mainnet.sui.io"
  for seq in #[342451157, 342451158, 342451159, 1, 999999999999] do
    let t0 ← IO.monoMsNow
    let (r, c1) ← Https.get c s!"/{seq}.binpb.zst"
    c := c1
    let t1 ← IO.monoMsNow
    IO.println s!"{seq}: ok {r.ok} {r.err} status {r.status} body {r.body.size} keep {r.keepAlive} served {c.served} suite {c.tls.suite} {t1 - t0} ms"
  c ← Https.disconnect c
  let r ← Https.fetch "checkpoints.mainnet.sui.io" "/0.chk"
  IO.println s!"0.chk: {r.status} {r.body.size} {Hex.encode (Https.header r "content-length")}"
