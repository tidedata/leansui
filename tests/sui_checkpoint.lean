import Sui.Digest
import Encoding.Zstd
import Encoding.Hex

/-! Checkpoint blobs against the truth Mysten's code wrote for them.

For each fixture in `tests/fixtures/chk/`, the blob is validated and indexed (`Sui.index`), and
from the index alone this test writes what zui-dumper's truth file holds (zui
docs/CONFORMANCE.md): the header (sequence, epoch, length, transaction count, end of epoch, next
protocol version, timestamp, transaction kinds, signature schemes, failed transactions, largest
object), then one line per value with its kind, path, byte range, digest (`d`) and signed-message
digest (`sd`). Each line must equal the truth line with its canonical tree (`t`) cut off: every
byte range, every digest (summary, contents, transaction data, effects, events, input and output
objects) and both signed messages are compared. -/

open Sui

def fixtures : Array String := #["0", "9769", "9770", "342451157", "342451158", "342451159",
  "342451160", "342451161"]

/-- The lines of `b`, each without its newline. -/
def lines (b : ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut s := 0
  for i in [0:b.size] do
    if b[i]! == 10 then
      out := out.push (b.extract s i)
      s := i + 1
  if s < b.size then
    out := out.push (b.extract s b.size)
  return out

/-- A truth line without its `"t"` member (always last). -/
def withoutTree (l : ByteArray) : ByteArray := Id.run do
  let pat := ",\"t\":".toUTF8
  for i in [0:l.size] do
    if Fast.sameAt l i pat 0 pat.size then
      return (l.extract 0 i).push 125
  return l

def q (s : String) : String := "\"" ++ s ++ "\""

def line (k p : String) (s : Bcs.Span) : String :=
  "{\"k\":" ++ q k ++ ",\"p\":" ++ q p ++ ",\"o\":" ++ toString s.off ++ ",\"n\":" ++ toString s.len

def lineD (k p : String) (s : Bcs.Span) (d : ByteArray) : String :=
  line k p s ++ ",\"d\":" ++ q (Hex.encode d) ++ "}"

def lineDS (k p : String) (s : Bcs.Span) (d sd : ByteArray) : String :=
  line k p s ++ ",\"d\":" ++ q (Hex.encode d) ++ ",\"sd\":" ++ q (Hex.encode sd) ++ "}"

def boolText (x : Bool) : String := if x then "true" else "false"

/-- What the truth file says about blob `b`, from the index. -/
def truthLines (b : ByteArray) (ix : Index) : Array String := Id.run do
  let sm := Summary.parse b ix.summary
  let si := SigInfo.parse b ix.sig
  -- header
  let mut kinds := ""
  let mut sigs := ""
  let mut fails := ""
  let mut big := 0
  for i in [0:ix.txs.size] do
    let tx := ix.txs[i]!
    if i > 0 then
      kinds := kinds ++ ","
      sigs := sigs ++ ","
    kinds := kinds ++ q (kindName (txKind b tx.data))
    let mut one := ""
    for j in [0:tx.sigCount] do
      let sg := ix.sigs[tx.sigFirst + j]!
      let l := Bcs.length b (Bcs.start sg.off)
      if j > 0 then
        one := one ++ ","
      one := one ++ q (schemeName (classifySig b l.cur.pos l.val))
    sigs := sigs ++ "[" ++ one ++ "]"
    if txFailed b tx.effects then
      fails := if fails == "" then toString i else fails ++ "," ++ toString i
    for k in [0:tx.inCount + tx.outCount] do
      let o := ix.objs[tx.inFirst + k]!
      if o.len > big then
        big := o.len
  let nextPv := if sm.endOfEpoch then toString sm.nextProtocolVersion else "null"
  let mut out : Array String := #[]
  out := out.push ("{\"k\":\"Header\",\"seq\":" ++ toString sm.sequenceNumber ++ ",\"epoch\":" ++
    toString sm.epoch ++ ",\"len\":" ++ toString b.size ++ ",\"txs\":" ++ toString ix.txs.size ++
    ",\"eoe\":" ++ boolText sm.endOfEpoch ++ ",\"next_pv\":" ++ nextPv ++ ",\"ts\":" ++
    toString sm.timestampMs ++ ",\"kinds\":[" ++ kinds ++ "],\"sigs\":[" ++ sigs ++ "],\"fail\":[" ++
    fails ++ "],\"big\":" ++ toString big ++ "}")
  out := out.push (lineDS "CheckpointSummary" "summary" ix.summary (summaryDigest b ix.summary)
    (checkpointSigningDigest b ix.summary si.epoch))
  out := out.push (line "AuthorityStrongQuorumSignInfo" "summary.sig" ix.sig ++ "}")
  out := out.push (line "CertifiedCheckpointSummary" "summary.cert" ⟨ix.summary.off, ix.sig.stop - ix.summary.off⟩ ++ "}")
  out := out.push (lineD "CheckpointContents" "contents" ix.contents (contentsDigest b ix.contents))
  for i in [0:ix.txs.size] do
    let tx := ix.txs[i]!
    let p := "tx[" ++ toString i ++ "]"
    out := out.push (lineDS "TransactionData" (p ++ ".data") tx.data (transactionDigest b tx.data)
      (transactionSigningDigest b tx.data))
    for j in [0:tx.sigCount] do
      let sg := ix.sigs[tx.sigFirst + j]!
      let sp := p ++ ".sig[" ++ toString j ++ "]"
      out := out.push (line "GenericSignature" sp sg ++ "}")
      let l := Bcs.length b (Bcs.start sg.off)
      let scheme := classifySig b l.cur.pos l.val
      if scheme >= 3 && scheme <= 6 then
        out := out.push (line (schemeName scheme) (sp ++ ".inner") ⟨l.cur.pos + 1, l.val - 1⟩ ++ "}")
    out := out.push (line "Transaction" (p ++ ".transaction") tx.transaction ++ "}")
    out := out.push (lineD "TransactionEffects" (p ++ ".effects") tx.effects (effectsDigest b tx.effects))
    if tx.hasEvents then
      out := out.push (lineD "TransactionEvents" (p ++ ".events") tx.events (eventsDigest b tx.events))
    for k in [0:tx.inCount] do
      let o := ix.objs[tx.inFirst + k]!
      out := out.push (lineD "Object" (p ++ ".in[" ++ toString k ++ "]") o (objectDigest b o))
    for k in [0:tx.outCount] do
      let o := ix.objs[tx.outFirst + k]!
      out := out.push (lineD "Object" (p ++ ".out[" ++ toString k ++ "]") o (objectDigest b o))
  return out

def main : IO Unit := do
  let mut allOk := 0
  for name in fixtures do
    let t0 ← IO.monoMsNow
    let b ← IO.FS.readBinFile s!"tests/fixtures/chk/{name}.chk"
    let r := index b
    if r.err != 0 then
      IO.println s!"{name}: does not decode ({Bcs.errName r.err} at {r.at_})"
      continue
    let t1 ← IO.monoMsNow
    let mine := truthLines b r.idx
    let t2 ← IO.monoMsNow
    let z ← IO.FS.readBinFile s!"tests/fixtures/truth/{name}.jsonl.zst"
    let (raw, why) := Zstd.decompress z
    if why != "" then
      IO.println s!"{name}: truth file does not decompress: {why}"
      continue
    let truth := lines raw
    let mut same := 0
    let mut shown := 0
    for i in [0:truth.size] do
      let want := withoutTree truth[i]!
      let got := if i < mine.size then mine[i]!.toUTF8 else ByteArray.empty
      if want == got then
        same := same + 1
      else if shown < 3 then
        shown := shown + 1
        IO.println s!"  line {i}: want {String.fromUTF8! want}"
        IO.println s!"  line {i}: got  {String.fromUTF8! got}"
    let ok := same == truth.size && mine.size == truth.size
    if ok then
      allOk := allOk + 1
    let sm := Summary.parse b r.idx.summary
    IO.println s!"{name}: epoch {sm.epoch}, {r.idx.txs.size} txs, {r.idx.objs.size} objects, {r.idx.sigs.size} signatures: {same} of {truth.size} truth lines equal{if mine.size != truth.size then s!" (wrote {mine.size})" else ""}"
    IO.eprintln s!"{name}: index {t1 - t0} ms, digests {t2 - t1} ms"
  IO.println s!"{allOk} of {fixtures.size} checkpoints agree with the truth in every line"
