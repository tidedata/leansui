import Sui.Digest
import Encoding.Zstd
import ConfJson

/-!
# Suites `corpus` (header), `bcs` (byte ranges), `bcs-checkpoint` (strict decode) and `digests`

For every checkpoint, `zui-dumper truth` (Mysten's sui-types decoding the blob, re-encoding every
value and checking it lands on the same bytes) wrote `truth/checkpoint/<seq>.jsonl.zst`: a
header (sequence, epoch, length, transaction count, end of epoch, next protocol version,
timestamp, transaction kinds, signature schemes, failed transactions, largest object), then one
line per value with its Rust type, path, byte range `o, n`, digest `d` and signed-message digest
`sd`, and its canonical tree `t` (zui docs/CONFORMANCE.md).

The client validates the blob with Rust's decode rules (`Sui.index`; a refusal is a
disagreement, since every corpus blob decodes in Rust) and writes, from its index alone, what
each truth line says except the tree: the header from its own reading of the summary, kinds,
signature classification (`Sui.classifySig`), effects status and object sizes; every range from
the index; every digest (`Sui.Digest`) over those ranges. Each line must equal the truth line
with `t` cut off, byte for byte. The tree text is the one thing not compared: the client has no
tree renderer (it reads values in place and never builds them).
-/

namespace Conf.Truth
open Sui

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

/-- What the truth file says about blob `b`, from the index (`tests/sui_checkpoint.lean`). -/
def truthLines (b : ByteArray) (ix : Index) : Array String := Id.run do
  let sm := Summary.parse b ix.summary
  let si := SigInfo.parse b ix.sig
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

/-- Counts over the files run. -/
structure Counts where
  checkpoints : Nat
  /-- Checkpoints whose every line agrees. -/
  agreeing : Nat
  lines : Nat
  linesDiffer : Nat
  /-- Truth lines carrying a digest `d`, and a signed-message digest `sd`. -/
  digests : Nat
  signing : Nat
  bytes : Nat
  deriving Inhabited

def hasMember (l : ByteArray) (key : String) : Bool := field l key != 0

/-- Runs every checkpoint `chk/<seq>.chk` named in `seqs` against its truth file. -/
def run (corpus : String) (seqs : Array Nat) : IO Counts := do
  let mut c : Counts := ⟨0, 0, 0, 0, 0, 0, 0⟩
  for seq in seqs do
    let b ← IO.FS.readBinFile s!"{corpus}/chk/{seq}.chk"
    let z ← IO.FS.readBinFile s!"{corpus}/truth/checkpoint/{seq}.jsonl.zst"
    c := { c with checkpoints := c.checkpoints + 1, bytes := c.bytes + b.size }
    let (raw, why) := Zstd.decompress z
    let truth := lines raw
    c := { c with lines := c.lines + truth.size }
    if why != "" then
      IO.println s!"DIFF truth {seq}: the truth file does not decompress: {why}"
      c := { c with linesDiffer := c.linesDiffer + truth.size }
      continue
    let r := index b
    if r.err != 0 then
      IO.println s!"DIFF truth {seq}: the blob does not decode ({Bcs.errName r.err} at {r.at_})"
      c := { c with linesDiffer := c.linesDiffer + truth.size }
      continue
    let mine := truthLines b r.idx
    let mut bad := 0
    let mut shown := 0
    for i in [0:truth.size] do
      let want := withoutTree truth[i]!
      if i > 0 then
        if hasMember want "d" then
          c := { c with digests := c.digests + 1 }
        if hasMember want "sd" then
          c := { c with signing := c.signing + 1 }
      let got := if i < mine.size then mine[i]!.toUTF8 else ByteArray.empty
      if want != got then
        bad := bad + 1
        if shown < 3 then
          shown := shown + 1
          IO.println s!"DIFF truth {seq} line {i}: want {String.fromUTF8! want}"
          IO.println s!"DIFF truth {seq} line {i}: got  {String.fromUTF8! got}"
    if mine.size != truth.size then
      IO.println s!"DIFF truth {seq}: {mine.size} lines written, the truth has {truth.size}"
      if mine.size > truth.size then
        bad := bad + mine.size - truth.size
    c := { c with linesDiffer := c.linesDiffer + bad, agreeing := c.agreeing + (if bad == 0 then 1 else 0) }
  return c

end Conf.Truth
