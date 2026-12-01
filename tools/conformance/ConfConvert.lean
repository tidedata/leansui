import Sui.Convert
import ConfCommittees

/-!
# Suite `node-convert`, over every archive proto in the corpus

zui's `node-convert` (`src/node/conformance.zig`): an archive proto (`<seq>.binpb.zst`, the
zstd-compressed `sui.rpc.v2.Checkpoint` from Mysten's archive) converted to a checkpoint blob must
equal `chk/<seq>.chk`, which `zui-dumper convert` made with sui-types (`Checkpoint ->
CheckpointData`), byte for byte. zui runs it over `binpb-done/`; this runner takes any list of
protos (the corpus also has `binpb-r4/`, `binpb-exec/` and `binpb-hist/`), each compared with
`chk/<seq>.chk`, or `chk-extra/<seq>.chk` when the former is absent (the list file names the blob). A proto with
neither is counted as skipped.

The client's conversion is `Sui.archiveToBlob` (its own zstd decoder, then `Sui.protoToBlob`).

Not every `chk/` blob was made from the proto beside it: zui made `chk/` from `binpb-done/`, but
for older checkpoints it fetched the S3 archive's own `.chk`, which is lossy (it drops immutable
inputs, read-only consensus roots and loaded runtime objects; zui CORPUS.md) and may carry another
valid certificate for the same summary (certificates are not unique). So when the bytes differ,
the runner says which parts differ (`summary`, `cert`, `contents`, `tx-count`, and per transaction
`tx-data`, `tx-sigs` (the envelope's signatures, the data being equal), `effects`, `events`,
`inputs`, `outputs`) and verifies the converted blob in full under its
epoch's committee (`Sui.verifyCheckpointBls`, then `Sui.verifyOutputObjects`): a difference only
in `cert` and `inputs`, with a converted blob that verifies, is the two sources disagreeing, not
the conversion.
-/

namespace Conf.Convert
open Sui

def joinPlus (a : Array String) : String := Id.run do
  let mut out := ""
  for i in [0:a.size] do
    out := if i == 0 then a[i]! else out ++ "+" ++ a[i]!
  return out

/-- The parts in which two checkpoint blobs differ, joined by `+` ("" when none). -/
def partsDiffer (a b : ByteArray) : String := Id.run do
  let ra := index a
  let rb := index b
  if ra.err != 0 || rb.err != 0 then
    return "decode"
  let x := ra.idx
  let y := rb.idx
  let mut names : Array String := #[]
  if x.summary.bytes a != y.summary.bytes b then
    names := names.push "summary"
  if x.sig.bytes a != y.sig.bytes b then
    names := names.push "cert"
  if x.contents.bytes a != y.contents.bytes b then
    names := names.push "contents"
  if x.txs.size != y.txs.size then
    names := names.push "tx-count"
    return joinPlus names
  let mut txData := false
  let mut tx := false
  let mut eff := false
  let mut ev := false
  let mut ins := false
  let mut outs := false
  for i in [0:x.txs.size] do
    let p := x.txs[i]!
    let q := y.txs[i]!
    if p.data.bytes a != q.data.bytes b then
      txData := true
    else if p.transaction.bytes a != q.transaction.bytes b then
      tx := true
    if p.effects.bytes a != q.effects.bytes b then
      eff := true
    if p.hasEvents != q.hasEvents || (p.hasEvents && p.events.bytes a != q.events.bytes b) then
      ev := true
    if p.inCount != q.inCount then
      ins := true
    else
      for k in [0:p.inCount] do
        if x.objs[p.inFirst + k]!.bytes a != y.objs[q.inFirst + k]!.bytes b then
          ins := true
    if p.outCount != q.outCount then
      outs := true
    else
      for k in [0:p.outCount] do
        if x.objs[p.outFirst + k]!.bytes a != y.objs[q.outFirst + k]!.bytes b then
          outs := true
  if txData then
    names := names.push "tx-data"
  if tx then
    names := names.push "tx-sigs"
  if eff then
    names := names.push "effects"
  if ev then
    names := names.push "events"
  if ins then
    names := names.push "inputs"
  if outs then
    names := names.push "outputs"
  return joinPlus names

structure Counts where
  items : Nat
  equal : Nat
  differ : Nat
  skipped : Nat
  bytesIn : Nat
  bytesOut : Nat
  deriving Inhabited

/-- `paths` are proto files and `wants[k]` the blob `paths[k]` must convert to (empty: none in
the corpus, the proto is skipped). A blob that differs is explained (`partsDiffer`) and the
converted blob verified under committees derived from the corpus (`st`). -/
def run (st0 : Store) (paths wants : Array String) : IO Counts := do
  let mut st := st0
  let mut c : Counts := ⟨0, 0, 0, 0, 0, 0⟩
  for k in [0:paths.size] do
    let path := paths[k]!
    if wants[k]! == "" then
      c := { c with skipped := c.skipped + 1 }
      IO.println s!"SKIP node-convert {path}: no chk/<seq>.chk or chk-extra/<seq>.chk in the corpus"
      continue
    let z ← IO.FS.readBinFile path
    let want ← IO.FS.readBinFile wants[k]!
    let got := archiveToBlob z
    c := { c with items := c.items + 1, bytesIn := c.bytesIn + z.size, bytesOut := c.bytesOut + want.size }
    if got.err != "" then
      c := { c with differ := c.differ + 1 }
      IO.println s!"DIFF node-convert {path}: conversion fails: {got.err}"
    else if got.blob != want then
      c := { c with differ := c.differ + 1 }
      let parts := partsDiffer got.blob want
      let r := index got.blob
      let mut verdict := "decode"
      if r.err == 0 then
        let e := (Summary.parse got.blob r.idx.summary).epoch.toNat
        let st2 ← st.get e
        st := st2
        if st.missing e != "" then
          verdict := "no committee: " ++ st.missing e
        else
          let v := verifyCheckpointBls st.comms[e]! got.blob none
          verdict := if v.isOk then (verifyOutputObjects got.blob r.idx).name else v.name
      IO.println s!"DIFF node-convert {path}: {got.blob.size} bytes, the chk has {want.size}, first difference at {firstDiff got.blob want}; parts {parts}; converted blob verifies: {verdict}"
    else
      c := { c with equal := c.equal + 1 }
  return c

end Conf.Convert
