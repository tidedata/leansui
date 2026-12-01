import ConfBls
import ConfVerify
import ConfCommittee
import ConfTruth
import ConfChain
import ConfConvert
import ConfBcs
import ConfSync
import ConfHash

/-!
# The conformance runner's commands

    bls LIST                   suite bls-cert: the vector files named in LIST
    verify CORPUS LIST         suite checkpoint-verify: the verify/<epoch>.jsonl files in LIST
    committee CORPUS           suite committee: every epoch, synth.jsonl, the end-of-epoch chain
    truth CORPUS LIST          suites corpus (header), bcs (ranges), digests: the seqs in LIST
    chain CORPUS LIST FROM TO  suites corpus-chain and corpus (epoch index): LIST is every seq of
                               the corpus, ascending; this shard checks LIST[FROM, TO)
    convert CORPUS LIST        suite node-convert: LIST lines are `proto<TAB>blob` (blob empty
                               when the corpus has none)
    codec FILE                 suite bcs-codec: vectors/bcs-codec/vectors.jsonl
    sync CORPUS                suite sync-follow, its mutant and edge items
    hash CORPUS K N            suite hash: lines K, K+N, ... of corpus-blobs.tsv.zst, and with
                               K = 0 also synthetic.tsv.zst

A list file has one entry per line. Each command prints `DIFF` lines for disagreements and ends
with one `RESULT` line: the suite, items, agreements, disagreements, milliseconds. The process
exits with 1 when anything disagrees. `ConfMain.lean` (leanc) and `MainLean.lean` (official Lean)
both call `dispatch`; neither does anything else.
-/

namespace Conf

/-- The entries of a list file (tab-separated fields kept in one string). -/
def listFile (path : String) : IO (Array String) := do
  let raw ← IO.FS.readBinFile path
  let mut out : Array String := #[]
  for l in lines raw do
    out := out.push (String.fromUTF8! l)
  return out

/-- The fields of a tab-separated entry. -/
def tabs (s : String) : Array String := Id.run do
  let b := s.toUTF8
  let mut out : Array String := #[]
  let mut st := 0
  for i in [0:b.size] do
    if b[i]! == 9 then
      out := out.push (String.fromUTF8! (b.extract st i))
      st := i + 1
  out := out.push (String.fromUTF8! (b.extract st b.size))
  return out

def natOfString (s : String) : Nat := numAt s.toUTF8 0

def result (suite : String) (items agree differ : Nat) (ms : Nat) (extra : String) : IO Unit :=
  IO.println s!"RESULT {suite} items {items} agree {agree} disagree {differ} ms {ms}{extra}"

def usage : IO Nat := do
  IO.println "usage: conformance bls LIST | verify CORPUS LIST | committee CORPUS | truth CORPUS LIST | chain CORPUS LIST FROM TO | convert CORPUS LIST | codec FILE | sync CORPUS | hash CORPUS K N"
  return 1

/-- Runs the command `args` (without the program name); the number of disagreements, or 1 for a
usage or setup error. -/
def dispatch (args : Array String) : IO Nat := do
  if args.size == 0 then
    let u ← usage
    return u
  let cmd := args[0]!
  let t0 ← IO.monoMsNow
  if cmd == "bls" && args.size == 2 then
    let files ← listFile args[1]!
    let r ← BlsCert.run files
    let t1 ← IO.monoMsNow
    result "bls-cert" r.1 (r.1 - r.2) r.2 (t1 - t0) s!" files {files.size}"
    return r.2
  if cmd == "verify" && args.size == 3 then
    let loaded ← Store.load args[1]!
    match loaded with
    | none =>
      IO.println "epochs.jsonl does not list epochs 0, 1, 2, ... in order"
      return 1
    | some st =>
      let files ← listFile args[2]!
      let r ← Verify.run st files
      let t1 ← IO.monoMsNow
      result "checkpoint-verify" r.items (r.items - r.differ) r.differ (t1 - t0)
        s!" files {files.size} pairings {r.pairings}"
      return r.differ
  if cmd == "committee" && args.size == 2 then
    let loaded ← Store.load args[1]!
    match loaded with
    | none =>
      IO.println "epochs.jsonl does not list epochs 0, 1, 2, ... in order"
      return 1
    | some st =>
      let r ← Committee.run st
      let t1 ← IO.monoMsNow
      result "committee" r.1 (r.1 - r.2) r.2 (t1 - t0) ""
      return r.2
  if cmd == "truth" && args.size == 3 then
    let entries ← listFile args[2]!
    let mut seqs : Array Nat := #[]
    for e in entries do
      seqs := seqs.push (natOfString e)
    let r ← Truth.run args[1]! seqs
    let t1 ← IO.monoMsNow
    result "truth-lines" r.lines (r.lines - r.linesDiffer) r.linesDiffer (t1 - t0)
      s!" checkpoints {r.checkpoints} agreeing {r.agreeing} digests {r.digests} signing {r.signing} bytes {r.bytes}"
    return r.linesDiffer + (r.checkpoints - r.agreeing)
  if cmd == "chain" && args.size == 5 then
    let loaded ← Store.load args[1]!
    match loaded with
    | none =>
      IO.println "epochs.jsonl does not list epochs 0, 1, 2, ... in order"
      return 1
    | some st =>
      let entries ← listFile args[2]!
      let mut seqs : Array Nat := #[]
      for e in entries do
        seqs := seqs.push (natOfString e)
      let from_ := natOfString args[3]!
      let to0 := natOfString args[4]!
      let to_ := if to0 > seqs.size then seqs.size else to0
      let r ← Chain.run st seqs from_ to_
      let t1 ← IO.monoMsNow
      let ms := t1 - t0
      result "corpus-chain" r.pairs (r.pairs - r.pairsDiffer) r.pairsDiffer ms ""
      result "corpus-epoch-index" r.blobs (r.blobs - r.blobsDiffer) r.blobsDiffer ms ""
      if from_ == 0 then
        result "corpus-epochs-present" r.epochs (r.epochs - r.epochsDiffer) r.epochsDiffer ms ""
      return r.pairsDiffer + r.blobsDiffer + r.epochsDiffer
  if cmd == "convert" && args.size == 3 then
    let loaded ← Store.load args[1]!
    match loaded with
    | none =>
      IO.println "epochs.jsonl does not list epochs 0, 1, 2, ... in order"
      return 1
    | some st =>
      let entries ← listFile args[2]!
      let mut paths : Array String := #[]
      let mut wants : Array String := #[]
      for e in entries do
        let f := tabs e
        paths := paths.push f[0]!
        wants := wants.push (if f.size > 1 then f[1]! else "")
      let r ← Convert.run st paths wants
      let t1 ← IO.monoMsNow
      result "node-convert" r.items r.equal r.differ (t1 - t0)
        s!" skipped {r.skipped} proto-bytes {r.bytesIn} blob-bytes {r.bytesOut}"
      return r.differ
  if cmd == "codec" && args.size == 2 then
    let r ← Codec.run args[1]!
    let t1 ← IO.monoMsNow
    result "bcs-codec" r.1 (r.1 - r.2) r.2 (t1 - t0) ""
    return r.2
  if cmd == "sync" && args.size == 2 then
    let loaded ← Store.load args[1]!
    match loaded with
    | none =>
      IO.println "epochs.jsonl does not list epochs 0, 1, 2, ... in order"
      return 1
    | some st =>
      let r ← Sync.run st (args[1]! ++ "/vectors/sync-follow")
      let t1 ← IO.monoMsNow
      let differ := r.acceptDiffer + r.classDiffer
      result "sync-follow" r.items (r.items - differ) differ (t1 - t0)
        s!" accept-differ {r.acceptDiffer} class-differ {r.classDiffer}"
      return differ
  if cmd == "hash" && args.size == 4 then
    let k := natOfString args[2]!
    let n := natOfString args[3]!
    let mut items := 0
    let mut differ := 0
    let mut na := 0
    if k == 0 then
      let r ← Hash.synthetic (args[1]! ++ "/vectors/hash/synthetic.tsv.zst")
      items := items + r.items
      differ := differ + r.differ
      na := na + r.notApplicable
    let r ← Hash.blobs args[1]! k (if n == 0 then 1 else n)
    let t1 ← IO.monoMsNow
    items := items + r.items
    differ := differ + r.differ
    na := na + r.notApplicable
    result "hash" items (items - differ) differ (t1 - t0) s!" not-applicable {na}"
    return differ
  usage

end Conf
