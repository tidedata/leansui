import ConfCommittees

/-!
# Suite `sync-follow`: the mutant and edge items

zui's `sync-follow` (`src/sync/conformance.zig`; truth from `zui-sync-truth`, Mysten's sui-types
over the corpus): `vectors/sync-follow/{dense,sparse}.mutants.jsonl`, single-fault mutations of
real blobs (bit flips in the contents, a transaction, effects, events, objects, the summary, the
certificate; a wrong predecessor digest), and `edge/edge.jsonl` with 32 hand-made blobs (signer
bitmap encodings sui-node accepts or rejects, quorum edges, aggregate signature bytes, output
object, event and transaction lists). Each has the predecessor's digest and Mysten's outcome:
`expect` (`ok` or `reject`) and the class of the first failed check.

The client runs its whole check on the blob: `Sui.verifyCheckpointBls` without a predecessor
(decode, certificate, contents, every transaction), then `Sui.verifyOutputObjects`, then the link
the truth tool checks, `previous_digest` against the given digest, under the committee of the
unmutated blob's epoch (or the item's `committee_epoch`), derived from the corpus. Its verdict
maps onto the truth's classes (`decode`, `epoch`, `bitmap`, `stake`, `signature`, `contents`,
`tx_count`, `tx`, `effects`, `events`, `objects`, `chain`); `effects_tx` (the effects' own
transaction digest, which the client checks before the effects digest) counts as `effects`.

Two things are compared per item: accepted or rejected, and the class. The truth tool checks
in the order of zui's apply path (contents, transactions, objects, then the certificate, then
the link); the client checks in sui-types' order (the certificate before the contents, the order
the `checkpoint-verify` truth uses). A fault that fails two checks, such as a flipped bit in the
summary's `content_digest` (the summary is what the certificate signs), gets a different class
from each order while both reject it; the runner counts accept/reject and class differences
apart.
-/

namespace Conf.Sync
open Sui

/-- The truth's class for a digest mismatch. -/
def whatClass (w : What) : String :=
  match w with
  | .contents => "contents"
  | .txCount => "tx_count"
  | .transaction => "tx"
  | .effectsTx => "effects"
  | .effects => "effects"
  | .events => "events"
  | .outputObject => "objects"
  | .missingOutput => "objects"

/-- The truth's class for a client verdict. -/
def className (v : Verdict) : String :=
  match v with
  | .ok => "ok"
  | .decode => "decode"
  | .epochMismatch => "epoch"
  | .badBitmap => "bitmap"
  | .insufficientStake => "stake"
  | .badSignature => "signature"
  | .chainBreak => "chain"
  | .digestMismatch w _ => whatClass w

/-- The client's whole check of `blob` under `pc`, linked to the predecessor digest `prev`. -/
def check (pc : PreparedCommittee) (blob prev : ByteArray) : Verdict := Id.run do
  let v := verifyCheckpointBls pc blob none
  if !v.isOk then
    return v
  let r := index blob
  let o := verifyOutputObjects blob r.idx
  if !o.isOk then
    return o
  let s := Summary.parse blob r.idx.summary
  if !s.hasPrevious || prev.size != 32 || !Fast.sameAt blob s.previousDigest prev 0 32 then
    return .chainBreak
  return .ok

structure Result where
  items : Nat
  acceptDiffer : Nat
  classDiffer : Nat
  store : Store
  deriving Inhabited

/-- Runs the mutant files and the edge file of `dir` (`vectors/sync-follow`). -/
def run (st0 : Store) (dir : String) : IO Result := do
  let mut st := st0
  let mut items := 0
  let mut acceptDiffer := 0
  let mut classDiffer := 0
  for which in #["dense", "sparse", "edge"] do
    let path := if which == "edge" then dir ++ "/edge/edge.jsonl" else dir ++ "/" ++ which ++ ".mutants.jsonl"
    let raw ← IO.FS.readBinFile path
    let mut n := 0
    for l in lines raw do
      n := n + 1
      let mut blob := ByteArray.empty
      let mut epoch := 0
      let mut name := ""
      if which == "edge" then
        name := strAt l (field l "name")
        let b ← IO.FS.readBinFile s!"{dir}/edge/{name}.chk"
        blob := b
        epoch := numAt l (field l "committee_epoch")
      else
        let seq := numAt l (field l "seq")
        name := s!"{n}/{seq}-{strAt l (field l "mutation")}"
        let orig ← IO.FS.readBinFile s!"{st.corpus}/chk/{seq}.chk"
        -- the truth tool takes the committee from the unmutated blob
        epoch := (Fast.le64 orig 1).toNat
        blob := orig
        let nums := numsAt l (field l "flips")
        let mut i := 0
        while i + 1 < nums.size do
          blob := blob.set! nums[i]! (blob[nums[i]!]! ^^^ nums[i + 1]!.toUInt8)
          i := i + 2
        let ce := field l "committee_epoch"
        if !(isNull l ce) then
          epoch := numAt l ce
      let st2 ← st.get epoch
      st := st2
      items := items + 1
      let wantAccept := strAt l (field l "expect") == "ok"
      let wantClass := strAt l (field l "class")
      let why := st.missing epoch
      if why != "" then
        acceptDiffer := acceptDiffer + 1
        IO.println s!"DIFF sync-follow {which}/{name}: {why}"
        continue
      let v := check st.comms[epoch]! blob (hexAt l (field l "prev"))
      if v.isOk != wantAccept then
        acceptDiffer := acceptDiffer + 1
        IO.println s!"DIFF sync-follow {which}/{name}: accepted {v.isOk}, truth {wantAccept} (client {v.name}, truth class {wantClass})"
      else if className v != wantClass then
        classDiffer := classDiffer + 1
        IO.println s!"DIFF sync-follow {which}/{name}: class {className v} ({v.name}), truth {wantClass}"
  return ⟨items, acceptDiffer, classDiffer, st⟩

end Conf.Sync
