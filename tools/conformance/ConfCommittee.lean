import ConfCommittees

/-!
# Suite `committee`

zui's items (`src/checkpoint/conformance.zig`, `runCommittee`), with Mysten's truth from
`zui-truth-checkpoint committees` and `synth`:

* `epoch/<e>` for every line of `vectors/checkpoint-verify/committees.jsonl` (one per epoch,
  Mysten's `Committee::new` over the genesis system state and each end-of-epoch
  `next_epoch_committee`): the committee the client derives from the corpus (`ConfCommittees`)
  has the same epoch, members in the same order, the same stakes, total, quorum and validity
  thresholds.
* `synth/<id>` for every line of `synth.jsonl`: `Committee.new` and the key decode on inputs the
  chain never produced. Mysten panics or builds the committee; when it builds one, the fields
  must agree, and a `cert` (a summary and its signature info) must get the same verdict from the
  certificate check (`Sui.certify` with the pairing of `Sui.VerifyBls`).
* `chain/<e>` for every completed epoch: its last checkpoint verifies in full (no predecessor)
  under the committee derived for `e`, and it is the end of epoch `e`.
-/

namespace Conf.Committee
open Sui

/-- The differences between a committee and the truth's fields. -/
def diffCommittee (c : Sui.Committee) (epoch : UInt64) (keys : Array String) (stakes : Array UInt64)
    (total quorum validity : UInt64) : String := Id.run do
  if c.epoch != epoch then
    return s!"epoch {c.epoch}, truth {epoch}"
  if c.keys.size != keys.size then
    return s!"{c.keys.size} members, truth {keys.size}"
  let mut sum : UInt64 := 0
  for i in [0:keys.size] do
    if Hex.encode c.keys[i]! != keys[i]! then
      return s!"member {i}: key differs"
    if c.stakes[i]! != stakes[i]! then
      return s!"member {i}: stake {c.stakes[i]!}, truth {stakes[i]!}"
    sum := sum + c.stakes[i]!
  if sum != total then
    return s!"total {sum}, truth {total}"
  if quorumThreshold != quorum then
    return s!"quorum {quorumThreshold}, truth {quorum}"
  if validityThreshold != validity then
    return s!"validity {validityThreshold}, truth {validity}"
  return ""

def u64s (l : ByteArray) (p : Nat) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := #[]
  for e in elems l p do
    out := out.push (u64At l e)
  return out

/-- The certificate check on a bare certified summary (summary BCS, signature-info BCS). -/
def certVerdict (p : PreparedCommittee) (summary sig : ByteArray) : String := Id.run do
  let b := summary ++ sig
  let cs := Bcs.finishAt (checkpointSummary b (Bcs.start 0)) summary.size
  let ci := Bcs.finish b (quorumSignInfo b (Bcs.start summary.size))
  if cs.err != 0 || ci.err != 0 then
    return "decode"
  let ix : Index := ⟨⟨0, summary.size⟩, ⟨summary.size, sig.size⟩, ⟨0, 0⟩, #[], #[], #[]⟩
  let s := Summary.parse b ix.summary
  let si := SigInfo.parse b ix.sig
  if !(Bls.signatureOfBytes (b.extract si.signature (si.signature + 48))).isSome then
    return "decode"
  let v := certify p.committee b s si ⟨true, true⟩
  if !v.isOk then
    return v.name
  return if (blsCheck p b ix).valid then "ok" else "bad_signature"

/-- Runs every item; `corpus` is the corpus root. Returns (items, disagreements). -/
def run (st0 : Store) : IO (Nat × Nat) := do
  let mut st := st0
  let mut items := 0
  let mut differ := 0
  -- epoch/<e>
  let raw ← IO.FS.readBinFile (st.corpus ++ "/vectors/checkpoint-verify/committees.jsonl")
  for l in lines raw do
    let e := numAt l (field l "epoch")
    let st2 ← st.get e
    st := st2
    items := items + 1
    let why := st.missing e
    let d := if why != "" then why else
      diffCommittee st.comms[e]!.committee e.toUInt64 (strsAt l (field l "keys")) (u64s l (field l "stakes"))
        (u64At l (field l "total")) (u64At l (field l "quorum")) (u64At l (field l "validity"))
    if d != "" then
      differ := differ + 1
      IO.println s!"DIFF committee epoch/{e}: {d}"
  -- synth/<id>
  let sraw ← IO.FS.readBinFile (st.corpus ++ "/vectors/checkpoint-verify/synth.jsonl")
  for l in lines sraw do
    let id := strAt l (field l "id")
    let epoch := u64At l (field l "epoch")
    let mut keys : Array ByteArray := #[]
    let mut stakes : Array UInt64 := #[]
    for r in elems l (field l "rights") do
      let kv := elems l r
      keys := keys.push (hexAt l kv[0]!)
      stakes := stakes.push (u64At l kv[1]!)
    let nc := Sui.Committee.new epoch keys stakes
    let prepared := if nc.err == 0 then prepare nc.committee else none
    let want := strAt l (field l "verdict")
    items := items + 1
    let mut d := ""
    match prepared with
    | none =>
      if want != "panic" then
        d := s!"Mysten builds the committee, the client refuses it (Committee.new code {nc.err})"
    | some p =>
      if want == "panic" then
        d := "Mysten panics, the client built a committee"
      else
        d := diffCommittee p.committee epoch (strsAt l (field l "keys")) (u64s l (field l "stakes"))
          (u64At l (field l "total")) (u64At l (field l "quorum")) (u64At l (field l "validity"))
        let cp := field l "cert"
        if d == "" && !(isNull l cp) then
          let wantV := strAt l (fieldIn l cp "verdict")
          let got := certVerdict p (hexAt l (fieldIn l cp "summary")) (hexAt l (fieldIn l cp "sig"))
          if got != wantV then
            d := s!"cert verdict {got}, truth {wantV}"
    if d != "" then
      differ := differ + 1
      IO.println s!"DIFF committee synth/{id}: {d}"
  -- chain/<e>
  for e in [0:st.last.size] do
    if !st.hasLast[e]! then
      continue
    let st2 ← st.get e
    st := st2
    items := items + 1
    let why := st.missing e
    let mut d := why
    if why == "" then
      let seq := st.last[e]!
      let b ← IO.FS.readBinFile s!"{st.corpus}/chk/{seq}.chk"
      let v := verifyCheckpointBls st.comms[e]! b none
      if !v.isOk then
        d := s!"end-of-epoch checkpoint {seq}: {v.name}"
      else
        let s := Summary.parse b (index b).idx.summary
        if !s.endOfEpoch || s.epoch.toNat != e then
          d := s!"checkpoint {seq} is not the end of epoch {e}"
    if d != "" then
      differ := differ + 1
      IO.println s!"DIFF committee chain/{e}: {d}"
  return (items, differ)

end Conf.Committee
