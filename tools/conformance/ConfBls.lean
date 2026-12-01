import Crypto.Bls12381
import ConfJson

/-!
# Suite `bls-cert`

zui's `vectors/bls-cert/<epoch>.jsonl` (and `synthetic.jsonl`): the first line is a committee
(its BLS keys in committee index order), then one certificate per line (signer indices, the
signed message, the 48-byte aggregate signature) with the verdict Mysten's
`AuthorityQuorumSignInfo` BLS check gives. Each certificate goes through
`Bls.Committee.verifyCertificate`, as zui's `certFile` sends it through
`PreparedCommittee.verifyAggregateVerdict`: a signature of another length does not decode.
-/

namespace Conf.BlsCert

/-- Runs every file named in `files`; prints `DIFF` lines and returns (items, disagreements). -/
def run (files : Array String) : IO (Nat × Nat) := do
  let mut items := 0
  let mut differ := 0
  for path in files do
    let raw ← IO.FS.readBinFile path
    let ls := lines raw
    if ls.size == 0 then
      IO.println s!"DIFF {path}: empty file"
      differ := differ + 1
      continue
    let mut kb : Array ByteArray := #[]
    for k in strsAt ls[0]! (field ls[0]! "keys") do
      kb := kb.push (Hex.decode k)
    match Bls.Committee.ofBytes kb with
    | none =>
      IO.println s!"DIFF {path}: the committee does not decode"
      differ := differ + ls.size - 1
      items := items + ls.size - 1
    | some c =>
      for j in [1:ls.size] do
        let l := ls[j]!
        let signers := numsAt l (field l "signers")
        let msg := hexAt l (field l "msg")
        let sig := hexAt l (field l "sig")
        let want := strAt l (field l "verdict")
        let got := (c.verifyCertificate signers msg sig).name
        items := items + 1
        if got != want then
          differ := differ + 1
          IO.println s!"DIFF bls-cert {path} {numAt l (field l "seq")}/{strAt l (field l "case")}: want {want} got {got}"
  return (items, differ)

end Conf.BlsCert
