import ConfCommittees

/-!
# Suite `checkpoint-verify`

zui's `vectors/checkpoint-verify/verify/<epoch>.jsonl`: every corpus checkpoint as it is
(`real`) and 20 to 30 mutations of it (bits flipped in the summary, certificate, signature, signer
bitmap, contents, a transaction, effects, events or user signature; signer sets replaced, also as
run containers; the last transaction dropped; output objects changed; wrong predecessors), each
with the verdict sui-types' verification path gives (zui `tools/truth/checkpoint-verify`).

Each case is run as zui's `oneCase` runs it: the mutation is applied to `chk/<seq>.chk`
(xors, then the splice, then dropping the last transaction, laid out by the unmutated blob's
index), and the result is verified by `Sui.verifyIndexed` with the BLS pairing of
`Sui.VerifyBls` (the steps of `Sui.verifyCheckpointBls`) under the committee of the file's epoch,
or of the case's `committee`, derived from the corpus (`ConfCommittees`), with `prev` as the
previous checkpoint when the case gives one. `obj-*` cases check the output objects instead
(`Sui.verifyOutputObjects` on a blob that decodes).

The pairing outcome is remembered per checkpoint for each (committee, signature, message,
signers), so a case that only changes the contents or a transaction reuses the real
certificate's pairing; it is the same computation.
-/

namespace Conf.Verify
open Sui

/-- The truth tool's mutation of `b` (whose unmutated index is `ix`) described by the `mut`
object at `m`. -/
def mutate (b : ByteArray) (ix : Index) (l : ByteArray) (m : Nat) : ByteArray := Id.run do
  let mut out := b
  let x := fieldIn l m "xor"
  if !(isNull l x) then
    let nums := numsAt l x
    let mut i := 0
    while i + 1 < nums.size do
      out := out.set! nums[i]! (out[nums[i]!]! ^^^ nums[i + 1]!.toUInt8)
      i := i + 2
  let s := fieldIn l m "splice"
  if !(isNull l s) then
    let es := elems l s
    let off := numAt l es[0]!
    let del := numAt l es[1]!
    let ins := hexAt l es[2]!
    out := (out.extract 0 off ++ ins) ++ out.extract (off + del) out.size
  if isTrue l (fieldIn l m "drop_last_tx") then
    let n := ix.txs.size
    let countAt := ix.contents.stop
    let last := ix.txs[n - 1]!.transaction.off
    out := (Bcs.putUleb (out.extract 0 countAt) (n - 1) ++ out.extract (countAt + Bcs.ulebLen n) last)
  return out

/-- What the pairing depends on: the committee's epoch, the signature, the signed message and
the signers. -/
def memoKey (epoch : Nat) (b : ByteArray) (ix : Index) : ByteArray := Id.run do
  let si := SigInfo.parse b ix.sig
  let mut k := Fast.push64 ByteArray.empty epoch.toUInt64
  k := k ++ b.extract si.signature (si.signature + 48) ++ checkpointSignedMessage b ix.summary si.epoch
  for s in Bitmap.members b si.bitmap.off do
    k := Fast.push32 k s.toUInt64
  return k

structure Result where
  items : Nat
  differ : Nat
  pairings : Nat
  store : Store
  deriving Inhabited

/-- Runs the cases of `files` (each `.../verify/<epoch>.jsonl`). -/
def run (st0 : Store) (files : Array String) : IO Result := do
  let mut st := st0
  let mut items := 0
  let mut differ := 0
  let mut pairings := 0
  for path in files do
    let fileEpoch := seqOfPath path
    let raw ← IO.FS.readBinFile path
    let mut curSeq := 0
    let mut blob := ByteArray.empty
    let mut blobIx : Index := default
    let mut memoK : Array ByteArray := #[]
    let mut memoV : Array Bool := #[]
    for l in lines raw do
      let seq := numAt l (field l "seq")
      let name := strAt l (field l "case")
      let want0 := strAt l (field l "verdict")
      let w := field l "what"
      let want := if isNull l w then want0 else want0 ++ "/" ++ strAt l w ++ "/" ++ toString (numAt l (field l "index"))
      if blob.size == 0 || seq != curSeq then
        let nb ← IO.FS.readBinFile s!"{st.corpus}/chk/{seq}.chk"
        blob := nb
        blobIx := (index blob).idx
        curSeq := seq
        memoK := #[]
        memoV := #[]
      let bytes := mutate blob blobIx l (field l "mut")
      let r := index bytes
      let mut got := ""
      if r.err != 0 then
        got := "decode"
      else if startsWith name "obj-" then
        got := (verifyOutputObjects bytes r.idx).name
      else
        let ck := field l "committee"
        let epoch := if isNull l ck then fileEpoch else numAt l ck
        let st2 ← st.get epoch
        st := st2
        let why := st.missing epoch
        if why != "" then
          got := "error: " ++ why
        else
          let pc := st.comms[epoch]!
          let pk := field l "prev"
          let prev : Option Prev := if isNull l pk then none else
            some ⟨hexAt l (fieldIn l pk "digest"), (numAt l (fieldIn l pk "seq")).toUInt64,
              (numAt l (fieldIn l pk "epoch")).toUInt64, isTrue l (fieldIn l pk "eoe")⟩
          let si := SigInfo.parse bytes r.idx.sig
          let decodes := (Bls.signatureOfBytes (bytes.extract si.signature (si.signature + 48))).isSome
          let v := verifyIndexed pc.committee bytes r.idx prev ⟨decodes, true⟩
          if beforePairing v then
            got := v.name
          else
            let key := memoKey epoch bytes r.idx
            let mut valid := true
            let mut hit := false
            for i in [0:memoK.size] do
              if !hit && memoK[i]! == key then
                valid := memoV[i]!
                hit := true
            if !hit then
              valid := (blsCheck pc bytes r.idx).valid
              pairings := pairings + 1
              memoK := memoK.push key
              memoV := memoV.push valid
            got := if valid then v.name else "bad_signature"
      items := items + 1
      if got != want then
        differ := differ + 1
        IO.println s!"DIFF checkpoint-verify {fileEpoch} {seq}/{name}: want {want} got {got}"
  return ⟨items, differ, pairings, st⟩

end Conf.Verify
