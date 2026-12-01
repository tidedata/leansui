import Sui.VerifyBls
import Encoding.Hex

/-! Checkpoint verification against the verdicts of Mysten's code.

`tests/fixtures/verify/cases.jsonl` holds 339 cases from zui's checkpoint-verify vectors: each
fixture checkpoint as it is, and mutated (bits flipped in the summary, the certificate, the
signature, the signer bitmap, the contents, a transaction, effects, events, objects; signer sets
replaced; the last transaction dropped), verified under the right or a wrong committee, with or
without a previous checkpoint, with the verdict sui-types gives. Cases named `obj-*` check the
output objects against the effects (apply mode) instead of the certificate.

Committees: epoch 0's is read from the genesis checkpoint, epoch 1's from checkpoint 9769's
end-of-epoch data and epoch 1304's from 342451160's, and each must equal the one in
`verify/committees.jsonl`; epoch 1303's comes from that file (its end-of-epoch checkpoint is not
a fixture). Cases that ask for a committee of an epoch with no fixture (2, 1302) only test the
epoch check, which comes before the keys are used: they get 1303's members under that epoch.

The BLS pairing is real (`Crypto.Bls12381`), done once per distinct (message, signature,
signers) and remembered. -/

open Sui

-- ------------------------------------------------------------------ a little JSON

/-- The position just after `"key":` at or after `from`, or 0. -/
def findKey (l : ByteArray) (key : String) (from_ : Nat) : Nat := Id.run do
  let pat := ("\"" ++ key ++ "\":").toUTF8
  let mut i := from_
  while i + pat.size <= l.size do
    if Fast.sameAt l i pat 0 pat.size then
      return i + pat.size
    i := i + 1
  return 0

def numAt (l : ByteArray) (p : Nat) : Nat := Id.run do
  let mut v := 0
  let mut i := p
  while i < l.size && l[i]! >= 48 && l[i]! <= 57 do
    v := v * 10 + (l[i]! - 48).toNat
    i := i + 1
  return v

/-- The string whose opening quote is at `p`. -/
def strAt (l : ByteArray) (p : Nat) : String := Id.run do
  let mut i := p + 1
  while i < l.size && l[i]! != 34 do
    i := i + 1
  return String.fromUTF8! (l.extract (p + 1) i)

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

/-- The numbers of a JSON array (of numbers, or of arrays of numbers) starting at `p` (`[`). -/
def numsAt (l : ByteArray) (p : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut i := p + 1
  let mut depth := 1
  while i < l.size && depth > 0 do
    if l[i]! == 91 then
      depth := depth + 1
      i := i + 1
    else if l[i]! == 93 then
      depth := depth - 1
      i := i + 1
    else if l[i]! >= 48 && l[i]! <= 57 then
      out := out.push (numAt l i)
      while i < l.size && l[i]! >= 48 && l[i]! <= 57 do
        i := i + 1
    else
      i := i + 1
  return out

/-- The strings of a JSON array of strings starting at `p` (`[`). -/
def strsAt (l : ByteArray) (p : Nat) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut i := p + 1
  while i < l.size && l[i]! != 93 do
    if l[i]! == 34 then
      let s := strAt l i
      out := out.push s
      i := i + s.length + 2
    else
      i := i + 1
  return out

-- ------------------------------------------------------------------ committees

structure Listed where
  epoch : Nat
  committee : Committee

def readCommittees : IO (Array Listed) := do
  let raw ← IO.FS.readBinFile "tests/fixtures/verify/committees.jsonl"
  let mut out : Array Listed := #[]
  for l in lines raw do
    let epoch := numAt l (findKey l "epoch" 0)
    let keys := strsAt l (findKey l "keys" 0)
    let stakes := numsAt l (findKey l "stakes" 0)
    let mut kb : Array ByteArray := #[]
    let mut sb : Array UInt64 := #[]
    for k in keys do
      kb := kb.push (Hex.decode k)
    for s in stakes do
      sb := sb.push s.toUInt64
    out := out.push ⟨epoch, (Committee.new epoch.toUInt64 kb sb).committee⟩
  return out

def sameCommittee (a c : Committee) : Bool := Id.run do
  if a.epoch != c.epoch || a.keys.size != c.keys.size then
    return false
  for i in [0:a.keys.size] do
    if a.keys[i]! != c.keys[i]! || a.stakes[i]! != c.stakes[i]! then
      return false
  return true

def findListed (cs : Array Listed) (e : Nat) : Option Committee := Id.run do
  for c in cs do
    if c.epoch == e then
      return some c.committee
  return none

-- ------------------------------------------------------------------ cases

/-- The truth tool's mutation: xors, then a splice, then dropping the last transaction. -/
def mutate (b : ByteArray) (ix : Index) (l : ByteArray) (m : Nat) : ByteArray := Id.run do
  let mut out := b
  let x := findKey l "xor" m
  if x != 0 then
    let nums := numsAt l x
    let mut i := 0
    while i + 1 < nums.size do
      out := out.set! nums[i]! (out[nums[i]!]! ^^^ nums[i + 1]!.toUInt8)
      i := i + 2
  let s := findKey l "splice" m
  if s != 0 then
    let off := numAt l (s + 1)
    let mut p := s + 1
    while l[p]! != 44 do
      p := p + 1
    let del := numAt l (p + 1)
    while l[p]! != 34 do
      p := p + 1
    let ins := Hex.decode (strAt l p)
    out := (out.extract 0 off ++ ins) ++ out.extract (off + del) out.size
  if findKey l "drop_last_tx" m != 0 then
    let n := ix.txs.size
    let countAt := ix.contents.stop
    let last := ix.txs[n - 1]!.transaction.off
    out := (Bcs.putUleb (out.extract 0 countAt) (n - 1) ++ out.extract (countAt + Bcs.ulebLen n) last)
  return out

/-- Remembered BLS outcomes: (signature ++ message ++ signers) and the result. -/
structure Memo where
  keys : Array ByteArray
  results : Array BlsCheck

def memoKey (b : ByteArray) (ix : Index) : ByteArray := Id.run do
  let si := SigInfo.parse b ix.sig
  let mut k := b.extract si.signature (si.signature + 48) ++ checkpointSignedMessage b ix.summary si.epoch
  for s in Bitmap.members b si.bitmap.off do
    k := Fast.push32 k s.toUInt64
  return k

def main : IO Unit := do
  let listed ← readCommittees
  -- committees derived from the fixtures must equal the listed ones
  let g ← IO.FS.readBinFile "tests/fixtures/chk/0.chk"
  let gi := (index g).idx
  let fromGenesis := Committee.ofGenesis g gi
  let e9769 ← IO.FS.readBinFile "tests/fixtures/chk/9769.chk"
  let from9769 := Committee.ofSummary e9769 (Summary.parse e9769 (index e9769).idx.summary)
  let e1303 ← IO.FS.readBinFile "tests/fixtures/chk/342451160.chk"
  let from1303 := Committee.ofSummary e1303 (Summary.parse e1303 (index e1303).idx.summary)
  let derived : Array Committee := #[fromGenesis.committee, from9769.committee, from1303.committee]
  let sources : Array String := #["the genesis checkpoint", "checkpoint 9769", "checkpoint 342451160"]
  let mut committees : Array Committee := #[]
  for i in [0:derived.size] do
    let d := derived[i]!
    let same := match findListed listed d.epoch.toNat with
      | some c => sameCommittee c d
      | none => false
    IO.println s!"epoch {d.epoch} committee from {sources[i]!}: {d.keys.size} members, {if same then "equal to committees.jsonl" else "DIFFERS from committees.jsonl"}"
    committees := committees.push d
  match findListed listed 1303 with
  | some c => committees := committees.push c
  | none => IO.println "no committee for epoch 1303"
  -- decode every key once per epoch
  let t0 ← IO.monoMsNow
  let mut prepared : Array PreparedCommittee := #[]
  for c in committees do
    match prepare c with
    | some p => prepared := prepared.push p
    | none => IO.println s!"epoch {c.epoch}: a key does not decode"
  let t1 ← IO.monoMsNow
  IO.eprintln s!"keys decoded in {t1 - t0} ms"

  let raw ← IO.FS.readBinFile "tests/fixtures/verify/cases.jsonl"
  let mut memo : Memo := ⟨#[], #[]⟩
  let mut curSeq := 0
  let mut blob := ByteArray.empty
  let mut blobIx : Index := (index ByteArray.empty).idx
  let mut pass := 0
  let mut total := 0
  let mut pairings := 0
  let mut tally : Array String := #[]
  let mut tallyN : Array Nat := #[]
  for l in lines raw do
    let seq := numAt l (findKey l "seq" 0)
    let name := strAt l (findKey l "case" 0)
    let want0 := strAt l (findKey l "verdict" 0)
    let w := findKey l "what" 0
    let want := if w == 0 then want0 else want0 ++ "/" ++ strAt l w ++ "/" ++ toString (numAt l (findKey l "index" 0))
    if blob.size == 0 || seq != curSeq then
      let nb ← IO.FS.readBinFile s!"tests/fixtures/chk/{seq}.chk"
      blob := nb
      blobIx := (index blob).idx
      curSeq := seq
    let bytes := mutate blob blobIx l (findKey l "mut" 0)
    let r := index bytes
    let mut got := ""
    if r.err != 0 then
      got := "decode"
    else if name.length >= 4 && (String.fromUTF8! (name.toUTF8.extract 0 4)) == "obj-" then
      got := (verifyOutputObjects bytes r.idx).name
    else
      let sm := Summary.parse blob blobIx.summary
      let ck := findKey l "committee" 0
      let epoch := if ck != 0 then numAt l ck else sm.epoch.toNat
      let mut pc : PreparedCommittee := prepared[prepared.size - 1]!
      let mut found := false
      for p in prepared do
        if p.committee.epoch.toNat == epoch then
          pc := p
          found := true
      if !found then
        -- an epoch with no fixture: only the epoch check can be reached
        pc := { pc with committee := { pc.committee with epoch := epoch.toUInt64 } }
      let pk := findKey l "prev" 0
      let prev : Option Prev := if pk == 0 then none else
        some ⟨Hex.decode (strAt l (findKey l "digest" pk)), (numAt l (findKey l "seq" pk)).toUInt64,
          (numAt l (findKey l "epoch" pk)).toUInt64,
          findKey l "eoe" pk != 0 && l[findKey l "eoe" pk]! == 116⟩
      let si := SigInfo.parse bytes r.idx.sig
      let decodes := (Bls.signatureOfBytes (bytes.extract si.signature (si.signature + 48))).isSome
      let v := verifyIndexed pc.committee bytes r.idx prev ⟨decodes, true⟩
      if beforePairing v then
        got := v.name
      else
        let key := memoKey bytes r.idx
        let mut bls : BlsCheck := ⟨true, true⟩
        let mut hit := false
        for i in [0:memo.keys.size] do
          if !hit && memo.keys[i]! == key then
            bls := memo.results[i]!
            hit := true
        if !hit then
          bls := blsCheck pc bytes r.idx
          pairings := pairings + 1
          memo := ⟨memo.keys.push key, memo.results.push bls⟩
        got := if bls.valid then v.name else "bad_signature"
    total := total + 1
    if got == want then
      pass := pass + 1
      let mut k := 0
      let mut seen := false
      for i in [0:tally.size] do
        if tally[i]! == want0 then
          k := i
          seen := true
      if seen then
        tallyN := tallyN.set! k (tallyN[k]! + 1)
      else
        tally := tally.push want0
        tallyN := tallyN.push 1
    else
      IO.println s!"{seq}/{name}: want {want}, got {got}"
  for i in [0:tally.size] do
    IO.println s!"  {tally[i]!}: {tallyN[i]!}"
  IO.println s!"{pass} of {total} verdicts equal Mysten's"
  let t2 ← IO.monoMsNow
  IO.eprintln s!"cases in {t2 - t1} ms, {pairings} pairings"

  -- following the chain: each checkpoint verified against its predecessor, the committee handed
  -- over from the end-of-epoch data at the epoch change
  for run in #[#[9769, 9770], #[342451157, 342451158, 342451159, 342451160, 342451161]] do
    let mut prev : Option Prev := none
    let mut cur : Option PreparedCommittee := none
    for p in prepared do
      if run[0]! == 9769 && p.committee.epoch == 0 then
        cur := some p
      if run[0]! != 9769 && p.committee.epoch == 1303 then
        cur := some p
    let mut text := ""
    for seq in run do
      let b ← IO.FS.readBinFile s!"tests/fixtures/chk/{seq}.chk"
      let r := index b
      match cur with
      | none => text := text ++ s!" {seq}: no committee"
      | some pc =>
        let si := SigInfo.parse b r.idx.sig
        let decodes := (Bls.signatureOfBytes (b.extract si.signature (si.signature + 48))).isSome
        let v0 := verifyIndexed pc.committee b r.idx prev ⟨decodes, true⟩
        let mut v := v0
        if !beforePairing v0 then
          let key := memoKey b r.idx
          let mut bls : BlsCheck := ⟨true, true⟩
          let mut hit := false
          for i in [0:memo.keys.size] do
            if !hit && memo.keys[i]! == key then
              bls := memo.results[i]!
              hit := true
          if !hit then
            bls := blsCheck pc b r.idx
          if !bls.valid then
            v := .badSignature
        if v.isOk then
          v := verifyOutputObjects b r.idx
        text := text ++ s!" {seq} (epoch {pc.committee.epoch}) {v.name};"
        let sm := Summary.parse b r.idx.summary
        if sm.endOfEpoch then
          let next := (Committee.ofSummary b sm).committee
          for p in prepared do
            if sameCommittee p.committee next then
              cur := some p
      prev := some (Prev.ofIndex b r.idx)
    IO.println s!"chain:{text}"
