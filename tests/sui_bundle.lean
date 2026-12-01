import Sui.Bundle
import Encoding.Hex

/-! The epoch bundle (`data/epochs/mainnet.epochs`) and the committee walk.

The full walk from genesis (1,325 certificates) is `lake build epochs && .lake/build/bin/epochs
walk data/epochs/mainnet.epochs`, and `leansui` does it at startup; under the official
interpreter a pairing takes seconds, so this test walks pieces of it:

* the file's layout, and where its entries sit (each epoch's last checkpoint, as
  `data/epochs.tsv` lists them);
* genesis: anchored by its digest, epoch 0's committee read from the system state object, which
  must equal `verify/committees.jsonl`'s; then the first entry, which must give epoch 1's;
* entries agree with the fixture checkpoints 9769 and 342451160 (same summary digest; the
  certificates may differ between sources, SUI-SPEC §11.1);
* a trusted start at the end of epoch 1300, then three steps to epoch 1304's committee;
* refusals: a damaged signature, a changed stake, a wrong trusted digest, a checkpoint that does
  not end an epoch, a wrong anchor, a cut file, a key table out of order;
* the walk in parts (`walkShare`, what `leansui` runs in parallel at startup): each part checks
  every other entry under the committee the entry before names; a damaged entry fails the part
  that holds it, and only that part. -/

open Sui

-- ------------------------------------------------------------------ the fixture committees

def findKey (l : ByteArray) (key : String) : Nat := Id.run do
  let pat := ("\"" ++ key ++ "\":").toUTF8
  let mut i := 0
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

def lines (b : ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut s := 0
  for i in [0:b.size] do
    if b[i]! == 10 then
      out := out.push (b.extract s i)
      s := i + 1
  return out

/-- Keys (hex strings) and stakes of the line for `epoch` in `verify/committees.jsonl`. -/
def listed (raw : ByteArray) (epoch : Nat) : Committee := Id.run do
  for l in lines raw do
    if numAt l (findKey l "epoch") != epoch then
      continue
    let mut keys : Array ByteArray := #[]
    let mut i := findKey l "keys" + 1
    while i < l.size && l[i]! != 93 do
      if l[i]! == 34 then
        keys := keys.push (Hex.decode (String.fromUTF8! (l.extract (i + 1) (i + 193))))
        i := i + 194
      else
        i := i + 1
    let mut stakes : Array UInt64 := #[]
    i := findKey l "stakes" + 1
    while i < l.size && l[i]! != 93 do
      if l[i]! >= 48 && l[i]! <= 57 then
        stakes := stakes.push (numAt l i).toUInt64
        while l[i]! >= 48 && l[i]! <= 57 do
          i := i + 1
      else
        i := i + 1
    return (Committee.new epoch.toUInt64 keys stakes).committee
  return ⟨0, #[], #[]⟩

def sameCommittee (a c : Committee) : Bool := Id.run do
  if a.epoch != c.epoch || a.keys.size != c.keys.size || a.keys.size == 0 then
    return false
  for i in [0:a.keys.size] do
    if a.keys[i]! != c.keys[i]! || a.stakes[i]! != c.stakes[i]! then
      return false
  return true

def describe (w : Walk) : String :=
  if w.err != "" then s!"refused: {w.err}"
  else s!"committee {w.epoch} ({w.committee.committee.keys.size} members), next entry {w.next}, last checkpoint {w.last.sequenceNumber}"

/-- Offset of entry `i`'s signature info (its bytes, after the length). -/
def sigAt (bd : Bundle) (i : Nat) : Nat := Id.run do
  let d := bd.data
  let mut o := bd.entries[i]!
  o := o + 4 + Bcs.u32At d o
  o := o + 2 + 6 * Bcs.u16At d o
  o := o + 4 + Bcs.u32At d o
  return o + 4

/-- Offset of entry `i`'s first committee member (u16 key index, u32 stake). -/
def membersAt (bd : Bundle) (i : Nat) : Nat :=
  let o := bd.entries[i]!
  o + 4 + Bcs.u32At bd.data o + 2

def put32 (b : ByteArray) (o : Nat) (v : Nat) : ByteArray := Id.run do
  let mut out := b
  for k in [0:4] do
    out := out.set! (o + k) ((v >>> (8 * k)) % 256).toUInt8
  return out

def main : IO Unit := do
  let raw ← IO.FS.readBinFile "data/epochs/mainnet.epochs"
  let committees ← IO.FS.readBinFile "tests/fixtures/verify/committees.jsonl"
  let bd := Bundle.parse raw
  IO.println s!"bundle: {raw.size} bytes, {if bd.err == "" then "well formed" else bd.err}, genesis {bd.genesis.len} bytes, {bd.keyCount} keys, {bd.entries.size} epochs"
  IO.println s!"entry 0 ends epoch {bd.entryEpoch 0} at {bd.entrySeq 0}; entry 1303 ends {bd.entryEpoch 1303} at {bd.entrySeq 1303}; last ends {bd.entryEpoch (bd.entries.size - 1)} at {bd.entrySeq (bd.entries.size - 1)}"
  IO.println s!"epoch of 9769: {bd.epochOf 9769}, of 9770: {bd.epochOf 9770}, of 342451160: {bd.epochOf 342451160}, of 342451161: {bd.epochOf 342451161}, of 999999999: {bd.epochOf 999999999}"
  IO.println s!"entry at 342451160: {bd.entryAt 342451160}; at 342451159: {bd.entryAt 342451159} (none = {bd.entries.size})"

  -- the entries are the fixtures' checkpoints
  let fixtureSeqs : Array UInt64 := #[9769, 342451160]
  let fixtureEntries : Array Nat := #[0, 1303]
  for k in [0:2] do
    let seq := fixtureSeqs[k]!
    let i := fixtureEntries[k]!
    let blob ← IO.FS.readBinFile s!"tests/fixtures/chk/{seq}.chk"
    let ix := (index blob).idx
    match bd.certified i with
    | none => IO.println s!"entry {i}: does not decode"
    | some c =>
      let same := c.digest == summaryDigest blob ix.summary
      let sameCert := c.sig.bytes c.bytes == ix.sig.bytes blob
      IO.println s!"entry {i} and {seq}.chk: summary digest {if same then "equal" else "DIFFERENT"}, certificate bytes {if sameCert then "equal" else "differ"}"

  -- genesis, then the first entry
  let t0 ← IO.monoMsNow
  let g := Walk.genesis bd mainnetGenesisDigest
  IO.println s!"genesis: {describe g}"
  IO.println s!"  committee 0 equals committees.jsonl: {sameCommittee g.committee.committee (listed committees 0)}"
  let g1 := Walk.step bd g
  IO.println s!"after entry 0: {describe g1}"
  IO.println s!"  committee 1 equals committees.jsonl: {sameCommittee g1.committee.committee (listed committees 1)}"
  IO.println s!"  pairings {g1.pairings}"
  let t1 ← IO.monoMsNow
  IO.eprintln s!"genesis and entry 0: {t1 - t0} ms, {g1.cache.decoded} keys decoded"

  -- a trusted start at the end of epoch 1300, then three steps
  let d1300 := Hex.decode "c8c6210e8f8b1921122047f9a280bd0a0bd48eaa6f1cab2118e062f017285aac"
  let w0 := Walk.trusted bd 341374210 d1300
  IO.println s!"trusted 341374210: {describe w0}"
  let mut w := w0
  for _ in [0:3] do
    w := Walk.step bd w
    IO.println s!"  step: {describe w}"
  IO.println s!"  committee 1304 equals committees.jsonl: {sameCommittee w.committee.committee (listed committees 1304)}"
  IO.println s!"  last digest {Hex.encode w.last.digest}"
  let t2 ← IO.monoMsNow
  IO.eprintln s!"trusted start and three steps: {t2 - t1} ms, {w.cache.decoded} keys decoded"

  -- refusals
  let wrong := Walk.trusted bd 341374210 (Hex.decode "c8c6210e8f8b1921122047f9a280bd0a0bd48eaa6f1cab2118e062f017285aad")
  IO.println s!"trusted with a wrong digest: {describe wrong}"
  let notEnd := Walk.trusted bd 341374211 d1300
  IO.println s!"trusted at a checkpoint that ends no epoch: {describe notEnd}"
  -- a signature bit flipped in entry 1301 (walked from the trusted state, keys already decoded)
  let s1301 := sigAt bd 1301 + 8 + 20
  let flipped := Bundle.parse (raw.set! s1301 (raw[s1301]! ^^^ 4))
  IO.println s!"entry 1301 with a signature bit flipped: {describe (Walk.step flipped w0)}"
  -- a stake moved from one member of entry 1301's committee to another: the summary changes
  let m := membersAt bd 1301
  let stake0 := Bcs.u32At raw (m + 2)
  let stake1 := Bcs.u32At raw (m + 8)
  let moved := put32 (put32 raw (m + 2) (stake0 + 1)) (m + 8) (stake1 - 1)
  let mb := Bundle.parse moved
  IO.println s!"entry 1301 with one vote moved ({stake0}, {stake1} -> {stake0 + 1}, {stake1 - 1}): {describe (Walk.step mb w0)}"
  let badAnchor := Walk.genesis bd (Hex.decode "35834a8ac17ca48fb14ac8f99c17c98747e95dd07294ae41a46b382246a4499c")
  IO.println s!"genesis with another anchor: {describe badAnchor}"
  IO.println s!"cut by one byte: {(Bundle.parse (raw.extract 0 (raw.size - 1))).err}"
  IO.println s!"one byte more: {(Bundle.parse (raw.push 0)).err}"
  let k0 := bd.keysAt
  let twice := raw.copySlice k0 raw (k0 + 96) 96
  IO.println s!"first key twice: {(Bundle.parse twice).err}"
  IO.println s!"not a bundle: {(Bundle.parse (raw.extract 8 raw.size)).err}"

  -- the walk in parts
  IO.println "-- the walk in parts"
  for p in [0:2] do
    let r := walkShare bd mainnetGenesisDigest 1301 1304 p 2
    IO.println s!"entries 1301 to 1303, part {p} of 2: {if r.err == "" then "passed" else r.err}, {r.checked} certificates, {r.pairings} pairings"
  let f1 := walkShare flipped mainnetGenesisDigest 1301 1304 1 2
  IO.println s!"the same, entry 1301's signature flipped, part 1 (holds 1301): {if f1.err == "" then "passed" else f1.err}"
  let f0 := walkShare flipped mainnetGenesisDigest 1301 1304 0 2
  IO.println s!"the same, part 0 (holds 1302 only): {if f0.err == "" then "passed" else f0.err}"
  let m1 := walkShare mb mainnetGenesisDigest 1301 1304 1 2
  IO.println s!"one vote moved in entry 1301, part 1: {if m1.err == "" then "passed" else m1.err}"
  for p in [0:2] do
    let r := walkShare bd mainnetGenesisDigest 0 2 p 2
    IO.println s!"genesis and entries 0 to 1, part {p} of 2: {if r.err == "" then "passed" else r.err}, {r.checked} certificates, {r.pairings} pairings"
  let back := WalkShare.decode m1.encode
  IO.println s!"report encoded and decoded: {back.err == m1.err && back.checked == m1.checked && back.pairings == m1.pairings && back.decoded == m1.decoded}"
  match bd.nextCommittee (bd.entries.size - 1) with
  | none => IO.println "last entry: no committee"
  | some (com, prev) => IO.println s!"the last entry names committee {com.epoch} ({com.keys.size} members); it ends epoch {prev.epoch} at {prev.sequenceNumber}"
  let t3 ← IO.monoMsNow
  IO.eprintln s!"parts: {t3 - t2} ms"
