import Sui.VerifyBls
import Encoding.Hex

/-!
# The epoch bundle: committees from genesis, checked on startup

A follower needs the committee of the epoch it starts in, and a committee comes only from the
last checkpoint of the epoch before (its `end_of_epoch_data.next_epoch_committee`), certified
by the committee before that, and so on back to genesis. The public bucket keeps 30 days, so the
old end-of-epoch checkpoints are not there. The bundle ships them (SUI-SPEC §9.3, option C):

* the genesis checkpoint (`0.chk`), accepted only if its summary digest is the hard-coded anchor
  `35834a8a…a4499b`; its contents, transaction, effects and output objects are then checked
  against the summary, which pins the system state object and so epoch 0's committee;
* for every finished epoch `e`, in order, the certified summary of its last checkpoint: the
  `CheckpointSummary` (which carries committee `e + 1`) and the `AuthorityQuorumSignInfo`.

Nothing in the file is trusted. `Walk` checks each certificate under the committee the previous
entry produced, exactly as a checkpoint's certificate is checked (epochs, signer bitmap, quorum,
BLS), so a wrong byte anywhere stops the walk. Committees repeat from one epoch to the next, so the
file stores each 96-byte key once, in a table sorted by bytes, and an entry names its members by
table index; the summary's bytes are rebuilt exactly before they are hashed or verified. The same
table lets the walk decode each key (a G2 decompression) once instead of once per epoch.

## Format (integers little-endian)

```
"SUIEPOCH"  u32 version (1)
u32 genesis length, genesis blob (0x01 ++ BCS(CheckpointData)); may be empty
u32 key count, keys (96 bytes each, strictly ascending)
u32 entry count; entry i is the end-of-epoch checkpoint of epoch i:
  u32 n, the summary's first n bytes (through the committee's ULEB length)
  u16 members, each u16 key index and u32 stake   (rebuilt as 0x60 ++ key ++ u64 stake)
  u32 n, the rest of the summary
  u32 n, the AuthorityQuorumSignInfo
```
-/

namespace Sui
open Bcs

/-- Blake2b-256 of mainnet's genesis `CheckpointSummary` (SUI-SPEC §1); its first four bytes are
the chain identifier `35834a8a`. -/
def mainnetGenesisDigest : ByteArray :=
  Hex.decode "35834a8ac17ca48fb14ac8f99c17c98747e95dd07294ae41a46b382246a4499b"

/-- A certified checkpoint summary on its own: `summary` and `sig` are spans of `bytes`. -/
structure Certified where
  bytes : ByteArray
  summary : Span
  sig : Span
  deriving Inhabited

/-- Validates `summary ++ AuthorityQuorumSignInfo` with Rust's rules and nothing after it. -/
def Certified.ofBytes (b : ByteArray) : Option Certified :=
  let c0 := enter (start 0)
  let c1 := checkpointSummary b c0
  let c2 := leave (quorumSignInfo b c1)
  if c2.err != 0 || c2.pos != b.size then none
  else some ⟨b, ⟨0, c1.pos⟩, ⟨c1.pos, c2.pos - c1.pos⟩⟩

/-- The certificate of a (validated) summary at `summary` with its signature info at `sig`, in
`b`, under a prepared committee: epochs, signers, quorum, then the pairing. -/
def checkCertificate (p : PreparedCommittee) (b : ByteArray) (summary sig : Span) : Verdict :=
  let s := Summary.parse b summary
  if !s.ok then .decode
  else
    let si := SigInfo.parse b sig
    let sigBytes := b.extract si.signature (si.signature + 48)
    match Bls.signatureOfBytes sigBytes with
    | none => .decode
    | some _ =>
      let v := certify p.committee b s si ⟨true, true⟩
      if !v.isOk then v
      else
        let signers := Bitmap.members b si.bitmap.off
        match p.bls.verifyCertificate signers (checkpointSignedMessage b summary si.epoch) sigBytes with
        | .ok => .ok
        | _ => .badSignature

def Certified.check (p : PreparedCommittee) (c : Certified) : Verdict :=
  checkCertificate p c.bytes c.summary c.sig

def Certified.digest (c : Certified) : ByteArray := summaryDigest c.bytes c.summary

-- ------------------------------------------------------------------ the file

structure Bundle where
  data : ByteArray
  /-- Empty when the file is well formed. -/
  err : String
  genesis : Span
  keysAt : Nat
  keyCount : Nat
  /-- Where each entry starts. -/
  entries : Array Nat
  deriving Inhabited

def bundleMagic : ByteArray := "SUIEPOCH".toUTF8

def badBundle (data : ByteArray) (why : String) : Bundle := ⟨data, why, ⟨0, 0⟩, 0, 0, #[]⟩

/-- `a[ao, ao + n)` is less than `c[co, co + n)`, bytewise. -/
def lessAt (a : ByteArray) (ao : Nat) (c : ByteArray) (co n : Nat) : Bool := Id.run do
  for i in [0:n] do
    let x := a[ao + i]!
    let y := c[co + i]!
    if x < y then
      return true
    if x > y then
      return false
  return false

/-- Checks the layout of a bundle file and finds its parts. Every length and key index is
checked, so reading an entry later cannot go out of bounds. -/
def Bundle.parse (d : ByteArray) : Bundle := Id.run do
  if d.size < 16 || !Fast.sameAt d 0 bundleMagic 0 8 then
    return badBundle d "not an epoch bundle"
  if u32At d 8 != 1 then
    return badBundle d s!"bundle version {u32At d 8}, expected 1"
  let gl := u32At d 12
  let mut o := 16
  if d.size - o < gl + 8 then
    return badBundle d "cut short in the genesis checkpoint"
  let genesis : Span := ⟨o, gl⟩
  o := o + gl
  let kc := u32At d o
  o := o + 4
  if (d.size - o) / 96 < kc then
    return badBundle d "cut short in the key table"
  let keysAt := o
  for i in [1:kc] do
    if !lessAt d (keysAt + 96 * (i - 1)) d (keysAt + 96 * i) 96 then
      return badBundle d s!"key table not strictly ascending at {i}"
  o := o + 96 * kc
  if d.size - o < 4 then
    return badBundle d "cut short before the entries"
  let n := u32At d o
  o := o + 4
  -- each entry is at least 30 bytes (4 + 16 + 2 + 4 + 4); reject absurd counts before allocating
  if (d.size - o) / 30 < n then
    return badBundle d "cut short in the entries"
  let mut entries : Array Nat := Array.emptyWithCapacity n
  let mut prevSeq : UInt64 := 0
  for i in [0:n] do
    entries := entries.push o
    if d.size - o < 4 then
      return badBundle d s!"entry {i} cut short"
    let pl := u32At d o
    if pl < 16 || d.size - o - 4 < pl + 2 then
      return badBundle d s!"entry {i}: bad summary head"
    let ep := u64At d (o + 4)
    let sq := u64At d (o + 12)
    if ep != i.toUInt64 then
      return badBundle d s!"entry {i} claims epoch {ep}, expected {i}"
    if i > 0 && sq <= prevSeq then
      return badBundle d s!"entry {i}: checkpoint {sq} is not after {prevSeq}"
    prevSeq := sq
    o := o + 4 + pl
    let m := u16At d o
    o := o + 2
    if (d.size - o) / 6 < m then
      return badBundle d s!"entry {i}: committee cut short"
    for k in [0:m] do
      if u16At d (o + 6 * k) >= kc then
        return badBundle d s!"entry {i}: key index out of the table"
    o := o + 6 * m
    for _ in [0:2] do
      if d.size - o < 4 then
        return badBundle d s!"entry {i} cut short"
      let l := u32At d o
      if d.size - o - 4 < l then
        return badBundle d s!"entry {i} cut short"
      o := o + 4 + l
  if o != d.size then
    return badBundle d "bytes after the last entry"
  return ⟨d, "", genesis, keysAt, kc, entries⟩

/-- The sequence number of entry `i`'s checkpoint (the summary's second field). -/
def Bundle.entrySeq (bd : Bundle) (i : Nat) : UInt64 := u64At bd.data (bd.entries[i]! + 4 + 8)

/-- The epoch entry `i` claims to end (it must equal `i`; the walk checks). -/
def Bundle.entryEpoch (bd : Bundle) (i : Nat) : UInt64 := u64At bd.data (bd.entries[i]! + 4)

/-- Entry `i`'s certified summary, with the committee's keys put back in place; `none` if the
bytes are not a valid certified summary. -/
def Bundle.certified (bd : Bundle) (i : Nat) : Option Certified := Id.run do
  let d := bd.data
  let mut o := bd.entries[i]!
  let pl := u32At d o
  o := o + 4
  let mut out := ByteArray.emptyWithCapacity (pl + 16384)
  out := d.copySlice o out 0 pl
  o := o + pl
  let m := u16At d o
  o := o + 2
  for _ in [0:m] do
    out := out.push 96
    out := d.copySlice (bd.keysAt + 96 * u16At d o) out out.size 96
    out := Fast.push64 out (u32At d (o + 2)).toUInt64
    o := o + 6
  for _ in [0:2] do
    let l := u32At d o
    out := d.copySlice (o + 4) out out.size l
    o := o + 4 + l
  return Certified.ofBytes out

/-- The index of `key` in the key table, or the table size. -/
def Bundle.findKey (bd : Bundle) (key : ByteArray) : Nat := Id.run do
  if key.size != 96 then
    return bd.keyCount
  let mut lo := 0
  let mut hi := bd.keyCount
  while lo < hi do
    let mid := (lo + hi) / 2
    let at_ := bd.keysAt + 96 * mid
    if lessAt bd.data at_ key 0 96 then
      lo := mid + 1
    else
      hi := mid
  if lo < bd.keyCount && Fast.sameAt bd.data (bd.keysAt + 96 * lo) key 0 96 then
    return lo
  return bd.keyCount

/-- The first entry whose checkpoint is at or after `seq`, or the entry count: the epoch that
checkpoint `seq` belongs to (when it is below the last entry's). -/
def Bundle.epochOf (bd : Bundle) (seq : UInt64) : Nat := Id.run do
  let mut lo := 0
  let mut hi := bd.entries.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if bd.entrySeq mid < seq then
      lo := mid + 1
    else
      hi := mid
  return lo

/-- The entry whose checkpoint is `seq`, or the entry count. -/
def Bundle.entryAt (bd : Bundle) (seq : UInt64) : Nat :=
  let i := bd.epochOf seq
  if i < bd.entries.size && bd.entrySeq i == seq then i else bd.entries.size

-- ------------------------------------------------------------------ decoded keys

/-- Keys of the table decoded so far: `state[i]` is 0 (not yet), 1 (in `points[i]`) or 2 (not a
curve point). -/
structure KeyCache where
  points : Array Bls.G2A
  state : ByteArray
  /-- How many decompressions were done (for the log). -/
  decoded : Nat
  deriving Inhabited

def KeyCache.create (n : Nat) : KeyCache :=
  ⟨Array.replicate n Bls.G2A.infinity, Fast.zeroed n n, 0⟩

/-- `PreparedCommittee` for `c`, decoding each key at most once per bundle. -/
def prepareCached (bd : Bundle) (cache0 : KeyCache) (c : Committee) : Option PreparedCommittee × KeyCache := Id.run do
  let mut cache := cache0
  let mut keys : Array Bls.G2A := Array.emptyWithCapacity c.keys.size
  let mut total := Bls.G2.infinity
  for kb in c.keys do
    let i := bd.findKey kb
    let mut pt := Bls.G2A.infinity
    if i < bd.keyCount then
      let st := cache.state[i]!
      if st == 2 then
        return (none, cache)
      if st == 1 then
        pt := cache.points[i]!
      else
        match Bls.publicKeyOfBytes kb with
        | none =>
          cache := { cache with state := cache.state.set! i 2 }
          return (none, cache)
        | some k =>
          pt := k
          cache := { cache with points := cache.points.set! i k, state := cache.state.set! i 1,
                                decoded := cache.decoded + 1 }
    else
      match Bls.publicKeyOfBytes kb with
      | none => return (none, cache)
      | some k =>
        pt := k
        cache := { cache with decoded := cache.decoded + 1 }
    keys := keys.push pt
    total := Bls.G2.addAffine total pt
  return (some ⟨c, ⟨keys, total⟩⟩, cache)

-- ------------------------------------------------------------------ genesis

/-- Epoch 0's committee from the genesis checkpoint, accepted only if the checkpoint's summary
digest is `anchor` and everything below the summary agrees with it: contents, the transaction,
its effects and its output objects (so the system state object is the one the anchor pins).
Returns the reason for refusing it, or "" and the committee. -/
def genesisCommittee (blob anchor : ByteArray) : String × Committee := Id.run do
  let none_ : Committee := ⟨0, #[], #[]⟩
  let r := index blob
  if r.err != 0 then
    return (s!"genesis checkpoint does not decode ({errName r.err} at {r.at_})", none_)
  let ix := r.idx
  let s := Summary.parse blob ix.summary
  if !s.ok then
    return ("genesis summary does not decode", none_)
  if summaryDigest blob ix.summary != anchor then
    return ("genesis checkpoint is not the anchored one (summary digest differs)", none_)
  if s.epoch != 0 || s.sequenceNumber != 0 || s.hasPrevious then
    return ("genesis summary is not checkpoint 0 of epoch 0", none_)
  if !digestAt blob s.contentDigest (contentsDigest blob ix.contents) then
    return ("genesis contents do not match the summary", none_)
  let t := verifyTransactions blob ix
  if !t.isOk then
    return (s!"genesis transactions: {t.name}", none_)
  let o := verifyOutputObjects blob ix
  if !o.isOk then
    return (s!"genesis objects: {o.name}", none_)
  let nc := Committee.ofGenesis blob ix
  if nc.err != 0 then
    return (s!"genesis committee (error {nc.err})", none_)
  return ("", nc.committee)

-- ------------------------------------------------------------------ the walk

/-- Where the walk stands: `committee` is epoch `epoch`'s, and entry `next` (the end of that
epoch) is the next to check. -/
structure Walk where
  err : String
  epoch : UInt64
  committee : PreparedCommittee
  cache : KeyCache
  next : Nat
  /-- The last certified summary accepted (genesis, the trusted one, or the last entry). -/
  last : Prev
  /-- Pairings done. -/
  pairings : Nat
  deriving Inhabited

def Walk.failed (w : Walk) (why : String) : Walk := { w with err := why }

def Walk.done (bd : Bundle) (w : Walk) : Bool := w.err != "" || w.next >= bd.entries.size

def emptyWalk (bd : Bundle) : Walk :=
  ⟨"", 0, default, KeyCache.create bd.keyCount, 0, ⟨ByteArray.empty, 0, 0, false⟩, 0⟩

/-- Starts at genesis: the anchored checkpoint gives committee 0, whose certificate on the genesis
checkpoint is then checked too. -/
def Walk.genesis (bd : Bundle) (anchor : ByteArray) : Walk := Id.run do
  let w := emptyWalk bd
  if bd.err != "" then
    return w.failed bd.err
  if bd.genesis.len == 0 then
    return w.failed "the bundle has no genesis checkpoint"
  let blob := bd.genesis.bytes bd.data
  let (why, c) := genesisCommittee blob anchor
  if why != "" then
    return w.failed why
  let (p, cache) := prepareCached bd w.cache c
  match p with
  | none => return { w with cache := cache }.failed "a genesis committee key is not a curve point"
  | some pc =>
    let ix := (index blob).idx
    let v := checkCertificate pc blob ix.summary ix.sig
    if !v.isOk then
      return w.failed s!"genesis certificate: {v.name}"
    return { w with committee := pc, cache := cache, last := Prev.ofIndex blob ix, pairings := 1 }

/-- The committee of epoch `epoch + 1` from a verified end-of-epoch summary. -/
def Walk.advance (bd : Bundle) (w : Walk) (c : Certified) (i : Nat) : Walk :=
  let s := Summary.parse c.bytes c.summary
  let nc := Committee.ofSummary c.bytes s
  if nc.err != 0 then w.failed s!"entry {i}: next committee refused (error {nc.err})"
  else
    let (p, cache) := prepareCached bd w.cache nc.committee
    match p with
    | none => { w with cache := cache }.failed s!"entry {i}: a key of committee {s.epoch + 1} is not a curve point"
    | some pc =>
      { w with epoch := s.epoch + 1, committee := pc, cache := cache, next := i + 1,
               last := ⟨c.digest, s.sequenceNumber, s.epoch, true⟩ }

/-- Starts from a trusted end-of-epoch checkpoint in the bundle (weak subjectivity): entry `i`
must be checkpoint `seq` and its summary digest `digest`; its committee is taken without the walk
before it. -/
def Walk.trusted (bd : Bundle) (seq : UInt64) (digest : ByteArray) : Walk := Id.run do
  let w := emptyWalk bd
  if bd.err != "" then
    return w.failed bd.err
  let i := bd.entryAt seq
  if i >= bd.entries.size then
    return w.failed s!"checkpoint {seq} is not an end-of-epoch checkpoint in the bundle"
  match bd.certified i with
  | none => return w.failed s!"entry {i} does not decode"
  | some c =>
    if c.digest != digest then
      return w.failed s!"checkpoint {seq}'s summary digest is not the trusted one"
    let s := Summary.parse c.bytes c.summary
    if !s.endOfEpoch || s.epoch != i.toUInt64 then
      return w.failed s!"entry {i} is not the end of epoch {i}"
    return Walk.advance bd w c i

/-- Why entry `i` (already decoded as `c`) is refused under committee `p` of epoch `epoch`, the
previous entry's checkpoint being `prevSeq` (`hasPrev` false at genesis): "" when it is accepted. -/
def checkEntry (p : PreparedCommittee) (epoch : UInt64) (hasPrev : Bool) (prevSeq : UInt64) (c : Certified) (i : Nat) : String :=
  let s := Summary.parse c.bytes c.summary
  if s.epoch != epoch || i.toUInt64 != epoch then s!"entry {i} is from epoch {s.epoch}, expected {epoch}"
  else if !s.endOfEpoch then s!"entry {i} (checkpoint {s.sequenceNumber}) is not an end-of-epoch checkpoint"
  else if hasPrev && s.sequenceNumber <= prevSeq then
    s!"entry {i}: checkpoint {s.sequenceNumber} is not after {prevSeq}"
  else
    let v := c.check p
    if !v.isOk then s!"entry {i} (end of epoch {s.epoch}, checkpoint {s.sequenceNumber}): {v.name}"
    else ""

/-- Checks the next entry under the current committee and moves to the next epoch. -/
def Walk.step (bd : Bundle) (w : Walk) : Walk := Id.run do
  if Walk.done bd w then
    return w
  let i := w.next
  match bd.certified i with
  | none => return w.failed s!"entry {i} is not a valid certified summary"
  | some c =>
    let why := checkEntry w.committee w.epoch (w.last.digest.size != 0) w.last.sequenceNumber c i
    let s := Summary.parse c.bytes c.summary
    let w := if s.epoch == w.epoch && s.endOfEpoch then { w with pairings := w.pairings + 1 } else w
    if why != "" then
      return w.failed why
    return Walk.advance bd w c i

-- ------------------------------------------------------------------ the walk, in pieces

/-- The committee of epoch `i + 1` that entry `i` names, unverified, and entry `i`'s record as the
previous checkpoint. -/
def Bundle.nextCommittee (bd : Bundle) (i : Nat) : Option (Committee × Prev) :=
  match bd.certified i with
  | none => none
  | some c =>
    let s := Summary.parse c.bytes c.summary
    if !s.endOfEpoch then none
    else
      let nc := Committee.ofSummary c.bytes s
      if nc.err != 0 then none else some (nc.committee, ⟨c.digest, s.sequenceNumber, s.epoch, true⟩)

/-- The outcome of checking a share of the walk. -/
structure WalkShare where
  err : String
  /-- Certificates checked (genesis included) and pairings done. -/
  checked : Nat
  pairings : Nat
  /-- Keys decompressed. -/
  decoded : Nat
  deriving Inhabited

def WalkShare.encode (w : WalkShare) : ByteArray :=
  let b := Fast.push64 (Fast.push64 (Fast.push64 (ByteArray.emptyWithCapacity 64) w.checked.toUInt64)
    w.pairings.toUInt64) w.decoded.toUInt64
  Fast.push32 b w.err.toUTF8.size.toUInt64 ++ w.err.toUTF8

def WalkShare.decode (b : ByteArray) : WalkShare :=
  if b.size < 28 then ⟨"short walk report", 0, 0, 0⟩
  else
    let n := (Fast.le32 b 24).toNat
    let err := if 28 + n > b.size then "short walk report" else String.fromUTF8! (b.extract 28 (28 + n))
    ⟨err, (Fast.le64 b 0).toNat, (Fast.le64 b 8).toNat, (Fast.le64 b 16).toNat⟩

/-- Checks part `part` of `parts` of the walk over entries `[first, stop)`: every entry `i` with
`i % parts == part`, under the committee that entry `i - 1` names (for entry 0, the genesis
checkpoint's, which this part then checks too: anchor, contents, objects, certificate).

The committee an entry is checked under is taken from the entry before it without checking that
one here; but that entry is in another part (or is the trusted start, `first - 1`), and a walk is
accepted only when every part passes. So all parts passing checks exactly what `Walk.step` checks
in order: every link from genesis (or the trusted entry) to entry `stop - 1`. The parts are
independent, so they run in parallel (one per verify tile at startup). -/
def walkShare (bd : Bundle) (anchor : ByteArray) (first stop part parts : Nat) : WalkShare := Id.run do
  if bd.err != "" then
    return ⟨bd.err, 0, 0, 0⟩
  let mut cache := KeyCache.create bd.keyCount
  let mut checked := 0
  let mut pairings := 0
  let mut i := first
  -- the first entry of this part
  while i < stop && i % parts != part do
    i := i + 1
  while i < stop do
    match bd.certified i with
    | none => return ⟨s!"entry {i} is not a valid certified summary", checked, pairings, cache.decoded⟩
    | some c =>
      let mut pc : PreparedCommittee := default
      let mut prevSeq : UInt64 := 0
      if i == 0 then
        let g := Walk.genesis bd anchor
        checked := checked + 1
        pairings := pairings + g.pairings
        if g.err != "" then
          return ⟨g.err, checked, pairings, g.cache.decoded⟩
        pc := g.committee
        cache := { cache with decoded := cache.decoded + g.cache.decoded }
      else
        match bd.nextCommittee (i - 1) with
        | none => return ⟨s!"entry {i - 1} names no usable committee", checked, pairings, cache.decoded⟩
        | some (com, prev) =>
          let (p, c2) := prepareCached bd cache com
          cache := c2
          match p with
          | none => return ⟨s!"entry {i - 1}: a key of committee {com.epoch} is not a curve point", checked, pairings, cache.decoded⟩
          | some x =>
            pc := x
            prevSeq := prev.sequenceNumber
      let why := checkEntry pc i.toUInt64 true prevSeq c i
      checked := checked + 1
      pairings := pairings + 1
      if why != "" then
        return ⟨why, checked, pairings, cache.decoded⟩
    i := i + parts
  return ⟨"", checked, pairings, cache.decoded⟩

end Sui
