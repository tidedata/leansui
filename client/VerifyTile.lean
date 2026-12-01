import Tiles
import Source

/-!
# verify

The tiles that do the work: each takes checkpoint bytes from the fetch tiles and runs
`Follow.checkRaw` (zstd, protobuf conversion, the strict decode, the BLS certificate, contents,
every transaction's digests, output objects, and every user signature) under the committee of
the checkpoint's epoch, then reports a `Follow.Checked` to the supervisor. They never decide what
is accepted: the supervisor does, in sequence order, with the chain link.

User signatures are checked with the protocol version of the checkpoint's epoch and the JWK set
the supervisor last sent (`Follow.UserCtx`; see `Follow.userSignatures` for how the set follows
the chain while tiles work in parallel). A checkpoint whose user signature fails is also written
to `<quarantine>/.<seq>.<ext>.pending`; the supervisor keeps it (renamed to `<seq>.<ext>`) when
the failure stands, and removes it when the result is only verified again under a newer JWK set.

A tile holds the committees of the current epoch and the next (`Follow.Committees`). A checkpoint
of an epoch after the newest committee it holds (the fetch window runs past an epoch change) is
parked until the supervisor accepts the end-of-epoch checkpoint and sends the next committee. The
tile says so at once (a `vNoCommittee` result): the supervisor waits for the real result only
when the chain has reached that epoch, and otherwise refuses the checkpoint as it refuses any bad
bytes, so a source whose blob claims a later epoch than the chain's is fetched again from the next
source and cannot stall the chain. A tile keeps one parked copy per sequence number and drops
those the supervisor has committed past.
With `--save DIR`, a checkpoint that verified is written to `DIR/.<seq>.<ext>.part`, which the
supervisor renames to `DIR/<seq>.<ext>` when it accepts it.
-/

open Follow

structure Parked where
  seq : UInt64
  raw : ByteArray
  proto : Bool
  deriving Inhabited

def saveName (dir : String) (seq : UInt64) (proto : Bool) : String :=
  s!"{dir}/{seq}.{if proto then "binpb.zst" else "chk"}"

def partName (dir : String) (seq : UInt64) (proto : Bool) : String :=
  s!"{dir}/.{seq}.{if proto then "binpb.zst" else "chk"}.part"

def pendingName (dir : String) (seq : UInt64) (proto : Bool) : String :=
  s!"{dir}/.{seq}.{if proto then "binpb.zst" else "chk"}.pending"

def storePartName (dir : String) (seq : UInt64) (proto : Bool) : String :=
  s!"{dir}/.{seq}.{if proto then "binpb.zst" else "chk"}.storepart"

/-- Sends a result to the supervisor and counts it. When `cfg.needBlobs` is enabled, sends the
already-decompressed canonical BCS checkpoint `blob` over the zero-copy shared-memory `sh.blobs[v]`
ring (avoiding temp disk staging and double Zstd/Protobuf decode), falling back to a staged file only
when a checkpoint exceeds `dataSlot` (4 MiB). -/
def report (sh : FShared) (cfg : FConfig) (v : Nat) (c : Checked) (raw : ByteArray) (blob : ByteArray) (proto : Bool) (busyUs : UInt64) : IO Unit := do
  let m := sh.metrics
  m.add (if c.ok then FM.verified else FM.verifyFailed) 1
  m.add FM.zstdUs c.timing.zstdUs
  m.add FM.convertUs c.timing.convertUs
  m.add FM.indexUs c.timing.indexUs
  m.add FM.blsUs c.timing.blsUs
  m.add FM.digestsUs c.timing.digestsUs
  m.add FM.userSigUs c.timing.userSigUs
  m.add FM.userSigs c.userSigs
  m.add FM.userSigsBad c.userSigsBad
  for i in [0:c.byFlag.size] do
    if c.byFlag[i]! != 0 then
      m.add (FM.sigFlags + i) c.byFlag[i]!
  if (c.verdict == vUserSig || c.aliasMissing > 0) && cfg.quarantine != "" then
    Sys.mkdir cfg.quarantine
    let _ ← Sys.writeFileAtomic (pendingName cfg.quarantine c.seq proto) raw
  m.add FM.rawBytes c.rawBytes
  m.add FM.blobBytes c.blobBytes
  m.add (FM.verifyBusy + v) busyUs
  m.add (FM.verifyCount + v) 1
  if cfg.save != "" && c.ok then
    let _ ← Sys.writeFileAtomic (partName cfg.save c.seq proto) raw
  if cfg.needBlobs && c.ok && v < sh.blobs.size then
    if blob.size.toUInt64 + 16 <= sh.blobs[v]!.slotSize then
      let pushed ← pushWait m sh.blobs[v]! (dataTag c.seq 0) blob
      if pushed then
        m.add FM.blobRingHits 1
      else if cfg.storeDir != "" then
        let path := storePartName cfg.storeDir c.seq false
        let _ ← Sys.writeFileAtomic path blob
        let _ ← pushWait m sh.blobs[v]! (dataTag c.seq tagInFile) path.toUTF8
        m.add FM.blobFileFallbacks 1
    else if cfg.storeDir != "" then
      let path := storePartName cfg.storeDir c.seq false
      let _ ← Sys.writeFileAtomic path blob
      let _ ← pushWait m sh.blobs[v]! (dataTag c.seq tagInFile) path.toUTF8
      m.add FM.blobFileFallbacks 1
  let _ ← pushWait m sh.results[v]! tagChecked c.encode

/-- Checks one checkpoint; parks it when it claims an epoch after the newest committee held. The
first time (`first`), the supervisor is told it waits for a committee (see the module doc). -/
def handle (sh : FShared) (cfg : FConfig) (v : Nat) (cs : Committees) (u : UserCtx) (p : Parked) (first : Bool) : IO (Option Parked) := do
  let t0 ← IO.monoNanosNow
  let (c, blob) ←
    if cfg.needBlobs then
      checkRawWithBlob cs u p.seq p.raw p.proto
    else do
      let chk ← checkRawWith cs u p.seq p.raw p.proto
      pure (chk, ByteArray.empty)
  let t1 ← IO.monoNanosNow
  if c.verdict == vNoCommittee && cs.list.size > 0 && c.epoch > cs.maxEpoch then
    if first then
      sh.metrics.add FM.parked 1
      let _ ← pushWait sh.metrics sh.results[v]! tagChecked c.encode
    return some p
  report sh cfg v c p.raw blob p.proto ((t1 - t0) / 1000).toUInt64
  return none

/-- The parked checkpoints still worth keeping: not committed already, and not `seq` (a newer copy
of it replaces the old one). -/
def keepParked (m : Ipc.Metrics) (parked : Array Parked) (seq : UInt64) : IO (Array Parked) := do
  let has := (← m.get FM.hasCommitted) != 0
  let committed ← m.get FM.committedSeq
  let mut out : Array Parked := #[]
  for p in parked do
    if p.seq != seq && !(has && p.seq <= committed) then
      out := out.push p
  return out

/-- The next message from the fetch tiles, taken in turn starting after `rr`. -/
def nextData (sh : FShared) (v : Nat) (rr : Nat) : IO (Option Ipc.Msg × Nat) := do
  let nf := sh.req.size
  let nv := sh.ctl.size
  for k in [0:nf] do
    let f := (rr + k) % nf
    match (← sh.data[f * nv + v]!.pop) with
    | some msg => return (some msg, f + 1)
    | none => pure ()
  return (none, rr)

def allEmpty (sh : FShared) (v : Nat) : IO Bool := do
  let nf := sh.req.size
  let nv := sh.ctl.size
  if !(← sh.ctl[v]!.isEmpty) then
    return false
  for f in [0:nf] do
    if !(← sh.data[f * nv + v]!.isEmpty) then
      return false
  return true

def verifyTile (sh : FShared) (cfg : FConfig) (v : Nat) (cs0 : Committees) (u0 : UserCtx) : IO Unit := do
  let m := sh.metrics
  let w := sh.verifyWaiters[v]!
  let mut cs := cs0
  let mut u := u0
  let mut parked : Array Parked := #[]
  let mut rr := 0
  repeat
    if !(← supervisorAlive m) then
      Sys.exit 0
    -- a committee or a JWK set first: parked checkpoints may be waiting for them
    match (← sh.ctl[v]!.pop) with
    | some msg =>
      if msg.tag == tagJwks then
        u := u.applyMessage msg.data
      else if msg.tag == tagAliases then
        u := u.applyAliases msg.data
      else if msg.tag == tagCommittee then
        match committeeOfSummary msg.data with
        | none => pure ()
        | some p =>
          cs := cs.add p
          let s := Sui.Summary.parse msg.data ⟨0, msg.data.size⟩
          u := u.addEpoch (s.epoch + 1) s.nextProtocolVersion
          m.add FM.committees 1
          let mut still : Array Parked := #[]
          for p in (← keepParked m parked 0xFFFFFFFFFFFFFFFF) do
            match (← handle sh cfg v cs u p false) with
            | some q => still := still.push q
            | none => pure ()
          parked := still
      continue
    | none => pure ()
    let (got, rr2) ← nextData sh v rr
    rr := rr2
    match got with
    | none =>
      let seq ← w.prepare
      if (← allEmpty sh v) then
        w.commit seq 200
      else
        w.cancel
    | some msg =>
      let seq := tagSeq msg.tag
      let flags := tagFlags msg.tag
      let proto := (flags &&& tagProto) != 0
      let mut raw := msg.data
      if (flags &&& tagInFile) != 0 then
        let path := String.fromUTF8! msg.data
        match (← Src.readWhole path) with
        | some b => raw := b
        | none => raw := ByteArray.empty
        Sys.unlink path
      match (← handle sh cfg v cs u ⟨seq, raw, proto⟩ true) with
      | some p => parked := (← keepParked m parked seq).push p
      | none => pure ()
