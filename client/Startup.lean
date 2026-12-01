import Sui.Follow
import Sui.ObjectVerify
import Source
import Walkers
import Encoding.Base58
import Sui.UserSigJwk

/-!
# Where to start, and under which committee

Every command that verifies checkpoints needs the committee of their epoch, and a committee comes
only from the end-of-epoch checkpoint before it, certified by the committee before that, back to
genesis (SUI-SPEC §9.3). Three ways in:

* **the bundle** (default): `data/epochs/mainnet.epochs` holds every finished epoch's last
  certified summary. The committee of epoch `E` is what entry `E - 1` names; it is trusted once
  the walk over entries `0 .. E - 1` (`Walkers`) has verified every certificate from the anchored
  genesis checkpoint on.
* **`--trust-checkpoint SEQ:DIGEST`** (weak subjectivity): an end-of-epoch checkpoint whose
  summary digest the user vouches for. If it is in the bundle the walk starts after it; if not,
  it is fetched from the sources and its digest compared.
* **past the bundle's end**: a bundle a few epochs old is extended from the sources. The last
  checkpoint of each missing epoch is found with existence probes (the galloping search of
  `Follow.TipSearch`, asking "is checkpoint q there, and of epoch e?"), fetched, and verified in
  full under the committee it hands over from, exactly as the follower verifies any checkpoint.
-/

open Sui
open Follow

namespace Startup

def log (s : String) : IO Unit := IO.eprintln s!"leansui: {s}"

/-- The committee to start with and what still has to be checked before it is trusted. -/
structure Plan where
  err : String
  epoch : UInt64
  committee : PreparedCommittee
  /-- Bundle entries whose certificates the walk must check: `[walkFirst, walkStop)`. -/
  walkFirst : Nat
  walkStop : Nat
  /-- The end-of-epoch checkpoint before `epoch` (the first of `epoch` links to it). -/
  hasPrev : Bool
  prev : Prev
  /-- How the trust was established, for the dashboard. -/
  trust : String
  /-- The protocol version of `epoch` (the end of the epoch before names it; 1 at genesis). -/
  protocol : UInt64
  /-- Intermediate verified committees learned when extending past the bundle's end. -/
  extendedCommittees : Array TrustedCommittee
  deriving Inhabited

def failedPlan (why : String) : Plan := ⟨why, 0, default, 0, 0, false, default, "", 0, #[]⟩

/-- The committee of `epoch` from the bundle: genesis's for 0, otherwise the one entry
`epoch - 1` names. With a trusted entry `trusted` (or the entry count for none), the walk covers
the entries after it; otherwise every entry from genesis. -/
def fromBundle (bd : Bundle) (epoch : UInt64) (trusted : Nat) : Plan := Id.run do
  if bd.err != "" then
    return failedPlan s!"bundle: {bd.err}"
  let e := epoch.toNat
  if e > bd.entries.size then
    return failedPlan s!"the bundle ends with epoch {bd.entries.size - 1}; epoch {epoch} needs the end of epoch {epoch - 1}"
  let first := if trusted < bd.entries.size then trusted + 1 else 0
  if trusted < bd.entries.size && e < first then
    return failedPlan s!"the trusted checkpoint ends epoch {trusted}: it cannot vouch for epoch {epoch}"
  let trust := if trusted < bd.entries.size then s!"trusted end of epoch {trusted}" else "genesis anchor"
  if e == 0 then
    let w := Walk.genesis bd mainnetGenesisDigest
    if w.err != "" then
      return failedPlan w.err
    return ⟨"", 0, w.committee, 0, if bd.entries.size > 0 then 1 else 0, true, w.last, trust, 1, #[]⟩
  let pv := match bd.certified (e - 1) with
    | some c => (Summary.parse c.bytes c.summary).nextProtocolVersion
    | none => 0
  match bd.nextCommittee (e - 1) with
  | none => return failedPlan s!"bundle entry {e - 1} names no usable committee"
  | some (com, prev) =>
    match prepare com with
    | none => return failedPlan s!"a key of committee {epoch} is not a curve point"
    | some p =>
      let walkStop := if e < bd.entries.size then e + 1 else e
      return ⟨"", epoch, p, first, walkStop, true, prev, trust, pv, #[]⟩

/-- `SEQ:DIGEST` (the digest in hex or base58). -/
def parseTrust (v : String) : Option (UInt64 × ByteArray) := Id.run do
  let b := v.toUTF8
  let mut colon := b.size
  for i in [0:b.size] do
    if colon == b.size && b[i]! == 58 then
      colon := i
  if colon == 0 || colon >= b.size - 1 || colon > 19 then
    return none
  let mut seq : Nat := 0
  for i in [0:colon] do
    let c := b[i]!
    if c < 48 || c > 57 then
      return none
    seq := seq * 10 + (c - 48).toNat
  let d := String.fromUTF8! (b.extract (colon + 1) b.size)
  let hex := b.size - colon - 1 == 64
  if hex then
    -- Hex.decode reads any other character as 0: refuse it here
    for i in [colon + 1:b.size] do
      let c := b[i]!
      if !((c >= 48 && c <= 57) || (c >= 97 && c <= 102) || (c >= 65 && c <= 70)) then
        return none
  let raw := if hex then Hex.decode d else Base58.decode d
  if raw.size != 32 then
    return none
  return some (seq.toUInt64, raw)

-- ------------------------------------------------------------------ from the sources

/-- How long startup keeps asking sources that give no answer (network trouble, TLS, an HTTP
status other than 200, 206 and 404) before it gives up: as the running follower, it backs off
from 100 ms doubling to 5 s between attempts, and only a 404 from every source means "there is
no such checkpoint". -/
def patienceMs : Nat := 60000

/-- Checkpoint `seq` (or, for a probe, whether it exists) from the sources: found, missing (every
source answered 404), or, after `patienceMs` of failures, the last error. -/
def ask (f0 : Src.Fetcher) (seq : UInt64) (probe : Bool) : IO (Src.Got × Src.Fetcher) := do
  let mut f := f0
  let t0 ← IO.monoMsNow
  let mut attempt := 0
  repeat
    let (g, f2) ← f.fetch seq attempt probe
    f := f2
    if g.found || g.missing then
      return (g, f)
    let waited := (← IO.monoMsNow) - t0
    if waited >= patienceMs then
      return (g, f)
    if attempt == 3 then
      log s!"checkpoint {seq}: no answer from the sources ({g.err}); asking again for up to {patienceMs / 1000} s"
    IO.sleep (backoffMs attempt).toUInt32
    attempt := attempt + 1
  return (default, f)

/-- A checkpoint fetched and taken apart, and the fetcher to go on with. -/
structure Fetched where
  opened : Opened
  found : Bool
  /-- No source answered for `patienceMs` (the checkpoint may well exist). -/
  unreachable : Bool
  fetcher : Src.Fetcher
  deriving Inhabited

/-- Fetches checkpoint `seq` (see `ask`) and takes it apart: `Opened` with `vOk` if it decodes,
`vConvert` and friends if not; network trouble leaves the verdict `vDecode` with the reason. -/
def fetchOpened (f0 : Src.Fetcher) (seq : UInt64) : IO Fetched := do
  let (g, f) ← ask f0 seq false
  if g.found then
    let o ← openRaw seq g.data g.proto
    return ⟨o, true, false, f⟩
  if g.missing then
    return ⟨badOpen vDecode "not in any source" noTiming 0, false, false, f⟩
  return ⟨badOpen vDecode s!"network: {g.err} (no source answered for {patienceMs / 1000} s)" noTiming 0, false, true, f⟩

/-- Stops leansui: the sources do not answer, which is not the same as not having a checkpoint. -/
def unreachable (seq : UInt64) (err : String) : IO Unit := do
  log s!"cannot reach the sources: no answer for checkpoint {seq} in {patienceMs / 1000} s (last: {err})"
  Sys.exit 1

/-- Does checkpoint `seq` exist (one-byte ranged GETs, see `ask`)? Stops leansui when the sources
do not answer. -/
def probe (f0 : Src.Fetcher) (seq : UInt64) : IO (Bool × Src.Fetcher) := do
  let (g, f) ← ask f0 seq true
  if !g.found && !g.missing then
    unreachable seq g.err
  return (g.found, f)

/-- The newest checkpoint, searching up from `lo` (which must exist) with a first guess: the
search's final state (`found`, `lo`, `probes`). -/
def findTip (f0 : Src.Fetcher) (lo guess : UInt64) : IO (TipSearch × Src.Fetcher) := do
  let mut f := f0
  let mut t := TipSearch.start (if guess < lo then lo else guess) lo
  while !t.done do
    let (hit, f2) ← probe f t.probe
    f := f2
    t := t.feed hit
  return (t, f)

/-- A checkpoint fetched with `--trust-checkpoint` that the bundle does not have: its summary
digest must be the trusted one and it must end an epoch. -/
def fromTrustedFetch (f0 : Src.Fetcher) (seq : UInt64) (digest : ByteArray) : IO (Plan × Src.Fetcher) := do
  let r ← fetchOpened f0 seq
  let o := r.opened
  let f := r.fetcher
  if o.verdict != vOk then
    return (failedPlan s!"trusted checkpoint {seq}: {verdictName o.verdict} {o.detail}", f)
  if summaryDigest o.blob o.idx.summary != digest then
    return (failedPlan s!"checkpoint {seq}'s summary digest is not the trusted one", f)
  if !o.summary.endOfEpoch then
    return (failedPlan s!"checkpoint {seq} does not end an epoch: it names no committee", f)
  let nc := Committee.ofSummary o.blob o.summary
  if nc.err != 0 then
    return (failedPlan s!"checkpoint {seq}: its next committee is refused (error {nc.err})", f)
  match prepare nc.committee with
  | none => return (failedPlan s!"checkpoint {seq}: a key of the next committee is not a curve point", f)
  | some p =>
    let prev : Prev := ⟨summaryDigest o.blob o.idx.summary, seq, o.summary.epoch, true⟩
    return (⟨"", o.summary.epoch + 1, p, 0, 0, true, prev, s!"trusted checkpoint {seq}", o.summary.nextProtocolVersion, #[]⟩, f)

/-- Epoch of checkpoint `seq` per the sources: `none` when it does not exist (or cannot be read).
Stops leansui when the sources do not answer. -/
def epochAt (f0 : Src.Fetcher) (seq : UInt64) : IO (Option UInt64 × Src.Fetcher) := do
  let r ← fetchOpened f0 seq
  if r.unreachable then
    unreachable seq r.opened.detail
  if r.opened.verdict != vOk then
    return (none, r.fetcher)
  let o := r.opened
  let f := r.fetcher
  return (some o.summary.epoch, f)

/-- Moves `p` (the committee of `p.epoch`, the end of the epoch before being `p.prev`) forward over
every finished epoch the sources hold, up to `upTo`: finds each epoch's last checkpoint, verifies
it in full under the current committee, and takes the next committee from it. `lenGuess` is how
many checkpoints an epoch usually has. -/
def extend (f0 : Src.Fetcher) (p0 : Plan) (upTo : UInt64) (lenGuess : UInt64) : IO (Plan × Src.Fetcher) := do
  let mut f := f0
  let mut p := p0
  while p.epoch < upTo do
    let e := p.epoch
    let first := p.prev.sequenceNumber + 1
    let t0 ← IO.monoMsNow
    let mut t := TipSearch.start (first + lenGuess - 1) first
    while !t.done do
      let (ep, f2) ← epochAt f t.probe
      f := f2
      let hit := match ep with
        | some x => x == e
        | none => false
      t := t.feed hit
    if !t.found then
      return ({ p with err := s!"cannot find the checkpoints of epoch {e} from {first} on" }, f)
    let last := t.lo
    let r ← fetchOpened f last
    let o := r.opened
    f := r.fetcher
    if o.verdict != vOk then
      return ({ p with err := s!"checkpoint {last}: {verdictName o.verdict} {o.detail}" }, f)
    if !o.summary.endOfEpoch then
      -- the newest checkpoint of epoch e does not end it: e is the current epoch
      return ({ p with trust := p0.trust ++ s!" + epochs {p0.epoch} to {p.epoch} from the sources" }, f)
    -- the committee handoff: certificate, contents, every digest, output objects. The user
    -- signatures are not checked here (no JWK set of that epoch is held, and nothing here is
    -- accepted into the chain: only the next committee is taken from it).
    let c ← verifyOpened p.committee o
    if !c.ok then
      return ({ p with err := s!"end of epoch {e} (checkpoint {last}): {verdictName c.verdict} {c.detail}" }, f)
    match committeeOfSummary c.eoeSummary with
    | none => return ({ p with err := s!"end of epoch {e} (checkpoint {last}) names no usable committee" }, f)
    | some nc =>
      let t1 ← IO.monoMsNow
      log s!"epoch {e} ended at checkpoint {last} ({t.probes} probes, {t1 - t0} ms): committee {e + 1} from it, certificate verified"
      let prevTc : TrustedCommittee := ⟨p.committee, p.prev.sequenceNumber, p.prev.digest⟩
      let nextTc : TrustedCommittee := ⟨nc, last, c.digest⟩
      let ext := if p.extendedCommittees.size == 0 then #[prevTc, nextTc] else p.extendedCommittees.push nextTc
      p := { p with epoch := e + 1, committee := nc, prev := ⟨c.digest, last, e, true⟩,
                    protocol := o.summary.nextProtocolVersion, extendedCommittees := ext }
  return ({ p with trust := p0.trust ++ s!" + epochs {p0.epoch} to {p.epoch} from the sources" }, f)

-- ------------------------------------------------------------------ the JWK set to start with

/-- The JWK set zkLogin signatures are checked against when following starts, and where it came
from. -/
structure JwkBoot where
  has : Bool
  state : UserSigJwk.State
  /-- The set's bytes were authenticated by a certificate (else: a file). -/
  authenticated : Bool
  note : String
  /-- Checkpoints fetched to find it. -/
  fetched : Nat
  deriving Inhabited

def emptyState : UserSigJwk.State := ⟨ZkLogin.Jwks.empty, ZkLogin.Jwks.empty⟩

/-- How far into the epoch to look for its first `AuthenticatorStateUpdate`. Validators refresh
every JWK at the start of each epoch, so it is nearly always within the first few checkpoints
(1 to 16 after the epoch's first checkpoint in the zui corpus's last 70 epochs). -/
def jwkScanLimit : UInt64 := 64

/-- The authenticator state in a file (`--authenticator-state FILE`): the object itself (its BCS),
or a checkpoint blob (`.chk`) whose transactions wrote it (the last version written), taken as it
is: for the tests, and for starting where the sources do not reach. -/
def jwksFromFile (path : String) : IO JwkBoot := do
  match (← Src.readWhole path) with
  | none => return ⟨false, emptyState, false, s!"cannot read {path}", 0⟩
  | some b =>
    match UserSigJwk.ofObject b ⟨0, b.size⟩ with
    | some j => return ⟨true, UserSigJwk.State.start j, false, s!"{j.iss.size} keys from {path} (not authenticated)", 0⟩
    | none =>
      let r := index b
      let written := if r.err == 0 then UserSigJwk.lastIn b r.idx else none
      match written with
      | some j => return ⟨true, UserSigJwk.State.start j, false, s!"{j.iss.size} keys written in checkpoint file {path} (not authenticated)", 0⟩
      | none => return ⟨false, emptyState, false, s!"{path} is neither the authenticator state object nor a checkpoint that writes it", 0⟩

/-- The JWK set sui-node's verifier held at checkpoint `start` of `plan.epoch`, from the sources.

1. The end-of-epoch checkpoint before the epoch (`plan.prev`, whose summary digest the bundle walk
   certifies): every digest is checked from that summary down to the output objects. If its
   end-of-epoch transaction wrote the authenticator state (an expiry), that version is the map the
   epoch starts with, authenticated. If it only read it, the version it read is an input object,
   which no digest covers: it is not used (a source could drop keys from it).
2. The epoch's checkpoints from its first up to `start` (at most `jwkScanLimit`), each verified in
   full under the epoch's committee and linked: every `AuthenticatorStateUpdate` is applied as the
   follower applies it (`Follow.jwkAfterTx`), and the scan ends after the first one. With no set
   from step 1, the state that update writes, authenticated by its checkpoint, is adopted.

With no set at all (`has` false), the follower adopts the first authenticator state a checkpoint
it verifies writes (`Follow.userSignatures`): the epoch's first update when `start` is before it.
Writes later in the epoch but before `start` are not looked for (rare: a provider rotating a key
mid-epoch); a zkLogin signature over a key added there fails, and the follower says so. -/
def bootJwks (f0 : Src.Fetcher) (plan : Plan) (start : UInt64) : IO (JwkBoot × Src.Fetcher) := do
  let mut f := f0
  if plan.epoch == 0 || !plan.hasPrev || !plan.prev.endOfEpoch then
    return (⟨true, emptyState, true, "genesis: no JWKs", 0⟩, f)
  let mut fetched := 0
  let mut st := emptyState
  let mut has := false
  let mut auth := false
  let mut note := ""
  -- 1. the end of the epoch before
  let eoe := plan.prev.sequenceNumber
  let r ← fetchOpened f eoe
  f := r.fetcher
  fetched := fetched + 1
  let o := r.opened
  if o.verdict != vOk then
    note := s!"end of epoch {plan.prev.epoch} ({eoe}): {o.detail}"
  else if !(verifyTrusted o plan.prev.digest) then
    note := s!"end of epoch {plan.prev.epoch} ({eoe}) does not match its certified summary"
  else
    match UserSigJwk.lastIn o.blob o.idx with
    | some j =>
      st := UserSigJwk.State.start j
      has := true
      auth := true
      note := s!"written by end of epoch {plan.prev.epoch} ({eoe})"
    | none =>
      note := s!"end of epoch {plan.prev.epoch} ({eoe}) does not write it"
      -- only read: the version it read is an input object, under no digest: not used
      for t in [0:o.idx.txs.size] do
        let tx := o.idx.txs[t]!
        for k in [0:tx.inCount] do
          if (UserSigJwk.ofObject o.blob o.idx.objs[tx.inFirst + k]!).isSome then
            note := s!"end of epoch {plan.prev.epoch} ({eoe}) only reads it (an input object, under no certificate: not used)"
  -- 2. the epoch's first checkpoints, up to the first update
  let mut prev : Prev := plan.prev
  let mut q := eoe + 1
  let mut found := false
  while !found && q < start && q < eoe + 1 + jwkScanLimit do
    let r2 ← fetchOpened f q
    f := r2.fetcher
    fetched := fetched + 1
    if r2.opened.verdict != vOk then
      note := note ++ s!"; checkpoint {q}: {r2.opened.detail}"
      break
    let c ← verifyOpened plan.committee r2.opened
    if !c.ok || !linkOk prev c then
      note := note ++ s!"; checkpoint {q} does not verify ({verdictName c.verdict}) or link"
      break
    let ob := r2.opened
    for t in [0:ob.idx.txs.size] do
      let tx := ob.idx.txs[t]!
      if txKind ob.blob tx.data != 0 then
        let (s2, ch) := jwkAfterTx st ob.blob ob.idx t (!has)
        if ch then
          if !has && jwkWrites ob.blob ob.idx t then
            auth := true
            has := true
          found := true
        st := s2
    if found then
      note := note ++ s!"; updated by checkpoint {q}"
    prev := ⟨c.digest, c.seq, c.epoch, c.endOfEpoch⟩
    q := q + 1
  if !found && q >= start then
    note := note ++ (if q > eoe + 1 then s!"; no update in checkpoints {eoe + 1} to {q - 1}" else "")
  else if !found then
    note := note ++ s!"; no update in the epoch's first {jwkScanLimit} checkpoints"
  let keys := st.active.iss.size
  return (⟨has, st, auth, s!"{keys} keys, {if auth then "authenticated" else "NOT authenticated"}: {note}", fetched⟩, f)

/-- Where the tip should be now, from the bundle's last two entries (their sequence numbers and
timestamps give the rate) and the wall clock: a first guess for `findTip`. -/
def tipGuess (bd : Bundle) (nowMs : UInt64) : UInt64 :=
  let n := bd.entries.size
  if n < 2 then 0
  else
    match bd.certified (n - 1), bd.certified (n - 2) with
    | some a, some b =>
      let sa := Summary.parse a.bytes a.summary
      let sb := Summary.parse b.bytes b.summary
      if sa.timestampMs <= sb.timestampMs || nowMs <= sa.timestampMs then sa.sequenceNumber + 1
      else
        let rate := (sa.sequenceNumber - sb.sequenceNumber) * 1000000 / (sa.timestampMs - sb.timestampMs)
        sa.sequenceNumber + (nowMs - sa.timestampMs) * rate / 1000000
    | _, _ => 0

/-- Checkpoints in the last epoch of the bundle (a guess for the next one's length). -/
def lastEpochLength (bd : Bundle) : UInt64 :=
  let n := bd.entries.size
  if n < 2 then 350000 else bd.entrySeq (n - 1) - bd.entrySeq (n - 2)

/-- The bundle file: `--bundle PATH`, else `data/epochs/mainnet.epochs` beside the executable's
directory (`build/..`) or under the current directory. -/
def bundlePath (chosen : String) : IO String := do
  if chosen != "" then
    return chosen
  let exe ← Sys.arg 0
  let b := exe.toUTF8
  let mut slash := b.size
  for i in [0:b.size] do
    if b[i]! == 47 then
      slash := i
  if slash < b.size then
    let p := String.fromUTF8! (b.extract 0 slash) ++ "/../data/epochs/mainnet.epochs"
    let fd ← Sys.openFile p 0
    if !(Sys.isErr fd) then
      Sys.close fd
      return p
  return "data/epochs/mainnet.epochs"

end Startup
