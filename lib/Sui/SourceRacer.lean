import Fast
import Crypto.Blake2b
import Sui.Verify
import Sui.VerifyBls

/-!
# 4-Way Multi-Source Checkpoint Racer (`Sui.SourceRacer`)

Pure-Lean 4 implementation matching `zui/src/node/source.zig` and `zui/src/edge/fallback.zig`:
races all 4 checkpoint sources (`publicBucket`, `s3Archive`, `grpcSubscribe`, `p2pAnemo`)
simultaneously for each target checkpoint sequence number, ordering fanout by EWMA latency
and per-source health/circuit-breaker status.

## Security & Byzantine Isolation Guarantees
* **Verification gate**: a candidate blob is accepted into a `RaceSlot` ONLY AFTER passing
  cryptographic verification (`verified = true`, or `Sui.verifyCheckpointBls` via
  `onCandidateBls` + exact sequence match).
* **No slot poisoning**: an invalid or corrupted blob from a fast/malicious source increments
  ONLY that source's `invalidCount` and triggers exponential backoff (capped at `maxBackoffMs`),
  leaving the `RaceSlot` open (`winner = none`) and all other healthy sources completely
  unaffected so a slower honest source still wins the race.
* **Winner immutability**: once a verified checkpoint wins a `RaceSlot`, the slot closes
  (`status = .won`) and all subsequent late replies are safely ignored without mutating `winner`.
-/

namespace Sui
namespace SourceRacer

open Sui

-- ============================================================================
-- Arithmetic Helpers
-- ============================================================================

/-- Saturating `UInt64` addition (never wraps on overflow). -/
@[inline] def satAdd64 (a b : UInt64) : UInt64 :=
  if a > 0xFFFFFFFFFFFFFFFF - b then 0xFFFFFFFFFFFFFFFF else a + b

/-- Repeatedly doubles `v` for `steps` rounds while clamping to `cap`. -/
def doubledClamped (v cap steps : Nat) : Nat := Id.run do
  let mut cur := if v <= cap then v else cap
  for _ in [0:steps] do
    let next := cur + cur
    cur := if next <= cap then next else cap
  return cur

-- ============================================================================
-- 4 Checkpoint Source Kinds
-- ============================================================================

/-- The 4 concurrent checkpoint sources raced by the node. -/
inductive SourceKind where
  | publicBucket
  | s3Archive
  | grpcSubscribe
  | p2pAnemo
  deriving Inhabited

def SourceKind.toNat (k : SourceKind) : Nat :=
  match k with
  | .publicBucket => 0
  | .s3Archive => 1
  | .grpcSubscribe => 2
  | .p2pAnemo => 3

def SourceKind.ofNat (n : Nat) : SourceKind :=
  if n == 0 then .publicBucket
  else if n == 1 then .s3Archive
  else if n == 2 then .grpcSubscribe
  else .p2pAnemo

def SourceKind.eq (a b : SourceKind) : Bool :=
  a.toNat == b.toNat

def SourceKind.name (k : SourceKind) : String :=
  match k with
  | .publicBucket => "public_bucket"
  | .s3Archive => "s3_archive"
  | .grpcSubscribe => "grpc_subscribe"
  | .p2pAnemo => "p2p_anemo"

/-- Tie-breaking priority when EWMA latencies are equal (lower = preferred). -/
def SourceKind.defaultPriority (k : SourceKind) : Nat :=
  match k with
  | .grpcSubscribe => 0
  | .p2pAnemo => 1
  | .publicBucket => 2
  | .s3Archive => 3

def allSourceKinds : Array SourceKind :=
  #[.publicBucket, .s3Archive, .grpcSubscribe, .p2pAnemo]

-- ============================================================================
-- Configuration, EWMA Latency & Bounded Exponential Backoff
-- ============================================================================

structure RacerConfig where
  /-- Base backoff duration in ms after the first error or invalid blob. -/
  baseBackoffMs : UInt64
  /-- Hard upper cap on backoff duration in ms (including circuit cooldown). -/
  maxBackoffMs : UInt64
  /-- Consecutive failures/invalids needed to trip the circuit breaker. -/
  circuitThreshold : UInt64
  /-- Circuit-breaker open cooldown duration in ms (always clamped to `maxBackoffMs`). -/
  circuitCooldownMs : UInt64
  /-- Initial EWMA latency estimate in microseconds for untouched sources. -/
  initialLatencyUs : UInt64
  /-- EWMA smoothing weight alpha in permille (`0..1000`, e.g. 250 = 0.25). -/
  ewmaAlphaPermille : UInt64
  /-- Maximum number of concurrent sources raced per checkpoint slot (1..4). -/
  maxFanout : Nat
  deriving Inhabited

def RacerConfig.default : RacerConfig :=
  { baseBackoffMs := 250,
    maxBackoffMs := 30000,
    circuitThreshold := 3,
    circuitCooldownMs := 15000,
    initialLatencyUs := 50000,
    ewmaAlphaPermille := 250,
    maxFanout := 4 }

/-- Computes bounded exponential backoff in ms, incorporating circuit-breaker cooldown,
strictly bounded above by `cfg.maxBackoffMs`. -/
def computeBackoffMs (cfg : RacerConfig) (consecutiveFails : UInt64) : UInt64 :=
  let shift : Nat :=
    if consecutiveFails <= 1 then 0
    else if consecutiveFails - 1 >= 20 then 20
    else (consecutiveFails - 1).toNat
  let capNat := cfg.maxBackoffMs.toNat
  let expNat := doubledClamped cfg.baseBackoffMs.toNat capNat shift
  let cdNat := if cfg.circuitCooldownMs.toNat <= capNat then cfg.circuitCooldownMs.toNat else capNat
  let finalNat :=
    if consecutiveFails >= cfg.circuitThreshold && cdNat > expNat then cdNat else expNat
  finalNat.toUInt64

/-- Integer EWMA update (`alpha` in permille `0..1000`, overflow-free via `Nat`). -/
def updateEwmaUs (prev sample alphaPermille : UInt64) : UInt64 :=
  let a : Nat := if alphaPermille.toNat <= 1000 then alphaPermille.toNat else 1000
  let num : Nat := a * sample.toNat + (1000 - a) * prev.toNat
  (num / 1000).toUInt64

-- ============================================================================
-- Per-Source Health & Latency Statistics
-- ============================================================================

structure SourceStats where
  kind : SourceKind
  enabled : Bool
  ewmaLatencyUs : UInt64
  okCount : UInt64
  errCount : UInt64
  invalidCount : UInt64
  consecutiveFails : UInt64
  backoffUntilMs : UInt64
  circuitOpen : Bool
  priority : Nat
  deriving Inhabited

def SourceStats.init (kind : SourceKind) (cfg : RacerConfig) : SourceStats :=
  { kind := kind,
    enabled := true,
    ewmaLatencyUs := cfg.initialLatencyUs,
    okCount := 0,
    errCount := 0,
    invalidCount := 0,
    consecutiveFails := 0,
    backoffUntilMs := 0,
    circuitOpen := false,
    priority := kind.defaultPriority }

/-- True when the source is enabled and its backoff/cooldown has elapsed by `nowMs`. -/
def SourceStats.isHealthy (st : SourceStats) (nowMs : UInt64) : Bool :=
  st.enabled && nowMs >= st.backoffUntilMs

/-- Records a verified checkpoint delivery, updating EWMA latency and clearing backoff. -/
def SourceStats.recordSuccess (st : SourceStats) (cfg : RacerConfig) (latencyUs : UInt64) : SourceStats :=
  let nextEwma :=
    if st.okCount == 0 then latencyUs
    else updateEwmaUs st.ewmaLatencyUs latencyUs cfg.ewmaAlphaPermille
  { st with
    ewmaLatencyUs := nextEwma,
    okCount := st.okCount + 1,
    consecutiveFails := 0,
    backoffUntilMs := 0,
    circuitOpen := false }

/-- Records a transport/fetch error, applying bounded exponential backoff / circuit cooldown. -/
def SourceStats.recordError (st : SourceStats) (cfg : RacerConfig) (nowMs : UInt64) : SourceStats :=
  let fails := satAdd64 st.consecutiveFails 1
  let dur := computeBackoffMs cfg fails
  { st with
    errCount := satAdd64 st.errCount 1,
    consecutiveFails := fails,
    backoffUntilMs := satAdd64 nowMs dur,
    circuitOpen := fails >= cfg.circuitThreshold }

/-- Records a verification failure (corrupted or malicious blob), penalizing ONLY this source. -/
def SourceStats.recordInvalid (st : SourceStats) (cfg : RacerConfig) (nowMs : UInt64) : SourceStats :=
  let fails := satAdd64 st.consecutiveFails 1
  let dur := computeBackoffMs cfg fails
  { st with
    invalidCount := satAdd64 st.invalidCount 1,
    consecutiveFails := fails,
    backoffUntilMs := satAdd64 nowMs dur,
    circuitOpen := fails >= cfg.circuitThreshold }

-- ============================================================================
-- Race Slot State & Candidate Transition
-- ============================================================================

inductive RaceStatus where
  | openSlot
  | won
  | exhausted
  deriving Inhabited

def RaceStatus.isWon (s : RaceStatus) : Bool :=
  match s with
  | .won => true
  | _ => false

def RaceStatus.isOpen (s : RaceStatus) : Bool :=
  match s with
  | .openSlot => true
  | _ => false

structure RaceWinner where
  source : SourceKind
  blob : ByteArray
  digest : ByteArray
  latencyUs : UInt64
  wonAtMs : UInt64
  deriving Inhabited

structure RaceSlot where
  seq : UInt64
  status : RaceStatus
  inFlight : Array SourceKind
  failedSources : Array SourceKind
  invalidSources : Array SourceKind
  winner : Option RaceWinner
  startedAtMs : UInt64
  deriving Inhabited

inductive CandidateOutcome where
  | accepted (winner : RaceWinner)
  | rejectedInvalid
  | ignoredAlreadyWon
  | ignoredClosed
  deriving Inhabited

def containsSource (arr : Array SourceKind) (k : SourceKind) : Bool := Id.run do
  for x in arr do
    if SourceKind.eq x k then
      return true
  return false

def removeSource (arr : Array SourceKind) (k : SourceKind) : Array SourceKind := Id.run do
  let mut out : Array SourceKind := Array.emptyWithCapacity arr.size
  for x in arr do
    if !(SourceKind.eq x k) then
      out := out.push x
  return out

def appendSourceUnique (arr : Array SourceKind) (k : SourceKind) : Array SourceKind :=
  if containsSource arr k then arr else arr.push k

/-- Pure candidate evaluation on a single `RaceSlot`.
* If the slot is already `.won` (or `winner.isSome`), returns `(slot, .ignoredAlreadyWon)`
  with `slot` completely unchanged (winner immutability).
* If the slot is `.exhausted`, returns `(slot, .ignoredClosed)`.
* If `verified = false`, records `src` in `invalidSources` and removes it from `inFlight`,
  but NEVER closes `slot` (`status` stays `.openSlot`, `winner` stays `none`)!
* If `verified = true`, closes `slot` with `status := .won` and records the winning
  checkpoint + 32-byte BLAKE2b digest. -/
def applySlotCandidate (slot : RaceSlot) (src : SourceKind) (blob : ByteArray)
    (verified : Bool) (latencyUs nowMs : UInt64) : RaceSlot × CandidateOutcome :=
  match slot.status with
  | .won => (slot, .ignoredAlreadyWon)
  | .exhausted => (slot, .ignoredClosed)
  | .openSlot =>
    if slot.winner.isSome then
      (slot, .ignoredAlreadyWon)
    else if !verified then
      let slot' : RaceSlot :=
        { slot with
          inFlight := removeSource slot.inFlight src,
          invalidSources := appendSourceUnique slot.invalidSources src }
      (slot', .rejectedInvalid)
    else
      let w : RaceWinner :=
        { source := src,
          blob := blob,
          digest := Blake2b.hash256 blob,
          latencyUs := latencyUs,
          wonAtMs := nowMs }
      let slot' : RaceSlot :=
        { slot with
          status := .won,
          inFlight := #[],
          winner := some w }
      (slot', .accepted w)

-- ============================================================================
-- 4-Way Multi-Source Racer Coordinator
-- ============================================================================

structure SourceRacer where
  cfg : RacerConfig
  /-- Fixed 4-element stats table indexed by `SourceKind.toNat` (0..3). -/
  sources : Array SourceStats
  /-- Active / tracked race slots. -/
  slots : Array RaceSlot
  totalWins : UInt64
  totalRejections : UInt64
  totalErrors : UInt64
  totalLateDuplicates : UInt64
  deriving Inhabited

def SourceRacer.init (cfg : RacerConfig) : SourceRacer :=
  { cfg := cfg,
    sources := #[
      SourceStats.init .publicBucket cfg,
      SourceStats.init .s3Archive cfg,
      SourceStats.init .grpcSubscribe cfg,
      SourceStats.init .p2pAnemo cfg
    ],
    slots := #[],
    totalWins := 0,
    totalRejections := 0,
    totalErrors := 0,
    totalLateDuplicates := 0 }

def SourceRacer.getStats (r : SourceRacer) (k : SourceKind) : SourceStats :=
  let idx := k.toNat
  if idx < r.sources.size then r.sources[idx]! else SourceStats.init k r.cfg

def SourceRacer.setStats (r : SourceRacer) (k : SourceKind) (st : SourceStats) : SourceRacer :=
  let idx := k.toNat
  if idx < r.sources.size then { r with sources := r.sources.set! idx st } else r

def SourceRacer.setEnabled (r : SourceRacer) (k : SourceKind) (en : Bool) : SourceRacer :=
  let st := r.getStats k
  r.setStats k { st with enabled := en }

/-- Ordering comparator for race fanout: lower EWMA latency first, then lower priority,
then lower `SourceKind.toNat`. -/
def statsBetter (a b : SourceStats) : Bool :=
  if a.ewmaLatencyUs < b.ewmaLatencyUs then true
  else if a.ewmaLatencyUs > b.ewmaLatencyUs then false
  else if a.priority < b.priority then true
  else if a.priority > b.priority then false
  else a.kind.toNat < b.kind.toNat

def insertStatsSorted (arr : Array SourceStats) (x : SourceStats) : Array SourceStats := Id.run do
  let mut out : Array SourceStats := Array.emptyWithCapacity (arr.size + 1)
  let mut placed := false
  for cur in arr do
    if !placed && statsBetter x cur then
      out := out.push x
      placed := true
    out := out.push cur
  if !placed then
    out := out.push x
  return out

/-- Selects eligible healthy sources at `nowMs`, sorted ascending by EWMA latency and priority,
capped by `cfg.maxFanout`. -/
def SourceRacer.selectRaceOrder (r : SourceRacer) (nowMs : UInt64) : Array SourceKind := Id.run do
  let mut sorted : Array SourceStats := #[]
  for st in r.sources do
    if st.isHealthy nowMs then
      sorted := insertStatsSorted sorted st
  let limit := if r.cfg.maxFanout < sorted.size then r.cfg.maxFanout else sorted.size
  let mut out : Array SourceKind := Array.emptyWithCapacity limit
  for i in [0:limit] do
    out := out.push sorted[i]!.kind
  return out

def upsertSlot (slots : Array RaceSlot) (slot : RaceSlot) : Array RaceSlot := Id.run do
  let mut out : Array RaceSlot := Array.emptyWithCapacity (slots.size + 1)
  let mut found := false
  for s in slots do
    if s.seq == slot.seq then
      out := out.push slot
      found := true
    else
      out := out.push s
  if !found then
    out := out.push slot
  return out

def SourceRacer.findSlot (r : SourceRacer) (seq : UInt64) : Option RaceSlot := Id.run do
  for s in r.slots do
    if s.seq == seq then
      return some s
  return none

/-- Opens a concurrent race slot for checkpoint `seq` across all eligible healthy sources
ordered by EWMA latency. -/
def SourceRacer.startRace (r : SourceRacer) (seq : UInt64) (nowMs : UInt64) : SourceRacer × RaceSlot :=
  let order := r.selectRaceOrder nowMs
  let st : RaceStatus := if order.size == 0 then .exhausted else .openSlot
  let slot : RaceSlot :=
    { seq := seq,
      status := st,
      inFlight := order,
      failedSources := #[],
      invalidSources := #[],
      winner := none,
      startedAtMs := nowMs }
  ({ r with slots := upsertSlot r.slots slot }, slot)

/-- Processes a candidate checkpoint blob from `src` for `slot`, gated by `verified`.
* `verified = true` on an open slot: `src` wins, closes `slot`, updates `src` EWMA & `okCount`.
* `verified = false` on an open slot: penalizes ONLY `src` (`invalidCount += 1`, exponential
  backoff), leaves `slot` open with `winner = none` and leaves all other sources untouched.
* Late reply after `slot` is already `.won`: ignored safely (`ignoredAlreadyWon`). -/
def SourceRacer.onCandidate (r : SourceRacer) (slot : RaceSlot) (src : SourceKind)
    (blob : ByteArray) (verified : Bool) (latencyUs nowMs : UInt64) :
    SourceRacer × RaceSlot × CandidateOutcome :=
  let (slot', outcome) := applySlotCandidate slot src blob verified latencyUs nowMs
  match outcome with
  | .accepted _ =>
    let st := (r.getStats src).recordSuccess r.cfg latencyUs
    let r1 := r.setStats src st
    let r2 : SourceRacer :=
      { r1 with
        slots := upsertSlot r1.slots slot',
        totalWins := satAdd64 r1.totalWins 1 }
    (r2, slot', outcome)
  | .rejectedInvalid =>
    let st := (r.getStats src).recordInvalid r.cfg nowMs
    let r1 := r.setStats src st
    let r2 : SourceRacer :=
      { r1 with
        slots := upsertSlot r1.slots slot',
        totalRejections := satAdd64 r1.totalRejections 1 }
    (r2, slot', outcome)
  | .ignoredAlreadyWon =>
    let r1 : SourceRacer := { r with totalLateDuplicates := satAdd64 r.totalLateDuplicates 1 }
    (r1, slot', outcome)
  | .ignoredClosed =>
    (r, slot', outcome)

/-- Full cryptographic checkpoint verification gate: verifies `blob` against `committee` and
`prev` using `Sui.verifyCheckpointBls`, AND checks that the decoded summary sequence number
matches `expectedSeq`. -/
def verifyCandidateBlobBls (committee : PreparedCommittee) (expectedSeq : UInt64)
    (blob : ByteArray) (prev : Option Prev) : Bool :=
  let ixr := Sui.index blob
  if ixr.err != 0 then false
  else
    let sum := Sui.Summary.parse blob ixr.idx.summary
    if !sum.ok || sum.sequenceNumber != expectedSeq then false
    else (Sui.verifyCheckpointBls committee blob prev).isOk

/-- Processes a candidate blob by running real BLS12-381 checkpoint verification
(`Sui.verifyCheckpointBls`) and sequence-number matching before delegating to `onCandidate`. -/
def SourceRacer.onCandidateBls (r : SourceRacer) (slot : RaceSlot) (src : SourceKind)
    (blob : ByteArray) (committee : PreparedCommittee) (prev : Option Prev)
    (latencyUs nowMs : UInt64) : SourceRacer × RaceSlot × CandidateOutcome :=
  let ok := verifyCandidateBlobBls committee slot.seq blob prev
  r.onCandidate slot src blob ok latencyUs nowMs

/-- Records a transport/network fetch error from `src` for `slot`, penalizing ONLY `src`
and keeping `slot` open as long as other sources remain in flight. -/
def SourceRacer.onSourceError (r : SourceRacer) (slot : RaceSlot) (src : SourceKind)
    (nowMs : UInt64) : SourceRacer × RaceSlot :=
  let st := (r.getStats src).recordError r.cfg nowMs
  let r1 := r.setStats src st
  let r2 : SourceRacer := { r1 with totalErrors := satAdd64 r1.totalErrors 1 }
  match slot.status with
  | .openSlot =>
    let rem := removeSource slot.inFlight src
    let nextStatus : RaceStatus := if rem.size == 0 then .exhausted else .openSlot
    let slot' : RaceSlot :=
      { slot with
        status := nextStatus,
        inFlight := rem,
        failedSources := appendSourceUnique slot.failedSources src }
    ({ r2 with slots := upsertSlot r2.slots slot' }, slot')
  | _ => (r2, slot)

end SourceRacer
end Sui
