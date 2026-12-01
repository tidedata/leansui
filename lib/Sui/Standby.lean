import Fast
import Crypto.Blake2b

/-!
# Hot-Standby High-Availability Lease & Split-Brain-Free Failover (`Sui.Standby`)

Pure-Lean 4 implementation matching `zui/src/standby/` (`lease.zig`, `watch.zig`, `main.zig`):
provides compare-and-swap lease management with strictly monotonic fencing tokens, heartbeat
health monitoring, quorum-gated standby promotion (`standby → candidate → primary`), automatic
demotion on lease expiry or missed renewal (`primary → standby`), and zero-downtime graceful
handoff (`requestHandoff`, `completeHandoff`).

## Split-Brain Prevention Invariants
1. **Lease Mutual Exclusion**: whenever an active lease exists at `nowMs` (`nowMs < expiresAtMs`),
   `LeaseStore.tryAcquire` strictly rejects every acquisition attempt and leaves `LeaseStore`
   completely unchanged — at most ONE node holds an active lease at any timestamp.
2. **Strict Fencing-Token Monotonicity**: `highestFencingToken` is monotonically non-decreasing
   across all operations (`tryAcquire`, `tryRenew`, `release`, `requestHandoff`, `completeHandoff`),
   and every successful takeover (`tryAcquire` after expiry/release or `completeHandoff`) strictly
   increments `fencingToken` (`new.fencingToken = old.highestFencingToken + 1`).
3. **Permanent Stale-Primary Fencing**: `validateFencingToken` and `validateFencingAction` strictly
   reject every stale token `< highestFencingToken`; because `highestFencingToken` never decreases,
   a superseded primary's fencing token is rejected forever.
-/

namespace Sui
namespace Standby

-- ============================================================================
-- Arithmetic & Identity Helpers
-- ============================================================================

/-- Saturating `UInt64` addition (never wraps on overflow). -/
@[inline] def satAdd64 (a b : UInt64) : UInt64 :=
  if a > 0xFFFFFFFFFFFFFFFF - b then 0xFFFFFFFFFFFFFFFF else a + b

/-- Deterministic non-zero 64-bit node/holder ID derived from `name` (matching `lease.zig`). -/
def holderIdOfName (name : String) : UInt64 :=
  let h := Blake2b.hash256 name.toUTF8
  let v := Fast.le64 h 0
  if v == 0 then 1 else v

-- ============================================================================
-- 1. Node Role & Lease Model
-- ============================================================================

inductive NodeRole where
  | standby
  | candidate
  | primary
  deriving Inhabited

def NodeRole.eq (a b : NodeRole) : Bool :=
  match a, b with
  | .standby, .standby => true
  | .candidate, .candidate => true
  | .primary, .primary => true
  | _, _ => false

def NodeRole.name (r : NodeRole) : String :=
  match r with
  | .standby => "standby"
  | .candidate => "candidate"
  | .primary => "primary"

structure Lease where
  holderId : UInt64
  fencingToken : UInt64
  acquiredAtMs : UInt64
  expiresAtMs : UInt64
  deriving Inhabited

/-- A lease is active at `nowMs` iff it has a non-zero holder and `nowMs < expiresAtMs`. -/
def Lease.isActiveAt (l : Lease) (nowMs : UInt64) : Bool :=
  l.holderId != 0 && nowMs < l.expiresAtMs

/-- A lease is expired at `nowMs` iff its holder is 0 or `nowMs >= expiresAtMs`. -/
def Lease.isExpiredAt (l : Lease) (nowMs : UInt64) : Bool :=
  l.holderId == 0 || nowMs >= l.expiresAtMs

-- ============================================================================
-- 2. Compare-and-Swap Lease Store with Monotonic Fencing Tokens
-- ============================================================================

inductive LeaseOpResult where
  | acquired (lease : Lease)
  | renewed (lease : Lease)
  | released (fencingToken : UInt64)
  | handedOff (lease : Lease)
  | rejectedActiveLease (holderId : UInt64) (expiresAtMs : UInt64)
  | rejectedInvalidParams
  | rejectedNotHolder
  | rejectedExpired
  | rejectedStaleToken (currentToken : UInt64)
  | rejectedNoHandoff
  | rejectedOverflow
  deriving Inhabited

structure LeaseStore where
  current : Option Lease
  /-- Monotonically non-decreasing highest fencing token ever issued (starts at 0). -/
  highestFencingToken : UInt64
  /-- Pending graceful handoff target node ID (`0` = none). -/
  handoffTarget : UInt64
  /-- Maximum permitted single lease duration in ms. -/
  maxLeaseMs : UInt64
  deriving Inhabited

def LeaseStore.init (maxLeaseMs : UInt64) : LeaseStore :=
  { current := none,
    highestFencingToken := 0,
    handoffTarget := 0,
    maxLeaseMs := maxLeaseMs }

/-- Returns the current highest fencing token issued by the store. -/
def LeaseStore.currentFencingToken (s : LeaseStore) : UInt64 :=
  s.highestFencingToken

/-- Validates a fencing token against the store's high-water mark: strictly rejects 0
and any stale token `< s.highestFencingToken`. -/
def LeaseStore.validateFencingToken (s : LeaseStore) (token : UInt64) : Bool :=
  token != 0 && token >= s.highestFencingToken

/-- Full write/serve authorization gate: checks that `token` is not stale AND `holderId`
currently holds an unexpired lease at `nowMs` with exactly `token`. -/
def LeaseStore.validateFencingAction (s : LeaseStore) (holderId token nowMs : UInt64) : Bool :=
  if !s.validateFencingToken token then false
  else
    match s.current with
    | none => false
    | some l =>
      l.holderId == holderId && l.fencingToken == token && l.isActiveAt nowMs

/-- Internal helper granting a brand-new lease after confirming no active lease blocks it. -/
def grantNewLease (s : LeaseStore) (nodeId leaseMs nowMs : UInt64) :
    LeaseStore × LeaseOpResult :=
  if nodeId == 0 || leaseMs == 0 || leaseMs > s.maxLeaseMs then
    (s, .rejectedInvalidParams)
  else if 0xFFFFFFFFFFFFFFFF - nowMs < leaseMs || s.highestFencingToken == 0xFFFFFFFFFFFFFFFF then
    (s, .rejectedOverflow)
  else
    let newToken := s.highestFencingToken + 1
    let newLease : Lease :=
      { holderId := nodeId,
        fencingToken := newToken,
        acquiredAtMs := nowMs,
        expiresAtMs := nowMs + leaseMs }
    let s' : LeaseStore :=
      { s with
        current := some newLease,
        highestFencingToken := newToken,
        handoffTarget := 0 }
    (s', .acquired newLease)

/-- Compare-and-swap lease acquisition:
* If an active lease exists at `nowMs` (`nowMs < expiresAtMs`), STRICTLY FAILS with
  `rejectedActiveLease` and leaves `s` unchanged (guarantees mutual exclusion).
* If no lease is held or the previous lease has expired (`nowMs >= expiresAtMs`),
  atomically grants a new lease with strictly incremented `fencingToken = highestFencingToken + 1`. -/
def LeaseStore.tryAcquire (s : LeaseStore) (nodeId leaseMs nowMs : UInt64) :
    LeaseStore × LeaseOpResult :=
  match s.current with
  | some l =>
    if l.isActiveAt nowMs then
      (s, .rejectedActiveLease l.holderId l.expiresAtMs)
    else
      grantNewLease s nodeId leaseMs nowMs
  | none =>
    grantNewLease s nodeId leaseMs nowMs

/-- Compare-and-swap lease renewal for the active primary holding `token`.
Extends `expiresAtMs` without changing `holderId` or `fencingToken`. -/
def LeaseStore.tryRenew (s : LeaseStore) (nodeId token leaseMs nowMs : UInt64) :
    LeaseStore × LeaseOpResult :=
  if nodeId == 0 || leaseMs == 0 || leaseMs > s.maxLeaseMs then
    (s, .rejectedInvalidParams)
  else if 0xFFFFFFFFFFFFFFFF - nowMs < leaseMs then
    (s, .rejectedOverflow)
  else
    match s.current with
    | none => (s, .rejectedNotHolder)
    | some l =>
      if l.holderId != nodeId then
        (s, .rejectedNotHolder)
      else if l.fencingToken != token || token < s.highestFencingToken then
        (s, .rejectedStaleToken s.highestFencingToken)
      else if !l.isActiveAt nowMs then
        (s, .rejectedExpired)
      else
        let candidateExp := nowMs + leaseMs
        let newExp := if candidateExp >= l.expiresAtMs then candidateExp else l.expiresAtMs
        let l' : Lease := { l with expiresAtMs := newExp }
        ({ s with current := some l' }, .renewed l')

/-- Graceful lease release by the current holder of `token`. Clears `current := none`
while preserving `highestFencingToken` so the next acquisition still strictly increments it. -/
def LeaseStore.release (s : LeaseStore) (nodeId token : UInt64) :
    LeaseStore × LeaseOpResult :=
  match s.current with
  | none => (s, .rejectedNotHolder)
  | some l =>
    if l.holderId != nodeId then
      (s, .rejectedNotHolder)
    else if l.fencingToken != token then
      (s, .rejectedStaleToken s.highestFencingToken)
    else
      ({ s with current := none, handoffTarget := 0 }, .released token)

/-- Step 1 of zero-downtime graceful handoff: active primary `fromId` authorizes standby `toId`
to take over leadership while `fromId` remains active until `completeHandoff`. -/
def LeaseStore.requestHandoff (s : LeaseStore) (fromId token toId nowMs : UInt64) :
    LeaseStore × Bool :=
  if toId == 0 || toId == fromId then
    (s, false)
  else if !s.validateFencingAction fromId token nowMs then
    (s, false)
  else
    ({ s with handoffTarget := toId }, true)

/-- Step 2 of zero-downtime graceful handoff: authorized standby `toId` atomically receives
a fresh lease with strictly incremented `fencingToken = highestFencingToken + 1`, immediately
fencing off the previous primary without any unowned gap. -/
def LeaseStore.completeHandoff (s : LeaseStore) (toId leaseMs nowMs : UInt64) :
    LeaseStore × LeaseOpResult :=
  if toId == 0 || leaseMs == 0 || leaseMs > s.maxLeaseMs then
    (s, .rejectedInvalidParams)
  else if 0xFFFFFFFFFFFFFFFF - nowMs < leaseMs || s.highestFencingToken == 0xFFFFFFFFFFFFFFFF then
    (s, .rejectedOverflow)
  else if s.handoffTarget != toId then
    (s, .rejectedNoHandoff)
  else
    match s.current with
    | none => (s, .rejectedNoHandoff)
    | some l =>
      if l.holderId == toId then
        (s, .rejectedNoHandoff)
      else
        let newToken := s.highestFencingToken + 1
        let newLease : Lease :=
          { holderId := toId,
            fencingToken := newToken,
            acquiredAtMs := nowMs,
            expiresAtMs := nowMs + leaseMs }
        let s' : LeaseStore :=
          { s with
            current := some newLease,
            highestFencingToken := newToken,
            handoffTarget := 0 }
        (s', .handedOff newLease)

-- ============================================================================
-- 3. Heartbeat Health Watch & Standby Failover Controller (`watch.zig`, `main.zig`)
-- ============================================================================

structure WatchConfig where
  /-- Interval after which an unanswered heartbeat counts as missed. -/
  heartbeatTimeoutMs : UInt64
  /-- Consecutive missed heartbeats required before declaring primary unhealthy. -/
  missedHeartbeatThreshold : UInt64
  /-- Quorum votes (acceptors/witnesses) required to promote to primary. -/
  quorumSize : Nat
  /-- Maximum checkpoint lag behind last seen primary tip allowed for promotion. -/
  maxLagCheckpoints : UInt64
  /-- Lease duration requested on acquisition/renewal. -/
  leaseDurationMs : UInt64
  /-- Renew proactively when remaining lease time ≤ `renewMarginMs`. -/
  renewMarginMs : UInt64
  deriving Inhabited

def WatchConfig.default : WatchConfig :=
  { heartbeatTimeoutMs := 1000,
    missedHeartbeatThreshold := 3,
    quorumSize := 2,
    maxLagCheckpoints := 50,
    leaseDurationMs := 6000,
    renewMarginMs := 2000 }

structure WatchState where
  lastPrimaryHeartbeatMs : UInt64
  missedHeartbeats : UInt64
  primaryHealthy : Bool
  primaryTipSeq : UInt64
  localTipSeq : UInt64
  localHealthy : Bool
  quorumVotes : Nat
  deriving Inhabited

def WatchState.init (nowMs : UInt64) (quorumVotes : Nat) : WatchState :=
  { lastPrimaryHeartbeatMs := nowMs,
    missedHeartbeats := 0,
    primaryHealthy := true,
    primaryTipSeq := 0,
    localTipSeq := 0,
    localHealthy := true,
    quorumVotes := quorumVotes }

/-- Records a fresh heartbeat from the active primary, resetting missed-heartbeat counters. -/
def WatchState.recordHeartbeat (w : WatchState) (primaryTipSeq nowMs : UInt64) : WatchState :=
  { w with
    lastPrimaryHeartbeatMs := nowMs,
    missedHeartbeats := 0,
    primaryHealthy := true,
    primaryTipSeq := if primaryTipSeq >= w.primaryTipSeq then primaryTipSeq else w.primaryTipSeq }

/-- Updates local node health, applied checkpoint tip, and current acceptor quorum vote count. -/
def WatchState.updateLocalHealth (w : WatchState) (localTipSeq : UInt64)
    (localHealthy : Bool) (quorumVotes : Nat) : WatchState :=
  { w with
    localTipSeq := localTipSeq,
    localHealthy := localHealthy,
    quorumVotes := quorumVotes }

/-- Evaluates heartbeat timeout at `nowMs`, incrementing `missedHeartbeats` when the primary
has been silent for at least `cfg.heartbeatTimeoutMs`. -/
def WatchState.evaluateHeartbeat (w : WatchState) (cfg : WatchConfig) (nowMs : UInt64) : WatchState :=
  if nowMs >= w.lastPrimaryHeartbeatMs && nowMs - w.lastPrimaryHeartbeatMs >= cfg.heartbeatTimeoutMs then
    let missed := satAdd64 w.missedHeartbeats 1
    let healthy := missed < cfg.missedHeartbeatThreshold
    { w with
      missedHeartbeats := missed,
      primaryHealthy := healthy }
  else
    w

/-- True when the local standby is healthy, has witness quorum, is caught up within
`maxLagCheckpoints`, and has observed at least `missedHeartbeatThreshold` missed heartbeats. -/
def WatchState.canPromote (w : WatchState) (cfg : WatchConfig) : Bool :=
  let lagOk :=
    if w.primaryTipSeq <= w.localTipSeq then true
    else w.primaryTipSeq - w.localTipSeq <= cfg.maxLagCheckpoints
  w.localHealthy
    && !w.primaryHealthy
    && w.missedHeartbeats >= cfg.missedHeartbeatThreshold
    && w.quorumVotes >= cfg.quorumSize
    && lagOk

inductive StandbyEvent where
  | none
  | becameCandidate
  | promoted (fencingToken : UInt64)
  | renewed (fencingToken : UInt64)
  | demoted
  | handoffRequested (targetId : UInt64)
  | handoffCompleted (fencingToken : UInt64)
  deriving Inhabited

structure StandbyController where
  nodeId : UInt64
  role : NodeRole
  cfg : WatchConfig
  watch : WatchState
  heldToken : UInt64
  leaseExpiresAtMs : UInt64
  deriving Inhabited

def StandbyController.init (nodeId : UInt64) (cfg : WatchConfig)
    (nowMs : UInt64) (quorumVotes : Nat) : StandbyController :=
  { nodeId := nodeId,
    role := .standby,
    cfg := cfg,
    watch := WatchState.init nowMs quorumVotes,
    heldToken := 0,
    leaseExpiresAtMs := 0 }

def StandbyController.isServing (c : StandbyController) (store : LeaseStore) (nowMs : UInt64) : Bool :=
  NodeRole.eq c.role .primary && store.validateFencingAction c.nodeId c.heldToken nowMs

def StandbyController.recordHeartbeat (c : StandbyController) (primaryTipSeq nowMs : UInt64) :
    StandbyController :=
  let w' := c.watch.recordHeartbeat primaryTipSeq nowMs
  match c.role with
  | .candidate => { c with role := .standby, watch := w' }
  | _ => { c with watch := w' }

def StandbyController.updateLocalHealth (c : StandbyController) (localTipSeq : UInt64)
    (localHealthy : Bool) (quorumVotes : Nat) : StandbyController :=
  { c with watch := c.watch.updateLocalHealth localTipSeq localHealthy quorumVotes }

/-- Periodic state-machine tick for a node in the hot-standby cluster:
* `primary`: validates lease & local health; renews inside `renewMarginMs`; automatically demotes
  to `standby` on lease expiry, lost quorum, local unhealthiness, or failed renewal.
* `standby`: checks heartbeat timeouts; promotes to `candidate` once `canPromote` holds.
* `candidate`: attempts `store.tryAcquire`; promotes to `primary` upon winning a lease, or steps
  back to `standby` if local health/quorum is lost. -/
def StandbyController.tick (c : StandbyController) (store : LeaseStore) (nowMs : UInt64) :
    StandbyController × LeaseStore × StandbyEvent :=
  match c.role with
  | .primary =>
    let healthyAndQuorum := c.watch.localHealthy && c.watch.quorumVotes >= c.cfg.quorumSize
    let leaseValid := nowMs < c.leaseExpiresAtMs && store.validateFencingAction c.nodeId c.heldToken nowMs
    if !healthyAndQuorum || !leaseValid then
      let (store1, _) :=
        if !healthyAndQuorum then store.release c.nodeId c.heldToken else (store, .rejectedNotHolder)
      let c' : StandbyController :=
        { c with
          role := .standby,
          heldToken := 0,
          leaseExpiresAtMs := 0 }
      (c', store1, .demoted)
    else
      let remaining := c.leaseExpiresAtMs - nowMs
      if remaining <= c.cfg.renewMarginMs then
        let (store1, res) := store.tryRenew c.nodeId c.heldToken c.cfg.leaseDurationMs nowMs
        match res with
        | .renewed l =>
          let c' : StandbyController := { c with leaseExpiresAtMs := l.expiresAtMs }
          (c', store1, .renewed l.fencingToken)
        | _ =>
          let c' : StandbyController :=
            { c with
              role := .standby,
              heldToken := 0,
              leaseExpiresAtMs := 0 }
          (c', store1, .demoted)
      else
        (c, store, .none)
  | .standby =>
    let w' := c.watch.evaluateHeartbeat c.cfg nowMs
    if w'.canPromote c.cfg then
      ({ c with role := .candidate, watch := w' }, store, .becameCandidate)
    else
      ({ c with watch := w' }, store, .none)
  | .candidate =>
    if !c.watch.localHealthy || c.watch.quorumVotes < c.cfg.quorumSize then
      ({ c with role := .standby }, store, .demoted)
    else
      let (store1, res) := store.tryAcquire c.nodeId c.cfg.leaseDurationMs nowMs
      match res with
      | .acquired l =>
        let c' : StandbyController :=
          { c with
            role := .primary,
            heldToken := l.fencingToken,
            leaseExpiresAtMs := l.expiresAtMs }
        (c', store1, .promoted l.fencingToken)
      | _ =>
        (c, store1, .none)

/-- Initiates a zero-downtime graceful handoff from an active primary to `targetId`. -/
def StandbyController.requestHandoff (c : StandbyController) (store : LeaseStore)
    (targetId nowMs : UInt64) : StandbyController × LeaseStore × StandbyEvent :=
  match c.role with
  | .primary =>
    let (store1, ok) := store.requestHandoff c.nodeId c.heldToken targetId nowMs
    if ok then (c, store1, .handoffRequested targetId) else (c, store1, .none)
  | _ => (c, store, .none)

/-- Completes a graceful handoff on the target standby node, atomically promoting it to
`primary` with a strictly incremented fencing token. -/
def StandbyController.completeHandoff (c : StandbyController) (store : LeaseStore)
    (nowMs : UInt64) : StandbyController × LeaseStore × StandbyEvent :=
  if !c.watch.localHealthy || c.watch.quorumVotes < c.cfg.quorumSize then
    (c, store, .none)
  else
    let (store1, res) := store.completeHandoff c.nodeId c.cfg.leaseDurationMs nowMs
    match res with
    | .handedOff l =>
      let c' : StandbyController :=
        { c with
          role := .primary,
          heldToken := l.fencingToken,
          leaseExpiresAtMs := l.expiresAtMs }
      (c', store1, .handoffCompleted l.fencingToken)
    | _ => (c, store1, .none)

end Standby
end Sui
