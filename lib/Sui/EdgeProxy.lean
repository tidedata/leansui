import Fast
import Crypto.Blake2b

/-!
# Edge Reverse Proxy, In-Flight Request Coalescer, Backup Fallback & Rate-Limit Gate (`Sui.EdgeProxy`)

Pure-Lean 4 implementation matching `zui/src/edge/` (`route.zig`, `fallback.zig`, `inflight.zig`,
`forward.zig`, `gate/gate.zig`, `gate/meter.zig`, `certs.zig`):

* **Route Classifier (`RouteClass`, `RoutePolicy`, `classifyRoute`)**: classifies both Sui gRPC
  `sui.rpc.v2.*` paths and JSON-RPC methods into `readState`, `readLedger`, `subscribe`,
  `simulate`, `executeTx`, `admin`, or `unknown`, attaching deterministic `cacheable`,
  `coalesceable`, `streaming`, `mutating`, and unit-cost flags (`executeTx` is NEVER coalesced).
* **In-Flight Request Coalescer (`InflightTable`)**: deduplicates concurrent identical cacheable
  read requests by a domain-separated 32-byte BLAKE2b request key while strictly bounding
  `entries.size ≤ maxEntries` and `waiters.size ≤ maxWaitersPerKey`, and unconditionally
  bypassing non-coalesceable/mutating routes.
* **Upstream Pool & Automatic Fallback (`UpstreamPool`)**: round-robins healthy primary
  (`lean-sui`) upstreams with circuit-breaker failure thresholds, automatically falling back to
  healthy standby/backup (`sui-node`) upstreams whenever primaries are unavailable or return
  retriable `5xx`/`UNAVAILABLE` statuses, and tracks fallback ratio in basis points.
* **Token-Bucket Rate-Limit / Quota Gate (`TokenBucket`, `EdgeGate`)**: deterministic integer
  token-bucket metering guaranteeing tokens never underflow and never exceed `capacity`.
* **TLS Certificate Hot-Reload (`CertSlot`)**: strictly monotonic generation counter preventing
  certificate rollback or replay.
-/

namespace Sui
namespace EdgeProxy

-- ============================================================================
-- Arithmetic Helpers
-- ============================================================================

/-- Saturating `UInt64` addition (never wraps on overflow). -/
@[inline] def satAdd64 (a b : UInt64) : UInt64 :=
  if a > 0xFFFFFFFFFFFFFFFF - b then 0xFFFFFFFFFFFFFFFF else a + b

-- ============================================================================
-- 1. Route Classifier (`zui/src/edge/route.zig`)
-- ============================================================================

inductive RouteClass where
  | readState
  | readLedger
  | subscribe
  | simulate
  | executeTx
  | admin
  | unknown
  deriving Inhabited

def RouteClass.toNat (c : RouteClass) : Nat :=
  match c with
  | .readState => 0
  | .readLedger => 1
  | .subscribe => 2
  | .simulate => 3
  | .executeTx => 4
  | .admin => 5
  | .unknown => 6

def RouteClass.eq (a b : RouteClass) : Bool :=
  a.toNat == b.toNat

def RouteClass.name (c : RouteClass) : String :=
  match c with
  | .readState => "read_state"
  | .readLedger => "read_ledger"
  | .subscribe => "subscribe"
  | .simulate => "simulate"
  | .executeTx => "execute_tx"
  | .admin => "admin"
  | .unknown => "unknown"

structure RoutePolicy where
  routeClass : RouteClass
  cacheable : Bool
  coalesceable : Bool
  streaming : Bool
  mutating : Bool
  defaultCost : UInt64
  deriving Inhabited

/-- Policy table by `RouteClass`. Mutations (`executeTx`), simulations, subscriptions, admin,
and unknown routes are NEVER coalesceable or cacheable. -/
def policyOfClass (rc : RouteClass) : RoutePolicy :=
  match rc with
  | .readState =>
    { routeClass := .readState,
      cacheable := true,
      coalesceable := true,
      streaming := false,
      mutating := false,
      defaultCost := 1 }
  | .readLedger =>
    { routeClass := .readLedger,
      cacheable := true,
      coalesceable := true,
      streaming := false,
      mutating := false,
      defaultCost := 1 }
  | .subscribe =>
    { routeClass := .subscribe,
      cacheable := false,
      coalesceable := false,
      streaming := true,
      mutating := false,
      defaultCost := 5 }
  | .simulate =>
    { routeClass := .simulate,
      cacheable := false,
      coalesceable := false,
      streaming := false,
      mutating := false,
      defaultCost := 5 }
  | .executeTx =>
    { routeClass := .executeTx,
      cacheable := false,
      coalesceable := false,
      streaming := false,
      mutating := true,
      defaultCost := 10 }
  | .admin =>
    { routeClass := .admin,
      cacheable := false,
      coalesceable := false,
      streaming := false,
      mutating := false,
      defaultCost := 1 }
  | .unknown =>
    { routeClass := .unknown,
      cacheable := false,
      coalesceable := false,
      streaming := false,
      mutating := false,
      defaultCost := 1 }

/-- Classifies a Sui gRPC `sui.rpc.v2.*` path or JSON-RPC method name into its `RouteClass`. -/
def classifyRouteClass (pathOrMethod : String) : RouteClass :=
  -- Transaction Execution (mutations — NEVER coalesced)
  if pathOrMethod == "/sui.rpc.v2.TransactionExecutionService/ExecuteTransaction"
      || pathOrMethod == "sui_executeTransactionBlock"
      || pathOrMethod == "sui_executeTransaction" then
    .executeTx
  -- Simulation / Dry-Run
  else if pathOrMethod == "/sui.rpc.v2.TransactionExecutionService/SimulateTransaction"
      || pathOrMethod == "sui_dryRunTransactionBlock"
      || pathOrMethod == "sui_devInspectTransactionBlock" then
    .simulate
  -- Subscriptions / Server Streams
  else if pathOrMethod == "/sui.rpc.v2.SubscriptionService/SubscribeCheckpoints"
      || pathOrMethod == "/sui.rpc.v2.SubscriptionService/SubscribeTransactions"
      || pathOrMethod == "/sui.rpc.v2.SubscriptionService/SubscribeEvents"
      || pathOrMethod == "suix_subscribeEvent"
      || pathOrMethod == "suix_subscribeTransaction" then
    .subscribe
  -- Ledger Reads (immutable/checkpointed history, objects, transactions, proofs)
  else if pathOrMethod == "/sui.rpc.v2.LedgerService/GetServiceInfo"
      || pathOrMethod == "/sui.rpc.v2.LedgerService/GetObject"
      || pathOrMethod == "/sui.rpc.v2.LedgerService/BatchGetObjects"
      || pathOrMethod == "/sui.rpc.v2.LedgerService/GetTransaction"
      || pathOrMethod == "/sui.rpc.v2.LedgerService/BatchGetTransactions"
      || pathOrMethod == "/sui.rpc.v2.LedgerService/GetCheckpoint"
      || pathOrMethod == "/sui.rpc.v2.LedgerService/GetEpoch"
      || pathOrMethod == "/sui.rpc.v2.LedgerService/ListCheckpoints"
      || pathOrMethod == "/sui.rpc.v2.LedgerService/ListTransactions"
      || pathOrMethod == "/sui.rpc.v2.LedgerService/ListEvents"
      || pathOrMethod == "/sui.rpc.v2.SignatureVerificationService/VerifySignature"
      || pathOrMethod == "/sui.rpc.v2alpha.ProofService/GetCheckpointObjectProof"
      || pathOrMethod == "sui_getCheckpoint"
      || pathOrMethod == "sui_getCheckpoints"
      || pathOrMethod == "sui_getLatestCheckpointSequenceNumber"
      || pathOrMethod == "sui_getTotalTransactionBlocks"
      || pathOrMethod == "sui_getTransactionBlock"
      || pathOrMethod == "sui_multiGetTransactionBlocks"
      || pathOrMethod == "sui_getEvents"
      || pathOrMethod == "sui_getChainIdentifier"
      || pathOrMethod == "sui_getProtocolConfig"
      || pathOrMethod == "sui_getObject"
      || pathOrMethod == "sui_multiGetObjects"
      || pathOrMethod == "sui_tryGetPastObject"
      || pathOrMethod == "sui_tryMultiGetPastObjects"
      || pathOrMethod == "sui_getNormalizedMoveModule"
      || pathOrMethod == "sui_getNormalizedMoveModulesByPackage"
      || pathOrMethod == "sui_getNormalizedMoveFunction"
      || pathOrMethod == "sui_getNormalizedMoveStruct"
      || pathOrMethod == "sui_getMoveFunctionArgTypes" then
    .readLedger
  -- State Reads (balances, coins, owned objects, dynamic fields, packages, SuiNS)
  else if pathOrMethod == "/sui.rpc.v2.StateService/ListDynamicFields"
      || pathOrMethod == "/sui.rpc.v2.StateService/ListOwnedObjects"
      || pathOrMethod == "/sui.rpc.v2.StateService/GetCoinInfo"
      || pathOrMethod == "/sui.rpc.v2.StateService/GetBalance"
      || pathOrMethod == "/sui.rpc.v2.StateService/ListBalances"
      || pathOrMethod == "/sui.rpc.v2.MovePackageService/GetPackage"
      || pathOrMethod == "/sui.rpc.v2.MovePackageService/GetDatatype"
      || pathOrMethod == "/sui.rpc.v2.MovePackageService/GetFunction"
      || pathOrMethod == "/sui.rpc.v2.MovePackageService/ListPackageVersions"
      || pathOrMethod == "/sui.rpc.v2.NameService/LookupName"
      || pathOrMethod == "/sui.rpc.v2.NameService/ReverseLookupName"
      || pathOrMethod == "suix_getOwnedObjects"
      || pathOrMethod == "suix_getBalance"
      || pathOrMethod == "suix_getAllBalances"
      || pathOrMethod == "suix_getCoins"
      || pathOrMethod == "suix_getAllCoins"
      || pathOrMethod == "suix_getCoinMetadata"
      || pathOrMethod == "suix_getTotalSupply"
      || pathOrMethod == "suix_getDynamicFields"
      || pathOrMethod == "suix_getDynamicFieldObject"
      || pathOrMethod == "suix_queryTransactionBlocks"
      || pathOrMethod == "suix_queryEvents"
      || pathOrMethod == "suix_getReferenceGasPrice"
      || pathOrMethod == "suix_getLatestSuiSystemState"
      || pathOrMethod == "suix_getValidatorsApy"
      || pathOrMethod == "suix_getStakes"
      || pathOrMethod == "suix_getStakesByIds"
      || pathOrMethod == "suix_getCommitteeInfo"
      || pathOrMethod == "suix_resolveNameServiceAddress"
      || pathOrMethod == "suix_resolveNameServiceNames" then
    .readState
  -- Admin / Health / Reflection
  else if pathOrMethod == "/health"
      || pathOrMethod == "/healthz"
      || pathOrMethod == "/ready"
      || pathOrMethod == "/metrics"
      || pathOrMethod == "/grpc.health.v1.Health/Check"
      || pathOrMethod == "/grpc.health.v1.Health/Watch"
      || pathOrMethod == "/grpc.reflection.v1.ServerReflection/ServerReflectionInfo"
      || pathOrMethod == "/grpc.reflection.v1alpha.ServerReflection/ServerReflectionInfo"
      || pathOrMethod == "rpc.discover" then
    .admin
  else
    .unknown

/-- Classifies a Sui gRPC path or JSON-RPC method into a complete `RoutePolicy`. -/
def classifyRoute (pathOrMethod : String) : RoutePolicy :=
  policyOfClass (classifyRouteClass pathOrMethod)

-- ============================================================================
-- 2. In-Flight Request Coalescer (`zui/src/edge/inflight.zig`)
-- ============================================================================

/-- Domain-separated 32-byte BLAKE2b request deduplication key:
`BLAKE2b-256("EdgeCoalesce::" || len32(method) || method || payload)`. -/
def requestKey (methodPath : String) (payload : ByteArray) : ByteArray :=
  let mb := methodPath.toUTF8
  let pfx := Fast.push32 "EdgeCoalesce::".toUTF8 mb.size.toUInt64
  Blake2b.hash256 (pfx ++ mb ++ payload)

structure InflightEntry where
  key : ByteArray
  waiters : Array UInt64
  startedAtMs : UInt64
  deriving Inhabited

structure InflightTable where
  maxEntries : Nat
  maxWaitersPerKey : Nat
  entries : Array InflightEntry
  totalLeaders : UInt64
  totalCoalesced : UInt64
  totalRejectedFull : UInt64
  deriving Inhabited

def InflightTable.init (maxEntries maxWaitersPerKey : Nat) : InflightTable :=
  { maxEntries := maxEntries,
    maxWaitersPerKey := maxWaitersPerKey,
    entries := #[],
    totalLeaders := 0,
    totalCoalesced := 0,
    totalRejectedFull := 0 }

inductive JoinOutcome where
  | leader (key : ByteArray)
  | joined (key : ByteArray) (waiterCount : Nat)
  | bypassNonCoalesceable
  | tableFull
  | waitersFull
  deriving Inhabited

def InflightTable.findKey (t : InflightTable) (key : ByteArray) : Option Nat := Id.run do
  for i in [0:t.entries.size] do
    if t.entries[i]!.key == key then
      return some i
  return none

/-- Attempts to join or lead an in-flight cacheable read request for `key`.
* Non-coalesceable routes (including ALL `executeTx` mutations) unconditionally return
  `.bypassNonCoalesceable` without touching the table.
* Identical concurrent reads join the active entry up to `maxWaitersPerKey`.
* New keys are inserted up to `maxEntries`. -/
def InflightTable.tryJoin (t : InflightTable) (policy : RoutePolicy) (key : ByteArray)
    (callerId nowMs : UInt64) : InflightTable × JoinOutcome :=
  if !policy.coalesceable then
    (t, .bypassNonCoalesceable)
  else
    match t.findKey key with
    | some idx =>
      if idx < t.entries.size then
        let e := t.entries[idx]!
        if e.waiters.size >= t.maxWaitersPerKey then
          ({ t with totalRejectedFull := satAdd64 t.totalRejectedFull 1 }, .waitersFull)
        else
          let e' : InflightEntry := { e with waiters := e.waiters.push callerId }
          let t' : InflightTable :=
            { t with
              entries := t.entries.set! idx e',
              totalCoalesced := satAdd64 t.totalCoalesced 1 }
          (t', .joined key e'.waiters.size)
      else
        (t, .tableFull)
    | none =>
      if t.maxWaitersPerKey == 0 then
        ({ t with totalRejectedFull := satAdd64 t.totalRejectedFull 1 }, .waitersFull)
      else if t.entries.size >= t.maxEntries then
        ({ t with totalRejectedFull := satAdd64 t.totalRejectedFull 1 }, .tableFull)
      else
        let entry : InflightEntry :=
          { key := key,
            waiters := #[callerId],
            startedAtMs := nowMs }
        let t' : InflightTable :=
          { t with
            entries := t.entries.push entry,
            totalLeaders := satAdd64 t.totalLeaders 1 }
        (t', .leader key)

/-- Completes an in-flight request `key`, removing its entry and returning all waiting caller IDs. -/
def InflightTable.complete (t : InflightTable) (key : ByteArray) : InflightTable × Array UInt64 := Id.run do
  let mut kept : Array InflightEntry := Array.emptyWithCapacity t.entries.size
  let mut waiters : Array UInt64 := #[]
  for e in t.entries do
    if e.key == key then
      for w in e.waiters do
        waiters := waiters.push w
    else
      kept := kept.push e
  return ({ t with entries := kept }, waiters)

-- ============================================================================
-- 3. Upstream Pool & Automatic Fallback Router (`zui/src/edge/fallback.zig`)
-- ============================================================================

inductive UpstreamRole where
  | primary
  | backup
  deriving Inhabited

def UpstreamRole.eq (a b : UpstreamRole) : Bool :=
  match a, b with
  | .primary, .primary => true
  | .backup, .backup => true
  | _, _ => false

structure UpstreamNode where
  id : String
  role : UpstreamRole
  healthy : Bool
  consecutiveFailures : UInt64
  circuitOpenUntilMs : UInt64
  totalRequests : UInt64
  totalFailures : UInt64
  deriving Inhabited

def UpstreamNode.init (id : String) (role : UpstreamRole) : UpstreamNode :=
  { id := id,
    role := role,
    healthy := true,
    consecutiveFailures := 0,
    circuitOpenUntilMs := 0,
    totalRequests := 0,
    totalFailures := 0 }

/-- An upstream is available at `nowMs` iff it is healthy and its circuit-breaker cooldown
has elapsed. -/
def UpstreamNode.isAvailable (u : UpstreamNode) (nowMs : UInt64) : Bool :=
  u.healthy && nowMs >= u.circuitOpenUntilMs

/-- Classifies retriable upstream failures: HTTP 5xx / 429, or gRPC `UNAVAILABLE` (14),
`DEADLINE_EXCEEDED` (4), `RESOURCE_EXHAUSTED` (8), `INTERNAL` (13). -/
def isRetriableStatus (httpStatus grpcCode : UInt32) : Bool :=
  (httpStatus >= 500 && httpStatus < 600)
    || httpStatus == 429
    || grpcCode == 14
    || grpcCode == 4
    || grpcCode == 8
    || grpcCode == 13

structure UpstreamPool where
  upstreams : Array UpstreamNode
  failureThreshold : UInt64
  cooldownMs : UInt64
  nextPrimaryCursor : Nat
  nextBackupCursor : Nat
  primaryHits : UInt64
  backupHits : UInt64
  deriving Inhabited

def UpstreamPool.init (upstreams : Array UpstreamNode) (failureThreshold cooldownMs : UInt64) :
    UpstreamPool :=
  { upstreams := upstreams,
    failureThreshold := if failureThreshold == 0 then 1 else failureThreshold,
    cooldownMs := cooldownMs,
    nextPrimaryCursor := 0,
    nextBackupCursor := 0,
    primaryHits := 0,
    backupHits := 0 }

/-- Bounded round-robin scan for an available upstream of `wantRole`. -/
def pickFromRole (ups : Array UpstreamNode) (wantRole : UpstreamRole)
    (cursor : Nat) (nowMs : UInt64) : Option Nat := Id.run do
  let n := ups.size
  if n == 0 then
    return none
  let base := cursor % n
  for step in [0:n] do
    let idx := (base + step) % n
    let u := ups[idx]!
    if UpstreamRole.eq u.role wantRole && u.isAvailable nowMs then
      return some idx
  return none

/-- Selects an available upstream at `nowMs`: prefers primary (`lean-sui`) upstreams first,
automatically falling back to backup (`sui-node`) upstreams when all primaries are unhealthy
or circuit-open. Never returns an unavailable upstream. -/
def UpstreamPool.pickUpstream (pool : UpstreamPool) (nowMs : UInt64) :
    UpstreamPool × Option (Nat × UpstreamNode) :=
  match pickFromRole pool.upstreams .primary pool.nextPrimaryCursor nowMs with
  | some idx =>
    let u := pool.upstreams[idx]!
    let pool' : UpstreamPool :=
      { pool with
        nextPrimaryCursor := idx + 1,
        primaryHits := satAdd64 pool.primaryHits 1 }
    (pool', some (idx, u))
  | none =>
    match pickFromRole pool.upstreams .backup pool.nextBackupCursor nowMs with
    | some idx =>
      let u := pool.upstreams[idx]!
      let pool' : UpstreamPool :=
        { pool with
          nextBackupCursor := idx + 1,
          backupHits := satAdd64 pool.backupHits 1 }
      (pool', some (idx, u))
    | none =>
      (pool, none)

/-- Records an upstream response outcome for upstream `idx`. Retriable failures increment
`consecutiveFailures` and trip the circuit breaker at `failureThreshold`. -/
def UpstreamPool.onUpstreamResult (pool : UpstreamPool) (idx : Nat)
    (ok retriable : Bool) (nowMs : UInt64) : UpstreamPool :=
  if idx >= pool.upstreams.size then
    pool
  else
    let u := pool.upstreams[idx]!
    let u' : UpstreamNode :=
      if ok then
        { u with
          healthy := true,
          consecutiveFailures := 0,
          circuitOpenUntilMs := 0,
          totalRequests := satAdd64 u.totalRequests 1 }
      else if retriable then
        let fails := satAdd64 u.consecutiveFailures 1
        let tripped := fails >= pool.failureThreshold
        { u with
          healthy := if tripped then false else u.healthy,
          consecutiveFailures := fails,
          circuitOpenUntilMs := if tripped then satAdd64 nowMs pool.cooldownMs else u.circuitOpenUntilMs,
          totalRequests := satAdd64 u.totalRequests 1,
          totalFailures := satAdd64 u.totalFailures 1 }
      else
        { u with totalRequests := satAdd64 u.totalRequests 1 }
    { pool with upstreams := pool.upstreams.set! idx u' }

/-- Records a health-probe result for upstream `idx`, restoring an unhealthy upstream once
its cooldown has elapsed and its probe succeeds. -/
def UpstreamPool.probeRecover (pool : UpstreamPool) (idx : Nat) (probeOk : Bool)
    (nowMs : UInt64) : UpstreamPool :=
  if idx >= pool.upstreams.size then
    pool
  else
    let u := pool.upstreams[idx]!
    if probeOk && nowMs >= u.circuitOpenUntilMs then
      let u' : UpstreamNode :=
        { u with
          healthy := true,
          consecutiveFailures := 0,
          circuitOpenUntilMs := 0 }
      { pool with upstreams := pool.upstreams.set! idx u' }
    else if !probeOk then
      let u' : UpstreamNode :=
        { u with
          healthy := false,
          circuitOpenUntilMs := satAdd64 nowMs pool.cooldownMs }
      { pool with upstreams := pool.upstreams.set! idx u' }
    else
      pool

/-- Fallback ratio in basis points (`0..10000`, where 10000 = 100% backup traffic). -/
def UpstreamPool.fallbackRatioBps (pool : UpstreamPool) : UInt64 :=
  let totalNat : Nat := pool.primaryHits.toNat + pool.backupHits.toNat
  if totalNat == 0 then 0
  else ((pool.backupHits.toNat * 10000) / totalNat).toUInt64

-- ============================================================================
-- 4. Token-Bucket Rate-Limit / Quota Gate (`zui/src/edge/gate/{gate,meter}.zig`)
-- ============================================================================

structure TokenBucket where
  capacity : UInt64
  tokens : UInt64
  refillPerSec : UInt64
  lastRefillMs : UInt64
  deriving Inhabited

def TokenBucket.init (capacity refillPerSec nowMs : UInt64) : TokenBucket :=
  { capacity := capacity,
    tokens := capacity,
    refillPerSec := refillPerSec,
    lastRefillMs := nowMs }

/-- Deterministic integer refill: computes `floor((nowMs - lastRefillMs) * refillPerSec / 1000)`
in overflow-free `Nat` arithmetic and clamps the resulting token count to `capacity`. -/
def TokenBucket.refill (b : TokenBucket) (nowMs : UInt64) : TokenBucket :=
  let cur : UInt64 := if b.tokens <= b.capacity then b.tokens else b.capacity
  if nowMs <= b.lastRefillMs then
    { b with tokens := cur }
  else
    let elapsedMs : Nat := nowMs.toNat - b.lastRefillMs.toNat
    let addedNat : Nat := (elapsedMs * b.refillPerSec.toNat) / 1000
    if addedNat == 0 then
      { b with tokens := cur }
    else
      let sumNat : Nat := cur.toNat + addedNat
      let clampedNat : Nat := if sumNat <= b.capacity.toNat then sumNat else b.capacity.toNat
      { b with
        tokens := clampedNat.toUInt64,
        lastRefillMs := nowMs }

/-- Refills the bucket at `nowMs` and consumes `cost` tokens iff `cost ≤ refilled.tokens`.
Never underflows and never exceeds `capacity`. -/
def TokenBucket.allow (b : TokenBucket) (cost nowMs : UInt64) : TokenBucket × Bool :=
  let r := b.refill nowMs
  if cost <= r.tokens then
    ({ r with tokens := r.tokens - cost }, true)
  else
    (r, false)

structure ClientQuota where
  keyHash : ByteArray
  bucket : TokenBucket
  admitted : UInt64
  limited : UInt64
  unitsConsumed : UInt64
  deriving Inhabited

structure EdgeGate where
  defaultCapacity : UInt64
  defaultRefillPerSec : UInt64
  maxClients : Nat
  clients : Array ClientQuota
  globalBucket : TokenBucket
  totalAdmitted : UInt64
  totalLimited : UInt64
  totalUnitsConsumed : UInt64
  deriving Inhabited

def EdgeGate.init (defaultCapacity defaultRefillPerSec globalCapacity globalRefillPerSec nowMs : UInt64)
    (maxClients : Nat) : EdgeGate :=
  { defaultCapacity := defaultCapacity,
    defaultRefillPerSec := defaultRefillPerSec,
    maxClients := maxClients,
    clients := #[],
    globalBucket := TokenBucket.init globalCapacity globalRefillPerSec nowMs,
    totalAdmitted := 0,
    totalLimited := 0,
    totalUnitsConsumed := 0 }

def findClientIdx (clients : Array ClientQuota) (keyHash : ByteArray) : Option Nat := Id.run do
  for i in [0:clients.size] do
    if clients[i]!.keyHash == keyHash then
      return some i
  return none

def EdgeGate.allowRequest (g : EdgeGate) (clientKey : String) (cost nowMs : UInt64) : EdgeGate × Bool :=
  let kh := Blake2b.hash256 clientKey.toUTF8
  let (gb1, gOk) := g.globalBucket.allow cost nowMs
  if !gOk then
    ({ g with
        globalBucket := gb1,
        totalLimited := satAdd64 g.totalLimited 1 }, false)
  else
    match findClientIdx g.clients kh with
    | some idx =>
      if idx < g.clients.size then
        let cq := g.clients[idx]!
        let (cb1, cOk) := cq.bucket.allow cost nowMs
        if cOk then
          let cq' : ClientQuota :=
            { cq with
              bucket := cb1,
              admitted := satAdd64 cq.admitted 1,
              unitsConsumed := satAdd64 cq.unitsConsumed cost }
          ({ g with
              clients := g.clients.set! idx cq',
              globalBucket := gb1,
              totalAdmitted := satAdd64 g.totalAdmitted 1,
              totalUnitsConsumed := satAdd64 g.totalUnitsConsumed cost }, true)
        else
          -- Client bucket rejected; keep globalBucket uncharged (refilled only)
          let cq' : ClientQuota :=
            { cq with
              bucket := cb1,
              limited := satAdd64 cq.limited 1 }
          ({ g with
              clients := g.clients.set! idx cq',
              globalBucket := g.globalBucket.refill nowMs,
              totalLimited := satAdd64 g.totalLimited 1 }, false)
      else
        ({ g with
            globalBucket := g.globalBucket.refill nowMs,
            totalLimited := satAdd64 g.totalLimited 1 }, false)
    | none =>
      let b0 := TokenBucket.init g.defaultCapacity g.defaultRefillPerSec nowMs
      let (cb1, cOk) := b0.allow cost nowMs
      if cOk then
        let cq : ClientQuota :=
          { keyHash := kh,
            bucket := cb1,
            admitted := 1,
            limited := 0,
            unitsConsumed := cost }
        let clients' :=
          if g.clients.size < g.maxClients then g.clients.push cq else g.clients
        ({ g with
            clients := clients',
            globalBucket := gb1,
            totalAdmitted := satAdd64 g.totalAdmitted 1,
            totalUnitsConsumed := satAdd64 g.totalUnitsConsumed cost }, true)
      else
        ({ g with
            globalBucket := g.globalBucket.refill nowMs,
            totalLimited := satAdd64 g.totalLimited 1 }, false)

-- ============================================================================
-- 5. TLS Certificate Hot-Reload State (`CertSlot`)
-- ============================================================================

structure CertSlot where
  generation : UInt64
  certDigest : ByteArray
  notBeforeMs : UInt64
  notAfterMs : UInt64
  updatedAtMs : UInt64
  deriving Inhabited

def CertSlot.init (certPem : ByteArray) (notBeforeMs notAfterMs nowMs : UInt64) : CertSlot :=
  { generation := 1,
    certDigest := Blake2b.hash256 certPem,
    notBeforeMs := notBeforeMs,
    notAfterMs := notAfterMs,
    updatedAtMs := nowMs }

def CertSlot.isValidAt (slot : CertSlot) (nowMs : UInt64) : Bool :=
  slot.certDigest.size == 32 && nowMs >= slot.notBeforeMs && nowMs < slot.notAfterMs

/-- Atomically hot-reloads a TLS certificate iff `candidateGen > slot.generation`
(strictly preventing rollback/replay), `certPem` is non-empty, and the certificate
validity window covers `nowMs` (`notBeforeMs < notAfterMs` and `nowMs < notAfterMs`). -/
def CertSlot.tryReload (slot : CertSlot) (candidateGen : UInt64) (certPem : ByteArray)
    (notBeforeMs notAfterMs nowMs : UInt64) : CertSlot × Bool :=
  if candidateGen <= slot.generation then
    (slot, false)
  else if certPem.size == 0 then
    (slot, false)
  else if notAfterMs <= notBeforeMs || nowMs >= notAfterMs then
    (slot, false)
  else
    let next : CertSlot :=
      { generation := candidateGen,
        certDigest := Blake2b.hash256 certPem,
        notBeforeMs := notBeforeMs,
        notAfterMs := notAfterMs,
        updatedAtMs := nowMs }
    (next, true)

-- ============================================================================
-- 6. Integrated Edge Reverse Proxy Coordinator
-- ============================================================================

inductive ProxyDecision where
  | forward (upstreamIdx : Nat) (upstream : UpstreamNode) (policy : RoutePolicy) (coalesceKey : Option ByteArray)
  | coalesced (key : ByteArray) (waiterCount : Nat)
  | rateLimited
  | noHealthyUpstream
  | overloaded
  deriving Inhabited

structure EdgeProxy where
  gate : EdgeGate
  inflight : InflightTable
  pool : UpstreamPool
  cert : CertSlot
  deriving Inhabited

/-- End-to-end edge proxy dispatch:
1. Classifies route & cost (`classifyRoute`).
2. Enforces rate-limit/quota gate (`EdgeGate.allowRequest`).
3. Attempts in-flight coalescing for cacheable reads (`InflightTable.tryJoin`, never for `executeTx`).
4. Selects healthy primary (`lean-sui`) or automatic backup (`sui-node`) upstream (`UpstreamPool.pickUpstream`). -/
def EdgeProxy.handleRequest (p : EdgeProxy) (clientKey methodPath : String)
    (payload : ByteArray) (callerId nowMs : UInt64) : EdgeProxy × ProxyDecision :=
  let policy := classifyRoute methodPath
  let (gate1, ok) := p.gate.allowRequest clientKey policy.defaultCost nowMs
  if !ok then
    ({ p with gate := gate1 }, .rateLimited)
  else
    let key := requestKey methodPath payload
    let (inf1, joinRes) := p.inflight.tryJoin policy key callerId nowMs
    match joinRes with
    | .joined k cnt =>
      ({ p with gate := gate1, inflight := inf1 }, .coalesced k cnt)
    | .tableFull =>
      ({ p with gate := gate1, inflight := inf1 }, .overloaded)
    | .waitersFull =>
      ({ p with gate := gate1, inflight := inf1 }, .overloaded)
    | .leader k =>
      let (pool1, picked) := p.pool.pickUpstream nowMs
      match picked with
      | some (idx, u) =>
        ({ p with gate := gate1, inflight := inf1, pool := pool1 },
          .forward idx u policy (some k))
      | none =>
        let (inf2, _) := inf1.complete k
        ({ p with gate := gate1, inflight := inf2, pool := pool1 }, .noHealthyUpstream)
    | .bypassNonCoalesceable =>
      let (pool1, picked) := p.pool.pickUpstream nowMs
      match picked with
      | some (idx, u) =>
        ({ p with gate := gate1, inflight := inf1, pool := pool1 },
          .forward idx u policy none)
      | none =>
        ({ p with gate := gate1, inflight := inf1, pool := pool1 }, .noHealthyUpstream)

end EdgeProxy
end Sui
