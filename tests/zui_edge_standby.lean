import Sui.SourceRacer
import Sui.EdgeProxy
import Sui.Standby
import Sui.ValidatorKeys
import Sui.ValidatorAuthority

/-!
Comprehensive end-to-end native test suite for Workstream G (Wave 3):
1. `Sui.SourceRacer` — 4-way multi-source checkpoint racer (latency ordering, EWMA scoring,
   malicious/corrupted blob rejection without poisoning race slot, honest slower peer winning,
   late duplicate reply ignored, bounded exponential backoff & circuit breaker, and real
   BLS12-381 `Sui.verifyCheckpointBls` integration via `onCandidateBls`).
2. `Sui.EdgeProxy` — route classifier (`sui.rpc.v2.*` & JSON-RPC), mutation non-coalescing,
   in-flight BLAKE2b request coalescer + bounds, primary→backup automatic fallback + recovery,
   token-bucket rate-limit gate, monotonic TLS cert hot-reload, and integrated `EdgeProxy.handleRequest`.
3. `Sui.Standby` — HA lease acquire, strict mutual exclusion while unexpired, renewal,
   strict fencing-token increment on takeover after expiry/release, permanent stale-primary
   rejection, heartbeat watch + quorum promotion (`standby → candidate → primary`),
   auto-demotion (`primary → standby`), and zero-downtime graceful handoff.
-/

open Sui
open Sui.SourceRacer
open Sui.EdgeProxy
open Sui.Standby
open Sui.ValidatorKeys
open Sui.ValidatorAuthority

def check (name : String) (cond : Bool) : IO Bool := do
  if cond then
    IO.println s!"PASS  {name}"
    return true
  else
    IO.println s!"FAIL  {name}"
    return false

def main : IO Unit := do
  let mut allOk := true

  -- ==========================================================================
  -- 1. SourceRacer: 4-Way Multi-Source Checkpoint Racer
  -- ==========================================================================
  let cfg := RacerConfig.default
  let r0 := SourceRacer.init cfg

  -- 1a. Initial 4-way selection follows default priority order
  let ord0 := r0.selectRaceOrder 1000
  let ord0Ok := ord0.size == 4
    && SourceKind.eq ord0[0]! .grpcSubscribe
    && SourceKind.eq ord0[1]! .p2pAnemo
    && SourceKind.eq ord0[2]! .publicBucket
    && SourceKind.eq ord0[3]! .s3Archive
  allOk := (← check "racer_4way_initial_priority_order" ord0Ok) && allOk

  -- 1b. EWMA latency updates dynamically reorder fastest source first
  let rLat1 := r0.setStats .publicBucket ((r0.getStats .publicBucket).recordSuccess cfg 12000)
  let rLat2 := rLat1.setStats .s3Archive ((rLat1.getStats .s3Archive).recordSuccess cfg 80000)
  let rLat3 := rLat2.setStats .grpcSubscribe ((rLat2.getStats .grpcSubscribe).recordSuccess cfg 25000)
  let rLat4 := rLat3.setStats .p2pAnemo ((rLat3.getStats .p2pAnemo).recordSuccess cfg 18000)
  -- Second sample on publicBucket: alpha=250 permille -> (250*20000 + 750*12000)/1000 = 14000
  let rLat5 := rLat4.setStats .publicBucket ((rLat4.getStats .publicBucket).recordSuccess cfg 20000)
  let ordLat := rLat5.selectRaceOrder 1000
  let ewmaOk := (rLat5.getStats .publicBucket).ewmaLatencyUs == 14000
    && ordLat.size == 4
    && SourceKind.eq ordLat[0]! .publicBucket
    && SourceKind.eq ordLat[1]! .p2pAnemo
    && SourceKind.eq ordLat[2]! .grpcSubscribe
    && SourceKind.eq ordLat[3]! .s3Archive
  allOk := (← check "racer_ewma_latency_reordering" ewmaOk) && allOk

  -- 1c. Poisoned/invalid blob from fast peer rejected WITHOUT poisoning race slot; slower honest peer wins
  let (r1, slot0) := rLat5.startRace 42 2000
  let badBlob := "forged-checkpoint-payload".toUTF8
  let goodBlob := "verified-checkpoint-42-payload".toUTF8
  let lateBlob := "late-duplicate-42-payload".toUTF8
  let (r2, slot1, outBad) := r1.onCandidate slot0 .publicBucket badBlob false 3000 2010
  let badOk :=
    (match outBad with | .rejectedInvalid => true | _ => false)
    && slot1.status.isOpen
    && slot1.winner.isNone
    && (r2.getStats .publicBucket).invalidCount == 1
    && (r2.getStats .publicBucket).backoffUntilMs > 2010
    && (r2.getStats .p2pAnemo).invalidCount == 0
    && (r2.getStats .p2pAnemo).isHealthy 2010
    && (r2.getStats .grpcSubscribe).invalidCount == 0
    && (r2.getStats .s3Archive).invalidCount == 0
  allOk := (← check "racer_invalid_blob_penalizes_only_culprit_keeps_slot_open" badOk) && allOk

  let (r3, slot2, outWin) := r2.onCandidate slot1 .p2pAnemo goodBlob true 19000 2050
  let winOk :=
    (match outWin with
      | .accepted w => SourceKind.eq w.source .p2pAnemo && w.blob == goodBlob && w.digest.size == 32
      | _ => false)
    && slot2.status.isWon
    && slot2.winner.isSome
    && r3.totalWins == 1
  allOk := (← check "racer_slower_honest_peer_wins_after_invalid_rejection" winOk) && allOk

  -- 1d. Duplicate late reply ignored without mutating winner
  let (r4, slot3, outLate) := r3.onCandidate slot2 .grpcSubscribe lateBlob true 22000 2090
  let lateOk :=
    (match outLate with | .ignoredAlreadyWon => true | _ => false)
    && (match slot3.winner with
      | some w => SourceKind.eq w.source .p2pAnemo && w.blob == goodBlob
      | none => false)
    && r4.totalLateDuplicates == 1
  allOk := (← check "racer_late_duplicate_ignored_winner_immutable" lateOk) && allOk

  -- 1e. Backoff bounds & circuit-breaker cooldown strictly <= maxBackoffMs
  let mut backoffBounded := true
  let mut prevB : UInt64 := 0
  for fails in [1:35] do
    let d := computeBackoffMs cfg fails.toUInt64
    if d > cfg.maxBackoffMs || d < prevB then
      backoffBounded := false
    prevB := d
  -- Trigger 3 consecutive errors on s3Archive -> circuit trips
  let (rErr0, slotErr0) := r0.startRace 99 5000
  let (rErr1, slotErr1) := rErr0.onSourceError slotErr0 .s3Archive 5100
  let (rErr2, slotErr2) := rErr1.onSourceError slotErr1 .s3Archive 5200
  let (rErr3, _) := rErr2.onSourceError slotErr2 .s3Archive 5300
  let stS3 := rErr3.getStats .s3Archive
  let circuitOk := backoffBounded && stS3.circuitOpen && stS3.errCount == 3
    && !(stS3.isHealthy 6000) && stS3.isHealthy 25000
  allOk := (← check "racer_backoff_bounded_and_circuit_breaker" circuitOk) && allOk

  -- 1f. Real BLS12-381 cryptographic verification via SourceRacer.onCandidateBls
  let seed := Blake2b.hash256 "zui-racer-bls-test-seed".toUTF8
  let ks0 := ValidatorKeySet.derive seed 0
  let ks1 := ValidatorKeySet.derive seed 1
  let ks2 := ValidatorKeySet.derive seed 2
  let ks3 := ValidatorKeySet.derive seed 3
  let keySets : Array ValidatorKeySet := #[ks0, ks1, ks2, ks3]
  let comm := (Committee.new 0
    #[ks0.authorityName, ks1.authorityName, ks2.authorityName, ks3.authorityName]
    #[2500, 2500, 2500, 2500]).committee
  let (builtCp0, _) := CheckpointBuilder.buildGenesis 0 1700000000000 #[] none
  let cpMsg := authoritySigningMessage .checkpointSummary builtCp0.summaryBcs 0
  let mut votes : Array CheckpointVote := #[]
  for i in [0:comm.keys.size] do
    for ks in keySets do
      if comm.keys[i]! == ks.authorityName then
        votes := votes.push ⟨0, 0, builtCp0.summaryDigest, i, blsSignG1 ks.protocolSk cpMsg⟩
  let blsRaceOk := match Sui.prepare comm, certifyCheckpoint comm builtCp0 votes with
    | some prep, some cert =>
      let tampered := cert.blob.set! (cert.blob.size - 1) (cert.blob[cert.blob.size - 1]! ^^^ 0xFF)
      let (rb0, sb0) := (SourceRacer.init cfg).startRace 0 10000
      let (rb1, sb1, ob1) := rb0.onCandidateBls sb0 .grpcSubscribe tampered prep none 4000 10010
      let (rb2, sb2, ob2) := rb1.onCandidateBls sb1 .publicBucket cert.blob prep none 15000 10025
      (match ob1 with | .rejectedInvalid => true | _ => false)
        && sb1.status.isOpen && sb1.winner.isNone
        && (match ob2 with | .accepted w => SourceKind.eq w.source .publicBucket | _ => false)
        && sb2.status.isWon && (rb2.getStats .grpcSubscribe).invalidCount == 1
        && (rb2.getStats .publicBucket).okCount == 1
    | _, _ => false
  allOk := (← check "racer_real_bls12381_onCandidateBls_reject_tamper_accept_valid" blsRaceOk) && allOk

  -- ==========================================================================
  -- 2. EdgeProxy: Route Classifier, Coalescer, Fallback Pool, Gate & CertSlot
  -- ==========================================================================

  -- 2a. Route classification & mutations NEVER coalesced
  let pExecGrpc := classifyRoute "/sui.rpc.v2.TransactionExecutionService/ExecuteTransaction"
  let pExecJson := classifyRoute "sui_executeTransactionBlock"
  let pGetObj := classifyRoute "/sui.rpc.v2.LedgerService/GetObject"
  let pGetBal := classifyRoute "/sui.rpc.v2.StateService/GetBalance"
  let pSub := classifyRoute "/sui.rpc.v2.SubscriptionService/SubscribeCheckpoints"
  let pSim := classifyRoute "/sui.rpc.v2.TransactionExecutionService/SimulateTransaction"
  let pAdmin := classifyRoute "/health"
  let pUnk := classifyRoute "/custom.foo/Bar"
  let routeOk :=
    RouteClass.eq pExecGrpc.routeClass .executeTx && !pExecGrpc.coalesceable && !pExecGrpc.cacheable && pExecGrpc.mutating
    && RouteClass.eq pExecJson.routeClass .executeTx && !pExecJson.coalesceable && pExecJson.mutating
    && RouteClass.eq pGetObj.routeClass .readLedger && pGetObj.coalesceable && pGetObj.cacheable
    && RouteClass.eq pGetBal.routeClass .readState && pGetBal.coalesceable && pGetBal.cacheable
    && RouteClass.eq pSub.routeClass .subscribe && !pSub.coalesceable && pSub.streaming
    && RouteClass.eq pSim.routeClass .simulate && !pSim.coalesceable
    && RouteClass.eq pAdmin.routeClass .admin && !pAdmin.coalesceable
    && RouteClass.eq pUnk.routeClass .unknown && !pUnk.coalesceable
  allOk := (← check "edge_route_classification_and_executeTx_never_coalesced" routeOk) && allOk

  -- 2b. In-Flight Coalescer: mutation bypass, read deduplication, waiter/entry bounds, complete
  let inf0 := InflightTable.init 2 2
  let kExec := requestKey "/sui.rpc.v2.TransactionExecutionService/ExecuteTransaction" "tx-bytes".toUTF8
  let (infMut, resMut) := inf0.tryJoin pExecGrpc kExec 101 1000
  let kRead1 := requestKey "/sui.rpc.v2.LedgerService/GetObject" "obj-1".toUTF8
  let kRead2 := requestKey "/sui.rpc.v2.LedgerService/GetObject" "obj-2".toUTF8
  let kRead3 := requestKey "/sui.rpc.v2.LedgerService/GetObject" "obj-3".toUTF8
  let (inf1, resL1) := infMut.tryJoin pGetObj kRead1 101 1000
  let (inf2, resJ1) := inf1.tryJoin pGetObj kRead1 102 1001
  let (inf3, resWFull) := inf2.tryJoin pGetObj kRead1 103 1002
  let (inf4, resL2) := inf3.tryJoin pGetObj kRead2 201 1003
  let (inf5, resTFull) := inf4.tryJoin pGetObj kRead3 301 1004
  let (inf6, woken) := inf5.complete kRead1
  let coalesceOk :=
    (match resMut with | .bypassNonCoalesceable => true | _ => false)
    && infMut.entries.size == 0
    && kRead1.size == 32 && kRead1 != kRead2
    && (match resL1 with | .leader _ => true | _ => false)
    && (match resJ1 with | .joined _ 2 => true | _ => false)
    && (match resWFull with | .waitersFull => true | _ => false)
    && (match resL2 with | .leader _ => true | _ => false)
    && (match resTFull with | .tableFull => true | _ => false)
    && woken.size == 2 && woken[0]! == 101 && woken[1]! == 102
    && inf6.entries.size == 1 && (inf6.findKey kRead1).isNone
  allOk := (← check "edge_inflight_coalescer_dedup_bounds_and_complete" coalesceOk) && allOk

  -- 2c. Upstream Pool: primary routing -> automatic fallback on 5xx/UNAVAILABLE -> probe recovery
  let ups : Array UpstreamNode := #[
    UpstreamNode.init "lean-sui-1" .primary,
    UpstreamNode.init "sui-node-backup-1" .backup
  ]
  let pool0 := UpstreamPool.init ups 2 5000
  let (pool1, pk1) := pool0.pickUpstream 1000
  let pool2 := pool1.onUpstreamResult 0 false (isRetriableStatus 503 0) 1010
  let pool3 := pool2.onUpstreamResult 0 false (isRetriableStatus 0 14) 1020
  -- Primary 0 has tripped circuit breaker (cooldown until 6020); next pick MUST choose backup 1!
  let (pool4, pk2) := pool3.pickUpstream 1030
  let (pool5, pk3) := pool4.pickUpstream 2000
  -- After cooldown (t = 7000), probe recovers primary 0 -> routes back to primary!
  let pool6 := pool5.probeRecover 0 true 7000
  let (pool7, pk4) := pool6.pickUpstream 7010
  let fallbackOk :=
    (match pk1 with | some (0, u) => UpstreamRole.eq u.role .primary | _ => false)
    && (match pk2 with | some (1, u) => UpstreamRole.eq u.role .backup && u.id == "sui-node-backup-1" | _ => false)
    && (match pk3 with | some (1, u) => UpstreamRole.eq u.role .backup | _ => false)
    && pool5.fallbackRatioBps == 6666 -- 2 backup / 3 total = 6666 bps
    && (match pk4 with | some (0, u) => UpstreamRole.eq u.role .primary | _ => false)
    && pool7.fallbackRatioBps == 5000 -- 2 backup / 4 total = 5000 bps
  allOk := (← check "edge_upstream_primary_to_backup_fallback_and_recovery" fallbackOk) && allOk

  -- 2d. Token-Bucket Rate-Limit Gate
  let tb0 := TokenBucket.init 10 5 1000
  let (tb1, ok1) := tb0.allow 7 1000   -- 10 -> 3
  let (tb2, ok2) := tb1.allow 5 1000   -- rejected (3 < 5), stays 3
  let (tb3, ok3) := tb2.allow 5 1600   -- +3 refilled (600ms * 5/s = 3) -> 6 -> 1
  let tbCap := tb3.refill 999999       -- clamped at capacity 10
  let gate0 := EdgeGate.init 10 2 15 10 1000 16
  let (gate1, ga1) := gate0.allowRequest "api-key-alpha" 10 1000
  let (gate2, ga2) := gate1.allowRequest "api-key-alpha" 1 1000
  let (gate3, ga3) := gate2.allowRequest "api-key-beta" 5 1000
  let (gate4, ga4) := gate3.allowRequest "api-key-gamma" 1 1000 -- global bucket exhausted (15 spent)
  let gateOk :=
    ok1 && tb1.tokens == 3
    && !ok2 && tb2.tokens == 3
    && ok3 && tb3.tokens == 1
    && tbCap.tokens == 10
    && ga1 && !ga2 && ga3 && !ga4
    && gate4.totalAdmitted == 2 && gate4.totalLimited == 2 && gate4.totalUnitsConsumed == 15
  allOk := (← check "edge_token_bucket_and_gate_metering" gateOk) && allOk

  -- 2e. Monotonic TLS CertSlot hot-reload
  let cert0 := CertSlot.init "cert-pem-v1".toUTF8 1000 10000 1500
  let (cert1, relRoll) := cert0.tryReload 1 "cert-pem-rollback".toUTF8 1000 20000 2000
  let (cert2, relOld) := cert1.tryReload 0 "cert-pem-old".toUTF8 1000 20000 2000
  let (cert3, relExp) := cert2.tryReload 2 "cert-pem-expired".toUTF8 1000 1500 2000
  let (cert4, relOk) := cert3.tryReload 2 "cert-pem-v2".toUTF8 1000 25000 2000
  let certOk :=
    !relRoll && !relOld && !relExp && relOk
    && cert0.generation == 1 && cert3.generation == 1
    && cert4.generation == 2 && cert4.certDigest != cert0.certDigest
    && cert4.isValidAt 2000 && !(cert4.isValidAt 25000)
  allOk := (← check "edge_tls_cert_hot_reload_monotonic_generation" certOk) && allOk

  -- 2f. Integrated EdgeProxy.handleRequest
  let proxy0 : EdgeProxy :=
    { gate := EdgeGate.init 25 10 100 50 1000 16,
      inflight := InflightTable.init 8 4,
      pool := UpstreamPool.init ups 2 5000,
      cert := cert4 }
  let (proxy1, dec1) := proxy0.handleRequest "client-1" "/sui.rpc.v2.LedgerService/GetObject" "id=0x1".toUTF8 1 1000
  let (proxy2, dec2) := proxy1.handleRequest "client-2" "/sui.rpc.v2.LedgerService/GetObject" "id=0x1".toUTF8 2 1001
  let (proxy3, dec3) := proxy2.handleRequest "client-1" "/sui.rpc.v2.TransactionExecutionService/ExecuteTransaction" "tx=0x9".toUTF8 3 1002
  let proxyOk :=
    (match dec1 with | .forward 0 _ _ (some _) => true | _ => false)
    && (match dec2 with | .coalesced _ 2 => true | _ => false)
    && (match dec3 with | .forward 0 _ pol none => RouteClass.eq pol.routeClass .executeTx | _ => false)
    && proxy3.inflight.entries.size == 1
  allOk := (← check "edge_proxy_integrated_handleRequest" proxyOk) && allOk

  -- ==========================================================================
  -- 3. Standby: Hot-Standby HA Lease & Split-Brain-Free Failover
  -- ==========================================================================
  let idA := holderIdOfName "node-primary-a"
  let idB := holderIdOfName "node-standby-b"
  let ls0 := LeaseStore.init 10000

  -- 3a. Initial acquire -> fencingToken = 1
  let (ls1, acqA) := ls0.tryAcquire idA 6000 1000
  let acqAOk := idA != 0 && idB != 0 && idA != idB
    && (match acqA with
      | .acquired l => l.holderId == idA && l.fencingToken == 1 && l.acquiredAtMs == 1000 && l.expiresAtMs == 7000
      | _ => false)
    && ls1.validateFencingToken 1
    && ls1.validateFencingAction idA 1 3000
  allOk := (← check "standby_initial_lease_acquire_token_1" acqAOk) && allOk

  -- 3b. Strict mutual exclusion while lease is active (nowMs = 5000 < 7000)
  let (ls2, rejB) := ls1.tryAcquire idB 6000 5000
  let mutexOk :=
    (match rejB with | .rejectedActiveLease h exp => h == idA && exp == 7000 | _ => false)
    && ls2.highestFencingToken == 1
    && ls2.validateFencingAction idA 1 5000
    && !(ls2.validateFencingAction idB 1 5000)
  allOk := (← check "standby_lease_mutual_exclusion_while_unexpired" mutexOk) && allOk

  -- 3c. Active renewal extends lease without changing fencingToken
  let (ls3, renA) := ls2.tryRenew idA 1 6000 5500
  let renOk :=
    (match renA with | .renewed l => l.holderId == idA && l.fencingToken == 1 && l.expiresAtMs == 11500 | _ => false)
    && ls3.highestFencingToken == 1
  allOk := (← check "standby_lease_renewal_extends_expiry" renOk) && allOk

  -- 3d. Takeover after expiry (nowMs = 11500 >= 11500) strictly increments fencingToken to 2;
  --     old primary's stale token 1 is permanently rejected!
  let (ls4, acqB) := ls3.tryAcquire idB 6000 11500
  let takeoverOk :=
    (match acqB with
      | .acquired l => l.holderId == idB && l.fencingToken == 2 && l.expiresAtMs == 17500
      | _ => false)
    && ls4.highestFencingToken == 2
    && !(ls4.validateFencingToken 1)
    && !(ls4.validateFencingAction idA 1 11600)
    && ls4.validateFencingToken 2
    && ls4.validateFencingAction idB 2 11600
  allOk := (← check "standby_takeover_increments_fencing_and_rejects_stale_primary" takeoverOk) && allOk

  -- 3e. StandbyController: heartbeat watch -> missed heartbeats -> candidate -> primary -> auto-demote
  let wcfg := WatchConfig.default
  let cB0 := (StandbyController.init idB wcfg 1000 2).updateLocalHealth 100 true 2
  -- Heartbeat keeps standby calm
  let cB1 := cB0.recordHeartbeat 100 1500
  -- 3 missed heartbeats past heartbeatTimeoutMs (1000ms) -> standby becomes candidate
  let (cB2, ls4a, ev1) := cB1.tick ls4 2600
  let (cB3, ls4b, ev2) := cB2.tick ls4a 3600
  let (cB4, ls4c, ev3) := cB3.tick ls4b 4600
  -- Fresh lease store where primary A crashed after expiry at t=11500:
  -- Node A acquires at t=0 (expires 6000), Node B misses heartbeats at 2000,3000,4000 -> candidate;
  -- at t=5000 lease still active -> stays candidate; at t=6000 lease expired -> promotes to primary!
  let (lsSim1, _) := (LeaseStore.init 10000).tryAcquire idA 6000 0
  let simB0 := (StandbyController.init idB wcfg 0 2).updateLocalHealth 500 true 2
  let (simB1, lsSim2, se1) := simB0.tick lsSim1 1500
  let (simB2, lsSim3, se2) := simB1.tick lsSim2 2500
  let (simB3, lsSim4, se3) := simB2.tick lsSim3 3500
  let (simB4, lsSim5, se4) := simB3.tick lsSim4 5000 -- still active lease -> no split brain!
  let (simB5, lsSim6, se5) := simB4.tick lsSim5 6000 -- expired -> promoted with token 2!
  -- Now simB5 loses local health at t=7000 -> auto-demotes to standby and releases lease
  let simB6 := simB5.updateLocalHealth 500 false 2
  let (simB7, lsSim7, se6) := simB6.tick lsSim6 7000
  let ctrlOk :=
    (match ev1, ev2, ev3 with | .none, .none, .becameCandidate => true | _, _, _ => false)
    && NodeRole.eq cB4.role .candidate && ls4c.highestFencingToken == 2
    && (match se1, se2, se3 with | .none, .none, .becameCandidate => true | _, _, _ => false)
    && (match se4 with | .none => true | _ => false)
    && NodeRole.eq simB4.role .candidate
    && (match se5 with | .promoted 2 => true | _ => false)
    && NodeRole.eq simB5.role .primary && simB5.isServing lsSim6 6100
    && (match se6 with | .demoted => true | _ => false)
    && NodeRole.eq simB7.role .standby && !(simB7.isServing lsSim7 7100) && lsSim7.current.isNone
  allOk := (← check "standby_controller_heartbeat_promotion_and_auto_demotion" ctrlOk) && allOk

  -- 3f. Zero-downtime graceful handoff (primary B -> standby A, atomic token increment, B demotes)
  let (lsH1, _) := (LeaseStore.init 10000).tryAcquire idB 6000 10000
  let ctrlPrimB0 := (StandbyController.init idB wcfg 10000 2).updateLocalHealth 900 true 2
  let ctrlPrimB : StandbyController :=
    { ctrlPrimB0 with
      role := .primary, heldToken := 1, leaseExpiresAtMs := 16000 }
  let ctrlStbyA := (StandbyController.init idA wcfg 10000 2).updateLocalHealth 900 true 2
  let (ctrlPrimB1, lsH2, evReq) := ctrlPrimB.requestHandoff lsH1 idA 11000
  -- Before completeHandoff, B is STILL serving (zero downtime!)
  let bStillServing := ctrlPrimB1.isServing lsH2 11050
  let (ctrlPrimA, lsH3, evComp) := ctrlStbyA.completeHandoff lsH2 11100
  -- Immediately after completeHandoff: A serves with token 2, B's token 1 is fenced & B demotes on tick!
  let (ctrlDemB, lsH4, evDemB) := ctrlPrimB1.tick lsH3 11150
  let handoffOk :=
    (match evReq with | .handoffRequested tid => tid == idA | _ => false)
    && bStillServing
    && (match evComp with | .handoffCompleted 2 => true | _ => false)
    && NodeRole.eq ctrlPrimA.role .primary && ctrlPrimA.isServing lsH3 11150
    && !(lsH3.validateFencingToken 1) && lsH3.validateFencingToken 2
    && (match evDemB with | .demoted => true | _ => false)
    && NodeRole.eq ctrlDemB.role .standby && !(ctrlDemB.isServing lsH4 11200)
  allOk := (← check "standby_zero_downtime_graceful_handoff" handoffOk) && allOk

  if allOk then
    IO.println "ALL ZUI EDGE/RACER/STANDBY TESTS PASSED"
  else
    IO.println "TEST FAILURE"
    IO.Process.exit 1
