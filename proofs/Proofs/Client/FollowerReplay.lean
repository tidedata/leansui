import Proofs.Prelude
import Follower
import RunCheckpoint
import RunBundle
import RunReplay

/-!
# Formal Verification of `Follower`, `RunCheckpoint`, `RunBundle`, and `RunReplay`

Kernel-checked Lean 4 theorems (pure standard axioms only; zero `sorry`, zero custom `axiom`,
zero `native_decide`) covering:
1. `Follower` (`client/Follower.lean`):
   - `FollowArgs.rpcUrl` explicit override vs default mainnet RPC resolution
   - `FollowArgs.bootstrapEnabled` strict offline (`--no-bootstrap`) & directory-only invariants
   - Live tile PID table (`hasPid`, `removePid`): exact membership, purge soundness, other-PID preservation, size bound
   - Pending checkpoint blob buffer (`putPendingBlob`, `takePendingBlob`, `dropPendingBlob`):
     unconditional `take ∘ put` recovery round-trip, `drop` completeness, size bounds
   - Chain-head committer (`Follow.Head.accept`, `Follow.commitNextGen`):
     strict checkpoint height monotonicity (with `UInt64` overflow exclusion), unverified-checkpoint
     refusal, chain-break refusal, epoch-transition law, refusal cap (`maxRefusals = 8`),
     and `Sched.limit` / `backoffMs` bounds
2. `RunCheckpoint` (`client/RunCheckpoint.lean`):
   - `utcString` exact Gregorian/leap-year dates (epoch, 2000-02-29, 2024-02-29, non-leap 2100-03-01, ms zero-padding)
   - Universal overflow-free Hinnant civil-calendar & clock range bounds over ALL `ms : UInt64`
   - `linkBroken` guard soundness (non-genesis missing previous digest or broken `linkOk` cannot pass as VALID)
3. `RunBundle` (`client/RunBundle.lean`):
   - Default walker count validity (`1 ≤ 8 ≤ Walkers.maxParts`)
   - `Sui.Walk.done` exact termination characterization & `Walk.step` fixed-point / strict progress-or-error law
   - `Sui.Walk.genesis` bad-bundle and missing-genesis refusal
4. `RunReplay` (`client/RunReplay.lean`):
   - `TxClass` 11-way bijection (`TxClass.ofNat ∘ TxClass.toNat = id`, `toNat < 11`)
   - `ReplayAcc.init` and `ReplayAcc.applyOutcome` exact tally conservation
     (`executed = matched + mismatched`, `matched + mismatched + unsupported` increases by 1 per tx,
     monotone `mismatched`, sticky `firstMismatch`, per-class 11-bucket conservation)
   - End-to-end `replayCheckpointWithArchive` and `replayCheckpoint` conservation theorems
   - Multi-checkpoint `replayMain` fold tally conservation and exit-code soundness (`exit 0 ↔ 0 mismatches`)
   - `verifyExecResult` exact byte-match soundness
-/

namespace Proofs.Client.FollowerReplay

-- ============================================================================
-- Section 1: `Follower` — CLI Config, PID Table, Pending Blobs & Chain State
-- ============================================================================

section FollowerProofs

theorem follower_hedgeMs_spec : hedgeMs = 1500 ∧ 0 < hedgeMs := by
  decide

theorem follower_usage_nonempty : followUsage.utf8ByteSize > 0 := by
  decide +kernel

/-- Explicit `--rpc` always overrides the default mainnet RPC URL. -/
theorem follower_rpcUrl_explicit (a : FollowArgs) (h : a.rpc ≠ "") :
    a.rpcUrl = a.rpc := by
  unfold FollowArgs.rpcUrl
  have hne : (a.rpc != "") = true := bne_iff_ne.mpr h
  simp only [hne, ↓reduceIte]

/-- Empty `--rpc` falls back to `Sui.MidEpochBootstrap.defaultRpcUrl`. -/
theorem follower_rpcUrl_default (a : FollowArgs) (h : a.rpc = "") :
    a.rpcUrl = Sui.MidEpochBootstrap.defaultRpcUrl := by
  unfold FollowArgs.rpcUrl
  simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

theorem follower_defaultRpcUrl_mainnet :
    Sui.MidEpochBootstrap.defaultRpcUrl = "https://fullnode.mainnet.sui.io" := by
  rfl

/-- Complete boolean characterization of `FollowArgs.bootstrapEnabled`. -/
theorem follower_bootstrapEnabled_iff (a : FollowArgs) :
    a.bootstrapEnabled = true ↔
      a.noBootstrap = false ∧ (a.rpcExplicit = true ∨ (a.dirOnly = false ∧ a.authState = "")) := by
  unfold FollowArgs.bootstrapEnabled
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]

/-- `--no-bootstrap` unconditionally disables mid-epoch RPC bootstrap (strict offline mode). -/
theorem follower_bootstrapEnabled_noBootstrap_false (a : FollowArgs) (h : a.noBootstrap = true) :
    a.bootstrapEnabled = false := by
  unfold FollowArgs.bootstrapEnabled
  simp [h]

/-- Explicit `--rpc` enables bootstrap unless `--no-bootstrap` is set. -/
theorem follower_bootstrapEnabled_explicit_rpc (a : FollowArgs)
    (hno : a.noBootstrap = false) (hexp : a.rpcExplicit = true) :
    a.bootstrapEnabled = true :=
  (follower_bootstrapEnabled_iff a).mpr ⟨hno, Or.inl hexp⟩

/-- Pure `--dir` runs without explicit `--rpc` never reach out to RPC for bootstrap. -/
theorem follower_bootstrapEnabled_dirOnly_off (a : FollowArgs)
    (hdir : a.dirOnly = true) (hexp : a.rpcExplicit = false) :
    a.bootstrapEnabled = false := by
  unfold FollowArgs.bootstrapEnabled
  simp [hdir, hexp]

/-- Providing an explicit `--authenticator-state` without explicit `--rpc` disables RPC bootstrap. -/
theorem follower_bootstrapEnabled_authState_off (a : FollowArgs)
    (hauth : a.authState ≠ "") (hexp : a.rpcExplicit = false) :
    a.bootstrapEnabled = false := by
  unfold FollowArgs.bootstrapEnabled
  have hbeq : (a.authState == "") = false := by
    cases h : (a.authState == "")
    · rfl
    · exfalso; exact hauth (beq_iff_eq.mp h)
  simp [hbeq, hexp]

-- ------------------------------------------------------------------ PID table

private theorem hasPid_loop_spec (l : List UInt64) (pid : UInt64) :
    let r : Option Bool × Unit :=
      (forIn (m := Id) l (none, ()) fun p _ =>
        if (p == pid) = true then pure (ForInStep.done (some true, ()))
        else pure (ForInStep.yield (none, ()))).run
    (r.1 = none ∨ r.1 = some true) ∧ (r.1 = some true ↔ pid ∈ l) := by
  induction l with
  | nil =>
    dsimp only
    rw [List.forIn_nil]
    exact ⟨Or.inl rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    cases hx : (x == pid)
    · have hxne : x ≠ pid := fun heq => by
        have ht : (x == pid) = true := beq_iff_eq.mpr heq
        rw [hx] at ht; cases ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      constructor
      · exact List.mem_cons_of_mem x
      · intro hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hxne
        · exact h
    · have hxeq : x = pid := beq_iff_eq.mp hx
      simp only [↓reduceIte]
      exact ⟨Or.inr trivial, ⟨fun _ => hxeq ▸ List.mem_cons_self, fun _ => trivial⟩⟩

/-- Exact membership characterization of `hasPid`. -/
theorem follower_hasPid_iff (pids : Array UInt64) (pid : UInt64) :
    hasPid pids pid = true ↔ pid ∈ pids.toList := by
  unfold hasPid
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList]
  have ⟨hc, hiff⟩ := hasPid_loop_spec pids.toList pid
  dsimp only [Id.run, pure] at hc hiff
  rcases hc with hnone | htrue
  · rw [hnone]
    simp only [Bool.false_eq_true, false_iff]
    intro hmem
    have hs := hiff.mpr hmem
    rw [hnone] at hs; cases hs
  · rw [htrue]
    exact ⟨fun _ => hiff.mp htrue, fun _ => rfl⟩

private theorem removePid_loop_spec (l : List UInt64) (p : UInt64) (out : Array UInt64) :
    let res : Array UInt64 :=
      (forIn (m := Id) l out fun x acc =>
        if (x != p) = true then pure (ForInStep.yield (acc.push x))
        else pure (ForInStep.yield acc)).run
    res.size ≤ out.size + l.length ∧
    ∀ q, q ∈ res.toList ↔ q ∈ out.toList ∨ (q ∈ l ∧ q ≠ p) := by
  induction l generalizing out with
  | nil =>
    dsimp only
    rw [List.forIn_nil]
    refine ⟨by simp only [Id.run, pure, List.length_nil, Nat.add_zero]; exact Nat.le_refl _, ?_⟩
    intro q
    simp [Id.run, pure]
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    cases hne : (x != p)
    · have hxeq : x = p := Classical.byContradiction fun h => by
        have ht : (x != p) = true := bne_iff_ne.mpr h
        rw [hne] at ht; cases ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨hsz, hmem⟩ := ih out
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      intro q
      rw [hmem q, List.mem_cons]
      constructor
      · rintro (hq | ⟨hxs, hqp⟩)
        · exact Or.inl hq
        · exact Or.inr ⟨Or.inr hxs, hqp⟩
      · rintro (hq | ⟨rfl | hxs, hqp⟩)
        · exact Or.inl hq
        · exact absurd hxeq hqp
        · exact Or.inr ⟨hxs, hqp⟩
    · have hxne : x ≠ p := bne_iff_ne.mp hne
      simp only [↓reduceIte]
      have ⟨hsz, hmem⟩ := ih (out.push x)
      rw [Array.size_push] at hsz
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      intro q
      rw [hmem q, Array.toList_push, List.mem_append, List.mem_singleton, List.mem_cons]
      constructor
      · rintro ((hq | rfl) | ⟨hxs, hqp⟩)
        · exact Or.inl hq
        · exact Or.inr ⟨Or.inl rfl, hxne⟩
        · exact Or.inr ⟨Or.inr hxs, hqp⟩
      · rintro (hq | ⟨rfl | hxs, hqp⟩)
        · exact Or.inl (Or.inl hq)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hxs, hqp⟩

theorem follower_removePid_mem_iff (pids : Array UInt64) (p q : UInt64) :
    q ∈ (removePid pids p).toList ↔ q ∈ pids.toList ∧ q ≠ p := by
  unfold removePid
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList]
  have ⟨_, hmem⟩ := removePid_loop_spec pids.toList p #[]
  dsimp only [Id.run, pure] at hmem
  simpa using hmem q

/-- Reaping a tile PID with `removePid` completely removes it from `hasPid`. -/
theorem follower_removePid_not_hasPid (pids : Array UInt64) (p : UInt64) :
    hasPid (removePid pids p) p = false := by
  cases h : hasPid (removePid pids p) p
  · rfl
  · exfalso
    have hmem := (follower_hasPid_iff (removePid pids p) p).mp h
    exact ((follower_removePid_mem_iff pids p p).mp hmem).2 rfl

/-- Removing PID `p` never affects membership of any other tile PID `q ≠ p`. -/
theorem follower_removePid_preserves_other (pids : Array UInt64) (p q : UInt64) (hne : q ≠ p) :
    hasPid (removePid pids p) q = hasPid pids q := by
  cases h1 : hasPid (removePid pids p) q <;> cases h2 : hasPid pids q
  · rfl
  · exfalso
    have hm := (follower_hasPid_iff pids q).mp h2
    have hm' := (follower_removePid_mem_iff pids p q).mpr ⟨hm, hne⟩
    have ht := (follower_hasPid_iff (removePid pids p) q).mpr hm'
    rw [h1] at ht; cases ht
  · exfalso
    have hm := ((follower_removePid_mem_iff pids p q).mp ((follower_hasPid_iff _ q).mp h1)).1
    have ht := (follower_hasPid_iff pids q).mpr hm
    rw [h2] at ht; cases ht
  · rfl

theorem follower_removePid_size_le (pids : Array UInt64) (p : UInt64) :
    (removePid pids p).size ≤ pids.size := by
  unfold removePid
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList]
  have ⟨hsz, _⟩ := removePid_loop_spec pids.toList p #[]
  dsimp only [Id.run, pure] at hsz
  simpa using hsz

-- ------------------------------------------------------------------ PendingBlob buffer

private theorem putPendingBlob_loop_spec (arr : Array PendingBlob) (seq : UInt64) (blob : ByteArray)
    (l : List Nat) (hl : ∀ i ∈ l, i < arr.size) :
    let r : Option (Array PendingBlob) × Unit :=
      (forIn (m := Id) l (none, ()) fun i _ =>
        if (arr[i]!.seq == seq) = true then
          pure (ForInStep.done (some (arr.set! i ⟨seq, blob⟩), ()))
        else pure (ForInStep.yield (none, ()))).run
    (r.1 = none ∧ ∀ i ∈ l, arr[i]!.seq ≠ seq) ∨
    (∃ l1 i l2, l = l1 ++ i :: l2 ∧ i < arr.size ∧ arr[i]!.seq = seq ∧
      (∀ j ∈ l1, arr[j]!.seq ≠ seq) ∧ r.1 = some (arr.set! i ⟨seq, blob⟩)) := by
  induction l with
  | nil =>
    dsimp only
    rw [List.forIn_nil]
    exact Or.inl ⟨rfl, fun _ h => (by cases h)⟩
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    have hxlt : x < arr.size := hl x List.mem_cons_self
    cases hmatch : (arr[x]!.seq == seq)
    · have hxne : arr[x]!.seq ≠ seq := fun heq => by
        have ht : (arr[x]!.seq == seq) = true := beq_iff_eq.mpr heq
        rw [hmatch] at ht; cases ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih (fun i hi => hl i (List.mem_cons_of_mem x hi)) with ⟨hnone, hall⟩ | ⟨l1, i, l2, heq, hilt, hiseq, hpre, hsome⟩
      · left
        refine ⟨hnone, ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hxs
        · exact hxne
        · exact hall k hxs
      · right
        refine ⟨x :: l1, i, l2, by simp [heq], hilt, hiseq, ?_, hsome⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hmem
        · exact hxne
        · exact hpre j hmem
    · simp only [↓reduceIte]
      exact Or.inr ⟨[], x, xs, rfl, hxlt, beq_iff_eq.mp hmatch, fun _ h => (by cases h), rfl⟩

private theorem list_split_at {α : Type} (l : List α) (i : Nat) (hi : i < l.length) :
    l = l.take i ++ l[i]'hi :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih k (by simp at hi; omega)

private theorem range'_zero_split (n : Nat) (l1 : List Nat) (i : Nat) (l2 : List Nat)
    (heq : List.range' 0 n 1 = l1 ++ i :: l2) :
    ∀ j, j < i → j ∈ l1 := by
  have hnodup : ∀ s m l1 x l2, List.range' s m 1 = l1 ++ x :: l2 →
      (∀ y ∈ l1, y < x) ∧ (∀ y ∈ l2, x < y) := by
    intro s m
    induction m generalizing s with
    | zero =>
      intro l1 x l2 h
      cases l1 <;> simp [List.range'] at h
    | succ m ih =>
      intro l1 x l2 h
      rw [List.range'_succ] at h
      cases l1 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨fun _ hy => (by cases hy), ?_⟩
        intro y hy
        rw [List.mem_range'] at hy
        rcases hy with ⟨k, _, rfl⟩
        omega
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, htail⟩
        have ⟨hpre, hpost⟩ := ih (s + 1) as x l2 htail
        have hxmem : x ∈ List.range' (s + 1) m 1 := by
          rw [htail]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
        rw [List.mem_range'] at hxmem
        rcases hxmem with ⟨k, _, rfl⟩
        refine ⟨?_, hpost⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | has
        · omega
        · exact hpre y has
  have ⟨_, hpost⟩ := hnodup 0 n l1 i l2 heq
  intro j hj
  have hjmem : j ∈ List.range' 0 n 1 := by
    have himem : i ∈ List.range' 0 n 1 := by
      rw [heq]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    rw [List.mem_range'] at himem ⊢
    rcases himem with ⟨k, hk, rfl⟩
    exact ⟨j, by omega, by omega⟩
  rw [heq, List.mem_append] at hjmem
  rcases hjmem with hl1 | hl2
  · exact hl1
  · rcases List.mem_cons.mp hl2 with rfl | hr
    · omega
    · have := hpost j hr; omega

/-- Putting a pending blob either updates an existing slot in place or appends one slot. -/
theorem follower_putPendingBlob_size_bounds (arr : Array PendingBlob) (seq : UInt64) (blob : ByteArray) :
    arr.size ≤ (putPendingBlob arr seq blob).size ∧ (putPendingBlob arr seq blob).size ≤ arr.size + 1 := by
  unfold putPendingBlob
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([0:arr.size] : Std.Legacy.Range).size = arr.size := by simp [Std.Legacy.Range.size]
  rw [hsz]
  have hl : ∀ i ∈ List.range' 0 arr.size 1, i < arr.size := by
    intro i hi; rw [List.mem_range'] at hi; rcases hi with ⟨k, hk, rfl⟩; omega
  rcases putPendingBlob_loop_spec arr seq blob (List.range' 0 arr.size 1) hl with ⟨hnone, _⟩ | ⟨_, i, _, _, _, _, _, hsome⟩
  · dsimp only [Id.run, pure] at hnone
    rw [hnone]
    simp [Array.size_push]
  · dsimp only [Id.run, pure] at hsome
    rw [hsome]
    simp [Array.size_setIfInBounds]

private theorem takePendingBlob_loop_some (l : List PendingBlob) (seq : UInt64)
    (b : ByteArray) (out : Array PendingBlob) :
    let res := (forIn (m := Id) l (some b, out) fun p r =>
      if (p.seq == seq && r.1.isNone) = true then
        pure (ForInStep.yield (some p.blob, r.2))
      else
        pure (ForInStep.yield (r.1, r.2.push p))).run
    res.1 = some b ∧ res.2.size = out.size + l.length := by
  induction l generalizing out with
  | nil =>
    dsimp only
    rw [List.forIn_nil]
    simp [Id.run, pure]
  | cons p ps ih =>
    dsimp only at ih ⊢
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have ⟨h1, h2⟩ := ih (out.push p)
    rw [Array.size_push] at h2
    exact ⟨h1, by simp only [List.length_cons]; omega⟩

private theorem takePendingBlob_loop_none (l : List PendingBlob) (seq : UInt64)
    (out : Array PendingBlob) :
    let res := (forIn (m := Id) l (none, out) fun p r =>
      if (p.seq == seq && r.1.isNone) = true then
        pure (ForInStep.yield (some p.blob, r.2))
      else
        pure (ForInStep.yield (r.1, r.2.push p))).run
    ((∀ p ∈ l, p.seq ≠ seq) → res.1 = none ∧ res.2.size = out.size + l.length) ∧
    (∀ l1 p l2, l = l1 ++ p :: l2 → (∀ q ∈ l1, q.seq ≠ seq) → p.seq = seq →
      res.1 = some p.blob ∧ res.2.size + 1 = out.size + l.length) ∧
    (res.2.size ≤ out.size + l.length) ∧
    (res.1.isSome → res.2.size + 1 = out.size + l.length) := by
  induction l generalizing out with
  | nil =>
    dsimp only
    rw [List.forIn_nil]
    refine ⟨fun _ => by simp [Id.run, pure], ?_, by simp [Id.run, pure], fun h => by simp [Id.run, pure] at h⟩
    intro l1 p l2 h
    cases l1 <;> simp at h
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    cases hx : (x.seq == seq)
    · have hxne : x.seq ≠ seq := fun heq => by
        have ht : (x.seq == seq) = true := beq_iff_eq.mpr heq
        rw [hx] at ht; cases ht
      simp only [Option.isNone_none, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      have ⟨hnone, hsome, hle, hisSome⟩ := ih (out.push x)
      rw [Array.size_push] at hnone hsome hle hisSome
      refine ⟨?_, ?_, by simp only [List.length_cons]; omega, fun hs => by have := hisSome hs; simp only [List.length_cons]; omega⟩
      · intro hall
        have ⟨h1, h2⟩ := hnone (fun p hp => hall p (List.mem_cons_of_mem x hp))
        exact ⟨h1, by simp only [List.length_cons]; omega⟩
      · intro l1 p l2 heq hpre hpseq
        cases l1 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact absurd hpseq hxne
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, htail⟩
          have ⟨h1, h2⟩ := hsome as p l2 htail (fun q hq => hpre q (List.mem_cons_of_mem x hq)) hpseq
          exact ⟨h1, by simp only [List.length_cons]; omega⟩
    · have hxeq : x.seq = seq := beq_iff_eq.mp hx
      simp only [Option.isNone_none, Bool.and_true, ↓reduceIte]
      have ⟨h1, h2⟩ := takePendingBlob_loop_some xs seq x.blob out
      dsimp only [Id.run, pure] at h1 h2
      refine ⟨fun hall => absurd hxeq (hall x List.mem_cons_self), ?_, ?_, ?_⟩
      · intro l1 p l2 heq hpre _
        cases l1 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨h1, by simp only [List.length_cons]; omega⟩
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          exact absurd hxeq (hpre x List.mem_cons_self)
      · simp only [List.length_cons]; omega
      · intro _; simp only [List.length_cons]; omega

/-- Putting a staged checkpoint blob for `seq` and taking `seq` ALWAYS recovers `some blob`. -/
theorem follower_takePendingBlob_putPendingBlob (arr : Array PendingBlob) (seq : UInt64) (blob : ByteArray) :
    (takePendingBlob (putPendingBlob arr seq blob) seq).1 = some blob := by
  unfold putPendingBlob
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([0:arr.size] : Std.Legacy.Range).size = arr.size := by simp [Std.Legacy.Range.size]
  rw [hsz]
  have hl : ∀ i ∈ List.range' 0 arr.size 1, i < arr.size := by
    intro i hi; rw [List.mem_range'] at hi; rcases hi with ⟨k, hk, rfl⟩; omega
  rcases putPendingBlob_loop_spec arr seq blob (List.range' 0 arr.size 1) hl with ⟨hnone, hall⟩ | ⟨l1, i, l2, hsplit, hilt, _, hpre, hsome⟩
  · dsimp only [Id.run, pure] at hnone
    rw [hnone]
    unfold takePendingBlob
    dsimp only [Id.run, bind, pure]
    rw [← Array.forIn_toList, Array.toList_push]
    have ⟨_, hspec, _, _⟩ := takePendingBlob_loop_none (arr.toList ++ [⟨seq, blob⟩]) seq
      (Array.emptyWithCapacity (arr.push ⟨seq, blob⟩).size)
    dsimp only [Id.run, pure] at hspec
    have hpreAll : ∀ q ∈ arr.toList, q.seq ≠ seq := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      have hj' : j < arr.size := by simpa using hj
      have hjmem : j ∈ List.range' 0 arr.size 1 := by
        rw [List.mem_range']; exact ⟨j, hj', by omega⟩
      have hne := hall j hjmem
      have hget : arr[j]! = arr.toList[j]'hj := by
        rw [getElem!_pos arr j hj']; rfl
      rw [← hget]; exact hne
    exact (hspec arr.toList ⟨seq, blob⟩ [] rfl hpreAll rfl).1
  · dsimp only [Id.run, pure] at hsome
    rw [hsome]
    unfold takePendingBlob
    dsimp only [Id.run, bind, pure]
    rw [← Array.forIn_toList]
    let arr' := arr.set! i ⟨seq, blob⟩
    have hsz' : arr'.size = arr.size := Array.size_setIfInBounds
    have hi' : i < arr'.toList.length := by simpa [arr', hsz'] using hilt
    have htake_drop : arr'.toList = arr'.toList.take i ++ arr'.toList[i]'hi' :: arr'.toList.drop (i + 1) :=
      list_split_at arr'.toList i hi'
    have hget_i : arr'.toList[i]'hi' = ⟨seq, blob⟩ := by
      change (arr.setIfInBounds i ⟨seq, blob⟩)[i]'(by rw [Array.size_setIfInBounds]; exact hilt) = ⟨seq, blob⟩
      simp
    have hpre_take : ∀ q ∈ arr'.toList.take i, q.seq ≠ seq := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      have hj_len : j < i := by
        rw [List.length_take] at hj; omega
      have hj_lt : j < arr.size := by omega
      have hget_j : (arr'.toList.take i)[j]'hj = arr[j]! := by
        rw [List.getElem_take, getElem!_pos arr j hj_lt]
        change (arr.setIfInBounds i ⟨seq, blob⟩)[j]'(by rw [Array.size_setIfInBounds]; exact hj_lt) = arr[j]'hj_lt
        rw [Array.getElem_setIfInBounds hj_lt]
        simp only [show i ≠ j by omega, ↓reduceIte]
      rw [hget_j]
      exact hpre j (range'_zero_split arr.size l1 i l2 hsplit j hj_len)
    have ⟨_, hspec, _, _⟩ := takePendingBlob_loop_none arr'.toList seq (Array.emptyWithCapacity arr'.size)
    dsimp only [Id.run, pure] at hspec
    have hres := hspec (arr'.toList.take i) ⟨seq, blob⟩ (arr'.toList.drop (i + 1))
      (by rw [← hget_i]; exact htake_drop) hpre_take rfl
    exact hres.1

/-- Taking a pending blob never grows the array, and shrinks it by exactly 1 when found. -/
theorem follower_takePendingBlob_size (arr : Array PendingBlob) (seq : UInt64) :
    (takePendingBlob arr seq).2.size ≤ arr.size ∧
    ((takePendingBlob arr seq).1.isSome → (takePendingBlob arr seq).2.size + 1 = arr.size) := by
  unfold takePendingBlob
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList]
  have ⟨_, _, hle, hisSome⟩ := takePendingBlob_loop_none arr.toList seq (Array.emptyWithCapacity arr.size)
  dsimp only [Id.run, pure] at hle hisSome
  have hemp : (Array.emptyWithCapacity (α := PendingBlob) arr.size).size = 0 := by simp
  rw [hemp] at hle hisSome
  exact ⟨by simpa using hle, fun h => by have := hisSome h; simpa using this⟩

private theorem dropPendingBlob_loop_spec (l : List PendingBlob) (seq : UInt64) (out : Array PendingBlob) :
    let res : Array PendingBlob :=
      (forIn (m := Id) l out fun p acc =>
        if (p.seq != seq) = true then pure (ForInStep.yield (acc.push p))
        else pure (ForInStep.yield acc)).run
    res.size ≤ out.size + l.length ∧
    ∀ p ∈ res.toList, p ∈ out.toList ∨ (p ∈ l ∧ p.seq ≠ seq) := by
  induction l generalizing out with
  | nil =>
    dsimp only
    rw [List.forIn_nil]
    exact ⟨by simp only [Id.run, pure, List.length_nil, Nat.add_zero]; exact Nat.le_refl _,
           fun p hp => Or.inl (by simpa [Id.run, pure] using hp)⟩
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    cases hne : (x.seq != seq)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨hsz, hmem⟩ := ih out
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      intro p hp
      rcases hmem p hp with h1 | ⟨hxs, hpne⟩
      · exact Or.inl h1
      · exact Or.inr ⟨List.mem_cons_of_mem x hxs, hpne⟩
    · have hxne : x.seq ≠ seq := bne_iff_ne.mp hne
      simp only [↓reduceIte]
      have ⟨hsz, hmem⟩ := ih (out.push x)
      rw [Array.size_push] at hsz
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      intro p hp
      rcases hmem p hp with h1 | ⟨hxs, hpne⟩
      · rw [Array.toList_push, List.mem_append, List.mem_singleton] at h1
        rcases h1 with hout | rfl
        · exact Or.inl hout
        · exact Or.inr ⟨List.mem_cons_self, hxne⟩
      · exact Or.inr ⟨List.mem_cons_of_mem x hxs, hpne⟩

/-- Dropping `seq` removes every pending blob for `seq`, so a subsequent `takePendingBlob` returns `none`. -/
theorem follower_dropPendingBlob_take_none (arr : Array PendingBlob) (seq : UInt64) :
    (takePendingBlob (dropPendingBlob arr seq) seq).1 = none := by
  have hall : ∀ p ∈ (dropPendingBlob arr seq).toList, p.seq ≠ seq := by
    unfold dropPendingBlob
    dsimp only [Id.run, bind, pure]
    rw [← Array.forIn_toList]
    have ⟨_, hmem⟩ := dropPendingBlob_loop_spec arr.toList seq (Array.emptyWithCapacity arr.size)
    dsimp only [Id.run, pure] at hmem
    intro p hp
    rcases hmem p hp with hemp | ⟨_, hne⟩
    · have : (Array.emptyWithCapacity (α := PendingBlob) arr.size).toList = [] := by simp
      rw [this] at hemp; cases hemp
    · exact hne
  unfold takePendingBlob
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList]
  have ⟨hnone, _, _, _⟩ := takePendingBlob_loop_none (dropPendingBlob arr seq).toList seq
    (Array.emptyWithCapacity (dropPendingBlob arr seq).size)
  dsimp only [Id.run, pure] at hnone
  exact (hnone hall).1

theorem follower_dropPendingBlob_size_le (arr : Array PendingBlob) (seq : UInt64) :
    (dropPendingBlob arr seq).size ≤ arr.size := by
  unfold dropPendingBlob
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList]
  have ⟨hsz, _⟩ := dropPendingBlob_loop_spec arr.toList seq (Array.emptyWithCapacity arr.size)
  dsimp only [Id.run, pure] at hsz
  have hemp : (Array.emptyWithCapacity (α := PendingBlob) arr.size).size = 0 := by simp
  rw [hemp] at hsz
  simpa using hsz

-- ------------------------------------------------------------------ Head & Sched invariants

/-- `Follow.Head.accept` NEVER accepts an unverified checkpoint (`c.ok = false`). -/
theorem follower_head_accept_unverified_refused (h : Follow.Head) (c : Follow.Checked)
    (hbad : c.ok = false) :
    (h.accept c).1 = c.verdict ∧ (h.accept c).2 = h := by
  unfold Follow.Head.accept
  simp [hbad]

/-- `Follow.Head.accept` refuses any checkpoint failing the cryptographic chain link (`linkOk = false`). -/
theorem follower_head_accept_bad_link_refused (h : Follow.Head) (c : Follow.Checked)
    (hok : c.ok = true) (hprev : h.hasPrev = true) (hlink : Follow.linkOk h.prev c = false) :
    (h.accept c).1 = Follow.vChainBreak ∧ (h.accept c).2 = h := by
  unfold Follow.Head.accept
  simp [hok, hprev, hlink]

/-- Acceptance soundness & strict checkpoint-height monotonicity of `Follow.Head.accept`:
whenever `Head.accept h c` returns `vOk`, the checkpoint passed verification (`c.ok`), matched `h.epoch`,
incremented `accepted`, updated `prev.sequenceNumber := c.seq`, and (when `h.hasPrev`) strictly
increased the committed checkpoint height (`h.prev.sequenceNumber.toNat < c.seq.toNat`) with no
`UInt64` wraparound and exact 32-byte `previous_digest` hash chaining. -/
theorem follower_head_accept_sound_and_monotone (h : Follow.Head) (c : Follow.Checked)
    (hacc : (h.accept c).1 = Follow.vOk) :
    c.ok = true ∧
    c.epoch = h.epoch ∧
    (h.accept c).2.hasPrev = true ∧
    (h.accept c).2.accepted = h.accepted + 1 ∧
    (h.accept c).2.prev.sequenceNumber = c.seq ∧
    (c.endOfEpoch = false → (h.accept c).2.epoch = h.epoch) ∧
    (c.endOfEpoch = true → (h.accept c).2.epoch = h.epoch + 1) ∧
    (h.hasPrev = true →
      h.prev.sequenceNumber.toNat < (h.accept c).2.prev.sequenceNumber.toNat ∧
      c.seq = h.prev.sequenceNumber + 1 ∧
      c.previous.size = 32 ∧
      c.previous = h.prev.digest) := by
  unfold Follow.Head.accept at hacc ⊢
  cases hok : c.ok
  · simp only [hok, Bool.not_false, ↓reduceIte] at hacc
    unfold Follow.Checked.ok at hok
    have hne : c.verdict ≠ Follow.vOk := fun heq => by simp [heq] at hok
    exact absurd hacc hne
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
    cases hbreak : (h.hasPrev && !Follow.linkOk h.prev c)
    · rw [hbreak] at hacc
      simp only [Bool.false_eq_true, ↓reduceIte] at hacc ⊢
      cases hep : (c.epoch != h.epoch)
      · rw [hep] at hacc
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hepeq : c.epoch = h.epoch := Classical.byContradiction fun hne => by
          have ht : (c.epoch != h.epoch) = true := bne_iff_ne.mpr hne
          rw [hep] at ht; cases ht
        refine ⟨trivial, hepeq, trivial, trivial, trivial,
          fun hf => by simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hepeq,
          fun ht => by simp only [ht, ↓reduceIte]; rw [hepeq], ?_⟩
        intro hprev
        have hlink : Follow.linkOk h.prev c = true := by
          cases hl : Follow.linkOk h.prev c
          · simp [hprev, hl] at hbreak
          · rfl
        unfold Follow.linkOk at hlink
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hlink
        rcases hlink with ⟨⟨⟨⟨hmax, hseq⟩, hsz32⟩, hdig⟩, _⟩
        have hlt_max : h.prev.sequenceNumber.toNat < 2 ^ 64 - 1 := by
          have hlt : h.prev.sequenceNumber.toNat < 2 ^ 64 := h.prev.sequenceNumber.toBitVec.isLt
          have hne_nat : h.prev.sequenceNumber.toNat ≠ 2 ^ 64 - 1 := fun heq =>
            hmax (UInt64.toNat_inj.mp heq)
          omega
        have hsucc : (h.prev.sequenceNumber + 1).toNat = h.prev.sequenceNumber.toNat + 1 := by
          rw [UInt64.toNat_add]
          change (h.prev.sequenceNumber.toNat + 1) % 2 ^ 64 = h.prev.sequenceNumber.toNat + 1
          exact Nat.mod_eq_of_lt (by omega)
        exact ⟨by rw [hseq, hsucc]; omega, hseq, hsz32, hdig⟩
      · rw [hep] at hacc
        simp only [↓reduceIte] at hacc
        exact absurd hacc (by decide)
    · rw [hbreak] at hacc
      simp only [↓reduceIte] at hacc
      exact absurd hacc (by decide)

/-- `Follow.commitNextGen` NEVER mutates `Head` unless it returns `commitAccepted`. -/
theorem follower_commitNextGen_head_unchanged_unless_accepted
    (s : Follow.Sched) (h : Follow.Head) (nowMs : Nat) (gen : UInt64)
    (hne : (Follow.commitNextGen s h nowMs gen).kind ≠ Follow.commitAccepted) :
    (Follow.commitNextGen s h nowMs gen).head = h := by
  unfold Follow.commitNextGen at hne ⊢
  cases hr : s.ready with
  | none => rfl
  | some c =>
    rw [hr] at hne
    dsimp only at hne ⊢
    cases h1 : (c.verdict == Follow.vNoCommittee && c.epoch == h.epoch)
    · rw [h1] at hne
      simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
      cases h2 : (gen != 0 && c.jwkGen != gen && (c.verdict == Follow.vUserSig || c.jwkChanged || c.aliasMissing > 0))
      · rw [h2] at hne
        simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
        cases h3 : ((h.accept c).1 == Follow.vOk)
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [h3] at hne
          simp only [↓reduceIte] at hne
          exact absurd rfl hne
      · simp only [↓reduceIte]
    · simp only [↓reduceIte]

/-- Whenever `Follow.commitNextGen` accepts a checkpoint, `sched.base` advances by 1 and `head.accepted`
increments by 1. -/
theorem follower_commitNextGen_accepted_advances
    (s : Follow.Sched) (h : Follow.Head) (nowMs : Nat) (gen : UInt64)
    (hacc : (Follow.commitNextGen s h nowMs gen).kind = Follow.commitAccepted) :
    (Follow.commitNextGen s h nowMs gen).sched.base = s.base + 1 ∧
    (Follow.commitNextGen s h nowMs gen).head.accepted = h.accepted + 1 := by
  have hne01 : Follow.commitNothing ≠ Follow.commitAccepted := by decide
  have hne21 : Follow.commitRefused ≠ Follow.commitAccepted := by decide
  have hne31 : Follow.commitFatal ≠ Follow.commitAccepted := by decide
  have hne41 : Follow.commitReverify ≠ Follow.commitAccepted := by decide
  unfold Follow.commitNextGen at hacc ⊢
  cases hr : s.ready with
  | none => rw [hr] at hacc; exact absurd hacc hne01
  | some c =>
    rw [hr] at hacc
    dsimp only at hacc ⊢
    cases h1 : (c.verdict == Follow.vNoCommittee && c.epoch == h.epoch)
    · rw [h1] at hacc
      simp only [Bool.false_eq_true, ↓reduceIte] at hacc ⊢
      cases h2 : (gen != 0 && c.jwkGen != gen && (c.verdict == Follow.vUserSig || c.jwkChanged || c.aliasMissing > 0))
      · rw [h2] at hacc
        simp only [Bool.false_eq_true, ↓reduceIte] at hacc ⊢
        cases h3 : ((h.accept c).1 == Follow.vOk)
        · rw [h3] at hacc
          simp only [Bool.false_eq_true, ↓reduceIte] at hacc
          by_cases hf : (s.refetch nowMs).1 ≥ Follow.maxRefusals
          · simp only [hf, ↓reduceIte] at hacc; exact absurd hacc hne31
          · simp only [hf, ↓reduceIte] at hacc; exact absurd hacc hne21
        · simp only [↓reduceIte]
          have hvok : (h.accept c).1 = Follow.vOk := beq_iff_eq.mp h3
          have ⟨_, _, _, ha, _, _, _, _⟩ := follower_head_accept_sound_and_monotone h c hvok
          exact ⟨rfl, ha⟩
      · rw [h2] at hacc
        simp only [↓reduceIte] at hacc
        exact absurd hacc hne41
    · rw [h1] at hacc
      simp only [↓reduceIte] at hacc
      exact absurd hacc hne01

/-- A refused checkpoint turns fatal iff this refusal reaches `Follow.maxRefusals` (8). -/
theorem follower_commitNextGen_fatal_threshold
    (s : Follow.Sched) (h : Follow.Head) (nowMs : Nat) (gen : UInt64) (c : Follow.Checked)
    (hr : s.ready = some c)
    (hwait : ¬(c.verdict == Follow.vNoCommittee && c.epoch == h.epoch) = true)
    (hrev : ¬(gen != 0 && c.jwkGen != gen && (c.verdict == Follow.vUserSig || c.jwkChanged || c.aliasMissing > 0)) = true)
    (href : (h.accept c).1 ≠ Follow.vOk) :
    (Follow.commitNextGen s h nowMs gen).kind = Follow.commitFatal ↔
      (s.slot s.base).badFails + 1 ≥ Follow.maxRefusals := by
  unfold Follow.commitNextGen
  rw [hr]
  dsimp only
  simp only [hwait, hrev]
  have hne : ((h.accept c).1 == Follow.vOk) = false := by
    cases hb : ((h.accept c).1 == Follow.vOk)
    · rfl
    · exact absurd (beq_iff_eq.mp hb) href
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  unfold Follow.Sched.refetch
  dsimp only
  by_cases hf : (s.slot s.base).badFails + 1 ≥ Follow.maxRefusals
  · simp [hf]
  · simp only [hf, ↓reduceIte, iff_false]
    decide

/-- `Sched.limit` never exceeds the fetch-ahead window `s.base + s.window` and always respects a
non-zero `--to` stop bound `s.stop`. -/
theorem follower_sched_limit_bounds (s : Follow.Sched) :
    s.limit ≤ s.base + s.window.toUInt64 ∧
    (s.stop ≠ 0 → s.limit ≤ s.stop) := by
  unfold Follow.Sched.limit
  dsimp only [Id.run, bind, pure]
  have h1 : ∀ (hi : UInt64), hi ≤ s.base + s.window.toUInt64 →
      (if (s.stop != 0 && decide (s.stop < hi)) = true then s.stop else hi) ≤ s.base + s.window.toUInt64 ∧
      (s.stop ≠ 0 → (if (s.stop != 0 && decide (s.stop < hi)) = true then s.stop else hi) ≤ s.stop) := by
    intro hi hhi
    constructor
    · cases hs : (s.stop != 0 && decide (s.stop < hi))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hhi
      · simp only [↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hs.2))
          (UInt64.le_iff_toNat_le.mp hhi))
    · intro hstop
      cases hs : (s.stop != 0 && decide (s.stop < hi))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnotlt : ¬ s.stop.toNat < hi.toNat := by
          intro hlt
          have ht : (s.stop != 0 && decide (s.stop < hi)) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨hstop, UInt64.lt_iff_toNat_lt.mpr hlt⟩
          rw [hs] at ht; cases ht
        exact UInt64.le_iff_toNat_le.mpr (by omega)
      · simp only [↓reduceIte]
        exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  cases ha : (s.hasTip && decide (s.tip + 1 + s.ahead.toUInt64 < s.base + s.window.toUInt64))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hb : (!s.hasTip && decide (s.base + s.ahead.toUInt64 < s.base + s.window.toUInt64))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact h1 _ (UInt64.le_iff_toNat_le.mpr (Nat.le_refl _))
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact h1 _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hb.2)))
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact h1 _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ha.2)))

/-- Exponential fetch backoff is always clamped to `[100 ms, 5000 ms]`. -/
theorem follower_backoffMs_bounds (fails : Nat) :
    100 ≤ Follow.backoffMs fails ∧ Follow.backoffMs fails ≤ 5000 := by
  unfold Follow.backoffMs
  by_cases h6 : fails ≥ 6
  · simp [h6]
  · simp only [h6, ↓reduceIte]
    have hpow : 1 ≤ 1 <<< fails := by
      have : fails = 0 ∨ fails = 1 ∨ fails = 2 ∨ fails = 3 ∨ fails = 4 ∨ fails = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    omega

end FollowerProofs

-- ============================================================================
-- Section 2: `RunCheckpoint` — UTC Formatting & Chain-Link Validation
-- ============================================================================

section RunCheckpointProofs

theorem runCheckpoint_usage_nonempty : checkpointUsage.utf8ByteSize > 0 := by
  decide +kernel

theorem runCheckpoint_utcString_epoch :
    utcString 0 = "1970-01-01 00:00:00.000 UTC" := by
  decide +kernel

theorem runCheckpoint_utcString_ms_padding :
    utcString 7 = "1970-01-01 00:00:00.007 UTC" ∧
    utcString 42 = "1970-01-01 00:00:00.042 UTC" := by
  decide +kernel

/-- Leap-day accuracy: 2000 (divisible by 400) and 2024 (divisible by 4) have Feb 29,
while 2100 (divisible by 100 but not 400) advances directly from Feb 28 to Mar 01. -/
theorem runCheckpoint_utcString_leap_years :
    utcString 951782400000 = "2000-02-29 00:00:00.000 UTC" ∧
    utcString 1709251199999 = "2024-02-29 23:59:59.999 UTC" ∧
    utcString 4107542400000 = "2100-03-01 00:00:00.000 UTC" := by
  decide +kernel

private def hinnantB (y : Nat) : Nat := 365 * y + y / 4 - y / 100
private def hinnantYoe (d : Nat) : Nat := (d - d / 1460 + d / 36524 - d / 146096) / 365

private theorem hinnantYoe_mono (a b : Nat) (h : a ≤ b) : hinnantYoe a ≤ hinnantYoe b := by
  unfold hinnantYoe
  have h1 : ∀ x, x - x / 1460 + x / 36524 - x / 146096 ≤
      (x + 1) - (x + 1) / 1460 + (x + 1) / 36524 - (x + 1) / 146096 := fun x => by omega
  have h2 : ∀ k, a - a / 1460 + a / 36524 - a / 146096 ≤
      (a + k) - (a + k) / 1460 + (a + k) / 36524 - (a + k) / 146096 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => have := h1 (a + k); omega
  have h3 := h2 (b - a)
  rw [Nat.add_sub_cancel' h] at h3
  exact Nat.div_le_div_right h3

private theorem hinnantYoe_at_B (y : Nat) (hy : y < 400) : hinnantYoe (hinnantB y) = y := by
  unfold hinnantYoe hinnantB
  let c := y / 100
  let q := (y % 100) / 4
  have h1 : (365 * y + y / 4 - y / 100) / 1460 = 25 * c + q := by omega
  have h2 : (365 * y + y / 4 - y / 100) / 36524 = c := by omega
  have h3 : (365 * y + y / 4 - y / 100) / 146096 = 0 := by omega
  omega

private theorem hinnantYoe_at_B_pred (y : Nat) (hy : y < 400) : hinnantYoe (hinnantB (y + 1) - 1) = y := by
  unfold hinnantYoe hinnantB
  let c := y / 100
  let q := (y % 100) / 4
  let r := y % 4
  let d := 365 * (y + 1) + (y + 1) / 4 - (y + 1) / 100 - 1
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3
  · have h1 : d / 1460 = 25 * c + q := by omega
    have h2 : d / 36524 = c := by omega
    have h3 : d / 146096 = 0 := by omega
    omega
  · have h1 : d / 1460 = 25 * c + q := by omega
    have h2 : d / 36524 = c := by omega
    have h3 : d / 146096 = 0 := by omega
    omega
  · have h1 : d / 1460 = 25 * c + q := by omega
    have h2 : d / 36524 = c := by omega
    have h3 : d / 146096 = 0 := by omega
    omega
  · by_cases hq24 : q = 24
    · by_cases hc3 : c = 3
      · have hy399 : y = 399 := by omega
        subst hy399; decide
      · have h1 : d / 1460 = 25 * c + 25 := by omega
        have h2 : d / 36524 = c := by omega
        have h3 : d / 146096 = 0 := by omega
        omega
    · have h1 : d / 1460 = 25 * c + q + 1 := by omega
      have h2 : d / 36524 = c := by omega
      have h3 : d / 146096 = 0 := by omega
      omega

private theorem hinnant_doy_exact (d : Nat) (hd : d < 146097) :
    hinnantB (hinnantYoe d) ≤ d ∧ d - hinnantB (hinnantYoe d) ≤ 365 := by
  have hfy : hinnantYoe d < 400 := by unfold hinnantYoe; omega
  have hlo : hinnantB (hinnantYoe d) ≤ d := by
    apply Classical.byContradiction
    intro hlt
    cases hfz : hinnantYoe d with
    | zero => unfold hinnantB at hlt; omega
    | succ y =>
      rw [hfz] at hlt
      have hm := hinnantYoe_mono d (hinnantB (y + 1) - 1) (by omega)
      rw [hinnantYoe_at_B_pred y (by omega), hfz] at hm
      omega
  have hhi : d - hinnantB (hinnantYoe d) ≤ 365 := by
    by_cases hlast : hinnantYoe d = 399
    · rw [hlast]
      have h399 : hinnantB 399 = 145731 := rfl
      omega
    · have hlt_next : d < hinnantB (hinnantYoe d + 1) := by
        apply Classical.byContradiction
        intro hge
        have hm := hinnantYoe_mono (hinnantB (hinnantYoe d + 1)) d (by omega)
        rw [hinnantYoe_at_B (hinnantYoe d + 1) (by omega)] at hm
        omega
      have hdiff : hinnantB (hinnantYoe d + 1) - hinnantB (hinnantYoe d) ≤ 366 := by
        unfold hinnantB; omega
      omega
  exact ⟨hlo, hhi⟩

/-- Universal overflow-free calendar & clock bounds for Hinnant's civil-from-days computation in
`utcString` across EVERY 64-bit millisecond timestamp `ms : UInt64`:
month ∈ [1, 12], day ∈ [1, 31], hour < 24, minute < 60, second < 60, msPart < 1000,
and no intermediate `UInt64` operation ever wraps around. -/
theorem runCheckpoint_utcString_calendar_bounds (ms : UInt64) :
    let secs := ms / 1000
    let days := secs / 86400
    let rem := secs % 86400
    let z := days + 719468
    let era := z / 146097
    let doe := z - era * 146097
    let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
    let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
    let mp := (5 * doy + 2) / 153
    let d := doy - (153 * mp + 2) / 5 + 1
    let m := if mp < 10 then mp + 3 else mp - 9
    let msPart := ms % 1000
    1 ≤ m.toNat ∧ m.toNat ≤ 12 ∧
    1 ≤ d.toNat ∧ d.toNat ≤ 31 ∧
    (rem / 3600).toNat < 24 ∧
    (rem % 3600 / 60).toNat < 60 ∧
    (rem % 60).toNat < 60 ∧
    msPart.toNat < 1000 := by
  dsimp only
  have hms : ms.toNat < 2 ^ 64 := ms.toBitVec.isLt
  have hsecs_eq : (ms / 1000).toNat = ms.toNat / 1000 := by rw [UInt64.toNat_div]; rfl
  have hdays_eq : (ms / 1000 / 86400).toNat = ms.toNat / 1000 / 86400 := by
    rw [UInt64.toNat_div, hsecs_eq]; rfl
  have hrem_eq : (ms / 1000 % 86400).toNat = ms.toNat / 1000 % 86400 := by
    rw [UInt64.toNat_mod, hsecs_eq]; rfl
  have hrem_lt : (ms / 1000 % 86400).toNat < 86400 := by rw [hrem_eq]; omega
  have hdays_bound : (ms / 1000 / 86400).toNat < 220000000000 := by rw [hdays_eq]; omega
  have hz_eq : (ms / 1000 / 86400 + 719468).toNat = (ms / 1000 / 86400).toNat + 719468 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by change (ms / 1000 / 86400).toNat + 719468 < 2 ^ 64; omega)
  let z := ms / 1000 / 86400 + 719468
  have hz_lt : z.toNat < 220001000000 := by change (ms / 1000 / 86400 + 719468).toNat < _; omega
  have hera_eq : (z / 146097).toNat = z.toNat / 146097 := by rw [UInt64.toNat_div]; rfl
  have hprod_eq : (z / 146097 * 146097).toNat = (z.toNat / 146097) * 146097 := by
    rw [UInt64.toNat_mul, hera_eq]
    exact Nat.mod_eq_of_lt (by change z.toNat / 146097 * 146097 < 2 ^ 64; omega)
  have hprod_le : (z / 146097 * 146097).toNat ≤ z.toNat := by rw [hprod_eq]; omega
  have hdoe_eq : (z - z / 146097 * 146097).toNat = z.toNat - (z.toNat / 146097) * 146097 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hprod_le), hprod_eq]
  let doe := z - z / 146097 * 146097
  have hdoe_lt : doe.toNat < 146097 := by change (z - z / 146097 * 146097).toNat < 146097; omega
  have hd1 : (doe / 1460).toNat = doe.toNat / 1460 := by rw [UInt64.toNat_div]; rfl
  have hd2 : (doe / 36524).toNat = doe.toNat / 36524 := by rw [UInt64.toNat_div]; rfl
  have hd3 : (doe / 146096).toNat = doe.toNat / 146096 := by rw [UInt64.toNat_div]; rfl
  have hsub1 : (doe - doe / 1460).toNat = doe.toNat - doe.toNat / 1460 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hd1]
  have hadd1 : (doe - doe / 1460 + doe / 36524).toNat = doe.toNat - doe.toNat / 1460 + doe.toNat / 36524 := by
    rw [UInt64.toNat_add, hsub1, hd2]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub2 : (doe - doe / 1460 + doe / 36524 - doe / 146096).toNat =
      doe.toNat - doe.toNat / 1460 + doe.toNat / 36524 - doe.toNat / 146096 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd1, hd3]
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  have hyoe_eq : yoe.toNat = hinnantYoe doe.toNat := by
    change ((doe - doe / 1460 + doe / 36524 - doe / 146096) / 365).toNat = _
    rw [UInt64.toNat_div, hsub2]; rfl
  have hyoe_le : yoe.toNat ≤ 399 := by rw [hyoe_eq]; unfold hinnantYoe; omega
  have h365 : (365 * yoe).toNat = 365 * yoe.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by change 365 * yoe.toNat < 2 ^ 64; omega)
  have hy4 : (yoe / 4).toNat = yoe.toNat / 4 := by rw [UInt64.toNat_div]; rfl
  have hy100 : (yoe / 100).toNat = yoe.toNat / 100 := by rw [UInt64.toNat_div]; rfl
  have hadd2 : (365 * yoe + yoe / 4).toNat = 365 * yoe.toNat + yoe.toNat / 4 := by
    rw [UInt64.toNat_add, h365, hy4]; exact Nat.mod_eq_of_lt (by omega)
  have hsub3 : (365 * yoe + yoe / 4 - yoe / 100).toNat = hinnantB yoe.toNat := by
    unfold hinnantB
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd2, hy100]
  have ⟨hex_lo, hex_hi⟩ := hinnant_doy_exact doe.toNat hdoe_lt
  have hbase_le : (365 * yoe + yoe / 4 - yoe / 100).toNat ≤ doe.toNat := by
    rw [hsub3, hyoe_eq]; exact hex_lo
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  have hdoy_eq : doy.toNat = doe.toNat - hinnantB (hinnantYoe doe.toNat) := by
    change (doe - (365 * yoe + yoe / 4 - yoe / 100)).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hbase_le), hsub3, hyoe_eq]
  have hdoy_le : doy.toNat ≤ 365 := by rw [hdoy_eq]; exact hex_hi
  have h5doy : (5 * doy + 2).toNat = 5 * doy.toNat + 2 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    have hmul : (5 : UInt64).toNat * doy.toNat % 2 ^ 64 = 5 * doy.toNat := Nat.mod_eq_of_lt (by change 5 * doy.toNat < 2 ^ 64; omega)
    rw [hmul]
    exact Nat.mod_eq_of_lt (by change 5 * doy.toNat + 2 < 2 ^ 64; omega)
  let mp := (5 * doy + 2) / 153
  have hmp_eq : mp.toNat = (5 * doy.toNat + 2) / 153 := by
    change ((5 * doy + 2) / 153).toNat = _
    rw [UInt64.toNat_div, h5doy]; rfl
  have hmp_le : mp.toNat ≤ 11 := by omega
  have h153 : (153 * mp + 2).toNat = 153 * mp.toNat + 2 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    have hmul : (153 : UInt64).toNat * mp.toNat % 2 ^ 64 = 153 * mp.toNat := Nat.mod_eq_of_lt (by change 153 * mp.toNat < 2 ^ 64; omega)
    rw [hmul]
    exact Nat.mod_eq_of_lt (by change 153 * mp.toNat + 2 < 2 ^ 64; omega)
  have hmo_start : ((153 * mp + 2) / 5).toNat = (153 * mp.toNat + 2) / 5 := by
    rw [UInt64.toNat_div, h153]; rfl
  have hmo_le : ((153 * mp + 2) / 5).toNat ≤ doy.toNat := by omega
  have hd_eq : (doy - (153 * mp + 2) / 5 + 1).toNat = doy.toNat - (153 * mp.toNat + 2) / 5 + 1 := by
    have hsub4 : (doy - (153 * mp + 2) / 5).toNat = doy.toNat - (153 * mp.toNat + 2) / 5 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hmo_le), hmo_start]
    rw [UInt64.toNat_add, hsub4]
    exact Nat.mod_eq_of_lt (by change doy.toNat - (153 * mp.toNat + 2) / 5 + 1 < 2 ^ 64; omega)
  have hd_bounds : 1 ≤ (doy - (153 * mp + 2) / 5 + 1).toNat ∧
      (doy - (153 * mp + 2) / 5 + 1).toNat ≤ 31 := by
    rw [hd_eq]; omega
  have hm_bounds : 1 ≤ (if mp < 10 then mp + 3 else mp - 9).toNat ∧
      (if mp < 10 then mp + 3 else mp - 9).toNat ≤ 12 := by
    by_cases h10 : mp < 10
    · simp only [h10, ↓reduceIte]
      have h10n : mp.toNat < 10 := UInt64.lt_iff_toNat_lt.mp h10
      have hadd : (mp + 3).toNat = mp.toNat + 3 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change mp.toNat + 3 < 2 ^ 64; omega)
      omega
    · simp only [h10, ↓reduceIte]
      have hge10 : 10 ≤ mp.toNat := by
        have : ¬ mp.toNat < 10 := fun hlt => h10 (UInt64.lt_iff_toNat_lt.mpr hlt)
        omega
      have hsub : (mp - 9).toNat = mp.toNat - 9 :=
        UInt64.toNat_sub_of_le mp 9 (UInt64.le_iff_toNat_le.mpr (by change 9 ≤ mp.toNat; omega))
      omega
  have hhour : (ms / 1000 % 86400 / 3600).toNat < 24 := by
    rw [UInt64.toNat_div]; change (ms / 1000 % 86400).toNat / 3600 < 24; omega
  have hmin : (ms / 1000 % 86400 % 3600 / 60).toNat < 60 := by
    rw [UInt64.toNat_div, UInt64.toNat_mod]
    change (ms / 1000 % 86400).toNat % 3600 / 60 < 60; omega
  have hsec : (ms / 1000 % 86400 % 60).toNat < 60 := by
    rw [UInt64.toNat_mod]; change (ms / 1000 % 86400).toNat % 60 < 60; omega
  have hmsPart : (ms % 1000).toNat < 1000 := by
    rw [UInt64.toNat_mod]; change ms.toNat % 1000 < 1000; omega
  exact ⟨hm_bounds.1, hm_bounds.2, hd_bounds.1, hd_bounds.2, hhour, hmin, hsec, hmsPart⟩

/-- `checkpointMain`'s `linkBroken` acceptance guard (lines 245–248 of `RunCheckpoint.lean`):
a checkpoint is printed `VALID` (`c.ok && !linkBroken`) ONLY if verification passed, any non-genesis
checkpoint carries a previous digest, and any checkpoint immediately following `plan.prev` passes
`Follow.linkOk`. -/
theorem runCheckpoint_linkBroken_sound (s : Sui.Summary) (plan : Startup.Plan) (seq : UInt64)
    (c : Follow.Checked) :
    let linkBroken :=
      (s.sequenceNumber != 0 && !s.hasPrevious) ||
      (plan.hasPrev && plan.prev.sequenceNumber + 1 == seq && !Follow.linkOk plan.prev c)
    (c.ok && !linkBroken) = true ↔
      c.ok = true ∧
      (s.sequenceNumber = 0 ∨ s.hasPrevious = true) ∧
      (plan.hasPrev = true → plan.prev.sequenceNumber + 1 = seq → Follow.linkOk plan.prev c = true) := by
  dsimp only
  cases hok : c.ok <;> cases hhas : s.hasPrevious <;> cases hp : plan.hasPrev <;>
    cases hl : Follow.linkOk plan.prev c <;>
    simp

end RunCheckpointProofs

-- ============================================================================
-- Section 3: `RunBundle` — Epoch Bundle Walk Termination & Safety
-- ============================================================================

section RunBundleProofs

theorem runBundle_usage_nonempty : bundleUsage.utf8ByteSize > 0 := by
  decide +kernel

/-- Default `--walkers 8` in `bundleMain` is always within `[1, Walkers.maxParts]`. -/
theorem runBundle_default_walkers_valid :
    1 ≤ (8 : Nat) ∧ (8 : Nat) ≤ Walkers.maxParts := by
  decide

/-- Exact characterization of `Sui.Walk.done` used by `bundleMain`'s sequential walk loop. -/
theorem runBundle_walk_done_iff (bd : Sui.Bundle) (w : Sui.Walk) :
    Sui.Walk.done bd w = true ↔ w.err ≠ "" ∨ w.next ≥ bd.entries.size := by
  unfold Sui.Walk.done
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]

/-- Once `Walk.done` holds, `Walk.step` is an exact fixed point. -/
theorem runBundle_walk_step_done_fixed (bd : Sui.Bundle) (w : Sui.Walk)
    (h : Sui.Walk.done bd w = true) :
    Sui.Walk.step bd w = w := by
  unfold Sui.Walk.step
  simp [h]

/-- Termination progress law for `bundleMain`'s sequential walk (`while !(Walk.done bd w)`):
every non-terminal `Walk.step` EITHER records a non-empty error (making `Walk.done = true` at once)
OR advances `w.next` by exactly 1 toward `bd.entries.size`. -/
theorem runBundle_walk_step_progress_or_error (bd : Sui.Bundle) (w : Sui.Walk)
    (h : Sui.Walk.done bd w = false) :
    (Sui.Walk.step bd w).err ≠ "" ∨ (Sui.Walk.step bd w).next = w.next + 1 := by
  unfold Sui.Walk.step
  dsimp only [Id.run, bind, pure]
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  cases hc : bd.certified w.next with
  | none =>
    left
    unfold Sui.Walk.failed
    intro heq
    have hsz := congrArg String.utf8ByteSize heq
    simp only [String.utf8ByteSize_append, toString] at hsz
    have hpos : ("entry " : String).utf8ByteSize = 6 := rfl
    have hz : ("" : String).utf8ByteSize = 0 := rfl
    omega
  | some c =>
    dsimp only
    cases hwhy : (Sui.checkEntry w.committee w.epoch (w.last.digest.size != 0) w.last.sequenceNumber c w.next != "")
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Sui.Walk.advance
      dsimp only
      split
      · left
        unfold Sui.Walk.failed
        intro heq
        have hsz := congrArg String.utf8ByteSize heq
        simp only [String.utf8ByteSize_append, toString] at hsz
        have hpos : ("entry " : String).utf8ByteSize = 6 := rfl
        have hz : ("" : String).utf8ByteSize = 0 := rfl
        omega
      · split
        · left
          unfold Sui.Walk.failed
          intro heq
          have hsz := congrArg String.utf8ByteSize heq
          simp only [String.utf8ByteSize_append, toString] at hsz
          have hpos : ("entry " : String).utf8ByteSize = 6 := rfl
          have hz : ("" : String).utf8ByteSize = 0 := rfl
          omega
        · right; rfl
    · simp only [↓reduceIte]
      left
      unfold Sui.Walk.failed
      exact bne_iff_ne.mp hwhy

/-- `Walk.genesis` immediately rejects any bundle carrying a parse error and marks the walk done. -/
theorem runBundle_walk_genesis_bad_bundle (bd : Sui.Bundle) (anchor : ByteArray)
    (herr : bd.err ≠ "") :
    (Sui.Walk.genesis bd anchor).err = bd.err ∧
    Sui.Walk.done bd (Sui.Walk.genesis bd anchor) = true := by
  unfold Sui.Walk.genesis
  dsimp only [Id.run, bind, pure]
  have hne : (bd.err != "") = true := bne_iff_ne.mpr herr
  simp only [hne, ↓reduceIte, Sui.Walk.failed, Sui.Walk.done]
  exact ⟨trivial, by simp⟩

/-- `Walk.genesis` refuses a bundle with empty genesis checkpoint (`bd.genesis.len = 0`). -/
theorem runBundle_walk_genesis_no_genesis (bd : Sui.Bundle) (anchor : ByteArray)
    (hok : bd.err = "") (h0 : bd.genesis.len = 0) :
    (Sui.Walk.genesis bd anchor).err = "the bundle has no genesis checkpoint" ∧
    Sui.Walk.done bd (Sui.Walk.genesis bd anchor) = true := by
  unfold Sui.Walk.genesis
  dsimp only [Id.run, bind, pure]
  simp only [hok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0, beq_self_eq_true,
    Sui.Walk.failed]
  refine ⟨trivial, ?_⟩
  unfold Sui.Walk.done
  have hne : ("the bundle has no genesis checkpoint" != "") = true := by decide
  simp [hne]

end RunBundleProofs

-- ============================================================================
-- Section 4: `RunReplay` — Tally Conservation & Exit-Code Soundness
-- ============================================================================

section RunReplayProofs

open Sui.Exec

theorem runReplay_usage_nonempty : replayUsage.utf8ByteSize > 0 := by
  decide +kernel

/-- All 11 transaction classes map bijectively into `0..10` (`perClass` array bounds). -/
theorem runReplay_txClass_bijection (c : TxClass) :
    c.toNat < 11 ∧ TxClass.ofNat c.toNat = c := by
  cases c <;> exact ⟨by decide, rfl⟩

/-- Per-class tally conservation predicate: every class bucket satisfies
`executed = matched + mismatched` and `total = executed + unsupported`. -/
def ClassCountsConserved (cc : ClassCounts) : Prop :=
  cc.executed = cc.matched + cc.mismatched ∧
  cc.total = cc.executed + cc.unsupported

/-- Full `ReplayAcc` accounting invariant for a single checkpoint replay after `k` transactions. -/
def ReplayAccInvariant (acc : ReplayAcc) (k : Nat) : Prop :=
  acc.executed = acc.matched + acc.mismatched ∧
  acc.matched + acc.mismatched + acc.unsupported = k ∧
  acc.perClass.size = 11 ∧
  (∀ i, i < 11 → ClassCountsConserved acc.perClass[i]!)

/-- `ReplayAcc.init` establishes the accounting invariant at `k = 0`. -/
theorem runReplay_acc_init_invariant (env : ReplayEnv) :
    ReplayAccInvariant (ReplayAcc.init env) 0 ∧
    (ReplayAcc.init env).firstMismatch = "" := by
  unfold ReplayAcc.init ReplayAccInvariant ClassCountsConserved
  refine ⟨⟨rfl, rfl, by simp, ?_⟩, rfl⟩
  intro i hi
  have hlt : i < (Array.replicate 11 (⟨0, 0, 0, 0, 0⟩ : ClassCounts)).size := by simp [hi]
  rw [getElem!_pos _ i hlt]
  simp

/-- Single-transaction tally conservation, mismatch monotonicity, sticky `firstMismatch`, and
per-class conservation for `ReplayAcc.applyOutcome`. -/
theorem runReplay_applyOutcome_invariant (acc : ReplayAcc) (k : Nat)
    (blob : ByteArray) (idx : Sui.Index) (cpSeq visEp : UInt64)
    (out : SingleTxReplayOutcome) (hinv : ReplayAccInvariant acc k) :
    let acc' := acc.applyOutcome blob idx cpSeq visEp out
    ReplayAccInvariant acc' (k + 1) ∧
    acc'.mismatched ≥ acc.mismatched ∧
    (acc.firstMismatch ≠ "" → acc'.firstMismatch = acc.firstMismatch) ∧
    (out.supported = true → out.matched = false → acc'.mismatched = acc.mismatched + 1) := by
  rcases hinv with ⟨hexec, htot, hpsz, hpc⟩
  have hci : out.txClass.toNat < 11 := (runReplay_txClass_bijection out.txClass).1
  have hcc0 := hpc out.txClass.toNat hci
  have hset_conserved :
      ∀ (cc' : ClassCounts), ClassCountsConserved cc' →
        (acc.perClass.set! out.txClass.toNat cc').size = 11 ∧
        ∀ i, i < 11 → ClassCountsConserved (acc.perClass.set! out.txClass.toNat cc')[i]! := by
    intro cc' hcc'
    have hsz' : (acc.perClass.set! out.txClass.toNat cc').size = 11 := by
      change (acc.perClass.setIfInBounds out.txClass.toNat cc').size = 11
      rw [Array.size_setIfInBounds]; exact hpsz
    refine ⟨hsz', ?_⟩
    intro i hi
    have hilt' : i < (acc.perClass.set! out.txClass.toNat cc').size := by omega
    have hilt'' : i < (acc.perClass.setIfInBounds out.txClass.toNat cc').size := hilt'
    have hilt : i < acc.perClass.size := by omega
    rw [getElem!_pos _ i hilt']
    change ClassCountsConserved ((acc.perClass.setIfInBounds out.txClass.toNat cc')[i]'hilt'')
    rw [Array.getElem_setIfInBounds hilt]
    by_cases heq : out.txClass.toNat = i
    · simp only [heq, ↓reduceIte]
      exact hcc'
    · simp only [heq, ↓reduceIte]
      have hprev := hpc i hi
      rwa [getElem!_pos acc.perClass i hilt] at hprev
  unfold ReplayAcc.applyOutcome ReplayAccInvariant
  dsimp only [Id.run, bind, pure]
  cases hsup : out.supported
  · simp only [Bool.not_false, ↓reduceIte]
    have hcc' : ClassCountsConserved
        { acc.perClass[out.txClass.toNat]! with
          total := acc.perClass[out.txClass.toNat]!.total + 1,
          unsupported := acc.perClass[out.txClass.toNat]!.unsupported + 1 } := by
      unfold ClassCountsConserved at hcc0 ⊢; dsimp only; omega
    have ⟨hsz', hpc'⟩ := hset_conserved _ hcc'
    exact ⟨⟨hexec, by omega, hsz', hpc'⟩, Nat.le_refl _, fun _ => trivial, fun h => by cases h⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hmat : out.matched
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcc' : ClassCountsConserved
          { acc.perClass[out.txClass.toNat]! with
            total := acc.perClass[out.txClass.toNat]!.total + 1,
            executed := acc.perClass[out.txClass.toNat]!.executed + 1,
            mismatched := acc.perClass[out.txClass.toNat]!.mismatched + 1 } := by
        unfold ClassCountsConserved at hcc0 ⊢; dsimp only; omega
      have ⟨hsz', hpc'⟩ := hset_conserved _ hcc'
      refine ⟨⟨by omega, by omega, hsz', hpc'⟩, by omega, ?_, fun _ _ => trivial⟩
      intro hfm
      have hbeq : (acc.firstMismatch == "") = false := by
        cases hb : (acc.firstMismatch == "")
        · rfl
        · exact absurd (beq_iff_eq.mp hb) hfm
      simp [hbeq]
    · simp only [↓reduceIte]
      have hcc' : ClassCountsConserved
          { acc.perClass[out.txClass.toNat]! with
            total := acc.perClass[out.txClass.toNat]!.total + 1,
            executed := acc.perClass[out.txClass.toNat]!.executed + 1,
            matched := acc.perClass[out.txClass.toNat]!.matched + 1 } := by
        unfold ClassCountsConserved at hcc0 ⊢; dsimp only; omega
      have ⟨hsz', hpc'⟩ := hset_conserved _ hcc'
      exact ⟨⟨by omega, by omega, hsz', hpc'⟩, Nat.le_refl _, fun _ => trivial, fun _ h => by cases h⟩

/-- `ReplayAcc.toReport` sets `ok = true` if and only if `mismatched = 0`. -/
theorem runReplay_toReport_ok_iff (acc : ReplayAcc) (summary : Sui.Summary) (totalTxs : Nat) :
    (acc.toReport summary totalTxs).ok = true ↔ acc.mismatched = 0 := by
  unfold ReplayAcc.toReport
  simp only [beq_iff_eq]

private theorem replay_loop_invariant (l : List Nat) (acc0 : ReplayAcc) (k : Nat)
    (blob : ByteArray) (idx : Sui.Index) (cpSeq visEp : UInt64)
    (perTxLoaded : Array (Array InputVersion))
    (hinv : ReplayAccInvariant acc0 k) :
    ReplayAccInvariant
      (forIn (m := Id) l acc0 fun ti acc =>
        let out := replaySingleTx acc.env blob idx perTxLoaded ti
        pure (ForInStep.yield (acc.applyOutcome blob idx cpSeq visEp out))).run
      (k + l.length) := by
  induction l generalizing acc0 k with
  | nil =>
    rw [List.forIn_nil]
    simpa [Id.run, pure] using hinv
  | cons ti tis ih =>
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    let out := replaySingleTx acc0.env blob idx perTxLoaded ti
    have hstep := (runReplay_applyOutcome_invariant acc0 k blob idx cpSeq visEp out hinv).1
    have hrec := ih (acc0.applyOutcome blob idx cpSeq visEp out) (k + 1) hstep
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

/-- End-to-end single-checkpoint replay tally conservation on `Sui.Exec.replayCheckpointWithArchive`:
every transaction is accounted for (`matched + mismatched + unsupported = totalTxs`),
`executed = matched + mismatched`, all 11 `perClass` buckets conserve their counts,
and `rep.ok = true` implies `rep.mismatched = 0`. -/
theorem runReplay_checkpointWithArchive_conservation (env0 : ReplayEnv) (blob : ByteArray)
    (archiveObjs : Array ByteArray) (perTxLoaded : Array (Array InputVersion)) :
    let rep := replayCheckpointWithArchive env0 blob archiveObjs perTxLoaded
    rep.executed = rep.matched + rep.mismatched ∧
    rep.matched + rep.mismatched + rep.unsupported = rep.totalTxs ∧
    rep.perClass.size = 11 ∧
    (∀ i, i < 11 → ClassCountsConserved rep.perClass[i]!) ∧
    (rep.ok = true → rep.mismatched = 0) := by
  dsimp only
  unfold replayCheckpointWithArchive
  dsimp only [Id.run, bind, pure]
  cases hok : (prepareCheckpointReplay env0 blob archiveObjs).ok
  · simp only [Bool.not_false, ↓reduceIte]
    refine ⟨trivial, trivial, by simp, ?_, fun h => (by cases h)⟩
    intro i hi
    have hlt : i < (Array.replicate 11 (⟨0, 0, 0, 0, 0⟩ : ClassCounts)).size := by simp [hi]
    rw [getElem!_pos _ i hlt]
    simp [ClassCountsConserved]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    let prep := prepareCheckpointReplay env0 blob archiveObjs
    have hsz : ([0:prep.idx.txs.size] : Std.Legacy.Range).size = prep.idx.txs.size := by
      simp [Std.Legacy.Range.size]
    have hloop := replay_loop_invariant
      (List.range' 0 ([0:prep.idx.txs.size] : Std.Legacy.Range).size 1)
      (ReplayAcc.init prep.env) 0 blob prep.idx prep.summary.sequenceNumber prep.visEp
      perTxLoaded (runReplay_acc_init_invariant prep.env).1
    have hlen : (List.range' 0 ([0:prep.idx.txs.size] : Std.Legacy.Range).size 1).length =
        prep.idx.txs.size := by
      rw [List.length_range', hsz]
    rw [Nat.zero_add, hlen] at hloop
    dsimp only [Id.run, pure] at hloop
    rcases hloop with ⟨hex, htot, hpsz, hpc⟩
    unfold ReplayAcc.toReport
    exact ⟨hex, htot, hpsz, hpc, fun h => beq_iff_eq.mp h⟩

/-- Corollary for `Sui.Exec.replayCheckpoint` (used directly in `RunReplay.replayMain` line 291). -/
theorem runReplay_checkpoint_conservation (env0 : ReplayEnv) (blob : ByteArray) :
    let rep := replayCheckpoint env0 blob
    rep.executed = rep.matched + rep.mismatched ∧
    rep.matched + rep.mismatched + rep.unsupported = rep.totalTxs ∧
    (rep.ok = true → rep.mismatched = 0) := by
  have ⟨a, b, _, _, c⟩ := runReplay_checkpointWithArchive_conservation env0 blob #[] #[]
  exact ⟨a, b, c⟩

/-- Exact multi-checkpoint summary tally computed by `RunReplay.replayMain` (lines 231–235, 298–302). -/
structure ReplayTotals where
  totTxs : Nat
  totExec : Nat
  totMatch : Nat
  totMis : Nat
  totUnsup : Nat

def foldReplayTotals (reps : List CheckpointReplayReport) : ReplayTotals :=
  reps.foldl
    (fun acc rep =>
      ⟨acc.totTxs + rep.totalTxs, acc.totExec + rep.executed,
       acc.totMatch + rep.matched, acc.totMis + rep.mismatched,
       acc.totUnsup + rep.unsupported⟩)
    ⟨0, 0, 0, 0, 0⟩

/-- Multi-checkpoint tally conservation & exit-code soundness for `RunReplay.replayMain`
(lines 298–302, 327–328: `if totMis > 0 then Sys.exit 1`):
1. `totExec = totMatch + totMis`
2. `totMatch + totMis + totUnsup = totTxs`
3. Exit code is 0 (`totMis = 0`) if and only if EVERY replayed checkpoint had 0 mismatches. -/
theorem runReplay_multi_checkpoint_conservation_and_exit_soundness
    (reps : List CheckpointReplayReport)
    (hrep : ∀ r ∈ reps,
      r.executed = r.matched + r.mismatched ∧
      r.matched + r.mismatched + r.unsupported = r.totalTxs) :
    let t := foldReplayTotals reps
    t.totExec = t.totMatch + t.totMis ∧
    t.totMatch + t.totMis + t.totUnsup = t.totTxs ∧
    (t.totMis = 0 ↔ ∀ r ∈ reps, r.mismatched = 0) := by
  suffices ∀ (init : ReplayTotals),
      init.totExec = init.totMatch + init.totMis →
      init.totMatch + init.totMis + init.totUnsup = init.totTxs →
      let t := reps.foldl
        (fun acc rep =>
          ⟨acc.totTxs + rep.totalTxs, acc.totExec + rep.executed,
           acc.totMatch + rep.matched, acc.totMis + rep.mismatched,
           acc.totUnsup + rep.unsupported⟩) init
      t.totExec = t.totMatch + t.totMis ∧
      t.totMatch + t.totMis + t.totUnsup = t.totTxs ∧
      (t.totMis = 0 ↔ init.totMis = 0 ∧ ∀ r ∈ reps, r.mismatched = 0) by
    have ⟨h1, h2, h3⟩ := this ⟨0, 0, 0, 0, 0⟩ rfl rfl
    dsimp only [foldReplayTotals]
    exact ⟨h1, h2, by simpa using h3⟩
  induction reps with
  | nil =>
    intro init h1 h2
    exact ⟨h1, h2, ⟨fun h => ⟨h, fun _ hm => (by cases hm)⟩, fun ⟨h, _⟩ => h⟩⟩
  | cons r rs ih =>
    intro init h1 h2
    have ⟨hr1, hr2⟩ := hrep r List.mem_cons_self
    have hrec := ih
      (fun x hx => hrep x (List.mem_cons_of_mem r hx))
      ⟨init.totTxs + r.totalTxs, init.totExec + r.executed,
       init.totMatch + r.matched, init.totMis + r.mismatched,
       init.totUnsup + r.unsupported⟩
      (by dsimp only; omega)
      (by dsimp only; omega)
    rcases hrec with ⟨g1, g2, g3⟩
    dsimp only [List.foldl] at g1 g2 g3 ⊢
    refine ⟨g1, g2, ?_⟩
    rw [g3]
    constructor
    · rintro ⟨hadd, hall⟩
      refine ⟨by omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · omega
      · exact hall x hxs
    · rintro ⟨hinit, hall⟩
      have hrm := hall r List.mem_cons_self
      exact ⟨by omega, fun x hx => hall x (List.mem_cons_of_mem r hx)⟩

/-- `verifyExecResult` returning `none` certifies exact effects bytes, exact event presence/bytes,
and exact output-object count equality. -/
theorem runReplay_verifyExecResult_sound (res : ExecResult) (wantEffects : ByteArray)
    (wantEvents : Option ByteArray) (wantOutputs : Array ByteArray)
    (h : verifyExecResult res wantEffects wantEvents wantOutputs = none) :
    bytesEq res.effectsBcs wantEffects = true ∧
    res.writtenObjects.size = wantOutputs.size ∧
    (match res.eventsBcs, wantEvents with
     | none, none => True
     | some g, some w => bytesEq g w = true
     | _, _ => False) := by
  have hcmp_sz : compareWrittenObjects res.writtenObjects wantOutputs = none →
      res.writtenObjects.size = wantOutputs.size := by
    intro hcmp
    unfold compareWrittenObjects at hcmp
    dsimp only [Id.run, bind, pure] at hcmp
    by_cases hne : (res.writtenObjects.size != wantOutputs.size) = true
    · simp only [hne, ↓reduceIte] at hcmp; cases hcmp
    · exact Classical.byContradiction fun hdiff => hne (bne_iff_ne.mpr hdiff)
  unfold verifyExecResult at h
  cases hfx : bytesEq res.effectsBcs wantEffects
  · simp [hfx] at h
  · simp only [hfx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rcases res with ⟨sup, uwhy, cls, fx, ev, wo, st, gas, miss⟩
    dsimp only at h hcmp_sz ⊢
    cases ev with
    | none =>
      cases wantEvents with
      | none => exact ⟨rfl, hcmp_sz h, trivial⟩
      | some _ => cases h
    | some g =>
      cases wantEvents with
      | none => cases h
      | some w =>
        dsimp only at h ⊢
        cases hev : bytesEq g w
        · simp [hev] at h
        · simp only [hev, ↓reduceIte] at h
          exact ⟨rfl, hcmp_sz h, rfl⟩

end RunReplayProofs

end Proofs.Client.FollowerReplay
