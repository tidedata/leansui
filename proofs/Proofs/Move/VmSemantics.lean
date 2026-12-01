import Proofs.Prelude
import Move.Vm

/-!
# Formal Verification of `Move.Vm`: Execution Semantics, Stack/Call Bounds, & Vector Ops

Kernel-checked theorems proved directly on `Move.Vm` and `Move.Value` production definitions:
1. `ExecConfig`, `finalizeExecutionError` (collapse/preservation/idempotence), and `Session.init`.
2. `Session.run` entry and native invocation preconditions (arity checks, OOG, unimplemented
   native propagation, return-arity mismatch, abort substatus propagation).
3. Symbolic bytecode execution directly through `Move.Vm.Session.run`:
   - `PC_OVERFLOW`, operand stack push/pop depth laws & `EMPTY_VALUE_STACK` underflow rejection
   - Local variable lifecycle (`stLoc`, `copyLoc`, `moveLoc`, double-move violation)
   - Control flow (`nop`, `branch`, `brTrue`, `brFalse`, `abort`, `call`, `ret`, `LINKER_ERROR`)
   - Inductive call-stack depth bound (`CALL_STACK_SIZE_LIMIT = 1024` -> `CALL_STACK_OVERFLOW`)
   - Inductive operand-stack depth bound (`OPERAND_STACK_SIZE_LIMIT = 1024` -> `EXECUTION_STACK_OVERFLOW`)
4. Vector bytecode operations (`vecPack`, `vecLen`, `vecImmBorrow`, `vecPushBack`, `vecPopBack`,
   `vecUnpack`, `vecSwap`) length/bounds/abort invariants directly on `Session.run`, plus
   general `Heap.vecSwap` length preservation and involution laws.
-/

namespace Proofs.Move.VmSemantics

open Move.Format
open Move.Gas
open Move.Value
open Move.Loader
open Move.Natives
open Move.Vm

-- ============================================================================
-- Section 1: ExecConfig, VmError, finalizeExecutionError, and Session.init
-- ============================================================================

theorem execConfig_legacyVm_iff (cfg : ExecConfig) :
    cfg.legacyVm = true ↔ cfg.executionVersion < 4 := by
  simp [ExecConfig.legacyVm]

theorem execConfig_fromProtocol_legacyLayout_implies_legacyVm (pv : Nat) :
    (ExecConfig.fromProtocol pv).legacyLayoutCount = true →
      (ExecConfig.fromProtocol pv).legacyVm = true := by
  unfold ExecConfig.fromProtocol ExecConfig.legacyVm
  simp only [Bool.and_eq_true]
  intro h
  exact h.1

/-- Both `execution_version = 4` (pv `119..142`) and `execution_version = 5` (pv `≥ 143`)
run on the modern Move VM (`legacyVm = false`, `legacyLayoutCount = false`). -/
theorem execConfig_fromProtocol_v4_v5_modern (pv : Nat) (h : pv ≥ 119) :
    (ExecConfig.fromProtocol pv).legacyVm = false ∧
    (ExecConfig.fromProtocol pv).legacyLayoutCount = false := by
  unfold ExecConfig.fromProtocol ExecConfig.legacyVm Sui.Protocol.execLimits
  by_cases h143 : pv ≥ 143
  · simp [h143]
  · simp [h143, h]

theorem finalizeExecutionError_preserves_low (cfg : ExecConfig) (rawErr : Bool) (e : VmError)
    (h : e.major < 1000) :
    finalizeExecutionError cfg rawErr e = e := by
  unfold finalizeExecutionError
  have hc : (decide (e.major < 1000) || decide (e.major ≥ 2000)) = true := by simp [h]
  simp [hc]

theorem finalizeExecutionError_preserves_high (cfg : ExecConfig) (rawErr : Bool) (e : VmError)
    (h : e.major ≥ 2000) :
    finalizeExecutionError cfg rawErr e = e := by
  unfold finalizeExecutionError
  have hc : (decide (e.major < 1000) || decide (e.major ≥ 2000)) = true := by simp [h]
  simp [hc]

theorem finalizeExecutionError_legacy_raw_preserves (cfg : ExecConfig) (e : VmError)
    (hleg : cfg.legacyVm = true) :
    finalizeExecutionError cfg true e = e := by
  unfold finalizeExecutionError
  by_cases h : e.major < 1000 ∨ e.major ≥ 2000
  · simp [h]
  · simp [h, hleg]

theorem finalizeExecutionError_legacy_collapses (cfg : ExecConfig) (e : VmError)
    (hlo : 1000 ≤ e.major) (hhi : e.major < 2000) (hleg : cfg.legacyVm = true) :
    finalizeExecutionError cfg false e =
      ⟨StatusCode.VERIFICATION_ERROR, false, 0, e.modId, false, 0, 0⟩ := by
  unfold finalizeExecutionError
  have h1 : ¬(e.major < 1000) := by omega
  have h2 : ¬(e.major ≥ 2000) := by omega
  simp [h1, h2, hleg]

theorem finalizeExecutionError_modern_collapses (cfg : ExecConfig) (rawErr : Bool) (e : VmError)
    (hlo : 1000 ≤ e.major) (hhi : e.major < 2000) (hmod : cfg.legacyVm = false) :
    finalizeExecutionError cfg rawErr e =
      ⟨StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR, false, 0, e.modId, false, 0, 0⟩ := by
  unfold finalizeExecutionError
  have h1 : ¬(e.major < 1000) := by omega
  have h2 : ¬(e.major ≥ 2000) := by omega
  simp [h1, h2, hmod]

theorem finalizeExecutionError_preserves_modId (cfg : ExecConfig) (rawErr : Bool) (e : VmError) :
    (finalizeExecutionError cfg rawErr e).modId = e.modId := by
  unfold finalizeExecutionError
  split <;> try rfl
  split
  · split <;> rfl
  · rfl

theorem finalizeExecutionError_idempotent (cfg : ExecConfig) (rawErr : Bool) (e : VmError) :
    finalizeExecutionError cfg rawErr (finalizeExecutionError cfg rawErr e) =
      finalizeExecutionError cfg rawErr e := by
  by_cases h : e.major < 1000 ∨ e.major ≥ 2000
  · rcases h with h1 | h2
    · rw [finalizeExecutionError_preserves_low cfg rawErr e h1,
          finalizeExecutionError_preserves_low cfg rawErr e h1]
    · rw [finalizeExecutionError_preserves_high cfg rawErr e h2,
          finalizeExecutionError_preserves_high cfg rawErr e h2]
  · have hlo : 1000 ≤ e.major := by omega
    have hhi : e.major < 2000 := by omega
    cases hleg : cfg.legacyVm
    · rw [finalizeExecutionError_modern_collapses cfg rawErr e hlo hhi hleg]
      exact finalizeExecutionError_preserves_high cfg rawErr _
        (by simp [StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR])
    · cases rawErr
      · rw [finalizeExecutionError_legacy_collapses cfg e hlo hhi hleg]
        exact finalizeExecutionError_preserves_high cfg false _
          (by simp [StatusCode.VERIFICATION_ERROR])
      · rw [finalizeExecutionError_legacy_raw_preserves cfg e hleg,
            finalizeExecutionError_legacy_raw_preserves cfg e hleg]

theorem session_init_stack_empty (loader : Loader) (rootPkgId : Nat) (cfg : ExecConfig)
    (meter : GasMeter) (heap : Heap) (env : NativeEnv) :
    (Session.init loader rootPkgId cfg meter heap env).stack = #[] := rfl

theorem session_init_frames_empty (loader : Loader) (rootPkgId : Nat) (cfg : ExecConfig)
    (meter : GasMeter) (heap : Heap) (env : NativeEnv) :
    (Session.init loader rootPkgId cfg meter heap env).frames = #[] := rfl

theorem session_init_depthCache_size (loader : Loader) (rootPkgId : Nat) (cfg : ExecConfig)
    (meter : GasMeter) (heap : Heap) (env : NativeEnv) :
    (Session.init loader rootPkgId cfg meter heap env).depthCache.size = loader.datatypes.size := by
  simp [Session.init]

theorem session_init_depthCache_none (loader : Loader) (rootPkgId : Nat) (cfg : ExecConfig)
    (meter : GasMeter) (heap : Heap) (env : NativeEnv) (i : Nat)
    (hi : i < loader.datatypes.size) :
    (Session.init loader rootPkgId cfg meter heap env).depthCache[i]'(by simp [Session.init, hi]) = none := by
  simp [Session.init]

-- ============================================================================
-- Section 2: Kernel Stepping Lemmas & Minimal Session Harness
-- ============================================================================

private theorem forIn_loop_done {β : Type} {f : Unit → β → Id (ForInStep β)}
    {b res : β} (h : f () b = ForInStep.done res) :
    forIn (m := Id) Lean.Loop.mk b f = res := by
  change Lean.Loop.forIn Lean.Loop.mk b f = res
  rw [Lean.Loop.forIn_eq_of_monadTail]
  show (match f () b with | ForInStep.done b' => pure (f := Id) b' | ForInStep.yield b' => forIn (m := Id) Lean.Loop.mk b' f) = res
  rw [h]
  rfl

private theorem forIn_loop_yield {β : Type} {f : Unit → β → Id (ForInStep β)}
    {b b' : β} (h : f () b = ForInStep.yield b') :
    forIn (m := Id) Lean.Loop.mk b f = forIn (m := Id) Lean.Loop.mk b' f := by
  change Lean.Loop.forIn Lean.Loop.mk b f = forIn (m := Id) Lean.Loop.mk b' f
  rw [Lean.Loop.forIn_eq_of_monadTail]
  show (match f () b with | ForInStep.done r => pure (f := Id) r | ForInStep.yield r => forIn (m := Id) Lean.Loop.mk r f) = _
  rw [h]

private theorem forIn_loop_init {β : Type} {f : Unit → β → Id (ForInStep β)}
    {b1 b2 : β} (hb : b1 = b2) :
    forIn (m := Id) Lean.Loop.mk b1 f = forIn (m := Id) Lean.Loop.mk b2 f := by
  rw [hb]

private theorem forIn_loop_iter_from {β : Type} {f : Unit → β → Id (ForInStep β)}
    (state : Nat → β) (n : Nat) :
    ∀ k ≤ n,
      (∀ i < n, f () (state i) = ForInStep.yield (state (i + 1))) →
      forIn (m := Id) Lean.Loop.mk (state k) f = forIn (m := Id) Lean.Loop.mk (state n) f := by
  intro k hk hstep
  have hgen : ∀ d, k + d = n →
      forIn (m := Id) Lean.Loop.mk (state k) f = forIn (m := Id) Lean.Loop.mk (state n) f := by
    intro d
    induction d generalizing k with
    | zero =>
      intro hd; simp at hd; rw [hd]
    | succ d ih =>
      intro hd
      have hkn : k < n := by omega
      rw [forIn_loop_yield (hstep k hkn)]
      exact ih (k + 1) (by omega) (by omega)
  exact hgen (n - k) (by omega)

private theorem forIn_loop_iter2_from {β : Type} {f : Unit → β → Id (ForInStep β)}
    (sEven sOdd : Nat → β) (n : Nat)
    (h1 : ∀ k < n, f () (sEven k) = ForInStep.yield (sOdd k))
    (h2 : ∀ k < n, f () (sOdd k) = ForInStep.yield (sEven (k + 1))) :
    forIn (m := Id) Lean.Loop.mk (sEven 0) f = forIn (m := Id) Lean.Loop.mk (sEven n) f := by
  have hgen : ∀ d k, k + d = n →
      forIn (m := Id) Lean.Loop.mk (sEven k) f = forIn (m := Id) Lean.Loop.mk (sEven n) f := by
    intro d
    induction d with
    | zero => intro k hk; simp at hk; rw [hk]
    | succ d ih =>
      intro k hk
      have hkn : k < n := by omega
      rw [forIn_loop_yield (h1 k hkn), forIn_loop_yield (h2 k hkn)]
      exact ih (k + 1) (by omega)
  exact hgen n 0 (by omega)

private theorem forIn_loop_done_outcome {β : Type} {f : Unit → β → Id (ForInStep β)}
    (state : Nat → β) (n : Nat) {k : β → Id RunResult} {res : VmOutcome}
    (hdone : ∀ m, m = n → ∃ b', f () (state m) = ForInStep.done b' ∧ (k b').outcome = res) :
    (Bind.bind (forIn (m := Id) Lean.Loop.mk (state n) f) k).outcome = res := by
  obtain ⟨b', hb', hk⟩ := hdone n rfl
  show (k (forIn (m := Id) Lean.Loop.mk (state n) f)).outcome = res
  rw [forIn_loop_done hb']
  exact hk

private theorem ite_true' {c : Prop} [Decidable c] {α : Type _} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_false' {c : Prop} [Decidable c] {α : Type _} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

private theorem bool_rec_true {P : Prop} {α : Type} {b : Bool} {hr : b.Reflects P}
    {f0 : false.Reflects P → α} {f1 : true.Reflects P → α} {y : α}
    (hb : b = true) (hy : ∀ h, f1 h = y) :
    @Bool.rec (fun x => x.Reflects P → α) f0 f1 b hr = y := by
  subst hb; exact hy hr

private theorem bool_rec_false {P : Prop} {α : Type} {b : Bool} {hr : b.Reflects P}
    {f0 : false.Reflects P → α} {f1 : true.Reflects P → α} {y : α}
    (hb : b = false) (hy : ∀ h, f0 h = y) :
    @Bool.rec (fun x => x.Reflects P → α) f0 f1 b hr = y := by
  subst hb; exact hy hr

private theorem bool_rec_true_val {P : Prop} {α : Type} {b : Bool} {hr : b.Reflects P}
    {f0 : false.Reflects P → α} {y : α} (hb : b = true) :
    @Bool.rec (fun x => x.Reflects P → α) f0 (fun _ => y) b hr = y := by
  subst hb; rfl

private theorem range_forIn_eq_empty {β : Type} {a b : Nat} (hab : a = b) (init : β)
    (f : Nat → β → Id (ForInStep β)) :
    forIn (m := Id) ([a:b] : Std.Legacy.Range) init f = init := by
  subst hab
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp
  rfl

private theorem range_forIn_eq_one {β : Type} {a b : Nat} (hab : b = a + 1) (init : β)
    (f : Nat → β → Id (ForInStep β)) {b1 : β} (h : f a init = ForInStep.yield b1) :
    forIn (m := Id) ([a:b] : Std.Legacy.Range) init f = b1 := by
  subst hab
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' ([a:a+1] : Std.Legacy.Range).start
      ([a:a+1] : Std.Legacy.Range).size ([a:a+1] : Std.Legacy.Range).step = [a] := by
    simp [Std.Legacy.Range.size]
  rw [hr]
  show (match f a init with | ForInStep.done r => r | ForInStep.yield r => r) = b1
  rw [h]

private theorem bind_range_empty {β γ : Type} {a b : Nat} (hab : a = b)
    (init : β) (f : Nat → β → Id (ForInStep β)) (k : β → Id γ) :
    Bind.bind (forIn (m := Id) ([a:b] : Std.Legacy.Range) init f) k = k init := by
  show k (forIn (m := Id) ([a:b] : Std.Legacy.Range) init f) = k init
  rw [range_forIn_eq_empty hab]

private theorem bind_range_one {β γ : Type} {a b : Nat} (hab : b = a + 1)
    (init : β) (f : Nat → β → Id (ForInStep β)) (k : β → Id γ) {b1 : β}
    (h : f a init = ForInStep.yield b1) :
    Bind.bind (forIn (m := Id) ([a:b] : Std.Legacy.Range) init f) k = k b1 := by
  show k (forIn (m := Id) ([a:b] : Std.Legacy.Range) init f) = k b1
  rw [range_forIn_eq_one hab init f h]

private theorem native_match_err {r : RunResult} {e : VmError} (h : r.outcome = .err e) :
    (match r.outcome with
     | .ok _ => (pure (f := Id) ⟨r.session, .ok r.session.stack⟩ : Id RunResult)
     | other => pure (f := Id) ⟨r.session, other⟩).outcome = .err e := by
  rw [h]; rfl

private theorem native_match_unimp {r : RunResult} {a : ByteArray} {m f : String}
    (h : r.outcome = .unimplementedNative a m f) :
    (match r.outcome with
     | .ok _ => (pure (f := Id) ⟨r.session, .ok r.session.stack⟩ : Id RunResult)
     | other => pure (f := Id) ⟨r.session, other⟩).outcome = .unimplementedNative a m f := by
  rw [h]; rfl

private abbrev mkLoopState
    (ret : Option RunResult)
    (hLocals : Array Value) (heap : Heap) (env : NativeEnv) (stack : Array Value)
    (frames : Array Frame) (depthCache : Array (Option DepthFormula))
    (pc localsBase : Nat) (curFn : LoadedFunction) (curCode : Array Bytecode) (codeLen : Nat)
    (curMod : LoadedModule) (curCm : CompiledModule)
    (curTyArgs : Array RuntimeType) (curTyNodes : Array UInt64) (curTyNodesSum : UInt64)
    (meter : GasMeter) (gasLeft insExec shCur shHwm ssCur ssHwm shNext shMult ssNext ssMult insNext insMult : UInt64) :=
  (ret, hLocals, heap, env, stack, frames, depthCache, pc, localsBase, curFn, curCode, codeLen,
   curMod, curCm, curTyArgs, curTyNodes, curTyNodesSum, meter, gasLeft, insExec, shCur, shHwm,
   ssCur, ssHwm, shNext, shMult, ssNext, ssMult, insNext, insMult)

private def mkFreeMeter (ins sh shH ss ssH : UInt64) (numNat : UInt64 := 0) : GasMeter :=
  ⟨15, default, 1000000000, 1, 1000000000, false,
   shH, sh, none, 0, ssH, ss, none, 0, ins, none, 0, numNat,
   StatusCode.EXECUTED, ⟨false, true, true⟩, ⟨true, true, true⟩⟩

private abbrev freeMeter : GasMeter := mkFreeMeter 0 0 0 0 0

private def modernCfg (vecMax : UInt64 := 1024) : ExecConfig :=
  ⟨vecMax, none, 256, false, LATEST_EXECUTION_VERSION, false⟩

private def testAddr32 (lastByte : UInt8) : ByteArray :=
  ByteArray.mk ((Array.replicate 31 (0 : UInt8)).push lastByte)

private def mkCmWithSigs (sigs : Array (Array SignatureToken) := #[]) : CompiledModule :=
  { CompiledModule.empty 6 true 0 with signatures := sigs }

private def mkFn (code : Array Bytecode) (nParams nLocals : Nat := 0) (defIdx : Nat := 0)
    (isNative : Bool := false) (name : String := "f") (nRets : Nat := 0) : LoadedFunction :=
  let u64t : SignatureToken := #[⟨TokenTag.u64, 0, 0⟩]
  ⟨0, defIdx, name, isNative, code, #[],
   match nParams with | 0 => #[] | 1 => #[u64t] | n => Array.replicate n u64t,
   match nLocals - nParams with | 0 => #[] | 1 => #[u64t] | n => Array.replicate n u64t,
   match nRets with | 0 => #[] | 1 => #[u64t] | n => Array.replicate n u64t,
   nLocals, 0⟩

private def mkLoader (fns : Array LoadedFunction) (localCalls : Array Nat := #[])
    (sigs : Array (Array SignatureToken) := #[]) (pkgAddr : ByteArray := testAddr32 0x99)
    (modName : String := "m") : Loader :=
  let cm := mkCmWithSigs sigs
  let pkg : LoadedPackage := ⟨pkgAddr, pkgAddr, 1, #[], #[], #[0], RefusalStage.none, none⟩
  let mod : LoadedModule := ⟨0, modName, cm, Array.range fns.size, #[], #[], #[], #[], localCalls⟩
  ⟨BinaryConfig.default, false, false, Heap.empty, #[pkg], #[mod], #[], fns⟩

private def mkSess (code : Array Bytecode) (nParams nLocals : Nat := 0)
    (localCalls : Array Nat := #[]) (sigs : Array (Array SignatureToken) := #[])
    (vecMax : UInt64 := 1024) : Session :=
  Session.init (mkLoader #[mkFn code nParams nLocals] localCalls sigs) 0
    (modernCfg vecMax) freeMeter Heap.empty default

private def mkSessMulti (fns : Array LoadedFunction) (localCalls : Array Nat := #[])
    (sigs : Array (Array SignatureToken) := #[]) (pkgAddr : ByteArray := testAddr32 0x99)
    (modName : String := "m") (meter : GasMeter := freeMeter) : Session :=
  Session.init (mkLoader fns localCalls sigs pkgAddr modName) 0
    (modernCfg 1024) meter Heap.empty default

/-- Compact single-function loop state constructor for `mkSess` (no `let` wrappers so `dsimp only` projects cleanly). -/
private abbrev mkSt (code : Array Bytecode) (nLocals : Nat) (localCalls : Array Nat)
    (sigs : Array (Array SignatureToken))
    (locs : Array Value) (h : Heap) (stk : Array Value) (pc : Nat)
    (m : GasMeter) (ins sh shH ss ssH : UInt64) :=
  mkLoopState none locs h default stk #[⟨0, 0, 0, nLocals, #[], #[], 0⟩] #[] pc 0
    (mkFn code 0 nLocals) code code.size
    ⟨0, "m", mkCmWithSigs sigs, #[0], #[], #[], #[], #[], localCalls⟩ (mkCmWithSigs sigs)
    #[] #[] 0 m 1000000000 ins sh shH ss ssH MAX_U64 0 MAX_U64 0 MAX_U64 0

private def copyMeter : GasMeter :=
  ⟨15, default, 1000000000, 1, 1000000000, false,
   0, 0, some 1, 0, 0, 0, none, 0, 0, some 2, 0, 0,
   StatusCode.EXECUTED, ⟨false, true, true⟩, ⟨true, true, true⟩⟩

private def copyMeterMid : GasMeter :=
  ⟨15, default, 1000000000, 1, 1000000000, false,
   1, 1, some 1, 0, 9, 9, none, 0, 3, none, 1, 0,
   StatusCode.EXECUTED, ⟨false, true, true⟩, ⟨true, true, true⟩⟩

private def copyMeterEnd : GasMeter :=
  ⟨15, default, 1000000000, 1, 1000000000, false,
   2, 2, none, 1, 17, 17, none, 0, 4, none, 1, 0,
   StatusCode.EXECUTED, ⟨false, true, true⟩, ⟨true, true, true⟩⟩

private abbrev mkStCopy (code : Array Bytecode) (locs : Array Value) (stk : Array Value)
    (pc : Nat) (m : GasMeter) (ins sh shH ss ssH shN shM insN insM : UInt64) :=
  mkLoopState none locs Heap.empty default stk #[⟨0, 0, 0, 1, #[], #[], 0⟩] #[] pc 0
    (mkFn code 0 1) code code.size
    ⟨0, "m", mkCmWithSigs #[], #[0], #[], #[], #[], #[], #[]⟩ (mkCmWithSigs #[])
    #[] #[] 0 m 1000000000 ins sh shH ss ssH shN shM MAX_U64 0 insN insM

private theorem mulHi_zero_left (b : UInt64) : Fast.mulHi 0 b = 0 := by
  unfold Fast.mulHi; simp

private theorem default_tierAt (n : UInt64) :
    Sui.Protocol.tierAt #[] n = ⟨1, none⟩ := by
  unfold Sui.Protocol.tierAt
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

private theorem fm_copyLoc1 :
    ({ copyMeter with
        gasLeft := 1000000000, instructionsExecuted := 2,
        stackHeightCurrent := 0, stackHeightHwm := 1,
        stackSizeCurrent := 1, stackSizeHwm := 1 }.charge 1 1 0 8) =
      copyMeterMid := by
  unfold GasMeter.charge copyMeter copyMeterMid Sui.Protocol.CostTable.instructionTier
  have hsub : u64SubSat 1 0 = 1 := by decide
  have hm1 : Fast.mulHi 1 1 = 0 := by decide
  have ht : Sui.Protocol.tierAt (default : Sui.Protocol.CostTable).instructionTiers 3 = ⟨1, none⟩ :=
    default_tierAt 3
  simp [Id.run, Bind.bind, pure, Pure.pure, ht, hsub, hm1, mulHi_zero_left]

private theorem fm_copyLoc2 :
    (copyMeterMid.charge 1 1 0 8) = copyMeterEnd := by
  unfold GasMeter.charge copyMeterMid copyMeterEnd Sui.Protocol.CostTable.stackHeightTier
  have hsub : u64SubSat 2 0 = 2 := by decide
  have hm1 : Fast.mulHi 1 1 = 0 := by decide
  have ht : Sui.Protocol.tierAt (default : Sui.Protocol.CostTable).stackHeightTiers 2 = ⟨1, none⟩ :=
    default_tierAt 2
  simp [Id.run, Bind.bind, pure, Pure.pure, ht, hsub, hm1, mulHi_zero_left]

private theorem u64_sub_0_0 : (0 : UInt64) - 0 = 0 := by decide
private theorem u64_sub_1_1 : (1 : UInt64) - 1 = 0 := by decide
private theorem u64_sub_2_1 : (2 : UInt64) - 1 = 1 := by decide
private theorem u64_sub_3_1 : (3 : UInt64) - 1 = 2 := by decide
private theorem u64SubSat_0_0 : u64SubSat 0 0 = 0 := by decide
private theorem u64SubSat_0_0_nat : u64SubSat 0 (0 : Nat).toUInt64 = 0 := by decide
private theorem u64SubSat_1_1 : u64SubSat 1 1 = 0 := by decide
private theorem u64SubSat_1_1_nat : u64SubSat 1 (1 : Nat).toUInt64 = 0 := by decide
private theorem u64AddSat_0_1 : u64AddSat 0 1 = 1 := by decide

private theorem mkFreeMeter_charge_eq (ins sh shH ss ssH ni pu po inc ins' sh' shH' ss' ssH' : UInt64)
    (h1 : (sh + pu < sh) = false) (h2 : (ins + ni < ins) = false) (h3 : (ss + inc < ss) = false)
    (hi : ins + ni = ins') (hsh : u64SubSat (sh + pu) po = sh')
    (hshH : (if sh + pu > shH then sh + pu else shH) = shH')
    (hss : ss + inc = ss') (hssH : (if ss + inc > ssH then ss + inc else ssH) = ssH') :
    (mkFreeMeter ins sh shH ss ssH).charge ni pu po inc = mkFreeMeter ins' sh' shH' ss' ssH' := by
  subst hi; subst hsh; subst hshH; subst hss; subst hssH
  unfold GasMeter.charge mkFreeMeter
  simp [Id.run, Bind.bind, pure, Pure.pure, h1, h2, h3, mulHi_zero_left]

private theorem fm_abort : (mkFreeMeter 1 1 1 1 1).charge 1 0 1 0 = mkFreeMeter 2 0 1 1 1 :=
  mkFreeMeter_charge_eq 1 1 1 1 1 1 0 1 0 2 0 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecPack0 : (mkFreeMeter 0 0 0 0 0).chargeVecPack 0 = mkFreeMeter 1 1 1 8 8 :=
  mkFreeMeter_charge_eq 0 0 0 0 0 1 1 0 VEC_SIZE 1 1 1 8 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecPack1 : (mkFreeMeter 0 0 0 0 0).chargeVecPack 1 = mkFreeMeter 1 0 1 8 8 :=
  mkFreeMeter_charge_eq 0 0 0 0 0 1 1 1 VEC_SIZE 1 0 1 8 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecPack2 : (mkFreeMeter 2 2 2 2 2).chargeVecPack 2 = mkFreeMeter 3 1 3 10 10 :=
  mkFreeMeter_charge_eq 2 2 2 2 2 1 1 2 VEC_SIZE 3 1 3 10 10
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecLen1 : (mkFreeMeter 3 1 1 16 16).chargeVecLen = mkFreeMeter 4 1 2 17 17 :=
  mkFreeMeter_charge_eq 3 1 1 16 16 1 1 1 PRIM_TYPE_SIZE 4 1 2 17 17
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecLen2 : (mkFreeMeter 6 1 2 25 25).chargeVecLen = mkFreeMeter 7 1 2 26 26 :=
  mkFreeMeter_charge_eq 6 1 2 25 25 1 1 1 PRIM_TYPE_SIZE 7 1 2 26 26
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecPush : (mkFreeMeter 4 2 2 17 17).chargeVecPushBack = mkFreeMeter 5 0 2 17 17 :=
  mkFreeMeter_charge_eq 4 2 2 17 17 1 0 2 0 5 0 2 17 17
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecPop0 : (mkFreeMeter 3 1 1 16 16).chargeVecPopBack = mkFreeMeter 4 1 2 16 16 :=
  mkFreeMeter_charge_eq 3 1 1 16 16 1 1 1 0 4 1 2 16 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecPop1 : (mkFreeMeter 6 1 2 25 25).chargeVecPopBack = mkFreeMeter 7 1 2 25 25 :=
  mkFreeMeter_charge_eq 6 1 2 25 25 1 1 1 0 7 1 2 25 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecPop2 : (mkFreeMeter 9 1 3 28 28).chargeVecPopBack = mkFreeMeter 10 1 3 28 28 :=
  mkFreeMeter_charge_eq 9 1 3 28 28 1 1 1 0 10 1 3 28 28
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecImmBorrow_oob : (mkFreeMeter 4 2 2 17 17).chargeVecImmBorrow = mkFreeMeter 5 1 3 25 25 :=
  mkFreeMeter_charge_eq 4 2 2 17 17 1 1 2 REFERENCE_SIZE 5 1 3 25 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecUnpack1 : (mkFreeMeter 1 1 1 8 8).chargeVecUnpack 1 = mkFreeMeter 2 1 2 8 8 :=
  mkFreeMeter_charge_eq 1 1 1 8 8 1 1 1 0 2 1 2 8 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecSwap_oob : (mkFreeMeter 5 3 3 18 18).chargeVecSwap = mkFreeMeter 6 0 3 18 18 := by
  unfold GasMeter.chargeVecSwap
  exact mkFreeMeter_charge_eq 5 3 3 18 18 1 0 3 0 6 0 3 18 18
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem fm_vecSwap : (mkFreeMeter 7 3 3 20 20).chargeVecSwap = mkFreeMeter 8 0 3 20 20 := by
  unfold GasMeter.chargeVecSwap
  exact mkFreeMeter_charge_eq 7 3 3 20 20 1 0 3 0 8 0 3 20 20
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem freeMeter_chargeNativePre (n : UInt64) :
    (mkFreeMeter 0 0 0 0 0).chargeNativeFunctionBeforeExecution n = mkFreeMeter 1 0 0 0 0 := by
  unfold GasMeter.chargeNativeFunctionBeforeExecution Sui.Protocol.legacyChargeNativePopsArgs
  exact mkFreeMeter_charge_eq 0 0 0 0 0 1 0 0 0 1 0 0 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem freeMeter1_chargeNative_ok (cost rc rs : UInt64) :
    (mkFreeMeter 1 0 0 0 0).chargeNativeFunction cost rc rs =
      mkFreeMeter 1 rc rc rs rs 1 := by
  unfold GasMeter.chargeNativeFunction Sui.Protocol.nativeFunctionThresholdExceeded
         Sui.Protocol.v2NativeFunctionCallThreshold
         GasMeter.charge GasMeter.deductGas GasMeter.ok mkFreeMeter
  have hsub : u64SubSat rc 0 = rc := by unfold u64SubSat; simp
  have hgt_rc : (if (0 : UInt64) < rc then rc else 0) = rc := by
    by_cases h : (0 : UInt64) < rc
    · simp [h]
    · simp only [h, ↓reduceIte]
      have h0 : rc.toNat = 0 := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at h; omega
      exact (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0))).symm
  have hgt_rs : (if (0 : UInt64) < rs then rs else 0) = rs := by
    by_cases h : (0 : UInt64) < rs
    · simp [h]
    · simp only [h, ↓reduceIte]
      have h0 : rs.toNat = 0 := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at h; omega
      exact (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0))).symm
  simp [Id.run, Bind.bind, pure, Pure.pure, mulHi_zero_left, u64AddSat_0_1, hsub, hgt_rc, hgt_rs]

private theorem getElem_setIfInBounds_eq {α : Type _} (a : Array α) (i : Nat) (v : α) (j : Nat)
    (hj : j < (a.setIfInBounds i v).size) :
    (a.setIfInBounds i v)[j] = if i = j then v else a[j]'(by simpa using hj) := by
  unfold Array.setIfInBounds
  split
  · by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      exact Array.getElem_set_ne _ _ hij
  · have hne : ¬i = j := by
      intro h; subst h; simp only [Array.size_setIfInBounds] at hj; contradiction
    simp [hne]

private theorem u8_mkU8_toUInt8 (a : UInt8) : (Value.mkU8 a.toUInt64).a.toUInt8 = a := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have h1 : (a.toUInt64 &&& 0xff).toNat = a.toNat := by
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
    show a.toNat &&& 255 = a.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod a.toNat 8]; exact Nat.mod_eq_of_lt a.toNat_lt
  show (a.toUInt64 &&& 0xff).toUInt8.toNat = a.toNat
  rw [UInt64.toNat_toUInt8, h1, Nat.mod_eq_of_lt a.toNat_lt]

private abbrev sigU64 : Array (Array SignatureToken) := #[#[#[⟨TokenTag.u64, 0, 0⟩]]]
private abbrev sigU8 : Array (Array SignatureToken) := #[#[#[⟨TokenTag.u8, 0, 0⟩]]]

private theorem inst_u64 (l : Loader) (m : Nat) :
    instantiateToken l m #[⟨TokenTag.u64, 0, 0⟩] #[] = some rtU64 := by
  unfold instantiateToken
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

private theorem inst_u8 (l : Loader) (m : Nat) :
    instantiateToken l m #[⟨TokenTag.u8, 0, 0⟩] #[] = some #[⟨RTTag.u8, 0, 0⟩] := by
  unfold instantiateToken
  simp only [Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

/-- Replace `Lean.Loop.forIn`'s initial state cleanly without scanning the loop body. -/
local macro "set_st " t:term : tactic =>
  `(tactic| (rw [forIn_loop_init (b2 := $t)]; rotate_left; rfl))

/-- Advance one yielding bytecode step in `Session.run`. -/
local macro "step_st " t:term : tactic =>
  `(tactic| (
    rw [forIn_loop_yield (b' := $t)]; rotate_left
    · conv => lhs; whnf
      all_goals try (
        apply bool_rec_true (hb := by
          simp [mkSt, mkStCopy, mkLoopState, mkFreeMeter, freeMeter, copyMeter,
                Value.mkU64, Value.mkU8, Value.mkBool, Value.mkContainer, Value.mkRefLocal,
                REFERENCE_SIZE, PRIMITIVE_SIZE, U128_SIZE, LEGACY_CONST_SIZE, MAX_U64, mulHi_zero_left])
        intro _; conv => lhs; whnf)
      all_goals try (
        apply bool_rec_false (hb := by
          simp [mkSt, mkStCopy, mkLoopState, mkFreeMeter, freeMeter, copyMeter,
                Value.mkU64, Value.mkU8, Value.mkBool, Value.mkContainer, Value.mkRefLocal,
                REFERENCE_SIZE, PRIMITIVE_SIZE, U128_SIZE, LEGACY_CONST_SIZE, MAX_U64, mulHi_zero_left])
        intro _; conv => lhs; whnf)
      all_goals ((simp only [mkSt, mkStCopy, mkLoopState, mkFreeMeter, copyMeter,
                             Std.Legacy.Range.forIn_eq_forIn_range',
                             u64_sub_0_0, u64_sub_1_1, u64_sub_2_1, u64_sub_3_1,
                             u64SubSat_0_0, u64SubSat_1_1]) <;> rfl)
  ))

/-- Advance one yielding bytecode step that updates `meter` via a proven `fm_*` lemma. -/
local macro "step_st_fm " hfm:term "," t:term : tactic =>
  `(tactic| (
    rw [forIn_loop_yield (b' := $t)]; rotate_left
    · conv => lhs; whnf
      all_goals try (erw [inst_u64]; conv => lhs; whnf)
      all_goals try (erw [inst_u8]; conv => lhs; whnf)
      all_goals (dsimp only [mkSt, mkLoopState, freeMeter]; erw [$hfm:term]; conv => lhs; whnf)
      all_goals try (simp only [mkSt, mkLoopState, mkFreeMeter, Std.Legacy.Range.forIn_eq_forIn_range',
                                Std.Legacy.Range.size])
      all_goals rfl
  ))

/-- Advance one yielding `vecPack 0` step at `pc = 0`. -/
local macro "step_st_vecPack0 " c:term "," t:term : tactic =>
  `(tactic| (
    rw [forIn_loop_yield (b' := $t)]; rotate_left
    · conv => lhs; whnf
      all_goals try (erw [inst_u64]; conv => lhs; whnf)
      all_goals try (erw [inst_u8]; conv => lhs; whnf)
      dsimp only [mkSt, mkLoopState, freeMeter]
      erw [fm_vecPack0]; conv => lhs; whnf
      have himm : ($c)[0]!.imm.toNat = 0 := rfl
      apply bool_rec_false (hb := by
        simp only [himm, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
                   Nat.zero_div, List.range'_zero, OPERAND_STACK_SIZE_LIMIT]
        decide)
      intro _; conv => lhs; whnf
      simp only [mkSt, mkLoopState, mkFreeMeter, himm, Std.Legacy.Range.forIn_eq_forIn_range',
                 Std.Legacy.Range.size, Nat.zero_div, List.range'_zero]
      rfl
  ))

/-- Finish `Session.run` on a terminating bytecode step (`ret`, `abort`, error). -/
local macro "done_st" : tactic =>
  `(tactic| (
    rw [forIn_loop_done]; rotate_left
    · conv => lhs; whnf
      all_goals try (
        apply bool_rec_true (hb := by
          simp [mkSt, mkStCopy, mkLoopState, mkFreeMeter, freeMeter, copyMeter,
                Value.mkU64, Value.mkU8, Value.mkBool, Value.mkContainer, Value.mkRefLocal,
                REFERENCE_SIZE, PRIMITIVE_SIZE, U128_SIZE, LEGACY_CONST_SIZE, MAX_U64, mulHi_zero_left])
        intro _; conv => lhs; whnf)
      all_goals try (
        apply bool_rec_false (hb := by
          simp [mkSt, mkStCopy, mkLoopState, mkFreeMeter, freeMeter, copyMeter,
                Value.mkU64, Value.mkU8, Value.mkBool, Value.mkContainer, Value.mkRefLocal,
                REFERENCE_SIZE, PRIMITIVE_SIZE, U128_SIZE, LEGACY_CONST_SIZE, MAX_U64, mulHi_zero_left])
        intro _; conv => lhs; whnf)
      all_goals ((simp only [mkSt, mkStCopy, mkLoopState, mkFreeMeter, copyMeter,
                             Std.Legacy.Range.forIn_eq_forIn_range',
                             u64_sub_0_0, u64_sub_1_1, u64_sub_2_1, u64_sub_3_1,
                             u64SubSat_0_0, u64SubSat_1_1]) <;> rfl)
    all_goals try rfl
  ))

/-- Finish `Session.run` on a terminating bytecode step that updates `meter` via a proven `fm_*` lemma. -/
local macro "done_st_fm " hfm:term : tactic =>
  `(tactic| (
    rw [forIn_loop_done]; rotate_left
    · conv => lhs; whnf
      all_goals try (erw [inst_u64]; conv => lhs; whnf)
      all_goals try (erw [inst_u8]; conv => lhs; whnf)
      all_goals (dsimp only [mkSt, mkLoopState, freeMeter]; erw [$hfm:term]; conv => lhs; whnf)
      all_goals try (simp only [mkSt, mkLoopState, mkFreeMeter, Std.Legacy.Range.forIn_eq_forIn_range',
                                Std.Legacy.Range.size])
      all_goals try rfl
    all_goals try rfl
  ))

/-- Unfold `Session.run` for a 0-param, 0-local non-native function straight to `Lean.Loop.forIn`. -/
local macro "enter_vm0" : tactic =>
  `(tactic| (
    unfold Session.run; dsimp only [Id.run]
    rw [ite_false' (by simp [mkSess, mkSessMulti, Session.init, mkLoader, mkFn])]
    rw [ite_false' (by simp [mkSess, mkSessMulti, Session.init, mkLoader, mkFn])]
    rw [bind_range_empty (by rfl)]
    rw [bind_range_empty (by simp [mkSess, mkSessMulti, Session.init, mkLoader, mkFn])]
    dsimp only [mkSess, mkSessMulti, Session.init, mkLoader, mkFn, modernCfg, freeMeter, mkFreeMeter]
  ))

/-- Unfold `Session.run` for a 0-param, 1-local non-native function straight to `Lean.Loop.forIn`. -/
local macro "enter_vm1" : tactic =>
  `(tactic| (
    unfold Session.run; dsimp only [Id.run]
    rw [ite_false' (by simp [mkSess, mkSessMulti, Session.init, mkLoader, mkFn])]
    rw [ite_false' (by simp [mkSess, mkSessMulti, Session.init, mkLoader, mkFn])]
    rw [bind_range_empty (by rfl)]
    rw [bind_range_one (by simp [mkSess, mkSessMulti, Session.init, mkLoader, mkFn]) (h := rfl)]
    dsimp only [mkSess, mkSessMulti, Session.init, mkLoader, mkFn, modernCfg, freeMeter, mkFreeMeter]
  ))

-- ============================================================================
-- Section 3: Session.run Pre-Loop & Native Invocation Preconditions
-- ============================================================================

theorem session_run_nonNative_arity_mismatch (s0 : Session) (fnId : Nat)
    (tyArgs : Array RuntimeType) (args : Array Value)
    (hNotNat : (s0.loader.functions[fnId]!).isNative = false)
    (hArity : args.size ≠ (s0.loader.functions[fnId]!).params.size) :
    Session.run s0 fnId tyArgs args =
      ⟨s0, .err ⟨Status.NUMBER_OF_ARGUMENTS_MISMATCH, false, 0,
        some (s0.loader.functions[fnId]!).modId, false, 0, 0⟩⟩ := by
  unfold Session.run
  dsimp only [Id.run]
  rw [ite_false' (by simp [hNotNat])]
  rw [ite_true' (by simp [hArity])]
  rfl

theorem session_run_native_arity_mismatch (s0 : Session) (fnId : Nat)
    (tyArgs : Array RuntimeType) (args : Array Value)
    (hNat : (s0.loader.functions[fnId]!).isNative = true)
    (hArity : args.size ≠ (s0.loader.functions[fnId]!).params.size) :
    (Session.run s0 fnId tyArgs args).outcome =
      .err (finalizeExecutionError s0.cfg false
        ⟨StatusCode.EMPTY_VALUE_STACK, false, 0,
         some (s0.loader.functions[fnId]!).modId, true,
         (s0.loader.functions[fnId]!).defIdx, 0⟩) := by
  unfold Session.run
  dsimp only [Id.run]
  rw [ite_true' hNat]
  rw [ite_true' (by simp [hArity])]
  rfl

theorem session_run_native_unimplemented (addr : ByteArray) (modName fnName : String)
    (hsz : addr.size ≠ 32) :
    let fn := mkFn #[] 0 0 0 true fnName 0
    let s0 := mkSessMulti #[fn] #[] #[] addr modName freeMeter
    (Session.run s0 0 #[] #[]).outcome =
      .unimplementedNative addr modName fnName := by
  intro fn s0
  have h1 : (s0.loader.functions[0]!).isNative = true := rfl
  have h2 : ¬(((#[]: Array Value).size != (s0.loader.functions[0]!).params.size) = true) := by
    simp [s0, fn, mkSessMulti, mkLoader, mkFn, Session.init]
  have hne32 : decide ((addr.size != 32) = true) = true := by simp [hsz]
  have hdisp :
      Move.Natives.dispatch s0.loader default MAX_U64 Heap.empty addr modName fnName #[] #[] =
        .unimplemented addr modName fnName := by
    unfold Move.Natives.dispatch
    conv => lhs; arg 2; whnf
    rw [bool_rec_true_val hne32]
    rfl
  unfold Session.run; dsimp only [Id.run]
  rw [ite_true' h1, ite_false' h2, bind_range_empty (by rfl)]
  dsimp only [s0, fn, mkSessMulti, mkLoader, mkFn, Session.init, modernCfg]
  apply native_match_unimp
  conv => lhs; arg 1; whnf
  rw [freeMeter_chargeNativePre]
  conv => lhs; arg 1; whnf
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  dsimp [Bind.bind, pure, Pure.pure]
  erw [hdisp]

theorem session_run_native_out_of_gas :
    let fn := mkFn #[] 0 0 0 true "empty" 1
    let oogMeter : GasMeter := { freeMeter with err := StatusCode.OUT_OF_GAS }
    let s0 := mkSessMulti #[fn] #[] #[] (testAddr32 0x01) "vector" oogMeter
    (Session.run s0 0 #[rtU64] #[]).outcome =
      .err ⟨StatusCode.OUT_OF_GAS, false, 0, some 0, true, 0, 0⟩ := by
  intro fn oogMeter s0
  have h1 : (s0.loader.functions[0]!).isNative = true := rfl
  have h2 : ¬(((#[]: Array Value).size != (s0.loader.functions[0]!).params.size) = true) := by decide
  unfold Session.run; dsimp only [Id.run]
  rw [ite_true' h1, ite_false' h2, bind_range_empty (by rfl)]
  dsimp only [s0, fn, oogMeter, mkSessMulti, mkLoader, mkFn, Session.init, modernCfg, freeMeter, mkFreeMeter]
  conv => lhs; whnf
  rfl

theorem session_run_native_return_arity_mismatch :
    let fn := mkFn #[] 0 0 0 true "empty" 0
    let s0 := mkSessMulti #[fn] #[] #[] (testAddr32 0x01) "vector" freeMeter
    (Session.run s0 0 #[rtU64] #[]).outcome =
      .err ⟨StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR, false, 0, some 0, true, 0, 0⟩ := by
  intro fn s0
  have h1 : (s0.loader.functions[0]!).isNative = true := rfl
  have h2 : ¬(((#[]: Array Value).size != (s0.loader.functions[0]!).params.size) = true) := by decide
  have hdisp :
      Move.Natives.dispatch s0.loader default MAX_U64 Heap.empty (testAddr32 0x01) "vector" "empty" #[rtU64] #[] =
        .ok 0 #[Value.mkContainer 0] (Heap.empty.allocEmptyVec ContainerKind.vecU64).heap default := by
    unfold Move.Natives.dispatch
    conv => lhs; arg 2; whnf
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  unfold Session.run; dsimp only [Id.run]
  rw [ite_true' h1, ite_false' h2, bind_range_empty (by rfl)]
  dsimp only [s0, fn, mkSessMulti, mkLoader, mkFn, Session.init, modernCfg]
  apply native_match_err
  conv => lhs; arg 1; whnf
  rw [freeMeter_chargeNativePre]
  conv => lhs; arg 1; whnf
  erw [hdisp]
  dsimp only []
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  dsimp only [Id.run, Bind.bind, pure, Pure.pure]
  erw [freeMeter1_chargeNative_ok]
  rfl

theorem session_run_native_abort_substatus :
    let fn := mkFn #[] 1 1 0 true "from_bytes" 1
    let s0 := mkSessMulti #[fn] #[] #[] (testAddr32 0x02) "address" freeMeter
    let r := s0.heap.allocContainer ⟨ContainerKind.vecU8, 0, 0, #[], ByteArray.empty⟩
    let s1 := { s0 with heap := r.heap }
    (Session.run s1 0 #[] #[Value.mkContainer r.idx]).outcome =
      .err ⟨StatusCode.ABORTED, true, 0, some 0, true, 0, 0⟩ := by
  intro fn s0 r s1
  have h1 : (s1.loader.functions[0]!).isNative = true := rfl
  have h2 : ¬((#[Value.mkContainer r.idx].size != (s1.loader.functions[0]!).params.size) = true) := by decide
  have hdisp :
      Move.Natives.dispatch s1.loader default MAX_U64 s1.heap (testAddr32 0x02) "address" "from_bytes" #[] #[Value.mkContainer r.idx] =
        .abort 0 0 s1.heap default := by
    unfold Move.Natives.dispatch
    conv => lhs; arg 2; whnf
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  unfold Session.run; dsimp only [Id.run]
  rw [ite_true' h1, ite_false' h2, bind_range_one (by rfl) (h := rfl)]
  dsimp only [s1, r, s0, fn, mkSessMulti, mkLoader, mkFn, Session.init, modernCfg]
  apply native_match_err
  conv => lhs; arg 1; whnf
  rw [freeMeter_chargeNativePre]
  conv => lhs; arg 1; whnf
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  dsimp only [Bind.bind, pure, Pure.pure]
  erw [hdisp]
  dsimp only []
  erw [freeMeter1_chargeNative_ok]
  rfl

-- ============================================================================
-- Section 4: Bytecode Stack Depth Laws, Underflow, Locals, & Control Flow
-- ============================================================================

theorem vm_pc_overflow_empty_code :
    (Session.run (mkSess #[]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.PC_OVERFLOW, false, 0, some 0, true, 0, 0⟩ := by
  enter_vm0
  rw [forIn_loop_done (h := rfl)]
  rfl

theorem vm_nop_preserves_stack (x : UInt64) :
    let code : Array Bytecode := #[⟨Opcode.nop, 0, 0⟩, ⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code) 0 #[] #[]).outcome = .ok #[Value.mkU64 x] := by
  intro code
  enter_vm0
  set_st mkSt code 0 #[] #[] #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  rw [forIn_loop_yield (b' := mkSt code 0 #[] #[] #[] Heap.empty #[] 1 freeMeter 1 0 0 0 0) (h := rfl)]
  rw [forIn_loop_yield (b' := mkSt code 0 #[] #[] #[] Heap.empty #[Value.mkU64 x] 2 freeMeter 2 1 1 1 1) (h := rfl)]
  rw [forIn_loop_done (h := rfl)]
  rfl

theorem vm_push_pop_depth_zero (x : UInt64) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.pop, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code) 0 #[] #[]).outcome = .ok #[] := by
  intro code
  enter_vm0
  set_st mkSt code 0 #[] #[] #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st mkSt code 0 #[] #[] #[] Heap.empty #[Value.mkU64 x] 1 freeMeter 1 1 1 1 1
  step_st mkSt code 0 #[] #[] #[] Heap.empty #[] 2 freeMeter 2 0 1 1 1
  done_st

theorem vm_push_two_depth_two (a b : UInt64) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, a⟩, ⟨Opcode.ldU64, 0, b⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code) 0 #[] #[]).outcome = .ok #[Value.mkU64 a, Value.mkU64 b] := by
  intro code
  enter_vm0
  set_st mkSt code 0 #[] #[] #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st mkSt code 0 #[] #[] #[] Heap.empty #[Value.mkU64 a] 1 freeMeter 1 1 1 1 1
  step_st mkSt code 0 #[] #[] #[] Heap.empty #[Value.mkU64 a, Value.mkU64 b] 2 freeMeter 2 2 2 2 2
  done_st

theorem vm_pop_underflow :
    (Session.run (mkSess #[⟨Opcode.pop, 0, 0⟩]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  enter_vm0
  rw [forIn_loop_done (h := rfl)]
  rfl

theorem vm_stLoc_underflow :
    (Session.run (mkSess #[⟨Opcode.stLoc, 0, 0⟩] 0 1) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  enter_vm1
  rw [forIn_loop_done (h := rfl)]
  rfl

theorem vm_abort_underflow :
    (Session.run (mkSess #[⟨Opcode.abort, 0, 0⟩]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  enter_vm0
  rw [forIn_loop_done (h := rfl)]
  rfl

theorem vm_abort_substatus (code : UInt64) :
    let prog : Array Bytecode := #[⟨Opcode.ldU64, 0, code⟩, ⟨Opcode.abort, 0, 0⟩]
    (Session.run (mkSess prog) 0 #[] #[]).outcome =
      .err ⟨StatusCode.ABORTED, true, code, some 0, true, 0, 1⟩ := by
  intro prog
  enter_vm0
  set_st mkSt prog 0 #[] #[] #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st mkSt prog 0 #[] #[] #[] Heap.empty #[Value.mkU64 code] 1 freeMeter 1 1 1 1 1
  done_st_fm fm_abort

theorem vm_abort_non_u64_type_error :
    let prog : Array Bytecode := #[⟨Opcode.ldTrue, 0, 0⟩, ⟨Opcode.abort, 0, 0⟩]
    (Session.run (mkSess prog) 0 #[] #[]).outcome =
      .err ⟨StatusCode.INTERNAL_TYPE_ERROR, false, 0, some 0, true, 0, 1⟩ := by
  intro prog
  enter_vm0
  set_st mkSt prog 0 #[] #[] #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st mkSt prog 0 #[] #[] #[] Heap.empty #[Value.mkBool true] 1 freeMeter 1 1 1 1 1
  done_st_fm fm_abort

theorem vm_locals_stLoc_moveLoc_roundtrip (x : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.stLoc, 0, 0⟩, ⟨Opcode.moveLoc, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code 0 1) 0 #[] #[]).outcome = .ok #[Value.mkU64 x] := by
  intro code
  enter_vm1
  set_st mkSt code 1 #[] #[] #[Value.invalid] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st mkSt code 1 #[] #[] #[Value.invalid] Heap.empty #[Value.mkU64 x] 1 freeMeter 1 1 1 1 1
  step_st mkSt code 1 #[] #[] #[Value.mkU64 x] Heap.empty #[] 2 freeMeter 2 0 1 1 1
  step_st mkSt code 1 #[] #[] #[Value.invalid] Heap.empty #[Value.mkU64 x] 3 freeMeter 3 1 1 9 9
  done_st

theorem vm_locals_double_moveLoc_violation (x : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.stLoc, 0, 0⟩, ⟨Opcode.moveLoc, 0, 0⟩, ⟨Opcode.moveLoc, 0, 0⟩]
    (Session.run (mkSess code 0 1) 0 #[] #[]).outcome =
      .err ⟨StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR, false, 0, some 0, true, 0, 3⟩ := by
  intro code
  enter_vm1
  set_st mkSt code 1 #[] #[] #[Value.invalid] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st mkSt code 1 #[] #[] #[Value.invalid] Heap.empty #[Value.mkU64 x] 1 freeMeter 1 1 1 1 1
  step_st mkSt code 1 #[] #[] #[Value.mkU64 x] Heap.empty #[] 2 freeMeter 2 0 1 1 1
  step_st mkSt code 1 #[] #[] #[Value.invalid] Heap.empty #[Value.mkU64 x] 3 freeMeter 3 1 1 9 9
  done_st

theorem vm_locals_stLoc_copyLoc_preserves_local (x : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.stLoc, 0, 0⟩, ⟨Opcode.copyLoc, 0, 0⟩,
        ⟨Opcode.copyLoc, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSessMulti #[mkFn code 0 1] #[] #[] (testAddr32 0x99) "m" copyMeter) 0 #[] #[]).outcome =
      .ok #[Value.mkU64 x, Value.mkU64 x] := by
  intro code
  unfold Session.run; dsimp only [Id.run]
  rw [ite_false' (by simp [mkSessMulti, Session.init, mkLoader, mkFn])]
  rw [ite_false' (by simp [mkSessMulti, Session.init, mkLoader, mkFn])]
  rw [bind_range_empty (by rfl)]
  rw [bind_range_one (by simp [mkSessMulti, Session.init, mkLoader, mkFn]) (h := rfl)]
  set_st mkStCopy code #[Value.invalid] #[] 0 copyMeter 0 0 0 0 0 1 0 2 0
  step_st mkStCopy code #[Value.invalid] #[Value.mkU64 x] 1 copyMeter 1 1 1 1 1 1 0 2 0
  step_st mkStCopy code #[Value.mkU64 x] #[] 2 copyMeter 2 0 1 1 1 1 0 2 0
  rw [forIn_loop_yield (b' := mkStCopy code #[Value.mkU64 x] #[Value.mkU64 x] 3 copyMeterMid 3 1 1 9 9 1 0 MAX_U64 1)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkStCopy, mkLoopState]
    erw [fm_copyLoc1]
    conv => lhs; whnf
    rfl
  rw [forIn_loop_yield (b' := mkStCopy code #[Value.mkU64 x] #[Value.mkU64 x, Value.mkU64 x] 4 copyMeterEnd 4 2 2 17 17 MAX_U64 1 MAX_U64 1)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkStCopy, mkLoopState]
    erw [fm_copyLoc2]
    conv => lhs; whnf
    rfl
  done_st

theorem vm_branch_skips_abort (x : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.branch, 2, 0⟩, ⟨Opcode.abort, 0, 0⟩, ⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code) 0 #[] #[]).outcome = .ok #[Value.mkU64 x] := by
  intro code
  enter_vm0
  set_st mkSt code 0 #[] #[] #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st mkSt code 0 #[] #[] #[] Heap.empty #[] 2 freeMeter 1 0 0 0 0
  step_st mkSt code 0 #[] #[] #[] Heap.empty #[Value.mkU64 x] 3 freeMeter 2 1 1 1 1
  done_st

theorem vm_brTrue_taken_and_fallthrough (cond : Bool) (a b : UInt64) :
    let code : Array Bytecode :=
      #[⟨if cond then Opcode.ldTrue else Opcode.ldFalse, 0, 0⟩,
        ⟨Opcode.brTrue, 4, 0⟩,
        ⟨Opcode.ldU64, 0, b⟩,
        ⟨Opcode.ret, 0, 0⟩,
        ⟨Opcode.ldU64, 0, a⟩,
        ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code) 0 #[] #[]).outcome = .ok #[Value.mkU64 (if cond then a else b)] := by
  intro code
  cases cond
  · enter_vm0
    set_st mkSt code 0 #[] #[] #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
    step_st mkSt code 0 #[] #[] #[] Heap.empty #[Value.mkBool false] 1 freeMeter 1 1 1 1 1
    step_st mkSt code 0 #[] #[] #[] Heap.empty #[] 2 freeMeter 2 0 1 1 1
    step_st mkSt code 0 #[] #[] #[] Heap.empty #[Value.mkU64 b] 3 freeMeter 3 1 1 2 2
    done_st
  · enter_vm0
    set_st mkSt code 0 #[] #[] #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
    step_st mkSt code 0 #[] #[] #[] Heap.empty #[Value.mkBool true] 1 freeMeter 1 1 1 1 1
    step_st mkSt code 0 #[] #[] #[] Heap.empty #[] 4 freeMeter 2 0 1 1 1
    step_st mkSt code 0 #[] #[] #[] Heap.empty #[Value.mkU64 a] 5 freeMeter 3 1 1 2 2
    done_st

theorem vm_brFalse_type_error (x : UInt64) :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.brFalse, 0, 0⟩]
    (Session.run (mkSess code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.INTERNAL_TYPE_ERROR, false, 0, some 0, true, 0, 1⟩ := by
  intro code
  enter_vm0
  set_st mkSt code 0 #[] #[] #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st mkSt code 0 #[] #[] #[] Heap.empty #[Value.mkU64 x] 1 freeMeter 1 1 1 1 1
  done_st

theorem vm_call_unlinked_linker_error :
    let code : Array Bytecode := #[⟨Opcode.call, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code 0 0 #[NO_TARGET]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.UNKNOWN_INVARIANT_VIOLATION_ERROR, false, 0, some 0, false, 0, 0⟩ := by
  intro code
  enter_vm0
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    unfold Loader.resolveCall LoadedPackage.linked
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  · rfl

theorem vm_call_and_ret_passes_arg (x : UInt64) :
    let callerCode : Array Bytecode :=
      #[⟨Opcode.ldU64, 0, x⟩, ⟨Opcode.call, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    let calleeCode : Array Bytecode :=
      #[⟨Opcode.moveLoc, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    let fns : Array LoadedFunction := #[mkFn callerCode 0 0 0, mkFn calleeCode 1 1 1]
    (Session.run (mkSessMulti fns #[1]) 0 #[] #[]).outcome = .ok #[Value.mkU64 x] := by
  intro callerCode calleeCode fns
  unfold Session.run; dsimp only [Id.run]
  rw [ite_false' (by simp [fns, mkSessMulti, Session.init, mkLoader, mkFn])]
  rw [ite_false' (by simp [fns, mkSessMulti, Session.init, mkLoader, mkFn])]
  rw [bind_range_empty (by rfl)]
  rw [bind_range_empty (by simp [fns, mkSessMulti, Session.init, mkLoader, mkFn])]
  dsimp only [fns, mkSessMulti, Session.init, mkLoader, mkFn, modernCfg, freeMeter]
  let fn0 := mkFn callerCode 0 0 0
  let fn1 := mkFn calleeCode 1 1 1
  let cm0 := mkCmWithSigs #[]
  let mod0 : LoadedModule := ⟨0, "m", cm0, #[0, 1], #[], #[], #[], #[], #[1]⟩
  let fr0 (pc : Nat) : Frame := ⟨0, pc, 0, 0, #[], #[], 0⟩
  let fr1 : Frame := ⟨1, 0, 0, 1, #[], #[], 0⟩
  let st (locs stk : Array Value) (frs : Array Frame) (pc : Nat)
      (cf : LoadedFunction) (cc : Array Bytecode) (cl : Nat) (ins sh shH ss ssH : UInt64) :=
    mkLoopState none locs Heap.empty default stk frs #[] pc 0 cf cc cl mod0 cm0
      #[] #[] 0 freeMeter 1000000000 ins sh shH ss ssH MAX_U64 0 MAX_U64 0 MAX_U64 0
  set_st st #[] #[] #[fr0 0] 0 fn0 callerCode 3 0 0 0 0 0
  rw [forIn_loop_yield (b' := st #[] #[Value.mkU64 x] #[fr0 0] 1 fn0 callerCode 3 1 1 1 1 1) (h := rfl)]
  rw [forIn_loop_yield (b' := st #[Value.mkU64 x] #[] #[fr0 1, fr1] 0 fn1 calleeCode 2 2 0 1 1 1)]; rotate_left
  · conv => lhs; whnf
    simp only [st, mkLoopState, mkFreeMeter, Std.Legacy.Range.forIn_eq_forIn_range']
    dsimp [st, mkLoopState, mkFreeMeter, fn0, fn1, mod0, callerCode, calleeCode, mkFn, u64SubSat_1_1_nat]
    rfl
  rw [forIn_loop_yield (b' := st #[Value.invalid] #[Value.mkU64 x] #[fr0 1, fr1] 1 fn1 calleeCode 2 3 1 1 9 9)]; rotate_left
  · conv => lhs; whnf
    apply bool_rec_true (hb := by
      simp [st, mkFreeMeter, REFERENCE_SIZE, MAX_U64, mulHi_zero_left]); intro _
    rfl
  rw [forIn_loop_yield (b' := st #[] #[Value.mkU64 x] #[fr0 1] 2 fn0 callerCode 3 4 1 1 9 9)]; rotate_left
  · conv => lhs; whnf
    rw [forIn_loop_yield (b' := #[]) (h := rfl), forIn_loop_done (h := rfl)]
    rfl
  rw [forIn_loop_done (h := rfl)]
  rfl

-- ============================================================================
-- Section 5: Inductive Call-Stack & Operand-Stack Depth Bounds (1024)
-- ============================================================================

/-- **Inductive Call-Stack Depth Bound (`CALL_STACK_SIZE_LIMIT = 1024`)**:
Executing self-recursive `call 0; ret` on `Move.Vm.Session.run` performs 1024 nested calls
and aborts with `StatusCode.CALL_STACK_OVERFLOW` at frame depth `CALL_STACK_SIZE_LIMIT + 1`. -/
theorem vm_call_stack_overflow_bound :
    let code : Array Bytecode := #[⟨Opcode.call, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code 0 0 #[0]) 0 #[] #[]).outcome =
      .err ⟨StatusCode.CALL_STACK_OVERFLOW, false, 0, some 0, true, 0, 0⟩ := by
  intro code
  enter_vm0
  let fn0 := mkFn code 0 0
  let cm0 := mkCmWithSigs #[]
  let mod0 : LoadedModule := ⟨0, "m", cm0, #[0], #[], #[], #[], #[], #[0]⟩
  let fr0 : Frame := ⟨0, 0, 0, 0, #[], #[], 0⟩
  let state (k : Nat) :=
    mkLoopState none #[] Heap.empty default #[] (Array.replicate (k + 1) fr0) #[]
      0 0 fn0 code 2 mod0 cm0 #[] #[] 0 freeMeter
      1000000000 k.toUInt64 0 0 0 0 MAX_U64 0 MAX_U64 0 MAX_U64 0
  have hrep_set : ∀ k, (Array.replicate (k + 1) fr0).setIfInBounds k
      { fnId := (Array.replicate (k + 1) fr0)[k]!.fnId, pc := 0,
        localsBase := (Array.replicate (k + 1) fr0)[k]!.localsBase,
        localsLen := (Array.replicate (k + 1) fr0)[k]!.localsLen,
        tyArgs := (Array.replicate (k + 1) fr0)[k]!.tyArgs,
        tyNodes := (Array.replicate (k + 1) fr0)[k]!.tyNodes,
        tyNodesSum := (Array.replicate (k + 1) fr0)[k]!.tyNodesSum } =
      Array.replicate (k + 1) fr0 := by
    intro k
    apply Array.ext
    · simp
    · intro j hj1 hj2
      rw [getElem_setIfInBounds_eq]
      by_cases hjk : k = j
      · subst hjk; simp [fr0]
      · simp [hjk]
  have hrep_push : ∀ k, (Array.replicate (k + 1) fr0).push fr0 = Array.replicate (k + 2) fr0 := by
    intro k
    apply Array.ext
    · simp
    · intro j hj1 hj2
      simp only [Array.size_push, Array.size_replicate] at hj1
      by_cases hjk : j < k + 1
      · simp [Array.getElem_push, hjk]
      · have hjeq : j = k + 1 := by omega
        subst hjeq; simp [Array.getElem_push]
  set_st state 0
  rw [forIn_loop_iter_from state CALL_STACK_SIZE_LIMIT 0 (Nat.zero_le _)]
  · apply forIn_loop_done_outcome state CALL_STACK_SIZE_LIMIT
    intro m hm
    apply Exists.intro; constructor
    · conv => lhs; whnf
      have hm1 : m = 1024 := hm
      apply bool_rec_true (hb := by simp only [state]; rw [hm1]; decide)
      intro _
      conv => lhs; whnf
      apply bool_rec_true (hb := by
        simp only [state, Array.size_replicate, CALL_STACK_SIZE_LIMIT]; rw [hm1]; decide)
      intro _
      conv => lhs; whnf
      all_goals try rfl
    · rfl
  · intro i hi
    have hi' : i < 1024 := hi
    conv => lhs; whnf
    have h1 : i.toUInt64.toNat = i := by simp [Nat.toUInt64]; omega
    have h2 : (i.toUInt64 + 1).toNat = i + 1 := by rw [UInt64.toNat_add, h1]; simp; omega
    have hni : i.toUInt64 < i.toUInt64 + 1 := by rw [UInt64.lt_iff_toNat_lt, h1, h2]; omega
    have hle : i.toUInt64 + 1 ≤ MAX_U64 := by rw [UInt64.le_iff_toNat_le, h2]; simp [MAX_U64]; omega
    apply bool_rec_true (hb := by simp [state, hni, hle])
    intro _
    conv => lhs; whnf
    have hnot : (decide (CALL_STACK_SIZE_LIMIT ≤ (Array.replicate (i + 1) fr0).size - 1)) = false := by
      simp [CALL_STACK_SIZE_LIMIT]; omega
    apply bool_rec_false (hb := by simpa [state] using hnot)
    intro _
    have hsucc : i.toUInt64 + 1 = (i + 1).toUInt64 := by
      apply UInt64.eq_of_toBitVec_eq; simp [Nat.toUInt64]
    simp only [state, mkLoopState, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    dsimp [fn0, mod0, code, mkFn, Bind.bind, pure, Pure.pure]
    simp only [Array.size_empty, Nat.sub_zero, Nat.zero_div, List.range'_zero,
               Array.size_replicate, Nat.add_sub_cancel, hsucc]
    erw [hrep_set i, hrep_push i]
    rfl

/-- **Inductive Operand-Stack Depth Bound (`OPERAND_STACK_SIZE_LIMIT = 1024`)**:
Executing `ldU64 0; branch 0` on `Move.Vm.Session.run` pushes 1024 elements onto the operand
stack and aborts with `StatusCode.EXECUTION_STACK_OVERFLOW` on the 1025th push. -/
theorem vm_operand_stack_overflow_bound :
    let code : Array Bytecode := #[⟨Opcode.ldU64, 0, 0⟩, ⟨Opcode.branch, 0, 0⟩]
    (Session.run (mkSess code) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EXECUTION_STACK_OVERFLOW, false, 0, some 0, true, 0, 0⟩ := by
  intro code
  enter_vm0
  let fn0 := mkFn code 0 0
  let cm0 := mkCmWithSigs #[]
  let mod0 : LoadedModule := ⟨0, "m", cm0, #[0], #[], #[], #[], #[], #[]⟩
  let fr0 : Frame := ⟨0, 0, 0, 0, #[], #[], 0⟩
  let v0 : Value := Value.mkU64 0
  let sEven (k : Nat) :=
    mkLoopState none #[] Heap.empty default (Array.replicate k v0) #[fr0] #[]
      0 0 fn0 code 2 mod0 cm0 #[] #[] 0 freeMeter
      1000000000 (2 * k).toUInt64 k.toUInt64 k.toUInt64 k.toUInt64 k.toUInt64
      MAX_U64 0 MAX_U64 0 MAX_U64 0
  let sOdd (k : Nat) :=
    mkLoopState none #[] Heap.empty default (Array.replicate (k + 1) v0) #[fr0] #[]
      1 0 fn0 code 2 mod0 cm0 #[] #[] 0 freeMeter
      1000000000 (2 * k + 1).toUInt64 (k + 1).toUInt64 (k + 1).toUInt64 (k + 1).toUInt64 (k + 1).toUInt64
      MAX_U64 0 MAX_U64 0 MAX_U64 0
  have hrep_push : ∀ k, (Array.replicate k v0).push v0 = Array.replicate (k + 1) v0 := by
    intro k
    apply Array.ext
    · simp
    · intro j hj1 hj2
      simp only [Array.size_push, Array.size_replicate] at hj1
      by_cases hjk : j < k
      · simp [Array.getElem_push, hjk]
      · have hjeq : j = k := by omega
        subst hjeq; simp [Array.getElem_push]
  set_st sEven 0
  rw [forIn_loop_iter2_from sEven sOdd OPERAND_STACK_SIZE_LIMIT]
  · apply forIn_loop_done_outcome sEven OPERAND_STACK_SIZE_LIMIT
    intro m hm
    apply Exists.intro; constructor
    · conv => lhs; whnf
      have hm1 : m = 1024 := hm
      apply bool_rec_true (hb := by simp only [sEven]; rw [hm1]; decide)
      intro _
      conv => lhs; whnf
      apply bool_rec_true (hb := by simp only [sEven]; rw [hm1]; decide)
      intro _
      conv => lhs; whnf
      apply bool_rec_true (hb := by simp only [sEven]; rw [hm1]; decide)
      intro _
      conv => lhs; whnf
      apply bool_rec_true (hb := by
        simp only [sEven, Array.size_replicate, OPERAND_STACK_SIZE_LIMIT]; rw [hm1]; decide)
      intro _
      conv => lhs; whnf
      all_goals try rfl
    · rfl
  · intro k hk
    have hk' : k < 1024 := hk
    conv => lhs; whnf
    have hk1 : k.toUInt64.toNat = k := by simp [Nat.toUInt64]; omega
    have hk2 : (k.toUInt64 + 1).toNat = k + 1 := by rw [UInt64.toNat_add, hk1]; simp; omega
    have h2k1 : (2 * k).toUInt64.toNat = 2 * k := by simp [Nat.toUInt64]; omega
    have h2k2 : ((2 * k).toUInt64 + 1).toNat = 2 * k + 1 := by rw [UInt64.toNat_add, h2k1]; simp; omega
    have hk_gt : (decide (k.toUInt64 + 1 > k.toUInt64)) = true := by
      simp [UInt64.lt_iff_toNat_lt, hk1, hk2]
    have h2k_gt : (decide ((2 * k).toUInt64 + 1 > (2 * k).toUInt64)) = true := by
      rw [decide_eq_true_iff]; show (2 * k).toUInt64 < (2 * k).toUInt64 + 1
      rw [UInt64.lt_iff_toNat_lt, h2k1, h2k2]; omega
    have hk_le : (decide (k.toUInt64 + 1 ≤ MAX_U64)) = true := by
      rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, hk2]; simp [MAX_U64]; omega
    have h2k_le : (decide ((2 * k).toUInt64 + 1 ≤ MAX_U64)) = true := by
      rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, h2k2]; simp [MAX_U64]; omega
    have hzero : (decide ((0 : UInt64) + 0 ≥ 0)) = true := by decide
    have hzero2 : (decide ((0 : UInt64) + 0 + 0 ≥ 0 + 0)) = true := by decide
    apply bool_rec_true (hb := by
      dsimp only [sEven, mkLoopState, freeMeter, mkFreeMeter]
      simp only [hk_gt, h2k_gt, hk_le, h2k_le, hzero, hzero2, Bool.not_false, Bool.true_or, Bool.and_true, decide_true])
    intro _
    conv => lhs; whnf
    apply bool_rec_true (hb := by dsimp only [sEven, mkLoopState]; exact hk_gt)
    intro _
    conv => lhs; whnf
    apply bool_rec_true (hb := by dsimp only [sEven, mkLoopState]; exact hk_gt)
    intro _
    conv => lhs; whnf
    have hnot_ovf : (decide (OPERAND_STACK_SIZE_LIMIT ≤ (Array.replicate k v0).size)) = false := by
      simp [OPERAND_STACK_SIZE_LIMIT]; omega
    apply bool_rec_false (hb := by dsimp only [sEven, mkLoopState]; exact hnot_ovf)
    intro _
    conv => lhs; whnf
    have hadd1 : k.toUInt64 + 1 = (k + 1).toUInt64 := by apply UInt64.eq_of_toBitVec_eq; simp [Nat.toUInt64]
    have hadd2 : (2 * k).toUInt64 + 1 = (2 * k + 1).toUInt64 := by apply UInt64.eq_of_toBitVec_eq; simp [Nat.toUInt64]
    have hv : Value.mkU64 code[0]!.imm = v0 := rfl
    simp only [sEven, sOdd, mkLoopState, hv, hrep_push k, hadd1, hadd2]
  · intro k hk
    have hk' : k < 1024 := hk
    conv => lhs; whnf
    have h2k1 : (2 * k + 1).toUInt64.toNat = 2 * k + 1 := by simp [Nat.toUInt64]; omega
    have h2k2 : ((2 * k + 1).toUInt64 + 1).toNat = 2 * k + 2 := by rw [UInt64.toNat_add, h2k1]; simp; omega
    have h2k_gt : (decide ((2 * k + 1).toUInt64 + 1 > (2 * k + 1).toUInt64)) = true := by
      rw [decide_eq_true_iff]; show (2 * k + 1).toUInt64 < (2 * k + 1).toUInt64 + 1
      rw [UInt64.lt_iff_toNat_lt, h2k1, h2k2]; omega
    have h2k_le : (decide ((2 * k + 1).toUInt64 + 1 ≤ MAX_U64)) = true := by
      rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, h2k2]; simp [MAX_U64]; omega
    apply bool_rec_true (hb := by
      dsimp only [sOdd, mkLoopState, freeMeter, mkFreeMeter]
      simp only [h2k_gt, h2k_le, Bool.not_false, Bool.true_or, Bool.and_true, decide_true])
    intro _
    have hadd2 : (2 * k + 1).toUInt64 + 1 = (2 * (k + 1)).toUInt64 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      show ((2 * k + 1).toUInt64 + 1).toNat = (2 * (k + 1)).toUInt64.toNat
      rw [h2k2]; simp [Nat.toUInt64]; omega
    simp only [sOdd, sEven, mkLoopState, hadd2]
    rfl

-- ============================================================================
-- Section 6: Vector Bytecode Operations on Session.run & Heap.vecSwap Laws
-- ============================================================================

theorem vm_vecPack_underflow :
    let code : Array Bytecode := #[⟨Opcode.vecPack, 0, 1⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code 0 0 #[] sigU64) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  intro code
  enter_vm0
  dsimp only [sigU64]
  set_st mkSt code 0 #[] sigU64 #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  done_st_fm fm_vecPack1

theorem vm_vecPack_zero_and_vecLen :
    let code : Array Bytecode :=
      #[⟨Opcode.vecPack, 0, 0⟩, ⟨Opcode.stLoc, 0, 0⟩,
        ⟨Opcode.immBorrowLoc, 0, 0⟩, ⟨Opcode.vecLen, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code 0 1 #[] sigU64) 0 #[] #[]).outcome = .ok #[Value.mkU64 0] := by
  intro code
  enter_vm1
  dsimp only [sigU64]
  let h1 : Heap := Heap.empty.pushContainer ⟨ContainerKind.vecU64, 0, 0, #[], ByteArray.empty⟩
  set_st mkSt code 1 #[] sigU64 #[Value.invalid] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st_vecPack0 code, mkSt code 1 #[] sigU64 #[Value.invalid] h1 #[Value.mkContainer 0] 1 (mkFreeMeter 1 1 1 8 8) 1 1 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[] 2 (mkFreeMeter 1 1 1 8 8) 2 0 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0] 3 (mkFreeMeter 1 1 1 8 8) 3 1 1 16 16
  step_st_fm fm_vecLen1, mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkU64 0] 4 (mkFreeMeter 4 1 2 17 17) 4 1 2 17 17
  done_st

theorem vm_vecPushBack_increments_len (x : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.vecPack, 0, 0⟩, ⟨Opcode.stLoc, 0, 0⟩,
        ⟨Opcode.mutBorrowLoc, 0, 0⟩, ⟨Opcode.ldU64, 0, x⟩,
        ⟨Opcode.vecPushBack, 0, 0⟩,
        ⟨Opcode.immBorrowLoc, 0, 0⟩, ⟨Opcode.vecLen, 0, 0⟩,
        ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code 0 1 #[] sigU64) 0 #[] #[]).outcome = .ok #[Value.mkU64 1] := by
  intro code
  enter_vm1
  dsimp only [sigU64]
  let h1 : Heap := Heap.empty.pushContainer ⟨ContainerKind.vecU64, 0, 0, #[], ByteArray.empty⟩
  let h2 : Heap := h1.vecPushBack 0 (Value.mkU64 x)
  set_st mkSt code 1 #[] sigU64 #[Value.invalid] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st_vecPack0 code, mkSt code 1 #[] sigU64 #[Value.invalid] h1 #[Value.mkContainer 0] 1 (mkFreeMeter 1 1 1 8 8) 1 1 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[] 2 (mkFreeMeter 1 1 1 8 8) 2 0 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0] 3 (mkFreeMeter 1 1 1 8 8) 3 1 1 16 16
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0, Value.mkU64 x] 4 (mkFreeMeter 1 1 1 8 8) 4 2 2 17 17
  step_st_fm fm_vecPush, mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h2 #[] 5 (mkFreeMeter 5 0 2 17 17) 5 0 2 17 17
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h2 #[Value.mkRefLocal 0] 6 (mkFreeMeter 5 0 2 17 17) 6 1 2 25 25
  step_st_fm fm_vecLen2, mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h2 #[Value.mkU64 1] 7 (mkFreeMeter 7 1 2 26 26) 7 1 2 26 26
  done_st

theorem vm_vecPushBack_size_limit_abort (x : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.vecPack, 0, 0⟩, ⟨Opcode.stLoc, 0, 0⟩,
        ⟨Opcode.mutBorrowLoc, 0, 0⟩, ⟨Opcode.ldU64, 0, x⟩,
        ⟨Opcode.vecPushBack, 0, 0⟩]
    (Session.run (mkSess code 0 1 #[] sigU64 0) 0 #[] #[]).outcome =
      .err ⟨StatusCode.VECTOR_OPERATION_ERROR, true, VEC_SIZE_LIMIT_REACHED, some 0, true, 0, 4⟩ := by
  intro code
  enter_vm1
  dsimp only [sigU64]
  let h1 : Heap := Heap.empty.pushContainer ⟨ContainerKind.vecU64, 0, 0, #[], ByteArray.empty⟩
  set_st mkSt code 1 #[] sigU64 #[Value.invalid] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st_vecPack0 code, mkSt code 1 #[] sigU64 #[Value.invalid] h1 #[Value.mkContainer 0] 1 (mkFreeMeter 1 1 1 8 8) 1 1 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[] 2 (mkFreeMeter 1 1 1 8 8) 2 0 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0] 3 (mkFreeMeter 1 1 1 8 8) 3 1 1 16 16
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0, Value.mkU64 x] 4 (mkFreeMeter 1 1 1 8 8) 4 2 2 17 17
  done_st_fm fm_vecPush

theorem vm_vecPopBack_empty_abort :
    let code : Array Bytecode :=
      #[⟨Opcode.vecPack, 0, 0⟩, ⟨Opcode.stLoc, 0, 0⟩,
        ⟨Opcode.mutBorrowLoc, 0, 0⟩, ⟨Opcode.vecPopBack, 0, 0⟩]
    (Session.run (mkSess code 0 1 #[] sigU64) 0 #[] #[]).outcome =
      .err ⟨StatusCode.VECTOR_OPERATION_ERROR, true, VEC_POP_EMPTY, some 0, true, 0, 3⟩ := by
  intro code
  enter_vm1
  dsimp only [sigU64]
  let h1 : Heap := Heap.empty.pushContainer ⟨ContainerKind.vecU64, 0, 0, #[], ByteArray.empty⟩
  set_st mkSt code 1 #[] sigU64 #[Value.invalid] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st_vecPack0 code, mkSt code 1 #[] sigU64 #[Value.invalid] h1 #[Value.mkContainer 0] 1 (mkFreeMeter 1 1 1 8 8) 1 1 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[] 2 (mkFreeMeter 1 1 1 8 8) 2 0 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0] 3 (mkFreeMeter 1 1 1 8 8) 3 1 1 16 16
  done_st_fm fm_vecPop0

theorem vm_vecPushBack_vecPopBack_roundtrip (x : UInt8) :
    let code : Array Bytecode :=
      #[⟨Opcode.vecPack, 0, 0⟩, ⟨Opcode.stLoc, 0, 0⟩,
        ⟨Opcode.mutBorrowLoc, 0, 0⟩, ⟨Opcode.ldU8, 0, x.toUInt64⟩,
        ⟨Opcode.vecPushBack, 0, 0⟩,
        ⟨Opcode.mutBorrowLoc, 0, 0⟩, ⟨Opcode.vecPopBack, 0, 0⟩,
        ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code 0 1 #[] sigU8) 0 #[] #[]).outcome = .ok #[Value.mkU8 x.toUInt64] := by
  intro code
  enter_vm1
  dsimp only [sigU8]
  let h1 : Heap := Heap.empty.pushContainer ⟨ContainerKind.vecU8, 0, 0, #[], ByteArray.empty⟩
  let h2 : Heap := ⟨#[⟨ContainerKind.vecU8, 0, 1, #[], ByteArray.mk #[x]⟩], ByteArray.empty, #[], #[]⟩
  let h3 : Heap := h2.vecPopDrop 0
  have hx8 : (Value.mkU8 x.toUInt64).a.toUInt8 = x := u8_mkU8_toUInt8 x
  have h2eq : h1.vecPushBack 0 (Value.mkU8 x.toUInt64) = h2 := by
    show (⟨#[⟨ContainerKind.vecU8, 0, 0, #[], ByteArray.empty⟩], ByteArray.empty, #[], #[]⟩ : Heap).vecPushBack 0 (Value.mkU8 x.toUInt64) = _
    conv => lhs; whnf
    have hlt : (0 * ContainerKind.elemWidth ContainerKind.vecU8 + ContainerKind.elemWidth ContainerKind.vecU8 ≤ ByteArray.empty.size) = False := by
      simp [ContainerKind.elemWidth, ContainerKind.vecU8]
    simp only [hlt, ↓reduceIte]
    have hp : (ByteArray.empty.push (Value.mkU8 x.toUInt64).a.toUInt8) = ByteArray.mk #[x] := by rw [hx8]; rfl
    change Heap.mk ((#[⟨ContainerKind.vecU8, 0, 0, #[], ByteArray.empty⟩].set! 0 emptyContainer).set! 0
        ⟨ContainerKind.vecU8, 0, 1, #[], ByteArray.empty.push (Value.mkU8 x.toUInt64).a.toUInt8⟩) ByteArray.empty #[] #[] = _
    rw [hp]; rfl
  set_st mkSt code 1 #[] sigU8 #[Value.invalid] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st_vecPack0 code, mkSt code 1 #[] sigU8 #[Value.invalid] h1 #[Value.mkContainer 0] 1 (mkFreeMeter 1 1 1 8 8) 1 1 1 8 8
  step_st mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h1 #[] 2 (mkFreeMeter 1 1 1 8 8) 2 0 1 8 8
  step_st mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0] 3 (mkFreeMeter 1 1 1 8 8) 3 1 1 16 16
  step_st mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0, Value.mkU8 x.toUInt64] 4 (mkFreeMeter 1 1 1 8 8) 4 2 2 17 17
  rw [forIn_loop_yield (b' := mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h2 #[] 5 (mkFreeMeter 5 0 2 17 17) 5 0 2 17 17)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState, freeMeter]
    erw [fm_vecPush]
    conv => lhs; whnf
    erw [h2eq]
    rfl
  step_st mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h2 #[Value.mkRefLocal 0] 6 (mkFreeMeter 5 0 2 17 17) 6 1 2 25 25
  step_st_fm fm_vecPop1, mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h3 #[Value.mkU8 x.toUInt64] 7 (mkFreeMeter 7 1 2 25 25) 7 1 2 25 25
  done_st

theorem vm_vecImmBorrow_oob_abort (idx : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.vecPack, 0, 0⟩, ⟨Opcode.stLoc, 0, 0⟩,
        ⟨Opcode.immBorrowLoc, 0, 0⟩, ⟨Opcode.ldU64, 0, idx⟩,
        ⟨Opcode.vecImmBorrow, 0, 0⟩]
    (Session.run (mkSess code 0 1 #[] sigU64) 0 #[] #[]).outcome =
      .err ⟨StatusCode.VECTOR_OPERATION_ERROR, true, VEC_INDEX_OUT_OF_BOUNDS, some 0, true, 0, 4⟩ := by
  intro code
  enter_vm1
  dsimp only [sigU64]
  let h1 : Heap := Heap.empty.pushContainer ⟨ContainerKind.vecU64, 0, 0, #[], ByteArray.empty⟩
  set_st mkSt code 1 #[] sigU64 #[Value.invalid] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st_vecPack0 code, mkSt code 1 #[] sigU64 #[Value.invalid] h1 #[Value.mkContainer 0] 1 (mkFreeMeter 1 1 1 8 8) 1 1 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[] 2 (mkFreeMeter 1 1 1 8 8) 2 0 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0] 3 (mkFreeMeter 1 1 1 8 8) 3 1 1 16 16
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0, Value.mkU64 idx] 4 (mkFreeMeter 1 1 1 8 8) 4 2 2 17 17
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState, freeMeter]
    erw [fm_vecImmBorrow_oob]
    conv => lhs; whnf
    all_goals try (
      have hnotlt : (decide (idx < (0 : UInt64))) = false := by simp [UInt64.lt_iff_toNat_lt]
      apply bool_rec_false (hb := by dsimp only [mkSt, mkLoopState, h1]; exact hnotlt); intro _)
    all_goals try rfl
  all_goals try rfl

theorem vm_vecUnpack_parity_mismatch :
    let code : Array Bytecode :=
      #[⟨Opcode.vecPack, 0, 0⟩, ⟨Opcode.vecUnpack, 0, 1⟩]
    (Session.run (mkSess code 0 0 #[] sigU64) 0 #[] #[]).outcome =
      .err ⟨StatusCode.VECTOR_OPERATION_ERROR, true, VEC_UNPACK_PARITY_MISMATCH, some 0, true, 0, 1⟩ := by
  intro code
  enter_vm0
  dsimp only [sigU64]
  let h1 : Heap := Heap.empty.pushContainer ⟨ContainerKind.vecU64, 0, 0, #[], ByteArray.empty⟩
  set_st mkSt code 0 #[] sigU64 #[] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st_vecPack0 code, mkSt code 0 #[] sigU64 #[] h1 #[Value.mkContainer 0] 1 (mkFreeMeter 1 1 1 8 8) 1 1 1 8 8
  done_st_fm fm_vecUnpack1

theorem vm_vecSwap_underflow :
    let code : Array Bytecode := #[⟨Opcode.vecSwap, 0, 0⟩]
    (Session.run (mkSess code 0 0 #[] sigU64) 0 #[] #[]).outcome =
      .err ⟨StatusCode.EMPTY_VALUE_STACK, false, 0, some 0, true, 0, 0⟩ := by
  intro code
  enter_vm0
  rw [forIn_loop_done (h := rfl)]
  rfl

theorem vm_vecSwap_oob_abort (i j : UInt64) :
    let code : Array Bytecode :=
      #[⟨Opcode.vecPack, 0, 0⟩, ⟨Opcode.stLoc, 0, 0⟩,
        ⟨Opcode.mutBorrowLoc, 0, 0⟩, ⟨Opcode.ldU64, 0, i⟩, ⟨Opcode.ldU64, 0, j⟩,
        ⟨Opcode.vecSwap, 0, 0⟩]
    (Session.run (mkSess code 0 1 #[] sigU64) 0 #[] #[]).outcome =
      .err ⟨StatusCode.VECTOR_OPERATION_ERROR, true, VEC_INDEX_OUT_OF_BOUNDS, some 0, true, 0, 5⟩ := by
  intro code
  enter_vm1
  dsimp only [sigU64]
  let h1 : Heap := Heap.empty.pushContainer ⟨ContainerKind.vecU64, 0, 0, #[], ByteArray.empty⟩
  set_st mkSt code 1 #[] sigU64 #[Value.invalid] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st_vecPack0 code, mkSt code 1 #[] sigU64 #[Value.invalid] h1 #[Value.mkContainer 0] 1 (mkFreeMeter 1 1 1 8 8) 1 1 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[] 2 (mkFreeMeter 1 1 1 8 8) 2 0 1 8 8
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0] 3 (mkFreeMeter 1 1 1 8 8) 3 1 1 16 16
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0, Value.mkU64 i] 4 (mkFreeMeter 1 1 1 8 8) 4 2 2 17 17
  step_st mkSt code 1 #[] sigU64 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0, Value.mkU64 i, Value.mkU64 j] 5 (mkFreeMeter 1 1 1 8 8) 5 3 3 18 18
  rw [forIn_loop_done]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState, freeMeter]
    erw [fm_vecSwap_oob]
    conv => lhs; whnf
    all_goals try (
      have hge : (decide ((0 : UInt64) ≤ i) || decide ((0 : UInt64) ≤ j)) = true := by
        simp [UInt64.le_iff_toNat_le]
      apply bool_rec_true (hb := by dsimp only [mkSt, mkLoopState, h1]; exact hge); intro _)
    all_goals try rfl
  all_goals try rfl

theorem vm_vecSwap_swaps_two_u8 (a b : UInt8) :
    let code : Array Bytecode :=
      #[⟨Opcode.ldU8, 0, a.toUInt64⟩, ⟨Opcode.ldU8, 0, b.toUInt64⟩,
        ⟨Opcode.vecPack, 0, 2⟩, ⟨Opcode.stLoc, 0, 0⟩,
        ⟨Opcode.mutBorrowLoc, 0, 0⟩, ⟨Opcode.ldU64, 0, 0⟩, ⟨Opcode.ldU64, 0, 1⟩,
        ⟨Opcode.vecSwap, 0, 0⟩,
        ⟨Opcode.mutBorrowLoc, 0, 0⟩, ⟨Opcode.vecPopBack, 0, 0⟩,
        ⟨Opcode.ret, 0, 0⟩]
    (Session.run (mkSess code 0 1 #[] sigU8) 0 #[] #[]).outcome = .ok #[Value.mkU8 a.toUInt64] := by
  intro code
  enter_vm1
  dsimp only [sigU8]
  let h0 : Heap := Heap.empty.pushContainer ⟨ContainerKind.vecU8, 0, 0, #[], ByteArray.empty⟩
  let h1 : Heap := ⟨#[⟨ContainerKind.vecU8, 0, 2, #[], ByteArray.mk #[a, b]⟩], ByteArray.empty, #[], #[]⟩
  let h2 : Heap := ⟨#[⟨ContainerKind.vecU8, 0, 2, #[], ByteArray.mk #[b, a]⟩], ByteArray.empty, #[], #[]⟩
  let h3 : Heap := h2.vecPopDrop 0
  have ha : (Value.mkU8 a.toUInt64).a.toUInt8 = a := u8_mkU8_toUInt8 a
  have hb : (Value.mkU8 b.toUInt64).a.toUInt8 = b := u8_mkU8_toUInt8 b
  have h1a : h0.vecPushBack 0 (Value.mkU8 a.toUInt64) =
      ⟨#[⟨ContainerKind.vecU8, 0, 1, #[], ByteArray.mk #[a]⟩], ByteArray.empty, #[], #[]⟩ := by
    show (⟨#[⟨ContainerKind.vecU8, 0, 0, #[], ByteArray.empty⟩], ByteArray.empty, #[], #[]⟩ : Heap).vecPushBack 0 (Value.mkU8 a.toUInt64) = _
    conv => lhs; whnf
    have hlt : (0 * ContainerKind.elemWidth ContainerKind.vecU8 + ContainerKind.elemWidth ContainerKind.vecU8 ≤ ByteArray.empty.size) = False := by
      simp [ContainerKind.elemWidth, ContainerKind.vecU8]
    simp only [hlt, ↓reduceIte]
    have hp : (ByteArray.empty.push (Value.mkU8 a.toUInt64).a.toUInt8) = ByteArray.mk #[a] := by rw [ha]; rfl
    change Heap.mk ((#[⟨ContainerKind.vecU8, 0, 0, #[], ByteArray.empty⟩].set! 0 emptyContainer).set! 0
        ⟨ContainerKind.vecU8, 0, 1, #[], ByteArray.empty.push (Value.mkU8 a.toUInt64).a.toUInt8⟩) ByteArray.empty #[] #[] = _
    rw [hp]; rfl
  have h1eq : (h0.vecPushBack 0 (Value.mkU8 a.toUInt64)).vecPushBack 0 (Value.mkU8 b.toUInt64) = h1 := by
    rw [h1a]; conv => lhs; whnf
    have hlt : (1 * ContainerKind.elemWidth ContainerKind.vecU8 + ContainerKind.elemWidth ContainerKind.vecU8 ≤ (ByteArray.mk #[a]).size) = False := by
      simp [ContainerKind.elemWidth, ContainerKind.vecU8, ByteArray.size]
    simp only [hlt, ↓reduceIte]
    have hp : ((ByteArray.mk #[a]).push (Value.mkU8 b.toUInt64).a.toUInt8) = ByteArray.mk #[a, b] := by rw [hb]; rfl
    change Heap.mk ((#[⟨ContainerKind.vecU8, 0, 1, #[], ByteArray.mk #[a]⟩].set! 0 emptyContainer).set! 0
        ⟨ContainerKind.vecU8, 0, 2, #[], (ByteArray.mk #[a]).push (Value.mkU8 b.toUInt64).a.toUInt8⟩) ByteArray.empty #[] #[] = _
    rw [hp]; rfl
  have h2eq : h1.vecSwap 0 0 1 = h2 := by
    unfold Heap.vecSwap
    simp only [h1, Id.run, Bind.bind, pure, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range',
               ContainerKind.isPrimVec, ContainerKind.elemWidth, ContainerKind.vecU8]
    simp [h2, Array.set!, ByteArray.set!, Array.setIfInBounds, Bind.bind, pure, Pure.pure]
    exact ⟨rfl, rfl⟩
  set_st mkSt code 1 #[] sigU8 #[Value.invalid] Heap.empty #[] 0 freeMeter 0 0 0 0 0
  step_st mkSt code 1 #[] sigU8 #[Value.invalid] Heap.empty #[Value.mkU8 a.toUInt64] 1 freeMeter 1 1 1 1 1
  step_st mkSt code 1 #[] sigU8 #[Value.invalid] Heap.empty #[Value.mkU8 a.toUInt64, Value.mkU8 b.toUInt64] 2 freeMeter 2 2 2 2 2
  rw [forIn_loop_yield (b' := mkSt code 1 #[] sigU8 #[Value.invalid] h1 #[Value.mkContainer 0] 3 (mkFreeMeter 3 1 3 10 10) 3 1 3 10 10)]; rotate_left
  · conv => lhs; whnf
    erw [inst_u8]; conv => lhs; whnf
    dsimp only [mkSt, mkLoopState, freeMeter]
    erw [fm_vecPack2]; conv => lhs; whnf
    have himm2 : code[2]!.imm.toNat = 2 := rfl
    have hr2 : List.range' 0 ((2 - 0 + 1 - 1) / 1) 1 = [0, 1] := rfl
    apply bool_rec_false (hb := by
      simp only [himm2, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, hr2,
                 List.forIn_cons, List.forIn_nil, Bind.bind, pure, Pure.pure, OPERAND_STACK_SIZE_LIMIT]
      simp)
    intro _; conv => lhs; whnf
    simp only [himm2, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, hr2,
               List.forIn_cons, List.forIn_nil, Bind.bind, pure, Pure.pure]
    erw [h1eq]
    rfl
  step_st mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h1 #[] 4 (mkFreeMeter 3 1 3 10 10) 4 0 3 10 10
  step_st mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0] 5 (mkFreeMeter 3 1 3 10 10) 5 1 3 18 18
  step_st mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0, Value.mkU64 0] 6 (mkFreeMeter 3 1 3 10 10) 6 2 3 19 19
  step_st mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h1 #[Value.mkRefLocal 0, Value.mkU64 0, Value.mkU64 1] 7 (mkFreeMeter 3 1 3 10 10) 7 3 3 20 20
  rw [forIn_loop_yield (b' := mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h2 #[] 8 (mkFreeMeter 8 0 3 20 20) 8 0 3 20 20)]; rotate_left
  · conv => lhs; whnf
    dsimp only [mkSt, mkLoopState, freeMeter]
    erw [fm_vecSwap]; conv => lhs; whnf
    erw [h2eq]
    rfl
  step_st mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h2 #[Value.mkRefLocal 0] 9 (mkFreeMeter 8 0 3 20 20) 9 1 3 28 28
  step_st_fm fm_vecPop2, mkSt code 1 #[] sigU8 #[Value.mkContainer 0] h3 #[Value.mkU8 a.toUInt64] 10 (mkFreeMeter 10 1 3 28 28) 10 1 3 28 28
  done_st

-- General algebraic invariants on `Move.Value.Heap.vecSwap`
theorem heap_vecSwap_preserves_containers_size (h : Heap) (cid i j : Nat) :
    (h.vecSwap cid i j).containers.size = h.containers.size := by
  rcases h with ⟨containers, boxes, roots, locals⟩
  unfold Heap.vecSwap
  dsimp only [Id.run]
  split
  · rfl
  · split <;> simp [Bind.bind, pure, Pure.pure, Array.set!]

theorem heap_vecSwap_preserves_len (h : Heap) (cid i j : Nat) (hcid : cid < h.containers.size) :
    ((h.vecSwap cid i j).containers[cid]!).len = (h.containers[cid]!).len := by
  rcases h with ⟨containers, boxes, roots, locals⟩
  unfold Heap.vecSwap
  dsimp only [Id.run]
  split
  · rfl
  · split <;> simp [Bind.bind, pure, Pure.pure, Array.set!, hcid]

theorem heap_vecSwap_nonPrim_involution (h : Heap) (cid i j : Nat)
    (hcid : cid < h.containers.size)
    (hnp : ContainerKind.isPrimVec (h.containers[cid]!).kind = false)
    (hi : i < (h.containers[cid]!).vals.size)
    (hj : j < (h.containers[cid]!).vals.size) :
    (h.vecSwap cid i j).vecSwap cid i j = h := by
  by_cases hij : i = j
  · subst hij
    rcases h with ⟨containers, boxes, roots, locals⟩
    simp [Heap.vecSwap]
  · rcases h with ⟨containers, boxes, roots, locals⟩
    simp only at hcid hnp hi hj
    have hneq : (i == j) = false := by simp [hij]
    have hc0 : containers[cid]! = containers[cid] := by simp [hcid]
    rw [hc0] at hnp hi hj
    unfold Heap.vecSwap
    dsimp only [Id.run]
    rw [hneq]
    simp only [Bool.false_eq_true, ↓reduceIte, hc0, hnp, pure, Pure.pure]
    have hget : ((containers.set! cid emptyContainer).set! cid
        ⟨containers[cid].kind, containers[cid].variantTag, containers[cid].len,
         (containers[cid].vals.set! i (containers[cid].vals[j]!)).set! j (containers[cid].vals[i]!),
         containers[cid].bytes⟩)[cid]! =
        ⟨containers[cid].kind, containers[cid].variantTag, containers[cid].len,
         (containers[cid].vals.set! i (containers[cid].vals[j]!)).set! j (containers[cid].vals[i]!),
         containers[cid].bytes⟩ := by
      simp [Array.set!, hcid]
    rw [hget, hnp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    have hvals :
        let vals := containers[cid].vals
        let vals1 := (vals.set! i (vals[j]!)).set! j (vals[i]!)
        (vals1.set! i (vals1[j]!)).set! j (vals1[i]!) = vals := by
      intro vals vals1
      apply Array.ext
      · simp [vals1, Array.set!]
      · intro k hk1 hk2
        have hv1i : vals1[i]! = vals[j] := by
          simp [vals1, vals, Array.set!, hi, hj, Ne.symm hij]
        have hv1j : vals1[j]! = vals[i] := by
          simp [vals1, vals, Array.set!, hi, hj]
        simp only [Array.set!, hv1i, hv1j]
        rw [getElem_setIfInBounds_eq]
        by_cases hkj : j = k
        · subst hkj; simp
        · simp only [hkj, ↓reduceIte]
          rw [getElem_setIfInBounds_eq]
          by_cases hki : i = k
          · subst hki; simp
          · simp only [hki, ↓reduceIte, vals1, Array.set!]
            rw [getElem_setIfInBounds_eq]
            simp only [hkj, ↓reduceIte]
            rw [getElem_setIfInBounds_eq]
            simp [hki]
    rw [hvals]
    apply Array.ext
    · simp [Array.set!]
    · intro k hk1 hk2
      dsimp only [Array.set!] at hk1 ⊢
      rw [getElem_setIfInBounds_eq]
      by_cases hkc : cid = k
      · subst hkc; simp
      · simp only [hkc, ↓reduceIte]
        rw [getElem_setIfInBounds_eq]
        simp only [hkc, ↓reduceIte]
        rw [getElem_setIfInBounds_eq]
        simp only [hkc, ↓reduceIte]
        rw [getElem_setIfInBounds_eq]
        simp [hkc]

end Proofs.Move.VmSemantics
