import Proofs.Prelude
import Args
import Main
import Source
import Walkers
import Startup

/-!
# Formal Verification of CLI, Startup, Sources, and Parallel Bundle Walkers

Kernel-checked proofs covering all 5 CLI / startup modules in `client/`:
- `Args`: decimal number validation (`Args.isNumber`) and `[IP:]PORT` parser (`Args.parseListen`)
- `Main`: subcommand routing completeness, determinism, non-shadowing, and usage coverage
- `Source`: HTTPS vs directory source parsing, `Got` status disjointness, directory candidate
  distinctness, probe request framing, and fetcher initialization invariants
- `Walkers`: shared-memory slot disjointness, payload bounds, shard partitioning uniqueness,
  `WalkShare` encoding/decoding bounds, and empty-range termination
- `Startup`: bundle plan construction, weak-subjectivity trust parsing, tip estimation safety,
  genesis JWK bootstrap short-circuit, and explicit bundle path resolution

Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

namespace Proofs.Client.CliStartup

-- ============================================================================
-- Pure Kernel Loop & Bit-Packing Helpers
-- ============================================================================

private theorem list_forIn_invariant {α β : Type} (I : β → Prop)
    (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (hinit : I init)
    (hstep : ∀ a ∈ l, ∀ b, I b → match (f a b).run with
      | ForInStep.done b' => I b'
      | ForInStep.yield b' => I b') :
    I (forIn l init f : Id β).run := by
  induction l generalizing init with
  | nil =>
    rw [List.forIn_nil]
    exact hinit
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hx := hstep x List.mem_cons_self init hinit
    dsimp only [Id.run, bind, pure] at hx ⊢
    cases hfx : f x init with
    | done b' =>
      rw [hfx] at hx
      exact hx
    | yield b' =>
      rw [hfx] at hx
      exact ih b' hx (fun a ha => hstep a (List.mem_cons_of_mem x ha))

private theorem byteArray_forIn_all_spec (b : ByteArray) (P : UInt8 → Bool) :
    let res := (forIn (m := Id) b ((none : Option Bool), ()) (fun c _ =>
      if P c = true then pure (ForInStep.done (some false, ()))
      else pure (ForInStep.yield (none, ())))).run.1
    (res = none ∨ res = some false) ∧
    (res = none ↔ ∀ i (hi : i < b.size), P b[i] = false) := by
  let step : UInt8 → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)) :=
    fun c _ =>
      if P c = true then pure (ForInStep.done (some false, ()))
      else pure (ForInStep.yield (none, ()))
  have hloop : ∀ (k : Nat) (hk : k ≤ b.size),
      let r := (@ByteArray.forIn.loop (Option Bool × Unit) Id _ b step k hk (none, ())).run.1
      (r = none ∨ r = some false) ∧
      (r = none ↔ ∀ i (hi : i < b.size), b.size - k ≤ i → P b[i] = false) := by
    intro k
    induction k with
    | zero =>
      intro hk
      dsimp only
      rw [ByteArray.forIn.loop.eq_1]
      refine ⟨Or.inl rfl, ⟨fun _ i hi hge => by omega, fun _ => rfl⟩⟩
    | succ k ih =>
      intro hk
      dsimp only
      rw [ByteArray.forIn.loop.eq_2]
      dsimp only [Id.run, bind, pure]
      cases hcur : P b[b.size - 1 - k]
      · have hstep_eq : step b[b.size - 1 - k] (none, ()) = ForInStep.yield (none, ()) := by
          simp only [step, hcur, Bool.false_eq_true, ↓reduceIte, pure]
        rw [hstep_eq]
        dsimp only
        have ihk := ih (by omega)
        dsimp only [Id.run] at ihk
        refine ⟨ihk.1, ?_⟩
        rw [ihk.2]
        constructor
        · intro hall i hi hge
          by_cases heq : i = b.size - 1 - k
          · subst heq; exact hcur
          · exact hall i hi (by omega)
        · intro hall i hi hge
          exact hall i hi (by omega)
      · have hstep_eq : step b[b.size - 1 - k] (none, ()) = ForInStep.done (some false, ()) := by
          simp only [step, hcur, ↓reduceIte, pure]
        rw [hstep_eq]
        dsimp only
        refine ⟨Or.inr rfl, ⟨fun h => (by cases h), fun hall => ?_⟩⟩
        have hcontra := hall (b.size - 1 - k) (by omega) (by omega)
        rw [hcur] at hcontra
        exact Bool.noConfusion hcontra
  simpa [ForIn.forIn, ByteArray.forIn, step] using hloop b.size (Nat.le_refl _)

private theorem addrIp_packAddr_local (ip : UInt32) (port : UInt16) :
    addrIp (packAddr ip port) = ip := by
  unfold addrIp packAddr
  have hip : ip.toNat < 2 ^ 32 := ip.toBitVec.isLt
  have hpo : port.toNat < 2 ^ 16 := port.toBitVec.isLt
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt16.toNat_toUInt64,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
  rw [h16]
  by_cases hi : i < 32
  · have hlt : port.toNat < 2 ^ (16 + i) :=
      Nat.lt_of_lt_of_le hpo (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hlt, show 16 + i < 64 by omega]
  · have hlt : ip.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hip (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hlt]

private theorem addrPort_packAddr_local (ip : UInt32) (port : UInt16) :
    addrPort (packAddr ip port) = port := by
  unfold addrPort packAddr
  have hpo : port.toNat < 2 ^ 16 := port.toBitVec.isLt
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_toUInt16, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt32.toNat_toUInt64, UInt16.toNat_toUInt64,
    Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
  rw [h16]
  by_cases hi : i < 16
  · simp [hi, show ¬(16 ≤ i) by omega]
  · have hlt : port.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hpo (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hlt]

-- ============================================================================
-- Section 1: `Args` — CLI Number & Listen-Address Parser Soundness
-- ============================================================================

section ArgsProofs

theorem args_isNumber_empty : Args.isNumber "" = false := by
  decide

theorem args_isNumber_size_zero (s : String) (h : s.toUTF8.size = 0) :
    Args.isNumber s = false := by
  unfold Args.isNumber
  have hs : (s.toUTF8.size == 0) = true := beq_iff_eq.mpr h
  simp only [hs, Bool.true_or, ↓reduceIte, Id.run, pure]

theorem args_isNumber_too_long (s : String) (h : s.toUTF8.size > 18) :
    Args.isNumber s = false := by
  unfold Args.isNumber
  have hgt : decide (s.toUTF8.size > 18) = true := decide_eq_true h
  simp only [hgt, Bool.or_true, ↓reduceIte, Id.run, pure]

/-- Complete characterization of `Args.isNumber`: returns `true` iff `s` has 1..18 UTF-8 bytes
and every byte is an ASCII decimal digit (`'0'` = 48 .. `'9'` = 57). -/
theorem args_isNumber_iff (s : String) :
    Args.isNumber s = true ↔
      1 ≤ s.toUTF8.size ∧ s.toUTF8.size ≤ 18 ∧
      ∀ i (h : i < s.toUTF8.size), 48 ≤ s.toUTF8[i] ∧ s.toUTF8[i] ≤ 57 := by
  unfold Args.isNumber
  dsimp only [Id.run, bind, pure]
  by_cases hbad : s.toUTF8.size = 0 ∨ 18 < s.toUTF8.size
  · have hcond : (s.toUTF8.size == 0 || decide (s.toUTF8.size > 18)) = true := by
      rcases hbad with h0 | h18
      · rw [beq_iff_eq.mpr h0]; rfl
      · rw [decide_eq_true h18]; exact Bool.or_true _
    simp only [hcond, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro h1 h2
    omega
  · have ⟨hge1, hle18⟩ : 1 ≤ s.toUTF8.size ∧ s.toUTF8.size ≤ 18 := by omega
    have hcond : (s.toUTF8.size == 0 || decide (s.toUTF8.size > 18)) = false := by
      rw [beq_false_of_ne (by omega : s.toUTF8.size ≠ 0),
          decide_eq_false (by omega : ¬(s.toUTF8.size > 18))]
      rfl
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hge1, hle18, true_and]
    let P : UInt8 → Bool := fun c => decide (c < 48) || decide (c > 57)
    have ⟨hcases, hiff⟩ := byteArray_forIn_all_spec s.toUTF8 P
    dsimp only [Id.run, P, pure] at hcases hiff
    rcases hcases with hnone | hfalse
    · rw [hnone]
      simp only [true_iff]
      intro i hi
      have hbi := hiff.mp hnone i hi
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt8.lt_iff_toNat_lt,
        UInt8.le_iff_toNat_le, gt_iff_lt] at hbi ⊢
      have h48 : (48 : UInt8).toNat = 48 := rfl
      have h57 : (57 : UInt8).toNat = 57 := rfl
      rw [h48, h57] at hbi ⊢
      omega
    · rw [hfalse]
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      have hall' : ∀ i (hi : i < s.toUTF8.size),
          (decide (s.toUTF8[i] < 48) || decide (s.toUTF8[i] > 57)) = false := by
        intro i hi
        have hbi := hall i hi
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt8.lt_iff_toNat_lt,
          UInt8.le_iff_toNat_le, gt_iff_lt] at hbi ⊢
        have h48 : (48 : UInt8).toNat = 48 := rfl
        have h57 : (57 : UInt8).toNat = 57 := rfl
        rw [h48, h57] at hbi ⊢
        omega
      have hnone := hiff.mpr hall'
      rw [hfalse] at hnone
      cases hnone

theorem args_isNumber_sound (s : String) (h : Args.isNumber s = true) :
    1 ≤ s.toUTF8.size ∧ s.toUTF8.size ≤ 18 ∧
    ∀ i (hi : i < s.toUTF8.size), 48 ≤ s.toUTF8[i] ∧ s.toUTF8[i] ≤ 57 :=
  (args_isNumber_iff s).mp h

theorem args_parseListen_empty : Args.parseListen "" = 0 := by
  decide +kernel

private theorem range_colon_no_match (b : ByteArray)
    (hno : ∀ i (hi : i < b.size), b[i] ≠ 58) :
    (forIn (m := Id) [0:b.size] b.size (fun i colon =>
      if (b[i]! == 58) = true then pure (ForInStep.yield i)
      else pure (ForInStep.yield colon))).run = b.size := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply list_forIn_invariant (fun c => c = b.size) _ b.size _ rfl
  intro a ha c hc
  have hlt : a < b.size := by
    simp only [List.mem_range', Std.Legacy.Range.size] at ha
    omega
  have hbi : b[a]! = b[a] := getElem!_pos b a hlt
  have hne : (b[a]! == 58) = false := by
    rw [hbi]
    exact beq_false_of_ne (hno a hlt)
  simpa [hne, pure, Id.run] using hc

/-- Universal soundness of `Args.parseListen`: any non-zero packed listen address carries
a valid TCP port in `[1, 65535]`. -/
theorem args_parseListen_nonzero_port_bounds (v : String) (h : Args.parseListen v ≠ 0) :
    1 ≤ (addrPort (Args.parseListen v)).toNat ∧ (addrPort (Args.parseListen v)).toNat ≤ 65535 := by
  unfold Args.parseListen at h ⊢
  dsimp only [Id.run, bind, pure] at h ⊢
  suffices ∀ (colon : Nat),
      let portText := if (colon == v.toUTF8.size) = true then v
        else String.fromUTF8! (v.toUTF8.extract (colon + 1) v.toUTF8.size)
      let res :=
        if (!Args.isNumber portText) = true then 0
        else
          let port := portText.toNat!
          if (port == 0 || decide (port > 65535)) = true then 0
          else if (colon == v.toUTF8.size) = true then packAddr 0x7F000001 port.toUInt16
          else
            let host := String.fromUTF8! (v.toUTF8.extract 0 colon)
            let ip := Ip.parse host
            if (ip == 0 && host != "0.0.0.0") = true then 0
            else packAddr ip port.toUInt16
      res ≠ 0 → 1 ≤ (addrPort res).toNat ∧ (addrPort res).toNat ≤ 65535 by
    exact this _ h
  intro colon portText res hne
  dsimp only [res] at hne ⊢
  by_cases hnum : (!Args.isNumber portText) = true
  · simp only [hnum, ↓reduceIte] at hne
    exact absurd rfl hne
  · simp only [hnum, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    by_cases hbad : (portText.toNat! == 0 || decide (portText.toNat! > 65535)) = true
    · simp only [hbad, ↓reduceIte] at hne
      exact absurd rfl hne
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have ⟨hpos, hle⟩ : 1 ≤ portText.toNat! ∧ portText.toNat! ≤ 65535 := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt, not_or] at hbad
        omega
      have hport_u16 : portText.toNat!.toUInt16.toNat = portText.toNat! := by
        change portText.toNat! % 2 ^ 16 = portText.toNat!
        exact Nat.mod_eq_of_lt (by omega)
      by_cases hcol : (colon == v.toUTF8.size) = true
      · simp only [hcol, ↓reduceIte, addrPort_packAddr_local, hport_u16]
        exact ⟨hpos, hle⟩
      · simp only [hcol, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        by_cases hip : (Ip.parse (String.fromUTF8! (v.toUTF8.extract 0 colon)) == 0 &&
            String.fromUTF8! (v.toUTF8.extract 0 colon) != "0.0.0.0") = true
        · simp only [hip, ↓reduceIte] at hne
          exact absurd rfl hne
        · simp only [hip, Bool.false_eq_true, ↓reduceIte, addrPort_packAddr_local, hport_u16]
          exact ⟨hpos, hle⟩

/-- When a listen specification contains no `':'`, any accepted address defaults to IPv4 loopback
`127.0.0.1` (`0x7F000001`). -/
theorem args_parseListen_no_colon_loopback (v : String)
    (hno : ∀ i (hi : i < v.toUTF8.size), v.toUTF8[i] ≠ 58)
    (hne : Args.parseListen v ≠ 0) :
    addrIp (Args.parseListen v) = 0x7F000001 := by
  unfold Args.parseListen at hne ⊢
  dsimp only [Id.run, bind, pure] at hne ⊢
  have hcol := range_colon_no_match v.toUTF8 hno
  dsimp only [Id.run, pure] at hcol
  rw [hcol] at hne ⊢
  simp only [beq_self_eq_true, ↓reduceIte] at hne ⊢
  by_cases hnum : (!Args.isNumber v) = true
  · simp only [hnum, ↓reduceIte] at hne
    exact absurd rfl hne
  · simp only [hnum, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    by_cases hbad : (v.toNat! == 0 || decide (v.toNat! > 65535)) = true
    · simp only [hbad, ↓reduceIte] at hne
      exact absurd rfl hne
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, addrIp_packAddr_local]

/-- Any string without a `':'` that fails `Args.isNumber` is rejected by `Args.parseListen`. -/
theorem args_parseListen_no_colon_non_number (v : String)
    (hno : ∀ i (hi : i < v.toUTF8.size), v.toUTF8[i] ≠ 58)
    (hnotnum : Args.isNumber v = false) :
    Args.parseListen v = 0 := by
  unfold Args.parseListen
  dsimp only [Id.run, bind, pure]
  have hcol := range_colon_no_match v.toUTF8 hno
  dsimp only [Id.run, pure] at hcol
  rw [hcol]
  simp only [beq_self_eq_true, ↓reduceIte, hnotnum, Bool.not_false]

end ArgsProofs

-- ============================================================================
-- Section 2: `Main` — Subcommand Dispatch Completeness & Determinism
-- ============================================================================

section MainProofs

/-- Pure command-routing function matching `Main.main`'s exact `if/else if` chain. -/
def mainRouter (cmd : String) : IO Unit :=
  if cmd == "checkpoint" then checkpointMain 2
  else if cmd == "bundle" then bundleMain 2
  else if cmd == "p2p" then p2pMain 2
  else if cmd == "snapshot" then snapshotMain 2
  else if cmd == "object" then objectMain 2
  else if cmd == "replay" then replayMain 2
  else if cmd == "verify-object" then verifyObjectMain 2
  else if cmd == "serve" then RunServe.serveMain 2
  else if cmd == "consensus" then RunZui.consensusMain 2
  else if cmd == "validator" then RunZui.validatorMain 2
  else if cmd == "config" then RunZui.configMain 2
  else if cmd == "dst" then RunZui.dstMain 2
  else if cmd == "gpu" then RunZui.gpuMain 2
  else if cmd == "shadow" then RunZui.shadowMain 2
  else if cmd == "cpu" then cpuMain
  else if cmd == "help" || cmd == "--help" || cmd == "-h" then IO.print mainUsage
  else if cmd == "follow" then followMain 2
  else followMain 1

/-- `Main.main` is definitionally equivalent to reading `Sys.argc` / `Sys.arg 1` and routing
through `mainRouter`. -/
theorem main_eq_router :
    main = (do
      let argc ← Sys.argc
      let cmd ← if argc >= 2 then Sys.arg 1 else pure ""
      mainRouter cmd) := rfl

theorem mainRouter_checkpoint : mainRouter "checkpoint" = checkpointMain 2 := rfl
theorem mainRouter_bundle : mainRouter "bundle" = bundleMain 2 := rfl
theorem mainRouter_p2p : mainRouter "p2p" = p2pMain 2 := rfl
theorem mainRouter_snapshot : mainRouter "snapshot" = snapshotMain 2 := rfl
theorem mainRouter_object : mainRouter "object" = objectMain 2 := rfl
theorem mainRouter_replay : mainRouter "replay" = replayMain 2 := rfl
theorem mainRouter_verify_object : mainRouter "verify-object" = verifyObjectMain 2 := rfl
theorem mainRouter_serve : mainRouter "serve" = RunServe.serveMain 2 := rfl
theorem mainRouter_consensus : mainRouter "consensus" = RunZui.consensusMain 2 := rfl
theorem mainRouter_validator : mainRouter "validator" = RunZui.validatorMain 2 := rfl
theorem mainRouter_config : mainRouter "config" = RunZui.configMain 2 := rfl
theorem mainRouter_dst : mainRouter "dst" = RunZui.dstMain 2 := rfl
theorem mainRouter_gpu : mainRouter "gpu" = RunZui.gpuMain 2 := rfl
theorem mainRouter_shadow : mainRouter "shadow" = RunZui.shadowMain 2 := rfl
theorem mainRouter_cpu : mainRouter "cpu" = cpuMain := rfl
theorem mainRouter_help : mainRouter "help" = IO.print mainUsage := rfl
theorem mainRouter_help_long : mainRouter "--help" = IO.print mainUsage := rfl
theorem mainRouter_help_short : mainRouter "-h" = IO.print mainUsage := rfl
theorem mainRouter_follow : mainRouter "follow" = followMain 2 := rfl

/-- Any unrecognized token (including `""` when `argc < 2` or option flags like `--from`) falls
through to `followMain 1` so `leansui [options]` defaults to `follow`. -/
theorem mainRouter_default_follow (cmd : String)
    (h1 : cmd ≠ "checkpoint") (h2 : cmd ≠ "bundle") (h3 : cmd ≠ "p2p")
    (h4 : cmd ≠ "snapshot") (h5 : cmd ≠ "object") (h6 : cmd ≠ "replay")
    (h7 : cmd ≠ "verify-object") (h8 : cmd ≠ "serve") (h9 : cmd ≠ "consensus")
    (h10 : cmd ≠ "validator") (h11 : cmd ≠ "config") (h12 : cmd ≠ "dst")
    (h13 : cmd ≠ "gpu") (h14 : cmd ≠ "shadow") (h15 : cmd ≠ "cpu")
    (h16 : cmd ≠ "help") (h17 : cmd ≠ "--help") (h18 : cmd ≠ "-h")
    (h19 : cmd ≠ "follow") :
    mainRouter cmd = followMain 1 := by
  unfold mainRouter
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

/-- All 19 CLI command tokens handled by `Main.main` are pairwise distinct (no shadowed branch). -/
theorem main_commands_nodup :
    (["checkpoint", "bundle", "p2p", "snapshot", "object", "replay", "verify-object",
      "serve", "consensus", "validator", "config", "dst", "gpu", "shadow",
      "cpu", "help", "--help", "-h", "follow"] : List String).Nodup := by
  decide

/-- `mainUsage` is non-empty (exact UTF-8 byte length > 0). -/
theorem mainUsage_nonempty : mainUsage.utf8ByteSize > 0 := by
  unfold mainUsage
  simp only [String.utf8ByteSize_append]
  have h1 : ("leansui — a Sui client in Lean, compiled by leanc\n" : String).utf8ByteSize > 0 := by
    decide
  omega

theorem cpuMain_def :
    cpuMain = (do IO.print Cpu.report; IO.print (← Net.Transport.probeReport)) := rfl

end MainProofs

-- ============================================================================
-- Section 3: `Source` — Checkpoint Source Parsing, Failover & Framing
-- ============================================================================

section SourceProofs

theorem src_startsWith_empty (s : String) : Src.startsWith s "" = true := by
  unfold Src.startsWith
  have h0 : ("" : String).toUTF8.size = 0 := rfl
  have he : s.toUTF8.extract 0 0 = ("" : String).toUTF8 := by
    apply Proofs.byteArray_ext
    have hs1 : (s.toUTF8.extract 0 0).size = 0 := by simp
    have h1 : (s.toUTF8.extract 0 0).data.size = 0 := hs1
    have h2 : ("" : String).toUTF8.data.size = 0 := rfl
    exact (Array.eq_empty_of_size_eq_zero h1).trans (Array.eq_empty_of_size_eq_zero h2).symm
  simp only [h0, he, beq_self_eq_true, Bool.and_true, decide_eq_true_eq]
  exact Nat.zero_le _

theorem src_startsWith_size_le (s pre : String) (h : Src.startsWith s pre = true) :
    pre.toUTF8.size ≤ s.toUTF8.size := by
  unfold Src.startsWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem src_parse_https_iff (v : String) :
    (Src.parse v).https = Src.startsWith v "https://" := by
  unfold Src.parse
  cases Src.startsWith v "https://" <;> simp

theorem src_parse_https_dir_empty (v : String) (h : Src.startsWith v "https://" = true) :
    (Src.parse v).dir = "" := by
  unfold Src.parse
  simp [h]

theorem src_parse_dir_fields_empty (v : String) (h : Src.startsWith v "https://" = false) :
    (Src.parse v).https = false ∧ (Src.parse v).host = "" ∧ (Src.parse v).pathPrefix = "" := by
  unfold Src.parse
  simp [h]

theorem src_bucket_name : Src.bucket.name = "https://checkpoints.mainnet.sui.io" := by
  decide

theorem src_bucket_is_https :
    Src.bucket.https = true ∧ Src.bucket.dir = "" ∧
    Src.startsWith Src.bucket.name "https://" = true := by
  decide +kernel

/-- A source response `Src.Got` can never simultaneously be `found` (200/206) and `missing` (404). -/
theorem src_got_found_missing_disjoint (g : Src.Got) :
    ¬(g.found = true ∧ g.missing = true) := by
  unfold Src.Got.found Src.Got.missing
  intro ⟨hf, hm⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at hf hm
  omega

theorem src_got_found_iff (g : Src.Got) :
    g.found = true ↔ g.status = 200 ∨ g.status = 206 := by
  unfold Src.Got.found
  simp [Bool.or_eq_true, beq_iff_eq]

theorem src_got_missing_iff (g : Src.Got) :
    g.missing = true ↔ g.status = 404 := by
  unfold Src.Got.missing
  simp [beq_iff_eq]

theorem src_got_network_err_neither (g : Src.Got) (h : g.status = 0) :
    g.found = false ∧ g.missing = false := by
  unfold Src.Got.found Src.Got.missing
  simp [h]

/-- All four local directory layout candidates (`<seq>.binpb.zst`, `binpb/<seq>.binpb.zst`,
`<seq>.chk`, `chk/<seq>.chk`) are pairwise distinct for every directory and sequence number. -/
theorem src_dirCandidate_pairwise_distinct (dir : String) (seq : UInt64) :
    Src.dirCandidate dir seq 0 ≠ Src.dirCandidate dir seq 1 ∧
    Src.dirCandidate dir seq 0 ≠ Src.dirCandidate dir seq 2 ∧
    Src.dirCandidate dir seq 0 ≠ Src.dirCandidate dir seq 3 ∧
    Src.dirCandidate dir seq 1 ≠ Src.dirCandidate dir seq 2 ∧
    Src.dirCandidate dir seq 1 ≠ Src.dirCandidate dir seq 3 ∧
    Src.dirCandidate dir seq 2 ≠ Src.dirCandidate dir seq 3 := by
  unfold Src.dirCandidate
  simp only [beq_self_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
  have hs0 : (s!"{dir}/{seq}.binpb.zst" : String).utf8ByteSize =
      dir.utf8ByteSize + (toString seq).utf8ByteSize + 11 := by
    simp only [String.utf8ByteSize_append, toString]
    have h1 : ("/" : String).utf8ByteSize = 1 := rfl
    have h2 : (".binpb.zst" : String).utf8ByteSize = 10 := rfl
    have h3 : ("" : String).utf8ByteSize = 0 := rfl
    omega
  have hs1 : (s!"{dir}/binpb/{seq}.binpb.zst" : String).utf8ByteSize =
      dir.utf8ByteSize + (toString seq).utf8ByteSize + 17 := by
    simp only [String.utf8ByteSize_append, toString]
    have h1 : ("/binpb/" : String).utf8ByteSize = 7 := rfl
    have h2 : (".binpb.zst" : String).utf8ByteSize = 10 := rfl
    have h3 : ("" : String).utf8ByteSize = 0 := rfl
    omega
  have hs2 : (s!"{dir}/{seq}.chk" : String).utf8ByteSize =
      dir.utf8ByteSize + (toString seq).utf8ByteSize + 5 := by
    simp only [String.utf8ByteSize_append, toString]
    have h1 : ("/" : String).utf8ByteSize = 1 := rfl
    have h2 : (".chk" : String).utf8ByteSize = 4 := rfl
    have h3 : ("" : String).utf8ByteSize = 0 := rfl
    omega
  have hs3 : (s!"{dir}/chk/{seq}.chk" : String).utf8ByteSize =
      dir.utf8ByteSize + (toString seq).utf8ByteSize + 9 := by
    simp only [String.utf8ByteSize_append, toString]
    have h1 : ("/chk/" : String).utf8ByteSize = 5 := rfl
    have h2 : (".chk" : String).utf8ByteSize = 4 := rfl
    have h3 : ("" : String).utf8ByteSize = 0 := rfl
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg String.utf8ByteSize h; omega
  · intro h; have := congrArg String.utf8ByteSize h; omega
  · intro h; have := congrArg String.utf8ByteSize h; omega
  · intro h; have := congrArg String.utf8ByteSize h; omega
  · intro h; have := congrArg String.utf8ByteSize h; omega
  · intro h; have := congrArg String.utf8ByteSize h; omega

theorem src_fetcher_create_invariants (sources : Array Src.Source) :
    (Src.Fetcher.create sources).sources = sources ∧
    (Src.Fetcher.create sources).clients.size = sources.size ∧
    (Src.Fetcher.create sources).connects = 0 ∧
    (Src.Fetcher.create sources).retries = 0 := by
  unfold Src.Fetcher.create
  have hsz : ∀ (l : List Src.Source) (init : Array Https.Client),
      (forIn (m := Id) l init (fun s cs =>
        pure (ForInStep.yield (cs.push (Https.Client.create (if s.https then s.host else "localhost")))))).run.size =
      init.size + l.length := by
    intro l
    induction l with
    | nil =>
      intro init
      rw [List.forIn_nil]
      simp [pure, Id.run]
    | cons s ss ih =>
      intro init
      rw [List.forIn_cons]
      dsimp only [Id.run, bind, pure] at ih ⊢
      rw [ih (init.push _), Array.size_push]
      simp
      omega
  have hconv :
      (forIn (m := Id) sources (#[] : Array Https.Client) (fun s cs =>
        pure (ForInStep.yield (cs.push (Https.Client.create (if s.https then s.host else "localhost")))))).run.size =
      sources.size := by
    rw [← Array.forIn_toList, hsz sources.toList #[]]
    simp
  refine ⟨rfl, hconv, rfl, rfl⟩

/-- Existence probes send `Range: bytes=0-0\r\n` (18 bytes) and never collide with full GETs. -/
theorem src_request_probe_size (host path : String) :
    (Src.request host path true).size = (Src.request host path false).size + 18 := by
  unfold Src.request
  simp only [↓reduceIte, Bool.false_eq_true, String.toUTF8, String.size_toByteArray,
    String.utf8ByteSize_append]
  have h1 : ("Range: bytes=0-0\r\n" : String).utf8ByteSize = 18 := by decide
  have h2 : ("" : String).utf8ByteSize = 0 := rfl
  rw [h1, h2]
  omega

theorem src_request_probe_ne_full (host path : String) :
    Src.request host path true ≠ Src.request host path false := by
  intro h
  have hs := congrArg ByteArray.size h
  rw [src_request_probe_size] at hs
  omega

theorem src_maxLocalFile_eq_1gib : Src.maxLocalFile = 1073741824 := by
  decide

end SourceProofs

-- ============================================================================
-- Section 4: `Walkers` — Parallel Bundle Walk Memory & Sharding Invariants
-- ============================================================================

section WalkersProofs

theorem walkers_slotSize_gt_header :
    Walkers.slotSize = 1024 ∧ (16 : UInt64) < Walkers.slotSize := by
  decide

theorem walkers_shared_page_size :
    Walkers.slotSize.toNat * Walkers.maxParts = 65536 ∧
    Walkers.slotSize * Walkers.maxParts.toUInt64 = 65536 := by
  decide

/-- Distinct walker slots `[j * slotSize, (j+1) * slotSize)` and `[k * slotSize, (k+1) * slotSize)`
in the shared mmap page are strictly disjoint and lie within the 64 KiB mapping. -/
theorem walkers_slots_disjoint (j k : Nat) (hjk : j < k) (hk : k < Walkers.maxParts) :
    j * Walkers.slotSize.toNat + Walkers.slotSize.toNat ≤ k * Walkers.slotSize.toNat ∧
    k * Walkers.slotSize.toNat + Walkers.slotSize.toNat ≤ Walkers.slotSize.toNat * Walkers.maxParts := by
  have hslot : Walkers.slotSize.toNat = 1024 := rfl
  have hmax : Walkers.maxParts = 64 := rfl
  rw [hslot, hmax] at *
  constructor
  · have h1 : (j + 1) * 1024 ≤ k * 1024 := Nat.mul_le_mul_right 1024 (Nat.succ_le_of_lt hjk)
    simpa [Nat.add_mul] using h1
  · have h2 : (k + 1) * 1024 ≤ 64 * 1024 := Nat.mul_le_mul_right 1024 (Nat.succ_le_of_lt hk)
    have hcomm : 1024 * 64 = 64 * 1024 := Nat.mul_comm 1024 64
    rw [hcomm]
    simpa [Nat.add_mul] using h2

/-- Payload clamping in `Walkers.start` guarantees `16 + n ≤ slotSize`, preventing cross-slot
buffer overflow in shared memory. -/
theorem walkers_payload_cap_fits (b : ByteArray) :
    let n := if b.size.toUInt64 > Walkers.slotSize - 16 then Walkers.slotSize - 16 else b.size.toUInt64
    16 + n.toNat ≤ Walkers.slotSize.toNat := by
  dsimp only
  have hsub : (Walkers.slotSize - 16).toNat = 1008 := by decide
  have hslot : Walkers.slotSize.toNat = 1024 := rfl
  by_cases hgt : b.size.toUInt64 > Walkers.slotSize - 16
  · simp only [hgt, ↓reduceIte, hsub, hslot]
    omega
  · simp only [hgt, ↓reduceIte]
    have hle : b.size.toUInt64.toNat ≤ (Walkers.slotSize - 16).toNat :=
      Nat.le_of_not_lt (fun hlt => hgt (UInt64.lt_iff_toNat_lt.mpr hlt))
    rw [hsub] at hle
    rw [hslot]
    omega

/-- Shard partitioning completeness & uniqueness: every bundle entry `i ∈ [first, stop)` is
assigned to a unique walker `k ∈ [0, parts)` via `i % parts = k`. -/
theorem walkers_shard_partition_unique (first stop parts : Nat) (hp : 0 < parts)
    (i : Nat) (_h1 : first ≤ i) (_h2 : i < stop) :
    ∃ k, k < parts ∧ i % parts = k ∧ ∀ k', k' < parts → i % parts = k' → k' = k := by
  refine ⟨i % parts, Nat.mod_lt i hp, rfl, ?_⟩
  intro k' _ hk'
  exact hk'.symm

theorem walkers_walkShare_bad_bundle (bd : Sui.Bundle) (anchor : ByteArray)
    (first stop part parts : Nat) (hbd : bd.err ≠ "") :
    (Sui.walkShare bd anchor first stop part parts).err = bd.err := by
  unfold Sui.walkShare
  have hne : (bd.err != "") = true := bne_iff_ne.mpr hbd
  simp [hne]

theorem walkers_walkShare_encode_size (w : Sui.WalkShare) :
    w.encode.size = 28 + w.err.toUTF8.size := by
  unfold Sui.WalkShare.encode
  have hp16 : ∀ (b : ByteArray) (v : UInt64), (Fast.push16 b v).size = b.size + 2 := by
    intro b v; simp [Fast.push16, ByteArray.size_push]
  have hp32 : ∀ (b : ByteArray) (v : UInt64), (Fast.push32 b v).size = b.size + 4 := by
    intro b v; simp [Fast.push32, hp16]
  have hp64 : ∀ (b : ByteArray) (v : UInt64), (Fast.push64 b v).size = b.size + 8 := by
    intro b v; simp [Fast.push64, hp32]
  have hemp : (ByteArray.emptyWithCapacity 64).size = 0 := rfl
  simp only [ByteArray.size_append, hp32, hp64, hemp]

theorem walkers_walkShare_decode_short (b : ByteArray) (h : b.size < 28) :
    (Sui.WalkShare.decode b).err = "short walk report" := by
  unfold Sui.WalkShare.decode
  simp [h]

/-- When `stop ≤ first`, `Walkers.run` returns immediately with an empty passed `Tally` without
creating shared memory or forking child walkers. -/
theorem walkers_run_empty_range (bd : Sui.Bundle) (anchor : ByteArray)
    (first stop parts : Nat) (h : stop ≤ first) :
    Walkers.run bd anchor first stop parts =
      (do let _ ← IO.monoMsNow; pure (⟨true, "", 0, 0⟩, 0)) := by
  unfold Walkers.run
  simp [h]

end WalkersProofs

-- ============================================================================
-- Section 5: `Startup` — Committee Planning, Trust Anchor & Tip Estimation
-- ============================================================================

section StartupProofs

theorem startup_failedPlan_spec (why : String) :
    (Startup.failedPlan why).err = why ∧
    (Startup.failedPlan why).hasPrev = false ∧
    (Startup.failedPlan why).walkFirst = 0 ∧
    (Startup.failedPlan why).walkStop = 0 ∧
    (Startup.failedPlan why).extendedCommittees = #[] := by
  simp [Startup.failedPlan]

theorem startup_fromBundle_bad_bundle (bd : Sui.Bundle) (epoch : UInt64) (trusted : Nat)
    (h : bd.err ≠ "") :
    (Startup.fromBundle bd epoch trusted).err = s!"bundle: {bd.err}" := by
  unfold Startup.fromBundle
  simp [h, Startup.failedPlan]

theorem startup_fromBundle_epoch_out_of_range (bd : Sui.Bundle) (epoch : UInt64) (trusted : Nat)
    (hbd : bd.err = "") (he : epoch.toNat > bd.entries.size) :
    (Startup.fromBundle bd epoch trusted).err ≠ "" := by
  unfold Startup.fromBundle
  simp only [hbd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, he, Startup.failedPlan,
    Id.run, pure]
  intro h
  have hs := congrArg String.utf8ByteSize h
  simp only [String.utf8ByteSize_append, toString] at hs
  have hp : ("the bundle ends with epoch " : String).utf8ByteSize > 0 := by decide
  have hz : ("" : String).utf8ByteSize = 0 := rfl
  omega

/-- Weak subjectivity guard: a trusted end-of-epoch checkpoint ending epoch `trusted` can never
vouch for an epoch `≤ trusted`. -/
theorem startup_fromBundle_trusted_past_epoch (bd : Sui.Bundle) (epoch : UInt64) (trusted : Nat)
    (hbd : bd.err = "") (he : epoch.toNat ≤ bd.entries.size)
    (ht : trusted < bd.entries.size) (hlt : epoch.toNat ≤ trusted) :
    (Startup.fromBundle bd epoch trusted).err ≠ "" := by
  unfold Startup.fromBundle
  have hnotgt : ¬ (bd.entries.size < epoch.toNat) := Nat.not_lt.mpr he
  have htr : (decide (trusted < bd.entries.size) &&
      decide (epoch.toNat < if trusted < bd.entries.size then trusted + 1 else 0)) = true := by
    simp [ht, show epoch.toNat < trusted + 1 by omega]
  simp only [hbd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnotgt, htr,
    Startup.failedPlan, Id.run, pure]
  intro h
  have hs := congrArg String.utf8ByteSize h
  simp only [String.utf8ByteSize_append, toString] at hs
  have hp : ("the trusted checkpoint ends epoch " : String).utf8ByteSize > 0 := by decide
  have hz : ("" : String).utf8ByteSize = 0 := rfl
  omega

/-- Whenever `Startup.fromBundle` succeeds (`plan.err = ""`), the resulting plan preserves the
requested epoch, sets `hasPrev = true`, and produces valid walk bounds
`walkFirst ≤ walkStop ≤ bd.entries.size` with `walkFirst = trusted + 1` (when trusted is in the
bundle) or `0` (when walking from genesis). -/
theorem startup_fromBundle_ok_invariants (bd : Sui.Bundle) (epoch : UInt64) (trusted : Nat)
    (hok : (Startup.fromBundle bd epoch trusted).err = "") :
    let p := Startup.fromBundle bd epoch trusted
    p.epoch = epoch ∧
    p.hasPrev = true ∧
    p.walkFirst ≤ p.walkStop ∧
    p.walkStop ≤ bd.entries.size ∧
    p.walkFirst = (if trusted < bd.entries.size then trusted + 1 else 0) ∧
    p.extendedCommittees = #[] := by
  dsimp only
  unfold Startup.fromBundle at hok ⊢
  dsimp only [Id.run, pure] at hok ⊢
  by_cases hbd : bd.err ≠ ""
  · simp only [hbd, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, Startup.failedPlan] at hok
    have hs := congrArg String.utf8ByteSize hok
    simp only [String.utf8ByteSize_append, toString] at hs
    have hp : ("bundle: " : String).utf8ByteSize > 0 := by decide
    have hz : ("" : String).utf8ByteSize = 0 := rfl
    omega
  · have hbd0 : bd.err = "" := Classical.not_not.mp hbd
    simp only [hbd0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases he : bd.entries.size < epoch.toNat
    · simp only [he, ↓reduceIte, Startup.failedPlan] at hok
      have hs := congrArg String.utf8ByteSize hok
      simp only [String.utf8ByteSize_append, toString] at hs
      have hp : ("the bundle ends with epoch " : String).utf8ByteSize > 0 := by decide
      have hz : ("" : String).utf8ByteSize = 0 := rfl
      omega
    · have hle : epoch.toNat ≤ bd.entries.size := Nat.le_of_not_lt he
      simp only [he, ↓reduceIte] at hok ⊢
      let first := if trusted < bd.entries.size then trusted + 1 else 0
      by_cases htr : trusted < bd.entries.size ∧ epoch.toNat < first
      · have htrb : (decide (trusted < bd.entries.size) && decide (epoch.toNat < first)) = true := by
          simp [htr.1, htr.2]
        simp only [first] at htrb
        simp only [htrb, ↓reduceIte, Startup.failedPlan] at hok
        have hs := congrArg String.utf8ByteSize hok
        simp only [String.utf8ByteSize_append, toString] at hs
        have hp : ("the trusted checkpoint ends epoch " : String).utf8ByteSize > 0 := by decide
        have hz : ("" : String).utf8ByteSize = 0 := rfl
        omega
      · have htr_bool : (decide (trusted < bd.entries.size) &&
            decide (epoch.toNat < if trusted < bd.entries.size then trusted + 1 else 0)) = false := by
          cases h1 : decide (trusted < bd.entries.size)
          · rfl
          · cases h2 : decide (epoch.toNat < if trusted < bd.entries.size then trusted + 1 else 0)
            · rfl
            · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ htr
        simp only [htr_bool, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hfirst_le : first ≤ epoch.toNat := by
          by_cases ht : trusted < bd.entries.size
          · have hnot : ¬ (epoch.toNat < first) := fun h => htr ⟨ht, h⟩
            omega
          · simp [first, ht]
        by_cases he0 : epoch.toNat = 0
        · simp only [he0, beq_self_eq_true, ↓reduceIte] at hok ⊢
          have hepoch0 : epoch = 0 := UInt64.toNat_inj.mp he0
          have hfirst0 : (if trusted < bd.entries.size then trusted + 1 else 0) = 0 := by
            have : first = 0 := by omega
            exact this
          let w := Sui.Walk.genesis bd Sui.mainnetGenesisDigest
          by_cases hw : w.err ≠ ""
          · simp only [w] at hw
            simp only [hw, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, Startup.failedPlan] at hok
          · have hw0 : w.err = "" := Classical.not_not.mp hw
            simp only [w] at hw0
            simp only [hw0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            refine ⟨hepoch0.symm, trivial, Nat.zero_le _, ?_, hfirst0.symm, trivial⟩
            by_cases hpos : 0 < bd.entries.size
            · simp only [hpos, ↓reduceIte]; omega
            · simp only [hpos, ↓reduceIte]; exact Nat.zero_le _
        · have hne0 : (epoch.toNat == 0) = false := beq_false_of_ne he0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          cases hnc : bd.nextCommittee (epoch.toNat - 1) with
          | none =>
            simp only [hnc, Startup.failedPlan] at hok
            have hs := congrArg String.utf8ByteSize hok
            simp only [String.utf8ByteSize_append, toString] at hs
            have hp : ("bundle entry " : String).utf8ByteSize > 0 := by decide
            have hz : ("" : String).utf8ByteSize = 0 := rfl
            omega
          | some cp =>
            rcases cp with ⟨com, prev⟩
            simp only [hnc] at hok ⊢
            cases hp : Sui.prepare com with
            | none =>
              simp only [hp, Startup.failedPlan] at hok
              have hs := congrArg String.utf8ByteSize hok
              simp only [String.utf8ByteSize_append, toString] at hs
              have hpre : ("a key of committee " : String).utf8ByteSize > 0 := by decide
              have hz : ("" : String).utf8ByteSize = 0 := rfl
              omega
            | some p =>
              simp only [hp] at hok ⊢
              refine ⟨trivial, trivial, ?_, ?_, trivial, trivial⟩
              · by_cases hlt : epoch.toNat < bd.entries.size
                · simp only [hlt, ↓reduceIte]
                  change first ≤ epoch.toNat + 1
                  omega
                · simp only [hlt, ↓reduceIte]
                  exact hfirst_le
              · by_cases hlt : epoch.toNat < bd.entries.size
                · simp only [hlt, ↓reduceIte]; omega
                · simp only [hlt, ↓reduceIte]; exact hle

theorem startup_parseTrust_empty : Startup.parseTrust "" = none := by
  decide +kernel

/-- Helper: a range loop whose early-return slot starts at `none` and only exits with `some none`
always finishes with `.1 = none ∨ .1 = some none`. -/
private theorem range_early_none_only {α β : Type} (r : Std.Legacy.Range) (init : β)
    (cond : Nat → Bool) (step : Nat → β → β) :
    let res : Option (Option α) × β :=
      (forIn (m := Id) r (none, init) (fun i s =>
        if cond i = true then pure (ForInStep.done (some none, s.2))
        else pure (ForInStep.yield (none, step i s.2)))).run
    res.1 = none ∨ res.1 = some none := by
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_forIn_invariant
    (I := fun s : Option (Option α) × β => s.1 = none ∨ s.1 = some none)
    (List.range' r.start r.size r.step) (none, init) _ (Or.inl rfl)
    (fun i _ s _ => by
      by_cases hc : cond i = true
      · simp [hc, pure, Id.run]
      · simp [hc, pure, Id.run])

/-- Any accepted `--trust-checkpoint SEQ:DIGEST` always yields a 32-byte digest. -/
theorem startup_parseTrust_digest_size (v : String) (seq : UInt64) (dg : ByteArray)
    (h : Startup.parseTrust v = some (seq, dg)) :
    dg.size = 32 := by
  unfold Startup.parseTrust at h
  dsimp only [Id.run, bind, pure] at h
  let colon : Nat := (forIn (m := Id) [0:v.toUTF8.size] v.toUTF8.size fun i c =>
    if (c == v.toUTF8.size && v.toUTF8[i]! == 58) = true then pure (ForInStep.yield i)
    else pure (ForInStep.yield c)).run
  by_cases hbad : (colon == 0 || decide (colon ≥ v.toUTF8.size - 1) || decide (colon > 19)) = true
  · dsimp only [colon, Id.run, pure] at hbad
    simp only [hbad, ↓reduceIte] at h
    cases h
  · dsimp only [colon, Id.run, pure] at hbad
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    have hr1 := range_early_none_only (α := UInt64 × ByteArray) [0:colon] 0
      (fun i => decide (v.toUTF8[i]! < 48) || decide (v.toUTF8[i]! > 57))
      (fun i s => s * 10 + (v.toUTF8[i]! - 48).toNat)
    dsimp only [colon, Id.run, pure] at hr1
    rcases hr1 with h1 | h1
    · rw [h1] at h
      dsimp only at h
      let d := String.fromUTF8! (v.toUTF8.extract (colon + 1) v.toUTF8.size)
      let hex := (v.toUTF8.size - colon - 1 == 64)
      by_cases hhex : hex = true
      · dsimp only [hex, colon, Id.run, pure] at hhex
        simp only [hhex, ↓reduceIte] at h
        have hr2 := range_early_none_only (α := UInt64 × ByteArray) [colon + 1 : v.toUTF8.size] ()
          (fun i => !((decide (v.toUTF8[i]! ≥ 48) && decide (v.toUTF8[i]! ≤ 57)) ||
                      (decide (v.toUTF8[i]! ≥ 97) && decide (v.toUTF8[i]! ≤ 102)) ||
                      (decide (v.toUTF8[i]! ≥ 65) && decide (v.toUTF8[i]! ≤ 70))))
          (fun _ s => s)
        dsimp only [colon, Id.run, pure] at hr2
        rcases hr2 with h2 | h2
        · rw [h2] at h
          dsimp only at h
          by_cases hsz : ((Hex.decode d).size != 32) = true
          · dsimp only [d, colon, Id.run, pure] at hsz
            simp only [hsz, ↓reduceIte] at h
            cases h
          · dsimp only [d, colon, Id.run, pure] at hsz
            simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
            injection h with hpair
            injection hpair with _ hdg
            rw [← hdg]
            simp only [bne_iff_ne, ne_eq, Classical.not_not] at hsz
            exact hsz
        · rw [h2] at h
          cases h
      · dsimp only [hex, colon, Id.run, pure] at hhex
        simp only [hhex, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hsz : ((Base58.decode d).size != 32) = true
        · dsimp only [d, colon, Id.run, pure] at hsz
          simp only [hsz, ↓reduceIte] at h
          cases h
        · dsimp only [d, colon, Id.run, pure] at hsz
          simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
          injection h with hpair
          injection hpair with _ hdg
          rw [← hdg]
          simp only [bne_iff_ne, ne_eq, Classical.not_not] at hsz
          exact hsz
    · rw [h1] at h
      cases h

theorem startup_tipGuess_small (bd : Sui.Bundle) (nowMs : UInt64) (h : bd.entries.size < 2) :
    Startup.tipGuess bd nowMs = 0 := by
  unfold Startup.tipGuess
  simp [h]

/-- When `nowMs ≤ sa.timestampMs` or `sa.timestampMs ≤ sb.timestampMs`, `Startup.tipGuess` avoids
division by zero and returns `sa.sequenceNumber + 1`. -/
theorem startup_tipGuess_safe_fallback (bd : Sui.Bundle) (nowMs : UInt64)
    (a b : Sui.Certified)
    (hsz : 2 ≤ bd.entries.size)
    (ha : bd.certified (bd.entries.size - 1) = some a)
    (hb : bd.certified (bd.entries.size - 2) = some b)
    (hfb : (Sui.Summary.parse a.bytes a.summary).timestampMs ≤
           (Sui.Summary.parse b.bytes b.summary).timestampMs ∨
           nowMs ≤ (Sui.Summary.parse a.bytes a.summary).timestampMs) :
    Startup.tipGuess bd nowMs = (Sui.Summary.parse a.bytes a.summary).sequenceNumber + 1 := by
  unfold Startup.tipGuess
  have hnotlt : ¬ (bd.entries.size < 2) := Nat.not_lt.mpr hsz
  simp only [hnotlt, ↓reduceIte, ha, hb]
  rcases hfb with h1 | h2
  · simp [h1]
  · simp [h2]

theorem startup_lastEpochLength_small (bd : Sui.Bundle) (h : bd.entries.size < 2) :
    Startup.lastEpochLength bd = 350000 := by
  unfold Startup.lastEpochLength
  simp [h]

theorem startup_lastEpochLength_ge_two (bd : Sui.Bundle) (h : 2 ≤ bd.entries.size) :
    Startup.lastEpochLength bd =
      bd.entrySeq (bd.entries.size - 1) - bd.entrySeq (bd.entries.size - 2) := by
  unfold Startup.lastEpochLength
  have hnotlt : ¬ (bd.entries.size < 2) := Nat.not_lt.mpr h
  simp [hnotlt]

/-- At genesis (or when no end-of-epoch predecessor exists), `Startup.bootJwks` returns an
authenticated empty JWK state immediately with zero checkpoint fetches. -/
theorem startup_bootJwks_genesis (f0 : Src.Fetcher) (plan : Startup.Plan) (start : UInt64)
    (h : plan.epoch = 0 ∨ plan.hasPrev = false ∨ plan.prev.endOfEpoch = false) :
    Startup.bootJwks f0 plan start =
      pure (⟨true, Startup.emptyState, true, "genesis: no JWKs", 0⟩, f0) := by
  unfold Startup.bootJwks
  have hc : (plan.epoch == 0 || !plan.hasPrev || !plan.prev.endOfEpoch) = true := by
    rcases h with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  simp [hc]

/-- When an explicit `--bundle PATH` is supplied, `Startup.bundlePath` returns it directly without
probing the filesystem. -/
theorem startup_bundlePath_explicit (chosen : String) (h : chosen ≠ "") :
    Startup.bundlePath chosen = pure chosen := by
  unfold Startup.bundlePath
  have hne : (chosen != "") = true := bne_iff_ne.mpr h
  simp [hne]

theorem startup_constants_positive :
    Startup.jwkScanLimit = 64 ∧ Startup.patienceMs = 60000 := ⟨rfl, rfl⟩

end StartupProofs

end Proofs.Client.CliStartup
