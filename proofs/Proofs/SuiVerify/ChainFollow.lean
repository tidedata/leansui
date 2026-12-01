import Proofs.Prelude
import Sui.Follow

/-!
# Formal Verification of Chain Following (`Sui.Follow`)

Kernel-checked Lean 4.36.0 proofs covering `Sui.Follow`:
* `verdictCode` / `verdictName` injectivity across all 12 follower verdict codes.
* Exact chain continuity specification (`follow_linkOk_iff`): strict `seq = prev.seq + 1` without
  `UInt64` wraparound, 32-byte `previous = prev.digest`, and epoch transition `epoch = prev.epoch + 1`
  IF AND ONLY IF `prev.endOfEpoch = true` (otherwise `epoch = prev.epoch`).
* Committer state machine (`head_accept_ok_iff`, `head_accept_fail_unchanged`) and the
  **inductive chain continuity theorem** (`head_accept_list_chain`) over arbitrary checkpoint lists.
* Order-preserving commit safety (`commitNextGen_safety`) and anti-stalling DoS resistance
  (`commitNextGen_foreign_noCommittee_not_parked`).
* Epoch transition guard (`committeeOfSummary_some_sound`): new committees are installed ONLY from
  valid `endOfEpoch` summaries whose committee passed `Committee.ofSummary` and BLS key decoding.
* Committee cache invariants (`committees_find_some_epoch`, `committees_add_new_size_le_2`).
* Trusted checkpoint verification (`verifyTrusted_iff`), uncertified signature rejection
  (`uncertifiedSigs_bad_contents_zero`), `dataTag` 56+8 bit-packing roundtrip (`dataTag_roundtrip`),
  `backoffMs` `[100, 5000]` clamping, `TipSearch` adversarial 200-probe termination bound,
  `aliasObjectId` 32-byte Blake2b-256 invariant, and `Sched.limit` stop-bound enforcement.

All proofs use zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`.
-/

namespace Proofs.SuiVerify.ChainFollow

open Sui

-- ============================================================================
-- Shared Helpers
-- ============================================================================

private theorem push16_size (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16
  rw [ByteArray.size_push, ByteArray.size_push]

private theorem push32_size (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32
  rw [push16_size, push16_size]

private theorem push64_size (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64
  rw [push32_size, push32_size]

private theorem blake2b_hash256_size (data : ByteArray) : (Blake2b.hash256 data).size = 32 := by
  unfold Blake2b.hash256 Blake2b.hash Fast.a64
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Blake2b.output
  simp only [Id.run, pure, ByteArray.size_extract, push64_size]
  change min 32 (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) - 0 = 32
  omega

private theorem array_forIn_eq_list_forIn {α β : Type} (a : Array α) (b : β)
    (f : α → β → Id (ForInStep β)) :
    forIn (m := Id) a b f = forIn (m := Id) a.toList b f := by
  cases a
  simp

private theorem verdict_isOk_iff (v : Verdict) : v.isOk = true ↔ v = .ok := by
  cases v <;> simp [Verdict.isOk]

-- ============================================================================
-- Section 1: Verdict Codes & Chain Continuity (`linkOk`, `Head.accept`)
-- ============================================================================

/-- `Follow.verdictCode` maps `.ok` uniquely to `Follow.vOk` (`0`). -/
theorem follow_verdictCode_ok_iff (v : Verdict) :
    Follow.verdictCode v = Follow.vOk ↔ v = .ok := by
  cases v <;> simp [Follow.verdictCode, Follow.vOk, Follow.vDecode, Follow.vBadSignature,
    Follow.vInsufficientStake, Follow.vBadBitmap, Follow.vEpochMismatch,
    Follow.vDigestMismatch, Follow.vChainBreak]

/-- `Follow.verdictName` is strictly injective across all 12 valid follower verdict codes (`0..11`). -/
theorem follow_verdictName_injective (a b : Nat) (ha : a < 12) (hb : b < 12)
    (heq : Follow.verdictName a = Follow.verdictName b) : a = b := by
  have hall : ∀ (x y : Fin 12), Follow.verdictName x.val = Follow.verdictName y.val → x = y := by
    decide
  have hfin := hall ⟨a, ha⟩ ⟨b, hb⟩ heq
  exact congrArg Fin.val hfin

/-- **Exact Follower Chain Continuity (`Follow.linkOk`).**
`Follow.linkOk p c = true` IF AND ONLY IF:
1. `p.sequenceNumber ≠ 0xFFFFFFFFFFFFFFFF` and `c.seq = p.sequenceNumber + 1`,
2. `c.previous.size = 32` and `c.previous = p.digest`,
3. If `p.endOfEpoch = true`: `p.epoch ≠ 0xFFFFFFFFFFFFFFFF` and `c.epoch = p.epoch + 1`,
   else: `c.epoch = p.epoch`. -/
theorem follow_linkOk_iff (p : Prev) (c : Follow.Checked) :
    Follow.linkOk p c = true ↔
      p.sequenceNumber ≠ 0xFFFFFFFFFFFFFFFF ∧
      c.seq = p.sequenceNumber + 1 ∧
      c.previous.size = 32 ∧
      c.previous = p.digest ∧
      (if p.endOfEpoch then p.epoch ≠ 0xFFFFFFFFFFFFFFFF ∧ c.epoch = p.epoch + 1
       else c.epoch = p.epoch) := by
  unfold Follow.linkOk
  cases heoe : p.endOfEpoch <;> simp [Bool.and_eq_true, bne_iff_ne, and_assoc]

/-- **Committer Acceptance Soundness (`Follow.Head.accept`).**
Returning `(vOk, h')` strictly requires `c.ok`, `linkOk h.prev c` (when `h.hasPrev`), and
`c.epoch = h.epoch`, and updates `h'` with the new `prev`, exact next expected `epoch`, and
incremented `accepted`/`txs`. -/
theorem head_accept_ok_iff (h h' : Follow.Head) (c : Follow.Checked) :
    h.accept c = (Follow.vOk, h') ↔
      c.ok = true ∧
      (h.hasPrev = true → Follow.linkOk h.prev c = true) ∧
      c.epoch = h.epoch ∧
      h' = { h with
        hasPrev := true
        prev := ⟨c.digest, c.seq, c.epoch, c.endOfEpoch⟩
        epoch := if c.endOfEpoch then c.epoch + 1 else c.epoch
        accepted := h.accepted + 1
        txs := h.txs + c.txs
        timestampMs := c.timestampMs } := by
  unfold Follow.Head.accept
  by_cases hok : c.ok = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hlink : (h.hasPrev && !Follow.linkOk h.prev c) = true
    · have ⟨hp, hnl⟩ : h.hasPrev = true ∧ Follow.linkOk h.prev c = false := by
        simpa [Bool.and_eq_true] using hlink
      simp only [hlink, ↓reduceIte, Prod.mk.injEq, Follow.vChainBreak, Follow.vOk]
      constructor
      · intro h0; omega
      · rintro ⟨hl, _, _⟩; have := hl hp; rw [hnl] at this; cases this
    · simp only [hlink, Bool.false_eq_true, ↓reduceIte]
      have hlink' : h.hasPrev = true → Follow.linkOk h.prev c = true := by
        intro hp
        cases hl : Follow.linkOk h.prev c
        · exfalso; apply hlink; simp [hp, hl]
        · rfl
      by_cases hep : (c.epoch != h.epoch) = true
      · have hne : c.epoch ≠ h.epoch := by simpa using hep
        simp only [hep, ↓reduceIte, Prod.mk.injEq, Follow.vEpochMismatch, Follow.vOk]
        constructor
        · intro h0; omega
        · rintro ⟨_, he, _⟩; exact absurd he hne
      · have he : c.epoch = h.epoch := by simpa using hep
        simp only [hep, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
        exact ⟨fun h0 => ⟨hlink', he, h0.symm⟩, fun ⟨_, _, h0⟩ => h0.symm⟩
  · have hokf : c.ok = false := by cases hc : c.ok <;> simp_all
    have hvne : c.verdict ≠ Follow.vOk := by
      unfold Follow.Checked.ok at hokf
      simpa using hokf
    simp [hokf, hvne]

/-- Refusal immutability: whenever `Head.accept` returns a non-`vOk` code, `Head` is unchanged. -/
theorem head_accept_fail_unchanged (h h' : Follow.Head) (c : Follow.Checked) (code : Nat)
    (hres : h.accept c = (code, h')) (hne : code ≠ Follow.vOk) :
    h' = h := by
  unfold Follow.Head.accept at hres
  by_cases hok : (!c.ok) = true
  · simp only [hok, ↓reduceIte, Prod.mk.injEq] at hres; exact hres.2.symm
  simp only [hok, Bool.false_eq_true, ↓reduceIte] at hres
  by_cases hlink : (h.hasPrev && !Follow.linkOk h.prev c) = true
  · simp only [hlink, ↓reduceIte, Prod.mk.injEq] at hres; exact hres.2.symm
  simp only [hlink, Bool.false_eq_true, ↓reduceIte] at hres
  by_cases hep : (c.epoch != h.epoch) = true
  · simp only [hep, ↓reduceIte, Prod.mk.injEq] at hres; exact hres.2.symm
  simp only [hep, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hres
  exact absurd hres.1.symm hne

/-- Sequential acceptance of a list of checkpoints through `Follow.Head.accept`. -/
def headAcceptAll (h : Follow.Head) : List Follow.Checked → Option Follow.Head
  | [] => some h
  | c :: cs =>
    let (code, h') := h.accept c
    if code == Follow.vOk then headAcceptAll h' cs else none

/-- **CROWN JEWEL: Inductive Follower Chain Continuity Theorem (`head_accept_list_chain`).**
If `Follow.Head.accept` accepts a sequence of checkpoints `cs` starting from `h`, then:
1. Every checkpoint `x ∈ cs` verified cleanly (`x.ok = true`),
2. Every adjacent pair `(a, b)` in `cs` satisfies strict `Follow.linkOk`:
   `b.seq = a.seq + 1` (no wraparound), `b.previous = a.digest` (32 bytes), and
   `b.epoch = a.epoch + 1` iff `a.endOfEpoch = true` (else `b.epoch = a.epoch`),
3. `hFinal.accepted = h.accepted + cs.length.toUInt64`. -/
theorem head_accept_list_chain (h hFinal : Follow.Head) (cs : List Follow.Checked)
    (hok : headAcceptAll h cs = some hFinal) :
    (∀ x ∈ cs, x.ok = true) ∧
    (∀ i (hi : i + 1 < cs.length),
      let a := cs[i]'(by omega)
      let b := cs[i + 1]'hi
      Follow.linkOk ⟨a.digest, a.seq, a.epoch, a.endOfEpoch⟩ b = true) ∧
    hFinal.accepted = h.accepted + cs.length.toUInt64 := by
  induction cs generalizing h with
  | nil =>
    simp only [headAcceptAll, Option.some.injEq] at hok
    subst hok
    exact ⟨(fun _ hm => by cases hm), (fun _ hi => by simp at hi), by simp⟩
  | cons c rest ih =>
    unfold headAcceptAll at hok
    generalize ha : h.accept c = r at hok
    rcases r with ⟨code, h1⟩
    by_cases hc : (code == Follow.vOk) = true
    · simp only [hc, ↓reduceIte] at hok
      have hcode : code = Follow.vOk := by simpa using hc
      subst hcode
      have ⟨hcOk, _, _, hh1⟩ := (head_accept_ok_iff h h1 c).mp ha
      have ⟨hrestOk, hrestAdj, hrestAcc⟩ := ih h1 hok
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact hcOk
        | tail _ hm => exact hrestOk x hm
      · intro i hi
        cases i with
        | zero =>
          cases rest with
          | nil => simp at hi
          | cons c2 rest2 =>
            unfold headAcceptAll at hok
            generalize ha2 : h1.accept c2 = r2 at hok
            rcases r2 with ⟨code2, h2⟩
            by_cases hc2 : (code2 == Follow.vOk) = true
            · have hcode2 : code2 = Follow.vOk := by simpa using hc2
              subst hcode2
              have ⟨_, hlink2, _, _⟩ := (head_accept_ok_iff h1 h2 c2).mp ha2
              rw [hh1] at hlink2
              exact hlink2 rfl
            · simp [hc2] at hok
        | succ k =>
          exact hrestAdj k (by simp at hi; omega)
      · rw [hrestAcc, hh1]
        dsimp only
        have hlen : (c :: rest).length.toUInt64 = 1 + rest.length.toUInt64 := by
          simp only [List.length_cons, Nat.toUInt64, UInt64.ofNat_add]
          exact UInt64.add_comm _ _
        rw [hlen, UInt64.add_assoc]
    · simp [hc] at hok

-- ============================================================================
-- Section 2: Commit Pipeline, Committees & Anti-Stalling Safety
-- ============================================================================

/-- **`Follow.commitNextGen` Safety Theorem.**
1. Returning `commitAccepted` strictly requires `s.ready = some c`, `h.accept c = (vOk, step.head)`,
   and advances `sched.base` by 1.
2. Any non-`commitAccepted` step leaves `head` completely untouched.
3. Returning `commitFatal` strictly implies `refusals ≥ maxRefusals` (`8`). -/
theorem commitNextGen_safety (s : Follow.Sched) (h : Follow.Head) (nowMs : Nat) (gen : UInt64) :
    let st := Follow.commitNextGen s h nowMs gen
    (st.kind = Follow.commitAccepted →
      s.ready = some st.checked ∧ h.accept st.checked = (Follow.vOk, st.head) ∧ st.sched = s.advance) ∧
    (st.kind ≠ Follow.commitAccepted → st.head = h) ∧
    (st.kind = Follow.commitFatal → st.refusals ≥ Follow.maxRefusals) := by
  unfold Follow.commitNextGen
  cases hr : s.ready with
  | none =>
    simp [Follow.commitNothing, Follow.commitAccepted, Follow.commitFatal]
  | some c =>
    dsimp only
    by_cases hpark : (c.verdict == Follow.vNoCommittee && c.epoch == h.epoch) = true
    · simp [hpark, Follow.commitNothing, Follow.commitAccepted, Follow.commitFatal]
    simp only [hpark, Bool.false_eq_true, ↓reduceIte]
    by_cases hrev : (gen != 0 && c.jwkGen != gen &&
        (c.verdict == Follow.vUserSig || c.jwkChanged || decide (c.aliasMissing > 0))) = true
    · simp [hrev, Follow.commitReverify, Follow.commitAccepted, Follow.commitFatal]
    simp only [hrev, Bool.false_eq_true, ↓reduceIte]
    generalize ha : h.accept c = ar
    rcases ar with ⟨code, h2⟩
    by_cases hc : (code == Follow.vOk) = true
    · have hcode : code = Follow.vOk := by simpa using hc
      subst hcode
      simp [Follow.commitAccepted, Follow.commitFatal, ha]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      generalize href : s.refetch nowMs = rf
      rcases rf with ⟨fails, s2⟩
      by_cases hfat : fails ≥ Follow.maxRefusals
      · simp [hfat, Follow.commitFatal, Follow.commitAccepted]
      · simp [hfat, Follow.commitRefused, Follow.commitFatal, Follow.commitAccepted]

/-- Anti-stalling: a `vNoCommittee` checkpoint claiming a foreign epoch (`c.epoch ≠ h.epoch`) is
never parked as `commitNothing`. -/
theorem commitNextGen_foreign_noCommittee_not_parked (s : Follow.Sched) (h : Follow.Head)
    (nowMs : Nat) (gen : UInt64) (c : Follow.Checked)
    (hr : s.ready = some c) (hne : c.epoch ≠ h.epoch) :
    (Follow.commitNextGen s h nowMs gen).kind ≠ Follow.commitNothing := by
  unfold Follow.commitNextGen
  rw [hr]
  have hpark : (c.verdict == Follow.vNoCommittee && c.epoch == h.epoch) = false := by simp [hne]
  simp only [hpark, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [Follow.commitReverify, Follow.commitNothing]
  · split
    · simp [Follow.commitAccepted, Follow.commitNothing]
    · split <;> simp [Follow.commitFatal, Follow.commitRefused, Follow.commitNothing]

/-- `Follow.committeeOfSummary` only installs a committee from a valid `endOfEpoch` summary whose
next committee passed `Committee.ofSummary` AND BLS G2 key decoding (`prepare`). -/
theorem committeeOfSummary_some_sound (summary : ByteArray) (pc : PreparedCommittee)
    (h : Follow.committeeOfSummary summary = some pc) :
    let s := Summary.parse summary ⟨0, summary.size⟩
    let nc := Committee.ofSummary summary s
    s.ok = true ∧ s.endOfEpoch = true ∧ nc.err = 0 ∧ Sui.prepare nc.committee = some pc := by
  unfold Follow.committeeOfSummary at h
  dsimp only at h ⊢
  by_cases h1 : (!(Summary.parse summary ⟨0, summary.size⟩).ok ||
      !(Summary.parse summary ⟨0, summary.size⟩).endOfEpoch) = true
  · simp [h1] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  have h1' : (Summary.parse summary ⟨0, summary.size⟩).ok = true ∧
      (Summary.parse summary ⟨0, summary.size⟩).endOfEpoch = true := by
    have hp := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h1)
    exact ⟨by simpa using hp.1, by simpa using hp.2⟩
  by_cases h2 : ((Committee.ofSummary summary (Summary.parse summary ⟨0, summary.size⟩)).err != 0) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨h1'.1, h1'.2, by simpa using h2, h⟩

/-- `Follow.Committees.find` returns only a committee matching the requested epoch. -/
theorem committees_find_some_epoch (cs : Follow.Committees) (epoch : UInt64) (p : PreparedCommittee)
    (h : cs.find epoch = some p) :
    p.committee.epoch = epoch := by
  have hloop : ∀ (l : List PreparedCommittee) (out : Option PreparedCommittee),
      (forIn (m := Id) l ((none : Option (Option PreparedCommittee)), ()) (fun q _ =>
        if (q.committee.epoch == epoch) = true then ForInStep.done (some (some q), ())
        else ForInStep.yield (none, ()))).1 = some out →
      out = some p → p.committee.epoch = epoch := by
    intro l
    induction l with
    | nil => intro out h1 _; simp [pure] at h1
    | cons q qs ih =>
      intro out h1 hout
      simp only [List.forIn_cons, pure, Bind.bind] at h1
      by_cases he : (q.committee.epoch == epoch) = true
      · simp only [he, ↓reduceIte, Option.some.injEq] at h1
        rw [← h1, Option.some.injEq] at hout
        subst hout; simpa using he
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h1
        exact ih out h1 hout
  unfold Follow.Committees.find at h
  simp only [Id.run, pure, Bind.bind, array_forIn_eq_list_forIn] at h
  generalize hr :
    (forIn (m := Id) cs.list.toList ((none : Option (Option PreparedCommittee)), ()) _ :
      Option (Option PreparedCommittee) × Unit) = r at h
  cases hr1 : r.1 with
  | some out =>
    rw [hr1] at h
    exact hloop cs.list.toList out ((congrArg Prod.fst hr).trans hr1) h
  | none =>
    rw [hr1] at h
    cases h

/-- `Follow.Committees.add` bounds the committee cache size to at most 2 when inserting a new epoch. -/
theorem committees_add_new_size_le_2 (cs : Follow.Committees) (p : PreparedCommittee)
    (hnew : cs.find p.committee.epoch = none) :
    (cs.add p).list.size ≤ 2 := by
  unfold Follow.Committees.add
  simp only [Id.run, pure, Bind.bind, hnew, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  by_cases hpos : cs.list.size > 0 <;> simp [hpos]

-- ============================================================================
-- Section 3: Trusted Checkpoints, Signature Binding, Wire Tags & Scheduler
-- ============================================================================

/-- `Follow.verifyTrusted` exact iff characterization. -/
theorem verifyTrusted_iff (o : Follow.Opened) (digest : ByteArray) :
    Follow.verifyTrusted o digest = true ↔
      Sui.summaryDigest o.blob o.idx.summary = digest ∧
      Sui.digestAt o.blob o.summary.contentDigest (Sui.contentsDigest o.blob o.idx.contents) = true ∧
      Sui.verifyTransactions o.blob o.idx = .ok ∧
      Sui.verifyOutputObjects o.blob o.idx = .ok := by
  unfold Follow.verifyTrusted
  simp only [Bool.and_eq_true, beq_iff_eq, verdict_isOk_iff, and_assoc]

/-- `Follow.uncertifiedSigs` immediately flags transaction `0` whenever `contentSignatures` fails. -/
theorem uncertifiedSigs_bad_contents_zero (b : ByteArray) (ix : Index)
    (hbad : (Sui.contentSignatures b ix.contents).ok = false) :
    Follow.uncertifiedSigs b ix = 0 := by
  unfold Follow.uncertifiedSigs
  simp [Id.run, pure, hbad]

/-- When `u.check = false`, `Follow.userSignatures` performs no signature checks and preserves state. -/
theorem userSignatures_check_false (u : Follow.UserCtx) (b : ByteArray) (ix : Index) (epoch : UInt64)
    (hoff : u.check = false) :
    let r := Follow.userSignatures u b ix epoch
    r.checked = 0 ∧ r.bad = 0 ∧ r.changed = false ∧ r.state = u.state ∧ r.has = u.hasJwks := by
  unfold Follow.userSignatures
  simp [Id.run, pure, hoff]

/-- `Follow.dataTag` losslessly packs a 56-bit sequence number and 8-bit flags into a `UInt64`. -/
theorem dataTag_roundtrip (seq flags : UInt64)
    (hseq : seq.toNat < 2 ^ 56) (hflags : flags.toNat < 2 ^ 8) :
    Follow.tagSeq (Follow.dataTag seq flags) = seq ∧
    Follow.tagFlags (Follow.dataTag seq flags) = flags := by
  unfold Follow.tagSeq Follow.tagFlags Follow.dataTag
  have hmask56 : ∀ i : Fin 64,
      (0xFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD i.val = decide (i.val < 56) := by
    decide
  have h56bv : ((56 : UInt64).toBitVec % 64).toNat = 56 := rfl
  have hshl56 : ∀ (x : UInt64) (i : Nat), i < 64 →
      (x <<< (56 : UInt64)).toBitVec.getLsbD i = (decide (56 ≤ i) && x.toBitVec.getLsbD (i - 56)) := by
    intro x i hi
    rw [UInt64.toBitVec_shiftLeft]
    change (x.toBitVec <<< ((56 : UInt64).toBitVec % 64).toNat).getLsbD i = _
    rw [h56bv, BitVec.getLsbD_shiftLeft]
    by_cases h56 : 56 ≤ i
    · have hnot : ¬ i < 56 := by omega
      simp [hi, h56, hnot]
    · have hlt : i < 56 := by omega
      simp [hi, h56, hlt]
  have hshr56 : ∀ (x : UInt64) (i : Nat), i < 64 →
      (x >>> (56 : UInt64)).toBitVec.getLsbD i = x.toBitVec.getLsbD (56 + i) := by
    intro x i hi
    rw [UInt64.toBitVec_shiftRight]
    change (x.toBitVec >>> ((56 : UInt64).toBitVec % 64).toNat).getLsbD i = _
    rw [h56bv, BitVec.getLsbD_ushiftRight]
  have hhiZero : ∀ (x : UInt64) (k i : Nat), x.toNat < 2 ^ k → k ≤ i → x.toBitVec.getLsbD i = false := by
    intro x k i hx hki
    have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hki)
    change Nat.testBit x.toNat i = false
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  constructor
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_or, BitVec.getLsbD_or,
      hshl56 flags i hi, UInt64.toBitVec_and, BitVec.getLsbD_and, hmask56 ⟨i, hi⟩]
    by_cases h56 : i < 56
    · have hnotge : ¬ 56 ≤ i := by omega
      simp [h56, hnotge]
    · simp only [h56, decide_false, Bool.and_false]
      exact (hhiZero seq 56 i hseq (by omega)).symm
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hshr56 _ i hi]
    by_cases h8 : i < 8
    · have hlt64 : 56 + i < 64 := by omega
      rw [UInt64.toBitVec_or, BitVec.getLsbD_or, hshl56 flags (56 + i) hlt64,
        UInt64.toBitVec_and, BitVec.getLsbD_and, hmask56 ⟨56 + i, hlt64⟩]
      have hnot56 : ¬ (56 + i < 56) := by omega
      have hge56 : 56 ≤ 56 + i := by omega
      have hsub : 56 + i - 56 = i := by omega
      simp [hnot56, hge56, hsub]
    · have hge64 : 64 ≤ 56 + i := by omega
      have hleft : ((flags <<< 56 ||| seq &&& 0xFFFFFFFFFFFFFF) : UInt64).toBitVec.getLsbD (56 + i) = false :=
        hhiZero _ 64 (56 + i) ((flags <<< 56 ||| seq &&& 0xFFFFFFFFFFFFFF) : UInt64).toBitVec.isLt hge64
      rw [hleft]
      exact (hhiZero flags 8 i hflags (by omega)).symm

/-- `Follow.backoffMs` is always clamped within `[100, 5000]` milliseconds. -/
theorem backoffMs_bounds (fails : Nat) :
    100 ≤ Follow.backoffMs fails ∧ Follow.backoffMs fails ≤ 5000 := by
  unfold Follow.backoffMs
  by_cases h : fails ≥ 6
  · simp [h]
  · simp only [h, ↓reduceIte]
    match fails with
    | 0 | 1 | 2 | 3 | 4 | 5 => decide
    | n + 6 => omega

/-- `Follow.TipSearch.feed` is idempotent on terminal states (`phase ≥ 4`). -/
theorem tipSearch_feed_done_stays_done (t : Follow.TipSearch) (hit : Bool)
    (hdone : t.done = true) :
    (t.feed hit).done = true ∧ (t.feed hit).phase = t.phase := by
  unfold Follow.TipSearch.done at hdone ⊢
  have hge : t.phase ≥ 4 := by simpa using hdone
  unfold Follow.TipSearch.feed
  simp [hge]

/-- **Adversarial Termination Bound (`Follow.TipSearch.feed`).**
After 200 probes, any non-terminal `TipSearch` immediately terminates with `phase = 5` (`failed`),
preventing infinite polling loops under a Byzantine archive server. -/
theorem tipSearch_feed_probe_cap (t : Follow.TipSearch) (hit : Bool)
    (hnotDone : t.done = false) (hprobes : t.probes ≥ 200) :
    (t.feed hit).done = true ∧ (t.feed hit).found = false ∧ (t.feed hit).phase = 5 := by
  unfold Follow.TipSearch.done at hnotDone ⊢
  have hlt : ¬ t.phase ≥ 4 := by simpa using hnotDone
  unfold Follow.TipSearch.feed Follow.TipSearch.found
  have hgt : t.probes + 1 > 200 := by omega
  simp [hlt, hgt]

/-- `Follow.aliasObjectId` always produces a 32-byte Sui ObjectID (Blake2b-256 digest). -/
theorem aliasObjectId_size (addr : ByteArray) :
    (Follow.aliasObjectId addr).size = 32 := by
  unfold Follow.aliasObjectId
  simp only [Id.run, pure, Bind.bind]
  exact blake2b_hash256_size _

/-- `Follow.Sched.limit` NEVER exceeds `s.stop` when `s.stop ≠ 0`. -/
theorem sched_limit_le_stop (s : Follow.Sched) (hstop : s.stop ≠ 0) :
    s.limit ≤ s.stop := by
  unfold Follow.Sched.limit
  simp only [Id.run, pure]
  have hne : (s.stop != 0) = true := bne_iff_ne.mpr hstop
  simp only [hne, Bool.true_and]
  split
  · by_cases hlt : s.stop < s.tip + 1 + s.ahead.toUInt64
    · simp [hlt]
    · simp only [hlt]
      change (s.tip + 1 + s.ahead.toUInt64).toNat ≤ s.stop.toNat
      have : ¬ s.stop.toNat < (s.tip + 1 + s.ahead.toUInt64).toNat := hlt
      omega
  · split
    · by_cases hlt : s.stop < s.base + s.ahead.toUInt64
      · simp [hlt]
      · simp only [hlt]
        change (s.base + s.ahead.toUInt64).toNat ≤ s.stop.toNat
        have : ¬ s.stop.toNat < (s.base + s.ahead.toUInt64).toNat := hlt
        omega
    · by_cases hlt : s.stop < s.base + s.window.toUInt64
      · simp [hlt]
      · simp only [hlt]
        change (s.base + s.window.toUInt64).toNat ≤ s.stop.toNat
        have : ¬ s.stop.toNat < (s.base + s.window.toUInt64).toNat := hlt
        omega

end Proofs.SuiVerify.ChainFollow
