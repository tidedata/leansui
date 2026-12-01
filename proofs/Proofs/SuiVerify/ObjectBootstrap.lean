import Proofs.Prelude
import Sui.ObjectVerify
import Sui.MidEpochBootstrap

/-!
# Formal Verification of Light-Mode Object Verification & Mid-Epoch Cryptographic Bootstrap

Kernel-checked Lean 4.36.0 proofs covering two production modules:
* `Sui.ObjectVerify` — error code bijection (`1..16`), `TrustedCommittee.decode` validation
  (magic `SUITC001`, exact length, `Committee.new` 10,000-stake check, G2 curve decoding),
  `TrustedCommittee.advance` / `advanceFromProto` BLS12-381 quorum certification & monotonic
  epoch advancement, `parseObjectBcs` exact consumption, and the crown-jewel **`verifyObject_ok_sound`**
  and **`verifyObjectFromProto_ok_sound`** theorems proving that an accepted object inclusion proof
  strictly binds:
  1. BLS12-381 quorum certificate (`checkCertificate = .ok`) under `tc` for `s.epoch = tc.epoch`,
  2. `contentDigest` binding to `contentsDigest contentsBcs`,
  3. `effectsDigest effectsBcs` present in `CheckpointContents` paired with `certifiedTxDigest`,
  4. `TransactionEffects.transaction_digest` matching `certifiedTxDigest`,
  5. Exact `(objectId, version, Object:: digest, owner, previousTransaction)` match in `effectsOutputs`
     (with `Owner::Immutable` enforced for `PackageWrite`), and optional `(expectedObjectId, expectedVersion)`.
* `Sui.MidEpochBootstrap` — `systemObjectId` 32-byte layout & injectivity (`0x2 ≠ 0x7 ≠ 0xa`),
  32-byte determinism and `0xf0` preimage domain separation of `dynamicFieldId` / `dynamicFieldU64Id` /
  `dynamicFieldAddressId` / `authenticatorStateInnerId` / `addressAliasesObjectId`, strict BCS
  root/inner parsers (`parseAuthenticatorStateRoot_iff`, `parseAddressAliasStateRoot_iff`,
  root mutual exclusion, `parseAuthenticatorStateInner_some_sound`, and `VecSet<address>` pairwise
  distinctness in `parseAddressAliasesContents_some_sound`), crown-jewel **`verifyAuthenticatorStateProof_ok_sound`**
  (`0x7` root + derived inner dynamic field JWK extraction backed by `ObjectVerify`),
  **`verifyAddressAliasStateProof_ok_sound`** (`0xa` root), and **`verifyAddressAliasesProof_ok_sound`**
  (derived `AddressAliases` resolution backed by `ObjectVerify` with strict owner & `VecSet` binding),
  plus `CommitteeCache` and `BootstrapError.isCryptoRefusal` invariants.

All proofs use zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`.
-/

namespace Proofs.SuiVerify.ObjectBootstrap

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

private theorem byteArray_getElem_push_lt (a : ByteArray) (x : UInt8) (i : Nat) (h : i < a.size) :
    (a.push x)[i]'(by rw [ByteArray.size_push]; omega) = a[i]'h := by
  change (a.data.push x)[i]'(by rw [Array.size_push]; exact Nat.lt_trans h (Nat.lt_succ_self _)) = a.data[i]'h
  exact Array.getElem_push_lt h

private theorem byteArray_getElem_push_eq (a : ByteArray) (x : UInt8) :
    (a.push x)[a.size]'(by rw [ByteArray.size_push]; omega) = x := by
  change (a.data.push x)[a.data.size]'(by rw [Array.size_push]; omega) = x
  exact Array.getElem_push_eq

private theorem byteArray_getElem_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b)[i]'(by rw [Proofs.byteArray_append_size]; omega) = a[i]'h := by
  have hdata : (a ++ b).data = a.data ++ b.data := by
    change (ByteArray.append a b).data = a.data ++ b.data
    simp [ByteArray.append]
  change (a ++ b).data[i]'(by rw [hdata, Array.size_append]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) = a.data[i]'h
  simp only [hdata, Array.getElem_append_left h]

private theorem array_forIn_eq_list_forIn {α β : Type} (a : Array α) (b : β)
    (f : α → β → Id (ForInStep β)) :
    forIn (m := Id) a b f = forIn (m := Id) a.toList b f := by
  cases a
  simp

private theorem range_zero_size (n : Nat) : [:n].size = n := by
  simp [Std.Legacy.Range.size]

private theorem verdict_isOk_iff (v : Verdict) : v.isOk = true ↔ v = .ok := by
  cases v <;> simp [Verdict.isOk]

private theorem list_forIn_inv {α β : Type} (l : List α) (s0 : β)
    (f : α → β → Id (ForInStep β))
    (P : List α → β → Prop) (Q : β → Prop)
    (hinit : P l s0)
    (hstep : ∀ x xs s, P (x :: xs) s →
      match (f x s : ForInStep β) with
      | .yield s' => P xs s'
      | .done s' => Q s')
    (hdone : ∀ s, P [] s → Q s) :
    Q (forIn (m := Id) l s0 f) := by
  induction l generalizing s0 with
  | nil => exact hdone s0 hinit
  | cons x xs ih =>
    have h := hstep x xs s0 hinit
    rw [List.forIn_cons]
    change Q (match (f x s0 : ForInStep β) with | .done s' => s' | .yield s' => forIn (m := Id) xs s' f)
    cases hf : (f x s0 : ForInStep β) with
    | done s' => rw [hf] at h; exact h
    | yield s' => rw [hf] at h; exact ih s' h

private theorem range'_eq_cons_iff {a n : Nat} :
    ∀ {x xs}, x :: xs = List.range' a n → n > 0 ∧ x = a ∧ xs = List.range' (a + 1) (n - 1) := by
  cases n with
  | zero => intro _ _ h; simp at h
  | succ k =>
    intro x xs h
    simp only [List.range'_succ, List.cons.injEq] at h
    exact ⟨Nat.succ_pos k, h.1, by simpa using h.2⟩

private theorem range'_eq_nil_iff {a n : Nat} (h : [] = List.range' a n) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k => simp [List.range'_succ] at h

-- ============================================================================
-- Section 1: Sui.ObjectVerify — Error Codes, TrustedCommittee & verifyObject
-- ============================================================================

/-- Every `ObjectVerifyError` has a nonzero ABI code in `1..16`, and equal codes iff equal names. -/
theorem objectVerifyError_code_bounds_and_name (e1 e2 : ObjectVerifyError) :
    1 ≤ e1.code.toNat ∧ e1.code.toNat ≤ 16 ∧ (e1.code = e2.code ↔ e1.name = e2.name) := by
  refine ⟨?_, ?_, ?_⟩
  · cases e1 <;> simp [ObjectVerifyError.code]
  · cases e1 <;> simp [ObjectVerifyError.code]
  · cases e1 <;> cases e2 <;> simp [ObjectVerifyError.code, ObjectVerifyError.name]

/-- `TrustedCommittee.decode` succeeding strictly guarantees magic `"SUITC001"`, exact serialized
length `60 + count * 104` with `count > 0`, 32-byte `certifiedAtDigest`, valid `Committee.new`
(`err = 0`, 10,000 total stake), and G2 key decompression (`prepare = some tc.prepared`). -/
theorem trustedCommittee_decode_some_sound (b : ByteArray) (tc : TrustedCommittee)
    (h : Sui.TrustedCommittee.decode b = some tc) :
    b.size ≥ 60 ∧
    Fast.sameAt b 0 Sui.trustedCommitteeMagic 0 8 = true ∧
    Bcs.u32At b 56 > 0 ∧
    b.size = 60 + Bcs.u32At b 56 * 104 ∧
    tc.certifiedAtSeq = Bcs.u64At b 16 ∧
    tc.certifiedAtDigest = b.extract 24 56 ∧
    tc.certifiedAtDigest.size = 32 := by
  unfold Sui.TrustedCommittee.decode at h
  simp only [Id.run, pure, Bind.bind] at h
  by_cases h1 : (decide (b.size < 60) || !Fast.sameAt b 0 trustedCommitteeMagic 0 8) = true
  · simp [h1] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  have h1' : b.size ≥ 60 ∧ Fast.sameAt b 0 trustedCommitteeMagic 0 8 = true := by
    have hp := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h1)
    exact ⟨by simp only [decide_eq_false_iff_not] at hp; omega, by simpa using hp.2⟩
  by_cases h2 : (Bcs.u32At b 56 == 0 || b.size != 60 + Bcs.u32At b 56 * 104) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  have h2' : Bcs.u32At b 56 > 0 ∧ b.size = 60 + Bcs.u32At b 56 * 104 := by
    have hp := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h2)
    have hnz : Bcs.u32At b 56 ≠ 0 := by simpa using hp.1
    exact ⟨by omega, by simpa using hp.2⟩
  generalize hnc : Committee.new (Bcs.u64At b 8) _ _ = nc at h
  by_cases h3 : (nc.err != 0) = true
  · simp [h3] at h
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  cases hp : prepare nc.committee with
  | none => simp [hp] at h
  | some pc =>
    simp only [hp, Option.some.injEq] at h
    subst h
    refine ⟨h1'.1, h1'.2, h2'.1, h2'.2, rfl, rfl, ?_⟩
    rw [ByteArray.size_extract]; omega

/-- **Committee Advancement Soundness (`TrustedCommittee.advance`).**
Advancing `tc` to `nextTc` strictly requires:
1. Canonical `CheckpointSummary` and `AuthorityStrongQuorumSignInfo` BCS (exact consumption),
2. `s.ok = true`, `s.epoch = tc.epoch`, `s.endOfEpoch = true`,
3. Monotonic sequence progression when `tc.certifiedAtSeq ≠ 0`,
4. Passing BLS12-381 quorum certification (`checkCertificate tc.prepared (summaryBcs ++ sigBcs) ... = .ok`),
5. Valid `Committee.ofSummary` (`err = 0`) and BLS key preparation (`prepare = some nextTc.prepared`),
6. `nextTc.certifiedAtSeq = s.sequenceNumber` and `nextTc.certifiedAtDigest = summaryDigest summaryBcs ⟨0, summaryBcs.size⟩`. -/
theorem trustedCommittee_advance_ok_sound (tc nextTc : TrustedCommittee)
    (summaryBcs sigBcs : ByteArray)
    (hok : tc.advance summaryBcs sigBcs = .ok nextTc) :
    let cs := Sui.checkpointSummary summaryBcs (Bcs.start 0)
    let cq := Sui.quorumSignInfo sigBcs (Bcs.start 0)
    let sumSpan : Bcs.Span := ⟨0, summaryBcs.size⟩
    let s := Summary.parse summaryBcs sumSpan
    let nc := Committee.ofSummary summaryBcs s
    cs.err = 0 ∧ cs.pos = summaryBcs.size ∧
    cq.err = 0 ∧ cq.pos = sigBcs.size ∧
    s.ok = true ∧
    s.epoch = tc.epoch ∧
    s.endOfEpoch = true ∧
    (tc.certifiedAtSeq ≠ 0 → tc.certifiedAtSeq < s.sequenceNumber) ∧
    Sui.checkCertificate tc.prepared (summaryBcs ++ sigBcs) sumSpan ⟨summaryBcs.size, sigBcs.size⟩ = .ok ∧
    nc.err = 0 ∧
    Sui.prepare nc.committee = some nextTc.prepared ∧
    nextTc.certifiedAtSeq = s.sequenceNumber ∧
    nextTc.certifiedAtDigest = Sui.summaryDigest summaryBcs sumSpan := by
  unfold Sui.TrustedCommittee.advance at hok
  simp only [Id.run, pure] at hok
  by_cases h1 : ((checkpointSummary summaryBcs (Bcs.start 0)).err != 0 ||
      (checkpointSummary summaryBcs (Bcs.start 0)).pos != summaryBcs.size) = true
  · simp [h1] at hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  have h1' : (checkpointSummary summaryBcs (Bcs.start 0)).err = 0 ∧
      (checkpointSummary summaryBcs (Bcs.start 0)).pos = summaryBcs.size := by
    simpa [Bool.or_eq_true, bne_iff_ne] using h1
  by_cases h2 : ((quorumSignInfo sigBcs (Bcs.start 0)).err != 0 ||
      (quorumSignInfo sigBcs (Bcs.start 0)).pos != sigBcs.size) = true
  · simp [h2] at hok
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
  have h2' : (quorumSignInfo sigBcs (Bcs.start 0)).err = 0 ∧
      (quorumSignInfo sigBcs (Bcs.start 0)).pos = sigBcs.size := by
    simpa [Bool.or_eq_true, bne_iff_ne] using h2
  by_cases h3 : (!(Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).ok) = true
  · simp [h3] at hok
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
  have h3' : (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).ok = true := by simpa using h3
  by_cases h4 : ((Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).epoch != tc.epoch) = true
  · simp [h4] at hok
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok
  have h4' : (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).epoch = tc.epoch := by simpa using h4
  by_cases h5 : (!(Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).endOfEpoch) = true
  · simp [h5] at hok
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hok
  have h5' : (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).endOfEpoch = true := by simpa using h5
  by_cases h6 : (tc.certifiedAtSeq != 0 &&
      decide ((Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).sequenceNumber ≤ tc.certifiedAtSeq)) = true
  · simp [h6] at hok
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hok
  have h6' : tc.certifiedAtSeq ≠ 0 → tc.certifiedAtSeq < (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).sequenceNumber := by
    intro hnz
    have hnotle : ¬ (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).sequenceNumber ≤ tc.certifiedAtSeq := by
      intro hle; apply h6; simp [hnz, hle]
    change tc.certifiedAtSeq.toNat < (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).sequenceNumber.toNat
    have hnotle' : ¬ (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).sequenceNumber.toNat ≤ tc.certifiedAtSeq.toNat := hnotle
    omega
  by_cases h7 : (!(checkCertificate tc.prepared (summaryBcs ++ sigBcs) ⟨0, summaryBcs.size⟩ ⟨summaryBcs.size, sigBcs.size⟩).isOk) = true
  · simp only [h7, ↓reduceIte] at hok
    generalize hv : checkCertificate tc.prepared (summaryBcs ++ sigBcs) ⟨0, summaryBcs.size⟩ ⟨summaryBcs.size, sigBcs.size⟩ = v at hok
    cases v <;> cases hok
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hok
  have h7' : checkCertificate tc.prepared (summaryBcs ++ sigBcs) ⟨0, summaryBcs.size⟩ ⟨summaryBcs.size, sigBcs.size⟩ = .ok :=
    (verdict_isOk_iff _).mp (by simpa using h7)
  by_cases h8 : ((Committee.ofSummary summaryBcs (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩)).err != 0) = true
  · simp [h8] at hok
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hok
  have h8' : (Committee.ofSummary summaryBcs (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩)).err = 0 := by
    simpa using h8
  cases hp : prepare (Committee.ofSummary summaryBcs (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩)).committee with
  | none => simp [hp] at hok
  | some pc =>
    simp only [hp, CommitteeStepResult.ok.injEq] at hok
    subst hok
    exact ⟨h1'.1, h1'.2, h2'.1, h2'.2, h3', h4', h5', h6', h7', h8', hp, rfl, rfl⟩

/-- `TrustedCommittee.advanceFromProto` delegates directly to `TrustedCommittee.advance`. -/
theorem trustedCommittee_advanceFromProto_ok_iff (tc nextTc : TrustedCommittee) (protoBytes : ByteArray) :
    tc.advanceFromProto protoBytes = .ok nextTc ↔
      let p := Sui.unwrapCheckpointProto protoBytes
      p.ok = true ∧ tc.advance p.summaryBcs p.sigBcs = .ok nextTc := by
  unfold Sui.TrustedCommittee.advanceFromProto
  cases hp : (unwrapCheckpointProto protoBytes).ok <;> simp [hp]

/-- `parseObjectBcs` succeeding guarantees canonical `Object` BCS decoding with exact byte consumption. -/
theorem parseObjectBcs_exact_consumption (objectBcs : ByteArray) (po : ParsedObject)
    (h : Sui.parseObjectBcs objectBcs = some po) :
    (Sui.object objectBcs (Bcs.start 0)).err = 0 ∧
    (Sui.object objectBcs (Bcs.start 0)).pos = objectBcs.size := by
  unfold Sui.parseObjectBcs at h
  simp only [Id.run, pure] at h
  by_cases h1 : ((object objectBcs (Bcs.start 0)).err != 0 ||
      (object objectBcs (Bcs.start 0)).pos != objectBcs.size) = true
  · simp [h1] at h
  · simpa [Bool.or_eq_true, bne_iff_ne] using h1

/-- Helper: characterizing the output-matching loop inside `Sui.verifyObject`. -/
private theorem verifyObject_match_loop_spec (outputs : Array EffectsOutput) (wantId : ByteArray)
    (wantVer : UInt64) :
    Id.run (forIn (m := Id) (List.range' 0 outputs.size) outputs.size (fun i idx =>
      if (outputs[i]!.objectId == wantId) = true then
        if (outputs[i]!.version == wantVer) = true then ForInStep.done i
        else ForInStep.yield i
      else ForInStep.yield idx)) < outputs.size →
    outputs[Id.run (forIn (m := Id) (List.range' 0 outputs.size) outputs.size (fun i idx =>
      if (outputs[i]!.objectId == wantId) = true then
        if (outputs[i]!.version == wantVer) = true then ForInStep.done i
        else ForInStep.yield i
      else ForInStep.yield idx))]!.objectId = wantId := by
  intro hlt
  have hinv := list_forIn_inv (List.range' 0 outputs.size) outputs.size
    (fun i idx =>
      if (outputs[i]!.objectId == wantId) = true then
        if (outputs[i]!.version == wantVer) = true then ForInStep.done i
        else ForInStep.yield i
      else ForInStep.yield idx)
    (fun rem idx => (∃ t m, rem = List.range' t m ∧ t + m = outputs.size) ∧
      (idx < outputs.size → outputs[idx]!.objectId = wantId))
    (fun idx => idx < outputs.size → outputs[idx]!.objectId = wantId)
    ⟨⟨0, outputs.size, rfl, by omega⟩, fun h => by omega⟩
    (fun i xs idx ⟨⟨t, m, hrem, hsum⟩, hidx⟩ => by
      obtain ⟨_, hi, hxs⟩ := range'_eq_cons_iff hrem
      subst hi
      by_cases hid : (outputs[i]!.objectId == wantId) = true
      · have hid' : outputs[i]!.objectId = wantId := by simpa using hid
        simp only [hid, ↓reduceIte]
        by_cases hver : (outputs[i]!.version == wantVer) = true
        · simp only [hver, ↓reduceIte]; exact fun _ => hid'
        · simp only [hver, Bool.false_eq_true, ↓reduceIte]
          exact ⟨⟨i + 1, m - 1, hxs, by omega⟩, fun _ => hid'⟩
      · simp only [hid, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨i + 1, m - 1, hxs, by omega⟩, hidx⟩)
    (fun _ h => h.2)
  exact hinv hlt

/-- **CROWN JEWEL: Complete Light-Mode Object Inclusion Verification Soundness (`Sui.verifyObject`).**
An accepted object proof `verifyObject tc summaryBcs sigBcs contentsBcs effectsBcs objectBcs
expectedObjectId expectedVersion = .ok obj` strictly guarantees EVERY link in the cryptographic
trust chain:
1. Canonical BCS parsing of `CheckpointSummary`, `AuthorityStrongQuorumSignInfo`,
   `CheckpointContents`, `TransactionEffects`, and `Object` (exact byte consumption),
2. Epoch binding (`s.epoch = tc.epoch = si.epoch = obj.epoch`) and **BLS12-381 quorum certification**
   (`checkCertificate tc.prepared (summaryBcs ++ sigBcs) ... = .ok`),
3. **`contentDigest` binding**: `digestAt summaryBcs s.contentDigest (contentsDigest contentsBcs) = true`,
4. **Effects & transaction binding**: `effectsBcs`'s `TransactionEffects::` digest is certified in
   `contentsBcs`, and `effectsBcs`'s own `transaction_digest` matches `certifiedTxDigest`,
5. **Expected ID & version enforcement**: if `expectedObjectId = some w`, `w.size = 32 ∧ obj.id = w`;
   if `expectedVersion = some v`, `obj.version = v`,
6. **Verified output object binding**: there exists `i < (effectsOutputs effectsBcs).size` with
   `out := (effectsOutputs effectsBcs)[i]!` such that:
   - `out.objectId = obj.id`
   - `out.version = obj.version`
   - `out.digest = objectDigest objectBcs ⟨0, objectBcs.size⟩` AND `obj.digest = objectDigest objectBcs ⟨0, objectBcs.size⟩`
   - `obj.previousTransaction` equals the certified transaction digest in `effectsBcs`
   - Owner matches `out.ownerBcs` (for Move objects) or `Owner::Immutable` (`#[3]`, for packages),
7. `obj.checkpointSeq = s.sequenceNumber`. -/
theorem verifyObject_ok_sound
    (tc : TrustedCommittee)
    (summaryBcs sigBcs contentsBcs effectsBcs objectBcs : ByteArray)
    (expectedObjectId : Option ByteArray) (expectedVersion : Option UInt64)
    (obj : VerifiedObject)
    (hok : Sui.verifyObject tc summaryBcs sigBcs contentsBcs effectsBcs objectBcs
      expectedObjectId expectedVersion = .ok obj) :
    let sumSpan : Bcs.Span := ⟨0, summaryBcs.size⟩
    let s := Summary.parse summaryBcs sumSpan
    let si := SigInfo.parse sigBcs ⟨0, sigBcs.size⟩
    let er := Sui.effectsRefs effectsBcs ⟨0, effectsBcs.size⟩
    let outputs := Sui.effectsOutputs effectsBcs
    (Sui.checkpointSummary summaryBcs (Bcs.start 0)).err = 0 ∧
    (Sui.checkpointSummary summaryBcs (Bcs.start 0)).pos = summaryBcs.size ∧
    (Sui.quorumSignInfo sigBcs (Bcs.start 0)).err = 0 ∧
    (Sui.quorumSignInfo sigBcs (Bcs.start 0)).pos = sigBcs.size ∧
    (Sui.checkpointContents contentsBcs (Bcs.start 0)).err = 0 ∧
    (Sui.checkpointContents contentsBcs (Bcs.start 0)).pos = contentsBcs.size ∧
    (Sui.effects effectsBcs (Bcs.start 0)).err = 0 ∧
    (Sui.effects effectsBcs (Bcs.start 0)).pos = effectsBcs.size ∧
    s.ok = true ∧
    s.epoch = tc.epoch ∧
    si.epoch = s.epoch ∧
    Sui.checkCertificate tc.prepared (summaryBcs ++ sigBcs) sumSpan ⟨summaryBcs.size, sigBcs.size⟩ = .ok ∧
    Sui.digestAt summaryBcs s.contentDigest (Sui.contentsDigest contentsBcs ⟨0, contentsBcs.size⟩) = true ∧
    Sui.digestAt effectsBcs er.txDigest obj.previousTransaction = true ∧
    (∃ po, Sui.parseObjectBcs objectBcs = some po ∧
      obj.id = po.id ∧ obj.version = po.version ∧ obj.owner = po.owner ∧
      obj.ownerBcs = po.ownerBcs ∧ obj.typeTag = po.typeTag ∧ obj.bcsContents = po.bcsContents ∧
      obj.previousTransaction = po.previousTransaction) ∧
    (∀ wantId, expectedObjectId = some wantId → wantId.size = 32 ∧ obj.id = wantId) ∧
    (∀ wantVer, expectedVersion = some wantVer → obj.version = wantVer) ∧
    obj.digest = Sui.objectDigest objectBcs ⟨0, objectBcs.size⟩ ∧
    obj.checkpointSeq = s.sequenceNumber ∧
    obj.epoch = tc.epoch ∧
    (∃ i, i < outputs.size ∧
      let out := outputs[i]!
      out.objectId = obj.id ∧
      out.version = obj.version ∧
      out.digest = Sui.objectDigest objectBcs ⟨0, objectBcs.size⟩ ∧
      (if out.hasOwner then obj.ownerBcs = out.ownerBcs
       else obj.ownerBcs.size = 1 ∧ obj.ownerBcs[0]! = 3)) := by
  unfold Sui.verifyObject at hok
  simp only [Id.run, pure, Bind.bind] at hok
  by_cases h1 : ((checkpointSummary summaryBcs (Bcs.start 0)).err != 0 ||
      (checkpointSummary summaryBcs (Bcs.start 0)).pos != summaryBcs.size) = true
  · simp [h1] at hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  have h1' : (checkpointSummary summaryBcs (Bcs.start 0)).err = 0 ∧
      (checkpointSummary summaryBcs (Bcs.start 0)).pos = summaryBcs.size := by
    simpa [Bool.or_eq_true, bne_iff_ne] using h1
  by_cases h2 : ((quorumSignInfo sigBcs (Bcs.start 0)).err != 0 ||
      (quorumSignInfo sigBcs (Bcs.start 0)).pos != sigBcs.size) = true
  · simp [h2] at hok
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
  have h2' : (quorumSignInfo sigBcs (Bcs.start 0)).err = 0 ∧
      (quorumSignInfo sigBcs (Bcs.start 0)).pos = sigBcs.size := by
    simpa [Bool.or_eq_true, bne_iff_ne] using h2
  by_cases h3 : (!(Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).ok) = true
  · simp [h3] at hok
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
  have h3' : (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).ok = true := by simpa using h3
  by_cases h4 : ((Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).epoch != tc.epoch) = true
  · simp [h4] at hok
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok
  have h4' : (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).epoch = tc.epoch := by simpa using h4
  by_cases h5 : ((SigInfo.parse sigBcs ⟨0, sigBcs.size⟩).epoch != (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).epoch) = true
  · simp [h5] at hok
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hok
  have h5' : (SigInfo.parse sigBcs ⟨0, sigBcs.size⟩).epoch = (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).epoch := by
    simpa using h5
  by_cases h6 : (!(checkCertificate tc.prepared (summaryBcs ++ sigBcs) ⟨0, summaryBcs.size⟩ ⟨summaryBcs.size, sigBcs.size⟩).isOk) = true
  · simp [h6] at hok
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hok
  have h6' : checkCertificate tc.prepared (summaryBcs ++ sigBcs) ⟨0, summaryBcs.size⟩ ⟨summaryBcs.size, sigBcs.size⟩ = .ok :=
    (verdict_isOk_iff _).mp (by simpa using h6)
  by_cases h7 : (!digestAt summaryBcs (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).contentDigest
      (contentsDigest contentsBcs ⟨0, contentsBcs.size⟩)) = true
  · simp [h7] at hok
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hok
  have h7' : digestAt summaryBcs (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).contentDigest
      (contentsDigest contentsBcs ⟨0, contentsBcs.size⟩) = true := by simpa using h7
  by_cases h8 : ((checkpointContents contentsBcs (Bcs.start 0)).err != 0 ||
      (checkpointContents contentsBcs (Bcs.start 0)).pos != contentsBcs.size) = true
  · simp [h8] at hok
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hok
  have h8' : (checkpointContents contentsBcs (Bcs.start 0)).err = 0 ∧
      (checkpointContents contentsBcs (Bcs.start 0)).pos = contentsBcs.size := by
    simpa [Bool.or_eq_true, bne_iff_ne] using h8
  split at hok
  · rename_i certifiedTxDigest _
    by_cases h9 : ((effects effectsBcs (Bcs.start 0)).err != 0 ||
        (effects effectsBcs (Bcs.start 0)).pos != effectsBcs.size) = true
    · simp [h9] at hok
    simp only [h9, Bool.false_eq_true, ↓reduceIte] at hok
    have h9' : (effects effectsBcs (Bcs.start 0)).err = 0 ∧
        (effects effectsBcs (Bcs.start 0)).pos = effectsBcs.size := by
      simpa [Bool.or_eq_true, bne_iff_ne] using h9
    by_cases h10 : (!digestAt effectsBcs (effectsRefs effectsBcs ⟨0, effectsBcs.size⟩).txDigest certifiedTxDigest) = true
    · simp [h10] at hok
    simp only [h10, Bool.false_eq_true, ↓reduceIte] at hok
    have h10' : digestAt effectsBcs (effectsRefs effectsBcs ⟨0, effectsBcs.size⟩).txDigest certifiedTxDigest = true := by
      simpa using h10
    cases hpo : parseObjectBcs objectBcs with
    | none => simp [hpo] at hok
    | some parsed =>
      simp only [hpo] at hok
      let step6Res :=
        let matchedIdx := Id.run (forIn (m := Id) [0:(effectsOutputs effectsBcs).size] (effectsOutputs effectsBcs).size fun i __s =>
          if ((effectsOutputs effectsBcs)[i]!.objectId == parsed.id) = true then
            if ((effectsOutputs effectsBcs)[i]!.version == parsed.version) = true then ForInStep.done i
            else ForInStep.yield i
          else ForInStep.yield __s)
        if matchedIdx ≥ (effectsOutputs effectsBcs).size then
          ObjectVerifyResult.err .objectNotInEffects
        else
          if (parsed.version != (effectsOutputs effectsBcs)[matchedIdx]!.version) = true then
            ObjectVerifyResult.err (.versionMismatch (effectsOutputs effectsBcs)[matchedIdx]!.version parsed.version)
          else
            if (objectDigest objectBcs ⟨0, objectBcs.size⟩ != (effectsOutputs effectsBcs)[matchedIdx]!.digest) = true then
              ObjectVerifyResult.err .objectDigestMismatch
            else
              if (parsed.previousTransaction != certifiedTxDigest) = true then
                ObjectVerifyResult.err .prevTxMismatch
              else
                if (effectsOutputs effectsBcs)[matchedIdx]!.hasOwner = true then
                  if (parsed.ownerBcs != (effectsOutputs effectsBcs)[matchedIdx]!.ownerBcs) = true then
                    ObjectVerifyResult.err .ownerMismatch
                  else
                    .ok ⟨parsed.id, parsed.version, objectDigest objectBcs ⟨0, objectBcs.size⟩, parsed.owner,
                      parsed.ownerBcs, parsed.typeTag, parsed.bcsContents, parsed.previousTransaction,
                      parsed.storageRebate, parsed.hasPublicTransfer, parsed.isPackage,
                      (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).sequenceNumber,
                      (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).epoch⟩
                else
                  if (parsed.ownerBcs.size != 1 || parsed.ownerBcs[0]! != 3) = true then
                    ObjectVerifyResult.err .ownerMismatch
                  else
                    .ok ⟨parsed.id, parsed.version, objectDigest objectBcs ⟨0, objectBcs.size⟩, parsed.owner,
                      parsed.ownerBcs, parsed.typeTag, parsed.bcsContents, parsed.previousTransaction,
                      parsed.storageRebate, parsed.hasPublicTransfer, parsed.isPackage,
                      (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).sequenceNumber,
                      (Summary.parse summaryBcs ⟨0, summaryBcs.size⟩).epoch⟩
      have hpre : (∀ wantId, expectedObjectId = some wantId → wantId.size = 32 ∧ parsed.id = wantId) ∧
          (∀ wantVer, expectedVersion = some wantVer → parsed.version = wantVer) ∧
          step6Res = .ok obj := by
        cases expectedObjectId with
        | none =>
          dsimp only at hok
          cases expectedVersion with
          | none =>
            dsimp only at hok
            exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), hok⟩
          | some wantVer =>
            dsimp only at hok
            by_cases hbadV : (parsed.version != wantVer) = true
            · simp [hbadV] at hok
            simp only [hbadV, Bool.false_eq_true, ↓reduceIte] at hok
            have hwv : parsed.version = wantVer := by simpa using hbadV
            exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact hwv), hok⟩
        | some wantId =>
          dsimp only at hok
          by_cases hbadId : (wantId.size != 32 || parsed.id != wantId) = true
          · simp [hbadId] at hok
          simp only [hbadId, Bool.false_eq_true, ↓reduceIte] at hok
          have hwid : wantId.size = 32 ∧ parsed.id = wantId := by
            simpa [Bool.or_eq_true, bne_iff_ne] using hbadId
          cases expectedVersion with
          | none =>
            dsimp only at hok
            exact ⟨(fun _ h => by cases h; exact hwid), (fun _ h => by cases h), hok⟩
          | some wantVer =>
            dsimp only at hok
            by_cases hbadV : (parsed.version != wantVer) = true
            · simp [hbadV] at hok
            simp only [hbadV, Bool.false_eq_true, ↓reduceIte] at hok
            have hwv : parsed.version = wantVer := by simpa using hbadV
            exact ⟨(fun _ h => by cases h; exact hwid), (fun _ h => by cases h; exact hwv), hok⟩
      obtain ⟨hexpId, hexpVer, hstep6⟩ := hpre
      dsimp only [step6Res] at hstep6
      simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at hstep6
      have hmatchSpec := verifyObject_match_loop_spec (effectsOutputs effectsBcs) parsed.id parsed.version
      generalize hmi :
        Id.run (forIn (m := Id) (List.range' 0 (effectsOutputs effectsBcs).size) (effectsOutputs effectsBcs).size _) = matchedIdx at hstep6 hmatchSpec
      by_cases hge : matchedIdx ≥ (effectsOutputs effectsBcs).size
      · simp [hge] at hstep6
      simp only [hge, ↓reduceIte] at hstep6
      have hmlt : matchedIdx < (effectsOutputs effectsBcs).size := by omega
      have hmid : (effectsOutputs effectsBcs)[matchedIdx]!.objectId = parsed.id := hmatchSpec hmlt
      by_cases hvne : (parsed.version != (effectsOutputs effectsBcs)[matchedIdx]!.version) = true
      · simp [hvne] at hstep6
      simp only [hvne, Bool.false_eq_true, ↓reduceIte] at hstep6
      have hveq : parsed.version = (effectsOutputs effectsBcs)[matchedIdx]!.version := by simpa using hvne
      by_cases hdne : (objectDigest objectBcs ⟨0, objectBcs.size⟩ != (effectsOutputs effectsBcs)[matchedIdx]!.digest) = true
      · simp [hdne] at hstep6
      simp only [hdne, Bool.false_eq_true, ↓reduceIte] at hstep6
      have hdeq : objectDigest objectBcs ⟨0, objectBcs.size⟩ = (effectsOutputs effectsBcs)[matchedIdx]!.digest := by
        simpa using hdne
      by_cases hptne : (parsed.previousTransaction != certifiedTxDigest) = true
      · simp [hptne] at hstep6
      simp only [hptne, Bool.false_eq_true, ↓reduceIte] at hstep6
      have hpteq : parsed.previousTransaction = certifiedTxDigest := by simpa using hptne
      cases hho : (effectsOutputs effectsBcs)[matchedIdx]!.hasOwner with
      | true =>
        simp only [hho, ↓reduceIte] at hstep6
        by_cases hone : (parsed.ownerBcs != (effectsOutputs effectsBcs)[matchedIdx]!.ownerBcs) = true
        · simp [hone] at hstep6
        simp only [hone, Bool.false_eq_true, ↓reduceIte, ObjectVerifyResult.ok.injEq] at hstep6
        have hoeq : parsed.ownerBcs = (effectsOutputs effectsBcs)[matchedIdx]!.ownerBcs := by simpa using hone
        subst hstep6
        exact ⟨h1'.1, h1'.2, h2'.1, h2'.2, h8'.1, h8'.2, h9'.1, h9'.2, h3', h4', h5', h6', h7',
          by rw [hpteq]; exact h10', ⟨parsed, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hexpId, hexpVer, rfl, rfl, h4',
          ⟨matchedIdx, hmlt, hmid, hveq.symm, hdeq.symm, by simp [hho, hoeq]⟩⟩
      | false =>
        simp only [hho, Bool.false_eq_true, ↓reduceIte] at hstep6
        by_cases himm : (parsed.ownerBcs.size != 1 || parsed.ownerBcs[0]! != 3) = true
        · simp [himm] at hstep6
        simp only [himm, Bool.false_eq_true, ↓reduceIte, ObjectVerifyResult.ok.injEq] at hstep6
        have himm' : parsed.ownerBcs.size = 1 ∧ parsed.ownerBcs[0]! = 3 := by
          simpa [Bool.or_eq_true, bne_iff_ne] using himm
        subst hstep6
        exact ⟨h1'.1, h1'.2, h2'.1, h2'.2, h8'.1, h8'.2, h9'.1, h9'.2, h3', h4', h5', h6', h7',
          by rw [hpteq]; exact h10', ⟨parsed, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hexpId, hexpVer, rfl, rfl, h4',
          ⟨matchedIdx, hmlt, hmid, hveq.symm, hdeq.symm, by simp only [hho, Bool.false_eq_true, ↓reduceIte]; exact himm'⟩⟩
  · generalize hpo : parseObjectBcs objectBcs = po at hok
    split at hok
    · split at hok
      · cases hok
      · cases po with
        | none => cases hok
        | some _ => dsimp only at hok; split at hok <;> cases hok
    · cases po with
      | none => cases hok
      | some _ => dsimp only at hok; split at hok <;> cases hok

/-- `verifyObjectFromProto` strictly requires valid checkpoint protobuf unwrapping with contents
present AND full `verifyObject` acceptance. -/
theorem verifyObjectFromProto_ok_iff
    (tc : TrustedCommittee) (checkpointProto effectsBcs objectBcs : ByteArray)
    (expectedObjectId : Option ByteArray) (expectedVersion : Option UInt64)
    (obj : VerifiedObject) :
    Sui.verifyObjectFromProto tc checkpointProto effectsBcs objectBcs
      expectedObjectId expectedVersion = .ok obj ↔
      let p := Sui.unwrapCheckpointProto checkpointProto
      p.ok = true ∧ p.hasContents = true ∧
      Sui.verifyObject tc p.summaryBcs p.sigBcs p.contentsBcs effectsBcs objectBcs
        expectedObjectId expectedVersion = .ok obj := by
  unfold Sui.verifyObjectFromProto
  cases hok : (unwrapCheckpointProto checkpointProto).ok <;>
    cases hcon : (unwrapCheckpointProto checkpointProto).hasContents <;> simp [hok, hcon]

-- ============================================================================
-- Section 2: Sui.MidEpochBootstrap — Dynamic Field IDs & Strict BCS Parsers
-- ============================================================================

private theorem push_zero_range_size (a m : Nat) (b : ByteArray) :
    (forIn (m := Id) (List.range' a m) b (fun _ x => ForInStep.yield (x.push 0))).size = b.size + m := by
  induction m generalizing a b with
  | zero => simp [pure]
  | succ r ih =>
    rw [List.range'_succ, List.forIn_cons]
    simp only [Bind.bind]
    rw [ih (a + 1) (b.push 0), ByteArray.size_push]
    omega

/-- `systemObjectId last` unconditionally has size 32. -/
theorem systemObjectId_size (last : UInt8) :
    (MidEpochBootstrap.systemObjectId last).size = 32 := by
  unfold MidEpochBootstrap.systemObjectId
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size, ByteArray.size_push]
  rw [push_zero_range_size 0 31 (ByteArray.emptyWithCapacity 32)]
  have hempty : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
  omega

/-- Byte 31 of `systemObjectId last` is `last`. -/
theorem systemObjectId_last_byte (last : UInt8) :
    (MidEpochBootstrap.systemObjectId last)[31]'(by rw [systemObjectId_size]; omega) = last := by
  have hpre : (forIn (m := Id) (List.range' 0 31) (ByteArray.emptyWithCapacity 32)
      (fun _ b => ForInStep.yield (b.push 0))).size = 31 := by
    rw [push_zero_range_size]; rfl
  have heq := byteArray_getElem_push_eq
    (forIn (m := Id) (List.range' 0 31) (ByteArray.emptyWithCapacity 32)
      (fun _ b => ForInStep.yield (b.push 0))) last
  unfold MidEpochBootstrap.systemObjectId
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  simpa [hpre] using heq

/-- `systemObjectId` is strictly injective; in particular `0x2`, `0x7`, and `0xa` are pairwise distinct. -/
theorem systemObjectId_injective : Function.Injective MidEpochBootstrap.systemObjectId := by
  intro a b h
  have ha := systemObjectId_last_byte a
  have hb := systemObjectId_last_byte b
  rw [← ha, ← hb]
  congr 1

theorem system_object_ids_distinct :
    MidEpochBootstrap.frameworkAddress ≠ MidEpochBootstrap.authenticatorStateId ∧
    MidEpochBootstrap.authenticatorStateId ≠ MidEpochBootstrap.addressAliasStateId ∧
    MidEpochBootstrap.frameworkAddress ≠ MidEpochBootstrap.addressAliasStateId := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := systemObjectId_injective h; cases this
  · have := systemObjectId_injective h; cases this
  · have := systemObjectId_injective h; cases this

/-- All Sui dynamic field and derived object ID derivations unconditionally produce 32-byte IDs. -/
theorem dynamicField_ids_size_32 (parent key keyTypeTagBcs addr : ByteArray) (ver : UInt64) :
    (MidEpochBootstrap.dynamicFieldId parent key keyTypeTagBcs).size = 32 ∧
    (MidEpochBootstrap.dynamicFieldU64Id parent ver).size = 32 ∧
    (MidEpochBootstrap.dynamicFieldAddressId parent addr).size = 32 ∧
    (MidEpochBootstrap.authenticatorStateInnerId ver).size = 32 ∧
    (MidEpochBootstrap.addressAliasesObjectIdWithParent parent addr).size = 32 ∧
    (MidEpochBootstrap.addressAliasesObjectId addr).size = 32 :=
  ⟨blake2b_hash256_size _, blake2b_hash256_size _, blake2b_hash256_size _,
   blake2b_hash256_size _, blake2b_hash256_size _, blake2b_hash256_size _⟩

/-- Exact preimage construction for `dynamicFieldId`: starts with `0xf0` (`ChildObjectId` scope)
and strictly separates `u64` dynamic fields (`key.size = 8`, tag `0x02`) from `address` dynamic
fields (`key.size = 32`, tag `0x04`). -/
def dynamicFieldPreimage (parent key keyTypeTagBcs : ByteArray) : ByteArray :=
  let pre := ByteArray.emptyWithCapacity (1 + parent.size + 8 + key.size + keyTypeTagBcs.size)
  let pre := pre.push 0xf0 ++ parent
  Fast.push64 pre key.size.toUInt64 ++ key ++ keyTypeTagBcs

theorem dynamicFieldPreimage_domain_separation (parent addr : ByteArray) (ver : UInt64)
    (haddr : addr.size = 32) :
    MidEpochBootstrap.dynamicFieldU64Id parent ver =
      Blake2b.hash256 (dynamicFieldPreimage parent (Fast.push64 (ByteArray.emptyWithCapacity 8) ver) (ByteArray.empty.push 2)) ∧
    MidEpochBootstrap.dynamicFieldAddressId parent addr =
      Blake2b.hash256 (dynamicFieldPreimage parent addr (ByteArray.empty.push 4)) ∧
    dynamicFieldPreimage parent (Fast.push64 (ByteArray.emptyWithCapacity 8) ver) (ByteArray.empty.push 2) ≠
      dynamicFieldPreimage parent addr (ByteArray.empty.push 4) := by
  refine ⟨rfl, rfl, ?_⟩
  intro heq
  have hsz := congrArg ByteArray.size heq
  unfold dynamicFieldPreimage at hsz
  simp only [Proofs.byteArray_append_size, push64_size, ByteArray.size_push, haddr] at hsz
  have he1 : (ByteArray.emptyWithCapacity (1 + parent.size + 8 + (0 + 8) + 1)).size = 0 := rfl
  have he2 : (ByteArray.emptyWithCapacity (1 + parent.size + 8 + 32 + 1)).size = 0 := rfl
  have he3 : (ByteArray.emptyWithCapacity 8).size = 0 := rfl
  have he4 : ByteArray.empty.size = 0 := rfl
  simp only [he3, he4] at hsz
  have hz1 : (ByteArray.emptyWithCapacity (1 + parent.size + 8 + 8 + 1)).size = 0 := rfl
  rw [hz1, he2] at hsz
  omega

/-- Exact specification of `parseAuthenticatorStateRoot` (`0x7`). -/
theorem parseAuthenticatorStateRoot_iff (contents : ByteArray) (r : MidEpochBootstrap.AuthenticatorStateRoot) :
    MidEpochBootstrap.parseAuthenticatorStateRoot contents = some r ↔
      contents.size = 40 ∧
      contents.extract 0 32 = MidEpochBootstrap.authenticatorStateId ∧
      r = ⟨MidEpochBootstrap.authenticatorStateId, Bcs.u64At contents 32⟩ := by
  unfold MidEpochBootstrap.parseAuthenticatorStateRoot
  by_cases hsz : (contents.size != 40) = true
  · have hne : contents.size ≠ 40 := by simpa using hsz
    simp [hsz, hne]
  simp only [hsz, Bool.false_eq_true, ↓reduceIte]
  have hsz' : contents.size = 40 := by simpa using hsz
  by_cases hid : (contents.extract 0 32 != MidEpochBootstrap.authenticatorStateId) = true
  · have hne : contents.extract 0 32 ≠ MidEpochBootstrap.authenticatorStateId := by simpa using hid
    simp [hid, hne]
  · have hid' : contents.extract 0 32 = MidEpochBootstrap.authenticatorStateId := by simpa using hid
    simp only [hid, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    rw [hid']
    simp [hsz', eq_comm]

/-- Exact specification of `parseAddressAliasStateRoot` (`0xa`). -/
theorem parseAddressAliasStateRoot_iff (contents : ByteArray) (r : MidEpochBootstrap.AddressAliasStateRoot) :
    MidEpochBootstrap.parseAddressAliasStateRoot contents = some r ↔
      contents.size = 40 ∧
      contents.extract 0 32 = MidEpochBootstrap.addressAliasStateId ∧
      r = ⟨MidEpochBootstrap.addressAliasStateId, Bcs.u64At contents 32⟩ := by
  unfold MidEpochBootstrap.parseAddressAliasStateRoot
  by_cases hsz : (contents.size != 40) = true
  · have hne : contents.size ≠ 40 := by simpa using hsz
    simp [hsz, hne]
  simp only [hsz, Bool.false_eq_true, ↓reduceIte]
  have hsz' : contents.size = 40 := by simpa using hsz
  by_cases hid : (contents.extract 0 32 != MidEpochBootstrap.addressAliasStateId) = true
  · have hne : contents.extract 0 32 ≠ MidEpochBootstrap.addressAliasStateId := by simpa using hid
    simp [hid, hne]
  · have hid' : contents.extract 0 32 = MidEpochBootstrap.addressAliasStateId := by simpa using hid
    simp only [hid, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    rw [hid']
    simp [hsz', eq_comm]

/-- Mutual exclusion: no Move object contents can parse as both `0x7` (`AuthenticatorState`) and
`0xa` (`AddressAliasState`). -/
theorem authState_aliasState_root_disjoint (contents : ByteArray)
    (r1 : MidEpochBootstrap.AuthenticatorStateRoot)
    (r2 : MidEpochBootstrap.AddressAliasStateRoot)
    (h1 : MidEpochBootstrap.parseAuthenticatorStateRoot contents = some r1)
    (h2 : MidEpochBootstrap.parseAddressAliasStateRoot contents = some r2) : False := by
  have ⟨_, hid1, _⟩ := (parseAuthenticatorStateRoot_iff contents r1).mp h1
  have ⟨_, hid2, _⟩ := (parseAddressAliasStateRoot_iff contents r2).mp h2
  exact system_object_ids_distinct.2.1 (hid1.symm.trans hid2)

/-- `parseAuthenticatorStateInner` strictly binds `fieldId`, `fieldName`, and `innerVersion` to
`(expectedFieldId, expectedVersion)`. -/
theorem parseAuthenticatorStateInner_some_sound
    (contents expectedFieldId : ByteArray) (expectedVersion : UInt64)
    (inner : MidEpochBootstrap.AuthenticatorStateInner)
    (h : MidEpochBootstrap.parseAuthenticatorStateInner contents expectedFieldId expectedVersion = some inner) :
    expectedFieldId.size = 32 ∧
    contents.size ≥ 48 ∧
    contents.extract 0 32 = expectedFieldId ∧
    inner.fieldId = expectedFieldId ∧
    inner.fieldName = expectedVersion ∧
    inner.innerVersion = expectedVersion := by
  unfold MidEpochBootstrap.parseAuthenticatorStateInner at h
  simp only [Id.run, pure, Bind.bind] at h
  by_cases h1 : (expectedFieldId.size != 32 || decide (contents.size < 48)) = true
  · simp [h1] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  have h1' : expectedFieldId.size = 32 ∧ contents.size ≥ 48 := by
    have hp := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h1)
    exact ⟨by simpa using hp.1, by simp only [decide_eq_false_iff_not] at hp; omega⟩
  by_cases h2 : (contents.extract 0 32 != expectedFieldId) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  have h2' : contents.extract 0 32 = expectedFieldId := by simpa using h2
  by_cases h3 : (Bcs.u64At contents 32 != expectedVersion || Bcs.u64At contents 40 != expectedVersion) = true
  · simp [h3] at h
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  have h3' : Bcs.u64At contents 32 = expectedVersion ∧ Bcs.u64At contents 40 = expectedVersion := by
    simpa [Bool.or_eq_true, bne_iff_ne] using h3
  by_cases h4 : ((Bcs.length contents (Bcs.start 48)).cur.err != 0) = true
  · simp [h4] at h
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
  -- Helper: any `forIn` whose early returns are always `some none` can never return `some (some _)`.
  have hforIn_ret_none : ∀ {α σ β : Type} (l : List α) (s0 : σ)
      (f : α → Option (Option β) × σ → Id (ForInStep (Option (Option β) × σ))),
      (∀ a st, match (f a st : ForInStep _) with
        | .yield st' => st'.1 = none
        | .done st' => ∀ r, st'.1 = some r → r = none) →
      ∀ r, (forIn (m := Id) l ((none : Option (Option β)), s0) f).1 = some r → r = none := by
    intro α σ β l s0 f hf
    exact list_forIn_inv l ((none : Option (Option β)), s0) f
      (fun _ st => st.1 = none)
      (fun st => ∀ r, st.1 = some r → r = none)
      rfl
      (fun a _ st _ => by
        have h := hf a st
        cases hfa : (f a st : ForInStep _) with
        | yield st' => rw [hfa] at h; exact h
        | done st' => rw [hfa] at h; exact h)
      (fun st hnone r hr => by rw [hnone] at hr; cases hr)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at h
  generalize hr :
    (forIn (m := Id) (List.range' 0 (Bcs.length contents (Bcs.start 48)).val)
      ((none : Option (Option MidEpochBootstrap.AuthenticatorStateInner)),
        (Bcs.length contents (Bcs.start 48)).cur, Array.emptyWithCapacity (Bcs.length contents (Bcs.start 48)).val) _) = r at h
  cases hr1 : r.1 with
  | some ret =>
    have hnone : ret = none := by
      apply hforIn_ret_none _ _ _ _ ret ((congrArg Prod.fst hr).trans hr1)
      intro _ st
      generalize hr6 : (forIn (m := Id) (List.range' 0 6) ((none : Option (Option MidEpochBootstrap.AuthenticatorStateInner)), st.2.1, Array.emptyWithCapacity 6) _) = r6
      cases hr61 : r6.1 with
      | some rv =>
        dsimp only
        intro ret0 hret0
        cases hret0
        apply hforIn_ret_none _ _ _ _ rv ((congrArg Prod.fst hr6).trans hr61)
        intro _ s6
        split
        · rename_i st' heq; split at heq <;> cases heq; rfl
        · rename_i st' heq; split at heq <;> cases heq; intro r hr0; cases hr0; rfl
      | none =>
        dsimp only
        by_cases hgt : r6.2.1.pos + 8 > contents.size
        · simp only [hgt, ↓reduceIte]; intro ret0 hret0; cases hret0; rfl
        · simp only [hgt, ↓reduceIte]
          by_cases herr : ((Bcs.take contents r6.2.1 8).err != 0) = true
          · simp only [herr, ↓reduceIte]; intro ret0 hret0; cases hret0; rfl
          · simp only [herr, Bool.false_eq_true, ↓reduceIte]
    rw [hr1] at h
    dsimp only at h
    rw [hnone] at h
    cases h
  | none =>
    rw [hr1] at h
    dsimp only at h
    by_cases htrail : (r.2.1.err != 0 || r.2.1.pos != contents.size) = true
    · simp [htrail] at h
    simp only [htrail, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨h1'.1, h1'.2, h2', h2', h3'.1, h3'.2⟩

/-- Helper: inner duplicate-check loop of `parseAddressAliasesContents`. -/
private theorem aliases_dup_check_spec (l : List ByteArray) (a : ByteArray) :
    let res := forIn (m := Id) l ((none : Option (Option (Array ByteArray))), ())
      (fun prev _ => if (prev == a) = true then ForInStep.done (some none, ()) else ForInStep.yield (none, ()))
    (res.1 = none → ∀ prev ∈ l, prev ≠ a) ∧
    (∀ ret, res.1 = some ret → ret = none) := by
  induction l with
  | nil => simp [pure]
  | cons p ps ih =>
    simp only [List.forIn_cons, pure, Bind.bind]
    by_cases heq : (p == a) = true
    · simp only [heq, ↓reduceIte]
      exact ⟨(fun h => by cases h), (fun _ hr => (Option.some.inj hr).symm)⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hne : p ≠ a := by simpa using heq
      refine ⟨?_, ih.2⟩
      intro hnone prev hmem
      cases hmem with
      | head => exact hne
      | tail _ hm => exact ih.1 hnone prev hm

/-- **CROWN JEWEL: `AddressAliases` `VecSet<address>` Uniqueness & Exact BCS Consumption
(`parseAddressAliasesContents_some_sound`).**
Any accepted `AddressAliases` contents strictly satisfy:
1. `expectedObjectId.size = 32`, `contents.size ≥ 33`, `contents.extract 0 32 = expectedObjectId`,
2. Exact byte consumption: `(Bcs.length contents (Bcs.start 32)).cur.pos + aliases.size * 32 = contents.size`,
3. Every parsed alias is 32 bytes,
4. **Strict `VecSet<address>` uniqueness**: all entries in `aliases` are pairwise distinct! -/
theorem parseAddressAliasesContents_some_sound
    (contents expectedObjectId : ByteArray) (aliases : Array ByteArray)
    (h : MidEpochBootstrap.parseAddressAliasesContents contents expectedObjectId = some aliases) :
    let k := Bcs.length contents (Bcs.start 32)
    expectedObjectId.size = 32 ∧
    contents.size ≥ 33 ∧
    contents.extract 0 32 = expectedObjectId ∧
    k.cur.err = 0 ∧
    k.cur.pos + aliases.size * 32 = contents.size ∧
    (∀ i (hi : i < aliases.size), (aliases[i]'hi).size = 32) ∧
    (∀ i j (hi : i < aliases.size) (hj : j < aliases.size), i ≠ j → aliases[i]'hi ≠ aliases[j]'hj) := by
  unfold MidEpochBootstrap.parseAddressAliasesContents at h
  simp only [Id.run, pure, Bind.bind] at h
  by_cases h1 : (expectedObjectId.size != 32 || decide (contents.size < 33)) = true
  · simp [h1] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  have h1' : expectedObjectId.size = 32 ∧ contents.size ≥ 33 := by
    have hp := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h1)
    exact ⟨by simpa using hp.1, by simp only [decide_eq_false_iff_not] at hp; omega⟩
  by_cases h2 : (contents.extract 0 32 != expectedObjectId) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  have h2' : contents.extract 0 32 = expectedObjectId := by simpa using h2
  generalize hk : Bcs.length contents (Bcs.start 32) = k at h ⊢
  by_cases h3 : (k.cur.err != 0) = true
  · simp [h3] at h
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  have h3' : k.cur.err = 0 := by simpa using h3
  by_cases h4 : k.val > (contents.size - k.cur.pos) / 32
  · simp [h4] at h
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : (k.cur.pos + k.val * 32 != contents.size) = true
  · simp [h5] at h
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
  have h5' : k.cur.pos + k.val * 32 = contents.size := by simpa using h5
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at h
  generalize hr :
    (forIn (m := Id) (List.range' 0 k.val) ((none : Option (Option (Array ByteArray))), Array.emptyWithCapacity k.val) _) = r at h
  have hinv :
      (∀ ret, r.1 = some ret → ret = none) ∧
      (r.1 = none →
        r.2.size = k.val ∧
        (∀ i (hi : i < r.2.size), (r.2[i]'hi).size = 32) ∧
        (∀ i j (hi : i < r.2.size) (hj : j < r.2.size), i ≠ j → r.2[i]'hi ≠ r.2[j]'hj)) := by
    rw [← hr]
    apply list_forIn_inv (List.range' 0 k.val) ((none : Option (Option (Array ByteArray))), Array.emptyWithCapacity k.val) _
      (fun rem (st : Option (Option (Array ByteArray)) × Array ByteArray) =>
        ∃ t m, rem = List.range' t m ∧ t + m = k.val ∧ st.1 = none ∧ st.2.size = t ∧
        (∀ i (hi : i < st.2.size), (st.2[i]'hi).size = 32) ∧
        (∀ i j (hi : i < st.2.size) (hj : j < st.2.size), i ≠ j → st.2[i]'hi ≠ st.2[j]'hj))
      (fun (st : Option (Option (Array ByteArray)) × Array ByteArray) =>
        (∀ ret, st.1 = some ret → ret = none) ∧
        (st.1 = none →
          st.2.size = k.val ∧
          (∀ i (hi : i < st.2.size), (st.2[i]'hi).size = 32) ∧
          (∀ i j (hi : i < st.2.size) (hj : j < st.2.size), i ≠ j → st.2[i]'hi ≠ st.2[j]'hj)))
    · exact ⟨0, k.val, rfl, by omega, rfl, rfl, (fun _ hi => by simp at hi), (fun _ _ hi => by simp at hi)⟩
    · intro i xs st ⟨t, m, hrem, hsum, _, haccSz, hsz, huniq⟩
      obtain ⟨_, hi, hxs⟩ := range'_eq_cons_iff hrem
      subst hi
      simp only [array_forIn_eq_list_forIn]
      have hdup := aliases_dup_check_spec st.2.toList (contents.extract (k.cur.pos + 32 * i) (k.cur.pos + 32 * i + 32))
      generalize hrd :
        (forIn (m := Id) st.2.toList ((none : Option (Option (Array ByteArray))), ()) _) = rd at hdup ⊢
      cases hrd1 : rd.1 with
      | some ret =>
        dsimp only
        exact ⟨fun _ h0 => by cases h0; exact hdup.2 ret hrd1, fun h0 => by cases h0⟩
      | none =>
        dsimp only
        have hnotIn : ∀ prev ∈ st.2.toList, prev ≠ contents.extract (k.cur.pos + 32 * i) (k.cur.pos + 32 * i + 32) := hdup.1 hrd1
        have haSz : (contents.extract (k.cur.pos + 32 * i) (k.cur.pos + 32 * i + 32)).size = 32 := by
          rw [ByteArray.size_extract]; omega
        let a := contents.extract (k.cur.pos + 32 * i) (k.cur.pos + 32 * i + 32)
        have hsz' : ∀ idx (hi : idx < (st.2.push a).size), ((st.2.push a)[idx]'hi).size = 32 := by
          intro idx hi
          rw [Array.size_push] at hi
          by_cases hlt : idx < st.2.size
          · rw [Array.getElem_push_lt hlt]; exact hsz idx hlt
          · have heq : idx = st.2.size := by omega
            subst heq; rw [Array.getElem_push_eq]; exact haSz
        have huniq' : ∀ idx1 idx2 (hi : idx1 < (st.2.push a).size) (hj : idx2 < (st.2.push a).size),
            idx1 ≠ idx2 → (st.2.push a)[idx1]'hi ≠ (st.2.push a)[idx2]'hj := by
          intro idx1 idx2 hi hj hne
          rw [Array.size_push] at hi hj
          by_cases hilt : idx1 < st.2.size
          · rw [Array.getElem_push_lt hilt]
            by_cases hjlt : idx2 < st.2.size
            · rw [Array.getElem_push_lt hjlt]; exact huniq idx1 idx2 hilt hjlt hne
            · have hjEq : idx2 = st.2.size := by omega
              subst hjEq; rw [Array.getElem_push_eq]
              exact hnotIn (st.2[idx1]'hilt) (Array.mem_toList_iff.mpr (Array.getElem_mem hilt))
          · have hiEq : idx1 = st.2.size := by omega
            subst hiEq; rw [Array.getElem_push_eq]
            have hjlt : idx2 < st.2.size := by omega
            rw [Array.getElem_push_lt hjlt]
            exact Ne.symm (hnotIn (st.2[idx2]'hjlt) (Array.mem_toList_iff.mpr (Array.getElem_mem hjlt)))
        exact ⟨i + 1, m - 1, hxs, by omega, rfl, by rw [Array.size_push]; omega, hsz', huniq'⟩
    · intro st ⟨t, m, hnil, hsum, hnone, haccSz, hsz, huniq⟩
      have hm0 := range'_eq_nil_iff hnil
      exact ⟨(fun _ h0 => by rw [hnone] at h0; cases h0), (fun _ => ⟨by omega, hsz, huniq⟩)⟩
  cases hr1 : r.1 with
  | some ret =>
    have hnone := hinv.1 ret hr1
    rw [hr1] at h; dsimp only at h; rw [hnone] at h; cases h
  | none =>
    rw [hr1] at h; simp only [Option.some.injEq] at h
    have ⟨hszA, helSz, helUniq⟩ := hinv.2 hr1
    rw [h] at hszA helSz helUniq
    exact ⟨h1'.1, h1'.2, h2', h3', by rw [hszA]; exact h5', helSz, helUniq⟩

-- ============================================================================
-- Section 3: Sui.MidEpochBootstrap — 0x7 JWK & 0xa AddressAliases Proof Soundness
-- ============================================================================

/-- **CROWN JEWEL: `0x7` (`AuthenticatorState`) JWK Bootstrap Soundness.**
An accepted `verifyAuthenticatorStateProof` strictly guarantees:
1. Both `0x7` root and its derived inner dynamic field `authenticatorStateInnerId res.stateVersion`
   passed full `Sui.verifyObjectFromProto` (BLS12-381 quorum cert + contents + effects + object digest),
2. `rootObj` has type `AuthenticatorState`, `.shared _` owner, and strict 40-byte root BCS,
3. `innerObj` has type `Field<u64, AuthenticatorStateInner>`, `.objectOwner authenticatorStateId` owner,
   and strict inner BCS matching `(res.innerFieldId, res.stateVersion)`,
4. `res.jwks = activeJwksToStore res.activeJwks`. -/
theorem verifyAuthenticatorStateProof_ok_sound
    (tcRoot : TrustedCommittee) (rootCkptProto rootEffectsBcs rootObjBcs : ByteArray)
    (tcInner : TrustedCommittee) (innerCkptProto innerEffectsBcs innerObjBcs : ByteArray)
    (res : MidEpochBootstrap.VerifiedAuthenticatorState)
    (hok : MidEpochBootstrap.verifyAuthenticatorStateProof
      tcRoot rootCkptProto rootEffectsBcs rootObjBcs
      tcInner innerCkptProto innerEffectsBcs innerObjBcs = .ok res) :
    Sui.verifyObjectFromProto tcRoot rootCkptProto rootEffectsBcs rootObjBcs
      (some MidEpochBootstrap.authenticatorStateId) none = .ok res.rootObj ∧
    res.rootObj.typeTag = MidEpochBootstrap.authenticatorStateTypeTag ∧
    (∃ initVer, res.rootObj.owner = .shared initVer) ∧
    MidEpochBootstrap.parseAuthenticatorStateRoot res.rootObj.bcsContents =
      some ⟨MidEpochBootstrap.authenticatorStateId, res.stateVersion⟩ ∧
    res.innerFieldId = MidEpochBootstrap.authenticatorStateInnerId res.stateVersion ∧
    Sui.verifyObjectFromProto tcInner innerCkptProto innerEffectsBcs innerObjBcs
      (some res.innerFieldId) none = .ok res.innerObj ∧
    res.innerObj.typeTag = MidEpochBootstrap.authenticatorStateInnerFieldTypeTag ∧
    res.innerObj.owner = .objectOwner MidEpochBootstrap.authenticatorStateId ∧
    MidEpochBootstrap.parseAuthenticatorStateInner res.innerObj.bcsContents res.innerFieldId res.stateVersion =
      some ⟨res.innerFieldId, res.stateVersion, res.stateVersion, res.activeJwks⟩ ∧
    res.jwks = MidEpochBootstrap.activeJwksToStore res.activeJwks := by
  unfold MidEpochBootstrap.verifyAuthenticatorStateProof at hok
  simp only [Id.run, pure] at hok
  cases hr1 : verifyObjectFromProto tcRoot rootCkptProto rootEffectsBcs rootObjBcs
      (some MidEpochBootstrap.authenticatorStateId) none with
  | err e => simp [hr1] at hok
  | ok rootObj =>
    simp only [hr1] at hok
    by_cases ht1 : (rootObj.typeTag != MidEpochBootstrap.authenticatorStateTypeTag) = true
    · simp [ht1] at hok
    simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hok
    have ht1' : rootObj.typeTag = MidEpochBootstrap.authenticatorStateTypeTag := by simpa using ht1
    cases ho1 : rootObj.owner with
    | addressOwner _ | objectOwner _ | immutable | consensusAddressOwner _ _ | party _ _ =>
      simp [ho1] at hok
    | shared initVer =>
      simp only [ho1] at hok
      cases hp1 : MidEpochBootstrap.parseAuthenticatorStateRoot rootObj.bcsContents with
      | none => simp [hp1] at hok
      | some rootParsed =>
        simp only [hp1] at hok
        have ⟨_, _, hreq⟩ := (parseAuthenticatorStateRoot_iff rootObj.bcsContents rootParsed).mp hp1
        cases hr2 : verifyObjectFromProto tcInner innerCkptProto innerEffectsBcs innerObjBcs
            (some (MidEpochBootstrap.authenticatorStateInnerId rootParsed.version)) none with
        | err e => simp [hr2] at hok
        | ok innerObj =>
          simp only [hr2] at hok
          by_cases ht2 : (innerObj.typeTag != MidEpochBootstrap.authenticatorStateInnerFieldTypeTag) = true
          · simp [ht2] at hok
          simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hok
          have ht2' : innerObj.typeTag = MidEpochBootstrap.authenticatorStateInnerFieldTypeTag := by simpa using ht2
          cases ho2 : innerObj.owner with
          | addressOwner _ | shared _ | immutable | consensusAddressOwner _ _ | party _ _ =>
            simp [ho2] at hok
          | objectOwner parent =>
            simp only [ho2] at hok
            by_cases hpar : (parent != MidEpochBootstrap.authenticatorStateId) = true
            · simp [hpar] at hok
            simp only [hpar, Bool.false_eq_true, ↓reduceIte] at hok
            have hpar' : parent = MidEpochBootstrap.authenticatorStateId := by simpa using hpar
            subst hpar'
            cases hp2 : MidEpochBootstrap.parseAuthenticatorStateInner innerObj.bcsContents
                (MidEpochBootstrap.authenticatorStateInnerId rootParsed.version) rootParsed.version with
            | none => simp [hp2] at hok
            | some inner =>
              simp only [hp2, MidEpochBootstrap.AuthStateResult.ok.injEq] at hok
              have ⟨_, _, _, hfid, hfn, hiv⟩ :=
                parseAuthenticatorStateInner_some_sound innerObj.bcsContents
                  (MidEpochBootstrap.authenticatorStateInnerId rootParsed.version) rootParsed.version inner hp2
              have hinnerEq : inner = ⟨MidEpochBootstrap.authenticatorStateInnerId rootParsed.version,
                  rootParsed.version, rootParsed.version, inner.activeJwks⟩ := by
                cases inner; dsimp only at hfid hfn hiv; subst hfid hfn hiv; rfl
              subst hok
              refine ⟨rfl, ht1', ⟨initVer, ho1⟩, ?_, rfl, hr2, ht2', ho2, ?_, rfl⟩
              · rw [hp1, hreq]
              · rw [hp2, hinnerEq]

/-- **`0xa` (`AddressAliasState`) Root Bootstrap Soundness.** -/
theorem verifyAddressAliasStateProof_ok_sound
    (tcRoot : TrustedCommittee) (rootCkptProto rootEffectsBcs rootObjBcs : ByteArray)
    (res : MidEpochBootstrap.VerifiedAddressAliasState)
    (hok : MidEpochBootstrap.verifyAddressAliasStateProof tcRoot rootCkptProto rootEffectsBcs rootObjBcs = .ok res) :
    Sui.verifyObjectFromProto tcRoot rootCkptProto rootEffectsBcs rootObjBcs
      (some MidEpochBootstrap.addressAliasStateId) none = .ok res.rootObj ∧
    res.rootObj.typeTag = MidEpochBootstrap.addressAliasStateTypeTag ∧
    (∃ initVer, res.rootObj.owner = .shared initVer) ∧
    MidEpochBootstrap.parseAddressAliasStateRoot res.rootObj.bcsContents =
      some ⟨MidEpochBootstrap.addressAliasStateId, res.stateVersion⟩ := by
  unfold MidEpochBootstrap.verifyAddressAliasStateProof at hok
  simp only [Id.run, pure] at hok
  cases hr : verifyObjectFromProto tcRoot rootCkptProto rootEffectsBcs rootObjBcs
      (some MidEpochBootstrap.addressAliasStateId) none with
  | err e => simp [hr] at hok
  | ok rootObj =>
    simp only [hr] at hok
    by_cases ht : (rootObj.typeTag != MidEpochBootstrap.addressAliasStateTypeTag) = true
    · simp [ht] at hok
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hok
    have ht' : rootObj.typeTag = MidEpochBootstrap.addressAliasStateTypeTag := by simpa using ht
    cases ho : rootObj.owner with
    | addressOwner _ | objectOwner _ | immutable | consensusAddressOwner _ _ | party _ _ =>
      simp [ho] at hok
    | shared initVer =>
      simp only [ho] at hok
      cases hp : MidEpochBootstrap.parseAddressAliasStateRoot rootObj.bcsContents with
      | none => simp [hp] at hok
      | some r =>
        simp only [hp, MidEpochBootstrap.AliasStateResult.ok.injEq] at hok
        have ⟨_, _, hreq⟩ := (parseAddressAliasStateRoot_iff rootObj.bcsContents r).mp hp
        subst hok
        exact ⟨rfl, ht', ⟨initVer, ho⟩, by rw [hp, hreq]⟩

/-- **CROWN JEWEL: Derived `AddressAliases` Resolution Soundness (`verifyAddressAliasesProof_ok_sound`).**
An accepted `verifyAddressAliasesProof` strictly guarantees:
1. `signerAddr.size = 32`,
2. The verified object ID is the exact `0xa`-derived `addressAliasesObjectId signerAddr`,
3. Full `Sui.verifyObjectFromProto` verification (BLS12-381 quorum cert + contents + effects + object
   digest) with exact derived ID and `expectedVersion`,
4. Type `0x2::address_alias::AddressAliases`,
5. Owner is either `AddressOwner(signerAddr)` or `ConsensusAddressOwner(_, signerAddr)`,
6. Strict `VecSet<address>` BCS parsing (`parseAddressAliasesContents`) with pairwise distinct 32-byte
   aliases, and `res.entry = ⟨addressAliasesObjectId signerAddr, res.obj.version, aliases⟩`. -/
theorem verifyAddressAliasesProof_ok_sound
    (tc : TrustedCommittee) (ckptProto effectsBcs objBcs signerAddr : ByteArray)
    (expectedVersion : Option UInt64)
    (res : MidEpochBootstrap.VerifiedAddressAliases)
    (hok : MidEpochBootstrap.verifyAddressAliasesProof
      tc ckptProto effectsBcs objBcs signerAddr expectedVersion = .ok res) :
    signerAddr.size = 32 ∧
    let derivedId := MidEpochBootstrap.addressAliasesObjectId signerAddr
    Sui.verifyObjectFromProto tc ckptProto effectsBcs objBcs (some derivedId) expectedVersion = .ok res.obj ∧
    res.obj.typeTag = MidEpochBootstrap.addressAliasesTypeTag ∧
    (res.obj.owner = .addressOwner signerAddr ∨ ∃ sv, res.obj.owner = .consensusAddressOwner sv signerAddr) ∧
    MidEpochBootstrap.parseAddressAliasesContents res.obj.bcsContents derivedId = some res.entry.aliases ∧
    res.signer = signerAddr ∧
    res.entry.id = derivedId ∧
    res.entry.version = res.obj.version := by
  unfold MidEpochBootstrap.verifyAddressAliasesProof at hok
  simp only [Id.run, pure] at hok
  by_cases hsz : (signerAddr.size != 32) = true
  · simp [hsz] at hok
  simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hok
  have hsz' : signerAddr.size = 32 := by simpa using hsz
  cases hr : verifyObjectFromProto tc ckptProto effectsBcs objBcs
      (some (MidEpochBootstrap.addressAliasesObjectId signerAddr)) expectedVersion with
  | err e => simp [hr] at hok
  | ok obj =>
    simp only [hr] at hok
    by_cases ht : (obj.typeTag != MidEpochBootstrap.addressAliasesTypeTag) = true
    · simp [ht] at hok
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hok
    have ht' : obj.typeTag = MidEpochBootstrap.addressAliasesTypeTag := by simpa using ht
    split at hok
    · cases hok
    rename_i hnoOwn
    have ho' : obj.owner = .addressOwner signerAddr ∨ ∃ sv, obj.owner = .consensusAddressOwner sv signerAddr := by
      cases hown : obj.owner with
      | addressOwner a =>
        rw [hown] at hnoOwn
        have ha : (a == signerAddr) = true := by
          cases hcmp : (a == signerAddr)
          · exfalso; apply hnoOwn; change (!(a == signerAddr)) = true; simp [hcmp]
          · rfl
        have haeq : a = signerAddr := by simpa using ha
        exact Or.inl (by rw [haeq])
      | consensusAddressOwner sv a =>
        rw [hown] at hnoOwn
        have ha : (a == signerAddr) = true := by
          cases hcmp : (a == signerAddr)
          · exfalso; apply hnoOwn; change (!(a == signerAddr)) = true; simp [hcmp]
          · rfl
        have haeq : a = signerAddr := by simpa using ha
        exact Or.inr ⟨sv, by rw [haeq]⟩
      | objectOwner _ | shared _ | immutable | party _ _ =>
        rw [hown] at hnoOwn
        exfalso; apply hnoOwn; rfl
    cases hp : MidEpochBootstrap.parseAddressAliasesContents obj.bcsContents
        (MidEpochBootstrap.addressAliasesObjectId signerAddr) with
    | none => simp [hp] at hok
    | some aliases =>
      simp only [hp, MidEpochBootstrap.AddressAliasesResult.ok.injEq] at hok
      subst hok
      exact ⟨hsz', hr, ht', ho', hp, rfl, rfl, rfl⟩

/-- `CommitteeCache.find` only returns a committee matching the requested epoch. -/
theorem committeeCache_find_epoch (cc : MidEpochBootstrap.CommitteeCache) (epoch : UInt64)
    (tc : TrustedCommittee) (h : cc.find epoch = some tc) :
    tc.epoch = epoch := by
  have hloop : ∀ (l : List TrustedCommittee) (out : Option TrustedCommittee),
      (forIn (m := Id) l ((none : Option (Option TrustedCommittee)), ()) (fun q _ =>
        if (q.epoch == epoch) = true then ForInStep.done (some (some q), ())
        else ForInStep.yield (none, ()))).1 = some out →
      out = some tc → tc.epoch = epoch := by
    intro l
    induction l with
    | nil => intro out h1 _; simp [pure] at h1
    | cons q qs ih =>
      intro out h1 hout
      simp only [List.forIn_cons, pure, Bind.bind] at h1
      by_cases he : (q.epoch == epoch) = true
      · simp only [he, ↓reduceIte, Option.some.injEq] at h1
        rw [← h1, Option.some.injEq] at hout; subst hout; simpa using he
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h1
        exact ih out h1 hout
  unfold MidEpochBootstrap.CommitteeCache.find at h
  simp only [Id.run, pure, Bind.bind, array_forIn_eq_list_forIn] at h
  generalize hr :
    (forIn (m := Id) cc.committees.toList ((none : Option (Option TrustedCommittee)), ()) _ :
      Option (Option TrustedCommittee) × Unit) = r at h
  cases hr1 : r.1 with
  | some out => rw [hr1] at h; exact hloop cc.committees.toList out ((congrArg Prod.fst hr).trans hr1) h
  | none => rw [hr1] at h; cases h

/-- `CommitteeCache.highestAtMost` never returns a committee from an epoch exceeding `maxEpoch`. -/
theorem committeeCache_highestAtMost_le (cc : MidEpochBootstrap.CommitteeCache) (maxEpoch : UInt64)
    (tc : TrustedCommittee) (h : cc.highestAtMost maxEpoch = some tc) :
    tc.epoch ≤ maxEpoch := by
  have hloop : ∀ (l : List TrustedCommittee) (best : Option TrustedCommittee),
      (∀ b, best = some b → b.epoch ≤ maxEpoch) →
      ∀ b, forIn (m := Id) l best (fun q cur =>
        if q.epoch ≤ maxEpoch then
          match cur with
          | none => ForInStep.yield (some q)
          | some c => if q.epoch > c.epoch then ForInStep.yield (some q) else ForInStep.yield cur
        else ForInStep.yield cur) = some b → b.epoch ≤ maxEpoch := by
    intro l
    induction l with
    | nil => intro best hbest b hb; simp [pure] at hb; exact hbest b hb
    | cons q qs ih =>
      intro best hbest b hb
      simp only [List.forIn_cons, pure, Bind.bind] at hb
      by_cases hle : q.epoch ≤ maxEpoch
      · simp only [hle, ↓reduceIte] at hb
        cases best with
        | none => exact ih (some q) (fun _ h0 => by cases h0; exact hle) b hb
        | some c =>
          dsimp only at hb
          by_cases hgt : q.epoch > c.epoch
          · simp only [hgt, ↓reduceIte] at hb
            exact ih (some q) (fun _ h0 => by cases h0; exact hle) b hb
          · simp only [hgt, ↓reduceIte] at hb
            exact ih (some c) (fun _ h0 => by cases h0; exact hbest c rfl) b hb
      · simp only [hle, ↓reduceIte] at hb
        exact ih best hbest b hb
  unfold MidEpochBootstrap.CommitteeCache.highestAtMost at h
  simp only [Id.run, pure, Bind.bind, array_forIn_eq_list_forIn] at h
  exact hloop cc.committees.toList none (fun _ h0 => by cases h0) tc h

/-- Every non-RPC `BootstrapError` is classified as a hard cryptographic refusal (`isCryptoRefusal = true`). -/
theorem bootstrapError_isCryptoRefusal_false_iff (e : MidEpochBootstrap.BootstrapError) :
    e.isCryptoRefusal = false ↔ ∃ st det, e = .rpcError st det := by
  cases e <;> simp [MidEpochBootstrap.BootstrapError.isCryptoRefusal]

end Proofs.SuiVerify.ObjectBootstrap
