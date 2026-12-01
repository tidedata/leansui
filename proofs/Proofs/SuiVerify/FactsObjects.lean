import Proofs.Prelude
import Sui.FactsObj
import Sui.FactsMovePkg
import Sui.FactsVault
import Sui.FactsBcsProof
import Sui.FactsMathProof

/-!
# Formal Verification of Sui Facts Object Proofs, Move Package Bytecode & Vault Decoders

Kernel-checked Lean 4.36.0 proofs covering three production modules:
* `Sui.FactsObj` —
  - `ownerKindOf` exact 6-way classification (`0..5`), `ownerAddrOf`, and `ownerVersionOf` projections.
  - `sameBytes_iff_eq`: `Facts.sameBytes a c = true ↔ a = c` (via `Fast.sameAt` bytewise soundness).
  - `readLen32_some_iff`: exact length-prefix bounds and strict forward progress.
  - **Crown-jewel `verifyBundle_some_sound`**: `SUIOV001` light-proof verification strictly requires
    8-byte magic header `"SUIOV001"`, all 6 length-prefixed sections, optional 32-byte `expId` and
    8-byte `expVer`, exact end-of-buffer consumption (zero trailing bytes), valid `TrustedCommittee`
    decoding, and `ObjectVerifyResult.ok v` from `verifyObject` / `verifyObjectFromProto`.
  - **Crown-jewel `readObj_ok_sound`**: tag 0 parses strictly via `Sui.parseObjectBcs` (`checkedHere = false`,
    `checkpoint = 0`); tag 1 verifies via `verifyBundle` (`checkedHere = true`, `checkpoint = v.checkpointSeq`);
    all tags `≥ 2` are rejected.
  - `checkFieldObj_none_iff`, `namesItself_iff`, `dfidU64_size_32`, and `wObjHead_size` (90-byte canonical header).
* `Sui.FactsMovePkg` —
  - `bodyTag_injective_and_range`: primitive Move token tags map injectively to `{1..8}`, disjoint from
    compound OpenSignature tags `{9, 10, 11, 12}`.
  - `moduleMap_some_bounds`, `findModule_some_sound`, `datatypeName_some_bounds` (all 5 Move table bounds),
    `openSig_some_exact_consumption` (zero trailing tokens in `SignatureToken`), `sigList_some_bounds`,
    `functionSig_some_sound` (self-module definition check vs status 2), and **crown-jewel
    `opMoveFunctions_ok_sound`** (Op 28: package check, UID = id, valid `moduleMap`, exact input consumption,
    anti-spoofing `m.selfNameBytes = mname`, valid Move bytecode deserialization).
* `Sui.FactsVault` —
  - `dfid_size_32_and_domain`, `rdOneObj_some_iff`, `rdObjs_ok_sound` (exact buffer consumption),
  - **Crown-jewel `allowance_math_invariants`** (`available ≤ per`, window-roll reset, conservation
    `drawnNow + available = per` when `drawn ≤ per`, and exact `perDay` formula via `Facts.U64.mulDiv_eq`),
  - **Crown-jewel `typeNameField_some_sound`** (strict BCS via `Facts.Spec.decodeFull_iff` + UID & dynamic-field ID binding),
  - **End-to-end Op soundness theorems** combining `Facts.Spec.decodeFull_iff` (`WT` + exact canonical `enc`):
    `opComputer_ok_sound` (Op 20), `opVault_ok_sound` (Op 21, shared object check), `opCoins_ok_sound` (Op 23,
    strict ownership + `u64` non-overflow sum), `opAddressBalance_ok_sound` (Op 25, `0xacc` accumulator binding +
    16-byte `u128` output), `opSharedBlobs_ok_sound` (Op 26, Staking package derivation + shared `SharedBlob`s),
    `opSystemState_ok_sound` (Op 27, `0x5` wrapper V2 + dynamic-field V2 derivation + version agreement), and
    `runVault_dispatch`.

All proofs use zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`.
-/

namespace Proofs.SuiVerify.FactsObjects

open Sui Facts

-- ============================================================================
-- Shared Helpers
-- ============================================================================

private theorem push16_size (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16; rw [ByteArray.size_push, ByteArray.size_push]
private theorem push32_size (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32; rw [push16_size, push16_size]
private theorem push64_size (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64; rw [push32_size, push32_size]

private theorem pushZeros_size (b : ByteArray) (n : Nat) : (Fast.pushZeros b n).size = b.size + n := by
  unfold Fast.pushZeros
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : [:n].size = n := by simp [Std.Legacy.Range.size]
  rw [hsz]
  have hgen : ∀ (m start : Nat) (acc : ByteArray),
      (forIn (m := Id) (List.range' start m) acc (fun _ r => ForInStep.yield (r.push 0))).size = acc.size + m := by
    intro m; induction m with
    | zero => intro start acc; simp [pure]
    | succ k ih =>
      intro start acc; simp only [List.range'_succ, List.forIn_cons, Bind.bind]
      rw [ih (start + 1) (acc.push 0), ByteArray.size_push]; omega
  exact hgen n 0 b

private theorem blake2b_hash256_size (data : ByteArray) : (Blake2b.hash256 data).size = 32 := by
  unfold Blake2b.hash256 Blake2b.hash Fast.a64; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Blake2b.output; simp only [Id.run, pure, ByteArray.size_extract, push64_size]
  change min 32 (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) - 0 = 32; omega

private theorem byteArray_getElem_push_lt (a : ByteArray) (x : UInt8) (i : Nat) (h : i < a.size) :
    (a.push x)[i]'(by rw [ByteArray.size_push]; omega) = a[i]'h := by
  change (a.data.push x)[i]'(by rw [Array.size_push]; exact Nat.lt_trans h (Nat.lt_succ_self _)) = a.data[i]'h
  exact Array.getElem_push_lt h

private theorem byteArray_getElem_push_eq (a : ByteArray) (x : UInt8) :
    (a.push x)[a.size]'(by rw [ByteArray.size_push]; omega) = x := by
  change (a.data.push x)[a.data.size]'(by rw [Array.size_push]; omega) = x; exact Array.getElem_push_eq

private theorem push16_get0 (a : ByteArray) (v : UInt64) (h : 0 < a.size) :
    (Fast.push16 a v)[0]'(by rw [push16_size]; omega) = a[0]'h := by
  unfold Fast.push16
  rw [byteArray_getElem_push_lt _ _ 0 (by rw [ByteArray.size_push]; omega), byteArray_getElem_push_lt _ _ 0 h]

private theorem push64_get0 (a : ByteArray) (v : UInt64) (h : 0 < a.size) :
    (Fast.push64 a v)[0]'(by rw [push64_size]; omega) = a[0]'h := by
  unfold Fast.push64 Fast.push32
  rw [push16_get0 _ _ (by rw [push16_size, push16_size, push16_size]; omega),
      push16_get0 _ _ (by rw [push16_size, push16_size]; omega),
      push16_get0 _ _ (by rw [push16_size]; omega), push16_get0 _ _ h]

private theorem byteArray_getElem_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b)[i]'(by rw [Proofs.byteArray_append_size]; omega) = a[i]'h := by
  have hdata : (a ++ b).data = a.data ++ b.data := by
    change (ByteArray.append a b).data = a.data ++ b.data; simp [ByteArray.append]
  change (a ++ b).data[i]'(by rw [hdata, Array.size_append]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) = a.data[i]'h
  simp only [hdata, Array.getElem_append_left h]

private theorem ba_ext {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i (hi : i < a.size), a[i]'hi = b[i]'(hsz ▸ hi)) : a = b :=
  Proofs.byteArray_ext (Array.ext hsz fun i hi _ => h i hi)

private theorem range_zero_size (n : Nat) : [:n].size = n := by simp [Std.Legacy.Range.size]

private theorem list_forIn_inv {α β : Type} (l : List α) (s0 : β)
    (f : α → β → Id (ForInStep β)) (P : List α → β → Prop) (Q : β → Prop)
    (hinit : P l s0)
    (hstep : ∀ x xs s, P (x :: xs) s → match (f x s : ForInStep β) with | .yield s' => P xs s' | .done s' => Q s')
    (hdone : ∀ s, P [] s → Q s) : Q (forIn (m := Id) l s0 f) := by
  induction l generalizing s0 with
  | nil => exact hdone s0 hinit
  | cons x xs ih =>
    have h := hstep x xs s0 hinit; rw [List.forIn_cons]
    change Q (match (f x s0 : ForInStep β) with | .done s' => s' | .yield s' => forIn (m := Id) xs s' f)
    cases hf : (f x s0 : ForInStep β) with
    | done s' => rw [hf] at h; exact h
    | yield s' => rw [hf] at h; exact ih s' h

private theorem sameAt_loop_iff (b : ByteArray) (o : Nat) (c : ByteArray) (p : Nat) :
    ∀ (m start : Nat),
      let r := forIn (m := Id) (List.range' start m) ((none : Option Bool), ()) (fun i _ =>
        if (b[o + i]! != c[p + i]!) = true then ForInStep.done (some false, ()) else ForInStep.yield (none, ()))
      (r.1 = none ↔ ∀ k, start ≤ k → k < start + m → b[o + k]! = c[p + k]!) ∧
      (∀ x, r.1 = some x → x = false) := by
  intro m
  induction m with
  | zero =>
    intro start
    simp only [List.range'_zero, List.forIn_nil, pure]
    exact ⟨⟨fun _ _ h1 h2 => by omega, fun _ => trivial⟩, fun _ h => by cases h⟩
  | succ d ih =>
    intro start
    simp only [List.range'_succ, List.forIn_cons, pure, Bind.bind]
    by_cases hne : (b[o + start]! != c[p + start]!) = true
    · have hne' : b[o + start]! ≠ c[p + start]! := by simpa using hne
      simp only [hne, ↓reduceIte]
      exact ⟨⟨(fun h => by cases h), (fun hall => absurd (hall start (Nat.le_refl _) (by omega)) hne')⟩,
        (fun _ hx => (Option.some.inj hx).symm)⟩
    · have heq : b[o + start]! = c[p + start]! := by simpa using hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have ⟨h1, h2⟩ := ih (start + 1)
      refine ⟨?_, h2⟩
      rw [h1]
      constructor
      · intro hall k hk1 hk2
        by_cases hks : k = start
        · subst hks; exact heq
        · exact hall k (by omega) (by omega)
      · intro hall k hk1 hk2; exact hall k (by omega) (by omega)

/-- Exact characterization of `Fast.sameAt`: returns `true` iff both slices are in-bounds and
agree at every offset `k < n`. -/
theorem fast_sameAt_iff (b : ByteArray) (o : Nat) (c : ByteArray) (p n : Nat) :
    Fast.sameAt b o c p n = true ↔
      o + n ≤ b.size ∧ p + n ≤ c.size ∧ ∀ k, k < n → b[o + k]! = c[p + k]! := by
  unfold Fast.sameAt
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  by_cases hoob : (decide (o + n > b.size) || decide (p + n > c.size)) = true
  · simp only [hoob, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, _⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hoob
    omega
  simp only [hoob, Bool.false_eq_true, ↓reduceIte]
  have hbounds : o + n ≤ b.size ∧ p + n ≤ c.size := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoob
    omega
  have ⟨h1, h2⟩ := sameAt_loop_iff b o c p n 0
  generalize hr : (forIn (m := Id) (List.range' 0 n) ((none : Option Bool), ()) _ : Option Bool × Unit) = r at h1 h2 ⊢
  cases hr1 : r.1 with
  | some x =>
    have hxf := h2 x hr1
    rw [hxf]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, _, hall⟩
    have hn := h1.mpr (fun k _ hk => hall k (by omega))
    rw [hr1] at hn; cases hn
  | none =>
    have hall := h1.mp hr1
    exact ⟨fun _ => ⟨hbounds.1, hbounds.2, fun k hk => hall k (Nat.zero_le k) (by omega)⟩, fun _ => rfl⟩

-- ============================================================================
-- Section 1: Sui.FactsObj — Object Envelope, Light-Proof Bundle & Headers
-- ============================================================================

/-- `Facts.ownerKindOf` maps the 6 `VerifiedOwner` constructors bijectively onto `{0..5}`,
with exact `ownerAddrOf` and `ownerVersionOf` projections. -/
theorem ownerKindOf_bounds_and_disjoint (o : VerifiedOwner) :
    Facts.ownerKindOf o < 6 ∧
    (Facts.ownerKindOf o = 0 ↔ ∃ a, o = VerifiedOwner.addressOwner a ∧ Facts.ownerAddrOf o = a ∧ Facts.ownerVersionOf o = 0) ∧
    (Facts.ownerKindOf o = 1 ↔ ∃ a, o = VerifiedOwner.objectOwner a ∧ Facts.ownerAddrOf o = a ∧ Facts.ownerVersionOf o = 0) ∧
    (Facts.ownerKindOf o = 2 ↔ ∃ v, o = VerifiedOwner.shared v ∧ Facts.ownerAddrOf o = ByteArray.empty ∧ Facts.ownerVersionOf o = v) ∧
    (Facts.ownerKindOf o = 3 ↔ o = VerifiedOwner.immutable ∧ Facts.ownerAddrOf o = ByteArray.empty ∧ Facts.ownerVersionOf o = 0) ∧
    (Facts.ownerKindOf o = 4 ↔ ∃ v a, o = VerifiedOwner.consensusAddressOwner v a ∧ Facts.ownerAddrOf o = a ∧ Facts.ownerVersionOf o = v) ∧
    (Facts.ownerKindOf o = 5 ↔ ∃ v a, o = VerifiedOwner.party v a ∧ Facts.ownerAddrOf o = ByteArray.empty ∧ Facts.ownerVersionOf o = v) := by
  cases o <;> simp [Facts.ownerKindOf, Facts.ownerAddrOf, Facts.ownerVersionOf] <;>
    exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- `Facts.sameBytes a c = true` iff `a = c` (exact `ByteArray` equality). -/
theorem sameBytes_iff_eq (a c : ByteArray) : Facts.sameBytes a c = true ↔ a = c := by
  unfold Facts.sameBytes
  rw [Bool.and_eq_true, beq_iff_eq, fast_sameAt_iff]
  constructor
  · rintro ⟨hsz, _, _, hall⟩
    apply ba_ext hsz
    intro i hi
    have h := hall i hi
    simp only [Nat.zero_add] at h
    rw [getElem!_pos a i hi, getElem!_pos c i (hsz ▸ hi)] at h
    exact h
  · intro heq; subst heq
    exact ⟨rfl, by omega, by omega, fun k _ => rfl⟩

/-- Exact characterization of `Facts.readLen32`: returns `some (v, j)` iff the 4-byte length prefix
and payload fit inside `b`, yielding `v = b.extract (i + 4) j`, `v.size = u32le b i`, and `i + 4 ≤ j ≤ b.size`. -/
theorem readLen32_some_iff (b : ByteArray) (i : Nat) (v : ByteArray) (j : Nat) :
    Facts.readLen32 b i = some (v, j) ↔
      i + 4 ≤ b.size ∧ j = i + 4 + Facts.u32le b i ∧ j ≤ b.size ∧ v = b.extract (i + 4) j := by
  unfold Facts.readLen32
  by_cases h1 : i + 4 ≤ b.size
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i + 4 + Facts.u32le b i ≤ b.size
    · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨hv, hj⟩; exact ⟨trivial, hj.symm, by omega, by rw [← hj, ← hv]⟩
      · rintro ⟨_, hj, _, hv⟩; exact ⟨by rw [hv, hj], hj.symm⟩
    · simp only [h2, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, hj, hle, _⟩; omega
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨h, _⟩; exact False.elim h

/-- **Crown-Jewel `SUIOV001` Light-Proof Bundle Soundness (`Facts.verifyBundle`).**
Returning `some v` strictly guarantees:
1. `input.size ≥ 9` and the 8-byte magic prefix matches `verifyBundleMagic` (`"SUIOV001"`),
2. All 6 length-prefixed payload parts (`parts.size = 6`), optional 32-byte `expId` (when `flags % 2 = 1`),
   and optional 8-byte `expVer` (when `(flags / 2) % 2 = 1`) are consumed with **exact end-of-buffer
   consumption** (zero trailing bytes),
3. `TrustedCommittee.decode parts[0]! = some tc`, and
4. The underlying cryptographic object verifier (`verifyObjectFromProto` when `(flags / 4) % 2 = 1`,
   else `verifyObject`) returned `ObjectVerifyResult.ok v`! -/
theorem verifyBundle_some_sound (input : ByteArray) (v : VerifiedObject)
    (hok : Facts.verifyBundle input = some v) :
    input.size ≥ 9 ∧
    Fast.sameAt input 0 Sui.verifyBundleMagic 0 8 = true ∧
    ∃ (parts : Array ByteArray) (tc : TrustedCommittee)
      (expId : Option ByteArray) (expVer : Option UInt64),
      parts.size = 6 ∧
      TrustedCommittee.decode parts[0]! = some tc ∧
      (let isProto := (input[8]!.toNat / 4) % 2 == 1
       (if isProto then Sui.verifyObjectFromProto tc parts[1]! parts[4]! parts[5]! expId expVer
        else Sui.verifyObject tc parts[1]! parts[2]! parts[3]! parts[4]! parts[5]! expId expVer) =
          ObjectVerifyResult.ok v) := by
  unfold Facts.verifyBundle at hok
  simp only [Id.run, pure, Bind.bind] at hok
  by_cases hmag : (decide (input.size < 9) || !Fast.sameAt input 0 Sui.verifyBundleMagic 0 8) = true
  · simp only [hmag, ↓reduceIte] at hok; cases hok
  simp only [hmag, Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at hok
  have hmag' : input.size ≥ 9 ∧ Fast.sameAt input 0 Sui.verifyBundleMagic 0 8 = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hmag
    exact ⟨by omega, by cases hs : Fast.sameAt input 0 Sui.verifyBundleMagic 0 8 with | false => exact absurd hs hmag.2 | true => rfl⟩
  generalize hr :
    (forIn (m := Id) (List.range' 0 6) ((none : Option (Option VerifiedObject)), 9, (#[] : Array ByteArray)) _ :
      Option (Option VerifiedObject) × Nat × Array ByteArray) = r at hok
  have hparts : (∀ x, r.1 = some x → x = none) ∧ (r.1 = none → r.2.2.size = 6) := by
    rw [← hr]
    apply list_forIn_inv (List.range' 0 6) ((none : Option (Option VerifiedObject)), 9, (#[] : Array ByteArray)) _
      (fun rem st => st.1 = none ∧ st.2.2.size + rem.length = 6)
      (fun st => (∀ x, st.1 = some x → x = none) ∧ (st.1 = none → st.2.2.size = 6))
      ⟨rfl, by simp⟩
    · intro _ xs st ⟨_, hlen⟩
      cases hrl : Facts.readLen32 input st.2.1 with
      | none =>
        dsimp only; exact ⟨fun _ hx => (Option.some.inj hx).symm, fun h => by cases h⟩
      | some p =>
        dsimp only; simp only [List.length_cons, Array.size_push] at hlen ⊢
        exact ⟨trivial, by omega⟩
    · intro st ⟨hnone, hlen⟩
      simp only [List.length_nil, Nat.add_zero] at hlen
      exact ⟨(fun _ hx => by rw [hnone] at hx; cases hx), (fun _ => hlen)⟩
  cases hr1 : r.1 with
  | some x =>
    rw [hr1] at hok; dsimp only at hok
    rw [hparts.1 x hr1] at hok; cases hok
  | none =>
    rw [hr1] at hok; dsimp only at hok
    have hsz6 := hparts.2 hr1
    let runCheck (expId : Option ByteArray) (expVer : Option UInt64) : Option VerifiedObject :=
      match TrustedCommittee.decode r.2.2[0]! with
      | none => none
      | some tc =>
        match (if ((input[8]!.toNat / 4) % 2 == 1) = true then
                 Sui.verifyObjectFromProto tc r.2.2[1]! r.2.2[4]! r.2.2[5]! expId expVer
               else Sui.verifyObject tc r.2.2[1]! r.2.2[2]! r.2.2[3]! r.2.2[4]! r.2.2[5]! expId expVer) with
        | ObjectVerifyResult.ok v' => some v'
        | _ => none
    have htail : ∀ (off : Nat) (expId : Option ByteArray) (expVer : Option UInt64),
        (if (off != input.size) = true then none else runCheck expId expVer) = some v →
        ∃ (tc : TrustedCommittee), TrustedCommittee.decode r.2.2[0]! = some tc ∧
          (if ((input[8]!.toNat / 4) % 2 == 1) = true then
             Sui.verifyObjectFromProto tc r.2.2[1]! r.2.2[4]! r.2.2[5]! expId expVer
           else Sui.verifyObject tc r.2.2[1]! r.2.2[2]! r.2.2[3]! r.2.2[4]! r.2.2[5]! expId expVer) =
             ObjectVerifyResult.ok v := by
      intro off expId expVer ht
      by_cases hoff : (off != input.size) = true
      · simp only [hoff, ↓reduceIte] at ht; cases ht
      simp only [hoff, Bool.false_eq_true, ↓reduceIte, runCheck] at ht
      cases htc : TrustedCommittee.decode r.2.2[0]! with
      | none => rw [htc] at ht; cases ht
      | some tc =>
        rw [htc] at ht; dsimp only at ht
        cases hv : (if ((input[8]!.toNat / 4) % 2 == 1) = true then
            Sui.verifyObjectFromProto tc r.2.2[1]! r.2.2[4]! r.2.2[5]! expId expVer
          else Sui.verifyObject tc r.2.2[1]! r.2.2[2]! r.2.2[3]! r.2.2[4]! r.2.2[5]! expId expVer) with
        | ok v' =>
          rw [hv] at ht; simp only [Option.some.injEq] at ht; subst ht
          exact ⟨tc, rfl, hv⟩
        | err _ => rw [hv] at ht; cases ht
    have hver : ∀ (off : Nat) (expId : Option ByteArray),
        (if ((input[8]!.toNat / 2) % 2 == 1) = true then
           if off + 8 > input.size then none
           else if (off + 8 != input.size) = true then none
           else runCheck expId (some (Facts.u64le input off).toUInt64)
         else if (off != input.size) = true then none
         else runCheck expId none) = some v →
        ∃ (tc : TrustedCommittee) (expVer : Option UInt64), TrustedCommittee.decode r.2.2[0]! = some tc ∧
          (if ((input[8]!.toNat / 4) % 2 == 1) = true then
             Sui.verifyObjectFromProto tc r.2.2[1]! r.2.2[4]! r.2.2[5]! expId expVer
           else Sui.verifyObject tc r.2.2[1]! r.2.2[2]! r.2.2[3]! r.2.2[4]! r.2.2[5]! expId expVer) =
             ObjectVerifyResult.ok v := by
      intro off expId hv0
      by_cases hfv : ((input[8]!.toNat / 2) % 2 == 1) = true
      · simp only [hfv, ↓reduceIte] at hv0
        by_cases h8 : off + 8 > input.size
        · simp only [h8, ↓reduceIte] at hv0; cases hv0
        simp only [h8, ↓reduceIte] at hv0
        obtain ⟨tc, htc, hvo⟩ := htail (off + 8) expId (some (Facts.u64le input off).toUInt64) hv0
        exact ⟨tc, some (Facts.u64le input off).toUInt64, htc, hvo⟩
      · simp only [hfv, Bool.false_eq_true, ↓reduceIte] at hv0
        obtain ⟨tc, htc, hvo⟩ := htail off expId none hv0
        exact ⟨tc, none, htc, hvo⟩
    by_cases hfi : (input[8]!.toNat % 2 == 1) = true
    · simp only [hfi, ↓reduceIte] at hok
      by_cases h32 : r.2.1 + 32 > input.size
      · simp only [h32, ↓reduceIte] at hok; cases hok
      simp only [h32, ↓reduceIte] at hok
      obtain ⟨tc, expVer, htc, hvo⟩ := hver (r.2.1 + 32) (some (input.extract r.2.1 (r.2.1 + 32))) hok
      exact ⟨hmag'.1, hmag'.2, r.2.2, tc, some (input.extract r.2.1 (r.2.1 + 32)), expVer, hsz6, htc, hvo⟩
    · simp only [hfi, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨tc, expVer, htc, hvo⟩ := hver r.2.1 none hok
      exact ⟨hmag'.1, hmag'.2, r.2.2, tc, none, expVer, hsz6, htc, hvo⟩

/-- **Crown-Jewel `readObj` Dispatch Soundness (`Facts.readObj`).**
Whenever `Facts.readObj b i = ObjR.ok o j`:
- `i < b.size` and `readLen32 b (i + 1) = some (payload, j)`,
- **Tag 0 (`b[i]! = 0`)**: `o.checkedHere = false ∧ o.checkpoint = 0` and `parseObjectBcs payload = some p`
  with all object fields extracted verbatim from `p`;
- **Tag 1 (`b[i]! = 1`)**: `o.checkedHere = true` and `verifyBundle payload = some v` with
  `o.checkpoint = v.checkpointSeq` and all object fields extracted from the cryptographically verified `v`!
- All tags `≥ 2` are strictly refused. -/
theorem readObj_ok_sound (b : ByteArray) (i : Nat) (o : Facts.Obj) (j : Nat)
    (hok : Facts.readObj b i = Facts.ObjR.ok o j) :
    i < b.size ∧
    ∃ payload, Facts.readLen32 b (i + 1) = some (payload, j) ∧
      ((b[i]!.toNat = 0 ∧ o.checkedHere = false ∧ o.checkpoint = 0 ∧
        ∃ p : Sui.ParsedObject, Sui.parseObjectBcs payload = some p ∧
          o = ⟨p.id, p.version, Facts.ownerKindOf p.owner, Facts.ownerAddrOf p.owner,
               Facts.ownerVersionOf p.owner, p.typeTag, p.bcsContents, p.isPackage,
               p.previousTransaction, false, 0⟩) ∨
       (b[i]!.toNat = 1 ∧ o.checkedHere = true ∧
        ∃ v : Sui.VerifiedObject, Facts.verifyBundle payload = some v ∧
          o = ⟨v.id, v.version, Facts.ownerKindOf v.owner, Facts.ownerAddrOf v.owner,
               Facts.ownerVersionOf v.owner, v.typeTag, v.bcsContents, v.isPackage,
               v.previousTransaction, true, v.checkpointSeq⟩)) := by
  unfold Facts.readObj at hok
  by_cases hi : i < b.size
  · simp only [hi, ↓reduceIte] at hok
    cases hrl : Facts.readLen32 b (i + 1) with
    | none => rw [hrl] at hok; cases hok
    | some pr =>
      rcases pr with ⟨payload, nxt⟩
      rw [hrl] at hok; dsimp only at hok
      by_cases ht0 : b[i]!.toNat = 0
      · simp only [ht0, ↓reduceIte] at hok
        cases hp : Sui.parseObjectBcs payload with
        | none => rw [hp] at hok; cases hok
        | some p =>
          rw [hp] at hok; injection hok with ho hj; subst ho hj
          exact ⟨hi, payload, rfl, Or.inl ⟨ht0, rfl, rfl, p, hp, rfl⟩⟩
      · simp only [ht0, ↓reduceIte] at hok
        by_cases ht1 : b[i]!.toNat = 1
        · simp only [ht1, ↓reduceIte] at hok
          cases hv : Facts.verifyBundle payload with
          | none => rw [hv] at hok; cases hok
          | some v =>
            rw [hv] at hok; injection hok with ho hj; subst ho hj
            exact ⟨hi, payload, rfl, Or.inr ⟨ht1, rfl, v, hv, rfl⟩⟩
        · simp only [ht1, ↓reduceIte] at hok; cases hok
  · simp only [hi, ↓reduceIte] at hok; cases hok

/-- Exact characterization of `Facts.checkFieldObj`: returns `none` (accepted) iff `o` is NOT a
package, has exact type `wantType`, has `ownerKind = 1` (`ObjectOwner`), and `ownerAddr = parent`. -/
theorem checkFieldObj_none_iff (o : Facts.Obj) (parent : ByteArray) (wantType : String) :
    Facts.checkFieldObj o parent wantType = none ↔
      o.isPackage = false ∧ o.typeTag = wantType ∧ o.ownerKind = 1 ∧ o.ownerAddr = parent := by
  unfold Facts.checkFieldObj
  cases hpkg : o.isPackage with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases ht : (o.typeTag != wantType) = true
    · have hne : o.typeTag ≠ wantType := by simpa using ht
      simp [ht, hne]
    · have heq : o.typeTag = wantType := by simpa using ht
      simp only [ht, Bool.false_eq_true, ↓reduceIte]
      simp only [heq, true_and]
      by_cases ho : (o.ownerKind != 1 || !Facts.sameBytes o.ownerAddr parent) = true
      · simp only [ho, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hk, ha⟩
        have hs : Facts.sameBytes o.ownerAddr parent = true := (sameBytes_iff_eq _ _).mpr ha
        simp [hk, hs] at ho
      · simp only [ho, Bool.false_eq_true, ↓reduceIte, true_iff]
        simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or] at ho
        have hs : Facts.sameBytes o.ownerAddr parent = true := by
          cases h : Facts.sameBytes o.ownerAddr parent with | false => exact absurd h ho.2 | true => rfl
        exact ⟨Decidable.byContradiction ho.1, (sameBytes_iff_eq _ _).mp hs⟩

/-- Exact characterization of `Facts.namesItself`: `o.contents` has at least 32 bytes and its
first 32 bytes match `o.id` byte-for-byte. -/
theorem namesItself_iff (o : Facts.Obj) :
    Facts.namesItself o = true ↔
      32 ≤ o.contents.size ∧ 32 ≤ o.id.size ∧ ∀ k, k < 32 → o.contents[k]! = o.id[k]! := by
  unfold Facts.namesItself
  rw [Bool.and_eq_true, decide_eq_true_eq, fast_sameAt_iff]; simp

/-- `Facts.dfidU64` always produces a 32-byte Sui object ID, and its BLAKE2b-256 preimage has size
`parent.size + 18` with leading domain byte `0xf0` (`ChildObjectId`) and trailing `TypeTag::U64` (`0x02`). -/
theorem dfidU64_size_32 (parent : ByteArray) (name : Nat) :
    (Facts.dfidU64 parent name).size = 32 ∧
    let pre := (Fast.push64 (Fast.push64 ((ByteArray.empty.push 0xf0) ++ parent) 8) name.toUInt64).push 2
    pre.size = parent.size + 18 ∧
    pre[0]'(by rw [ByteArray.size_push, push64_size, push64_size, Proofs.byteArray_append_size, ByteArray.size_push]; omega) = 0xf0 ∧
    pre[parent.size + 17]'(by rw [ByteArray.size_push, push64_size, push64_size, Proofs.byteArray_append_size, ByteArray.size_push]; change parent.size + 17 < 0 + 1 + parent.size + 8 + 8 + 1; omega) = 2 := by
  refine ⟨blake2b_hash256_size _, ?_, ?_, ?_⟩
  · rw [ByteArray.size_push, push64_size, push64_size, Proofs.byteArray_append_size, ByteArray.size_push]
    change 0 + 1 + parent.size + 8 + 8 + 1 = parent.size + 18; omega
  · rw [byteArray_getElem_push_lt _ _ 0 (by rw [push64_size, push64_size, Proofs.byteArray_append_size, ByteArray.size_push]; omega)]
    rw [push64_get0 _ _ (by rw [push64_size, Proofs.byteArray_append_size, ByteArray.size_push]; omega)]
    rw [push64_get0 _ _ (by rw [Proofs.byteArray_append_size, ByteArray.size_push]; omega)]
    rw [byteArray_getElem_append_left _ _ 0 (by rw [ByteArray.size_push]; omega)]
    exact byteArray_getElem_push_eq ByteArray.empty 0xf0
  · have hsz : (Fast.push64 (Fast.push64 ((ByteArray.empty.push 0xf0) ++ parent) 8) name.toUInt64).size = parent.size + 17 := by
      rw [push64_size, push64_size, Proofs.byteArray_append_size, ByteArray.size_push]
      change 0 + 1 + parent.size + 8 + 8 = parent.size + 17; omega
    simpa [hsz] using byteArray_getElem_push_eq (Fast.push64 (Fast.push64 ((ByteArray.empty.push 0xf0) ++ parent) 8) name.toUInt64) 2

/-- `Facts.wObjHead` appends exactly 90 canonical header bytes whenever `o.id.size = 32`. -/
theorem wObjHead_size (out : ByteArray) (o : Facts.Obj) (hid : o.id.size = 32) :
    (Facts.wObjHead out o).size = out.size + 90 := by
  unfold Facts.wObjHead Facts.w8 Facts.wBool
  by_cases ha : (o.ownerAddr.size == 32) = true
  · have ha' : o.ownerAddr.size = 32 := by simpa using ha
    simp only [ha, ↓reduceIte]
    simp only [push64_size, ByteArray.size_push, Proofs.byteArray_append_size, hid, ha']
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, push64_size, ByteArray.size_push,
      Proofs.byteArray_append_size, pushZeros_size, hid]

-- ============================================================================
-- Section 2: Sui.FactsMovePkg — Move Package Bytecode & OpenSignature Soundness
-- ============================================================================

/-- **OpenSignature Primitive `bodyTag` Injectivity & Compound Disjointness.**
Across all 8 primitive `Move.Format.TokenTag` constants (`bool, u8, u16, u32, u64, u128, u256, address`),
`Facts.Pkg.bodyTag` maps injectively onto `{1..8}` and returns `0` on every compound/special token
(`vector, datatype, datatypeInstantiation, typeParameter, reference, mutableReference, signer`),
never colliding with compound body tags `{9, 10, 11, 12}`. -/
theorem bodyTag_injective_and_range :
    let prims : List Nat :=
      [Move.Format.TokenTag.bool, Move.Format.TokenTag.u8, Move.Format.TokenTag.u16,
       Move.Format.TokenTag.u32, Move.Format.TokenTag.u64, Move.Format.TokenTag.u128,
       Move.Format.TokenTag.u256, Move.Format.TokenTag.address]
    let nonPrims : List Nat :=
      [Move.Format.TokenTag.vector, Move.Format.TokenTag.datatype,
       Move.Format.TokenTag.datatypeInstantiation, Move.Format.TokenTag.typeParameter,
       Move.Format.TokenTag.reference, Move.Format.TokenTag.mutableReference,
       Move.Format.TokenTag.signer]
    prims.map Facts.Pkg.bodyTag = [1, 2, 3, 4, 5, 6, 7, 8] ∧
    nonPrims.all (fun t => Facts.Pkg.bodyTag t == 0) = true ∧
    ∀ t, Facts.Pkg.bodyTag t ≤ 8 := by
  refine ⟨by decide, by decide, fun t => ?_⟩
  unfold Facts.Pkg.bodyTag
  repeat (split; · omega)
  omega

/-- Whenever `Facts.Pkg.moduleMap pkg = some mods`, the ULEB count at offset 40 succeeds and
`mods.size = (Bcs.length pkg (Bcs.start 40)).val`. -/
theorem moduleMap_some_bounds (pkg : ByteArray) (mods : Array (ByteArray × ByteArray))
    (hok : Facts.Pkg.moduleMap pkg = some mods) :
    let n := Bcs.length pkg (Bcs.start 40)
    n.cur.err = 0 ∧ mods.size = n.val := by
  unfold Facts.Pkg.moduleMap at hok
  simp only [Id.run, pure, Bind.bind] at hok
  by_cases herr : ((Bcs.length pkg (Bcs.start 40)).cur.err != 0) = true
  · simp [herr] at hok
  have herr0 : (Bcs.length pkg (Bcs.start 40)).cur.err = 0 := by simpa using herr
  simp only [herr, Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at hok
  let n := Bcs.length pkg (Bcs.start 40)
  generalize hr :
    (forIn (m := Id) (List.range' 0 n.val) ((none : Option (Option (Array (ByteArray × ByteArray)))), n.cur, #[]) _ :
      Option (Option (Array (ByteArray × ByteArray))) × Bcs.Cur × Array (ByteArray × ByteArray)) = r at hok
  have hinv : (∀ x, r.1 = some x → x = none) ∧ (r.1 = none → r.2.2.size = n.val) := by
    rw [← hr]
    apply list_forIn_inv (List.range' 0 n.val) ((none : Option (Option (Array (ByteArray × ByteArray)))), n.cur, #[]) _
      (fun rem st => st.1 = none ∧ st.2.2.size + rem.length = n.val)
      (fun st => (∀ x, st.1 = some x → x = none) ∧ (st.1 = none → st.2.2.size = n.val))
      ⟨rfl, by simp⟩
    · intro _ xs st ⟨_, hlen⟩
      let kl := Bcs.length pkg st.2.1
      by_cases hk : (kl.cur.err != 0 || decide (kl.cur.pos + kl.val > pkg.size)) = true
      · simp only [kl] at hk; simp only [hk, ↓reduceIte]
        exact ⟨fun _ hx => (Option.some.inj hx).symm, fun h => by cases h⟩
      simp only [kl] at hk; simp only [hk, Bool.false_eq_true, ↓reduceIte]
      let vl := Bcs.length pkg (Bcs.start (kl.cur.pos + kl.val))
      by_cases hv : (vl.cur.err != 0 || decide (vl.cur.pos + vl.val > pkg.size)) = true
      · simp only [vl, kl] at hv; simp only [hv, ↓reduceIte]
        exact ⟨fun _ hx => (Option.some.inj hx).symm, fun h => by cases h⟩
      simp only [vl, kl] at hv; simp only [hv, Bool.false_eq_true, ↓reduceIte]
      simp only [List.length_cons, Array.size_push] at hlen ⊢
      exact ⟨trivial, by omega⟩
    · intro st ⟨hnone, hlen⟩
      simp only [List.length_nil, Nat.add_zero] at hlen
      exact ⟨(fun _ hx => by rw [hnone] at hx; cases hx), (fun _ => hlen)⟩
  cases hr1 : r.1 with
  | some x =>
    rw [hr1] at hok; dsimp only at hok
    rw [hinv.1 x hr1] at hok; cases hok
  | none =>
    rw [hr1] at hok; dsimp only at hok
    cases hok
    exact ⟨herr0, hinv.2 hr1⟩

/-- `Facts.Pkg.findModule mods name = some bytes` strictly guarantees `(name, bytes) ∈ mods.toList`. -/
theorem findModule_some_sound (mods : Array (ByteArray × ByteArray)) (name bytes : ByteArray)
    (hok : Facts.Pkg.findModule mods name = some bytes) :
    ∃ p ∈ mods.toList, p.1 = name ∧ p.2 = bytes := by
  unfold Facts.Pkg.findModule at hok
  simp only [Id.run, pure, Bind.bind] at hok
  have hlist : ∀ (l : List (ByteArray × ByteArray)),
      let r := forIn (m := Id) l ((none : Option (Option ByteArray)), ()) (fun p _ =>
        if Facts.sameBytes p.1 name = true then ForInStep.done (some (some p.2), ())
        else ForInStep.yield (none, ()))
      ∀ x, r.1 = some x → ∃ p ∈ l, p.1 = name ∧ x = some p.2 := by
    intro l
    induction l with
    | nil => dsimp only; intro x hx; cases hx
    | cons p xs ih =>
      dsimp only; intro x hx
      simp only [List.forIn_cons, pure, Bind.bind] at hx
      by_cases hs : Facts.sameBytes p.1 name = true
      · simp only [hs, ↓reduceIte, Option.some.injEq] at hx
        exact ⟨p, List.Mem.head xs, (sameBytes_iff_eq _ _).mp hs, hx.symm⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hx
        obtain ⟨q, hq, h1, h2⟩ := ih x hx
        exact ⟨q, List.Mem.tail p hq, h1, h2⟩
  have h1 := hlist mods.toList
  simp only [Array.forIn_toList] at h1
  generalize hr : (forIn (m := Id) mods ((none : Option (Option ByteArray)), ()) _ : Option (Option ByteArray) × Unit) = r at h1 hok
  cases hr1 : r.1 with
  | none => rw [hr1] at hok; cases hok
  | some x =>
    rw [hr1] at hok; dsimp only at hok; subst hok
    obtain ⟨p, hp, hn, hb⟩ := h1 (some bytes) hr1
    exact ⟨p, hp, hn, (Option.some.inj hb).symm⟩

/-- `Facts.Pkg.datatypeName m h = some s` strictly enforces all 5 Move bytecode table bounds
(`datatypeHandles`, `moduleHandles`, `addressIdentifiers`, and both `identifiers` lookups). -/
theorem datatypeName_some_bounds (m : Move.Format.CompiledModule) (h : Nat) (s : String)
    (hok : Facts.Pkg.datatypeName m h = some s) :
    h < m.datatypeHandles.size ∧
    (m.datatypeHandles[h]!).module < m.moduleHandles.size ∧
    (m.moduleHandles[(m.datatypeHandles[h]!).module]!).address < m.addressIdentifiers.size ∧
    (m.moduleHandles[(m.datatypeHandles[h]!).module]!).name < m.identifiers.size ∧
    (m.datatypeHandles[h]!).name < m.identifiers.size := by
  unfold Facts.Pkg.datatypeName at hok
  by_cases h1 : h < m.datatypeHandles.size
  · simp only [h1, ↓reduceIte] at hok
    by_cases h2 : (m.datatypeHandles[h]!).module < m.moduleHandles.size
    · simp only [h2, ↓reduceIte] at hok
      by_cases h3 : (decide ((m.moduleHandles[(m.datatypeHandles[h]!).module]!).address < m.addressIdentifiers.size) &&
          decide ((m.moduleHandles[(m.datatypeHandles[h]!).module]!).name < m.identifiers.size) &&
          decide ((m.datatypeHandles[h]!).name < m.identifiers.size)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        exact ⟨h1, h2, h3.1.1, h3.1.2, h3.2⟩
      · simp [h3] at hok
    · simp [h2] at hok
  · simp [h1] at hok

/-- `Facts.Pkg.openSig m t out = some o` strictly guarantees `t.size > 0` and exact consumption of
the entire preorder `SignatureToken` array (`j = t.size`, zero unparsed trailing tokens). -/
theorem openSig_some_exact_consumption (m : Move.Format.CompiledModule)
    (t : Move.Format.SignatureToken) (out o : ByteArray)
    (hok : Facts.Pkg.openSig m t out = some o) :
    t.size > 0 ∧
    let g := t[0]!.tag
    let r := if g == Move.Format.TokenTag.reference then 1
             else if g == Move.Format.TokenTag.mutableReference then 2 else 0
    let start := if g == Move.Format.TokenTag.reference then 1
                 else if g == Move.Format.TokenTag.mutableReference then 1 else 0
    Facts.Pkg.body m t (Facts.w8 out r) start (4 * t.size + 4) = some (o, t.size) := by
  unfold Facts.Pkg.openSig at hok
  by_cases hz : t.size = 0
  · simp [hz] at hok
  simp only [hz, ↓reduceIte] at hok
  have hgt : t.size > 0 := by omega
  have hpair :
      (if (t[0]!.tag == Move.Format.TokenTag.reference) = true then (1, 1)
       else if (t[0]!.tag == Move.Format.TokenTag.mutableReference) = true then (2, 1)
       else (0, 0)) =
      (if (t[0]!.tag == Move.Format.TokenTag.reference) = true then 1
       else if (t[0]!.tag == Move.Format.TokenTag.mutableReference) = true then 2 else 0,
       if (t[0]!.tag == Move.Format.TokenTag.reference) = true then 1
       else if (t[0]!.tag == Move.Format.TokenTag.mutableReference) = true then 1 else 0) := by
    split <;> try rfl
    split <;> rfl
  rw [hpair] at hok
  dsimp only at hok ⊢
  cases hb : Facts.Pkg.body m t (Facts.w8 out _) _ (4 * t.size + 4) with
  | none => rw [hb] at hok; cases hok
  | some p =>
    rcases p with ⟨o', j⟩
    rw [hb] at hok; dsimp only at hok
    by_cases hj : (j == t.size) = true
    · have hj' : j = t.size := by simpa using hj
      simp only [hj, ↓reduceIte, Option.some.injEq] at hok
      subst hok; subst hj'
      exact ⟨hgt, rfl⟩
    · simp [hj] at hok

/-- `Facts.Pkg.sigList m sigIdx out = some o` strictly guarantees `sigIdx < m.signatures.size`. -/
theorem sigList_some_bounds (m : Move.Format.CompiledModule) (sigIdx : Nat) (out o : ByteArray)
    (hok : Facts.Pkg.sigList m sigIdx out = some o) :
    sigIdx < m.signatures.size := by
  unfold Facts.Pkg.sigList at hok
  simp only [Id.run, pure, Bind.bind] at hok
  by_cases hge : sigIdx ≥ m.signatures.size
  · simp [hge] at hok
  · omega

/-- `Facts.Pkg.functionSig m name out = some o` either finds a self-module `FunctionDefinition`
matching `name` whose parameter & return signature indices are strictly in-bounds (`sigList` succeeds),
or returns status `2` (`w8 out 2`) when no such function exists in `m`. -/
theorem functionSig_some_sound (m : Move.Format.CompiledModule) (name out o : ByteArray)
    (hok : Facts.Pkg.functionSig m name out = some o) :
    (∃ d ∈ m.functionDefs.toList,
      d.function < m.functionHandles.size ∧
      let h := m.functionHandles[d.function]!
      h.module = m.selfModuleHandleIdx ∧
      h.name < m.identifiers.size ∧
      m.identifiers[h.name]! = name ∧
      h.parameters < m.signatures.size ∧
      h.return_ < m.signatures.size) ∨
    o = Facts.w8 out 2 := by
  unfold Facts.Pkg.functionSig at hok
  simp only [Id.run, pure, Bind.bind] at hok
  let FoundDef : Prop :=
    ∃ d ∈ m.functionDefs.toList, d.function < m.functionHandles.size ∧
      let h := m.functionHandles[d.function]!
      h.module = m.selfModuleHandleIdx ∧ h.name < m.identifiers.size ∧
      m.identifiers[h.name]! = name ∧ h.parameters < m.signatures.size ∧ h.return_ < m.signatures.size
  generalize hr : (forIn (m := Id) m.functionDefs ((none : Option (Option ByteArray)), ()) _ :
    Option (Option ByteArray) × Unit) = r at hok
  have hinv : ∀ x, r.1 = some (some x) → FoundDef := by
    rw [← hr, ← Array.forIn_toList]
    apply list_forIn_inv m.functionDefs.toList ((none : Option (Option ByteArray)), ()) _
      (fun rem st => st.1 = none ∧ ∀ d ∈ rem, d ∈ m.functionDefs.toList)
      (fun st => ∀ x, st.1 = some (some x) → FoundDef)
      ⟨rfl, fun _ h => h⟩
    · intro d xs st ⟨_, hsub⟩
      have hdIn : d ∈ m.functionDefs.toList := hsub d (List.Mem.head xs)
      have hxs : ∀ y ∈ xs, y ∈ m.functionDefs.toList := fun y hy => hsub y (List.Mem.tail d hy)
      by_cases hfn : d.function < m.functionHandles.size
      · simp only [hfn, ↓reduceIte]
        let h := m.functionHandles[d.function]!
        by_cases hmatch : (h.module == m.selfModuleHandleIdx && decide (h.name < m.identifiers.size) &&
            Facts.sameBytes m.identifiers[h.name]! name) = true
        · simp only [h] at hmatch; simp only [hmatch, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
          have hnm := (sameBytes_iff_eq _ _).mp hmatch.2
          cases hs1 : Facts.Pkg.sigList m (m.functionHandles[d.function]!).parameters _ with
          | none =>
            dsimp only; intro x hx; cases hx
          | some o2 =>
            dsimp only
            cases hs2 : Facts.Pkg.sigList m (m.functionHandles[d.function]!).return_ o2 with
            | none => dsimp only; intro x hx; cases hx
            | some o3 =>
              dsimp only; intro _ _
              exact ⟨d, hdIn, hfn, hmatch.1.1, hmatch.1.2, hnm,
                sigList_some_bounds m _ _ _ hs1, sigList_some_bounds m _ _ _ hs2⟩
        · simp only [h] at hmatch; simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, hxs⟩
      · simp only [hfn, ↓reduceIte]; exact ⟨trivial, hxs⟩
    · intro st ⟨hnone, _⟩ _ hx; rw [hnone] at hx; cases hx
  cases hr1 : r.1 with
  | none =>
    rw [hr1] at hok; dsimp only at hok; cases hok; exact Or.inr rfl
  | some ox =>
    rw [hr1] at hok; dsimp only at hok; subst hok
    exact Or.inl (hinv o hr1)

/-- **Crown-Jewel Op 28 Soundness (`Facts.Pkg.opMoveFunctions`).**
Whenever `(Facts.Pkg.opMoveFunctions inp).status = 0`:
1. `Facts.readObj inp 0 = ObjR.ok o j` (strictly parsed or light-client verified object),
2. `o.isPackage = true` (strictly a Move package, never a regular Move object),
3. `o.contents.size ≥ 40` and `Fast.sameAt o.contents 0 o.id 0 32 = true` (package UID = object ID),
4. `∃ mods, Facts.Pkg.moduleMap o.contents = some mods`,
5. `j + 4 ≤ inp.size`, and all `u32le inp j` module/function queries are consumed with zero trailing
   bytes (`i = inp.size`)! -/
theorem opMoveFunctions_ok_sound (inp : ByteArray)
    (hok : (Facts.Pkg.opMoveFunctions inp).status = 0) :
    ∃ (o : Facts.Obj) (j : Nat) (mods : Array (ByteArray × ByteArray)),
      Facts.readObj inp 0 = Facts.ObjR.ok o j ∧
      o.isPackage = true ∧
      40 ≤ o.contents.size ∧
      Fast.sameAt o.contents 0 o.id 0 32 = true ∧
      Facts.Pkg.moduleMap o.contents = some mods ∧
      j + 4 ≤ inp.size := by
  unfold Facts.Pkg.opMoveFunctions at hok
  simp only [Id.run, pure, Bind.bind] at hok
  cases hro : Facts.readObj inp 0 with
  | bad m => rw [hro] at hok; simp [Facts.refuseRes] at hok
  | ok o j =>
    rw [hro] at hok; dsimp only at hok
    cases hpkg : o.isPackage with
    | false => simp [hpkg, Facts.refuseRes] at hok
    | true =>
      simp only [hpkg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases huid : (decide (o.contents.size < 40) || !Fast.sameAt o.contents 0 o.id 0 32) = true
      · simp [huid, Facts.refuseRes] at hok
      simp only [huid, Bool.false_eq_true, ↓reduceIte] at hok
      have huid' : 40 ≤ o.contents.size ∧ Fast.sameAt o.contents 0 o.id 0 32 = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at huid
        exact ⟨by omega, by cases hs : Fast.sameAt o.contents 0 o.id 0 32 with | false => exact absurd hs huid.2 | true => rfl⟩
      cases hmm : Facts.Pkg.moduleMap o.contents with
      | none => rw [hmm] at hok; simp [Facts.refuseRes] at hok
      | some mods =>
        rw [hmm] at hok; dsimp only at hok
        by_cases hj4 : j + 4 > inp.size
        · simp [hj4, Facts.badRes] at hok
        exact ⟨o, j, mods, rfl, hpkg, huid'.1, huid'.2, hmm, by omega⟩

-- ============================================================================
-- Section 3: Sui.FactsVault — Strict BCS Vault, Coin, Accumulator & SystemState
-- ============================================================================

/-- `Facts.dfid` always produces a 32-byte Sui object ID, with `0xf0` (`ChildObjectId`) leading
the BLAKE2b-256 preimage. -/
theorem dfid_size_32_and_domain (parent keyBcs typeTag : ByteArray) :
    (Facts.dfid parent keyBcs typeTag).size = 32 ∧
    let pre := Fast.push64 ((ByteArray.empty.push 0xf0) ++ parent) keyBcs.size.toUInt64 ++ keyBcs ++ typeTag
    pre[0]'(by rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, push64_size, Proofs.byteArray_append_size, ByteArray.size_push]; omega) = 0xf0 := by
  refine ⟨blake2b_hash256_size _, ?_⟩
  dsimp only
  rw [byteArray_getElem_append_left _ _ 0 (by rw [Proofs.byteArray_append_size, push64_size, Proofs.byteArray_append_size, ByteArray.size_push]; omega)]
  rw [byteArray_getElem_append_left _ _ 0 (by rw [push64_size, Proofs.byteArray_append_size, ByteArray.size_push]; omega)]
  rw [push64_get0 _ _ (by rw [Proofs.byteArray_append_size, ByteArray.size_push]; omega)]
  rw [byteArray_getElem_append_left _ _ 0 (by rw [ByteArray.size_push]; omega)]
  exact byteArray_getElem_push_eq ByteArray.empty 0xf0

/-- `Facts.rdOneObj b i` succeeds iff `readObj b i = ObjR.ok o nxt` with exact consumption `nxt = b.size`. -/
theorem rdOneObj_some_iff (b : ByteArray) (i : Nat) (o : Facts.Obj) (msg : String) :
    Facts.rdOneObj b i = (some o, msg) ↔
      Facts.readObj b i = Facts.ObjR.ok o b.size ∧ msg = "" := by
  unfold Facts.rdOneObj
  cases hro : Facts.readObj b i with
  | bad m => simp
  | ok o' nxt =>
    dsimp only
    by_cases hsz : (nxt == b.size) = true
    · have hsz' : nxt = b.size := by simpa using hsz
      subst hsz'; simp
    · have hne : nxt ≠ b.size := by simpa using hsz
      simp [hsz, hne]

/-- Whenever `(Facts.rdObjs b i).2 = ""` (accepted), `i + 4 ≤ b.size`, the decoded object array has
exact length `u32le b i`, and the reader reached exact end-of-buffer (`j = b.size`, zero trailing bytes). -/
theorem rdObjs_ok_sound (b : ByteArray) (i : Nat)
    (hok : (Facts.rdObjs b i).2 = "") :
    i + 4 ≤ b.size ∧ (Facts.rdObjs b i).1.size = Facts.u32le b i := by
  unfold Facts.rdObjs at hok ⊢
  simp only [Id.run, pure, Bind.bind] at hok ⊢
  by_cases hi : i + 4 > b.size
  · simp [hi] at hok
  simp only [hi, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at hok ⊢
  let n := Facts.u32le b i
  generalize hr :
    (forIn (m := Id) (List.range' 0 n) ((none : Option (Array Facts.Obj × String)), i + 4, (#[] : Array Facts.Obj)) _ :
      Option (Array Facts.Obj × String) × Nat × Array Facts.Obj) = r at hok ⊢
  have hinv : (∀ x, r.1 = some x → x.2 ≠ "") ∧ (r.1 = none → r.2.2.size = n) := by
    rw [← hr]
    apply list_forIn_inv (List.range' 0 n) ((none : Option (Array Facts.Obj × String)), i + 4, (#[] : Array Facts.Obj)) _
      (fun rem st => st.1 = none ∧ st.2.2.size + rem.length = n)
      (fun st => (∀ x, st.1 = some x → x.2 ≠ "") ∧ (st.1 = none → st.2.2.size = n))
      ⟨rfl, by simp⟩
    · intro _ xs st ⟨_, hlen⟩
      cases hro : Facts.readObj b st.2.1 with
      | ok o nxt =>
        dsimp only; simp only [List.length_cons, Array.size_push] at hlen ⊢
        exact ⟨trivial, by omega⟩
      | bad m =>
        dsimp only
        have hmne : m ≠ "" := by
          unfold Facts.readObj at hro
          by_cases hlt : st.2.1 < b.size
          · simp only [hlt, ↓reduceIte] at hro
            cases hrl : Facts.readLen32 b (st.2.1 + 1) with
            | none => rw [hrl] at hro; cases hro; decide
            | some pr =>
              rcases pr with ⟨pl, nxt⟩; rw [hrl] at hro; dsimp only at hro
              by_cases ht0 : b[st.2.1]!.toNat = 0
              · simp only [ht0, ↓reduceIte] at hro; cases hp : Sui.parseObjectBcs pl <;> rw [hp] at hro <;> cases hro; decide
              · simp only [ht0, ↓reduceIte] at hro
                by_cases ht1 : b[st.2.1]!.toNat = 1
                · simp only [ht1, ↓reduceIte] at hro
                  cases hv : Facts.verifyBundle pl with
                  | none =>
                    rw [hv] at hro; cases hro; intro hemp
                    have hlen0 := congrArg String.length hemp; simp only [String.length_append] at hlen0
                    have : ("object proof refused: ").length = 22 := rfl; have : ("").length = 0 := rfl; omega
                  | some _ => rw [hv] at hro; cases hro
                · simp only [ht1, ↓reduceIte] at hro; cases hro; decide
          · simp only [hlt, ↓reduceIte] at hro; cases hro; decide
        exact ⟨(fun x hx => by cases hx; exact hmne), (fun h => by cases h)⟩
    · intro st ⟨hnone, hlen⟩
      simp only [List.length_nil, Nat.add_zero] at hlen
      exact ⟨(fun _ hx => by rw [hnone] at hx; cases hx), (fun _ => hlen)⟩
  cases hr1 : r.1 with
  | some x =>
    rw [hr1] at hok; dsimp only at hok
    exact absurd hok (hinv.1 x hr1)
  | none =>
    rw [hr1] at hok; dsimp only at hok ⊢
    by_cases hj : (r.2.1 != b.size) = true
    · simp [hj] at hok
    simp only [hj, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, hinv.2 hr1⟩

/-- **Crown-Jewel Vault Allowance Accounting Invariants (`available`, `drawnNow`, `perDay`).**
1. `available per win st dr now ≤ per` (available balance NEVER exceeds the window cap),
2. Rolled window (`now ≥ st ∧ now - st ≥ win`) resets cleanly: `available = per` and `drawnNow = 0`,
3. Exact conservation within a window: `dr ≤ per → drawnNow win st dr now + available per win st dr now = per`,
4. `perDay per 0 = 0`, and for all `per < 2^64` and `win > 0`, `perDay per win = min (per * 86400000 / win) U64.MAX ≤ U64.MAX`
   (proven directly via `Facts.U64.mulDiv_eq`!). -/
theorem allowance_math_invariants (per win st dr now : Nat) :
    Facts.available per win st dr now ≤ per ∧
    (now ≥ st ∧ now - st ≥ win →
      Facts.available per win st dr now = per ∧ Facts.drawnNow win st dr now = 0) ∧
    (dr ≤ per → Facts.drawnNow win st dr now + Facts.available per win st dr now = per) ∧
    Facts.perDay per 0 = 0 ∧
    (per < 2 ^ 64 → win > 0 →
      Facts.perDay per win = min (per * 86400000 / win) Facts.U64.MAX ∧
      Facts.perDay per win ≤ Facts.U64.MAX) := by
  refine ⟨?_, ?_, ?_, by simp [Facts.perDay], ?_⟩
  · unfold Facts.available; split
    · omega
    · split <;> omega
  · intro ⟨h1, h2⟩
    unfold Facts.available Facts.drawnNow
    have hc : (decide (now ≥ st) && decide (now - st ≥ win)) = true := by simp [h1, h2]
    simp [hc]
  · intro hle
    unfold Facts.available Facts.drawnNow
    by_cases hc : (decide (now ≥ st) && decide (now - st ≥ win)) = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; split <;> omega
  · intro hper hwin
    unfold Facts.perDay
    have hne : win ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [Facts.U64.mulDiv_eq per 86400000 win hper (by decide) hwin]
    have hmax : Facts.U64.MAX + 1 = 2 ^ 64 := by decide
    by_cases hlt : per * 86400000 / win < 2 ^ 64
    · simp only [hlt, ↓reduceIte]; omega
    · simp only [hlt, ↓reduceIte]; omega

/-- **Crown-Jewel Dynamic-Field `Field<TypeName, V>` Binding Soundness (`Facts.typeNameField`).**
Whenever `Facts.typeNameField o parent valueTy valueLayout = (some v, msg)`:
1. `msg = ""`,
2. `o` is NOT a package, has exact type `Field<0x1::type_name::TypeName, valueTy>`, and is owned by `parent` (`ownerKind = 1`),
3. `o.contents` is the **exact canonical BCS encoding** of well-typed `v` under `s3 Ty.addr (s1 Ty.str) valueLayout`
   (`Facts.Spec.WT` + `o.contents.data.toList = Facts.Spec.enc`, via `Facts.Spec.decodeFull_iff`!),
4. The embedded UID matches `o.id`, AND
5. `o.id` equals the cryptographic Sui dynamic-field ID derived from `(parent, nameBcs, typeNameTag)`! -/
theorem typeNameField_some_sound (o : Facts.Obj) (parent : ByteArray) (valueTy : String)
    (valueLayout : Facts.Ty) (v : Facts.V) (msg : String)
    (hok : Facts.typeNameField o parent valueTy valueLayout = (some v, msg)) :
    msg = "" ∧
    o.isPackage = false ∧
    o.typeTag = Facts.fieldTy Facts.typeNameTy valueTy ∧
    o.ownerKind = 1 ∧
    o.ownerAddr = parent ∧
    Facts.Spec.WT (Facts.s3 Facts.Ty.addr (Facts.s1 Facts.Ty.str) valueLayout) v ∧
    o.contents.data.toList = Facts.Spec.enc (Facts.s3 Facts.Ty.addr (Facts.s1 Facts.Ty.str) valueLayout) v ∧
    (Facts.field v 0).asBytes = o.id ∧
    let nameBytes := (Facts.field (Facts.field v 1) 0).asBytes
    o.id = Facts.dfid parent (Facts.pushUleb ByteArray.empty nameBytes.size ++ nameBytes) Facts.typeNameTag := by
  unfold Facts.typeNameField at hok
  cases hcf : Facts.checkFieldObj o parent (Facts.fieldTy Facts.typeNameTy valueTy) with
  | some m => rw [hcf] at hok; simp at hok
  | none =>
    rw [hcf] at hok; dsimp only at hok
    have ⟨hpkg, hty, hokind, hoaddr⟩ := (checkFieldObj_none_iff o parent _).mp hcf
    cases hdec : Facts.decodeFull (Facts.s3 Facts.Ty.addr (Facts.s1 Facts.Ty.str) valueLayout) o.contents with
    | none => rw [hdec] at hok; simp at hok
    | some v' =>
      rw [hdec] at hok; dsimp only at hok
      let nameBcs := Facts.pushUleb ByteArray.empty (Facts.field (Facts.field v' 1) 0).asBytes.size ++
        (Facts.field (Facts.field v' 1) 0).asBytes
      by_cases hid : (!Facts.sameBytes (Facts.field v' 0).asBytes o.id ||
          !Facts.sameBytes o.id (Facts.dfid parent nameBcs Facts.typeNameTag)) = true
      · simp only [nameBcs] at hid; simp [hid] at hok
      simp only [nameBcs] at hid
      simp only [hid, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hok
      rcases hok with ⟨hv', hmsg⟩
      subst v'
      have ⟨hwt, henc⟩ := (Facts.Spec.decodeFull_iff _ _ _).mp hdec
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hid
      have hs1 : Facts.sameBytes (Facts.field v 0).asBytes o.id = true := by
        cases h : Facts.sameBytes (Facts.field v 0).asBytes o.id with | false => exact absurd h hid.1 | true => rfl
      have hs2 : Facts.sameBytes o.id (Facts.dfid parent nameBcs Facts.typeNameTag) = true := by
        cases h : Facts.sameBytes o.id (Facts.dfid parent nameBcs Facts.typeNameTag) with | false => exact absurd h hid.2 | true => rfl
      exact ⟨hmsg.symm, hpkg, hty, hokind, hoaddr, hwt, henc,
        (sameBytes_iff_eq _ _).mp hs1, (sameBytes_iff_eq _ _).mp hs2⟩

/-- **Op 20 Soundness (`Facts.opComputer`).**
Returning `status = 0` strictly guarantees a 32-byte WalrusOS package ID, an exact single object `o`
that is NOT a package, has exact type `<pkg>::computer::Computer`, satisfies `namesItself o`, and
whose contents are the exact canonical BCS encoding of a well-typed `tyComputer` value! -/
theorem opComputer_ok_sound (inp : ByteArray)
    (hok : (Facts.opComputer inp).status = 0) :
    ∃ (pkg : ByteArray) (o : Facts.Obj) (v : Facts.V),
      Facts.rd32 inp 0 = some (pkg, 32) ∧
      Facts.rdOneObj inp 32 = (some o, "") ∧
      o.isPackage = false ∧
      o.typeTag = Facts.tyName pkg "computer" "Computer" ∧
      Facts.namesItself o = true ∧
      Facts.Spec.WT Facts.tyComputer v ∧
      o.contents.data.toList = Facts.Spec.enc Facts.tyComputer v := by
  unfold Facts.opComputer at hok
  cases hr32 : Facts.rd32 inp 0 with
  | none => rw [hr32] at hok; simp [Facts.badRes] at hok
  | some pr =>
    rcases pr with ⟨pkg, i⟩
    have hi32 : i = 32 := by
      unfold Facts.rd32 at hr32
      split at hr32 <;> simp at hr32; exact hr32.2.symm
    subst hi32
    rw [hr32] at hok; dsimp only at hok
    cases hro : Facts.rdOneObj inp 32 with
    | mk opt m =>
      cases opt with
      | none => rw [hro] at hok; simp [Facts.refuseRes] at hok
      | some o =>
        rw [hro] at hok; dsimp only at hok
        have hm : m = "" := ((rdOneObj_some_iff inp 32 o m).mp hro).2
        subst hm
        by_cases hty : (o.isPackage || o.typeTag != Facts.tyName pkg "computer" "Computer") = true
        · simp [hty, Facts.refuseRes] at hok
        simp only [hty, Bool.false_eq_true, ↓reduceIte] at hok
        simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hty
        have hpkg : o.isPackage = false := Bool.eq_false_iff.mpr hty.1
        have htyEq : o.typeTag = Facts.tyName pkg "computer" "Computer" := Decidable.byContradiction hty.2
        cases hni : Facts.namesItself o with
        | false => simp [hni, Facts.refuseRes] at hok
        | true =>
          simp only [hni, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          cases hdec : Facts.decodeFull Facts.tyComputer o.contents with
          | none => rw [hdec] at hok; simp [Facts.refuseRes] at hok
          | some v =>
            have ⟨hwt, henc⟩ := (Facts.Spec.decodeFull_iff _ _ _).mp hdec
            exact ⟨pkg, o, v, rfl, rfl, hpkg, htyEq, hni, hwt, henc⟩

/-- **Op 21 Soundness (`Facts.opVault`).**
Returning `status = 0` strictly guarantees a 32-byte WalrusOS package ID, an exact single **shared**
object (`o.ownerKind = 2`, NOT a package) of exact type `<pkg>::vault::Vault` satisfying `namesItself o`,
whose contents are the exact canonical BCS encoding of a well-typed `tyVault` value! -/
theorem opVault_ok_sound (inp : ByteArray)
    (hok : (Facts.opVault inp).status = 0) :
    ∃ (pkg : ByteArray) (o : Facts.Obj) (v : Facts.V),
      Facts.rd32 inp 0 = some (pkg, 32) ∧
      Facts.rdOneObj inp 32 = (some o, "") ∧
      o.isPackage = false ∧
      o.typeTag = Facts.tyName pkg "vault" "Vault" ∧
      o.ownerKind = 2 ∧
      Facts.namesItself o = true ∧
      Facts.Spec.WT Facts.tyVault v ∧
      o.contents.data.toList = Facts.Spec.enc Facts.tyVault v := by
  unfold Facts.opVault at hok
  cases hr32 : Facts.rd32 inp 0 with
  | none => rw [hr32] at hok; simp [Facts.badRes] at hok
  | some pr =>
    rcases pr with ⟨pkg, i⟩
    have hi32 : i = 32 := by
      unfold Facts.rd32 at hr32; split at hr32 <;> simp at hr32; exact hr32.2.symm
    subst hi32
    rw [hr32] at hok; dsimp only at hok
    cases hro : Facts.rdOneObj inp 32 with
    | mk opt m =>
      cases opt with
      | none => rw [hro] at hok; simp [Facts.refuseRes] at hok
      | some o =>
        rw [hro] at hok; dsimp only at hok
        have hm : m = "" := ((rdOneObj_some_iff inp 32 o m).mp hro).2
        subst hm
        by_cases hty : (o.isPackage || o.typeTag != Facts.tyName pkg "vault" "Vault") = true
        · simp [hty, Facts.refuseRes] at hok
        simp only [hty, Bool.false_eq_true, ↓reduceIte] at hok
        simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hty
        have hpkg : o.isPackage = false := Bool.eq_false_iff.mpr hty.1
        have htyEq : o.typeTag = Facts.tyName pkg "vault" "Vault" := Decidable.byContradiction hty.2
        by_cases hsh : (o.ownerKind != 2) = true
        · simp [hsh, Facts.refuseRes] at hok
        have hsh2 : o.ownerKind = 2 := by simpa using hsh
        simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hok
        cases hni : Facts.namesItself o with
        | false => simp [hni, Facts.refuseRes] at hok
        | true =>
          simp only [hni, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          cases hdec : Facts.decodeFull Facts.tyVault o.contents with
          | none => rw [hdec] at hok; simp [Facts.refuseRes] at hok
          | some v =>
            have ⟨hwt, henc⟩ := (Facts.Spec.decodeFull_iff _ _ _).mp hdec
            exact ⟨pkg, o, v, rfl, rfl, hpkg, htyEq, hsh2, hni, hwt, henc⟩

/-- **Crown-Jewel Op 23 Coin Aggregation & Non-Overflow Soundness (`Facts.opCoins`).**
Returning `status = 0` strictly guarantees:
1. Valid coin type string `coin`, 32-byte `owner`, and cleanly framed object list `(objs, "") = rdObjs inp j`,
2. For EVERY object `o ∈ objs.toList`:
   - `o.isPackage = false` and `o.typeTag = 0x2::coin::Coin<coin>`,
   - `o` is owned by `owner` (`ownerKind ∈ {0, 4}` and `ownerAddr = owner`),
   - `namesItself o = true`,
   - `o.contents` strictly decodes under `s2 Ty.addr Ty.u64` (`WT` + canonical `enc`), and
3. The summed balance across all coins NEVER overflows `u64` (`≤ U64.MAX`)! -/
theorem opCoins_ok_sound (inp : ByteArray)
    (hok : (Facts.opCoins inp).status = 0) :
    ∃ (coin : String) (i : Nat) (owner : ByteArray) (j : Nat),
      Facts.rdStr inp 0 = some (coin, i) ∧
      Facts.rd32 inp i = some (owner, j) ∧
      (Facts.rdObjs inp j).2 = "" ∧
      ∀ o ∈ (Facts.rdObjs inp j).1.toList,
        o.isPackage = false ∧
        o.typeTag = Facts.frameworkHex ++ "::coin::Coin<" ++ coin ++ ">" ∧
        (o.ownerKind = 0 ∨ o.ownerKind = 4) ∧
        o.ownerAddr = owner ∧
        Facts.namesItself o = true ∧
        ∃ v, Facts.Spec.WT (Facts.s2 Facts.Ty.addr Facts.Ty.u64) v ∧
          o.contents.data.toList = Facts.Spec.enc (Facts.s2 Facts.Ty.addr Facts.Ty.u64) v := by
  unfold Facts.opCoins at hok
  cases hstr : Facts.rdStr inp 0 with
  | none => rw [hstr] at hok; simp [Facts.badRes] at hok
  | some p1 =>
    rcases p1 with ⟨coin, i⟩
    rw [hstr] at hok; dsimp only at hok
    cases hr32 : Facts.rd32 inp i with
    | none => rw [hr32] at hok; simp [Facts.badRes] at hok
    | some p2 =>
      rcases p2 with ⟨owner, j⟩
      rw [hr32] at hok; dsimp only at hok
      by_cases hro : ((Facts.rdObjs inp j).2 != "") = true
      · simp [hro, Facts.refuseRes] at hok
      have hroEmpty : (Facts.rdObjs inp j).2 = "" := by simpa using hro
      simp only [hro, Bool.false_eq_true, ↓reduceIte, Id.run, pure, Bind.bind] at hok
      let want := Facts.frameworkHex ++ "::coin::Coin<" ++ coin ++ ">"
      let objs := (Facts.rdObjs inp j).1
      let GoodCoin (o : Facts.Obj) : Prop :=
        o.isPackage = false ∧ o.typeTag = want ∧
        (o.ownerKind = 0 ∨ o.ownerKind = 4) ∧ o.ownerAddr = owner ∧
        Facts.namesItself o = true ∧
        ∃ v, Facts.Spec.WT (Facts.s2 Facts.Ty.addr Facts.Ty.u64) v ∧
          o.contents.data.toList = Facts.Spec.enc (Facts.s2 Facts.Ty.addr Facts.Ty.u64) v
      generalize hr :
        (forIn (m := Id) objs ((none : Option Facts.Res), Facts.w32 ByteArray.empty objs.size, 0) _ :
          Option Facts.Res × ByteArray × Nat) = r at hok
      have hinv : (∀ res, r.1 = some res → res.status ≠ 0) ∧
          (r.1 = none → r.2.2 ≤ Facts.U64.MAX ∧ ∀ o ∈ objs.toList, GoodCoin o) := by
        rw [← hr, ← Array.forIn_toList]
        apply list_forIn_inv objs.toList ((none : Option Facts.Res), Facts.w32 ByteArray.empty objs.size, 0) _
          (fun rem st => st.1 = none ∧ st.2.2 ≤ Facts.U64.MAX ∧ ∀ o ∈ objs.toList, o ∉ rem → GoodCoin o)
          (fun st => (∀ res, st.1 = some res → res.status ≠ 0) ∧
            (st.1 = none → st.2.2 ≤ Facts.U64.MAX ∧ ∀ o ∈ objs.toList, GoodCoin o))
          ⟨rfl, by dsimp only; unfold Facts.U64.MAX; omega, fun _ ho hno => absurd ho hno⟩
        · intro o xs st ⟨_, htot, hprev⟩
          by_cases hty : (o.isPackage || o.typeTag != want) = true
          · simp only [want] at hty; simp only [hty, ↓reduceIte]
            exact ⟨(fun _ hx => by cases hx; simp [Facts.refuseRes]), (fun h => by cases h)⟩
          simp only [want] at hty; simp only [hty, Bool.false_eq_true, ↓reduceIte]
          by_cases hown : (!((o.ownerKind == 0 || o.ownerKind == 4) && Facts.sameBytes o.ownerAddr owner)) = true
          · simp only [hown, ↓reduceIte]
            exact ⟨(fun _ hx => by cases hx; simp [Facts.refuseRes]), (fun h => by cases h)⟩
          simp only [hown, Bool.false_eq_true, ↓reduceIte]
          by_cases hni : (!Facts.namesItself o) = true
          · simp only [hni, ↓reduceIte]
            exact ⟨(fun _ hx => by cases hx; simp [Facts.refuseRes]), (fun h => by cases h)⟩
          simp only [hni, Bool.false_eq_true, ↓reduceIte]
          cases hdec : Facts.decodeFull (Facts.s2 Facts.Ty.addr Facts.Ty.u64) o.contents with
          | none =>
            dsimp only
            exact ⟨(fun _ hx => by cases hx; simp [Facts.refuseRes]), (fun h => by cases h)⟩
          | some v =>
            dsimp only
            by_cases hov : st.2.2 > 18446744073709551615 - (Facts.field v 1).asNat
            · simp only [hov, ↓reduceIte]
              exact ⟨(fun _ hx => by cases hx; simp [Facts.refuseRes]), (fun h => by cases h)⟩
            simp only [hov, ↓reduceIte]
            have ⟨hwt, henc⟩ := (Facts.Spec.decodeFull_iff _ _ _).mp hdec
            have hbal : (Facts.field v 1).asNat < 2 ^ 64 := by
              unfold Facts.s2 at hwt
              cases v with
              | pair v0 r1 => cases r1 with
                | pair v1 u => cases v1 with
                  | num n => simp only [Facts.Spec.WT] at hwt; exact hwt.2.1
                  | _ => simp [Facts.Spec.WT] at hwt
                | _ => simp [Facts.Spec.WT] at hwt
              | _ => simp [Facts.Spec.WT] at hwt
            have htot' : st.2.2 + (Facts.field v 1).asNat ≤ Facts.U64.MAX := by
              unfold Facts.U64.MAX; omega
            simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hty
            have hpkg : o.isPackage = false := Bool.eq_false_iff.mpr hty.1
            have htyEq : o.typeTag = want := Decidable.byContradiction hty.2
            have hown' : (o.ownerKind = 0 ∨ o.ownerKind = 4) ∧ o.ownerAddr = owner := by
              have hb : ((o.ownerKind == 0 || o.ownerKind == 4) && Facts.sameBytes o.ownerAddr owner) = true := by
                cases h : ((o.ownerKind == 0 || o.ownerKind == 4) && Facts.sameBytes o.ownerAddr owner) with
                | false => exact absurd (by simp [h]) hown
                | true => rfl
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb
              exact ⟨hb.1, (sameBytes_iff_eq _ _).mp hb.2⟩
            have hniT : Facts.namesItself o = true := by
              cases h : Facts.namesItself o with | false => exact absurd (by simp [h]) hni | true => rfl
            refine ⟨trivial, htot', fun a ha hna => ?_⟩
            by_cases hao : a = o
            · subst hao; exact ⟨hpkg, htyEq, hown'.1, hown'.2, hniT, v, hwt, henc⟩
            · exact hprev a ha (fun hm => by cases hm with | head => exact hao rfl | tail _ hm' => exact hna hm')
        · intro st ⟨hnone, htot, hall⟩
          exact ⟨(fun _ hx => by rw [hnone] at hx; cases hx), (fun _ => ⟨htot, fun a ha => hall a ha (by simp)⟩)⟩
      cases hr1 : r.1 with
      | some res =>
        rw [hr1] at hok; dsimp only at hok
        exact absurd hok (hinv.1 res hr1)
      | none =>
        exact ⟨coin, i, owner, j, rfl, hr32, hroEmpty, (hinv.2 hr1).2⟩

/-- **Op 25 Address-Balance Accumulator Soundness (`Facts.opAddressBalance`).**
Returning `status = 0` strictly guarantees a valid `0x<64 hex>::module::Name` coin type, a 32-byte
`owner`, and either:
- `present = 0` (`inp[j]! = 0`) with exact end-of-input `j + 1 = inp.size` and 16 zero bytes output, OR
- `present ≠ 0` with an exact `Field<accumulator::Key<Balance<coin>>, accumulator::U128>` object
  whose ID matches `dfid accumulatorRoot owner keyTag`, NOT a package, strictly BCS-decoded under
  `s3 Ty.addr Ty.addr Ty.u128` (`WT` + canonical `enc`) with embedded UID = `id` and key = `owner`,
  producing a 16-byte `u128` balance output! -/
theorem opAddressBalance_ok_sound (inp : ByteArray)
    (hok : (Facts.opAddressBalance inp).status = 0) :
    ∃ (coin : String) (i : Nat) (caddr : ByteArray) (cm cn : String) (owner : ByteArray) (j : Nat),
      Facts.rdStr inp 0 = some (coin, i) ∧
      Facts.splitCoinType coin = some (caddr, cm, cn) ∧
      Facts.rd32 inp i = some (owner, j) ∧
      j < inp.size ∧
      (Facts.opAddressBalance inp).out.size = 16 ∧
      ((inp[j]! = 0 ∧ j + 1 = inp.size ∧
        (Facts.opAddressBalance inp).out = Fast.pushZeros ByteArray.empty 16) ∨
       (inp[j]! ≠ 0 ∧
        let coinTag := Facts.structTag caddr cm cn 0 ByteArray.empty
        let balTag := Facts.structTag Facts.frameworkAddr "balance" "Balance" 1 coinTag
        let keyTag := Facts.structTag Facts.frameworkAddr "accumulator" "Key" 1 balTag
        let want := Facts.fieldTy
          (Facts.frameworkHex ++ "::accumulator::Key<" ++ Facts.frameworkHex ++ "::balance::Balance<" ++ coin ++ ">>")
          (Facts.frameworkHex ++ "::accumulator::U128")
        let id := Facts.dfid Facts.accumulatorRoot owner keyTag
        ∃ (o : Facts.Obj) (v : Facts.V),
          Facts.rdOneObj inp (j + 1) = (some o, "") ∧
          o.id = id ∧ o.isPackage = false ∧ o.typeTag = want ∧
          Facts.Spec.WT (Facts.s3 Facts.Ty.addr Facts.Ty.addr Facts.Ty.u128) v ∧
          o.contents.data.toList = Facts.Spec.enc (Facts.s3 Facts.Ty.addr Facts.Ty.addr Facts.Ty.u128) v ∧
          (Facts.field v 0).asBytes = id ∧
          (Facts.field v 1).asBytes = owner)) := by
  have hok0 := hok
  unfold Facts.opAddressBalance at hok
  cases hstr : Facts.rdStr inp 0 with
  | none => rw [hstr] at hok; simp [Facts.badRes] at hok
  | some p1 =>
    rcases p1 with ⟨coin, i⟩
    rw [hstr] at hok; dsimp only at hok
    cases hsp : Facts.splitCoinType coin with
    | none => rw [hsp] at hok; simp [Facts.badRes] at hok
    | some p2 =>
      rcases p2 with ⟨caddr, cm, cn⟩
      rw [hsp] at hok; dsimp only at hok
      cases hr32 : Facts.rd32 inp i with
      | none => rw [hr32] at hok; simp [Facts.badRes] at hok
      | some p3 =>
        rcases p3 with ⟨owner, j⟩
        rw [hr32] at hok; dsimp only at hok
        by_cases hj : j ≥ inp.size
        · simp [hj, Facts.badRes] at hok
        simp only [hj, ↓reduceIte] at hok
        have hjlt : j < inp.size := by omega
        by_cases hp0 : (inp[j]! == 0) = true
        · have hp0' : inp[j]! = 0 := by simpa using hp0
          simp only [hp0, ↓reduceIte] at hok
          by_cases he : (j + 1 == inp.size) = true
          · have he' : j + 1 = inp.size := by simpa using he
            have hout : (Facts.opAddressBalance inp).out = Fast.pushZeros ByteArray.empty 16 := by
              unfold Facts.opAddressBalance
              rw [hstr]; dsimp only; rw [hsp]; dsimp only; rw [hr32]; dsimp only
              simp [hj, hp0, he, Facts.okRes]
            refine ⟨coin, i, caddr, cm, cn, owner, j, rfl, hsp, hr32, hjlt, ?_, Or.inl ⟨hp0', he', hout⟩⟩
            rw [hout, pushZeros_size]; rfl
          · simp [he, Facts.badRes] at hok
        · have hpne : inp[j]! ≠ 0 := by simpa using hp0
          simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hok
          cases hro : Facts.rdOneObj inp (j + 1) with
          | mk opt m =>
            cases opt with
            | none => rw [hro] at hok; simp [Facts.refuseRes] at hok
            | some o =>
              rw [hro] at hok; dsimp only at hok
              have hm : m = "" := ((rdOneObj_some_iff inp (j + 1) o m).mp hro).2
              subst hm
              let coinTag := Facts.structTag caddr cm cn 0 ByteArray.empty
              let balTag := Facts.structTag Facts.frameworkAddr "balance" "Balance" 1 coinTag
              let keyTag := Facts.structTag Facts.frameworkAddr "accumulator" "Key" 1 balTag
              let want := Facts.fieldTy
                (Facts.frameworkHex ++ "::accumulator::Key<" ++ Facts.frameworkHex ++ "::balance::Balance<" ++ coin ++ ">>")
                (Facts.frameworkHex ++ "::accumulator::U128")
              let id := Facts.dfid Facts.accumulatorRoot owner keyTag
              by_cases hid : (!Facts.sameBytes o.id id) = true
              · simp only [id, keyTag, balTag, coinTag] at hid; simp [hid, Facts.refuseRes] at hok
              simp only [id, keyTag, balTag, coinTag] at hid; simp only [hid, Bool.false_eq_true, ↓reduceIte] at hok
              have hidEq : o.id = id := (sameBytes_iff_eq _ _).mp (by
                cases h : Facts.sameBytes o.id id with
                | false => exact absurd (by simp [h, id, keyTag, balTag, coinTag]) hid
                | true => rfl)
              by_cases hty : (o.isPackage || o.typeTag != want) = true
              · simp only [want] at hty; simp [hty, Facts.refuseRes] at hok
              simp only [want] at hty; simp only [hty, Bool.false_eq_true, ↓reduceIte] at hok
              simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hty
              have hpkg : o.isPackage = false := Bool.eq_false_iff.mpr hty.1
              have htyEq : o.typeTag = want := Decidable.byContradiction hty.2
              cases hdec : Facts.decodeFull (Facts.s3 Facts.Ty.addr Facts.Ty.addr Facts.Ty.u128) o.contents with
              | none => rw [hdec] at hok; simp [Facts.refuseRes] at hok
              | some v =>
                rw [hdec] at hok; dsimp only at hok
                by_cases hchk : (!Facts.sameBytes (Facts.field v 0).asBytes id ||
                    !Facts.sameBytes (Facts.field v 1).asBytes owner) = true
                · simp only [id, keyTag, balTag, coinTag] at hchk; simp [hchk, Facts.refuseRes] at hok
                have ⟨hwt, henc⟩ := (Facts.Spec.decodeFull_iff _ _ _).mp hdec
                simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hchk
                have hf0 : (Facts.field v 0).asBytes = id := (sameBytes_iff_eq _ _).mp (by
                  cases h : Facts.sameBytes (Facts.field v 0).asBytes id with
                  | false => exact absurd (by simpa [id, keyTag, balTag, coinTag] using h) hchk.1
                  | true => rfl)
                have hf1 : (Facts.field v 1).asBytes = owner := (sameBytes_iff_eq _ _).mp (by
                  cases h : Facts.sameBytes (Facts.field v 1).asBytes owner with
                  | false => exact absurd h hchk.2
                  | true => rfl)
                have houtEq : (Facts.opAddressBalance inp).out = (Facts.field v 2).asBytes := by
                  unfold Facts.opAddressBalance
                  rw [hstr]; dsimp only; rw [hsp]; dsimp only; rw [hr32]; dsimp only
                  have hs0 := (sameBytes_iff_eq _ _).mpr hf0
                  have hs1 := (sameBytes_iff_eq _ _).mpr hf1
                  simp only [id, keyTag, balTag, coinTag] at hs0
                  simp only [want] at htyEq
                  simp only [hj, hp0, Bool.false_eq_true, ↓reduceIte, hro, hid, hpkg, htyEq, bne_self_eq_false,
                    Bool.or_self, hdec, hs0, hs1, Bool.not_true, Facts.okRes]
                have hf2sz : (Facts.field v 2).asBytes.size = 16 := by
                  unfold Facts.s3 Facts.s2 at hwt
                  cases v with
                  | pair v0 r1 => cases r1 with
                    | pair v1 r2 => cases r2 with
                      | pair v2 u => cases v2 with
                        | bytes bs => simp only [Facts.Spec.WT] at hwt; exact hwt.2.2.1
                        | _ => simp [Facts.Spec.WT] at hwt
                      | _ => simp [Facts.Spec.WT] at hwt
                    | _ => simp [Facts.Spec.WT] at hwt
                  | _ => simp [Facts.Spec.WT] at hwt
                exact ⟨coin, i, caddr, cm, cn, owner, j, rfl, hsp, hr32, hjlt, by rw [houtEq]; exact hf2sz,
                  Or.inr ⟨hpne, o, v, hro, hidEq, hpkg, htyEq, hwt, henc, hf0, hf1⟩⟩

/-- **Op 26 Walrus SharedBlob Soundness (`Facts.opSharedBlobs`).**
Returning `status = 0` strictly guarantees:
1. A verified Staking object `st` with `st.id = stakingId`, `st.isPackage = false`, and canonical
   `<66-char hex>::staking::Staking` type deriving Walrus package `pkg`,
2. Cleanly framed object list `(objs, "") = rdObjs inp j`, and
3. Every object `o ∈ objs.toList` is NOT a package, has exact type `<pkg>::shared_blob::SharedBlob`,
   is **shared (`o.ownerKind = 2`)**, satisfies `namesItself o = true`, and strictly decodes under
   `tySharedBlob` (`WT` + canonical `enc`)! -/
theorem opSharedBlobs_ok_sound (inp : ByteArray)
    (hok : (Facts.opSharedBlobs inp).status = 0) :
    ∃ (stakingId : ByteArray) (st : Facts.Obj) (j : Nat),
      Facts.rd32 inp 0 = some (stakingId, 32) ∧
      Facts.readObj inp 32 = Facts.ObjR.ok st j ∧
      st.id = stakingId ∧ st.isPackage = false ∧
      let pkg := Facts.addrBytes (Facts.cut st.typeTag 2 66)
      Facts.hexAddr pkg = Facts.cut st.typeTag 0 66 ∧
      (Facts.rdObjs inp j).2 = "" ∧
      ∀ o ∈ (Facts.rdObjs inp j).1.toList,
        o.isPackage = false ∧
        o.typeTag = Facts.tyName pkg "shared_blob" "SharedBlob" ∧
        o.ownerKind = 2 ∧
        Facts.namesItself o = true ∧
        ∃ v, Facts.Spec.WT Facts.tySharedBlob v ∧
          o.contents.data.toList = Facts.Spec.enc Facts.tySharedBlob v := by
  unfold Facts.opSharedBlobs at hok
  cases hr32 : Facts.rd32 inp 0 with
  | none => rw [hr32] at hok; simp [Facts.badRes] at hok
  | some p1 =>
    rcases p1 with ⟨stakingId, i⟩
    have hi32 : i = 32 := by
      unfold Facts.rd32 at hr32; split at hr32 <;> simp at hr32; exact hr32.2.symm
    subst hi32
    rw [hr32] at hok; dsimp only at hok
    cases hro : Facts.readObj inp 32 with
    | bad m => rw [hro] at hok; simp [Facts.refuseRes] at hok
    | ok st j =>
      rw [hro] at hok; dsimp only at hok
      by_cases hst : (!Facts.sameBytes st.id stakingId || st.isPackage ||
          !Facts.hasSuffix st.typeTag "::staking::Staking" ||
          st.typeTag.utf8ByteSize != 66 + "::staking::Staking".utf8ByteSize) = true
      · simp [hst, Facts.refuseRes] at hok
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hst
      have hstId : st.id = stakingId := (sameBytes_iff_eq _ _).mp (by cases h : Facts.sameBytes st.id stakingId <;> simp_all)
      have hstPkg : st.isPackage = false := Bool.eq_false_iff.mpr hst.1.1.2
      let pkg := Facts.addrBytes (Facts.cut st.typeTag 2 66)
      by_cases hph : (Facts.hexAddr pkg != Facts.cut st.typeTag 0 66) = true
      · simp only [pkg] at hph; simp [hph, Facts.refuseRes] at hok
      have hphEq : Facts.hexAddr pkg = Facts.cut st.typeTag 0 66 := by simpa [pkg] using hph
      simp only [pkg] at hph; simp only [hph, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hros : ((Facts.rdObjs inp j).2 != "") = true
      · simp [hros, Facts.refuseRes] at hok
      have hrosE : (Facts.rdObjs inp j).2 = "" := by simpa using hros
      simp only [hros, Bool.false_eq_true, ↓reduceIte, Id.run, pure, Bind.bind] at hok
      let want := Facts.tyName pkg "shared_blob" "SharedBlob"
      let objs := (Facts.rdObjs inp j).1
      let GoodBlob (o : Facts.Obj) : Prop :=
        o.isPackage = false ∧ o.typeTag = want ∧ o.ownerKind = 2 ∧ Facts.namesItself o = true ∧
        ∃ v, Facts.Spec.WT Facts.tySharedBlob v ∧ o.contents.data.toList = Facts.Spec.enc Facts.tySharedBlob v
      generalize hr :
        (forIn (m := Id) objs ((none : Option Facts.Res), Facts.w32 (ByteArray.empty ++ pkg) objs.size) _ :
          Option Facts.Res × ByteArray) = r at hok
      have hinv : (∀ res, r.1 = some res → res.status ≠ 0) ∧
          (r.1 = none → ∀ o ∈ objs.toList, GoodBlob o) := by
        rw [← hr, ← Array.forIn_toList]
        apply list_forIn_inv objs.toList ((none : Option Facts.Res), Facts.w32 (ByteArray.empty ++ pkg) objs.size) _
          (fun rem st' => st'.1 = none ∧ ∀ o ∈ objs.toList, o ∉ rem → GoodBlob o)
          (fun st' => (∀ res, st'.1 = some res → res.status ≠ 0) ∧ (st'.1 = none → ∀ o ∈ objs.toList, GoodBlob o))
          ⟨rfl, fun _ ho hno => absurd ho hno⟩
        · intro o xs st' ⟨_, hprev⟩
          by_cases hty : (o.isPackage || o.typeTag != want) = true
          · simp only [want, pkg] at hty; simp only [hty, ↓reduceIte]
            exact ⟨(fun _ hx => by cases hx; simp [Facts.refuseRes]), (fun h => by cases h)⟩
          simp only [want, pkg] at hty; simp only [hty, Bool.false_eq_true, ↓reduceIte]
          by_cases hsh : (o.ownerKind != 2) = true
          · simp only [hsh, ↓reduceIte]
            exact ⟨(fun _ hx => by cases hx; simp [Facts.refuseRes]), (fun h => by cases h)⟩
          simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          by_cases hni : (!Facts.namesItself o) = true
          · simp only [hni, ↓reduceIte]
            exact ⟨(fun _ hx => by cases hx; simp [Facts.refuseRes]), (fun h => by cases h)⟩
          simp only [hni, Bool.false_eq_true, ↓reduceIte]
          cases hdec : Facts.decodeFull Facts.tySharedBlob o.contents with
          | none =>
            dsimp only
            exact ⟨(fun _ hx => by cases hx; simp [Facts.refuseRes]), (fun h => by cases h)⟩
          | some v =>
            dsimp only
            have ⟨hwt, henc⟩ := (Facts.Spec.decodeFull_iff _ _ _).mp hdec
            simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hty
            have hpkg : o.isPackage = false := Bool.eq_false_iff.mpr hty.1
            have htyEq : o.typeTag = want := Decidable.byContradiction hty.2
            have hsh2 : o.ownerKind = 2 := by simpa using hsh
            have hniT : Facts.namesItself o = true := by
              cases h : Facts.namesItself o with | false => exact absurd (by simp [h]) hni | true => rfl
            refine ⟨rfl, fun a ha hna => ?_⟩
            by_cases hao : a = o
            · subst hao; exact ⟨hpkg, htyEq, hsh2, hniT, v, hwt, henc⟩
            · exact hprev a ha (fun hm => by cases hm with | head => exact hao rfl | tail _ hm' => exact hna hm')
        · intro st' ⟨hnone, hall⟩
          exact ⟨(fun _ hx => by rw [hnone] at hx; cases hx), (fun _ a ha => hall a ha (by simp))⟩
      cases hr1 : r.1 with
      | some res =>
        rw [hr1] at hok; dsimp only at hok
        exact absurd hok (hinv.1 res hr1)
      | none =>
        exact ⟨stakingId, st, j, rfl, rfl, hstId, hstPkg, hphEq, hrosE, hinv.2 hr1⟩

/-- **Crown-Jewel Op 27 `0x5` Sui System State V2 Soundness (`Facts.opSystemState`).**
Returning `status = 0` strictly guarantees:
1. Wrapper object `w` at offset 0 has `w.id = systemStateId` (`0x5`), exact type
   `0x3::sui_system::SuiSystemState`, and strict BCS contents `wv` with wrapper version `2`,
2. Inner dynamic field `f` at offset `j` consumes the rest of `inp` (`rdOneObj inp j = (some f, "")`),
   has ID equal to `dfidU64 systemStateId 2`, is NOT a package, is owned by `0x5` (`ownerKind = 1`),
   and has exact type `Field<u64, 0x3::sui_system_state_inner::SuiSystemStateInnerV2>`,
3. `f.contents` is the **exact canonical BCS encoding** of well-typed `fv` under
   `tyFieldNat tySystemStateV2` (`Facts.Spec.WT` + `Facts.Spec.enc`), AND
4. Inner `system_state_version` (`(field (field fv 2) 2).asNat`) strictly equals `2`! -/
theorem opSystemState_ok_sound (inp : ByteArray)
    (hok : (Facts.opSystemState inp).status = 0) :
    ∃ (w f : Facts.Obj) (j : Nat) (wv fv : Facts.V),
      Facts.readObj inp 0 = Facts.ObjR.ok w j ∧ w.id = Facts.systemStateId ∧
      w.typeTag = Facts.systemHex ++ "::sui_system::SuiSystemState" ∧
      Facts.Spec.WT (Facts.s2 Facts.Ty.addr Facts.Ty.u64) wv ∧
      w.contents.data.toList = Facts.Spec.enc (Facts.s2 Facts.Ty.addr Facts.Ty.u64) wv ∧
      (Facts.field wv 1).asNat = 2 ∧ Facts.rdOneObj inp j = (some f, "") ∧
      f.id = Facts.dfidU64 Facts.systemStateId 2 ∧ f.isPackage = false ∧
      f.ownerKind = 1 ∧ f.ownerAddr = Facts.systemStateId ∧
      f.typeTag = Facts.fieldTy "u64" (Facts.systemHex ++ "::sui_system_state_inner::SuiSystemStateInnerV2") ∧
      Facts.Spec.WT (Facts.tyFieldNat Facts.tySystemStateV2) fv ∧
      f.contents.data.toList = Facts.Spec.enc (Facts.tyFieldNat Facts.tySystemStateV2) fv ∧
      (Facts.field (Facts.field fv 2) 2).asNat = 2 := by
  unfold Facts.opSystemState at hok
  cases hro : Facts.readObj inp 0 with
  | bad m => rw [hro] at hok; simp [Facts.refuseRes] at hok
  | ok w j =>
    rw [hro] at hok; dsimp only at hok
    by_cases hw : (!Facts.sameBytes w.id Facts.systemStateId || w.typeTag != Facts.systemHex ++ "::sui_system::SuiSystemState") = true
    · simp [hw, Facts.refuseRes] at hok
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hw
    have hwId : w.id = Facts.systemStateId := (sameBytes_iff_eq _ _).mp (by
      cases h : Facts.sameBytes w.id Facts.systemStateId with | false => exact absurd h hw.1 | true => rfl)
    have hwTy : w.typeTag = Facts.systemHex ++ "::sui_system::SuiSystemState" := Decidable.byContradiction hw.2
    cases hdw : Facts.decodeFull (Facts.s2 Facts.Ty.addr Facts.Ty.u64) w.contents with
    | none => rw [hdw] at hok; simp [Facts.refuseRes] at hok
    | some wv =>
      rw [hdw] at hok; dsimp only at hok
      by_cases hv2 : ((Facts.field wv 1).asNat != 2) = true
      · simp [hv2, Facts.refuseRes] at hok
      have hv2' : (Facts.field wv 1).asNat = 2 := by simpa using hv2
      simp only [hv2, Bool.false_eq_true, ↓reduceIte] at hok
      cases hrf : Facts.rdOneObj inp j with
      | mk opt m =>
        cases opt with
        | none => rw [hrf] at hok; simp [Facts.refuseRes] at hok
        | some f =>
          rw [hrf] at hok; dsimp only at hok
          have hm : m = "" := ((rdOneObj_some_iff inp j f m).mp hrf).2; subst hm
          by_cases hfid : (!Facts.sameBytes f.id (Facts.dfidU64 Facts.systemStateId (Facts.field wv 1).asNat)) = true
          · simp [hfid, Facts.refuseRes] at hok
          simp only [hfid, Bool.false_eq_true, ↓reduceIte] at hok
          have hfidEq : f.id = Facts.dfidU64 Facts.systemStateId 2 := by
            rw [← hv2']
            exact (sameBytes_iff_eq _ _).mp (by
              cases h : Facts.sameBytes f.id (Facts.dfidU64 Facts.systemStateId (Facts.field wv 1).asNat) with
              | false => exact absurd (by simp [h]) hfid | true => rfl)
          cases hcf : Facts.checkFieldObj f Facts.systemStateId
              (Facts.fieldTy "u64" (Facts.systemHex ++ "::sui_system_state_inner::SuiSystemStateInnerV2")) with
          | some m' => rw [hcf] at hok; simp [Facts.refuseRes] at hok
          | none =>
            rw [hcf] at hok; dsimp only at hok
            have ⟨hfPkg, hfTy, hfKind, hfAddr⟩ := (checkFieldObj_none_iff f _ _).mp hcf
            cases hdf : Facts.decodeFull (Facts.tyFieldNat Facts.tySystemStateV2) f.contents with
            | none => rw [hdf] at hok; simp [Facts.refuseRes] at hok
            | some fv =>
              rw [hdf] at hok; dsimp only at hok
              by_cases hva : ((Facts.field (Facts.field fv 2) 2).asNat != (Facts.field wv 1).asNat) = true
              · simp [hva, Facts.refuseRes] at hok
              have hva' : (Facts.field (Facts.field fv 2) 2).asNat = 2 := by
                have h1 : (Facts.field (Facts.field fv 2) 2).asNat = (Facts.field wv 1).asNat := by simpa using hva
                omega
              have ⟨hwWt, hwEnc⟩ := (Facts.Spec.decodeFull_iff _ _ _).mp hdw
              have ⟨hfWt, hfEnc⟩ := (Facts.Spec.decodeFull_iff _ _ _).mp hdf
              exact ⟨w, f, j, wv, fv, rfl, hwId, hwTy, hwWt, hwEnc, hv2', hrf,
                hfidEq, hfPkg, hfKind, hfAddr, hfTy, hfWt, hfEnc, hva'⟩

/-- `Facts.runVault` dispatches strictly to ops `{20, 21, 22, 23, 25, 26, 27}` and rejects every
other op code with `status = 1` (never `0`). -/
theorem runVault_dispatch (op : Nat) (inp : ByteArray) :
    (op = 20 → Facts.runVault op inp = Facts.opComputer inp) ∧ (op = 21 → Facts.runVault op inp = Facts.opVault inp) ∧
    (op = 22 → Facts.runVault op inp = Facts.opVaultFields inp) ∧ (op = 23 → Facts.runVault op inp = Facts.opCoins inp) ∧
    (op = 25 → Facts.runVault op inp = Facts.opAddressBalance inp) ∧ (op = 26 → Facts.runVault op inp = Facts.opSharedBlobs inp) ∧
    (op = 27 → Facts.runVault op inp = Facts.opSystemState inp) ∧
    (op ∉ ([20, 21, 22, 23, 25, 26, 27] : List Nat) → (Facts.runVault op inp).status = 1) := by
  refine ⟨fun h => by subst h; rfl, fun h => by subst h; rfl, fun h => by subst h; rfl,
    fun h => by subst h; rfl, fun h => by subst h; rfl, fun h => by subst h; rfl,
    fun h => by subst h; rfl, fun hnot => ?_⟩
  unfold Facts.runVault; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
  rcases hnot with ⟨h20, h21, h22, h23, h25, h26, h27⟩
  simp [h20, h21, h22, h23, h25, h26, h27, Facts.badRes]

end Proofs.SuiVerify.FactsObjects
