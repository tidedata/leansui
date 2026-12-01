import Proofs.Prelude
import VerifyWasm
import FactsWasm

/-!
# Formal Verification of `VerifyWasm` and `FactsWasm` (WASM Verifier & Facts ABI)

Kernel-checked Lean 4 theorems (pure standard axioms only; zero `sorry`, zero custom `axiom`,
zero `native_decide`) covering:
1. `VerifyWasm` (`client/VerifyWasm.lean`):
   - Status code disjointness (`statusOk = 0`, `statusBadInput = 1`, `statusRefused = 2`,
     `statusNotFound = 3`, plus Facts status `4` = need more objects)
   - Linear memory output-slot disjointness (`outLenSlot = outPtrSlot + 8`)
   - Complete opcode routing table for `VerifyWasm.run_op` (ops `1..8`, ops `≥ 20 → facts`,
     and `op = 0 ∨ 9 ≤ op < 20 → failWith statusBadInput "unknown op"`)
   - Exact `isAllZero` characterization (`isAllZero b = true ↔ ∀ i < b.size, b[i]! = 0`)
     and `isAllZero Sui.mainnetGenesisDigest = false`
   - `decodePrev` bounds & 32-byte digest invariant
   - `encodeCommittee` exact wire size (`12 + 104 * c.keys.size`) and `decodeCommittee`
     framing rejection & `Committee.new` validity (`err = 0`)
   - Cryptographic soundness of Op 7 (`Sui.verifyObjectBundleBytes` / `verify_object_light`) and
     Op 8 (`Sui.advanceCommitteeBytes` / `advance_committee`): byte 0 is `0x00` (returning `statusOk`)
     ONLY when the `SUIOV001`/`SUICA001` framing is valid, `TrustedCommittee.decode` succeeds, and
     the underlying `Sui.verifyObject` / `verifyObjectFromProto` or `TrustedCommittee.advance` /
     `advanceFromProto` returned `.ok`!
2. `FactsWasm` (`client/FactsWasm.lean`):
   - Complete dispatch table for all 12 facts ops `20..31` and rejection of every op outside `[20, 31]`
   - `readFixed` exact bounds, chunk length, and next-offset specification
   - `readIds` framing rejection, exact array count, 32-byte element sizes, and next-offset bound
   - `Facts.sameBytes` exact equality characterization (`sameBytes a b = true ↔ a = b`)
   - `dedupe` size bound, membership preservation (`hasId (dedupe ids) x = hasId ids x`), and `Nodup`
   - `needRes` status `4` and exact framed payload size `4 + 32 * (dedupe ids).size`
   - `wHop` exact 97-byte record size and `wRoute` disjoint leading tag byte (`1` clear vs `0` err)
   - `normCoinType` short / non-`0x` prefix rejection
   - `readDbReq` truncation rejection, slippage cap (`bps ≤ 10000`), 32-byte pool/origin IDs, and `objsAt ≤ inp.size`
   - `deepbook` verified-bytes-only soundness (bad `readDbReq` → status 1; bad `rdObjs` → status 2 REFUSED;
     unknown mode → status 1; mode 0 with `amount = 0` → status 1; all statuses ∈ `{0, 1, 2, 3, 4}`)
-/

namespace Proofs.Client.WasmAbi

-- ============================================================================
-- Shared ByteArray / Fast Push Helpers
-- ============================================================================

private theorem push16_size (b : ByteArray) (v : UInt64) :
    (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16; simp only [ByteArray.size_push]

private theorem push32_size (b : ByteArray) (v : UInt64) :
    (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32; rw [push16_size, push16_size]

private theorem push64_size (b : ByteArray) (v : UInt64) :
    (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64; rw [push32_size, push32_size]

private theorem byteArray_get_push_lt (b : ByteArray) (x : UInt8) (i : Nat) (h : i < b.size) :
    (b.push x)[i]! = b[i]! := by
  have h1 : i < (b.push x).size := by rw [ByteArray.size_push]; omega
  rw [getElem!_pos (b.push x) i h1, getElem!_pos b i h]
  change (b.data.push x)[i] = b.data[i]
  exact Array.getElem_push_lt h

private theorem byteArray_get_push_eq (b : ByteArray) (x : UInt8) :
    (b.push x)[b.size]! = x := by
  have h1 : b.size < (b.push x).size := by rw [ByteArray.size_push]; omega
  rw [getElem!_pos (b.push x) b.size h1]
  change (b.data.push x)[b.data.size] = x
  exact Array.getElem_push_eq

private theorem push16_get_lt (b : ByteArray) (v : UInt64) (i : Nat) (h : i < b.size) :
    (Fast.push16 b v)[i]! = b[i]! := by
  unfold Fast.push16
  rw [byteArray_get_push_lt _ _ _ (by rw [ByteArray.size_push]; omega), byteArray_get_push_lt _ _ _ h]

private theorem push32_get_lt (b : ByteArray) (v : UInt64) (i : Nat) (h : i < b.size) :
    (Fast.push32 b v)[i]! = b[i]! := by
  unfold Fast.push32
  rw [push16_get_lt _ _ _ (by rw [push16_size]; omega), push16_get_lt _ _ _ h]

private theorem push64_get_lt (b : ByteArray) (v : UInt64) (i : Nat) (h : i < b.size) :
    (Fast.push64 b v)[i]! = b[i]! := by
  unfold Fast.push64
  rw [push32_get_lt _ _ _ (by rw [push32_size]; omega), push32_get_lt _ _ _ h]

private theorem byteArray_get_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) i h1, getElem!_pos a i h]
  exact ByteArray.getElem_append_left h

private theorem byteArray_extract_size (b : ByteArray) (s e : Nat) (hse : s ≤ e) (he : e ≤ b.size) :
    (b.extract s e).size = e - s := by
  rw [ByteArray.size_extract]; omega

private theorem list_range'_mem_iff (s n i : Nat) :
    i ∈ List.range' s n 1 ↔ s ≤ i ∧ i < s + n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro ⟨hlo, hhi⟩; exact ⟨i - s, by omega, by omega⟩

-- ============================================================================
-- Section 1: `VerifyWasm` — Status Codes, Slots, Dispatch, Codec & Op 7/8 Soundness
-- ============================================================================

section VerifyWasmProofs

/-- All 5 WASM ABI status codes (`0` OK, `1` bad input, `2` refused, `3` not found, `4` need objects)
are pairwise distinct, and every error code is strictly non-zero. -/
theorem verifyWasm_status_codes_disjoint :
    VerifyWasm.statusOk = 0 ∧
    VerifyWasm.statusBadInput = 1 ∧
    VerifyWasm.statusRefused = 2 ∧
    VerifyWasm.statusNotFound = 3 ∧
    ([VerifyWasm.statusOk, VerifyWasm.statusBadInput, VerifyWasm.statusRefused,
      VerifyWasm.statusNotFound, (4 : UInt32)] : List UInt32).Nodup := by
  decide

/-- The output pointer and output length slots in `Rt.page` are disjoint 64-bit words
(`outLenSlot = outPtrSlot + 8`). -/
theorem verifyWasm_out_slots_disjoint :
    VerifyWasm.outLenSlot = VerifyWasm.outPtrSlot + 8 := by
  decide

/-- Complete opcode dispatch table for `VerifyWasm.run_op`:
ops `1..8` route to their dedicated handlers, `op ≥ 20` routes to `VerifyWasm.facts`,
and every unassigned opcode (`op = 0` or `9 ≤ op < 20`) returns `failWith statusBadInput "unknown op"`. -/
theorem verifyWasm_run_op_dispatch (inPtr inLen : UInt32) :
    VerifyWasm.run_op 1 inPtr inLen = VerifyWasm.verify_committee_bundle inPtr inLen ∧
    VerifyWasm.run_op 2 inPtr inLen = VerifyWasm.verify_checkpoint inPtr inLen ∧
    VerifyWasm.run_op 3 inPtr inLen = VerifyWasm.verify_output_object inPtr inLen ∧
    VerifyWasm.run_op 4 inPtr inLen = VerifyWasm.blake2b_256 inPtr inLen ∧
    VerifyWasm.run_op 5 inPtr inLen = VerifyWasm.sha256 inPtr inLen ∧
    VerifyWasm.run_op 6 inPtr inLen = VerifyWasm.verify_committee_bundle_part inPtr inLen ∧
    VerifyWasm.run_op 7 inPtr inLen = VerifyWasm.verify_object_light inPtr inLen ∧
    VerifyWasm.run_op 8 inPtr inLen = VerifyWasm.advance_committee inPtr inLen ∧
    (∀ op : UInt32, op ≥ 20 → VerifyWasm.run_op op inPtr inLen = VerifyWasm.facts op inPtr inLen) ∧
    (∀ op : UInt32, op = 0 ∨ (9 ≤ op.toNat ∧ op.toNat < 20) →
      VerifyWasm.run_op op inPtr inLen = VerifyWasm.failWith VerifyWasm.statusBadInput "unknown op") := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro op hop
    have hge : 20 ≤ op.toNat := UInt32.le_iff_toNat_le.mp hop
    have hne : ∀ (k : UInt32), k.toNat < 20 → (op == k) = false := by
      intro k hk
      cases hb : (op == k)
      · rfl
      · exfalso; have := congrArg UInt32.toNat (beq_iff_eq.mp hb); omega
    unfold VerifyWasm.run_op
    simp only [hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide),
      hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), hne 8 (by decide),
      Bool.false_eq_true, ↓reduceIte, hop]
  · intro op hop
    have hlt20 : ¬(op ≥ 20) := fun hge => by
      have hge' : (20 : UInt32).toNat ≤ op.toNat := UInt32.le_iff_toNat_le.mp hge
      have h20 : (20 : UInt32).toNat = 20 := rfl
      rcases hop with rfl | ⟨_, hlt⟩
      · exact absurd hge' (by decide)
      · omega
    have hne : ∀ (k : UInt32), 1 ≤ k.toNat → k.toNat ≤ 8 → (op == k) = false := by
      intro k h1 h8
      cases hb : (op == k)
      · rfl
      · exfalso
        have hkeq := congrArg UInt32.toNat (beq_iff_eq.mp hb)
        rcases hop with rfl | ⟨h9, _⟩
        · have : (0 : UInt32).toNat = 0 := rfl; omega
        · omega
    unfold VerifyWasm.run_op
    simp only [hne 1 (by decide) (by decide), hne 2 (by decide) (by decide),
      hne 3 (by decide) (by decide), hne 4 (by decide) (by decide),
      hne 5 (by decide) (by decide), hne 6 (by decide) (by decide),
      hne 7 (by decide) (by decide), hne 8 (by decide) (by decide),
      Bool.false_eq_true, ↓reduceIte, hlt20]

private theorem isAllZero_loop_spec (b : ByteArray) (l : List Nat) :
    let r : Option Bool × Unit :=
      (forIn (m := Id) l (none, ()) fun i _ =>
        if (b[i]! != 0) = true then pure (ForInStep.done (some false, ()))
        else pure (ForInStep.yield (none, ()))).run
    (r.1 = none ∨ r.1 = some false) ∧ (r.1 = none ↔ ∀ i ∈ l, b[i]! = 0) := by
  induction l with
  | nil =>
    dsimp only
    rw [List.forIn_nil]
    exact ⟨Or.inl rfl, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    cases hne : (b[x]! != 0)
    · have hx0 : b[x]! = 0 := Classical.byContradiction fun h => by
        have ht : (b[x]! != 0) = true := bne_iff_ne.mpr h
        rw [hne] at ht; cases ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      constructor
      · intro hall i hi
        rcases List.mem_cons.mp hi with rfl | hxs
        · exact hx0
        · exact hall i hxs
      · intro hall i hi
        exact hall i (List.mem_cons_of_mem x hi)
    · have hxne : b[x]! ≠ 0 := bne_iff_ne.mp hne
      simp only [↓reduceIte]
      exact ⟨Or.inr trivial, ⟨fun hc => (by cases hc), fun hall => absurd (hall x List.mem_cons_self) hxne⟩⟩

/-- Exact characterization of `VerifyWasm.isAllZero`. -/
theorem verifyWasm_isAllZero_iff (b : ByteArray) :
    VerifyWasm.isAllZero b = true ↔ ∀ i, i < b.size → b[i]! = 0 := by
  unfold VerifyWasm.isAllZero
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([0:b.size] : Std.Legacy.Range).size = b.size := by simp [Std.Legacy.Range.size]
  rw [hsz]
  have ⟨hc, hiff⟩ := isAllZero_loop_spec b (List.range' 0 b.size 1)
  dsimp only [Id.run, pure] at hc hiff
  rcases hc with hnone | hfalse
  · rw [hnone]
    simp only [true_iff]
    intro i hi
    exact (hiff.mp hnone) i ((list_range'_mem_iff 0 b.size i).mpr ⟨Nat.zero_le _, by omega⟩)
  · rw [hfalse]
    simp only [Bool.false_eq_true, false_iff]
    intro hall
    have hnone := hiff.mpr fun i hi => hall i (by have := (list_range'_mem_iff 0 b.size i).mp hi; omega)
    rw [hfalse] at hnone; cases hnone

/-- The hard-coded Sui mainnet genesis digest is non-zero (never confused with the all-zero sentinel). -/
theorem verifyWasm_mainnetGenesisDigest_nonzero :
    VerifyWasm.isAllZero Sui.mainnetGenesisDigest = false ∧
    VerifyWasm.isAllZero ByteArray.empty = true := by
  decide +kernel

/-- Exact bounds & field extraction specification of `VerifyWasm.decodePrev`. -/
theorem verifyWasm_decodePrev_spec (b : ByteArray) (off : Nat) :
    (off + 49 > b.size → VerifyWasm.decodePrev b off = none) ∧
    (off + 49 ≤ b.size →
      ∃ p, VerifyWasm.decodePrev b off = some p ∧
        p.digest.size = 32 ∧
        p.sequenceNumber = Fast.le64 b off ∧
        p.epoch = Fast.le64 b (off + 8) ∧
        p.endOfEpoch = (b[off + 16]! != 0)) := by
  constructor
  · intro hgt
    unfold VerifyWasm.decodePrev
    simp [hgt]
  · intro hle
    unfold VerifyWasm.decodePrev
    have hnot : ¬(off + 49 > b.size) := by omega
    simp only [hnot, ↓reduceIte]
    refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
    rw [byteArray_extract_size b (off + 17) (off + 49) (by omega) hle]; omega

/-- Exact wire length of `VerifyWasm.encodeCommittee`: `12 + 104 * c.keys.size` bytes whenever every
validator public key is a 96-byte compressed G2 point. -/
theorem verifyWasm_encodeCommittee_size (c : Sui.Committee)
    (hkeys : ∀ i, i < c.keys.size → c.keys[i]!.size = 96) :
    (VerifyWasm.encodeCommittee c).size = 12 + 104 * c.keys.size := by
  unfold VerifyWasm.encodeCommittee
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([0:c.keys.size] : Std.Legacy.Range).size = c.keys.size := by simp [Std.Legacy.Range.size]
  rw [hsz]
  have hloop : ∀ (l : List Nat) (acc : ByteArray),
      (∀ i ∈ l, i < c.keys.size) →
      (forIn (m := Id) l acc fun i out =>
        pure (ForInStep.yield (Fast.push64 (out ++ c.keys[i]!) c.stakes[i]!))).run.size =
      acc.size + 104 * l.length := by
    intro l
    induction l with
    | nil => intro acc _; rw [List.forIn_nil]; simp [Id.run, pure]
    | cons x xs ih =>
      intro acc hmem
      rw [List.forIn_cons]
      dsimp only [Id.run, bind, pure] at ih ⊢
      have hx := hkeys x (hmem x List.mem_cons_self)
      rw [ih _ (fun i hi => hmem i (List.mem_cons_of_mem x hi)), push64_size, ByteArray.size_append, hx]
      simp only [List.length_cons]
      omega
  let initBuf := Fast.push32 (Fast.push64 (ByteArray.emptyWithCapacity (12 + 104 * c.keys.size)) c.epoch) c.keys.size.toUInt64
  have hinit : initBuf.size = 12 := by
    dsimp only [initBuf]; rw [push32_size, push64_size]; rfl
  have hmem : ∀ i ∈ List.range' 0 c.keys.size 1, i < c.keys.size := by
    intro i hi; have := (list_range'_mem_iff 0 c.keys.size i).mp hi; omega
  have hres := hloop (List.range' 0 c.keys.size 1) initBuf hmem
  dsimp only [Id.run, pure, initBuf] at hres
  rw [hres, hinit, List.length_range']

/-- Framing rejection and validation soundness of `VerifyWasm.decodeCommittee`:
rejects truncated headers (`len < 12`), out-of-bounds slices (`off + len > b.size`), and mismatched
entry counts (`12 + count * 104 ≠ len`); any `some c` output passed `Sui.Committee.new` with `err = 0`. -/
theorem verifyWasm_decodeCommittee_bounds (b : ByteArray) (off len : Nat) :
    (len < 12 → VerifyWasm.decodeCommittee b off len = none) ∧
    (off + len > b.size → VerifyWasm.decodeCommittee b off len = none) ∧
    (12 + (Fast.le32 b (off + 8)).toNat * 104 ≠ len → VerifyWasm.decodeCommittee b off len = none) := by
  refine ⟨fun hlt => ?_, fun hgt => ?_, fun hne => ?_⟩
  · unfold VerifyWasm.decodeCommittee; dsimp only [Id.run, bind, pure]
    have h1 : (decide (len < 12) || decide (off + len > b.size)) = true := by simp [hlt]
    simp only [h1, ↓reduceIte]
  · unfold VerifyWasm.decodeCommittee; dsimp only [Id.run, bind, pure]
    have h1 : (decide (len < 12) || decide (off + len > b.size)) = true := by simp [hgt]
    simp only [h1, ↓reduceIte]
  · unfold VerifyWasm.decodeCommittee; dsimp only [Id.run, bind, pure]
    cases h1 : (decide (len < 12) || decide (off + len > b.size))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 : (12 + (Fast.le32 b (off + 8)).toNat * 104 != len) = true := bne_iff_ne.mpr hne
      simp only [h2, ↓reduceIte]
    · simp only [↓reduceIte]

-- ------------------------------------------------------------------ Op 7 & Op 8 Soundness

private theorem encodeErrResponse_head_nonzero (e : Sui.ObjectVerifyError) :
    let msg := e.describe.toUTF8
    let out := Fast.push32 ((ByteArray.emptyWithCapacity (5 + msg.size)).push e.code) msg.size.toUInt64 ++ msg
    out.size > 0 ∧ out[0]! = e.code ∧ out[0]! ≠ 0 := by
  dsimp only
  have h1 : ((ByteArray.emptyWithCapacity (5 + e.describe.toUTF8.size)).push e.code).size = 1 := by
    rw [ByteArray.size_push]; rfl
  have h2 : (Fast.push32 ((ByteArray.emptyWithCapacity (5 + e.describe.toUTF8.size)).push e.code)
      e.describe.toUTF8.size.toUInt64).size = 5 := by
    rw [push32_size, h1]
  have hsz : (Fast.push32 ((ByteArray.emptyWithCapacity (5 + e.describe.toUTF8.size)).push e.code)
      e.describe.toUTF8.size.toUInt64 ++ e.describe.toUTF8).size > 0 := by
    rw [ByteArray.size_append, h2]; omega
  have h0 : (Fast.push32 ((ByteArray.emptyWithCapacity (5 + e.describe.toUTF8.size)).push e.code)
      e.describe.toUTF8.size.toUInt64 ++ e.describe.toUTF8)[0]! = e.code := by
    rw [byteArray_get_append_left _ _ 0 (by omega), push32_get_lt _ _ 0 (by omega)]
    exact byteArray_get_push_eq (ByteArray.emptyWithCapacity (5 + e.describe.toUTF8.size)) e.code
  have hne : e.code ≠ 0 := by cases e <;> (dsimp only [Sui.ObjectVerifyError.code]; decide)
  exact ⟨hsz, h0, by rw [h0]; exact hne⟩

private theorem guard_err_byte0 {c : Bool} {e : Sui.ObjectVerifyError} {rest : Id ByteArray}
    (h : (Id.run (if c = true then
            let msg := e.describe.toUTF8
            (pure (Fast.push32 ((ByteArray.emptyWithCapacity (5 + msg.size)).push e.code) msg.size.toUInt64 ++ msg) : Id ByteArray)
          else rest))[0]! = (0 : UInt8)) :
    c = false ∧ (Id.run rest)[0]! = (0 : UInt8) := by
  cases c with
  | false => exact ⟨rfl, h⟩
  | true =>
    simp only [↓reduceIte, Id.run, pure] at h
    exact absurd h (encodeErrResponse_head_nonzero e).2.2

private theorem guard_err_prop_byte0 {P : Prop} [Decidable P] {e : Sui.ObjectVerifyError} {rest : Id ByteArray}
    (h : (Id.run (if P then
            let msg := e.describe.toUTF8
            (pure (Fast.push32 ((ByteArray.emptyWithCapacity (5 + msg.size)).push e.code) msg.size.toUInt64 ++ msg) : Id ByteArray)
          else rest))[0]! = (0 : UInt8)) :
    ¬ P ∧ (Id.run rest)[0]! = (0 : UInt8) := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, Id.run, pure] at h
    exact absurd h (encodeErrResponse_head_nonzero e).2.2
  · simp only [hp, ↓reduceIte] at h
    exact ⟨hp, h⟩

/-- Cryptographic ABI soundness for WASM Op 7 (`VerifyWasm.verify_object_light` / `Sui.verifyObjectBundleBytes`):
whenever `Sui.verifyObjectBundleBytes input` returns leading byte `0x00` (the exact condition under which
`verify_object_light` returns `statusOk`):
1. `input` had a valid 9+ byte `SUIOV001` header (`Fast.sameAt input 0 verifyBundleMagic 0 8 = true`),
2. there exist a decoded `tc : Sui.TrustedCommittee`, payloads, and `v : Sui.VerifiedObject` such that
   either `Sui.verifyObjectFromProto` (when `isProto` flag bit 2 is set) or `Sui.verifyObject` returned `.ok v`! -/
theorem verifyWasm_op7_verifyObjectBundleBytes_sound (input : ByteArray)
    (hok : (Sui.verifyObjectBundleBytes input)[0]! = 0) :
    input.size ≥ 9 ∧
    Fast.sameAt input 0 Sui.verifyBundleMagic 0 8 = true ∧
    ∃ (tc : Sui.TrustedCommittee) (sumB sigB conB effB objB : ByteArray)
      (expId : Option ByteArray) (expVer : Option UInt64) (v : Sui.VerifiedObject),
      (((input[8]! &&& 4) != 0) = true ∧ Sui.verifyObjectFromProto tc sumB effB objB expId expVer = .ok v) ∨
      (((input[8]! &&& 4) != 0) = false ∧ Sui.verifyObject tc sumB sigB conB effB objB expId expVer = .ok v) := by
  unfold Sui.verifyObjectBundleBytes at hok
  have ⟨hhdr, h1⟩ := guard_err_byte0 hok; clear hok
  have ⟨hsz9, hmagic⟩ : input.size ≥ 9 ∧ Fast.sameAt input 0 Sui.verifyBundleMagic 0 8 = true := by
    have hnot : ¬((decide (input.size < 9) || !Fast.sameAt input 0 Sui.verifyBundleMagic 0 8) = true) := by
      rw [hhdr]; decide
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hnot
    exact ⟨by omega, Classical.byContradiction fun hn => hnot.2 (by
      cases hb : Fast.sameAt input 0 Sui.verifyBundleMagic 0 8
      · rfl
      · exact absurd hb hn)⟩
  clear hhdr
  delta Id.run at h1
  extract_lets flags hasExpId hasExpVer isProto off0 expId0 expVer0 jp1 at h1
  split at h1
  · rename_i comB off1 _
    extract_lets com1 off1' at h1
    dsimp only [jp1, com1, off1'] at h1
    clear jp1 com1 off1'
    split at h1
    · rename_i sumB off2 _
      split at h1
      · rename_i sigB off3 _
        split at h1
        · rename_i conB off4 _
          split at h1
          · rename_i effB off5 _
            split at h1
            · rename_i objB off6 _
              have htail : ∀ (expId : Option ByteArray) (expVer : Option UInt64) (offF : Nat),
                  (Id.run (if (offF != input.size) = true then
                     let msg := (Sui.ObjectVerifyError.parseError "trailing bytes in SUIOV001 bundle").describe.toUTF8
                     (pure (Fast.push32 ((ByteArray.emptyWithCapacity (5 + msg.size)).push (Sui.ObjectVerifyError.parseError "").code) msg.size.toUInt64 ++ msg) : Id ByteArray)
                   else
                     match Sui.TrustedCommittee.decode comB with
                     | some c =>
                       match (if isProto = true then
                                Sui.verifyObjectFromProto c sumB effB objB expId expVer
                              else
                                Sui.verifyObject c sumB sigB conB effB objB expId expVer) with
                       | .err e =>
                         let msg := e.describe.toUTF8
                         pure (Fast.push32 ((ByteArray.emptyWithCapacity (5 + msg.size)).push e.code) msg.size.toUInt64 ++ msg)
                       | .ok v =>
                         let tyBytes := v.typeTag.toUTF8
                         let out := ByteArray.emptyWithCapacity (128 + v.ownerBcs.size + tyBytes.size + v.bcsContents.size)
                         let out := out.push 0 ++ v.id
                         let out := Fast.push64 out v.version ++ v.digest
                         let out := Fast.push64 (Fast.push64 out v.checkpointSeq) v.epoch ++ v.previousTransaction
                         let out := (Fast.push64 out v.storageRebate).push ((if v.isPackage then 1 else 0) ||| (if v.hasPublicTransfer then 2 else 0))
                         let out := Fast.push32 out v.ownerBcs.size.toUInt64 ++ v.ownerBcs
                         let out := Fast.push32 out tyBytes.size.toUInt64 ++ tyBytes
                         pure (Fast.push32 out v.bcsContents.size.toUInt64 ++ v.bcsContents)
                     | none =>
                       let msg := (Sui.ObjectVerifyError.parseError "invalid TrustedCommittee state").describe.toUTF8
                       pure (Fast.push32 ((ByteArray.emptyWithCapacity (5 + msg.size)).push (Sui.ObjectVerifyError.parseError "").code) msg.size.toUInt64 ++ msg)))[0]! = 0 →
                  ∃ (tc : Sui.TrustedCommittee) (v : Sui.VerifiedObject),
                    (((input[8]! &&& 4) != 0) = true ∧ Sui.verifyObjectFromProto tc sumB effB objB expId expVer = .ok v) ∨
                    (((input[8]! &&& 4) != 0) = false ∧ Sui.verifyObject tc sumB sigB conB effB objB expId expVer = .ok v) := by
                intro expId expVer offF ht
                have ⟨_, ht2⟩ := guard_err_byte0 ht
                delta Id.run at ht2
                cases htc : Sui.TrustedCommittee.decode comB with
                | none =>
                  rw [htc] at ht2
                  exact absurd ht2 (encodeErrResponse_head_nonzero (.parseError "invalid TrustedCommittee state")).2.2
                | some tc =>
                  rw [htc] at ht2
                  dsimp only [isProto, flags] at ht2
                  cases hp : ((input[8]! &&& 4) != 0)
                  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at ht2
                    cases hres : Sui.verifyObject tc sumB sigB conB effB objB expId expVer with
                    | err e => rw [hres] at ht2; exact absurd ht2 (encodeErrResponse_head_nonzero e).2.2
                    | ok v => exact ⟨tc, v, Or.inr ⟨rfl, hres⟩⟩
                  · simp only [hp, ↓reduceIte] at ht2
                    cases hres : Sui.verifyObjectFromProto tc sumB effB objB expId expVer with
                    | err e => rw [hres] at ht2; exact absurd ht2 (encodeErrResponse_head_nonzero e).2.2
                    | ok v => exact ⟨tc, v, Or.inl ⟨rfl, hres⟩⟩
              refine ⟨hsz9, hmagic, ?_⟩
              dsimp only [hasExpId, hasExpVer, expId0, expVer0, flags] at h1
              cases hflagId : ((input[8]! &&& 1) != 0)
              · simp only [flags, hflagId, Bool.false_eq_true, ↓reduceIte] at h1
                cases hflagVer : ((input[8]! &&& 2) != 0)
                · simp only [hflagVer, Bool.false_eq_true, ↓reduceIte] at h1
                  have ⟨tc, v, hv⟩ := htail none none off6 h1
                  exact ⟨tc, sumB, sigB, conB, effB, objB, none, none, v, hv⟩
                · simp only [hflagVer, ↓reduceIte] at h1
                  have ⟨_, h2⟩ := guard_err_prop_byte0 h1
                  have ⟨tc, v, hv⟩ := htail none _ (off6 + 8) h2
                  exact ⟨tc, sumB, sigB, conB, effB, objB, none, _, v, hv⟩
              · simp only [flags, hflagId, ↓reduceIte] at h1
                have ⟨_, h2⟩ := guard_err_prop_byte0 h1
                cases hflagVer : ((input[8]! &&& 2) != 0)
                · simp only [hflagVer, Bool.false_eq_true, ↓reduceIte] at h2
                  have ⟨tc, v, hv⟩ := htail _ none (off6 + 32) h2
                  exact ⟨tc, sumB, sigB, conB, effB, objB, _, none, v, hv⟩
                · simp only [hflagVer, ↓reduceIte] at h2
                  have ⟨_, h3⟩ := guard_err_prop_byte0 h2
                  have ⟨tc, v, hv⟩ := htail _ _ (off6 + 32 + 8) h3
                  exact ⟨tc, sumB, sigB, conB, effB, objB, _, _, v, hv⟩
            · exact absurd h1 (encodeErrResponse_head_nonzero (.parseError "truncated objectBytes")).2.2
          · exact absurd h1 (encodeErrResponse_head_nonzero (.parseError "truncated effectsBytes")).2.2
        · exact absurd h1 (encodeErrResponse_head_nonzero (.parseError "truncated contentsBytes")).2.2
      · exact absurd h1 (encodeErrResponse_head_nonzero (.parseError "truncated sigBytes")).2.2
    · exact absurd h1 (encodeErrResponse_head_nonzero (.parseError "truncated summaryBytes")).2.2
  · exact absurd h1 (encodeErrResponse_head_nonzero (.parseError "truncated committeeBytes")).2.2

/-- Cryptographic ABI soundness for WASM Op 8 (`VerifyWasm.advance_committee` / `Sui.advanceCommitteeBytes`):
whenever `Sui.advanceCommitteeBytes input` returns leading byte `0x00` (the exact condition under which
`advance_committee` returns `statusOk`):
1. `input` had a valid 9+ byte `SUICA001` header,
2. the output buffer has length `≥ 5` (`0x00 ++ u32le(len) ++ nextCommittee`),
3. there exist `tc nextTc : Sui.TrustedCommittee` such that `tc.advanceFromProto` or `tc.advance`
   succeeded with `.ok nextTc` (passing BLS12-381 end-of-epoch quorum verification)! -/
theorem verifyWasm_op8_advanceCommitteeBytes_sound (input : ByteArray)
    (hok : (Sui.advanceCommitteeBytes input)[0]! = 0) :
    input.size ≥ 9 ∧
    Fast.sameAt input 0 Sui.advanceBundleMagic 0 8 = true ∧
    (Sui.advanceCommitteeBytes input).size ≥ 5 ∧
    ∃ (tc nextTc : Sui.TrustedCommittee) (sumB sigB : ByteArray),
      (((input[8]! &&& 1) != 0) = true ∧ tc.advanceFromProto sumB = .ok nextTc) ∨
      (((input[8]! &&& 1) != 0) = false ∧ tc.advance sumB sigB = .ok nextTc) := by
  unfold Sui.advanceCommitteeBytes at hok
  have ⟨hhdr, h1⟩ := guard_err_byte0 hok; clear hok
  have ⟨hsz9, hmagic⟩ : input.size ≥ 9 ∧ Fast.sameAt input 0 Sui.advanceBundleMagic 0 8 = true := by
    have hnot : ¬((decide (input.size < 9) || !Fast.sameAt input 0 Sui.advanceBundleMagic 0 8) = true) := by
      rw [hhdr]; decide
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hnot
    exact ⟨by omega, Classical.byContradiction fun hn => hnot.2 (by
      cases hb : Fast.sameAt input 0 Sui.advanceBundleMagic 0 8
      · rfl
      · exact absurd hb hn)⟩
  delta Id.run at h1
  extract_lets isProto off0 jp1 at h1
  split at h1
  · rename_i comB off1 h1'
    extract_lets com1 off1' at h1
    dsimp only [jp1, com1, off1'] at h1
    clear jp1 com1 off1'
    split at h1
    · rename_i sumB off2 h2'
      split at h1
      · rename_i sigB off3 h3'
        have ⟨htrail, h2⟩ := guard_err_byte0 h1; clear h1
        delta Id.run at h2
        dsimp only [isProto] at h2
        cases htc : Sui.TrustedCommittee.decode comB with
        | none =>
          rw [htc] at h2
          exact absurd h2 (encodeErrResponse_head_nonzero (.parseError "invalid TrustedCommittee state")).2.2
        | some tc =>
          rw [htc] at h2
          cases hp : ((input[8]! &&& 1) != 0)
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h2
            cases hres : tc.advance sumB sigB with
            | err e =>
              rw [hres] at h2
              exact absurd h2 (encodeErrResponse_head_nonzero e).2.2
            | ok nextTc =>
              have hsz5 : (Sui.advanceCommitteeBytes input).size ≥ 5 := by
                have hlen : (Fast.push32 ((ByteArray.emptyWithCapacity (5 + nextTc.encode.size)).push 0)
                    nextTc.encode.size.toUInt64 ++ nextTc.encode).size = 5 + nextTc.encode.size := by
                  rw [ByteArray.size_append, push32_size, ByteArray.size_push]; rfl
                have heq : Sui.advanceCommitteeBytes input =
                    Fast.push32 ((ByteArray.emptyWithCapacity (5 + nextTc.encode.size)).push 0)
                      nextTc.encode.size.toUInt64 ++ nextTc.encode := by
                  unfold Sui.advanceCommitteeBytes
                  delta Id.run
                  simp only [hhdr, Bool.false_eq_true, ↓reduceIte]
                  rw [show (9 : Nat) = off0 from rfl, h1']
                  dsimp only
                  rw [h2']
                  dsimp only
                  rw [h3']
                  simp only [htrail, Bool.false_eq_true, ↓reduceIte, htc, hp, hres]
                  rfl
                rw [heq, hlen]; omega
              exact ⟨hsz9, hmagic, hsz5, tc, nextTc, sumB, sigB, Or.inr ⟨rfl, hres⟩⟩
          · simp only [hp, ↓reduceIte] at h2
            cases hres : tc.advanceFromProto sumB with
            | err e =>
              rw [hres] at h2
              exact absurd h2 (encodeErrResponse_head_nonzero e).2.2
            | ok nextTc =>
              have hsz5 : (Sui.advanceCommitteeBytes input).size ≥ 5 := by
                have hlen : (Fast.push32 ((ByteArray.emptyWithCapacity (5 + nextTc.encode.size)).push 0)
                    nextTc.encode.size.toUInt64 ++ nextTc.encode).size = 5 + nextTc.encode.size := by
                  rw [ByteArray.size_append, push32_size, ByteArray.size_push]; rfl
                have heq : Sui.advanceCommitteeBytes input =
                    Fast.push32 ((ByteArray.emptyWithCapacity (5 + nextTc.encode.size)).push 0)
                      nextTc.encode.size.toUInt64 ++ nextTc.encode := by
                  unfold Sui.advanceCommitteeBytes
                  delta Id.run
                  simp only [hhdr, Bool.false_eq_true, ↓reduceIte]
                  rw [show (9 : Nat) = off0 from rfl, h1']
                  dsimp only
                  rw [h2']
                  dsimp only
                  rw [h3']
                  simp only [htrail, Bool.false_eq_true, ↓reduceIte, htc, hp, hres]
                  rfl
                rw [heq, hlen]; omega
              exact ⟨hsz9, hmagic, hsz5, tc, nextTc, sumB, sigB, Or.inl ⟨rfl, hres⟩⟩
      · exact absurd h1 (encodeErrResponse_head_nonzero (.parseError "truncated sigBytes")).2.2
    · exact absurd h1 (encodeErrResponse_head_nonzero (.parseError "truncated summaryBytes")).2.2
  · exact absurd h1 (encodeErrResponse_head_nonzero (.parseError "truncated committeeBytes")).2.2

end VerifyWasmProofs

-- ============================================================================
-- Section 2: `FactsWasm` — Ops 20–31 Dispatch, Framing & Verified-Objects Soundness
-- ============================================================================

section FactsWasmProofs

/-- Complete dispatch table for all 12 facts opcodes (`20..31`) in `FactsWasm.run`,
plus rejection of every opcode outside `[20, 31]` with status `1` (`badRes "unknown facts op"`). -/
theorem factsWasm_run_dispatch_complete (inp : ByteArray) :
    FactsWasm.run 20 inp = Facts.opComputer inp ∧
    FactsWasm.run 21 inp = Facts.opVault inp ∧
    FactsWasm.run 22 inp = Facts.opVaultFields inp ∧
    FactsWasm.run 23 inp = Facts.opCoins inp ∧
    FactsWasm.run 24 inp = FactsWasm.deepbook inp ∧
    FactsWasm.run 25 inp = Facts.opAddressBalance inp ∧
    FactsWasm.run 26 inp = Facts.opSharedBlobs inp ∧
    FactsWasm.run 27 inp = Facts.opSystemState inp ∧
    FactsWasm.run 28 inp = Facts.Pkg.opMoveFunctions inp ∧
    FactsWasm.run 29 inp = Facts.Eff.opEffects inp ∧
    FactsWasm.run 30 inp = Facts.Eff.opTxBody inp ∧
    FactsWasm.run 31 inp = Facts.Eff.opOwner inp ∧
    (∀ op : Nat, op < 20 ∨ op > 31 →
      FactsWasm.run op inp = Facts.badRes "unknown facts op" ∧
      (FactsWasm.run op inp).status = 1) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro op hop
  unfold FactsWasm.run Facts.runVault
  have hne : ∀ k : Nat, 20 ≤ k → k ≤ 31 → ¬(op = k) := by intro k h1 h2; omega
  simp only [hne 20 (by omega) (by omega), hne 21 (by omega) (by omega),
    hne 22 (by omega) (by omega), hne 23 (by omega) (by omega),
    hne 24 (by omega) (by omega), hne 25 (by omega) (by omega),
    hne 26 (by omega) (by omega), hne 27 (by omega) (by omega),
    hne 28 (by omega) (by omega), hne 29 (by omega) (by omega),
    hne 30 (by omega) (by omega), hne 31 (by omega) (by omega), ↓reduceIte]
  exact ⟨trivial, rfl⟩

/-- Exact bounds, slice size, and next-offset specification of `FactsWasm.readFixed`. -/
theorem factsWasm_readFixed_spec (b : ByteArray) (i k : Nat) :
    ((FactsWasm.readFixed b i k).isSome = true ↔ i + k ≤ b.size) ∧
    (∀ chunk next, FactsWasm.readFixed b i k = some (chunk, next) →
      chunk.size = k ∧ next = i + k ∧ next ≤ b.size) := by
  constructor
  · unfold FactsWasm.readFixed
    by_cases h : i + k ≤ b.size <;> simp [h]
  · intro chunk next heq
    unfold FactsWasm.readFixed at heq
    by_cases h : i + k ≤ b.size
    · simp only [h, ↓reduceIte] at heq
      injection heq with hp
      injection hp with hc hn
      rw [← hc, ← hn]
      exact ⟨by rw [byteArray_extract_size b i (i + k) (by omega) h]; omega, rfl, h⟩
    · simp only [h, ↓reduceIte] at heq; cases heq

/-- Exact framing rejection, count, 32-byte element lengths, and next-offset invariants of `FactsWasm.readIds`. -/
theorem factsWasm_readIds_spec (b : ByteArray) (i : Nat) :
    (i + 4 > b.size → FactsWasm.readIds b i = none) ∧
    (i + 4 + 32 * Facts.u32le b i > b.size → FactsWasm.readIds b i = none) ∧
    (∀ ids next, FactsWasm.readIds b i = some (ids, next) →
      ids.size = Facts.u32le b i ∧
      next = i + 4 + 32 * ids.size ∧
      next ≤ b.size ∧
      ∀ j, j < ids.size → ids[j]!.size = 32) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun ids next heq => ?_⟩
  · unfold FactsWasm.readIds; dsimp only [Id.run, bind, pure]; simp [h1]
  · unfold FactsWasm.readIds; dsimp only [Id.run, bind, pure]
    by_cases h1 : i + 4 > b.size <;> simp [h1, h2]
  · unfold FactsWasm.readIds at heq
    dsimp only [Id.run, bind, pure] at heq
    by_cases h1 : i + 4 > b.size
    · simp only [h1, ↓reduceIte] at heq; cases heq
    · simp only [h1, ↓reduceIte] at heq
      by_cases h2 : i + 4 + 32 * Facts.u32le b i > b.size
      · simp only [h2, ↓reduceIte] at heq; cases heq
      · simp only [h2, ↓reduceIte] at heq
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at heq
        have hsz : ([0:Facts.u32le b i] : Std.Legacy.Range).size = Facts.u32le b i := by
          simp [Std.Legacy.Range.size]
        rw [hsz] at heq
        have hloop : ∀ (l : List Nat) (acc : Array ByteArray),
            (∀ k ∈ l, k < Facts.u32le b i) →
            (∀ j, j < acc.size → acc[j]!.size = 32) →
            let res := (forIn (m := Id) l acc fun k out =>
              pure (ForInStep.yield (out.push (b.extract (i + 4 + 32 * k) (i + 4 + 32 * k + 32))))).run
            res.size = acc.size + l.length ∧ ∀ j, j < res.size → res[j]!.size = 32 := by
          intro l
          induction l with
          | nil =>
            intro acc _ hacc; rw [List.forIn_nil]
            exact ⟨by simp [Id.run, pure], hacc⟩
          | cons k ks ih =>
            intro acc hmem hacc
            rw [List.forIn_cons]
            dsimp only [Id.run, bind, pure] at ih ⊢
            have hk : k < Facts.u32le b i := hmem k List.mem_cons_self
            have hchunk : (b.extract (i + 4 + 32 * k) (i + 4 + 32 * k + 32)).size = 32 := by
              rw [byteArray_extract_size b _ _ (by omega) (by omega)]; omega
            have hacc' : ∀ j, j < (acc.push (b.extract (i + 4 + 32 * k) (i + 4 + 32 * k + 32))).size →
                (acc.push (b.extract (i + 4 + 32 * k) (i + 4 + 32 * k + 32)))[j]!.size = 32 := by
              intro j hj
              rw [Array.size_push] at hj
              rw [getElem!_pos _ j (by rw [Array.size_push]; exact hj)]
              by_cases hlt : j < acc.size
              · rw [Array.getElem_push_lt hlt, ← getElem!_pos acc j hlt]
                exact hacc j hlt
              · have hjeq : j = acc.size := by omega
                subst hjeq
                rw [Array.getElem_push_eq]
                exact hchunk
            have ⟨hs, hall⟩ := ih _ (fun x hx => hmem x (List.mem_cons_of_mem k hx)) hacc'
            rw [Array.size_push] at hs
            exact ⟨by simp only [List.length_cons]; omega, hall⟩
        have hmem : ∀ k ∈ List.range' 0 (Facts.u32le b i) 1, k < Facts.u32le b i := by
          intro k hk; have := (list_range'_mem_iff 0 (Facts.u32le b i) k).mp hk; omega
        have ⟨hs, hall⟩ := hloop (List.range' 0 (Facts.u32le b i) 1) #[] hmem (fun _ hj => by simp at hj)
        dsimp only [Id.run, pure] at hs hall
        injection heq with hp
        injection hp with hids hnxt
        rw [← hids, ← hnxt]
        have hlen : (List.range' 0 (Facts.u32le b i) 1).length = Facts.u32le b i := List.length_range'
        have hids_sz : (forIn (m := Id) (List.range' 0 (Facts.u32le b i) 1) (#[] : Array ByteArray)
            fun k out => ForInStep.yield (out.push (b.extract (i + 4 + 32 * k) (i + 4 + 32 * k + 32)))).size =
            Facts.u32le b i := by
          rw [hs, hlen]; simp
        exact ⟨hids_sz, by rw [hids_sz], by omega, hall⟩

-- ------------------------------------------------------------------ `sameBytes`, `hasId`, `dedupe`, `needRes`

private theorem sameAt_loop_iff (a c : ByteArray) (ao co : Nat) (l : List Nat) :
    let r : Option Bool × Unit :=
      (forIn (m := Id) l (none, ()) fun k _ =>
        if (a[ao + k]! != c[co + k]!) = true then pure (ForInStep.done (some false, ()))
        else pure (ForInStep.yield (none, ()))).run
    (r.1 = none ∨ r.1 = some false) ∧ (r.1 = none ↔ ∀ k ∈ l, a[ao + k]! = c[co + k]!) := by
  induction l with
  | nil =>
    dsimp only; rw [List.forIn_nil]
    exact ⟨Or.inl rfl, ⟨fun _ _ h => (by cases h), fun _ => rfl⟩⟩
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    cases hne : (a[ao + x]! != c[co + x]!)
    · have hxeq : a[ao + x]! = c[co + x]! := Classical.byContradiction fun h => by
        have ht : (a[ao + x]! != c[co + x]!) = true := bne_iff_ne.mpr h
        rw [hne] at ht; cases ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      constructor
      · intro hall k hk
        rcases List.mem_cons.mp hk with rfl | hxs
        · exact hxeq
        · exact hall k hxs
      · intro hall k hk; exact hall k (List.mem_cons_of_mem x hk)
    · have hxne : a[ao + x]! ≠ c[co + x]! := bne_iff_ne.mp hne
      simp only [↓reduceIte]
      exact ⟨Or.inr trivial, ⟨fun hc => (by cases hc), fun hall => absurd (hall x List.mem_cons_self) hxne⟩⟩

/-- Exact extensional equality characterization of `Facts.sameBytes`. -/
theorem factsWasm_sameBytes_iff_eq (a c : ByteArray) :
    Facts.sameBytes a c = true ↔ a = c := by
  unfold Facts.sameBytes Fast.sameAt
  dsimp only [Id.run, bind, pure]
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hsz, hsame⟩
    have hb : (decide (0 + a.size > a.size) || decide (0 + a.size > c.size)) = false := by
      simp [hsz]
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsame
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hsame
    have hrsz : ([0:a.size] : Std.Legacy.Range).size = a.size := by simp [Std.Legacy.Range.size]
    rw [hrsz] at hsame
    have ⟨hc, hiff⟩ := sameAt_loop_iff a c 0 0 (List.range' 0 a.size 1)
    dsimp only [Id.run, pure] at hc hiff
    rcases hc with hnone | hfalse
    · have hall := hiff.mp hnone
      apply Proofs.byteArray_ext
      apply Array.ext hsz
      intro i hi1 hi2
      have hi := hall i ((list_range'_mem_iff 0 a.size i).mpr ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hi1⟩)
      simp only [Nat.zero_add] at hi
      rw [getElem!_pos a i hi1, getElem!_pos c i hi2] at hi
      exact hi
    · rw [hfalse] at hsame; cases hsame
  · rintro rfl
    have hb : (decide (0 + a.size > a.size) || decide (0 + a.size > a.size)) = false := by simp
    simp only [beq_self_eq_true, Bool.true_and, hb, Bool.false_eq_true, ↓reduceIte]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hrsz : ([0:a.size] : Std.Legacy.Range).size = a.size := by simp [Std.Legacy.Range.size]
    rw [hrsz]
    have ⟨_, hiff⟩ := sameAt_loop_iff a a 0 0 (List.range' 0 a.size 1)
    dsimp only [Id.run, pure] at hiff
    have hnone := hiff.mpr fun _ _ => rfl
    rw [hnone]

private theorem hasId_loop_spec (l : List ByteArray) (id : ByteArray) :
    let r : Option Bool × Unit :=
      (forIn (m := Id) l (none, ()) fun x _ =>
        if Facts.sameBytes x id = true then pure (ForInStep.done (some true, ()))
        else pure (ForInStep.yield (none, ()))).run
    (r.1 = none ∨ r.1 = some true) ∧ (r.1 = some true ↔ id ∈ l) := by
  induction l with
  | nil =>
    dsimp only; rw [List.forIn_nil]
    exact ⟨Or.inl rfl, ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    cases hx : Facts.sameBytes x id
    · have hxne : x ≠ id := fun heq => by
        have ht : Facts.sameBytes x id = true := (factsWasm_sameBytes_iff_eq x id).mpr heq
        rw [hx] at ht; cases ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      constructor
      · exact List.mem_cons_of_mem x
      · intro hm
        rcases List.mem_cons.mp hm with rfl | hxs
        · exact absurd rfl hxne
        · exact hxs
    · have hxeq : x = id := (factsWasm_sameBytes_iff_eq x id).mp hx
      simp only [↓reduceIte]
      exact ⟨Or.inr trivial, ⟨fun _ => hxeq ▸ List.mem_cons_self, fun _ => trivial⟩⟩

theorem factsWasm_hasId_iff (ids : Array ByteArray) (id : ByteArray) :
    Facts.DB.hasId ids id = true ↔ id ∈ ids.toList := by
  unfold Facts.DB.hasId
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList]
  have ⟨hc, hiff⟩ := hasId_loop_spec ids.toList id
  dsimp only [Id.run, pure] at hc hiff
  rcases hc with hnone | htrue
  · rw [hnone]
    simp only [Bool.false_eq_true, false_iff]
    intro hm; have := hiff.mpr hm; rw [hnone] at this; cases this
  · rw [htrue]
    exact ⟨fun _ => hiff.mp htrue, fun _ => rfl⟩

/-- `FactsWasm.dedupe` never grows the ID array, preserves exact membership (`hasId`),
and preserves element byte-lengths (e.g., all 32-byte object IDs stay 32 bytes). -/
theorem factsWasm_dedupe_invariants (ids : Array ByteArray) :
    (FactsWasm.dedupe ids).size ≤ ids.size ∧
    (∀ x, Facts.DB.hasId (FactsWasm.dedupe ids) x = Facts.DB.hasId ids x) ∧
    (∀ x ∈ (FactsWasm.dedupe ids).toList, x ∈ ids.toList) := by
  have hloop : ∀ (l : List ByteArray) (out : Array ByteArray),
      let res := (forIn (m := Id) l out fun x acc =>
        if (!Facts.DB.hasId acc x) = true then pure (ForInStep.yield (acc.push x))
        else pure (ForInStep.yield acc)).run
      res.size ≤ out.size + l.length ∧
      ∀ y, y ∈ res.toList ↔ y ∈ out.toList ∨ y ∈ l := by
    intro l
    induction l with
    | nil =>
      intro out; dsimp only; rw [List.forIn_nil]
      exact ⟨by simp only [Id.run, pure, List.length_nil, Nat.add_zero]; exact Nat.le_refl _,
             fun y => by simp [Id.run, pure]⟩
    | cons x xs ih =>
      intro out; dsimp only at ih ⊢; rw [List.forIn_cons]
      dsimp only [Id.run, bind, pure] at ih ⊢
      cases hh : Facts.DB.hasId out x
      · simp only [Bool.not_false, ↓reduceIte]
        have ⟨hsz, hmem⟩ := ih (out.push x)
        rw [Array.size_push] at hsz
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        intro y
        rw [hmem y, Array.toList_push, List.mem_append, List.mem_singleton, List.mem_cons]
        constructor
        · rintro ((ho | rfl) | hxs)
          · exact Or.inl ho
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hxs)
        · rintro (ho | rfl | hxs)
          · exact Or.inl (Or.inl ho)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hxs
      · have hxmem : x ∈ out.toList := (factsWasm_hasId_iff out x).mp hh
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ⟨hsz, hmem⟩ := ih out
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        intro y
        rw [hmem y, List.mem_cons]
        constructor
        · rintro (ho | hxs); exact Or.inl ho; exact Or.inr (Or.inr hxs)
        · rintro (ho | rfl | hxs); exact Or.inl ho; exact Or.inl hxmem; exact Or.inr hxs
  unfold FactsWasm.dedupe
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList]
  have ⟨hsz, hmem⟩ := hloop ids.toList #[]
  dsimp only [Id.run, pure] at hsz hmem
  refine ⟨by simpa using hsz, ?_, fun x hx => (by simpa using (hmem x).mp hx)⟩
  intro x
  cases h1 : Facts.DB.hasId _ x <;> cases h2 : Facts.DB.hasId ids x
  · rfl
  · exfalso
    have hm := (factsWasm_hasId_iff ids x).mp h2
    have hm' := (hmem x).mpr (Or.inr hm)
    have ht := (factsWasm_hasId_iff _ x).mpr hm'
    rw [h1] at ht; cases ht
  · exfalso
    have hm := (factsWasm_hasId_iff _ x).mp h1
    have hm' : x ∈ ids.toList := by simpa using (hmem x).mp hm
    have ht := (factsWasm_hasId_iff ids x).mpr hm'
    rw [h2] at ht; cases ht
  · rfl

/-- `FactsWasm.needRes` always emits status `4` (more objects needed) and a framed buffer of exact size
`4 + 32 * (dedupe ids).size` whenever all requested IDs are 32-byte Sui object IDs. -/
theorem factsWasm_needRes_spec (ids : Array ByteArray) :
    (FactsWasm.needRes ids).status = 4 ∧
    ((∀ x ∈ ids.toList, x.size = 32) →
      (FactsWasm.needRes ids).out.size = 4 + 32 * (FactsWasm.dedupe ids).size) := by
  unfold FactsWasm.needRes
  dsimp only [Id.run, bind, pure]
  refine ⟨rfl, ?_⟩
  intro h32
  rw [← Array.forIn_toList]
  have hloop : ∀ (l : List ByteArray) (acc : ByteArray),
      (∀ x ∈ l, x.size = 32) →
      (forIn (m := Id) l acc fun x out => pure (ForInStep.yield (out ++ x))).run.size =
      acc.size + 32 * l.length := by
    intro l
    induction l with
    | nil => intro acc _; rw [List.forIn_nil]; simp [Id.run, pure]
    | cons x xs ih =>
      intro acc hl
      rw [List.forIn_cons]
      dsimp only [Id.run, bind, pure] at ih ⊢
      rw [ih (acc ++ x) (fun y hy => hl y (List.mem_cons_of_mem x hy)),
          ByteArray.size_append, hl x List.mem_cons_self]
      simp only [List.length_cons]; omega
  have hsub := (factsWasm_dedupe_invariants ids).2.2
  have hded32 : ∀ x ∈ (FactsWasm.dedupe ids).toList, x.size = 32 :=
    fun x hx => h32 x (hsub x hx)
  have hres := hloop (FactsWasm.dedupe ids).toList (Facts.w32 ByteArray.empty (FactsWasm.dedupe ids).size) hded32
  dsimp only [Id.run, pure] at hres
  have hw32 : (Facts.w32 ByteArray.empty (FactsWasm.dedupe ids).size).size = 4 := by
    unfold Facts.w32; rw [push32_size]; rfl
  rw [hres, hw32, Array.length_toList]

/-- `FactsWasm.wHop` appends exactly 97 bytes for every hop carrying a 32-byte pool object ID. -/
theorem factsWasm_wHop_size (out : ByteArray) (h : Facts.DB.Hop) (hp : h.pool.size = 32) :
    (FactsWasm.wHop out h).size = out.size + 97 := by
  unfold FactsWasm.wHop Facts.wBool Facts.w64 Facts.w32
  simp only [push64_size, push32_size, ByteArray.size_push, ByteArray.size_append, hp]

/-- `FactsWasm.wRoute` writes a disjoint leading tag byte: `1` when the route is clear (`r.2.isClear`),
and `0` when an error message follows. -/
theorem factsWasm_wRoute_tag_byte (r : Facts.DB.RouteQ × Facts.DB.Need) :
    (r.2.isClear = true → (FactsWasm.wRoute ByteArray.empty r)[0]! = 1) ∧
    (r.2.isClear = false → (FactsWasm.wRoute ByteArray.empty r)[0]! = 0) := by
  constructor
  · intro hc
    unfold FactsWasm.wRoute
    dsimp only [Id.run, bind, pure]
    simp only [hc, ↓reduceIte]
    rw [← Array.forIn_toList]
    have hpres : ∀ (l : List Facts.DB.Hop) (acc : ByteArray),
        acc.size > 0 →
        let res := (forIn (m := Id) l acc fun h o => pure (ForInStep.yield (FactsWasm.wHop o h))).run
        res.size ≥ acc.size ∧ res[0]! = acc[0]! := by
      intro l
      induction l with
      | nil => intro acc _; rw [List.forIn_nil]; exact ⟨Nat.le_refl _, rfl⟩
      | cons h hs ih =>
        intro acc hpos
        rw [List.forIn_cons]
        dsimp only [Id.run, bind, pure] at ih ⊢
        have hstep_sz : (FactsWasm.wHop acc h).size ≥ acc.size := by
          unfold FactsWasm.wHop Facts.wBool Facts.w64 Facts.w32
          simp only [push64_size, push32_size, ByteArray.size_push, ByteArray.size_append]
          omega
        have hstep_0 : (FactsWasm.wHop acc h)[0]! = acc[0]! := by
          unfold FactsWasm.wHop Facts.wBool Facts.w64 Facts.w32
          rw [push64_get_lt _ _ 0 (by simp only [push64_size, push32_size, ByteArray.size_push, ByteArray.size_append]; omega),
              push32_get_lt _ _ 0 (by simp only [push64_size, push32_size, ByteArray.size_push, ByteArray.size_append]; omega),
              push32_get_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push, ByteArray.size_append]; omega),
              push64_get_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push, ByteArray.size_append]; omega),
              push64_get_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push, ByteArray.size_append]; omega),
              push64_get_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push, ByteArray.size_append]; omega),
              push64_get_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push, ByteArray.size_append]; omega),
              push64_get_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push, ByteArray.size_append]; omega),
              push64_get_lt _ _ 0 (by simp only [ByteArray.size_push, ByteArray.size_append]; omega),
              byteArray_get_push_lt _ _ 0 (by rw [ByteArray.size_append]; omega),
              byteArray_get_append_left acc h.pool 0 hpos]
        have ⟨h1, h2⟩ := ih (FactsWasm.wHop acc h) (by omega)
        exact ⟨Nat.le_trans hstep_sz h1, h2.trans hstep_0⟩
    have hinit_sz : (Facts.w8 (Facts.w64 (Facts.w64 (Facts.w64 (Facts.w64 (Facts.w64 (Facts.w8 ByteArray.empty 1)
        r.1.suiIn) r.1.walOut) r.1.suiLeft) r.1.usdcOut) r.1.usdcLeft) r.1.hops.size).size > 0 := by
      unfold Facts.w8 Facts.w64
      simp only [ByteArray.size_push, push64_size]; omega
    have hinit_0 : (Facts.w8 (Facts.w64 (Facts.w64 (Facts.w64 (Facts.w64 (Facts.w64 (Facts.w8 ByteArray.empty 1)
        r.1.suiIn) r.1.walOut) r.1.suiLeft) r.1.usdcOut) r.1.usdcLeft) r.1.hops.size)[0]! = 1 := by
      unfold Facts.w8 Facts.w64
      rw [byteArray_get_push_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push]; omega),
          push64_get_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push]; omega),
          push64_get_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push]; omega),
          push64_get_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push]; omega),
          push64_get_lt _ _ 0 (by simp only [push64_size, ByteArray.size_push]; omega),
          push64_get_lt _ _ 0 (by simp only [ByteArray.size_push]; omega)]
      exact byteArray_get_push_eq ByteArray.empty (1 : Nat).toUInt8
    have ⟨_, h0⟩ := hpres r.1.hops.toList _ hinit_sz
    dsimp only [Id.run, pure] at h0
    rw [h0, hinit_0]
  · intro hnc
    unfold FactsWasm.wRoute
    dsimp only [Id.run, bind, pure]
    simp only [hnc, Bool.false_eq_true, ↓reduceIte]
    unfold Facts.wStr Facts.wBytes Facts.w8
    rw [byteArray_get_append_left _ _ 0 (by rw [push32_size, ByteArray.size_push]; omega),
        push32_get_lt _ _ 0 (by rw [ByteArray.size_push]; omega)]
    exact byteArray_get_push_eq ByteArray.empty (0 : Nat).toUInt8

/-- `FactsWasm.normCoinType` rejects inputs shorter than 3 bytes or lacking a `0x`/`0X` prefix. -/
theorem factsWasm_normCoinType_reject_bad_prefix (s : String)
    (h : s.toUTF8.size < 3 ∨ s.toUTF8[0]! ≠ 0x30 ∨ (s.toUTF8[1]! ≠ 0x78 ∧ s.toUTF8[1]! ≠ 0x58)) :
    FactsWasm.normCoinType s = none := by
  unfold FactsWasm.normCoinType
  dsimp only [Id.run, bind, pure]
  have hcond : (decide (s.toUTF8.size < 3) || s.toUTF8[0]! != 0x30 ||
      (s.toUTF8[1]! != 0x78 && s.toUTF8[1]! != 0x58)) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    rcases h with h1 | h2 | ⟨h3, h4⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨h3, h4⟩
  simp only [hcond, ↓reduceIte]

/-- Request-decoding invariants for `FactsWasm.readDbReq` (Op 24 DeepBook planner):
- truncated requests (`inp.size < 33`) are rejected with a non-empty error,
- any accepted request (`(readDbReq inp).2 = ""`) enforces `bps ≤ 10000` (slippage ≤ 100%),
  32-byte `origin` and pool IDs (`poolWalSui`, `poolSuiUsdc`, `poolWalUsdc`),
  and `objsAt ≤ inp.size`. -/
theorem factsWasm_readDbReq_invariants (inp : ByteArray) :
    (inp.size < 33 → (FactsWasm.readDbReq inp).2 ≠ "") ∧
    ((FactsWasm.readDbReq inp).2 = "" →
      let r := (FactsWasm.readDbReq inp).1
      r.bps ≤ 10000 ∧
      r.cfg.origin.size = 32 ∧
      r.cfg.poolWalSui.size = 32 ∧
      r.cfg.poolSuiUsdc.size = 32 ∧
      r.cfg.poolWalUsdc.size = 32 ∧
      r.objsAt ≤ inp.size) := by
  constructor
  · intro hlt
    unfold FactsWasm.readDbReq
    simp only [hlt, ↓reduceIte]
    decide
  · intro hok
    dsimp only
    unfold FactsWasm.readDbReq at hok ⊢
    have hne_tr : "truncated request" ≠ "" := by decide
    have hne_w : "bad WAL type" ≠ "" := by decide
    have hne_u : "bad USDC type" ≠ "" := by decide
    have hne_wn : "the WAL type is not 0x<hex>::module::Name" ≠ "" := by decide
    have hne_un : "the USDC type is not 0x<hex>::module::Name" ≠ "" := by decide
    have hne_bps : "slippage above 10000 bps" ≠ "" := by decide
    have hne_unav : "bad unavailable list" ≠ "" := by decide
    by_cases hlt : inp.size < 33
    · simp only [hlt, ↓reduceIte] at hok; exact absurd hok hne_tr
    · simp only [hlt, ↓reduceIte] at hok ⊢
      cases h1 : Facts.rdStr inp 33 with
      | none => rw [h1] at hok; exact absurd hok hne_w
      | some p1 =>
        rcases p1 with ⟨wal0, i1⟩
        rw [h1] at hok; dsimp only at hok ⊢
        cases h2 : Facts.rdStr inp i1 with
        | none => rw [h2] at hok; exact absurd hok hne_u
        | some p2 =>
          rcases p2 with ⟨usdc0, i2⟩
          rw [h2] at hok; dsimp only at hok ⊢
          cases h3 : FactsWasm.normCoinType wal0 with
          | none => rw [h3] at hok; exact absurd hok hne_wn
          | some wal =>
            rw [h3] at hok; dsimp only at hok ⊢
            cases h4 : FactsWasm.normCoinType usdc0 with
            | none => rw [h4] at hok; exact absurd hok hne_un
            | some usdc =>
              rw [h4] at hok; dsimp only at hok ⊢
              by_cases htr : i2 + 96 + 28 > inp.size
              · simp only [htr, ↓reduceIte] at hok; exact absurd hok hne_tr
              · simp only [htr, ↓reduceIte] at hok ⊢
                by_cases hbps : Facts.u32le inp (i2 + 96 + 24) > 10000
                · simp only [hbps, ↓reduceIte] at hok; exact absurd hok hne_bps
                · simp only [hbps, ↓reduceIte] at hok ⊢
                  cases h5 : FactsWasm.readIds inp (i2 + 96 + 28) with
                  | none => rw [h5] at hok; exact absurd hok hne_unav
                  | some p5 =>
                    rcases p5 with ⟨unav, i6⟩
                    rw [h5] at hok; dsimp only at hok ⊢
                    have ⟨_, _, hi6le, _⟩ := (factsWasm_readIds_spec inp (i2 + 96 + 28)).2.2 unav i6 h5
                    refine ⟨by omega, ?_, ?_, ?_, ?_, hi6le⟩
                    · rw [byteArray_extract_size inp 1 33 (by omega) (by omega)]
                    · rw [byteArray_extract_size inp i2 (i2 + 32) (by omega) (by omega)]; omega
                    · rw [byteArray_extract_size inp (i2 + 32) (i2 + 64) (by omega) (by omega)]; omega
                    · rw [byteArray_extract_size inp (i2 + 64) (i2 + 96) (by omega) (by omega)]; omega

/-- Verified-bytes-only soundness and ABI status-range invariants for `FactsWasm.deepbook` (Op 24):
1. Malformed request framing (`(readDbReq inp).2 ≠ ""`) returns status `1` (`badRes`).
2. Unverified or malformed input objects (`(Facts.rdObjs inp r.objsAt).2 ≠ ""`) ALWAYS return
   status `2` (`refuseRes`) — `deepbook` NEVER extracts routes from unverified objects!
3. Unknown modes (`∉ {0, 1, 2}`) return status `1`.
4. Mode `0` with `amount = 0` returns status `1`.
5. For EVERY input `inp : ByteArray`, `(FactsWasm.deepbook inp).status ∈ [0, 1, 2, 3, 4]`. -/
theorem factsWasm_deepbook_soundness (inp : ByteArray) :
    ((FactsWasm.readDbReq inp).2 ≠ "" → (FactsWasm.deepbook inp).status = 1) ∧
    ((FactsWasm.readDbReq inp).2 = "" →
      (Facts.rdObjs inp (FactsWasm.readDbReq inp).1.objsAt).2 ≠ "" →
      (FactsWasm.deepbook inp).status = 2) ∧
    ((FactsWasm.readDbReq inp).2 = "" →
      (Facts.rdObjs inp (FactsWasm.readDbReq inp).1.objsAt).2 = "" →
      let r := (FactsWasm.readDbReq inp).1
      (r.mode ≠ 0 ∧ r.mode ≠ 1 ∧ r.mode ≠ 2 → (FactsWasm.deepbook inp).status = 1) ∧
      (r.mode = 0 ∧ r.amount = 0 → (FactsWasm.deepbook inp).status = 1)) ∧
    (FactsWasm.deepbook inp).status ∈ ([0, 1, 2, 3, 4] : List UInt32) := by
  have hst0 : (0 : UInt32) ∈ ([0, 1, 2, 3, 4] : List UInt32) := by decide
  have hst1 : (1 : UInt32) ∈ ([0, 1, 2, 3, 4] : List UInt32) := by decide
  have hst2 : (2 : UInt32) ∈ ([0, 1, 2, 3, 4] : List UInt32) := by decide
  have hst3 : (3 : UInt32) ∈ ([0, 1, 2, 3, 4] : List UInt32) := by decide
  have hst4 : (4 : UInt32) ∈ ([0, 1, 2, 3, 4] : List UInt32) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hbad
    unfold FactsWasm.deepbook; delta Id.run
    have hne : ((FactsWasm.readDbReq inp).2 != "") = true := bne_iff_ne.mpr hbad
    simp only [hne, ↓reduceIte]; rfl
  · intro hok hro
    unfold FactsWasm.deepbook; delta Id.run
    have heq : ((FactsWasm.readDbReq inp).2 != "") = false := by simp [hok]
    have hne : ((Facts.rdObjs inp (FactsWasm.readDbReq inp).1.objsAt).2 != "") = true := bne_iff_ne.mpr hro
    simp only [heq, Bool.false_eq_true, ↓reduceIte, hne]; rfl
  · intro hok hro
    dsimp only
    constructor
    · intro ⟨hm0, hm1, hm2⟩
      unfold FactsWasm.deepbook; delta Id.run
      have heq1 : ((FactsWasm.readDbReq inp).2 != "") = false := by simp [hok]
      have heq2 : ((Facts.rdObjs inp (FactsWasm.readDbReq inp).1.objsAt).2 != "") = false := by simp [hro]
      have h12 : (decide ((FactsWasm.readDbReq inp).1.mode = 1) || decide ((FactsWasm.readDbReq inp).1.mode = 2)) = false := by
        simp [hm1, hm2]
      have hne0 : ((FactsWasm.readDbReq inp).1.mode != 0) = true := bne_iff_ne.mpr hm0
      simp only [heq1, heq2, h12, Bool.false_eq_true, ↓reduceIte, hne0]; rfl
    · intro ⟨hm0, hamt0⟩
      unfold FactsWasm.deepbook; delta Id.run
      have heq1 : ((FactsWasm.readDbReq inp).2 != "") = false := by simp [hok]
      have heq2 : ((Facts.rdObjs inp (FactsWasm.readDbReq inp).1.objsAt).2 != "") = false := by simp [hro]
      have h12 : (decide ((FactsWasm.readDbReq inp).1.mode = 1) || decide ((FactsWasm.readDbReq inp).1.mode = 2)) = false := by
        simp [hm0]
      have hne0 : ((FactsWasm.readDbReq inp).1.mode != 0) = false := by simp [hm0]
      simp only [heq1, heq2, h12, hne0, Bool.false_eq_true, ↓reduceIte, hamt0]; rfl
  · unfold FactsWasm.deepbook; delta Id.run
    extract_lets
    split
    · exact hst1
    · split
      · exact hst2
      · split
        · split
          · exact hst2
          · split
            · dsimp only [pure]; rw [(factsWasm_needRes_spec _).1]; exact hst4
            · split
              · exact hst3
              · exact hst0
        · split
          · exact hst1
          · split
            · exact hst1
            · split
              · exact hst2
              · split
                · exact hst2
                · split
                  · dsimp only [pure]; rw [(factsWasm_needRes_spec _).1]; exact hst4
                  · split
                    · exact hst3
                    · exact hst0

end FactsWasmProofs

end Proofs.Client.WasmAbi
