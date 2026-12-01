import Proofs.Prelude
import Crypto.X25519

/-!
# Formal Verification of X25519 (RFC 7748)

Verifies `Crypto.X25519`:
- Curve25519 Montgomery constant `a24 = (486662 - 2) / 4 = 121665`.
- Constant-time conditional swap `cswap` semantics (`swap = 0` identity, `swap = 1` swap, involution).
- **RFC 7748 §5 scalar clamping invariants**: exact 32-byte length, low 3 bits of byte 0 cleared
  (cofactor 8), bit 255 cleared, bit 254 set, middle bytes preserved/zero-padded, idempotence.
- Base point `u = 9` exact 32-byte encoding.
- Output length guarantees (`x25519` and `publicKey` always emit 32 bytes).
- **RFC 7748 §6.1 all-zero shared secret detection** (`X25519.isZero b = true ↔ ∀ i < b.size, b[i]! = 0`).
-/

namespace Proofs.CryptoCurve.X25519

-- ============================================================================
-- Local Loop & Bit Helpers
-- ============================================================================

private theorem list_forIn_yield_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun x s => .yield (f x s)) = l.foldl (fun s x => f x s) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => rw [List.forIn_cons]; exact ih (f x init)

private theorem range_forIn_yield {β : Type} (r : Std.Legacy.Range) (init : β) (f : Nat → β → β) :
    forIn (m := Id) r init (fun i s => .yield (f i s)) =
      (List.range' r.start r.size r.step).foldl (fun s i => f i s) init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_forIn_yield_eq_foldl _ init f

private theorem loop_unfold {σ : Type} (init : σ) (f : Unit → σ → Id (ForInStep σ)) :
    forIn (m := Id) Lean.Loop.mk init f =
      match (f () init).run with
      | .done s => s
      | .yield s => forIn (m := Id) Lean.Loop.mk s f := by
  have h := @Lean.Loop.forIn_eq_of_monadTail Id _ σ _ _ Lean.Loop.mk init f
  dsimp only [Id.run, Bind.bind, Pure.pure] at h ⊢
  exact h

private theorem foldl_push_byte_size {α : Type} (f : α → UInt8) (l : List α) (b : ByteArray) :
    (l.foldl (fun acc x => acc.push (f x)) b).size = b.size + l.length := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, List.length_cons, ih, ByteArray.size_push]; omega

private theorem foldl_push_byte_getElem_lt {α : Type} (f : α → UInt8) (l : List α) (b : ByteArray)
    (j : Nat) (hj : j < b.size) :
    (l.foldl (fun acc x => acc.push (f x)) b)[j]! = b[j]! := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.foldl]
    have hj' : j < (b.push (f x)).size := by rw [ByteArray.size_push]; omega
    rw [ih (b.push (f x)) hj']
    rw [getElem!_pos (b.push (f x)) j hj', getElem!_pos b j hj]
    change (b.data.push (f x))[j] = b.data[j]
    exact Array.getElem_push_lt hj

private theorem foldl_push_range_getElem (f : Nat → UInt8) (start len : Nat) (b : ByteArray)
    (k : Nat) (hk : k < len) :
    ((List.range' start len 1).foldl (fun acc i => acc.push (f i)) b)[b.size + k]! = f (start + k) := by
  induction len generalizing start b k with
  | zero => omega
  | succ m ih =>
    dsimp only [List.range', List.foldl]
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      have hlt : b.size < (b.push (f start)).size := by rw [ByteArray.size_push]; omega
      rw [foldl_push_byte_getElem_lt f _ (b.push (f start)) b.size hlt]
      rw [getElem!_pos (b.push (f start)) b.size hlt]
      change (b.data.push (f start))[b.data.size] = f start
      exact Array.getElem_push_eq
    | succ k' =>
      have h1 : b.size + (k' + 1) = (b.push (f start)).size + k' := by rw [ByteArray.size_push]; omega
      rw [h1, ih (start + 1) (b.push (f start)) k' (by omega)]
      congr 1; omega

private def packStep (l : Array UInt64) (s : ByteArray × UInt64 × UInt64) (i : Nat) :
    ByteArray × UInt64 × UInt64 :=
  let out := s.1
  let acc := s.2.1 ||| (l[i]! <<< s.2.2)
  let nbits := s.2.2 + 26
  forIn (m := Id) Lean.Loop.mk (out, acc, nbits) fun _ st =>
    if (decide (st.2.2 ≥ 8) && decide (st.1.size < 32)) = true then
      .yield (st.1.push st.2.1.toUInt8, st.2.1 >>> 8, st.2.2 - 8)
    else .done st

private theorem packStep_spec (l : Array UInt64) (i : Nat) (s : ByteArray × UInt64 × UInt64) (steps : Nat)
    (hle : s.1.size + steps ≤ 32)
    (hlo : steps * 8 ≤ s.2.2.toNat + 26) (hhi : s.2.2.toNat + 26 < (steps + 1) * 8)
    (hnb8 : s.2.2.toNat < 8) :
    (packStep l s i).1.size = s.1.size + steps ∧
    (packStep l s i).2.2.toNat = s.2.2.toNat + 26 - steps * 8 := by
  have hwhile : ∀ (k : Nat) (out : ByteArray) (acc nbits : UInt64),
      out.size + k ≤ 32 →
      k * 8 ≤ nbits.toNat → nbits.toNat < (k + 1) * 8 →
      let r := forIn (m := Id) Lean.Loop.mk (out, acc, nbits) fun _ st =>
        if (decide (st.2.2 ≥ 8) && decide (st.1.size < 32)) = true then
          .yield (st.1.push st.2.1.toUInt8, st.2.1 >>> 8, st.2.2 - 8)
        else .done st
      r.1.size = out.size + k ∧ r.2.2.toNat = nbits.toNat - k * 8 := by
    intro k; induction k with
    | zero =>
      intro out acc nbits _ _ hlt
      dsimp only
      rw [loop_unfold]
      have hnot : (decide (nbits ≥ 8) && decide (out.size < 32)) = false := by
        have h : ¬ (nbits ≥ 8) := by change ¬ (8 ≤ nbits.toNat); omega
        simp [h]
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, Id.run]
      omega
    | succ m ih =>
      intro out acc nbits hle' hlo' hhi'
      dsimp only
      rw [loop_unfold]
      have hge8 : nbits ≥ 8 := by change 8 ≤ nbits.toNat; omega
      have hlt32 : out.size < 32 := by omega
      have hcond : (decide (nbits ≥ 8) && decide (out.size < 32)) = true := by simp [hge8, hlt32]
      simp only [hcond, ↓reduceIte, Id.run]
      have hsub : (nbits - 8).toNat = nbits.toNat - 8 := by
        rw [UInt64.toNat_sub_of_le _ _ hge8]; rfl
      have ⟨hsz, hnb⟩ := ih (out.push acc.toUInt8) (acc >>> 8) (nbits - 8)
        (by rw [ByteArray.size_push]; omega) (by omega) (by omega)
      rw [ByteArray.size_push] at hsz
      exact ⟨by omega, by omega⟩
  unfold packStep; dsimp only
  have hadd : (s.2.2 + 26).toNat = s.2.2.toNat + 26 := by
    rw [UInt64.toNat_add]; change (s.2.2.toNat + 26) % 2 ^ 64 = s.2.2.toNat + 26
    exact Nat.mod_eq_of_lt (by omega)
  have ⟨h1, h2⟩ := hwhile steps s.1 (s.2.1 ||| (l[i]! <<< s.2.2)) (s.2.2 + 26) hle (by omega) (by omega)
  exact ⟨h1, by omega⟩

private theorem fe_toBytes_size (a : Ed25519.Fe) : (Ed25519.Fe.toBytes a).size = 32 := by
  unfold Ed25519.Fe.toBytes; dsimp only [Id.run, Bind.bind, Pure.pure]
  have hpack : ∀ (l : Array UInt64),
      ((List.range' 0 10 1).foldl (packStep l) (ByteArray.emptyWithCapacity 32, (0 : UInt64), (0 : UInt64))).1.size = 32 := by
    intro l
    have hlr : List.range' 0 10 1 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
    rw [hlr]; simp only [List.foldl]
    generalize h0 : (ByteArray.emptyWithCapacity 32, (0 : UInt64), (0 : UInt64)) = s0
    have hs0 : s0.1.size = 0 ∧ s0.2.2.toNat = 0 := by rw [← h0]; exact ⟨rfl, rfl⟩
    generalize h1 : packStep l s0 0 = s1
    have hs1 : s1.1.size = 3 ∧ s1.2.2.toNat = 2 := by
      rw [← h1]; have ⟨a, b⟩ := packStep_spec l 0 s0 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h2 : packStep l s1 1 = s2
    have hs2 : s2.1.size = 6 ∧ s2.2.2.toNat = 4 := by
      rw [← h2]; have ⟨a, b⟩ := packStep_spec l 1 s1 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h3 : packStep l s2 2 = s3
    have hs3 : s3.1.size = 9 ∧ s3.2.2.toNat = 6 := by
      rw [← h3]; have ⟨a, b⟩ := packStep_spec l 2 s2 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h4 : packStep l s3 3 = s4
    have hs4 : s4.1.size = 13 ∧ s4.2.2.toNat = 0 := by
      rw [← h4]; have ⟨a, b⟩ := packStep_spec l 3 s3 4 (by omega) (by omega) (by omega) (by omega); omega
    generalize h5 : packStep l s4 4 = s5
    have hs5 : s5.1.size = 16 ∧ s5.2.2.toNat = 2 := by
      rw [← h5]; have ⟨a, b⟩ := packStep_spec l 4 s4 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h6 : packStep l s5 5 = s6
    have hs6 : s6.1.size = 19 ∧ s6.2.2.toNat = 4 := by
      rw [← h6]; have ⟨a, b⟩ := packStep_spec l 5 s5 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h7 : packStep l s6 6 = s7
    have hs7 : s7.1.size = 22 ∧ s7.2.2.toNat = 6 := by
      rw [← h7]; have ⟨a, b⟩ := packStep_spec l 6 s6 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h8 : packStep l s7 7 = s8
    have hs8 : s8.1.size = 26 ∧ s8.2.2.toNat = 0 := by
      rw [← h8]; have ⟨a, b⟩ := packStep_spec l 7 s7 4 (by omega) (by omega) (by omega) (by omega); omega
    generalize h9 : packStep l s8 8 = s9
    have hs9 : s9.1.size = 29 ∧ s9.2.2.toNat = 2 := by
      rw [← h9]; have ⟨a, b⟩ := packStep_spec l 8 s8 3 (by omega) (by omega) (by omega) (by omega); omega
    have ⟨a, _⟩ := packStep_spec l 9 s9 3 (by omega) (by omega) (by omega) (by omega)
    omega
  rw [range_forIn_yield]
  have hr : List.range' [0:10].start [0:10].size [0:10].step = List.range' 0 10 1 := rfl
  rw [hr]
  exact hpack _

-- ============================================================================
-- Section 1: Constants & Constant-Time Conditional Swap (`cswap`)
-- ============================================================================

/-- Montgomery curve constant `a24 = (486662 - 2) / 4 = 121665` with zero upper limbs. -/
theorem a24_spec :
    X25519.a24.l0.toNat = (486662 - 2) / 4 ∧
    X25519.a24.l1 = 0 ∧ X25519.a24.l2 = 0 ∧ X25519.a24.l3 = 0 ∧
    X25519.a24.l4 = 0 ∧ X25519.a24.l5 = 0 ∧ X25519.a24.l6 = 0 ∧
    X25519.a24.l7 = 0 ∧ X25519.a24.l8 = 0 ∧ X25519.a24.l9 = 0 := by
  decide

private theorem uint64_xor_and_zero (x y : UInt64) : x ^^^ (0 &&& (x ^^^ y)) = x := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem uint64_xor_and_max_left (x y : UInt64) :
    x ^^^ ((0 - (1 : UInt64)) &&& (x ^^^ y)) = y := by
  apply UInt64.eq_of_toBitVec_eq
  have hm : (0 - (1 : UInt64)).toBitVec = BitVec.allOnes 64 := rfl
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_and, hm, BitVec.allOnes_and, UInt64.toBitVec_xor]
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem uint64_xor_and_max_right (x y : UInt64) :
    y ^^^ ((0 - (1 : UInt64)) &&& (x ^^^ y)) = x := by
  apply UInt64.eq_of_toBitVec_eq
  have hm : (0 - (1 : UInt64)).toBitVec = BitVec.allOnes 64 := rfl
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_and, hm, BitVec.allOnes_and, UInt64.toBitVec_xor]
  rw [BitVec.xor_comm x.toBitVec y.toBitVec, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- `X25519.cswap 0 a b = (a, b)`: leaves both elements unchanged. -/
theorem cswap_zero (a b : Ed25519.Fe) : X25519.cswap 0 a b = (a, b) := by
  cases a; cases b
  unfold X25519.cswap
  have hm : (0 : UInt64) - 0 = 0 := rfl
  simp only [hm, uint64_xor_and_zero]
  have hcomm : ∀ x y : UInt64, y ^^^ (0 &&& (x ^^^ y)) = y := fun x y => by
    apply UInt64.eq_of_toBitVec_eq; simp
  simp only [hcomm]

/-- `X25519.cswap 1 a b = (b, a)`: swaps both elements cleanly. -/
theorem cswap_one (a b : Ed25519.Fe) : X25519.cswap 1 a b = (b, a) := by
  cases a; cases b
  unfold X25519.cswap
  simp only [uint64_xor_and_max_left, uint64_xor_and_max_right]

/-- `X25519.cswap` is an involution for both legal selector bits (`0` and `1`). -/
theorem cswap_involutive {s : UInt64} (hs : s = 0 ∨ s = 1) (a b : Ed25519.Fe) :
    let p := X25519.cswap s a b
    X25519.cswap s p.1 p.2 = (a, b) := by
  rcases hs with rfl | rfl
  · simp [cswap_zero]
  · simp [cswap_one]

-- ============================================================================
-- Section 2: RFC 7748 §5 Scalar Clamping Invariants
-- ============================================================================

private def clampRaw (k : ByteArray) : ByteArray :=
  (List.range' 0 32 1).foldl (fun acc i => acc.push (if i < k.size then k[i]! else 0))
    (ByteArray.emptyWithCapacity 32)

private theorem clamp_eq_raw (k : ByteArray) :
    X25519.clamp k =
      let s0 := clampRaw k
      let s1 := s0.set! 0 (s0[0]! &&& 248)
      s1.set! 31 ((s1[31]! &&& 127) ||| 64) := by
  unfold X25519.clamp; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hr : List.range' [0:32].start [0:32].size [0:32].step = List.range' 0 32 1 := rfl
  rw [hr]; unfold clampRaw; rfl

private theorem clampRaw_size (k : ByteArray) : (clampRaw k).size = 32 := by
  unfold clampRaw; rw [foldl_push_byte_size]
  have h0 : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
  simp [h0]

private theorem clampRaw_getElem (k : ByteArray) {i : Nat} (hi : i < 32) :
    (clampRaw k)[i]! = if i < k.size then k[i]! else 0 := by
  unfold clampRaw
  have h0 : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
  have h := foldl_push_range_getElem (fun j => if j < k.size then k[j]! else 0) 0 32
    (ByteArray.emptyWithCapacity 32) i hi
  simp only [h0, Nat.zero_add] at h
  exact h

private theorem byteArray_getElem!_set!_eq (b : ByteArray) (i : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v)[i]! = v := by
  rw [getElem!_pos (b.set! i v) i (by rw [ByteArray.size_set!]; exact hi)]
  exact ByteArray.getElem_set!_self b i v hi

private theorem byteArray_getElem!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8)
    (hne : i ≠ j) (hj : j < b.size) :
    (b.set! i v)[j]! = b[j]! := by
  rw [getElem!_pos (b.set! i v) j (by rw [ByteArray.size_set!]; exact hj),
      getElem!_pos b j hj]
  exact ByteArray.getElem_set!_ne b i j v hne hj

private theorem uint8_clamp0_low3 (x : UInt8) : (x &&& 248) &&& 7 = 0 := by
  revert x; decide

private theorem uint8_clamp31_bit7 (x : UInt8) : ((x &&& 127) ||| 64) &&& 128 = 0 := by
  revert x; decide

private theorem uint8_clamp31_bit6 (x : UInt8) : ((x &&& 127) ||| 64) &&& 64 = 64 := by
  revert x; decide

private theorem uint8_clamp0_idem (x : UInt8) : ((x &&& 248) &&& 248) = (x &&& 248) := by
  revert x; decide

private theorem uint8_clamp31_idem (x : UInt8) :
    ((((x &&& 127) ||| 64) &&& 127) ||| 64) = ((x &&& 127) ||| 64) := by
  revert x; decide

/-- `X25519.clamp` ALWAYS produces a 32-byte scalar regardless of input length. -/
theorem clamp_size (k : ByteArray) : (X25519.clamp k).size = 32 := by
  rw [clamp_eq_raw]; dsimp only
  rw [ByteArray.size_set!, ByteArray.size_set!, clampRaw_size]

/-- **RFC 7748 §5**: Clamping clears the lowest 3 bits of byte 0 (making scalar a multiple of cofactor 8). -/
theorem clamp_byte0_low3_clear (k : ByteArray) :
    (X25519.clamp k)[0]! &&& 7 = 0 := by
  rw [clamp_eq_raw]; dsimp only
  have hsz0 : (clampRaw k).size = 32 := clampRaw_size k
  have hsz1 : ((clampRaw k).set! 0 ((clampRaw k)[0]! &&& 248)).size = 32 := by
    rw [ByteArray.size_set!, hsz0]
  rw [byteArray_getElem!_set!_ne _ 31 0 _ (by omega) (by omega),
      byteArray_getElem!_set!_eq _ 0 _ (by omega)]
  exact uint8_clamp0_low3 _

/-- **RFC 7748 §5**: Clamping clears bit 255 (top bit of byte 31). -/
theorem clamp_byte31_bit7_clear (k : ByteArray) :
    (X25519.clamp k)[31]! &&& 128 = 0 := by
  rw [clamp_eq_raw]; dsimp only
  have hsz0 : (clampRaw k).size = 32 := clampRaw_size k
  have hsz1 : ((clampRaw k).set! 0 ((clampRaw k)[0]! &&& 248)).size = 32 := by
    rw [ByteArray.size_set!, hsz0]
  rw [byteArray_getElem!_set!_eq _ 31 _ (by omega)]
  exact uint8_clamp31_bit7 _

/-- **RFC 7748 §5**: Clamping sets bit 254 (bit 6 of byte 31) so the scalar is always in `[2^254, 2^255 - 8]`. -/
theorem clamp_byte31_bit6_set (k : ByteArray) :
    (X25519.clamp k)[31]! &&& 64 = 64 := by
  rw [clamp_eq_raw]; dsimp only
  have hsz0 : (clampRaw k).size = 32 := clampRaw_size k
  have hsz1 : ((clampRaw k).set! 0 ((clampRaw k)[0]! &&& 248)).size = 32 := by
    rw [ByteArray.size_set!, hsz0]
  rw [byteArray_getElem!_set!_eq _ 31 _ (by omega)]
  exact uint8_clamp31_bit6 _

/-- Middle bytes `1 ≤ i ≤ 30` are preserved from `k` (or zero-padded if `i ≥ k.size`). -/
theorem clamp_middle_bytes (k : ByteArray) {i : Nat} (hlo : 1 ≤ i) (hhi : i ≤ 30) :
    (X25519.clamp k)[i]! = if i < k.size then k[i]! else 0 := by
  rw [clamp_eq_raw]; dsimp only
  have hsz0 : (clampRaw k).size = 32 := clampRaw_size k
  have hsz1 : ((clampRaw k).set! 0 ((clampRaw k)[0]! &&& 248)).size = 32 := by
    rw [ByteArray.size_set!, hsz0]
  rw [byteArray_getElem!_set!_ne _ 31 i _ (by omega) (by omega),
      byteArray_getElem!_set!_ne _ 0 i _ (by omega) (by omega),
      clampRaw_getElem k (by omega)]

/-- `X25519.clamp` is idempotent: clamping an already-clamped scalar leaves it unchanged. -/
theorem clamp_idempotent (k : ByteArray) : X25519.clamp (X25519.clamp k) = X25519.clamp k := by
  apply ByteArray.ext
  apply Array.ext (by simp [clamp_size])
  intro i hi1 hi2
  have hi32 : i < 32 := by rw [← clamp_size (X25519.clamp k)]; exact hi1
  change (X25519.clamp (X25519.clamp k))[i]'(by rw [clamp_size]; exact hi32) =
         (X25519.clamp k)[i]'(by rw [clamp_size]; exact hi32)
  rw [← getElem!_pos (X25519.clamp (X25519.clamp k)) i (by rw [clamp_size]; exact hi32),
      ← getElem!_pos (X25519.clamp k) i (by rw [clamp_size]; exact hi32)]
  have hbyte0 : (X25519.clamp k)[0]! = (clampRaw k)[0]! &&& 248 := by
    rw [clamp_eq_raw k]; dsimp only
    have hsz0 := clampRaw_size k
    have hsz1 : ((clampRaw k).set! 0 ((clampRaw k)[0]! &&& 248)).size = 32 := by rw [ByteArray.size_set!, hsz0]
    rw [byteArray_getElem!_set!_ne _ 31 0 _ (by omega) (by omega),
        byteArray_getElem!_set!_eq _ 0 _ (by omega)]
  have hbyte31 : (X25519.clamp k)[31]! = ((clampRaw k)[31]! &&& 127) ||| 64 := by
    rw [clamp_eq_raw k]; dsimp only
    have hsz0 := clampRaw_size k
    have hsz1 : ((clampRaw k).set! 0 ((clampRaw k)[0]! &&& 248)).size = 32 := by rw [ByteArray.size_set!, hsz0]
    rw [byteArray_getElem!_set!_eq _ 31 _ (by omega),
        byteArray_getElem!_set!_ne _ 0 31 _ (by omega) (by omega)]
  by_cases h0 : i = 0
  · subst h0
    rw [clamp_eq_raw (X25519.clamp k)]; dsimp only
    have hsz0 := clampRaw_size (X25519.clamp k)
    have hsz1 : ((clampRaw (X25519.clamp k)).set! 0 ((clampRaw (X25519.clamp k))[0]! &&& 248)).size = 32 := by
      rw [ByteArray.size_set!, hsz0]
    rw [byteArray_getElem!_set!_ne _ 31 0 _ (by omega) (by omega),
        byteArray_getElem!_set!_eq _ 0 _ (by omega),
        clampRaw_getElem (X25519.clamp k) (by omega)]
    have hlt0 : 0 < (X25519.clamp k).size := by rw [clamp_size]; omega
    simp only [hlt0, ↓reduceIte, hbyte0]
    exact uint8_clamp0_idem _
  · by_cases h31 : i = 31
    · subst h31
      rw [clamp_eq_raw (X25519.clamp k)]; dsimp only
      have hsz0 := clampRaw_size (X25519.clamp k)
      have hsz1 : ((clampRaw (X25519.clamp k)).set! 0 ((clampRaw (X25519.clamp k))[0]! &&& 248)).size = 32 := by
        rw [ByteArray.size_set!, hsz0]
      rw [byteArray_getElem!_set!_eq _ 31 _ (by omega),
          byteArray_getElem!_set!_ne _ 0 31 _ (by omega) (by omega),
          clampRaw_getElem (X25519.clamp k) (by omega)]
      have hlt31 : 31 < (X25519.clamp k).size := by rw [clamp_size]; omega
      simp only [hlt31, ↓reduceIte, hbyte31]
      exact uint8_clamp31_idem _
    · rw [clamp_middle_bytes (X25519.clamp k) (by omega) (by omega)]
      have hlt : i < (X25519.clamp k).size := by rw [clamp_size]; omega
      simp [hlt]

-- ============================================================================
-- Section 3: Base Point, 32-Byte Outputs & All-Zero Small-Order Check
-- ============================================================================

/-- Curve25519 base point encoding is 32 bytes long. -/
theorem basePoint_size : X25519.basePoint.size = 32 := by
  unfold X25519.basePoint; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_push_byte_size]
  have h0 : ((ByteArray.emptyWithCapacity 32).push 9).size = 1 := rfl
  simp [h0]

/-- Curve25519 base point encoding has `u = 9` in byte 0 and `0` in bytes `1..31`. -/
theorem basePoint_bytes :
    X25519.basePoint[0]! = 9 ∧ ∀ i, 1 ≤ i → i < 32 → X25519.basePoint[i]! = 0 := by
  unfold X25519.basePoint; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hr : List.range' [0:31].start [0:31].size [0:31].step = List.range' 0 31 1 := rfl
  rw [hr]
  have h1 : ((ByteArray.emptyWithCapacity 32).push 9).size = 1 := rfl
  constructor
  · rw [foldl_push_byte_getElem_lt (fun _ => (0 : UInt8)) _ _ 0 (by omega)]
    rfl
  · intro i hlo hhi
    have h := foldl_push_range_getElem (fun _ => (0 : UInt8)) 0 31
      ((ByteArray.emptyWithCapacity 32).push 9) (i - 1) (by omega)
    rw [h1] at h
    have hi : 1 + (i - 1) = i := by omega
    rw [hi] at h; exact h

/-- `X25519.x25519` ALWAYS produces a 32-byte shared secret. -/
theorem x25519_size (k u : ByteArray) : (X25519.x25519 k u).size = 32 := by
  unfold X25519.x25519; dsimp only [Id.run, Bind.bind, Pure.pure]
  exact fe_toBytes_size _

/-- `X25519.publicKey` ALWAYS produces a 32-byte public key. -/
theorem publicKey_size (k : ByteArray) : (X25519.publicKey k).size = 32 :=
  x25519_size k X25519.basePoint

/-- Empty buffer is vacuously all-zero. -/
theorem isZero_empty : X25519.isZero ByteArray.empty = true := rfl

/-- **RFC 7748 §6.1 all-zero check specification**:
`X25519.isZero b = true` if and only if EVERY byte of `b` is zero. -/
theorem isZero_iff (b : ByteArray) :
    X25519.isZero b = true ↔ ∀ i, i < b.size → b[i]! = 0 := by
  unfold X25519.isZero; dsimp only [Id.run, Bind.bind, Pure.pure]
  have hor_zero : ∀ x y : UInt8, x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
    intro x y; constructor
    · intro h
      have hb : x.toBitVec ||| y.toBitVec = 0#8 := congrArg UInt8.toBitVec h
      constructor
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
        have hj' := congrArg (fun bv => bv.getLsbD j) hb
        simp at hj' ⊢; exact hj'.1
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
        have hj' := congrArg (fun bv => bv.getLsbD j) hb
        simp at hj' ⊢; exact hj'.2
    · rintro ⟨rfl, rfl⟩; rfl
  have hloop : ∀ (n : Nat) (hn : n ≤ b.size) (acc : UInt8),
      ((ByteArray.forIn.loop (m := Id) b (fun x a => .yield (a ||| x)) n hn acc).run == 0) = true ↔
      acc = 0 ∧ ∀ j, b.size - n ≤ j → j < b.size → b[j]! = 0 := by
    intro n; induction n with
    | zero =>
      intro hn acc
      unfold ByteArray.forIn.loop
      simp only [Id.run, Pure.pure, beq_iff_eq]
      constructor
      · intro ha; exact ⟨ha, fun j h1 h2 => by omega⟩
      · exact And.left
    | succ m ih =>
      intro hn acc
      unfold ByteArray.forIn.loop
      dsimp only [Id.run, Bind.bind, Pure.pure] at ih ⊢
      rw [ih (by omega) (acc ||| b[b.size - 1 - m]'(by omega)), hor_zero]
      constructor
      · rintro ⟨⟨ha, hcur⟩, hrest⟩
        refine ⟨ha, ?_⟩
        intro j hlo hhi
        by_cases hjeq : j = b.size - 1 - m
        · subst hjeq; rw [getElem!_pos b (b.size - 1 - m) (by omega)]; exact hcur
        · exact hrest j (by omega) hhi
      · rintro ⟨ha, hall⟩
        have hcur : b[b.size - 1 - m]'(by omega) = 0 := by
          have := hall (b.size - 1 - m) (by omega) (by omega)
          rw [getElem!_pos b (b.size - 1 - m) (by omega)] at this; exact this
        exact ⟨⟨ha, hcur⟩, fun j hlo hhi => hall j (by omega) hhi⟩
  change ((ByteArray.forIn.loop (m := Id) b (fun x a => .yield (a ||| x)) b.size (Nat.le_refl _) 0).run == 0) = true ↔ _
  rw [hloop b.size (Nat.le_refl _) 0]
  simp [Nat.sub_self]

end Proofs.CryptoCurve.X25519
