import Proofs.Prelude
import Crypto.Sha256
import Crypto.Sha512
import Crypto.Blake2b
import Crypto.Blake3
import Crypto.Keccak
import Crypto.Hmac

/-!
# Formal Verification of Cryptographic Hash & KDF Primitives

Kernel-checked Lean 4 proofs (no `sorry`, no custom `axiom`, no `native_decide`) covering:
- `Crypto.Sha256` (FIPS 180-4 SHA-256)
- `Crypto.Sha512` (FIPS 180-4 SHA-512 and SHA-384)
- `Crypto.Blake2b` (RFC 7693 BLAKE2b, BLAKE2b-256, BLAKE2b-512, keyed BLAKE2b, batch hashing)
- `Crypto.Blake3` (BLAKE3 compression, tree nodes, fixed hash, and arbitrary-length XOF)
- `Crypto.Keccak` (Keccak-256 and FIPS 202 SHA3-256, sponge padding, permutation & χ bijectivity)
- `Crypto.Hmac` (RFC 2104 HMAC-SHA256, RFC 5869 HKDF-SHA256, and RFC 8446 TLS 1.3 `HkdfLabel`)
-/

namespace Proofs.CryptoSym.Hashes

-- ============================================================================
-- Shared Pure Kernel Helpers (Loops, Ranges, ByteArrays, Fast primitives)
-- ============================================================================

private theorem loop_unfold {β : Type} (b : β) (f : Unit → β → Id (ForInStep β)) :
    forIn (m := Id) Lean.Loop.mk b f =
      match f () b with
      | .done val => val
      | .yield val => forIn (m := Id) Lean.Loop.mk val f := by
  have h := congrArg Id.run (@Lean.Loop.forIn_eq_of_monadTail Id _ β _ _ Lean.Loop.mk b f)
  change (Lean.Loop.mk.forIn b f).run = _
  rw [h]
  rfl

private theorem loop_induction {β : Type} (f : Unit → β → Id (ForInStep β))
    (inv : β → Prop) (measure : β → Nat) (post : β → Prop)
    (hstep : ∀ b, inv b →
      match f () b with
      | .done val => post val
      | .yield val => inv val ∧ measure val < measure b) :
    ∀ b, inv b → post (forIn (m := Id) Lean.Loop.mk b f) := by
  intro b hb
  suffices ∀ n b, measure b ≤ n → inv b → post (forIn (m := Id) Lean.Loop.mk b f) from
    this (measure b) b (Nat.le_refl _) hb
  intro n
  induction n with
  | zero =>
    intro b hle hinv
    rw [loop_unfold]
    have hs := hstep b hinv
    cases hf : (f () b : ForInStep β) with
    | done val => simpa [hf] using hs
    | yield val =>
      rw [hf] at hs
      omega
  | succ n ih =>
    intro b hle hinv
    rw [loop_unfold]
    have hs := hstep b hinv
    cases hf : (f () b : ForInStep β) with
    | done val => simpa [hf] using hs
    | yield val =>
      rw [hf] at hs
      exact ih val (by omega) hs.1

private theorem list_forIn_inv {α β : Type} (l : List α) (P : β → Prop)
    (body : α → β → Id (ForInStep β))
    (hstep : ∀ a b, P b → match (body a b).run with | .yield b' => P b' | .done b' => P b') :
    ∀ init, P init → P (forIn (m := Id) l init body).run := by
  induction l with
  | nil => intro init h; exact h
  | cons x xs ih =>
    intro init h
    have hs := hstep x init h
    have hcons : (forIn (m := Id) (x :: xs) init body).run =
        match (body x init).run with | .done b' => b' | .yield b' => (forIn (m := Id) xs b' body).run := by
      have h1 := congrArg Id.run (List.forIn_cons (m := Id) (a := x) (as := xs) (b := init) (f := body))
      rw [h1]
      rfl
    rw [hcons]
    cases hb : (body x init).run with
    | done b' => simpa [hb] using hs
    | yield b' => exact ih b' (by simpa [hb] using hs)

private theorem range_forIn_inv {β : Type} (r : Std.Legacy.Range) (P : β → Prop)
    (body : Nat → β → Id (ForInStep β))
    (hstep : ∀ i b, P b → match (body i b).run with | .yield b' => P b' | .done b' => P b')
    (init : β) (hinit : P init) :
    P (forIn (m := Id) r init body).run := by
  rw [congrArg Id.run (Std.Legacy.Range.forIn_eq_forIn_range' r init body)]
  exact list_forIn_inv _ P body hstep init hinit

private theorem list_forIn_yield_eq_foldl {α β : Type} (l : List α) (init : β) (step : α → β → β) :
    forIn (m := Id) l init (fun a b => .yield (step a b)) =
      l.foldl (fun b a => step a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simpa [List.forIn_cons, bind, pure] using ih (step x init)

private theorem range_forIn_yield {β : Type} (r : Std.Legacy.Range) (init : β) (step : Nat → β → β) :
    forIn (m := Id) r init (fun i b => .yield (step i b)) =
      (List.range' r.start r.size r.step).foldl (fun b i => step i b) init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_forIn_yield_eq_foldl _ init step

private theorem array_forIn_yield_eq_foldl {α β : Type} (arr : Array α) (init : β) (step : α → β → β) :
    forIn (m := Id) arr init (fun a b => .yield (step a b)) =
      arr.toList.foldl (fun b a => step a b) init := by
  cases arr with
  | mk l =>
    simpa using list_forIn_yield_eq_foldl l init step

private theorem foldl_size_add {α : Type} (l : List α) (b : ByteArray)
    (step : ByteArray → α → ByteArray) (k : Nat)
    (hstep : ∀ acc x, (step acc x).size = acc.size + k) :
    (l.foldl step b).size = b.size + l.length * k := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (step b x), hstep b x, Nat.add_mul, Nat.one_mul]
    omega

private theorem foldl_size_const {α : Type} (l : List α) (b : ByteArray)
    (step : ByteArray → α → ByteArray)
    (hstep : ∀ acc x, (step acc x).size = acc.size) :
    (l.foldl step b).size = b.size := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (step b x), hstep b x]

private theorem foldl_array_size_const {α γ : Type} (l : List α) (arr : Array γ)
    (step : Array γ → α → Array γ)
    (hstep : ∀ acc x, (step acc x).size = acc.size) :
    (l.foldl step arr).size = arr.size := by
  induction l generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (step arr x), hstep arr x]

private theorem foldl_array_size_add {α γ : Type} (l : List α) (arr : Array γ)
    (step : Array γ → α → Array γ) (k : Nat)
    (hstep : ∀ acc x, (step acc x).size = acc.size + k) :
    (l.foldl step arr).size = arr.size + l.length * k := by
  induction l generalizing arr with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (step arr x), hstep arr x, Nat.add_mul, Nat.one_mul]
    omega

private theorem byteArray_emptyWithCapacity_size (c : Nat) :
    (ByteArray.emptyWithCapacity c).size = 0 := rfl

private theorem byteArray_getElem_push (b : ByteArray) (x : UInt8) (i : Nat)
    (hi : i < (b.push x).size) :
    (b.push x)[i] = if h : i < b.size then b[i] else x := by
  have hi' : i < (b.data.push x).size := by
    rw [Array.size_push]
    exact Nat.lt_of_lt_of_eq hi ByteArray.size_push
  change (b.data.push x)[i]'hi' = _
  rw [Array.getElem_push]
  rfl

private theorem byteArray_getElem!_eq_getElem (b : ByteArray) (i : Nat) (h : i < b.size) :
    b[i]! = b[i] := by
  simp [getElem!_pos b i h]

private theorem byteArray_ext_getElem {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ i (hi : i < a.size), a[i] = b[i]'(hs ▸ hi)) : a = b := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · exact hs
  · intro i hi1 hi2
    exact h i hi1

private theorem foldl_push_index {f : Nat → UInt8} (n : Nat) :
    ∀ (start : Nat) (acc : ByteArray) (i : Nat)
      (hi : i < ((List.range' start n 1).foldl (fun a j => a.push (f j)) acc).size),
      ((List.range' start n 1).foldl (fun a j => a.push (f j)) acc)[i] =
        if h : i < acc.size then acc[i] else f (start + (i - acc.size)) := by
  induction n with
  | zero =>
    intro start acc i hi
    simp only [List.range'_zero, List.foldl_nil] at hi ⊢
    exact (dite_eq_left hi).symm
  | succ n ih =>
    intro start acc i hi
    simp only [List.range'_succ, List.foldl_cons] at hi ⊢
    rw [ih (start + 1) (acc.push (f start)) i hi]
    by_cases hlt : i < acc.size
    · have hlt2 : i < (acc.push (f start)).size := by rw [ByteArray.size_push]; omega
      rw [dite_eq_left hlt2, dite_eq_left hlt, byteArray_getElem_push _ _ _ hlt2, dite_eq_left hlt]
    · by_cases heq : i = acc.size
      · have hlt2 : i < (acc.push (f start)).size := by rw [ByteArray.size_push]; omega
        rw [dite_eq_left hlt2, dite_eq_right hlt, byteArray_getElem_push _ _ _ hlt2, dite_eq_right hlt]
        subst heq; simp
      · have hlt2 : ¬ (i < (acc.push (f start)).size) := by rw [ByteArray.size_push]; omega
        rw [dite_eq_right hlt2, dite_eq_right hlt]
        rw [ByteArray.size_push]
        congr 1; omega

private theorem fast_push16_size (b : ByteArray) (v : UInt64) :
    (Fast.push16 b v).size = b.size + 2 := by
  simp [Fast.push16, ByteArray.size_push]

private theorem fast_push32_size (b : ByteArray) (v : UInt64) :
    (Fast.push32 b v).size = b.size + 4 := by
  simp [Fast.push32, fast_push16_size]

private theorem fast_push64_size (b : ByteArray) (v : UInt64) :
    (Fast.push64 b v).size = b.size + 8 := by
  simp [Fast.push64, fast_push32_size]

private theorem fast_put32_size (b : ByteArray) (o : Nat) (v : UInt64) :
    (Fast.put32 b o v).size = b.size := by
  unfold Fast.put32
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  exact foldl_size_const _ _ _ (fun acc _ => ByteArray.size_set! _ _ _)

private theorem fast_put64_size (b : ByteArray) (o : Nat) (v : UInt64) :
    (Fast.put64 b o v).size = b.size := by
  unfold Fast.put64
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  exact foldl_size_const _ _ _ (fun acc _ => ByteArray.size_set! _ _ _)

private theorem fast_pushZeros_size (b : ByteArray) (n : Nat) :
    (Fast.pushZeros b n).size = b.size + n := by
  unfold Fast.pushZeros
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have h := foldl_size_add (List.range' 0 ([0:n] : Std.Legacy.Range).size 1) b
    (fun acc _ => acc.push 0) 1 (fun acc _ => ByteArray.size_push)
  simpa [Std.Legacy.Range.size] using h

private theorem fast_pushZeros_getElem (b : ByteArray) (n i : Nat)
    (hi : i < (Fast.pushZeros b n).size) :
    (Fast.pushZeros b n)[i] = if h : i < b.size then b[i] else 0 := by
  have heq : Fast.pushZeros b n =
      (List.range' 0 ([0:n] : Std.Legacy.Range).size 1).foldl (fun a _ => a.push 0) b := by
    unfold Fast.pushZeros
    dsimp only [Id.run, Bind.bind, Pure.pure]
    exact range_forIn_yield _ b (fun _ a => a.push 0)
  have hrange : ∀ (l : List Nat) (acc : ByteArray) (i : Nat)
      (hi : i < (l.foldl (fun a _ => a.push 0) acc).size),
      (l.foldl (fun a _ => a.push 0) acc)[i] = if h : i < acc.size then acc[i] else 0 := by
    intro l
    induction l with
    | nil =>
      intro acc i hi
      simp only [List.foldl_nil] at hi ⊢
      exact (dite_eq_left hi).symm
    | cons _ xs ih =>
      intro acc i hi
      simp only [List.foldl_cons] at hi ⊢
      rw [ih (acc.push 0) i hi]
      by_cases hlt : i < acc.size
      · have hlt2 : i < (acc.push 0).size := by rw [ByteArray.size_push]; omega
        rw [dite_eq_left hlt2, dite_eq_left hlt, byteArray_getElem_push _ _ _ hlt2, dite_eq_left hlt]
      · by_cases hlt2 : i < (acc.push 0).size
        · rw [dite_eq_left hlt2, dite_eq_right hlt, byteArray_getElem_push _ _ _ hlt2, dite_eq_right hlt]
        · rw [dite_eq_right hlt2, dite_eq_right hlt]
  have hi' : i < ((List.range' 0 ([0:n] : Std.Legacy.Range).size 1).foldl (fun a _ => a.push 0) b).size := by
    simpa [heq] using hi
  simpa [heq] using hrange (List.range' 0 ([0:n] : Std.Legacy.Range).size 1) b i hi'

private theorem u32_rotr_getLsbD (x n : UInt32) (hn : n.toNat < 32) (i : Nat) (hi : i < 32) :
    (Fast.Ref.rotr32 x n).toBitVec.getLsbD i = x.toBitVec.getLsbD ((i + n.toNat) % 32) := by
  unfold Fast.Ref.rotr32
  have h1 : (n.toBitVec % (32 : BitVec 32)).toNat = n.toNat := by
    rw [BitVec.toNat_umod]; change n.toNat % 32 = n.toNat; exact Nat.mod_eq_of_lt hn
  have hsub : (32 - n).toNat = 32 - n.toNat := by
    rw [UInt32.toNat_sub_of_le]
    · rfl
    · exact Nat.le_of_lt hn
  have h2 : ((32 - n).toBitVec % (32 : BitVec 32)).toNat = (32 - n.toNat) % 32 := by
    rw [BitVec.toNat_umod]; change (32 - n).toNat % 32 = _; rw [hsub]
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft,
             BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', h1, h2,
             BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             hi, decide_true, Bool.true_and]
  by_cases hn0 : n.toNat = 0
  · simp [hn0, Nat.mod_eq_of_lt hi]
  · have hmod : (32 - n.toNat) % 32 = 32 - n.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hlt : i + n.toNat < 32
    · have hc : i < 32 - n.toNat := by omega
      have hmod2 : (i + n.toNat) % 32 = i + n.toNat := Nat.mod_eq_of_lt hlt
      simp only [hc, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, hmod2]
      congr 1; omega
    · have hc : ¬ (i < 32 - n.toNat) := by omega
      have hge : 32 ≤ n.toNat + i := by omega
      have hmod2 : (i + n.toNat) % 32 = i - (32 - n.toNat) := by omega
      simp only [hc, decide_false, Bool.not_false, Bool.true_and,
                 BitVec.getLsbD_of_ge x.toBitVec _ hge, Bool.false_or, hmod2]

private theorem u64_rotr_getLsbD (x n : UInt64) (hn : n.toNat < 64) (i : Nat) (hi : i < 64) :
    (Sha512.rotr x n).toBitVec.getLsbD i = x.toBitVec.getLsbD ((i + n.toNat) % 64) := by
  unfold Sha512.rotr
  have h1 : (n.toBitVec % (64 : BitVec 64)).toNat = n.toNat := by
    rw [BitVec.toNat_umod]; change n.toNat % 64 = n.toNat; exact Nat.mod_eq_of_lt hn
  have hsub : (64 - n).toNat = 64 - n.toNat := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact Nat.le_of_lt hn
  have h2 : ((64 - n).toBitVec % (64 : BitVec 64)).toNat = (64 - n.toNat) % 64 := by
    rw [BitVec.toNat_umod]; change (64 - n).toNat % 64 = _; rw [hsub]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
             BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', h1, h2,
             BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             hi, decide_true, Bool.true_and]
  by_cases hn0 : n.toNat = 0
  · simp [hn0, Nat.mod_eq_of_lt hi]
  · have hmod : (64 - n.toNat) % 64 = 64 - n.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hlt : i + n.toNat < 64
    · have hc : i < 64 - n.toNat := by omega
      have hmod2 : (i + n.toNat) % 64 = i + n.toNat := Nat.mod_eq_of_lt hlt
      simp only [hc, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, hmod2]
      congr 1; omega
    · have hc : ¬ (i < 64 - n.toNat) := by omega
      have hge : 64 ≤ n.toNat + i := by omega
      have hmod2 : (i + n.toNat) % 64 = i - (64 - n.toNat) := by omega
      simp only [hc, decide_false, Bool.not_false, Bool.true_and,
                 BitVec.getLsbD_of_ge x.toBitVec _ hge, Bool.false_or, hmod2]

private theorem u64_rotl_getLsbD (x n : UInt64) (hn : n.toNat < 64) (i : Nat) (hi : i < 64) :
    (Keccak.rotl x n).toBitVec.getLsbD i = x.toBitVec.getLsbD ((i + 64 - n.toNat) % 64) := by
  unfold Keccak.rotl
  have h1 : (n.toBitVec % (64 : BitVec 64)).toNat = n.toNat := by
    rw [BitVec.toNat_umod]; change n.toNat % 64 = n.toNat; exact Nat.mod_eq_of_lt hn
  have hsub : (64 - n).toNat = 64 - n.toNat := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact Nat.le_of_lt hn
  have h2 : ((64 - n).toBitVec % (64 : BitVec 64)).toNat = (64 - n.toNat) % 64 := by
    rw [BitVec.toNat_umod]; change (64 - n).toNat % 64 = _; rw [hsub]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
             BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', h1, h2,
             BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             hi, decide_true, Bool.true_and]
  by_cases hn0 : n.toNat = 0
  · simp [hn0, Nat.mod_eq_of_lt hi]
  · have hmod : (64 - n.toNat) % 64 = 64 - n.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases hlt : i < n.toNat
    · have hmod2 : (i + 64 - n.toNat) % 64 = 64 - n.toNat + i := by omega
      simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, hmod2]
    · have hge : 64 ≤ 64 - n.toNat + i := by omega
      have hmod2 : (i + 64 - n.toNat) % 64 = i - n.toNat := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and,
                 BitVec.getLsbD_of_ge x.toBitVec _ hge, Bool.or_false, hmod2]

-- ============================================================================
-- 1. Crypto.Sha256 (FIPS 180-4)
-- ============================================================================

/-- `Sha256.init` holds the 8 initial 32-bit hash words (32 bytes). -/
theorem sha256_init_size : Sha256.init.size = 32 := by
  simp [Sha256.init, fast_push32_size, byteArray_emptyWithCapacity_size]

/-- `Sha256.init` encodes the exact FIPS 180-4 §5.3.3 initial hash values. -/
theorem sha256_init_words :
    Fast.le32 Sha256.init 0 = 0x6a09e667 ∧
    Fast.le32 Sha256.init 4 = 0xbb67ae85 ∧
    Fast.le32 Sha256.init 8 = 0x3c6ef372 ∧
    Fast.le32 Sha256.init 12 = 0xa54ff53a ∧
    Fast.le32 Sha256.init 16 = 0x510e527f ∧
    Fast.le32 Sha256.init 20 = 0x9b05688c ∧
    Fast.le32 Sha256.init 24 = 0x1f83d9ab ∧
    Fast.le32 Sha256.init 28 = 0x5be0cd19 := by
  decide

/-- SHA-256 has exactly 64 round constants. -/
theorem sha256_roundConstants_size : Fast.Ref.sha256K.size = 64 := rfl

/-- Processing 0 blocks leaves the SHA-256 state unchanged. -/
theorem sha256_blocks_zero (state data : ByteArray) (off : Nat) :
    Sha256.blocks state data off 0 = state := by
  unfold Sha256.blocks Fast.sha256Blocks Fast.Ref.sha256Blocks
  dsimp only [Id.run, Bind.bind, Pure.pure]
  split <;> (rw [range_forIn_yield]; rfl)

/-- `Fast.Ref.sha256Blocks` preserves the byte length of the state across any number of blocks. -/
theorem sha256_ref_blocks_size (state data : ByteArray) (off count : Nat) :
    (Fast.Ref.sha256Blocks state data off count).size = state.size := by
  unfold Fast.Ref.sha256Blocks
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  exact foldl_size_const _ _ _ (fun acc _ => by simp [fast_put32_size])

/-- `Sha256.blocks` preserves the state size (in particular, 32 bytes stays 32 bytes). -/
theorem sha256_blocks_size (state data : ByteArray) (off count : Nat) :
    (Sha256.blocks state data off count).size = state.size := by
  unfold Sha256.blocks
  split <;> exact sha256_ref_blocks_size state data off count

private theorem push_be32_words_size (h : ByteArray) :
    (forIn (m := Id) [0:8] (ByteArray.emptyWithCapacity 32) fun i out =>
      let v := Fast.le32 h (4 * i)
      .yield ((((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8)).size = 32 := by
  rw [range_forIn_yield]
  have hf := foldl_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1)
    (ByteArray.emptyWithCapacity 32)
    (fun out i =>
      let v := Fast.le32 h (4 * i)
      (((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8)
    4 (fun acc _ => by simp [ByteArray.size_push])
  simpa [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size] using hf

/-- Exact SHA-256 digest length: `Sha256.hash` ALWAYS outputs exactly 32 bytes. -/
theorem sha256_hash_size (data : ByteArray) : (Sha256.hash data).size = 32 := by
  unfold Sha256.hash
  dsimp only [Id.run, Bind.bind, Pure.pure]
  exact push_be32_words_size _

/-- SHA-256 32-bit rotation by 0 is the identity. -/
theorem sha256_rotr32_zero (x : UInt32) : Fast.Ref.rotr32 x 0 = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [u32_rotr_getLsbD x 0 (by decide) i hi]
  simp [Nat.mod_eq_of_lt hi]

/-- SHA-256 32-bit right rotation is invertible: rotating by `n` then `32 - n` recovers `x`. -/
theorem sha256_rotr32_inv (x n : UInt32) (h1 : 0 < n.toNat) (h2 : n.toNat < 32) :
    Fast.Ref.rotr32 (Fast.Ref.rotr32 x n) (32 - n) = x := by
  have hsub : (32 - n).toNat = 32 - n.toNat := by
    rw [UInt32.toNat_sub_of_le]; rfl; exact Nat.le_of_lt h2
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [u32_rotr_getLsbD _ (32 - n) (by omega) i hi]
  rw [u32_rotr_getLsbD x n h2 _ (Nat.mod_lt _ (by omega))]
  congr 1
  omega

/-- SHA-256 32-bit right rotation distributes over XOR. -/
theorem sha256_rotr32_xor (x y n : UInt32) (hn : n.toNat < 32) :
    Fast.Ref.rotr32 (x ^^^ y) n = Fast.Ref.rotr32 x n ^^^ Fast.Ref.rotr32 y n := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      u32_rotr_getLsbD _ n hn i hi, u32_rotr_getLsbD x n hn i hi, u32_rotr_getLsbD y n hn i hi,
      UInt32.toBitVec_xor, BitVec.getLsbD_xor]

/-- SHA-256 `Ch(e, f, g) = (e & f) ^ (~e & g)` algebraic identities:
selector laws, idempotence, and complement-swap symmetry. -/
theorem sha256_ch_identities (e f g : UInt32) :
    ((e &&& f) ^^^ (~~~e &&& f)) = f ∧
    ((0 &&& f) ^^^ (~~~(0 : UInt32) &&& g)) = g ∧
    ((e &&& f) ^^^ (~~~e &&& g)) = ((~~~e &&& g) ^^^ (~~~(~~~e) &&& f)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply UInt32.eq_of_toBitVec_eq; ext i hi
    simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
               BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
    cases e.toBitVec[i] <;> cases f.toBitVec[i] <;> rfl
  · apply UInt32.eq_of_toBitVec_eq; ext i hi
    simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
               BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
    have h0 : (0 : UInt32).toBitVec[i] = false := by simp
    rw [h0]
    cases f.toBitVec[i] <;> cases g.toBitVec[i] <;> rfl
  · apply UInt32.eq_of_toBitVec_eq; ext i hi
    simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
               BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
    cases e.toBitVec[i] <;> cases f.toBitVec[i] <;> cases g.toBitVec[i] <;> rfl

/-- SHA-256 `Maj(a, b, c) = (a & b) ^ (a & c) ^ (b & c)` algebraic identities:
full permutation symmetry, idempotence, and De Morgan self-duality. -/
theorem sha256_maj_identities (a b c : UInt32) :
    ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)) = ((b &&& a) ^^^ (b &&& c) ^^^ (a &&& c)) ∧
    ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)) = ((a &&& c) ^^^ (a &&& b) ^^^ (c &&& b)) ∧
    ((a &&& a) ^^^ (a &&& c) ^^^ (a &&& c)) = a ∧
    ((~~~a &&& ~~~b) ^^^ (~~~a &&& ~~~c) ^^^ (~~~b &&& ~~~c)) =
      ~~~((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt32.eq_of_toBitVec_eq; ext i hi
    simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
               BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
    cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> rfl

/-- SHA-256 `Σ₀(x) = ROTR²(x) ⊕ ROTR¹³(x) ⊕ ROTR²²(x)` and `Σ₁(x) = ROTR⁶(x) ⊕ ROTR¹¹(x) ⊕ ROTR²⁵(x)`
are GF(2)-linear (XOR homomorphisms). -/
theorem sha256_sigma_xor_linear (x y : UInt32) :
    (Fast.Ref.rotr32 (x ^^^ y) 2 ^^^ Fast.Ref.rotr32 (x ^^^ y) 13 ^^^ Fast.Ref.rotr32 (x ^^^ y) 22) =
      (Fast.Ref.rotr32 x 2 ^^^ Fast.Ref.rotr32 x 13 ^^^ Fast.Ref.rotr32 x 22) ^^^
      (Fast.Ref.rotr32 y 2 ^^^ Fast.Ref.rotr32 y 13 ^^^ Fast.Ref.rotr32 y 22) ∧
    (Fast.Ref.rotr32 (x ^^^ y) 6 ^^^ Fast.Ref.rotr32 (x ^^^ y) 11 ^^^ Fast.Ref.rotr32 (x ^^^ y) 25) =
      (Fast.Ref.rotr32 x 6 ^^^ Fast.Ref.rotr32 x 11 ^^^ Fast.Ref.rotr32 x 25) ^^^
      (Fast.Ref.rotr32 y 6 ^^^ Fast.Ref.rotr32 y 11 ^^^ Fast.Ref.rotr32 y 25) := by
  constructor
  · rw [sha256_rotr32_xor x y 2 (by decide), sha256_rotr32_xor x y 13 (by decide),
        sha256_rotr32_xor x y 22 (by decide)]
    apply UInt32.eq_of_toBitVec_eq; ext i hi
    simp only [UInt32.toBitVec_xor, BitVec.getElem_xor]
    cases (Fast.Ref.rotr32 x 2).toBitVec[i] <;>
    cases (Fast.Ref.rotr32 y 2).toBitVec[i] <;>
    cases (Fast.Ref.rotr32 x 13).toBitVec[i] <;>
    cases (Fast.Ref.rotr32 y 13).toBitVec[i] <;>
    cases (Fast.Ref.rotr32 x 22).toBitVec[i] <;>
    cases (Fast.Ref.rotr32 y 22).toBitVec[i] <;> rfl
  · rw [sha256_rotr32_xor x y 6 (by decide), sha256_rotr32_xor x y 11 (by decide),
        sha256_rotr32_xor x y 25 (by decide)]
    apply UInt32.eq_of_toBitVec_eq; ext i hi
    simp only [UInt32.toBitVec_xor, BitVec.getElem_xor]
    cases (Fast.Ref.rotr32 x 6).toBitVec[i] <;>
    cases (Fast.Ref.rotr32 y 6).toBitVec[i] <;>
    cases (Fast.Ref.rotr32 x 11).toBitVec[i] <;>
    cases (Fast.Ref.rotr32 y 11).toBitVec[i] <;>
    cases (Fast.Ref.rotr32 x 25).toBitVec[i] <;>
    cases (Fast.Ref.rotr32 y 25).toBitVec[i] <;> rfl

-- ============================================================================
-- 2. Crypto.Sha512 (FIPS 180-4 SHA-512 & SHA-384)
-- ============================================================================

/-- SHA-512 has 80 round constants, 8 initial words, and SHA-384 has 8 initial words. -/
theorem sha512_constants_sizes :
    Sha512.k.size = 80 ∧ Sha512.init.size = 8 ∧ Sha384.init.size = 8 :=
  ⟨rfl, rfl, rfl⟩

/-- SHA-512 and SHA-384 have completely distinct initialization vectors (domain separation). -/
theorem sha512_sha384_init_distinct :
    ∀ i (hi : i < 8),
      Sha512.init[i]'(by rw [sha512_constants_sizes.2.1]; exact hi) ≠
      Sha384.init[i]'(by rw [sha512_constants_sizes.2.2]; exact hi) := by
  decide

/-- `Sha512.compress` always produces an 8-word chaining state. -/
theorem sha512_compress_size (h : Array UInt64) (data : ByteArray) (off : Nat) :
    (Sha512.compress h data off).size = 8 := by
  unfold Sha512.compress
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rfl

/-- `Sha512.rotr` by 0 is the identity. -/
theorem sha512_rotr_zero (x : UInt64) : Sha512.rotr x 0 = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [u64_rotr_getLsbD x 0 (by decide) i hi]
  simp [Nat.mod_eq_of_lt hi]

/-- `Sha512.rotr` is invertible: rotating right by `n` then `64 - n` recovers `x`. -/
theorem sha512_rotr_inv (x n : UInt64) (h1 : 0 < n.toNat) (h2 : n.toNat < 64) :
    Sha512.rotr (Sha512.rotr x n) (64 - n) = x := by
  have hsub : (64 - n).toNat = 64 - n.toNat := by
    rw [UInt64.toNat_sub_of_le]; rfl; exact Nat.le_of_lt h2
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [u64_rotr_getLsbD _ (64 - n) (by omega) i hi]
  rw [u64_rotr_getLsbD x n h2 _ (Nat.mod_lt _ (by omega))]
  congr 1
  omega

/-- `Sha512.rotr` distributes over XOR. -/
theorem sha512_rotr_xor (x y n : UInt64) (hn : n.toNat < 64) :
    Sha512.rotr (x ^^^ y) n = Sha512.rotr x n ^^^ Sha512.rotr y n := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor,
      u64_rotr_getLsbD _ n hn i hi, u64_rotr_getLsbD x n hn i hi, u64_rotr_getLsbD y n hn i hi,
      UInt64.toBitVec_xor, BitVec.getLsbD_xor]

/-- Exact block-alignment of `Sha512.tail`: the padded tail is ALWAYS 128 bytes
(when `data.size % 128 < 112`) or 256 bytes (otherwise), hence always a positive
multiple of the 128-byte SHA-512 block size. -/
theorem sha512_tail_size (data : ByteArray) :
    (Sha512.tail data).size = if data.size % 128 < 112 then 128 else 256 := by
  unfold Sha512.tail
  dsimp only [Id.run, Bind.bind, Pure.pure]
  let t0 : ByteArray := (data.extract (data.size / 128 * 128) data.size).push 0x80
  have ht0 : t0.size = data.size % 128 + 1 := by
    simp only [t0, ByteArray.size_push, ByteArray.size_extract, Nat.min_self]
    omega
  let target : Nat := if data.size % 128 < 112 then 112 else 240
  have hloop :
      (forIn (m := Id) Lean.Loop.mk t0 fun _ t =>
        if (t.size % 128 != 112) = true then .yield (t.push 0)
        else .done t).size = target := by
    apply loop_induction
      (inv := fun (t : ByteArray) => t0.size ≤ t.size ∧ t.size ≤ target ∧ (t.size < target → t.size % 128 ≠ 112))
      (measure := fun (t : ByteArray) => target - t.size)
      (post := fun (t : ByteArray) => t.size = target)
    · intro t ⟨hge0, hle, hne⟩
      by_cases hcond : t.size % 128 ≠ 112
      · have htrue : (t.size % 128 != 112) = true := by simp [hcond]
        rw [ite_eq_left htrue]
        have hlt : t.size < target := by
          have : target % 128 = 112 := by simp only [target]; split <;> decide
          omega
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · have hp : (t.push 0).size = t.size + 1 := ByteArray.size_push
          omega
        · have hp : (t.push 0).size = t.size + 1 := ByteArray.size_push
          omega
        · intro hlt'
          have hp : (t.push 0).size = t.size + 1 := ByteArray.size_push
          rw [hp] at hlt' ⊢
          by_cases h112 : data.size % 128 < 112
          · have ht : target = 112 := ite_eq_left h112
            rw [ht] at hlt'
            omega
          · have ht : target = 240 := ite_eq_right h112
            rw [ht] at hlt'
            omega
        · have hp : (t.push 0).size = t.size + 1 := ByteArray.size_push
          omega
      · have hfalse : ¬ ((t.size % 128 != 112) = true) := by simp [hcond]
        rw [ite_eq_right hfalse]
        by_cases hlt : t.size < target
        · exact absurd (hne hlt) (by omega)
        · omega
    · refine ⟨Nat.le_refl _, ?_, ?_⟩
      · by_cases h112 : data.size % 128 < 112
        · have ht : target = 112 := ite_eq_left h112
          rw [ht, ht0]; omega
        · have ht : target = 240 := ite_eq_right h112
          rw [ht, ht0]; omega
      · intro hlt
        by_cases h112 : data.size % 128 < 112
        · have ht : target = 112 := ite_eq_left h112
          rw [ht, ht0] at hlt
          rw [ht0]; omega
        · have ht : target = 240 := ite_eq_right h112
          rw [ht, ht0] at hlt
          rw [ht0]; omega
  rw [range_forIn_yield, range_forIn_yield]
  rw [foldl_size_add _ _ _ 1 (fun _ _ => ByteArray.size_push),
      foldl_size_add _ _ _ 1 (fun _ _ => ByteArray.size_push)]
  change (forIn (m := Id) Lean.Loop.mk t0 fun _ t =>
    if (t.size % 128 != 112) = true then .yield (t.push 0) else .done t).size + _ + _ = _
  rw [hloop]
  simp only [List.length_range', Std.Legacy.Range.size, target]
  split <;> omega

/-- `Sha512.tail` is always block-aligned (`size % 128 = 0`) and non-empty. -/
theorem sha512_tail_aligned (data : ByteArray) :
    (Sha512.tail data).size % 128 = 0 ∧ 0 < (Sha512.tail data).size := by
  rw [sha512_tail_size]
  split <;> decide

private theorem push_be64_words_size (k : Nat) (getWord : Nat → UInt64) (cap : Nat) :
    (forIn (m := Id) [0:k] (ByteArray.emptyWithCapacity cap) fun i out =>
      .yield (forIn (m := Id) [0:8] out fun j acc =>
        .yield (acc.push (getWord i >>> ((7 - j).toUInt64 * 8)).toUInt8))).size = k * 8 := by
  rw [range_forIn_yield]
  have h := foldl_size_add (List.range' 0 ([0:k] : Std.Legacy.Range).size 1)
    (ByteArray.emptyWithCapacity cap)
    (fun out i => forIn (m := Id) [0:8] out fun j acc =>
      .yield (acc.push (getWord i >>> ((7 - j).toUInt64 * 8)).toUInt8))
    8 (fun acc i => by
      rw [range_forIn_yield]
      have hinner := foldl_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1) acc
        (fun a j => a.push (getWord i >>> ((7 - j).toUInt64 * 8)).toUInt8) 1
        (fun _ _ => ByteArray.size_push)
      simpa [Std.Legacy.Range.size] using hinner)
  simpa [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size] using h

/-- Exact SHA-512 portable digest length: 64 bytes. -/
theorem sha512_hashPortable_size (data : ByteArray) : (Sha512.hashPortable data).size = 64 := by
  unfold Sha512.hashPortable
  dsimp only [Id.run, Bind.bind, Pure.pure]
  exact push_be64_words_size 8 (fun i => (forIn (m := Id) [0:(Sha512.tail data).size / 128]
    (forIn (m := Id) [0:data.size / 128] Sha512.init fun b h => .yield (Sha512.compress h data (b * 128))).run
    fun b h => .yield (Sha512.compress h (Sha512.tail data) (b * 128))).run[i]!) 64

/-- Exact SHA-512 blocks digest length: 64 bytes. -/
theorem sha512_hashBlocks_size (data : ByteArray) : (Sha512.hashBlocks data).size = 64 := by
  unfold Sha512.hashBlocks
  dsimp only [Id.run, Bind.bind, Pure.pure]
  exact push_be64_words_size 8 (fun i => Fast.le64 _ (8 * i)) 64

/-- Exact SHA-512 digest length: `Sha512.hash` ALWAYS outputs 64 bytes. -/
theorem sha512_hash_size (data : ByteArray) : (Sha512.hash data).size = 64 := by
  unfold Sha512.hash
  split
  · exact sha512_hashBlocks_size data
  · exact sha512_hashPortable_size data

/-- Exact SHA-384 portable digest length: 48 bytes. -/
theorem sha384_hashPortable_size (data : ByteArray) : (Sha384.hashPortable data).size = 48 := by
  unfold Sha384.hashPortable
  dsimp only [Id.run, Bind.bind, Pure.pure]
  exact push_be64_words_size 6 (fun i => (forIn (m := Id) [0:(Sha512.tail data).size / 128]
    (forIn (m := Id) [0:data.size / 128] Sha384.init fun b h => .yield (Sha512.compress h data (b * 128))).run
    fun b h => .yield (Sha512.compress h (Sha512.tail data) (b * 128))).run[i]!) 48

/-- Exact SHA-384 blocks digest length: 48 bytes. -/
theorem sha384_hashBlocks_size (data : ByteArray) : (Sha384.hashBlocks data).size = 48 := by
  unfold Sha384.hashBlocks
  dsimp only [Id.run, Bind.bind, Pure.pure]
  exact push_be64_words_size 6 (fun i => Fast.le64 _ (8 * i)) 48

/-- Exact SHA-384 digest length: `Sha384.hash` ALWAYS outputs 48 bytes. -/
theorem sha384_hash_size (data : ByteArray) : (Sha384.hash data).size = 48 := by
  unfold Sha384.hash
  split
  · exact sha384_hashBlocks_size data
  · exact sha384_hashPortable_size data

-- ============================================================================
-- 3. Crypto.Blake2b (RFC 7693)
-- ============================================================================

/-- BLAKE2b's message schedule `sigma` has exact size 12 × 16 = 192. -/
theorem blake2b_sigma_size : Blake2b.sigma.size = 192 := by
  unfold Blake2b.sigma; rfl

private def checkRowPerm16 (row : List Nat) : Bool :=
  (List.range 16).all (fun x => row.contains x)

private def checkRowsPerm16 : Nat → List Nat → Bool
  | 0, _ => true
  | n + 1, l => checkRowPerm16 (l.take 16) && checkRowsPerm16 n (l.drop 16)

private theorem checkRowsPerm16_sound (n : Nat) :
    ∀ (l : List Nat), checkRowsPerm16 n l = true →
      ∀ r, r < n → ∀ x, x < 16 → x ∈ (l.drop (16 * r)).take 16 := by
  induction n with
  | zero => intro _ _ r hr; omega
  | succ n ih =>
    intro l h r hr x hx
    simp only [checkRowsPerm16, Bool.and_eq_true] at h
    cases r with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero]
      have h1 := List.all_eq_true.mp h.1 x (List.mem_range.mpr hx)
      exact List.contains_iff_mem.mp h1
    | succ r =>
      have hsub := ih (l.drop 16) h.2 r (by omega) x hx
      rw [List.drop_drop] at hsub
      have heq : 16 + 16 * r = 16 * (r + 1) := by omega
      simpa [heq] using hsub

/-- Every entry of `Blake2b.sigma` is `< 16`, rows 10 and 11 repeat rows 0 and 1,
and each of the 12 rounds visits every message word `0..15`. -/
theorem blake2b_sigma_invariants :
    (∀ x ∈ Blake2b.sigma.toList, x < 16) ∧
    Blake2b.sigma.toList.drop 160 = Blake2b.sigma.toList.take 32 ∧
    (∀ r, r < 12 → ∀ x, x < 16 → x ∈ (Blake2b.sigma.toList.drop (16 * r)).take 16) := by
  have hb : Blake2b.sigma.toList.all (fun x => decide (x < 16)) = true := by decide
  have hr : Blake2b.sigma.toList.drop 160 = Blake2b.sigma.toList.take 32 := by decide
  have hp : checkRowsPerm16 12 Blake2b.sigma.toList = true := by decide
  refine ⟨?_, hr, checkRowsPerm16_sound 12 _ hp⟩
  intro x hx
  have := List.all_eq_true.mp hb x hx
  simpa using this

/-- BLAKE2b's IV matches SHA-512's FIPS 180-4 IV (first 64 bits of √p_i). -/
theorem blake2b_iv_matches_sha512 :
    #[Blake2b.iv0, Blake2b.iv1, Blake2b.iv2, Blake2b.iv3,
      Blake2b.iv4, Blake2b.iv5, Blake2b.iv6, Blake2b.iv7] = Sha512.init := by
  decide

private theorem u64_xor_cancel_left {a x y : UInt64} (h : a ^^^ x = a ^^^ y) : x = y := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi
  have hb := congrArg (fun v => v.toBitVec[i]) h
  clear h
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor] at hb
  cases a.toBitVec[i] <;> simp_all

private theorem u64_xor_assoc (a b c : UInt64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> rfl

private theorem u64_ofNat_getLsbD_ge8 {n : Nat} (hn : n < 256) (i : Nat) (hi : 8 ≤ i) :
    n.toUInt64.toBitVec.getLsbD i = false := by
  rw [BitVec.getLsbD]
  have htn : n.toUInt64.toBitVec.toNat = n := by
    change n % 2 ^ 64 = n; exact Nat.mod_eq_of_lt (by omega)
  rw [htn]
  have hpow : 256 ≤ 2 ^ i := by
    have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
    omega
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn hpow)

/-- BLAKE2b parameter-block domain separation: distinct `(outLen, keyLen)` in `0..255`
produce distinct initial states (in particular BLAKE2b-256 ≠ BLAKE2b-512). -/
theorem blake2b_start_injective {o1 o2 k1 k2 : Nat}
    (ho1 : o1 < 256) (ho2 : o2 < 256) (hk1 : k1 < 256) (hk2 : k2 < 256)
    (h : Blake2b.start o1 k1 = Blake2b.start o2 k2) : o1 = o2 ∧ k1 = k2 := by
  have h0 : (Blake2b.start o1 k1).h0 = (Blake2b.start o2 k2).h0 := congrArg Blake2b.State.h0 h
  simp only [Blake2b.start] at h0
  simp only [u64_xor_assoc] at h0
  have hxor : (k1.toUInt64 <<< 8) ^^^ o1.toUInt64 = (k2.toUInt64 <<< 8) ^^^ o2.toUInt64 :=
    u64_xor_cancel_left (u64_xor_cancel_left h0)
  have h8 : ((8 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 8 := by decide
  have ho_eq : o1.toUInt64 = o2.toUInt64 := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi8 : i < 8
    · have hb := congrArg (fun v => v.toBitVec.getLsbD i) hxor
      simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq',
                 BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, h8, hi8, decide_true,
                 Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_xor] at hb
      exact hb
    · rw [u64_ofNat_getLsbD_ge8 ho1 i (by omega), u64_ofNat_getLsbD_ge8 ho2 i (by omega)]
  have hk_eq : k1.toUInt64 = k2.toUInt64 := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi8 : i < 8
    · have hb := congrArg (fun v => v.toBitVec.getLsbD (i + 8)) hxor
      have hge8 : ¬ (i + 8 < 8) := by omega
      have hlt64 : i + 8 < 64 := by omega
      simp only [UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq',
                 BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, h8, hlt64, hge8,
                 decide_true, decide_false, Bool.not_false, Bool.true_and,
                 u64_ofNat_getLsbD_ge8 ho1 (i + 8) (by omega),
                 u64_ofNat_getLsbD_ge8 ho2 (i + 8) (by omega),
                 Bool.xor_false, Nat.add_sub_cancel] at hb
      exact hb
    · rw [u64_ofNat_getLsbD_ge8 hk1 i (by omega), u64_ofNat_getLsbD_ge8 hk2 i (by omega)]
  have ho_nat : o1 = o2 := by
    have := congrArg UInt64.toNat ho_eq
    change o1 % 2 ^ 64 = o2 % 2 ^ 64 at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hk_nat : k1 = k2 := by
    have := congrArg UInt64.toNat hk_eq
    change k1 % 2 ^ 64 = k2 % 2 ^ 64 at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  exact ⟨ho_nat, hk_nat⟩

/-- BLAKE2b-256 and BLAKE2b-512 start from strictly distinct states (BLAKE2b-256 is not truncated BLAKE2b-512). -/
theorem blake2b_start_256_ne_512 : Blake2b.start 32 0 ≠ Blake2b.start 64 0 := by
  intro h
  have ⟨ho, _⟩ := blake2b_start_injective (by omega) (by omega) (by omega) (by omega) h
  omega

/-- `Blake2b.rotr` is invertible: rotating by `n` then `64 - n` recovers `x`. -/
theorem blake2b_rotr_inv (x n : UInt64) (h1 : 0 < n.toNat) (h2 : n.toNat < 64) :
    Blake2b.rotr (Blake2b.rotr x n) (64 - n) = x :=
  sha512_rotr_inv x n h1 h2

/-- `Blake2b.State.bytes` always serializes to 64 bytes. -/
theorem blake2b_state_bytes_size (s : Blake2b.State) : (Blake2b.State.bytes s).size = 64 := by
  simp [Blake2b.State.bytes, fast_push64_size, byteArray_emptyWithCapacity_size]

/-- `Blake2b.output s outLen` has exact size `min outLen 64`. -/
theorem blake2b_output_size (s : Blake2b.State) (outLen : Nat) :
    (Blake2b.output s outLen).size = min outLen 64 := by
  unfold Blake2b.output
  dsimp only [Id.run, Pure.pure]
  simp [ByteArray.size_extract, fast_push64_size, byteArray_emptyWithCapacity_size]

/-- Exact output length of `Blake2b.hash`: `min outLen 64` for all `outLen` and `data`. -/
theorem blake2b_hash_size (outLen : Nat) (data : ByteArray) :
    (Blake2b.hash outLen data).size = min outLen 64 := by
  have ha : Fast.a64 = false := rfl
  simp [Blake2b.hash, ha, blake2b_output_size]

/-- Exact BLAKE2b-256 digest length: 32 bytes. -/
theorem blake2b_hash256_size (data : ByteArray) : (Blake2b.hash256 data).size = 32 := by
  simp [Blake2b.hash256, blake2b_hash_size]

/-- Exact BLAKE2b-512 digest length: 64 bytes. -/
theorem blake2b_hash512_size (data : ByteArray) : (Blake2b.hash512 data).size = 64 := by
  simp [Blake2b.hash512, blake2b_hash_size]

/-- Exact Sui typed-object digest length: 32 bytes. -/
theorem blake2b_digest_size (pre : String) (bcs : ByteArray) :
    (Blake2b.digest pre bcs).size = 32 :=
  blake2b_hash256_size _

/-- Keyed BLAKE2b with an empty key reduces identically to unkeyed `Blake2b.hash`. -/
theorem blake2b_hashKeyed_empty (outLen : Nat) (data : ByteArray) :
    Blake2b.hashKeyed outLen ByteArray.empty data = Blake2b.hash outLen data := by
  simp [Blake2b.hashKeyed]

/-- Exact output length of keyed BLAKE2b: `min outLen 64` for all keys and inputs. -/
theorem blake2b_hashKeyed_size (outLen : Nat) (key data : ByteArray) :
    (Blake2b.hashKeyed outLen key data).size = min outLen 64 := by
  unfold Blake2b.hashKeyed
  split
  · exact blake2b_hash_size outLen data
  · split <;> exact blake2b_output_size _ outLen

/-- Batch hashing `Blake2b.hash256Many` maps `Blake2b.hash256` across the message array. -/
theorem blake2b_hash256Many_eq_map (msgs : Array ByteArray) :
    Blake2b.hash256Many msgs = msgs.map Blake2b.hash256 := by
  have hx : Fast.x86 = false := rfl
  have hfold : ∀ (l : List ByteArray) (acc : Array ByteArray),
      l.foldl (fun a m => a.push (Blake2b.hash256 m)) acc =
        acc ++ (l.map Blake2b.hash256).toArray := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons m ms ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons]
      rw [ih (acc.push (Blake2b.hash256 m))]
      apply Array.ext'
      simp [Array.toList_append]
  unfold Blake2b.hash256Many
  simp only [hx, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Id.run, Bind.bind, Pure.pure]
  rw [array_forIn_yield_eq_foldl, hfold]
  apply Array.ext'
  simp

theorem blake2b_hash256Many_size (msgs : Array ByteArray) :
    (Blake2b.hash256Many msgs).size = msgs.size := by
  rw [blake2b_hash256Many_eq_map, Array.size_map]

theorem blake2b_hash256Many_elem_size (msgs : Array ByteArray) (i : Nat)
    (hi : i < (Blake2b.hash256Many msgs).size) :
    (Blake2b.hash256Many msgs)[i].size = 32 := by
  have hi' : i < msgs.size := by simpa [blake2b_hash256Many_size] using hi
  simp only [blake2b_hash256Many_eq_map, Array.getElem_map]
  exact blake2b_hash256_size _

-- ============================================================================
-- 4. Crypto.Blake3
-- ============================================================================

/-- BLAKE3's IV has 8 words and its 4 domain flags are nonzero and pairwise bit-disjoint. -/
theorem blake3_iv_and_flags :
    Blake3.iv.size = 8 ∧
    Blake3.chunkStart ≠ 0 ∧ Blake3.chunkEnd ≠ 0 ∧ Blake3.parent ≠ 0 ∧ Blake3.root ≠ 0 ∧
    (Blake3.chunkStart &&& Blake3.chunkEnd) = 0 ∧
    (Blake3.chunkStart &&& Blake3.parent) = 0 ∧
    (Blake3.chunkStart &&& Blake3.root) = 0 ∧
    (Blake3.chunkEnd &&& Blake3.parent) = 0 ∧
    (Blake3.chunkEnd &&& Blake3.root) = 0 ∧
    (Blake3.parent &&& Blake3.root) = 0 := by
  decide

private def blake3Perm : Array Nat := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

private theorem blake3Perm_bijective :
    blake3Perm.size = 16 ∧
    (∀ i, i < 16 → blake3Perm[i]! < 16) ∧
    (∀ y, y < 16 → ∃ i, i < 16 ∧ blake3Perm[i]! = y) := by
  have h1 : (List.range 16).all (fun i => decide (blake3Perm[i]! < 16)) = true := by decide
  have h2 : (List.range 16).all (fun y => (List.range 16).any (fun i => blake3Perm[i]! == y)) = true := by decide
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    simpa using List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
  · intro y hy
    have ha := List.all_eq_true.mp h2 y (List.mem_range.mpr hy)
    obtain ⟨i, him, hie⟩ := List.any_eq_true.mp ha
    exact ⟨i, List.mem_range.mp him, by simpa using hie⟩

private def blake3RoundPrefix (out : ByteArray) (r n : Nat) : ByteArray :=
  (List.range' 0 n 1).foldl (fun a i => a.push a[(r - 1) * 16 + blake3Perm[i]!]!) out

private def blake3RoundStep (out : ByteArray) (r : Nat) : ByteArray :=
  blake3RoundPrefix out r 16

private theorem blake3RoundStep_size (out : ByteArray) (r : Nat) :
    (blake3RoundStep out r).size = out.size + 16 := by
  unfold blake3RoundStep blake3RoundPrefix
  have h := foldl_size_add (List.range' 0 16 1) out
    (fun a i => a.push a[(r - 1) * 16 + blake3Perm[i]!]!) 1 (fun _ _ => ByteArray.size_push)
  simpa using h

private theorem blake3RoundPrefix_spec (out : ByteArray) (r : Nat) (hr : 1 ≤ r)
    (hsz : out.size = r * 16) :
    ∀ (n : Nat) (_hn : n ≤ 16),
      (blake3RoundPrefix out r n).size = out.size + n ∧
      ∀ (i : Nat) (_hi : i < out.size + n),
        (blake3RoundPrefix out r n)[i]! =
          if _h : i < out.size then out[i]!
          else out[(r - 1) * 16 + blake3Perm[i - out.size]!]! := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨by simp [blake3RoundPrefix], fun i hi => ?_⟩
    have hi0 : i < out.size := by omega
    simp only [blake3RoundPrefix, List.range'_zero, List.foldl_nil, dite_eq_left hi0]
  | succ n ih =>
    intro hn
    obtain ⟨hprev_sz, hprev_get⟩ := ih (by omega)
    have hstep : blake3RoundPrefix out r (n + 1) =
        (blake3RoundPrefix out r n).push
          (blake3RoundPrefix out r n)[(r - 1) * 16 + blake3Perm[n]!]! := by
      unfold blake3RoundPrefix
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsz' : (blake3RoundPrefix out r (n + 1)).size = out.size + (n + 1) := by
      rw [hstep, ByteArray.size_push, hprev_sz]; omega
    refine ⟨hsz', fun i hi => ?_⟩
    have hi_push : i < ((blake3RoundPrefix out r n).push
        (blake3RoundPrefix out r n)[(r - 1) * 16 + blake3Perm[n]!]!).size := by
      rw [ByteArray.size_push, hprev_sz]; omega
    rw [hstep, byteArray_getElem!_eq_getElem _ _ hi_push, byteArray_getElem_push _ _ _ hi_push]
    by_cases hip : i < (blake3RoundPrefix out r n).size
    · rw [dite_eq_left hip, ← byteArray_getElem!_eq_getElem _ _ hip]
      exact hprev_get i (by omega)
    · rw [dite_eq_right hip]
      have hi_eq : i = out.size + n := by omega
      have hnotlt : ¬ (i < out.size) := by omega
      rw [dite_eq_right hnotlt]
      have hidx_lt : (r - 1) * 16 + blake3Perm[n]! < out.size := by
        have hp := blake3Perm_bijective.2.1 n (by omega)
        omega
      have hget_prev := hprev_get ((r - 1) * 16 + blake3Perm[n]!) (by omega)
      rw [hget_prev, dite_eq_left hidx_lt]
      have hsub : i - out.size = n := by omega
      simp only [hsub]

private theorem blake3RoundStep_getElem_lt (out : ByteArray) (r : Nat) (hr : 1 ≤ r)
    (hsz : out.size = r * 16) :
    ∀ (i : Nat) (hi : i < (blake3RoundStep out r).size),
      (blake3RoundStep out r)[i] =
        if _h : i < out.size then out[i]!
        else out[(r - 1) * 16 + blake3Perm[i - out.size]!]! := by
  intro i hi
  rw [← byteArray_getElem!_eq_getElem _ _ hi]
  have hi' : i < out.size + 16 := by rw [blake3RoundStep_size] at hi; exact hi
  rw [blake3RoundStep.eq_def]
  exact (blake3RoundPrefix_spec out r hr hsz 16 (Nat.le_refl 16)).2 i hi'

/-- BLAKE3's 7-round message schedule has exact length 112 bytes. -/
theorem blake3_schedule_size : Blake3.schedule.size = 112 := by
  let base := (List.range' 0 16 1).foldl (fun out i => out.push i.toUInt8) (ByteArray.emptyWithCapacity 112)
  have heq : Blake3.schedule = (List.range' 1 6 1).foldl blake3RoundStep base := by
    unfold Blake3.schedule blake3RoundStep blake3RoundPrefix blake3Perm
    dsimp only [Id.run, Bind.bind, Pure.pure, base]
    rw [range_forIn_yield, range_forIn_yield]
    have hr1 : ([0:16] : Std.Legacy.Range).size = 16 := rfl
    have hr2 : ([1:7] : Std.Legacy.Range).size = 6 := rfl
    simp only [hr1, hr2]
    congr 1
    funext out r
    rw [range_forIn_yield]
    rfl
  rw [heq]
  have h1 := foldl_size_add (List.range' 1 6 1) base blake3RoundStep 16 blake3RoundStep_size
  have h0 := foldl_size_add (List.range' 0 16 1) (ByteArray.emptyWithCapacity 112)
    (fun out i => out.push i.toUInt8) 1 (fun _ _ => ByteArray.size_push)
  rw [h1, h0]
  simp [byteArray_emptyWithCapacity_size]

/-- Every entry of BLAKE3's 7-round message schedule is `< 16`, and each round is
a bijection on `0..15` (proved directly by induction over the 7 permutation rounds). -/
theorem blake3_schedule_invariants :
    (∀ i (hi : i < 112), (Blake3.schedule[i]'(by rw [blake3_schedule_size]; exact hi)).toNat < 16) ∧
    (∀ r (hr : r < 7), ∀ x, x < 16 → ∃ j, ∃ (hj : j < 16),
      (Blake3.schedule[16 * r + j]'(by rw [blake3_schedule_size]; omega)).toNat = x) := by
  let base := (List.range' 0 16 1).foldl (fun out i => out.push i.toUInt8) (ByteArray.emptyWithCapacity 112)
  have hbase_sz : base.size = 16 := by
    have h0 := foldl_size_add (List.range' 0 16 1) (ByteArray.emptyWithCapacity 112)
      (fun out i => out.push i.toUInt8) 1 (fun _ _ => ByteArray.size_push)
    simpa [base, byteArray_emptyWithCapacity_size] using h0
  have hbase_get : ∀ i (hi : i < 16), (base[i]'(by rw [hbase_sz]; exact hi)).toNat = i := by
    intro i hi
    have hidx := foldl_push_index (f := Nat.toUInt8) 16 0 (ByteArray.emptyWithCapacity 112) i (by rw [hbase_sz]; exact hi)
    simp only [byteArray_emptyWithCapacity_size, Nat.not_lt_zero, Nat.sub_zero, Nat.zero_add, ↓reduceDIte] at hidx
    rw [hidx]
    change i % 256 = i
    omega
  have hind : ∀ (m : Nat),
      let arr := (List.range' 1 m 1).foldl blake3RoundStep base
      arr.size = (m + 1) * 16 ∧
      (∀ i (hi : i < arr.size), arr[i].toNat < 16) ∧
      (∀ r, r < m + 1 → ∀ x, x < 16 → ∃ j, j < 16 ∧ arr[16 * r + j]!.toNat = x) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simpa using hbase_sz, ?_, ?_⟩
      · intro i hi
        have hi16 : i < 16 := by simpa [hbase_sz] using hi
        have hg := hbase_get i hi16
        simpa [hg] using hi16
      · intro r hr x hx
        have hr0 : r = 0 := by omega
        subst hr0
        refine ⟨x, hx, ?_⟩
        simp only [List.range'_zero, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
        rw [byteArray_getElem!_eq_getElem _ _ (by rw [hbase_sz]; exact hx)]
        exact hbase_get x hx
    | succ m ih =>
      obtain ⟨hsz_prev, hlt_prev, hperm_prev⟩ := ih
      have hlist : List.range' 1 (m + 1) 1 = List.range' 1 m 1 ++ [m + 1] := by
        have := List.range'_concat (s := 1) (n := m) (step := 1)
        simpa [Nat.add_comm] using this
      let prev := (List.range' 1 m 1).foldl blake3RoundStep base
      have hstep_eq : (List.range' 1 (m + 1) 1).foldl blake3RoundStep base = blake3RoundStep prev (m + 1) := by
        rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hsz' : ((List.range' 1 (m + 1) 1).foldl blake3RoundStep base).size = (m + 2) * 16 := by
        rw [hstep_eq, blake3RoundStep_size, hsz_prev]; omega
      have hget_step := blake3RoundStep_getElem_lt prev (m + 1) (by omega) hsz_prev
      refine ⟨hsz', ?_, ?_⟩
      · intro i hi
        have hi' : i < (blake3RoundStep prev (m + 1)).size := by rw [← hstep_eq]; exact hi
        rw [← byteArray_getElem!_eq_getElem _ _ hi, hstep_eq, byteArray_getElem!_eq_getElem _ _ hi',
            hget_step i hi']
        by_cases hip : i < prev.size
        · rw [dite_eq_left hip, byteArray_getElem!_eq_getElem prev i hip]
          exact hlt_prev i hip
        · rw [dite_eq_right hip]
          have hpsz : prev.size = (m + 1) * 16 := hsz_prev
          have hp := blake3Perm_bijective.2.1 (i - prev.size) (by rw [blake3RoundStep_size] at hi'; omega)
          have hidx : (m + 1 - 1) * 16 + blake3Perm[i - prev.size]! < prev.size := by omega
          rw [byteArray_getElem!_eq_getElem prev _ hidx]
          exact hlt_prev _ hidx
      · intro r hr x hx
        by_cases hrm : r < m + 1
        · obtain ⟨j, hj, hjeq⟩ := hperm_prev r hrm x hx
          refine ⟨j, hj, ?_⟩
          have hi' : 16 * r + j < (blake3RoundStep prev (m + 1)).size := by
            rw [blake3RoundStep_size, hsz_prev]; omega
          have hi_prev : 16 * r + j < prev.size := by rw [hsz_prev]; omega
          rw [hstep_eq, byteArray_getElem!_eq_getElem _ _ hi', hget_step (16 * r + j) hi',
              dite_eq_left hi_prev]
          exact hjeq
        · have hreq : r = m + 1 := by omega
          subst hreq
          obtain ⟨j0, hj0, hjeq0⟩ := hperm_prev m (by omega) x hx
          obtain ⟨j, hj, hpermj⟩ := blake3Perm_bijective.2.2 j0 hj0
          refine ⟨j, hj, ?_⟩
          have hi' : 16 * (m + 1) + j < (blake3RoundStep prev (m + 1)).size := by
            rw [blake3RoundStep_size, hsz_prev]; omega
          have hnotlt : ¬ (16 * (m + 1) + j < prev.size) := by rw [hsz_prev]; omega
          rw [hstep_eq, byteArray_getElem!_eq_getElem _ _ hi', hget_step (16 * (m + 1) + j) hi',
              dite_eq_right hnotlt]
          have hsub : 16 * (m + 1) + j - prev.size = j := by rw [hsz_prev]; omega
          have hidx_eq : (m + 1 - 1) * 16 + blake3Perm[16 * (m + 1) + j - prev.size]! = 16 * m + j0 := by
            rw [hsub, hpermj]; omega
          rw [hidx_eq]
          exact hjeq0
  have hsched_eq : Blake3.schedule = (List.range' 1 6 1).foldl blake3RoundStep base := by
    unfold Blake3.schedule blake3RoundStep blake3RoundPrefix blake3Perm
    dsimp only [Id.run, Bind.bind, Pure.pure, base]
    rw [range_forIn_yield, range_forIn_yield]
    have hr1 : ([0:16] : Std.Legacy.Range).size = 16 := rfl
    have hr2 : ([1:7] : Std.Legacy.Range).size = 6 := rfl
    simp only [hr1, hr2]
    congr 1
    funext out r
    rw [range_forIn_yield]
    rfl
  obtain ⟨hsz6, hlt6, hperm6⟩ := hind 6
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i < ((List.range' 1 6 1).foldl blake3RoundStep base).size := by rw [hsz6]; exact hi
    rw [← byteArray_getElem!_eq_getElem _ _ (by rw [blake3_schedule_size]; exact hi),
        hsched_eq, byteArray_getElem!_eq_getElem _ _ hi']
    exact hlt6 i hi'
  · intro r hr x hx
    obtain ⟨j, hj, hjeq⟩ := hperm6 r hr x hx
    refine ⟨j, hj, ?_⟩
    rw [← byteArray_getElem!_eq_getElem _ _ (by rw [blake3_schedule_size]; omega), hsched_eq]
    exact hjeq

/-- `Blake3.rotr` is invertible: rotating by `n` then `32 - n` recovers `x`. -/
theorem blake3_rotr_inv (x n : UInt32) (h1 : 0 < n.toNat) (h2 : n.toNat < 32) :
    Blake3.rotr (Blake3.rotr x n) (32 - n) = x :=
  sha256_rotr32_inv x n h1 h2

/-- `Blake3.compress` always returns 16 words. -/
theorem blake3_compress_size (cv m : Array UInt32) (counter : UInt64) (blockLen flags : UInt32) :
    (Blake3.compress cv m counter blockLen flags).size = 16 := by
  unfold Blake3.compress
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rfl

/-- `Blake3.first8` always returns 8 words. -/
theorem blake3_first8_size (v : Array UInt32) : (Blake3.first8 v).size = 8 := rfl

/-- `Blake3.block` always returns 16 words. -/
theorem blake3_block_size (b : ByteArray) (off : Nat) : (Blake3.block b off).size = 16 := by
  unfold Blake3.block
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have h := foldl_array_size_add (List.range' 0 ([0:16] : Std.Legacy.Range).size 1)
    (Array.emptyWithCapacity 16)
    (fun m i =>
      let j := off + 4 * i
      m.push (b[j]!.toUInt32 ||| (b[j + 1]!.toUInt32 <<< 8) ||| (b[j + 2]!.toUInt32 <<< 16) ||| (b[j + 3]!.toUInt32 <<< 24)))
    1 (fun acc _ => Array.size_push _)
  rw [h]; simp [Std.Legacy.Range.size]

/-- `Blake3.lastBlock` always returns 16 words (even when zero-padding a short block). -/
theorem blake3_lastBlock_size (b : ByteArray) (off stop : Nat) :
    (Blake3.lastBlock b off stop).size = 16 := by
  unfold Blake3.lastBlock
  dsimp only [Id.run, Bind.bind, Pure.pure]
  split
  · exact blake3_block_size b off
  · exact blake3_block_size _ 0

/-- `Blake3.Node.value` always produces an 8-word chaining value and `Node.output` produces 16 words. -/
theorem blake3_node_sizes (n : Blake3.Node) (k : UInt64) :
    n.value.size = 8 ∧ (n.output k).size = 16 :=
  ⟨rfl, blake3_compress_size _ _ _ _ _⟩

/-- `Blake3.join` constructs a valid parent node with `iv`, 16-word block, `blockLen = 64`, `flags = parent`. -/
theorem blake3_join_spec (left right : Array UInt32) :
    let j := Blake3.join left right
    j.cv = Blake3.iv ∧ j.block.size = 16 ∧ j.counter = 0 ∧ j.blockLen = 64 ∧ j.flags = Blake3.parent :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact XOF output length for `Blake3.Node.bytes`: ALWAYS outputs exactly `length` bytes. -/
theorem blake3_node_bytes_size (n : Blake3.Node) (length : Nat) :
    (n.bytes length).size = length := by
  unfold Blake3.Node.bytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [ByteArray.size_extract]
  have hge : length ≤
      (forIn (m := Id) Lean.Loop.mk (ByteArray.emptyWithCapacity (length + 64), (0 : UInt64))
        fun _ (__s : ByteArray × UInt64) =>
          if __s.1.size < length then
            .yield (forIn (m := Id) (n.output __s.2) __s.1 fun (w : UInt32) (acc : ByteArray) =>
              .yield ((((acc.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8),
              __s.2 + 1)
          else
            .done (__s.1, __s.2)).1.size := by
    apply loop_induction
      (inv := fun (_ : ByteArray × UInt64) => True)
      (measure := fun s => length - s.1.size)
      (post := fun s => length ≤ s.1.size)
    · intro ⟨out, k⟩ _
      dsimp only
      by_cases hlt : out.size < length
      · rw [ite_eq_left hlt]
        refine ⟨trivial, ?_⟩
        dsimp only
        rw [array_forIn_yield_eq_foldl]
        have hstep := foldl_size_add (n.output k).toList out
          (fun acc w => (((acc.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8)
          4 (fun acc _ => by simp [ByteArray.size_push])
        have hlen : (n.output k).toList.length = 16 := by
          rw [Array.length_toList]; exact (blake3_node_sizes n k).2
        rw [hstep, hlen]
        omega
      · rw [ite_eq_right hlt]
        dsimp only
        omega
    · trivial
  omega

/-- Exact BLAKE3 digest length: `Blake3.hash` ALWAYS outputs 32 bytes. -/
theorem blake3_hash_size (b : ByteArray) : (Blake3.hash b).size = 32 :=
  blake3_node_bytes_size (Blake3.rootNode b) 32

/-- Exact BLAKE3 extendable-output (XOF) length: `Blake3.xof b length` ALWAYS outputs `length` bytes. -/
theorem blake3_xof_size (b : ByteArray) (length : Nat) : (Blake3.xof b length).size = length := by
  have hq : Fast.quick = false := rfl
  unfold Blake3.xof Blake3.Node.bytesBy
  simp only [hq, Bool.not_false, Bool.true_or, ↓reduceIte, Id.run, Pure.pure]
  exact blake3_node_bytes_size (Blake3.rootNode b) length

/-- `Blake3.xof b 32` equals `Blake3.hash b` identically. -/
theorem blake3_xof_32_eq_hash (b : ByteArray) : Blake3.xof b 32 = Blake3.hash b := by
  have hq : Fast.quick = false := rfl
  unfold Blake3.xof Blake3.hash Blake3.Node.bytesBy
  simp [hq]

-- ============================================================================
-- 5. Crypto.Keccak (Keccak-256 & FIPS 202 SHA3-256)
-- ============================================================================

theorem keccak_table_sizes :
    Keccak.roundConstants.size = 24 ∧ Keccak.rotations.size = 24 ∧ Keccak.places.size = 24 :=
  ⟨rfl, rfl, rfl⟩

/-- Keccak-f[1600] parameter tables: 24 non-trivial rotations in `1..63`,
and `places` is a bijection on lanes `1..24` (fixing lane 0). -/
theorem keccak_tables_invariants :
    (∀ i (hi : i < 24),
      0 < (Keccak.rotations[i]'(by rw [keccak_table_sizes.2.1]; exact hi)).toNat ∧
      (Keccak.rotations[i]'(by rw [keccak_table_sizes.2.1]; exact hi)).toNat < 64) ∧
    (∀ i (hi : i < 24),
      1 ≤ Keccak.places[i]'(by rw [keccak_table_sizes.2.2]; exact hi) ∧
      Keccak.places[i]'(by rw [keccak_table_sizes.2.2]; exact hi) < 25) ∧
    (∀ lane < 25, 1 ≤ lane → ∃ i, ∃ (hi : i < 24),
      Keccak.places[i]'(by rw [keccak_table_sizes.2.2]; exact hi) = lane) := by
  decide

/-- `Keccak.rotl` is invertible: rotating left by `n` then `64 - n` recovers `x`. -/
theorem keccak_rotl_inv (x n : UInt64) (h1 : 0 < n.toNat) (h2 : n.toNat < 64) :
    Keccak.rotl (Keccak.rotl x n) (64 - n) = x := by
  have hsub : (64 - n).toNat = 64 - n.toNat := by
    rw [UInt64.toNat_sub_of_le]; rfl; exact Nat.le_of_lt h2
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [u64_rotl_getLsbD _ (64 - n) (by omega) i hi]
  rw [u64_rotl_getLsbD x n h2 _ (Nat.mod_lt _ (by omega))]
  congr 1
  omega

/-- `Keccak.rotl` distributes over XOR. -/
theorem keccak_rotl_xor (x y n : UInt64) (hn : n.toNat < 64) :
    Keccak.rotl (x ^^^ y) n = Keccak.rotl x n ^^^ Keccak.rotl y n := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor,
      u64_rotl_getLsbD _ n hn i hi, u64_rotl_getLsbD x n hn i hi, u64_rotl_getLsbD y n hn i hi,
      UInt64.toBitVec_xor, BitVec.getLsbD_xor]

/-- `Keccak.permute` preserves the size of the 25-word state array. -/
theorem keccak_permute_size (state : Array UInt64) :
    (Keccak.permute state).size = state.size := by
  have h0 : Keccak.permute state =
      (forIn (m := Id) [:24] state fun round __s =>
        have a := __s;
        have c := Array.emptyWithCapacity 5;
        do
        let __s ←
          forIn [:5] c fun x __s =>
              have c := __s;
              have c := c.push (a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!);
              pure (ForInStep.yield c)
        have c : Array UInt64 := __s
        let __s ←
          forIn [:5] a fun x __s =>
              have a := __s;
              have d := c[(x + 4) % 5]! ^^^ Keccak.rotl c[(x + 1) % 5]! 1;
              do
              let __s ←
                forIn [:5] a fun y __s =>
                    have a := __s;
                    have a := a.set! (x + 5 * y) (a[x + 5 * y]! ^^^ d);
                    pure (ForInStep.yield a)
              have a : Array UInt64 := __s
              pure (ForInStep.yield a)
        have a : Array UInt64 := __s
        have carried : UInt64 := a[1]!
        let __s ←
          forIn [:24] (a, carried) fun i __s =>
              have a := __s.fst;
              have carried := __s.snd;
              have to := Keccak.places[i]!;
              have next := a[to]!;
              have a := a.set! to (Keccak.rotl carried Keccak.rotations[i]!);
              have carried := next;
              pure (ForInStep.yield (a, carried))
        have a : Array UInt64 := __s.fst
        let __s ←
          forIn [:5] a fun y __s =>
              have a := __s;
              have r0 := a[5 * y]!;
              have r1 := a[5 * y + 1]!;
              have r2 := a[5 * y + 2]!;
              have r3 := a[5 * y + 3]!;
              have r4 := a[5 * y + 4]!;
              have a := a.set! (5 * y) (r0 ^^^ ~~~r1 &&& r2);
              have a := a.set! (5 * y + 1) (r1 ^^^ ~~~r2 &&& r3);
              have a := a.set! (5 * y + 2) (r2 ^^^ ~~~r3 &&& r4);
              have a := a.set! (5 * y + 3) (r3 ^^^ ~~~r4 &&& r0);
              have a := a.set! (5 * y + 4) (r4 ^^^ ~~~r0 &&& r1);
              pure (ForInStep.yield a)
        have a : Array UInt64 := __s
        have a : Array UInt64 := a.set! 0 (a[0]! ^^^ Keccak.roundConstants[round]!)
        pure (ForInStep.yield a)).run := rfl
  rw [h0]
  apply range_forIn_inv (P := fun (a : Array UInt64) => a.size = state.size)
  · intro round a ha
    have hstep :
        (have a := a;
        have c := Array.emptyWithCapacity 5;
        do
        let __s ←
          forIn (m := Id) [:5] c fun x __s =>
              have c := __s;
              have c := c.push (a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!);
              pure (ForInStep.yield c)
        have c : Array UInt64 := __s
        let __s ←
          forIn (m := Id) [:5] a fun x __s =>
              have a := __s;
              have d := c[(x + 4) % 5]! ^^^ Keccak.rotl c[(x + 1) % 5]! 1;
              do
              let __s ←
                forIn (m := Id) [:5] a fun y __s =>
                    have a := __s;
                    have a := a.set! (x + 5 * y) (a[x + 5 * y]! ^^^ d);
                    pure (ForInStep.yield a)
              have a : Array UInt64 := __s
              pure (ForInStep.yield a)
        have a : Array UInt64 := __s
        have carried : UInt64 := a[1]!
        let __s ←
          forIn (m := Id) [:24] (a, carried) fun i __s =>
              have a := __s.fst;
              have carried := __s.snd;
              have to := Keccak.places[i]!;
              have next := a[to]!;
              have a := a.set! to (Keccak.rotl carried Keccak.rotations[i]!);
              have carried := next;
              pure (ForInStep.yield (a, carried))
        have a : Array UInt64 := __s.fst
        let __s ←
          forIn (m := Id) [:5] a fun y __s =>
              have a := __s;
              have r0 := a[5 * y]!;
              have r1 := a[5 * y + 1]!;
              have r2 := a[5 * y + 2]!;
              have r3 := a[5 * y + 3]!;
              have r4 := a[5 * y + 4]!;
              have a := a.set! (5 * y) (r0 ^^^ ~~~r1 &&& r2);
              have a := a.set! (5 * y + 1) (r1 ^^^ ~~~r2 &&& r3);
              have a := a.set! (5 * y + 2) (r2 ^^^ ~~~r3 &&& r4);
              have a := a.set! (5 * y + 3) (r3 ^^^ ~~~r4 &&& r0);
              have a := a.set! (5 * y + 4) (r4 ^^^ ~~~r0 &&& r1);
              pure (ForInStep.yield a)
        have a : Array UInt64 := __s
        have a : Array UInt64 := a.set! 0 (a[0]! ^^^ Keccak.roundConstants[round]!)
        pure (ForInStep.yield a)).run =
        .yield (
          let c := (forIn (m := Id) [:5] (Array.emptyWithCapacity 5) fun x __s =>
            pure (.yield (__s.push (a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!)))).run
          let a1 := (forIn (m := Id) [:5] a fun x __s =>
            let d := c[(x + 4) % 5]! ^^^ Keccak.rotl c[(x + 1) % 5]! 1
            pure (.yield (forIn (m := Id) [:5] __s fun y __s' =>
              pure (.yield (__s'.set! (x + 5 * y) (__s'[x + 5 * y]! ^^^ d)))).run)).run
          let a2 := (forIn (m := Id) [:24] (a1, a1[1]!) fun i __s =>
            pure (.yield (__s.1.set! Keccak.places[i]! (Keccak.rotl __s.2 Keccak.rotations[i]!), __s.1[Keccak.places[i]!]!))).run.1
          let a3 := (forIn (m := Id) [:5] a2 fun y __s =>
            let r0 := __s[5 * y]!; let r1 := __s[5 * y + 1]!; let r2 := __s[5 * y + 2]!;
            let r3 := __s[5 * y + 3]!; let r4 := __s[5 * y + 4]!
            pure (.yield (((((__s.set! (5 * y) (r0 ^^^ ~~~r1 &&& r2))
              |>.set! (5 * y + 1) (r1 ^^^ ~~~r2 &&& r3))
              |>.set! (5 * y + 2) (r2 ^^^ ~~~r3 &&& r4))
              |>.set! (5 * y + 3) (r3 ^^^ ~~~r4 &&& r0))
              |>.set! (5 * y + 4) (r4 ^^^ ~~~r0 &&& r1)))).run
          a3.set! 0 (a3[0]! ^^^ Keccak.roundConstants[round]!)) := rfl
    rw [hstep]
    dsimp only
    rw [Array.size_set!]
    apply range_forIn_inv (P := fun (x : Array UInt64) => x.size = state.size)
    · intro y x hx
      dsimp only [Id.run, Pure.pure]
      simp only [Array.size_set!, hx]
    · apply range_forIn_inv (P := fun (p : Array UInt64 × UInt64) => p.1.size = state.size)
      · intro i p hp
        dsimp only [Id.run, Pure.pure]
        simp only [Array.size_set!, hp]
      · dsimp only
        apply range_forIn_inv (P := fun (x : Array UInt64) => x.size = state.size)
        · intro x a' ha'
          dsimp only [Id.run, Pure.pure]
          apply range_forIn_inv (P := fun (z : Array UInt64) => z.size = state.size)
          · intro y z hz
            dsimp only [Id.run, Pure.pure]
            simp only [Array.size_set!, hz]
          · exact ha'
        · exact ha
  · rfl

/-- Keccak's nonlinear χ row step `χ(r₀..r₄)` has an exact closed-form inverse,
proving bijectivity of χ on `(UInt64)⁵` (essential for Keccak-f[1600] invertibility). -/
theorem keccak_chi_row_invertible (r0 r1 r2 r3 r4 : UInt64) :
    let b0 := r0 ^^^ (~~~r1 &&& r2)
    let b1 := r1 ^^^ (~~~r2 &&& r3)
    let b2 := r2 ^^^ (~~~r3 &&& r4)
    let b3 := r3 ^^^ (~~~r4 &&& r0)
    let b4 := r4 ^^^ (~~~r0 &&& r1)
    (b0 ^^^ (~~~b1 &&& (b2 ^^^ (~~~b3 &&& b4))),
     b1 ^^^ (~~~b2 &&& (b3 ^^^ (~~~b4 &&& b0))),
     b2 ^^^ (~~~b3 &&& (b4 ^^^ (~~~b0 &&& b1))),
     b3 ^^^ (~~~b4 &&& (b0 ^^^ (~~~b1 &&& b2))),
     b4 ^^^ (~~~b0 &&& (b1 ^^^ (~~~b2 &&& b3)))) = (r0, r1, r2, r3, r4) := by
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
  · apply UInt64.eq_of_toBitVec_eq; ext i hi
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
               BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
    cases r0.toBitVec[i] <;> cases r1.toBitVec[i] <;>
    cases r2.toBitVec[i] <;> cases r3.toBitVec[i] <;>
    cases r4.toBitVec[i] <;> rfl

private theorem push_le64_words_size (state : Array UInt64) :
    (forIn (m := Id) [0:4] (ByteArray.emptyWithCapacity 32) fun i out =>
      .yield (forIn (m := Id) [0:8] out fun j acc =>
        .yield (acc.push (state[i]! >>> (8 * j).toUInt64).toUInt8))).size = 32 := by
  rw [range_forIn_yield]
  have h := foldl_size_add (List.range' 0 ([0:4] : Std.Legacy.Range).size 1)
    (ByteArray.emptyWithCapacity 32)
    (fun out i => forIn (m := Id) [0:8] out fun j acc =>
      .yield (acc.push (state[i]! >>> (8 * j).toUInt64).toUInt8))
    8 (fun acc i => by
      rw [range_forIn_yield]
      have hinner := foldl_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1) acc
        (fun a j => a.push (state[i]! >>> (8 * j).toUInt64).toUInt8) 1
        (fun _ _ => ByteArray.size_push)
      simpa [Std.Legacy.Range.size] using hinner)
  simpa [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size] using h

/-- Exact digest length of `Keccak.hashWith`: ALWAYS 32 bytes for any domain-separation byte. -/
theorem keccak_hashWith_size (data : ByteArray) (padByte : UInt8) :
    (Keccak.hashWith data padByte).size = 32 := by
  unfold Keccak.hashWith
  dsimp only [Id.run, Bind.bind, Pure.pure]
  exact push_le64_words_size _

/-- Exact Keccak-256 digest length: 32 bytes. -/
theorem keccak_hash_size (data : ByteArray) : (Keccak.hash data).size = 32 :=
  keccak_hashWith_size data 0x01

/-- Exact FIPS 202 SHA3-256 digest length: 32 bytes. -/
theorem keccak_sha3_256_size (data : ByteArray) : (Keccak.sha3_256 data).size = 32 :=
  keccak_hashWith_size data 0x06

/-- Keccak-256 sponge padding terminates at a positive multiple of the 136-byte rate. -/
theorem keccak_sponge_pad_aligned (data : ByteArray) (padByte : UInt8) :
    let padded := forIn (m := Id) Lean.Loop.mk (data.push padByte) fun _ p =>
      if (p.size % 136 != 0) = true then .yield (p.push 0) else .done p
    padded.size % 136 = 0 ∧ data.size + 1 ≤ padded.size := by
  dsimp only
  let p0 := data.push padByte
  let target := ((p0.size + 135) / 136) * 136
  have hp0_size : p0.size = data.size + 1 := ByteArray.size_push
  change (forIn (m := Id) Lean.Loop.mk p0 fun _ p =>
    if (p.size % 136 != 0) = true then .yield (p.push 0) else .done p).size % 136 = 0 ∧
    data.size + 1 ≤ (forIn (m := Id) Lean.Loop.mk p0 fun _ p =>
    if (p.size % 136 != 0) = true then .yield (p.push 0) else .done p).size
  apply loop_induction
    (inv := fun (p : ByteArray) => data.size + 1 ≤ p.size ∧ p.size ≤ target ∧ (p.size < target → p.size % 136 ≠ 0))
    (measure := fun (p : ByteArray) => target - p.size)
    (post := fun (p : ByteArray) => p.size % 136 = 0 ∧ data.size + 1 ≤ p.size)
  · intro p ⟨hge, hle, hne⟩
    by_cases hcond : p.size % 136 ≠ 0
    · have htrue : (p.size % 136 != 0) = true := by simp [hcond]
      rw [ite_eq_left htrue]
      have hlt : p.size < target := by
        have ht : target % 136 = 0 := by simp [target]
        omega
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [ByteArray.size_push]; omega
      · rw [ByteArray.size_push]; omega
      · intro hlt'
        rw [ByteArray.size_push] at hlt' ⊢
        have ht : target % 136 = 0 := by simp [target]
        omega
      · rw [ByteArray.size_push]; omega
    · have hfalse : ¬ ((p.size % 136 != 0) = true) := by simp [hcond]
      rw [ite_eq_right hfalse]
      exact ⟨by omega, hge⟩
  · refine ⟨by omega, by simp only [target, hp0_size]; omega, ?_⟩
    intro hlt
    simp only [target, hp0_size] at hlt ⊢
    omega

-- ============================================================================
-- 6. Crypto.Hmac (RFC 2104 HMAC-SHA256 & RFC 5869 / RFC 8446 HKDF-SHA256)
-- ============================================================================

/-- `Hmac.keyBlock` ALWAYS outputs a full 64-byte SHA-256 block. -/
theorem hmac_keyBlock_size (key : ByteArray) (pad : UInt8) :
    (Hmac.keyBlock key pad).size = 64 := by
  unfold Hmac.keyBlock
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have h := foldl_size_add (List.range' 0 ([0:64] : Std.Legacy.Range).size 1)
    (ByteArray.emptyWithCapacity 128)
    (fun out i => out.push ((if i < (if key.size > 64 then Sha256.hash key else key).size
      then (if key.size > 64 then Sha256.hash key else key)[i]! else 0) ^^^ pad))
    1 (fun _ _ => ByteArray.size_push)
  simpa [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size] using h

/-- Exact byte-by-byte specification of `Hmac.keyBlock`. -/
theorem hmac_keyBlock_getElem (key : ByteArray) (pad : UInt8) (i : Nat) (hi : i < 64) :
    (Hmac.keyBlock key pad)[i]'(by rw [hmac_keyBlock_size]; exact hi) =
      let k := if key.size > 64 then Sha256.hash key else key
      (if i < k.size then k[i]! else 0) ^^^ pad := by
  let k := if key.size > 64 then Sha256.hash key else key
  let f : Nat → UInt8 := fun j => (if j < k.size then k[j]! else 0) ^^^ pad
  have heq : Hmac.keyBlock key pad =
      (List.range' 0 64 1).foldl (fun out j => out.push (f j)) (ByteArray.emptyWithCapacity 128) := by
    unfold Hmac.keyBlock
    dsimp only [Id.run, Bind.bind, Pure.pure]
    exact range_forIn_yield [0:64] (ByteArray.emptyWithCapacity 128) (fun j out => out.push (f j))
  have hfold_sz : ((List.range' 0 64 1).foldl (fun out j => out.push (f j)) (ByteArray.emptyWithCapacity 128)).size = 64 := by
    rw [← heq]; exact hmac_keyBlock_size key pad
  have hi' : i < ((List.range' 0 64 1).foldl (fun out j => out.push (f j)) (ByteArray.emptyWithCapacity 128)).size := by
    rw [hfold_sz]; exact hi
  have hres := foldl_push_index (f := f) 64 0 (ByteArray.emptyWithCapacity 128) i hi'
  simp only [byteArray_emptyWithCapacity_size, Nat.not_lt_zero, Nat.sub_zero, Nat.zero_add,
             ↓reduceDIte] at hres
  have hget : (Hmac.keyBlock key pad)[i]! =
      ((List.range' 0 64 1).foldl (fun out j => out.push (f j)) (ByteArray.emptyWithCapacity 128))[i]! :=
    congrArg (fun b => b[i]!) heq
  rw [← byteArray_getElem!_eq_getElem _ i (by rw [hmac_keyBlock_size]; exact hi),
      hget, byteArray_getElem!_eq_getElem _ i hi', hres]

private theorem u8_xor_cancel_same (x a b : UInt8) : (x ^^^ a) ^^^ (x ^^^ b) = a ^^^ b := by
  apply UInt8.eq_of_toBitVec_eq; ext i hi
  simp only [UInt8.toBitVec_xor, BitVec.getElem_xor]
  cases x.toBitVec[i] <;> cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> rfl

/-- Every byte of the HMAC inner pad (`0x36`) and outer pad (`0x5c`) differs by `0x6a = 0x36 ⊕ 0x5c`. -/
theorem hmac_ipad_opad_xor (key : ByteArray) (i : Nat) (hi : i < 64) :
    ((Hmac.keyBlock key 0x36)[i]'(by rw [hmac_keyBlock_size]; exact hi)) ^^^
    ((Hmac.keyBlock key 0x5c)[i]'(by rw [hmac_keyBlock_size]; exact hi)) = 0x6a := by
  rw [hmac_keyBlock_getElem key 0x36 i hi, hmac_keyBlock_getElem key 0x5c i hi]
  dsimp only
  rw [u8_xor_cancel_same]
  decide

/-- For EVERY key, HMAC's inner key block and outer key block are strictly distinct (`0x36 ≠ 0x5c`). -/
theorem hmac_keyBlock_ipad_ne_opad (key : ByteArray) :
    Hmac.keyBlock key 0x36 ≠ Hmac.keyBlock key 0x5c := by
  intro h
  have hb := hmac_ipad_opad_xor key 0 (by decide)
  have h0 : (Hmac.keyBlock key 0x36)[0]'(by rw [hmac_keyBlock_size]; decide) =
      (Hmac.keyBlock key 0x5c)[0]'(by rw [hmac_keyBlock_size]; decide) := by
    simp [h]
  rw [h0] at hb
  have hz : ∀ x : UInt8, x ^^^ x = 0 := by
    intro x
    apply UInt8.eq_of_toBitVec_eq; ext b hb
    simp
  rw [hz] at hb
  exact absurd hb (by decide)

/-- RFC 2104 §2 long-key equivalence: keys longer than 64 bytes produce the exact same
`keyBlock` and `Hmac.sha256` tag as their 32-byte SHA-256 hash. -/
theorem hmac_keyBlock_long_key (key : ByteArray) (pad : UInt8) (hgt : key.size > 64) :
    Hmac.keyBlock key pad = Hmac.keyBlock (Sha256.hash key) pad := by
  apply byteArray_ext_getElem (by rw [hmac_keyBlock_size, hmac_keyBlock_size])
  intro i hi
  rw [hmac_keyBlock_size] at hi
  rw [hmac_keyBlock_getElem key pad i hi, hmac_keyBlock_getElem (Sha256.hash key) pad i hi]
  have hhash_sz : (Sha256.hash key).size = 32 := sha256_hash_size key
  have hnotgt : ¬ ((Sha256.hash key).size > 64) := by omega
  simp [hgt, hnotgt]

/-- RFC 2104 §2 long-key equivalence for full `Hmac.sha256`. -/
theorem hmac_sha256_long_key (key msg : ByteArray) (hgt : key.size > 64) :
    Hmac.sha256 key msg = Hmac.sha256 (Sha256.hash key) msg := by
  unfold Hmac.sha256
  rw [hmac_keyBlock_long_key key 0x36 hgt, hmac_keyBlock_long_key key 0x5c hgt]

/-- RFC 2104 §2 zero-padding equivalence: appending zero bytes to a key (staying ≤ 64 bytes)
leaves `Hmac.keyBlock` and `Hmac.sha256` completely unchanged. -/
theorem hmac_keyBlock_zero_pad (key : ByteArray) (n : Nat) (pad : UInt8)
    (hle : key.size + n ≤ 64) :
    Hmac.keyBlock (Fast.pushZeros key n) pad = Hmac.keyBlock key pad := by
  apply byteArray_ext_getElem (by rw [hmac_keyBlock_size, hmac_keyBlock_size])
  intro i hi
  rw [hmac_keyBlock_size] at hi
  rw [hmac_keyBlock_getElem (Fast.pushZeros key n) pad i hi, hmac_keyBlock_getElem key pad i hi]
  have hsz : (Fast.pushZeros key n).size = key.size + n := fast_pushZeros_size key n
  have h1 : ¬ ((Fast.pushZeros key n).size > 64) := by omega
  have h2 : ¬ (key.size > 64) := by omega
  simp only [h1, h2, ↓reduceIte]
  by_cases hik : i < key.size
  · have hip : i < (Fast.pushZeros key n).size := by omega
    simp only [hip, hik, ↓reduceIte]
    rw [byteArray_getElem!_eq_getElem _ _ hip, byteArray_getElem!_eq_getElem _ _ hik,
        fast_pushZeros_getElem key n i hip, dite_eq_left hik]
  · simp only [hik, ↓reduceIte]
    by_cases hip : i < (Fast.pushZeros key n).size
    · simp only [hip, ↓reduceIte]
      rw [byteArray_getElem!_eq_getElem _ _ hip, fast_pushZeros_getElem key n i hip, dite_eq_right hik]
    · simp only [hip, ↓reduceIte]

/-- RFC 2104 §2 zero-padding equivalence for full `Hmac.sha256`. -/
theorem hmac_sha256_zero_pad (key msg : ByteArray) (n : Nat) (hle : key.size + n ≤ 64) :
    Hmac.sha256 (Fast.pushZeros key n) msg = Hmac.sha256 key msg := by
  unfold Hmac.sha256
  rw [hmac_keyBlock_zero_pad key n 0x36 hle, hmac_keyBlock_zero_pad key n 0x5c hle]

/-- Exact HMAC-SHA256 tag length: ALWAYS 32 bytes. -/
theorem hmac_sha256_size (key msg : ByteArray) : (Hmac.sha256 key msg).size = 32 :=
  sha256_hash_size _

/-- Exact HKDF-Extract PRK length: ALWAYS 32 bytes. -/
theorem hkdf_extract_size (salt ikm : ByteArray) : (Hkdf.extract salt ikm).size = 32 :=
  hmac_sha256_size salt ikm

/-- RFC 5869 §2.2 salt-defaulting law: `Hkdf.extract` with empty salt equals `Hkdf.extract`
with 32 zero bytes (`HashLen` zeros). -/
theorem hkdf_extract_empty_eq_zeros32 (ikm : ByteArray) :
    Hkdf.extract ByteArray.empty ikm = Hkdf.extract (Fast.zeroed 32 32) ikm := by
  unfold Hkdf.extract Fast.zeroed
  have h0 : ByteArray.emptyWithCapacity 32 = ByteArray.empty := by
    apply Proofs.byteArray_ext; rfl
  have h32 : ¬ (32 > 32) := by omega
  rw [ite_eq_right h32, h0]
  exact (hmac_sha256_zero_pad ByteArray.empty ikm 32 (by simp)).symm

/-- Exact HKDF-Expand output length: for any requested `len ≤ 255 * 32` (RFC 5869 §2.3 maximum),
`Hkdf.expand prk info len` ALWAYS produces exactly `len` bytes. -/
theorem hkdf_expand_size (prk info : ByteArray) (len : Nat) (hlen : len ≤ 255 * 32) :
    (Hkdf.expand prk info len).size = len := by
  unfold Hkdf.expand
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [ByteArray.size_extract]
  have hge :
      len ≤
        (forIn (m := Id) Lean.Loop.mk (ByteArray.emptyWithCapacity (len + 32), ByteArray.empty, 1)
          fun _ __s =>
            if (decide (__s.1.size < len) && decide (__s.2.2 < 256)) = true then
              .yield (__s.1 ++ Hmac.sha256 prk ((__s.2.1 ++ info).push __s.2.2.toUInt8),
                Hmac.sha256 prk ((__s.2.1 ++ info).push __s.2.2.toUInt8), __s.2.2 + 1)
            else
              .done (__s.1, __s.2.1, __s.2.2)).1.size := by
    apply loop_induction
      (inv := fun (s : ByteArray × ByteArray × Nat) =>
        s.1.size = (s.2.2 - 1) * 32 ∧ 1 ≤ s.2.2 ∧ s.2.2 ≤ 256)
      (measure := fun s => 256 - s.2.2)
      (post := fun s => len ≤ s.1.size)
    · intro ⟨out, t, i⟩ ⟨hsz, hi1, hi2⟩
      dsimp only at hsz hi1 hi2 ⊢
      by_cases hcond : out.size < len ∧ i < 256
      · have htrue : (decide (out.size < len) && decide (i < 256)) = true := by
          simp [hcond.1, hcond.2]
        rw [ite_eq_left htrue]
        dsimp only
        refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
        rw [ByteArray.size_append, hmac_sha256_size]
        omega
      · have hfalse : ¬ ((decide (out.size < len) && decide (i < 256)) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact hcond
        rw [ite_eq_right hfalse]
        dsimp only
        by_cases hlt : out.size < len
        · have hi256 : i = 256 := by omega
          omega
        · omega
    · dsimp only
      refine ⟨?_, by omega, by omega⟩
      simp [byteArray_emptyWithCapacity_size]
  omega

/-- Exact serialized size of TLS 1.3 `HkdfLabel` (RFC 8446 §7.1):
`2 (length) + 1 (label len) + 6 ("tls13 ") + lbl.toUTF8.size + 1 (ctx len) + context.size`. -/
theorem hkdf_label_size (lbl : String) (context : ByteArray) (len : Nat) :
    (Hkdf.label lbl context len).size = 10 + lbl.toUTF8.size + context.size := by
  unfold Hkdf.label
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hpre : "tls13 ".toUTF8.size = 6 := by decide
  simp only [ByteArray.size_append, ByteArray.size_push, byteArray_emptyWithCapacity_size, hpre]
  omega

/-- Exact size of TLS 1.3 `Hkdf.deriveSecret`: ALWAYS 32 bytes. -/
theorem hkdf_deriveSecret_size (secret : ByteArray) (lbl : String) (transcriptHash : ByteArray) :
    (Hkdf.deriveSecret secret lbl transcriptHash).size = 32 := by
  unfold Hkdf.deriveSecret Hkdf.expandLabel
  exact hkdf_expand_size secret _ 32 (by omega)

/-- Injectivity (non-ambiguity) of TLS 1.3 `HkdfLabel` encoding (RFC 8446 §7.1):
distinct `(lbl, context, len)` tuples within TLS 1.3 bounds ALWAYS produce distinct `HkdfLabel` bytes,
preventing cross-label key confusion. -/
theorem hkdf_label_injective {l1 l2 : String} {c1 c2 : ByteArray} {len1 len2 : Nat}
    (hlen1 : len1 < 65536) (hlen2 : len2 < 65536)
    (hl1 : 6 + l1.toUTF8.size < 256) (hl2 : 6 + l2.toUTF8.size < 256)
    (heq : Hkdf.label l1 c1 len1 = Hkdf.label l2 c2 len2) :
    l1.toUTF8 = l2.toUTF8 ∧ c1 = c2 ∧ len1 = len2 := by
  have hpre : "tls13 ".toUTF8.size = 6 := by decide
  have hexp : ∀ (l : String) (c : ByteArray) (n : Nat),
      (Hkdf.label l c n).data.toList =
        [(n >>> 8).toUInt8, n.toUInt8, (6 + l.toUTF8.size).toUInt8] ++
        "tls13 ".toUTF8.data.toList ++ l.toUTF8.data.toList ++ [c.size.toUInt8] ++ c.data.toList := by
    intro l c n
    unfold Hkdf.label
    dsimp only [Id.run, Bind.bind, Pure.pure]
    have hfull : ("tls13 ".toUTF8 ++ l.toUTF8).size = 6 + l.toUTF8.size := by
      rw [ByteArray.size_append, hpre]
    rw [hfull]
    simp only [ByteArray.data_append, ByteArray.push, Array.toList_append, Array.toList_push,
               List.append_assoc]
    rfl
  have hlist :
      [(len1 >>> 8).toUInt8, len1.toUInt8, (6 + l1.toUTF8.size).toUInt8] ++
        "tls13 ".toUTF8.data.toList ++ l1.toUTF8.data.toList ++ [c1.size.toUInt8] ++ c1.data.toList =
      [(len2 >>> 8).toUInt8, len2.toUInt8, (6 + l2.toUTF8.size).toUInt8] ++
        "tls13 ".toUTF8.data.toList ++ l2.toUTF8.data.toList ++ [c2.size.toUInt8] ++ c2.data.toList := by
    have hd := congrArg (fun b => b.data.toList) heq
    rw [hexp, hexp] at hd
    exact hd
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hlist
  obtain ⟨hb0, hb1, hb2, hrest⟩ := hlist
  have hlen_eq : len1 = len2 := by
    have hhi : (len1 >>> 8) % 256 = (len2 >>> 8) % 256 := by
      have := congrArg UInt8.toNat hb0
      exact this
    have hlo : len1 % 256 = len2 % 256 := by
      have := congrArg UInt8.toNat hb1
      exact this
    have hsh1 : len1 >>> 8 = len1 / 256 := by simp [Nat.shiftRight_eq_div_pow]
    have hsh2 : len2 >>> 8 = len2 / 256 := by simp [Nat.shiftRight_eq_div_pow]
    rw [hsh1, hsh2] at hhi
    omega
  have hlsize_eq : l1.toUTF8.data.toList.length = l2.toUTF8.data.toList.length := by
    have h2 : (6 + l1.toUTF8.size) % 256 = (6 + l2.toUTF8.size) % 256 := by
      have := congrArg UInt8.toNat hb2
      exact this
    have : l1.toUTF8.size = l2.toUTF8.size := by omega
    rw [Array.length_toList, Array.length_toList]
    exact this
  have hrest' : l1.toUTF8.data.toList ++ ([c1.size.toUInt8] ++ c1.data.toList) =
      l2.toUTF8.data.toList ++ ([c2.size.toUInt8] ++ c2.data.toList) := by
    simp only [List.append_assoc, List.append_cancel_left_eq] at hrest
    simpa [List.append_assoc] using hrest
  have ⟨hl_list, hc_tail⟩ := List.append_inj hrest' hlsize_eq
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc_tail
  obtain ⟨_, hc_list⟩ := hc_tail
  refine ⟨?_, ?_, hlen_eq⟩
  · exact Proofs.byteArray_ext (Array.ext' hl_list)
  · exact Proofs.byteArray_ext (Array.ext' hc_list)

end Proofs.CryptoSym.Hashes
