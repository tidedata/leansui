import Proofs.Prelude
import Crypto.ChaCha
import Crypto.Poly1305
import Crypto.ChaChaPoly
import Crypto.AesGcm

/-!
# Formal Verification of Stream Ciphers, MACs, and AEAD Constructions

Kernel-checked Lean 4 proofs (no `sorry`, no custom `axiom`, no `native_decide`) covering:
- `Crypto.ChaCha` (ChaCha20 rotation/quarter-round invertibility, block sizing, ChaChaRng invariants)
- `Crypto.Poly1305` (RFC 8439 key clamping equivalence, overflow freedom, prime `2^130 - 5` canonical reduction, 16-byte tag sizing)
- `Crypto.ChaChaPoly` (RFC 8439 stream cipher involution, `ctEq` soundness/completeness, full AEAD seal/open round-trip, tamper & bit-flip rejection)
- `Crypto.AesGcm` (FIPS 197 / NIST SP 800-38D GF(2^8) `xtime` linearity & injectivity, AES S-box/round-key/block serialization round-trips, GF(2^128) Shoup GHASH linearity, AES-CTR involution, full AEAD seal/open round-trip, tamper & bit-flip rejection)
-/

namespace Proofs.CryptoSym.Aead

-- ============================================================================
-- Shared Pure Kernel Helpers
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

private theorem range_forIn_if_yield {β : Type} (r : Std.Legacy.Range) (init : β)
    (p : Nat → β → Prop) [∀ i b, Decidable (p i b)] (f g : Nat → β → β) :
    forIn (m := Id) r init (fun i b => if p i b then .yield (f i b) else .yield (g i b)) =
      (List.range' r.start r.size r.step).foldl (fun b i => if p i b then f i b else g i b) init := by
  have h : (fun i b => if p i b then ForInStep.yield (f i b) else ForInStep.yield (g i b)) =
           (fun i b => ForInStep.yield (if p i b then f i b else g i b)) := by
    funext i b; split <;> rfl
  rw [h]; exact range_forIn_yield r init (fun i b => if p i b then f i b else g i b)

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

private theorem byteArray_getElem_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b)[i]'(by rw [ByteArray.size_append]; omega) = a[i] := by
  have hdata : (a ++ b).data = a.data ++ b.data := ByteArray.data_append
  have hasz : a.data.size = a.size := rfl
  have hi' : i < (a.data ++ b.data).size := by rw [Array.size_append, hasz]; omega
  change (a ++ b).data[i]'(by rw [hdata]; exact hi') = a.data[i]
  simp only [hdata, Array.getElem_append_left hi]

private theorem byteArray_getElem_append_right (a b : ByteArray) (i : Nat) (hi : i < b.size) :
    (a ++ b)[a.size + i]'(by rw [ByteArray.size_append]; omega) = b[i] := by
  have hdata : (a ++ b).data = a.data ++ b.data := ByteArray.data_append
  have hasz : a.data.size = a.size := rfl
  have hbsz : b.data.size = b.size := rfl
  have hi' : a.size + i < (a.data ++ b.data).size := by rw [Array.size_append, hasz, hbsz]; omega
  change (a ++ b).data[a.size + i]'(by rw [hdata]; exact hi') = b.data[i]
  have hge : a.data.size ≤ a.size + i := by rw [hasz]; omega
  simp only [hdata, Array.getElem_append_right hge]
  congr 1; rw [hasz]; omega

private theorem byteArray_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  refine byteArray_ext_getElem (by rw [ByteArray.size_extract, ByteArray.size_append]; omega) ?_
  intro i hi
  have hia : i < a.size := by rw [ByteArray.size_extract, ByteArray.size_append] at hi; omega
  rw [ByteArray.getElem_extract hi]
  simpa [Nat.zero_add] using byteArray_getElem_append_left a b i hia

private theorem byteArray_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  refine byteArray_ext_getElem (by rw [ByteArray.size_extract, ByteArray.size_append]; omega) ?_
  intro i hi
  have hib : i < b.size := by rw [ByteArray.size_extract, ByteArray.size_append] at hi; omega
  rw [ByteArray.getElem_extract hi]
  exact byteArray_getElem_append_right a b i hib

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

private theorem u8_xor_cancel_right (x k : UInt8) : (x ^^^ k) ^^^ k = x := by
  apply UInt8.eq_of_toBitVec_eq; ext i hi
  simp only [UInt8.toBitVec_xor, BitVec.getElem_xor]
  cases x.toBitVec[i] <;> cases k.toBitVec[i] <;> rfl

private theorem u8_xor_eq_zero_iff (a b : UInt8) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply UInt8.eq_of_toBitVec_eq; ext i hi
    have hb := congrArg (fun v => v.toBitVec[i]) h
    clear h
    simp only [UInt8.toBitVec_xor, BitVec.getElem_xor] at hb
    have hz : (0 : UInt8).toBitVec[i] = false := by simp
    rw [hz] at hb
    cases ha : a.toBitVec[i] <;> cases hb' : b.toBitVec[i] <;> simp_all
  · intro h; subst h
    apply UInt8.eq_of_toBitVec_eq; ext i hi
    simp

private theorem u8_or_eq_zero_iff (a b : UInt8) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor <;> (
      apply UInt8.eq_of_toBitVec_eq; ext i hi
      have hb := congrArg (fun v => v.toBitVec[i]) h
      clear h
      simp only [UInt8.toBitVec_or, BitVec.getElem_or] at hb
      have hz : (0 : UInt8).toBitVec[i] = false := by simp
      rw [hz] at hb ⊢
      cases ha : a.toBitVec[i] <;> cases hb' : b.toBitVec[i] <;> simp_all)
  · rintro ⟨rfl, rfl⟩; decide

private theorem u32_xor_cancel_right (x k : UInt32) : (x ^^^ k) ^^^ k = x := by
  apply UInt32.eq_of_toBitVec_eq; ext i hi
  simp only [UInt32.toBitVec_xor, BitVec.getElem_xor]
  cases x.toBitVec[i] <;> cases k.toBitVec[i] <;> rfl

private theorem u32_add_sub_cancel (a b : UInt32) : (a + b) - b = a := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt32.toBitVec_sub, UInt32.toBitVec_add]
  exact BitVec.add_sub_cancel a.toBitVec b.toBitVec

private theorem u32_sub_add_cancel (a b : UInt32) : (a - b) + b = a := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt32.toBitVec_add, UInt32.toBitVec_sub]
  exact BitVec.sub_add_cancel a.toBitVec b.toBitVec

private theorem u32_rotl_getLsbD (x n : UInt32) (hn : n.toNat < 32) (i : Nat) (hi : i < 32) :
    (ChaCha.rotl x n).toBitVec.getLsbD i = x.toBitVec.getLsbD ((i + 32 - n.toNat) % 32) := by
  unfold ChaCha.rotl
  have h1 : (n.toBitVec % (32 : BitVec 32)).toNat = n.toNat := by
    rw [BitVec.toNat_umod]; change n.toNat % 32 = n.toNat; exact Nat.mod_eq_of_lt hn
  have hsub : (32 - n).toNat = 32 - n.toNat := by
    rw [UInt32.toNat_sub_of_le]; rfl; exact Nat.le_of_lt hn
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
    by_cases hlt : i < n.toNat
    · have hmod2 : (i + 32 - n.toNat) % 32 = 32 - n.toNat + i := by omega
      simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, hmod2]
    · have hge : 32 ≤ 32 - n.toNat + i := by omega
      have hmod2 : (i + 32 - n.toNat) % 32 = i - n.toNat := by omega
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and,
                 BitVec.getLsbD_of_ge x.toBitVec _ hge, Bool.or_false, hmod2]

-- ============================================================================
-- 7. Crypto.ChaCha (ChaCha20 Block Function & ChaChaRng)
-- ============================================================================

/-- `ChaCha.rotl` by 0 is the identity. -/
theorem chacha_rotl_zero (x : UInt32) : ChaCha.rotl x 0 = x := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u32_rotl_getLsbD x 0 (by decide) i hi]
  simp [Nat.mod_eq_of_lt hi]

/-- `ChaCha.rotl` is invertible: rotating left by `n` then `32 - n` recovers `x`. -/
theorem chacha_rotl_inv (x n : UInt32) (h1 : 0 < n.toNat) (h2 : n.toNat < 32) :
    ChaCha.rotl (ChaCha.rotl x n) (32 - n) = x := by
  have hsub : (32 - n).toNat = 32 - n.toNat := by
    rw [UInt32.toNat_sub_of_le]; rfl; exact Nat.le_of_lt h2
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [u32_rotl_getLsbD _ (32 - n) (by omega) i hi]
  rw [u32_rotl_getLsbD x n h2 _ (Nat.mod_lt _ (by omega))]
  congr 1; omega

/-- `ChaCha.rotl` distributes over XOR. -/
theorem chacha_rotl_xor (x y n : UInt32) (hn : n.toNat < 32) :
    ChaCha.rotl (x ^^^ y) n = ChaCha.rotl x n ^^^ ChaCha.rotl y n := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor,
      u32_rotl_getLsbD _ n hn i hi, u32_rotl_getLsbD x n hn i hi, u32_rotl_getLsbD y n hn i hi,
      UInt32.toBitVec_xor, BitVec.getLsbD_xor]

/-- One RFC 8439 ChaCha20 quarter-round (matching `ChaCha.blockWith`). -/
def chachaQuarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b
  let d := ChaCha.rotl (d ^^^ a) 16
  let c := c + d
  let b := ChaCha.rotl (b ^^^ c) 12
  let a := a + b
  let d := ChaCha.rotl (d ^^^ a) 8
  let c := c + d
  let b := ChaCha.rotl (b ^^^ c) 7
  (a, b, c, d)

/-- Exact inverse of the RFC 8439 ChaCha20 quarter-round. -/
def chachaQuarterRoundInv (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let b := ChaCha.rotl b 25 ^^^ c
  let c := c - d
  let d := ChaCha.rotl d 24 ^^^ a
  let a := a - b
  let b := ChaCha.rotl b 20 ^^^ c
  let c := c - d
  let d := ChaCha.rotl d 16 ^^^ a
  let a := a - b
  (a, b, c, d)

/-- Bijectivity of the ChaCha20 quarter-round: left and right inverse laws on `(UInt32)⁴`. -/
theorem chacha_quarterRound_invertible (a b c d : UInt32) :
    (let (a', b', c', d') := chachaQuarterRound a b c d
     chachaQuarterRoundInv a' b' c' d' = (a, b, c, d)) ∧
    (let (a', b', c', d') := chachaQuarterRoundInv a b c d
     chachaQuarterRound a' b' c' d' = (a, b, c, d)) := by
  have hr7 : ∀ x, ChaCha.rotl (ChaCha.rotl x 7) 25 = x :=
    fun x => chacha_rotl_inv x 7 (by decide) (by decide)
  have hr8 : ∀ x, ChaCha.rotl (ChaCha.rotl x 8) 24 = x :=
    fun x => chacha_rotl_inv x 8 (by decide) (by decide)
  have hr12 : ∀ x, ChaCha.rotl (ChaCha.rotl x 12) 20 = x :=
    fun x => chacha_rotl_inv x 12 (by decide) (by decide)
  have hr16 : ∀ x, ChaCha.rotl (ChaCha.rotl x 16) 16 = x :=
    fun x => chacha_rotl_inv x 16 (by decide) (by decide)
  have hr25 : ∀ x, ChaCha.rotl (ChaCha.rotl x 25) 7 = x :=
    fun x => chacha_rotl_inv x 25 (by decide) (by decide)
  have hr24 : ∀ x, ChaCha.rotl (ChaCha.rotl x 24) 8 = x :=
    fun x => chacha_rotl_inv x 24 (by decide) (by decide)
  have hr20 : ∀ x, ChaCha.rotl (ChaCha.rotl x 20) 12 = x :=
    fun x => chacha_rotl_inv x 20 (by decide) (by decide)
  constructor
  · dsimp only [chachaQuarterRound, chachaQuarterRoundInv]
    simp only [hr7, hr8, hr12, hr16, u32_xor_cancel_right, u32_add_sub_cancel]
  · dsimp only [chachaQuarterRound, chachaQuarterRoundInv]
    simp only [u32_sub_add_cancel, u32_xor_cancel_right, hr25, hr24, hr20, hr16]

/-- `ChaCha.blockWith` always produces a 16-word (64-byte) keystream block. -/
theorem chacha_blockWith_size (key : Array UInt32) (n0 n1 n2 n3 : UInt32) :
    (ChaCha.blockWith key n0 n1 n2 n3).size = 16 := by
  unfold ChaCha.blockWith
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rfl

/-- `ChaCha.block` always produces 16 words. -/
theorem chacha_block_size (key : Array UInt32) (counter : UInt64) :
    (ChaCha.block key counter).size = 16 :=
  chacha_blockWith_size key _ _ 0 0

/-- `ChaCha.Rng.seeded` establishes all RNG structural invariants (`key.size = 8`, `words.size = 16`,
`counter = 1`, `index = 0`). -/
theorem chacha_rng_seeded_invariants (seed : ByteArray) :
    let r := ChaCha.Rng.seeded seed
    r.key.size = 8 ∧ r.words.size = 16 ∧ r.counter = 1 ∧ r.index = 0 := by
  unfold ChaCha.Rng.seeded
  dsimp only [Id.run, Bind.bind, Pure.pure]
  refine ⟨?_, chacha_block_size _ 0, rfl, rfl⟩
  rw [range_forIn_yield]
  have h := foldl_array_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1)
    (Array.emptyWithCapacity 8)
    (fun key i => key.push (seed[4 * i]!.toUInt32 ||| (seed[4 * i + 1]!.toUInt32 <<< 8) |||
      (seed[4 * i + 2]!.toUInt32 <<< 16) ||| (seed[4 * i + 3]!.toUInt32 <<< 24)))
    1 (fun _ _ => Array.size_push _)
  rw [h]; simp [Std.Legacy.Range.size]

/-- `ChaCha.Rng.next32` preserves `key`, preserves `words.size = 16`, keeps `index ≤ 16`,
and increments `counter` iff the current block is exhausted (`index ≥ 16`). -/
theorem chacha_rng_next32_invariants (r : ChaCha.Rng) (hw : r.words.size = 16) :
    let (_, r') := r.next32
    r'.key = r.key ∧ r'.words.size = 16 ∧ r'.index ≤ 16 ∧
    (if r.index < 16 then r'.counter = r.counter ∧ r'.index = r.index + 1
     else r'.counter = r.counter + 1 ∧ r'.index = 1) := by
  unfold ChaCha.Rng.next32
  by_cases hlt : r.index < 16
  · rw [ite_eq_left hlt]; dsimp only
    rw [ite_eq_left hlt]
    exact ⟨rfl, hw, by omega, rfl, rfl⟩
  · rw [ite_eq_right hlt]; dsimp only
    rw [ite_eq_right hlt]
    exact ⟨rfl, chacha_block_size _ _, by omega, rfl, rfl⟩

/-- `ChaCha.Rng.next64` packs two consecutive `next32` words losslessly into low/high 32-bit halves. -/
theorem chacha_rng_next64_words (r : ChaCha.Rng) :
    let (low, r1) := r.next32
    let (high, r2) := r1.next32
    let (w, r') := r.next64
    r' = r2 ∧ w.toUInt32 = low ∧ (w >>> 32).toUInt32 = high := by
  unfold ChaCha.Rng.next64
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h32 : ((32 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 32 := by decide
    have hlt64 : i < 64 := by omega
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
               UInt32.toBitVec_toUInt64, BitVec.shiftLeft_eq', h32,
               BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               hi, hlt64, decide_true, Bool.true_and,
               Bool.not_true, Bool.false_and, Bool.or_false]
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h32 : ((32 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 32 := by decide
    have hge32 : ¬ (32 + i < 32) := by omega
    have hlt64 : 32 + i < 64 := by omega
    have hlt64i : i < 64 := by omega
    have hsub : 32 + i - 32 = i := by omega
    have hge_low : 32 ≤ 32 + i := by omega
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
               UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
               BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', h32,
               BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
               BitVec.getLsbD_shiftLeft,
               hi, hge32, hlt64, hlt64i, hsub,
               BitVec.getLsbD_of_ge _ _ hge_low,
               decide_true, decide_false,
               Bool.true_and, Bool.not_false, Bool.false_or]

-- ============================================================================
-- 8. Crypto.Poly1305 (RFC 8439 §2.5)
-- ============================================================================

/-- `Poly1305.le32` always yields a 32-bit unsigned value (`< 2^32`). -/
theorem poly1305_le32_lt (b : ByteArray) (o : Nat) : (Poly1305.le32 b o).toNat < 2 ^ 32 := by
  unfold Poly1305.le32
  have hlt : ∀ (x : UInt64), (∀ i, 32 ≤ i → x.toBitVec.getLsbD i = false) → x.toNat < 2 ^ 32 := by
    intro x hx
    have hmod : x.toNat % 2 ^ 32 = x.toNat := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < 32
      · simp [hi]
      · simp only [hi, decide_false, Bool.false_and]
        have := hx i (by omega)
        simpa [BitVec.getLsbD] using this.symm
    rw [← hmod]
    exact Nat.mod_lt _ (by decide)
  apply hlt
  intro i hi
  have h8 : ((8 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 8 := by decide
  have h16 : ((16 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 16 := by decide
  have h24 : ((24 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 24 := by decide
  have hu8 : ∀ (u : UInt8) (k : Nat), 8 ≤ k → u.toUInt64.toBitVec.getLsbD k = false := by
    intro u k hk
    rw [BitVec.getLsbD]
    have htn : u.toUInt64.toBitVec.toNat = u.toNat := by simp
    rw [htn]
    have hpow : 256 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk; omega
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.toNat_lt hpow)
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq',
             h8, h16, h24, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             hu8 _ i (by omega), hu8 _ (i - 8) (by omega),
             hu8 _ (i - 16) (by omega), hu8 _ (i - 24) (by omega),
             Bool.and_false, Bool.or_false]

/-- Exact Poly1305 authentication tag length: `Poly1305.mac` ALWAYS outputs 16 bytes. -/
theorem poly1305_mac_size (key msg : ByteArray) : (Poly1305.mac key msg).size = 16 := by
  unfold Poly1305.mac
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [array_forIn_yield_eq_foldl]
  rw [foldl_size_add _ _ _ 4 (fun _ _ => by simp [ByteArray.size_push])]
  simp [byteArray_emptyWithCapacity_size]

/-- Poly1305 5×26-bit key clamping (exact expressions from `Poly1305.mac` lines 28–32):
limb upper bounds, RFC 8439 §2.5 zeroed mask bits, and UInt64 overflow freedom of all 25 limb products. -/
theorem poly1305_clamping_invariants (t0 t1 t2 t3 : UInt64) :
    let r0 := t0 &&& 0x3ffffff
    let r1 := ((t0 >>> 26) ||| (t1 <<< 6)) &&& 0x3ffff03
    let r2 := ((t1 >>> 20) ||| (t2 <<< 12)) &&& 0x3ffc0ff
    let r3 := ((t2 >>> 14) ||| (t3 <<< 18)) &&& 0x3f03fff
    let r4 := (t3 >>> 8) &&& 0x00fffff
    r0.toNat < 2 ^ 26 ∧ r1.toNat < 2 ^ 26 ∧ r2.toNat < 2 ^ 26 ∧
    r3.toNat < 2 ^ 26 ∧ r4.toNat < 2 ^ 20 ∧
    (r1 &&& 0xFC) = 0 ∧ (r2 &&& 0x3F00) = 0 ∧ (r3 &&& 0xFC000) = 0 ∧
    (∀ h0 h1 h2 h3 h4 : Nat,
      h0 < 2 ^ 27 → h1 < 2 ^ 27 → h2 < 2 ^ 27 → h3 < 2 ^ 27 → h4 < 2 ^ 27 →
      h0 * r0.toNat + h1 * (r4.toNat * 5) + h2 * (r3.toNat * 5) +
        h3 * (r2.toNat * 5) + h4 * (r1.toNat * 5) < 2 ^ 64 ∧
      h0 * r1.toNat + h1 * r0.toNat + h2 * (r4.toNat * 5) +
        h3 * (r3.toNat * 5) + h4 * (r2.toNat * 5) < 2 ^ 64 ∧
      h0 * r2.toNat + h1 * r1.toNat + h2 * r0.toNat +
        h3 * (r4.toNat * 5) + h4 * (r3.toNat * 5) < 2 ^ 64 ∧
      h0 * r3.toNat + h1 * r2.toNat + h2 * r1.toNat +
        h3 * r0.toNat + h4 * (r4.toNat * 5) < 2 ^ 64 ∧
      h0 * r4.toNat + h1 * r3.toNat + h2 * r2.toNat +
        h3 * r1.toNat + h4 * r0.toNat < 2 ^ 64) := by
  have hmask_le : ∀ (x m : UInt64), (x &&& m).toNat ≤ m.toNat := by
    intro x m
    change (x.toNat &&& m.toNat) ≤ m.toNat
    exact Nat.and_le_right
  have hr0 : (t0 &&& 0x3ffffff).toNat < 2 ^ 26 :=
    Nat.lt_of_le_of_lt (hmask_le _ _) (by decide)
  have hr1 : (((t0 >>> 26) ||| (t1 <<< 6)) &&& 0x3ffff03).toNat < 2 ^ 26 :=
    Nat.lt_of_le_of_lt (hmask_le _ _) (by decide)
  have hr2 : (((t1 >>> 20) ||| (t2 <<< 12)) &&& 0x3ffc0ff).toNat < 2 ^ 26 :=
    Nat.lt_of_le_of_lt (hmask_le _ _) (by decide)
  have hr3 : (((t2 >>> 14) ||| (t3 <<< 18)) &&& 0x3f03fff).toNat < 2 ^ 26 :=
    Nat.lt_of_le_of_lt (hmask_le _ _) (by decide)
  have hr4 : ((t3 >>> 8) &&& 0x00fffff).toNat < 2 ^ 20 :=
    Nat.lt_of_le_of_lt (hmask_le _ _) (by decide)
  have hbit0 : ∀ (x a b : UInt64), a &&& b = 0 → (x &&& a) &&& b = 0 := by
    intro x a b hab
    apply UInt64.eq_of_toBitVec_eq; ext i hi
    have hb := congrArg (fun v => v.toBitVec[i]) hab
    clear hab
    simp only [UInt64.toBitVec_and, BitVec.getElem_and] at hb ⊢
    have hz : (0 : UInt64).toBitVec[i] = false := by simp
    rw [hz] at hb ⊢
    cases hx : x.toBitVec[i] <;> cases ha : a.toBitVec[i] <;> cases hb' : b.toBitVec[i] <;> simp_all
  refine ⟨hr0, hr1, hr2, hr3, hr4,
          hbit0 _ 0x3ffff03 0xFC (by decide),
          hbit0 _ 0x3ffc0ff 0x3F00 (by decide),
          hbit0 _ 0x3f03fff 0xFC000 (by decide), ?_⟩
  intro h0 h1 h2 h3 h4 hh0 hh1 hh2 hh3 hh4
  -- Every term is bounded by 2^27 * 5 * 2^26 < 2^56, so sum of 5 terms < 5 * 2^56 < 2^64
  have hmul : ∀ a b : Nat, a < 2 ^ 27 → b < 2 ^ 26 → a * b < 2 ^ 53 := by
    intro a b ha hb
    have := Nat.mul_lt_mul_of_lt_of_lt ha hb
    simpa using this
  have hm00 := hmul h0 _ hh0 hr0
  have hm01 := hmul h0 _ hh0 hr1
  have hm02 := hmul h0 _ hh0 hr2
  have hm03 := hmul h0 _ hh0 hr3
  have hm04 := hmul h0 _ hh0 (Nat.lt_trans hr4 (by decide))
  have hm10 := hmul h1 _ hh1 hr0
  have hm11 := hmul h1 _ hh1 hr1
  have hm12 := hmul h1 _ hh1 hr2
  have hm13 := hmul h1 _ hh1 hr3
  have hm14 := hmul h1 _ hh1 (Nat.lt_trans hr4 (by decide))
  have hm20 := hmul h2 _ hh2 hr0
  have hm21 := hmul h2 _ hh2 hr1
  have hm22 := hmul h2 _ hh2 hr2
  have hm23 := hmul h2 _ hh2 hr3
  have hm24 := hmul h2 _ hh2 (Nat.lt_trans hr4 (by decide))
  have hm30 := hmul h3 _ hh3 hr0
  have hm31 := hmul h3 _ hh3 hr1
  have hm32 := hmul h3 _ hh3 hr2
  have hm33 := hmul h3 _ hh3 hr3
  have hm34 := hmul h3 _ hh3 (Nat.lt_trans hr4 (by decide))
  have hm40 := hmul h4 _ hh4 hr0
  have hm41 := hmul h4 _ hh4 hr1
  have hm42 := hmul h4 _ hh4 hr2
  have hm43 := hmul h4 _ hh4 hr3
  have hm44 := hmul h4 _ hh4 (Nat.lt_trans hr4 (by decide))
  have hmul5 : ∀ a b : Nat, a * b < 2 ^ 53 → a * (b * 5) < 5 * 2 ^ 53 := by
    intro a b h; rw [← Nat.mul_assoc, Nat.mul_comm (a * b) 5]; omega
  have h14 := hmul5 _ _ hm14; have h23 := hmul5 _ _ hm23
  have h32 := hmul5 _ _ hm32; have h41 := hmul5 _ _ hm41
  have h24 := hmul5 _ _ hm24; have h33 := hmul5 _ _ hm33
  have h42 := hmul5 _ _ hm42; have h34 := hmul5 _ _ hm34
  have h43 := hmul5 _ _ hm43; have h44 := hmul5 _ _ hm44
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Exact prime `p = 2^130 - 5` canonical reduction correctness of `Poly1305.mac` lines 93–104:
for any carried 5×26-bit limbs `h0..h4 < 2^26`, the branchless constant-time conditional subtraction
`g = h + 5 - 2^130`, `useG := 0 - (g4 >>> 26)` produces canonical 26-bit limbs representing
EXACTLY `H mod (2^130 - 5)` strictly in `[0, 2^130 - 5)`. -/
theorem poly1305_final_reduce_canonical (h0 h1 h2 h3 h4 : UInt64)
    (hh0 : h0.toNat < 2 ^ 26) (hh1 : h1.toNat < 2 ^ 26)
    (hh2 : h2.toNat < 2 ^ 26) (hh3 : h3.toNat < 2 ^ 26)
    (hh4 : h4.toNat < 2 ^ 26) :
    let m26 : UInt64 := 0x3ffffff
    let g0 := h0 + 5
    let g1 := h1 + (g0 >>> 26)
    let g2 := h2 + (g1 >>> 26)
    let g3 := h3 + (g2 >>> 26)
    let g4 := h4 + (g3 >>> 26)
    let useG := (0 : UInt64) - (g4 >>> 26)
    let keep := ~~~useG
    let r0 := (h0 &&& keep) ||| ((g0 &&& m26) &&& useG)
    let r1 := (h1 &&& keep) ||| ((g1 &&& m26) &&& useG)
    let r2 := (h2 &&& keep) ||| ((g2 &&& m26) &&& useG)
    let r3 := (h3 &&& keep) ||| ((g3 &&& m26) &&& useG)
    let r4 := (h4 &&& keep) ||| ((g4 &&& m26) &&& useG)
    let H := h0.toNat + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 52 + h3.toNat * 2 ^ 78 + h4.toNat * 2 ^ 104
    let R := r0.toNat + r1.toNat * 2 ^ 26 + r2.toNat * 2 ^ 52 + r3.toNat * 2 ^ 78 + r4.toNat * 2 ^ 104
    R = H % (2 ^ 130 - 5) ∧ R < 2 ^ 130 - 5 := by
  dsimp only
  have hsh26 : ∀ (x : UInt64), (x >>> 26).toNat = x.toNat / 2 ^ 26 := by
    intro x
    rw [UInt64.toNat_shiftRight]
    have h26 : (26 : UInt64).toNat % 64 = 26 := by decide
    rw [h26, Nat.shiftRight_eq_div_pow]
  have hand26 : ∀ (x : UInt64), (x &&& 0x3ffffff).toNat = x.toNat % 2 ^ 26 := by
    intro x
    change x.toNat &&& (2 ^ 26 - 1) = x.toNat % 2 ^ 26
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 26
  have hadd_nat : ∀ (a b : UInt64), a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat := by
    intro a b hab
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt hab
  let g0 := h0 + 5
  let g1 := h1 + (g0 >>> 26)
  let g2 := h2 + (g1 >>> 26)
  let g3 := h3 + (g2 >>> 26)
  let g4 := h4 + (g3 >>> 26)
  have hg0 : g0.toNat = h0.toNat + 5 := hadd_nat h0 5 (by change h0.toNat + 5 < 2 ^ 64; omega)
  have hc0 : (g0 >>> 26).toNat = (h0.toNat + 5) / 2 ^ 26 := by rw [hsh26, hg0]
  have hg1 : g1.toNat = h1.toNat + (g0 >>> 26).toNat := hadd_nat _ _ (by omega)
  have hc1 : (g1 >>> 26).toNat = g1.toNat / 2 ^ 26 := hsh26 g1
  have hg2 : g2.toNat = h2.toNat + (g1 >>> 26).toNat := hadd_nat _ _ (by omega)
  have hc2 : (g2 >>> 26).toNat = g2.toNat / 2 ^ 26 := hsh26 g2
  have hg3 : g3.toNat = h3.toNat + (g2 >>> 26).toNat := hadd_nat _ _ (by omega)
  have hc3 : (g3 >>> 26).toNat = g3.toNat / 2 ^ 26 := hsh26 g3
  have hg4 : g4.toNat = h4.toNat + (g3 >>> 26).toNat := hadd_nat _ _ (by omega)
  have hc4 : (g4 >>> 26).toNat = g4.toNat / 2 ^ 26 := hsh26 g4
  -- Fundamental carry-chain identity:
  -- H + 5 = (g0 % 2^26) + (g1 % 2^26)*2^26 + ... + (g4 % 2^26)*2^104 + (g4 / 2^26)*2^130
  have hcarry :
      (h0.toNat + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 52 + h3.toNat * 2 ^ 78 + h4.toNat * 2 ^ 104) + 5 =
      g0.toNat % 2 ^ 26 + g1.toNat % 2 ^ 26 * 2 ^ 26 + g2.toNat % 2 ^ 26 * 2 ^ 52 +
        g3.toNat % 2 ^ 26 * 2 ^ 78 + g4.toNat % 2 ^ 26 * 2 ^ 104 + (g4 >>> 26).toNat * 2 ^ 130 := by
    have hd0 := Nat.div_add_mod g0.toNat (2 ^ 26)
    have hd1 := Nat.div_add_mod g1.toNat (2 ^ 26)
    have hd2 := Nat.div_add_mod g2.toNat (2 ^ 26)
    have hd3 := Nat.div_add_mod g3.toNat (2 ^ 26)
    have hd4 := Nat.div_add_mod g4.toNat (2 ^ 26)
    omega
  -- g4 >>> 26 is either 0 (when H < 2^130 - 5) or 1 (when H ≥ 2^130 - 5)
  have hall1 : ∀ i (hi : i < 64), (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec[i] = true := by
    intro i hi
    change (BitVec.allOnes 64)[i] = true
    exact BitVec.getElem_allOnes i hi
  have hsel_select0 : ∀ (a b : UInt64), (a &&& ~~~((0 : UInt64) - 0)) ||| (b &&& ((0 : UInt64) - 0)) = a := by
    intro a b
    have h00 : (0 : UInt64) - 0 = 0 := by decide
    have hnot0 : ~~~(0 : UInt64) = 0xFFFFFFFFFFFFFFFF := by decide
    rw [h00, hnot0]
    apply UInt64.eq_of_toBitVec_eq; ext i hi
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getElem_or, BitVec.getElem_and]
    have h0 : (0 : UInt64).toBitVec[i] = false := by simp
    rw [hall1 i hi, h0]; simp
  have hsel_select1 : ∀ (a b : UInt64), (a &&& ~~~((0 : UInt64) - 1)) ||| (b &&& ((0 : UInt64) - 1)) = b := by
    intro a b
    have h01 : (0 : UInt64) - 1 = 0xFFFFFFFFFFFFFFFF := by decide
    have hnot1 : ~~~(0xFFFFFFFFFFFFFFFF : UInt64) = 0 := by decide
    rw [h01, hnot1]
    apply UInt64.eq_of_toBitVec_eq; ext i hi
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getElem_or, BitVec.getElem_and]
    have h0 : (0 : UInt64).toBitVec[i] = false := by simp
    rw [hall1 i hi, h0]; simp
  have hc4_bound : (g4 >>> 26).toNat ≤ 1 := by omega
  by_cases hzero : (g4 >>> 26).toNat = 0
  · have hgu : (h4 + (h3 + (h2 + (h1 + (h0 + 5) >>> 26) >>> 26) >>> 26) >>> 26) >>> 26 = 0 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simpa [g0, g1, g2, g3, g4] using hzero
    simp only [hgu, hsel_select0]
    have hlt : h0.toNat + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 52 + h3.toNat * 2 ^ 78 + h4.toNat * 2 ^ 104 < 2 ^ 130 - 5 := by
      have hm0 := Nat.mod_lt g0.toNat (by decide : 0 < 2 ^ 26)
      have hm1 := Nat.mod_lt g1.toNat (by decide : 0 < 2 ^ 26)
      have hm2 := Nat.mod_lt g2.toNat (by decide : 0 < 2 ^ 26)
      have hm3 := Nat.mod_lt g3.toNat (by decide : 0 < 2 ^ 26)
      have hm4 := Nat.mod_lt g4.toNat (by decide : 0 < 2 ^ 26)
      omega
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩
  · have hone_nat : (g4 >>> 26).toNat = 1 := by omega
    have hgu : (h4 + (h3 + (h2 + (h1 + (h0 + 5) >>> 26) >>> 26) >>> 26) >>> 26) >>> 26 = 1 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simpa [g0, g1, g2, g3, g4] using hone_nat
    simp only [hgu, hsel_select1, hand26]
    have hge : 2 ^ 130 - 5 ≤ h0.toNat + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 52 + h3.toNat * 2 ^ 78 + h4.toNat * 2 ^ 104 := by
      omega
    have hlt2 : h0.toNat + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 52 + h3.toNat * 2 ^ 78 + h4.toNat * 2 ^ 104 < 2 ^ 130 := by
      omega
    have hsub_eq : g0.toNat % 2 ^ 26 + g1.toNat % 2 ^ 26 * 2 ^ 26 + g2.toNat % 2 ^ 26 * 2 ^ 52 +
        g3.toNat % 2 ^ 26 * 2 ^ 78 + g4.toNat % 2 ^ 26 * 2 ^ 104 =
        (h0.toNat + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 52 + h3.toNat * 2 ^ 78 + h4.toNat * 2 ^ 104) - (2 ^ 130 - 5) := by
      omega
    rw [hsub_eq]
    have hlt_p : (h0.toNat + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 52 + h3.toNat * 2 ^ 78 + h4.toNat * 2 ^ 104) - (2 ^ 130 - 5) < 2 ^ 130 - 5 := by
      omega
    refine ⟨?_, hlt_p⟩
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt_p]

-- ============================================================================
-- 9. Crypto.ChaChaPoly (RFC 8439 ChaCha20-Poly1305 AEAD)
-- ============================================================================

/-- `ChaChaPoly.keyWords` always unpacks 8 32-bit key words. -/
theorem chachapoly_keyWords_size (key : ByteArray) : (ChaChaPoly.keyWords key).size = 8 := by
  unfold ChaChaPoly.keyWords
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have h := foldl_array_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1)
    (Array.emptyWithCapacity 8) (fun k i => k.push (ChaChaPoly.le32 key (4 * i)))
    1 (fun _ _ => Array.size_push _)
  rw [h]; simp [Std.Legacy.Range.size]

/-- `ChaChaPoly.blockBytes` always serializes a 64-byte ChaCha20 keystream block. -/
theorem chachapoly_blockBytes_size (key : Array UInt32) (counter : UInt32) (nonce : ByteArray) :
    (ChaChaPoly.blockBytes key counter nonce).size = 64 := by
  unfold ChaChaPoly.blockBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [array_forIn_yield_eq_foldl]
  have h := foldl_size_add
    (ChaCha.blockWith key counter (ChaChaPoly.le32 nonce 0) (ChaChaPoly.le32 nonce 4) (ChaChaPoly.le32 nonce 8)).toList
    (ByteArray.emptyWithCapacity 64)
    (fun out x => (((out.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8)
    4 (fun _ _ => by simp [ByteArray.size_push])
  have hlen : (ChaCha.blockWith key counter (ChaChaPoly.le32 nonce 0) (ChaChaPoly.le32 nonce 4) (ChaChaPoly.le32 nonce 8)).toList.length = 16 := by
    rw [Array.length_toList]; exact chacha_blockWith_size _ _ _ _ _
  rw [h, hlen, byteArray_emptyWithCapacity_size]

/-- `ChaChaPoly.pad16` terminates at the exact next multiple of 16 bytes. -/
theorem chachapoly_pad16_size (b : ByteArray) :
    (ChaChaPoly.pad16 b).size % 16 = 0 ∧ b.size ≤ (ChaChaPoly.pad16 b).size ∧
    (ChaChaPoly.pad16 b).size < b.size + 16 := by
  unfold ChaChaPoly.pad16
  dsimp only [Id.run, Bind.bind, Pure.pure]
  let target := ((b.size + 15) / 16) * 16
  apply loop_induction
    (inv := fun (out : ByteArray) =>
      b.size ≤ out.size ∧ out.size ≤ target ∧ (out.size < target → out.size % 16 ≠ 0))
    (measure := fun (out : ByteArray) => target - out.size)
    (post := fun (out : ByteArray) => out.size % 16 = 0 ∧ b.size ≤ out.size ∧ out.size < b.size + 16)
  · intro out ⟨hge, hle, hne⟩
    by_cases hcond : out.size % 16 ≠ 0
    · have htrue : (out.size % 16 != 0) = true := by simp [hcond]
      rw [ite_eq_left htrue]
      have hlt : out.size < target := by
        have ht : target % 16 = 0 := by simp [target]
        omega
      have hp : (out.push 0).size = out.size + 1 := ByteArray.size_push
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      intro hlt'
      rw [hp] at hlt' ⊢
      have ht : target % 16 = 0 := by simp [target]
      omega
    · have hfalse : ¬ ((out.size % 16 != 0) = true) := by simp [hcond]
      rw [ite_eq_right hfalse]
      have ht : target < b.size + 16 := by simp only [target]; omega
      exact ⟨by omega, hge, by omega⟩
  · refine ⟨Nat.le_refl _, by simp only [target]; omega, ?_⟩
    intro hlt
    simp only [target] at hlt
    omega

/-- `ChaChaPoly.push64le` appends exactly 8 bytes. -/
theorem chachapoly_push64le_size (b : ByteArray) (v : Nat) :
    (ChaChaPoly.push64le b v).size = b.size + 8 := by
  unfold ChaChaPoly.push64le
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have h := foldl_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1) b
    (fun out i => out.push (v >>> (8 * i)).toUInt8) 1 (fun _ _ => ByteArray.size_push)
  simpa [Std.Legacy.Range.size] using h

/-- `ChaChaPoly.tag` ALWAYS produces a 16-byte Poly1305 authentication tag. -/
theorem chachapoly_tag_size (key : Array UInt32) (nonce aad ct : ByteArray) :
    (ChaChaPoly.tag key nonce aad ct).size = 16 :=
  poly1305_mac_size _ _

/-- `ChaChaPoly.xorStream` preserves exact plaintext/ciphertext length. -/
theorem chachapoly_xorStream_size (key : Array UInt32) (counter : UInt32) (nonce data : ByteArray) :
    (ChaChaPoly.xorStream key counter nonce data).size = data.size := by
  have hq : Fast.quick = false := rfl
  unfold ChaChaPoly.xorStream ChaChaPoly.xorStreamWith
  simp only [hq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Id.run, Bind.bind, Pure.pure]
  apply loop_induction
    (inv := fun (s : ByteArray × UInt32 × Nat) => s.1.size = s.2.2 ∧ s.2.2 ≤ data.size)
    (measure := fun (s : ByteArray × UInt32 × Nat) => data.size - s.2.2)
    (post := fun (s : ByteArray × UInt32 × Nat) => s.1.size = data.size)
  · intro ⟨out, ctr, off⟩ ⟨hsz, hle⟩
    dsimp only at hsz hle ⊢
    by_cases hlt : off < data.size
    · rw [ite_eq_left hlt]
      dsimp only
      let take := if data.size - off < 64 then data.size - off else 64
      have htake_pos : 0 < take := by simp only [take]; split <;> omega
      have htake_le : off + take ≤ data.size := by simp only [take]; split <;> omega
      rw [range_forIn_yield]
      rw [foldl_size_add _ out _ 1 (fun _ _ => ByteArray.size_push)]
      have hlen : (List.range' 0 ([0:take] : Std.Legacy.Range).size 1).length = take := by
        simp [Std.Legacy.Range.size]
      rw [hlen]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rw [ite_eq_right hlt]
      dsimp only; omega
  · exact ⟨by simp [byteArray_emptyWithCapacity_size], Nat.zero_le _⟩

/-- Complete functional specification of `ChaChaPoly.xorStream`:
preserves exact byte length and XORs byte `i` with keystream byte `(i % 64)` of block `ctr + i / 64`. -/
theorem chachapoly_xorStream_spec (key : Array UInt32) (counter : UInt32) (nonce data : ByteArray) :
    (ChaChaPoly.xorStream key counter nonce data).size = data.size ∧
    ∀ i (hi : i < data.size),
      (ChaChaPoly.xorStream key counter nonce data)[i]'(by rw [chachapoly_xorStream_size]; exact hi) =
      data[i] ^^^ (ChaChaPoly.blockBytes key (counter + (i / 64).toUInt32) nonce)[i % 64]! := by
  have hq : Fast.quick = false := rfl
  have hloop :
      let res := forIn (m := Id) Lean.Loop.mk (ByteArray.emptyWithCapacity data.size, counter, 0)
        fun _ (__s : ByteArray × UInt32 × Nat) =>
          if __s.2.2 < data.size then
            let take := if data.size - __s.2.2 < 64 then data.size - __s.2.2 else 64
            let ks := ChaChaPoly.blockBytes key __s.2.1 nonce
            let out' := forIn (m := Id) [0:take] __s.1 fun i acc =>
              .yield (acc.push (data[__s.2.2 + i]! ^^^ ks[i]!))
            .yield (out', __s.2.1 + 1, __s.2.2 + take)
          else
            .done (__s.1, __s.2.1, __s.2.2)
      res.1.size = data.size ∧
      ∀ i (hi : i < data.size),
        res.1[i]! = data[i] ^^^ (ChaChaPoly.blockBytes key (counter + (i / 64).toUInt32) nonce)[i % 64]! := by
    apply loop_induction
      (inv := fun (s : ByteArray × UInt32 × Nat) =>
        s.1.size = s.2.2 ∧ s.2.2 ≤ data.size ∧
        (s.2.2 < data.size → s.2.2 % 64 = 0) ∧
        (s.2.2 < data.size → s.2.1 = counter + (s.2.2 / 64).toUInt32) ∧
        ∀ i, i < s.2.2 →
          s.1[i]! = data[i]! ^^^
            (ChaChaPoly.blockBytes key (counter + (i / 64).toUInt32) nonce)[i % 64]!)
      (measure := fun (s : ByteArray × UInt32 × Nat) => data.size - s.2.2)
      (post := fun (s : ByteArray × UInt32 × Nat) =>
        s.1.size = data.size ∧
        ∀ i (hi : i < data.size),
          s.1[i]! = data[i] ^^^
            (ChaChaPoly.blockBytes key (counter + (i / 64).toUInt32) nonce)[i % 64]!)
    · intro ⟨out, ctr, off⟩ ⟨hsz, hle, hmod, hctr, hprev⟩
      dsimp only at hsz hle hmod hctr hprev ⊢
      by_cases hlt : off < data.size
      · rw [ite_eq_left hlt]
        dsimp only
        have hoff_mod : off % 64 = 0 := hmod hlt
        have hoff_ctr : ctr = counter + (off / 64).toUInt32 := hctr hlt
        let take := if data.size - off < 64 then data.size - off else 64
        let ks := ChaChaPoly.blockBytes key ctr nonce
        have htake_pos : 0 < take := by simp only [take]; split <;> omega
        have htake_le : off + take ≤ data.size := by simp only [take]; split <;> omega
        have htake_le64 : take ≤ 64 := by simp only [take]; split <;> omega
        have hrange_sz : ([0:take] : Std.Legacy.Range).size = take := by
          simp [Std.Legacy.Range.size]
        have hfold_eq :
            forIn (m := Id) [0:take] out (fun i acc => .yield (acc.push (data[off + i]! ^^^ ks[i]!))) =
            (List.range' 0 take 1).foldl (fun acc i => acc.push (data[off + i]! ^^^ ks[i]!)) out := by
          rw [range_forIn_yield, hrange_sz]
        have hsz' : ((List.range' 0 take 1).foldl (fun acc i => acc.push (data[off + i]! ^^^ ks[i]!)) out).size =
            off + take := by
          have hf := foldl_size_add (List.range' 0 take 1) out
            (fun acc i => acc.push (data[off + i]! ^^^ ks[i]!)) 1 (fun _ _ => ByteArray.size_push)
          simp only [List.length_range', Nat.mul_one] at hf
          omega
        refine ⟨⟨?_, by omega, ?_, ?_, ?_⟩, by omega⟩
        · rw [hfold_eq, hsz']
        · intro hlt2
          have htake64 : take = 64 := by
            by_cases hc : data.size - off < 64
            · rw [ite_eq_left hc] at hlt2; omega
            · dsimp only [take]; rw [ite_eq_right hc]
          omega
        · intro hlt2
          have htake64 : take = 64 := by
            by_cases hc : data.size - off < 64
            · rw [ite_eq_left hc] at hlt2; omega
            · dsimp only [take]; rw [ite_eq_right hc]
          have hdiv : (off + take) / 64 = off / 64 + 1 := by omega
          rw [hdiv, hoff_ctr]
          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          simp [Nat.add_assoc]
        · intro i hi
          rw [hfold_eq]
          have hi' : i < ((List.range' 0 take 1).foldl (fun acc j => acc.push (data[off + j]! ^^^ ks[j]!)) out).size := by
            rw [hsz']; exact hi
          rw [byteArray_getElem!_eq_getElem _ _ hi']
          rw [foldl_push_index (f := fun j => data[off + j]! ^^^ ks[j]!) take 0 out i hi']
          by_cases hio : i < out.size
          · rw [dite_eq_left hio, ← byteArray_getElem!_eq_getElem _ _ hio]
            exact hprev i (by omega)
          · rw [dite_eq_right hio]
            have hsub_lt : i - off < 64 := by omega
            have hdiv_eq : i / 64 = off / 64 := by omega
            have hmod_eq : i % 64 = i - off := by omega
            have hidx_eq : off + (0 + (i - out.size)) = i := by omega
            have hsub_eq : 0 + (i - out.size) = i % 64 := by omega
            rw [hidx_eq, hsub_eq]
            simp only [ks, hoff_ctr, hdiv_eq]
      · rw [ite_eq_right hlt]
        dsimp only
        have hoff_eq : off = data.size := by omega
        refine ⟨by omega, fun i hi => ?_⟩
        rw [← byteArray_getElem!_eq_getElem data i hi]
        exact hprev i (by omega)
    · refine ⟨by simp [byteArray_emptyWithCapacity_size], Nat.zero_le _, fun _ => rfl, ?_, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
      intro _
      simp
  have hmain : ChaChaPoly.xorStream key counter nonce data =
      (forIn (m := Id) Lean.Loop.mk (ByteArray.emptyWithCapacity data.size, counter, 0)
        fun _ (__s : ByteArray × UInt32 × Nat) =>
          if __s.2.2 < data.size then
            let take := if data.size - __s.2.2 < 64 then data.size - __s.2.2 else 64
            let ks := ChaChaPoly.blockBytes key __s.2.1 nonce
            let out' := forIn (m := Id) [0:take] __s.1 fun i acc =>
              .yield (acc.push (data[__s.2.2 + i]! ^^^ ks[i]!))
            .yield (out', __s.2.1 + 1, __s.2.2 + take)
          else
            .done (__s.1, __s.2.1, __s.2.2)).1 := by
    unfold ChaChaPoly.xorStream ChaChaPoly.xorStreamWith
    simp only [hq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Id.run, Bind.bind, Pure.pure]
  obtain ⟨hsz, hget⟩ := hloop
  refine ⟨by rw [hmain]; exact hsz, fun i hi => ?_⟩
  rw [← byteArray_getElem!_eq_getElem _ i (by rw [hmain, hsz]; exact hi), hmain]
  exact hget i hi

/-- Stream cipher involution: applying `ChaChaPoly.xorStream` twice with the same key, counter,
and nonce recovers the EXACT original plaintext for ALL inputs. -/
theorem chachapoly_xorStream_involution (key : Array UInt32) (counter : UInt32) (nonce data : ByteArray) :
    ChaChaPoly.xorStream key counter nonce (ChaChaPoly.xorStream key counter nonce data) = data := by
  have h1 := chachapoly_xorStream_spec key counter nonce data
  have h2 := chachapoly_xorStream_spec key counter nonce (ChaChaPoly.xorStream key counter nonce data)
  refine byteArray_ext_getElem (by rw [h2.1, h1.1]) ?_
  intro i hi
  have hi_data : i < data.size := by rw [h2.1, h1.1] at hi; exact hi
  have hi_ct : i < (ChaChaPoly.xorStream key counter nonce data).size := by rw [h1.1]; exact hi_data
  rw [h2.2 i hi_ct, h1.2 i hi_data, u8_xor_cancel_right]

/-- Constant-time equality soundness & completeness: `ChaChaPoly.ctEq a b = true ↔ a = b`. -/
theorem chachapoly_ctEq_iff (a b : ByteArray) : ChaChaPoly.ctEq a b = true ↔ a = b := by
  unfold ChaChaPoly.ctEq
  dsimp only [Id.run, Bind.bind, Pure.pure]
  by_cases hsz : a.size = b.size
  · have hne : ¬ ((a.size != b.size) = true) := by simp [hsz]
    rw [ite_eq_right hne]
    rw [range_forIn_yield]
    have hfold : ∀ (n : Nat) (hn : n ≤ a.size) (acc : UInt8),
        ((List.range' 0 n 1).foldl (fun c i => c ||| (a[i]! ^^^ b[i]!)) acc = 0) ↔
        (acc = 0 ∧ ∀ i (hi : i < n), a[i]'(by omega) = b[i]'(by omega)) := by
      intro n
      induction n with
      | zero =>
        intro _ acc
        simp
      | succ n ih =>
        intro hn acc
        have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
          simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
        rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil, u8_or_eq_zero_iff,
            ih (by omega) acc, u8_xor_eq_zero_iff,
            byteArray_getElem!_eq_getElem a n (by omega),
            byteArray_getElem!_eq_getElem b n (by omega)]
        constructor
        · rintro ⟨⟨hacc, hall⟩, hlast⟩
          refine ⟨hacc, fun i hi => ?_⟩
          by_cases hin : i < n
          · exact hall i hin
          · have : i = n := by omega
            subst this; exact hlast
        · rintro ⟨hacc, hall⟩
          exact ⟨⟨hacc, fun i hi => hall i (by omega)⟩, hall n (by omega)⟩
    have hr : ([0:a.size] : Std.Legacy.Range).size = a.size := by simp [Std.Legacy.Range.size]
    simp only [hr, beq_iff_eq]
    rw [hfold a.size (Nat.le_refl _) 0]
    constructor
    · rintro ⟨_, hall⟩
      exact byteArray_ext_getElem hsz hall
    · intro hab; subst hab
      exact ⟨rfl, fun _ _ => rfl⟩
  · have hne : (a.size != b.size) = true := by simp [hsz]
    rw [ite_eq_left hne]
    constructor
    · intro h; exact absurd h (by decide)
    · intro hab; subst hab; exact absurd rfl hsz

/-- Exact AEAD ciphertext+tag sizing: `ChaChaPoly.encrypt` outputs `pt.size + 16` bytes. -/
theorem chachapoly_encrypt_size (key nonce aad pt : ByteArray) :
    (ChaChaPoly.encrypt key nonce aad pt).size = pt.size + 16 := by
  unfold ChaChaPoly.encrypt
  rw [ByteArray.size_append, chachapoly_xorStream_size, chachapoly_tag_size]

/-- Full ChaCha20-Poly1305 AEAD seal/open round-trip:
`decrypt key nonce aad (encrypt key nonce aad pt) = some pt` for ALL keys, nonces, AAD, and plaintexts. -/
theorem chachapoly_decrypt_encrypt (key nonce aad pt : ByteArray) :
    ChaChaPoly.decrypt key nonce aad (ChaChaPoly.encrypt key nonce aad pt) = some pt := by
  unfold ChaChaPoly.decrypt ChaChaPoly.encrypt
  let k := ChaChaPoly.keyWords key
  let ct := ChaChaPoly.xorStream k 1 nonce pt
  let tg := ChaChaPoly.tag k nonce aad ct
  have hct_sz : ct.size = pt.size := chachapoly_xorStream_size k 1 nonce pt
  have htg_sz : tg.size = 16 := chachapoly_tag_size k nonce aad ct
  have htot : (ct ++ tg).size = ct.size + 16 := by rw [ByteArray.size_append, htg_sz]
  have hnotlt : ¬ ((ct ++ tg).size < 16) := by omega
  rw [ite_eq_right hnotlt]
  have hsub : (ct ++ tg).size - 16 = ct.size := by omega
  have hbody : (ct ++ tg).extract 0 ((ct ++ tg).size - 16) = ct := by
    rw [hsub]; exact byteArray_extract_append_left ct tg
  have htag_ext : (ct ++ tg).extract ((ct ++ tg).size - 16) (ct ++ tg).size = tg := by
    rw [hsub, htot, ← htg_sz]; exact byteArray_extract_append_right ct tg
  have heq : ChaChaPoly.ctEq (ChaChaPoly.tag k nonce aad ((ct ++ tg).extract 0 ((ct ++ tg).size - 16)))
      ((ct ++ tg).extract ((ct ++ tg).size - 16) (ct ++ tg).size) = true := by
    rw [hbody, htag_ext, chachapoly_ctEq_iff]
  change (if ChaChaPoly.ctEq (ChaChaPoly.tag k nonce aad ((ct ++ tg).extract 0 ((ct ++ tg).size - 16)))
      ((ct ++ tg).extract ((ct ++ tg).size - 16) (ct ++ tg).size) = true
    then some (ChaChaPoly.xorStream k 1 nonce ((ct ++ tg).extract 0 ((ct ++ tg).size - 16))) else none) = some pt
  rw [ite_eq_left heq, hbody]
  exact congrArg some (chachapoly_xorStream_involution k 1 nonce pt)

/-- Any ciphertext shorter than the 16-byte authentication tag is rejected. -/
theorem chachapoly_decrypt_short_none (key nonce aad ct : ByteArray) (h : ct.size < 16) :
    ChaChaPoly.decrypt key nonce aad ct = none := by
  unfold ChaChaPoly.decrypt
  rw [ite_eq_left h]

/-- Tag-mismatch rejection: ANY mismatch between the received 16-byte tag and the recomputed
Poly1305 tag forces `ChaChaPoly.decrypt` to return `none`. -/
theorem chachapoly_decrypt_tag_mismatch_none (key nonce aad ct : ByteArray)
    (hmis : ct.extract (ct.size - 16) ct.size ≠
      ChaChaPoly.tag (ChaChaPoly.keyWords key) nonce aad (ct.extract 0 (ct.size - 16))) :
    ChaChaPoly.decrypt key nonce aad ct = none := by
  unfold ChaChaPoly.decrypt
  by_cases hlt : ct.size < 16
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    have hfalse : ¬ (ChaChaPoly.ctEq
        (ChaChaPoly.tag (ChaChaPoly.keyWords key) nonce aad (ct.extract 0 (ct.size - 16)))
        (ct.extract (ct.size - 16) ct.size) = true) := by
      rw [chachapoly_ctEq_iff]
      exact fun h => hmis h.symm
    rw [ite_eq_right hfalse]

private theorem byteArray_tag_bitflip_splits (body tag : ByteArray) (htag : tag.size = 16)
    (j : Nat) (hj : j < 16) (delta : UInt8) (hdelta : delta ≠ 0) :
    let c := body ++ tag
    let c' := c.set! (body.size + j) (c[body.size + j]! ^^^ delta)
    c'.extract 0 (c'.size - 16) = body ∧ c'.extract (c'.size - 16) c'.size ≠ tag := by
  dsimp only
  let c := body ++ tag
  let c' := c.set! (body.size + j) (c[body.size + j]! ^^^ delta)
  have hc_sz : c.size = body.size + 16 := by rw [ByteArray.size_append, htag]
  have hc'_sz : c'.size = body.size + 16 := by rw [ByteArray.size_set!, hc_sz]
  have hpos : body.size + j < c.size := by omega
  constructor
  · refine byteArray_ext_getElem (by rw [ByteArray.size_extract, hc'_sz]; omega) ?_
    intro i hi
    have hib : i < body.size := by rw [ByteArray.size_extract, hc'_sz] at hi; omega
    rw [ByteArray.getElem_extract hi]
    have hne : body.size + j ≠ 0 + i := by omega
    have hi_c0 : 0 + i < c.size := by omega
    change (c.set! (body.size + j) (c[body.size + j]! ^^^ delta))[0 + i]'(by rw [ByteArray.size_set!]; exact hi_c0) = _
    rw [ByteArray.getElem_set! c (body.size + j) (0 + i) _ hpos hi_c0, ite_eq_right hne]
    simp only [Nat.zero_add]
    exact byteArray_getElem_append_left body tag i hib
  · intro htag_eq
    have hidx_tag : j < (c'.extract (c'.size - 16) c'.size).size := by
      rw [ByteArray.size_extract, hc'_sz]; omega
    have hidx_rhs : j < tag.size := by omega
    have hbyte : (c'.extract (c'.size - 16) c'.size)[j]'hidx_tag = tag[j]'hidx_rhs := by
      have := congrArg (fun b => b[j]!) htag_eq
      rw [byteArray_getElem!_eq_getElem _ j hidx_tag, byteArray_getElem!_eq_getElem tag j hidx_rhs] at this
      exact this
    rw [ByteArray.getElem_extract hidx_tag] at hbyte
    have hget_lhs : c'[c'.size - 16 + j]'(by omega) = c[body.size + j]! ^^^ delta := by
      have h1 : c'[c'.size - 16 + j]'(by omega) = c'[body.size + j]'(by rw [hc'_sz]; omega) := by
        congr 1; omega
      rw [h1]
      change (c.set! (body.size + j) (c[body.size + j]! ^^^ delta))[body.size + j]'(by rw [ByteArray.size_set!]; exact hpos) = _
      rw [ByteArray.getElem_set! c (body.size + j) (body.size + j) _ hpos hpos, ite_eq_left rfl]
    rw [hget_lhs] at hbyte
    have horig : c[body.size + j]! = tag[j]'hidx_rhs := by
      rw [byteArray_getElem!_eq_getElem c (body.size + j) hpos]
      exact byteArray_getElem_append_right body tag j hidx_rhs
    rw [horig] at hbyte
    have hzero : delta = 0 := by
      apply UInt8.eq_of_toBitVec_eq; ext b hb
      have hbit := congrArg (fun v => v.toBitVec[b]) hbyte
      simp only [UInt8.toBitVec_xor, BitVec.getElem_xor] at hbit
      have hz : (0 : UInt8).toBitVec[b] = false := by simp
      rw [hz]
      cases ht' : tag[j].toBitVec[b] <;> cases hd' : delta.toBitVec[b] <;> simp_all
    exact hdelta hzero

/-- Tag non-malleability: flipping ANY nonzero bit-mask `delta ≠ 0` in ANY byte `j < 16` of the
authentication tag of `ChaChaPoly.encrypt key nonce aad pt` STRICTLY causes decryption to fail (`none`). -/
theorem chachapoly_decrypt_tag_bitflip_none (key nonce aad pt : ByteArray)
    (j : Nat) (hj : j < 16) (delta : UInt8) (hdelta : delta ≠ 0) :
    let c := ChaChaPoly.encrypt key nonce aad pt
    ChaChaPoly.decrypt key nonce aad (c.set! (pt.size + j) (c[pt.size + j]! ^^^ delta)) = none := by
  dsimp only
  let k := ChaChaPoly.keyWords key
  let body := ChaChaPoly.xorStream k 1 nonce pt
  let tg := ChaChaPoly.tag k nonce aad body
  have hbody_sz : body.size = pt.size := chachapoly_xorStream_size k 1 nonce pt
  have htg_sz : tg.size = 16 := chachapoly_tag_size k nonce aad body
  have hsplit := byteArray_tag_bitflip_splits body tg htg_sz j hj delta hdelta
  dsimp only at hsplit
  have hpt : pt.size + j = body.size + j := by rw [hbody_sz]
  have henc : ChaChaPoly.encrypt key nonce aad pt = body ++ tg := rfl
  rw [henc, hpt]
  apply chachapoly_decrypt_tag_mismatch_none
  rw [hsplit.1]
  exact hsplit.2

-- ============================================================================
-- 10. Crypto.AesGcm (FIPS 197 AES-128 & NIST SP 800-38D GCM)
-- ============================================================================

/-- `AesGcm.xtime` maps 0 to 0. -/
theorem aesgcm_xtime_zero : AesGcm.xtime 0 = 0 := by decide

/-- GF(2^8) multiplication by `x` (`AesGcm.xtime`) is GF(2)-linear (an XOR homomorphism). -/
theorem aesgcm_xtime_xor (a b : UInt8) :
    AesGcm.xtime (a ^^^ b) = AesGcm.xtime a ^^^ AesGcm.xtime b := by
  unfold AesGcm.xtime
  apply UInt8.eq_of_toBitVec_eq; ext i hi
  have h1 : ((1 : UInt8).toBitVec % (8 : BitVec 8)).toNat = 1 := by decide
  have hmsb : ∀ (x : UInt8), (x &&& 0x80 != 0) = x.toBitVec[7] := by
    intro x
    have htest : (x &&& 0x80 == 0) = !(x.toBitVec[7]) := by
      cases hx : x.toBitVec[7] with
      | false =>
        have hzero : x &&& 0x80 = 0 := by
          apply UInt8.eq_of_toBitVec_eq; ext j hj
          simp only [UInt8.toBitVec_and, BitVec.getElem_and]
          have h0 : (0 : UInt8).toBitVec[j] = false := by simp
          rw [h0]
          by_cases hj7 : j = 7
          · subst hj7; simp [hx]
          · have hm : ∀ (k : Nat), k < 8 → k ≠ 7 → (0x80 : UInt8).toBitVec.getLsbD k = false := by
              intro k hk hne
              revert k hk hne; decide
            have hget : (0x80 : UInt8).toBitVec[j] = (0x80 : UInt8).toBitVec.getLsbD j := by
              simp [BitVec.getLsbD_eq_getElem hj]
            rw [hget, hm j hj hj7, Bool.and_false]
        simp [hzero]
      | true =>
        have hnz : x &&& 0x80 ≠ 0 := by
          intro h
          have hb := congrArg (fun v => v.toBitVec[7]'(by decide)) h
          simp only [UInt8.toBitVec_and, BitVec.getElem_and] at hb
          have h80 : (0x80 : UInt8).toBitVec[7]'(by decide) = true := by decide
          have h0 : (0 : UInt8).toBitVec[7]'(by decide) = false := by decide
          rw [hx, h80, h0] at hb
          exact absurd hb (by decide)
        simp [hnz]
    simp [bne, htest]
  have ha := hmsb a
  have hb := hmsb b
  have hab : ((a ^^^ b) &&& 0x80 != 0) = (a.toBitVec[7] ^^ b.toBitVec[7]) := by
    rw [hmsb (a ^^^ b), UInt8.toBitVec_xor, BitVec.getElem_xor]
  rw [ha, hb, hab]
  simp only [UInt8.toBitVec_xor, UInt8.toBitVec_shiftLeft, BitVec.shiftLeft_eq', h1,
             BitVec.getElem_xor, BitVec.getElem_shiftLeft]
  cases ha7 : a.toBitVec[7] <;> cases hb7 : b.toBitVec[7] <;>
  simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
             ↓reduceIte, Bool.false_eq_true] <;>
  (have h0 : (0 : UInt8).toBitVec[i] = false := by simp
   simp only [h0]
   cases (decide (i < 1)) <;> cases a.toBitVec[i - 1] <;> cases b.toBitVec[i - 1] <;>
   cases (0x1b : UInt8).toBitVec[i] <;> rfl)

/-- GF(2^8) `AesGcm.xtime` is injective (invertible over GF(2^8)). -/
theorem aesgcm_xtime_injective {a b : UInt8} (h : AesGcm.xtime a = AesGcm.xtime b) : a = b := by
  have hzero : AesGcm.xtime (a ^^^ b) = 0 := by
    rw [aesgcm_xtime_xor, h, u8_xor_eq_zero_iff]
  have hkern : ∀ x : UInt8, AesGcm.xtime x = 0 → x = 0 := by
    intro x hx
    -- Check bit 0 first: `(x <<< 1)` has bit 0 = 0, while `0x1b` has bit 0 = 1!
    -- Therefore `x &&& 0x80` MUST be 0 (else bit 0 of `xtime x` is 1 ≠ 0).
    have hmsb0 : (x &&& 0x80 != 0) = false := by
      cases hc : (x &&& 0x80 != 0) with
      | false => rfl
      | true =>
        unfold AesGcm.xtime at hx
        rw [hc, ite_eq_left rfl] at hx
        have hb0 := congrArg (fun v => v.toBitVec[0]'(by decide)) hx
        have h1 : ((1 : UInt8).toBitVec % (8 : BitVec 8)).toNat = 1 := by decide
        have h1b0 : (0x1b : UInt8).toBitVec[0]'(by decide) = true := by decide
        have h00 : (0 : UInt8).toBitVec[0]'(by decide) = false := by decide
        simp only [UInt8.toBitVec_xor, UInt8.toBitVec_shiftLeft, BitVec.shiftLeft_eq', h1,
                   BitVec.getElem_xor, BitVec.getElem_shiftLeft, h1b0, h00] at hb0
        simp at hb0
    unfold AesGcm.xtime at hx
    rw [hmsb0] at hx
    simp only [Bool.false_eq_true, ↓reduceIte] at hx
    apply UInt8.eq_of_toBitVec_eq; ext i hi
    have h0i : (0 : UInt8).toBitVec[i] = false := by simp
    rw [h0i]
    by_cases hi7 : i < 7
    · have hb := congrArg (fun v => v.toBitVec[i + 1]'(by omega)) hx
      have h1 : ((1 : UInt8).toBitVec % (8 : BitVec 8)).toNat = 1 := by decide
      have h0j : (0 : UInt8).toBitVec[i + 1]'(by omega) = false := by simp
      simp only [UInt8.toBitVec_xor, UInt8.toBitVec_shiftLeft, BitVec.shiftLeft_eq', h1,
                 BitVec.getElem_xor, BitVec.getElem_shiftLeft, h0j, Bool.xor_false] at hb
      have hnotlt : ¬ (i + 1 < 1) := by omega
      simp only [hnotlt, decide_false, Bool.not_false, Bool.true_and, Nat.add_sub_cancel] at hb
      exact hb
    · have hi_eq : i = 7 := by omega
      subst hi_eq
      -- From `x &&& 0x80 = 0`, bit 7 of `x` is false
      have heq0 : x &&& 0x80 = 0 := by
        simpa [bne] using hmsb0
      have hb7 := congrArg (fun v => v.toBitVec[7]'(by decide)) heq0
      have h80 : (0x80 : UInt8).toBitVec[7]'(by decide) = true := by decide
      have h07 : (0 : UInt8).toBitVec[7]'(by decide) = false := by decide
      simp only [UInt8.toBitVec_and, BitVec.getElem_and, h80, h07, Bool.and_true] at hb7
      exact hb7
  exact (u8_xor_eq_zero_iff a b).mp (hkern (a ^^^ b) hzero)

/-- `AesGcm.sbox` has exact size 256 bytes. -/
theorem aesgcm_sbox_size : AesGcm.sbox.size = 256 := by
  unfold AesGcm.sbox
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_size_add _ _ _ 1 (fun _ _ => ByteArray.size_push)]
  simp [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size]

/-- `AesGcm.te0` has exact size 256 words. -/
theorem aesgcm_te0_size : AesGcm.te0.size = 256 := by
  unfold AesGcm.te0
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_array_size_add _ _ _ 1 (fun _ _ => Array.size_push _)]
  simp [Std.Legacy.Range.size]

/-- `AesGcm.expandKey` always produces the 44 AES-128 round-key words (FIPS 197 §5.2). -/
theorem aesgcm_expandKey_size (key : ByteArray) : (AesGcm.expandKey key).size = 44 := by
  unfold AesGcm.expandKey
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, range_forIn_if_yield]
  have h1 : ∀ (l : List Nat) (s : Array UInt32 × UInt8),
      (l.foldl (fun (p : Array UInt32 × UInt8) i =>
        if (i % 4 == 0) = true then
          (p.1.push (p.1[i - 4]! ^^^ (AesGcm.sub32 AesGcm.sbox (AesGcm.rotr p.1[i - 1]! 24) ^^^ (p.2.toUInt32 <<< 24))),
           AesGcm.xtime p.2)
        else
          (p.1.push (p.1[i - 4]! ^^^ p.1[i - 1]!), p.2)) s).1.size = s.1.size + l.length := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons i is ih =>
      intro ⟨w, rc⟩
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]
      split <;> simp [Array.size_push] <;> omega
  have h2 := foldl_array_size_add (List.range' 0 ([0:4] : Std.Legacy.Range).size 1)
    (Array.emptyWithCapacity 44) (fun w i => w.push (AesGcm.be32 key (4 * i)))
    1 (fun _ _ => Array.size_push _)
  rw [h1, h2]
  simp [Std.Legacy.Range.size]

/-- `AesGcm.blockBytes` always serializes to 16 bytes. -/
theorem aesgcm_blockBytes_size (x : AesGcm.Block) : (AesGcm.blockBytes x).size = 16 := by
  simp [AesGcm.blockBytes, AesGcm.push32be, ByteArray.size_push, byteArray_emptyWithCapacity_size]

private theorem aesgcm_be32_pack (w : UInt32) :
    ((w >>> 24).toUInt8.toUInt32 <<< 24) ||| ((w >>> 16).toUInt8.toUInt32 <<< 16) |||
      ((w >>> 8).toUInt8.toUInt32 <<< 8) ||| w.toUInt8.toUInt32 = w := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h8 : ((8 : UInt32).toBitVec % (32 : BitVec 32)).toNat = 8 := by decide
  have h16 : ((16 : UInt32).toBitVec % (32 : BitVec 32)).toNat = 16 := by decide
  have h24 : ((24 : UInt32).toBitVec % (32 : BitVec 32)).toNat = 24 := by decide
  have htrunc : ∀ (u : UInt32) (k : Nat),
      u.toUInt8.toUInt32.toBitVec.getLsbD k = (decide (k < 8) && u.toBitVec.getLsbD k) := by
    intro u k
    simp only [UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, BitVec.getLsbD_setWidth]
    by_cases hk8 : k < 8
    · have hk32 : k < 32 := by omega
      simp [hk8, hk32]
    · simp [hk8]
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
             BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', h8, h16, h24,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             htrunc, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 8
  · have h2 : i < 16 := by omega
    have h3 : i < 24 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : i < 16
    · have h3 : i < 24 := by omega
      have hs : i - 8 < 8 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp [h1, h2, h3, hs, hadd]
    · by_cases h3 : i < 24
      · have hs : i - 16 < 8 := by omega
        have hs8 : ¬ (i - 8 < 8) := by omega
        have hadd : 16 + (i - 16) = i := by omega
        simp [h1, h2, h3, hs, hs8, hadd]
      · have hs : i - 24 < 8 := by omega
        have hs8 : ¬ (i - 8 < 8) := by omega
        have hs16 : ¬ (i - 16 < 8) := by omega
        have hadd : 24 + (i - 24) = i := by omega
        simp [h1, h2, h3, hs, hs8, hs16, hadd]

/-- Exact 16-byte AES Block serialization round-trip: `blockOf (blockBytes x) 0 = x`. -/
theorem aesgcm_blockOf_blockBytes (x : AesGcm.Block) :
    AesGcm.blockOf (AesGcm.blockBytes x) 0 = x := by
  cases x with
  | mk a b c d =>
    unfold AesGcm.blockOf AesGcm.blockBytes AesGcm.be32 AesGcm.push32be
    have hbytes :
        ((((ByteArray.emptyWithCapacity 16).push (a >>> 24).toUInt8).push (a >>> 16).toUInt8
          |>.push (a >>> 8).toUInt8 |>.push a.toUInt8
          |>.push (b >>> 24).toUInt8 |>.push (b >>> 16).toUInt8
          |>.push (b >>> 8).toUInt8 |>.push b.toUInt8
          |>.push (c >>> 24).toUInt8 |>.push (c >>> 16).toUInt8
          |>.push (c >>> 8).toUInt8 |>.push c.toUInt8
          |>.push (d >>> 24).toUInt8 |>.push (d >>> 16).toUInt8
          |>.push (d >>> 8).toUInt8 |>.push d.toUInt8) : ByteArray) =
        ByteArray.mk #[
          (a >>> 24).toUInt8, (a >>> 16).toUInt8, (a >>> 8).toUInt8, a.toUInt8,
          (b >>> 24).toUInt8, (b >>> 16).toUInt8, (b >>> 8).toUInt8, b.toUInt8,
          (c >>> 24).toUInt8, (c >>> 16).toUInt8, (c >>> 8).toUInt8, c.toUInt8,
          (d >>> 24).toUInt8, (d >>> 16).toUInt8, (d >>> 8).toUInt8, d.toUInt8] := rfl
    rw [hbytes]
    congr 1 <;> exact aesgcm_be32_pack _

/-- `AesGcm.bswap32` is an involution (`bswap32 (bswap32 w) = w`). -/
theorem aesgcm_bswap32_inv (w : UInt32) : AesGcm.bswap32 (AesGcm.bswap32 w) = w := by
  have hbit : ∀ (x : UInt32) (i : Nat), i < 32 →
      (AesGcm.bswap32 x).toBitVec.getLsbD i =
        x.toBitVec.getLsbD (if i < 8 then 24 + i else if i < 16 then 8 + i else if i < 24 then i - 8 else i - 24) := by
    intro x i hi
    unfold AesGcm.bswap32
    have h8 : ((8 : UInt32).toBitVec % (32 : BitVec 32)).toNat = 8 := by decide
    have h24 : ((24 : UInt32).toBitVec % (32 : BitVec 32)).toNat = 24 := by decide
    have hff : ∀ k, (0xFF : UInt32).toBitVec.getLsbD k = decide (k < 8) := by
      intro k
      by_cases hk : k < 32
      · revert k hk; decide
      · have hge : 32 ≤ k := by omega
        simp [BitVec.getLsbD_of_ge _ _ hge, show ¬ (k < 8) by omega]
    have hff00 : ∀ k, (0xFF00 : UInt32).toBitVec.getLsbD k = (decide (8 ≤ k) && decide (k < 16)) := by
      intro k
      by_cases hk : k < 32
      · revert k hk; decide
      · have hge : 32 ≤ k := by omega
        simp [BitVec.getLsbD_of_ge _ _ hge, show ¬ (k < 16) by omega]
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
               BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', h8, h24,
               BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
               hff, hff00, hi, decide_true, Bool.true_and]
    by_cases h1 : i < 8
    · simp only [h1, show i < 16 by omega, show i < 24 by omega, show ¬ (8 ≤ i) by omega,
                 decide_true, decide_false, Bool.not_true, Bool.false_and, Bool.and_false,
                 Bool.or_false, Bool.false_or, ↓reduceIte]
    · by_cases h2 : i < 16
      · simp only [h1, h2, show i < 24 by omega, show 8 ≤ i by omega, show ¬ (8 ≤ i - 8) by omega,
                   BitVec.getLsbD_of_ge x.toBitVec _ (show 32 ≤ 24 + i by omega),
                   decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and,
                   Bool.and_false, Bool.or_false, Bool.false_or, Bool.and_true, ↓reduceIte]
      · by_cases h3 : i < 24
        · simp only [h1, h2, h3, show 8 ≤ i - 8 by omega, show i - 8 < 16 by omega,
                     BitVec.getLsbD_of_ge x.toBitVec _ (show 32 ≤ 24 + i by omega),
                     decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_and,
                     Bool.and_false, Bool.or_false, Bool.false_or, Bool.true_and, Bool.and_true, ↓reduceIte]
        · simp only [h1, h2, h3, show i - 24 < 8 by omega, show ¬ (i - 8 < 16) by omega,
                     BitVec.getLsbD_of_ge x.toBitVec _ (show 32 ≤ 8 + i by omega),
                     BitVec.getLsbD_of_ge x.toBitVec _ (show 32 ≤ 24 + i by omega),
                     decide_true, decide_false, Bool.not_false,
                     Bool.and_false, Bool.or_false, Bool.true_and, Bool.and_true, ↓reduceIte]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [hbit _ i hi]
  by_cases h1 : i < 8
  · rw [ite_eq_left h1, hbit w (24 + i) (by omega)]
    have : ¬ (24 + i < 8) ∧ ¬ (24 + i < 16) ∧ ¬ (24 + i < 24) := by omega
    simp [this.1, this.2.1, this.2.2]
  · by_cases h2 : i < 16
    · rw [ite_eq_right h1, ite_eq_left h2, hbit w (8 + i) (by omega)]
      have : ¬ (8 + i < 8) ∧ ¬ (8 + i < 16) ∧ 8 + i < 24 := by omega
      simp [this.1, this.2.1, this.2.2]
    · by_cases h3 : i < 24
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, hbit w (i - 8) (by omega)]
        have : ¬ (i - 8 < 8) ∧ i - 8 < 16 := by omega
        simp [this.1, this.2, show 8 + (i - 8) = i by omega]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, hbit w (i - 24) (by omega)]
        have : i - 24 < 8 := by omega
        simp [this, show 24 + (i - 24) = i by omega]

/-- `AesGcm.rkToBytes` always serializes to 176 bytes. -/
theorem aesgcm_rkToBytes_size (rk : Array UInt32) : (AesGcm.rkToBytes rk).size = 176 := by
  unfold AesGcm.rkToBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hput : ∀ (b : ByteArray) (o : Nat) (v : UInt64), (Fast.put32 b o v).size = b.size := by
    intro b o v
    unfold Fast.put32
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [range_forIn_yield]
    exact foldl_size_const _ _ _ (fun _ _ => ByteArray.size_set! _ _ _)
  rw [foldl_size_const _ _ _ (fun acc _ => hput acc _ _)]
  unfold Fast.zeroed Fast.pushZeros
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  rw [foldl_size_add _ _ _ 1 (fun _ _ => ByteArray.size_push)]
  simp [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size]

/-- `AesGcm.encryptOne` always produces a 16-byte AES block. -/
theorem aesgcm_encryptOne_size (key block : ByteArray) : (AesGcm.encryptOne key block).size = 16 := by
  have ha : Fast.a64 = false := rfl
  simp [AesGcm.encryptOne, ha, aesgcm_blockBytes_size]

/-- Shoup's GHASH reduction table `AesGcm.last4` has 16 entries, fixes 0, and is GF(2)-linear! -/
theorem aesgcm_last4_linear :
    AesGcm.last4.size = 16 ∧
    AesGcm.last4[0]! = 0 ∧
    (∀ a : Fin 16, ∀ b : Fin 16,
      AesGcm.last4[a.val ^^^ b.val]! = AesGcm.last4[a.val]! ^^^ AesGcm.last4[b.val]!) := by
  decide

/-- Linearity predicate for an expanded AES-GCM Shoup 4-bit GHASH multiplication table. -/
def AesKeyLinear (k : AesGcm.Key) : Prop :=
  k.hh.size = 16 ∧ k.hl.size = 16 ∧
  k.hh[0]! = 0 ∧ k.hl[0]! = 0 ∧
  (∀ a b, a < 16 → b < 16 →
    k.hh[a ^^^ b]! = k.hh[a]! ^^^ k.hh[b]! ∧
    k.hl[a ^^^ b]! = k.hl[a]! ^^^ k.hl[b]!)

private theorem u64_xor_self (x : UInt64) : x ^^^ x = 0 := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi; simp

private theorem u64_xor_zero_left (x : UInt64) : 0 ^^^ x = x := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi; simp

private theorem u64_xor_zero_right (x : UInt64) : x ^^^ 0 = x := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi; simp

private theorem u64_xor_comm (a b : UInt64) : a ^^^ b = b ^^^ a := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]; exact Bool.xor_comm _ _

private theorem u64_xor_assoc (a b c : UInt64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi
  simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> rfl

/-- Shoup's 4-bit table constructed by `AesGcm.Key.init` has exact sizes (`rk = 44`, `hh = 16`, `hl = 16`)
AND satisfies exact GF(2)-linearity (`table[a ⊕ b] = table[a] ⊕ table[b]`, `table[0] = 0`). -/
theorem aesgcm_key_init_spec (key : ByteArray) :
    (AesGcm.Key.init key).rk.size = 44 ∧ AesKeyLinear (AesGcm.Key.init key) := by
  have hset_eq : ∀ (v : Array UInt64) (p q : Nat) (val : UInt64),
      p < v.size → q < v.size → (v.set! p val)[q]! = if p = q then val else v[q]! := by
    intro v p q val hp hq
    rw [Array.set!_eq_setIfInBounds, getElem!_pos (v.setIfInBounds p val) q (by rw [Array.size_setIfInBounds]; exact hq),
        Array.getElem_setIfInBounds (hj := hq)]
    by_cases h : p = q
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, getElem!_pos v q hq]
  let linFn (x1 x2 x4 x8 : UInt64) : Nat → UInt64 := fun k =>
    (if k &&& 8 != 0 then x8 else 0) ^^^
    (if k &&& 4 != 0 then x4 else 0) ^^^
    (if k &&& 2 != 0 then x2 else 0) ^^^
    (if k &&& 1 != 0 then x1 else 0)
  have hlin_xor : ∀ (x1 x2 x4 x8 : UInt64) (i j : Nat),
      i < 16 → j < 16 → linFn x1 x2 x4 x8 (i ^^^ j) = linFn x1 x2 x4 x8 i ^^^ linFn x1 x2 x4 x8 j := by
    intro x1 x2 x4 x8 i j hi hj
    have hstep : ∀ (c : UInt64) (p q : Bool),
        (if p != q then c else 0) = (if p then c else 0) ^^^ (if q then c else 0) := by
      intro c p q; cases p <;> cases q
      · exact (u64_xor_self 0).symm
      · exact (u64_xor_zero_left c).symm
      · exact (u64_xor_zero_right c).symm
      · exact (u64_xor_self c).symm
    have hbx : ∀ (a b : Fin 16),
        ((a.val ^^^ b.val) &&& 1 != 0) = ((a.val &&& 1 != 0) != (b.val &&& 1 != 0)) ∧
        ((a.val ^^^ b.val) &&& 2 != 0) = ((a.val &&& 2 != 0) != (b.val &&& 2 != 0)) ∧
        ((a.val ^^^ b.val) &&& 4 != 0) = ((a.val &&& 4 != 0) != (b.val &&& 4 != 0)) ∧
        ((a.val ^^^ b.val) &&& 8 != 0) = ((a.val &&& 8 != 0) != (b.val &&& 8 != 0)) := by decide
    have h4 := hbx ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only [linFn]
    rw [h4.2.2.2, h4.2.2.1, h4.2.1, h4.1, hstep x8, hstep x4, hstep x2, hstep x1]
    apply UInt64.eq_of_toBitVec_eq; ext t ht
    simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
    generalize (if (i &&& 8 != 0) = true then x8 else 0).toBitVec[t] = a8
    generalize (if (j &&& 8 != 0) = true then x8 else 0).toBitVec[t] = b8
    generalize (if (i &&& 4 != 0) = true then x4 else 0).toBitVec[t] = a4
    generalize (if (j &&& 4 != 0) = true then x4 else 0).toBitVec[t] = b4
    generalize (if (i &&& 2 != 0) = true then x2 else 0).toBitVec[t] = a2
    generalize (if (j &&& 2 != 0) = true then x2 else 0).toBitVec[t] = b2
    generalize (if (i &&& 1 != 0) = true then x1 else 0).toBitVec[t] = a1
    generalize (if (j &&& 1 != 0) = true then x1 else 0).toBitVec[t] = b1
    cases a8 <;> cases b8 <;> cases a4 <;> cases b4 <;> cases a2 <;> cases b2 <;> cases a1 <;> cases b1 <;> rfl
  have hinner : ∀ (fh fl : Nat → UInt64) (j : Nat) (hj : j = 2 ∨ j = 4 ∨ j = 8)
      (hfh : ∀ a b, a < 16 → b < 16 → fh (a ^^^ b) = fh a ^^^ fh b)
      (hfl : ∀ a b, a < 16 → b < 16 → fl (a ^^^ b) = fl a ^^^ fl b)
      (n : Nat) (hn : n < j) (hh hl : Array UInt64),
      hh.size = 16 → hl.size = 16 →
      (∀ t, t < j → hh[t]! = fh t ∧ hl[t]! = fl t) →
      hh[j]! = fh j → hl[j]! = fl j →
      let res := (List.range' 1 n 1).foldl
        (fun (p : Array UInt64 × Array UInt64) k =>
          (p.1.set! (j + k) (hh[j]! ^^^ p.1[k]!), p.2.set! (j + k) (hl[j]! ^^^ p.2[k]!)))
        (hh, hl)
      res.1.size = 16 ∧ res.2.size = 16 ∧
      (∀ t, t ≤ j + n → res.1[t]! = fh t ∧ res.2[t]! = fl t) ∧
      (∀ t, j + n < t → t < 16 → res.1[t]! = hh[t]! ∧ res.2[t]! = hl[t]!) := by
    intro fh fl j hj hfh hfl n
    induction n with
    | zero =>
      intro hn hh hl hsh hsl hlt hhj hlj
      refine ⟨hsh, hsl, fun t ht => ?_, fun t _ _ => ⟨rfl, rfl⟩⟩
      by_cases htj : t < j
      · exact hlt t htj
      · have hteq : t = j := by omega
        subst hteq; exact ⟨hhj, hlj⟩
    | succ n ih =>
      intro hn hh hl hsh hsl hlt hhj hlj
      have hlist : List.range' 1 (n + 1) 1 = List.range' 1 n 1 ++ [1 + n] := by
        simpa using (List.range'_concat (s := 1) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let prev := (List.range' 1 n 1).foldl
        (fun (p : Array UInt64 × Array UInt64) k =>
          (p.1.set! (j + k) (hh[j]! ^^^ p.1[k]!), p.2.set! (j + k) (hl[j]! ^^^ p.2[k]!)))
        (hh, hl)
      obtain ⟨hs1, hs2, hlow, hhigh⟩ := ih (by omega) hh hl hsh hsl hlt hhj hlj
      change prev.1.size = 16 at hs1
      change prev.2.size = 16 at hs2
      have hidx_lt : j + (1 + n) < 16 := by rcases hj with rfl | rfl | rfl <;> omega
      have hxor_eq : j ^^^ (1 + n) = j + (1 + n) := by
        have hcheck : ∀ (k : Fin 8),
            (k.val < 2 → 2 ^^^ k.val = 2 + k.val) ∧
            (k.val < 4 → 4 ^^^ k.val = 4 + k.val) ∧
            (k.val < 8 → 8 ^^^ k.val = 8 + k.val) := by decide
        have hkn : 1 + n < 8 := by rcases hj with rfl | rfl | rfl <;> omega
        have hc := hcheck ⟨1 + n, hkn⟩
        dsimp only at hc
        rcases hj with rfl | rfl | rfl
        · exact hc.1 (by omega)
        · exact hc.2.1 (by omega)
        · exact hc.2.2 (by omega)
      have hprev_k : prev.1[1 + n]! = fh (1 + n) ∧ prev.2[1 + n]! = fl (1 + n) :=
        hlow (1 + n) (by omega)
      refine ⟨by rw [Array.size_set!, hs1], by rw [Array.size_set!, hs2], ?_, ?_⟩
      · intro t ht
        have ht16 : t < 16 := by omega
        change (prev.1.set! (j + (1 + n)) (hh[j]! ^^^ prev.1[1 + n]!))[t]! = fh t ∧
               (prev.2.set! (j + (1 + n)) (hl[j]! ^^^ prev.2[1 + n]!))[t]! = fl t
        rw [hset_eq prev.1 (j + (1 + n)) t _ (by omega) (by omega),
            hset_eq prev.2 (j + (1 + n)) t _ (by omega) (by omega)]
        by_cases heq : j + (1 + n) = t
        · rw [ite_eq_left heq, ite_eq_left heq, ← heq, hhj, hlj, hprev_k.1, hprev_k.2,
              ← hfh j (1 + n) (by rcases hj with rfl | rfl | rfl <;> omega) (by omega),
              ← hfl j (1 + n) (by rcases hj with rfl | rfl | rfl <;> omega) (by omega), hxor_eq]
          exact ⟨rfl, rfl⟩
        · rw [ite_eq_right heq, ite_eq_right heq]
          exact hlow t (by omega)
      · intro t hgt ht16
        have hne : j + (1 + n) ≠ t := by omega
        change (prev.1.set! (j + (1 + n)) (hh[j]! ^^^ prev.1[1 + n]!))[t]! = hh[t]! ∧
               (prev.2.set! (j + (1 + n)) (hl[j]! ^^^ prev.2[1 + n]!))[t]! = hl[t]!
        rw [hset_eq prev.1 (j + (1 + n)) t _ (by omega) (by omega),
            hset_eq prev.2 (j + (1 + n)) t _ (by omega) (by omega),
            ite_eq_right hne, ite_eq_right hne]
        exact hhigh t (by omega) ht16
  have hlin_fill : ∀ (hh0 hl0 : Array UInt64),
      hh0.size = 16 → hl0.size = 16 → hh0[0]! = 0 → hl0[0]! = 0 →
      let res := forIn (m := Id) Lean.Loop.mk (hh0, hl0, 2)
        fun _ (__s : Array UInt64 × Array UInt64 × Nat) =>
          if __s.2.2 ≤ 8 then
            let bh := __s.1[__s.2.2]!
            let bl := __s.2.1[__s.2.2]!
            let p := forIn (m := Id) [1:__s.2.2] (__s.1, __s.2.1) fun k (__p : Array UInt64 × Array UInt64) =>
              .yield (__p.1.set! (__s.2.2 + k) (bh ^^^ __p.1[k]!), __p.2.set! (__s.2.2 + k) (bl ^^^ __p.2[k]!))
            .yield (p.1, p.2, __s.2.2 * 2)
          else
            .done (__s.1, __s.2.1, __s.2.2)
      res.1.size = 16 ∧ res.2.1.size = 16 ∧ res.1[0]! = 0 ∧ res.2.1[0]! = 0 ∧
      ∀ a b, a < 16 → b < 16 →
        res.1[a ^^^ b]! = res.1[a]! ^^^ res.1[b]! ∧
        res.2.1[a ^^^ b]! = res.2.1[a]! ^^^ res.2.1[b]! := by
    intro hh0 hl0 hszh hszl hz0h hz0l
    let fh := linFn hh0[1]! hh0[2]! hh0[4]! hh0[8]!
    let fl := linFn hl0[1]! hl0[2]! hl0[4]! hl0[8]!
    have hfh0 : fh 0 = 0 := by simp [fh, linFn]
    have hfl0 : fl 0 = 0 := by simp [fl, linFn]
    have hfh1 : fh 1 = hh0[1]! := by simp [fh, linFn]
    have hfl1 : fl 1 = hl0[1]! := by simp [fl, linFn]
    have hfh2 : fh 2 = hh0[2]! := by simp [fh, linFn]
    have hfl2 : fl 2 = hl0[2]! := by simp [fl, linFn]
    have hfh4 : fh 4 = hh0[4]! := by simp [fh, linFn]
    have hfl4 : fl 4 = hl0[4]! := by simp [fl, linFn]
    have hfh8 : fh 8 = hh0[8]! := by simp [fh, linFn]
    have hfl8 : fl 8 = hl0[8]! := by simp [fl, linFn]
    apply loop_induction
      (inv := fun (s : Array UInt64 × Array UInt64 × Nat) =>
        s.1.size = 16 ∧ s.2.1.size = 16 ∧
        (s.2.2 = 2 ∨ s.2.2 = 4 ∨ s.2.2 = 8 ∨ s.2.2 = 16) ∧
        (∀ t, t < s.2.2 → s.1[t]! = fh t ∧ s.2.1[t]! = fl t) ∧
        (s.2.2 ≤ 2 → s.1[2]! = fh 2 ∧ s.2.1[2]! = fl 2) ∧
        (s.2.2 ≤ 4 → s.1[4]! = fh 4 ∧ s.2.1[4]! = fl 4) ∧
        (s.2.2 ≤ 8 → s.1[8]! = fh 8 ∧ s.2.1[8]! = fl 8))
      (measure := fun s => 16 - s.2.2)
      (post := fun s =>
        s.1.size = 16 ∧ s.2.1.size = 16 ∧ s.1[0]! = 0 ∧ s.2.1[0]! = 0 ∧
        ∀ a b, a < 16 → b < 16 →
          s.1[a ^^^ b]! = s.1[a]! ^^^ s.1[b]! ∧ s.2.1[a ^^^ b]! = s.2.1[a]! ^^^ s.2.1[b]!)
    · intro ⟨hh, hl, j⟩ ⟨hsh, hsl, hj, hlt, h2, h4, h8⟩
      dsimp only at hsh hsl hj hlt h2 h4 h8 ⊢
      by_cases hle8 : j ≤ 8
      · rw [ite_eq_left hle8]
        dsimp only
        rw [range_forIn_yield]
        have hj3 : j = 2 ∨ j = 4 ∨ j = 8 := by rcases hj with rfl | rfl | rfl | rfl <;> omega
        have hrange_sz : ([1:j] : Std.Legacy.Range).size = j - 1 := by
          simp [Std.Legacy.Range.size]
        rw [hrange_sz]
        have hhj : hh[j]! = fh j ∧ hl[j]! = fl j := by
          rcases hj3 with rfl | rfl | rfl
          · exact h2 (by omega)
          · exact h4 (by omega)
          · exact h8 (by omega)
        obtain ⟨hs1, hs2, hlow, hhigh⟩ :=
          hinner fh fl j hj3 (hlin_xor _ _ _ _) (hlin_xor _ _ _ _) (j - 1) (by omega)
            hh hl hsh hsl hlt hhj.1 hhj.2
        refine ⟨⟨hs1, hs2, by rcases hj3 with rfl | rfl | rfl <;> omega,
                 fun t ht => hlow t (by omega),
                 fun hle2 => by rcases hj3 with rfl | rfl | rfl <;> omega,
                 fun hle4 => ?_,
                 fun hle8' => ?_⟩, by rcases hj3 with rfl | rfl | rfl <;> omega⟩
        · have hj2 : j = 2 := by rcases hj3 with rfl | rfl | rfl <;> omega
          subst hj2
          have hhi := hhigh 4 (by omega) (by omega)
          rw [hhi.1, hhi.2]; exact h4 (by omega)
        · have hhi := hhigh 8 (by rcases hj3 with rfl | rfl | rfl <;> omega) (by omega)
          rw [hhi.1, hhi.2]; exact h8 (by omega)
      · rw [ite_eq_right hle8]
        dsimp only
        have hj16 : j = 16 := by rcases hj with rfl | rfl | rfl | rfl <;> omega
        subst hj16
        refine ⟨hsh, hsl, by rw [(hlt 0 (by omega)).1, hfh0], by rw [(hlt 0 (by omega)).2, hfl0], ?_⟩
        intro a b ha hb
        have hxor_lt : a ^^^ b < 16 := by
          have : ∀ (x y : Fin 16), x.val ^^^ y.val < 16 := by decide
          exact this ⟨a, ha⟩ ⟨b, hb⟩
        rw [(hlt (a ^^^ b) hxor_lt).1, (hlt a ha).1, (hlt b hb).1,
            (hlt (a ^^^ b) hxor_lt).2, (hlt a ha).2, (hlt b hb).2]
        exact ⟨hlin_xor _ _ _ _ a b ha hb, hlin_xor _ _ _ _ a b ha hb⟩
    · refine ⟨hszh, hszl, Or.inl rfl, fun t ht => ?_, fun _ => ⟨hfh2.symm, hfl2.symm⟩,
              fun _ => ⟨hfh4.symm, hfl4.symm⟩, fun _ => ⟨hfh8.symm, hfl8.symm⟩⟩
      match t, ht with
      | 0, _ => exact ⟨by rw [hz0h, hfh0], by rw [hz0l, hfl0]⟩
      | 1, _ => exact ⟨hfh1.symm, hfl1.symm⟩
      | _ + 2, ht => dsimp only at ht; omega
  have hfirst : ∀ (vh0 vl0 : UInt64) (hh0 hl0 : Array UInt64),
      hh0.size = 16 → hl0.size = 16 → hh0[0]! = 0 → hl0[0]! = 0 →
      let r := forIn (m := Id) Lean.Loop.mk (vh0, vl0, hh0, hl0, 4)
        fun _ (__s : UInt64 × UInt64 × Array UInt64 × Array UInt64 × Nat) =>
          if __s.2.2.2.2 > 0 then
            let t := (__s.2.1 &&& 1) * 0xe100000000000000
            let vl := (__s.1 <<< 63) ||| (__s.2.1 >>> 1)
            let vh := (__s.1 >>> 1) ^^^ t
            .yield (vh, vl, __s.2.2.1.set! __s.2.2.2.2 vh, __s.2.2.2.1.set! __s.2.2.2.2 vl, __s.2.2.2.2 / 2)
          else
            .done (__s.1, __s.2.1, __s.2.2.1, __s.2.2.2.1, __s.2.2.2.2)
      r.2.2.1.size = 16 ∧ r.2.2.2.1.size = 16 ∧ r.2.2.1[0]! = 0 ∧ r.2.2.2.1[0]! = 0 := by
    intro vh0 vl0 hh0 hl0 hsh hsl hz0h hz0l
    apply loop_induction
      (inv := fun (s : UInt64 × UInt64 × Array UInt64 × Array UInt64 × Nat) =>
        s.2.2.1.size = 16 ∧ s.2.2.2.1.size = 16 ∧ s.2.2.1[0]! = 0 ∧ s.2.2.2.1[0]! = 0 ∧ s.2.2.2.2 < 16)
      (measure := fun s => s.2.2.2.2)
      (post := fun s => s.2.2.1.size = 16 ∧ s.2.2.2.1.size = 16 ∧ s.2.2.1[0]! = 0 ∧ s.2.2.2.1[0]! = 0)
    · intro ⟨vh, vl, hh, hl, i⟩ ⟨h1, h2, h3, h4, h5⟩
      dsimp only at h1 h2 h3 h4 h5 ⊢
      by_cases hi0 : i > 0
      · rw [ite_eq_left hi0]
        dsimp only
        have hne : i ≠ 0 := by omega
        have h0h : ∀ val : UInt64, (hh.set! i val)[0]! = 0 := by
          intro val
          rw [hset_eq hh i 0 val (by omega) (by omega), ite_eq_right hne, h3]
        have h0l : ∀ val : UInt64, (hl.set! i val)[0]! = 0 := by
          intro val
          rw [hset_eq hl i 0 val (by omega) (by omega), ite_eq_right hne, h4]
        exact ⟨⟨by simp [h1], by simp [h2], h0h _, h0l _, by omega⟩, by omega⟩
      · rw [ite_eq_right hi0]
        exact ⟨h1, h2, h3, h4⟩
    · exact ⟨hsh, hsl, hz0h, hz0l, show 4 < 16 by decide⟩
  unfold AesGcm.Key.init
  dsimp only [Id.run, Bind.bind, Pure.pure]
  refine ⟨aesgcm_expandKey_size key, ?_⟩
  dsimp only [AesKeyLinear]
  have hrep0 : ∀ v : UInt64, ((Array.replicate 16 (0 : UInt64)).set! 8 v)[0]! = 0 := by
    intro v
    rw [hset_eq (Array.replicate 16 (0 : UInt64)) 8 0 v (by simp) (by simp), ite_eq_right (by decide)]
    simp
  have hrep_sz : ∀ v : UInt64, ((Array.replicate 16 (0 : UInt64)).set! 8 v).size = 16 := by
    intro v; simp
  have hf := fun vh0 vl0 => hfirst vh0 vl0 _ _ (hrep_sz vh0) (hrep_sz vl0) (hrep0 vh0) (hrep0 vl0)
  exact hlin_fill _ _ (hf _ _).1 (hf _ _).2.1 (hf _ _).2.2.1 (hf _ _).2.2.2

private def mulHStep (k : AesGcm.Key) (p : UInt64 × UInt64) (nib : Nat) : UInt64 × UInt64 :=
  let rem := (p.2 &&& 15).toNat
  let zl := (p.1 <<< 60) ||| (p.2 >>> 4)
  let zh := (p.1 >>> 4) ^^^ (AesGcm.last4[rem]! <<< 48)
  (zh ^^^ k.hh[nib]!, zl ^^^ k.hl[nib]!)

private theorem aesgcm_mulH_eq_foldl (k : AesGcm.Key) (g : AesGcm.G) :
    AesGcm.mulH k g =
      let res := (List.range' 0 16 1).foldl
        (fun (p : UInt64 × UInt64) (j : Nat) =>
          let i := 15 - j
          let byte := AesGcm.byteOf g i
          let lo := (byte &&& 15).toNat
          let hi := (byte >>> 4).toNat
          let p' := if (i != 15) = true then mulHStep k p lo else p
          mulHStep k p' hi)
        (k.hh[(AesGcm.byteOf g 15 &&& 15).toNat]!, k.hl[(AesGcm.byteOf g 15 &&& 15).toNat]!)
      ⟨res.1, res.2⟩ := by
  unfold AesGcm.mulH
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_if_yield]
  have hr : ([0:16] : Std.Legacy.Range).size = 16 := rfl
  simp only [hr]
  have hbody :
      (fun (p : UInt64 × UInt64) (j : Nat) =>
        if (15 - j != 15) = true then
          let rem := (p.2 &&& 15).toNat
          let zl := (p.1 <<< 60) ||| (p.2 >>> 4)
          let zh := (p.1 >>> 4) ^^^ (AesGcm.last4[rem]! <<< 48)
          let zh1 := zh ^^^ k.hh[(AesGcm.byteOf g (15 - j) &&& 15).toNat]!
          let zl1 := zl ^^^ k.hl[(AesGcm.byteOf g (15 - j) &&& 15).toNat]!
          let rem2 := (zl1 &&& 15).toNat
          let zl2 := (zh1 <<< 60) ||| (zl1 >>> 4)
          let zh2 := (zh1 >>> 4) ^^^ (AesGcm.last4[rem2]! <<< 48)
          (zh2 ^^^ k.hh[(AesGcm.byteOf g (15 - j) >>> 4).toNat]!,
           zl2 ^^^ k.hl[(AesGcm.byteOf g (15 - j) >>> 4).toNat]!)
        else
          let rem2 := (p.2 &&& 15).toNat
          let zl2 := (p.1 <<< 60) ||| (p.2 >>> 4)
          let zh2 := (p.1 >>> 4) ^^^ (AesGcm.last4[rem2]! <<< 48)
          (zh2 ^^^ k.hh[(AesGcm.byteOf g (15 - j) >>> 4).toNat]!,
           zl2 ^^^ k.hl[(AesGcm.byteOf g (15 - j) >>> 4).toNat]!)) =
      (fun (p : UInt64 × UInt64) (j : Nat) =>
        let i := 15 - j
        let byte := AesGcm.byteOf g i
        let lo := (byte &&& 15).toNat
        let hi := (byte >>> 4).toNat
        let p' := if (i != 15) = true then mulHStep k p lo else p
        mulHStep k p' hi) := by
    funext p j
    by_cases h15 : (15 - j != 15) = true
    · simp only [ite_eq_left h15, mulHStep]
    · simp only [ite_eq_right h15, mulHStep]
  have hpair := congrArg (fun f => (List.range' 0 16 1).foldl f
    (k.hh[(AesGcm.byteOf g 15 &&& 15).toNat]!, k.hl[(AesGcm.byteOf g 15 &&& 15).toNat]!)) hbody
  have h1 := congrArg Prod.fst hpair
  have h2 := congrArg Prod.snd hpair
  exact congrArg (fun x => AesGcm.G.mk x _) h1 |>.trans (congrArg (AesGcm.G.mk _) h2)

/-- GHASH multiplication by `H` fixes zero (`mulH k ⟨0, 0⟩ = ⟨0, 0⟩`) whenever `k` has a linear table. -/
theorem aesgcm_mulH_zero (k : AesGcm.Key) (hk : AesKeyLinear k) :
    AesGcm.mulH k ⟨0, 0⟩ = ⟨0, 0⟩ := by
  rw [aesgcm_mulH_eq_foldl]
  have hbyte0 : ∀ i : Nat, AesGcm.byteOf ⟨0, 0⟩ i = 0 := by
    intro i
    unfold AesGcm.byteOf
    have h0shr : ∀ n : UInt64, ((0 : UInt64) >>> n &&& 255) = 0 := by
      intro n
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp
    split <;> exact h0shr _
  have hlo0 : ((0 : UInt64) &&& 15).toNat = 0 := by decide
  have hhi0 : ((0 : UInt64) >>> 4).toNat = 0 := by decide
  have hstep0 : mulHStep k (0, 0) 0 = (0, 0) := by
    unfold mulHStep
    have hlast0 : AesGcm.last4[0]! = 0 := aesgcm_last4_linear.2.1
    simp only [hlo0, hlast0, hk.2.2.1, hk.2.2.2.1]
    decide
  let stepFn := fun (p : UInt64 × UInt64) (j : Nat) =>
    let i := 15 - j
    let byte := AesGcm.byteOf ⟨0, 0⟩ i
    let lo := (byte &&& 15).toNat
    let hi := (byte >>> 4).toNat
    let p' := if (i != 15) = true then mulHStep k p lo else p
    mulHStep k p' hi
  have hstep_zero : ∀ j, stepFn (0, 0) j = (0, 0) := by
    intro j
    dsimp only [stepFn]
    rw [hbyte0 (15 - j), hlo0, hhi0]
    split <;> simp only [hstep0]
  have hfold : ∀ (l : List Nat), l.foldl stepFn (0, 0) = (0, 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons j js ih =>
      rw [List.foldl_cons, hstep_zero j, ih]
  dsimp only
  simp only [hbyte0 15, hlo0, hk.2.2.1, hk.2.2.2.1]
  change AesGcm.G.mk ((List.range' 0 16 1).foldl stepFn (0, 0)).1 ((List.range' 0 16 1).foldl stepFn (0, 0)).2 = _
  rw [hfold]

/-- Full GF(2^128) XOR-linearity of GHASH multiplication:
`mulH k (x ⊕ y) = mulH k x ⊕ mulH k y` for every valid AES-GCM key `k` and all 128-bit blocks `x, y`. -/
theorem aesgcm_mulH_xor (k : AesGcm.Key) (hk : AesKeyLinear k) (x y : AesGcm.G) :
    AesGcm.mulH k ⟨x.hi ^^^ y.hi, x.lo ^^^ y.lo⟩ =
      ⟨(AesGcm.mulH k x).hi ^^^ (AesGcm.mulH k y).hi,
       (AesGcm.mulH k x).lo ^^^ (AesGcm.mulH k y).lo⟩ := by
  have hshl_xor : ∀ (a b n : UInt64), (a ^^^ b) <<< n = (a <<< n) ^^^ (b <<< n) := by
    intro a b n
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_xor, BitVec.shiftLeft_eq',
               BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    cases (decide (i < (n.toBitVec % (64 : BitVec 64)).toNat)) <;> simp
  have hshr_xor : ∀ (a b n : UInt64), (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
    intro a b n
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_xor, BitVec.ushiftRight_eq',
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  have hand_xor : ∀ (a b m : UInt64), (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
    intro a b m
    apply UInt64.eq_of_toBitVec_eq; ext i hi
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getElem_and, BitVec.getElem_xor]
    cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases m.toBitVec[i] <;> rfl
  have hor_shift_xor : ∀ (a1 a2 b1 b2 : UInt64),
      (((a1 ^^^ a2) <<< 60) ||| ((b1 ^^^ b2) >>> 4)) =
        ((a1 <<< 60) ||| (b1 >>> 4)) ^^^ ((a2 <<< 60) ||| (b2 >>> 4)) := by
    intro a1 a2 b1 b2
    have h60 : ((60 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 60 := by decide
    have h4 : ((4 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 4 := by decide
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
               BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', h60, h4,
               BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
               hi, decide_true, Bool.true_and]
    by_cases h60i : i < 60
    · simp [h60i]
    · have hge64 : 64 ≤ 4 + i := by omega
      simp [h60i, BitVec.getLsbD_of_ge _ _ hge64]
  have htoNat_xor : ∀ (a b : UInt64), (a ^^^ b).toNat = a.toNat ^^^ b.toNat := by
    intro a b; rfl
  have hlt16 : ∀ (u : UInt64), (u &&& 15).toNat < 16 := by
    intro u
    have : (u &&& 15).toNat ≤ (15 : UInt64).toNat := Nat.and_le_right
    exact Nat.lt_of_le_of_lt this (by decide)
  have hhi_lt16 : ∀ (u : UInt64), ((u &&& 255) >>> 4).toNat < 16 := by
    intro u
    rw [UInt64.toNat_shiftRight]
    have h4 : (4 : UInt64).toNat % 64 = 4 := by decide
    rw [h4, Nat.shiftRight_eq_div_pow]
    have hle : (u &&& 255).toNat ≤ 255 := Nat.and_le_right
    omega
  have hbyte_xor : ∀ i,
      AesGcm.byteOf ⟨x.hi ^^^ y.hi, x.lo ^^^ y.lo⟩ i = AesGcm.byteOf x i ^^^ AesGcm.byteOf y i := by
    intro i
    unfold AesGcm.byteOf
    split <;> rw [hshr_xor, hand_xor]
  have hstep_lin : ∀ (p1 p2 : UInt64 × UInt64) (nib1 nib2 : Nat),
      nib1 < 16 → nib2 < 16 →
      mulHStep k (p1.1 ^^^ p2.1, p1.2 ^^^ p2.2) (nib1 ^^^ nib2) =
        ((mulHStep k p1 nib1).1 ^^^ (mulHStep k p2 nib2).1,
         (mulHStep k p1 nib1).2 ^^^ (mulHStep k p2 nib2).2) := by
    intro ⟨zh1, zl1⟩ ⟨zh2, zl2⟩ nib1 nib2 hn1 hn2
    unfold mulHStep
    dsimp only
    rw [hand_xor, htoNat_xor,
        aesgcm_last4_linear.2.2 ⟨(zl1 &&& 15).toNat, hlt16 zl1⟩ ⟨(zl2 &&& 15).toNat, hlt16 zl2⟩,
        hshr_xor, hshl_xor, (hk.2.2.2.2 nib1 nib2 hn1 hn2).1, (hk.2.2.2.2 nib1 nib2 hn1 hn2).2,
        hor_shift_xor]
    refine Prod.ext ?_ ?_
    · apply UInt64.eq_of_toBitVec_eq; ext i hi
      simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
      generalize (zh1 >>> 4).toBitVec[i] = a1; generalize (zh2 >>> 4).toBitVec[i] = a2
      generalize (AesGcm.last4[(zl1 &&& 15).toNat]! <<< 48).toBitVec[i] = b1
      generalize (AesGcm.last4[(zl2 &&& 15).toNat]! <<< 48).toBitVec[i] = b2
      generalize k.hh[nib1]!.toBitVec[i] = c1; generalize k.hh[nib2]!.toBitVec[i] = c2
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · apply UInt64.eq_of_toBitVec_eq; ext i hi
      simp only [UInt64.toBitVec_xor, BitVec.getElem_xor]
      generalize ((zh1 <<< 60) ||| (zl1 >>> 4)).toBitVec[i] = a1
      generalize ((zh2 <<< 60) ||| (zl2 >>> 4)).toBitVec[i] = a2
      generalize k.hl[nib1]!.toBitVec[i] = b1; generalize k.hl[nib2]!.toBitVec[i] = b2
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  rw [aesgcm_mulH_eq_foldl k ⟨x.hi ^^^ y.hi, x.lo ^^^ y.lo⟩,
      aesgcm_mulH_eq_foldl k x, aesgcm_mulH_eq_foldl k y]
  dsimp only
  have hinit :
      (k.hh[(AesGcm.byteOf ⟨x.hi ^^^ y.hi, x.lo ^^^ y.lo⟩ 15 &&& 15).toNat]!,
       k.hl[(AesGcm.byteOf ⟨x.hi ^^^ y.hi, x.lo ^^^ y.lo⟩ 15 &&& 15).toNat]!) =
      (k.hh[(AesGcm.byteOf x 15 &&& 15).toNat]! ^^^ k.hh[(AesGcm.byteOf y 15 &&& 15).toNat]!,
       k.hl[(AesGcm.byteOf x 15 &&& 15).toNat]! ^^^ k.hl[(AesGcm.byteOf y 15 &&& 15).toNat]!) := by
    rw [hbyte_xor 15, hand_xor, htoNat_xor]
    exact Prod.ext (hk.2.2.2.2 _ _ (hlt16 _) (hlt16 _)).1 (hk.2.2.2.2 _ _ (hlt16 _) (hlt16 _)).2
  let body := fun (g : AesGcm.G) (p : UInt64 × UInt64) (j : Nat) =>
    let i := 15 - j
    let byte := AesGcm.byteOf g i
    let lo := (byte &&& 15).toNat
    let hi := (byte >>> 4).toNat
    let p' := if (i != 15) = true then mulHStep k p lo else p
    mulHStep k p' hi
  have hfold : ∀ (l : List Nat) (p1 p2 : UInt64 × UInt64),
      l.foldl (body ⟨x.hi ^^^ y.hi, x.lo ^^^ y.lo⟩) (p1.1 ^^^ p2.1, p1.2 ^^^ p2.2) =
        ((l.foldl (body x) p1).1 ^^^ (l.foldl (body y) p2).1,
         (l.foldl (body x) p1).2 ^^^ (l.foldl (body y) p2).2) := by
    intro l
    induction l with
    | nil => intro p1 p2; rfl
    | cons j js ih =>
      intro p1 p2
      simp only [List.foldl_cons, body]
      have hlo_eq : (AesGcm.byteOf ⟨x.hi ^^^ y.hi, x.lo ^^^ y.lo⟩ (15 - j) &&& 15).toNat =
          (AesGcm.byteOf x (15 - j) &&& 15).toNat ^^^ (AesGcm.byteOf y (15 - j) &&& 15).toNat := by
        rw [hbyte_xor, hand_xor, htoNat_xor]
      have hhi_eq : (AesGcm.byteOf ⟨x.hi ^^^ y.hi, x.lo ^^^ y.lo⟩ (15 - j) >>> 4).toNat =
          (AesGcm.byteOf x (15 - j) >>> 4).toNat ^^^ (AesGcm.byteOf y (15 - j) >>> 4).toNat := by
        rw [hbyte_xor, hshr_xor, htoNat_xor]
      have hhi_bound : ∀ g : AesGcm.G, (AesGcm.byteOf g (15 - j) >>> 4).toNat < 16 := by
        intro g; unfold AesGcm.byteOf; split <;> exact hhi_lt16 _
      have hmid :
          (if (15 - j != 15) = true then
             mulHStep k (p1.1 ^^^ p2.1, p1.2 ^^^ p2.2) (AesGcm.byteOf ⟨x.hi ^^^ y.hi, x.lo ^^^ y.lo⟩ (15 - j) &&& 15).toNat
           else (p1.1 ^^^ p2.1, p1.2 ^^^ p2.2)) =
          ((if (15 - j != 15) = true then mulHStep k p1 (AesGcm.byteOf x (15 - j) &&& 15).toNat else p1).1 ^^^
           (if (15 - j != 15) = true then mulHStep k p2 (AesGcm.byteOf y (15 - j) &&& 15).toNat else p2).1,
           (if (15 - j != 15) = true then mulHStep k p1 (AesGcm.byteOf x (15 - j) &&& 15).toNat else p1).2 ^^^
           (if (15 - j != 15) = true then mulHStep k p2 (AesGcm.byteOf y (15 - j) &&& 15).toNat else p2).2) := by
        by_cases h15 : (15 - j != 15) = true
        · simp only [ite_eq_left h15, hlo_eq]
          exact hstep_lin p1 p2 _ _ (hlt16 _) (hlt16 _)
        · simp only [ite_eq_right h15]
      rw [hmid, hhi_eq, hstep_lin _ _ _ _ (hhi_bound x) (hhi_bound y)]
      exact ih _ _
  have hres := hfold (List.range' 0 16 1)
    (k.hh[(AesGcm.byteOf x 15 &&& 15).toNat]!, k.hl[(AesGcm.byteOf x 15 &&& 15).toNat]!)
    (k.hh[(AesGcm.byteOf y 15 &&& 15).toNat]!, k.hl[(AesGcm.byteOf y 15 &&& 15).toNat]!)
  change AesGcm.G.mk ((List.range' 0 16 1).foldl (body _) _).1 ((List.range' 0 16 1).foldl (body _) _).2 =
         AesGcm.G.mk (((List.range' 0 16 1).foldl (body x) _).1 ^^^ ((List.range' 0 16 1).foldl (body y) _).1)
                     (((List.range' 0 16 1).foldl (body x) _).2 ^^^ ((List.range' 0 16 1).foldl (body y) _).2)
  rw [hinit, hres]

/-- `AesGcm.gToBytes` always serializes a 128-bit GHASH element to 16 bytes. -/
theorem aesgcm_gToBytes_size (x : AesGcm.G) : (AesGcm.gToBytes x).size = 16 := by
  simp [AesGcm.gToBytes, AesGcm.push64be, AesGcm.push32be, ByteArray.size_push, byteArray_emptyWithCapacity_size]

/-- Complete functional specification of `AesGcm.ctrXorSoft`:
preserves exact byte length and XORs byte `i` with AES-CTR keystream block `ctr + i / 16`. -/
theorem aesgcm_ctrXorSoft_spec (rk : Array UInt32) (iv : ByteArray) (ctr : UInt32) (data : ByteArray) :
    (AesGcm.ctrXorSoft rk iv ctr data).size = data.size ∧
    ∀ i (hi : i < data.size),
      (AesGcm.ctrXorSoft rk iv ctr data)[i]! =
        data[i] ^^^
          (AesGcm.blockBytes (AesGcm.encryptBlock rk
            ⟨AesGcm.be32 iv 0, AesGcm.be32 iv 4, AesGcm.be32 iv 8, ctr + (i / 16).toUInt32⟩))[i % 16]! := by
  unfold AesGcm.ctrXorSoft
  dsimp only [Id.run, Bind.bind, Pure.pure]
  let w0 := AesGcm.be32 iv 0
  let w1 := AesGcm.be32 iv 4
  let w2 := AesGcm.be32 iv 8
  apply loop_induction
    (inv := fun (s : ByteArray × UInt32 × Nat) =>
      s.1.size = s.2.2 ∧ s.2.2 ≤ data.size ∧
      (s.2.2 < data.size → s.2.2 % 16 = 0) ∧
      (s.2.2 < data.size → s.2.1 = ctr + (s.2.2 / 16).toUInt32) ∧
      ∀ i, i < s.2.2 →
        s.1[i]! = data[i]! ^^^
          (AesGcm.blockBytes (AesGcm.encryptBlock rk ⟨w0, w1, w2, ctr + (i / 16).toUInt32⟩))[i % 16]!)
    (measure := fun (s : ByteArray × UInt32 × Nat) => data.size - s.2.2)
    (post := fun (s : ByteArray × UInt32 × Nat) =>
      s.1.size = data.size ∧
      ∀ i (hi : i < data.size),
        s.1[i]! = data[i] ^^^
          (AesGcm.blockBytes (AesGcm.encryptBlock rk ⟨w0, w1, w2, ctr + (i / 16).toUInt32⟩))[i % 16]!)
  · intro ⟨out, c, off⟩ ⟨hsz, hle, hmod, hctr, hprev⟩
    dsimp only at hsz hle hmod hctr hprev ⊢
    by_cases hlt : off < data.size
    · rw [ite_eq_left hlt]
      dsimp only
      have hoff_mod : off % 16 = 0 := hmod hlt
      have hoff_ctr : c = ctr + (off / 16).toUInt32 := hctr hlt
      let take := if data.size - off < 16 then data.size - off else 16
      let ks := AesGcm.blockBytes (AesGcm.encryptBlock rk ⟨w0, w1, w2, c⟩)
      have htake_pos : 0 < take := by simp only [take]; split <;> omega
      have htake_le : off + take ≤ data.size := by simp only [take]; split <;> omega
      have htake_le16 : take ≤ 16 := by simp only [take]; split <;> omega
      have hrange_sz : ([0:take] : Std.Legacy.Range).size = take := by
        simp [Std.Legacy.Range.size]
      have hfold_eq :
          forIn (m := Id) [0:take] out (fun i acc => .yield (acc.push (data[off + i]! ^^^ ks[i]!))) =
          (List.range' 0 take 1).foldl (fun acc i => acc.push (data[off + i]! ^^^ ks[i]!)) out := by
        rw [range_forIn_yield, hrange_sz]
      have hsz' : ((List.range' 0 take 1).foldl (fun acc i => acc.push (data[off + i]! ^^^ ks[i]!)) out).size =
          off + take := by
        have hf := foldl_size_add (List.range' 0 take 1) out
          (fun acc i => acc.push (data[off + i]! ^^^ ks[i]!)) 1 (fun _ _ => ByteArray.size_push)
        simp only [List.length_range', Nat.mul_one] at hf
        omega
      refine ⟨⟨?_, by omega, ?_, ?_, ?_⟩, by omega⟩
      · rw [hfold_eq, hsz']
      · intro hlt2
        have htake16 : take = 16 := by
          by_cases hc : data.size - off < 16
          · rw [ite_eq_left hc] at hlt2; omega
          · dsimp only [take]; rw [ite_eq_right hc]
        omega
      · intro hlt2
        have htake16 : take = 16 := by
          by_cases hc : data.size - off < 16
          · rw [ite_eq_left hc] at hlt2; omega
          · dsimp only [take]; rw [ite_eq_right hc]
        have hdiv : (off + take) / 16 = off / 16 + 1 := by omega
        rw [hdiv, hoff_ctr]
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp [Nat.add_assoc]
      · intro i hi
        rw [hfold_eq]
        have hi' : i < ((List.range' 0 take 1).foldl (fun acc j => acc.push (data[off + j]! ^^^ ks[j]!)) out).size := by
          rw [hsz']; exact hi
        rw [byteArray_getElem!_eq_getElem _ _ hi']
        rw [foldl_push_index (f := fun j => data[off + j]! ^^^ ks[j]!) take 0 out i hi']
        by_cases hio : i < out.size
        · rw [dite_eq_left hio, ← byteArray_getElem!_eq_getElem _ _ hio]
          exact hprev i (by omega)
        · rw [dite_eq_right hio]
          have hsub_lt : i - off < 16 := by omega
          have hdiv_eq : i / 16 = off / 16 := by omega
          have hmod_eq : i % 16 = i - off := by omega
          have hidx_eq : off + (0 + (i - out.size)) = i := by omega
          have hsub_eq : 0 + (i - out.size) = i % 16 := by omega
          rw [hidx_eq, hsub_eq]
          simp only [ks, hoff_ctr, hdiv_eq]
    · rw [ite_eq_right hlt]
      dsimp only
      have hoff_eq : off = data.size := by omega
      refine ⟨by omega, fun i hi => ?_⟩
      rw [← byteArray_getElem!_eq_getElem data i hi]
      exact hprev i (by omega)
  · refine ⟨by simp [byteArray_emptyWithCapacity_size], Nat.zero_le _, fun _ => rfl, ?_, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    intro _; simp

/-- `AesGcm.ctrXorSoft` preserves exact length. -/
theorem aesgcm_ctrXorSoft_size (rk : Array UInt32) (iv : ByteArray) (ctr : UInt32) (data : ByteArray) :
    (AesGcm.ctrXorSoft rk iv ctr data).size = data.size :=
  (aesgcm_ctrXorSoft_spec rk iv ctr data).1

/-- AES-128-CTR stream involution: encrypting twice with the same round keys, IV, and counter
recovers the EXACT plaintext. -/
theorem aesgcm_ctrXorSoft_involution (rk : Array UInt32) (iv : ByteArray) (ctr : UInt32) (data : ByteArray) :
    AesGcm.ctrXorSoft rk iv ctr (AesGcm.ctrXorSoft rk iv ctr data) = data := by
  have h1 := aesgcm_ctrXorSoft_spec rk iv ctr data
  have h2 := aesgcm_ctrXorSoft_spec rk iv ctr (AesGcm.ctrXorSoft rk iv ctr data)
  apply byteArray_ext_getElem (by rw [h2.1, h1.1])
  intro i hi
  have hi_data : i < data.size := by rw [h2.1, h1.1] at hi; exact hi
  have hi_ct : i < (AesGcm.ctrXorSoft rk iv ctr data).size := by rw [h1.1]; exact hi_data
  rw [← byteArray_getElem!_eq_getElem _ i hi, h2.2 i hi_ct,
      ← byteArray_getElem!_eq_getElem _ i hi_ct, h1.2 i hi_data, u8_xor_cancel_right]

/-- `AesGcm.ctrXor` preserves length and is an involution. -/
theorem aesgcm_ctrXor_involution (rk : Array UInt32) (iv : ByteArray) (ctr : UInt32) (data : ByteArray) :
    (AesGcm.ctrXor rk iv ctr data).size = data.size ∧
    AesGcm.ctrXor rk iv ctr (AesGcm.ctrXor rk iv ctr data) = data := by
  have ha : Fast.a64 = false := rfl
  simp only [AesGcm.ctrXor, ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact ⟨aesgcm_ctrXorSoft_size rk iv ctr data, aesgcm_ctrXorSoft_involution rk iv ctr data⟩

/-- Exact AES-128-GCM tag length: `AesGcm.tagSoft` and `AesGcm.tag` ALWAYS output 16 bytes. -/
theorem aesgcm_tagSoft_size (k : AesGcm.Key) (iv aad ct : ByteArray) :
    (AesGcm.tagSoft k iv aad ct).size = 16 := by
  unfold AesGcm.tagSoft
  rw [aesgcm_ctrXorSoft_size]
  simp [AesGcm.push64be, AesGcm.push32be, ByteArray.size_push, byteArray_emptyWithCapacity_size]

theorem aesgcm_tag_size (k : AesGcm.Key) (iv aad ct : ByteArray) :
    (AesGcm.tag k iv aad ct).size = 16 := by
  have ha : Fast.a64 = false := rfl
  simp only [AesGcm.tag, ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact aesgcm_tagSoft_size k iv aad ct

/-- Exact AES-128-GCM ciphertext+tag sizing: `pt.size + 16` bytes. -/
theorem aesgcm_encrypt_size (k : AesGcm.Key) (iv aad pt : ByteArray) :
    (AesGcm.encrypt k iv aad pt).size = pt.size + 16 := by
  have ha : Fast.a64 = false := rfl
  simp only [AesGcm.encrypt, ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, AesGcm.encryptSoft]
  rw [ByteArray.size_append, aesgcm_ctrXorSoft_size, aesgcm_tagSoft_size]

private theorem tag16_eq_iff (want ct : ByteArray) (hw : want.size = 16) (hc : 16 ≤ ct.size) :
    ((Id.run (forIn (m := Id) [0:16] (0 : UInt8) fun i acc =>
      .yield (acc ||| (want[i]! ^^^ ct[ct.size - 16 + i]!)))) == 0) = true ↔
    want = ct.extract (ct.size - 16) ct.size := by
  dsimp only [Id.run]
  rw [range_forIn_yield, beq_iff_eq]
  have hfold : ∀ (n : Nat) (hn : n ≤ 16) (acc : UInt8),
      ((List.range' 0 n 1).foldl (fun c i => c ||| (want[i]! ^^^ ct[ct.size - 16 + i]!)) acc = 0) ↔
      (acc = 0 ∧ ∀ i (hi : i < n), want[i]'(by omega) = ct[ct.size - 16 + i]'(by omega)) := by
    intro n
    induction n with
    | zero => intro _ acc; simp
    | succ n ih =>
      intro hn acc
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil, u8_or_eq_zero_iff,
          ih (by omega) acc, u8_xor_eq_zero_iff,
          byteArray_getElem!_eq_getElem want n (by omega),
          byteArray_getElem!_eq_getElem ct (ct.size - 16 + n) (by omega)]
      constructor
      · rintro ⟨⟨hacc, hall⟩, hlast⟩
        refine ⟨hacc, fun i hi => ?_⟩
        by_cases hin : i < n
        · exact hall i hin
        · have : i = n := by omega
          subst this; exact hlast
      · rintro ⟨hacc, hall⟩
        exact ⟨⟨hacc, fun i hi => hall i (by omega)⟩, hall n (by omega)⟩
  have hr : ([0:16] : Std.Legacy.Range).size = 16 := rfl
  simp only [hr]
  rw [hfold 16 (Nat.le_refl 16) 0]
  have hext_sz : (ct.extract (ct.size - 16) ct.size).size = 16 := by
    rw [ByteArray.size_extract]; omega
  constructor
  · rintro ⟨_, hall⟩
    refine byteArray_ext_getElem (by omega) ?_
    intro i hi
    have hi16 : i < 16 := by omega
    rw [ByteArray.getElem_extract (by omega)]
    exact hall i hi16
  · intro heq
    refine ⟨rfl, fun i hi => ?_⟩
    have hiw : i < want.size := by omega
    have hie : i < (ct.extract (ct.size - 16) ct.size).size := by omega
    have h1 := congrArg (fun b => b[i]!) heq
    rw [byteArray_getElem!_eq_getElem want i hiw,
        byteArray_getElem!_eq_getElem _ i hie,
        ByteArray.getElem_extract hie] at h1
    exact h1

/-- Full AES-128-GCM AEAD seal/open round-trip:
`AesGcm.decrypt k iv aad (AesGcm.encrypt k iv aad pt) = some pt` for ALL keys, IVs, AAD, and plaintexts. -/
theorem aesgcm_decrypt_encrypt (k : AesGcm.Key) (iv aad pt : ByteArray) :
    AesGcm.decrypt k iv aad (AesGcm.encrypt k iv aad pt) = some pt := by
  have ha : Fast.a64 = false := rfl
  unfold AesGcm.decrypt AesGcm.encrypt AesGcm.encryptSoft
  simp only [ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Id.run, Bind.bind, Pure.pure]
  let ct := AesGcm.ctrXorSoft k.rk iv 2 pt
  let tg := AesGcm.tagSoft k iv aad ct
  have hct_sz : ct.size = pt.size := aesgcm_ctrXorSoft_size k.rk iv 2 pt
  have htg_sz : tg.size = 16 := aesgcm_tagSoft_size k iv aad ct
  have htot : (ct ++ tg).size = ct.size + 16 := by rw [ByteArray.size_append, htg_sz]
  have hnotlt : ¬ ((ct ++ tg).size < 16) := by omega
  rw [ite_eq_right hnotlt]
  have hsub : (ct ++ tg).size - 16 = ct.size := by omega
  have hbody : (ct ++ tg).extract 0 ((ct ++ tg).size - 16) = ct := by
    rw [hsub]; exact byteArray_extract_append_left ct tg
  have htag_ext : (ct ++ tg).extract ((ct ++ tg).size - 16) (ct ++ tg).size = tg := by
    rw [hsub, htot, ← htg_sz]; exact byteArray_extract_append_right ct tg
  have hcheck :
      ((Id.run (forIn (m := Id) [0:16] (0 : UInt8) fun i acc =>
        .yield (acc ||| ((AesGcm.tagSoft k iv aad ((ct ++ tg).extract 0 ((ct ++ tg).size - 16)))[i]! ^^^
          (ct ++ tg)[(ct ++ tg).size - 16 + i]!)))) == 0) = true := by
    rw [tag16_eq_iff _ (ct ++ tg) (aesgcm_tagSoft_size _ _ _ _) (by omega), hbody, htag_ext]
  have hnz : ¬ ((Id.run (forIn (m := Id) [0:16] (0 : UInt8) fun i acc =>
        .yield (acc ||| ((AesGcm.tagSoft k iv aad ((ct ++ tg).extract 0 ((ct ++ tg).size - 16)))[i]! ^^^
          (ct ++ tg)[(ct ++ tg).size - 16 + i]!)))) != 0) = true := by
    simp only [bne, hcheck, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  change (if ((Id.run (forIn (m := Id) [0:16] (0 : UInt8) fun i acc =>
        .yield (acc ||| ((AesGcm.tagSoft k iv aad ((ct ++ tg).extract 0 ((ct ++ tg).size - 16)))[i]! ^^^
          (ct ++ tg)[(ct ++ tg).size - 16 + i]!)))) != 0) = true
    then none else some (AesGcm.ctrXorSoft k.rk iv 2 ((ct ++ tg).extract 0 ((ct ++ tg).size - 16)))) = some pt
  rw [ite_eq_right hnz, hbody]
  exact congrArg some (aesgcm_ctrXorSoft_involution k.rk iv 2 pt)

/-- Any ciphertext shorter than 16 bytes is rejected by `AesGcm.decrypt`. -/
theorem aesgcm_decrypt_short_none (k : AesGcm.Key) (iv aad ct : ByteArray) (h : ct.size < 16) :
    AesGcm.decrypt k iv aad ct = none := by
  unfold AesGcm.decrypt
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [ite_eq_left h]

/-- Tag-mismatch rejection: ANY mismatch between the received 16-byte GCM tag and the recomputed
tag forces `AesGcm.decrypt` to return `none`. -/
theorem aesgcm_decrypt_tag_mismatch_none (k : AesGcm.Key) (iv aad ct : ByteArray)
    (hmis : ct.extract (ct.size - 16) ct.size ≠
      AesGcm.tag k iv aad (ct.extract 0 (ct.size - 16))) :
    AesGcm.decrypt k iv aad ct = none := by
  have ha : Fast.a64 = false := rfl
  unfold AesGcm.decrypt
  simp only [ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Id.run, Bind.bind, Pure.pure]
  by_cases hlt : ct.size < 16
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    have hmis' : AesGcm.tagSoft k iv aad (ct.extract 0 (ct.size - 16)) ≠
        ct.extract (ct.size - 16) ct.size := by
      have ht : AesGcm.tag k iv aad (ct.extract 0 (ct.size - 16)) =
          AesGcm.tagSoft k iv aad (ct.extract 0 (ct.size - 16)) := by
        simp [AesGcm.tag, ha]
      rw [ht] at hmis
      exact fun h => hmis h.symm
    have hnotzero :
        ¬ ((Id.run (forIn (m := Id) [0:16] (0 : UInt8) fun i acc =>
          .yield (acc ||| ((AesGcm.tagSoft k iv aad (ct.extract 0 (ct.size - 16)))[i]! ^^^
            ct[ct.size - 16 + i]!)))) == 0) = true := by
      rw [tag16_eq_iff _ ct (aesgcm_tagSoft_size _ _ _ _) (by omega)]
      exact hmis'
    have hne_true :
        ((Id.run (forIn (m := Id) [0:16] (0 : UInt8) fun i acc =>
          .yield (acc ||| ((AesGcm.tagSoft k iv aad (ct.extract 0 (ct.size - 16)))[i]! ^^^
            ct[ct.size - 16 + i]!)))) != 0) = true := by
      simp only [bne]
      cases h : ((Id.run (forIn (m := Id) [0:16] (0 : UInt8) fun i acc =>
          .yield (acc ||| ((AesGcm.tagSoft k iv aad (ct.extract 0 (ct.size - 16)))[i]! ^^^
            ct[ct.size - 16 + i]!)))) == 0)
      · rfl
      · exact absurd h hnotzero
    change (if ((Id.run (forIn (m := Id) [0:16] (0 : UInt8) fun i acc =>
          .yield (acc ||| ((AesGcm.tagSoft k iv aad (ct.extract 0 (ct.size - 16)))[i]! ^^^
            ct[ct.size - 16 + i]!)))) != 0) = true
      then none else some (AesGcm.ctrXorSoft k.rk iv 2 (ct.extract 0 (ct.size - 16)))) = none
    rw [ite_eq_left hne_true]

/-- AES-128-GCM tag non-malleability: flipping ANY nonzero byte mask `delta ≠ 0` in ANY byte
`j < 16` of the GCM tag of `AesGcm.encrypt k iv aad pt` STRICTLY causes decryption to fail (`none`). -/
theorem aesgcm_decrypt_tag_bitflip_none (k : AesGcm.Key) (iv aad pt : ByteArray)
    (j : Nat) (hj : j < 16) (delta : UInt8) (hdelta : delta ≠ 0) :
    let c := AesGcm.encrypt k iv aad pt
    AesGcm.decrypt k iv aad (c.set! (pt.size + j) (c[pt.size + j]! ^^^ delta)) = none := by
  dsimp only
  have ha : Fast.a64 = false := rfl
  let c := AesGcm.encrypt k iv aad pt
  let c' := c.set! (pt.size + j) (c[pt.size + j]! ^^^ delta)
  have hc_sz : c.size = pt.size + 16 := aesgcm_encrypt_size k iv aad pt
  have hc'_sz : c'.size = pt.size + 16 := by rw [ByteArray.size_set!, hc_sz]
  apply aesgcm_decrypt_tag_mismatch_none
  have hct_sz : (AesGcm.ctrXorSoft k.rk iv 2 pt).size = pt.size := aesgcm_ctrXorSoft_size _ _ _ _
  have hc_eq : c = AesGcm.ctrXorSoft k.rk iv 2 pt ++ AesGcm.tagSoft k iv aad (AesGcm.ctrXorSoft k.rk iv 2 pt) := by
    simp [c, AesGcm.encrypt, ha, AesGcm.encryptSoft]
  have hbody_eq : c'.extract 0 (c'.size - 16) = AesGcm.ctrXorSoft k.rk iv 2 pt := by
    refine byteArray_ext_getElem (by rw [ByteArray.size_extract, hc'_sz, hct_sz]; omega) ?_
    intro i hi
    have hip : i < pt.size := by rw [ByteArray.size_extract, hc'_sz] at hi; omega
    rw [ByteArray.getElem_extract hi]
    have hpos : pt.size + j < c.size := by omega
    have hne : pt.size + j ≠ 0 + i := by omega
    have hi_c : i < c.size := by omega
    have hi_c0 : 0 + i < c.size := by omega
    change (c.set! (pt.size + j) (c[pt.size + j]! ^^^ delta))[0 + i]'(by rw [ByteArray.size_set!]; exact hi_c0) = _
    rw [ByteArray.getElem_set! c (pt.size + j) (0 + i) _ hpos hi_c0, ite_eq_right hne]
    simp only [Nat.zero_add]
    have hget_c : c[i]! = (AesGcm.ctrXorSoft k.rk iv 2 pt)[i]! := by
      rw [hc_eq, byteArray_getElem!_eq_getElem _ i (by rw [← hc_eq]; exact hi_c),
          byteArray_getElem!_eq_getElem _ i (by omega)]
      exact byteArray_getElem_append_left _ _ i (by omega)
    rw [← byteArray_getElem!_eq_getElem c i hi_c, hget_c, byteArray_getElem!_eq_getElem _ i (by omega)]
  rw [hbody_eq]
  have htag_eq_soft : AesGcm.tag k iv aad (AesGcm.ctrXorSoft k.rk iv 2 pt) =
      AesGcm.tagSoft k iv aad (AesGcm.ctrXorSoft k.rk iv 2 pt) := by
    simp [AesGcm.tag, ha]
  rw [htag_eq_soft]
  intro htag_eq
  have hidx_tag : j < (c'.extract (c'.size - 16) c'.size).size := by
    rw [ByteArray.size_extract, hc'_sz]; omega
  have hidx_rhs : j < (AesGcm.tagSoft k iv aad (AesGcm.ctrXorSoft k.rk iv 2 pt)).size := by
    rw [aesgcm_tagSoft_size]; exact hj
  have hbyte : (c'.extract (c'.size - 16) c'.size)[j]'hidx_tag =
      (AesGcm.tagSoft k iv aad (AesGcm.ctrXorSoft k.rk iv 2 pt))[j]'hidx_rhs := by
    have := congrArg (fun b => b[j]!) htag_eq
    rw [byteArray_getElem!_eq_getElem _ j hidx_tag, byteArray_getElem!_eq_getElem _ j hidx_rhs] at this
    exact this
  rw [ByteArray.getElem_extract hidx_tag] at hbyte
  have hpos : pt.size + j < c.size := by omega
  have hget_lhs : c'[c'.size - 16 + j]'(by omega) = c[pt.size + j]! ^^^ delta := by
    have h1 : c'[c'.size - 16 + j]'(by omega) = c'[pt.size + j]'(by rw [hc'_sz]; omega) := by
      congr 1; omega
    rw [h1]
    change (c.set! (pt.size + j) (c[pt.size + j]! ^^^ delta))[pt.size + j]'(by rw [ByteArray.size_set!]; exact hpos) = _
    rw [ByteArray.getElem_set! c (pt.size + j) (pt.size + j) _ hpos hpos, ite_eq_left rfl]
  rw [hget_lhs] at hbyte
  have horig : c[pt.size + j]! =
      (AesGcm.tagSoft k iv aad (AesGcm.ctrXorSoft k.rk iv 2 pt))[j]'hidx_rhs := by
    rw [hc_eq, byteArray_getElem!_eq_getElem _ (pt.size + j) (by rw [← hc_eq]; exact hpos)]
    have := byteArray_getElem_append_right
      (AesGcm.ctrXorSoft k.rk iv 2 pt)
      (AesGcm.tagSoft k iv aad (AesGcm.ctrXorSoft k.rk iv 2 pt)) j hidx_rhs
    simpa [hct_sz] using this
  rw [horig] at hbyte
  have hzero : delta = 0 := by
    apply UInt8.eq_of_toBitVec_eq; ext b hb
    have hbit := congrArg (fun v => v.toBitVec[b]) hbyte
    simp only [UInt8.toBitVec_xor, BitVec.getElem_xor] at hbit
    have hz : (0 : UInt8).toBitVec[b] = false := by simp
    rw [hz]
    cases ht' : (AesGcm.tagSoft k iv aad (AesGcm.ctrXorSoft k.rk iv 2 pt))[j].toBitVec[b] <;>
    cases hd' : delta.toBitVec[b] <;> simp_all
  exact hdelta hzero

end Proofs.CryptoSym.Aead
