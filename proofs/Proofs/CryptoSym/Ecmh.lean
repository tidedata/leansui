import Proofs.Prelude
import Crypto.Ecmh

/-!
# Formal Verification of `Crypto.Ecmh` (Ristretto255 & Sui Elliptic Curve Multiset Hash)

Kernel-checked Lean 4 proofs (zero `sorry`, zero custom `axiom`, zero `native_decide`)
covering `Crypto.Ecmh` (and its underlying `Crypto.Ed25519` field arithmetic):
- Complete modular arithmetic soundness of `Ed25519.Fe` mod `p = 2^255 - 19`
  (`zero`, `one`, `carry`, `add`, `sub`, `neg`, `mul`, `sq`, `toBytes` exact length 32
  and canonical value `< p`, `isZero` & `eq` iff mod `p`),
- `Ecmh.minusOne` boundedness & value `-1 mod p`,
- `Ristretto.eq` reflexivity & symmetry,
- Extended twisted Edwards curve equation preservation (`PointValid`, `empty`, `neg`, `add`, `sub`),
- `Ristretto.elligator2` field-bound & extended coordinate relation preservation,
- **Multiset homomorphism laws**:
  - `empty` left & right identity (`add empty a ≈ a`, `add a empty ≈ a`),
  - `add` / `union` commutativity (`add a b ≈ add b a`),
  - `sub` / `diff` self-cancellation (`sub a a ≈ empty`),
  - **`add`/`sub` & `insert`/`remove` cancellation** (`sub (add a b) b ≈ a`),
  - `insertAll` empty, singleton, and append composition,
- Exact output sizes (`Ristretto.encode` = 32, `Ecmh.toBytes` = 32, `Ecmh.digest` = 32,
  `Ristretto.expandMessageXmd64` = 64),
- Strict RFC 9496 rejection of non-canonical, wrong-length, or negative encodings in
  `Ristretto.decode` and `Ecmh.fromBytes`.
-/

namespace Proofs.CryptoSym.Ecmh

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
  | mk l => simpa using list_forIn_yield_eq_foldl l init step

private theorem byteArray_getElem!_eq_getElem (b : ByteArray) (i : Nat) (h : i < b.size) :
    b[i]! = b[i] := by
  simp [getElem!_pos b i h]

private theorem byteArray_forIn_yield_eq_range_foldl {β : Type} (b : ByteArray) (init : β) (step : UInt8 → β → β) :
    forIn (m := Id) b init (fun a acc => .yield (step a acc)) =
      (List.range' 0 b.size 1).foldl (fun acc i => step b[i]! acc) init := by
  change ByteArray.forIn.loop (m := Id) b (fun a acc => .yield (step a acc)) b.size (Nat.le_refl _) init = _
  suffices h : ∀ (n : Nat) (hn : n ≤ b.size) (acc : β),
      ByteArray.forIn.loop (m := Id) b (fun a c => .yield (step a c)) n hn acc =
        (List.range' (b.size - n) n 1).foldl (fun c i => step b[i]! c) acc by
    simpa [Nat.sub_self] using h b.size (Nat.le_refl _) init
  intro n
  induction n with
  | zero => intro hn acc; rw [ByteArray.forIn.loop.eq_1]; rfl
  | succ n ih =>
    intro hn acc
    rw [ByteArray.forIn.loop.eq_2]
    dsimp only [bind, pure, Id.run]
    rw [ih (by omega) (step b[b.size - 1 - n] acc)]
    have hidx : b.size - (n + 1) = b.size - 1 - n := by omega
    have hnext : b.size - (n + 1) + 1 = b.size - n := by omega
    rw [List.range'_succ, List.foldl_cons, hnext, hidx,
        byteArray_getElem!_eq_getElem b (b.size - 1 - n) (by omega)]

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

private theorem foldl_array_size_const {α γ : Type} (l : List α) (arr : Array γ)
    (step : Array γ → α → Array γ)
    (hstep : ∀ acc x, (step acc x).size = acc.size) :
    (l.foldl step arr).size = arr.size := by
  induction l generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (step arr x), hstep arr x]

private theorem byteArray_emptyWithCapacity_size (c : Nat) :
    (ByteArray.emptyWithCapacity c).size = 0 := rfl

private theorem byteArray_ext_getElem {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ i (hi : i < a.size), a[i] = b[i]'(hs ▸ hi)) : a = b := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · exact hs
  · intro i hi1 _
    exact h i hi1


private theorem byteArray_getElem_push (b : ByteArray) (x : UInt8) (i : Nat)
    (hi : i < (b.push x).size) :
    (b.push x)[i] = if h : i < b.size then b[i] else x := by
  exact Array.getElem_push (xs := b.data) (x := x) (i := i) hi

private theorem byteArray_getElem_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b)[i]'(by rw [ByteArray.size_append]; omega) = a[i] := by
  have hdata : (a ++ b).data = a.data ++ b.data := ByteArray.data_append
  have hi' : i < (a.data ++ b.data).size := by rw [Array.size_append]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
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

private theorem array_getElem!_set! {α : Type} [Inhabited α] (v : Array α) (p q : Nat) (val : α)
    (_hp : p < v.size) (hq : q < v.size) :
    (v.set! p val)[q]! = if p = q then val else v[q]! := by
  rw [Array.set!_eq_setIfInBounds,
      getElem!_pos (v.setIfInBounds p val) q (by rw [Array.size_setIfInBounds]; exact hq),
      Array.getElem_setIfInBounds (hj := hq)]
  by_cases h : p = q
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, getElem!_pos v q hq]

private theorem array_getElem!_push {α : Type} [Inhabited α] (v : Array α) (x : α) (i : Nat)
    (hi : i < v.size + 1) :
    (v.push x)[i]! = if i < v.size then v[i]! else x := by
  rw [getElem!_pos (v.push x) i (by rw [Array.size_push]; exact hi), Array.getElem_push]
  by_cases h : i < v.size
  · rw [dite_eq_left h, ite_eq_left h, getElem!_pos v i h]
  · rw [dite_eq_right h, ite_eq_right h]


private theorem foldl_push_byte_index {f : Nat → UInt8} (n : Nat) :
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
        rw [dite_eq_right hlt2, dite_eq_right hlt, ByteArray.size_push]
        congr 1; omega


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

private theorem sha256_hash_size_aux (data : ByteArray) : (Sha256.hash data).size = 32 := by
  have hpush : ∀ h : ByteArray,
      (forIn (m := Id) [0:8] (ByteArray.emptyWithCapacity 32) fun i out =>
        let v := Fast.le32 h (4 * i)
        .yield ((((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8)).size = 32 := by
    intro h
    rw [range_forIn_yield]
    have hf := foldl_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1)
      (ByteArray.emptyWithCapacity 32)
      (fun out i =>
        let v := Fast.le32 h (4 * i)
        (((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8)
      4 (fun _ _ => by simp [ByteArray.size_push])
    simpa [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size] using hf
  unfold Sha256.hash
  dsimp only [Id.run, Bind.bind, Pure.pure]
  exact hpush _

private theorem sha512_hash_size_aux (data : ByteArray) : (Sha512.hash data).size = 64 := by
  have hpush64 : ∀ (getWord : Nat → UInt64),
      (forIn (m := Id) [0:8] (ByteArray.emptyWithCapacity 64) fun i out =>
        .yield (forIn (m := Id) [0:8] out fun j acc =>
          .yield (acc.push (getWord i >>> ((7 - j).toUInt64 * 8)).toUInt8))).size = 64 := by
    intro getWord
    rw [range_forIn_yield]
    have h := foldl_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1)
      (ByteArray.emptyWithCapacity 64)
      (fun out i => forIn (m := Id) [0:8] out fun j acc =>
        .yield (acc.push (getWord i >>> ((7 - j).toUInt64 * 8)).toUInt8))
      8 (fun acc i => by
        rw [range_forIn_yield]
        have hinner := foldl_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1) acc
          (fun a j => a.push (getWord i >>> ((7 - j).toUInt64 * 8)).toUInt8) 1
          (fun _ _ => ByteArray.size_push)
        simpa [Std.Legacy.Range.size] using hinner)
    simpa [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size] using h
  unfold Sha512.hash
  split
  · unfold Sha512.hashBlocks; dsimp only [Id.run, Bind.bind, Pure.pure]
    exact hpush64 (fun i => Fast.le64 _ (8 * i))
  · unfold Sha512.hashPortable; dsimp only [Id.run, Bind.bind, Pure.pure]
    exact hpush64 (fun i => (forIn (m := Id) [0:(Sha512.tail data).size / 128]
      (forIn (m := Id) [0:data.size / 128] Sha512.init fun b h => .yield (Sha512.compress h data (b * 128))).run
      fun b h => .yield (Sha512.compress h (Sha512.tail data) (b * 128))).run[i]!)


-- ============================================================================
-- 13. Crypto.Ecmh (Ristretto255 & Sui Elliptic Curve Multiset Hash)
-- ============================================================================

/-- Curve25519 prime modulus `p = 2^255 - 19`. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- Integer value of a 10-limb radix-`2^26` field element `Ed25519.Fe`. -/
def feVal (a : Ed25519.Fe) : Nat :=
  a.l0.toNat + a.l1.toNat * 2 ^ 26 + a.l2.toNat * 2 ^ 52 + a.l3.toNat * 2 ^ 78 +
  a.l4.toNat * 2 ^ 104 + a.l5.toNat * 2 ^ 130 + a.l6.toNat * 2 ^ 156 +
  a.l7.toNat * 2 ^ 182 + a.l8.toNat * 2 ^ 208 + a.l9.toNat * 2 ^ 234

/-- Limb-bound invariant maintained by every `Ed25519.Fe` operation: every limb `< 2^27`. -/
def FeBounded (a : Ed25519.Fe) : Prop :=
  a.l0.toNat < 2 ^ 27 ∧ a.l1.toNat < 2 ^ 27 ∧ a.l2.toNat < 2 ^ 27 ∧ a.l3.toNat < 2 ^ 27 ∧
  a.l4.toNat < 2 ^ 27 ∧ a.l5.toNat < 2 ^ 27 ∧ a.l6.toNat < 2 ^ 27 ∧ a.l7.toNat < 2 ^ 27 ∧
  a.l8.toNat < 2 ^ 27 ∧ a.l9.toNat < 2 ^ 27

/-- Little-endian unsigned integer value of the first `n` bytes of `b`. -/
def leBytesValAux (b : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => leBytesValAux b n + b[n]!.toNat * 256 ^ n

/-- Little-endian unsigned integer value of `b`. -/
def leBytesVal (b : ByteArray) : Nat := leBytesValAux b b.size

/-- Radix-`2^26` value of the first `n` entries of an `Array UInt64`. -/
def limbs26ValAux (l : Array UInt64) : Nat → Nat
  | 0 => 0
  | n + 1 => limbs26ValAux l n + l[n]!.toNat * (2 ^ 26) ^ n

private theorem u64_and_mask26 (x : UInt64) : (x &&& Ed25519.Fe.mask26).toNat = x.toNat % 2 ^ 26 := by
  change x.toNat &&& (2 ^ 26 - 1) = x.toNat % 2 ^ 26
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 26

private theorem u64_and_mask21 (x : UInt64) : (x &&& 0x1fffff).toNat = x.toNat % 2 ^ 21 := by
  change x.toNat &&& (2 ^ 21 - 1) = x.toNat % 2 ^ 21
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 21

private theorem u64_shr26 (x : UInt64) : (x >>> 26).toNat = x.toNat / 2 ^ 26 := by
  rw [UInt64.toNat_shiftRight]
  have h26 : (26 : UInt64).toNat % 64 = 26 := by decide
  rw [h26, Nat.shiftRight_eq_div_pow]

private theorem u64_shr21 (x : UInt64) : (x >>> 21).toNat = x.toNat / 2 ^ 21 := by
  rw [UInt64.toNat_shiftRight]
  have h21 : (21 : UInt64).toNat % 64 = 21 := by decide
  rw [h21, Nat.shiftRight_eq_div_pow]

private theorem u64_shr8 (x : UInt64) : (x >>> 8).toNat = x.toNat / 256 := by
  rw [UInt64.toNat_shiftRight]
  have h8 : (8 : UInt64).toNat % 64 = 8 := by decide
  rw [h8, Nat.shiftRight_eq_div_pow]

private theorem p25519_pos : 0 < p25519 := by
  have hge : 32 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 255)
  unfold p25519; omega

private theorem two_pow_255_eq : 2 ^ 255 = p25519 + 19 := by
  have hge : 32 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 255)
  unfold p25519; omega

private theorem two_pow_260_eq : 32 * 2 ^ 255 = 32 * p25519 + 608 := by
  rw [two_pow_255_eq, Nat.mul_add]

/-- `Ed25519.Fe.zero` and `Ed25519.Fe.one` are bounded with exact values `0` and `1`. -/
theorem fe_zero_one_spec :
    FeBounded Ed25519.Fe.zero ∧ feVal Ed25519.Fe.zero = 0 ∧
    FeBounded Ed25519.Fe.one ∧ feVal Ed25519.Fe.one = 1 := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide, by decide⟩

/-- Soundness of `Ed25519.Fe.carry`: for any ten limbs `< 2^59`, `Fe.carry` restores the
`< 2^27` limb invariant AND preserves the value modulo `p = 2^255 - 19`. -/
theorem fe_carry_spec (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : UInt64)
    (h0 : r0.toNat < 2 ^ 59) (h1 : r1.toNat < 2 ^ 59) (h2 : r2.toNat < 2 ^ 59)
    (h3 : r3.toNat < 2 ^ 59) (h4 : r4.toNat < 2 ^ 59) (h5 : r5.toNat < 2 ^ 59)
    (h6 : r6.toNat < 2 ^ 59) (h7 : r7.toNat < 2 ^ 59) (h8 : r8.toNat < 2 ^ 59)
    (h9 : r9.toNat < 2 ^ 59) :
    let res := Ed25519.Fe.carry r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
    FeBounded res ∧
    feVal res % p25519 =
      (r0.toNat + r1.toNat * 2 ^ 26 + r2.toNat * 2 ^ 52 + r3.toNat * 2 ^ 78 +
       r4.toNat * 2 ^ 104 + r5.toNat * 2 ^ 130 + r6.toNat * 2 ^ 156 +
       r7.toNat * 2 ^ 182 + r8.toNat * 2 ^ 208 + r9.toNat * 2 ^ 234) % p25519 := by
  unfold Ed25519.Fe.carry
  dsimp only
  have hadd : ∀ (x y : UInt64), x.toNat + y.toNat < 2 ^ 64 → (x + y).toNat = x.toNat + y.toNat := by
    intro x y hxy; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hxy
  have hmul : ∀ (x : UInt64), x.toNat < 2 ^ 40 → ((608 : UInt64) * x).toNat = 608 * x.toNat := by
    intro x hx; rw [UInt64.toNat_mul]
    have h608 : (608 : UInt64).toNat = 608 := rfl
    rw [h608]; exact Nat.mod_eq_of_lt (by omega)
  let s1 := r1 + (r0 >>> 26)
  have hs1 : s1.toNat = r1.toNat + r0.toNat / 2 ^ 26 := by
    dsimp only [s1]; rw [hadd _ _ (by rw [u64_shr26]; omega), u64_shr26]
  let s2 := r2 + (s1 >>> 26)
  have hs2 : s2.toNat = r2.toNat + s1.toNat / 2 ^ 26 := by
    dsimp only [s2]; rw [hadd _ _ (by rw [u64_shr26]; omega), u64_shr26]
  let s3 := r3 + (s2 >>> 26)
  have hs3 : s3.toNat = r3.toNat + s2.toNat / 2 ^ 26 := by
    dsimp only [s3]; rw [hadd _ _ (by rw [u64_shr26]; omega), u64_shr26]
  let s4 := r4 + (s3 >>> 26)
  have hs4 : s4.toNat = r4.toNat + s3.toNat / 2 ^ 26 := by
    dsimp only [s4]; rw [hadd _ _ (by rw [u64_shr26]; omega), u64_shr26]
  let s5 := r5 + (s4 >>> 26)
  have hs5 : s5.toNat = r5.toNat + s4.toNat / 2 ^ 26 := by
    dsimp only [s5]; rw [hadd _ _ (by rw [u64_shr26]; omega), u64_shr26]
  let s6 := r6 + (s5 >>> 26)
  have hs6 : s6.toNat = r6.toNat + s5.toNat / 2 ^ 26 := by
    dsimp only [s6]; rw [hadd _ _ (by rw [u64_shr26]; omega), u64_shr26]
  let s7 := r7 + (s6 >>> 26)
  have hs7 : s7.toNat = r7.toNat + s6.toNat / 2 ^ 26 := by
    dsimp only [s7]; rw [hadd _ _ (by rw [u64_shr26]; omega), u64_shr26]
  let s8 := r8 + (s7 >>> 26)
  have hs8 : s8.toNat = r8.toNat + s7.toNat / 2 ^ 26 := by
    dsimp only [s8]; rw [hadd _ _ (by rw [u64_shr26]; omega), u64_shr26]
  let s9 := r9 + (s8 >>> 26)
  have hs9 : s9.toNat = r9.toNat + s8.toNat / 2 ^ 26 := by
    dsimp only [s9]; rw [hadd _ _ (by rw [u64_shr26]; omega), u64_shr26]
  let top := s9 >>> 26
  have htop : top.toNat = s9.toNat / 2 ^ 26 := u64_shr26 s9
  let t0 := (r0 &&& Ed25519.Fe.mask26) + 608 * top
  have ht0 : t0.toNat = r0.toNat % 2 ^ 26 + 608 * top.toNat := by
    dsimp only [t0]
    have hm := hmul top (by omega)
    rw [hadd _ _ (by rw [u64_and_mask26, hm]; omega), u64_and_mask26, hm]
  let t1 := (s1 &&& Ed25519.Fe.mask26) + (t0 >>> 26)
  have ht1 : t1.toNat = s1.toNat % 2 ^ 26 + t0.toNat / 2 ^ 26 := by
    dsimp only [t1]
    rw [hadd _ _ (by rw [u64_and_mask26, u64_shr26]; omega), u64_and_mask26, u64_shr26]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u64_and_mask26]; omega
    · change t1.toNat < 2 ^ 27; omega
    · rw [u64_and_mask26]; omega
    · rw [u64_and_mask26]; omega
    · rw [u64_and_mask26]; omega
    · rw [u64_and_mask26]; omega
    · rw [u64_and_mask26]; omega
    · rw [u64_and_mask26]; omega
    · rw [u64_and_mask26]; omega
    · rw [u64_and_mask26]; omega
  · unfold feVal
    change ((t0 &&& Ed25519.Fe.mask26).toNat + t1.toNat * 2 ^ 26 +
        (s2 &&& Ed25519.Fe.mask26).toNat * 2 ^ 52 + (s3 &&& Ed25519.Fe.mask26).toNat * 2 ^ 78 +
        (s4 &&& Ed25519.Fe.mask26).toNat * 2 ^ 104 + (s5 &&& Ed25519.Fe.mask26).toNat * 2 ^ 130 +
        (s6 &&& Ed25519.Fe.mask26).toNat * 2 ^ 156 + (s7 &&& Ed25519.Fe.mask26).toNat * 2 ^ 182 +
        (s8 &&& Ed25519.Fe.mask26).toNat * 2 ^ 208 + (s9 &&& Ed25519.Fe.mask26).toNat * 2 ^ 234) % p25519 = _
    simp only [u64_and_mask26]
    have hwrap :
        (r0.toNat + r1.toNat * 2 ^ 26 + r2.toNat * 2 ^ 52 + r3.toNat * 2 ^ 78 +
         r4.toNat * 2 ^ 104 + r5.toNat * 2 ^ 130 + r6.toNat * 2 ^ 156 +
         r7.toNat * 2 ^ 182 + r8.toNat * 2 ^ 208 + r9.toNat * 2 ^ 234) + 608 * top.toNat =
        (t0.toNat % 2 ^ 26 + t1.toNat * 2 ^ 26 +
         s2.toNat % 2 ^ 26 * 2 ^ 52 + s3.toNat % 2 ^ 26 * 2 ^ 78 +
         s4.toNat % 2 ^ 26 * 2 ^ 104 + s5.toNat % 2 ^ 26 * 2 ^ 130 +
         s6.toNat % 2 ^ 26 * 2 ^ 156 + s7.toNat % 2 ^ 26 * 2 ^ 182 +
         s8.toNat % 2 ^ 26 * 2 ^ 208 + s9.toNat % 2 ^ 26 * 2 ^ 234) + top.toNat * (32 * 2 ^ 255) := by
      omega
    have hmod_top : (top.toNat * (32 * 2 ^ 255)) % p25519 = (608 * top.toNat) % p25519 := by
      rw [two_pow_260_eq, Nat.mul_add, Nat.mul_comm top.toNat (32 * p25519),
          Nat.mul_assoc 32 p25519, Nat.mul_comm p25519, ← Nat.mul_assoc,
          Nat.mul_add_mod_self_right, Nat.mul_comm]
    have hcancel : ∀ A B : Nat, A + 608 * top.toNat = B + top.toNat * (32 * 2 ^ 255) →
        B % p25519 = A % p25519 := by
      intro A B heq
      have h1 : (A + 608 * top.toNat) % p25519 = (B + top.toNat * (32 * 2 ^ 255)) % p25519 :=
        congrArg (· % p25519) heq
      rw [Nat.add_mod, Nat.add_mod B, hmod_top] at h1
      have hsub : B + (608 * top.toNat) % p25519 =
          B + top.toNat * (32 * 2 ^ 255) - (top.toNat * (32 * 2 ^ 255) - (608 * top.toNat) % p25519) := by
        have : (608 * top.toNat) % p25519 ≤ 608 * top.toNat := Nat.mod_le _ _
        have : 608 * top.toNat ≤ top.toNat * (32 * 2 ^ 255) := by rw [two_pow_260_eq, Nat.mul_add, Nat.mul_comm top.toNat 608]; omega
        omega
      -- Add `top * 32 * p25519` cleanly:
      have hdiff : A = B + top.toNat * 32 * p25519 := by
        rw [two_pow_260_eq, Nat.mul_add, Nat.mul_comm top.toNat 608, ← Nat.mul_assoc] at heq
        omega
      rw [hdiff, Nat.add_mul_mod_self_right]
    exact hcancel _ _ hwrap

/-- Modular addition soundness of `Ed25519.Fe.add`. -/
theorem fe_add_spec (a b : Ed25519.Fe) (ha : FeBounded a) (hb : FeBounded b) :
    FeBounded (Ed25519.Fe.add a b) ∧
    feVal (Ed25519.Fe.add a b) % p25519 = (feVal a + feVal b) % p25519 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have hadd : ∀ (x y : UInt64), x.toNat < 2 ^ 27 → y.toNat < 2 ^ 27 → (x + y).toNat = x.toNat + y.toNat := by
    intro x y hx hy; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  unfold Ed25519.Fe.add
  have hc := fe_carry_spec (a.l0 + b.l0) (a.l1 + b.l1) (a.l2 + b.l2) (a.l3 + b.l3) (a.l4 + b.l4)
    (a.l5 + b.l5) (a.l6 + b.l6) (a.l7 + b.l7) (a.l8 + b.l8) (a.l9 + b.l9)
    (by rw [hadd _ _ ha0 hb0]; omega) (by rw [hadd _ _ ha1 hb1]; omega)
    (by rw [hadd _ _ ha2 hb2]; omega) (by rw [hadd _ _ ha3 hb3]; omega)
    (by rw [hadd _ _ ha4 hb4]; omega) (by rw [hadd _ _ ha5 hb5]; omega)
    (by rw [hadd _ _ ha6 hb6]; omega) (by rw [hadd _ _ ha7 hb7]; omega)
    (by rw [hadd _ _ ha8 hb8]; omega) (by rw [hadd _ _ ha9 hb9]; omega)
  refine ⟨hc.1, ?_⟩
  rw [hc.2, hadd _ _ ha0 hb0, hadd _ _ ha1 hb1, hadd _ _ ha2 hb2, hadd _ _ ha3 hb3,
      hadd _ _ ha4 hb4, hadd _ _ ha5 hb5, hadd _ _ ha6 hb6, hadd _ _ ha7 hb7,
      hadd _ _ ha8 hb8, hadd _ _ ha9 hb9]
  unfold feVal; congr 1; omega

/-- Modular subtraction soundness of `Ed25519.Fe.sub` (using the exact `65 * p` bias). -/
theorem fe_sub_spec (a b : Ed25519.Fe) (ha : FeBounded a) (hb : FeBounded b) :
    FeBounded (Ed25519.Fe.sub a b) ∧
    (feVal (Ed25519.Fe.sub a b) + feVal b) % p25519 = feVal a % p25519 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have hsub : ∀ (x y bias : UInt64),
      x.toNat < 2 ^ 27 → y.toNat < 2 ^ 27 → 2 ^ 27 ≤ bias.toNat → bias.toNat < 2 ^ 30 →
      (x + bias - y).toNat = x.toNat + bias.toNat - y.toNat := by
    intro x y bias hx hy hbl hbh
    have h1 : (x + bias).toNat = x.toNat + bias.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_sub_of_le (x + bias) y (by show y.toNat ≤ (x + bias).toNat; omega), h1]
  have hbias_eq :
      0xbfffb2d + 0xbfffffd * 2 ^ 26 + 0xbfffffd * 2 ^ 52 + 0xbfffffd * 2 ^ 78 +
      0xbfffffd * 2 ^ 104 + 0xbfffffd * 2 ^ 130 + 0xbfffffd * 2 ^ 156 +
      0xbfffffd * 2 ^ 182 + 0xbfffffd * 2 ^ 208 + 0x81ffffd * 2 ^ 234 = 65 * p25519 := by
    decide
  unfold Ed25519.Fe.sub
  have hs0 := hsub a.l0 b.l0 0xbfffb2d ha0 hb0 (by decide) (by decide)
  have hs1 := hsub a.l1 b.l1 0xbfffffd ha1 hb1 (by decide) (by decide)
  have hs2 := hsub a.l2 b.l2 0xbfffffd ha2 hb2 (by decide) (by decide)
  have hs3 := hsub a.l3 b.l3 0xbfffffd ha3 hb3 (by decide) (by decide)
  have hs4 := hsub a.l4 b.l4 0xbfffffd ha4 hb4 (by decide) (by decide)
  have hs5 := hsub a.l5 b.l5 0xbfffffd ha5 hb5 (by decide) (by decide)
  have hs6 := hsub a.l6 b.l6 0xbfffffd ha6 hb6 (by decide) (by decide)
  have hs7 := hsub a.l7 b.l7 0xbfffffd ha7 hb7 (by decide) (by decide)
  have hs8 := hsub a.l8 b.l8 0xbfffffd ha8 hb8 (by decide) (by decide)
  have hs9 := hsub a.l9 b.l9 0x81ffffd ha9 hb9 (by decide) (by decide)
  have hc := fe_carry_spec _ _ _ _ _ _ _ _ _ _
    (by rw [hs0]; change a.l0.toNat + 0xbfffb2d - b.l0.toNat < 2 ^ 59; omega)
    (by rw [hs1]; change a.l1.toNat + 0xbfffffd - b.l1.toNat < 2 ^ 59; omega)
    (by rw [hs2]; change a.l2.toNat + 0xbfffffd - b.l2.toNat < 2 ^ 59; omega)
    (by rw [hs3]; change a.l3.toNat + 0xbfffffd - b.l3.toNat < 2 ^ 59; omega)
    (by rw [hs4]; change a.l4.toNat + 0xbfffffd - b.l4.toNat < 2 ^ 59; omega)
    (by rw [hs5]; change a.l5.toNat + 0xbfffffd - b.l5.toNat < 2 ^ 59; omega)
    (by rw [hs6]; change a.l6.toNat + 0xbfffffd - b.l6.toNat < 2 ^ 59; omega)
    (by rw [hs7]; change a.l7.toNat + 0xbfffffd - b.l7.toNat < 2 ^ 59; omega)
    (by rw [hs8]; change a.l8.toNat + 0xbfffffd - b.l8.toNat < 2 ^ 59; omega)
    (by rw [hs9]; change a.l9.toNat + 0x81ffffd - b.l9.toNat < 2 ^ 59; omega)
  refine ⟨hc.1, ?_⟩
  rw [Nat.add_mod, hc.2, ← Nat.add_mod]
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]
  have hsum :
      (a.l0.toNat + (0xbfffb2d : UInt64).toNat - b.l0.toNat +
       (a.l1.toNat + (0xbfffffd : UInt64).toNat - b.l1.toNat) * 2 ^ 26 +
       (a.l2.toNat + (0xbfffffd : UInt64).toNat - b.l2.toNat) * 2 ^ 52 +
       (a.l3.toNat + (0xbfffffd : UInt64).toNat - b.l3.toNat) * 2 ^ 78 +
       (a.l4.toNat + (0xbfffffd : UInt64).toNat - b.l4.toNat) * 2 ^ 104 +
       (a.l5.toNat + (0xbfffffd : UInt64).toNat - b.l5.toNat) * 2 ^ 130 +
       (a.l6.toNat + (0xbfffffd : UInt64).toNat - b.l6.toNat) * 2 ^ 156 +
       (a.l7.toNat + (0xbfffffd : UInt64).toNat - b.l7.toNat) * 2 ^ 182 +
       (a.l8.toNat + (0xbfffffd : UInt64).toNat - b.l8.toNat) * 2 ^ 208 +
       (a.l9.toNat + (0x81ffffd : UInt64).toNat - b.l9.toNat) * 2 ^ 234) + feVal b =
      feVal a + 65 * p25519 := by
    unfold feVal
    change (a.l0.toNat + 0xbfffb2d - b.l0.toNat +
      (a.l1.toNat + 0xbfffffd - b.l1.toNat) * 2 ^ 26 +
      (a.l2.toNat + 0xbfffffd - b.l2.toNat) * 2 ^ 52 +
      (a.l3.toNat + 0xbfffffd - b.l3.toNat) * 2 ^ 78 +
      (a.l4.toNat + 0xbfffffd - b.l4.toNat) * 2 ^ 104 +
      (a.l5.toNat + 0xbfffffd - b.l5.toNat) * 2 ^ 130 +
      (a.l6.toNat + 0xbfffffd - b.l6.toNat) * 2 ^ 156 +
      (a.l7.toNat + 0xbfffffd - b.l7.toNat) * 2 ^ 182 +
      (a.l8.toNat + 0xbfffffd - b.l8.toNat) * 2 ^ 208 +
      (a.l9.toNat + 0x81ffffd - b.l9.toNat) * 2 ^ 234) + _ = _
    rw [← hbias_eq]
    omega
  rw [hsum, Nat.add_mul_mod_self_right]

/-- Modular negation soundness of `Ed25519.Fe.neg`. -/
theorem fe_neg_spec (a : Ed25519.Fe) (ha : FeBounded a) :
    FeBounded (Ed25519.Fe.neg a) ∧
    (feVal (Ed25519.Fe.neg a) + feVal a) % p25519 = 0 := by
  have hs := fe_sub_spec Ed25519.Fe.zero a fe_zero_one_spec.1 ha
  refine ⟨hs.1, ?_⟩
  rw [Ed25519.Fe.neg, hs.2, fe_zero_one_spec.2.1]; exact Nat.zero_mod _

/-- `Ecmh.minusOne` is bounded and equals `-1 mod p` (`p - 1`). -/
theorem ecmh_minusOne_spec :
    FeBounded Ecmh.minusOne ∧ feVal Ecmh.minusOne % p25519 = p25519 - 1 := by
  have hs := fe_sub_spec Ed25519.Fe.zero Ed25519.Fe.one fe_zero_one_spec.1 fe_zero_one_spec.2.2.1
  refine ⟨hs.1, ?_⟩
  have h1 : (feVal Ecmh.minusOne + 1) % p25519 = 0 := by
    simpa [Ecmh.minusOne, fe_zero_one_spec.2.1, fe_zero_one_spec.2.2.2] using hs.2
  have hlt : feVal Ecmh.minusOne % p25519 < p25519 := Nat.mod_lt _ p25519_pos
  have h2 : (feVal Ecmh.minusOne % p25519 + 1) % p25519 = 0 := by
    rw [← Nat.add_mod_left]; exact h1
  by_cases heq : feVal Ecmh.minusOne % p25519 + 1 < p25519
  · rw [Nat.mod_eq_of_lt heq] at h2; omega
  · omega

private def mul25519Tail (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 : UInt64) : Ed25519.Fe :=
  let c11 := c11 + (c10 >>> 26)
  let c12 := c12 + (c11 >>> 26)
  let c13 := c13 + (c12 >>> 26)
  let c14 := c14 + (c13 >>> 26)
  let c15 := c15 + (c14 >>> 26)
  let c16 := c16 + (c15 >>> 26)
  let c17 := c17 + (c16 >>> 26)
  let c18 := c18 + (c17 >>> 26)
  let c19 := c18 >>> 26
  Ed25519.Fe.carry
    (c0 + 608 * (c10 &&& Ed25519.Fe.mask26)) (c1 + 608 * (c11 &&& Ed25519.Fe.mask26))
    (c2 + 608 * (c12 &&& Ed25519.Fe.mask26)) (c3 + 608 * (c13 &&& Ed25519.Fe.mask26))
    (c4 + 608 * (c14 &&& Ed25519.Fe.mask26)) (c5 + 608 * (c15 &&& Ed25519.Fe.mask26))
    (c6 + 608 * (c16 &&& Ed25519.Fe.mask26)) (c7 + 608 * (c17 &&& Ed25519.Fe.mask26))
    (c8 + 608 * (c18 &&& Ed25519.Fe.mask26)) (c9 + 608 * c19)

private theorem mul25519_eq (a b : Ed25519.Fe) :
    Ed25519.Fe.mul a b =
      let a0 := a.l0; let a1 := a.l1; let a2 := a.l2; let a3 := a.l3; let a4 := a.l4
      let a5 := a.l5; let a6 := a.l6; let a7 := a.l7; let a8 := a.l8; let a9 := a.l9
      let b0 := b.l0; let b1 := b.l1; let b2 := b.l2; let b3 := b.l3; let b4 := b.l4
      let b5 := b.l5; let b6 := b.l6; let b7 := b.l7; let b8 := b.l8; let b9 := b.l9
      mul25519Tail
        (a0 * b0)
        (a0 * b1 + a1 * b0)
        (a0 * b2 + a1 * b1 + a2 * b0)
        (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)
        (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0)
        (a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0)
        (a0 * b6 + a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1 + a6 * b0)
        (a0 * b7 + a1 * b6 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2 + a6 * b1 + a7 * b0)
        (a0 * b8 + a1 * b7 + a2 * b6 + a3 * b5 + a4 * b4 + a5 * b3 + a6 * b2 + a7 * b1 + a8 * b0)
        (a0 * b9 + a1 * b8 + a2 * b7 + a3 * b6 + a4 * b5 + a5 * b4 + a6 * b3 + a7 * b2 + a8 * b1 + a9 * b0)
        (a1 * b9 + a2 * b8 + a3 * b7 + a4 * b6 + a5 * b5 + a6 * b4 + a7 * b3 + a8 * b2 + a9 * b1)
        (a2 * b9 + a3 * b8 + a4 * b7 + a5 * b6 + a6 * b5 + a7 * b4 + a8 * b3 + a9 * b2)
        (a3 * b9 + a4 * b8 + a5 * b7 + a6 * b6 + a7 * b5 + a8 * b4 + a9 * b3)
        (a4 * b9 + a5 * b8 + a6 * b7 + a7 * b6 + a8 * b5 + a9 * b4)
        (a5 * b9 + a6 * b8 + a7 * b7 + a8 * b6 + a9 * b5)
        (a6 * b9 + a7 * b8 + a8 * b7 + a9 * b6)
        (a7 * b9 + a8 * b8 + a9 * b7)
        (a8 * b9 + a9 * b8)
        (a9 * b9) := rfl

private theorem sq25519_eq (a : Ed25519.Fe) :
    Ed25519.Fe.sq a =
      let a0 := a.l0; let a1 := a.l1; let a2 := a.l2; let a3 := a.l3; let a4 := a.l4
      let a5 := a.l5; let a6 := a.l6; let a7 := a.l7; let a8 := a.l8; let a9 := a.l9
      let d0 := a0 * 2; let d1 := a1 * 2; let d2 := a2 * 2; let d3 := a3 * 2; let d4 := a4 * 2
      let d5 := a5 * 2; let d6 := a6 * 2; let d7 := a7 * 2; let d8 := a8 * 2
      mul25519Tail
        (a0 * a0)
        (d0 * a1)
        (d0 * a2 + a1 * a1)
        (d0 * a3 + d1 * a2)
        (d0 * a4 + d1 * a3 + a2 * a2)
        (d0 * a5 + d1 * a4 + d2 * a3)
        (d0 * a6 + d1 * a5 + d2 * a4 + a3 * a3)
        (d0 * a7 + d1 * a6 + d2 * a5 + d3 * a4)
        (d0 * a8 + d1 * a7 + d2 * a6 + d3 * a5 + a4 * a4)
        (d0 * a9 + d1 * a8 + d2 * a7 + d3 * a6 + d4 * a5)
        (d1 * a9 + d2 * a8 + d3 * a7 + d4 * a6 + a5 * a5)
        (d2 * a9 + d3 * a8 + d4 * a7 + d5 * a6)
        (d3 * a9 + d4 * a8 + d5 * a7 + a6 * a6)
        (d4 * a9 + d5 * a8 + d6 * a7)
        (d5 * a9 + d6 * a8 + a7 * a7)
        (d6 * a9 + d7 * a8)
        (d7 * a9 + a8 * a8)
        (d8 * a9)
        (a9 * a9) := rfl

private theorem carry9_symbolic (B c0 c1 c2 c3 c4 c5 c6 c7 c8 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Nat)
    (h1 : d1 = c1 + c0 / B) (h2 : d2 = c2 + d1 / B) (h3 : d3 = c3 + d2 / B)
    (h4 : d4 = c4 + d3 / B) (h5 : d5 = c5 + d4 / B) (h6 : d6 = c6 + d5 / B)
    (h7 : d7 = c7 + d6 / B) (h8 : d8 = c8 + d7 / B) (h9 : d9 = d8 / B) :
    c0 % B + d1 % B * B + d2 % B * B ^ 2 + d3 % B * B ^ 3 + d4 % B * B ^ 4 +
    d5 % B * B ^ 5 + d6 % B * B ^ 6 + d7 % B * B ^ 7 + d8 % B * B ^ 8 + d9 * B ^ 9 =
    c0 + c1 * B + c2 * B ^ 2 + c3 * B ^ 3 + c4 * B ^ 4 +
    c5 * B ^ 5 + c6 * B ^ 6 + c7 * B ^ 7 + c8 * B ^ 8 := by
  have hstep : ∀ (x y k : Nat), x % B * B ^ k + (y + x / B) * B ^ (k + 1) = x * B ^ k + y * B ^ (k + 1) := by
    intro x y k
    have hmd : x % B + x / B * B = x := by rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod x B
    calc x % B * B ^ k + (y + x / B) * B ^ (k + 1)
        = x % B * B ^ k + y * B ^ (k + 1) + x / B * B * B ^ k := by
          rw [Nat.add_mul, Nat.pow_succ, Nat.mul_comm (B ^ k) B, ← Nat.mul_assoc (x / B), Nat.add_assoc]
      _ = (x % B + x / B * B) * B ^ k + y * B ^ (k + 1) := by
          rw [Nat.add_mul]; ac_rfl
      _ = x * B ^ k + y * B ^ (k + 1) := by rw [hmd]
  have htop : d8 % B * B ^ 8 + d9 * B ^ 9 = d8 * B ^ 8 := by
    have h := hstep d8 0 8
    rw [Nat.zero_add, Nat.zero_mul, Nat.add_zero] at h
    rw [h9]; exact h
  have hstep1 : ∀ (x y : Nat), x % B + (y + x / B) * B = x + y * B := by
    intro x y
    have h := hstep x y 0
    simpa [Nat.pow_zero, Nat.pow_one] using h
  rw [Nat.add_assoc _ (d8 % B * B ^ 8), htop, h8]
  rw [Nat.add_assoc _ (d7 % B * B ^ 7), hstep d7 c8 7, ← Nat.add_assoc, h7]
  rw [Nat.add_assoc (_ + _ + _ + _ + _ + _) (d6 % B * B ^ 6), hstep d6 c7 6, ← Nat.add_assoc, h6]
  rw [Nat.add_assoc (_ + _ + _ + _ + _) (d5 % B * B ^ 5), hstep d5 c6 5, ← Nat.add_assoc, h5]
  rw [Nat.add_assoc (_ + _ + _ + _) (d4 % B * B ^ 4), hstep d4 c5 4, ← Nat.add_assoc, h4]
  rw [Nat.add_assoc (_ + _ + _) (d3 % B * B ^ 3), hstep d3 c4 3, ← Nat.add_assoc, h3]
  rw [Nat.add_assoc (_ + _) (d2 % B * B ^ 2), hstep d2 c3 2, ← Nat.add_assoc, h2]
  have hstep12 : ∀ (x y : Nat), x % B * B + (y + x / B) * B ^ 2 = x * B + y * B ^ 2 := by
    intro x y; simpa [Nat.pow_one] using hstep x y 1
  rw [Nat.add_assoc (c0 % B) (d1 % B * B), hstep12 d1 c2, ← Nat.add_assoc, h1]
  rw [hstep1 c0 c1]

private theorem fold10_symbolic (k B l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : Nat) :
    (l0 + k * h0) + (l1 + k * h1) * B + (l2 + k * h2) * B ^ 2 + (l3 + k * h3) * B ^ 3 +
    (l4 + k * h4) * B ^ 4 + (l5 + k * h5) * B ^ 5 + (l6 + k * h6) * B ^ 6 +
    (l7 + k * h7) * B ^ 7 + (l8 + k * h8) * B ^ 8 + (l9 + k * h9) * B ^ 9 =
    (l0 + l1 * B + l2 * B ^ 2 + l3 * B ^ 3 + l4 * B ^ 4 +
     l5 * B ^ 5 + l6 * B ^ 6 + l7 * B ^ 7 + l8 * B ^ 8 + l9 * B ^ 9) +
    k * (h0 + h1 * B + h2 * B ^ 2 + h3 * B ^ 3 + h4 * B ^ 4 +
         h5 * B ^ 5 + h6 * B ^ 6 + h7 * B ^ 7 + h8 * B ^ 8 + h9 * B ^ 9) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  ac_rfl

private theorem mul25519Tail_spec
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 : UInt64)
    (h0 : c0.toNat < 10 * 2 ^ 54) (h1 : c1.toNat < 10 * 2 ^ 54) (h2 : c2.toNat < 10 * 2 ^ 54)
    (h3 : c3.toNat < 10 * 2 ^ 54) (h4 : c4.toNat < 10 * 2 ^ 54) (h5 : c5.toNat < 10 * 2 ^ 54)
    (h6 : c6.toNat < 10 * 2 ^ 54) (h7 : c7.toNat < 10 * 2 ^ 54) (h8 : c8.toNat < 10 * 2 ^ 54)
    (h9 : c9.toNat < 10 * 2 ^ 54) (h10 : c10.toNat < 9 * 2 ^ 54) (h11 : c11.toNat < 9 * 2 ^ 54)
    (h12 : c12.toNat < 9 * 2 ^ 54) (h13 : c13.toNat < 9 * 2 ^ 54) (h14 : c14.toNat < 9 * 2 ^ 54)
    (h15 : c15.toNat < 9 * 2 ^ 54) (h16 : c16.toNat < 9 * 2 ^ 54) (h17 : c17.toNat < 9 * 2 ^ 54)
    (h18 : c18.toNat < 9 * 2 ^ 54) :
    let res := mul25519Tail c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18
    let L := c0.toNat + c1.toNat * 2 ^ 26 + c2.toNat * 2 ^ 52 + c3.toNat * 2 ^ 78 +
      c4.toNat * 2 ^ 104 + c5.toNat * 2 ^ 130 + c6.toNat * 2 ^ 156 +
      c7.toNat * 2 ^ 182 + c8.toNat * 2 ^ 208 + c9.toNat * 2 ^ 234
    let H := c10.toNat + c11.toNat * 2 ^ 26 + c12.toNat * 2 ^ 52 + c13.toNat * 2 ^ 78 +
      c14.toNat * 2 ^ 104 + c15.toNat * 2 ^ 130 + c16.toNat * 2 ^ 156 +
      c17.toNat * 2 ^ 182 + c18.toNat * 2 ^ 208
    FeBounded res ∧ feVal res % p25519 = (L + 608 * H) % p25519 := by
  have hadd : ∀ (x y : UInt64), x.toNat + y.toNat < 2 ^ 64 → (x + y).toNat = x.toNat + y.toNat := by
    intro x y hxy; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hxy
  have h608 : ∀ (x : UInt64), x.toNat < 2 ^ 40 → ((608 : UInt64) * x).toNat = 608 * x.toNat := by
    intro x hx; rw [UInt64.toNat_mul]; change (608 * x.toNat) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hcarry_step : ∀ (x y : UInt64), x.toNat < 9 * 2 ^ 54 → y.toNat < 10 * 2 ^ 54 →
      (x + (y >>> 26)).toNat = x.toNat + y.toNat / 2 ^ 26 ∧ (x + (y >>> 26)).toNat < 10 * 2 ^ 54 := by
    intro x y hx hy
    have hs : (y >>> 26).toNat = y.toNat / 2 ^ 26 := u64_shr26 y
    have hsum : (x + (y >>> 26)).toNat = x.toNat + y.toNat / 2 ^ 26 := by
      rw [hadd _ _ (by rw [hs]; omega), hs]
    exact ⟨hsum, by omega⟩
  have hfold_limb : ∀ (lo hi : UInt64),
      lo.toNat < 10 * 2 ^ 54 → hi.toNat < 2 ^ 32 →
      (lo + 608 * hi).toNat = lo.toNat + 608 * hi.toNat ∧ (lo + 608 * hi).toNat < 2 ^ 59 := by
    intro lo hi hlo hhi
    have hm6 := h608 hi (by omega)
    have hsum : (lo + 608 * hi).toNat = lo.toNat + 608 * hi.toNat := by
      rw [hadd _ _ (by rw [hm6]; omega), hm6]
    exact ⟨hsum, by omega⟩
  have hmask26_lt : ∀ x : UInt64, (x &&& Ed25519.Fe.mask26).toNat < 2 ^ 32 := fun x => by
    rw [u64_and_mask26]; have := Nat.mod_lt x.toNat (by decide : 0 < 2 ^ 26); omega
  unfold mul25519Tail
  dsimp only
  generalize hd11_eq : c11 + (c10 >>> 26) = d11
  have hd11p : d11.toNat = c11.toNat + c10.toNat / 2 ^ 26 ∧ d11.toNat < 10 * 2 ^ 54 := by
    rw [← hd11_eq]; exact hcarry_step c11 c10 h11 (Nat.lt_trans h10 (by decide))
  generalize hd12_eq : c12 + (d11 >>> 26) = d12
  have hd12p : d12.toNat = c12.toNat + d11.toNat / 2 ^ 26 ∧ d12.toNat < 10 * 2 ^ 54 := by
    rw [← hd12_eq]; exact hcarry_step c12 d11 h12 hd11p.2
  generalize hd13_eq : c13 + (d12 >>> 26) = d13
  have hd13p : d13.toNat = c13.toNat + d12.toNat / 2 ^ 26 ∧ d13.toNat < 10 * 2 ^ 54 := by
    rw [← hd13_eq]; exact hcarry_step c13 d12 h13 hd12p.2
  generalize hd14_eq : c14 + (d13 >>> 26) = d14
  have hd14p : d14.toNat = c14.toNat + d13.toNat / 2 ^ 26 ∧ d14.toNat < 10 * 2 ^ 54 := by
    rw [← hd14_eq]; exact hcarry_step c14 d13 h14 hd13p.2
  generalize hd15_eq : c15 + (d14 >>> 26) = d15
  have hd15p : d15.toNat = c15.toNat + d14.toNat / 2 ^ 26 ∧ d15.toNat < 10 * 2 ^ 54 := by
    rw [← hd15_eq]; exact hcarry_step c15 d14 h15 hd14p.2
  generalize hd16_eq : c16 + (d15 >>> 26) = d16
  have hd16p : d16.toNat = c16.toNat + d15.toNat / 2 ^ 26 ∧ d16.toNat < 10 * 2 ^ 54 := by
    rw [← hd16_eq]; exact hcarry_step c16 d15 h16 hd15p.2
  generalize hd17_eq : c17 + (d16 >>> 26) = d17
  have hd17p : d17.toNat = c17.toNat + d16.toNat / 2 ^ 26 ∧ d17.toNat < 10 * 2 ^ 54 := by
    rw [← hd17_eq]; exact hcarry_step c17 d16 h17 hd16p.2
  generalize hd18_eq : c18 + (d17 >>> 26) = d18
  have hd18p : d18.toNat = c18.toNat + d17.toNat / 2 ^ 26 ∧ d18.toNat < 10 * 2 ^ 54 := by
    rw [← hd18_eq]; exact hcarry_step c18 d17 h18 hd17p.2
  generalize hd19_eq : d18 >>> 26 = d19
  have hd19 : d19.toNat = d18.toNat / 2 ^ 26 := by rw [← hd19_eq]; exact u64_shr26 d18
  have hd19_lt : d19.toNat < 2 ^ 32 := by have := hd18p.2; rw [hd19]; omega
  have hf0 := hfold_limb c0 (c10 &&& Ed25519.Fe.mask26) h0 (hmask26_lt c10)
  have hf1 := hfold_limb c1 (d11 &&& Ed25519.Fe.mask26) h1 (hmask26_lt d11)
  have hf2 := hfold_limb c2 (d12 &&& Ed25519.Fe.mask26) h2 (hmask26_lt d12)
  have hf3 := hfold_limb c3 (d13 &&& Ed25519.Fe.mask26) h3 (hmask26_lt d13)
  have hf4 := hfold_limb c4 (d14 &&& Ed25519.Fe.mask26) h4 (hmask26_lt d14)
  have hf5 := hfold_limb c5 (d15 &&& Ed25519.Fe.mask26) h5 (hmask26_lt d15)
  have hf6 := hfold_limb c6 (d16 &&& Ed25519.Fe.mask26) h6 (hmask26_lt d16)
  have hf7 := hfold_limb c7 (d17 &&& Ed25519.Fe.mask26) h7 (hmask26_lt d17)
  have hf8 := hfold_limb c8 (d18 &&& Ed25519.Fe.mask26) h8 (hmask26_lt d18)
  have hf9 := hfold_limb c9 d19 h9 hd19_lt
  have hcarry := fe_carry_spec _ _ _ _ _ _ _ _ _ _
    hf0.2 hf1.2 hf2.2 hf3.2 hf4.2 hf5.2 hf6.2 hf7.2 hf8.2 hf9.2
  refine ⟨hcarry.1, ?_⟩
  rw [hcarry.2, hf0.1, hf1.1, hf2.1, hf3.1, hf4.1, hf5.1, hf6.1, hf7.1, hf8.1, hf9.1]
  simp only [u64_and_mask26]
  have hp2 : (2 ^ 26 : Nat) ^ 2 = 2 ^ 52 := (Nat.pow_mul 2 26 2).symm
  have hp3 : (2 ^ 26 : Nat) ^ 3 = 2 ^ 78 := (Nat.pow_mul 2 26 3).symm
  have hp4 : (2 ^ 26 : Nat) ^ 4 = 2 ^ 104 := (Nat.pow_mul 2 26 4).symm
  have hp5 : (2 ^ 26 : Nat) ^ 5 = 2 ^ 130 := (Nat.pow_mul 2 26 5).symm
  have hp6 : (2 ^ 26 : Nat) ^ 6 = 2 ^ 156 := (Nat.pow_mul 2 26 6).symm
  have hp7 : (2 ^ 26 : Nat) ^ 7 = 2 ^ 182 := (Nat.pow_mul 2 26 7).symm
  have hp8 : (2 ^ 26 : Nat) ^ 8 = 2 ^ 208 := (Nat.pow_mul 2 26 8).symm
  have hp9 : (2 ^ 26 : Nat) ^ 9 = 2 ^ 234 := (Nat.pow_mul 2 26 9).symm
  have hH_carry := carry9_symbolic (2 ^ 26) c10.toNat c11.toNat c12.toNat c13.toNat c14.toNat
    c15.toNat c16.toNat c17.toNat c18.toNat d11.toNat d12.toNat d13.toNat d14.toNat d15.toNat
    d16.toNat d17.toNat d18.toNat d19.toNat hd11p.1 hd12p.1 hd13p.1 hd14p.1 hd15p.1 hd16p.1 hd17p.1 hd18p.1 hd19
  have hfold := fold10_symbolic 608 (2 ^ 26)
    c0.toNat c1.toNat c2.toNat c3.toNat c4.toNat c5.toNat c6.toNat c7.toNat c8.toNat c9.toNat
    (c10.toNat % 2 ^ 26) (d11.toNat % 2 ^ 26) (d12.toNat % 2 ^ 26) (d13.toNat % 2 ^ 26)
    (d14.toNat % 2 ^ 26) (d15.toNat % 2 ^ 26) (d16.toNat % 2 ^ 26) (d17.toNat % 2 ^ 26)
    (d18.toNat % 2 ^ 26) d19.toNat
  rw [hH_carry] at hfold
  rw [hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9] at hfold
  rw [hfold]

private theorem poly10_mul (B x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : Nat) :
    (x0 + x1 * B + x2 * B ^ 2 + x3 * B ^ 3 + x4 * B ^ 4 +
     x5 * B ^ 5 + x6 * B ^ 6 + x7 * B ^ 7 + x8 * B ^ 8 + x9 * B ^ 9) *
    (y0 + y1 * B + y2 * B ^ 2 + y3 * B ^ 3 + y4 * B ^ 4 +
     y5 * B ^ 5 + y6 * B ^ 6 + y7 * B ^ 7 + y8 * B ^ 8 + y9 * B ^ 9) =
    (x0 * y0 +
     (x0 * y1 + x1 * y0) * B +
     (x0 * y2 + x1 * y1 + x2 * y0) * B ^ 2 +
     (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) * B ^ 3 +
     (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0) * B ^ 4 +
     (x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1 + x5 * y0) * B ^ 5 +
     (x0 * y6 + x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1 + x6 * y0) * B ^ 6 +
     (x0 * y7 + x1 * y6 + x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2 + x6 * y1 + x7 * y0) * B ^ 7 +
     (x0 * y8 + x1 * y7 + x2 * y6 + x3 * y5 + x4 * y4 + x5 * y3 + x6 * y2 + x7 * y1 + x8 * y0) * B ^ 8 +
     (x0 * y9 + x1 * y8 + x2 * y7 + x3 * y6 + x4 * y5 + x5 * y4 + x6 * y3 + x7 * y2 + x8 * y1 + x9 * y0) * B ^ 9) +
    ((x1 * y9 + x2 * y8 + x3 * y7 + x4 * y6 + x5 * y5 + x6 * y4 + x7 * y3 + x8 * y2 + x9 * y1) +
     (x2 * y9 + x3 * y8 + x4 * y7 + x5 * y6 + x6 * y5 + x7 * y4 + x8 * y3 + x9 * y2) * B +
     (x3 * y9 + x4 * y8 + x5 * y7 + x6 * y6 + x7 * y5 + x8 * y4 + x9 * y3) * B ^ 2 +
     (x4 * y9 + x5 * y8 + x6 * y7 + x7 * y6 + x8 * y5 + x9 * y4) * B ^ 3 +
     (x5 * y9 + x6 * y8 + x7 * y7 + x8 * y6 + x9 * y5) * B ^ 4 +
     (x6 * y9 + x7 * y8 + x8 * y7 + x9 * y6) * B ^ 5 +
     (x7 * y9 + x8 * y8 + x9 * y7) * B ^ 6 +
     (x8 * y9 + x9 * y8) * B ^ 7 +
     (x9 * y9) * B ^ 8) * B ^ 10 := by
  have hm : ∀ (u v i j : Nat), u * B ^ i * (v * B ^ j) = u * v * B ^ (i + j) := by
    intro u v i j
    calc u * B ^ i * (v * B ^ j) = u * v * (B ^ i * B ^ j) := by ac_rfl
      _ = u * v * B ^ (i + j) := by rw [Nat.pow_add]
  have hrow : ∀ (x i : Nat),
      x * B ^ i * (y0 + y1 * B ^ 1 + y2 * B ^ 2 + y3 * B ^ 3 + y4 * B ^ 4 +
        y5 * B ^ 5 + y6 * B ^ 6 + y7 * B ^ 7 + y8 * B ^ 8 + y9 * B ^ 9) =
      x * y0 * B ^ i + x * y1 * B ^ (i + 1) + x * y2 * B ^ (i + 2) + x * y3 * B ^ (i + 3) +
      x * y4 * B ^ (i + 4) + x * y5 * B ^ (i + 5) + x * y6 * B ^ (i + 6) +
      x * y7 * B ^ (i + 7) + x * y8 * B ^ (i + 8) + x * y9 * B ^ (i + 9) := by
    intro x i
    simp only [Nat.mul_add]
    have h0 : x * B ^ i * y0 = x * y0 * B ^ i := by ac_rfl
    rw [h0, hm, hm, hm, hm, hm, hm, hm, hm, hm]
  have hrow0 :
      x0 * (y0 + y1 * B ^ 1 + y2 * B ^ 2 + y3 * B ^ 3 + y4 * B ^ 4 +
        y5 * B ^ 5 + y6 * B ^ 6 + y7 * B ^ 7 + y8 * B ^ 8 + y9 * B ^ 9) =
      x0 * y0 + x0 * y1 * B ^ 1 + x0 * y2 * B ^ 2 + x0 * y3 * B ^ 3 +
      x0 * y4 * B ^ 4 + x0 * y5 * B ^ 5 + x0 * y6 * B ^ 6 +
      x0 * y7 * B ^ 7 + x0 * y8 * B ^ 8 + x0 * y9 * B ^ 9 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
  let Y := y0 + y1 * B ^ 1 + y2 * B ^ 2 + y3 * B ^ 3 + y4 * B ^ 4 +
    y5 * B ^ 5 + y6 * B ^ 6 + y7 * B ^ 7 + y8 * B ^ 8 + y9 * B ^ 9
  have hS1 : x0 * Y + x1 * B ^ 1 * Y =
      x0 * y0 + (x0 * y1 + x1 * y0) * B ^ 1 + (x0 * y2 + x1 * y1) * B ^ 2 +
      (x0 * y3 + x1 * y2) * B ^ 3 + (x0 * y4 + x1 * y3) * B ^ 4 + (x0 * y5 + x1 * y4) * B ^ 5 +
      (x0 * y6 + x1 * y5) * B ^ 6 + (x0 * y7 + x1 * y6) * B ^ 7 + (x0 * y8 + x1 * y7) * B ^ 8 +
      (x0 * y9 + x1 * y8) * B ^ 9 + (x1 * y9) * B ^ 10 := by
    dsimp only [Y]; rw [hrow0, hrow x1 1]; simp only [Nat.reduceAdd, Nat.add_mul]; omega
  have hS2 : (x0 * Y + x1 * B ^ 1 * Y) + x2 * B ^ 2 * Y =
      x0 * y0 + (x0 * y1 + x1 * y0) * B ^ 1 + (x0 * y2 + x1 * y1 + x2 * y0) * B ^ 2 +
      (x0 * y3 + x1 * y2 + x2 * y1) * B ^ 3 + (x0 * y4 + x1 * y3 + x2 * y2) * B ^ 4 +
      (x0 * y5 + x1 * y4 + x2 * y3) * B ^ 5 + (x0 * y6 + x1 * y5 + x2 * y4) * B ^ 6 +
      (x0 * y7 + x1 * y6 + x2 * y5) * B ^ 7 + (x0 * y8 + x1 * y7 + x2 * y6) * B ^ 8 +
      (x0 * y9 + x1 * y8 + x2 * y7) * B ^ 9 + (x1 * y9 + x2 * y8) * B ^ 10 + (x2 * y9) * B ^ 11 := by
    rw [hS1]; dsimp only [Y]; rw [hrow x2 2]; simp only [Nat.reduceAdd, Nat.add_mul]; omega
  have hS3 : ((x0 * Y + x1 * B ^ 1 * Y) + x2 * B ^ 2 * Y) + x3 * B ^ 3 * Y =
      x0 * y0 + (x0 * y1 + x1 * y0) * B ^ 1 + (x0 * y2 + x1 * y1 + x2 * y0) * B ^ 2 +
      (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) * B ^ 3 + (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1) * B ^ 4 +
      (x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2) * B ^ 5 + (x0 * y6 + x1 * y5 + x2 * y4 + x3 * y3) * B ^ 6 +
      (x0 * y7 + x1 * y6 + x2 * y5 + x3 * y4) * B ^ 7 + (x0 * y8 + x1 * y7 + x2 * y6 + x3 * y5) * B ^ 8 +
      (x0 * y9 + x1 * y8 + x2 * y7 + x3 * y6) * B ^ 9 + (x1 * y9 + x2 * y8 + x3 * y7) * B ^ 10 +
      (x2 * y9 + x3 * y8) * B ^ 11 + (x3 * y9) * B ^ 12 := by
    rw [hS2]; dsimp only [Y]; rw [hrow x3 3]; simp only [Nat.reduceAdd, Nat.add_mul]; omega
  have hS4 : (((x0 * Y + x1 * B ^ 1 * Y) + x2 * B ^ 2 * Y) + x3 * B ^ 3 * Y) + x4 * B ^ 4 * Y =
      x0 * y0 + (x0 * y1 + x1 * y0) * B ^ 1 + (x0 * y2 + x1 * y1 + x2 * y0) * B ^ 2 +
      (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) * B ^ 3 + (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0) * B ^ 4 +
      (x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1) * B ^ 5 + (x0 * y6 + x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2) * B ^ 6 +
      (x0 * y7 + x1 * y6 + x2 * y5 + x3 * y4 + x4 * y3) * B ^ 7 + (x0 * y8 + x1 * y7 + x2 * y6 + x3 * y5 + x4 * y4) * B ^ 8 +
      (x0 * y9 + x1 * y8 + x2 * y7 + x3 * y6 + x4 * y5) * B ^ 9 + (x1 * y9 + x2 * y8 + x3 * y7 + x4 * y6) * B ^ 10 +
      (x2 * y9 + x3 * y8 + x4 * y7) * B ^ 11 + (x3 * y9 + x4 * y8) * B ^ 12 + (x4 * y9) * B ^ 13 := by
    rw [hS3]; dsimp only [Y]; rw [hrow x4 4]; simp only [Nat.reduceAdd, Nat.add_mul]; omega
  have hS5 : ((((x0 * Y + x1 * B ^ 1 * Y) + x2 * B ^ 2 * Y) + x3 * B ^ 3 * Y) + x4 * B ^ 4 * Y) + x5 * B ^ 5 * Y =
      x0 * y0 + (x0 * y1 + x1 * y0) * B ^ 1 + (x0 * y2 + x1 * y1 + x2 * y0) * B ^ 2 +
      (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) * B ^ 3 + (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0) * B ^ 4 +
      (x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1 + x5 * y0) * B ^ 5 +
      (x0 * y6 + x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1) * B ^ 6 +
      (x0 * y7 + x1 * y6 + x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2) * B ^ 7 +
      (x0 * y8 + x1 * y7 + x2 * y6 + x3 * y5 + x4 * y4 + x5 * y3) * B ^ 8 +
      (x0 * y9 + x1 * y8 + x2 * y7 + x3 * y6 + x4 * y5 + x5 * y4) * B ^ 9 +
      (x1 * y9 + x2 * y8 + x3 * y7 + x4 * y6 + x5 * y5) * B ^ 10 +
      (x2 * y9 + x3 * y8 + x4 * y7 + x5 * y6) * B ^ 11 + (x3 * y9 + x4 * y8 + x5 * y7) * B ^ 12 +
      (x4 * y9 + x5 * y8) * B ^ 13 + (x5 * y9) * B ^ 14 := by
    rw [hS4]; dsimp only [Y]; rw [hrow x5 5]; simp only [Nat.reduceAdd, Nat.add_mul]; omega
  have hS6 : (((((x0 * Y + x1 * B ^ 1 * Y) + x2 * B ^ 2 * Y) + x3 * B ^ 3 * Y) + x4 * B ^ 4 * Y) + x5 * B ^ 5 * Y) + x6 * B ^ 6 * Y =
      x0 * y0 + (x0 * y1 + x1 * y0) * B ^ 1 + (x0 * y2 + x1 * y1 + x2 * y0) * B ^ 2 +
      (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) * B ^ 3 + (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0) * B ^ 4 +
      (x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1 + x5 * y0) * B ^ 5 +
      (x0 * y6 + x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1 + x6 * y0) * B ^ 6 +
      (x0 * y7 + x1 * y6 + x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2 + x6 * y1) * B ^ 7 +
      (x0 * y8 + x1 * y7 + x2 * y6 + x3 * y5 + x4 * y4 + x5 * y3 + x6 * y2) * B ^ 8 +
      (x0 * y9 + x1 * y8 + x2 * y7 + x3 * y6 + x4 * y5 + x5 * y4 + x6 * y3) * B ^ 9 +
      (x1 * y9 + x2 * y8 + x3 * y7 + x4 * y6 + x5 * y5 + x6 * y4) * B ^ 10 +
      (x2 * y9 + x3 * y8 + x4 * y7 + x5 * y6 + x6 * y5) * B ^ 11 +
      (x3 * y9 + x4 * y8 + x5 * y7 + x6 * y6) * B ^ 12 +
      (x4 * y9 + x5 * y8 + x6 * y7) * B ^ 13 + (x5 * y9 + x6 * y8) * B ^ 14 + (x6 * y9) * B ^ 15 := by
    rw [hS5]; dsimp only [Y]; rw [hrow x6 6]; simp only [Nat.reduceAdd, Nat.add_mul]; omega
  have hS7 : ((((((x0 * Y + x1 * B ^ 1 * Y) + x2 * B ^ 2 * Y) + x3 * B ^ 3 * Y) + x4 * B ^ 4 * Y) + x5 * B ^ 5 * Y) + x6 * B ^ 6 * Y) + x7 * B ^ 7 * Y =
      x0 * y0 + (x0 * y1 + x1 * y0) * B ^ 1 + (x0 * y2 + x1 * y1 + x2 * y0) * B ^ 2 +
      (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) * B ^ 3 + (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0) * B ^ 4 +
      (x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1 + x5 * y0) * B ^ 5 +
      (x0 * y6 + x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1 + x6 * y0) * B ^ 6 +
      (x0 * y7 + x1 * y6 + x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2 + x6 * y1 + x7 * y0) * B ^ 7 +
      (x0 * y8 + x1 * y7 + x2 * y6 + x3 * y5 + x4 * y4 + x5 * y3 + x6 * y2 + x7 * y1) * B ^ 8 +
      (x0 * y9 + x1 * y8 + x2 * y7 + x3 * y6 + x4 * y5 + x5 * y4 + x6 * y3 + x7 * y2) * B ^ 9 +
      (x1 * y9 + x2 * y8 + x3 * y7 + x4 * y6 + x5 * y5 + x6 * y4 + x7 * y3) * B ^ 10 +
      (x2 * y9 + x3 * y8 + x4 * y7 + x5 * y6 + x6 * y5 + x7 * y4) * B ^ 11 +
      (x3 * y9 + x4 * y8 + x5 * y7 + x6 * y6 + x7 * y5) * B ^ 12 +
      (x4 * y9 + x5 * y8 + x6 * y7 + x7 * y6) * B ^ 13 +
      (x5 * y9 + x6 * y8 + x7 * y7) * B ^ 14 + (x6 * y9 + x7 * y8) * B ^ 15 + (x7 * y9) * B ^ 16 := by
    rw [hS6]; dsimp only [Y]; rw [hrow x7 7]; simp only [Nat.reduceAdd, Nat.add_mul]; omega
  have hS8 : (((((((x0 * Y + x1 * B ^ 1 * Y) + x2 * B ^ 2 * Y) + x3 * B ^ 3 * Y) + x4 * B ^ 4 * Y) + x5 * B ^ 5 * Y) + x6 * B ^ 6 * Y) + x7 * B ^ 7 * Y) + x8 * B ^ 8 * Y =
      x0 * y0 + (x0 * y1 + x1 * y0) * B ^ 1 + (x0 * y2 + x1 * y1 + x2 * y0) * B ^ 2 +
      (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) * B ^ 3 + (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0) * B ^ 4 +
      (x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1 + x5 * y0) * B ^ 5 +
      (x0 * y6 + x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1 + x6 * y0) * B ^ 6 +
      (x0 * y7 + x1 * y6 + x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2 + x6 * y1 + x7 * y0) * B ^ 7 +
      (x0 * y8 + x1 * y7 + x2 * y6 + x3 * y5 + x4 * y4 + x5 * y3 + x6 * y2 + x7 * y1 + x8 * y0) * B ^ 8 +
      (x0 * y9 + x1 * y8 + x2 * y7 + x3 * y6 + x4 * y5 + x5 * y4 + x6 * y3 + x7 * y2 + x8 * y1) * B ^ 9 +
      (x1 * y9 + x2 * y8 + x3 * y7 + x4 * y6 + x5 * y5 + x6 * y4 + x7 * y3 + x8 * y2) * B ^ 10 +
      (x2 * y9 + x3 * y8 + x4 * y7 + x5 * y6 + x6 * y5 + x7 * y4 + x8 * y3) * B ^ 11 +
      (x3 * y9 + x4 * y8 + x5 * y7 + x6 * y6 + x7 * y5 + x8 * y4) * B ^ 12 +
      (x4 * y9 + x5 * y8 + x6 * y7 + x7 * y6 + x8 * y5) * B ^ 13 +
      (x5 * y9 + x6 * y8 + x7 * y7 + x8 * y6) * B ^ 14 +
      (x6 * y9 + x7 * y8 + x8 * y7) * B ^ 15 + (x7 * y9 + x8 * y8) * B ^ 16 + (x8 * y9) * B ^ 17 := by
    rw [hS7]; dsimp only [Y]; rw [hrow x8 8]; simp only [Nat.reduceAdd, Nat.add_mul]; omega
  have hS9 : ((((((((x0 * Y + x1 * B ^ 1 * Y) + x2 * B ^ 2 * Y) + x3 * B ^ 3 * Y) + x4 * B ^ 4 * Y) + x5 * B ^ 5 * Y) + x6 * B ^ 6 * Y) + x7 * B ^ 7 * Y) + x8 * B ^ 8 * Y) + x9 * B ^ 9 * Y =
      (x0 * y0 + (x0 * y1 + x1 * y0) * B ^ 1 + (x0 * y2 + x1 * y1 + x2 * y0) * B ^ 2 +
      (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0) * B ^ 3 + (x0 * y4 + x1 * y3 + x2 * y2 + x3 * y1 + x4 * y0) * B ^ 4 +
      (x0 * y5 + x1 * y4 + x2 * y3 + x3 * y2 + x4 * y1 + x5 * y0) * B ^ 5 +
      (x0 * y6 + x1 * y5 + x2 * y4 + x3 * y3 + x4 * y2 + x5 * y1 + x6 * y0) * B ^ 6 +
      (x0 * y7 + x1 * y6 + x2 * y5 + x3 * y4 + x4 * y3 + x5 * y2 + x6 * y1 + x7 * y0) * B ^ 7 +
      (x0 * y8 + x1 * y7 + x2 * y6 + x3 * y5 + x4 * y4 + x5 * y3 + x6 * y2 + x7 * y1 + x8 * y0) * B ^ 8 +
      (x0 * y9 + x1 * y8 + x2 * y7 + x3 * y6 + x4 * y5 + x5 * y4 + x6 * y3 + x7 * y2 + x8 * y1 + x9 * y0) * B ^ 9) +
      ((x1 * y9 + x2 * y8 + x3 * y7 + x4 * y6 + x5 * y5 + x6 * y4 + x7 * y3 + x8 * y2 + x9 * y1) +
      (x2 * y9 + x3 * y8 + x4 * y7 + x5 * y6 + x6 * y5 + x7 * y4 + x8 * y3 + x9 * y2) * B ^ 1 +
      (x3 * y9 + x4 * y8 + x5 * y7 + x6 * y6 + x7 * y5 + x8 * y4 + x9 * y3) * B ^ 2 +
      (x4 * y9 + x5 * y8 + x6 * y7 + x7 * y6 + x8 * y5 + x9 * y4) * B ^ 3 +
      (x5 * y9 + x6 * y8 + x7 * y7 + x8 * y6 + x9 * y5) * B ^ 4 +
      (x6 * y9 + x7 * y8 + x8 * y7 + x9 * y6) * B ^ 5 +
      (x7 * y9 + x8 * y8 + x9 * y7) * B ^ 6 +
      (x8 * y9 + x9 * y8) * B ^ 7 +
      (x9 * y9) * B ^ 8) * B ^ 10 := by
    rw [hS8]; dsimp only [Y]; rw [hrow x9 9]
    simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.reduceAdd]; omega
  have hY : y0 + y1 * B + y2 * B ^ 2 + y3 * B ^ 3 + y4 * B ^ 4 +
      y5 * B ^ 5 + y6 * B ^ 6 + y7 * B ^ 7 + y8 * B ^ 8 + y9 * B ^ 9 = Y := by
    dsimp only [Y]; rw [Nat.pow_one]
  rw [hY]
  have hlhs : (x0 + x1 * B + x2 * B ^ 2 + x3 * B ^ 3 + x4 * B ^ 4 +
      x5 * B ^ 5 + x6 * B ^ 6 + x7 * B ^ 7 + x8 * B ^ 8 + x9 * B ^ 9) * Y =
      x0 * Y + x1 * B * Y + x2 * B ^ 2 * Y + x3 * B ^ 3 * Y + x4 * B ^ 4 * Y +
      x5 * B ^ 5 * Y + x6 * B ^ 6 * Y + x7 * B ^ 7 * Y + x8 * B ^ 8 * Y + x9 * B ^ 9 * Y := by
    simp only [Nat.add_mul]
  rw [hlhs]
  simpa only [Nat.pow_one] using hS9

/-- Modular multiplication soundness of `Ed25519.Fe.mul` (10×10 schoolbook + `2^260 ≡ 608 mod p`). -/
theorem fe_mul_spec (a b : Ed25519.Fe) (ha : FeBounded a) (hb : FeBounded b) :
    FeBounded (Ed25519.Fe.mul a b) ∧
    feVal (Ed25519.Fe.mul a b) % p25519 = (feVal a * feVal b) % p25519 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
  have hm : ∀ (x y : UInt64), x.toNat < 2 ^ 27 → y.toNat < 2 ^ 27 →
      (x * y).toNat = x.toNat * y.toNat ∧ (x * y).toNat < 1 * 2 ^ 54 := by
    intro x y hx hy
    have hmul := Nat.mul_lt_mul_of_lt_of_lt hx hy
    have hpow : (2 ^ 27 : Nat) * 2 ^ 27 = 2 ^ 54 := by decide
    have hlt54 : x.toNat * y.toNat < 2 ^ 54 := by omega
    have heq : (x * y).toNat = x.toNat * y.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨heq, by omega⟩
  have hpa : ∀ (x a' b' : UInt64) (k : Nat),
      k ≤ 9 → x.toNat < k * 2 ^ 54 → a'.toNat < 2 ^ 27 → b'.toNat < 2 ^ 27 →
      (x + a' * b').toNat = x.toNat + a'.toNat * b'.toNat ∧ (x + a' * b').toNat < (k + 1) * 2 ^ 54 := by
    intro x a' b' k hk hx ha' hb'
    obtain ⟨hp, hlt⟩ := hm a' b' ha' hb'
    have heq : (x + a' * b').toNat = x.toNat + a'.toNat * b'.toNat := by
      rw [UInt64.toNat_add, hp]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨heq, ?_⟩
    rw [heq, Nat.add_mul, Nat.one_mul]; omega
  rw [mul25519_eq]
  dsimp only
  have hc0 : (a.l0 * b.l0).toNat = a.l0.toNat * b.l0.toNat ∧ (a.l0 * b.l0).toNat < 10 * 2 ^ 54 := by
    obtain ⟨e, l⟩ := hm a.l0 b.l0 ha0 hb0; exact ⟨e, Nat.lt_trans l (by decide)⟩
  have hc1 : (a.l0 * b.l1 + a.l1 * b.l0).toNat = a.l0.toNat * b.l1.toNat + a.l1.toNat * b.l0.toNat ∧
      (a.l0 * b.l1 + a.l1 * b.l0).toNat < 10 * 2 ^ 54 := by
    have h0 := hm a.l0 b.l1 ha0 hb1
    have h1 := hpa _ a.l1 b.l0 1 (by decide) h0.2 ha1 hb0
    rw [h0.1] at h1; exact ⟨h1.1, Nat.lt_trans h1.2 (by decide)⟩
  have hc2 : (a.l0 * b.l2 + a.l1 * b.l1 + a.l2 * b.l0).toNat =
      a.l0.toNat * b.l2.toNat + a.l1.toNat * b.l1.toNat + a.l2.toNat * b.l0.toNat ∧
      (a.l0 * b.l2 + a.l1 * b.l1 + a.l2 * b.l0).toNat < 10 * 2 ^ 54 := by
    have h0 := hm a.l0 b.l2 ha0 hb2
    have h1 := hpa _ a.l1 b.l1 1 (by decide) h0.2 ha1 hb1
    have h2 := hpa _ a.l2 b.l0 2 (by decide) h1.2 ha2 hb0
    rw [h1.1, h0.1] at h2; exact ⟨h2.1, Nat.lt_trans h2.2 (by decide)⟩
  have hc3 : (a.l0 * b.l3 + a.l1 * b.l2 + a.l2 * b.l1 + a.l3 * b.l0).toNat =
      a.l0.toNat * b.l3.toNat + a.l1.toNat * b.l2.toNat + a.l2.toNat * b.l1.toNat + a.l3.toNat * b.l0.toNat ∧
      (a.l0 * b.l3 + a.l1 * b.l2 + a.l2 * b.l1 + a.l3 * b.l0).toNat < 10 * 2 ^ 54 := by
    have h0 := hm a.l0 b.l3 ha0 hb3
    have h1 := hpa _ a.l1 b.l2 1 (by decide) h0.2 ha1 hb2
    have h2 := hpa _ a.l2 b.l1 2 (by decide) h1.2 ha2 hb1
    have h3 := hpa _ a.l3 b.l0 3 (by decide) h2.2 ha3 hb0
    rw [h2.1, h1.1, h0.1] at h3; exact ⟨h3.1, Nat.lt_trans h3.2 (by decide)⟩
  have hc4 : (a.l0 * b.l4 + a.l1 * b.l3 + a.l2 * b.l2 + a.l3 * b.l1 + a.l4 * b.l0).toNat =
      a.l0.toNat * b.l4.toNat + a.l1.toNat * b.l3.toNat + a.l2.toNat * b.l2.toNat + a.l3.toNat * b.l1.toNat + a.l4.toNat * b.l0.toNat ∧
      (a.l0 * b.l4 + a.l1 * b.l3 + a.l2 * b.l2 + a.l3 * b.l1 + a.l4 * b.l0).toNat < 10 * 2 ^ 54 := by
    have h0 := hm a.l0 b.l4 ha0 hb4
    have h1 := hpa _ a.l1 b.l3 1 (by decide) h0.2 ha1 hb3
    have h2 := hpa _ a.l2 b.l2 2 (by decide) h1.2 ha2 hb2
    have h3 := hpa _ a.l3 b.l1 3 (by decide) h2.2 ha3 hb1
    have h4 := hpa _ a.l4 b.l0 4 (by decide) h3.2 ha4 hb0
    rw [h3.1, h2.1, h1.1, h0.1] at h4; exact ⟨h4.1, Nat.lt_trans h4.2 (by decide)⟩
  have hc5 : (a.l0 * b.l5 + a.l1 * b.l4 + a.l2 * b.l3 + a.l3 * b.l2 + a.l4 * b.l1 + a.l5 * b.l0).toNat =
      a.l0.toNat * b.l5.toNat + a.l1.toNat * b.l4.toNat + a.l2.toNat * b.l3.toNat + a.l3.toNat * b.l2.toNat + a.l4.toNat * b.l1.toNat + a.l5.toNat * b.l0.toNat ∧
      (a.l0 * b.l5 + a.l1 * b.l4 + a.l2 * b.l3 + a.l3 * b.l2 + a.l4 * b.l1 + a.l5 * b.l0).toNat < 10 * 2 ^ 54 := by
    have h0 := hm a.l0 b.l5 ha0 hb5
    have h1 := hpa _ a.l1 b.l4 1 (by decide) h0.2 ha1 hb4
    have h2 := hpa _ a.l2 b.l3 2 (by decide) h1.2 ha2 hb3
    have h3 := hpa _ a.l3 b.l2 3 (by decide) h2.2 ha3 hb2
    have h4 := hpa _ a.l4 b.l1 4 (by decide) h3.2 ha4 hb1
    have h5 := hpa _ a.l5 b.l0 5 (by decide) h4.2 ha5 hb0
    rw [h4.1, h3.1, h2.1, h1.1, h0.1] at h5; exact ⟨h5.1, Nat.lt_trans h5.2 (by decide)⟩
  have hc6 : (a.l0 * b.l6 + a.l1 * b.l5 + a.l2 * b.l4 + a.l3 * b.l3 + a.l4 * b.l2 + a.l5 * b.l1 + a.l6 * b.l0).toNat =
      a.l0.toNat * b.l6.toNat + a.l1.toNat * b.l5.toNat + a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat + a.l5.toNat * b.l1.toNat + a.l6.toNat * b.l0.toNat ∧
      (a.l0 * b.l6 + a.l1 * b.l5 + a.l2 * b.l4 + a.l3 * b.l3 + a.l4 * b.l2 + a.l5 * b.l1 + a.l6 * b.l0).toNat < 10 * 2 ^ 54 := by
    have h0 := hm a.l0 b.l6 ha0 hb6
    have h1 := hpa _ a.l1 b.l5 1 (by decide) h0.2 ha1 hb5
    have h2 := hpa _ a.l2 b.l4 2 (by decide) h1.2 ha2 hb4
    have h3 := hpa _ a.l3 b.l3 3 (by decide) h2.2 ha3 hb3
    have h4 := hpa _ a.l4 b.l2 4 (by decide) h3.2 ha4 hb2
    have h5 := hpa _ a.l5 b.l1 5 (by decide) h4.2 ha5 hb1
    have h6 := hpa _ a.l6 b.l0 6 (by decide) h5.2 ha6 hb0
    rw [h5.1, h4.1, h3.1, h2.1, h1.1, h0.1] at h6; exact ⟨h6.1, Nat.lt_trans h6.2 (by decide)⟩
  have hc7 : (a.l0 * b.l7 + a.l1 * b.l6 + a.l2 * b.l5 + a.l3 * b.l4 + a.l4 * b.l3 + a.l5 * b.l2 + a.l6 * b.l1 + a.l7 * b.l0).toNat =
      a.l0.toNat * b.l7.toNat + a.l1.toNat * b.l6.toNat + a.l2.toNat * b.l5.toNat + a.l3.toNat * b.l4.toNat + a.l4.toNat * b.l3.toNat + a.l5.toNat * b.l2.toNat + a.l6.toNat * b.l1.toNat + a.l7.toNat * b.l0.toNat ∧
      (a.l0 * b.l7 + a.l1 * b.l6 + a.l2 * b.l5 + a.l3 * b.l4 + a.l4 * b.l3 + a.l5 * b.l2 + a.l6 * b.l1 + a.l7 * b.l0).toNat < 10 * 2 ^ 54 := by
    have h0 := hm a.l0 b.l7 ha0 hb7
    have h1 := hpa _ a.l1 b.l6 1 (by decide) h0.2 ha1 hb6
    have h2 := hpa _ a.l2 b.l5 2 (by decide) h1.2 ha2 hb5
    have h3 := hpa _ a.l3 b.l4 3 (by decide) h2.2 ha3 hb4
    have h4 := hpa _ a.l4 b.l3 4 (by decide) h3.2 ha4 hb3
    have h5 := hpa _ a.l5 b.l2 5 (by decide) h4.2 ha5 hb2
    have h6 := hpa _ a.l6 b.l1 6 (by decide) h5.2 ha6 hb1
    have h7 := hpa _ a.l7 b.l0 7 (by decide) h6.2 ha7 hb0
    rw [h6.1, h5.1, h4.1, h3.1, h2.1, h1.1, h0.1] at h7; exact ⟨h7.1, Nat.lt_trans h7.2 (by decide)⟩
  have hc8 : (a.l0 * b.l8 + a.l1 * b.l7 + a.l2 * b.l6 + a.l3 * b.l5 + a.l4 * b.l4 + a.l5 * b.l3 + a.l6 * b.l2 + a.l7 * b.l1 + a.l8 * b.l0).toNat =
      a.l0.toNat * b.l8.toNat + a.l1.toNat * b.l7.toNat + a.l2.toNat * b.l6.toNat + a.l3.toNat * b.l5.toNat + a.l4.toNat * b.l4.toNat + a.l5.toNat * b.l3.toNat + a.l6.toNat * b.l2.toNat + a.l7.toNat * b.l1.toNat + a.l8.toNat * b.l0.toNat ∧
      (a.l0 * b.l8 + a.l1 * b.l7 + a.l2 * b.l6 + a.l3 * b.l5 + a.l4 * b.l4 + a.l5 * b.l3 + a.l6 * b.l2 + a.l7 * b.l1 + a.l8 * b.l0).toNat < 10 * 2 ^ 54 := by
    have h0 := hm a.l0 b.l8 ha0 hb8
    have h1 := hpa _ a.l1 b.l7 1 (by decide) h0.2 ha1 hb7
    have h2 := hpa _ a.l2 b.l6 2 (by decide) h1.2 ha2 hb6
    have h3 := hpa _ a.l3 b.l5 3 (by decide) h2.2 ha3 hb5
    have h4 := hpa _ a.l4 b.l4 4 (by decide) h3.2 ha4 hb4
    have h5 := hpa _ a.l5 b.l3 5 (by decide) h4.2 ha5 hb3
    have h6 := hpa _ a.l6 b.l2 6 (by decide) h5.2 ha6 hb2
    have h7 := hpa _ a.l7 b.l1 7 (by decide) h6.2 ha7 hb1
    have h8 := hpa _ a.l8 b.l0 8 (by decide) h7.2 ha8 hb0
    rw [h7.1, h6.1, h5.1, h4.1, h3.1, h2.1, h1.1, h0.1] at h8; exact ⟨h8.1, Nat.lt_trans h8.2 (by decide)⟩
  have hc9 : (a.l0 * b.l9 + a.l1 * b.l8 + a.l2 * b.l7 + a.l3 * b.l6 + a.l4 * b.l5 + a.l5 * b.l4 + a.l6 * b.l3 + a.l7 * b.l2 + a.l8 * b.l1 + a.l9 * b.l0).toNat =
      a.l0.toNat * b.l9.toNat + a.l1.toNat * b.l8.toNat + a.l2.toNat * b.l7.toNat + a.l3.toNat * b.l6.toNat + a.l4.toNat * b.l5.toNat + a.l5.toNat * b.l4.toNat + a.l6.toNat * b.l3.toNat + a.l7.toNat * b.l2.toNat + a.l8.toNat * b.l1.toNat + a.l9.toNat * b.l0.toNat ∧
      (a.l0 * b.l9 + a.l1 * b.l8 + a.l2 * b.l7 + a.l3 * b.l6 + a.l4 * b.l5 + a.l5 * b.l4 + a.l6 * b.l3 + a.l7 * b.l2 + a.l8 * b.l1 + a.l9 * b.l0).toNat < 10 * 2 ^ 54 := by
    have h0 := hm a.l0 b.l9 ha0 hb9
    have h1 := hpa _ a.l1 b.l8 1 (by decide) h0.2 ha1 hb8
    have h2 := hpa _ a.l2 b.l7 2 (by decide) h1.2 ha2 hb7
    have h3 := hpa _ a.l3 b.l6 3 (by decide) h2.2 ha3 hb6
    have h4 := hpa _ a.l4 b.l5 4 (by decide) h3.2 ha4 hb5
    have h5 := hpa _ a.l5 b.l4 5 (by decide) h4.2 ha5 hb4
    have h6 := hpa _ a.l6 b.l3 6 (by decide) h5.2 ha6 hb3
    have h7 := hpa _ a.l7 b.l2 7 (by decide) h6.2 ha7 hb2
    have h8 := hpa _ a.l8 b.l1 8 (by decide) h7.2 ha8 hb1
    have h9 := hpa _ a.l9 b.l0 9 (by decide) h8.2 ha9 hb0
    rw [h8.1, h7.1, h6.1, h5.1, h4.1, h3.1, h2.1, h1.1, h0.1] at h9; exact h9
  have hc10 : (a.l1 * b.l9 + a.l2 * b.l8 + a.l3 * b.l7 + a.l4 * b.l6 + a.l5 * b.l5 + a.l6 * b.l4 + a.l7 * b.l3 + a.l8 * b.l2 + a.l9 * b.l1).toNat =
      a.l1.toNat * b.l9.toNat + a.l2.toNat * b.l8.toNat + a.l3.toNat * b.l7.toNat + a.l4.toNat * b.l6.toNat + a.l5.toNat * b.l5.toNat + a.l6.toNat * b.l4.toNat + a.l7.toNat * b.l3.toNat + a.l8.toNat * b.l2.toNat + a.l9.toNat * b.l1.toNat ∧
      (a.l1 * b.l9 + a.l2 * b.l8 + a.l3 * b.l7 + a.l4 * b.l6 + a.l5 * b.l5 + a.l6 * b.l4 + a.l7 * b.l3 + a.l8 * b.l2 + a.l9 * b.l1).toNat < 9 * 2 ^ 54 := by
    have h0 := hm a.l1 b.l9 ha1 hb9
    have h1 := hpa _ a.l2 b.l8 1 (by decide) h0.2 ha2 hb8
    have h2 := hpa _ a.l3 b.l7 2 (by decide) h1.2 ha3 hb7
    have h3 := hpa _ a.l4 b.l6 3 (by decide) h2.2 ha4 hb6
    have h4 := hpa _ a.l5 b.l5 4 (by decide) h3.2 ha5 hb5
    have h5 := hpa _ a.l6 b.l4 5 (by decide) h4.2 ha6 hb4
    have h6 := hpa _ a.l7 b.l3 6 (by decide) h5.2 ha7 hb3
    have h7 := hpa _ a.l8 b.l2 7 (by decide) h6.2 ha8 hb2
    have h8 := hpa _ a.l9 b.l1 8 (by decide) h7.2 ha9 hb1
    rw [h7.1, h6.1, h5.1, h4.1, h3.1, h2.1, h1.1, h0.1] at h8; exact h8
  have hc11 : (a.l2 * b.l9 + a.l3 * b.l8 + a.l4 * b.l7 + a.l5 * b.l6 + a.l6 * b.l5 + a.l7 * b.l4 + a.l8 * b.l3 + a.l9 * b.l2).toNat =
      a.l2.toNat * b.l9.toNat + a.l3.toNat * b.l8.toNat + a.l4.toNat * b.l7.toNat + a.l5.toNat * b.l6.toNat + a.l6.toNat * b.l5.toNat + a.l7.toNat * b.l4.toNat + a.l8.toNat * b.l3.toNat + a.l9.toNat * b.l2.toNat ∧
      (a.l2 * b.l9 + a.l3 * b.l8 + a.l4 * b.l7 + a.l5 * b.l6 + a.l6 * b.l5 + a.l7 * b.l4 + a.l8 * b.l3 + a.l9 * b.l2).toNat < 9 * 2 ^ 54 := by
    have h0 := hm a.l2 b.l9 ha2 hb9
    have h1 := hpa _ a.l3 b.l8 1 (by decide) h0.2 ha3 hb8
    have h2 := hpa _ a.l4 b.l7 2 (by decide) h1.2 ha4 hb7
    have h3 := hpa _ a.l5 b.l6 3 (by decide) h2.2 ha5 hb6
    have h4 := hpa _ a.l6 b.l5 4 (by decide) h3.2 ha6 hb5
    have h5 := hpa _ a.l7 b.l4 5 (by decide) h4.2 ha7 hb4
    have h6 := hpa _ a.l8 b.l3 6 (by decide) h5.2 ha8 hb3
    have h7 := hpa _ a.l9 b.l2 7 (by decide) h6.2 ha9 hb2
    rw [h6.1, h5.1, h4.1, h3.1, h2.1, h1.1, h0.1] at h7; exact ⟨h7.1, Nat.lt_trans h7.2 (by decide)⟩
  have hc12 : (a.l3 * b.l9 + a.l4 * b.l8 + a.l5 * b.l7 + a.l6 * b.l6 + a.l7 * b.l5 + a.l8 * b.l4 + a.l9 * b.l3).toNat =
      a.l3.toNat * b.l9.toNat + a.l4.toNat * b.l8.toNat + a.l5.toNat * b.l7.toNat + a.l6.toNat * b.l6.toNat + a.l7.toNat * b.l5.toNat + a.l8.toNat * b.l4.toNat + a.l9.toNat * b.l3.toNat ∧
      (a.l3 * b.l9 + a.l4 * b.l8 + a.l5 * b.l7 + a.l6 * b.l6 + a.l7 * b.l5 + a.l8 * b.l4 + a.l9 * b.l3).toNat < 9 * 2 ^ 54 := by
    have h0 := hm a.l3 b.l9 ha3 hb9
    have h1 := hpa _ a.l4 b.l8 1 (by decide) h0.2 ha4 hb8
    have h2 := hpa _ a.l5 b.l7 2 (by decide) h1.2 ha5 hb7
    have h3 := hpa _ a.l6 b.l6 3 (by decide) h2.2 ha6 hb6
    have h4 := hpa _ a.l7 b.l5 4 (by decide) h3.2 ha7 hb5
    have h5 := hpa _ a.l8 b.l4 5 (by decide) h4.2 ha8 hb4
    have h6 := hpa _ a.l9 b.l3 6 (by decide) h5.2 ha9 hb3
    rw [h5.1, h4.1, h3.1, h2.1, h1.1, h0.1] at h6; exact ⟨h6.1, Nat.lt_trans h6.2 (by decide)⟩
  have hc13 : (a.l4 * b.l9 + a.l5 * b.l8 + a.l6 * b.l7 + a.l7 * b.l6 + a.l8 * b.l5 + a.l9 * b.l4).toNat =
      a.l4.toNat * b.l9.toNat + a.l5.toNat * b.l8.toNat + a.l6.toNat * b.l7.toNat + a.l7.toNat * b.l6.toNat + a.l8.toNat * b.l5.toNat + a.l9.toNat * b.l4.toNat ∧
      (a.l4 * b.l9 + a.l5 * b.l8 + a.l6 * b.l7 + a.l7 * b.l6 + a.l8 * b.l5 + a.l9 * b.l4).toNat < 9 * 2 ^ 54 := by
    have h0 := hm a.l4 b.l9 ha4 hb9
    have h1 := hpa _ a.l5 b.l8 1 (by decide) h0.2 ha5 hb8
    have h2 := hpa _ a.l6 b.l7 2 (by decide) h1.2 ha6 hb7
    have h3 := hpa _ a.l7 b.l6 3 (by decide) h2.2 ha7 hb6
    have h4 := hpa _ a.l8 b.l5 4 (by decide) h3.2 ha8 hb5
    have h5 := hpa _ a.l9 b.l4 5 (by decide) h4.2 ha9 hb4
    rw [h4.1, h3.1, h2.1, h1.1, h0.1] at h5; exact ⟨h5.1, Nat.lt_trans h5.2 (by decide)⟩
  have hc14 : (a.l5 * b.l9 + a.l6 * b.l8 + a.l7 * b.l7 + a.l8 * b.l6 + a.l9 * b.l5).toNat =
      a.l5.toNat * b.l9.toNat + a.l6.toNat * b.l8.toNat + a.l7.toNat * b.l7.toNat + a.l8.toNat * b.l6.toNat + a.l9.toNat * b.l5.toNat ∧
      (a.l5 * b.l9 + a.l6 * b.l8 + a.l7 * b.l7 + a.l8 * b.l6 + a.l9 * b.l5).toNat < 9 * 2 ^ 54 := by
    have h0 := hm a.l5 b.l9 ha5 hb9
    have h1 := hpa _ a.l6 b.l8 1 (by decide) h0.2 ha6 hb8
    have h2 := hpa _ a.l7 b.l7 2 (by decide) h1.2 ha7 hb7
    have h3 := hpa _ a.l8 b.l6 3 (by decide) h2.2 ha8 hb6
    have h4 := hpa _ a.l9 b.l5 4 (by decide) h3.2 ha9 hb5
    rw [h3.1, h2.1, h1.1, h0.1] at h4; exact ⟨h4.1, Nat.lt_trans h4.2 (by decide)⟩
  have hc15 : (a.l6 * b.l9 + a.l7 * b.l8 + a.l8 * b.l7 + a.l9 * b.l6).toNat =
      a.l6.toNat * b.l9.toNat + a.l7.toNat * b.l8.toNat + a.l8.toNat * b.l7.toNat + a.l9.toNat * b.l6.toNat ∧
      (a.l6 * b.l9 + a.l7 * b.l8 + a.l8 * b.l7 + a.l9 * b.l6).toNat < 9 * 2 ^ 54 := by
    have h0 := hm a.l6 b.l9 ha6 hb9
    have h1 := hpa _ a.l7 b.l8 1 (by decide) h0.2 ha7 hb8
    have h2 := hpa _ a.l8 b.l7 2 (by decide) h1.2 ha8 hb7
    have h3 := hpa _ a.l9 b.l6 3 (by decide) h2.2 ha9 hb6
    rw [h2.1, h1.1, h0.1] at h3; exact ⟨h3.1, Nat.lt_trans h3.2 (by decide)⟩
  have hc16 : (a.l7 * b.l9 + a.l8 * b.l8 + a.l9 * b.l7).toNat =
      a.l7.toNat * b.l9.toNat + a.l8.toNat * b.l8.toNat + a.l9.toNat * b.l7.toNat ∧
      (a.l7 * b.l9 + a.l8 * b.l8 + a.l9 * b.l7).toNat < 9 * 2 ^ 54 := by
    have h0 := hm a.l7 b.l9 ha7 hb9
    have h1 := hpa _ a.l8 b.l8 1 (by decide) h0.2 ha8 hb8
    have h2 := hpa _ a.l9 b.l7 2 (by decide) h1.2 ha9 hb7
    rw [h1.1, h0.1] at h2; exact ⟨h2.1, Nat.lt_trans h2.2 (by decide)⟩
  have hc17 : (a.l8 * b.l9 + a.l9 * b.l8).toNat = a.l8.toNat * b.l9.toNat + a.l9.toNat * b.l8.toNat ∧
      (a.l8 * b.l9 + a.l9 * b.l8).toNat < 9 * 2 ^ 54 := by
    have h0 := hm a.l8 b.l9 ha8 hb9
    have h1 := hpa _ a.l9 b.l8 1 (by decide) h0.2 ha9 hb8
    rw [h0.1] at h1; exact ⟨h1.1, Nat.lt_trans h1.2 (by decide)⟩
  have hc18 : (a.l9 * b.l9).toNat = a.l9.toNat * b.l9.toNat ∧ (a.l9 * b.l9).toNat < 9 * 2 ^ 54 := by
    obtain ⟨e, l⟩ := hm a.l9 b.l9 ha9 hb9; exact ⟨e, Nat.lt_trans l (by decide)⟩
  have htail := mul25519Tail_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hc0.2 hc1.2 hc2.2 hc3.2 hc4.2 hc5.2 hc6.2 hc7.2 hc8.2 hc9.2
    hc10.2 hc11.2 hc12.2 hc13.2 hc14.2 hc15.2 hc16.2 hc17.2 hc18.2
  refine ⟨htail.1, ?_⟩
  rw [htail.2, hc0.1, hc1.1, hc2.1, hc3.1, hc4.1, hc5.1, hc6.1, hc7.1, hc8.1, hc9.1,
      hc10.1, hc11.1, hc12.1, hc13.1, hc14.1, hc15.1, hc16.1, hc17.1, hc18.1]
  have hp2 : (2 ^ 26 : Nat) ^ 2 = 2 ^ 52 := (Nat.pow_mul 2 26 2).symm
  have hp3 : (2 ^ 26 : Nat) ^ 3 = 2 ^ 78 := (Nat.pow_mul 2 26 3).symm
  have hp4 : (2 ^ 26 : Nat) ^ 4 = 2 ^ 104 := (Nat.pow_mul 2 26 4).symm
  have hp5 : (2 ^ 26 : Nat) ^ 5 = 2 ^ 130 := (Nat.pow_mul 2 26 5).symm
  have hp6 : (2 ^ 26 : Nat) ^ 6 = 2 ^ 156 := (Nat.pow_mul 2 26 6).symm
  have hp7 : (2 ^ 26 : Nat) ^ 7 = 2 ^ 182 := (Nat.pow_mul 2 26 7).symm
  have hp8 : (2 ^ 26 : Nat) ^ 8 = 2 ^ 208 := (Nat.pow_mul 2 26 8).symm
  have hp9 : (2 ^ 26 : Nat) ^ 9 = 2 ^ 234 := (Nat.pow_mul 2 26 9).symm
  have hp10 : (2 ^ 26 : Nat) ^ 10 = 32 * 2 ^ 255 := by
    have h1 : (2 ^ 26 : Nat) ^ 10 = (2 ^ 26) ^ 5 * (2 ^ 26) ^ 5 := Nat.pow_add (2 ^ 26) 5 5
    have h2 : (2 ^ 130 : Nat) = 32 * 2 ^ 125 := by decide
    have h3 : (2 ^ 125 : Nat) * 2 ^ 130 = 2 ^ 255 := (Nat.pow_add 2 125 130).symm
    rw [h1, hp5, h2, Nat.mul_assoc, h3]
  have hprod := poly10_mul (2 ^ 26)
    a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat
    a.l5.toNat a.l6.toNat a.l7.toNat a.l8.toNat a.l9.toNat
    b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat b.l4.toNat
    b.l5.toNat b.l6.toNat b.l7.toNat b.l8.toNat b.l9.toNat
  rw [hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10] at hprod
  have hmod_H : ∀ L H : Nat, (L + 608 * H) % p25519 = (L + H * (32 * 2 ^ 255)) % p25519 := by
    intro L H
    rw [two_pow_260_eq, Nat.mul_add, Nat.mul_comm H (32 * p25519), Nat.mul_assoc 32 p25519,
        Nat.mul_comm p25519 H, ← Nat.mul_assoc, Nat.mul_comm H 608,
        Nat.add_comm (32 * H * p25519) (608 * H), ← Nat.add_assoc, Nat.add_mul_mod_self_right]
  unfold feVal
  rw [hprod]
  exact hmod_H _ _

private instance : Std.Associative (α := UInt64) (· + ·) where
  assoc a b c := by apply UInt64.eq_of_toBitVec_eq; simp only [UInt64.toBitVec_add, BitVec.add_assoc]

private instance : Std.Commutative (α := UInt64) (· + ·) where
  comm a b := by apply UInt64.eq_of_toBitVec_eq; simp only [UInt64.toBitVec_add, BitVec.add_comm]

/-- `Ed25519.Fe.sq` agrees with `Ed25519.Fe.mul a a` modulo `p = 2^255 - 19` and preserves `FeBounded`. -/
theorem fe_sq_spec (a : Ed25519.Fe) (ha : FeBounded a) :
    FeBounded (Ed25519.Fe.sq a) ∧
    feVal (Ed25519.Fe.sq a) % p25519 = (feVal a * feVal a) % p25519 := by
  have heq : Ed25519.Fe.sq a = Ed25519.Fe.mul a a := by
    rw [sq25519_eq, mul25519_eq]
    dsimp only
    have hdbl : ∀ (x y : UInt64), x * 2 * y = x * y + y * x := by
      intro x y
      apply UInt64.eq_of_toBitVec_eq
      simp only [UInt64.toBitVec_mul, UInt64.toBitVec_add]
      have h2 : (2 : UInt64).toBitVec = 1#64 + 1#64 := rfl
      rw [h2, BitVec.mul_add, BitVec.mul_one, BitVec.add_mul, BitVec.mul_comm y.toBitVec x.toBitVec]
    congr 1 <;> simp only [hdbl] <;> ac_rfl
  rw [heq]
  exact fe_mul_spec a a ha ha

-- ------------------------------------------------------------------ Fe.toBytes / Fe.isZero / Fe.eq

/-- Unconditional packing-loop output size: packing ANY 10-limb array produces 32 bytes. -/
private theorem fe_pack_size (l : Array UInt64) :
    (forIn (m := Id) [0:10] (ByteArray.emptyWithCapacity 32, (0 : UInt64), (0 : UInt64))
      fun i (st : ByteArray × UInt64 × UInt64) =>
        let acc1 := st.2.1 ||| (l[i]! <<< st.2.2)
        let nb1 := st.2.2 + 26
        let r := forIn (m := Id) Lean.Loop.mk (st.1, acc1, nb1)
          fun _ (s : ByteArray × UInt64 × UInt64) =>
            if (decide (s.2.2 ≥ 8) && decide (s.1.size < 32)) = true then
              .yield (s.1.push s.2.1.toUInt8, s.2.1 >>> 8, s.2.2 - 8)
            else .done s
        .yield r).1.size = 32 := by
  have hinner : ∀ (out : ByteArray) (acc : UInt64) (nb : UInt64),
      out.size ≤ 32 → nb.toNat ≤ 34 → 8 * out.size + nb.toNat ≤ 260 →
      let r := forIn (m := Id) Lean.Loop.mk (out, acc, nb)
        fun _ (s : ByteArray × UInt64 × UInt64) =>
          if (decide (s.2.2 ≥ 8) && decide (s.1.size < 32)) = true then
            .yield (s.1.push s.2.1.toUInt8, s.2.1 >>> 8, s.2.2 - 8)
          else .done s
      r.1.size ≤ 32 ∧ 8 * r.1.size + r.2.2.toNat = 8 * out.size + nb.toNat ∧
      (r.2.2.toNat < 8 ∨ r.1.size = 32) := by
    intro out acc nb hsz hnb htot
    apply loop_induction
      (inv := fun (s : ByteArray × UInt64 × UInt64) =>
        s.1.size ≤ 32 ∧ s.2.2.toNat ≤ 34 ∧ 8 * s.1.size + s.2.2.toNat = 8 * out.size + nb.toNat)
      (measure := fun s => s.2.2.toNat)
      (post := fun s => s.1.size ≤ 32 ∧ 8 * s.1.size + s.2.2.toNat = 8 * out.size + nb.toNat ∧
        (s.2.2.toNat < 8 ∨ s.1.size = 32))
    · intro ⟨o, a, n⟩ ⟨ho, hn, hsum⟩
      dsimp only at ho hn hsum
      by_cases hcond : (decide (n ≥ 8) && decide (o.size < 32)) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hn8_u, ho_lt⟩
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hn8 : 8 ≤ n.toNat := by change (8 : UInt64).toNat ≤ n.toNat at hn8_u; omega
        have hsub : (n - 8).toNat = n.toNat - 8 := by
          rw [UInt64.toNat_sub_of_le n 8 hn8_u, h8]
        have hps : (o.push a.toUInt8).size = o.size + 1 := ByteArray.size_push
        refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
      · rw [ite_eq_right hcond]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        refine ⟨ho, hsum, ?_⟩
        by_cases hlt : n.toNat < 8
        · exact Or.inl hlt
        · right
          by_cases ho32 : o.size < 32
          · have hge8 : (8 : UInt64) ≤ n := by show (8 : UInt64).toNat ≤ n.toNat; change 8 ≤ n.toNat; omega
            exact absurd ⟨hge8, ho32⟩ hcond
          · omega
    · exact ⟨hsz, hnb, rfl⟩
  rw [range_forIn_yield]
  have houter : ∀ (k : Nat), k ≤ 10 →
      let st := (List.range' 0 k 1).foldl (fun (st : ByteArray × UInt64 × UInt64) i =>
        let acc1 := st.2.1 ||| (l[i]! <<< st.2.2)
        let nb1 := st.2.2 + 26
        forIn (m := Id) Lean.Loop.mk (st.1, acc1, nb1)
          fun _ (s : ByteArray × UInt64 × UInt64) =>
            if (decide (s.2.2 ≥ 8) && decide (s.1.size < 32)) = true then
              .yield (s.1.push s.2.1.toUInt8, s.2.1 >>> 8, s.2.2 - 8)
            else .done s) (ByteArray.emptyWithCapacity 32, 0, 0)
      st.1.size ≤ 32 ∧ 8 * st.1.size + st.2.2.toNat = 26 * k ∧ (st.2.2.toNat < 8 ∨ st.1.size = 32) := by
    intro k
    induction k with
    | zero => intro _; simp [byteArray_emptyWithCapacity_size]
    | succ k ih =>
      intro hk
      have hlist : List.range' 0 (k + 1) 1 = List.range' 0 k 1 ++ [k] := by
        simpa using (List.range'_concat (s := 0) (n := k) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, hsum, hdisj⟩ := ih (by omega)
      let prev := (List.range' 0 k 1).foldl (fun (st : ByteArray × UInt64 × UInt64) i =>
        let acc1 := st.2.1 ||| (l[i]! <<< st.2.2)
        let nb1 := st.2.2 + 26
        forIn (m := Id) Lean.Loop.mk (st.1, acc1, nb1)
          fun _ (s : ByteArray × UInt64 × UInt64) =>
            if (decide (s.2.2 ≥ 8) && decide (s.1.size < 32)) = true then
              .yield (s.1.push s.2.1.toUInt8, s.2.1 >>> 8, s.2.2 - 8)
            else .done s) (ByteArray.emptyWithCapacity 32, 0, 0)
      change prev.1.size ≤ 32 at hsz
      change 8 * prev.1.size + prev.2.2.toNat = 26 * k at hsum
      change prev.2.2.toNat < 8 ∨ prev.1.size = 32 at hdisj
      have hnb_lt8 : prev.2.2.toNat < 8 := by
        rcases hdisj with h | h
        · exact h
        · omega
      have hnb_add : (prev.2.2 + 26).toNat = prev.2.2.toNat + 26 := by
        rw [UInt64.toNat_add]; change (prev.2.2.toNat + 26) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
      have hi := hinner prev.1 (prev.2.1 ||| (l[k]! <<< prev.2.2)) (prev.2.2 + 26) hsz (by omega) (by omega)
      exact ⟨hi.1, by rw [hi.2.1, hnb_add]; omega, hi.2.2⟩
  have hr : ([0:10] : Std.Legacy.Range).size = 10 := rfl
  have hst : ([0:10] : Std.Legacy.Range).start = 0 := rfl
  have hsp : ([0:10] : Std.Legacy.Range).step = 1 := rfl
  rw [hst, hsp, hr]
  obtain ⟨hsz, hsum, hdisj⟩ := houter 10 (Nat.le_refl _)
  dsimp only at hsz hsum hdisj
  rcases hdisj with h | h
  · omega
  · exact h

/-- Exact output length of `Ed25519.Fe.toBytes`: ALWAYS 32 bytes for every `a : Fe`. -/
theorem fe_toBytes_size (a : Ed25519.Fe) : (Ed25519.Fe.toBytes a).size = 32 := by
  unfold Ed25519.Fe.toBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  exact fe_pack_size _

/-- Helper: carry chain `for i in [0:9]` preserves 26-bit limb value and reduces `l[0..8] < 2^26`. -/
private theorem fe_toBytes_carry9 (l0 : Array UInt64) (B : Nat)
    (hsz : l0.size = 10) (hB : B < 2 ^ 50) (hlt : ∀ i, i < 10 → l0[i]!.toNat < B) :
    let l1 := Id.run (forIn (m := Id) [0:9] l0 fun i (l : Array UInt64) =>
      let l' := l.set! (i + 1) (l[i + 1]! + (l[i]! >>> 26))
      .yield (l'.set! i (l'[i]! &&& Ed25519.Fe.mask26)))
    l1.size = 10 ∧
    (∀ i, i < 9 → l1[i]!.toNat < 2 ^ 26) ∧
    l1[9]!.toNat < B + B / 2 ^ 26 + 2 ∧
    limbs26ValAux l1 10 = limbs26ValAux l0 10 := by
  dsimp only
  rw [range_forIn_yield]
  let step := fun (l : Array UInt64) (i : Nat) =>
    let l' := l.set! (i + 1) (l[i + 1]! + (l[i]! >>> 26))
    l'.set! i (l'[i]! &&& Ed25519.Fe.mask26)
  have hinv : ∀ (n : Nat), n ≤ 9 →
      let l := (List.range' 0 n 1).foldl step l0
      l.size = 10 ∧
      (∀ i, i < n → l[i]!.toNat < 2 ^ 26) ∧
      (∀ i, n < i → i < 10 → l[i]! = l0[i]!) ∧
      l[n]!.toNat < B + B / 2 ^ 26 + 2 ∧
      limbs26ValAux l 10 = limbs26ValAux l0 10 := by
    intro n
    induction n with
    | zero =>
      intro _
      dsimp only
      rw [List.range'_zero, List.foldl_nil]
      refine ⟨hsz, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ _ => rfl, ?_, rfl⟩
      have := hlt 0 (by decide); omega
    | succ n ih =>
      intro hn
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hs, hlow, hhi, hcur, hval⟩ := ih (by omega)
      let prev := (List.range' 0 n 1).foldl step l0
      change prev.size = 10 at hs
      change prev[n]!.toNat < B + B / 2 ^ 26 + 2 at hcur
      have hnext_eq : prev[n + 1]! = l0[n + 1]! := hhi (n + 1) (by omega) (by omega)
      have hnext_lt : prev[n + 1]!.toNat < B := by rw [hnext_eq]; exact hlt (n + 1) (by omega)
      have hadd_no : (prev[n + 1]! + (prev[n]! >>> 26)).toNat = prev[n + 1]!.toNat + prev[n]!.toNat / 2 ^ 26 := by
        rw [UInt64.toNat_add, u64_shr26]; exact Nat.mod_eq_of_lt (by omega)
      let l' := prev.set! (n + 1) (prev[n + 1]! + (prev[n]! >>> 26))
      have hl'_sz : l'.size = 10 := by rw [Array.size_set!, hs]
      have hl'_n : l'[n]! = prev[n]! := by
        rw [array_getElem!_set! prev (n + 1) n _ (by omega) (by omega), ite_eq_right (by omega)]
      let l2 := l'.set! n (l'[n]! &&& Ed25519.Fe.mask26)
      have hl2_sz : l2.size = 10 := by rw [Array.size_set!, hl'_sz]
      have hl2_get : ∀ j, j < 10 →
          l2[j]! = if j = n then prev[n]! &&& Ed25519.Fe.mask26
                   else if j = n + 1 then prev[n + 1]! + (prev[n]! >>> 26)
                   else prev[j]! := by
        intro j hj
        rw [array_getElem!_set! l' n j _ (by omega) (by omega)]
        by_cases hjn : n = j
        · subst hjn; rw [ite_eq_left rfl, ite_eq_left rfl, hl'_n]
        · rw [ite_eq_right hjn, ite_eq_right (Ne.symm hjn)]
          rw [array_getElem!_set! prev (n + 1) j _ (by omega) (by omega)]
          by_cases hjn1 : n + 1 = j
          · subst hjn1; rw [ite_eq_left rfl]
          · rw [ite_eq_right hjn1, ite_eq_right (Ne.symm hjn1)]
      refine ⟨hl2_sz, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [hl2_get i (by omega)]
        by_cases hin : i = n
        · subst hin; rw [ite_eq_left rfl, u64_and_mask26]; exact Nat.mod_lt _ (by decide)
        · rw [ite_eq_right hin, ite_eq_right (by omega)]; exact hlow i (by omega)
      · intro i hi1 hi2
        rw [hl2_get i hi2, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hhi i (by omega) hi2
      · rw [hl2_get (n + 1) (by omega), ite_eq_right (by omega), ite_eq_left rfl, hadd_no]
        omega
      · have hval_step : limbs26ValAux l2 10 = limbs26ValAux prev 10 := by
          have hprefix : ∀ m, m ≤ 10 →
              limbs26ValAux l2 m =
                if m ≤ n then limbs26ValAux prev m
                else if m = n + 1 then limbs26ValAux prev n + (prev[n]!.toNat % 2 ^ 26) * (2 ^ 26) ^ n
                else limbs26ValAux prev m := by
            intro m
            induction m with
            | zero => intro _; simp [limbs26ValAux]
            | succ m ihm =>
              intro hm
              simp only [limbs26ValAux, ihm (by omega), hl2_get m (by omega)]
              by_cases hmn : m < n
              · rw [ite_eq_left (by omega : m + 1 ≤ n), ite_eq_left (by omega : m ≤ n),
                    ite_eq_right (by omega : m ≠ n), ite_eq_right (by omega : m ≠ n + 1)]
              · by_cases hmeq : m = n
                · subst hmeq
                  rw [ite_eq_right (by omega : ¬ (m + 1 ≤ m)), ite_eq_left rfl,
                      ite_eq_left (Nat.le_refl m), ite_eq_left rfl, u64_and_mask26]
                · by_cases hmeq1 : m = n + 1
                  · subst hmeq1
                    rw [ite_eq_right (by omega : ¬ (n + 1 + 1 ≤ n)), ite_eq_right (by omega : n + 1 + 1 ≠ n + 1),
                        ite_eq_right (by omega : ¬ (n + 1 ≤ n)), ite_eq_left rfl,
                        ite_eq_right (by omega : n + 1 ≠ n), ite_eq_left rfl, hadd_no]
                    simp only [limbs26ValAux]
                    rw [Nat.pow_succ (2 ^ 26) n, Nat.add_mul, Nat.mul_comm ((2 ^ 26) ^ n) (2 ^ 26),
                        ← Nat.mul_assoc (prev[n]!.toNat / 2 ^ 26)]
                    have hdm := Nat.div_add_mod prev[n]!.toNat (2 ^ 26)
                    have hmul := congrArg (fun x => x * (2 ^ 26) ^ n) hdm
                    rw [Nat.add_mul, Nat.mul_comm (2 ^ 26) (prev[n]!.toNat / 2 ^ 26)] at hmul
                    calc limbs26ValAux prev n + prev[n]!.toNat % 2 ^ 26 * (2 ^ 26) ^ n +
                          (prev[n + 1]!.toNat * (2 ^ 26 * (2 ^ 26) ^ n) +
                            prev[n]!.toNat / 2 ^ 26 * 2 ^ 26 * (2 ^ 26) ^ n)
                        = limbs26ValAux prev n +
                          (prev[n]!.toNat / 2 ^ 26 * 2 ^ 26 * (2 ^ 26) ^ n +
                            prev[n]!.toNat % 2 ^ 26 * (2 ^ 26) ^ n) +
                          prev[n + 1]!.toNat * (2 ^ 26 * (2 ^ 26) ^ n) := by ac_rfl
                      _ = limbs26ValAux prev n + prev[n]!.toNat * (2 ^ 26) ^ n +
                          prev[n + 1]!.toNat * (2 ^ 26 * (2 ^ 26) ^ n) := by rw [hmul]
                  · rw [ite_eq_right (by omega : ¬ (m + 1 ≤ n)), ite_eq_right (by omega : m + 1 ≠ n + 1),
                        ite_eq_right (by omega : ¬ (m ≤ n)), ite_eq_right (by omega : m ≠ n + 1),
                        ite_eq_right (by omega : m ≠ n), ite_eq_right (by omega : m ≠ n + 1)]
          have h10 := hprefix 10 (Nat.le_refl _)
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h10
          exact h10
        rw [hval_step, hval]
  have hr : ([0:9] : Std.Legacy.Range).size = 9 := rfl
  rw [hr]
  obtain ⟨hs, hlow, _, h9, hval⟩ := hinv 9 (Nat.le_refl _)
  exact ⟨hs, hlow, h9, hval⟩

/-- Helper: 10×26-bit packing loop produces `leBytesVal out = limbs26ValAux l 10` when `l[0..8] < 2^26` and `l[9] < 2^21`. -/
private theorem fe_toBytes_pack_val (l : Array UInt64)
    (_hlsz : l.size = 10) (hlow : ∀ i, i < 9 → l[i]!.toNat < 2 ^ 26) (hl9 : l[9]!.toNat < 2 ^ 21) :
    leBytesVal (forIn (m := Id) [0:10] (ByteArray.emptyWithCapacity 32, (0 : UInt64), (0 : UInt64))
      fun i (st : ByteArray × UInt64 × UInt64) =>
        let acc1 := st.2.1 ||| (l[i]! <<< st.2.2)
        let nb1 := st.2.2 + 26
        let r := forIn (m := Id) Lean.Loop.mk (st.1, acc1, nb1)
          fun _ (s : ByteArray × UInt64 × UInt64) =>
            if (decide (s.2.2 ≥ 8) && decide (s.1.size < 32)) = true then
              .yield (s.1.push s.2.1.toUInt8, s.2.1 >>> 8, s.2.2 - 8)
            else .done s
        .yield r).1 = limbs26ValAux l 10 := by
  have hle_push : ∀ (o : ByteArray) (x : UInt8),
      leBytesVal (o.push x) = leBytesVal o + x.toNat * 256 ^ o.size := by
    intro o x
    unfold leBytesVal
    rw [ByteArray.size_push]
    simp only [leBytesValAux]
    have hcongr : ∀ m, m ≤ o.size → leBytesValAux (o.push x) m = leBytesValAux o m := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        simp only [leBytesValAux, ih (by omega)]
        rw [byteArray_getElem!_eq_getElem (o.push x) m (by rw [ByteArray.size_push]; omega),
            byteArray_getElem_push o x m (by rw [ByteArray.size_push]; omega),
            dite_eq_left (by omega), ← byteArray_getElem!_eq_getElem o m (by omega)]
    rw [hcongr o.size (Nat.le_refl _),
        byteArray_getElem!_eq_getElem (o.push x) o.size (by rw [ByteArray.size_push]; omega),
        byteArray_getElem_push o x o.size (by rw [ByteArray.size_push]; omega),
        dite_eq_right (by omega)]
  have hinner : ∀ (out : ByteArray) (acc nb : UInt64) (target : Nat),
      out.size ≤ 32 → nb.toNat ≤ 34 → 8 * out.size + nb.toNat ≤ 260 →
      acc.toNat < 2 ^ nb.toNat →
      leBytesVal out + acc.toNat * 256 ^ out.size = target →
      let r := forIn (m := Id) Lean.Loop.mk (out, acc, nb)
        fun _ (s : ByteArray × UInt64 × UInt64) =>
          if (decide (s.2.2 ≥ 8) && decide (s.1.size < 32)) = true then
            .yield (s.1.push s.2.1.toUInt8, s.2.1 >>> 8, s.2.2 - 8)
          else .done s
      r.1.size ≤ 32 ∧ 8 * r.1.size + r.2.2.toNat = 8 * out.size + nb.toNat ∧
      (r.2.2.toNat < 8 ∨ r.1.size = 32) ∧
      r.2.1.toNat < 2 ^ r.2.2.toNat ∧
      leBytesVal r.1 + r.2.1.toNat * 256 ^ r.1.size = target := by
    intro out acc nb target hsz hnb htot hacc hval
    apply loop_induction
      (inv := fun (s : ByteArray × UInt64 × UInt64) =>
        s.1.size ≤ 32 ∧ s.2.2.toNat ≤ 34 ∧ 8 * s.1.size + s.2.2.toNat = 8 * out.size + nb.toNat ∧
        s.2.1.toNat < 2 ^ s.2.2.toNat ∧ leBytesVal s.1 + s.2.1.toNat * 256 ^ s.1.size = target)
      (measure := fun s => s.2.2.toNat)
      (post := fun s => s.1.size ≤ 32 ∧ 8 * s.1.size + s.2.2.toNat = 8 * out.size + nb.toNat ∧
        (s.2.2.toNat < 8 ∨ s.1.size = 32) ∧ s.2.1.toNat < 2 ^ s.2.2.toNat ∧
        leBytesVal s.1 + s.2.1.toNat * 256 ^ s.1.size = target)
    · intro ⟨o, ac, n⟩ ⟨ho, hn, hsum, hac, hv⟩
      dsimp only at ho hn hsum hac hv
      by_cases hcond : (decide (n ≥ 8) && decide (o.size < 32)) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hn8_u, ho_lt⟩
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hn8 : 8 ≤ n.toNat := by change (8 : UInt64).toNat ≤ n.toNat at hn8_u; omega
        have hsub : (n - 8).toNat = n.toNat - 8 := by
          rw [UInt64.toNat_sub_of_le n 8 hn8_u, h8]
        have hps : (o.push ac.toUInt8).size = o.size + 1 := ByteArray.size_push
        have hac' : (ac >>> 8).toNat < 2 ^ (n - 8).toNat := by
          rw [u64_shr8, hsub]
          have hne : n.toNat = 8 + (n.toNat - 8) := by omega
          have hpow : 2 ^ (8 + (n.toNat - 8)) = 256 * 2 ^ (n.toNat - 8) := by
            rw [Nat.pow_add]
          rw [← hne] at hpow
          exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hac)
        have hv' : leBytesVal (o.push ac.toUInt8) + (ac >>> 8).toNat * 256 ^ (o.push ac.toUInt8).size = target := by
          rw [hle_push, hps, u64_shr8, Nat.pow_succ, Nat.mul_comm (256 ^ o.size) 256, ← Nat.mul_assoc]
          have hto8 : ac.toUInt8.toNat = ac.toNat % 256 := rfl
          rw [hto8, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm (ac.toNat / 256) 256,
              Nat.add_comm (ac.toNat % 256), Nat.div_add_mod, hv]
        refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hac', hv'⟩, by dsimp only; omega⟩
      · rw [ite_eq_right hcond]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        refine ⟨ho, hsum, ?_, hac, hv⟩
        by_cases hlt : n.toNat < 8
        · exact Or.inl hlt
        · right
          by_cases ho32 : o.size < 32
          · have hge8 : (8 : UInt64) ≤ n := by show (8 : UInt64).toNat ≤ n.toNat; change 8 ≤ n.toNat; omega
            exact absurd ⟨hge8, ho32⟩ hcond
          · omega
    · exact ⟨hsz, hnb, rfl, hacc, hval⟩
  have hor_shift : ∀ (ac v nb : UInt64),
      nb.toNat < 8 → ac.toNat < 2 ^ nb.toNat → v.toNat < 2 ^ 26 →
      (ac ||| (v <<< nb)).toNat = ac.toNat + v.toNat * 2 ^ nb.toNat ∧
      (ac ||| (v <<< nb)).toNat < 2 ^ (nb.toNat + 26) := by
    intro ac v nb hnb hac hv
    have hnb_mod : (nb.toBitVec % (64 : BitVec 64)).toNat = nb.toNat := by
      rw [BitVec.toNat_umod]; change nb.toNat % 64 = nb.toNat; exact Nat.mod_eq_of_lt (by omega)
    have hv_sh : (v <<< nb).toNat = v.toNat * 2 ^ nb.toNat := by
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : nb.toNat < 64), Nat.shiftLeft_eq]
      have hlt : v.toNat * 2 ^ nb.toNat < 2 ^ 64 := by
        have hpow : 2 ^ nb.toNat ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        have h1 := Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos (by decide : 0 < 2) (n := nb.toNat))
        have h2 := Nat.mul_le_mul_left (2 ^ 26) hpow
        have h3 : 2 ^ 26 * 2 ^ 7 < 2 ^ 64 := by decide
        omega
      exact Nat.mod_eq_of_lt hlt
    have hdisj : (ac &&& (v <<< nb)) = 0 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro t ht
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
      have h0 : (0 : UInt64).toBitVec.getLsbD t = false := by simp
      rw [h0]
      by_cases htn : t < nb.toNat
      · have hy0 : (v <<< nb).toBitVec.getLsbD t = false := by
          simp only [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', hnb_mod,
                     BitVec.getLsbD_shiftLeft, htn, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
        rw [hy0, Bool.and_false]
      · have hx0 : ac.toBitVec.getLsbD t = false := by
          rw [BitVec.getLsbD]
          have hpow : 2 ^ nb.toNat ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hac hpow)
        rw [hx0, Bool.false_and]
    have hadd_or : ac ||| (v <<< nb) = ac + (v <<< nb) := by
      apply UInt64.eq_of_toBitVec_eq
      rw [UInt64.toBitVec_or, UInt64.toBitVec_add]
      have hd : ac.toBitVec &&& (v <<< nb).toBitVec = 0#64 := by
        have := congrArg UInt64.toBitVec hdisj
        simpa [UInt64.toBitVec_and] using this
      exact (BitVec.add_eq_or_of_and_eq_zero ac.toBitVec (v <<< nb).toBitVec hd).symm
    have hlt_pow : ac.toNat + v.toNat * 2 ^ nb.toNat < 2 ^ (nb.toNat + 26) := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ nb.toNat) (2 ^ 26)]
      have hmul : (v.toNat + 1) * 2 ^ nb.toNat ≤ 2 ^ 26 * 2 ^ nb.toNat :=
        Nat.mul_le_mul_right _ hv
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hsum_eq : (ac ||| (v <<< nb)).toNat = ac.toNat + v.toNat * 2 ^ nb.toNat := by
      rw [hadd_or, UInt64.toNat_add, hv_sh]
      have h34 : 2 ^ (nb.toNat + 26) ≤ 2 ^ 34 := Nat.pow_le_pow_right (by decide) (by omega)
      have h34_64 : 2 ^ 34 < 2 ^ 64 := by decide
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨hsum_eq, by rw [hsum_eq]; exact hlt_pow⟩
  rw [range_forIn_yield]
  have houter : ∀ (k : Nat), k ≤ 10 →
      let st := (List.range' 0 k 1).foldl (fun (st : ByteArray × UInt64 × UInt64) i =>
        let acc1 := st.2.1 ||| (l[i]! <<< st.2.2)
        let nb1 := st.2.2 + 26
        forIn (m := Id) Lean.Loop.mk (st.1, acc1, nb1)
          fun _ (s : ByteArray × UInt64 × UInt64) =>
            if (decide (s.2.2 ≥ 8) && decide (s.1.size < 32)) = true then
              .yield (s.1.push s.2.1.toUInt8, s.2.1 >>> 8, s.2.2 - 8)
            else .done s) (ByteArray.emptyWithCapacity 32, 0, 0)
      st.1.size ≤ 32 ∧ 8 * st.1.size + st.2.2.toNat = 26 * k ∧ (st.2.2.toNat < 8 ∨ st.1.size = 32) ∧
      st.2.1.toNat < 2 ^ st.2.2.toNat ∧
      leBytesVal st.1 + st.2.1.toNat * 256 ^ st.1.size = limbs26ValAux l k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range'_zero, List.foldl_nil]
      refine ⟨by simp [byteArray_emptyWithCapacity_size], by simp [byteArray_emptyWithCapacity_size],
              Or.inl (by decide), by decide, by unfold leBytesVal; simp [byteArray_emptyWithCapacity_size, leBytesValAux, limbs26ValAux]⟩
    | succ k ih =>
      intro hk
      have hlist : List.range' 0 (k + 1) 1 = List.range' 0 k 1 ++ [k] := by
        simpa using (List.range'_concat (s := 0) (n := k) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, hsum, hdisj, hac, hval⟩ := ih (by omega)
      let prev := (List.range' 0 k 1).foldl (fun (st : ByteArray × UInt64 × UInt64) i =>
        let acc1 := st.2.1 ||| (l[i]! <<< st.2.2)
        let nb1 := st.2.2 + 26
        forIn (m := Id) Lean.Loop.mk (st.1, acc1, nb1)
          fun _ (s : ByteArray × UInt64 × UInt64) =>
            if (decide (s.2.2 ≥ 8) && decide (s.1.size < 32)) = true then
              .yield (s.1.push s.2.1.toUInt8, s.2.1 >>> 8, s.2.2 - 8)
            else .done s) (ByteArray.emptyWithCapacity 32, 0, 0)
      change prev.1.size ≤ 32 at hsz
      change 8 * prev.1.size + prev.2.2.toNat = 26 * k at hsum
      change prev.2.2.toNat < 8 ∨ prev.1.size = 32 at hdisj
      change prev.2.1.toNat < 2 ^ prev.2.2.toNat at hac
      change leBytesVal prev.1 + prev.2.1.toNat * 256 ^ prev.1.size = limbs26ValAux l k at hval
      have hnb_lt8 : prev.2.2.toNat < 8 := by rcases hdisj with h | h; exact h; omega
      have hlk_lt : l[k]!.toNat < 2 ^ 26 := by
        by_cases hk9 : k < 9
        · exact hlow k hk9
        · have : k = 9 := by omega
          subst this; omega
      obtain ⟨hor_eq, hor_lt⟩ := hor_shift prev.2.1 l[k]! prev.2.2 hnb_lt8 hac hlk_lt
      have hnb_add : (prev.2.2 + 26).toNat = prev.2.2.toNat + 26 := by
        rw [UInt64.toNat_add]; change (prev.2.2.toNat + 26) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
      have hval_before :
          leBytesVal prev.1 + (prev.2.1 ||| (l[k]! <<< prev.2.2)).toNat * 256 ^ prev.1.size =
            limbs26ValAux l (k + 1) := by
        rw [hor_eq, Nat.add_mul, ← Nat.add_assoc, hval, limbs26ValAux]
        have hpow_eq : 2 ^ prev.2.2.toNat * 256 ^ prev.1.size = (2 ^ 26) ^ k := by
          have h256 : (256 : Nat) = 2 ^ 8 := by decide
          rw [h256, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
          congr 1; omega
        rw [Nat.mul_assoc, hpow_eq]
      have hi := hinner prev.1 (prev.2.1 ||| (l[k]! <<< prev.2.2)) (prev.2.2 + 26) (limbs26ValAux l (k + 1))
        hsz (by omega) (by omega) (by rw [hnb_add]; exact hor_lt) hval_before
      exact ⟨hi.1, by rw [hi.2.1, hnb_add]; omega, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2⟩
  have hr : ([0:10] : Std.Legacy.Range).size = 10 := rfl
  rw [hr]
  obtain ⟨hsz, hsum, hdisj, _, hval⟩ := houter 10 (Nat.le_refl _)
  let final := (List.range' 0 10 1).foldl (fun (st : ByteArray × UInt64 × UInt64) i =>
    let acc1 := st.2.1 ||| (l[i]! <<< st.2.2)
    let nb1 := st.2.2 + 26
    forIn (m := Id) Lean.Loop.mk (st.1, acc1, nb1)
      fun _ (s : ByteArray × UInt64 × UInt64) =>
        if (decide (s.2.2 ≥ 8) && decide (s.1.size < 32)) = true then
          .yield (s.1.push s.2.1.toUInt8, s.2.1 >>> 8, s.2.2 - 8)
        else .done s) (ByteArray.emptyWithCapacity 32, 0, 0)
  change final.1.size ≤ 32 at hsz
  change 8 * final.1.size + final.2.2.toNat = 26 * 10 at hsum
  change final.2.2.toNat < 8 ∨ final.1.size = 32 at hdisj
  change leBytesVal final.1 + final.2.1.toNat * 256 ^ final.1.size = limbs26ValAux l 10 at hval
  have hsz32 : final.1.size = 32 := by rcases hdisj with h | h; omega; exact h
  have hl_lt255 : limbs26ValAux l 10 < 2 ^ 255 := by
    have h9 : limbs26ValAux l 9 < (2 ^ 26) ^ 9 := by
      have haux : ∀ m, m ≤ 9 → limbs26ValAux l m < (2 ^ 26) ^ m := by
        intro m
        induction m with
        | zero => intro _; simp [limbs26ValAux]
        | succ m ihm =>
          intro hm
          rw [limbs26ValAux, Nat.pow_succ (2 ^ 26) m]
          have h1 := ihm (by omega)
          have h2 := hlow m (by omega)
          have hmul : (l[m]!.toNat + 1) * (2 ^ 26) ^ m ≤ 2 ^ 26 * (2 ^ 26) ^ m := Nat.mul_le_mul_right _ h2
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ 26)] at hmul
          omega
      exact haux 9 (Nat.le_refl _)
    simp only [limbs26ValAux]
    have hmul : (l[9]!.toNat + 1) * (2 ^ 26) ^ 9 ≤ 2 ^ 21 * (2 ^ 26) ^ 9 := Nat.mul_le_mul_right _ hl9
    have hpow : 2 ^ 21 * (2 ^ 26) ^ 9 = 2 ^ 255 := by rw [← Nat.pow_mul, ← Nat.pow_add]
    rw [Nat.add_mul, Nat.one_mul, hpow] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h9 _) (by rw [Nat.add_comm]; exact hmul)
  rw [hsz32] at hval
  have hacc0 : final.2.1.toNat = 0 := by
    by_cases h0 : final.2.1.toNat = 0
    · exact h0
    · have hge1 : 1 * 256 ^ 32 ≤ final.2.1.toNat * 256 ^ 32 :=
        Nat.mul_le_mul_right _ (by omega)
      have h255 : 2 ^ 255 < 1 * 256 ^ 32 := by
        rw [Nat.one_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by decide)
      omega
  rw [hacc0, Nat.zero_mul, Nat.add_zero] at hval
  exact hval

/-- Helper: Stage 1b + Stage 2 of `Ed25519.Fe.toBytes` (top-bit fold + second carry chain). -/
private theorem fe_toBytes_stage2 (l1 : Array UInt64)
    (hl1_sz : l1.size = 10) (hl1_low : ∀ i, i < 9 → l1[i]!.toNat < 2 ^ 26)
    (hl1_9 : l1[9]!.toNat < 2 ^ 27 + 2 ^ 27 / 2 ^ 26 + 2) :
    let top := l1[9]! >>> 21
    let l2a := l1.set! 0 (l1[0]! + 19 * top)
    let l2 := l2a.set! 9 (l2a[9]! &&& 0x1fffff)
    let l3 := Id.run (forIn (m := Id) [0:9] l2 fun i (l : Array UInt64) =>
      let l' := l.set! (i + 1) (l[i + 1]! + (l[i]! >>> 26))
      .yield (l'.set! i (l'[i]! &&& Ed25519.Fe.mask26)))
    l3.size = 10 ∧
    (∀ i, i < 9 → l3[i]!.toNat < 2 ^ 26) ∧
    limbs26ValAux l3 10 < 2 * p25519 ∧
    limbs26ValAux l3 10 % p25519 = limbs26ValAux l1 10 % p25519 := by
  intro top l2a l2 l3
  have htop_val : top.toNat = l1[9]!.toNat / 2 ^ 21 := u64_shr21 l1[9]!
  have h19top : (l1[0]! + 19 * top).toNat = l1[0]!.toNat + 19 * top.toNat := by
    have hm19 : ((19 : UInt64) * top).toNat = 19 * top.toNat := by
      rw [UInt64.toNat_mul]; change (19 * top.toNat) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
    have h0 := hl1_low 0 (by decide)
    rw [UInt64.toNat_add, hm19]; exact Nat.mod_eq_of_lt (by omega)
  have hl2a_sz : l2a.size = 10 := by rw [Array.size_set!, hl1_sz]
  have hl2_sz : l2.size = 10 := by rw [Array.size_set!, hl2a_sz]
  have hl2a_9 : l2a[9]! = l1[9]! := by
    rw [array_getElem!_set! l1 0 9 _ (by omega) (by omega), ite_eq_right (by decide)]
  have hl2_get : ∀ i, i < 10 →
      l2[i]! = if i = 0 then l1[0]! + 19 * top else if i = 9 then l1[9]! &&& 0x1fffff else l1[i]! := by
    intro i hi
    rw [array_getElem!_set! l2a 9 i _ (by omega) (by omega)]
    by_cases hi9 : 9 = i
    · subst hi9; rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, hl2a_9]
    · rw [ite_eq_right hi9, array_getElem!_set! l1 0 i _ (by omega) (by omega)]
      by_cases hi0 : 0 = i
      · subst hi0; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hi0, ite_eq_right (Ne.symm hi0), ite_eq_right (Ne.symm hi9)]
  have hl2_0 : l2[0]! = l1[0]! + 19 * top := by rw [hl2_get 0 (by decide)]; rfl
  have hl2_9 : l2[9]! = l1[9]! &&& 0x1fffff := by rw [hl2_get 9 (by decide)]; rfl
  have hl2_mid : ∀ i, 0 < i → i < 9 → l2[i]! = l1[i]! := by
    intro i h1 h2; rw [hl2_get i (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hl2_pre9 : limbs26ValAux l2 9 = limbs26ValAux l1 9 + 19 * top.toNat := by
    have haux : ∀ m, 1 ≤ m → m ≤ 9 → limbs26ValAux l2 m = limbs26ValAux l1 m + 19 * top.toNat := by
      intro m hm1 hm9
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          simp only [limbs26ValAux, Nat.pow_zero, Nat.mul_one, Nat.zero_add, hl2_0, h19top]
        | succ m =>
          change limbs26ValAux l2 (m + 1) + l2[m + 1]!.toNat * (2 ^ 26) ^ (m + 1) =
            limbs26ValAux l1 (m + 1) + l1[m + 1]!.toNat * (2 ^ 26) ^ (m + 1) + 19 * top.toNat
          rw [ih (by omega) (by omega), hl2_mid (m + 1) (by omega) (by omega)]
          omega
    exact haux 9 (by decide) (Nat.le_refl _)
  have hl2_mod : limbs26ValAux l2 10 % p25519 = limbs26ValAux l1 10 % p25519 := by
    have hdiff : limbs26ValAux l1 10 + 19 * top.toNat = limbs26ValAux l2 10 + top.toNat * 2 ^ 255 := by
      change limbs26ValAux l1 9 + l1[9]!.toNat * (2 ^ 26) ^ 9 + 19 * top.toNat =
        limbs26ValAux l2 9 + l2[9]!.toNat * (2 ^ 26) ^ 9 + top.toNat * 2 ^ 255
      rw [hl2_pre9, hl2_9, u64_and_mask21]
      have hdm := Nat.div_add_mod l1[9]!.toNat (2 ^ 21)
      have hpow255 : (2 ^ 21) * (2 ^ 26) ^ 9 = 2 ^ 255 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      have hmul := congrArg (fun x => x * (2 ^ 26) ^ 9) hdm
      rw [Nat.add_mul, Nat.mul_comm (2 ^ 21) (l1[9]!.toNat / 2 ^ 21), Nat.mul_assoc, hpow255, ← htop_val] at hmul
      rw [← hmul]; ac_rfl
    have heq : limbs26ValAux l1 10 = limbs26ValAux l2 10 + top.toNat * p25519 := by
      rw [two_pow_255_eq, Nat.mul_add, Nat.mul_comm top.toNat 19] at hdiff
      omega
    rw [heq, Nat.add_mul_mod_self_right]
  have hl2_lt_2p : limbs26ValAux l2 10 < 2 * p25519 := by
    have hlow_sum : limbs26ValAux l1 9 < (2 ^ 26) ^ 9 := by
      have haux : ∀ m, m ≤ 9 → limbs26ValAux l1 m < (2 ^ 26) ^ m := by
        intro m
        induction m with
        | zero => intro _; simp [limbs26ValAux]
        | succ m ihm =>
          intro hm; rw [limbs26ValAux, Nat.pow_succ (2 ^ 26) m]
          have h1 := ihm (by omega); have h2 := hl1_low m (by omega)
          have hmul : (l1[m]!.toNat + 1) * (2 ^ 26) ^ m ≤ 2 ^ 26 * (2 ^ 26) ^ m := Nat.mul_le_mul_right _ h2
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ 26)] at hmul; omega
      exact haux 9 (Nat.le_refl _)
    have hl2_eq : limbs26ValAux l2 10 =
        limbs26ValAux l1 9 + 19 * top.toNat + (l1[9]!.toNat % 2 ^ 21) * (2 ^ 26) ^ 9 := by
      rw [limbs26ValAux, hl2_pre9, hl2_9, u64_and_mask21]
    rw [hl2_eq]
    have h9lt : l1[9]!.toNat % 2 ^ 21 < 2 ^ 21 := Nat.mod_lt _ (by decide)
    have hmul : (l1[9]!.toNat % 2 ^ 21 + 1) * (2 ^ 26) ^ 9 ≤ 2 ^ 21 * (2 ^ 26) ^ 9 := Nat.mul_le_mul_right _ h9lt
    have h255 : 2 ^ 21 * (2 ^ 26) ^ 9 = 2 ^ 255 := by rw [← Nat.pow_mul, ← Nat.pow_add]
    rw [Nat.add_mul, Nat.one_mul, h255] at hmul
    have hp_big : 2 ^ 255 + 19 * 100 < 2 * p25519 := by
      have hge : 4096 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 12 ≤ 255)
      rw [two_pow_255_eq] at hge ⊢; omega
    omega
  have hl2_lt : ∀ i, i < 10 → l2[i]!.toNat < 2 ^ 26 + 2000 := by
    intro i hi
    rw [hl2_get i hi]
    by_cases h0 : i = 0
    · subst h0; rw [ite_eq_left rfl, h19top]; have := hl1_low 0 (by decide); omega
    · rw [ite_eq_right h0]
      by_cases h9 : i = 9
      · subst h9; rw [ite_eq_left rfl, u64_and_mask21]; have := Nat.mod_lt l1[9]!.toNat (by decide : 0 < 2 ^ 21); omega
      · rw [ite_eq_right h9]; have := hl1_low i (by omega); omega
  obtain ⟨hl3_sz, hl3_low, _, hl3_val⟩ := fe_toBytes_carry9 l2 (2 ^ 26 + 2000) hl2_sz (by decide) hl2_lt
  exact ⟨hl3_sz, hl3_low, hl3_val ▸ hl2_lt_2p, hl3_val ▸ hl2_mod⟩

/-- Helper: Stage 3 + Stage 4 + packing of `Ed25519.Fe.toBytes` (constant-time conditional subtraction of `p` + byte packing). -/
private theorem fe_toBytes_stage34 (l3 : Array UInt64)
    (hl3_sz : l3.size = 10) (hl3_low : ∀ i, i < 9 → l3[i]!.toNat < 2 ^ 26)
    (hl3_lt_2p : limbs26ValAux l3 10 < 2 * p25519) :
    let q := (l3[9]! + Id.run (forIn (m := Id) [1:9] ((l3[0]! + 19) >>> 26) fun i q => .yield ((l3[i]! + q) >>> 26))) >>> 21
    let l4 := l3.set! 0 (l3[0]! + 19 * q)
    let l5 := Id.run (forIn (m := Id) [0:9] l4 fun i (l : Array UInt64) =>
      let l' := l.set! (i + 1) (l[i + 1]! + (l[i]! >>> 26))
      .yield (l'.set! i (l'[i]! &&& Ed25519.Fe.mask26)))
    let l6 := l5.set! 9 (l5[9]! &&& 0x1fffff)
    leBytesVal (forIn (m := Id) [0:10] (ByteArray.emptyWithCapacity 32, (0 : UInt64), (0 : UInt64))
      fun i (st : ByteArray × UInt64 × UInt64) =>
        let acc1 := st.2.1 ||| (l6[i]! <<< st.2.2)
        let nb1 := st.2.2 + 26
        let r := forIn (m := Id) Lean.Loop.mk (st.1, acc1, nb1)
          fun _ (s : ByteArray × UInt64 × UInt64) =>
            if (decide (s.2.2 ≥ 8) && decide (s.1.size < 32)) = true then
              .yield (s.1.push s.2.1.toUInt8, s.2.1 >>> 8, s.2.2 - 8)
            else .done s
        .yield r).1 = limbs26ValAux l3 10 % p25519 := by
  intro q l4 l5 l6
  have hq_spec : q.toNat = (limbs26ValAux l3 10 + 19) / 2 ^ 255 ∧ q.toNat ≤ 1 := by
    dsimp only [q, Id.run]
    rw [range_forIn_yield]
    have hq_inv : ∀ (n : Nat), n ≤ 8 →
        let qn := (List.range' 1 n 1).foldl (fun (q : UInt64) i => (l3[i]! + q) >>> 26) ((l3[0]! + 19) >>> 26)
        qn.toNat = (limbs26ValAux l3 (n + 1) + 19) / (2 ^ 26) ^ (n + 1) ∧ qn.toNat ≤ 1 := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [List.range'_zero, List.foldl_nil, limbs26ValAux, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one]
        have h0 := hl3_low 0 (by decide)
        have hadd0 : (l3[0]! + 19).toNat = l3[0]!.toNat + 19 := by
          rw [UInt64.toNat_add]; change (l3[0]!.toNat + 19) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
        rw [u64_shr26, hadd0]
        exact ⟨rfl, by omega⟩
      | succ n ih =>
        intro hn
        have hlist : List.range' 1 (n + 1) 1 = List.range' 1 n 1 ++ [1 + n] := by
          simpa using (List.range'_concat (s := 1) (n := n) (step := 1))
        dsimp only
        rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hqn, hle1⟩ := ih (by omega)
        have hidx : 1 + n = n + 1 := by omega
        rw [hidx]
        generalize hqp : (List.range' 1 n 1).foldl (fun (q : UInt64) i => (l3[i]! + q) >>> 26) ((l3[0]! + 19) >>> 26) = qprev at hqn hle1 ⊢
        have hli := hl3_low (n + 1) (by omega)
        have hadd_i : (l3[n + 1]! + qprev).toNat = l3[n + 1]!.toNat + qprev.toNat := by
          rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [u64_shr26, hadd_i, hqn]
        refine ⟨?_, by omega⟩
        have hl_succ : limbs26ValAux l3 (n + 2) = limbs26ValAux l3 (n + 1) + l3[n + 1]!.toNat * (2 ^ 26) ^ (n + 1) := rfl
        rw [hl_succ, Nat.pow_succ (2 ^ 26) (n + 1), ← Nat.div_div_eq_div_mul]
        have hpos : 0 < (2 ^ 26) ^ (n + 1) := Nat.pow_pos (by decide)
        have hre : limbs26ValAux l3 (n + 1) + l3[n + 1]!.toNat * (2 ^ 26) ^ (n + 1) + 19 =
            (limbs26ValAux l3 (n + 1) + 19) + l3[n + 1]!.toNat * (2 ^ 26) ^ (n + 1) := by omega
        rw [hre, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
    have hr : ([1:9] : Std.Legacy.Range).size = 8 := rfl
    have hst : ([1:9] : Std.Legacy.Range).start = 1 := rfl
    have hsp : ([1:9] : Std.Legacy.Range).step = 1 := rfl
    rw [hst, hsp, hr]
    obtain ⟨hq8, hq8_le1⟩ := hq_inv 8 (Nat.le_refl _)
    have hl3_9_lt : l3[9]!.toNat < 2 ^ 22 := by
      have hge : l3[9]!.toNat * (2 ^ 26) ^ 9 ≤ limbs26ValAux l3 10 := by simp only [limbs26ValAux]; omega
      have h22 : 2 ^ 22 * (2 ^ 26) ^ 9 = 2 * 2 ^ 255 := by
        rw [show (2 : Nat) ^ 22 = 2 * 2 ^ 21 by decide, Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
      have : 2 * p25519 < 2 * 2 ^ 255 := by rw [two_pow_255_eq]; omega
      by_cases hlt : l3[9]!.toNat < 2 ^ 22
      · exact hlt
      · have hmul : 2 ^ 22 * (2 ^ 26) ^ 9 ≤ l3[9]!.toNat * (2 ^ 26) ^ 9 := Nat.mul_le_mul_right _ (by omega)
        omega
    generalize hq8p : (List.range' 1 8 1).foldl (fun (q : UInt64) i => (l3[i]! + q) >>> 26) ((l3[0]! + 19) >>> 26) = q8val at hq8 hq8_le1 ⊢
    have hadd9 : (l3[9]! + q8val).toNat = l3[9]!.toNat + q8val.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [u64_shr21, hadd9, hq8]
    have hdiv_eq : (l3[9]!.toNat + (limbs26ValAux l3 9 + 19) / (2 ^ 26) ^ 9) / 2 ^ 21 =
        (limbs26ValAux l3 10 + 19) / 2 ^ 255 := by
      have h255 : 2 ^ 255 = (2 ^ 26) ^ 9 * 2 ^ 21 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      have hl_10 : limbs26ValAux l3 10 = limbs26ValAux l3 9 + l3[9]!.toNat * (2 ^ 26) ^ 9 := rfl
      rw [h255, ← Nat.div_div_eq_div_mul, hl_10]
      have hpos : 0 < (2 ^ 26) ^ 9 := Nat.pow_pos (by decide)
      have hre : limbs26ValAux l3 9 + l3[9]!.toNat * (2 ^ 26) ^ 9 + 19 =
          (limbs26ValAux l3 9 + 19) + l3[9]!.toNat * (2 ^ 26) ^ 9 := by omega
      rw [hre, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
    rw [hdiv_eq]
    have hlt2 : limbs26ValAux l3 10 + 19 < 2 * 2 ^ 255 := by
      have : 2 * p25519 + 19 < 2 * 2 ^ 255 := by rw [two_pow_255_eq]; omega
      omega
    exact ⟨rfl, by have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2); omega⟩
  obtain ⟨hq_eq, hq_le1⟩ := hq_spec
  have h19q : (l3[0]! + 19 * q).toNat = l3[0]!.toNat + 19 * q.toNat := by
    have hm19 : ((19 : UInt64) * q).toNat = 19 * q.toNat := by
      rw [UInt64.toNat_mul]; change (19 * q.toNat) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
    have h0 := hl3_low 0 (by decide)
    rw [UInt64.toNat_add, hm19]; exact Nat.mod_eq_of_lt (by omega)
  have hl4_sz : l4.size = 10 := by rw [Array.size_set!, hl3_sz]
  have hl4_lt : ∀ i, i < 10 → l4[i]!.toNat < 2 ^ 26 + 20 := by
    intro i hi
    rw [array_getElem!_set! l3 0 i _ (by omega) (by omega)]
    by_cases h0 : 0 = i
    · subst h0; rw [ite_eq_left rfl, h19q]; have := hl3_low 0 (by decide); omega
    · rw [ite_eq_right h0]
      by_cases h9 : i < 9
      · have := hl3_low i h9; omega
      · have : i = 9 := by omega
        subst this
        have hge : l3[9]!.toNat * (2 ^ 26) ^ 9 ≤ limbs26ValAux l3 10 := by simp only [limbs26ValAux]; omega
        have h22 : 2 ^ 22 * (2 ^ 26) ^ 9 = 2 * 2 ^ 255 := by
          rw [show (2 : Nat) ^ 22 = 2 * 2 ^ 21 by decide, Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
        have hp2 : 2 * p25519 < 2 * 2 ^ 255 := by rw [two_pow_255_eq]; omega
        by_cases hlt22 : l3[9]!.toNat < 2 ^ 22
        · omega
        · have hmul : 2 ^ 22 * (2 ^ 26) ^ 9 ≤ l3[9]!.toNat * (2 ^ 26) ^ 9 := Nat.mul_le_mul_right _ (by omega)
          omega
  have hl4_val : limbs26ValAux l4 10 = limbs26ValAux l3 10 + 19 * q.toNat := by
    have haux : ∀ m, 1 ≤ m → m ≤ 10 → limbs26ValAux l4 m = limbs26ValAux l3 m + 19 * q.toNat := by
      intro m hm1 hm10
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          have h0 : l4[0]! = l3[0]! + 19 * q := by
            rw [array_getElem!_set! l3 0 0 _ (by omega) (by omega), ite_eq_left rfl]
          simp only [limbs26ValAux, Nat.pow_zero, Nat.mul_one, Nat.zero_add, h0, h19q]
        | succ m =>
          have hm : l4[m + 1]! = l3[m + 1]! := by
            rw [array_getElem!_set! l3 0 (m + 1) _ (by omega) (by omega), ite_eq_right (by omega)]
          change limbs26ValAux l4 (m + 1) + l4[m + 1]!.toNat * (2 ^ 26) ^ (m + 1) =
            limbs26ValAux l3 (m + 1) + l3[m + 1]!.toNat * (2 ^ 26) ^ (m + 1) + 19 * q.toNat
          rw [ih (by omega) (by omega), hm]
          omega
    exact haux 10 (by decide) (Nat.le_refl _)
  obtain ⟨hl5_sz, hl5_low, _, hl5_val⟩ := fe_toBytes_carry9 l4 (2 ^ 26 + 20) hl4_sz (by decide) hl4_lt
  change l5.size = 10 at hl5_sz
  change ∀ i, i < 9 → l5[i]!.toNat < 2 ^ 26 at hl5_low
  change limbs26ValAux l5 10 = limbs26ValAux l4 10 at hl5_val
  have hl6_sz : l6.size = 10 := by rw [Array.size_set!, hl5_sz]
  have hl6_low : ∀ i, i < 9 → l6[i]!.toNat < 2 ^ 26 := by
    intro i hi
    rw [array_getElem!_set! l5 9 i _ (by omega) (by omega), ite_eq_right (by omega)]
    exact hl5_low i hi
  have hl6_9 : l6[9]!.toNat < 2 ^ 21 := by
    rw [array_getElem!_set! l5 9 9 _ (by omega) (by omega), ite_eq_left rfl, u64_and_mask21]
    exact Nat.mod_lt _ (by decide)
  have hl6_val : limbs26ValAux l6 10 = limbs26ValAux l3 10 % p25519 := by
    have hl6_mod255 : limbs26ValAux l6 10 = limbs26ValAux l5 10 % 2 ^ 255 := by
      have hpre : limbs26ValAux l6 9 = limbs26ValAux l5 9 := by
        have haux : ∀ m, m ≤ 9 → limbs26ValAux l6 m = limbs26ValAux l5 m := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro hm
            simp only [limbs26ValAux, ih (by omega)]
            rw [array_getElem!_set! l5 9 m _ (by omega) (by omega), ite_eq_right (by omega)]
        exact haux 9 (Nat.le_refl _)
      have h9_val : l6[9]!.toNat = l5[9]!.toNat % 2 ^ 21 := by
        rw [array_getElem!_set! l5 9 9 _ (by omega) (by omega), ite_eq_left rfl, u64_and_mask21]
      have hlt255 : limbs26ValAux l6 10 < 2 ^ 255 := by
        have h9lt : limbs26ValAux l6 9 < (2 ^ 26) ^ 9 := by
          have haux : ∀ m, m ≤ 9 → limbs26ValAux l6 m < (2 ^ 26) ^ m := by
            intro m
            induction m with
            | zero => intro _; simp [limbs26ValAux]
            | succ m ih =>
              intro hm; rw [limbs26ValAux, Nat.pow_succ (2 ^ 26) m]
              have h1 := ih (by omega); have h2 := hl6_low m (by omega)
              have hmul : (l6[m]!.toNat + 1) * (2 ^ 26) ^ m ≤ 2 ^ 26 * (2 ^ 26) ^ m := Nat.mul_le_mul_right _ h2
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ 26)] at hmul; omega
          exact haux 9 (Nat.le_refl _)
        rw [limbs26ValAux]
        have hmul : (l6[9]!.toNat + 1) * (2 ^ 26) ^ 9 ≤ 2 ^ 21 * (2 ^ 26) ^ 9 := Nat.mul_le_mul_right _ hl6_9
        have h255 : 2 ^ 21 * (2 ^ 26) ^ 9 = 2 ^ 255 := by rw [← Nat.pow_mul, ← Nat.pow_add]
        rw [Nat.add_mul, Nat.one_mul, h255] at hmul
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h9lt _) (by rw [Nat.add_comm]; exact hmul)
      have heq : limbs26ValAux l5 10 = limbs26ValAux l6 10 + (l5[9]!.toNat / 2 ^ 21) * 2 ^ 255 := by
        change limbs26ValAux l5 9 + l5[9]!.toNat * (2 ^ 26) ^ 9 =
          limbs26ValAux l6 9 + l6[9]!.toNat * (2 ^ 26) ^ 9 + (l5[9]!.toNat / 2 ^ 21) * 2 ^ 255
        rw [hpre, h9_val]
        have hdm := Nat.div_add_mod l5[9]!.toNat (2 ^ 21)
        have h255 : 2 ^ 21 * (2 ^ 26) ^ 9 = 2 ^ 255 := by rw [← Nat.pow_mul, ← Nat.pow_add]
        have hmul := congrArg (fun x => x * (2 ^ 26) ^ 9) hdm
        simp only [Nat.add_mul] at hmul
        rw [Nat.mul_comm (2 ^ 21) (l5[9]!.toNat / 2 ^ 21), Nat.mul_assoc (l5[9]!.toNat / 2 ^ 21), h255] at hmul
        rw [← hmul, Nat.add_assoc, Nat.add_comm ((l5[9]!.toNat / 2 ^ 21) * 2 ^ 255)]
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt255]
    rw [hl6_mod255, hl5_val, hl4_val]
    by_cases hlt : limbs26ValAux l3 10 < p25519
    · have hq0 : q.toNat = 0 := by
        rw [hq_eq]; exact Nat.div_eq_of_lt (by rw [two_pow_255_eq]; omega)
      rw [hq0, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (by rw [two_pow_255_eq]; omega)]
    · have hq1 : q.toNat = 1 := by
        have hge : 2 ^ 255 ≤ limbs26ValAux l3 10 + 19 := by rw [two_pow_255_eq]; omega
        have : 1 ≤ (limbs26ValAux l3 10 + 19) / 2 ^ 255 :=
          Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)) |>.mpr (by omega)
        omega
      rw [hq1, Nat.mul_one]
      have hsub : limbs26ValAux l3 10 + 19 = (limbs26ValAux l3 10 - p25519) + 1 * 2 ^ 255 := by
        rw [two_pow_255_eq]; omega
      rw [hsub, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by rw [two_pow_255_eq]; omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [fe_toBytes_pack_val l6 hl6_sz hl6_low hl6_9, hl6_val]

/-- Exact canonical encoding soundness of `Ed25519.Fe.toBytes`: for any `FeBounded a`,
`leBytesVal (Fe.toBytes a) = feVal a % p25519` (and strictly `< p25519`). -/
theorem fe_toBytes_val (a : Ed25519.Fe) (ha : FeBounded a) :
    leBytesVal (Ed25519.Fe.toBytes a) = feVal a % p25519 ∧
    leBytesVal (Ed25519.Fe.toBytes a) < p25519 := by
  suffices hmain : leBytesVal (Ed25519.Fe.toBytes a) = feVal a % p25519 by
    exact ⟨hmain, by rw [hmain]; exact Nat.mod_lt _ p25519_pos⟩
  unfold Ed25519.Fe.toBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  let l0 : Array UInt64 := #[a.l0, a.l1, a.l2, a.l3, a.l4, a.l5, a.l6, a.l7, a.l8, a.l9]
  have hl0_val : limbs26ValAux l0 10 = feVal a := by
    unfold feVal
    simp only [limbs26ValAux, l0]
    change 0 + a.l0.toNat * 1 + a.l1.toNat * 2 ^ 26 + a.l2.toNat * (2 ^ 26) ^ 2 +
      a.l3.toNat * (2 ^ 26) ^ 3 + a.l4.toNat * (2 ^ 26) ^ 4 + a.l5.toNat * (2 ^ 26) ^ 5 +
      a.l6.toNat * (2 ^ 26) ^ 6 + a.l7.toNat * (2 ^ 26) ^ 7 + a.l8.toNat * (2 ^ 26) ^ 8 +
      a.l9.toNat * (2 ^ 26) ^ 9 = _
    simp only [Nat.zero_add, Nat.mul_one, ← Nat.pow_mul]
  have hl0_lt : ∀ i, i < 10 → l0[i]!.toNat < 2 ^ 27 := by
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    intro i hi
    match i, hi with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
    | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7 | 8, _ => exact h8 | 9, _ => exact h9
  obtain ⟨hl1_sz, hl1_low, hl1_9, hl1_val⟩ := fe_toBytes_carry9 l0 (2 ^ 27) rfl (by decide) hl0_lt
  obtain ⟨hl3_sz, hl3_low, hl3_lt_2p, hl3_mod⟩ := fe_toBytes_stage2 _ hl1_sz hl1_low hl1_9
  have h34 := fe_toBytes_stage34 _ hl3_sz hl3_low hl3_lt_2p
  rw [hl3_mod, hl1_val, hl0_val] at h34
  exact h34

/-- Soundness & completeness of `Ed25519.Fe.isZero`: true iff `feVal a ≡ 0 (mod p)`. -/
theorem fe_isZero_iff (a : Ed25519.Fe) (ha : FeBounded a) :
    Ed25519.Fe.isZero a = true ↔ feVal a % p25519 = 0 := by
  unfold Ed25519.Fe.isZero
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [byteArray_forIn_yield_eq_range_foldl]
  have hfold_or : ∀ (b : ByteArray) (l : List Nat) (acc : UInt8),
      (l.foldl (fun c i => c ||| b[i]!) acc = 0) ↔ (acc = 0 ∧ ∀ i ∈ l, b[i]! = 0) := by
    intro b l
    induction l with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih (acc ||| b[y]!), u8_or_eq_zero_iff]
      constructor
      · rintro ⟨⟨ha0, hy0⟩, hall⟩
        refine ⟨ha0, fun i hi => ?_⟩
        rcases hi with rfl | hmem
        · exact hy0
        · exact hall i hmem
      · rintro ⟨ha0, hall⟩
        exact ⟨⟨ha0, hall y (Or.inl rfl)⟩, fun i hi => hall i (Or.inr hi)⟩
  have hle_zero : ∀ (b : ByteArray), (∀ i ∈ List.range' 0 b.size 1, b[i]! = 0) ↔ leBytesVal b = 0 := by
    intro b
    have haux : ∀ n, n ≤ b.size →
        (leBytesValAux b n = 0 ↔ ∀ i, i < n → b[i]! = 0) := by
      intro n
      induction n with
      | zero => intro _; simp [leBytesValAux]
      | succ n ih =>
        intro hn
        simp only [leBytesValAux]
        have hpos : 0 < 256 ^ n := Nat.pow_pos (by decide)
        constructor
        · intro hsum i hi
          have h1 : leBytesValAux b n = 0 := by omega
          have h2 : b[n]!.toNat = 0 := by
            by_cases hz : b[n]!.toNat = 0
            · exact hz
            · have : 1 * 256 ^ n ≤ b[n]!.toNat * 256 ^ n := Nat.mul_le_mul_right _ (by omega)
              omega
          by_cases hin : i < n
          · exact (ih (by omega)).mp h1 i hin
          · have : i = n := by omega
            subst this; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h2
        · intro hall
          have h1 := (ih (by omega)).mpr (fun i hi => hall i (by omega))
          have h2 : b[n]! = 0 := hall n (by omega)
          rw [h1, h2, UInt8.toNat_zero, Nat.zero_mul, Nat.add_zero]
    rw [leBytesVal, haux b.size (Nat.le_refl _)]
    constructor
    · intro hall i hi
      exact hall i (List.mem_range'.mpr ⟨i, hi, by simp⟩)
    · intro hall i hi
      obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
      exact hall (0 + 1 * k) (by omega)
  simp only [beq_iff_eq]
  rw [hfold_or, ← (fe_toBytes_val a ha).1]
  simp only [true_and]
  exact hle_zero (Ed25519.Fe.toBytes a)

/-- Soundness & completeness of `Ed25519.Fe.eq`: true iff `feVal a ≡ feVal b (mod p)`. -/
theorem fe_eq_iff (a b : Ed25519.Fe) (ha : FeBounded a) (hb : FeBounded b) :
    Ed25519.Fe.eq a b = true ↔ feVal a % p25519 = feVal b % p25519 := by
  unfold Ed25519.Fe.eq
  have hsub := fe_sub_spec a b ha hb
  rw [fe_isZero_iff _ hsub.1]
  constructor
  · intro hz
    have := hsub.2
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at this
    exact this.symm
  · intro heq
    have h1 := hsub.2
    rw [heq, Nat.add_mod] at h1
    have hlt1 : feVal (Ed25519.Fe.sub a b) % p25519 < p25519 := Nat.mod_lt _ p25519_pos
    have hlt2 : feVal b % p25519 < p25519 := Nat.mod_lt _ p25519_pos
    by_cases hov : feVal (Ed25519.Fe.sub a b) % p25519 + feVal b % p25519 < p25519
    · rw [Nat.mod_eq_of_lt hov] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

-- ------------------------------------------------------------------ Ristretto255 & ECMH Group Laws

/-- Limb-boundedness for an extended Edwards point (all four coordinates `< 2^27`). -/
def PointBounded (p : Ed25519.Point) : Prop :=
  FeBounded p.x ∧ FeBounded p.y ∧ FeBounded p.z ∧ FeBounded p.t

/-- A valid bounded twisted Edwards curve point over `GF(2^255 - 19)`:
satisfies `-x^2 + y^2 ≡ z^2 + d*t^2 (mod p)` and `x*y ≡ z*t (mod p)`. -/
def ValidEdwardsPoint (p : Ed25519.Point) : Prop :=
  PointBounded p ∧
  (feVal p.y ^ 2) % p25519 = (feVal p.x ^ 2 + feVal p.z ^ 2 + feVal Ed25519.d * feVal p.t ^ 2) % p25519 ∧
  (feVal p.x * feVal p.y) % p25519 = (feVal p.z * feVal p.t) % p25519

private theorem ed25519_d_bounded : FeBounded Ed25519.d := by
  have hfb : ∀ b : ByteArray, FeBounded (Ed25519.Fe.fromBytes b) := by
    intro b
    unfold Ed25519.Fe.fromBytes
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [u64_and_mask26]; exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 26)) (by decide))
  exact hfb _

private theorem ed25519_d2_spec :
    FeBounded Ed25519.d2 ∧ feVal Ed25519.d2 % p25519 = (2 * feVal Ed25519.d) % p25519 := by
  unfold Ed25519.d2
  have h := fe_add_spec Ed25519.d Ed25519.d ed25519_d_bounded ed25519_d_bounded
  refine ⟨h.1, ?_⟩
  rw [h.2, Nat.two_mul]

/-- `Ristretto.eq` is reflexive on all bounded Ristretto points. -/
theorem ecmh_ristretto_eq_refl (a : Ecmh.Ristretto) (ha : PointBounded a.p) :
    Ecmh.Ristretto.eq a a = true := by
  unfold Ecmh.Ristretto.eq
  dsimp only
  have h1 := fe_mul_spec a.p.x a.p.y ha.1 ha.2.1
  have h2 := fe_mul_spec a.p.y a.p.x ha.2.1 ha.1
  have heq : Ed25519.Fe.eq (Ed25519.Fe.mul a.p.x a.p.y) (Ed25519.Fe.mul a.p.y a.p.x) = true := by
    rw [fe_eq_iff _ _ h1.1 h2.1, h1.2, h2.2, Nat.mul_comm]
  rw [heq]; rfl

/-- `Ristretto.eq` is symmetric on all bounded Ristretto points. -/
theorem ecmh_ristretto_eq_symm (a b : Ecmh.Ristretto) (ha : PointBounded a.p) (hb : PointBounded b.p) :
    Ecmh.Ristretto.eq a b = Ecmh.Ristretto.eq b a := by
  unfold Ecmh.Ristretto.eq
  dsimp only
  have hxy := fe_mul_spec a.p.x b.p.y ha.1 hb.2.1
  have hyx := fe_mul_spec a.p.y b.p.x ha.2.1 hb.1
  have hbx := fe_mul_spec b.p.x a.p.y hb.1 ha.2.1
  have hby := fe_mul_spec b.p.y a.p.x hb.2.1 ha.1
  have hyy := fe_mul_spec a.p.y b.p.y ha.2.1 hb.2.1
  have hxx := fe_mul_spec a.p.x b.p.x ha.1 hb.1
  have hbyy := fe_mul_spec b.p.y a.p.y hb.2.1 ha.2.1
  have hbxx := fe_mul_spec b.p.x a.p.x hb.1 ha.1
  have hc1 : Ed25519.Fe.eq (Ed25519.Fe.mul a.p.x b.p.y) (Ed25519.Fe.mul a.p.y b.p.x) =
      Ed25519.Fe.eq (Ed25519.Fe.mul b.p.x a.p.y) (Ed25519.Fe.mul b.p.y a.p.x) := by
    apply Bool.eq_iff_iff.mpr
    rw [fe_eq_iff _ _ hxy.1 hyx.1, fe_eq_iff _ _ hbx.1 hby.1, hxy.2, hyx.2, hbx.2, hby.2,
        Nat.mul_comm (feVal b.p.x), Nat.mul_comm (feVal b.p.y)]
    exact eq_comm
  have hc2 : Ed25519.Fe.eq (Ed25519.Fe.mul a.p.y b.p.y) (Ed25519.Fe.mul a.p.x b.p.x) =
      Ed25519.Fe.eq (Ed25519.Fe.mul b.p.y a.p.y) (Ed25519.Fe.mul b.p.x a.p.x) := by
    apply Bool.eq_iff_iff.mpr
    rw [fe_eq_iff _ _ hyy.1 hxx.1, fe_eq_iff _ _ hbyy.1 hbxx.1, hyy.2, hxx.2, hbyy.2, hbxx.2,
        Nat.mul_comm (feVal b.p.y), Nat.mul_comm (feVal b.p.x)]
  rw [hc1, hc2]

/-- `Ristretto.identity` is a valid bounded curve point. -/
theorem ecmh_ristretto_identity_valid : ValidEdwardsPoint Ecmh.Ristretto.identity.p := by
  unfold ValidEdwardsPoint PointBounded Ecmh.Ristretto.identity Ed25519.Point.identity
  refine ⟨⟨fe_zero_one_spec.1, fe_zero_one_spec.2.2.1, fe_zero_one_spec.2.2.1, fe_zero_one_spec.1⟩, ?_, ?_⟩
  · simp [fe_zero_one_spec.2.1, fe_zero_one_spec.2.2.2]
  · simp [fe_zero_one_spec.2.1, fe_zero_one_spec.2.2.2]

/-- Modular arithmetic bridge in `Int`: lifts `Nat` mod `p` equalities to signed ring arithmetic mod `p`. -/
private theorem nat_mod_eq_iff_int_mod_eq (x y : Nat) :
    x % p25519 = y % p25519 ↔ (x : Int) % (p25519 : Int) = (y : Int) % (p25519 : Int) := by
  constructor
  · intro h; rw [← Int.natCast_emod, ← Int.natCast_emod, h]
  · intro h; rw [← Int.natCast_emod, ← Int.natCast_emod] at h; exact Int.ofNat.inj h

private theorem int_mod_sub_eq_zero (x y : Int) :
    x % (p25519 : Int) = y % (p25519 : Int) ↔ (x - y) % (p25519 : Int) = 0 := by
  constructor
  · intro h
    rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  · intro h
    have h1 : x % (p25519 : Int) = ((x - y) + y) % (p25519 : Int) := by
      congr 1; omega
    rw [h1, Int.add_emod, h, Int.zero_add, Int.emod_emod]

private theorem fe_sub_int_mod (a b : Ed25519.Fe) (ha : FeBounded a) (hb : FeBounded b) :
    (feVal (Ed25519.Fe.sub a b) : Int) % (p25519 : Int) =
      ((feVal a : Int) - (feVal b : Int)) % (p25519 : Int) := by
  have h := (nat_mod_eq_iff_int_mod_eq _ _).mp (fe_sub_spec a b ha hb).2
  simp only [Int.natCast_add] at h
  rw [int_mod_sub_eq_zero] at h ⊢
  have heq : (feVal (Ed25519.Fe.sub a b) : Int) - ((feVal a : Int) - (feVal b : Int)) =
      (feVal (Ed25519.Fe.sub a b) : Int) + (feVal b : Int) - (feVal a : Int) := by omega
  rw [heq]; exact h

private theorem fe_neg_int_mod (a : Ed25519.Fe) (ha : FeBounded a) :
    (feVal (Ed25519.Fe.neg a) : Int) % (p25519 : Int) = (-(feVal a : Int)) % (p25519 : Int) := by
  have h := fe_sub_int_mod Ed25519.Fe.zero a fe_zero_one_spec.1 ha
  simpa [Ed25519.Fe.neg, fe_zero_one_spec.2.1] using h

private theorem fe_add_int_mod (a b : Ed25519.Fe) (ha : FeBounded a) (hb : FeBounded b) :
    (feVal (Ed25519.Fe.add a b) : Int) % (p25519 : Int) =
      ((feVal a : Int) + (feVal b : Int)) % (p25519 : Int) := by
  have h := (nat_mod_eq_iff_int_mod_eq _ _).mp (fe_add_spec a b ha hb).2
  simpa only [Int.natCast_add] using h

private theorem fe_mul_int_mod (a b : Ed25519.Fe) (ha : FeBounded a) (hb : FeBounded b) :
    (feVal (Ed25519.Fe.mul a b) : Int) % (p25519 : Int) =
      ((feVal a : Int) * (feVal b : Int)) % (p25519 : Int) := by
  have h := (nat_mod_eq_iff_int_mod_eq _ _).mp (fe_mul_spec a b ha hb).2
  simpa only [Int.natCast_mul] using h

/-- Coordinate congruence of `Ed25519.Point.add` in signed modular arithmetic mod `p = 2^255 - 19`. -/
private theorem point_add_coords (p q : Ed25519.Point) (hp : PointBounded p) (hq : PointBounded q) :
    let r := Ed25519.Point.add p q
    let x1 : Int := feVal p.x; let y1 : Int := feVal p.y; let z1 : Int := feVal p.z; let t1 : Int := feVal p.t
    let x2 : Int := feVal q.x; let y2 : Int := feVal q.y; let z2 : Int := feVal q.z; let t2 : Int := feVal q.t
    let d : Int := feVal Ed25519.d
    let e : Int := 2 * (x1 * y2 + y1 * x2)
    let h : Int := 2 * (y1 * y2 + x1 * x2)
    let f : Int := 2 * (z1 * z2 - d * t1 * t2)
    let g : Int := 2 * (z1 * z2 + d * t1 * t2)
    PointBounded r ∧
    (feVal r.x : Int) % p25519 = (e * f) % p25519 ∧
    (feVal r.y : Int) % p25519 = (g * h) % p25519 ∧
    (feVal r.z : Int) % p25519 = (f * g) % p25519 ∧
    (feVal r.t : Int) % p25519 = (e * h) % p25519 := by
  rcases hp with ⟨hpx, hpy, hpz, hpt⟩
  rcases hq with ⟨hqx, hqy, hqz, hqt⟩
  unfold Ed25519.Point.add
  dsimp only
  let A := Ed25519.Fe.mul (Ed25519.Fe.sub p.y p.x) (Ed25519.Fe.sub q.y q.x)
  let B := Ed25519.Fe.mul (Ed25519.Fe.add p.y p.x) (Ed25519.Fe.add q.y q.x)
  let C := Ed25519.Fe.mul (Ed25519.Fe.mul p.t Ed25519.d2) q.t
  let D := Ed25519.Fe.add (Ed25519.Fe.mul p.z q.z) (Ed25519.Fe.mul p.z q.z)
  have hsub1 := fe_sub_spec p.y p.x hpy hpx
  have hsub2 := fe_sub_spec q.y q.x hqy hqx
  have ha := fe_mul_spec _ _ hsub1.1 hsub2.1
  have hadd1 := fe_add_spec p.y p.x hpy hpx
  have hadd2 := fe_add_spec q.y q.x hqy hqx
  have hb := fe_mul_spec _ _ hadd1.1 hadd2.1
  have htd := fe_mul_spec p.t Ed25519.d2 hpt ed25519_d2_spec.1
  have hc := fe_mul_spec _ q.t htd.1 hqt
  have hzz := fe_mul_spec p.z q.z hpz hqz
  have hdd := fe_add_spec _ _ hzz.1 hzz.1
  have he := fe_sub_spec B A hb.1 ha.1
  have hf := fe_sub_spec D C hdd.1 hc.1
  have hg := fe_add_spec D C hdd.1 hc.1
  have hh := fe_add_spec B A hb.1 ha.1
  have hrx := fe_mul_spec _ _ he.1 hf.1
  have hry := fe_mul_spec _ _ hg.1 hh.1
  have hrz := fe_mul_spec _ _ hf.1 hg.1
  have hrt := fe_mul_spec _ _ he.1 hh.1
  have hm_a : (feVal A : Int) % p25519 =
      (((feVal p.y : Int) - feVal p.x) * ((feVal q.y : Int) - feVal q.x)) % p25519 := by
    rw [fe_mul_int_mod _ _ hsub1.1 hsub2.1, Int.mul_emod,
        fe_sub_int_mod p.y p.x hpy hpx, fe_sub_int_mod q.y q.x hqy hqx, ← Int.mul_emod]
  have hm_b : (feVal B : Int) % p25519 =
      (((feVal p.y : Int) + feVal p.x) * ((feVal q.y : Int) + feVal q.x)) % p25519 := by
    rw [fe_mul_int_mod _ _ hadd1.1 hadd2.1, Int.mul_emod,
        fe_add_int_mod p.y p.x hpy hpx, fe_add_int_mod q.y q.x hqy hqx, ← Int.mul_emod]
  have hm_c : (feVal C : Int) % p25519 =
      (2 * ((feVal Ed25519.d : Int) * feVal p.t * feVal q.t)) % p25519 := by
    have hd2 : (feVal Ed25519.d2 : Int) % p25519 = (2 * (feVal Ed25519.d : Int)) % p25519 := by
      have h := (nat_mod_eq_iff_int_mod_eq _ _).mp ed25519_d2_spec.2
      rw [Int.natCast_mul] at h
      exact h
    rw [fe_mul_int_mod _ _ htd.1 hqt, Int.mul_emod,
        fe_mul_int_mod p.t Ed25519.d2 hpt ed25519_d2_spec.1, Int.mul_emod (feVal p.t : Int),
        hd2, ← Int.mul_emod (feVal p.t : Int), ← Int.mul_emod]
    exact congrArg (· % (p25519 : Int))
      ((fun d t1 t2 : Int => by ac_rfl : ∀ d t1 t2 : Int, t1 * (2 * d) * t2 = 2 * (d * t1 * t2))
        (feVal Ed25519.d) (feVal p.t) (feVal q.t))
  have hm_dd : (feVal D : Int) % p25519 =
      (2 * ((feVal p.z : Int) * feVal q.z)) % p25519 := by
    rw [fe_add_int_mod _ _ hzz.1 hzz.1, Int.add_emod, fe_mul_int_mod p.z q.z hpz hqz, ← Int.add_emod]
    exact congrArg (· % (p25519 : Int)) (by omega)
  have hm_e : (feVal (Ed25519.Fe.sub B A) : Int) % p25519 =
      (2 * ((feVal p.x : Int) * feVal q.y + (feVal p.y : Int) * feVal q.x)) % p25519 := by
    rw [fe_sub_int_mod B A hb.1 ha.1, Int.sub_emod, hm_b, hm_a, ← Int.sub_emod]
    apply congrArg (· % (p25519 : Int))
    have h1 : ∀ x1 y1 x2 y2 : Int, (y1 + x1) * (y2 + x2) - (y1 - x1) * (y2 - x2) = 2 * (x1 * y2 + y1 * x2) := by
      intro x1 y1 x2 y2
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]; omega
    exact h1 _ _ _ _
  have hm_h : (feVal (Ed25519.Fe.add B A) : Int) % p25519 =
      (2 * ((feVal p.y : Int) * feVal q.y + (feVal p.x : Int) * feVal q.x)) % p25519 := by
    rw [fe_add_int_mod B A hb.1 ha.1, Int.add_emod, hm_b, hm_a, ← Int.add_emod]
    apply congrArg (· % (p25519 : Int))
    have h1 : ∀ x1 y1 x2 y2 : Int, (y1 + x1) * (y2 + x2) + (y1 - x1) * (y2 - x2) = 2 * (y1 * y2 + x1 * x2) := by
      intro x1 y1 x2 y2
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]; omega
    exact h1 _ _ _ _
  have hm_f : (feVal (Ed25519.Fe.sub D C) : Int) % p25519 =
      (2 * ((feVal p.z : Int) * feVal q.z - (feVal Ed25519.d : Int) * feVal p.t * feVal q.t)) % p25519 := by
    rw [fe_sub_int_mod D C hdd.1 hc.1, Int.sub_emod, hm_dd, hm_c, ← Int.sub_emod]
    exact congrArg (· % (p25519 : Int)) (by rw [Int.mul_sub])
  have hm_g : (feVal (Ed25519.Fe.add D C) : Int) % p25519 =
      (2 * ((feVal p.z : Int) * feVal q.z + (feVal Ed25519.d : Int) * feVal p.t * feVal q.t)) % p25519 := by
    rw [fe_add_int_mod D C hdd.1 hc.1, Int.add_emod, hm_dd, hm_c, ← Int.add_emod]
    exact congrArg (· % (p25519 : Int)) (by rw [Int.mul_add])
  refine ⟨⟨hrx.1, hry.1, hrz.1, hrt.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [fe_mul_int_mod _ _ he.1 hf.1, Int.mul_emod, hm_e, hm_f, ← Int.mul_emod]
  · rw [fe_mul_int_mod _ _ hg.1 hh.1, Int.mul_emod, hm_g, hm_h, ← Int.mul_emod]
  · rw [fe_mul_int_mod _ _ hf.1 hg.1, Int.mul_emod, hm_f, hm_g, ← Int.mul_emod]
  · rw [fe_mul_int_mod _ _ he.1 hh.1, Int.mul_emod, hm_e, hm_h, ← Int.mul_emod]

/-- `Ristretto.neg` preserves `PointBounded` and `ValidEdwardsPoint`. -/
theorem ecmh_ristretto_neg_valid (a : Ecmh.Ristretto) (ha : ValidEdwardsPoint a.p) :
    ValidEdwardsPoint (Ecmh.Ristretto.neg a).p := by
  rcases a with ⟨⟨ax, ay, az, at_⟩⟩
  rcases ha with ⟨⟨hpx, hpy, hpz, hpt⟩, hcurve, hxy⟩
  unfold ValidEdwardsPoint PointBounded Ecmh.Ristretto.neg Ed25519.Point.neg
  dsimp only
  have hnx := fe_neg_spec ax hpx
  have hnt := fe_neg_spec at_ hpt
  refine ⟨⟨hnx.1, hpy, hpz, hnt.1⟩, ?_, ?_⟩
  · rw [nat_mod_eq_iff_int_mod_eq] at hcurve ⊢
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hcurve ⊢
    have hsqx : ((feVal (Ed25519.Fe.neg ax) : Int) ^ 2) % p25519 = ((feVal ax : Int) ^ 2) % p25519 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [Int.mul_emod, fe_neg_int_mod ax hpx, ← Int.mul_emod, Int.neg_mul_neg]
    have hsqt : ((feVal (Ed25519.Fe.neg at_) : Int) ^ 2) % p25519 = ((feVal at_ : Int) ^ 2) % p25519 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [Int.mul_emod, fe_neg_int_mod at_ hpt, ← Int.mul_emod, Int.neg_mul_neg]
    have hcongr : ∀ (u u' v w c c' m : Int), u % m = u' % m → c % m = c' % m →
        (u + v + w * c) % m = (u' + v + w * c') % m := by
      intro u u' v w c c' m hu hc
      rw [Int.add_emod, Int.add_emod (u' + v), Int.add_emod u, Int.add_emod u',
          Int.mul_emod w c, Int.mul_emod w c', hu, hc]
    rw [hcurve]
    exact hcongr _ _ _ _ _ _ _ hsqx.symm hsqt.symm
  · rw [nat_mod_eq_iff_int_mod_eq] at hxy ⊢
    simp only [Int.natCast_mul] at hxy ⊢
    rw [Int.mul_emod, fe_neg_int_mod ax hpx, ← Int.mul_emod,
        Int.mul_emod (feVal az : Int), fe_neg_int_mod at_ hpt, ← Int.mul_emod,
        Int.neg_mul, Int.mul_neg]
    have hneg_mod : ∀ u v : Int, u % (p25519 : Int) = v % (p25519 : Int) →
        (-u) % (p25519 : Int) = (-v) % (p25519 : Int) := by
      intro u v huv
      rw [int_mod_sub_eq_zero] at huv ⊢
      have hsub : -u - -v = -(u - v) := by omega
      rw [hsub]
      have hmul := congrArg (fun t => (-1 * t) % (p25519 : Int)) huv
      rw [Int.mul_emod (-1), Int.emod_emod, ← Int.mul_emod (-1),
          Int.neg_mul, Int.one_mul, Int.mul_zero, Int.zero_emod] at hmul
      exact hmul
    exact hneg_mod _ _ hxy

/-- Pure 9-variable modular algebra core for twisted Edwards extended point addition closure:
if `(x1, y1, z1, t1)` and `(x2, y2, z2, t2)` satisfy `y^2 ≡ x^2 + z^2 + d*t^2` and `x*y ≡ z*t (mod p)`,
then the Hisil-Wong-Carter-Dawson sum `(e*f, g*h, f*g, e*h)` satisfies the curve equation mod `p`. -/
private theorem edwards_add_curve_alg (x1 y1 z1 t1 x2 y2 z2 t2 d : Int)
    (hc1 : (y1 ^ 2 - (x1 ^ 2 + z1 ^ 2 + d * t1 ^ 2)) % p25519 = 0)
    (hc2 : (y2 ^ 2 - (x2 ^ 2 + z2 ^ 2 + d * t2 ^ 2)) % p25519 = 0)
    (hxy1 : (x1 * y1 - z1 * t1) % p25519 = 0)
    (hxy2 : (x2 * y2 - z2 * t2) % p25519 = 0) :
    let e : Int := 2 * (x1 * y2 + y1 * x2)
    let h : Int := 2 * (y1 * y2 + x1 * x2)
    let f : Int := 2 * (z1 * z2 - d * t1 * t2)
    let g : Int := 2 * (z1 * z2 + d * t1 * t2)
    ((g * h) ^ 2 - ((e * f) ^ 2 + (f * g) ^ 2 + d * (e * h) ^ 2)) % p25519 = 0 := by
  intro e h f g
  have hsq_mod : ∀ (u v : Int), u % p25519 = v % p25519 → (u ^ 2) % p25519 = (v ^ 2) % p25519 := by
    intro u v huv; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; rw [Int.mul_emod, huv, ← Int.mul_emod]
  have hmod_zero_mul : ∀ (u v : Int), v % p25519 = 0 → (u * v) % p25519 = 0 := by
    intro u v hv; rw [Int.mul_emod, hv, Int.mul_zero, Int.zero_emod]
  let A := z1 * z2; let B := d * t1 * t2
  let U := x1 * y2 + y1 * x2; let V := y1 * y2 + x1 * x2
  have h16 : (g * h) ^ 2 - ((e * f) ^ 2 + (f * g) ^ 2 + d * (e * h) ^ 2) =
      16 * ((A + B) ^ 2 * V ^ 2 - (A - B) ^ 2 * U ^ 2 - (A ^ 2 - B ^ 2) ^ 2 - d * U ^ 2 * V ^ 2) := by
    have h22 : ∀ u v : Int, (2 * u) * (2 * v) = 4 * (u * v) := fun u v => by
      rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
    have hsq4 : ∀ u : Int, (4 * u) ^ 2 = 16 * u ^ 2 := fun u => by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [show (16 : Int) = 4 * 4 from rfl]; ac_rfl
    have hsq_mul : ∀ u v : Int, (u * v) ^ 2 = u ^ 2 * v ^ 2 := fun u v => by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have hdiffsq : (A - B) * (A + B) = A ^ 2 - B ^ 2 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_add]
      rw [Int.mul_comm B A]; omega
    have hgh : g * h = 4 * ((A + B) * V) := h22 (A + B) V
    have hef : e * f = 4 * ((A - B) * U) := by
      change (2 * U) * (2 * (A - B)) = _; rw [h22, Int.mul_comm U (A - B)]
    have hfg : f * g = 4 * (A ^ 2 - B ^ 2) := by
      change (2 * (A - B)) * (2 * (A + B)) = _; rw [h22, hdiffsq]
    have heh : e * h = 4 * (U * V) := h22 U V
    rw [hgh, hef, hfg, heh, hsq4, hsq4, hsq4, hsq4, hsq_mul (A + B) V, hsq_mul (A - B) U, hsq_mul U V]
    have hd16 : d * (16 * (U ^ 2 * V ^ 2)) = 16 * (d * U ^ 2 * V ^ 2) := by ac_rfl
    rw [hd16]; omega
  rw [h16]
  apply hmod_zero_mul
  let r1 := z1 ^ 2 + d * t1 ^ 2
  let r2 := z2 ^ 2 + d * t2 ^ 2
  let S1 := x1 ^ 2 + y1 ^ 2
  let S2 := x2 ^ 2 + y2 ^ 2
  have hV2U2 : (V ^ 2 - U ^ 2) % p25519 = (r1 * r2) % p25519 := by
    have halg : V ^ 2 - U ^ 2 = (y1 ^ 2 - x1 ^ 2) * (y2 ^ 2 - x2 ^ 2) := by
      dsimp only [U, V]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have h1 : x1 * y2 * (y1 * x2) = y1 * y2 * (x1 * x2) := by ac_rfl
      have h2 : y1 * x2 * (x1 * y2) = x1 * x2 * (y1 * y2) := by ac_rfl
      have h3 : y1 * y2 * (y1 * y2) = y1 * y1 * (y2 * y2) := by ac_rfl
      have h4 : x1 * x2 * (x1 * x2) = x1 * x1 * (x2 * x2) := by ac_rfl
      have h5 : x1 * y2 * (x1 * y2) = x1 * x1 * (y2 * y2) := by ac_rfl
      have h6 : y1 * x2 * (y1 * x2) = y1 * y1 * (x2 * x2) := by ac_rfl
      rw [h1, h2, h3, h4, h5, h6]; omega
    have hm1 : (y1 ^ 2 - x1 ^ 2) % p25519 = r1 % p25519 := by
      rw [int_mod_sub_eq_zero]; have : (y1 ^ 2 - x1 ^ 2) - r1 = y1 ^ 2 - (x1 ^ 2 + z1 ^ 2 + d * t1 ^ 2) := by dsimp only [r1]; omega
      rw [this]; exact hc1
    have hm2 : (y2 ^ 2 - x2 ^ 2) % p25519 = r2 % p25519 := by
      rw [int_mod_sub_eq_zero]; have : (y2 ^ 2 - x2 ^ 2) - r2 = y2 ^ 2 - (x2 ^ 2 + z2 ^ 2 + d * t2 ^ 2) := by dsimp only [r2]; omega
      rw [this]; exact hc2
    rw [halg, Int.mul_emod, hm1, hm2, ← Int.mul_emod]
  have hUV : (U * V) % p25519 = (z1 * t1 * S2 + z2 * t2 * S1) % p25519 := by
    have halg : U * V = x1 * y1 * S2 + x2 * y2 * S1 := by
      dsimp only [U, V, S1, S2]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
      have h1 : x1 * y2 * (y1 * y2) = x1 * y1 * (y2 * y2) := by ac_rfl
      have h2 : x1 * y2 * (x1 * x2) = x2 * y2 * (x1 * x1) := by ac_rfl
      have h3 : y1 * x2 * (y1 * y2) = x2 * y2 * (y1 * y1) := by ac_rfl
      have h4 : y1 * x2 * (x1 * x2) = x1 * y1 * (x2 * x2) := by ac_rfl
      rw [h1, h2, h3, h4]; omega
    have hm1 : (x1 * y1) % p25519 = (z1 * t1) % p25519 := (int_mod_sub_eq_zero _ _).mpr hxy1
    have hm2 : (x2 * y2) % p25519 = (z2 * t2) % p25519 := (int_mod_sub_eq_zero _ _).mpr hxy2
    rw [halg, Int.add_emod, Int.mul_emod (x1 * y1), hm1, ← Int.mul_emod (z1 * t1),
        Int.mul_emod (x2 * y2), hm2, ← Int.mul_emod (z2 * t2), ← Int.add_emod]
  have hU2V2 : (U ^ 2 + V ^ 2) % p25519 = (S1 * S2 + 4 * (z1 * t1) * (z2 * t2)) % p25519 := by
    have halg : U ^ 2 + V ^ 2 = S1 * S2 + 4 * (x1 * y1) * (x2 * y2) := by
      dsimp only [U, V, S1, S2]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
      have h1 : x1 * y2 * (y1 * x2) = x1 * y1 * (x2 * y2) := by ac_rfl
      have h2 : y1 * x2 * (x1 * y2) = x1 * y1 * (x2 * y2) := by ac_rfl
      have h3 : y1 * y2 * (x1 * x2) = x1 * y1 * (x2 * y2) := by ac_rfl
      have h4 : x1 * x2 * (y1 * y2) = x1 * y1 * (x2 * y2) := by ac_rfl
      have h5 : x1 * y2 * (x1 * y2) = x1 * x1 * (y2 * y2) := by ac_rfl
      have h6 : y1 * x2 * (y1 * x2) = y1 * y1 * (x2 * x2) := by ac_rfl
      have h7 : y1 * y2 * (y1 * y2) = y1 * y1 * (y2 * y2) := by ac_rfl
      have h8 : x1 * x2 * (x1 * x2) = x1 * x1 * (x2 * x2) := by ac_rfl
      rw [h1, h2, h3, h4, h5, h6, h7, h8, Int.mul_assoc 4]; omega
    have hm1 : (x1 * y1) % p25519 = (z1 * t1) % p25519 := (int_mod_sub_eq_zero _ _).mpr hxy1
    have hm2 : (x2 * y2) % p25519 = (z2 * t2) % p25519 := (int_mod_sub_eq_zero _ _).mpr hxy2
    rw [halg, Int.add_emod, Int.mul_emod (4 * (x1 * y1)), Int.mul_emod 4 (x1 * y1),
        hm1, hm2, ← Int.mul_emod 4 (z1 * t1), ← Int.mul_emod (4 * (z1 * t1)), ← Int.add_emod]
  have hS1sq : (S1 ^ 2) % p25519 = (r1 ^ 2 + 4 * z1 ^ 2 * t1 ^ 2) % p25519 := by
    have halg : S1 ^ 2 = (y1 ^ 2 - x1 ^ 2) ^ 2 + 4 * (x1 * y1) ^ 2 := by
      dsimp only [S1]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have h1 : x1 * y1 * (x1 * y1) = x1 * x1 * (y1 * y1) := by ac_rfl
      have h2 : y1 * y1 * (x1 * x1) = x1 * x1 * (y1 * y1) := by ac_rfl
      rw [h1, h2]; omega
    have hm1 : (y1 ^ 2 - x1 ^ 2) % p25519 = r1 % p25519 := by
      rw [int_mod_sub_eq_zero]; have : (y1 ^ 2 - x1 ^ 2) - r1 = y1 ^ 2 - (x1 ^ 2 + z1 ^ 2 + d * t1 ^ 2) := by dsimp only [r1]; omega
      rw [this]; exact hc1
    have hm2 : (x1 * y1) % p25519 = (z1 * t1) % p25519 := (int_mod_sub_eq_zero _ _).mpr hxy1
    have hzt : (z1 * t1) ^ 2 = z1 ^ 2 * t1 ^ 2 := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [halg, Int.add_emod, hsq_mod _ _ hm1, Int.mul_emod 4, hsq_mod _ _ hm2, hzt,
        ← Int.mul_emod 4, ← Int.add_emod, Int.mul_assoc 4]
  have hS2sq : (S2 ^ 2) % p25519 = (r2 ^ 2 + 4 * z2 ^ 2 * t2 ^ 2) % p25519 := by
    have halg : S2 ^ 2 = (y2 ^ 2 - x2 ^ 2) ^ 2 + 4 * (x2 * y2) ^ 2 := by
      dsimp only [S2]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have h1 : x2 * y2 * (x2 * y2) = x2 * x2 * (y2 * y2) := by ac_rfl
      have h2 : y2 * y2 * (x2 * x2) = x2 * x2 * (y2 * y2) := by ac_rfl
      rw [h1, h2]; omega
    have hm1 : (y2 ^ 2 - x2 ^ 2) % p25519 = r2 % p25519 := by
      rw [int_mod_sub_eq_zero]; have : (y2 ^ 2 - x2 ^ 2) - r2 = y2 ^ 2 - (x2 ^ 2 + z2 ^ 2 + d * t2 ^ 2) := by dsimp only [r2]; omega
      rw [this]; exact hc2
    have hm2 : (x2 * y2) % p25519 = (z2 * t2) % p25519 := (int_mod_sub_eq_zero _ _).mpr hxy2
    have hzt : (z2 * t2) ^ 2 = z2 ^ 2 * t2 ^ 2 := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [halg, Int.add_emod, hsq_mod _ _ hm1, Int.mul_emod 4, hsq_mod _ _ hm2, hzt,
        ← Int.mul_emod 4, ← Int.add_emod, Int.mul_assoc 4]
  have hsplit : (A + B) ^ 2 * V ^ 2 - (A - B) ^ 2 * U ^ 2 - (A ^ 2 - B ^ 2) ^ 2 - d * U ^ 2 * V ^ 2 =
      (A ^ 2 + B ^ 2) * (V ^ 2 - U ^ 2) + 2 * A * B * (U ^ 2 + V ^ 2) - (A ^ 2 - B ^ 2) ^ 2 - d * (U * V) ^ 2 := by
    have huv : U ^ 2 * V ^ 2 = (U * V) ^ 2 := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [Int.mul_assoc d (U ^ 2) (V ^ 2), huv]
    have h1 : (A + B) ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
      rw [Int.mul_comm B A, Int.mul_assoc 2]; omega
    have h2 : (A - B) ^ 2 = A ^ 2 + B ^ 2 - 2 * A * B := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_sub]
      rw [Int.mul_comm B A, Int.mul_assoc 2]; omega
    rw [h1, h2, Int.add_mul, Int.sub_mul, Int.mul_sub (A ^ 2 + B ^ 2), Int.mul_add (2 * A * B)]; omega
  rw [hsplit]
  have hUVsq : ((U * V) ^ 2) % p25519 = ((z1 * t1 * S2 + z2 * t2 * S1) ^ 2) % p25519 := hsq_mod _ _ hUV
  have hstep1 : ((A ^ 2 + B ^ 2) * (V ^ 2 - U ^ 2) + 2 * A * B * (U ^ 2 + V ^ 2) - (A ^ 2 - B ^ 2) ^ 2 - d * (U * V) ^ 2) % p25519 =
      ((A ^ 2 + B ^ 2) * (r1 * r2) + 2 * A * B * (S1 * S2 + 4 * (z1 * t1) * (z2 * t2)) - (A ^ 2 - B ^ 2) ^ 2 -
        d * (z1 * t1 * S2 + z2 * t2 * S1) ^ 2) % p25519 := by
    rw [Int.sub_emod, Int.sub_emod ((A ^ 2 + B ^ 2) * _ + _), Int.add_emod ((A ^ 2 + B ^ 2) * _),
        Int.mul_emod (A ^ 2 + B ^ 2), hV2U2, ← Int.mul_emod (A ^ 2 + B ^ 2),
        Int.mul_emod (2 * A * B), hU2V2, ← Int.mul_emod (2 * A * B),
        Int.mul_emod d ((U * V) ^ 2), hUVsq, ← Int.mul_emod d,
        ← Int.add_emod ((A ^ 2 + B ^ 2) * (r1 * r2)),
        ← Int.sub_emod ((A ^ 2 + B ^ 2) * (r1 * r2) + _), ← Int.sub_emod]
  rw [hstep1]
  have hcancel_cross :
      (A ^ 2 + B ^ 2) * (r1 * r2) + 2 * A * B * (S1 * S2 + 4 * (z1 * t1) * (z2 * t2)) - (A ^ 2 - B ^ 2) ^ 2 -
        d * (z1 * t1 * S2 + z2 * t2 * S1) ^ 2 =
      (A ^ 2 + B ^ 2) * (r1 * r2) + 8 * d * (z1 ^ 2 * t1 ^ 2) * (z2 ^ 2 * t2 ^ 2) - (A ^ 2 - B ^ 2) ^ 2 -
        d * (z1 ^ 2 * t1 ^ 2) * S2 ^ 2 - d * (z2 ^ 2 * t2 ^ 2) * S1 ^ 2 := by
    have hsq_exp : (z1 * t1 * S2 + z2 * t2 * S1) ^ 2 =
        (z1 ^ 2 * t1 ^ 2) * S2 ^ 2 + (z2 ^ 2 * t2 ^ 2) * S1 ^ 2 + 2 * (z1 * t1) * (z2 * t2) * (S1 * S2) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
      have h1 : z1 * t1 * S2 * (z1 * t1 * S2) = z1 * z1 * (t1 * t1) * (S2 * S2) := by ac_rfl
      have h2 : z2 * t2 * S1 * (z2 * t2 * S1) = z2 * z2 * (t2 * t2) * (S1 * S1) := by ac_rfl
      have h3 : z1 * t1 * S2 * (z2 * t2 * S1) = z1 * t1 * (z2 * t2) * (S1 * S2) := by ac_rfl
      have h4 : z2 * t2 * S1 * (z1 * t1 * S2) = z1 * t1 * (z2 * t2) * (S1 * S2) := by ac_rfl
      rw [h1, h2, h3, h4, Int.mul_assoc 2, Int.mul_assoc 2]; omega
    have h8 : 2 * A * B * (4 * (z1 * t1) * (z2 * t2)) = 8 * d * (z1 ^ 2 * t1 ^ 2) * (z2 ^ 2 * t2 ^ 2) := by
      dsimp only [A, B]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [show (8 : Int) = 2 * 4 from rfl]; ac_rfl
    have hcross : 2 * A * B * (S1 * S2) = d * (2 * (z1 * t1) * (z2 * t2) * (S1 * S2)) := by
      dsimp only [A, B]; ac_rfl
    rw [hsq_exp, Int.mul_add (2 * A * B), h8, hcross, Int.mul_add d, Int.mul_add d,
        ← Int.mul_assoc d (z1 ^ 2 * t1 ^ 2), ← Int.mul_assoc d (z2 ^ 2 * t2 ^ 2)]
    omega
  rw [hcancel_cross]
  have hstep2 :
      ((A ^ 2 + B ^ 2) * (r1 * r2) + 8 * d * (z1 ^ 2 * t1 ^ 2) * (z2 ^ 2 * t2 ^ 2) - (A ^ 2 - B ^ 2) ^ 2 -
        d * (z1 ^ 2 * t1 ^ 2) * S2 ^ 2 - d * (z2 ^ 2 * t2 ^ 2) * S1 ^ 2) % p25519 =
      ((A ^ 2 + B ^ 2) * (r1 * r2) + 8 * d * (z1 ^ 2 * t1 ^ 2) * (z2 ^ 2 * t2 ^ 2) - (A ^ 2 - B ^ 2) ^ 2 -
        d * (z1 ^ 2 * t1 ^ 2) * (r2 ^ 2 + 4 * z2 ^ 2 * t2 ^ 2) -
        d * (z2 ^ 2 * t2 ^ 2) * (r1 ^ 2 + 4 * z1 ^ 2 * t1 ^ 2)) % p25519 := by
    have hsub_c : ∀ (u v v' w w' : Int), v % p25519 = v' % p25519 → w % p25519 = w' % p25519 →
        (u - v - w) % p25519 = (u - v' - w') % p25519 := by
      intro u v v' w w' hv hw
      rw [Int.sub_emod, Int.sub_emod (u - v'), Int.sub_emod u v, Int.sub_emod u v', hv, hw]
    exact hsub_c _ _ _ _ _
      (by rw [Int.mul_emod, hS2sq, ← Int.mul_emod])
      (by rw [Int.mul_emod, hS1sq, ← Int.mul_emod])
  rw [hstep2]
  have hzero :
      (A ^ 2 + B ^ 2) * (r1 * r2) + 8 * d * (z1 ^ 2 * t1 ^ 2) * (z2 ^ 2 * t2 ^ 2) - (A ^ 2 - B ^ 2) ^ 2 -
        d * (z1 ^ 2 * t1 ^ 2) * (r2 ^ 2 + 4 * z2 ^ 2 * t2 ^ 2) -
        d * (z2 ^ 2 * t2 ^ 2) * (r1 ^ 2 + 4 * z1 ^ 2 * t1 ^ 2) = 0 := by
    let Z1 := z1 ^ 2; let Z2 := z2 ^ 2; let T1 := d * t1 ^ 2; let T2 := d * t2 ^ 2
    have hA2 : A ^ 2 = Z1 * Z2 := by dsimp only [A, Z1, Z2]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have hB2 : B ^ 2 = T1 * T2 := by dsimp only [B, T1, T2]; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    have hZT1 : d * (z1 ^ 2 * t1 ^ 2) = Z1 * T1 := by dsimp only [Z1, T1]; ac_rfl
    have hZT2 : d * (z2 ^ 2 * t2 ^ 2) = Z2 * T2 := by dsimp only [Z2, T2]; ac_rfl
    have h8c : 8 * d * (z1 ^ 2 * t1 ^ 2) * (z2 ^ 2 * t2 ^ 2) =
        d * (z1 ^ 2 * t1 ^ 2) * (4 * z2 ^ 2 * t2 ^ 2) + d * (z2 ^ 2 * t2 ^ 2) * (4 * z1 ^ 2 * t1 ^ 2) := by
      have h0 : 8 * d * (z1 ^ 2 * t1 ^ 2) * (z2 ^ 2 * t2 ^ 2) = 8 * (d * (z1 ^ 2 * t1 ^ 2) * (z2 ^ 2 * t2 ^ 2)) := by ac_rfl
      have h1 : d * (z1 ^ 2 * t1 ^ 2) * (4 * z2 ^ 2 * t2 ^ 2) = 4 * (d * (z1 ^ 2 * t1 ^ 2) * (z2 ^ 2 * t2 ^ 2)) := by ac_rfl
      have h2 : d * (z2 ^ 2 * t2 ^ 2) * (4 * z1 ^ 2 * t1 ^ 2) = 4 * (d * (z1 ^ 2 * t1 ^ 2) * (z2 ^ 2 * t2 ^ 2)) := by ac_rfl
      rw [h0, h1, h2]; omega
    rw [Int.mul_add (d * (z1 ^ 2 * t1 ^ 2)), Int.mul_add (d * (z2 ^ 2 * t2 ^ 2)), h8c]
    have hclean :
        (A ^ 2 + B ^ 2) * (r1 * r2) + (d * (z1 ^ 2 * t1 ^ 2) * (4 * z2 ^ 2 * t2 ^ 2) +
          d * (z2 ^ 2 * t2 ^ 2) * (4 * z1 ^ 2 * t1 ^ 2)) - (A ^ 2 - B ^ 2) ^ 2 -
        (d * (z1 ^ 2 * t1 ^ 2) * r2 ^ 2 + d * (z1 ^ 2 * t1 ^ 2) * (4 * z2 ^ 2 * t2 ^ 2)) -
        (d * (z2 ^ 2 * t2 ^ 2) * r1 ^ 2 + d * (z2 ^ 2 * t2 ^ 2) * (4 * z1 ^ 2 * t1 ^ 2)) =
        (A ^ 2 + B ^ 2) * (r1 * r2) - (A ^ 2 - B ^ 2) ^ 2 -
          d * (z1 ^ 2 * t1 ^ 2) * r2 ^ 2 - d * (z2 ^ 2 * t2 ^ 2) * r1 ^ 2 := by omega
    rw [hclean, hA2, hB2, hZT1, hZT2]
    have h4var : ∀ (a b c e : Int),
        (a * b + c * e) * ((a + c) * (b + e)) - (a * b - c * e) ^ 2 -
        a * c * (b + e) ^ 2 - b * e * (a + c) ^ 2 = 0 := by
      intro a b c e
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have hm1 : a * b * (a * b) = a * a * (b * b) := by ac_rfl
      have hm2 : a * b * (a * e) = a * a * (b * e) := by ac_rfl
      have hm3 : a * b * (c * b) = a * c * (b * b) := by ac_rfl
      have hm5 : c * e * (a * b) = a * b * (c * e) := by ac_rfl
      have hm6 : c * e * (a * e) = a * c * (e * e) := by ac_rfl
      have hm7 : c * e * (c * b) = c * c * (b * e) := by ac_rfl
      have hm8 : c * e * (c * e) = c * c * (e * e) := by ac_rfl
      have hm9 : a * c * (b * e) = a * b * (c * e) := by ac_rfl
      have hm10 : a * c * (e * b) = a * b * (c * e) := by ac_rfl
      have hm11 : b * e * (a * a) = a * a * (b * e) := by ac_rfl
      have hm12 : b * e * (a * c) = a * b * (c * e) := by ac_rfl
      have hm13 : b * e * (c * a) = a * b * (c * e) := by ac_rfl
      have hm14 : b * e * (c * c) = c * c * (b * e) := by ac_rfl
      rw [hm1, hm2, hm3, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14]; omega
    exact h4var Z1 Z2 T1 T2
  rw [hzero, Int.zero_emod]

/-- `Ristretto.add` preserves `PointBounded` and `ValidEdwardsPoint` (closure on the curve). -/
theorem ecmh_ristretto_add_valid (a b : Ecmh.Ristretto)
    (ha : ValidEdwardsPoint a.p) (hb : ValidEdwardsPoint b.p) :
    ValidEdwardsPoint (Ecmh.Ristretto.add a b).p := by
  rcases a with ⟨⟨ax, ay, az, at_⟩⟩
  rcases b with ⟨⟨bx, by_, bz, bt⟩⟩
  obtain ⟨hbnd, hrx, hry, hrz, hrt⟩ := point_add_coords ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩ ha.1 hb.1
  unfold ValidEdwardsPoint Ecmh.Ristretto.add
  dsimp only
  refine ⟨hbnd, ?_, ?_⟩
  · rw [nat_mod_eq_iff_int_mod_eq, int_mod_sub_eq_zero]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    have hc1 : ((feVal ay : Int) ^ 2 - ((feVal ax : Int) ^ 2 + (feVal az : Int) ^ 2 +
        (feVal Ed25519.d : Int) * (feVal at_ : Int) ^ 2)) % p25519 = 0 := by
      have := (nat_mod_eq_iff_int_mod_eq _ _).mp ha.2.1
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at this
      exact (int_mod_sub_eq_zero _ _).mp this
    have hc2 : ((feVal by_ : Int) ^ 2 - ((feVal bx : Int) ^ 2 + (feVal bz : Int) ^ 2 +
        (feVal Ed25519.d : Int) * (feVal bt : Int) ^ 2)) % p25519 = 0 := by
      have := (nat_mod_eq_iff_int_mod_eq _ _).mp hb.2.1
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at this
      exact (int_mod_sub_eq_zero _ _).mp this
    have hxy1 : ((feVal ax : Int) * feVal ay - (feVal az : Int) * feVal at_) % p25519 = 0 := by
      have := (nat_mod_eq_iff_int_mod_eq _ _).mp ha.2.2
      simp only [Int.natCast_mul] at this
      exact (int_mod_sub_eq_zero _ _).mp this
    have hxy2 : ((feVal bx : Int) * feVal by_ - (feVal bz : Int) * feVal bt) % p25519 = 0 := by
      have := (nat_mod_eq_iff_int_mod_eq _ _).mp hb.2.2
      simp only [Int.natCast_mul] at this
      exact (int_mod_sub_eq_zero _ _).mp this
    have hcomb : ∀ (y y' x x' z z' t t' c : Int),
        y % p25519 = y' % p25519 → x % p25519 = x' % p25519 →
        z % p25519 = z' % p25519 → t % p25519 = t' % p25519 →
        (y ^ 2 - (x ^ 2 + z ^ 2 + c * t ^ 2)) % p25519 =
        (y' ^ 2 - (x' ^ 2 + z' ^ 2 + c * t' ^ 2)) % p25519 := by
      intro y y' x x' z z' t t' c hy hx hz ht
      have hsq : ∀ (u v : Int), u % p25519 = v % p25519 → (u ^ 2) % p25519 = (v ^ 2) % p25519 := by
        intro u v huv; simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; rw [Int.mul_emod, huv, ← Int.mul_emod]
      rw [Int.sub_emod, Int.sub_emod (y' ^ 2), hsq _ _ hy,
          Int.add_emod (x ^ 2 + z ^ 2), Int.add_emod (x' ^ 2 + z' ^ 2),
          Int.add_emod (x ^ 2), Int.add_emod (x' ^ 2),
          hsq _ _ hx, hsq _ _ hz, Int.mul_emod c (t ^ 2), Int.mul_emod c (t' ^ 2), hsq _ _ ht]
    rw [hcomb _ _ _ _ _ _ _ _ _ hry hrx hrz hrt]
    exact edwards_add_curve_alg _ _ _ _ _ _ _ _ _ hc1 hc2 hxy1 hxy2
  · rw [nat_mod_eq_iff_int_mod_eq]
    simp only [Int.natCast_mul]
    rw [Int.mul_emod, hrx, hry, ← Int.mul_emod,
        Int.mul_emod (feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).z : Int), hrz, hrt, ← Int.mul_emod]
    exact congrArg (· % (p25519 : Int))
      ((fun e f g h : Int => by ac_rfl : ∀ e f g h : Int, e * f * (g * h) = f * g * (e * h)) _ _ _ _)

/-- `Ecmh.Ristretto.elligator2` produces a bounded extended point satisfying `x*y ≡ z*t (mod p)`. -/
theorem ecmh_ristretto_elligator2_xy (r0 : Ed25519.Fe) (hr0 : FeBounded r0) :
    let pt := Ecmh.Ristretto.elligator2 r0
    PointBounded pt ∧ (feVal pt.x * feVal pt.y) % p25519 = (feVal pt.z * feVal pt.t) % p25519 := by
  have hmul_bnd : ∀ a b : Ed25519.Fe, FeBounded a → FeBounded b → FeBounded (Ed25519.Fe.mul a b) :=
    fun a b ha hb => (fe_mul_spec a b ha hb).1
  have hsq_bnd : ∀ a : Ed25519.Fe, FeBounded a → FeBounded (Ed25519.Fe.sq a) :=
    fun a ha => (fe_sq_spec a ha).1
  have hadd_bnd : ∀ a b : Ed25519.Fe, FeBounded a → FeBounded b → FeBounded (Ed25519.Fe.add a b) :=
    fun a b ha hb => (fe_add_spec a b ha hb).1
  have hsub_bnd : ∀ a b : Ed25519.Fe, FeBounded a → FeBounded b → FeBounded (Ed25519.Fe.sub a b) :=
    fun a b ha hb => (fe_sub_spec a b ha hb).1
  have hneg_bnd : ∀ a : Ed25519.Fe, FeBounded a → FeBounded (Ed25519.Fe.neg a) :=
    fun a ha => (fe_neg_spec a ha).1
  have hfb : ∀ b : ByteArray, FeBounded (Ed25519.Fe.fromBytes b) := by
    intro b; unfold Ed25519.Fe.fromBytes
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [u64_and_mask26]; exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 26)) (by decide))
  have hcarry_any : ∀ (a : Ed25519.Fe) (ha : FeBounded a),
      ∀ (n : Nat), FeBounded (Ed25519.Fe.sqn a n) := by
    intro a ha n
    unfold Ed25519.Fe.sqn
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [range_forIn_yield]
    have hfold : ∀ (l : List Nat) (acc : Ed25519.Fe), FeBounded acc →
        FeBounded (l.foldl (fun r _ => Ed25519.Fe.sq r) acc) := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons _ _ ih => intro acc h; exact ih _ (hsq_bnd _ h)
    exact hfold _ a ha
  have hpow250 : ∀ a : Ed25519.Fe, FeBounded a → FeBounded (Ed25519.Fe.pow250 a) := by
    intro a ha
    unfold Ed25519.Fe.pow250
    have h2 := hsq_bnd a ha
    have h9 := hmul_bnd a _ ha (hcarry_any _ h2 2)
    have h11 := hmul_bnd _ _ h2 h9
    have h5 := hmul_bnd _ _ h9 (hsq_bnd _ h11)
    have h10 := hmul_bnd _ _ (hcarry_any _ h5 5) h5
    have h20 := hmul_bnd _ _ (hcarry_any _ h10 10) h10
    have h40 := hmul_bnd _ _ (hcarry_any _ h20 20) h20
    have h50 := hmul_bnd _ _ (hcarry_any _ h40 10) h10
    have h100 := hmul_bnd _ _ (hcarry_any _ h50 50) h50
    have h200 := hmul_bnd _ _ (hcarry_any _ h100 100) h100
    exact hmul_bnd _ _ (hcarry_any _ h200 50) h50
  have hpow22523 : ∀ a : Ed25519.Fe, FeBounded a → FeBounded (Ed25519.Fe.pow22523 a) := by
    intro a ha; unfold Ed25519.Fe.pow22523
    exact hmul_bnd _ _ (hcarry_any _ (hpow250 a ha) 2) ha
  have hsqrtm1 : FeBounded Ed25519.sqrtM1 := hfb _
  have h1md : FeBounded Ecmh.oneMinusDSq := hfb _
  have hdm1 : FeBounded Ecmh.dMinusOneSq := hfb _
  have hsqad : FeBounded Ecmh.sqrtAdMinusOne := hfb _
  have hite_fb : ∀ (c : Bool) {x y : Ed25519.Fe}, FeBounded x → FeBounded y →
      FeBounded (if c then x else y) := fun c _ _ hx hy => by cases c <;> assumption
  have hsr : ∀ u v : Ed25519.Fe, FeBounded u → FeBounded v → FeBounded (Ecmh.sqrtRatioI u v).r := by
    intro u v hu hv
    unfold Ecmh.sqrtRatioI
    dsimp only
    have hv3 := hmul_bnd _ _ (hsq_bnd v hv) hv
    have hv7 := hmul_bnd _ _ (hsq_bnd _ hv3) hv
    have hr0' := hmul_bnd _ _ (hmul_bnd u _ hu hv3) (hpow22523 _ (hmul_bnd u _ hu hv7))
    apply hite_fb
    · apply hneg_bnd; apply hite_fb
      · exact hmul_bnd _ _ hr0' hsqrtm1
      · exact hr0'
    · apply hite_fb
      · exact hmul_bnd _ _ hr0' hsqrtm1
      · exact hr0'
  unfold Ecmh.Ristretto.elligator2
  dsimp only
  have h1 := fe_zero_one_spec.2.2.1
  have hm1 := ecmh_minusOne_spec.1
  have hd := ed25519_d_bounded
  let r := Ed25519.Fe.mul Ed25519.sqrtM1 (Ed25519.Fe.sq r0)
  let ns := Ed25519.Fe.mul (Ed25519.Fe.add r Ed25519.Fe.one) Ecmh.oneMinusDSq
  let dd := Ed25519.Fe.mul (Ed25519.Fe.sub Ecmh.minusOne (Ed25519.Fe.mul Ed25519.d r)) (Ed25519.Fe.add r Ed25519.d)
  let sr := Ecmh.sqrtRatioI ns dd
  let sPrime0 := Ed25519.Fe.mul sr.r r0
  let sPrime := if !Ed25519.Fe.isNegative sPrime0 then Ed25519.Fe.neg sPrime0 else sPrime0
  let s := if sr.ok then sr.r else sPrime
  let c := if sr.ok then Ecmh.minusOne else r
  have hr : FeBounded r := hmul_bnd _ _ hsqrtm1 (hsq_bnd r0 hr0)
  have hns : FeBounded ns := hmul_bnd _ _ (hadd_bnd _ _ hr h1) h1md
  have hdd : FeBounded dd := hmul_bnd _ _ (hsub_bnd _ _ hm1 (hmul_bnd _ _ hd hr)) (hadd_bnd _ _ hr hd)
  have hsrr : FeBounded sr.r := hsr ns dd hns hdd
  have hsp0 : FeBounded sPrime0 := hmul_bnd _ _ hsrr hr0
  have hsp : FeBounded sPrime := hite_fb (!Ed25519.Fe.isNegative sPrime0) (hneg_bnd _ hsp0) hsp0
  have hs : FeBounded s := hite_fb sr.ok hsrr hsp
  have hc : FeBounded c := hite_fb sr.ok hm1 hr
  have hnt := hsub_bnd _ _ (hmul_bnd _ _ (hmul_bnd _ _ hc (hsub_bnd _ _ hr h1)) hdm1) hdd
  have hssq := hsq_bnd _ hs
  have hcx := hmul_bnd _ _ (hadd_bnd _ _ hs hs) hdd
  have hcz := hmul_bnd _ _ hnt hsqad
  have hcy := hsub_bnd _ _ h1 hssq
  have hct := hadd_bnd _ _ h1 hssq
  have hpx := fe_mul_spec _ _ hcx hct
  have hpy := fe_mul_spec _ _ hcy hcz
  have hpz := fe_mul_spec _ _ hcz hct
  have hpt := fe_mul_spec _ _ hcx hcy
  refine ⟨⟨hpx.1, hpy.1, hpz.1, hpt.1⟩, ?_⟩
  rw [Nat.mul_mod, hpx.2, hpy.2, ← Nat.mul_mod,
      Nat.mul_mod (feVal (Ed25519.Fe.mul _ _)), hpz.2, hpt.2, ← Nat.mul_mod]
  exact congrArg (· % p25519)
    ((fun a b c d : Nat => by ac_rfl : ∀ a b c d : Nat, a * d * (b * c) = c * d * (a * b)) _ _ _ _)

/-- Left identity law: `Ristretto.add Ristretto.identity a ≈ a` for ALL bounded `a`. -/
theorem ecmh_ristretto_add_identity_left (a : Ecmh.Ristretto) (ha : PointBounded a.p) :
    Ecmh.Ristretto.eq (Ecmh.Ristretto.add Ecmh.Ristretto.identity a) a = true := by
  rcases a with ⟨⟨ax, ay, az, at_⟩⟩
  obtain ⟨hbnd, hrx, hry, _, _⟩ := point_add_coords Ecmh.Ristretto.identity.p ⟨ax, ay, az, at_⟩ ecmh_ristretto_identity_valid.1 ha
  unfold Ecmh.Ristretto.eq Ecmh.Ristretto.add
  dsimp only
  have hm1 := fe_mul_spec (Ed25519.Point.add Ecmh.Ristretto.identity.p ⟨ax, ay, az, at_⟩).x ay hbnd.1 ha.2.1
  have hm2 := fe_mul_spec (Ed25519.Point.add Ecmh.Ristretto.identity.p ⟨ax, ay, az, at_⟩).y ax hbnd.2.1 ha.1
  have hc1 : Ed25519.Fe.eq (Ed25519.Fe.mul (Ed25519.Point.add Ecmh.Ristretto.identity.p ⟨ax, ay, az, at_⟩).x ay)
      (Ed25519.Fe.mul (Ed25519.Point.add Ecmh.Ristretto.identity.p ⟨ax, ay, az, at_⟩).y ax) = true := by
    rw [fe_eq_iff _ _ hm1.1 hm2.1, hm1.2, hm2.2, nat_mod_eq_iff_int_mod_eq]
    simp only [Int.natCast_mul]
    rw [Int.mul_emod, hrx, ← Int.mul_emod,
        Int.mul_emod (feVal (Ed25519.Point.add Ecmh.Ristretto.identity.p ⟨ax, ay, az, at_⟩).y : Int), hry, ← Int.mul_emod]
    apply congrArg (· % (p25519 : Int))
    simp only [Ecmh.Ristretto.identity, Ed25519.Point.identity, fe_zero_one_spec.2.1, fe_zero_one_spec.2.2.2,
               Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.mul_zero, Int.one_mul,
               Int.zero_add, Int.add_zero, Int.sub_zero]
    exact (fun x y z : Int => by ac_rfl : ∀ x y z : Int, 2 * x * (2 * z) * y = 2 * z * (2 * y) * x) _ _ _
  rw [hc1]; rfl

/-- Commutativity law: `Ristretto.add a b ≈ Ristretto.add b a` for ALL bounded `a, b`! -/
theorem ecmh_ristretto_add_comm (a b : Ecmh.Ristretto) (ha : PointBounded a.p) (hb : PointBounded b.p) :
    Ecmh.Ristretto.eq (Ecmh.Ristretto.add a b) (Ecmh.Ristretto.add b a) = true := by
  rcases a with ⟨⟨ax, ay, az, at_⟩⟩
  rcases b with ⟨⟨bx, by_, bz, bt⟩⟩
  obtain ⟨hab, hrx1, hry1, _, _⟩ := point_add_coords ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩ ha hb
  obtain ⟨hba, hrx2, hry2, _, _⟩ := point_add_coords ⟨bx, by_, bz, bt⟩ ⟨ax, ay, az, at_⟩ hb ha
  unfold Ecmh.Ristretto.eq Ecmh.Ristretto.add
  dsimp only
  have hm1 := fe_mul_spec (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).x
      (Ed25519.Point.add ⟨bx, by_, bz, bt⟩ ⟨ax, ay, az, at_⟩).y hab.1 hba.2.1
  have hm2 := fe_mul_spec (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).y
      (Ed25519.Point.add ⟨bx, by_, bz, bt⟩ ⟨ax, ay, az, at_⟩).x hab.2.1 hba.1
  have hx_eq : (feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).x : Int) % p25519 =
      (feVal (Ed25519.Point.add ⟨bx, by_, bz, bt⟩ ⟨ax, ay, az, at_⟩).x : Int) % p25519 := by
    rw [hrx1, hrx2]; apply congrArg (· % (p25519 : Int))
    have he : (feVal ax : Int) * feVal by_ + (feVal ay : Int) * feVal bx =
        (feVal bx : Int) * feVal ay + (feVal by_ : Int) * feVal ax := by
      rw [Int.mul_comm (feVal ax : Int), Int.mul_comm (feVal ay : Int), Int.add_comm]
    have hf : (feVal az : Int) * feVal bz - (feVal Ed25519.d : Int) * feVal at_ * feVal bt =
        (feVal bz : Int) * feVal az - (feVal Ed25519.d : Int) * feVal bt * feVal at_ := by
      rw [Int.mul_comm (feVal az : Int), Int.mul_assoc (feVal Ed25519.d : Int),
          Int.mul_comm (feVal at_ : Int), ← Int.mul_assoc (feVal Ed25519.d : Int)]
    rw [he, hf]
  have hy_eq : (feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).y : Int) % p25519 =
      (feVal (Ed25519.Point.add ⟨bx, by_, bz, bt⟩ ⟨ax, ay, az, at_⟩).y : Int) % p25519 := by
    rw [hry1, hry2]; apply congrArg (· % (p25519 : Int))
    have hh : (feVal ay : Int) * feVal by_ + (feVal ax : Int) * feVal bx =
        (feVal by_ : Int) * feVal ay + (feVal bx : Int) * feVal ax := by
      rw [Int.mul_comm (feVal ay : Int), Int.mul_comm (feVal ax : Int)]
    have hg : (feVal az : Int) * feVal bz + (feVal Ed25519.d : Int) * feVal at_ * feVal bt =
        (feVal bz : Int) * feVal az + (feVal Ed25519.d : Int) * feVal bt * feVal at_ := by
      rw [Int.mul_comm (feVal az : Int), Int.mul_assoc (feVal Ed25519.d : Int),
          Int.mul_comm (feVal at_ : Int), ← Int.mul_assoc (feVal Ed25519.d : Int)]
    rw [hh, hg]
  have hc1 : Ed25519.Fe.eq
      (Ed25519.Fe.mul (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).x
        (Ed25519.Point.add ⟨bx, by_, bz, bt⟩ ⟨ax, ay, az, at_⟩).y)
      (Ed25519.Fe.mul (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).y
        (Ed25519.Point.add ⟨bx, by_, bz, bt⟩ ⟨ax, ay, az, at_⟩).x) = true := by
    rw [fe_eq_iff _ _ hm1.1 hm2.1, hm1.2, hm2.2, nat_mod_eq_iff_int_mod_eq]
    simp only [Int.natCast_mul]
    rw [Int.mul_emod, hx_eq, ← hy_eq, Int.mul_comm, ← Int.mul_emod]
  rw [hc1]; rfl

/-- Right identity law: `Ristretto.add a Ristretto.identity ≈ a` for ALL bounded `a`. -/
theorem ecmh_ristretto_add_identity_right (a : Ecmh.Ristretto) (ha : PointBounded a.p) :
    Ecmh.Ristretto.eq (Ecmh.Ristretto.add a Ecmh.Ristretto.identity) a = true := by
  rcases a with ⟨⟨ax, ay, az, at_⟩⟩
  obtain ⟨hbnd, hrx, hry, _, _⟩ := point_add_coords ⟨ax, ay, az, at_⟩ Ecmh.Ristretto.identity.p ha ecmh_ristretto_identity_valid.1
  unfold Ecmh.Ristretto.eq Ecmh.Ristretto.add
  dsimp only
  have hm1 := fe_mul_spec (Ed25519.Point.add ⟨ax, ay, az, at_⟩ Ecmh.Ristretto.identity.p).x ay hbnd.1 ha.2.1
  have hm2 := fe_mul_spec (Ed25519.Point.add ⟨ax, ay, az, at_⟩ Ecmh.Ristretto.identity.p).y ax hbnd.2.1 ha.1
  have hc1 : Ed25519.Fe.eq (Ed25519.Fe.mul (Ed25519.Point.add ⟨ax, ay, az, at_⟩ Ecmh.Ristretto.identity.p).x ay)
      (Ed25519.Fe.mul (Ed25519.Point.add ⟨ax, ay, az, at_⟩ Ecmh.Ristretto.identity.p).y ax) = true := by
    rw [fe_eq_iff _ _ hm1.1 hm2.1, hm1.2, hm2.2, nat_mod_eq_iff_int_mod_eq]
    simp only [Int.natCast_mul]
    rw [Int.mul_emod, hrx, ← Int.mul_emod,
        Int.mul_emod (feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ Ecmh.Ristretto.identity.p).y : Int), hry, ← Int.mul_emod]
    apply congrArg (· % (p25519 : Int))
    simp only [Ecmh.Ristretto.identity, Ed25519.Point.identity, fe_zero_one_spec.2.1, fe_zero_one_spec.2.2.2,
               Int.natCast_zero, Int.natCast_one, Int.mul_zero, Int.mul_one,
               Int.add_zero, Int.sub_zero]
    exact (fun x y z : Int => by ac_rfl : ∀ x y z : Int, 2 * x * (2 * z) * y = 2 * z * (2 * y) * x) _ _ _
  rw [hc1]; rfl

/-- Self-cancellation law: `Ristretto.sub a a` is ALWAYS equivalent to `Ristretto.identity`! -/
theorem ecmh_ristretto_sub_self (a : Ecmh.Ristretto) (ha : PointBounded a.p) :
    Ecmh.Ristretto.isIdentity (Ecmh.Ristretto.sub a a) = true := by
  rcases a with ⟨⟨ax, ay, az, at_⟩⟩
  have hneg_bnd : PointBounded (Ed25519.Point.neg ⟨ax, ay, az, at_⟩) :=
    ⟨(fe_neg_spec ax ha.1).1, ha.2.1, ha.2.2.1, (fe_neg_spec at_ ha.2.2.2).1⟩
  obtain ⟨hbnd, hrx, _, _, _⟩ := point_add_coords ⟨ax, ay, az, at_⟩ (Ed25519.Point.neg ⟨ax, ay, az, at_⟩) ha hneg_bnd
  unfold Ecmh.Ristretto.isIdentity Ecmh.Ristretto.eq Ecmh.Ristretto.sub
  dsimp only
  have hm1 := fe_mul_spec (Ed25519.Point.add ⟨ax, ay, az, at_⟩ (Ed25519.Point.neg ⟨ax, ay, az, at_⟩)).x
      Ecmh.Ristretto.identity.p.y hbnd.1 fe_zero_one_spec.2.2.1
  have hm2 := fe_mul_spec (Ed25519.Point.add ⟨ax, ay, az, at_⟩ (Ed25519.Point.neg ⟨ax, ay, az, at_⟩)).y
      Ecmh.Ristretto.identity.p.x hbnd.2.1 fe_zero_one_spec.1
  have hrx0 : (feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ (Ed25519.Point.neg ⟨ax, ay, az, at_⟩)).x : Int) % p25519 = 0 := by
    rw [hrx]
    have he0 : (2 * ((feVal ax : Int) * feVal (Ed25519.Point.neg ⟨ax, ay, az, at_⟩).y +
        (feVal ay : Int) * feVal (Ed25519.Point.neg ⟨ax, ay, az, at_⟩).x)) % p25519 = 0 := by
      dsimp only [Ed25519.Point.neg]
      rw [Int.mul_emod 2, Int.add_emod, Int.mul_emod (feVal ay : Int),
          fe_neg_int_mod ax ha.1, ← Int.mul_emod (feVal ay : Int),
          ← Int.add_emod, Int.mul_neg, Int.mul_comm (feVal ay : Int) (feVal ax : Int),
          Int.add_right_neg, Int.zero_emod, Int.mul_zero, Int.zero_emod]
    rw [Int.mul_emod, he0, Int.zero_mul, Int.zero_emod]
  have hc1 : Ed25519.Fe.eq
      (Ed25519.Fe.mul (Ed25519.Point.add ⟨ax, ay, az, at_⟩ (Ed25519.Point.neg ⟨ax, ay, az, at_⟩)).x Ecmh.Ristretto.identity.p.y)
      (Ed25519.Fe.mul (Ed25519.Point.add ⟨ax, ay, az, at_⟩ (Ed25519.Point.neg ⟨ax, ay, az, at_⟩)).y Ecmh.Ristretto.identity.p.x) = true := by
    rw [fe_eq_iff _ _ hm1.1 hm2.1, hm1.2, hm2.2, nat_mod_eq_iff_int_mod_eq]
    simp only [Int.natCast_mul]
    simp only [Ecmh.Ristretto.identity, Ed25519.Point.identity, fe_zero_one_spec.2.1, fe_zero_one_spec.2.2.2,
               Int.natCast_zero, Int.natCast_one, Int.mul_one, Int.mul_zero, Int.zero_emod]
    exact hrx0
  rw [hc1]; rfl

/-- Pure 10-variable modular algebra core for `sub (add a b) b ≈ a`:
given curve equations and a modular inverse `zi` of `z1`, proves `X' * y1 ≡ Y' * x1 (mod p)`. -/
private theorem edwards_sub_add_cancel_alg (x1 y1 z1 t1 x2 y2 z2 t2 d zi : Int)
    (hc1 : (y1 ^ 2 - x1 ^ 2) % p25519 = (z1 ^ 2 + d * t1 ^ 2) % p25519)
    (hc2 : (y2 ^ 2 - x2 ^ 2) % p25519 = (z2 ^ 2 + d * t2 ^ 2) % p25519)
    (hxy1 : (z1 * t1) % p25519 = (x1 * y1) % p25519)
    (hxy2 : (x2 * y2) % p25519 = (z2 * t2) % p25519)
    (hzi : (z1 * zi) % p25519 = 1 % p25519) :
    let X0 : Int := 2 * (x1 * y2 + y1 * x2) * (2 * (z1 * z2 - d * t1 * t2))
    let Y0 : Int := 2 * (z1 * z2 + d * t1 * t2) * (2 * (y1 * y2 + x1 * x2))
    let Z0 : Int := 2 * (z1 * z2 - d * t1 * t2) * (2 * (z1 * z2 + d * t1 * t2))
    let T0 : Int := 2 * (x1 * y2 + y1 * x2) * (2 * (y1 * y2 + x1 * x2))
    let e' : Int := 2 * (X0 * y2 - Y0 * x2)
    let h' : Int := 2 * (Y0 * y2 - X0 * x2)
    let f' : Int := 2 * (Z0 * z2 + d * T0 * t2)
    let g' : Int := 2 * (Z0 * z2 - d * T0 * t2)
    ((e' * f') * y1) % p25519 = ((g' * h') * x1) % p25519 := by
  intro X0 Y0 Z0 T0 e' h' f' g'
  have hmod_mul_l : ∀ (a a' b : Int), a % p25519 = a' % p25519 → (a * b) % p25519 = (a' * b) % p25519 := by
    intro a a' b h; rw [Int.mul_emod, h, ← Int.mul_emod]
  have hmod_mul_r : ∀ (a b b' : Int), b % p25519 = b' % p25519 → (a * b) % p25519 = (a * b') % p25519 := by
    intro a b b' h; rw [Int.mul_emod, h, ← Int.mul_emod]
  have hmod_add : ∀ (a a' b b' : Int), a % p25519 = a' % p25519 → b % p25519 = b' % p25519 →
      (a + b) % p25519 = (a' + b') % p25519 := by
    intro a a' b b' ha hb; rw [Int.add_emod, ha, hb, ← Int.add_emod]
  have hmod_sub : ∀ (a a' b b' : Int), a % p25519 = a' % p25519 → b % p25519 = b' % p25519 →
      (a - b) % p25519 = (a' - b') % p25519 := by
    intro a a' b b' ha hb; rw [Int.sub_emod, ha, hb, ← Int.sub_emod]
  have hez : (e' * z1) % p25519 = (x1 * g') % p25519 := by
    have hlhs : e' * z1 = 8 * (x1 * (y2 ^ 2 - x2 ^ 2) * (z1 ^ 2 * z2) -
        d * (z1 * t1) * t2 * (x1 * (y2 ^ 2 + x2 ^ 2) + 2 * y1 * (x2 * y2))) := by
      dsimp only [e', X0, Y0]
      have h8 : ∀ (A B C D : Int),
          2 * (2 * A * (2 * B) * y2 - 2 * C * (2 * D) * x2) * z1 =
          8 * ((A * y2 * B - D * x2 * C) * z1) := by
        intro A B C D
        have h1 : 2 * A * (2 * B) * y2 = 4 * (A * y2 * B) := by rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
        have h2 : 2 * C * (2 * D) * x2 = 4 * (D * x2 * C) := by rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
        rw [h1, h2, ← Int.mul_sub 4, ← Int.mul_assoc 2 4, show (2 : Int) * 4 = 8 from rfl, Int.mul_assoc 8]
      rw [h8]; apply congrArg (8 * ·)
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have m1 : x1 * y2 * y2 * (z1 * z2) * z1 = x1 * (y2 * y2) * (z1 * z1 * z2) := by ac_rfl
      have m2 : y1 * x2 * y2 * (z1 * z2) * z1 = y1 * y2 * x2 * (z1 * z2) * z1 := by ac_rfl
      have m3 : x1 * x2 * x2 * (z1 * z2) * z1 = x1 * (x2 * x2) * (z1 * z1 * z2) := by ac_rfl
      have m4 : x1 * y2 * y2 * (d * t1 * t2) * z1 = d * (z1 * t1) * t2 * (x1 * (y2 * y2)) := by ac_rfl
      have m5 : x1 * x2 * x2 * (d * t1 * t2) * z1 = d * (z1 * t1) * t2 * (x1 * (x2 * x2)) := by ac_rfl
      have m6 : y1 * x2 * y2 * (d * t1 * t2) * z1 = d * (z1 * t1) * t2 * (y1 * (x2 * y2)) := by ac_rfl
      have m7 : y1 * y2 * x2 * (d * t1 * t2) * z1 = d * (z1 * t1) * t2 * (y1 * (x2 * y2)) := by ac_rfl
      have m8 : d * (z1 * t1) * t2 * (2 * y1 * (x2 * y2)) = 2 * (d * (z1 * t1) * t2 * (y1 * (x2 * y2))) := by ac_rfl
      rw [m1, m2, m3, m4, m5, m6, m7, m8]; omega
    have hrhs : x1 * g' = 8 * (x1 * ((z1 * z2) ^ 2 * z2 - d ^ 2 * t1 ^ 2 * t2 ^ 2 * z2 -
        d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2) - d * (x1 ^ 2 + y1 ^ 2) * (x2 * y2) * t2)) := by
      dsimp only [g', Z0, T0]
      have h8 : ∀ (A B C D : Int),
          x1 * (2 * (2 * A * (2 * B) * z2 - d * (2 * C * (2 * D)) * t2)) =
          8 * (x1 * (A * B * z2 - d * (C * D) * t2)) := by
        intro A B C D
        have h1 : 2 * A * (2 * B) * z2 = 4 * (A * B * z2) := by rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
        have h2 : d * (2 * C * (2 * D)) * t2 = 4 * (d * (C * D) * t2) := by rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
        rw [h1, h2, ← Int.mul_sub 4, ← Int.mul_assoc 2 4, show (2 : Int) * 4 = 8 from rfl]; ac_rfl
      rw [h8]; apply congrArg (8 * ·); apply congrArg (x1 * ·)
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.sub_mul]
      have h1 : z1 * z2 * (d * t1 * t2) * z2 = d * t1 * t2 * (z1 * z2) * z2 := by ac_rfl
      have h2 : d * t1 * t2 * (d * t1 * t2) * z2 = d * d * (t1 * t1) * (t2 * t2) * z2 := by ac_rfl
      have m1 : d * (x1 * y2 * (y1 * y2)) * t2 = d * (x1 * y1) * t2 * (y2 * y2) := by ac_rfl
      have m2 : d * (x1 * y2 * (x1 * x2)) * t2 = d * (x1 * x1) * (x2 * y2) * t2 := by ac_rfl
      have m3 : d * (y1 * x2 * (y1 * y2)) * t2 = d * (y1 * y1) * (x2 * y2) * t2 := by ac_rfl
      have m4 : d * (y1 * x2 * (x1 * x2)) * t2 = d * (x1 * y1) * t2 * (x2 * x2) := by ac_rfl
      rw [h1, h2, m1, m2, m3, m4]; omega
    rw [hlhs, hrhs, int_mod_sub_eq_zero]
    have hdiff_mod :
        (8 * (x1 * (y2 ^ 2 - x2 ^ 2) * (z1 ^ 2 * z2) -
            d * (z1 * t1) * t2 * (x1 * (y2 ^ 2 + x2 ^ 2) + 2 * y1 * (x2 * y2))) -
         8 * (x1 * ((z1 * z2) ^ 2 * z2 - d ^ 2 * t1 ^ 2 * t2 ^ 2 * z2 -
            d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2) - d * (x1 ^ 2 + y1 ^ 2) * (x2 * y2) * t2))) % p25519 =
        (8 * (x1 * (z2 ^ 2 + d * t2 ^ 2) * (z1 ^ 2 * z2) -
            d * (x1 * y1) * t2 * (x1 * (y2 ^ 2 + x2 ^ 2) + 2 * y1 * (z2 * t2))) -
         8 * (x1 * ((z1 * z2) ^ 2 * z2 - d ^ 2 * t1 ^ 2 * t2 ^ 2 * z2 -
            d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2) - d * (x1 ^ 2 + y1 ^ 2) * (z2 * t2) * t2))) % p25519 := by
      apply hmod_sub
      · apply hmod_mul_r; apply hmod_sub
        · exact hmod_mul_l _ _ _ (hmod_mul_r _ _ _ hc2)
        · have h1 := hmod_mul_l _ _ t2 (hmod_mul_r d _ _ hxy1)
          have h2 := hmod_add (x1 * (y2 ^ 2 + x2 ^ 2)) (x1 * (y2 ^ 2 + x2 ^ 2)) _ _ rfl (hmod_mul_r (2 * y1) _ _ hxy2)
          rw [Int.mul_emod, h1, h2, ← Int.mul_emod]
      · apply hmod_mul_r; apply hmod_mul_r
        exact hmod_sub _ _ _ _ rfl (hmod_mul_l _ _ t2 (hmod_mul_r _ _ _ hxy2))
    rw [hdiff_mod]
    have hfactor :
        8 * (x1 * (z2 ^ 2 + d * t2 ^ 2) * (z1 ^ 2 * z2) -
            d * (x1 * y1) * t2 * (x1 * (y2 ^ 2 + x2 ^ 2) + 2 * y1 * (z2 * t2))) -
        8 * (x1 * ((z1 * z2) ^ 2 * z2 - d ^ 2 * t1 ^ 2 * t2 ^ 2 * z2 -
            d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2) - d * (x1 ^ 2 + y1 ^ 2) * (z2 * t2) * t2)) =
        (8 * x1 * d * z2 * t2 ^ 2) * ((z1 ^ 2 + d * t1 ^ 2) - (y1 ^ 2 - x1 ^ 2)) := by
      rw [← Int.mul_sub 8]
      have h1 : x1 * (z2 ^ 2 + d * t2 ^ 2) * (z1 ^ 2 * z2) =
          x1 * ((z1 * z2) ^ 2 * z2) + x1 * d * z2 * t2 ^ 2 * z1 ^ 2 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
        have a1 : x1 * (z2 * z2) * (z1 * z1 * z2) = x1 * (z1 * z2 * (z1 * z2) * z2) := by ac_rfl
        have a2 : x1 * (d * (t2 * t2)) * (z1 * z1 * z2) = x1 * d * z2 * (t2 * t2) * (z1 * z1) := by ac_rfl
        rw [a1, a2]
      have h2 : d * (x1 * y1) * t2 * (x1 * (y2 ^ 2 + x2 ^ 2) + 2 * y1 * (z2 * t2)) =
          x1 * (d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2)) + 2 * (x1 * d * z2 * t2 ^ 2 * y1 ^ 2) := by
        rw [Int.mul_add]
        have a1 : d * (x1 * y1) * t2 * (x1 * (y2 ^ 2 + x2 ^ 2)) = x1 * (d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2)) := by ac_rfl
        have a2 : d * (x1 * y1) * t2 * (2 * y1 * (z2 * t2)) = 2 * (x1 * d * z2 * t2 ^ 2 * y1 ^ 2) := by
          simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
        rw [a1, a2]
      have h3 : x1 * (d ^ 2 * t1 ^ 2 * t2 ^ 2 * z2) = x1 * d * z2 * t2 ^ 2 * (d * t1 ^ 2) := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      have h4 : x1 * (d * (x1 ^ 2 + y1 ^ 2) * (z2 * t2) * t2) = x1 * d * z2 * t2 ^ 2 * (x1 ^ 2 + y1 ^ 2) := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      rw [h1, h2, Int.mul_sub x1, Int.mul_sub x1, Int.mul_sub x1, h3, h4]
      simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
    rw [hfactor, Int.mul_emod, (int_mod_sub_eq_zero _ _).mp hc1.symm, Int.mul_zero, Int.zero_emod]
  have hhz : (h' * z1) % p25519 = (y1 * f') % p25519 := by
    have hlhs : h' * z1 = 8 * (y1 * (y2 ^ 2 - x2 ^ 2) * (z1 ^ 2 * z2) +
        d * (z1 * t1) * t2 * (y1 * (y2 ^ 2 + x2 ^ 2) + 2 * x1 * (x2 * y2))) := by
      dsimp only [h', X0, Y0]
      have h8 : ∀ (A B C D : Int),
          2 * (2 * C * (2 * D) * y2 - 2 * A * (2 * B) * x2) * z1 =
          8 * ((D * y2 * C - A * x2 * B) * z1) := by
        intro A B C D
        have h1 : 2 * C * (2 * D) * y2 = 4 * (D * y2 * C) := by rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
        have h2 : 2 * A * (2 * B) * x2 = 4 * (A * x2 * B) := by rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
        rw [h1, h2, ← Int.mul_sub 4, ← Int.mul_assoc 2 4, show (2 : Int) * 4 = 8 from rfl, Int.mul_assoc 8]
      rw [h8]; apply congrArg (8 * ·)
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have m1 : y1 * y2 * y2 * (z1 * z2) * z1 = y1 * (y2 * y2) * (z1 * z1 * z2) := by ac_rfl
      have m2 : x1 * x2 * y2 * (z1 * z2) * z1 = x1 * y2 * x2 * (z1 * z2) * z1 := by ac_rfl
      have m3 : y1 * x2 * x2 * (z1 * z2) * z1 = y1 * (x2 * x2) * (z1 * z1 * z2) := by ac_rfl
      have m4 : y1 * y2 * y2 * (d * t1 * t2) * z1 = d * (z1 * t1) * t2 * (y1 * (y2 * y2)) := by ac_rfl
      have m5 : y1 * x2 * x2 * (d * t1 * t2) * z1 = d * (z1 * t1) * t2 * (y1 * (x2 * x2)) := by ac_rfl
      have m6 : x1 * x2 * y2 * (d * t1 * t2) * z1 = d * (z1 * t1) * t2 * (x1 * (x2 * y2)) := by ac_rfl
      have m7 : x1 * y2 * x2 * (d * t1 * t2) * z1 = d * (z1 * t1) * t2 * (x1 * (x2 * y2)) := by ac_rfl
      have m8 : d * (z1 * t1) * t2 * (2 * x1 * (x2 * y2)) = 2 * (d * (z1 * t1) * t2 * (x1 * (x2 * y2))) := by ac_rfl
      rw [m1, m2, m3, m4, m5, m6, m7, m8]; omega
    have hrhs : y1 * f' = 8 * (y1 * ((z1 * z2) ^ 2 * z2 - d ^ 2 * t1 ^ 2 * t2 ^ 2 * z2 +
        d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2) + d * (x1 ^ 2 + y1 ^ 2) * (x2 * y2) * t2)) := by
      dsimp only [f', Z0, T0]
      have h8 : ∀ (A B C D : Int),
          y1 * (2 * (2 * A * (2 * B) * z2 + d * (2 * C * (2 * D)) * t2)) =
          8 * (y1 * (A * B * z2 + d * (C * D) * t2)) := by
        intro A B C D
        have h1 : 2 * A * (2 * B) * z2 = 4 * (A * B * z2) := by rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
        have h2 : d * (2 * C * (2 * D)) * t2 = 4 * (d * (C * D) * t2) := by rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
        rw [h1, h2, ← Int.mul_add 4, ← Int.mul_assoc 2 4, show (2 : Int) * 4 = 8 from rfl]; ac_rfl
      rw [h8]; apply congrArg (8 * ·); apply congrArg (y1 * ·)
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.sub_mul]
      have h1 : z1 * z2 * (d * t1 * t2) * z2 = d * t1 * t2 * (z1 * z2) * z2 := by ac_rfl
      have h2 : d * t1 * t2 * (d * t1 * t2) * z2 = d * d * (t1 * t1) * (t2 * t2) * z2 := by ac_rfl
      have m1 : d * (x1 * y2 * (y1 * y2)) * t2 = d * (x1 * y1) * t2 * (y2 * y2) := by ac_rfl
      have m2 : d * (x1 * y2 * (x1 * x2)) * t2 = d * (x1 * x1) * (x2 * y2) * t2 := by ac_rfl
      have m3 : d * (y1 * x2 * (y1 * y2)) * t2 = d * (y1 * y1) * (x2 * y2) * t2 := by ac_rfl
      have m4 : d * (y1 * x2 * (x1 * x2)) * t2 = d * (x1 * y1) * t2 * (x2 * x2) := by ac_rfl
      rw [h1, h2, m1, m2, m3, m4]; omega
    rw [hlhs, hrhs, int_mod_sub_eq_zero]
    have hdiff_mod :
        (8 * (y1 * (y2 ^ 2 - x2 ^ 2) * (z1 ^ 2 * z2) +
            d * (z1 * t1) * t2 * (y1 * (y2 ^ 2 + x2 ^ 2) + 2 * x1 * (x2 * y2))) -
         8 * (y1 * ((z1 * z2) ^ 2 * z2 - d ^ 2 * t1 ^ 2 * t2 ^ 2 * z2 +
            d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2) + d * (x1 ^ 2 + y1 ^ 2) * (x2 * y2) * t2))) % p25519 =
        (8 * (y1 * (z2 ^ 2 + d * t2 ^ 2) * (z1 ^ 2 * z2) +
            d * (x1 * y1) * t2 * (y1 * (y2 ^ 2 + x2 ^ 2) + 2 * x1 * (z2 * t2))) -
         8 * (y1 * ((z1 * z2) ^ 2 * z2 - d ^ 2 * t1 ^ 2 * t2 ^ 2 * z2 +
            d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2) + d * (x1 ^ 2 + y1 ^ 2) * (z2 * t2) * t2))) % p25519 := by
      apply hmod_sub
      · apply hmod_mul_r; apply hmod_add
        · exact hmod_mul_l _ _ _ (hmod_mul_r _ _ _ hc2)
        · have h1 := hmod_mul_l _ _ t2 (hmod_mul_r d _ _ hxy1)
          have h2 := hmod_add (y1 * (y2 ^ 2 + x2 ^ 2)) (y1 * (y2 ^ 2 + x2 ^ 2)) _ _ rfl (hmod_mul_r (2 * x1) _ _ hxy2)
          rw [Int.mul_emod, h1, h2, ← Int.mul_emod]
      · apply hmod_mul_r; apply hmod_mul_r
        exact hmod_add _ _ _ _ rfl (hmod_mul_l _ _ t2 (hmod_mul_r _ _ _ hxy2))
    rw [hdiff_mod]
    have hfactor :
        8 * (y1 * (z2 ^ 2 + d * t2 ^ 2) * (z1 ^ 2 * z2) +
            d * (x1 * y1) * t2 * (y1 * (y2 ^ 2 + x2 ^ 2) + 2 * x1 * (z2 * t2))) -
        8 * (y1 * ((z1 * z2) ^ 2 * z2 - d ^ 2 * t1 ^ 2 * t2 ^ 2 * z2 +
            d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2) + d * (x1 ^ 2 + y1 ^ 2) * (z2 * t2) * t2)) =
        (8 * y1 * d * z2 * t2 ^ 2) * ((z1 ^ 2 + d * t1 ^ 2) - (y1 ^ 2 - x1 ^ 2)) := by
      rw [← Int.mul_sub 8]
      have h1 : y1 * (z2 ^ 2 + d * t2 ^ 2) * (z1 ^ 2 * z2) =
          y1 * ((z1 * z2) ^ 2 * z2) + y1 * d * z2 * t2 ^ 2 * z1 ^ 2 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
        have a1 : y1 * (z2 * z2) * (z1 * z1 * z2) = y1 * (z1 * z2 * (z1 * z2) * z2) := by ac_rfl
        have a2 : y1 * (d * (t2 * t2)) * (z1 * z1 * z2) = y1 * d * z2 * (t2 * t2) * (z1 * z1) := by ac_rfl
        rw [a1, a2]
      have h2 : d * (x1 * y1) * t2 * (y1 * (y2 ^ 2 + x2 ^ 2) + 2 * x1 * (z2 * t2)) =
          y1 * (d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2)) + 2 * (y1 * d * z2 * t2 ^ 2 * x1 ^ 2) := by
        rw [Int.mul_add]
        have a1 : d * (x1 * y1) * t2 * (y1 * (y2 ^ 2 + x2 ^ 2)) = y1 * (d * (x1 * y1) * t2 * (y2 ^ 2 + x2 ^ 2)) := by ac_rfl
        have a2 : d * (x1 * y1) * t2 * (2 * x1 * (z2 * t2)) = 2 * (y1 * d * z2 * t2 ^ 2 * x1 ^ 2) := by
          simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
        rw [a1, a2]
      have h3 : y1 * (d ^ 2 * t1 ^ 2 * t2 ^ 2 * z2) = y1 * d * z2 * t2 ^ 2 * (d * t1 ^ 2) := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      have h4 : y1 * (d * (x1 ^ 2 + y1 ^ 2) * (z2 * t2) * t2) = y1 * d * z2 * t2 ^ 2 * (x1 ^ 2 + y1 ^ 2) := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      rw [h1, h2, Int.mul_add y1, Int.mul_add y1, Int.mul_sub y1, h3, h4]
      simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
    rw [hfactor, Int.mul_emod, (int_mod_sub_eq_zero _ _).mp hc1.symm, Int.mul_zero, Int.zero_emod]
  have hz_prod : ((e' * f') * y1 * z1) % p25519 = ((g' * h') * x1 * z1) % p25519 := by
    have h1 : (e' * f') * y1 * z1 = (e' * z1) * (f' * y1) := by ac_rfl
    have h2 : (g' * h') * x1 * z1 = (h' * z1) * (g' * x1) := by ac_rfl
    rw [h1, h2, Int.mul_emod (e' * z1), hez, ← Int.mul_emod (x1 * g'),
        Int.mul_emod (h' * z1), hhz, ← Int.mul_emod (y1 * f')]
    exact congrArg (· % (p25519 : Int)) (by ac_rfl)
  have hmul_zi : ((e' * f') * y1 * z1 * zi) % p25519 = ((g' * h') * x1 * z1 * zi) % p25519 :=
    hmod_mul_l _ _ zi hz_prod
  rw [Int.mul_assoc ((e' * f') * y1), Int.mul_assoc ((g' * h') * x1),
      Int.mul_emod ((e' * f') * y1), hzi, ← Int.mul_emod ((e' * f') * y1), Int.mul_one,
      Int.mul_emod ((g' * h') * x1), hzi, ← Int.mul_emod ((g' * h') * x1), Int.mul_one] at hmul_zi
  exact hmul_zi

/-- Add/Sub cancellation law (`sub (add a b) b ≈ a`) for ALL valid curve points `a, b`
(where `a` is a finite projective point, i.e., `a.p.z` is a unit modulo `p = 2^255 - 19`)! -/
theorem ecmh_ristretto_sub_add_cancel (a b : Ecmh.Ristretto)
    (ha : ValidEdwardsPoint a.p) (hb : ValidEdwardsPoint b.p)
    (hzu : ∃ zi : Nat, (feVal a.p.z * zi) % p25519 = 1) :
    Ecmh.Ristretto.eq (Ecmh.Ristretto.sub (Ecmh.Ristretto.add a b) b) a = true := by
  rcases a with ⟨⟨ax, ay, az, at_⟩⟩
  rcases b with ⟨⟨bx, by_, bz, bt⟩⟩
  obtain ⟨zi, hzi⟩ := hzu
  have hnb_valid := ecmh_ristretto_neg_valid ⟨⟨bx, by_, bz, bt⟩⟩ hb
  obtain ⟨hab_bnd, hX, hY, hZ, hT⟩ := point_add_coords ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩ ha.1 hb.1
  obtain ⟨hres_bnd, hX', hY', _, _⟩ := point_add_coords (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩)
      (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩) hab_bnd hnb_valid.1
  unfold Ecmh.Ristretto.eq Ecmh.Ristretto.sub Ecmh.Ristretto.add
  dsimp only
  have hm1 := fe_mul_spec (Ed25519.Point.add (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩)
      (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩)).x ay hres_bnd.1 ha.1.2.1
  have hm2 := fe_mul_spec (Ed25519.Point.add (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩)
      (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩)).y ax hres_bnd.2.1 ha.1.1
  let x1 : Int := feVal ax; let y1 : Int := feVal ay; let z1 : Int := feVal az; let t1 : Int := feVal at_
  let x2 : Int := feVal bx; let y2 : Int := feVal by_; let z2 : Int := feVal bz; let t2 : Int := feVal bt
  let d : Int := feVal Ed25519.d
  let X0 : Int := 2 * (x1 * y2 + y1 * x2) * (2 * (z1 * z2 - d * t1 * t2))
  let Y0 : Int := 2 * (z1 * z2 + d * t1 * t2) * (2 * (y1 * y2 + x1 * x2))
  let Z0 : Int := 2 * (z1 * z2 - d * t1 * t2) * (2 * (z1 * z2 + d * t1 * t2))
  let T0 : Int := 2 * (x1 * y2 + y1 * x2) * (2 * (y1 * y2 + x1 * x2))
  let e' : Int := 2 * (X0 * y2 - Y0 * x2)
  let h' : Int := 2 * (Y0 * y2 - X0 * x2)
  let f' : Int := 2 * (Z0 * z2 + d * T0 * t2)
  let g' : Int := 2 * (Z0 * z2 - d * T0 * t2)
  have hnbx : (feVal (Ed25519.Fe.neg bx) : Int) % p25519 = (-x2) % p25519 := fe_neg_int_mod bx hb.1.1
  have hnbt : (feVal (Ed25519.Fe.neg bt) : Int) % p25519 = (-t2) % p25519 := fe_neg_int_mod bt hb.1.2.2.2
  have hX'_eq : (feVal (Ed25519.Point.add (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩)
      (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩)).x : Int) % p25519 = (e' * f') % p25519 := by
    rw [hX']
    have he_m : (2 * ((feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).x : Int) *
        feVal (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩).y +
        (feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).y : Int) *
        feVal (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩).x)) % p25519 = e' % p25519 := by
      dsimp only [Ed25519.Point.neg, e']
      rw [Int.mul_emod 2, Int.add_emod, Int.mul_emod _ y2, hX, ← Int.mul_emod X0 y2,
          Int.mul_emod _ (feVal (Ed25519.Fe.neg bx) : Int), hY, hnbx, ← Int.mul_emod Y0 (-x2),
          ← Int.add_emod, Int.mul_neg, ← Int.sub_eq_add_neg, ← Int.mul_emod 2]
    have hf_m : (2 * ((feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).z : Int) *
        feVal (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩).z -
        d * feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).t *
        feVal (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩).t)) % p25519 = f' % p25519 := by
      dsimp only [Ed25519.Point.neg, f']
      rw [Int.mul_emod 2, Int.sub_emod, Int.mul_emod _ z2, hZ, ← Int.mul_emod Z0 z2,
          Int.mul_emod (d * _), Int.mul_emod d, hT, ← Int.mul_emod d T0, hnbt, ← Int.mul_emod (d * T0) (-t2),
          ← Int.sub_emod, Int.mul_neg, Int.sub_neg, ← Int.mul_emod 2]
    rw [Int.mul_emod, he_m, hf_m, ← Int.mul_emod]
  have hY'_eq : (feVal (Ed25519.Point.add (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩)
      (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩)).y : Int) % p25519 = (g' * h') % p25519 := by
    rw [hY']
    have hg_m : (2 * ((feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).z : Int) *
        feVal (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩).z +
        d * feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).t *
        feVal (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩).t)) % p25519 = g' % p25519 := by
      dsimp only [Ed25519.Point.neg, g']
      rw [Int.mul_emod 2, Int.add_emod, Int.mul_emod _ z2, hZ, ← Int.mul_emod Z0 z2,
          Int.mul_emod (d * _), Int.mul_emod d, hT, ← Int.mul_emod d T0, hnbt, ← Int.mul_emod (d * T0) (-t2),
          ← Int.add_emod, Int.mul_neg, ← Int.sub_eq_add_neg, ← Int.mul_emod 2]
    have hh_m : (2 * ((feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).y : Int) *
        feVal (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩).y +
        (feVal (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩).x : Int) *
        feVal (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩).x)) % p25519 = h' % p25519 := by
      dsimp only [Ed25519.Point.neg, h']
      rw [Int.mul_emod 2, Int.add_emod, Int.mul_emod _ y2, hY, ← Int.mul_emod Y0 y2,
          Int.mul_emod _ (feVal (Ed25519.Fe.neg bx) : Int), hX, hnbx, ← Int.mul_emod X0 (-x2),
          ← Int.add_emod, Int.mul_neg, ← Int.sub_eq_add_neg, ← Int.mul_emod 2]
    rw [Int.mul_emod, hg_m, hh_m, ← Int.mul_emod]
  have hcurve_sub : ∀ (x y z t c : Int), (y ^ 2 - (x ^ 2 + z ^ 2 + c * t ^ 2)) % p25519 = 0 →
      (y ^ 2 - x ^ 2) % p25519 = (z ^ 2 + c * t ^ 2) % p25519 := by
    intro x y z t c h
    rw [int_mod_sub_eq_zero]
    have : (y ^ 2 - x ^ 2) - (z ^ 2 + c * t ^ 2) = y ^ 2 - (x ^ 2 + z ^ 2 + c * t ^ 2) := by omega
    rw [this]; exact h
  have hc1 : (y1 ^ 2 - x1 ^ 2) % p25519 = (z1 ^ 2 + d * t1 ^ 2) % p25519 := by
    have h := (nat_mod_eq_iff_int_mod_eq _ _).mp ha.2.1
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at h
    exact hcurve_sub _ _ _ _ _ ((int_mod_sub_eq_zero _ _).mp h)
  have hc2 : (y2 ^ 2 - x2 ^ 2) % p25519 = (z2 ^ 2 + d * t2 ^ 2) % p25519 := by
    have h := (nat_mod_eq_iff_int_mod_eq _ _).mp hb.2.1
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at h
    exact hcurve_sub _ _ _ _ _ ((int_mod_sub_eq_zero _ _).mp h)
  have hxy1 : (z1 * t1) % p25519 = (x1 * y1) % p25519 := by
    have h := (nat_mod_eq_iff_int_mod_eq _ _).mp ha.2.2
    simp only [Int.natCast_mul] at h; exact h.symm
  have hxy2 : (x2 * y2) % p25519 = (z2 * t2) % p25519 := by
    have h := (nat_mod_eq_iff_int_mod_eq _ _).mp hb.2.2
    simp only [Int.natCast_mul] at h; exact h
  have hzi_int : (z1 * (zi : Int)) % p25519 = 1 % p25519 := by
    have h1lt : 1 < p25519 := by
      have hge : 32 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 255)
      rw [two_pow_255_eq] at hge; omega
    have hzi' : (feVal az * zi) % p25519 = 1 % p25519 := by rw [hzi, Nat.mod_eq_of_lt h1lt]
    have h := (nat_mod_eq_iff_int_mod_eq _ _).mp hzi'
    rw [Int.natCast_mul] at h; exact h
  have hcancel_z : ((e' * f') * y1) % p25519 = ((g' * h') * x1) % p25519 :=
    edwards_sub_add_cancel_alg x1 y1 z1 t1 x2 y2 z2 t2 d (zi : Int) hc1 hc2 hxy1 hxy2 hzi_int
  have hc1_eq : Ed25519.Fe.eq
      (Ed25519.Fe.mul (Ed25519.Point.add (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩)
        (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩)).x ay)
      (Ed25519.Fe.mul (Ed25519.Point.add (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩)
        (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩)).y ax) = true := by
    rw [fe_eq_iff _ _ hm1.1 hm2.1, hm1.2, hm2.2, nat_mod_eq_iff_int_mod_eq]
    simp only [Int.natCast_mul]
    rw [Int.mul_emod, hX'_eq, ← Int.mul_emod,
        Int.mul_emod (feVal (Ed25519.Point.add (Ed25519.Point.add ⟨ax, ay, az, at_⟩ ⟨bx, by_, bz, bt⟩)
          (Ed25519.Point.neg ⟨bx, by_, bz, bt⟩)).y : Int),
        hY'_eq, ← Int.mul_emod]
    exact hcancel_z
  rw [hc1_eq]; rfl

/-- `Ecmh.Accumulator` multiset homomorphism laws:
- `empty` is left and right identity for `union`,
- `union` is commutative,
- `diff a a` cancels to `empty` (`isIdentity`),
- `diff (union a b) b` recovers `a`! -/
theorem ecmh_multiset_laws (a b : Ecmh.Accumulator)
    (ha : ValidEdwardsPoint a.acc.p) (hb : ValidEdwardsPoint b.acc.p)
    (hzu : ∃ zi : Nat, (feVal a.acc.p.z * zi) % p25519 = 1) :
    Ecmh.Ristretto.eq (Ecmh.union Ecmh.empty a).acc a.acc = true ∧
    Ecmh.Ristretto.eq (Ecmh.union a Ecmh.empty).acc a.acc = true ∧
    Ecmh.Ristretto.eq (Ecmh.union a b).acc (Ecmh.union b a).acc = true ∧
    Ecmh.Ristretto.isIdentity (Ecmh.diff a a).acc = true ∧
    Ecmh.Ristretto.eq (Ecmh.diff (Ecmh.union a b) b).acc a.acc = true :=
  ⟨ecmh_ristretto_add_identity_left a.acc ha.1,
   ecmh_ristretto_add_identity_right a.acc ha.1,
   ecmh_ristretto_add_comm a.acc b.acc ha.1 hb.1,
   ecmh_ristretto_sub_self a.acc ha.1,
   ecmh_ristretto_sub_add_cancel a.acc b.acc ha hb hzu⟩

/-- `Ecmh.remove (Ecmh.insert a item) item ≈ a` whenever `a` and `hashToGroup item` are valid curve points. -/
theorem ecmh_remove_insert_cancel (a : Ecmh.Accumulator) (item : ByteArray)
    (ha : ValidEdwardsPoint a.acc.p)
    (hi : ValidEdwardsPoint (Ecmh.Ristretto.hashToGroup item).p)
    (hzu : ∃ zi : Nat, (feVal a.acc.p.z * zi) % p25519 = 1) :
    Ecmh.Ristretto.eq (Ecmh.remove (Ecmh.insert a item) item).acc a.acc = true :=
  ecmh_ristretto_sub_add_cancel a.acc (Ecmh.Ristretto.hashToGroup item) ha hi hzu

/-- `Ecmh.insertAll` batch homomorphism laws: empty, singleton, and append composition. -/
theorem ecmh_insertAll_laws (a : Ecmh.Accumulator) (x : ByteArray) (xs ys : Array ByteArray) :
    Ecmh.insertAll a #[] = a ∧
    Ecmh.insertAll a #[x] = Ecmh.insert a x ∧
    Ecmh.insertAll a (xs ++ ys) = Ecmh.insertAll (Ecmh.insertAll a xs) ys := by
  have hunfold : ∀ (acc : Ecmh.Accumulator) (arr : Array ByteArray),
      Ecmh.insertAll acc arr =
        ⟨(List.range' 0 arr.size 1).foldl
          (fun r i => Ecmh.Ristretto.add r (Ecmh.Ristretto.hashToGroup arr[i]!)) acc.acc⟩ := by
    intro acc arr
    unfold Ecmh.insertAll
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [range_forIn_yield]
    have hr : ([0:arr.size] : Std.Legacy.Range).size = arr.size := by simp [Std.Legacy.Range.size]
    rw [hr]
  refine ⟨?_, ?_, ?_⟩
  · rw [hunfold]; rfl
  · rw [hunfold]; rfl
  · rw [hunfold, hunfold, hunfold]
    have hfold_append : ∀ {α β : Type} [Inhabited α] (step : β → α → β) (init : β) (u v : Array α),
        (List.range' 0 (u ++ v).size 1).foldl (fun acc i => step acc (u ++ v)[i]!) init =
        (List.range' 0 v.size 1).foldl (fun acc i => step acc v[i]!)
          ((List.range' 0 u.size 1).foldl (fun acc i => step acc u[i]!) init) := by
      intro α β _ step init u v
      rw [Array.size_append]
      have hcat : List.range' 0 (u.size + v.size) 1 = List.range' 0 u.size 1 ++ List.range' u.size v.size 1 := by
        simpa [Nat.zero_add, Nat.mul_one] using (List.range'_append (s := 0) (m := u.size) (n := v.size) (step := 1)).symm
      rw [hcat, List.foldl_append]
      have hleft : ∀ (n : Nat), n ≤ u.size → ∀ (r : β),
          (List.range' 0 n 1).foldl (fun acc i => step acc (u ++ v)[i]!) r =
          (List.range' 0 n 1).foldl (fun acc i => step acc u[i]!) r := by
        intro n
        induction n with
        | zero => intro _ _; rw [List.range'_zero, List.foldl_nil, List.foldl_nil]
        | succ n ih =>
          intro hn r
          have hl : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
            simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
          rw [hl, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_cons, List.foldl_nil, ih (by omega),
              getElem!_pos (u ++ v) n (by rw [Array.size_append]; omega),
              getElem!_pos u n (by omega), Array.getElem_append_left (by omega)]
      have hright : ∀ (n : Nat), n ≤ v.size → ∀ (r : β),
          (List.range' u.size n 1).foldl (fun acc i => step acc (u ++ v)[i]!) r =
          (List.range' 0 n 1).foldl (fun acc i => step acc v[i]!) r := by
        intro n
        induction n with
        | zero => intro _ _; rw [List.range'_zero, List.range'_zero, List.foldl_nil, List.foldl_nil]
        | succ n ih =>
          intro hn r
          have hl1 : List.range' u.size (n + 1) 1 = List.range' u.size n 1 ++ [u.size + n] := by
            simpa using (List.range'_concat (s := u.size) (n := n) (step := 1))
          have hl2 : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
            simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
          rw [hl1, hl2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_cons, List.foldl_nil, ih (by omega)]
          have hsub : u.size + n - u.size = n := by omega
          have hget : (u ++ v)[u.size + n]! = v[n]! := by
            rw [getElem!_pos (u ++ v) (u.size + n) (by rw [Array.size_append]; omega),
                getElem!_pos v n (by omega), Array.getElem_append_right (by omega)]
            simp only [hsub]
          rw [hget]
      rw [hleft u.size (Nat.le_refl _), hright v.size (Nat.le_refl _)]
    apply congrArg Ecmh.Accumulator.mk
    exact hfold_append (fun r b => Ecmh.Ristretto.add r (Ecmh.Ristretto.hashToGroup b)) a.acc xs ys

/-- Exact output sizes for `Ristretto.encode`, `Ecmh.toBytes`, `Ecmh.digest`, and `Ristretto.expandMessageXmd64`. -/
theorem ecmh_output_sizes (r : Ecmh.Ristretto) (a : Ecmh.Accumulator) (msg dst : ByteArray) :
    (Ecmh.Ristretto.encode r).size = 32 ∧
    (Ecmh.toBytes a).size = 32 ∧
    (Ecmh.digest a).size = 32 ∧
    (Ecmh.Ristretto.expandMessageXmd64 msg dst).size = 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Ecmh.Ristretto.encode; exact fe_toBytes_size _
  · unfold Ecmh.toBytes Ecmh.Ristretto.encode; exact fe_toBytes_size _
  · unfold Ecmh.digest; exact sha256_hash_size_aux _
  · unfold Ecmh.Ristretto.expandMessageXmd64; dsimp only [Id.run, Bind.bind, Pure.pure]; exact sha512_hash_size_aux _

/-- Strict RFC 9496 rejection of non-canonical, wrong-length, or negative encodings in
`Ecmh.Ristretto.decode` and `Ecmh.fromBytes`. -/
theorem ecmh_decode_reject_invalid (b : ByteArray)
    (hinvalid : b.size ≠ 32 ∨ Ed25519.Fe.toBytes (Ed25519.Fe.fromBytes b) ≠ b ∨
      Ed25519.Fe.isNegative (Ed25519.Fe.fromBytes b) = true) :
    Ecmh.Ristretto.decode b = none ∧ Ecmh.fromBytes b = none := by
  have hdec : Ecmh.Ristretto.decode b = none := by
    unfold Ecmh.Ristretto.decode
    by_cases hsz : (b.size != 32) = true
    · rw [ite_eq_left hsz]
    · rw [ite_eq_right hsz]
      have hsz32 : b.size = 32 := by simpa [bne] using hsz
      by_cases hcan : (Ed25519.Fe.toBytes (Ed25519.Fe.fromBytes b) != b) = true
      · rw [ite_eq_left hcan]
      · rw [ite_eq_right hcan]
        have hcan_eq : Ed25519.Fe.toBytes (Ed25519.Fe.fromBytes b) = b := by simpa [bne] using hcan
        have hneg : Ed25519.Fe.isNegative (Ed25519.Fe.fromBytes b) = true := by
          rcases hinvalid with h | h | h
          · exact absurd hsz32 h
          · exact absurd hcan_eq h
          · exact h
        rw [ite_eq_left hneg]
  exact ⟨hdec, by unfold Ecmh.fromBytes; rw [hdec]⟩


end Proofs.CryptoSym.Ecmh
