import Proofs.Prelude
import Crypto.Poseidon

/-!
# Formal Verification of `Crypto.Poseidon` (BN254 Fr Poseidon Hash)

Kernel-checked Lean 4 proofs (zero `sorry`, zero custom `axiom`, zero `native_decide`)
covering `Crypto.Poseidon` (and its underlying `Crypto.Mont` Montgomery arithmetic):
- BN254 Fr scalar modulus `r` exact value, oddness, and 254-bit bounds (`2^253 < r < 2^254`),
- `Mont.atLeast` exact `≥` iff, `Mont.subRaw` exact subtraction/wraparound,
  `Mont.addMod` exact modular addition & canonical range `< m`,
- `Poseidon.field` Montgomery setup invariants (`w0..w3`, 32-bit & 64-bit inverses, `one`, `square`),
- 4-word unrolled CIOS `Mont.mul` range soundness & exact congruence,
- **Unconditional canonicality of `Poseidon.field.leave` (`< r`)**,
- 5th-power S-box `Poseidon.fifth` soundness (`x^5 mod r`),
- Grain 80-bit LFSR invariants (`step`, `start`),
- `Poseidon.partialRounds` & `Poseidon.parametersFor` structural invariants,
- `Poseidon.permute` state width preservation & element canonicality,
- `Mont.ofBytes` / `Mont.toBytes` exact 32-byte value semantics (big- & little-endian),
- `Poseidon.hash` invalid-input rejection & **end-to-end output size 32 and strict canonicality `< r`**.
-/

namespace Proofs.CryptoSym.Poseidon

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

private theorem byteArray_getElem!_eq_getElem (b : ByteArray) (i : Nat) (h : i < b.size) :
    b[i]! = b[i] := by
  simp [getElem!_pos b i h]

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


private theorem u64_add_carry (x y : UInt64) :
    (x + y).toNat + (Fast.bit (decide (x + y < x))).toNat * 2 ^ 64 = x.toNat + y.toNat := by
  unfold Fast.bit
  have hx := x.toNat_lt; have hy := y.toNat_lt
  by_cases hov : x.toNat + y.toNat < 2 ^ 64
  · have hsum : (x + y).toNat = x.toNat + y.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hov
    have hnot : ¬ (x + y < x) := by show ¬ ((x + y).toNat < x.toNat); omega
    rw [decide_eq_false hnot, ite_eq_right (by decide)]
    change (x + y).toNat + 0 * 2 ^ 64 = _; omega
  · have hsum : (x + y).toNat = x.toNat + y.toNat - 2 ^ 64 := by
      rw [UInt64.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hlt : x + y < x := by show (x + y).toNat < x.toNat; omega
    rw [decide_eq_true hlt, ite_eq_left rfl]
    change (x + y).toNat + 1 * 2 ^ 64 = _; omega

private theorem u64_add_carry_r (x y : UInt64) :
    (x + y).toNat + (Fast.bit (decide (x + y < y))).toNat * 2 ^ 64 = x.toNat + y.toNat := by
  have hcomm : x + y = y + x := by
    apply UInt64.eq_of_toBitVec_eq; rw [UInt64.toBitVec_add, UInt64.toBitVec_add, BitVec.add_comm]
  rw [hcomm, Nat.add_comm x.toNat y.toNat]; exact u64_add_carry y x

private theorem fast_mulHi_spec (a b : UInt64) :
    a.toNat * b.toNat = (a * b).toNat + (Fast.mulHi a b).toNat * 2 ^ 64 := by
  unfold Fast.mulHi
  have hsh32 : ∀ (x : UInt64), (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    intro x; rw [UInt64.toNat_shiftRight]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftRight_eq_div_pow]
  have hand32 : ∀ (x : UInt64), (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
    intro x; change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  have hmul_no : ∀ (x y : UInt64), x.toNat < 2 ^ 32 → y.toNat < 2 ^ 32 → (x * y).toNat = x.toNat * y.toNat := by
    intro x y hx hy
    rw [UInt64.toNat_mul]
    have hlt : x.toNat * y.toNat < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_lt_of_lt hx hy; simpa using this
    exact Nat.mod_eq_of_lt hlt
  have hadd_no : ∀ (x y : UInt64), x.toNat + y.toNat < 2 ^ 64 → (x + y).toNat = x.toNat + y.toNat := by
    intro x y hxy; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hxy
  let al := a &&& 0xFFFFFFFF; let ah := a >>> 32
  let bl := b &&& 0xFFFFFFFF; let bh := b >>> 32
  have hal : al.toNat = a.toNat % 2 ^ 32 := hand32 a
  have hah : ah.toNat = a.toNat / 2 ^ 32 := hsh32 a
  have hbl : bl.toNat = b.toNat % 2 ^ 32 := hand32 b
  have hbh : bh.toNat = b.toNat / 2 ^ 32 := hsh32 b
  have hal_lt : al.toNat < 2 ^ 32 := by rw [hal]; exact Nat.mod_lt _ (by decide)
  have hbl_lt : bl.toNat < 2 ^ 32 := by rw [hbl]; exact Nat.mod_lt _ (by decide)
  have hah_lt : ah.toNat < 2 ^ 32 := by rw [hah]; have := a.toNat_lt; omega
  have hbh_lt : bh.toNat < 2 ^ 32 := by rw [hbh]; have := b.toNat_lt; omega
  have hll : (al * bl).toNat = al.toNat * bl.toNat := hmul_no al bl hal_lt hbl_lt
  have hlh : (al * bh).toNat = al.toNat * bh.toNat := hmul_no al bh hal_lt hbh_lt
  have hhl : (ah * bl).toNat = ah.toNat * bl.toNat := hmul_no ah bl hah_lt hbl_lt
  have hhh : (ah * bh).toNat = ah.toNat * bh.toNat := hmul_no ah bh hah_lt hbh_lt
  let mid := ((al * bl) >>> 32) + ((al * bh) &&& 0xFFFFFFFF) + ((ah * bl) &&& 0xFFFFFFFF)
  have hmid_val : mid.toNat = (al.toNat * bl.toNat) / 2 ^ 32 + (al.toNat * bh.toNat) % 2 ^ 32 +
      (ah.toNat * bl.toNat) % 2 ^ 32 := by
    have h1 : ((al * bl) >>> 32).toNat < 2 ^ 32 := by rw [hsh32, hll]; have := (al * bl).toNat_lt; omega
    have h2 : ((al * bh) &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by rw [hand32]; exact Nat.mod_lt _ (by decide)
    have h3 : ((ah * bl) &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by rw [hand32]; exact Nat.mod_lt _ (by decide)
    have ha1 := hadd_no ((al * bl) >>> 32) ((al * bh) &&& 0xFFFFFFFF) (by omega)
    have ha2 := hadd_no (((al * bl) >>> 32) + ((al * bh) &&& 0xFFFFFFFF)) ((ah * bl) &&& 0xFFFFFFFF) (by omega)
    dsimp only [mid]
    rw [ha2, ha1, hsh32, hand32, hand32, hll, hlh, hhl]
  have ha_eq : a.toNat = al.toNat + ah.toNat * 2 ^ 32 := by
    rw [hal, hah, Nat.mul_comm]; exact (Nat.div_add_mod a.toNat (2 ^ 32)).symm.trans (Nat.add_comm _ _)
  have hb_eq : b.toNat = bl.toNat + bh.toNat * 2 ^ 32 := by
    rw [hbl, hbh, Nat.mul_comm]; exact (Nat.div_add_mod b.toNat (2 ^ 32)).symm.trans (Nat.add_comm _ _)
  have hprod : a.toNat * b.toNat =
      al.toNat * bl.toNat + (al.toNat * bh.toNat + ah.toNat * bl.toNat) * 2 ^ 32 +
      (ah.toNat * bh.toNat) * 2 ^ 64 := by
    rw [ha_eq, hb_eq]
    have h264 : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have hswap1 : al.toNat * (bh.toNat * 2 ^ 32) = al.toNat * bh.toNat * 2 ^ 32 := by rw [Nat.mul_assoc]
    have hswap2 : ah.toNat * (2 ^ 32 * bl.toNat) = ah.toNat * bl.toNat * 2 ^ 32 := by
      rw [Nat.mul_comm (2 ^ 32) bl.toNat, Nat.mul_assoc]
    have hswap3 : ah.toNat * (2 ^ 32 * (bh.toNat * 2 ^ 32)) = ah.toNat * bh.toNat * 2 ^ 64 := by
      rw [← Nat.mul_assoc (2 ^ 32), Nat.mul_comm (2 ^ 32) bh.toNat, Nat.mul_assoc bh.toNat, h264, Nat.mul_assoc]
    rw [hswap1, hswap2, hswap3, ← Nat.mul_assoc ah.toNat, ← Nat.mul_assoc ah.toNat]; omega
  have hd_ll := Nat.div_add_mod (al.toNat * bl.toNat) (2 ^ 32)
  have hd_lh := Nat.div_add_mod (al.toNat * bh.toNat) (2 ^ 32)
  have hd_hl := Nat.div_add_mod (ah.toNat * bl.toNat) (2 ^ 32)
  have hd_mid := Nat.div_add_mod mid.toNat (2 ^ 32)
  have hrem_lt : (al.toNat * bl.toNat) % 2 ^ 32 + (mid.toNat % 2 ^ 32) * 2 ^ 32 < 2 ^ 64 := by
    have hm1 := Nat.mod_lt (al.toNat * bl.toNat) (by decide : 0 < 2 ^ 32)
    have hm2 := Nat.mod_lt mid.toNat (by decide : 0 < 2 ^ 32)
    omega
  have hfull : a.toNat * b.toNat =
      ((al.toNat * bl.toNat) % 2 ^ 32 + (mid.toNat % 2 ^ 32) * 2 ^ 32) +
      (ah.toNat * bh.toNat + (al.toNat * bh.toNat) / 2 ^ 32 + (ah.toNat * bl.toNat) / 2 ^ 32 + mid.toNat / 2 ^ 32) * 2 ^ 64 := by
    have hstep1 : al.toNat * bl.toNat + (al.toNat * bh.toNat + ah.toNat * bl.toNat) * 2 ^ 32 =
        (al.toNat * bl.toNat) % 2 ^ 32 + mid.toNat * 2 ^ 32 +
        ((al.toNat * bh.toNat) / 2 ^ 32 + (ah.toNat * bl.toNat) / 2 ^ 32) * 2 ^ 64 := by
      rw [hmid_val]; omega
    have hstep2 : mid.toNat * 2 ^ 32 = (mid.toNat % 2 ^ 32) * 2 ^ 32 + (mid.toNat / 2 ^ 32) * 2 ^ 64 := by
      omega
    omega
  have hhi_lt : ah.toNat * bh.toNat + (al.toNat * bh.toNat) / 2 ^ 32 + (ah.toNat * bl.toNat) / 2 ^ 32 + mid.toNat / 2 ^ 32 < 2 ^ 64 := by
    have hab : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt a.toNat_lt b.toNat_lt
    omega
  have hhi_val : (ah * bh + ((al * bh) >>> 32) + ((ah * bl) >>> 32) + (mid >>> 32)).toNat =
      ah.toNat * bh.toNat + (al.toNat * bh.toNat) / 2 ^ 32 + (ah.toNat * bl.toNat) / 2 ^ 32 + mid.toNat / 2 ^ 32 := by
    have hs1 : ((al * bh) >>> 32).toNat = (al.toNat * bh.toNat) / 2 ^ 32 := by rw [hsh32, hlh]
    have hs2 : ((ah * bl) >>> 32).toNat = (ah.toNat * bl.toNat) / 2 ^ 32 := by rw [hsh32, hhl]
    have hs3 : (mid >>> 32).toNat = mid.toNat / 2 ^ 32 := hsh32 mid
    have ha1 := hadd_no (ah * bh) ((al * bh) >>> 32) (by rw [hhh, hs1]; omega)
    have ha2 := hadd_no (ah * bh + ((al * bh) >>> 32)) ((ah * bl) >>> 32) (by rw [ha1, hhh, hs1, hs2]; omega)
    have ha3 := hadd_no (ah * bh + ((al * bh) >>> 32) + ((ah * bl) >>> 32)) (mid >>> 32) (by rw [ha2, ha1, hhh, hs1, hs2, hs3]; omega)
    rw [ha3, ha2, ha1, hhh, hs1, hs2, hs3]
  have hlo : (a * b).toNat = (al.toNat * bl.toNat) % 2 ^ 32 + (mid.toNat % 2 ^ 32) * 2 ^ 32 := by
    rw [UInt64.toNat_mul, hfull, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  dsimp only
  rw [hhi_val, hlo]
  exact hfull

private theorem u64_mac_spec (x y tj c : UInt64) :
    let lo := x * y
    let hi := Fast.mulHi x y
    let s1 := tj + lo
    let s2 := s1 + c
    let c1 := Fast.bit (s1 < lo)
    let c2 := Fast.bit (s2 < c)
    (hi + c1 + c2).toNat = hi.toNat + c1.toNat + c2.toNat ∧
    s2.toNat + (hi + c1 + c2).toNat * 2 ^ 64 = x.toNat * y.toNat + tj.toNat + c.toNat := by
  dsimp only
  have hmul := fast_mulHi_spec x y
  have h1 := u64_add_carry_r tj (x * y)
  have h2 := u64_add_carry_r (tj + x * y) c
  have hx := x.toNat_lt; have hy := y.toNat_lt; have htj := tj.toNat_lt; have hc := c.toNat_lt
  have htot_lt : x.toNat * y.toNat + tj.toNat + c.toNat < 2 ^ 64 * 2 ^ 64 := by
    have hxy : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsum_eq : (tj + x * y + c).toNat + (Fast.mulHi x y).toNat * 2 ^ 64 +
      (Fast.bit (decide (tj + x * y < x * y))).toNat * 2 ^ 64 +
      (Fast.bit (decide (tj + x * y + c < c))).toNat * 2 ^ 64 =
      x.toNat * y.toNat + tj.toNat + c.toNat := by omega
  have hc_lt : (Fast.mulHi x y).toNat + (Fast.bit (decide (tj + x * y < x * y))).toNat +
      (Fast.bit (decide (tj + x * y + c < c))).toNat < 2 ^ 64 := by
    have hcomb : (Fast.mulHi x y).toNat * 2 ^ 64 +
        (Fast.bit (decide (tj + x * y < x * y))).toNat * 2 ^ 64 +
        (Fast.bit (decide (tj + x * y + c < c))).toNat * 2 ^ 64 =
        ((Fast.mulHi x y).toNat + (Fast.bit (decide (tj + x * y < x * y))).toNat +
         (Fast.bit (decide (tj + x * y + c < c))).toNat) * 2 ^ 64 := by
      simp only [Nat.add_mul]
    omega
  have hca : (Fast.mulHi x y + Fast.bit (decide (tj + x * y < x * y)) +
      Fast.bit (decide (tj + x * y + c < c))).toNat =
      (Fast.mulHi x y).toNat + (Fast.bit (decide (tj + x * y < x * y))).toNat +
      (Fast.bit (decide (tj + x * y + c < c))).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨hca, ?_⟩
  rw [hca, Nat.add_mul, Nat.add_mul, ← Nat.add_assoc, ← Nat.add_assoc]
  exact hsum_eq

private theorem u64_or_shl32_val (lo hi : UInt64) (hlo : lo.toNat < 2 ^ 32) (hhi : hi.toNat < 2 ^ 32) :
    (lo ||| (hi <<< 32)).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
  have hsh32 : ((32 : UInt64).toBitVec % (64 : BitVec 64)).toNat = 32 := by decide
  have hy_nat : (hi <<< 32).toNat = hi.toNat * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftLeft_eq]
    have hlt : hi.toNat * 2 ^ 32 < 2 ^ 64 := by
      have : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      have := Nat.mul_lt_mul_of_pos_right hhi (by decide : 0 < 2 ^ 32)
      omega
    exact Nat.mod_eq_of_lt hlt
  have hdisj : (lo &&& (hi <<< 32)) = 0 := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro t ht
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
    have h0 : (0 : UInt64).toBitVec.getLsbD t = false := by simp
    rw [h0]
    by_cases ht32 : t < 32
    · have hy0 : (hi <<< 32).toBitVec.getLsbD t = false := by
        simp only [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', hsh32,
                   BitVec.getLsbD_shiftLeft, ht32, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
      rw [hy0, Bool.and_false]
    · have hx0 : lo.toBitVec.getLsbD t = false := by
        rw [BitVec.getLsbD]
        have hpow : 2 ^ 32 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo hpow)
      rw [hx0, Bool.false_and]
  have hadd_or : lo ||| (hi <<< 32) = lo + (hi <<< 32) := by
    apply UInt64.eq_of_toBitVec_eq
    rw [UInt64.toBitVec_or, UInt64.toBitVec_add]
    have hd : lo.toBitVec &&& (hi <<< 32).toBitVec = 0#64 := by
      have := congrArg UInt64.toBitVec hdisj
      simpa [UInt64.toBitVec_and] using this
    exact (BitVec.add_eq_or_of_and_eq_zero lo.toBitVec (hi <<< 32).toBitVec hd).symm
  rw [hadd_or, UInt64.toNat_add, hy_nat]
  have hlt : lo.toNat + hi.toNat * 2 ^ 32 < 2 ^ 64 := by omega
  exact Nat.mod_eq_of_lt hlt


/-- Little-endian unsigned integer value of the first `n` bytes of `b`. -/
def leBytesValAux (b : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => leBytesValAux b n + b[n]!.toNat * 256 ^ n

/-- Little-endian unsigned integer value of `b`. -/
def leBytesVal (b : ByteArray) : Nat := leBytesValAux b b.size

/-- Exact BN254 scalar field order `r`. -/
def bn254Fr : Nat :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- Radix-`2^32` value of the first `n` 32-bit limbs of `a : Mont.Num`. -/
def montValAux (a : Mont.Num) : Nat → Nat
  | 0 => 0
  | n + 1 => montValAux a n + a[n]!.toNat * (2 ^ 32) ^ n

/-- Radix-`2^32` value of an 8-limb `Mont.Num`. -/
def montVal (a : Mont.Num) : Nat := montValAux a 8

/-- Every one of the 8 limbs fits in 32 bits (`< 2^32`). -/
def Limbs32 (a : Mont.Num) : Prop :=
  a.size = 8 ∧ ∀ i, i < 8 → a[i]!.toNat < 2 ^ 32

/-- Value of four 64-bit words `w0..w3`. -/
def w4Val (w0 w1 w2 w3 : UInt64) : Nat :=
  w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192

/-- Value of five 64-bit words `w0..w4`. -/
def w5Val (w0 w1 w2 w3 w4 : UInt64) : Nat :=
  w4Val w0 w1 w2 w3 + w4.toNat * 2 ^ 256

/-- Value of the four 64-bit paired words extracted by `Mont.mul` from ANY `a : Mont.Num`. -/
def mont4WordsVal (a : Mont.Num) : Nat :=
  w4Val (a[0]! ||| (a[1]! <<< 32)) (a[2]! ||| (a[3]! <<< 32))
        (a[4]! ||| (a[5]! <<< 32)) (a[6]! ||| (a[7]! <<< 32))

/-- Big-endian unsigned integer value of the first `n` bytes of `b`. -/
def beBytesValAux (b : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => beBytesValAux b n * 256 + b[n]!.toNat

/-- Big-endian or little-endian unsigned integer value of `b`. -/
def bytesVal (b : ByteArray) (bigEndian : Bool) : Nat :=
  if bigEndian then beBytesValAux b b.size else leBytesVal b

/-- `Poseidon.modulus` encodes the exact 254-bit odd BN254 Fr scalar order `r`. -/
theorem poseidon_modulus_spec :
    Limbs32 Poseidon.modulus ∧
    montVal Poseidon.modulus = bn254Fr ∧
    bn254Fr % 2 = 1 ∧
    2 ^ 253 < bn254Fr ∧
    bn254Fr < 2 ^ 254 := by
  refine ⟨⟨rfl, fun i hi => ?_⟩, by decide, by decide, by decide, by decide⟩
  match i, hi with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide

private theorem mont4WordsVal_eq_montVal (a : Mont.Num) (ha : Limbs32 a) :
    mont4WordsVal a = montVal a := by
  unfold mont4WordsVal w4Val montVal
  simp only [montValAux]
  rw [u64_or_shl32_val a[0]! a[1]! (ha.2 0 (by decide)) (ha.2 1 (by decide)),
      u64_or_shl32_val a[2]! a[3]! (ha.2 2 (by decide)) (ha.2 3 (by decide)),
      u64_or_shl32_val a[4]! a[5]! (ha.2 4 (by decide)) (ha.2 5 (by decide)),
      u64_or_shl32_val a[6]! a[7]! (ha.2 6 (by decide)) (ha.2 7 (by decide))]
  omega

private theorem montValAux_lt (a : Mont.Num) (n : Nat) (h : ∀ i, i < n → a[i]!.toNat < 2 ^ 32) :
    montValAux a n < (2 ^ 32) ^ n := by
  induction n with
  | zero => simp [montValAux]
  | succ n ih =>
    rw [montValAux, Nat.pow_succ (2 ^ 32) n]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    have hmul : (a[n]!.toNat + 1) * (2 ^ 32) ^ n ≤ 2 ^ 32 * (2 ^ 32) ^ n := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ 32)] at hmul
    omega

/-- Soundness & completeness of `Mont.atLeast`: for 32-bit 8-limb numbers,
`Mont.atLeast a b = true ↔ montVal a ≥ montVal b`. -/
theorem mont_atLeast_iff (a b : Mont.Num) (ha : Limbs32 a) (hb : Limbs32 b) :
    Mont.atLeast a b = true ↔ montVal a ≥ montVal b := by
  unfold Mont.atLeast montVal
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have h : ∀ (k : Nat), k ≤ 8 →
      ((forIn (m := Id) Lean.Loop.mk ((none : Option Bool), k) fun _ (__s : Option Bool × Nat) =>
        if __s.2 > 0 then
          if (a[__s.2 - 1]! != b[__s.2 - 1]!) = true then
            .done (some (decide (a[__s.2 - 1]! > b[__s.2 - 1]!)), __s.2 - 1)
          else .yield (none, __s.2 - 1)
        else .done (none, __s.2)).1.getD true = true ↔ montValAux a k ≥ montValAux b k) := by
    intro k
    induction k with
    | zero => intro _; rw [loop_unfold]; simp [montValAux]
    | succ i ih =>
      intro hi
      rw [loop_unfold]
      have hpos : i + 1 > 0 := by omega
      rw [ite_eq_left hpos]
      have hsub : i + 1 - 1 = i := by omega
      dsimp only
      rw [hsub]
      by_cases hne : a[i]! ≠ b[i]!
      · have htrue : (a[i]! != b[i]!) = true := by simp [hne]
        rw [ite_eq_left htrue]
        dsimp only [Option.getD]
        simp only [montValAux, decide_eq_true_eq]
        have ha_lt := montValAux_lt a i (fun j hj => ha.2 j (by omega))
        have hb_lt := montValAux_lt b i (fun j hj => hb.2 j (by omega))
        constructor
        · intro hgt
          have hgt_nat : b[i]!.toNat < a[i]!.toNat := hgt
          have hstep : (b[i]!.toNat + 1) * (2 ^ 32) ^ i ≤ a[i]!.toNat * (2 ^ 32) ^ i :=
            Nat.mul_le_mul_right _ hgt_nat
          rw [Nat.add_mul, Nat.one_mul] at hstep; omega
        · intro hge
          show b[i]!.toNat < a[i]!.toNat
          by_cases hlt : a[i]!.toNat < b[i]!.toNat
          · have hstep : (a[i]!.toNat + 1) * (2 ^ 32) ^ i ≤ b[i]!.toNat * (2 ^ 32) ^ i :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at hstep; omega
          · have hneq_nat : a[i]!.toNat ≠ b[i]!.toNat := fun heq => hne (by
              apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact heq)
            omega
      · have hfalse : ¬ ((a[i]! != b[i]!) = true) := by simp [hne]
        rw [ite_eq_right hfalse]
        have heq : a[i]! = b[i]! := Classical.byContradiction (fun h => hne h)
        simp only [montValAux, heq]
        have ih' := ih (by omega)
        constructor
        · intro h; have := ih'.mp h; omega
        · intro h; exact ih'.mpr (by omega)
  have h8 := h 8 (Nat.le_refl _)
  revert h8
  cases (forIn (m := Id) Lean.Loop.mk ((none : Option Bool), 8) fun _ (__s : Option Bool × Nat) =>
        if __s.2 > 0 then
          if (a[__s.2 - 1]! != b[__s.2 - 1]!) = true then
            .done (some (decide (a[__s.2 - 1]! > b[__s.2 - 1]!)), __s.2 - 1)
          else .yield (none, __s.2 - 1)
        else .done (none, __s.2)).1 with
  | none => intro h8; exact h8
  | some r => intro h8; exact h8

private theorem mont_subRaw_loop_spec (a b : Mont.Num) (ha : Limbs32 a) (hb : Limbs32 b) :
    let res := forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64)) fun i (p : Mont.Num × UInt64) =>
      let d := a[i]! + (0x100000000 : UInt64) - b[i]! - p.2
      .yield (p.1.push (d &&& 0xFFFFFFFF), if d < 0x100000000 then 1 else 0)
    Limbs32 res.1 ∧ res.2.toNat ≤ 1 ∧
    montVal res.1 + montVal b = montVal a + res.2.toNat * 2 ^ 256 := by
  have hand32 : ∀ x : UInt64, (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
    intro x; change x.toNat &&& (2 ^ 32 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  have hc32 : (0x100000000 : UInt64).toNat = 2 ^ 32 := by decide
  have hsub_u : ∀ (x y p2 : UInt64), x.toNat < 2 ^ 32 → y.toNat < 2 ^ 32 → p2.toNat ≤ 1 →
      (x + (0x100000000 : UInt64) - y - p2).toNat = x.toNat + 2 ^ 32 - y.toNat - p2.toNat := by
    intro x y p2 hx hy hp2
    have h1 : (x + (0x100000000 : UInt64)).toNat = x.toNat + 2 ^ 32 := by
      rw [UInt64.toNat_add, hc32]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (x + (0x100000000 : UInt64) - y).toNat = x.toNat + 2 ^ 32 - y.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (by show y.toNat ≤ (x + (0x100000000 : UInt64)).toNat; omega), h1]
    rw [UInt64.toNat_sub_of_le _ _ (by show p2.toNat ≤ (x + (0x100000000 : UInt64) - y).toNat; omega), h2]
  have hdig_gen : ∀ (dv av bv pv : Nat),
      av < 2 ^ 32 → bv < 2 ^ 32 → pv ≤ 1 → dv = av + 2 ^ 32 - bv - pv →
      (dv < 2 ^ 32 → dv % 2 ^ 32 + bv + pv = av + 1 * 2 ^ 32) ∧
      (¬ (dv < 2 ^ 32) → dv % 2 ^ 32 + bv + pv = av + 0 * 2 ^ 32) := by
    intro dv av bv pv hav hbv hpv hdv
    constructor
    · intro hlt; rw [Nat.mod_eq_of_lt hlt]; omega
    · intro hge; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hlin : ∀ (vp vb va p2w dw bw aw nw : Nat),
      vp + vb = va + p2w → dw + bw + p2w = aw + nw → (vp + dw) + (vb + bw) = (va + aw) + nw := by
    intros; omega
  dsimp only
  rw [range_forIn_yield]
  let step := fun (p : Mont.Num × UInt64) (i : Nat) =>
    let d := a[i]! + (0x100000000 : UInt64) - b[i]! - p.2
    (p.1.push (d &&& 0xFFFFFFFF), if d < 0x100000000 then (1 : UInt64) else 0)
  have hinv : ∀ n, n ≤ 8 →
      let p := (List.range' 0 n 1).foldl step (Array.emptyWithCapacity 8, 0)
      p.1.size = n ∧ (∀ j, j < n → p.1[j]!.toNat < 2 ^ 32) ∧ p.2.toNat ≤ 1 ∧
      montValAux p.1 n + montValAux b n = montValAux a n + p.2.toNat * (2 ^ 32) ^ n := by
    intro n
    induction n with
    | zero => intro _; refine ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), by simp, by simp [montValAux]⟩
    | succ n ih =>
      intro hn
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, hlow, hb1, hval⟩ := ih (by omega)
      let prev := (List.range' 0 n 1).foldl step (Array.emptyWithCapacity 8, 0)
      change prev.1.size = n at hsz; change prev.2.toNat ≤ 1 at hb1
      have hai := ha.2 n (by omega); have hbi := hb.2 n (by omega)
      let d := a[n]! + (0x100000000 : UInt64) - b[n]! - prev.2
      have hd_nat : d.toNat = a[n]!.toNat + 2 ^ 32 - b[n]!.toNat - prev.2.toNat :=
        hsub_u a[n]! b[n]! prev.2 hai hbi hb1
      have hdigit : (d &&& 0xFFFFFFFF).toNat + b[n]!.toNat + prev.2.toNat =
          a[n]!.toNat + (if d < 0x100000000 then (1 : UInt64) else 0).toNat * 2 ^ 32 := by
        rw [hand32]
        have hg := hdig_gen d.toNat a[n]!.toNat b[n]!.toNat prev.2.toNat hai hbi hb1 hd_nat
        by_cases hlt : d < 0x100000000
        · rw [ite_eq_left hlt]; exact hg.1 hlt
        · rw [ite_eq_right hlt]; exact hg.2 hlt
      have hpush_congr : montValAux (prev.1.push (d &&& 0xFFFFFFFF)) n = montValAux prev.1 n := by
        have haux : ∀ m, m ≤ n → montValAux (prev.1.push (d &&& 0xFFFFFFFF)) m = montValAux prev.1 m := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm; simp only [montValAux, ihm (by omega)]
            rw [array_getElem!_push prev.1 _ m (by rw [hsz]; omega), ite_eq_left (by rw [hsz]; omega)]
        exact haux n (Nat.le_refl _)
      have hpush_n : (prev.1.push (d &&& 0xFFFFFFFF))[n]! = d &&& 0xFFFFFFFF := by
        rw [array_getElem!_push prev.1 _ n (by rw [hsz]; omega), ite_eq_right (by rw [hsz]; omega)]
      refine ⟨by dsimp only [step]; rw [Array.size_push, hsz], ?_, by dsimp only [step]; split <;> decide, ?_⟩
      · intro j hj
        dsimp only [step]
        rw [array_getElem!_push prev.1 _ j (by rw [hsz]; omega)]
        by_cases hjn : j < n
        · rw [ite_eq_left (by rw [hsz]; exact hjn)]; exact hlow j hjn
        · rw [ite_eq_right (by rw [hsz]; exact hjn), hand32]; exact Nat.mod_lt _ (by decide)
      · dsimp only [step]
        simp only [montValAux]
        have hp1 : montValAux (prev.1.push (d &&& 0xFFFFFFFF)) n = montValAux prev.1 n := hpush_congr
        have hp2 : (prev.1.push (d &&& 0xFFFFFFFF))[n]! = d &&& 0xFFFFFFFF := hpush_n
        rw [hp1, hp2, Nat.pow_succ (2 ^ 32) n, Nat.mul_comm ((2 ^ 32) ^ n) (2 ^ 32), ← Nat.mul_assoc]
        have hmul := congrArg (fun x => x * (2 ^ 32) ^ n) hdigit
        simp only [Nat.add_mul] at hmul
        exact hlin _ _ _ _ _ _ _ _ hval hmul
  have hr : ([0:8] : Std.Legacy.Range).size = 8 := rfl
  rw [hr]
  obtain ⟨hsz, hlow, hb1, hval⟩ := hinv 8 (Nat.le_refl _)
  exact ⟨⟨hsz, hlow⟩, hb1, hval⟩

/-- Soundness of `Mont.subRaw`: for `montVal a ≥ montVal b`, produces exact `montVal a - montVal b`. -/
theorem mont_subRaw_spec (a b : Mont.Num) (ha : Limbs32 a) (hb : Limbs32 b)
    (hge : montVal b ≤ montVal a) :
    Limbs32 (Mont.subRaw a b) ∧ montVal (Mont.subRaw a b) = montVal a - montVal b := by
  unfold Mont.subRaw
  dsimp only [Id.run, Bind.bind, Pure.pure]
  obtain ⟨hlim, hb1, hval⟩ := mont_subRaw_loop_spec a b ha hb
  generalize hres : (forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64)) fun i (p : Mont.Num × UInt64) =>
      let d := a[i]! + (0x100000000 : UInt64) - b[i]! - p.2
      .yield (p.1.push (d &&& 0xFFFFFFFF), if d < 0x100000000 then 1 else 0) : Mont.Num × UInt64) = res
  rw [hres] at hlim hb1 hval
  have hlt : montVal res.1 < 2 ^ 256 := montValAux_lt res.1 8 hlim.2
  have hb0 : res.2.toNat = 0 := by
    by_cases h0 : res.2.toNat = 0
    · exact h0
    · have h1 : res.2.toNat = 1 := by omega
      rw [h1, Nat.one_mul] at hval; omega
  rw [hb0, Nat.zero_mul, Nat.add_zero] at hval
  exact ⟨hlim, by omega⟩

/-- Soundness of `Mont.addMod`: for 32-bit 8-limb `a, b < m`, computes `(a + b) % m < m` with `Limbs32`. -/
theorem mont_addMod_spec (m a b : Mont.Num) (hm : Limbs32 m) (ha : Limbs32 a) (hb : Limbs32 b)
    (ha_lt : montVal a < montVal m) (hb_lt : montVal b < montVal m) :
    Limbs32 (Mont.addMod m a b) ∧
    montVal (Mont.addMod m a b) = (montVal a + montVal b) % montVal m ∧
    montVal (Mont.addMod m a b) < montVal m := by
  have hand32 : ∀ x : UInt64, (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
    intro x; change x.toNat &&& (2 ^ 32 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  have hshr32 : ∀ x : UInt64, (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    intro x; rw [UInt64.toNat_shiftRight]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftRight_eq_div_pow]
  have hadd_u : ∀ (x y p2 : UInt64), x.toNat < 2 ^ 32 → y.toNat < 2 ^ 32 → p2.toNat ≤ 1 →
      (x + y + p2).toNat = x.toNat + y.toNat + p2.toNat := by
    intro x y p2 hx hy hp2
    have h1 : (x + y).toNat = x.toNat + y.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  have hlin_add : ∀ (vp cw va vb dw nw aw bw : Nat),
      vp + cw = va + vb → dw + nw = aw + bw + cw → (vp + dw) + nw = (va + aw) + (vb + bw) := by
    intros; omega
  have hadd_loop :
      let res := forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64)) fun i (p : Mont.Num × UInt64) =>
        let t := a[i]! + b[i]! + p.2
        .yield (p.1.push (t &&& 0xFFFFFFFF), t >>> 32)
      Limbs32 res.1 ∧ res.2.toNat ≤ 1 ∧
      montVal res.1 + res.2.toNat * 2 ^ 256 = montVal a + montVal b := by
    dsimp only; rw [range_forIn_yield]
    let step := fun (p : Mont.Num × UInt64) (i : Nat) =>
      let t := a[i]! + b[i]! + p.2
      (p.1.push (t &&& 0xFFFFFFFF), t >>> 32)
    have hinv : ∀ n, n ≤ 8 →
        let p := (List.range' 0 n 1).foldl step (Array.emptyWithCapacity 8, 0)
        p.1.size = n ∧ (∀ j, j < n → p.1[j]!.toNat < 2 ^ 32) ∧ p.2.toNat ≤ 1 ∧
        montValAux p.1 n + p.2.toNat * (2 ^ 32) ^ n = montValAux a n + montValAux b n := by
      intro n
      induction n with
      | zero => intro _; refine ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), by simp, by simp [montValAux]⟩
      | succ n ih =>
        intro hn
        have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
          simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
        dsimp only; rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hsz, hlow, hc1, hval⟩ := ih (by omega)
        let prev := (List.range' 0 n 1).foldl step (Array.emptyWithCapacity 8, 0)
        change prev.1.size = n at hsz; change prev.2.toNat ≤ 1 at hc1
        have hai := ha.2 n (by omega); have hbi := hb.2 n (by omega)
        let t := a[n]! + b[n]! + prev.2
        have ht_nat : t.toNat = a[n]!.toNat + b[n]!.toNat + prev.2.toNat := hadd_u _ _ _ hai hbi hc1
        have hpush_congr : montValAux (prev.1.push (t &&& 0xFFFFFFFF)) n = montValAux prev.1 n := by
          have haux : ∀ m, m ≤ n → montValAux (prev.1.push (t &&& 0xFFFFFFFF)) m = montValAux prev.1 m := by
            intro m; induction m with
            | zero => intro _; rfl
            | succ m ihm =>
              intro hm; simp only [montValAux, ihm (by omega)]
              rw [array_getElem!_push prev.1 _ m (by rw [hsz]; omega), ite_eq_left (by rw [hsz]; omega)]
          exact haux n (Nat.le_refl _)
        have hpush_n : (prev.1.push (t &&& 0xFFFFFFFF))[n]! = t &&& 0xFFFFFFFF := by
          rw [array_getElem!_push prev.1 _ n (by rw [hsz]; omega), ite_eq_right (by rw [hsz]; omega)]
        refine ⟨by dsimp only [step]; rw [Array.size_push, hsz], ?_, ?_, ?_⟩
        · intro j hj
          dsimp only [step]
          rw [array_getElem!_push prev.1 _ j (by rw [hsz]; omega)]
          by_cases hjn : j < n
          · rw [ite_eq_left (by rw [hsz]; exact hjn)]; exact hlow j hjn
          · rw [ite_eq_right (by rw [hsz]; exact hjn), hand32]; exact Nat.mod_lt _ (by decide)
        · dsimp only [step]; rw [hshr32, ht_nat]
          have hdiv1 : ∀ av bv pv : Nat, av < 2 ^ 32 → bv < 2 ^ 32 → pv ≤ 1 → (av + bv + pv) / 2 ^ 32 ≤ 1 := by
            intros; omega
          exact hdiv1 _ _ _ hai hbi hc1
        · dsimp only [step]
          simp only [montValAux]
          have hp1 : montValAux (prev.1.push (t &&& 0xFFFFFFFF)) n = montValAux prev.1 n := hpush_congr
          have hp2 : (prev.1.push (t &&& 0xFFFFFFFF))[n]! = t &&& 0xFFFFFFFF := hpush_n
          rw [hp1, hp2, hand32, hshr32, Nat.pow_succ (2 ^ 32) n, Nat.mul_comm ((2 ^ 32) ^ n) (2 ^ 32), ← Nat.mul_assoc]
          have hdm : t.toNat % 2 ^ 32 + t.toNat / 2 ^ 32 * 2 ^ 32 = a[n]!.toNat + b[n]!.toNat + prev.2.toNat := by
            rw [Nat.mul_comm, Nat.mod_add_div, ht_nat]
          have hmul := congrArg (fun x => x * (2 ^ 32) ^ n) hdm
          simp only [Nat.add_mul] at hmul
          exact hlin_add _ _ _ _ _ _ _ _ hval hmul
    have hr : ([0:8] : Std.Legacy.Range).size = 8 := rfl
    rw [hr]
    obtain ⟨hsz, hlow, hc1, hval⟩ := hinv 8 (Nat.le_refl _)
    exact ⟨⟨hsz, hlow⟩, hc1, hval⟩
  unfold Mont.addMod
  dsimp only [Id.run, Bind.bind, Pure.pure]
  obtain ⟨hout_lim, hc_le1, hout_val⟩ := hadd_loop
  generalize hres : (forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64)) fun i (p : Mont.Num × UInt64) =>
      let t := a[i]! + b[i]! + p.2
      .yield (p.1.push (t &&& 0xFFFFFFFF), t >>> 32) : Mont.Num × UInt64) = res
  rw [hres] at hout_lim hc_le1 hout_val
  have hm_lt : montVal m < 2 ^ 256 := montValAux_lt m 8 hm.2
  have hout_lt : montVal res.1 < 2 ^ 256 := montValAux_lt res.1 8 hout_lim.2
  by_cases hcond : (res.2 != 0 || Mont.atLeast res.1 m) = true
  · rw [ite_eq_left hcond]
    obtain ⟨hfix_lim, hbor_le1, hfix_val⟩ := mont_subRaw_loop_spec res.1 m hout_lim hm
    generalize hfix : (forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64)) fun i (p : Mont.Num × UInt64) =>
        let d := res.1[i]! + (0x100000000 : UInt64) - m[i]! - p.2
        .yield (p.1.push (d &&& 0xFFFFFFFF), if d < 0x100000000 then 1 else 0) : Mont.Num × UInt64) = fix
    rw [hfix] at hfix_lim hbor_le1 hfix_val
    have hfix_lt : montVal fix.1 < 2 ^ 256 := montValAux_lt fix.1 8 hfix_lim.2
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, mont_atLeast_iff res.1 m hout_lim hm] at hcond
    have hge_sum : montVal m ≤ montVal a + montVal b := by
      rcases hcond with hnz | hge
      · have hc1 : res.2.toNat = 1 := by
          by_cases h0 : res.2.toNat = 0
          · exfalso; apply hnz; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
          · omega
        rw [hc1, Nat.one_mul] at hout_val; omega
      · omega
    have hbor_eq : fix.2.toNat = res.2.toNat := by
      by_cases hlt_o : montVal res.1 < montVal m
      · have hc1 : res.2.toNat = 1 := by
          rcases hcond with hnz | hge
          · by_cases h0 : res.2.toNat = 0
            · exfalso; apply hnz; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
            · omega
          · omega
        have hb1 : fix.2.toNat = 1 := by
          by_cases h0 : fix.2.toNat = 0
          · rw [h0, Nat.zero_mul] at hfix_val; omega
          · omega
        omega
      · have hc0 : res.2.toNat = 0 := by
          by_cases h0 : res.2.toNat = 0
          · exact h0
          · have h1 : res.2.toNat = 1 := by omega
            rw [h1, Nat.one_mul] at hout_val; omega
        have hb0 : fix.2.toNat = 0 := by
          by_cases h0 : fix.2.toNat = 0
          · exact h0
          · have h1 : fix.2.toNat = 1 := by omega
            rw [h1, Nat.one_mul] at hfix_val; omega
        omega
    rw [hbor_eq] at hfix_val
    have hsub_exact : montVal fix.1 = montVal a + montVal b - montVal m := by omega
    refine ⟨hfix_lim, ?_, by omega⟩
    rw [hsub_exact, Nat.mod_eq_sub_mod hge_sum, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hcond]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, mont_atLeast_iff res.1 m hout_lim hm, not_or] at hcond
    have hc0 : res.2.toNat = 0 := by
      have : res.2 = 0 := Classical.byContradiction hcond.1
      rw [this]; rfl
    rw [hc0, Nat.zero_mul, Nat.add_zero] at hout_val
    refine ⟨hout_lim, ?_, by omega⟩
    rw [← hout_val, Nat.mod_eq_of_lt (by omega)]

/-- Complete symbolic verification of `Poseidon.field` (`Mont.Field.make Poseidon.modulus`):
exact modulus, 4-word representation, 32-bit & 64-bit Montgomery inverses, `one = 2^256 % r`,
and `square = 2^512 % r` (proved symbolically with ZERO 512-step kernel unrolling!). -/
theorem poseidon_field_invariants :
    Poseidon.field.m = Poseidon.modulus ∧
    w4Val Poseidon.field.w0 Poseidon.field.w1 Poseidon.field.w2 Poseidon.field.w3 = bn254Fr ∧
    ((Poseidon.modulus[0]! * Poseidon.field.inverse) &&& 0xFFFFFFFF) = 0xFFFFFFFF ∧
    Poseidon.field.w0 * Poseidon.field.inverse64 = (0 : UInt64) - 1 ∧
    Limbs32 Poseidon.field.one ∧ montVal Poseidon.field.one = 2 ^ 256 % bn254Fr ∧ montVal Poseidon.field.one < bn254Fr ∧
    Limbs32 Poseidon.field.square ∧ montVal Poseidon.field.square = 2 ^ 512 % bn254Fr ∧ montVal Poseidon.field.square < bn254Fr := by
  unfold Poseidon.field Mont.Field.make
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hinv32 : ((Poseidon.modulus[0]! * (((0x100000000 : UInt64) -
      Id.run (forIn (m := Id) [0:5] (1 : UInt64) fun _ x => .yield ((x * ((2 : UInt64) - Poseidon.modulus[0]! * x)) &&& 0xFFFFFFFF))) &&& 0xFFFFFFFF)) &&& 0xFFFFFFFF) = 0xFFFFFFFF := by
    dsimp only [Id.run]
    rw [range_forIn_yield]
    have hr5 : ([0:5] : Std.Legacy.Range).size = 5 := rfl
    rw [hr5]
    simp only [List.range', List.foldl_cons, List.foldl_nil]
    decide
  have hinv64 : (Poseidon.modulus[0]! ||| (Poseidon.modulus[1]! <<< 32)) *
      ((0 : UInt64) - Id.run (forIn (m := Id) [0:6] (1 : UInt64) fun _ y => .yield (y * ((2 : UInt64) - (Poseidon.modulus[0]! ||| (Poseidon.modulus[1]! <<< 32)) * y)))) = (0 : UInt64) - 1 := by
    dsimp only [Id.run]
    rw [range_forIn_yield]
    have hr6 : ([0:6] : Std.Legacy.Range).size = 6 := rfl
    rw [hr6]
    simp only [List.range', List.foldl_cons, List.foldl_nil]
    decide
  have hw4 : w4Val (Poseidon.modulus[0]! ||| (Poseidon.modulus[1]! <<< 32))
      (Poseidon.modulus[2]! ||| (Poseidon.modulus[3]! <<< 32))
      (Poseidon.modulus[4]! ||| (Poseidon.modulus[5]! <<< 32))
      (Poseidon.modulus[6]! ||| (Poseidon.modulus[7]! <<< 32)) = bn254Fr := by
    rw [← mont4WordsVal, mont4WordsVal_eq_montVal Poseidon.modulus poseidon_modulus_spec.1, poseidon_modulus_spec.2.1]
  have hdouble :
      let p := Id.run (forIn (m := Id) [0:512] (#[(1 : UInt64), 0, 0, 0, 0, 0, 0, 0], #[(1 : UInt64), 0, 0, 0, 0, 0, 0, 0])
        fun i (st : Mont.Num × Mont.Num) =>
          let v1 := Mont.addMod Poseidon.modulus st.1 st.1
          if (i == 255) = true then .yield (v1, v1) else .yield (v1, st.2))
      Limbs32 p.2 ∧ montVal p.2 = 2 ^ 256 % bn254Fr ∧ montVal p.2 < bn254Fr ∧
      Limbs32 p.1 ∧ montVal p.1 = 2 ^ 512 % bn254Fr ∧ montVal p.1 < bn254Fr := by
    dsimp only
    rw [range_forIn_if_yield]
    let v0 : Mont.Num := #[1, 0, 0, 0, 0, 0, 0, 0]
    let step := fun (st : Mont.Num × Mont.Num) (i : Nat) =>
      let v1 := Mont.addMod Poseidon.modulus st.1 st.1
      if (i == 255) = true then (v1, v1) else (v1, st.2)
    have hv0_lim : Limbs32 v0 := ⟨rfl, fun i hi => by
      match i, hi with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
      | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide⟩
    have hv0_val : montVal v0 = 1 := by decide
    have hinv : ∀ n, n ≤ 512 →
        let st := (List.range' 0 n 1).foldl step (v0, v0)
        Limbs32 st.1 ∧ montVal st.1 = 2 ^ n % bn254Fr ∧ montVal st.1 < bn254Fr ∧
        (256 ≤ n → Limbs32 st.2 ∧ montVal st.2 = 2 ^ 256 % bn254Fr ∧ montVal st.2 < bn254Fr) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [List.range'_zero, List.foldl_nil]
        refine ⟨hv0_lim, ?_, by rw [hv0_val]; decide, fun h => by omega⟩
        rw [hv0_val]; decide
      | succ n ih =>
        intro hn
        have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
          simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
        dsimp only; rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hv_lim, hv_val, hv_lt, hone⟩ := ih (by omega)
        have hadd := mont_addMod_spec Poseidon.modulus _ _ poseidon_modulus_spec.1 hv_lim hv_lim
          (by rw [poseidon_modulus_spec.2.1]; exact hv_lt) (by rw [poseidon_modulus_spec.2.1]; exact hv_lt)
        rw [poseidon_modulus_spec.2.1] at hadd
        have hv1_val : montVal (Mont.addMod Poseidon.modulus ((List.range' 0 n 1).foldl step (v0, v0)).1
            ((List.range' 0 n 1).foldl step (v0, v0)).1) = 2 ^ (n + 1) % bn254Fr := by
          rw [hadd.2.1, hv_val, ← Nat.add_mod, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]
        by_cases h255 : n = 255
        · subst h255
          simp only [step, beq_self_eq_true, ↓reduceIte]
          exact ⟨hadd.1, hv1_val, hadd.2.2, fun _ => ⟨hadd.1, hv1_val, hadd.2.2⟩⟩
        · have hne : ¬ ((n == 255) = true) := by simp [h255]
          simp only [step, ite_eq_right hne]
          exact ⟨hadd.1, hv1_val, hadd.2.2, fun hge => hone (by omega)⟩
    have hr : ([0:512] : Std.Legacy.Range).size = 512 := rfl
    rw [hr]
    obtain ⟨hv_lim, hv_val, hv_lt, hone⟩ := hinv 512 (Nat.le_refl _)
    obtain ⟨ho_lim, ho_val, ho_lt⟩ := hone (by decide)
    exact ⟨ho_lim, ho_val, ho_lt, hv_lim, hv_val, hv_lt⟩
  exact ⟨rfl, hw4, hinv32, hinv64, hdouble.1, hdouble.2.1, hdouble.2.2.1,
         hdouble.2.2.2.1, hdouble.2.2.2.2.1, hdouble.2.2.2.2.2⟩

-- ------------------------------------------------------------------ 4-Word CIOS Mont.mul & Field.leave

private def macStep0 (x y z : UInt64) : UInt64 × UInt64 :=
  let lo := x * y
  let hi := Fast.mulHi x y
  let s := z + lo
  (s, hi + Fast.bit (s < lo))

private def macStep (x y z c : UInt64) : UInt64 × UInt64 :=
  let lo := x * y
  let hi := Fast.mulHi x y
  let s1 := z + lo
  let s2 := s1 + c
  (s2, hi + Fast.bit (s1 < lo) + Fast.bit (s2 < c))

private def addCarry (a b : UInt64) : UInt64 × UInt64 :=
  let s := a + b
  (s, Fast.bit (s < b))

private def mont4Round (a0 a1 a2 a3 m0 m1 m2 m3 inv z0 z1 z2 z3 z4 bi : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (s3, c4) := macStep0 a0 bi z0
  let (s8, c9) := macStep a1 bi z1 c4
  let (s13, c14) := macStep a2 bi z2 c9
  let (s18, c19) := macStep a3 bi z3 c14
  let (s20, c21) := addCarry z4 c19
  let q22 := s3 * inv
  let (_, c26) := macStep0 q22 m0 s3
  let (s30, c31) := macStep q22 m1 s8 c26
  let (s35, c36) := macStep q22 m2 s13 c31
  let (s40, c41) := macStep q22 m3 s18 c36
  let (s42, cb) := addCarry s20 c41
  (s30, s35, s40, s42, c21 + cb)

private def mont4Reduce (m0 m1 m2 m3 r0 r1 r2 r3 c : UInt64) : Mont.Num :=
  let over := c != 0 || (if r3 != m3 then r3 > m3 else if r2 != m2 then r2 > m2 else if r1 != m1 then r1 > m1 else r0 >= m0)
  if over then
    let k0 : UInt64 := if r0 < m0 then 1 else 0
    let k1 : UInt64 := if r1 < m1 || (r1 == m1 && k0 == 1) then 1 else 0
    let k2 : UInt64 := if r2 < m2 || (r2 == m2 && k1 == 1) then 1 else 0
    let d0 := r0 - m0
    let d1 := r1 - m1 - k0
    let d2 := r2 - m2 - k1
    let d3 := r3 - m3 - k2
    #[d0 &&& 0xFFFFFFFF, d0 >>> 32, d1 &&& 0xFFFFFFFF, d1 >>> 32, d2 &&& 0xFFFFFFFF, d2 >>> 32, d3 &&& 0xFFFFFFFF, d3 >>> 32]
  else
    #[r0 &&& 0xFFFFFFFF, r0 >>> 32, r1 &&& 0xFFFFFFFF, r1 >>> 32, r2 &&& 0xFFFFFFFF, r2 >>> 32, r3 &&& 0xFFFFFFFF, r3 >>> 32]

private theorem mont_mul_eq (f : Mont.Field) (a b : Mont.Num) :
    Mont.mul f a b =
      let a0 := a[0]! ||| (a[1]! <<< 32)
      let a1 := a[2]! ||| (a[3]! <<< 32)
      let a2 := a[4]! ||| (a[5]! <<< 32)
      let a3 := a[6]! ||| (a[7]! <<< 32)
      let b0 := b[0]! ||| (b[1]! <<< 32)
      let b1 := b[2]! ||| (b[3]! <<< 32)
      let b2 := b[4]! ||| (b[5]! <<< 32)
      let b3 := b[6]! ||| (b[7]! <<< 32)
      let (z0, z1, z2, z3, z4) := mont4Round a0 a1 a2 a3 f.w0 f.w1 f.w2 f.w3 f.inverse64 0 0 0 0 0 b0
      let (z0, z1, z2, z3, z4) := mont4Round a0 a1 a2 a3 f.w0 f.w1 f.w2 f.w3 f.inverse64 z0 z1 z2 z3 z4 b1
      let (z0, z1, z2, z3, z4) := mont4Round a0 a1 a2 a3 f.w0 f.w1 f.w2 f.w3 f.inverse64 z0 z1 z2 z3 z4 b2
      let (z0, z1, z2, z3, z4) := mont4Round a0 a1 a2 a3 f.w0 f.w1 f.w2 f.w3 f.inverse64 z0 z1 z2 z3 z4 b3
      mont4Reduce f.w0 f.w1 f.w2 f.w3 z0 z1 z2 z3 z4 := rfl

private theorem mont4Round_spec (a0 a1 a2 a3 m0 m1 m2 m3 inv z0 z1 z2 z3 z4 bi : UInt64)
    (hinv : m0 * inv = (0 : UInt64) - 1) (_hz4 : z4.toNat ≤ 1) :
    let (r0, r1, r2, r3, r4) := mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv z0 z1 z2 z3 z4 bi
    ∃ q : UInt64,
      r4.toNat ≤ 2 ∧
      w5Val r0 r1 r2 r3 r4 * 2 ^ 64 =
        w5Val z0 z1 z2 z3 z4 + w4Val a0 a1 a2 a3 * bi.toNat + q.toNat * w4Val m0 m1 m2 m3 := by
  have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
  have h192 : (2 ^ 64 : Nat) * 2 ^ 128 = 2 ^ 192 := by decide
  have h256 : (2 ^ 64 : Nat) * 2 ^ 192 = 2 ^ 256 := by decide
  have hcarry_bound : ∀ (x y z : UInt64),
      (Fast.mulHi x y + Fast.bit (decide (z + x * y < x * y))).toNat =
      (Fast.mulHi x y).toNat + (Fast.bit (decide (z + x * y < x * y))).toNat ∧
      (z + x * y).toNat + (Fast.mulHi x y + Fast.bit (decide (z + x * y < x * y))).toNat * 2 ^ 64 =
      z.toNat + x.toNat * y.toNat := by
    intro x y z
    have hmul := fast_mulHi_spec x y
    have hadd := u64_add_carry_r z (x * y)
    have hxy : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt x.toNat_lt) (Nat.le_sub_one_of_lt y.toNat_lt)
    have hz_lt := z.toNat_lt
    have hcomb : ∀ (s lo hi b xy zv : Nat), xy = lo + hi → s + b = zv + lo → s + (hi + b) = zv + xy := by
      intros; omega
    have hsum : (z + x * y).toNat + ((Fast.mulHi x y).toNat * 2 ^ 64 + (Fast.bit (decide (z + x * y < x * y))).toNat * 2 ^ 64) =
        z.toNat + x.toNat * y.toNat := hcomb _ _ _ _ _ _ hmul hadd
    have hlt_aux : ∀ (s h b xy zv : Nat), xy ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) → zv < 2 ^ 64 →
        s + (h + b) * 2 ^ 64 = zv + xy → h + b < 2 ^ 64 := by intros; omega
    have hlt : (Fast.mulHi x y).toNat + (Fast.bit (decide (z + x * y < x * y))).toNat < 2 ^ 64 := by
      rw [← Nat.add_mul] at hsum
      exact hlt_aux _ _ _ _ _ hxy hz_lt hsum
    have hno : (Fast.mulHi x y + Fast.bit (decide (z + x * y < x * y))).toNat =
        (Fast.mulHi x y).toNat + (Fast.bit (decide (z + x * y < x * y))).toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hlt
    exact ⟨hno, by rw [hno, Nat.add_mul]; exact hsum⟩
  have hlin5 : ∀ (s3 s8 s13 s18 s20 c4 c9 c14 c19 c21 z0' z1' z2' z3' z4' p0 p1 p2 p3 : Nat),
      s3 + c4 = z0' + p0 →
      s8 + c9 = p1 + z1' + c4 →
      s13 + c14 = p2 + z2' + c9 →
      s18 + c19 = p3 + z3' + c14 →
      s20 + c21 = z4' + c19 →
      s3 + s8 + s13 + s18 + s20 + c21 =
      (z0' + z1' + z2' + z3' + z4') + (p0 + p1 + p2 + p3) := by
    intros; omega
  have hlin5_q : ∀ (s30 s35 s40 s42 c21 cb c26 c31 c36 c41 s3 s8 s13 s18 s20 q0 q1 q2 q3 : Nat),
      c26 = s3 + q0 →
      s30 + c31 = q1 + s8 + c26 →
      s35 + c36 = q2 + s13 + c31 →
      s40 + c41 = q3 + s18 + c36 →
      s42 + cb = s20 + c41 →
      s30 + s35 + s40 + s42 + (c21 + cb) =
      (s3 + s8 + s13 + s18 + s20 + c21) + (q0 + q1 + q2 + q3) := by
    intros; omega
  have hmac0_spec : ∀ (x y z : UInt64),
      let p := macStep0 x y z
      p.1 = z + x * y ∧ p.1.toNat + p.2.toNat * 2 ^ 64 = z.toNat + x.toNat * y.toNat := by
    intro x y z; exact ⟨rfl, (hcarry_bound x y z).2⟩
  have hmac_spec : ∀ (x y z c : UInt64),
      let p := macStep x y z c
      p.1.toNat + p.2.toNat * 2 ^ 64 = x.toNat * y.toNat + z.toNat + c.toNat := by
    intro x y z c; exact (u64_mac_spec x y z c).2
  have haddC_spec : ∀ (x y : UInt64),
      let p := addCarry x y
      p.2.toNat ≤ 1 ∧ p.1.toNat + p.2.toNat * 2 ^ 64 = x.toNat + y.toNat := by
    intro x y; refine ⟨by unfold addCarry Fast.bit; dsimp only; split <;> decide, u64_add_carry_r x y⟩
  unfold mont4Round
  -- Step-by-step `rcases` + `dsimp only` reduces each pair in place (ZERO exponential `whnf`!)
  have hs0 := hmac0_spec a0 bi z0
  rcases hm0_eq : macStep0 a0 bi z0 with ⟨s3, c4⟩
  dsimp only
  rw [hm0_eq] at hs0; dsimp only at hs0; obtain ⟨_, hstep1⟩ := hs0
  have hm2 := hmac_spec a1 bi z1 c4
  rcases hm2_eq : macStep a1 bi z1 c4 with ⟨s8, c9⟩
  dsimp only
  rw [hm2_eq] at hm2; dsimp only at hm2
  have hm3 := hmac_spec a2 bi z2 c9
  rcases hm3_eq : macStep a2 bi z2 c9 with ⟨s13, c14⟩
  dsimp only
  rw [hm3_eq] at hm3; dsimp only at hm3
  have hm4 := hmac_spec a3 bi z3 c14
  rcases hm4_eq : macStep a3 bi z3 c14 with ⟨s18, c19⟩
  dsimp only
  rw [hm4_eq] at hm4; dsimp only at hm4
  have ht1 := haddC_spec z4 c19
  rcases ht1_eq : addCarry z4 c19 with ⟨s20, c21⟩
  dsimp only
  rw [ht1_eq] at ht1; dsimp only at ht1; obtain ⟨hc21_le1, htop1⟩ := ht1
  generalize hq_eq : s3 * inv = q
  have hsq0 := hmac0_spec q m0 s3
  rcases hq0_eq : macStep0 q m0 s3 with ⟨s25, c26⟩
  dsimp only
  rw [hq0_eq] at hsq0; dsimp only at hsq0; obtain ⟨hs25_eq, hq0_val⟩ := hsq0
  have hq2 := hmac_spec q m1 s8 c26
  rcases hq2_eq : macStep q m1 s8 c26 with ⟨s30, c31⟩
  dsimp only
  rw [hq2_eq] at hq2; dsimp only at hq2
  have hq3 := hmac_spec q m2 s13 c31
  rcases hq3_eq : macStep q m2 s13 c31 with ⟨s35, c36⟩
  dsimp only
  rw [hq3_eq] at hq3; dsimp only at hq3
  have hq4 := hmac_spec q m3 s18 c36
  rcases hq4_eq : macStep q m3 s18 c36 with ⟨s40, c41⟩
  dsimp only
  rw [hq4_eq] at hq4; dsimp only at hq4
  have ht2 := haddC_spec s20 c41
  rcases ht2_eq : addCarry s20 c41 with ⟨s42, cb⟩
  dsimp only
  rw [ht2_eq] at ht2; dsimp only at ht2; obtain ⟨hbit2_le1, htop2⟩ := ht2
  generalize hc43 : c21 + cb = c43
  have hphase1 :
      s3.toNat + s8.toNat * 2 ^ 64 + s13.toNat * 2 ^ 128 + s18.toNat * 2 ^ 192 +
        s20.toNat * 2 ^ 256 + c21.toNat * (2 ^ 256 * 2 ^ 64) =
      w5Val z0 z1 z2 z3 z4 + w4Val a0 a1 a2 a3 * bi.toNat := by
    unfold w5Val w4Val
    have p2 : s8.toNat * 2 ^ 64 + c9.toNat * 2 ^ 128 =
        (a1.toNat * bi.toNat) * 2 ^ 64 + z1.toNat * 2 ^ 64 + c4.toNat * 2 ^ 64 := by
      have h := congrArg (· * 2 ^ 64) hm2
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc c9.toNat, h128] at h; exact h
    have p3 : s13.toNat * 2 ^ 128 + c14.toNat * 2 ^ 192 =
        (a2.toNat * bi.toNat) * 2 ^ 128 + z2.toNat * 2 ^ 128 + c9.toNat * 2 ^ 128 := by
      have h := congrArg (· * 2 ^ 128) hm3
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc c14.toNat, h192] at h; exact h
    have p4 : s18.toNat * 2 ^ 192 + c19.toNat * 2 ^ 256 =
        (a3.toNat * bi.toNat) * 2 ^ 192 + z3.toNat * 2 ^ 192 + c14.toNat * 2 ^ 192 := by
      have h := congrArg (· * 2 ^ 192) hm4
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc c19.toNat, h256] at h; exact h
    have p5 : s20.toNat * 2 ^ 256 + c21.toNat * (2 ^ 256 * 2 ^ 64) =
        z4.toNat * 2 ^ 256 + c19.toNat * 2 ^ 256 := by
      have h := congrArg (· * 2 ^ 256) htop1
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc c21.toNat, Nat.mul_comm (2 ^ 64) (2 ^ 256)] at h; exact h
    have hall := hlin5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep1 p2 p3 p4 p5
    rw [hall]
    congr 1
    simp only [Nat.add_mul]
    have hsw : ∀ u v w : Nat, u * v * w = u * w * v := fun u v w => by
      rw [Nat.mul_assoc, Nat.mul_comm v w, ← Nat.mul_assoc]
    rw [hsw a1.toNat bi.toNat (2 ^ 64), hsw a2.toNat bi.toNat (2 ^ 128), hsw a3.toNat bi.toNat (2 ^ 192)]
  have hs25_zero : s25 = 0 := by
    rw [hs25_eq]
    have hcomm : (s3 * inv) * m0 = s3 * (m0 * inv) := by
      apply UInt64.eq_of_toBitVec_eq; simp only [UInt64.toBitVec_mul]
      rw [BitVec.mul_assoc, BitVec.mul_comm inv.toBitVec m0.toBitVec]
    rw [← hq_eq, hcomm, hinv]
    apply UInt64.eq_of_toBitVec_eq
    rw [UInt64.toBitVec_add, UInt64.toBitVec_mul, UInt64.toBitVec_sub,
        show (0 : UInt64).toBitVec = 0#64 from rfl,
        show (1 : UInt64).toBitVec = 1#64 from rfl,
        BitVec.mul_sub, BitVec.mul_zero, BitVec.mul_one, BitVec.add_comm, BitVec.sub_add_cancel]
  have hc26_eq : c26.toNat * 2 ^ 64 = s3.toNat + q.toNat * m0.toNat := by
    have h0 : s25.toNat = 0 := by rw [hs25_zero]; rfl
    rw [h0, Nat.zero_add] at hq0_val
    exact hq0_val
  have hc43_nat : c43.toNat = c21.toNat + cb.toNat := by
    rw [← hc43, UInt64.toNat_add]
    have hlt2 : ∀ x y : Nat, x ≤ 1 → y ≤ 1 → x + y < 2 ^ 64 := by intros; omega
    exact Nat.mod_eq_of_lt (hlt2 _ _ hc21_le1 hbit2_le1)
  have hc43_le2 : c43.toNat ≤ 2 := by
    rw [hc43_nat]; exact Nat.add_le_add hc21_le1 hbit2_le1
  refine ⟨q, hc43_le2, ?_⟩
  unfold w5Val w4Val
  have p1 : s30.toNat * 2 ^ 64 + c31.toNat * 2 ^ 128 =
      (q.toNat * m1.toNat) * 2 ^ 64 + s8.toNat * 2 ^ 64 + c26.toNat * 2 ^ 64 := by
    have h := congrArg (· * 2 ^ 64) hq2
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc c31.toNat, h128] at h; exact h
  have p2 : s35.toNat * 2 ^ 128 + c36.toNat * 2 ^ 192 =
      (q.toNat * m2.toNat) * 2 ^ 128 + s13.toNat * 2 ^ 128 + c31.toNat * 2 ^ 128 := by
    have h := congrArg (· * 2 ^ 128) hq3
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc c36.toNat, h192] at h; exact h
  have p3 : s40.toNat * 2 ^ 192 + c41.toNat * 2 ^ 256 =
      (q.toNat * m3.toNat) * 2 ^ 192 + s18.toNat * 2 ^ 192 + c36.toNat * 2 ^ 192 := by
    have h := congrArg (· * 2 ^ 192) hq4
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc c41.toNat, h256] at h; exact h
  have p4 : s42.toNat * 2 ^ 256 + cb.toNat * (2 ^ 256 * 2 ^ 64) =
      s20.toNat * 2 ^ 256 + c41.toNat * 2 ^ 256 := by
    have h := congrArg (· * 2 ^ 256) htop2
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc cb.toNat, Nat.mul_comm (2 ^ 64) (2 ^ 256)] at h; exact h
  have hall := hlin5_q (c21 := c21.toNat * (2 ^ 256 * 2 ^ 64))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc26_eq p1 p2 p3 p4
  have hmul_lhs : (s30.toNat + s35.toNat * 2 ^ 64 + s40.toNat * 2 ^ 128 + s42.toNat * 2 ^ 192 + c43.toNat * 2 ^ 256) * 2 ^ 64 =
      s30.toNat * 2 ^ 64 + s35.toNat * 2 ^ 128 + s40.toNat * 2 ^ 192 + s42.toNat * 2 ^ 256 +
      (c21.toNat * (2 ^ 256 * 2 ^ 64) + cb.toNat * (2 ^ 256 * 2 ^ 64)) := by
    rw [hc43_nat]
    have h192' : (2 ^ 128 : Nat) * 2 ^ 64 = 2 ^ 192 := by decide
    have h256' : (2 ^ 192 : Nat) * 2 ^ 64 = 2 ^ 256 := by decide
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc s35.toNat, h128, Nat.mul_assoc s40.toNat, h192',
        Nat.mul_assoc s42.toNat, h256', Nat.mul_assoc (c21.toNat + cb.toNat), Nat.add_mul c21.toNat cb.toNat]
  rw [hmul_lhs, hall, hphase1]
  unfold w5Val w4Val
  congr 1
  simp only [Nat.mul_add, Nat.mul_assoc]

private theorem mont4Reduce_limbs32 (m0 m1 m2 m3 r0 r1 r2 r3 c : UInt64) :
    Limbs32 (mont4Reduce m0 m1 m2 m3 r0 r1 r2 r3 c) := by
  have hand32 : ∀ x : UInt64, (x &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by
    intro x; change (x.toNat &&& (2 ^ 32 - 1)) < 2 ^ 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hshr32 : ∀ x : UInt64, (x >>> 32).toNat < 2 ^ 32 := by
    intro x; rw [UInt64.toNat_shiftRight]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftRight_eq_div_pow]; have := x.toNat_lt; omega
  unfold mont4Reduce
  dsimp only
  by_cases hov : (c != 0 || (if r3 != m3 then r3 > m3 else if r2 != m2 then r2 > m2 else if r1 != m1 then r1 > m1 else r0 >= m0)) = true
  · rw [ite_eq_left hov]
    refine ⟨rfl, fun i hi => ?_⟩
    match i, hi with
    | 0, _ => exact hand32 _ | 1, _ => exact hshr32 _
    | 2, _ => exact hand32 _ | 3, _ => exact hshr32 _
    | 4, _ => exact hand32 _ | 5, _ => exact hshr32 _
    | 6, _ => exact hand32 _ | 7, _ => exact hshr32 _
  · rw [ite_eq_right hov]
    refine ⟨rfl, fun i hi => ?_⟩
    match i, hi with
    | 0, _ => exact hand32 _ | 1, _ => exact hshr32 _
    | 2, _ => exact hand32 _ | 3, _ => exact hshr32 _
    | 4, _ => exact hand32 _ | 5, _ => exact hshr32 _
    | 6, _ => exact hand32 _ | 7, _ => exact hshr32 _

private theorem mont4Reduce_spec (m0 m1 m2 m3 r0 r1 r2 r3 c : UInt64)
    (hlt2m : w5Val r0 r1 r2 r3 c < 2 * w4Val m0 m1 m2 m3) :
    let out := mont4Reduce m0 m1 m2 m3 r0 r1 r2 r3 c
    Limbs32 out ∧
    montVal out = w5Val r0 r1 r2 r3 c % w4Val m0 m1 m2 m3 ∧
    montVal out < w4Val m0 m1 m2 m3 := by
  refine ⟨mont4Reduce_limbs32 m0 m1 m2 m3 r0 r1 r2 r3 c, ?_⟩
  have hsplit_u64 : ∀ x : UInt64, (x &&& 0xFFFFFFFF).toNat + (x >>> 32).toNat * 2 ^ 32 = x.toNat := by
    intro x
    have h1 : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
      change x.toNat &&& (2 ^ 32 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
    have h2 : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]
      have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
      rw [h32, Nat.shiftRight_eq_div_pow]
    rw [h1, h2, Nat.mul_comm]; exact Nat.mod_add_div x.toNat (2 ^ 32)
  have hpack4 : ∀ x0 x1 x2 x3 : UInt64,
      montVal #[x0 &&& 0xFFFFFFFF, x0 >>> 32, x1 &&& 0xFFFFFFFF, x1 >>> 32,
                x2 &&& 0xFFFFFFFF, x2 >>> 32, x3 &&& 0xFFFFFFFF, x3 >>> 32] = w4Val x0 x1 x2 x3 := by
    intro x0 x1 x2 x3
    unfold montVal w4Val; simp only [montValAux]
    change 0 + (x0 &&& 0xFFFFFFFF).toNat * 1 + (x0 >>> 32).toNat * (2 ^ 32) ^ 1 +
        (x1 &&& 0xFFFFFFFF).toNat * (2 ^ 32) ^ 2 + (x1 >>> 32).toNat * (2 ^ 32) ^ 3 +
        (x2 &&& 0xFFFFFFFF).toNat * (2 ^ 32) ^ 4 + (x2 >>> 32).toNat * (2 ^ 32) ^ 5 +
        (x3 &&& 0xFFFFFFFF).toNat * (2 ^ 32) ^ 6 + (x3 >>> 32).toNat * (2 ^ 32) ^ 7 = _
    have e0 := hsplit_u64 x0; have e1 := hsplit_u64 x1; have e2 := hsplit_u64 x2; have e3 := hsplit_u64 x3
    omega
  have hover_iff :
      (c != 0 || (if r3 != m3 then r3 > m3 else if r2 != m2 then r2 > m2 else if r1 != m1 then r1 > m1 else r0 >= m0)) = true ↔
      w4Val m0 m1 m2 m3 ≤ w5Val r0 r1 r2 r3 c := by
    have hlex : ∀ (B a b al bl : Nat), al < B → bl < B → a ≠ b →
        (b < a ↔ bl + b * B ≤ al + a * B) := by
      intro B a b al bl hal hbl hne
      constructor
      · intro hlt
        have hmul : (b + 1) * B ≤ a * B := Nat.mul_le_mul_right B hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      · intro hle
        by_cases hgt : a < b
        · have hmul : (a + 1) * B ≤ b * B := Nat.mul_le_mul_right B hgt
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        · omega
    have h2_lt : ∀ x0 x1 : UInt64, x0.toNat + x1.toNat * 2 ^ 64 < 2 ^ 128 := by
      intro x0 x1
      have h1 : (x1.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ x1.toNat_lt
      have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
      rw [Nat.add_mul, Nat.one_mul, h128] at h1; have := x0.toNat_lt; omega
    have h3_lt : ∀ x0 x1 x2 : UInt64, x0.toNat + x1.toNat * 2 ^ 64 + x2.toNat * 2 ^ 128 < 2 ^ 192 := by
      intro x0 x1 x2
      have h2 := h2_lt x0 x1
      have h1 : (x2.toNat + 1) * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ x2.toNat_lt
      have h192 : (2 ^ 64 : Nat) * 2 ^ 128 = 2 ^ 192 := by decide
      rw [Nat.add_mul, Nat.one_mul, h192] at h1; omega
    have h4_lt : ∀ x0 x1 x2 x3 : UInt64, w4Val x0 x1 x2 x3 < 2 ^ 256 := by
      intro x0 x1 x2 x3; unfold w4Val
      have h3 := h3_lt x0 x1 x2
      have h1 : (x3.toNat + 1) * 2 ^ 192 ≤ 2 ^ 64 * 2 ^ 192 := Nat.mul_le_mul_right _ x3.toNat_lt
      have h256 : (2 ^ 64 : Nat) * 2 ^ 192 = 2 ^ 256 := by decide
      rw [Nat.add_mul, Nat.one_mul, h256] at h1; omega
    have hbne_self : ∀ x : UInt64, (x != x) = false := fun x => by
      change (!(x == x)) = false
      rw [beq_self_eq_true]; rfl
    have hbne_of_ne : ∀ x y : UInt64, x ≠ y → (x != y) = true := fun x y hxy => by
      change (!(x == y)) = true
      have hbeq : (x == y) = false := by
        cases h : (x == y)
        · rfl
        · exact absurd (eq_of_beq h) hxy
      rw [hbeq]; rfl
    have hadd_le : ∀ (a b d : Nat), a ≤ b ↔ a + d ≤ b + d := by intros; omega
    by_cases hc : c = 0
    · subst hc; unfold w5Val
      rw [hbne_self, Bool.false_or, UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero]
      unfold w4Val
      by_cases h3 : r3 = m3
      · subst h3; rw [hbne_self, ite_eq_right (by decide)]
        by_cases h2 : r2 = m2
        · subst h2; rw [hbne_self, ite_eq_right (by decide)]
          by_cases h1 : r1 = m1
          · subst h1; rw [hbne_self, ite_eq_right (by decide), decide_eq_true_eq]
            show m0.toNat ≤ r0.toNat ↔ _
            rw [← hadd_le, ← hadd_le, ← hadd_le]
          · rw [ite_eq_left (hbne_of_ne r1 m1 h1), decide_eq_true_eq]
            have hne : r1.toNat ≠ m1.toNat := fun heq => h1 (by apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact heq)
            show m1.toNat < r1.toNat ↔ _
            rw [← hadd_le, ← hadd_le]
            exact hlex (2 ^ 64) r1.toNat m1.toNat r0.toNat m0.toNat r0.toNat_lt m0.toNat_lt hne
        · rw [ite_eq_left (hbne_of_ne r2 m2 h2), decide_eq_true_eq]
          have hne : r2.toNat ≠ m2.toNat := fun heq => h2 (by apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact heq)
          show m2.toNat < r2.toNat ↔ _
          rw [← hadd_le]
          exact hlex (2 ^ 128) r2.toNat m2.toNat (r0.toNat + r1.toNat * 2 ^ 64) (m0.toNat + m1.toNat * 2 ^ 64) (h2_lt r0 r1) (h2_lt m0 m1) hne
      · rw [ite_eq_left (hbne_of_ne r3 m3 h3), decide_eq_true_eq]
        have hne : r3.toNat ≠ m3.toNat := fun heq => h3 (by apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact heq)
        show m3.toNat < r3.toNat ↔ _
        exact hlex (2 ^ 192) r3.toNat m3.toNat (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128)
          (m0.toNat + m1.toNat * 2 ^ 64 + m2.toNat * 2 ^ 128) (h3_lt r0 r1 r2) (h3_lt m0 m1 m2) hne
    · rw [hbne_of_ne c 0 hc, Bool.true_or]
      have hc_pos : 1 ≤ c.toNat := by
        by_cases h0 : c.toNat = 0
        · exfalso; apply hc; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
        · omega
      have hm_lt := h4_lt m0 m1 m2 m3
      have hmul : 2 ^ 256 ≤ c.toNat * 2 ^ 256 := by
        have := Nat.mul_le_mul_right (2 ^ 256) hc_pos; simpa using this
      exact ⟨fun _ => by
        unfold w5Val
        exact Nat.le_trans (Nat.le_of_lt hm_lt) (Nat.le_trans hmul (Nat.le_add_left _ _)), fun _ => rfl⟩
  unfold mont4Reduce
  dsimp only
  by_cases hov : (c != 0 || (if r3 != m3 then r3 > m3 else if r2 != m2 then r2 > m2 else if r1 != m1 then r1 > m1 else r0 >= m0)) = true
  · rw [ite_eq_left hov, hpack4]
    have hge := hover_iff.mp hov
    have hsub_u64 : ∀ (x y : UInt64) (b : Nat), b ≤ 1 →
        let bor : UInt64 := if (decide (x < y) || (x == y && (b == 1))) = true then 1 else 0
        (x - y - b.toUInt64).toNat + y.toNat + b = x.toNat + bor.toNat * 2 ^ 64 := by
      intro x y b hb
      have hx := x.toNat_lt; have hy := y.toNat_lt
      have hb_nat : b.toUInt64.toNat = b := Nat.mod_eq_of_lt (by omega)
      by_cases hlt : x.toNat < y.toNat + b
      · have hcond : (decide (x < y) || (x == y && (b == 1))) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          by_cases hxy : x.toNat < y.toNat
          · exact Or.inl hxy
          · right; refine ⟨?_, by omega⟩
            apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; change x.toNat = y.toNat; omega
        dsimp only; rw [ite_eq_left hcond]
        have hd1 : (x - y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 := UInt64.toNat_sub x y
        have hd2 : (x - y - b.toUInt64).toNat = (2 ^ 64 - b + (x - y).toNat) % 2 ^ 64 := by
          rw [UInt64.toNat_sub, hb_nat]
        by_cases hxy : x.toNat < y.toNat
        · rw [Nat.mod_eq_of_lt (by omega)] at hd1
          rw [hd1] at hd2
          by_cases hb0 : b = 0
          · subst hb0; rw [Nat.sub_zero, Nat.add_comm (2 ^ 64), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd2
            rw [hd2]; change _ = x.toNat + 1 * 2 ^ 64; omega
          · have hb1 : b = 1 := by omega
            subst hb1
            have : 2 ^ 64 - 1 + (2 ^ 64 - y.toNat + x.toNat) = (2 ^ 64 - y.toNat + x.toNat - 1) + 2 ^ 64 := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd2
            rw [hd2]; change _ = x.toNat + 1 * 2 ^ 64; omega
        · have heq : x.toNat = y.toNat ∧ b = 1 := by omega
          rcases heq with ⟨hxy', hb1⟩
          subst hb1
          have : 2 ^ 64 - y.toNat + x.toNat = 2 ^ 64 := by omega
          rw [this, Nat.mod_self] at hd1
          rw [hd1, Nat.add_zero, Nat.mod_eq_of_lt (by decide)] at hd2
          rw [hd2]; change _ = x.toNat + 1 * 2 ^ 64; omega
      · have hcond : ¬ ((decide (x < y) || (x == y && (b == 1))) = true) := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
          refine ⟨fun h => by have : x.toNat < y.toNat := h; omega, fun ⟨heq, hb1⟩ => by
            have : x.toNat = y.toNat := congrArg UInt64.toNat heq; omega⟩
        dsimp only; rw [ite_eq_right hcond]
        have h1 : (x - y).toNat = x.toNat - y.toNat := UInt64.toNat_sub_of_le x y (by show y.toNat ≤ x.toNat; omega)
        have h2 : (x - y - b.toUInt64).toNat = (x - y).toNat - b := by
          rw [UInt64.toNat_sub_of_le (x - y) b.toUInt64 (by show b.toUInt64.toNat ≤ (x - y).toNat; omega), hb_nat]
        rw [h2, h1]; change _ = x.toNat + 0 * 2 ^ 64; omega
    let k0 : UInt64 := if r0 < m0 then 1 else 0
    let k1 : UInt64 := if (decide (r1 < m1) || (r1 == m1 && (k0 == 1))) = true then 1 else 0
    let k2 : UInt64 := if (decide (r2 < m2) || (r2 == m2 && (k1 == 1))) = true then 1 else 0
    have hk0_le1 : k0.toNat ≤ 1 := by unfold k0; split <;> decide
    have hk1_le1 : k1.toNat ≤ 1 := by unfold k1; split <;> decide
    have hk2_le1 : k2.toNat ≤ 1 := by unfold k2; split <;> decide
    have he0 : (r0 - m0).toNat + m0.toNat = r0.toNat + k0.toNat * 2 ^ 64 := by
      have h := hsub_u64 r0 m0 0 (by decide)
      have hsub0 : r0 - m0 - (0 : Nat).toUInt64 = r0 - m0 := by
        apply UInt64.eq_of_toBitVec_eq; rw [UInt64.toBitVec_sub]; exact BitVec.sub_zero _
      rw [hsub0, Nat.add_zero] at h
      simpa [k0] using h
    have he1 : (r1 - m1 - k0).toNat + m1.toNat + k0.toNat = r1.toNat + k1.toNat * 2 ^ 64 := by
      have h := hsub_u64 r1 m1 k0.toNat hk0_le1
      have hk0_to : k0.toNat.toUInt64 = k0 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact Nat.mod_eq_of_lt k0.toNat_lt
      have hk0_beq : (k0.toNat == 1) = (k0 == 1) := by unfold k0; split <;> decide
      rw [hk0_to, hk0_beq] at h; exact h
    have he2 : (r2 - m2 - k1).toNat + m2.toNat + k1.toNat = r2.toNat + k2.toNat * 2 ^ 64 := by
      have h := hsub_u64 r2 m2 k1.toNat hk1_le1
      have hk1_to : k1.toNat.toUInt64 = k1 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact Nat.mod_eq_of_lt k1.toNat_lt
      have hk1_beq : (k1.toNat == 1) = (k1 == 1) := by unfold k1; split <;> decide
      rw [hk1_to, hk1_beq] at h; exact h
    have he3 : (r3 - m3 - k2).toNat + m3.toNat + k2.toNat =
        r3.toNat + (if (decide (r3 < m3) || (r3 == m3 && (k2.toNat == 1))) = true then (1 : UInt64) else 0).toNat * 2 ^ 64 := by
      have h := hsub_u64 r3 m3 k2.toNat hk2_le1
      have hk2_to : k2.toNat.toUInt64 = k2 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact Nat.mod_eq_of_lt k2.toNat_lt
      rw [hk2_to] at h; exact h
    let k3 : UInt64 := if (decide (r3 < m3) || (r3 == m3 && (k2.toNat == 1))) = true then 1 else 0
    have hk3_le1 : k3.toNat ≤ 1 := by unfold k3; split <;> decide
    have hsum4 : w4Val (r0 - m0) (r1 - m1 - k0) (r2 - m2 - k1) (r3 - m3 - k2) + w4Val m0 m1 m2 m3 =
        w4Val r0 r1 r2 r3 + k3.toNat * 2 ^ 256 := by
      unfold w4Val
      have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
      have h192 : (2 ^ 64 : Nat) * 2 ^ 128 = 2 ^ 192 := by decide
      have h256 : (2 ^ 64 : Nat) * 2 ^ 192 = 2 ^ 256 := by decide
      have p1 := congrArg (· * 2 ^ 64) he1
      have p2 := congrArg (· * 2 ^ 128) he2
      have p3 := congrArg (· * 2 ^ 192) he3
      simp only [Nat.add_mul, Nat.mul_assoc, h128, h192, h256] at p1 p2 p3
      have hlin4 : ∀ (d0 d1 d2 d3 m0' m1' m2' m3' r0' r1' r2' r3' t0 t1 t2 t3 : Nat),
          d0 + m0' = r0' + t0 →
          d1 + m1' + t0 = r1' + t1 →
          d2 + m2' + t1 = r2' + t2 →
          d3 + m3' + t2 = r3' + t3 →
          (d0 + d1 + d2 + d3) + (m0' + m1' + m2' + m3') = (r0' + r1' + r2' + r3') + t3 := by intros; omega
      exact hlin4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he0 p1 p2 p3
    have hlt_w4 : w4Val (r0 - m0) (r1 - m1 - k0) (r2 - m2 - k1) (r3 - m3 - k2) < 2 ^ 256 := by
      unfold w4Val; have := (r0 - m0).toNat_lt; have := (r1 - m1 - k0).toNat_lt
      have := (r2 - m2 - k1).toNat_lt; have := (r3 - m3 - k2).toNat_lt; omega
    have hm_lt256 : w4Val m0 m1 m2 m3 < 2 ^ 256 := by
      unfold w4Val; have := m0.toNat_lt; have := m1.toNat_lt; have := m2.toNat_lt; have := m3.toNat_lt; omega
    have hr_lt256 : w4Val r0 r1 r2 r3 < 2 ^ 256 := by
      unfold w4Val; have := r0.toNat_lt; have := r1.toNat_lt; have := r2.toNat_lt; have := r3.toNat_lt; omega
    have hk3_eq_c : k3.toNat = c.toNat := by
      unfold w5Val at hge hlt2m
      have hc_le1 : c.toNat ≤ 1 := by omega
      by_cases hlt_rm : w4Val r0 r1 r2 r3 < w4Val m0 m1 m2 m3
      · have hc1 : c.toNat = 1 := by omega
        have hk1' : k3.toNat = 1 := by omega
        omega
      · have hc0 : c.toNat = 0 := by omega
        have hk0' : k3.toNat = 0 := by omega
        omega
    have hexact : w4Val (r0 - m0) (r1 - m1 - k0) (r2 - m2 - k1) (r3 - m3 - k2) =
        w5Val r0 r1 r2 r3 c - w4Val m0 m1 m2 m3 := by
      unfold w5Val; rw [← hk3_eq_c]; omega
    refine ⟨?_, by rw [hexact]; omega⟩
    rw [hexact, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hov, hpack4]
    have hlt_m : w5Val r0 r1 r2 r3 c < w4Val m0 m1 m2 m3 := by
      have hnot : ¬ (w4Val m0 m1 m2 m3 ≤ w5Val r0 r1 r2 r3 c) := fun h => hov (hover_iff.mpr h)
      omega
    have hc0 : c.toNat = 0 := by
      unfold w5Val at hlt_m
      have hm_lt256 : w4Val m0 m1 m2 m3 < 2 ^ 256 := by
        unfold w4Val; have := m0.toNat_lt; have := m1.toNat_lt; have := m2.toNat_lt; have := m3.toNat_lt; omega
      omega
    have hweq : w4Val r0 r1 r2 r3 = w5Val r0 r1 r2 r3 c := by
      unfold w5Val; rw [hc0, Nat.zero_mul, Nat.add_zero]
    rw [hweq, Nat.mod_eq_of_lt hlt_m]
    exact ⟨rfl, hlt_m⟩

/-- `Mont.mul` ALWAYS outputs 8 limbs `< 2^32` for EVERY field `f` and inputs `a, b`. -/
theorem poseidon_mul_limbs32 (f : Mont.Field) (a b : Mont.Num) : Limbs32 (Mont.mul f a b) := by
  rw [mont_mul_eq]; exact mont4Reduce_limbs32 _ _ _ _ _ _ _ _ _

/-- **UNCONDITIONAL canonicality of `Poseidon.field.leave`**:
for EVERY `a : Mont.Num` (with NO preconditions on `a` whatsoever!), `Poseidon.field.leave a`
has 8 limbs `< 2^32`, satisfies `montVal (Poseidon.field.leave a) < bn254Fr`, AND satisfies
`(montVal (Poseidon.field.leave a) * 2^256) % bn254Fr = mont4WordsVal a % bn254Fr`! -/
theorem poseidon_leave_canonical (a : Mont.Num) :
    Limbs32 (Poseidon.field.leave a) ∧
    montVal (Poseidon.field.leave a) < bn254Fr ∧
    (montVal (Poseidon.field.leave a) * 2 ^ 256) % bn254Fr = mont4WordsVal a % bn254Fr := by
  unfold Mont.Field.leave
  rw [mont_mul_eq]
  obtain ⟨_, hw4, _, hinv64, _, _, _, _, _, _⟩ := poseidon_field_invariants
  have hb0 : (#[(1 : UInt64), 0, 0, 0, 0, 0, 0, 0][0]! ||| (#[(1 : UInt64), 0, 0, 0, 0, 0, 0, 0][1]! <<< 32)) = 1 := by decide
  have hb1 : (#[(1 : UInt64), 0, 0, 0, 0, 0, 0, 0][2]! ||| (#[(1 : UInt64), 0, 0, 0, 0, 0, 0, 0][3]! <<< 32)) = 0 := by decide
  have hb2 : (#[(1 : UInt64), 0, 0, 0, 0, 0, 0, 0][4]! ||| (#[(1 : UInt64), 0, 0, 0, 0, 0, 0, 0][5]! <<< 32)) = 0 := by decide
  have hb3 : (#[(1 : UInt64), 0, 0, 0, 0, 0, 0, 0][6]! ||| (#[(1 : UInt64), 0, 0, 0, 0, 0, 0, 0][7]! <<< 32)) = 0 := by decide
  dsimp only
  rw [hb0, hb1, hb2, hb3]
  generalize ha0 : a[0]! ||| (a[1]! <<< 32) = a0
  generalize ha1 : a[2]! ||| (a[3]! <<< 32) = a1
  generalize ha2 : a[4]! ||| (a[5]! <<< 32) = a2
  generalize ha3 : a[6]! ||| (a[7]! <<< 32) = a3
  have ha_eq_w4 : mont4WordsVal a = w4Val a0 a1 a2 a3 := by
    unfold mont4WordsVal; rw [ha0, ha1, ha2, ha3]
  rw [ha_eq_w4]
  generalize hm0 : Poseidon.field.w0 = m0
  generalize hm1 : Poseidon.field.w1 = m1
  generalize hm2 : Poseidon.field.w2 = m2
  generalize hm3 : Poseidon.field.w3 = m3
  generalize hinv_eq : Poseidon.field.inverse64 = inv
  rw [hm0, hm1, hm2, hm3] at hw4
  rw [hm0, hinv_eq] at hinv64
  have ha_lt : w4Val a0 a1 a2 a3 < 2 ^ 256 := by
    unfold w4Val; have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt; omega
  have hM_lt : bn254Fr < 2 ^ 254 := poseidon_modulus_spec.2.2.2.2
  have hM_gt : 2 ^ 253 < bn254Fr := poseidon_modulus_spec.2.2.2.1
  have hstep_m : (2 ^ 64 - 1) * bn254Fr + bn254Fr = 2 ^ 64 * bn254Fr := by
    rw [← Nat.succ_mul (2 ^ 64 - 1) bn254Fr]
  -- Abstract each round into opaque tuple variables so `whnf` NEVER expands `mont4Round`!
  have hr0_spec := mont4Round_spec a0 a1 a2 a3 m0 m1 m2 m3 inv 0 0 0 0 0 1 hinv64 (by decide)
  rcases hz1 : mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv 0 0 0 0 0 1 with ⟨z10, z11, z12, z13, z14⟩
  rw [hz1] at hr0_spec
  obtain ⟨q0, _, hr0⟩ := hr0_spec
  have h0_zero : w5Val 0 0 0 0 0 = 0 := by decide
  rw [h0_zero, Nat.zero_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mul_one, hw4] at hr0
  have hz1_lt : w5Val z10 z11 z12 z13 z14 < 2 ^ 192 + bn254Fr := by
    have hq0 := q0.toNat_lt
    have hmul : q0.toNat * bn254Fr ≤ (2 ^ 64 - 1) * bn254Fr := Nat.mul_le_mul_right _ (by omega)
    have h256 : 2 ^ 256 = 2 ^ 192 * 2 ^ 64 := by decide
    have hmul_eq : (2 ^ 192 + bn254Fr) * 2 ^ 64 = 2 ^ 256 + 2 ^ 64 * bn254Fr := by
      rw [Nat.add_mul, h256, Nat.mul_comm bn254Fr]
    have hlt_mul : w5Val z10 z11 z12 z13 z14 * 2 ^ 64 < (2 ^ 192 + bn254Fr) * 2 ^ 64 := by
      rw [hr0, hmul_eq]; omega
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hz1_c : z14.toNat ≤ 1 := by unfold w5Val at hz1_lt; omega
  -- Round 1 (`bi = 0`)
  have hr1_spec := mont4Round_spec a0 a1 a2 a3 m0 m1 m2 m3 inv z10 z11 z12 z13 z14 0 hinv64 hz1_c
  rcases hz2 : mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv z10 z11 z12 z13 z14 0 with ⟨z20, z21, z22, z23, z24⟩
  rw [hz2] at hr1_spec
  obtain ⟨q1, _, hr1⟩ := hr1_spec
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, hw4] at hr1
  have hz2_lt : w5Val z20 z21 z22 z23 z24 < 2 ^ 128 + bn254Fr := by
    have hq1 := q1.toNat_lt
    have hmul : q1.toNat * bn254Fr ≤ (2 ^ 64 - 1) * bn254Fr := Nat.mul_le_mul_right _ (by omega)
    have h192 : 2 ^ 192 = 2 ^ 128 * 2 ^ 64 := by decide
    have hmul_eq : (2 ^ 128 + bn254Fr) * 2 ^ 64 = 2 ^ 192 + 2 ^ 64 * bn254Fr := by
      rw [Nat.add_mul, h192, Nat.mul_comm bn254Fr]
    have hlt_mul : w5Val z20 z21 z22 z23 z24 * 2 ^ 64 < (2 ^ 128 + bn254Fr) * 2 ^ 64 := by
      rw [hr1, hmul_eq]; omega
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hz2_c : z24.toNat ≤ 1 := by unfold w5Val at hz2_lt; omega
  -- Round 2 (`bi = 0`)
  have hr2_spec := mont4Round_spec a0 a1 a2 a3 m0 m1 m2 m3 inv z20 z21 z22 z23 z24 0 hinv64 hz2_c
  rcases hz3 : mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv z20 z21 z22 z23 z24 0 with ⟨z30, z31, z32, z33, z34⟩
  rw [hz3] at hr2_spec
  obtain ⟨q2, _, hr2⟩ := hr2_spec
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, hw4] at hr2
  have hz3_lt : w5Val z30 z31 z32 z33 z34 < 2 ^ 64 + bn254Fr := by
    have hq2 := q2.toNat_lt
    have hmul : q2.toNat * bn254Fr ≤ (2 ^ 64 - 1) * bn254Fr := Nat.mul_le_mul_right _ (by omega)
    have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
    have hmul_eq : (2 ^ 64 + bn254Fr) * 2 ^ 64 = 2 ^ 128 + 2 ^ 64 * bn254Fr := by
      rw [Nat.add_mul, h128, Nat.mul_comm bn254Fr]
    have hlt_mul : w5Val z30 z31 z32 z33 z34 * 2 ^ 64 < (2 ^ 64 + bn254Fr) * 2 ^ 64 := by
      rw [hr2, hmul_eq]; omega
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hz3_c : z34.toNat ≤ 1 := by unfold w5Val at hz3_lt; omega
  -- Round 3 (`bi = 0`)
  have hr3_spec := mont4Round_spec a0 a1 a2 a3 m0 m1 m2 m3 inv z30 z31 z32 z33 z34 0 hinv64 hz3_c
  rcases hz4 : mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv z30 z31 z32 z33 z34 0 with ⟨z40, z41, z42, z43, z44⟩
  rw [hz4] at hr3_spec
  obtain ⟨q3, _, hr3⟩ := hr3_spec
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, hw4] at hr3
  have hz4_lt : w5Val z40 z41 z42 z43 z44 < 2 * bn254Fr := by
    have hq3 := q3.toNat_lt
    have hmul : q3.toNat * bn254Fr ≤ (2 ^ 64 - 1) * bn254Fr := Nat.mul_le_mul_right _ (by omega)
    have hlt_mul : w5Val z40 z41 z42 z43 z44 * 2 ^ 64 < (1 + bn254Fr) * 2 ^ 64 := by
      rw [hr3, Nat.add_mul, Nat.one_mul, Nat.mul_comm bn254Fr]; omega
    have := Nat.lt_of_mul_lt_mul_right hlt_mul
    omega
  -- Final conditional subtraction gives `< bn254Fr` AND exact congruence mod `bn254Fr`!
  obtain ⟨hlim, hmod, hlt⟩ := mont4Reduce_spec m0 m1 m2 m3 z40 z41 z42 z43 z44 (by rw [hw4]; exact hz4_lt)
  rw [hw4] at hmod hlt
  refine ⟨hlim, hlt, ?_⟩
  rw [hmod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h256 : 2 ^ 256 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by decide
  rw [h256, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hmod_step : ∀ x y q k : Nat, x * 2 ^ 64 = y + q * bn254Fr → (x * 2 ^ 64 * k) % bn254Fr = (y * k) % bn254Fr := by
    intro x y q k heq
    rw [heq, Nat.add_mul, Nat.mul_assoc q, Nat.mul_comm bn254Fr, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  have s3 := hmod_step _ _ q3.toNat (2 ^ 64 * 2 ^ 64 * 2 ^ 64) hr3
  have s2 := hmod_step _ _ q2.toNat (2 ^ 64 * 2 ^ 64) hr2
  have s1 := hmod_step _ _ q1.toNat (2 ^ 64) hr1
  have s0 : (w5Val z10 z11 z12 z13 z14 * 2 ^ 64) % bn254Fr = w4Val a0 a1 a2 a3 % bn254Fr := by
    rw [hr0, Nat.add_mul_mod_self_right]
  calc (w5Val z40 z41 z42 z43 z44 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64) % bn254Fr
      = (w5Val z40 z41 z42 z43 z44 * 2 ^ 64 * (2 ^ 64 * 2 ^ 64 * 2 ^ 64)) % bn254Fr := by
        simp only [Nat.mul_assoc]
    _ = (w5Val z30 z31 z32 z33 z34 * (2 ^ 64 * 2 ^ 64 * 2 ^ 64)) % bn254Fr := s3
    _ = (w5Val z30 z31 z32 z33 z34 * 2 ^ 64 * (2 ^ 64 * 2 ^ 64)) % bn254Fr := by
        simp only [Nat.mul_assoc]
    _ = (w5Val z20 z21 z22 z23 z24 * (2 ^ 64 * 2 ^ 64)) % bn254Fr := s2
    _ = (w5Val z20 z21 z22 z23 z24 * 2 ^ 64 * 2 ^ 64) % bn254Fr := by
        simp only [Nat.mul_assoc]
    _ = (w5Val z10 z11 z12 z13 z14 * 2 ^ 64) % bn254Fr := s1
    _ = w4Val a0 a1 a2 a3 % bn254Fr := s0

/-- Exact CIOS Montgomery multiplication range soundness & congruence for `Poseidon.field`:
for `Limbs32 a, b` with `montVal a < bn254Fr`, `Mont.mul Poseidon.field a b` produces
a canonical 8-limb number `< bn254Fr` satisfying `(res * 2^256) % r = (a * b) % r`! -/
theorem poseidon_mul_spec (a b : Mont.Num) (ha : Limbs32 a) (hb : Limbs32 b)
    (ha_lt : montVal a < bn254Fr) :
    Limbs32 (Mont.mul Poseidon.field a b) ∧
    montVal (Mont.mul Poseidon.field a b) < bn254Fr ∧
    (montVal (Mont.mul Poseidon.field a b) * 2 ^ 256) % bn254Fr = (montVal a * montVal b) % bn254Fr := by
  rw [mont_mul_eq]
  dsimp only
  obtain ⟨_, hw4, _, hinv64, _, _, _, _, _, _⟩ := poseidon_field_invariants
  have ha_eq0 := mont4WordsVal_eq_montVal a ha
  have hb_eq0 := mont4WordsVal_eq_montVal b hb
  unfold mont4WordsVal at ha_eq0 hb_eq0
  generalize ha0 : a[0]! ||| (a[1]! <<< 32) = a0
  generalize ha1 : a[2]! ||| (a[3]! <<< 32) = a1
  generalize ha2 : a[4]! ||| (a[5]! <<< 32) = a2
  generalize ha3 : a[6]! ||| (a[7]! <<< 32) = a3
  generalize hb0 : b[0]! ||| (b[1]! <<< 32) = b0
  generalize hb1 : b[2]! ||| (b[3]! <<< 32) = b1
  generalize hb2 : b[4]! ||| (b[5]! <<< 32) = b2
  generalize hb3 : b[6]! ||| (b[7]! <<< 32) = b3
  generalize hm0 : Poseidon.field.w0 = m0
  generalize hm1 : Poseidon.field.w1 = m1
  generalize hm2 : Poseidon.field.w2 = m2
  generalize hm3 : Poseidon.field.w3 = m3
  generalize hinv_eq : Poseidon.field.inverse64 = inv
  rw [ha0, ha1, ha2, ha3] at ha_eq0
  rw [hb0, hb1, hb2, hb3] at hb_eq0
  rw [hm0, hm1, hm2, hm3] at hw4
  rw [hm0, hinv_eq] at hinv64
  have hM_lt : bn254Fr < 2 ^ 254 := poseidon_modulus_spec.2.2.2.2
  have hM_pos : 0 < bn254Fr := by decide
  have hcios : ∀ (z0 z1 z2 z3 z4 bi : UInt64),
      w5Val z0 z1 z2 z3 z4 < 2 * bn254Fr →
      let z' := mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv z0 z1 z2 z3 z4 bi
      ∃ q : UInt64,
        w5Val z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 < 2 * bn254Fr ∧
        w5Val z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 * 2 ^ 64 =
          w5Val z0 z1 z2 z3 z4 + montVal a * bi.toNat + q.toNat * bn254Fr := by
    intro z0 z1 z2 z3 z4 bi hz_lt
    have hz4 : z4.toNat ≤ 1 := by unfold w5Val at hz_lt; omega
    have hsp := mont4Round_spec a0 a1 a2 a3 m0 m1 m2 m3 inv z0 z1 z2 z3 z4 bi hinv64 hz4
    rcases hr : mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv z0 z1 z2 z3 z4 bi with ⟨r0, r1, r2, r3, r4⟩
    rw [hr] at hsp
    obtain ⟨q, _, hreq⟩ := hsp
    rw [ha_eq0, hw4] at hreq
    refine ⟨q, ?_, hreq⟩
    have hbi := bi.toNat_lt; have hq := q.toNat_lt
    have h1 : montVal a * bi.toNat ≤ (bn254Fr - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : q.toNat * bn254Fr ≤ (2 ^ 64 - 1) * bn254Fr := Nat.mul_le_mul_right _ (by omega)
    have hfact : (2 * bn254Fr - 1) + (bn254Fr - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) * bn254Fr =
        (2 * bn254Fr - 1) * 2 ^ 64 := by
      rw [Nat.mul_comm (2 ^ 64 - 1) bn254Fr, Nat.add_assoc, ← Nat.add_mul (bn254Fr - 1) bn254Fr,
          show bn254Fr - 1 + bn254Fr = 2 * bn254Fr - 1 by omega]
      calc (2 * bn254Fr - 1) + (2 * bn254Fr - 1) * (2 ^ 64 - 1)
          = (2 * bn254Fr - 1) * (1 + (2 ^ 64 - 1)) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (2 * bn254Fr - 1) * 2 ^ 64 := rfl
    have hlt_mul : w5Val r0 r1 r2 r3 r4 * 2 ^ 64 < (2 * bn254Fr) * 2 ^ 64 := by
      rw [hreq]
      have hlt' : (2 * bn254Fr - 1) * 2 ^ 64 < (2 * bn254Fr) * 2 ^ 64 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hs0 := hcios 0 0 0 0 0 b0 (by change 0 < 2 * bn254Fr; omega)
  rcases hz1 : mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv 0 0 0 0 0 b0 with ⟨z10, z11, z12, z13, z14⟩
  rw [hz1] at hs0; obtain ⟨q0, hz1_lt, hr0⟩ := hs0
  have hs1 := hcios z10 z11 z12 z13 z14 b1 hz1_lt
  rcases hz2 : mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv z10 z11 z12 z13 z14 b1 with ⟨z20, z21, z22, z23, z24⟩
  rw [hz2] at hs1; obtain ⟨q1, hz2_lt, hr1⟩ := hs1
  have hs2 := hcios z20 z21 z22 z23 z24 b2 hz2_lt
  rcases hz3 : mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv z20 z21 z22 z23 z24 b2 with ⟨z30, z31, z32, z33, z34⟩
  rw [hz3] at hs2; obtain ⟨q2, hz3_lt, hr2⟩ := hs2
  have hs3 := hcios z30 z31 z32 z33 z34 b3 hz3_lt
  rcases hz4 : mont4Round a0 a1 a2 a3 m0 m1 m2 m3 inv z30 z31 z32 z33 z34 b3 with ⟨z40, z41, z42, z43, z44⟩
  rw [hz4] at hs3; obtain ⟨q3, hz4_lt, hr3⟩ := hs3
  obtain ⟨hlim, hmod, hlt⟩ := mont4Reduce_spec m0 m1 m2 m3 z40 z41 z42 z43 z44 (by rw [hw4]; exact hz4_lt)
  rw [hw4] at hmod hlt
  refine ⟨hlim, hlt, ?_⟩
  rw [hmod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hsum_all :
      w5Val z40 z41 z42 z43 z44 * 2 ^ 256 =
      montVal a * montVal b +
        (q0.toNat + q1.toNat * 2 ^ 64 + q2.toNat * 2 ^ 128 + q3.toNat * 2 ^ 192) * bn254Fr := by
    have h0 : w5Val 0 0 0 0 0 = 0 := by decide
    rw [h0, Nat.zero_add] at hr0
    rw [← hb_eq0]; unfold w4Val
    have h128 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
    have h192 : (2 ^ 64 : Nat) * 2 ^ 128 = 2 ^ 192 := by decide
    have h256 : (2 ^ 64 : Nat) * 2 ^ 192 = 2 ^ 256 := by decide
    have p3 := congrArg (· * 2 ^ 192) hr3
    have p2 := congrArg (· * 2 ^ 128) hr2
    have p1 := congrArg (· * 2 ^ 64) hr1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, h128, h192, h256] at p3 p2 p1 ⊢
    rw [Nat.mul_comm bn254Fr (2 ^ 64)] at p1
    rw [Nat.mul_comm bn254Fr (2 ^ 128)] at p2
    rw [Nat.mul_comm bn254Fr (2 ^ 192)] at p3
    have hch : ∀ (Z1 Z2 Z3 Z4 A0 A1 A2 A3 Q0 Q1 Q2 Q3 : Nat),
        Z1 = A0 + Q0 → Z2 = Z1 + A1 + Q1 → Z3 = Z2 + A2 + Q2 → Z4 = Z3 + A3 + Q3 →
        Z4 = A0 + A1 + A2 + A3 + (Q0 + Q1 + Q2 + Q3) := by intros; omega
    exact hch _ _ _ _ _ _ _ _ _ _ _ _ hr0 p1 p2 p3
  rw [hsum_all, Nat.add_mul_mod_self_right]

/-- Soundness of Poseidon's 5th-power S-box (`x ↦ x^5` in Montgomery form): preserves `Limbs32`,
canonicality `< bn254Fr`, and exact Montgomery congruence `(fifth(x) * (2^256)^4) % r = x^5 % r`. -/
theorem poseidon_fifth_spec (x : Mont.Num) (hx : Limbs32 x) (hx_lt : montVal x < bn254Fr) :
    Limbs32 (Poseidon.fifth Poseidon.field x) ∧
    montVal (Poseidon.fifth Poseidon.field x) < bn254Fr ∧
    (montVal (Poseidon.fifth Poseidon.field x) * (2 ^ 256) ^ 4) % bn254Fr = (montVal x ^ 5) % bn254Fr := by
  unfold Poseidon.fifth
  dsimp only
  obtain ⟨h2_lim, h2_lt, h2_mod⟩ := poseidon_mul_spec x x hx hx hx_lt
  generalize hx2 : Mont.mul Poseidon.field x x = x2
  rw [hx2] at h2_lim h2_lt h2_mod
  obtain ⟨h4_lim, h4_lt, h4_mod⟩ := poseidon_mul_spec x2 x2 h2_lim h2_lim h2_lt
  generalize hx4 : Mont.mul Poseidon.field x2 x2 = x4
  rw [hx4] at h4_lim h4_lt h4_mod
  obtain ⟨h5_lim, h5_lt, h5_mod⟩ := poseidon_mul_spec x4 x h4_lim hx h4_lt
  generalize hx5 : Mont.mul Poseidon.field x4 x = x5
  rw [hx5] at h5_lim h5_lt h5_mod
  refine ⟨h5_lim, h5_lt, ?_⟩
  -- Abstract `R := 2 ^ 256` so no tactic ever tries to reduce `2 ^ 256`!
  generalize hR : (2 ^ 256 : Nat) = R
  rw [hR] at h2_mod h4_mod h5_mod
  have hstep1 : (montVal x5 * R ^ 4) % bn254Fr = (montVal x4 * R ^ 3 * montVal x) % bn254Fr := by
    have hpow : R ^ 4 = R * R ^ 3 := by rw [Nat.pow_succ R 3, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_mod (montVal x5 * R), h5_mod, ← Nat.mul_mod]
    exact congrArg (· % bn254Fr) (by rw [Nat.mul_assoc, Nat.mul_comm (montVal x), ← Nat.mul_assoc])
  have hstep2 : (montVal x4 * R ^ 3) % bn254Fr = ((montVal x2 * R) * (montVal x2 * R)) % bn254Fr := by
    have hpow : R ^ 3 = R * (R * R) := by
      rw [Nat.pow_succ R 2, Nat.pow_succ R 1, Nat.pow_succ R 0, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_mod (montVal x4 * R), h4_mod, ← Nat.mul_mod]
    exact congrArg (· % bn254Fr) (by
      rw [Nat.mul_assoc (montVal x2), ← Nat.mul_assoc (montVal x2) R,
          Nat.mul_comm (montVal x2) R, Nat.mul_assoc R, ← Nat.mul_assoc (montVal x2),
          Nat.mul_comm (montVal x2) R])
  have hstep3 : ((montVal x2 * R) * (montVal x2 * R)) % bn254Fr = ((montVal x * montVal x) * (montVal x * montVal x)) % bn254Fr := by
    rw [Nat.mul_mod (montVal x2 * R), h2_mod, ← Nat.mul_mod]
  rw [hstep1, Nat.mul_mod (montVal x4 * R ^ 3), hstep2, hstep3, ← Nat.mul_mod]
  exact congrArg (· % bn254Fr) (by
    rw [Nat.pow_succ (montVal x) 4, Nat.pow_succ (montVal x) 3, Nat.pow_succ (montVal x) 2,
        Nat.pow_succ (montVal x) 1, Nat.pow_succ (montVal x) 0, Nat.pow_zero, Nat.one_mul]
    simp only [Nat.mul_assoc])

-- ------------------------------------------------------------------ Poseidon Parameters, Grain & Permute

/-- Structural invariants of `Poseidon.partialRounds`: 12 entries (for 1–12 inputs), all in `[56, 66]`. -/
theorem poseidon_partialRounds_spec :
    Poseidon.partialRounds.size = 12 ∧
    ∀ i, i < 12 → 56 ≤ Poseidon.partialRounds[i]! ∧ Poseidon.partialRounds[i]! ≤ 66 := by
  refine ⟨rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
  | 8, _ => decide | 9, _ => decide | 10, _ => decide | 11, _ => decide

/-- Exact dispatch specification of `Poseidon.parametersFor` across widths `2..13`. -/
theorem poseidon_parametersFor_dispatch :
    Poseidon.parametersFor 2 = Poseidon.parameters2 ∧
    Poseidon.parametersFor 3 = Poseidon.parameters3 ∧
    Poseidon.parametersFor 4 = Poseidon.parameters4 ∧
    Poseidon.parametersFor 5 = Poseidon.parameters5 ∧
    Poseidon.parametersFor 6 = Poseidon.parameters6 ∧
    Poseidon.parametersFor 7 = Poseidon.parameters7 ∧
    Poseidon.parametersFor 8 = Poseidon.parameters8 ∧
    Poseidon.parametersFor 9 = Poseidon.parameters9 ∧
    Poseidon.parametersFor 10 = Poseidon.parameters10 ∧
    Poseidon.parametersFor 11 = Poseidon.parameters11 ∧
    Poseidon.parametersFor 12 = Poseidon.parameters12 ∧
    Poseidon.parametersFor 13 = Poseidon.parameters13 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Valid 80-bit Grain LFSR state invariant: 80 bits, cursor `< 80`, every bit in `{0, 1}`. -/
def ValidGrain (g : Poseidon.Grain) : Prop :=
  g.bits.size = 80 ∧ g.at_ < 80 ∧ ∀ i, i < 80 → g.bits[i]!.toNat ≤ 1

/-- `Poseidon.Grain.step` preserves `ValidGrain` and outputs a single bit (`≤ 1`). -/
theorem poseidon_grain_step_inv (g : Poseidon.Grain) (hg : ValidGrain g) :
    let (bit, g') := g.step
    bit.toNat ≤ 1 ∧ ValidGrain g' := by
  rcases hg with ⟨hsz, hat, hbits⟩
  unfold Poseidon.Grain.step
  dsimp only
  have hxor_bit : ∀ a b : UInt64, a.toNat ≤ 1 → b.toNat ≤ 1 → (a ^^^ b).toNat ≤ 1 := by
    intro a b ha hb
    have hlt : ∀ x : UInt64, x.toNat ≤ 1 → x = 0 ∨ x = 1 := by
      intro x hx
      by_cases h0 : x.toNat = 0
      · exact Or.inl (by apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0)
      · exact Or.inr (by apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; change x.toNat = 1; omega)
    rcases hlt a ha with rfl | rfl <;> rcases hlt b hb with rfl | rfl <;> decide
  have hbit : (g.bits[(g.at_ + 62) % 80]! ^^^ g.bits[(g.at_ + 51) % 80]! ^^^ g.bits[(g.at_ + 38) % 80]! ^^^
      g.bits[(g.at_ + 23) % 80]! ^^^ g.bits[(g.at_ + 13) % 80]! ^^^ g.bits[g.at_]!).toNat ≤ 1 := by
    have hb0 := hbits _ (Nat.mod_lt (g.at_ + 62) (by decide))
    have hb1 := hbits _ (Nat.mod_lt (g.at_ + 51) (by decide))
    have hb2 := hbits _ (Nat.mod_lt (g.at_ + 38) (by decide))
    have hb3 := hbits _ (Nat.mod_lt (g.at_ + 23) (by decide))
    have hb4 := hbits _ (Nat.mod_lt (g.at_ + 13) (by decide))
    have hb5 := hbits _ hat
    exact hxor_bit _ _ (hxor_bit _ _ (hxor_bit _ _ (hxor_bit _ _ (hxor_bit _ _ hb0 hb1) hb2) hb3) hb4) hb5
  refine ⟨hbit, by rw [Array.size_set!, hsz], Nat.mod_lt _ (by decide), ?_⟩
  intro i hi
  rw [array_getElem!_set! g.bits g.at_ i _ (by omega) (by omega)]
  by_cases heq : g.at_ = i
  · rw [ite_eq_left heq]; exact hbit
  · rw [ite_eq_right heq]; exact hbits i hi

/-- `Poseidon.Grain.start` ALWAYS produces a valid 80-bit `Grain` state (for ALL parameters). -/
theorem poseidon_grain_start_inv (width fullRounds partials : Nat) :
    ValidGrain (Poseidon.Grain.start width fullRounds partials) := by
  unfold Poseidon.Grain.start
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, range_forIn_yield, range_forIn_yield]
  have hpush_bits : ∀ (n : Nat) (acc : Array UInt64) (f : Nat → UInt64),
      (∀ j, j < acc.size → acc[j]!.toNat ≤ 1) → (∀ j, (f j).toNat ≤ 1) →
      let res := (List.range' 0 n 1).foldl (fun (b : Array UInt64) j => b.push (f j)) acc
      res.size = acc.size + n ∧ ∀ j, j < res.size → res[j]!.toNat ≤ 1 := by
    intro n acc f hacc hf
    let step := fun (b : Array UInt64) (j : Nat) => b.push (f j)
    change ((List.range' 0 n 1).foldl step acc).size = acc.size + n ∧
      ∀ j, j < ((List.range' 0 n 1).foldl step acc).size → ((List.range' 0 n 1).foldl step acc)[j]!.toNat ≤ 1
    induction n with
    | zero => exact ⟨by simp, hacc⟩
    | succ n ih =>
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, hbits⟩ := ih
      dsimp only [step]
      refine ⟨by rw [Array.size_push, hsz]; omega, fun j hj => ?_⟩
      rw [Array.size_push] at hj
      rw [array_getElem!_push _ _ j hj]
      by_cases hlt : j < ((List.range' 0 n 1).foldl step acc).size
      · rw [ite_eq_left hlt]; exact hbits j hlt
      · rw [ite_eq_right hlt]; exact hf n
  have hmod2_le1 : ∀ v : Nat, (v % 2).toUInt64.toNat ≤ 1 := by
    intro v; have : v % 2 < 2 := Nat.mod_lt v (by decide)
    have h1 : (v % 2).toUInt64.toNat = v % 2 := Nat.mod_eq_of_lt (by omega)
    omega
  have hstep : ∀ (w : Nat) (val : Nat) (acc : Array UInt64),
      (∀ j, j < acc.size → acc[j]!.toNat ≤ 1) →
      let out : Array UInt64 := forIn (m := Id) [0:w] acc fun j b => .yield (b.push ((val >>> (w - 1 - j)) % 2).toUInt64)
      out.size = acc.size + w ∧ ∀ j, j < out.size → out[j]!.toNat ≤ 1 := by
    intro w val acc hacc
    dsimp only
    rw [range_forIn_yield]
    have hrw : ([0:w] : Std.Legacy.Range).size = w := by simp [Std.Legacy.Range.size]
    rw [hrw]
    exact hpush_bits w acc (fun j => ((val >>> (w - 1 - j)) % 2).toUInt64) hacc (fun _ => hmod2_le1 _)
  let b50 : Array UInt64 := (List.range' 0 ([0:6] : Std.Legacy.Range).size 1).foldl (fun (bits : Array UInt64) k =>
    forIn (m := Id) [0:(#[2, 4, 12, 12, 10, 10] : Array Nat)[k]!] bits fun j b =>
      .yield (b.push (((#[1, 0, 254, width, fullRounds, partials] : Array Nat)[k]! >>> ((#[2, 4, 12, 12, 10, 10] : Array Nat)[k]! - 1 - j)) % 2).toUInt64)) (Array.emptyWithCapacity 80)
  have h50 : b50.size = 50 ∧ ∀ j, j < b50.size → b50[j]!.toNat ≤ 1 := by
    have hr6 : ([0:6] : Std.Legacy.Range).size = 6 := rfl
    dsimp only [b50]; rw [hr6]
    simp only [List.range', List.foldl_cons, List.foldl_nil]
    have g0 : (#[2, 4, 12, 12, 10, 10] : Array Nat)[0]! = 2 := rfl
    have g1 : (#[2, 4, 12, 12, 10, 10] : Array Nat)[0 + 1]! = 4 := rfl
    have g2 : (#[2, 4, 12, 12, 10, 10] : Array Nat)[0 + 1 + 1]! = 12 := rfl
    have g3 : (#[2, 4, 12, 12, 10, 10] : Array Nat)[0 + 1 + 1 + 1]! = 12 := rfl
    have g4 : (#[2, 4, 12, 12, 10, 10] : Array Nat)[0 + 1 + 1 + 1 + 1]! = 10 := rfl
    have g5 : (#[2, 4, 12, 12, 10, 10] : Array Nat)[0 + 1 + 1 + 1 + 1 + 1]! = 10 := rfl
    rw [g0, g1, g2, g3, g4, g5]
    have s0 := hstep 2 (#[1, 0, 254, width, fullRounds, partials] : Array Nat)[0]! (Array.emptyWithCapacity 80) (fun _ h => False.elim (Nat.not_lt_zero _ h))
    have s1 := hstep 4 (#[1, 0, 254, width, fullRounds, partials] : Array Nat)[0 + 1]! _ s0.2
    have s2 := hstep 12 (#[1, 0, 254, width, fullRounds, partials] : Array Nat)[0 + 1 + 1]! _ s1.2
    have s3 := hstep 12 (#[1, 0, 254, width, fullRounds, partials] : Array Nat)[0 + 1 + 1 + 1]! _ s2.2
    have s4 := hstep 10 (#[1, 0, 254, width, fullRounds, partials] : Array Nat)[0 + 1 + 1 + 1 + 1]! _ s3.2
    have s5 := hstep 10 (#[1, 0, 254, width, fullRounds, partials] : Array Nat)[0 + 1 + 1 + 1 + 1 + 1]! _ s4.2
    refine ⟨?_, s5.2⟩
    have hsz0 : (Array.emptyWithCapacity 80 : Array UInt64).size = 0 := rfl
    rw [s5.1, s4.1, s3.1, s2.1, s1.1, s0.1, hsz0]
  have hr30 : ([0:30] : Std.Legacy.Range).size = 30 := rfl
  have h80 := hpush_bits 30 b50 (fun _ => (1 : UInt64)) h50.2 (fun _ => by decide)
  have hinit : ValidGrain ⟨(List.range' 0 ([0:30] : Std.Legacy.Range).size 1).foldl (fun (b : Array UInt64) _ => b.push 1) b50, 0⟩ := by
    rw [hr30]
    refine ⟨by rw [h80.1, h50.1], Nat.zero_lt_succ 79, fun i hi => h80.2 i (by rw [h80.1, h50.1]; exact hi)⟩
  have hwarm : ∀ (n : Nat) (g0 : Poseidon.Grain), ValidGrain g0 →
      ValidGrain ((List.range' 0 n 1).foldl (fun g _ => g.step.2) g0) := by
    intro n
    induction n with
    | zero => intro g0 hg; exact hg
    | succ n ih =>
      intro g0 hg
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (poseidon_grain_step_inv _ (ih g0 hg)).2
  exact hwarm ([0:160] : Std.Legacy.Range).size _ hinit

/-- `Poseidon.permute` ALWAYS preserves state width `p.width` (since `8 + p.partials ≥ 8 ≥ 1`)
and outputs valid 8-limb 32-bit field elements strictly `< bn254Fr` in every state slot! -/
theorem poseidon_permute_spec (p : Poseidon.Parameters) (state0 : Array Mont.Num)
    (hmat : ∀ idx, idx < p.width * p.width → Limbs32 p.matrix[idx]! ∧ montVal p.matrix[idx]! < bn254Fr) :
    (Poseidon.permute p state0).size = p.width ∧
    ∀ i, i < p.width → Limbs32 (Poseidon.permute p state0)[i]! ∧
      montVal (Poseidon.permute p state0)[i]! < bn254Fr := by
  unfold Poseidon.permute
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hzero_lim : Limbs32 Mont.zero := ⟨rfl, fun i hi => by
    match i, hi with
    | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
    | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide⟩
  have hzero_lt : montVal Mont.zero < bn254Fr := by decide
  have hrow : ∀ (next : Array Mont.Num) (i : Nat), i < p.width →
      (∀ j, j < p.width → Limbs32 next[j]!) →
      let sum : Mont.Num := forIn (m := Id) [0:p.width] Mont.zero fun j s =>
        .yield (Mont.addMod Poseidon.modulus s (Mont.mul Poseidon.field p.matrix[i * p.width + j]! next[j]!))
      Limbs32 sum ∧ montVal sum < bn254Fr := by
    intro next i hi hnext
    dsimp only; rw [range_forIn_yield]
    have hfold : ∀ (n : Nat), n ≤ p.width →
        let s := (List.range' 0 n 1).foldl (fun acc j =>
          Mont.addMod Poseidon.modulus acc (Mont.mul Poseidon.field p.matrix[i * p.width + j]! next[j]!)) Mont.zero
        Limbs32 s ∧ montVal s < bn254Fr := by
      intro n
      induction n with
      | zero => intro _; exact ⟨hzero_lim, hzero_lt⟩
      | succ n ih =>
        intro hn
        have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
          simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
        dsimp only; rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hs_lim, hs_lt⟩ := ih (by omega)
        have hidx : i * p.width + n < p.width * p.width := by
          have hmul : (i + 1) * p.width ≤ p.width * p.width := Nat.mul_le_mul_right _ hi
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        obtain ⟨hm_lim, hm_lt⟩ := hmat (i * p.width + n) hidx
        obtain ⟨hp_lim, hp_lt, _⟩ := poseidon_mul_spec _ _ hm_lim (hnext n (by omega)) hm_lt
        have ha := mont_addMod_spec Poseidon.modulus _ _ poseidon_modulus_spec.1 hs_lim hp_lim
          (by rw [poseidon_modulus_spec.2.1]; exact hs_lt) (by rw [poseidon_modulus_spec.2.1]; exact hp_lt)
        rw [poseidon_modulus_spec.2.1] at ha
        exact ⟨ha.1, ha.2.2⟩
    have hr : ([0:p.width] : Std.Legacy.Range).size = p.width := by simp [Std.Legacy.Range.size]
    rw [hr]; exact hfold p.width (Nat.le_refl _)
  have haddMod_lim : ∀ (m x y : Mont.Num), Limbs32 (Mont.addMod m x y) := by
    intro m x y
    have hand32 : ∀ u : UInt64, (u &&& 0xFFFFFFFF).toNat < 2 ^ 32 := by
      intro u; change u.toNat &&& (2 ^ 32 - 1) < 2 ^ 32
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hloop_lim : ∀ (f : Mont.Num × UInt64 → Nat → UInt64) (g : Mont.Num × UInt64 → Nat → UInt64),
        (∀ st i, (f st i).toNat < 2 ^ 32) →
        Limbs32 (forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64)) fun i st =>
          .yield (st.1.push (f st i), g st i)).1 := by
      intro f g hf
      rw [range_forIn_yield]
      let step := fun (st : Mont.Num × UInt64) (i : Nat) => (st.1.push (f st i), g st i)
      have hinv : ∀ n, n ≤ 8 →
          let res := (List.range' 0 n 1).foldl step (Array.emptyWithCapacity 8, 0)
          res.1.size = n ∧ ∀ j, j < n → res.1[j]!.toNat < 2 ^ 32 := by
        intro n; induction n with
        | zero => intro _; exact ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
        | succ n ih =>
          intro hn
          have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
            simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
          dsimp only; rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
          obtain ⟨hs, hl⟩ := ih (by omega)
          dsimp only [step]
          refine ⟨by rw [Array.size_push, hs], fun j hj => ?_⟩
          rw [array_getElem!_push _ _ j (by rw [hs]; omega)]
          by_cases hjn : j < n
          · rw [ite_eq_left (by rw [hs]; exact hjn)]; exact hl j hjn
          · rw [ite_eq_right (by rw [hs]; exact hjn)]; exact hf _ n
      have hr8 : ([0:8] : Std.Legacy.Range).size = 8 := rfl
      rw [hr8]; exact hinv 8 (Nat.le_refl _)
    unfold Mont.addMod; dsimp only [Id.run, Bind.bind, Pure.pure]
    split
    · exact hloop_lim (fun st i => ((forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64)) fun k p =>
        .yield (p.1.push ((x[k]! + y[k]! + p.2) &&& 0xFFFFFFFF), (x[k]! + y[k]! + p.2) >>> 32)).1[i]! + (0x100000000 : UInt64) - m[i]! - st.2) &&& 0xFFFFFFFF) _ (fun _ _ => hand32 _)
    · exact hloop_lim (fun st i => (x[i]! + y[i]! + st.2) &&& 0xFFFFFFFF) _ (fun _ _ => hand32 _)
  have hround : ∀ (st : Array Mont.Num) (round : Nat),
      let next := Id.run (forIn (m := Id) [0:p.width] (Array.emptyWithCapacity p.width) fun i acc =>
        let v := Mont.addMod Poseidon.modulus st[i]! p.constants[round * p.width + i]!
        .yield (acc.push (if (decide (round < 4) || decide (round ≥ 4 + p.partials) || (i == 0)) = true then Poseidon.fifth Poseidon.field v else v)))
      let mixed := Id.run (forIn (m := Id) [0:p.width] (Array.emptyWithCapacity p.width) fun i acc =>
        let sum := Id.run (forIn (m := Id) [0:p.width] Mont.zero fun j s =>
          .yield (Mont.addMod Poseidon.modulus s (Mont.mul Poseidon.field p.matrix[i * p.width + j]! next[j]!)))
        .yield (acc.push sum))
      mixed.size = p.width ∧ ∀ i, i < p.width → Limbs32 mixed[i]! ∧ montVal mixed[i]! < bn254Fr := by
    intro st round
    dsimp only
    have hnext_lim : ∀ j, j < p.width →
        Limbs32 (Id.run (forIn (m := Id) [0:p.width] (Array.emptyWithCapacity p.width) fun i acc =>
          let v := Mont.addMod Poseidon.modulus st[i]! p.constants[round * p.width + i]!
          .yield (acc.push (if (decide (round < 4) || decide (round ≥ 4 + p.partials) || (i == 0)) = true then Poseidon.fifth Poseidon.field v else v))))[j]! := by
      dsimp only [Id.run]
      rw [range_forIn_yield]
      let stepN := fun (acc : Array Mont.Num) (i : Nat) =>
        let v := Mont.addMod Poseidon.modulus st[i]! p.constants[round * p.width + i]!
        acc.push (if (decide (round < 4) || decide (round ≥ 4 + p.partials) || (i == 0)) = true then Poseidon.fifth Poseidon.field v else v)
      have hfold : ∀ n, n ≤ p.width →
          let arr := (List.range' 0 n 1).foldl stepN (Array.emptyWithCapacity p.width)
          arr.size = n ∧ ∀ j, j < n → Limbs32 arr[j]! := by
        intro n; induction n with
        | zero => intro _; exact ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
        | succ n ih =>
          intro hn
          have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
            simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
          dsimp only; rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
          obtain ⟨hs, hl⟩ := ih (by omega)
          dsimp only [stepN]
          refine ⟨by rw [Array.size_push, hs], fun j hj => ?_⟩
          rw [array_getElem!_push _ _ j (by rw [hs]; omega)]
          by_cases hjn : j < n
          · rw [ite_eq_left (by rw [hs]; exact hjn)]; exact hl j hjn
          · rw [ite_eq_right (by rw [hs]; exact hjn)]
            split
            · unfold Poseidon.fifth; exact poseidon_mul_limbs32 _ _ _
            · exact haddMod_lim _ _ _
      have hr : ([0:p.width] : Std.Legacy.Range).size = p.width := by simp [Std.Legacy.Range.size]
      rw [hr]; exact (hfold p.width (Nat.le_refl _)).2
    have hmixed_of_next : ∀ (next : Array Mont.Num), (∀ j, j < p.width → Limbs32 next[j]!) →
        let mixed : Array Mont.Num := forIn (m := Id) [0:p.width] (Array.emptyWithCapacity p.width) fun i acc =>
          let sum : Mont.Num := forIn (m := Id) [0:p.width] Mont.zero fun j s =>
            .yield (Mont.addMod Poseidon.modulus s (Mont.mul Poseidon.field p.matrix[i * p.width + j]! next[j]!))
          .yield (acc.push sum)
        mixed.size = p.width ∧ ∀ i, i < p.width → Limbs32 mixed[i]! ∧ montVal mixed[i]! < bn254Fr := by
      intro next hnl
      dsimp only
      rw [range_forIn_yield]
      let stepM := fun (acc : Array Mont.Num) (i : Nat) =>
        let sum : Mont.Num := forIn (m := Id) [0:p.width] Mont.zero fun j s =>
          .yield (Mont.addMod Poseidon.modulus s (Mont.mul Poseidon.field p.matrix[i * p.width + j]! next[j]!))
        acc.push sum
      have hfold_m : ∀ n, n ≤ p.width →
          let arr := (List.range' 0 n 1).foldl stepM (Array.emptyWithCapacity p.width)
          arr.size = n ∧ ∀ j, j < n → Limbs32 arr[j]! ∧ montVal arr[j]! < bn254Fr := by
        intro n; induction n with
        | zero => intro _; exact ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
        | succ n ih =>
          intro hn
          have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
            simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
          dsimp only; rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
          obtain ⟨hs, hl⟩ := ih (by omega)
          dsimp only [stepM]
          refine ⟨by rw [Array.size_push, hs], fun j hj => ?_⟩
          rw [array_getElem!_push _ _ j (by rw [hs]; omega)]
          by_cases hjn : j < n
          · rw [ite_eq_left (by rw [hs]; exact hjn)]; exact hl j hjn
          · rw [ite_eq_right (by rw [hs]; exact hjn)]; exact hrow next n (by omega) hnl
      have hr : ([0:p.width] : Std.Legacy.Range).size = p.width := by simp [Std.Legacy.Range.size]
      rw [hr]; exact hfold_m p.width (Nat.le_refl _)
    exact hmixed_of_next _ hnext_lim
  have hr_tot : ([0:8 + p.partials] : Std.Legacy.Range).size = (7 + p.partials) + 1 := by
    simp [Std.Legacy.Range.size]; omega
  rw [hr_tot]
  have hlist : List.range' 0 ((7 + p.partials) + 1) 1 = List.range' 0 (7 + p.partials) 1 ++ [7 + p.partials] := by
    simpa using (List.range'_concat (s := 0) (n := 7 + p.partials) (step := 1))
  rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact hround _ (7 + p.partials)

-- ------------------------------------------------------------------ Mont.toBytes / Mont.ofBytes & Poseidon.hash

/-- `Mont.toBytes` ALWAYS outputs exactly 32 bytes. -/
theorem mont_toBytes_size (a : Mont.Num) (bigEndian : Bool) :
    (Mont.toBytes a bigEndian).size = 32 := by
  unfold Mont.toBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_size_add _ _ _ 1 (fun _ _ => ByteArray.size_push)]
  simp [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size]

/-- Exact 32-byte value semantics of `Mont.toBytes` (for BOTH little-endian and big-endian!):
for any `Limbs32 a`, `bytesVal (Mont.toBytes a bigEndian) bigEndian = montVal a`! -/
theorem mont_toBytes_val (a : Mont.Num) (ha : Limbs32 a) (bigEndian : Bool) :
    bytesVal (Mont.toBytes a bigEndian) bigEndian = montVal a := by
  have hbyte : ∀ (i : Nat), i < 32 →
      (Mont.toBytes a bigEndian)[i]!.toNat =
        let at_ := if bigEndian then 31 - i else i
        (a[at_ / 4]!.toNat / 256 ^ (at_ % 4)) % 256 := by
    intro i hi
    unfold Mont.toBytes
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [range_forIn_yield]
    have hr : ([0:32] : Std.Legacy.Range).size = 32 := rfl
    rw [hr]
    have hsz : ((List.range' 0 32 1).foldl (fun (out : ByteArray) j =>
        let at_ := if bigEndian then 31 - j else j
        out.push (a[at_ / 4]! >>> (8 * (at_ % 4)).toUInt64).toUInt8) (ByteArray.emptyWithCapacity 32)).size = 32 := by
      rw [foldl_size_add _ _ _ 1 (fun _ _ => ByteArray.size_push)]
      simp [byteArray_emptyWithCapacity_size]
    rw [byteArray_getElem!_eq_getElem _ i (by rw [hsz]; exact hi),
        foldl_push_byte_index 32 0 (ByteArray.emptyWithCapacity 32) i (by rw [hsz]; exact hi)]
    have h0 : ¬ (i < (ByteArray.emptyWithCapacity 32).size) := by rw [byteArray_emptyWithCapacity_size]; omega
    rw [dite_eq_right h0, byteArray_emptyWithCapacity_size, Nat.sub_zero, Nat.zero_add]
    let at_ := if bigEndian then 31 - i else i
    have hr4 : at_ % 4 < 4 := Nat.mod_lt _ (by decide)
    have hsh : (a[at_ / 4]! >>> (8 * (at_ % 4)).toUInt64).toNat = a[at_ / 4]!.toNat / 256 ^ (at_ % 4) := by
      rw [UInt64.toNat_shiftRight]
      have hm64 : (8 * (at_ % 4)).toUInt64.toNat % 64 = 8 * (at_ % 4) := by
        have ht : (8 * (at_ % 4)).toUInt64.toNat = 8 * (at_ % 4) := Nat.mod_eq_of_lt (by omega)
        rw [ht]; exact Nat.mod_eq_of_lt (by omega)
      rw [hm64, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    change (a[at_ / 4]! >>> (8 * (at_ % 4)).toUInt64).toNat % 256 = _
    rw [hsh]
  have hlimb_decomp : ∀ (v : Nat), v < 2 ^ 32 →
      (v % 256) + (v / 256 % 256) * 256 + (v / 65536 % 256) * 65536 + (v / 16777216 % 256) * 16777216 = v := by
    intro v hv; omega
  have hlimb_be : ∀ (v : Nat), v < 2 ^ 32 →
      (((v / 16777216 % 256) * 256 + (v / 65536 % 256)) * 256 + (v / 256 % 256)) * 256 + (v % 256) = v := by
    intro v hv; omega
  have h4be : ∀ (P c3 c2 c1 c0 : Nat),
      ((((P * 256 + c3) * 256 + c2) * 256 + c1) * 256 + c0) =
      P * 2 ^ 32 + (((c3 * 256 + c2) * 256 + c1) * 256 + c0) := by intros; omega
  have hlin_be : ∀ (A B C D : Nat), A + (C + B) = D → A + B + C = D := by intros; omega
  have hle_eq : ∀ (b : ByteArray), b.size = 32 →
      (∀ k, k < 32 → b[k]!.toNat = (a[k / 4]!.toNat / 256 ^ (k % 4)) % 256) →
      leBytesVal b = montVal a := by
    intro b hbsz hbget
    have hind : ∀ n, n ≤ 8 → leBytesValAux b (4 * n) = montValAux a n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
        rw [h4]
        simp only [leBytesValAux, montValAux, ih (by omega)]
        rw [hbget (4 * n) (by omega), hbget (4 * n + 1) (by omega),
            hbget (4 * n + 2) (by omega), hbget (4 * n + 3) (by omega)]
        have hd0 : (4 * n) / 4 = n := by omega
        have hd1 : (4 * n + 1) / 4 = n := by omega
        have hd2 : (4 * n + 2) / 4 = n := by omega
        have hd3 : (4 * n + 3) / 4 = n := by omega
        have hm0 : (4 * n) % 4 = 0 := by omega
        have hm1 : (4 * n + 1) % 4 = 1 := by omega
        have hm2 : (4 * n + 2) % 4 = 2 := by omega
        have hm3 : (4 * n + 3) % 4 = 3 := by omega
        rw [hd0, hd1, hd2, hd3, hm0, hm1, hm2, hm3]
        have hp : 256 ^ (4 * n) = (2 ^ 32) ^ n := by rw [Nat.pow_mul]
        have hp1 : 256 ^ (4 * n + 1) = 256 * (2 ^ 32) ^ n := by rw [Nat.pow_succ, hp, Nat.mul_comm]
        have hp2 : 256 ^ (4 * n + 2) = 65536 * (2 ^ 32) ^ n := by
          rw [show 4 * n + 2 = (4 * n) + 2 from rfl, Nat.pow_add, hp, Nat.mul_comm]
        have hp3 : 256 ^ (4 * n + 3) = 16777216 * (2 ^ 32) ^ n := by
          rw [show 4 * n + 3 = (4 * n) + 3 from rfl, Nat.pow_add, hp, Nat.mul_comm]
        rw [hp, hp1, hp2, hp3]
        have hdecomp := hlimb_decomp a[n]!.toNat (ha.2 n (by omega))
        have hmul := congrArg (· * (2 ^ 32) ^ n) hdecomp
        simp only [Nat.add_mul, Nat.mul_assoc] at hmul
        change _ + (a[n]!.toNat / 1 % 256) * (2 ^ 32) ^ n +
            (a[n]!.toNat / 256 % 256) * (256 * (2 ^ 32) ^ n) +
            (a[n]!.toNat / 65536 % 256) * (65536 * (2 ^ 32) ^ n) +
            (a[n]!.toNat / 16777216 % 256) * (16777216 * (2 ^ 32) ^ n) = _
        rw [Nat.div_one]
        have hlin : ∀ (M X0 X1 X2 X3 V : Nat), X0 + X1 + X2 + X3 = V → M + X0 + X1 + X2 + X3 = M + V := by intros; omega
        exact hlin _ _ _ _ _ _ hmul
    unfold leBytesVal montVal; rw [hbsz]; exact hind 8 (Nat.le_refl _)
  have hbe_eq : ∀ (b : ByteArray), b.size = 32 →
      (∀ k, k < 32 → b[k]!.toNat = (a[(31 - k) / 4]!.toNat / 256 ^ ((31 - k) % 4)) % 256) →
      beBytesValAux b 32 = montVal a := by
    intro b _ hbget
    have hind : ∀ n, n ≤ 8 →
        beBytesValAux b (4 * n) * (2 ^ 32) ^ (8 - n) + montValAux a (8 - n) = montValAux a 8 := by
      intro n
      induction n with
      | zero => intro _; simp [beBytesValAux]
      | succ n ih =>
        intro hn
        have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
        rw [h4]
        simp only [beBytesValAux]
        rw [hbget (4 * n) (by omega), hbget (4 * n + 1) (by omega),
            hbget (4 * n + 2) (by omega), hbget (4 * n + 3) (by omega)]
        let idx := 7 - n
        have hd0 : (31 - 4 * n) / 4 = idx := by omega
        have hd1 : (31 - (4 * n + 1)) / 4 = idx := by omega
        have hd2 : (31 - (4 * n + 2)) / 4 = idx := by omega
        have hd3 : (31 - (4 * n + 3)) / 4 = idx := by omega
        have hm0 : (31 - 4 * n) % 4 = 3 := by omega
        have hm1 : (31 - (4 * n + 1)) % 4 = 2 := by omega
        have hm2 : (31 - (4 * n + 2)) % 4 = 1 := by omega
        have hm3 : (31 - (4 * n + 3)) % 4 = 0 := by omega
        rw [hd0, hd1, hd2, hd3, hm0, hm1, hm2, hm3]
        have hsub_idx : 8 - n = (8 - (n + 1)) + 1 := by omega
        have hih := ih (by omega)
        rw [hsub_idx, montValAux, Nat.pow_succ (2 ^ 32) (8 - (n + 1)), Nat.mul_comm ((2 ^ 32) ^ (8 - (n + 1))) (2 ^ 32)] at hih
        have hidx_eq : 8 - (n + 1) = idx := by omega
        rw [hidx_eq] at hih ⊢
        have hdecomp := hlimb_be a[idx]!.toNat (ha.2 idx (by omega))
        rw [h4be]
        change (beBytesValAux b (4 * n) * 2 ^ 32 +
            (((a[idx]!.toNat / 16777216 % 256 * 256 + a[idx]!.toNat / 65536 % 256) * 256 +
              a[idx]!.toNat / 256 % 256) * 256 + a[idx]!.toNat / 1 % 256)) * (2 ^ 32) ^ idx + montValAux a idx = _
        rw [Nat.div_one, hdecomp, Nat.add_mul, Nat.mul_assoc]
        exact hlin_be _ _ _ _ hih
    have h8 := hind 8 (Nat.le_refl _)
    simpa [montVal, montValAux] using h8
  unfold bytesVal
  cases bigEndian with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hle_eq _ (mont_toBytes_size a false) (fun k hk => by simpa using hbyte k hk)
  | true =>
    simp only [↓reduceIte, mont_toBytes_size]
    exact hbe_eq _ (mont_toBytes_size a true) (fun k hk => by simpa using hbyte k hk)

/-- `Mont.ofBytes` always produces an 8-limb 32-bit `Mont.Num` matching `bytesVal b bigEndian`
for any 32-byte input `b`. -/
theorem mont_ofBytes_spec (b : ByteArray) (hb : b.size = 32) (bigEndian : Bool) :
    Limbs32 (Mont.ofBytes b 0 bigEndian) ∧
    montVal (Mont.ofBytes b 0 bigEndian) = bytesVal b bigEndian := by
  have hor4 : ∀ (x0 x1 x2 x3 : UInt8),
      ((0 : UInt64) ||| (x0.toUInt64 <<< 0) ||| (x1.toUInt64 <<< 8) ||| (x2.toUInt64 <<< 16) ||| (x3.toUInt64 <<< 24)).toNat =
      x0.toNat + x1.toNat * 256 + x2.toNat * 65536 + x3.toNat * 16777216 := by
    intro x0 x1 x2 x3
    have hstep : ∀ (acc : UInt64) (x : UInt8) (sh : Nat), sh < 32 → acc.toNat < 2 ^ sh →
        (acc ||| (x.toUInt64 <<< sh.toUInt64)).toNat = acc.toNat + x.toNat * 2 ^ sh ∧
        (acc ||| (x.toUInt64 <<< sh.toUInt64)).toNat < 2 ^ (sh + 8) := by
      intro acc x sh hsh hacc
      have hsh_mod : (sh.toUInt64.toBitVec % (64 : BitVec 64)).toNat = sh := by
        rw [BitVec.toNat_umod]; change sh.toUInt64.toNat % 64 = sh
        have ht : sh.toUInt64.toNat = sh := Nat.mod_eq_of_lt (by omega)
        rw [ht]; exact Nat.mod_eq_of_lt (by omega)
      have hx_sh : (x.toUInt64 <<< sh.toUInt64).toNat = x.toNat * 2 ^ sh := by
        rw [UInt64.toNat_shiftLeft]
        have ht : sh.toUInt64.toNat % 64 = sh := by
          have : sh.toUInt64.toNat = sh := Nat.mod_eq_of_lt (by omega); rw [this]; exact Nat.mod_eq_of_lt (by omega)
        rw [ht, Nat.shiftLeft_eq]
        have hxn : x.toUInt64.toNat = x.toNat := by simp
        rw [hxn]
        have hlt : x.toNat * 2 ^ sh < 2 ^ 64 := by
          have h1 := Nat.mul_lt_mul_of_pos_right x.toNat_lt (Nat.pow_pos (by decide : 0 < 2) (n := sh))
          have h2 : 256 * 2 ^ sh ≤ 256 * 2 ^ 31 := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by decide) (by omega))
          have h3 : 256 * 2 ^ 31 < 2 ^ 64 := by decide
          omega
        exact Nat.mod_eq_of_lt hlt
      have hdisj : (acc &&& (x.toUInt64 <<< sh.toUInt64)) = 0 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro t ht
        simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
        have h0 : (0 : UInt64).toBitVec.getLsbD t = false := by simp
        rw [h0]
        by_cases hts : t < sh
        · have hy0 : (x.toUInt64 <<< sh.toUInt64).toBitVec.getLsbD t = false := by
            simp only [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', hsh_mod,
                       BitVec.getLsbD_shiftLeft, hts, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
          rw [hy0, Bool.and_false]
        · have hx0 : acc.toBitVec.getLsbD t = false := by
            rw [BitVec.getLsbD]
            have hpow : 2 ^ sh ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hacc hpow)
          rw [hx0, Bool.false_and]
      have hadd_or : acc ||| (x.toUInt64 <<< sh.toUInt64) = acc + (x.toUInt64 <<< sh.toUInt64) := by
        apply UInt64.eq_of_toBitVec_eq; rw [UInt64.toBitVec_or, UInt64.toBitVec_add]
        have hd : acc.toBitVec &&& (x.toUInt64 <<< sh.toUInt64).toBitVec = 0#64 := by
          simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hdisj
        exact (BitVec.add_eq_or_of_and_eq_zero acc.toBitVec (x.toUInt64 <<< sh.toUInt64).toBitVec hd).symm
      have hlt_pow : acc.toNat + x.toNat * 2 ^ sh < 2 ^ (sh + 8) := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ sh) (2 ^ 8)]
        have hmul : (x.toNat + 1) * 2 ^ sh ≤ 2 ^ 8 * 2 ^ sh := Nat.mul_le_mul_right _ x.toNat_lt
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have hsum : (acc ||| (x.toUInt64 <<< sh.toUInt64)).toNat = acc.toNat + x.toNat * 2 ^ sh := by
        rw [hadd_or, UInt64.toNat_add, hx_sh]
        have h40 : 2 ^ (sh + 8) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) (by omega)
        have h40_64 : 2 ^ 40 < 2 ^ 64 := by decide
        exact Nat.mod_eq_of_lt (by omega)
      exact ⟨hsum, by rw [hsum]; exact hlt_pow⟩
    have s0 := hstep 0 x0 0 (by decide) (by decide)
    have s1 := hstep _ x1 8 (by decide) s0.2
    have s2 := hstep _ x2 16 (by decide) s1.2
    have s3 := hstep _ x3 24 (by decide) s2.2
    change ((0 : UInt64) ||| (x0.toUInt64 <<< (0 : Nat).toUInt64) ||| (x1.toUInt64 <<< (8 : Nat).toUInt64) |||
        (x2.toUInt64 <<< (16 : Nat).toUInt64) ||| (x3.toUInt64 <<< (24 : Nat).toUInt64)).toNat = _
    rw [s3.1, s2.1, s1.1, s0.1]; simp
  let limb (i : Nat) : UInt64 :=
    forIn (m := Id) [0:4] (0 : UInt64) fun k d =>
      let at_ := if bigEndian then 0 + 31 - (4 * i + k) else 0 + 4 * i + k
      .yield (d ||| (b[at_]!.toUInt64 <<< (8 * k).toUInt64))
  have hinner : ∀ i : Nat,
      (limb i).toNat =
      (b[if bigEndian then 31 - 4 * i else 4 * i]!.toNat) +
      (b[if bigEndian then 31 - (4 * i + 1) else 4 * i + 1]!.toNat) * 256 +
      (b[if bigEndian then 31 - (4 * i + 2) else 4 * i + 2]!.toNat) * 65536 +
      (b[if bigEndian then 31 - (4 * i + 3) else 4 * i + 3]!.toNat) * 16777216 := by
    intro i
    dsimp only [limb]
    rw [range_forIn_yield]
    have hr4 : ([0:4] : Std.Legacy.Range).size = 4 := rfl
    rw [hr4]
    simp only [List.range', List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.add_zero]
    exact hor4 _ _ _ _
  have hinner_lt : ∀ i : Nat, (limb i).toNat < 2 ^ 32 := by
    intro i; rw [hinner i]
    have := b[if bigEndian then 31 - 4 * i else 4 * i]!.toNat_lt
    have := b[if bigEndian then 31 - (4 * i + 1) else 4 * i + 1]!.toNat_lt
    have := b[if bigEndian then 31 - (4 * i + 2) else 4 * i + 2]!.toNat_lt
    have := b[if bigEndian then 31 - (4 * i + 3) else 4 * i + 3]!.toNat_lt
    omega
  have hof : Mont.ofBytes b 0 bigEndian =
      #[limb 0, limb 1, limb 2, limb 3, limb 4, limb 5, limb 6, limb 7] := by
    unfold Mont.ofBytes
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [range_forIn_yield]
    have hr8 : ([0:8] : Std.Legacy.Range).size = 8 := rfl
    rw [hr8]
    simp only [List.range', List.foldl_cons, List.foldl_nil]
    rfl
  rw [hof]
  refine ⟨⟨rfl, fun i hi => ?_⟩, ?_⟩
  · match i, hi with
    | 0, _ => exact hinner_lt 0 | 1, _ => exact hinner_lt 1 | 2, _ => exact hinner_lt 2 | 3, _ => exact hinner_lt 3
    | 4, _ => exact hinner_lt 4 | 5, _ => exact hinner_lt 5 | 6, _ => exact hinner_lt 6 | 7, _ => exact hinner_lt 7
  · let arr : Mont.Num := #[limb 0, limb 1, limb 2, limb 3, limb 4, limb 5, limb 6, limb 7]
    have harr_get : ∀ i, i < 8 → arr[i]! = limb i := by
      intro i hi; match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
    change montVal arr = bytesVal b bigEndian
    unfold bytesVal
    cases bigEndian with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hind : ∀ n, n ≤ 8 → montValAux arr n = leBytesValAux b (4 * n) := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
          rw [h4]; simp only [montValAux, leBytesValAux, ih (by omega), harr_get n (by omega)]
          have he := hinner n; simp only [Bool.false_eq_true, ↓reduceIte] at he
          rw [he]
          have hp : 256 ^ (4 * n) = (2 ^ 32) ^ n := by rw [Nat.pow_mul]
          have hp1 : 256 ^ (4 * n + 1) = 256 * (2 ^ 32) ^ n := by rw [Nat.pow_succ, hp, Nat.mul_comm]
          have hp2 : 256 ^ (4 * n + 2) = 65536 * (2 ^ 32) ^ n := by
            rw [show 4 * n + 2 = (4 * n) + 2 from rfl, Nat.pow_add, hp, Nat.mul_comm]
          have hp3 : 256 ^ (4 * n + 3) = 16777216 * (2 ^ 32) ^ n := by
            rw [show 4 * n + 3 = (4 * n) + 3 from rfl, Nat.pow_add, hp, Nat.mul_comm]
          rw [hp, hp1, hp2, hp3]; simp only [Nat.add_mul, Nat.mul_assoc]; omega
      unfold montVal leBytesVal; rw [hb]; exact hind 8 (Nat.le_refl _)
    | true =>
      simp only [↓reduceIte, hb]
      have hind : ∀ n, n ≤ 8 →
          beBytesValAux b (4 * n) * (2 ^ 32) ^ (8 - n) + montValAux arr (8 - n) = montValAux arr 8 := by
        intro n; induction n with
        | zero => intro _; simp [beBytesValAux]
        | succ n ih =>
          intro hn
          have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
          rw [h4]; simp only [beBytesValAux]
          have hsub_idx : 8 - n = (8 - (n + 1)) + 1 := by omega
          have hih := ih (by omega)
          rw [hsub_idx, montValAux, Nat.pow_succ (2 ^ 32) (8 - (n + 1)), Nat.mul_comm ((2 ^ 32) ^ (8 - (n + 1))) (2 ^ 32)] at hih
          let idx := 7 - n
          have hidx_eq : 8 - (n + 1) = idx := by omega
          rw [hidx_eq] at hih ⊢
          rw [harr_get idx (by omega)] at hih
          have he := hinner idx; simp only [↓reduceIte] at he
          have h31_0 : 31 - 4 * idx = 4 * n + 3 := by omega
          have h31_1 : 31 - (4 * idx + 1) = 4 * n + 2 := by omega
          have h31_2 : 31 - (4 * idx + 2) = 4 * n + 1 := by omega
          have h31_3 : 31 - (4 * idx + 3) = 4 * n := by omega
          rw [h31_0, h31_1, h31_2, h31_3] at he
          have h4be : ∀ (P c3 c2 c1 c0 : Nat),
              ((((P * 256 + c3) * 256 + c2) * 256 + c1) * 256 + c0) =
              P * 2 ^ 32 + (c0 + c1 * 256 + c2 * 65536 + c3 * 16777216) := by intros; omega
          rw [h4be, ← he, Nat.add_mul, Nat.mul_assoc]
          have hlin : ∀ (A B C D : Nat), A + (C + B) = D → A + B + C = D := by intros; omega
          exact hlin _ _ _ _ hih
      have h8 := hind 8 (Nat.le_refl _)
      simpa [montVal, montValAux] using h8.symm

/-- `Poseidon.hash` strictly rejects invalid input counts (`0` or `> 12`), empty inputs,
or inputs longer than 32 bytes by returning `ByteArray.empty`. -/
theorem poseidon_hash_reject_invalid_count (inputs : Array ByteArray) (bigEndian : Bool)
    (hinvalid : inputs.size = 0 ∨ inputs.size > 12) :
    Poseidon.hash inputs bigEndian = ByteArray.empty := by
  unfold Poseidon.hash
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hcond : ((inputs.size == 0) || decide (inputs.size > 12)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact hinvalid
  rw [ite_eq_left hcond]

private def doneEmptyStep {β : Type} : ForInStep (Option ByteArray × β) → Prop
  | .done (some r, _) => r = ByteArray.empty
  | .done (none, _) => True
  | .yield (o, _) => o = none

private theorem array_forIn_done_empty {α β : Type} (arr : Array α) (st : β)
    (body : α → Option ByteArray × β → Id (ForInStep (Option ByteArray × β)))
    (hbody : ∀ x s, doneEmptyStep (body x (none, s) : ForInStep (Option ByteArray × β))) :
    ∀ r, (forIn (m := Id) arr ((none : Option ByteArray), st) body).1 = some r → r = ByteArray.empty := by
  have hlist : ∀ (l : List α) (s : β) (r : ByteArray),
      (forIn (m := Id) l ((none : Option ByteArray), s) body).1 = some r → r = ByteArray.empty := by
    intro l
    induction l with
    | nil => intro s r h; cases h
    | cons x xs ih =>
      intro s r h
      rw [List.forIn_cons] at h
      have hb := hbody x s
      cases hbx : (body x (none, s) : ForInStep (Option ByteArray × β)) with
      | done p =>
        rw [hbx] at h hb
        rcases p with ⟨o, s'⟩
        cases o with
        | none => cases h
        | some v => exact (Option.some.inj h).symm.trans hb
      | yield p =>
        rw [hbx] at h hb
        rcases p with ⟨o, s'⟩
        dsimp only [doneEmptyStep] at hb
        subst hb
        exact ih s' r h
  intro r h
  cases arr with
  | mk l => exact hlist l st r (by simpa using h)

/-- **End-to-end `Poseidon.hash` output canonicality**:
for EVERY `inputs : Array ByteArray` and `bigEndian : Bool`, whenever
`Poseidon.hash inputs bigEndian ≠ ByteArray.empty`:
1. The digest has exact length **32 bytes**, AND
2. Its decoded integer value (big-endian or little-endian per `bigEndian`) is **strictly `< bn254Fr`**! -/
theorem poseidon_hash_canonical (inputs : Array ByteArray) (bigEndian : Bool)
    (hne : Poseidon.hash inputs bigEndian ≠ ByteArray.empty) :
    (Poseidon.hash inputs bigEndian).size = 32 ∧
    bytesVal (Poseidon.hash inputs bigEndian) bigEndian < bn254Fr := by
  unfold Poseidon.hash at hne ⊢
  dsimp only [Id.run, Bind.bind, Pure.pure] at hne ⊢
  by_cases hsz : ((inputs.size == 0) || decide (inputs.size > 12)) = true
  · rw [ite_eq_left hsz] at hne; exact absurd rfl hne
  · rw [ite_eq_right hsz] at hne ⊢
    revert hne
    split
    · intro hne
      rename_i ret hfst
      have hret : ret = ByteArray.empty := by
        apply array_forIn_done_empty inputs ((Array.emptyWithCapacity (inputs.size + 1)).push Mont.zero) _ _ ret hfst
        intro x s
        dsimp only
        have hite : ∀ (c : Bool) (a : Array Mont.Num),
            doneEmptyStep (if c = true then ForInStep.done (some ByteArray.empty, s) else ForInStep.yield (none, a)) :=
          fun c a => by cases c <;> rfl
        by_cases h1 : (x.size == 0 || decide (x.size > 32)) = true
        · rw [ite_eq_left h1]; rfl
        · rw [ite_eq_right h1]
          by_cases hbe : bigEndian = true
          · rw [ite_eq_left hbe]; exact hite _ _
          · rw [ite_eq_right hbe]; exact hite _ _
      exact absurd hret hne
    · intro _hne
      obtain ⟨hlim, hlt, _⟩ := poseidon_leave_canonical
        (Poseidon.permute (Poseidon.parametersFor (inputs.size + 1)) _)[0]!
      refine ⟨mont_toBytes_size _ bigEndian, ?_⟩
      rw [mont_toBytes_val _ hlim bigEndian]
      exact hlt

end Proofs.CryptoSym.Poseidon
