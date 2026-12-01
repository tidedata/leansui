import Proofs.Prelude
import Crypto.Mont

/-!
# Formal Verification of 256-bit Montgomery Arithmetic (`Crypto.Mont`)

Proves:
- Limb canonicality (`MontValid`: 8 limbs, each `< 2^32`) and exact value semantics (`montVal`).
- Exact comparison (`Mont.atLeast`, `Mont.same`, `Mont.isZero`) specifications.
- Exact modular addition (`Mont.addMod`) and subtraction (`Mont.subRaw`, `Mont.subMod`) arithmetic
  specifications, canonical bounds (`< montVal m`), commutativity, and identity laws.
- Well-formedness of `Mont.mul`, `Field.enter`, `Field.leave`, `Mont.ofBytes`, and exact 32-byte
  output length of `Mont.toBytes`.

Pure Lean 4 kernel-checked proofs (no `sorry`, no custom `axiom`, no `native_decide`).
-/

namespace Proofs.CryptoCurve.Mont

/-- `2^32` as a concrete constant. -/
def B32 : Nat := 4294967296

/-- `2^64` as a concrete constant. -/
def B64 : Nat := 18446744073709551616

/-- Well-formedness predicate for `Mont.Num`: 8 limbs, each fitting in 32 bits (`< 2^32`). -/
def MontValid (a : Mont.Num) : Prop :=
  a.size = 8 ∧ ∀ i (hi : i < a.size), a[i].toNat < B32

/-- Exact natural-number value of an 8-limb 32-bit `Mont.Num` (little-endian 32-bit limbs). -/
def montVal (a : Mont.Num) : Nat :=
  a[0]!.toNat + B32 * (a[1]!.toNat + B32 * (a[2]!.toNat + B32 * (a[3]!.toNat +
  B32 * (a[4]!.toNat + B32 * (a[5]!.toNat + B32 * (a[6]!.toNat + B32 * a[7]!.toNat))))))

private theorem loop_unfold {β : Type} (b : β) (f : Unit → β → Id (ForInStep β)) :
    forIn (m := Id) Lean.Loop.mk b f =
      match f () b with
      | .done val => val
      | .yield val => forIn (m := Id) Lean.Loop.mk val f := by
  have h := congrArg Id.run (@Lean.Loop.forIn_eq_of_monadTail Id _ β _ _ Lean.Loop.mk b f)
  change (Lean.Loop.mk.forIn b f).run = _
  rw [h]
  rfl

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

private theorem uint64_toNat_lt_B64 (x : UInt64) : x.toNat < B64 := x.toBitVec.isLt

private theorem uint64_eq_of_toNat {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem uint64_mask32_lt (x : UInt64) : (x &&& (0xFFFFFFFF : UInt64)).toNat < B32 := by
  rw [UInt64.toNat_and]
  change x.toNat &&& (2 ^ 32 - 1) < 2 ^ 32
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem uint64_mask32_eq_mod (x : UInt64) :
    (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % B32 := by
  rw [UInt64.toNat_and]
  change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem uint64_shr32_eq_div (x : UInt64) :
    (x >>> (32 : UInt64)).toNat = x.toNat / B32 := by
  rw [UInt64.toNat_shiftRight]
  change x.toNat >>> 32 = x.toNat / 2 ^ 32
  exact Nat.shiftRight_eq_div_pow x.toNat 32

private theorem uint64_shr32_lt (x : UInt64) : (x >>> (32 : UInt64)).toNat < B32 := by
  rw [uint64_shr32_eq_div]
  have hx := uint64_toNat_lt_B64 x
  unfold B32 B64 at *; omega

private theorem montValid_getElem!_lt {a : Mont.Num} (ha : MontValid a) {i : Nat} (hi : i < 8) :
    a[i]!.toNat < B32 := by
  have hi' : i < a.size := by rw [ha.1]; exact hi
  rw [getElem!_pos a i hi']
  exact ha.2 i hi'

theorem montVal_lt_B256 {a : Mont.Num} (ha : MontValid a) :
    montVal a < B32 ^ 8 := by
  have h0 := montValid_getElem!_lt ha (by omega : 0 < 8)
  have h1 := montValid_getElem!_lt ha (by omega : 1 < 8)
  have h2 := montValid_getElem!_lt ha (by omega : 2 < 8)
  have h3 := montValid_getElem!_lt ha (by omega : 3 < 8)
  have h4 := montValid_getElem!_lt ha (by omega : 4 < 8)
  have h5 := montValid_getElem!_lt ha (by omega : 5 < 8)
  have h6 := montValid_getElem!_lt ha (by omega : 6 < 8)
  have h7 := montValid_getElem!_lt ha (by omega : 7 < 8)
  unfold montVal
  have step : ∀ (x y k : Nat), x < B32 → y < B32 ^ k → x + B32 * y < B32 ^ (k + 1) := by
    intro x y k hx hy
    have hpow : B32 ^ (k + 1) = B32 * B32 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hmul : B32 * (y + 1) ≤ B32 * B32 ^ k := Nat.mul_le_mul_left B32 hy
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have s7 : a[7]!.toNat < B32 ^ 1 := by simpa using h7
  exact step _ _ 7 h0 (step _ _ 6 h1 (step _ _ 5 h2 (step _ _ 4 h3
    (step _ _ 3 h4 (step _ _ 2 h5 (step _ _ 1 h6 s7))))))

private theorem limb_injective_step {x y u v : Nat} (hx : x < B32) (hy : y < B32)
    (h : x + B32 * u = y + B32 * v) : x = y ∧ u = v := by
  have hmod : (x + B32 * u) % B32 = (y + B32 * v) % B32 := congrArg (· % B32) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
  subst hmod
  have hmul : B32 * u = B32 * v := Nat.add_left_cancel h
  have hpos : 0 < B32 := by decide
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hpos hmul⟩

/-- `montVal` is injective on well-formed 8-limb `Mont.Num` values. -/
theorem montVal_injective {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b)
    (h : montVal a = montVal b) : a = b := by
  unfold montVal at h
  have ⟨h0, r0⟩ := limb_injective_step (montValid_getElem!_lt ha (by omega)) (montValid_getElem!_lt hb (by omega)) h
  have ⟨h1, r1⟩ := limb_injective_step (montValid_getElem!_lt ha (by omega)) (montValid_getElem!_lt hb (by omega)) r0
  have ⟨h2, r2⟩ := limb_injective_step (montValid_getElem!_lt ha (by omega)) (montValid_getElem!_lt hb (by omega)) r1
  have ⟨h3, r3⟩ := limb_injective_step (montValid_getElem!_lt ha (by omega)) (montValid_getElem!_lt hb (by omega)) r2
  have ⟨h4, r4⟩ := limb_injective_step (montValid_getElem!_lt ha (by omega)) (montValid_getElem!_lt hb (by omega)) r3
  have ⟨h5, r5⟩ := limb_injective_step (montValid_getElem!_lt ha (by omega)) (montValid_getElem!_lt hb (by omega)) r4
  have ⟨h6, h7⟩ := limb_injective_step (montValid_getElem!_lt ha (by omega)) (montValid_getElem!_lt hb (by omega)) r5
  apply Array.ext (by rw [ha.1, hb.1])
  intro i hi1 hi2
  have hi : i < 8 := by rw [← ha.1]; exact hi1
  have eq_bang : ∀ k (hk : k < 8), a[k]!.toNat = b[k]!.toNat →
      a[k]'(by rw [ha.1]; exact hk) = b[k]'(by rw [hb.1]; exact hk) := by
    intro k hk hnat
    rw [getElem!_pos a k (by rw [ha.1]; exact hk), getElem!_pos b k (by rw [hb.1]; exact hk)] at hnat
    exact uint64_eq_of_toNat hnat
  match i, hi with
  | 0, _ => exact eq_bang 0 (by omega) h0
  | 1, _ => exact eq_bang 1 (by omega) h1
  | 2, _ => exact eq_bang 2 (by omega) h2
  | 3, _ => exact eq_bang 3 (by omega) h3
  | 4, _ => exact eq_bang 4 (by omega) h4
  | 5, _ => exact eq_bang 5 (by omega) h5
  | 6, _ => exact eq_bang 6 (by omega) h6
  | 7, _ => exact eq_bang 7 (by omega) h7

theorem mont_zero_valid : MontValid Mont.zero := by
  refine ⟨rfl, ?_⟩
  intro i hi
  simp [Mont.zero, B32]

theorem mont_zero_val : montVal Mont.zero = 0 := rfl

theorem mont_isZero_zero : Mont.isZero Mont.zero = true := by decide

private theorem list_forIn_check {α : Type} (l : List α) (p : α → Bool) :
    (forIn (m := Id) l (none, ()) fun x _ =>
      if p x = true then .done (some false, ()) else .yield (none, ())).1 =
      if l.all (fun x => !p x) then none else some false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    dsimp only [Bind.bind, Pure.pure]
    cases hpx : p x with
    | true => simp [hpx]
    | false => simpa [hpx] using ih

private theorem mont_same_eq_all (a b : Mont.Num) :
    Mont.same a b = (List.range' 0 8 1).all (fun i => !(a[i]! != b[i]!)) := by
  unfold Mont.same
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' [0:8].start [0:8].size [0:8].step = List.range' 0 8 1 := rfl
  rw [hr]
  have hchk := list_forIn_check (List.range' 0 8 1) (fun i => a[i]! != b[i]!)
  rw [hchk]
  cases (List.range' 0 8 1).all (fun i => !(a[i]! != b[i]!)) <;> rfl

theorem mont_same_refl (a : Mont.Num) : Mont.same a a = true := by
  rw [mont_same_eq_all]
  simp [List.all_eq_true]

theorem mont_same_symm (a b : Mont.Num) : Mont.same a b = Mont.same b a := by
  rw [mont_same_eq_all, mont_same_eq_all]
  congr 1; funext i
  by_cases h : a[i]! = b[i]!
  · rw [h]
  · have h1 : (a[i]! != b[i]!) = true := by simp [h]
    have h2 : (b[i]! != a[i]!) = true := by simp [Ne.symm h]
    rw [h1, h2]

/-- `Mont.same a b = true` iff `a = b` for well-formed 8-limb numbers. -/
theorem mont_same_iff {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b) :
    Mont.same a b = true ↔ a = b := by
  rw [mont_same_eq_all, List.all_eq_true]
  constructor
  · intro hall
    apply Array.ext (by rw [ha.1, hb.1])
    intro i hi1 hi2
    have hi : i < 8 := by rw [← ha.1]; exact hi1
    have hmem : i ∈ List.range' 0 8 1 := by
      rw [List.mem_range']; exact ⟨i, hi, by omega⟩
    have hEq := hall i hmem
    simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at hEq
    rw [getElem!_pos a i hi1, getElem!_pos b i hi2] at hEq
    exact hEq
  · intro h; subst h
    intro i _; simp

/-- `Mont.isZero a = true` iff `a = Mont.zero` for well-formed 8-limb numbers. -/
theorem mont_isZero_iff {a : Mont.Num} (ha : MontValid a) :
    Mont.isZero a = true ↔ a = Mont.zero := by
  have heq : Mont.isZero a = a.toList.all (fun d => !(d != 0)) := by
    unfold Mont.isZero
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [← Array.forIn_toList]
    have hchk := list_forIn_check a.toList (fun d => d != 0)
    rw [hchk]
    cases a.toList.all (fun d => !(d != 0)) <;> rfl
  rw [heq, List.all_eq_true]
  constructor
  · intro hall
    apply Array.ext (by rw [ha.1]; rfl)
    intro i hi1 hi2
    have hmem : a[i] ∈ a.toList := Array.getElem_mem_toList hi1
    have hz := hall a[i] hmem
    simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at hz
    simp [Mont.zero, hz]
  · intro h; subst h
    intro d hd
    simp [Mont.zero] at hd
    simp [hd]

private theorem mont_atLeast_unfold (a b : Mont.Num) :
    Mont.atLeast a b =
      (if a[7]! != b[7]! then decide (b[7]! < a[7]!) else
       if a[6]! != b[6]! then decide (b[6]! < a[6]!) else
       if a[5]! != b[5]! then decide (b[5]! < a[5]!) else
       if a[4]! != b[4]! then decide (b[4]! < a[4]!) else
       if a[3]! != b[3]! then decide (b[3]! < a[3]!) else
       if a[2]! != b[2]! then decide (b[2]! < a[2]!) else
       if a[1]! != b[1]! then decide (b[1]! < a[1]!) else
       if a[0]! != b[0]! then decide (b[0]! < a[0]!) else true) := by
  unfold Mont.atLeast
  dsimp only [Id.run, Bind.bind, Pure.pure]
  let f : Unit → Option Bool × Nat → Id (ForInStep (Option Bool × Nat)) := fun _ r =>
    if r.2 > 0 then
      let i := r.2 - 1
      if (a[i]! != b[i]!) = true then .done (some (decide (a[i]! > b[i]!)), i)
      else .yield (none, i)
    else .done (none, r.2)
  have hstep : ∀ (n : Nat), n > 0 →
      forIn (m := Id) Lean.Loop.mk (none, n) f =
        if (a[n - 1]! != b[n - 1]!) = true then (some (decide (a[n - 1]! > b[n - 1]!)), n - 1)
        else forIn (m := Id) Lean.Loop.mk (none, n - 1) f := by
    intro n hn
    rw [loop_unfold]
    dsimp only [f]
    simp only [hn, ↓reduceIte]
    by_cases hneq : (a[n - 1]! != b[n - 1]!) = true
    · simp [hneq]
    · simp [hneq]
  have hzero : forIn (m := Id) Lean.Loop.mk (none, 0) f = (none, 0) := by
    rw [loop_unfold]
    dsimp only [f]
    simp
  rw [hstep 8 (by decide)]; by_cases h7 : (a[7]! != b[7]!) = true; · simp [h7]
  simp only [h7]
  rw [hstep 7 (by decide)]; by_cases h6 : (a[6]! != b[6]!) = true; · simp [h6]
  simp only [h6]
  rw [hstep 6 (by decide)]; by_cases h5 : (a[5]! != b[5]!) = true; · simp [h5]
  simp only [h5]
  rw [hstep 5 (by decide)]; by_cases h4 : (a[4]! != b[4]!) = true; · simp [h4]
  simp only [h4]
  rw [hstep 4 (by decide)]; by_cases h3 : (a[3]! != b[3]!) = true; · simp [h3]
  simp only [h3]
  rw [hstep 3 (by decide)]; by_cases h2 : (a[2]! != b[2]!) = true; · simp [h2]
  simp only [h2]
  rw [hstep 2 (by decide)]; by_cases h1 : (a[1]! != b[1]!) = true; · simp [h1]
  simp only [h1]
  rw [hstep 1 (by decide)]; by_cases h0 : (a[0]! != b[0]!) = true; · simp [h0]
  simp only [h0, hzero]
  rfl

/-- Exact value specification of `Mont.atLeast`: returns `true` iff `montVal b ≤ montVal a`. -/
theorem mont_atLeast_iff {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b) :
    Mont.atLeast a b = true ↔ montVal b ≤ montVal a := by
  rw [mont_atLeast_unfold]
  have hne : ∀ x y : UInt64, ((x != y) = true) ↔ (x.toNat ≠ y.toNat) := by
    intro x y; rw [bne_iff_ne]; constructor
    · intro h hnat; exact h (uint64_eq_of_toNat hnat)
    · intro h heq; exact h (congrArg UInt64.toNat heq)
  have h0 : (if (a[0]! != b[0]!) = true then decide (b[0]! < a[0]!) else true) =
      decide (b[0]!.toNat ≤ a[0]!.toNat) := by
    by_cases h : a[0]! = b[0]!
    · rw [h]; simp
    · have hbne : (a[0]! != b[0]!) = true := by simp [h]
      have h' : a[0]!.toNat ≠ b[0]!.toNat := (hne _ _).mp hbne
      simp only [hbne, ↓reduceIte]
      by_cases hlt0 : b[0]!.toNat < a[0]!.toNat
      · have : b[0]! < a[0]! := hlt0
        simp [this, Nat.le_of_lt hlt0]
      · have hnot : ¬ (b[0]! < a[0]!) := hlt0
        have hnot2 : ¬ (b[0]!.toNat ≤ a[0]!.toNat) := by omega
        simp [hnot, hnot2]
  have step_chain : ∀ (u v : UInt64) (P Q : Nat) (B : Nat), P < B → Q < B →
      (if (u != v) = true then decide (v < u) else decide (Q ≤ P)) =
        decide (Q + B * v.toNat ≤ P + B * u.toNat) := by
    intro u v P Q B hP hQ
    by_cases huv : u = v
    · subst huv; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hPQ : Q ≤ P
      · simp [hPQ]
      · simp [hPQ]
    · have hbne : (u != v) = true := by simp [huv]
      have huv' : u.toNat ≠ v.toNat := (hne _ _).mp hbne
      simp only [hbne, ↓reduceIte]
      by_cases hv : v.toNat < u.toNat
      · have h1 : B * (v.toNat + 1) ≤ B * u.toNat := Nat.mul_le_mul_left B hv
        rw [Nat.mul_add, Nat.mul_one] at h1
        have hle : Q + B * v.toNat ≤ P + B * u.toNat := by omega
        have hv' : v < u := hv
        simp [hv', hle]
      · have h1 : B * (u.toNat + 1) ≤ B * v.toNat := Nat.mul_le_mul_left B (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1
        have hnot : ¬ (Q + B * v.toNat ≤ P + B * u.toNat) := by omega
        have hv' : ¬ (v < u) := hv
        simp [hv', hnot]
  have add_pow_lt : ∀ (s x k : Nat), s < B32 ^ k → x < B32 → s + B32 ^ k * x < B32 ^ (k + 1) := by
    intro s x k hs hx
    rw [Nat.pow_succ]
    have hmul : B32 ^ k * (x + 1) ≤ B32 ^ k * B32 := Nat.mul_le_mul_left _ hx
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hl0 := montValid_getElem!_lt ha (by omega : 0 < 8)
  have hl1 := montValid_getElem!_lt ha (by omega : 1 < 8)
  have hl2 := montValid_getElem!_lt ha (by omega : 2 < 8)
  have hl3 := montValid_getElem!_lt ha (by omega : 3 < 8)
  have hl4 := montValid_getElem!_lt ha (by omega : 4 < 8)
  have hl5 := montValid_getElem!_lt ha (by omega : 5 < 8)
  have hl6 := montValid_getElem!_lt ha (by omega : 6 < 8)
  have hr0 := montValid_getElem!_lt hb (by omega : 0 < 8)
  have hr1 := montValid_getElem!_lt hb (by omega : 1 < 8)
  have hr2 := montValid_getElem!_lt hb (by omega : 2 < 8)
  have hr3 := montValid_getElem!_lt hb (by omega : 3 < 8)
  have hr4 := montValid_getElem!_lt hb (by omega : 4 < 8)
  have hr5 := montValid_getElem!_lt hb (by omega : 5 < 8)
  have hr6 := montValid_getElem!_lt hb (by omega : 6 < 8)
  have b1a : a[0]!.toNat < B32 ^ 1 := by simpa using hl0
  have b1b : b[0]!.toNat < B32 ^ 1 := by simpa using hr0
  have b2a := add_pow_lt _ _ 1 b1a hl1
  have b2b := add_pow_lt _ _ 1 b1b hr1
  have b3a := add_pow_lt _ _ 2 b2a hl2
  have b3b := add_pow_lt _ _ 2 b2b hr2
  have b4a := add_pow_lt _ _ 3 b3a hl3
  have b4b := add_pow_lt _ _ 3 b3b hr3
  have b5a := add_pow_lt _ _ 4 b4a hl4
  have b5b := add_pow_lt _ _ 4 b4b hr4
  have b6a := add_pow_lt _ _ 5 b5a hl5
  have b6b := add_pow_lt _ _ 5 b5b hr5
  have b7a := add_pow_lt _ _ 6 b6a hl6
  have b7b := add_pow_lt _ _ 6 b6b hr6
  rw [h0,
      step_chain a[1]! b[1]! _ _ (B32 ^ 1) b1a b1b,
      step_chain a[2]! b[2]! _ _ (B32 ^ 2) b2a b2b,
      step_chain a[3]! b[3]! _ _ (B32 ^ 3) b3a b3b,
      step_chain a[4]! b[4]! _ _ (B32 ^ 4) b4a b4b,
      step_chain a[5]! b[5]! _ _ (B32 ^ 5) b5a b5b,
      step_chain a[6]! b[6]! _ _ (B32 ^ 6) b6a b6b,
      step_chain a[7]! b[7]! _ _ (B32 ^ 7) b7a b7b]
  have horner_eq : ∀ (x : Mont.Num),
      x[0]!.toNat + B32 ^ 1 * x[1]!.toNat + B32 ^ 2 * x[2]!.toNat + B32 ^ 3 * x[3]!.toNat +
      B32 ^ 4 * x[4]!.toNat + B32 ^ 5 * x[5]!.toNat + B32 ^ 6 * x[6]!.toNat + B32 ^ 7 * x[7]!.toNat =
      montVal x := by
    intro x
    unfold montVal
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
    ac_rfl
  rw [horner_eq a, horner_eq b, decide_eq_true_eq]

private theorem sub_digit_step {ai bi bor : UInt64}
    (ha : ai.toNat < B32) (hb : bi.toNat < B32) (hbor : bor.toNat ≤ 1) :
    let d := ai + (0x100000000 : UInt64) - bi - bor
    let bo : UInt64 := if d < (0x100000000 : UInt64) then 1 else 0
    (d &&& (0xFFFFFFFF : UInt64)).toNat < B32 ∧
    bo.toNat ≤ 1 ∧
    (d &&& (0xFFFFFFFF : UInt64)).toNat + bi.toNat + bor.toNat =
      ai.toNat + B32 * bo.toNat := by
  intro d bo
  have hB : (0x100000000 : UInt64).toNat = B32 := rfl
  have hd_val : d.toNat = ai.toNat + B32 - bi.toNat - bor.toNat := by
    dsimp only [d]
    have h1 : (ai + (0x100000000 : UInt64)).toNat = ai.toNat + B32 := by
      rw [UInt64.toNat_add, hB, Nat.mod_eq_of_lt]; unfold B32 at *; omega
    have h2 : (ai + (0x100000000 : UInt64) - bi).toNat = ai.toNat + B32 - bi.toNat := by
      rw [UInt64.toNat_sub_of_le]
      · rw [h1]
      · show bi.toNat ≤ (ai + (0x100000000 : UInt64)).toNat; rw [h1]; omega
    rw [UInt64.toNat_sub_of_le]
    · rw [h2]
    · show bor.toNat ≤ (ai + (0x100000000 : UInt64) - bi).toNat; rw [h2]; omega
  refine ⟨uint64_mask32_lt d, ?_, ?_⟩
  · dsimp only [bo]; split <;> decide
  · rw [uint64_mask32_eq_mod, hd_val]
    dsimp only [bo]
    by_cases hlt : d < (0x100000000 : UInt64)
    · have hlt' : ai.toNat + B32 - bi.toNat - bor.toNat < B32 := by
        rw [← hd_val]; exact hlt
      simp only [hlt, ↓reduceIte]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt hlt']
      omega
    · have hge : B32 ≤ ai.toNat + B32 - bi.toNat - bor.toNat := by
        rw [← hd_val]; exact Nat.le_of_not_lt hlt
      simp only [hlt, ↓reduceIte]
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0, Nat.mul_zero, Nat.add_zero]
      have hsub : (ai.toNat + B32 - bi.toNat - bor.toNat) % B32 =
          ai.toNat - bi.toNat - bor.toNat := by
        have heq : ai.toNat + B32 - bi.toNat - bor.toNat =
            (ai.toNat - bi.toNat - bor.toNat) + B32 := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]; omega

private theorem add_digit_step {ai bi car : UInt64}
    (ha : ai.toNat < B32) (hb : bi.toNat < B32) (hcar : car.toNat ≤ 1) :
    let t := ai + bi + car
    (t &&& (0xFFFFFFFF : UInt64)).toNat < B32 ∧
    (t >>> (32 : UInt64)).toNat ≤ 1 ∧
    (t &&& (0xFFFFFFFF : UInt64)).toNat + B32 * (t >>> (32 : UInt64)).toNat =
      ai.toNat + bi.toNat + car.toNat := by
  intro t
  have ht : t.toNat = ai.toNat + bi.toNat + car.toNat := by
    dsimp only [t]
    have h1 : (ai + bi).toNat = ai.toNat + bi.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; unfold B32 at *; omega
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt]; unfold B32 at *; omega
  refine ⟨uint64_mask32_lt t, ?_, ?_⟩
  · rw [uint64_shr32_eq_div, ht]; unfold B32 at *; omega
  · rw [uint64_mask32_eq_mod, uint64_shr32_eq_div, ht]
    have hdm := Nat.mod_add_div (ai.toNat + bi.toNat + car.toNat) B32
    omega

private def subStep (a b : Mont.Num) (p : Mont.Num × UInt64) (i : Nat) : Mont.Num × UInt64 :=
  let d := a[i]! + (0x100000000 : UInt64) - b[i]! - p.2
  (p.1.push (d &&& (0xFFFFFFFF : UInt64)), if d < (0x100000000 : UInt64) then (1 : UInt64) else 0)

private def addStep (a b : Mont.Num) (p : Mont.Num × UInt64) (i : Nat) : Mont.Num × UInt64 :=
  let t := a[i]! + b[i]! + p.2
  (p.1.push (t &&& (0xFFFFFFFF : UInt64)), t >>> (32 : UInt64))

private theorem foldl_subStep_valid (a b : Mont.Num) (l : List Nat) (acc : Mont.Num) (bor : UInt64)
    (hacc : ∀ i (hi : i < acc.size), acc[i].toNat < B32) :
    let res := l.foldl (subStep a b) (acc, bor)
    res.1.size = acc.size + l.length ∧ ∀ i (hi : i < res.1.size), res.1[i].toNat < B32 := by
  induction l generalizing acc bor with
  | nil => exact ⟨by simp, hacc⟩
  | cons x xs ih =>
    dsimp only [List.foldl, subStep]
    let d := a[x]! + (0x100000000 : UInt64) - b[x]! - bor
    have hpush : ∀ i (hi : i < (acc.push (d &&& 0xFFFFFFFF)).size),
        (acc.push (d &&& 0xFFFFFFFF))[i].toNat < B32 := by
      intro i hi
      rw [Array.getElem_push]
      split
      · rename_i hlt; exact hacc i hlt
      · exact uint64_mask32_lt _
    have ⟨hsz, hall⟩ := ih (acc.push (d &&& 0xFFFFFFFF)) (if d < (0x100000000 : UInt64) then 1 else 0) hpush
    rw [Array.size_push] at hsz
    exact ⟨by rw [hsz, List.length_cons]; omega, hall⟩

private theorem foldl_addStep_valid (a b : Mont.Num) (l : List Nat) (acc : Mont.Num) (car : UInt64)
    (hacc : ∀ i (hi : i < acc.size), acc[i].toNat < B32) :
    let res := l.foldl (addStep a b) (acc, car)
    res.1.size = acc.size + l.length ∧ ∀ i (hi : i < res.1.size), res.1[i].toNat < B32 := by
  induction l generalizing acc car with
  | nil => exact ⟨by simp, hacc⟩
  | cons x xs ih =>
    dsimp only [List.foldl, addStep]
    let t := a[x]! + b[x]! + car
    have hpush : ∀ i (hi : i < (acc.push (t &&& 0xFFFFFFFF)).size),
        (acc.push (t &&& 0xFFFFFFFF))[i].toNat < B32 := by
      intro i hi
      rw [Array.getElem_push]
      split
      · rename_i hlt; exact hacc i hlt
      · exact uint64_mask32_lt _
    have ⟨hsz, hall⟩ := ih (acc.push (t &&& 0xFFFFFFFF)) (t >>> 32) hpush
    rw [Array.size_push] at hsz
    exact ⟨by rw [hsz, List.length_cons]; omega, hall⟩

private def prefixVal (x : Mont.Num) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixVal x n + B32 ^ n * x[n]!.toNat

private theorem prefixVal_8_eq_montVal (x : Mont.Num) : prefixVal x 8 = montVal x := by
  simp only [prefixVal, montVal, Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_add, Nat.zero_add]
  ac_rfl

private theorem foldl_subStep_val {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b) :
    ∀ (n : Nat), n ≤ 8 →
      let res := (List.range n).foldl (subStep a b) (Array.emptyWithCapacity 8, (0 : UInt64))
      res.1.size = n ∧ res.2.toNat ≤ 1 ∧
      prefixVal res.1 n + prefixVal b n = prefixVal a n + B32 ^ n * res.2.toNat := by
  intro n hn
  induction n with
  | zero =>
    refine ⟨rfl, ?_, by simp [prefixVal]⟩
    show (0 : UInt64).toNat ≤ 1; decide
  | succ k ih =>
    have hk : k ≤ 8 := by omega
    have ⟨hsz, hbor, heq⟩ := ih hk
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    generalize hp : (List.range k).foldl (subStep a b) (Array.emptyWithCapacity 8, 0) = p at hsz hbor heq ⊢
    dsimp only [subStep]
    have ⟨_, hbo, hdig⟩ := sub_digit_step
      (montValid_getElem!_lt ha (by omega : k < 8))
      (montValid_getElem!_lt hb (by omega : k < 8)) hbor
    have hpref_push : ∀ (m : Nat) (arr : Mont.Num) (v : UInt64), m ≤ arr.size →
        prefixVal (arr.push v) m = prefixVal arr m := by
      intro m arr v hm
      induction m with
      | zero => rfl
      | succ j ihj =>
        simp only [prefixVal]
        rw [ihj (by omega)]
        have hj1 : j < arr.size := by omega
        have hj2 : j < (arr.push v).size := by rw [Array.size_push]; omega
        rw [getElem!_pos (arr.push v) j hj2, getElem!_pos arr j hj1, Array.getElem_push_lt hj1]
    let v := (a[k]! + 0x100000000 - b[k]! - p.2) &&& 0xFFFFFFFF
    have hlast : (p.1.push v)[k]! = v := by
      have hk2 : k < (p.1.push v).size := by rw [Array.size_push, hsz]; omega
      rw [getElem!_pos (p.1.push v) k hk2, Array.getElem_push]
      simp [hsz]
    refine ⟨by rw [Array.size_push, hsz], hbo, ?_⟩
    simp only [prefixVal]
    rw [hpref_push k p.1 v (by omega), hlast]
    dsimp only [v]
    have hpow : B32 ^ (k + 1) = B32 ^ k * B32 := Nat.pow_succ B32 k
    rw [hpow]
    have hmul := congrArg (B32 ^ k * ·) hdig
    simp only [Nat.mul_add] at hmul
    rw [← Nat.mul_assoc] at hmul
    omega

private theorem foldl_addStep_val {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b) :
    ∀ (n : Nat), n ≤ 8 →
      let res := (List.range n).foldl (addStep a b) (Array.emptyWithCapacity 8, (0 : UInt64))
      res.1.size = n ∧ res.2.toNat ≤ 1 ∧
      prefixVal res.1 n + B32 ^ n * res.2.toNat = prefixVal a n + prefixVal b n := by
  intro n hn
  induction n with
  | zero =>
    refine ⟨rfl, ?_, by simp [prefixVal]⟩
    show (0 : UInt64).toNat ≤ 1; decide
  | succ k ih =>
    have hk : k ≤ 8 := by omega
    have ⟨hsz, hcar, heq⟩ := ih hk
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    generalize hp : (List.range k).foldl (addStep a b) (Array.emptyWithCapacity 8, 0) = p at hsz hcar heq ⊢
    dsimp only [addStep]
    have ⟨_, hco, hdig⟩ := add_digit_step
      (montValid_getElem!_lt ha (by omega : k < 8))
      (montValid_getElem!_lt hb (by omega : k < 8)) hcar
    have hpref_push : ∀ (m : Nat) (arr : Mont.Num) (v : UInt64), m ≤ arr.size →
        prefixVal (arr.push v) m = prefixVal arr m := by
      intro m arr v hm
      induction m with
      | zero => rfl
      | succ j ihj =>
        simp only [prefixVal]
        rw [ihj (by omega)]
        have hj1 : j < arr.size := by omega
        have hj2 : j < (arr.push v).size := by rw [Array.size_push]; omega
        rw [getElem!_pos (arr.push v) j hj2, getElem!_pos arr j hj1, Array.getElem_push_lt hj1]
    let v := (a[k]! + b[k]! + p.2) &&& 0xFFFFFFFF
    have hlast : (p.1.push v)[k]! = v := by
      have hk2 : k < (p.1.push v).size := by rw [Array.size_push, hsz]; omega
      rw [getElem!_pos (p.1.push v) k hk2, Array.getElem_push]
      simp [hsz]
    refine ⟨by rw [Array.size_push, hsz], hco, ?_⟩
    simp only [prefixVal]
    rw [hpref_push k p.1 v (by omega), hlast]
    dsimp only [v]
    have hpow : B32 ^ (k + 1) = B32 ^ k * B32 := Nat.pow_succ B32 k
    rw [hpow]
    have hmul := congrArg (B32 ^ k * ·) hdig
    simp only [Nat.mul_add] at hmul
    rw [← Nat.mul_assoc] at hmul
    omega

private theorem range'_0_8_eq_range : List.range' [0:8].start [0:8].size [0:8].step = List.range 8 := rfl

private theorem mont_subRaw_eq_foldl (a b : Mont.Num) :
    Mont.subRaw a b = ((List.range 8).foldl (subStep a b) (Array.emptyWithCapacity 8, (0 : UInt64))).1 := by
  unfold Mont.subRaw
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have h := range_forIn_yield [0:8] (Array.emptyWithCapacity 8, (0 : UInt64)) (fun i p => subStep a b p i)
  exact congrArg Prod.fst (h.trans (by rw [range'_0_8_eq_range]))

theorem mont_subRaw_valid (a b : Mont.Num) : MontValid (Mont.subRaw a b) := by
  rw [mont_subRaw_eq_foldl]
  have ⟨hsz, hall⟩ := foldl_subStep_valid a b (List.range 8) (Array.emptyWithCapacity 8) 0
    (by intro i hi; simp at hi)
  exact ⟨by simpa [List.length_range] using hsz, hall⟩

/-- Exact arithmetic specification of `Mont.subRaw`: for `montVal b ≤ montVal a`,
    `montVal (Mont.subRaw a b) = montVal a - montVal b`. -/
theorem mont_subRaw_spec {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b)
    (hle : montVal b ≤ montVal a) :
    montVal (Mont.subRaw a b) = montVal a - montVal b := by
  have hval := montVal_lt_B256 (mont_subRaw_valid a b)
  rw [mont_subRaw_eq_foldl] at hval ⊢
  have ⟨_, hbor, heq⟩ := foldl_subStep_val ha hb 8 (Nat.le_refl 8)
  rw [prefixVal_8_eq_montVal, prefixVal_8_eq_montVal, prefixVal_8_eq_montVal] at heq
  have ha_lt := montVal_lt_B256 ha
  have hbor0 : ((List.range 8).foldl (subStep a b) (Array.emptyWithCapacity 8, 0)).2.toNat = 0 := by
    have hcases : ((List.range 8).foldl (subStep a b) (Array.emptyWithCapacity 8, 0)).2.toNat = 0 ∨
        ((List.range 8).foldl (subStep a b) (Array.emptyWithCapacity 8, 0)).2.toNat = 1 := by omega
    rcases hcases with h0 | h1
    · exact h0
    · rw [h1, Nat.mul_one] at heq; omega
  rw [hbor0, Nat.mul_zero, Nat.add_zero] at heq
  omega

private theorem mont_addMod_eq_foldl (m a b : Mont.Num) :
    let p1 := (List.range 8).foldl (addStep a b) (Array.emptyWithCapacity 8, (0 : UInt64))
    Mont.addMod m a b =
      if (p1.2 != 0 || Mont.atLeast p1.1 m) = true then
        ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, (0 : UInt64))).1
      else p1.1 := by
  unfold Mont.addMod
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have h1 : forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64))
      (fun i __s => ForInStep.yield
        (Array.push __s.1 (a[i]! + b[i]! + __s.2 &&& 0xFFFFFFFF), (a[i]! + b[i]! + __s.2) >>> 32)) =
      (List.range 8).foldl (addStep a b) (Array.emptyWithCapacity 8, (0 : UInt64)) :=
    (range_forIn_yield [0:8] _ (fun i p => addStep a b p i)).trans (by rw [range'_0_8_eq_range])
  have h2 : ∀ out : Mont.Num,
      forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64))
      (fun i __s => ForInStep.yield
        (Array.push __s.1 (out[i]! + (0x100000000 : UInt64) - m[i]! - __s.2 &&& (0xFFFFFFFF : UInt64)),
          if out[i]! + (0x100000000 : UInt64) - m[i]! - __s.2 < (0x100000000 : UInt64) then (1 : UInt64) else 0)) =
      (List.range 8).foldl (subStep out m) (Array.emptyWithCapacity 8, (0 : UInt64)) :=
    fun out => (range_forIn_yield [0:8] _ (fun i p => subStep out m p i)).trans (by rw [range'_0_8_eq_range])
  rw [h1]
  split
  · exact congrArg Prod.fst (h2 _)
  · rfl

theorem mont_addMod_valid (m a b : Mont.Num) : MontValid (Mont.addMod m a b) := by
  rw [mont_addMod_eq_foldl]
  split
  · have ⟨hsz, hall⟩ := foldl_subStep_valid
      ((List.range 8).foldl (addStep a b) (Array.emptyWithCapacity 8, 0)).1 m
      (List.range 8) (Array.emptyWithCapacity 8) 0 (by intro i hi; simp at hi)
    exact ⟨by simpa [List.length_range] using hsz, hall⟩
  · have ⟨hsz, hall⟩ := foldl_addStep_valid a b (List.range 8) (Array.emptyWithCapacity 8) 0
      (by intro i hi; simp at hi)
    exact ⟨by simpa [List.length_range] using hsz, hall⟩

/-- Exact arithmetic specification of `Mont.addMod`: for canonical `a, b < m`,
    `Mont.addMod m a b` is canonical (`< montVal m`) and equals `(montVal a + montVal b) % montVal m`. -/
theorem mont_addMod_spec {m a b : Mont.Num} (hm : MontValid m) (ha : MontValid a) (hb : MontValid b)
    (ham : montVal a < montVal m) (hbm : montVal b < montVal m) :
    montVal (Mont.addMod m a b) = (montVal a + montVal b) % montVal m ∧
    montVal (Mont.addMod m a b) < montVal m := by
  rw [mont_addMod_eq_foldl]
  have hp1_valid_raw : MontValid ((List.range 8).foldl (addStep a b) (Array.emptyWithCapacity 8, (0 : UInt64))).1 := by
    have ⟨hsz, hall⟩ := foldl_addStep_valid a b (List.range 8) (Array.emptyWithCapacity 8) 0
      (by intro i hi; simp at hi)
    exact ⟨by simpa [List.length_range] using hsz, hall⟩
  have ⟨_, hcar, hadd_eq⟩ := foldl_addStep_val ha hb 8 (Nat.le_refl 8)
  rw [prefixVal_8_eq_montVal, prefixVal_8_eq_montVal, prefixVal_8_eq_montVal] at hadd_eq
  generalize hp1_def : (List.range 8).foldl (addStep a b) (Array.emptyWithCapacity 8, (0 : UInt64)) = p1 at hp1_valid_raw hcar hadd_eq ⊢
  have hp1_valid : MontValid p1.1 := hp1_valid_raw
  have hm_lt := montVal_lt_B256 hm
  have hp1_lt := montVal_lt_B256 hp1_valid
  have hmod_lt : ∀ x, x < montVal m → x % montVal m = x := fun _ hx => Nat.mod_eq_of_lt hx
  have hmod_ge : ∀ x, montVal m ≤ x → x < 2 * montVal m → x % montVal m = x - montVal m := by
    intro x hge hlt
    have heq : x = (x - montVal m) + montVal m := by omega
    calc x % montVal m
        = ((x - montVal m) + montVal m) % montVal m := congrArg (· % montVal m) heq
      _ = (x - montVal m) % montVal m := Nat.add_mod_right _ _
      _ = x - montVal m := Nat.mod_eq_of_lt (by omega)
  by_cases hcond : (p1.2 != 0 || Mont.atLeast p1.1 m) = true
  · simp only [hcond, ↓reduceIte]
    have ⟨_, hbor, hsub_eq⟩ := foldl_subStep_val hp1_valid hm 8 (Nat.le_refl 8)
    rw [prefixVal_8_eq_montVal, prefixVal_8_eq_montVal, prefixVal_8_eq_montVal] at hsub_eq
    have hres_valid : MontValid ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, 0)).1 := by
      have ⟨hsz, hall⟩ := foldl_subStep_valid p1.1 m (List.range 8) (Array.emptyWithCapacity 8) 0
        (by intro i hi; simp at hi)
      exact ⟨by simpa [List.length_range] using hsz, hall⟩
    have hres_lt := montVal_lt_B256 hres_valid
    have hge_ab : montVal m ≤ montVal a + montVal b := by
      rcases Bool.or_eq_true_iff.mp hcond with hnz | hat
      · have hne0 : p1.2.toNat ≠ 0 := by
          intro hz; have : p1.2 = 0 := uint64_eq_of_toNat hz; simp [this] at hnz
        have hc1 : p1.2.toNat = 1 := by omega
        rw [hc1, Nat.mul_one] at hadd_eq
        omega
      · have hle := (mont_atLeast_iff hp1_valid hm).mp hat
        have : 0 ≤ B32 ^ 8 * p1.2.toNat := Nat.zero_le _
        omega
    have hbor_eq_car : ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, 0)).2.toNat = p1.2.toNat := by
      have hcases : p1.2.toNat = 0 ∨ p1.2.toNat = 1 := by omega
      have hbcases : ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, 0)).2.toNat = 0 ∨
          ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, 0)).2.toNat = 1 := by omega
      rcases hcases with hc0 | hc1
      · rw [hc0, Nat.mul_zero, Nat.add_zero] at hadd_eq
        rcases hbcases with hb0 | hb1
        · omega
        · rw [hb1, Nat.mul_one] at hsub_eq; omega
      · rw [hc1, Nat.mul_one] at hadd_eq
        rcases hbcases with hb0 | hb1
        · rw [hb0, Nat.mul_zero, Nat.add_zero] at hsub_eq; omega
        · omega
    rw [hbor_eq_car] at hsub_eq
    have hval_eq : montVal ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, 0)).1 =
        montVal a + montVal b - montVal m := by omega
    rw [hval_eq, hmod_ge (montVal a + montVal b) hge_ab (by omega)]
    exact ⟨rfl, by omega⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hc0 : p1.2 = 0 := by
      by_cases hne : p1.2 = 0
      · exact hne
      · have : (p1.2 != 0) = true := by simp [hne]
        simp [this] at hcond
    have hat_false : Mont.atLeast p1.1 m = false := by
      cases h : Mont.atLeast p1.1 m with
      | false => rfl
      | true => simp [h] at hcond
    have hlt_m : montVal p1.1 < montVal m := by
      by_cases hlt : montVal p1.1 < montVal m
      · exact hlt
      · have hat_t := (mont_atLeast_iff hp1_valid hm).mpr (Nat.le_of_not_lt hlt)
        rw [hat_t] at hat_false; exact Bool.noConfusion hat_false
    have hc0_nat : p1.2.toNat = 0 := by rw [hc0]; rfl
    rw [hc0_nat, Nat.mul_zero, Nat.add_zero] at hadd_eq
    rw [hadd_eq, hmod_lt _ (by omega)]
    exact ⟨rfl, by omega⟩

theorem mont_addMod_comm {m a b : Mont.Num} (hm : MontValid m) (ha : MontValid a) (hb : MontValid b)
    (ham : montVal a < montVal m) (hbm : montVal b < montVal m) :
    Mont.addMod m a b = Mont.addMod m b a := by
  apply montVal_injective (mont_addMod_valid m a b) (mont_addMod_valid m b a)
  rw [(mont_addMod_spec hm ha hb ham hbm).1, (mont_addMod_spec hm hb ha hbm ham).1, Nat.add_comm]

theorem mont_addMod_zero {m a : Mont.Num} (hm : MontValid m) (ha : MontValid a)
    (ham : montVal a < montVal m) :
    Mont.addMod m a Mont.zero = a := by
  apply montVal_injective (mont_addMod_valid m a Mont.zero) ha
  have ⟨hspec, _⟩ := mont_addMod_spec hm ha mont_zero_valid ham (by rw [mont_zero_val]; omega)
  rw [hspec, mont_zero_val, Nat.add_zero, Nat.mod_eq_of_lt ham]

theorem mont_zero_addMod {m a : Mont.Num} (hm : MontValid m) (ha : MontValid a)
    (ham : montVal a < montVal m) :
    Mont.addMod m Mont.zero a = a := by
  rw [mont_addMod_comm hm mont_zero_valid ha (by rw [mont_zero_val]; omega) ham]
  exact mont_addMod_zero hm ha ham

theorem mont_subMod_valid (m a b : Mont.Num) : MontValid (Mont.subMod m a b) := by
  unfold Mont.subMod
  split
  · exact mont_subRaw_valid a b
  · exact mont_subRaw_valid m (Mont.subRaw b a)

/-- Exact arithmetic specification of `Mont.subMod`: for canonical `a, b < m`,
    `Mont.subMod m a b` is canonical (`< montVal m`) and equals the exact modular difference. -/
theorem mont_subMod_spec {m a b : Mont.Num} (hm : MontValid m) (ha : MontValid a) (hb : MontValid b)
    (ham : montVal a < montVal m) (hbm : montVal b < montVal m) :
    montVal (Mont.subMod m a b) =
      (if montVal b ≤ montVal a then montVal a - montVal b else montVal m - (montVal b - montVal a)) ∧
    montVal (Mont.subMod m a b) < montVal m := by
  unfold Mont.subMod
  by_cases hle : montVal b ≤ montVal a
  · have hat : Mont.atLeast a b = true := (mont_atLeast_iff ha hb).mpr hle
    simp only [hat, ↓reduceIte, hle]
    rw [mont_subRaw_spec ha hb hle]
    exact ⟨rfl, by omega⟩
  · have hat : Mont.atLeast a b = false := by
      cases h : Mont.atLeast a b with
      | false => rfl
      | true => exact absurd ((mont_atLeast_iff ha hb).mp h) hle
    simp only [hat, Bool.false_eq_true, ↓reduceIte, hle]
    have hba : montVal a ≤ montVal b := by omega
    have hv_ba : MontValid (Mont.subRaw b a) := mont_subRaw_valid b a
    have hval_ba : montVal (Mont.subRaw b a) = montVal b - montVal a := mont_subRaw_spec hb ha hba
    have hle_m : montVal (Mont.subRaw b a) ≤ montVal m := by omega
    rw [mont_subRaw_spec hm hv_ba hle_m, hval_ba]
    exact ⟨rfl, by omega⟩

theorem mont_subMod_self {m a : Mont.Num} (hm : MontValid m) (ha : MontValid a)
    (ham : montVal a < montVal m) :
    Mont.subMod m a a = Mont.zero := by
  apply montVal_injective (mont_subMod_valid m a a) mont_zero_valid
  have ⟨hspec, _⟩ := mont_subMod_spec hm ha ha ham ham
  rw [hspec, mont_zero_val]
  simp

theorem mont_subMod_zero {m a : Mont.Num} (hm : MontValid m) (ha : MontValid a)
    (ham : montVal a < montVal m) :
    Mont.subMod m a Mont.zero = a := by
  apply montVal_injective (mont_subMod_valid m a Mont.zero) ha
  have ⟨hspec, _⟩ := mont_subMod_spec hm ha mont_zero_valid ham (by rw [mont_zero_val]; omega)
  rw [hspec, mont_zero_val]
  simp

private theorem montValid_of_words (w0 w1 w2 w3 : UInt64) :
    MontValid #[w0 &&& 0xFFFFFFFF, w0 >>> 32, w1 &&& 0xFFFFFFFF, w1 >>> 32,
                w2 &&& 0xFFFFFFFF, w2 >>> 32, w3 &&& 0xFFFFFFFF, w3 >>> 32] := by
  refine ⟨rfl, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ => exact uint64_mask32_lt w0
  | 1, _ => exact uint64_shr32_lt w0
  | 2, _ => exact uint64_mask32_lt w1
  | 3, _ => exact uint64_shr32_lt w1
  | 4, _ => exact uint64_mask32_lt w2
  | 5, _ => exact uint64_shr32_lt w2
  | 6, _ => exact uint64_mask32_lt w3
  | 7, _ => exact uint64_shr32_lt w3

private theorem montValid_ite_words (over : Bool) (w0 w1 w2 w3 u0 u1 u2 u3 : UInt64) :
    MontValid (if over = true then
      #[w0 &&& 0xFFFFFFFF, w0 >>> 32, w1 &&& 0xFFFFFFFF, w1 >>> 32,
        w2 &&& 0xFFFFFFFF, w2 >>> 32, w3 &&& 0xFFFFFFFF, w3 >>> 32]
    else
      #[u0 &&& 0xFFFFFFFF, u0 >>> 32, u1 &&& 0xFFFFFFFF, u1 >>> 32,
        u2 &&& 0xFFFFFFFF, u2 >>> 32, u3 &&& 0xFFFFFFFF, u3 >>> 32]) := by
  cases over <;> exact montValid_of_words _ _ _ _

/-- `Mont.mul` always outputs a well-formed 8-limb 32-bit `Mont.Num` (each limb `< 2^32`). -/
theorem mont_mul_valid (f : Mont.Field) (a b : Mont.Num) : MontValid (Mont.mul f a b) := by
  unfold Mont.mul
  exact montValid_ite_words _ _ _ _ _ _ _ _ _

theorem mont_enter_valid (f : Mont.Field) (a : Mont.Num) : MontValid (f.enter a) :=
  mont_mul_valid f a f.square

theorem mont_leave_valid (f : Mont.Field) (a : Mont.Num) : MontValid (f.leave a) :=
  mont_mul_valid f a #[1, 0, 0, 0, 0, 0, 0, 0]

private theorem foldl_push_byte_size {α : Type} (f : α → UInt8) (l : List α) (b : ByteArray) :
    (l.foldl (fun acc x => acc.push (f x)) b).size = b.size + l.length := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, List.length_cons, ih, ByteArray.size_push]; omega

private theorem byteArray_size_emptyWithCapacity (n : Nat) :
    (ByteArray.emptyWithCapacity n).size = 0 := rfl

/-- `Mont.toBytes` always emits exactly 32 bytes. -/
theorem mont_toBytes_size (a : Mont.Num) (bigEndian : Bool) :
    (Mont.toBytes a bigEndian).size = 32 := by
  unfold Mont.toBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_push_byte_size]
  simp [byteArray_size_emptyWithCapacity, List.length_range']

/-- `Mont.ofBytes` always produces an 8-limb `Mont.Num` with every limb `< 2^32`. -/
theorem mont_ofBytes_valid (b : ByteArray) (o : Nat) (bigEndian : Bool) :
    MontValid (Mont.ofBytes b o bigEndian) := by
  have hbyte_or : ∀ (x : UInt8) (k : Nat) (d : UInt64), k < 4 → d.toNat < B32 →
      (d ||| (x.toUInt64 <<< (8 * k).toUInt64)).toNat < B32 := by
    intro x k d hk hd
    have hx : x.toUInt64.toNat < 256 := x.toBitVec.isLt
    have hshift : (x.toUInt64 <<< (8 * k).toUInt64).toNat < B32 := by
      rw [UInt64.toNat_shiftLeft]
      have h8k : (8 * k).toUInt64.toNat % 64 = 8 * k := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat']
        have hk2 : (8 * k) % 2 ^ 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
        rw [hk2, Nat.mod_eq_of_lt (by omega)]
      rw [h8k, Nat.shiftLeft_eq]
      have hpow : x.toUInt64.toNat * 2 ^ (8 * k) < B32 := by
        have h1 : 2 ^ (8 * k) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : x.toUInt64.toNat * 2 ^ (8 * k) ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) h1
        unfold B32; omega
      rw [Nat.mod_eq_of_lt (by unfold B32 at hpow; omega)]
      exact hpow
    rw [UInt64.toNat_or]
    change d.toNat < 2 ^ 32 at hd
    change (x.toUInt64 <<< (8 * k).toUInt64).toNat < 2 ^ 32 at hshift
    exact Nat.or_lt_two_pow hd hshift
  have hinner : ∀ (i : Nat),
      (forIn (m := Id) [0:4] (0 : UInt64) fun k d =>
        .yield (d ||| (b[if bigEndian = true then o + 31 - (4 * i + k) else o + 4 * i + k]!.toUInt64 <<<
          (8 * k).toUInt64))).toNat < B32 := by
    intro i
    rw [range_forIn_yield]
    have hr : List.range' [0:4].start [0:4].size [0:4].step = [0, 1, 2, 3] := rfl
    rw [hr]
    simp only [List.foldl]
    apply hbyte_or _ 3 _ (by decide)
    apply hbyte_or _ 2 _ (by decide)
    apply hbyte_or _ 1 _ (by decide)
    apply hbyte_or _ 0 _ (by decide)
    decide
  unfold Mont.ofBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hfold : ∀ (l : List Nat) (acc : Mont.Num),
      (∀ j (hj : j < acc.size), acc[j].toNat < B32) →
      let res := l.foldl (fun out i =>
        out.push (forIn (m := Id) [0:4] (0 : UInt64) fun k d =>
          .yield (d ||| (b[if bigEndian = true then o + 31 - (4 * i + k) else o + 4 * i + k]!.toUInt64 <<<
            (8 * k).toUInt64)))) acc
      res.size = acc.size + l.length ∧ ∀ j (hj : j < res.size), res[j].toNat < B32 := by
    intro l
    induction l with
    | nil => intro acc hacc; exact ⟨by simp, hacc⟩
    | cons x xs ih =>
      intro acc hacc
      dsimp only [List.foldl]
      let elem := forIn (m := Id) [0:4] (0 : UInt64) fun k d =>
        .yield (d ||| (b[if bigEndian = true then o + 31 - (4 * x + k) else o + 4 * x + k]!.toUInt64 <<<
          (8 * k).toUInt64))
      have hpush : ∀ j (hj : j < (acc.push elem).size), (acc.push elem)[j].toNat < B32 := by
        intro j hj
        rw [Array.getElem_push]
        split
        · rename_i hlt; exact hacc j hlt
        · exact hinner x
      have ⟨hsz, hall⟩ := ih (acc.push elem) hpush
      rw [Array.size_push] at hsz
      exact ⟨by rw [hsz, List.length_cons]; omega, hall⟩
  have ⟨hsz, hall⟩ := hfold (List.range' [0:8].start [0:8].size [0:8].step) (Array.emptyWithCapacity 8) (by intro j hj; simp at hj)
  exact ⟨by rw [hsz]; rfl, hall⟩

end Proofs.CryptoCurve.Mont
