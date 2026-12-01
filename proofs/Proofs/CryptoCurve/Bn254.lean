import Proofs.Prelude
import Crypto.Bn254

/-!
# Formal Verification of BN254 (`alt_bn128`) Field, Curve & Pairing (`Crypto.Bn254`)

Covers `Crypto.Bn254`:
- Prime `p` (254-bit, `p ≡ 3 (mod 4)`, `p ≡ 1 (mod 6)`), group order `r < p`, and exponent constants
  (`thirdOfPMinus1`, `halfOfPMinus1`, `fsqrt` exponent `(p+1)/4`).
- Base field `Fq` canonicality (`< p`), modular addition/subtraction/negation laws, negation involution,
  and square root soundness (`fsqrt`).
- Quadratic extension `Fq2` canonicality, additive ring laws, negation & conjugation involutions,
  and conjugation additivity.
- Curve `G1` & twist `G2` infinity identities, doubling/addition guards, `G2` subgroup check on infinity,
  serialization length guarantees (`g1ToBytes` = 64 bytes, `bytesOf` = 32 bytes, `zeroBytes n` = `n`),
  and wire flag/range rejection (`g1OfBytes`, `convert`).
- Target group `Fq12` size/identity invariants (`one12`, `isOne12`, `conj12`, `timesW`, `mul12`),
  `conj12` involution, and empty `pairingCheck`.

Pure Lean 4 kernel-checked proofs (no `sorry`, no custom `axiom`, no `native_decide`).
-/

namespace Proofs.CryptoCurve.Bn254

private def B32 : Nat := 4294967296
private def B64 : Nat := 18446744073709551616

/-- Well-formed 8-limb 32-bit `Mont.Num`. -/
def MontValid (a : Mont.Num) : Prop :=
  a.size = 8 ∧ ∀ i (hi : i < a.size), a[i].toNat < B32

/-- Exact natural-number value of an 8-limb little-endian `Mont.Num`. -/
def montVal (a : Mont.Num) : Nat :=
  a[0]!.toNat + B32 * (a[1]!.toNat + B32 * (a[2]!.toNat + B32 * (a[3]!.toNat +
  B32 * (a[4]!.toNat + B32 * (a[5]!.toNat + B32 * (a[6]!.toNat + B32 * a[7]!.toNat))))))

/-- Concrete BN254 base field prime `p`. -/
def pVal : Nat := montVal Bn254.p

/-- Concrete BN254 scalar subgroup order `r`. -/
def rVal : Nat := montVal Bn254.order

/-- Canonical BN254 base field element: well-formed 8 limbs and `< p`. -/
def FqCanon (a : Bn254.Fq) : Prop := MontValid a ∧ montVal a < pVal

/-- Canonical BN254 `Fq2` element. -/
def Fq2Canon (a : Bn254.Fq2) : Prop := FqCanon a.a ∧ FqCanon a.b

/-- Canonical BN254 `Fq12` element: 12 canonical `Fq` coefficients. -/
def Fq12Canon (x : Bn254.Fq12) : Prop :=
  x.size = 12 ∧ ∀ i (hi : i < x.size), FqCanon x[i]

-- ============================================================================
-- Private Mont / Loop Bootstrap
-- ============================================================================

private theorem loop_unfold {β : Type} (b : β) (f : Unit → β → Id (ForInStep β)) :
    forIn (m := Id) Lean.Loop.mk b f =
      match f () b with
      | .done val => val
      | .yield val => forIn (m := Id) Lean.Loop.mk val f := by
  have h := congrArg Id.run (@Lean.Loop.forIn_eq_of_monadTail Id _ β _ _ Lean.Loop.mk b f)
  change (Lean.Loop.mk.forIn b f).run = _
  rw [h]; rfl

private theorem list_forIn_yield_eq_foldl {α β : Type} (l : List α) (init : β) (step : α → β → β) :
    forIn (m := Id) l init (fun a b => .yield (step a b)) =
      l.foldl (fun b a => step a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simpa [List.forIn_cons, bind, pure] using ih (step x init)

private theorem range_forIn_yield {β : Type} (r : Std.Legacy.Range) (init : β) (step : Nat → β → β) :
    forIn (m := Id) r init (fun i b => .yield (step i b)) =
      (List.range' r.start r.size r.step).foldl (fun b i => step i b) init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_forIn_yield_eq_foldl _ init step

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

private theorem uint64_eq_of_toNat {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem uint64_mask32_lt (x : UInt64) : (x &&& (0xFFFFFFFF : UInt64)).toNat < B32 := by
  rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 32 - 1) < 2 ^ 32
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)

private theorem uint64_mask32_eq_mod (x : UInt64) :
    (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % B32 := by
  rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem uint64_shr32_eq_div (x : UInt64) :
    (x >>> (32 : UInt64)).toNat = x.toNat / B32 := by
  rw [UInt64.toNat_shiftRight]; change x.toNat >>> 32 = x.toNat / 2 ^ 32
  exact Nat.shiftRight_eq_div_pow x.toNat 32

private theorem uint64_shr32_lt (x : UInt64) : (x >>> (32 : UInt64)).toNat < B32 := by
  rw [uint64_shr32_eq_div]
  have hx : x.toNat < B64 := x.toBitVec.isLt
  unfold B32 B64 at *; omega

private theorem montValid_getElem!_lt {a : Mont.Num} (ha : MontValid a) {i : Nat} (hi : i < 8) :
    a[i]!.toNat < B32 := by
  have hi' : i < a.size := by rw [ha.1]; exact hi
  rw [getElem!_pos a i hi']; exact ha.2 i hi'

private theorem montVal_lt_B256 {a : Mont.Num} (ha : MontValid a) : montVal a < B32 ^ 8 := by
  have step : ∀ (x y k : Nat), x < B32 → y < B32 ^ k → x + B32 * y < B32 ^ (k + 1) := by
    intro x y k hx hy
    have hpow : B32 ^ (k + 1) = B32 * B32 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hmul : B32 * (y + 1) ≤ B32 * B32 ^ k := Nat.mul_le_mul_left B32 hy
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  unfold montVal
  have s7 : a[7]!.toNat < B32 ^ 1 := by simpa using montValid_getElem!_lt ha (by omega : 7 < 8)
  exact step _ _ 7 (montValid_getElem!_lt ha (by omega))
    (step _ _ 6 (montValid_getElem!_lt ha (by omega))
    (step _ _ 5 (montValid_getElem!_lt ha (by omega))
    (step _ _ 4 (montValid_getElem!_lt ha (by omega))
    (step _ _ 3 (montValid_getElem!_lt ha (by omega))
    (step _ _ 2 (montValid_getElem!_lt ha (by omega))
    (step _ _ 1 (montValid_getElem!_lt ha (by omega)) s7))))))

private theorem limb_injective_step {x y u v : Nat} (hx : x < B32) (hy : y < B32)
    (h : x + B32 * u = y + B32 * v) : x = y ∧ u = v := by
  have hmod : (x + B32 * u) % B32 = (y + B32 * v) % B32 := congrArg (· % B32) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
  subst hmod
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by decide : 0 < B32) (Nat.add_left_cancel h)⟩

private theorem montVal_injective {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b)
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

private theorem mont_zero_valid : MontValid Mont.zero :=
  ⟨rfl, fun i hi => by simp [Mont.zero, B32]⟩

private theorem mont_same_eq_all (a b : Mont.Num) :
    Mont.same a b = (List.range' 0 8 1).all (fun i => !(a[i]! != b[i]!)) := by
  unfold Mont.same
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' [0:8].start [0:8].size [0:8].step = List.range' 0 8 1 := rfl
  rw [hr, list_forIn_check]
  cases (List.range' 0 8 1).all (fun i => !(a[i]! != b[i]!)) <;> rfl

private theorem mont_same_refl (a : Mont.Num) : Mont.same a a = true := by
  rw [mont_same_eq_all]; simp [List.all_eq_true]

private theorem mont_same_symm (a b : Mont.Num) : Mont.same a b = Mont.same b a := by
  rw [mont_same_eq_all, mont_same_eq_all]
  congr 1; funext i
  by_cases h : a[i]! = b[i]!
  · rw [h]
  · have h1 : (a[i]! != b[i]!) = true := by simp [h]
    have h2 : (b[i]! != a[i]!) = true := by simp [Ne.symm h]
    rw [h1, h2]

private theorem mont_same_iff {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b) :
    Mont.same a b = true ↔ a = b := by
  rw [mont_same_eq_all, List.all_eq_true]
  constructor
  · intro hall
    apply Array.ext (by rw [ha.1, hb.1])
    intro i hi1 hi2
    have hi : i < 8 := by rw [← ha.1]; exact hi1
    have hmem : i ∈ List.range' 0 8 1 := by rw [List.mem_range']; exact ⟨i, hi, by omega⟩
    have hEq := hall i hmem
    simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at hEq
    rw [getElem!_pos a i hi1, getElem!_pos b i hi2] at hEq
    exact hEq
  · intro h; subst h; intro i _; simp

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
    intro n hn; rw [loop_unfold]; dsimp only [f]; simp only [hn, ↓reduceIte]
    by_cases hneq : (a[n - 1]! != b[n - 1]!) = true <;> simp [hneq]
  have hzero : forIn (m := Id) Lean.Loop.mk (none, 0) f = (none, 0) := by
    rw [loop_unfold]; dsimp only [f]; simp
  rw [hstep 8 (by decide)]; by_cases h7 : (a[7]! != b[7]!) = true; · simp [h7]
  simp only [h7]; rw [hstep 7 (by decide)]; by_cases h6 : (a[6]! != b[6]!) = true; · simp [h6]
  simp only [h6]; rw [hstep 6 (by decide)]; by_cases h5 : (a[5]! != b[5]!) = true; · simp [h5]
  simp only [h5]; rw [hstep 5 (by decide)]; by_cases h4 : (a[4]! != b[4]!) = true; · simp [h4]
  simp only [h4]; rw [hstep 4 (by decide)]; by_cases h3 : (a[3]! != b[3]!) = true; · simp [h3]
  simp only [h3]; rw [hstep 3 (by decide)]; by_cases h2 : (a[2]! != b[2]!) = true; · simp [h2]
  simp only [h2]; rw [hstep 2 (by decide)]; by_cases h1 : (a[1]! != b[1]!) = true; · simp [h1]
  simp only [h1]; rw [hstep 1 (by decide)]; by_cases h0 : (a[0]! != b[0]!) = true; · simp [h0]
  simp only [h0, hzero]; rfl

private theorem mont_atLeast_iff {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b) :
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
      · have : b[0]! < a[0]! := hlt0; simp [this, Nat.le_of_lt hlt0]
      · have hnot : ¬ (b[0]! < a[0]!) := hlt0
        have hnot2 : ¬ (b[0]!.toNat ≤ a[0]!.toNat) := by omega
        simp [hnot, hnot2]
  have step_chain : ∀ (u v : UInt64) (P Q : Nat) (B : Nat), P < B → Q < B →
      (if (u != v) = true then decide (v < u) else decide (Q ≤ P)) =
        decide (Q + B * v.toNat ≤ P + B * u.toNat) := by
    intro u v P Q B hP hQ
    by_cases huv : u = v
    · subst huv; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hPQ : Q ≤ P <;> simp [hPQ]
    · have hbne : (u != v) = true := by simp [huv]
      have huv' : u.toNat ≠ v.toNat := (hne _ _).mp hbne
      simp only [hbne, ↓reduceIte]
      by_cases hv : v.toNat < u.toNat
      · have h1 : B * (v.toNat + 1) ≤ B * u.toNat := Nat.mul_le_mul_left B hv
        rw [Nat.mul_add, Nat.mul_one] at h1
        have hle : Q + B * v.toNat ≤ P + B * u.toNat := by omega
        have hv' : v < u := hv; simp [hv', hle]
      · have h1 : B * (u.toNat + 1) ≤ B * v.toNat := Nat.mul_le_mul_left B (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1
        have hnot : ¬ (Q + B * v.toNat ≤ P + B * u.toNat) := by omega
        have hv' : ¬ (v < u) := hv; simp [hv', hnot]
  have add_pow_lt : ∀ (s x k : Nat), s < B32 ^ k → x < B32 → s + B32 ^ k * x < B32 ^ (k + 1) := by
    intro s x k hs hx; rw [Nat.pow_succ]
    have hmul : B32 ^ k * (x + 1) ≤ B32 ^ k * B32 := Nat.mul_le_mul_left _ hx
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  have b1a : a[0]!.toNat < B32 ^ 1 := by simpa using montValid_getElem!_lt ha (by omega : 0 < 8)
  have b1b : b[0]!.toNat < B32 ^ 1 := by simpa using montValid_getElem!_lt hb (by omega : 0 < 8)
  have b2a := add_pow_lt _ _ 1 b1a (montValid_getElem!_lt ha (by omega : 1 < 8))
  have b2b := add_pow_lt _ _ 1 b1b (montValid_getElem!_lt hb (by omega : 1 < 8))
  have b3a := add_pow_lt _ _ 2 b2a (montValid_getElem!_lt ha (by omega : 2 < 8))
  have b3b := add_pow_lt _ _ 2 b2b (montValid_getElem!_lt hb (by omega : 2 < 8))
  have b4a := add_pow_lt _ _ 3 b3a (montValid_getElem!_lt ha (by omega : 3 < 8))
  have b4b := add_pow_lt _ _ 3 b3b (montValid_getElem!_lt hb (by omega : 3 < 8))
  have b5a := add_pow_lt _ _ 4 b4a (montValid_getElem!_lt ha (by omega : 4 < 8))
  have b5b := add_pow_lt _ _ 4 b4b (montValid_getElem!_lt hb (by omega : 4 < 8))
  have b6a := add_pow_lt _ _ 5 b5a (montValid_getElem!_lt ha (by omega : 5 < 8))
  have b6b := add_pow_lt _ _ 5 b5b (montValid_getElem!_lt hb (by omega : 5 < 8))
  have b7a := add_pow_lt _ _ 6 b6a (montValid_getElem!_lt ha (by omega : 6 < 8))
  have b7b := add_pow_lt _ _ 6 b6b (montValid_getElem!_lt hb (by omega : 6 < 8))
  rw [h0, step_chain a[1]! b[1]! _ _ (B32 ^ 1) b1a b1b,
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
    intro x; unfold montVal
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]; ac_rfl
  rw [horner_eq a, horner_eq b, decide_eq_true_eq]

private def subStep (a b : Mont.Num) (p : Mont.Num × UInt64) (i : Nat) : Mont.Num × UInt64 :=
  let d := a[i]! + (0x100000000 : UInt64) - b[i]! - p.2
  (p.1.push (d &&& (0xFFFFFFFF : UInt64)), if d < (0x100000000 : UInt64) then (1 : UInt64) else 0)

private def addStep (a b : Mont.Num) (p : Mont.Num × UInt64) (i : Nat) : Mont.Num × UInt64 :=
  let t := a[i]! + b[i]! + p.2
  (p.1.push (t &&& (0xFFFFFFFF : UInt64)), t >>> (32 : UInt64))

private def prefixVal (x : Mont.Num) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixVal x n + B32 ^ n * x[n]!.toNat

private theorem prefixVal_8 (x : Mont.Num) : prefixVal x 8 = montVal x := by
  simp only [prefixVal, montVal, Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_add, Nat.zero_add]
  ac_rfl

private theorem sub_digit_step {ai bi bor : UInt64}
    (ha : ai.toNat < B32) (hb : bi.toNat < B32) (hbor : bor.toNat ≤ 1) :
    let d := ai + (0x100000000 : UInt64) - bi - bor
    let bo : UInt64 := if d < (0x100000000 : UInt64) then 1 else 0
    (d &&& (0xFFFFFFFF : UInt64)).toNat < B32 ∧ bo.toNat ≤ 1 ∧
    (d &&& (0xFFFFFFFF : UInt64)).toNat + bi.toNat + bor.toNat = ai.toNat + B32 * bo.toNat := by
  intro d bo
  have hB : (0x100000000 : UInt64).toNat = B32 := rfl
  have hd_val : d.toNat = ai.toNat + B32 - bi.toNat - bor.toNat := by
    dsimp only [d]
    have h1 : (ai + (0x100000000 : UInt64)).toNat = ai.toNat + B32 := by
      rw [UInt64.toNat_add, hB, Nat.mod_eq_of_lt]; unfold B32 at *; omega
    have h2 : (ai + (0x100000000 : UInt64) - bi).toNat = ai.toNat + B32 - bi.toNat := by
      rw [UInt64.toNat_sub_of_le]; · rw [h1]
      · show bi.toNat ≤ (ai + (0x100000000 : UInt64)).toNat; rw [h1]; omega
    rw [UInt64.toNat_sub_of_le]; · rw [h2]
    · show bor.toNat ≤ (ai + (0x100000000 : UInt64) - bi).toNat; rw [h2]; omega
  refine ⟨uint64_mask32_lt d, by dsimp only [bo]; split <;> decide, ?_⟩
  rw [uint64_mask32_eq_mod, hd_val]; dsimp only [bo]
  by_cases hlt : d < (0x100000000 : UInt64)
  · have hlt' : ai.toNat + B32 - bi.toNat - bor.toNat < B32 := by rw [← hd_val]; exact hlt
    simp only [hlt, ↓reduceIte]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt hlt']; omega
  · have hge : B32 ≤ ai.toNat + B32 - bi.toNat - bor.toNat := by
      rw [← hd_val]; exact Nat.le_of_not_lt hlt
    simp only [hlt, ↓reduceIte]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0, Nat.mul_zero, Nat.add_zero]
    have heq : ai.toNat + B32 - bi.toNat - bor.toNat = (ai.toNat - bi.toNat - bor.toNat) + B32 := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

private theorem add_digit_step {ai bi car : UInt64}
    (ha : ai.toNat < B32) (hb : bi.toNat < B32) (hcar : car.toNat ≤ 1) :
    let t := ai + bi + car
    (t &&& (0xFFFFFFFF : UInt64)).toNat < B32 ∧ (t >>> (32 : UInt64)).toNat ≤ 1 ∧
    (t &&& (0xFFFFFFFF : UInt64)).toNat + B32 * (t >>> (32 : UInt64)).toNat =
      ai.toNat + bi.toNat + car.toNat := by
  intro t
  have ht : t.toNat = ai.toNat + bi.toNat + car.toNat := by
    dsimp only [t]
    have h1 : (ai + bi).toNat = ai.toNat + bi.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; unfold B32 at *; omega
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt]; unfold B32 at *; omega
  refine ⟨uint64_mask32_lt t, by rw [uint64_shr32_eq_div, ht]; unfold B32 at *; omega, ?_⟩
  rw [uint64_mask32_eq_mod, uint64_shr32_eq_div, ht]
  have hdm := Nat.mod_add_div (ai.toNat + bi.toNat + car.toNat) B32; omega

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
      intro i hi; rw [Array.getElem_push]; split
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
      intro i hi; rw [Array.getElem_push]; split
      · rename_i hlt; exact hacc i hlt
      · exact uint64_mask32_lt _
    have ⟨hsz, hall⟩ := ih (acc.push (t &&& 0xFFFFFFFF)) (t >>> 32) hpush
    rw [Array.size_push] at hsz
    exact ⟨by rw [hsz, List.length_cons]; omega, hall⟩

private theorem hpref_push (m : Nat) (arr : Mont.Num) (v : UInt64) (hm : m ≤ arr.size) :
    prefixVal (arr.push v) m = prefixVal arr m := by
  induction m with
  | zero => rfl
  | succ j ih =>
    simp only [prefixVal]; rw [ih (by omega)]
    have hj1 : j < arr.size := by omega
    have hj2 : j < (arr.push v).size := by rw [Array.size_push]; omega
    rw [getElem!_pos (arr.push v) j hj2, getElem!_pos arr j hj1, Array.getElem_push_lt hj1]

private theorem foldl_subStep_val {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b) :
    ∀ (n : Nat), n ≤ 8 →
      let res := (List.range n).foldl (subStep a b) (Array.emptyWithCapacity 8, (0 : UInt64))
      res.1.size = n ∧ res.2.toNat ≤ 1 ∧
      prefixVal res.1 n + prefixVal b n = prefixVal a n + B32 ^ n * res.2.toNat := by
  intro n hn; induction n with
  | zero => refine ⟨rfl, ?_, by simp [prefixVal]⟩; show (0 : UInt64).toNat ≤ 1; decide
  | succ k ih =>
    have ⟨hsz, hbor, heq⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]; simp only [List.foldl]
    generalize hp : (List.range k).foldl (subStep a b) (Array.emptyWithCapacity 8, 0) = p at hsz hbor heq ⊢
    dsimp only [subStep]
    have ⟨_, hbo, hdig⟩ := sub_digit_step (montValid_getElem!_lt ha (by omega : k < 8))
      (montValid_getElem!_lt hb (by omega : k < 8)) hbor
    let v := (a[k]! + 0x100000000 - b[k]! - p.2) &&& 0xFFFFFFFF
    have hlast : (p.1.push v)[k]! = v := by
      rw [getElem!_pos (p.1.push v) k (by rw [Array.size_push, hsz]; omega), Array.getElem_push]; simp [hsz]
    refine ⟨by rw [Array.size_push, hsz], hbo, ?_⟩
    simp only [prefixVal]; rw [hpref_push k p.1 v (by omega), hlast]; dsimp only [v]
    rw [Nat.pow_succ]
    have hmul := congrArg (B32 ^ k * ·) hdig
    simp only [Nat.mul_add] at hmul; rw [← Nat.mul_assoc] at hmul; omega

private theorem foldl_addStep_val {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b) :
    ∀ (n : Nat), n ≤ 8 →
      let res := (List.range n).foldl (addStep a b) (Array.emptyWithCapacity 8, (0 : UInt64))
      res.1.size = n ∧ res.2.toNat ≤ 1 ∧
      prefixVal res.1 n + B32 ^ n * res.2.toNat = prefixVal a n + prefixVal b n := by
  intro n hn; induction n with
  | zero => refine ⟨rfl, ?_, by simp [prefixVal]⟩; show (0 : UInt64).toNat ≤ 1; decide
  | succ k ih =>
    have ⟨hsz, hcar, heq⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]; simp only [List.foldl]
    generalize hp : (List.range k).foldl (addStep a b) (Array.emptyWithCapacity 8, 0) = p at hsz hcar heq ⊢
    dsimp only [addStep]
    have ⟨_, hco, hdig⟩ := add_digit_step (montValid_getElem!_lt ha (by omega : k < 8))
      (montValid_getElem!_lt hb (by omega : k < 8)) hcar
    let v := (a[k]! + b[k]! + p.2) &&& 0xFFFFFFFF
    have hlast : (p.1.push v)[k]! = v := by
      rw [getElem!_pos (p.1.push v) k (by rw [Array.size_push, hsz]; omega), Array.getElem_push]; simp [hsz]
    refine ⟨by rw [Array.size_push, hsz], hco, ?_⟩
    simp only [prefixVal]; rw [hpref_push k p.1 v (by omega), hlast]; dsimp only [v]
    rw [Nat.pow_succ]
    have hmul := congrArg (B32 ^ k * ·) hdig
    simp only [Nat.mul_add] at hmul; rw [← Nat.mul_assoc] at hmul; omega

private theorem range'_0_8 : List.range' [0:8].start [0:8].size [0:8].step = List.range 8 := rfl

private theorem mont_subRaw_eq_foldl (a b : Mont.Num) :
    Mont.subRaw a b = ((List.range 8).foldl (subStep a b) (Array.emptyWithCapacity 8, (0 : UInt64))).1 := by
  unfold Mont.subRaw; dsimp only [Id.run, Bind.bind, Pure.pure]
  exact congrArg Prod.fst ((range_forIn_yield [0:8] _ (fun i p => subStep a b p i)).trans (by rw [range'_0_8]))

private theorem mont_subRaw_valid (a b : Mont.Num) : MontValid (Mont.subRaw a b) := by
  rw [mont_subRaw_eq_foldl]
  have ⟨hsz, hall⟩ := foldl_subStep_valid a b (List.range 8) (Array.emptyWithCapacity 8) 0 (by intro i hi; simp at hi)
  exact ⟨by simpa [List.length_range] using hsz, hall⟩

private theorem mont_subRaw_spec {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b)
    (hle : montVal b ≤ montVal a) : montVal (Mont.subRaw a b) = montVal a - montVal b := by
  have hval := montVal_lt_B256 (mont_subRaw_valid a b)
  rw [mont_subRaw_eq_foldl] at hval ⊢
  have ⟨_, hbor, heq⟩ := foldl_subStep_val ha hb 8 (Nat.le_refl 8)
  rw [prefixVal_8, prefixVal_8, prefixVal_8] at heq
  have ha_lt := montVal_lt_B256 ha
  have hbor0 : ((List.range 8).foldl (subStep a b) (Array.emptyWithCapacity 8, 0)).2.toNat = 0 := by
    have hc : ((List.range 8).foldl (subStep a b) (Array.emptyWithCapacity 8, 0)).2.toNat = 0 ∨
        ((List.range 8).foldl (subStep a b) (Array.emptyWithCapacity 8, 0)).2.toNat = 1 := by omega
    rcases hc with h0 | h1; · exact h0
    · rw [h1, Nat.mul_one] at heq; omega
  rw [hbor0, Nat.mul_zero, Nat.add_zero] at heq; omega

private theorem mont_addMod_eq_foldl (m a b : Mont.Num) :
    let p1 := (List.range 8).foldl (addStep a b) (Array.emptyWithCapacity 8, (0 : UInt64))
    Mont.addMod m a b =
      if (p1.2 != 0 || Mont.atLeast p1.1 m) = true then
        ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, (0 : UInt64))).1
      else p1.1 := by
  unfold Mont.addMod; dsimp only [Id.run, Bind.bind, Pure.pure]
  have h1 : forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64))
      (fun i __s => ForInStep.yield
        (Array.push __s.1 (a[i]! + b[i]! + __s.2 &&& 0xFFFFFFFF), (a[i]! + b[i]! + __s.2) >>> 32)) =
      (List.range 8).foldl (addStep a b) (Array.emptyWithCapacity 8, (0 : UInt64)) :=
    (range_forIn_yield [0:8] _ (fun i p => addStep a b p i)).trans (by rw [range'_0_8])
  have h2 : ∀ out : Mont.Num,
      forIn (m := Id) [0:8] (Array.emptyWithCapacity 8, (0 : UInt64))
      (fun i __s => ForInStep.yield
        (Array.push __s.1 (out[i]! + (0x100000000 : UInt64) - m[i]! - __s.2 &&& (0xFFFFFFFF : UInt64)),
          if out[i]! + (0x100000000 : UInt64) - m[i]! - __s.2 < (0x100000000 : UInt64) then (1 : UInt64) else 0)) =
      (List.range 8).foldl (subStep out m) (Array.emptyWithCapacity 8, (0 : UInt64)) :=
    fun out => (range_forIn_yield [0:8] _ (fun i p => subStep out m p i)).trans (by rw [range'_0_8])
  rw [h1]; split
  · exact congrArg Prod.fst (h2 _)
  · rfl

private theorem mont_addMod_valid (m a b : Mont.Num) : MontValid (Mont.addMod m a b) := by
  rw [mont_addMod_eq_foldl]; split
  · have ⟨hsz, hall⟩ := foldl_subStep_valid
      ((List.range 8).foldl (addStep a b) (Array.emptyWithCapacity 8, 0)).1 m
      (List.range 8) (Array.emptyWithCapacity 8) 0 (by intro i hi; simp at hi)
    exact ⟨by simpa [List.length_range] using hsz, hall⟩
  · have ⟨hsz, hall⟩ := foldl_addStep_valid a b (List.range 8) (Array.emptyWithCapacity 8) 0
      (by intro i hi; simp at hi)
    exact ⟨by simpa [List.length_range] using hsz, hall⟩

private theorem mont_addMod_spec {m a b : Mont.Num} (hm : MontValid m) (ha : MontValid a) (hb : MontValid b)
    (ham : montVal a < montVal m) (hbm : montVal b < montVal m) :
    montVal (Mont.addMod m a b) = (montVal a + montVal b) % montVal m ∧
    montVal (Mont.addMod m a b) < montVal m := by
  rw [mont_addMod_eq_foldl]
  have hp1_valid_raw : MontValid ((List.range 8).foldl (addStep a b) (Array.emptyWithCapacity 8, (0 : UInt64))).1 := by
    have ⟨hsz, hall⟩ := foldl_addStep_valid a b (List.range 8) (Array.emptyWithCapacity 8) 0 (by intro i hi; simp at hi)
    exact ⟨by simpa [List.length_range] using hsz, hall⟩
  have ⟨_, hcar, hadd_eq⟩ := foldl_addStep_val ha hb 8 (Nat.le_refl 8)
  rw [prefixVal_8, prefixVal_8, prefixVal_8] at hadd_eq
  generalize hp1_def : (List.range 8).foldl (addStep a b) (Array.emptyWithCapacity 8, (0 : UInt64)) = p1 at hp1_valid_raw hcar hadd_eq ⊢
  have hm_lt := montVal_lt_B256 hm
  have hp1_lt := montVal_lt_B256 hp1_valid_raw
  by_cases hcond : (p1.2 != 0 || Mont.atLeast p1.1 m) = true
  · simp only [hcond, ↓reduceIte]
    have ⟨_, hbor, hsub_eq⟩ := foldl_subStep_val hp1_valid_raw hm 8 (Nat.le_refl 8)
    rw [prefixVal_8, prefixVal_8, prefixVal_8] at hsub_eq
    have hres_valid : MontValid ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, 0)).1 := by
      have ⟨hsz, hall⟩ := foldl_subStep_valid p1.1 m (List.range 8) (Array.emptyWithCapacity 8) 0 (by intro i hi; simp at hi)
      exact ⟨by simpa [List.length_range] using hsz, hall⟩
    have hres_lt := montVal_lt_B256 hres_valid
    have hge_ab : montVal m ≤ montVal a + montVal b := by
      rcases Bool.or_eq_true_iff.mp hcond with hnz | hat
      · have hne0 : p1.2.toNat ≠ 0 := by intro hz; have : p1.2 = 0 := uint64_eq_of_toNat hz; simp [this] at hnz
        have hc1 : p1.2.toNat = 1 := by omega
        rw [hc1, Nat.mul_one] at hadd_eq; omega
      · have hle := (mont_atLeast_iff hp1_valid_raw hm).mp hat
        have : 0 ≤ B32 ^ 8 * p1.2.toNat := Nat.zero_le _; omega
    have hbor_eq_car : ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, 0)).2.toNat = p1.2.toNat := by
      have hc : p1.2.toNat = 0 ∨ p1.2.toNat = 1 := by omega
      have hb' : ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, 0)).2.toNat = 0 ∨
          ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, 0)).2.toNat = 1 := by omega
      rcases hc with hc0 | hc1
      · rw [hc0, Nat.mul_zero, Nat.add_zero] at hadd_eq
        rcases hb' with hb0 | hb1; · omega
        · rw [hb1, Nat.mul_one] at hsub_eq; omega
      · rw [hc1, Nat.mul_one] at hadd_eq
        rcases hb' with hb0 | hb1; · rw [hb0, Nat.mul_zero, Nat.add_zero] at hsub_eq; omega
        · omega
    rw [hbor_eq_car] at hsub_eq
    have hval_eq : montVal ((List.range 8).foldl (subStep p1.1 m) (Array.emptyWithCapacity 8, 0)).1 =
        montVal a + montVal b - montVal m := by omega
    have hmod_ge : (montVal a + montVal b) % montVal m = montVal a + montVal b - montVal m := by
      have heq : montVal a + montVal b = (montVal a + montVal b - montVal m) + montVal m := by omega
      calc (montVal a + montVal b) % montVal m
          = ((montVal a + montVal b - montVal m) + montVal m) % montVal m := congrArg (· % montVal m) heq
        _ = (montVal a + montVal b - montVal m) % montVal m := Nat.add_mod_right _ _
        _ = montVal a + montVal b - montVal m := Nat.mod_eq_of_lt (by omega)
    rw [hval_eq, hmod_ge]; exact ⟨rfl, by omega⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hc0 : p1.2 = 0 := by
      by_cases hne : p1.2 = 0; · exact hne
      · have : (p1.2 != 0) = true := by simp [hne]
        simp [this] at hcond
    have hat_false : Mont.atLeast p1.1 m = false := by
      cases h : Mont.atLeast p1.1 m with | false => rfl | true => simp [h] at hcond
    have hlt_m : montVal p1.1 < montVal m := by
      by_cases hlt : montVal p1.1 < montVal m; · exact hlt
      · rw [(mont_atLeast_iff hp1_valid_raw hm).mpr (Nat.le_of_not_lt hlt)] at hat_false
        exact Bool.noConfusion hat_false
    have hc0_nat : p1.2.toNat = 0 := by rw [hc0]; rfl
    rw [hc0_nat, Nat.mul_zero, Nat.add_zero] at hadd_eq
    rw [hadd_eq, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, by omega⟩

private theorem mont_subMod_valid (m a b : Mont.Num) : MontValid (Mont.subMod m a b) := by
  unfold Mont.subMod; split
  · exact mont_subRaw_valid a b
  · exact mont_subRaw_valid m (Mont.subRaw b a)

private theorem mont_subMod_spec {m a b : Mont.Num} (hm : MontValid m) (ha : MontValid a) (hb : MontValid b)
    (ham : montVal a < montVal m) (hbm : montVal b < montVal m) :
    montVal (Mont.subMod m a b) =
      (if montVal b ≤ montVal a then montVal a - montVal b else montVal m - (montVal b - montVal a)) ∧
    montVal (Mont.subMod m a b) < montVal m := by
  unfold Mont.subMod
  by_cases hle : montVal b ≤ montVal a
  · simp only [(mont_atLeast_iff ha hb).mpr hle, ↓reduceIte, hle]
    rw [mont_subRaw_spec ha hb hle]; exact ⟨rfl, by omega⟩
  · have hat : Mont.atLeast a b = false := by
      cases h : Mont.atLeast a b with | false => rfl | true => exact absurd ((mont_atLeast_iff ha hb).mp h) hle
    simp only [hat, Bool.false_eq_true, ↓reduceIte, hle]
    have hval_ba := mont_subRaw_spec hb ha (by omega)
    rw [mont_subRaw_spec hm (mont_subRaw_valid b a) (by omega), hval_ba]; exact ⟨rfl, by omega⟩

private theorem montValid_of_words (w0 w1 w2 w3 : UInt64) :
    MontValid #[w0 &&& 0xFFFFFFFF, w0 >>> 32, w1 &&& 0xFFFFFFFF, w1 >>> 32,
                w2 &&& 0xFFFFFFFF, w2 >>> 32, w3 &&& 0xFFFFFFFF, w3 >>> 32] := by
  refine ⟨rfl, ?_⟩
  intro i hi; match i, hi with
  | 0, _ => exact uint64_mask32_lt w0 | 1, _ => exact uint64_shr32_lt w0
  | 2, _ => exact uint64_mask32_lt w1 | 3, _ => exact uint64_shr32_lt w1
  | 4, _ => exact uint64_mask32_lt w2 | 5, _ => exact uint64_shr32_lt w2
  | 6, _ => exact uint64_mask32_lt w3 | 7, _ => exact uint64_shr32_lt w3

private theorem mont_mul_valid (f : Mont.Field) (a b : Mont.Num) : MontValid (Mont.mul f a b) := by
  unfold Mont.mul
  have hite : ∀ (over : Bool) (w0 w1 w2 w3 u0 u1 u2 u3 : UInt64),
      MontValid (if over = true then
        #[w0 &&& 0xFFFFFFFF, w0 >>> 32, w1 &&& 0xFFFFFFFF, w1 >>> 32,
          w2 &&& 0xFFFFFFFF, w2 >>> 32, w3 &&& 0xFFFFFFFF, w3 >>> 32]
      else
        #[u0 &&& 0xFFFFFFFF, u0 >>> 32, u1 &&& 0xFFFFFFFF, u1 >>> 32,
          u2 &&& 0xFFFFFFFF, u2 >>> 32, u3 &&& 0xFFFFFFFF, u3 >>> 32]) :=
    fun over _ _ _ _ _ _ _ _ => by cases over <;> exact montValid_of_words _ _ _ _
  exact hite _ _ _ _ _ _ _ _ _

private theorem foldl_push_byte_size {α : Type} (f : α → UInt8) (l : List α) (b : ByteArray) :
    (l.foldl (fun acc x => acc.push (f x)) b).size = b.size + l.length := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, List.length_cons, ih, ByteArray.size_push]; omega

private theorem mont_toBytes_size (a : Mont.Num) (bigEndian : Bool) :
    (Mont.toBytes a bigEndian).size = 32 := by
  unfold Mont.toBytes; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_push_byte_size]
  have h0 : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
  simp [h0, List.length_range']

-- ============================================================================
-- Section 1: BN254 Prime, Subgroup Order, and Exponent Constants
-- ============================================================================

/-- `Bn254.p` is a well-formed 8-limb 32-bit `Mont.Num`. -/
theorem bn254_p_valid : MontValid Bn254.p := by
  refine ⟨rfl, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

/-- `Bn254.order` is a well-formed 8-limb 32-bit `Mont.Num`. -/
theorem bn254_order_valid : MontValid Bn254.order := by
  refine ⟨rfl, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

/-- BN254 prime `p` and subgroup order `r` satisfy exact cryptographic bounds:
`2^253 < r < p < 2^254`, `p ≡ 3 (mod 4)`, `p ≡ 1 (mod 6)`, and `r` is odd. -/
theorem bn254_prime_and_order_bounds :
    2 ^ 253 < rVal ∧ rVal < pVal ∧ pVal < 2 ^ 254 ∧
    pVal % 4 = 3 ∧ pVal % 6 = 1 ∧ rVal % 2 = 1 := by
  decide

/-- Frobenius twist exponents satisfy `3 · thirdOfPMinus1 + 1 = p` and `2 · halfOfPMinus1 + 1 = p`. -/
theorem bn254_frobenius_exponents_spec :
    3 * montVal Bn254.thirdOfPMinus1 + 1 = pVal ∧
    2 * montVal Bn254.halfOfPMinus1 + 1 = pVal := by
  decide

/-- The `fsqrt` exponent equals `(p + 1) / 4`. -/
theorem bn254_fsqrt_exponent_spec :
    let exp : Mont.Num := #[0xB61F3F52, 0x4F082305, 0x5A1C72A3, 0x65E05AA4,
                            0xA0605617, 0x6E14116D, 0xB84C680A, 0x0C19139C]
    4 * montVal exp = pVal + 1 := by
  decide

-- ============================================================================
-- Section 2: `Fq` and `Fq2` Canonicality & Ring Laws
-- ============================================================================

theorem fq_zero_canon : FqCanon Bn254.zero :=
  ⟨mont_zero_valid, by decide⟩

theorem fq_fadd_canon {a b : Bn254.Fq} (ha : FqCanon a) (hb : FqCanon b) :
    FqCanon (Bn254.fadd a b) :=
  ⟨mont_addMod_valid Bn254.p a b, (mont_addMod_spec bn254_p_valid ha.1 hb.1 ha.2 hb.2).2⟩

theorem fq_fsub_canon {a b : Bn254.Fq} (ha : FqCanon a) (hb : FqCanon b) :
    FqCanon (Bn254.fsub a b) :=
  ⟨mont_subMod_valid Bn254.p a b, (mont_subMod_spec bn254_p_valid ha.1 hb.1 ha.2 hb.2).2⟩

theorem fq_fneg_canon {a : Bn254.Fq} (ha : FqCanon a) :
    FqCanon (Bn254.fneg a) :=
  fq_fsub_canon fq_zero_canon ha

theorem fq_fmul_valid (a b : Bn254.Fq) : MontValid (Bn254.fmul a b) :=
  mont_mul_valid Bn254.fq a b

theorem fq_fadd_comm {a b : Bn254.Fq} (ha : FqCanon a) (hb : FqCanon b) :
    Bn254.fadd a b = Bn254.fadd b a := by
  apply montVal_injective (fq_fadd_canon ha hb).1 (fq_fadd_canon hb ha).1
  unfold Bn254.fadd
  rw [(mont_addMod_spec bn254_p_valid ha.1 hb.1 ha.2 hb.2).1,
      (mont_addMod_spec bn254_p_valid hb.1 ha.1 hb.2 ha.2).1, Nat.add_comm]

theorem fq_fadd_zero {a : Bn254.Fq} (ha : FqCanon a) :
    Bn254.fadd a Bn254.zero = a := by
  apply montVal_injective (fq_fadd_canon ha fq_zero_canon).1 ha.1
  unfold Bn254.fadd
  rw [(mont_addMod_spec bn254_p_valid ha.1 fq_zero_canon.1 ha.2 fq_zero_canon.2).1]
  have hz : montVal Bn254.zero = 0 := rfl
  have hp : montVal Bn254.p = pVal := rfl
  rw [hz, hp, Nat.add_zero, Nat.mod_eq_of_lt ha.2]

theorem fq_zero_fadd {a : Bn254.Fq} (ha : FqCanon a) :
    Bn254.fadd Bn254.zero a = a := by
  rw [fq_fadd_comm fq_zero_canon ha, fq_fadd_zero ha]

theorem fq_fsub_self {a : Bn254.Fq} (ha : FqCanon a) :
    Bn254.fsub a a = Bn254.zero := by
  apply montVal_injective (fq_fsub_canon ha ha).1 fq_zero_canon.1
  unfold Bn254.fsub
  rw [(mont_subMod_spec bn254_p_valid ha.1 ha.1 ha.2 ha.2).1]
  simp [Bn254.zero, montVal, Mont.zero]

theorem fq_fneg_zero : Bn254.fneg Bn254.zero = Bn254.zero :=
  fq_fsub_self fq_zero_canon

/-- Modular negation in `Bn254.Fq` is an involution on canonical elements: `-(-a) = a`. -/
theorem fq_fneg_fneg {a : Bn254.Fq} (ha : FqCanon a) :
    Bn254.fneg (Bn254.fneg a) = a := by
  apply montVal_injective (fq_fneg_canon (fq_fneg_canon ha)).1 ha.1
  have h1 := (mont_subMod_spec bn254_p_valid fq_zero_canon.1 ha.1 fq_zero_canon.2 ha.2).1
  have h2 := (mont_subMod_spec bn254_p_valid fq_zero_canon.1 (fq_fneg_canon ha).1
    fq_zero_canon.2 (fq_fneg_canon ha).2).1
  have hz : montVal Bn254.zero = 0 := rfl
  have hp : montVal Bn254.p = pVal := rfl
  unfold Bn254.fneg at h1 h2 ⊢
  rw [h2, h1, hz, hp]
  have hlt : montVal a < pVal := ha.2
  by_cases ha0 : montVal a = 0
  · simp [ha0]
  · have hpos : ¬ montVal a ≤ 0 := by omega
    have hgt : ¬ pVal - montVal a ≤ 0 := by omega
    simp only [hpos, ↓reduceIte, Nat.sub_zero, hgt]
    omega

/-- `Bn254.fsqrt` is sound: if `fsqrt a = some r`, then `r² = a` (as `Mont.same`). -/
theorem bn254_fsqrt_sound {a r : Bn254.Fq} (h : Bn254.fsqrt a = some r) :
    Mont.same (Bn254.fmul r r) a = true := by
  unfold Bn254.fsqrt at h
  have hret : ∀ (cand : Bn254.Fq),
      (if Mont.same (Bn254.fmul cand cand) a = true then some cand else none) = some r →
      Mont.same (Bn254.fmul r r) a = true := by
    intro cand hc
    cases hs : Mont.same (Bn254.fmul cand cand) a
    · rw [hs] at hc; simp at hc
    · rw [hs] at hc; simp at hc; rw [← hc]; exact hs
  exact hret _ h

/-- For canonical `a`, `Bn254.fsqrt a = some r` implies exact equality `fmul r r = a`. -/
theorem bn254_fsqrt_eq {a r : Bn254.Fq} (ha : FqCanon a) (h : Bn254.fsqrt a = some r) :
    Bn254.fmul r r = a :=
  (mont_same_iff (fq_fmul_valid r r) ha.1).mp (bn254_fsqrt_sound h)

theorem fq2_zero_canon : Fq2Canon Bn254.Fq2.zero := ⟨fq_zero_canon, fq_zero_canon⟩

theorem fq2_same_refl (x : Bn254.Fq2) : Bn254.Fq2.same x x = true := by
  unfold Bn254.Fq2.same; simp [mont_same_refl]

theorem fq2_same_symm (x y : Bn254.Fq2) : Bn254.Fq2.same x y = Bn254.Fq2.same y x := by
  unfold Bn254.Fq2.same; rw [mont_same_symm x.a y.a, mont_same_symm x.b y.b]

theorem fq2_add_canon {x y : Bn254.Fq2} (hx : Fq2Canon x) (hy : Fq2Canon y) :
    Fq2Canon (Bn254.Fq2.add x y) :=
  ⟨fq_fadd_canon hx.1 hy.1, fq_fadd_canon hx.2 hy.2⟩

theorem fq2_sub_canon {x y : Bn254.Fq2} (hx : Fq2Canon x) (hy : Fq2Canon y) :
    Fq2Canon (Bn254.Fq2.sub x y) :=
  ⟨fq_fsub_canon hx.1 hy.1, fq_fsub_canon hx.2 hy.2⟩

theorem fq2_neg_canon {x : Bn254.Fq2} (hx : Fq2Canon x) :
    Fq2Canon (Bn254.Fq2.neg x) :=
  ⟨fq_fneg_canon hx.1, fq_fneg_canon hx.2⟩

theorem fq2_conj_canon {x : Bn254.Fq2} (hx : Fq2Canon x) :
    Fq2Canon (Bn254.Fq2.conj x) :=
  ⟨hx.1, fq_fneg_canon hx.2⟩

theorem fq2_add_comm {x y : Bn254.Fq2} (hx : Fq2Canon x) (hy : Fq2Canon y) :
    Bn254.Fq2.add x y = Bn254.Fq2.add y x := by
  unfold Bn254.Fq2.add; rw [fq_fadd_comm hx.1 hy.1, fq_fadd_comm hx.2 hy.2]

theorem fq2_add_zero {x : Bn254.Fq2} (hx : Fq2Canon x) :
    Bn254.Fq2.add x Bn254.Fq2.zero = x := by
  cases x with | mk xa xb =>
  change Bn254.Fq2.mk (Bn254.fadd xa Bn254.zero) (Bn254.fadd xb Bn254.zero) = ⟨xa, xb⟩
  rw [fq_fadd_zero hx.1, fq_fadd_zero hx.2]

theorem fq2_zero_add {x : Bn254.Fq2} (hx : Fq2Canon x) :
    Bn254.Fq2.add Bn254.Fq2.zero x = x := by
  rw [fq2_add_comm fq2_zero_canon hx, fq2_add_zero hx]

theorem fq2_sub_self {x : Bn254.Fq2} (hx : Fq2Canon x) :
    Bn254.Fq2.sub x x = Bn254.Fq2.zero := by
  change Bn254.Fq2.mk (Bn254.fsub x.a x.a) (Bn254.fsub x.b x.b) = ⟨Bn254.zero, Bn254.zero⟩
  rw [fq_fsub_self hx.1, fq_fsub_self hx.2]

theorem fq2_neg_neg {x : Bn254.Fq2} (hx : Fq2Canon x) :
    Bn254.Fq2.neg (Bn254.Fq2.neg x) = x := by
  cases x; unfold Bn254.Fq2.neg; rw [fq_fneg_fneg hx.1, fq_fneg_fneg hx.2]

theorem fq2_conj_conj {x : Bn254.Fq2} (hx : Fq2Canon x) :
    Bn254.Fq2.conj (Bn254.Fq2.conj x) = x := by
  cases x; unfold Bn254.Fq2.conj; rw [fq_fneg_fneg hx.2]

theorem fq2_conj_zero : Bn254.Fq2.conj Bn254.Fq2.zero = Bn254.Fq2.zero := by
  change Bn254.Fq2.mk Bn254.zero (Bn254.fneg Bn254.zero) = ⟨Bn254.zero, Bn254.zero⟩
  rw [fq_fneg_zero]

/-- `Fq2.conj` distributes over addition on canonical elements. -/
theorem fq2_conj_add {x y : Bn254.Fq2} (hx : Fq2Canon x) (hy : Fq2Canon y) :
    Bn254.Fq2.conj (Bn254.Fq2.add x y) = Bn254.Fq2.add (Bn254.Fq2.conj x) (Bn254.Fq2.conj y) := by
  unfold Bn254.Fq2.conj Bn254.Fq2.add
  congr 1
  apply montVal_injective (fq_fneg_canon (fq_fadd_canon hx.2 hy.2)).1
    (fq_fadd_canon (fq_fneg_canon hx.2) (fq_fneg_canon hy.2)).1
  have hp : montVal Bn254.p = pVal := rfl
  have hneg : ∀ {u : Bn254.Fq}, FqCanon u → montVal (Bn254.fneg u) = (pVal - montVal u) % pVal := by
    intro u hu
    unfold Bn254.fneg
    rw [(mont_subMod_spec bn254_p_valid fq_zero_canon.1 hu.1 fq_zero_canon.2 hu.2).1]
    have hz : montVal Bn254.zero = 0 := rfl; rw [hz, hp]
    by_cases hu0 : montVal u = 0
    · simp [hu0]
    · have hnot : ¬ montVal u ≤ 0 := by omega
      simp only [hnot, ↓reduceIte, Nat.sub_zero]
      exact (Nat.mod_eq_of_lt (by have := hu.2; omega)).symm
  rw [hneg (fq_fadd_canon hx.2 hy.2)]
  unfold Bn254.fadd
  rw [(mont_addMod_spec bn254_p_valid hx.2.1 hy.2.1 hx.2.2 hy.2.2).1,
      (mont_addMod_spec bn254_p_valid (fq_fneg_canon hx.2).1 (fq_fneg_canon hy.2).1
        (fq_fneg_canon hx.2).2 (fq_fneg_canon hy.2).2).1,
      hneg hx.2, hneg hy.2, hp, Nat.mod_add_mod, Nat.add_mod_mod]
  have hx2 := hx.2.2; have hy2 := hy.2.2
  by_cases hsum : montVal x.b + montVal y.b < pVal
  · rw [Nat.mod_eq_of_lt hsum]
    have heq : pVal - montVal x.b + (pVal - montVal y.b) = (pVal - (montVal x.b + montVal y.b)) + pVal := by omega
    rw [heq, Nat.add_mod_right]
  · have hmod : (montVal x.b + montVal y.b) % pVal = montVal x.b + montVal y.b - pVal := by
      have heq : montVal x.b + montVal y.b = (montVal x.b + montVal y.b - pVal) + pVal := by omega
      calc (montVal x.b + montVal y.b) % pVal
          = ((montVal x.b + montVal y.b - pVal) + pVal) % pVal := congrArg (· % pVal) heq
        _ = (montVal x.b + montVal y.b - pVal) % pVal := Nat.add_mod_right _ _
        _ = montVal x.b + montVal y.b - pVal := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have heq : pVal - (montVal x.b + montVal y.b - pVal) = pVal - montVal x.b + (pVal - montVal y.b) := by omega
    rw [heq]

-- ============================================================================
-- Section 3: Curve `G1` & Twist `G2` Group Identity & Encoding Laws
-- ============================================================================

private theorem mont_isZero_zero : Mont.isZero Mont.zero = true := by decide

theorem g1Double_infinity : Bn254.g1Double Bn254.g1Infinity = Bn254.g1Infinity := by
  unfold Bn254.g1Double Bn254.g1Infinity; simp [mont_isZero_zero]

theorem g1Double_z_zero {a : Bn254.G1} (hz : Mont.isZero a.z = true) :
    Bn254.g1Double a = Bn254.g1Infinity := by
  unfold Bn254.g1Double; simp [hz]

theorem g1Double_y_zero {a : Bn254.G1} (hy : Mont.isZero a.y = true) :
    Bn254.g1Double a = Bn254.g1Infinity := by
  unfold Bn254.g1Double; simp [hy]

theorem g1Add_infinity_left (b : Bn254.G1) :
    Bn254.g1Add Bn254.g1Infinity b = b := by
  unfold Bn254.g1Add Bn254.g1Infinity; simp [mont_isZero_zero]

theorem g1Add_infinity_right (a : Bn254.G1) (ha : Mont.isZero a.z = false) :
    Bn254.g1Add a Bn254.g1Infinity = a := by
  unfold Bn254.g1Add Bn254.g1Infinity; simp [ha, mont_isZero_zero]

theorem g1Affine_infinity : Bn254.g1Affine Bn254.g1Infinity = (Mont.zero, Mont.zero) := by
  unfold Bn254.g1Affine Bn254.g1Infinity; simp [mont_isZero_zero]

/-- `Bn254.g1ToBytes` always produces exactly 64 bytes (32-byte x || 32-byte y). -/
theorem g1ToBytes_size (a : Bn254.G1) (big : Bool) :
    (Bn254.g1ToBytes a big).size = 64 := by
  unfold Bn254.g1ToBytes
  rw [ByteArray.size_append, mont_toBytes_size, mont_toBytes_size]

private theorem ite_true_eq {α : Type} (c : Bool) (t e : α) (hc : c = true) :
    (if c = true then t else e) = t := by rw [hc]; rfl

private theorem ite_false_eq {α : Type} (c : Bool) (t e : α) (hc : c = false) :
    (if c = true then t else e) = e := by rw [hc]; rfl

/-- `Bn254.g1OfBytes` rejects points with both compression flags set (`flags == 3`) when non-zero. -/
theorem g1OfBytes_rejects_flags_3 (b : ByteArray) (o : Nat) (big : Bool)
    (hnz : !(Mont.isZero (Mont.ofBytes b o big) && Mont.isZero (Mont.ofBytes b (o + 32) big)) = true)
    (hflags : (Mont.ofBytes b (o + 32) big)[7]! >>> 30 = 3) :
    Bn254.g1OfBytes b o big = none := by
  rw [Bn254.g1OfBytes]
  have h1 : (Mont.isZero (Mont.ofBytes b o big) && Mont.isZero (Mont.ofBytes b (o + 32) big)) = false := by
    cases h : Mont.isZero (Mont.ofBytes b o big) && Mont.isZero (Mont.ofBytes b (o + 32) big) <;> simp_all
  have h2 : (((Mont.ofBytes b (o + 32) big)[7]! >>> 30 == 3) ||
      Mont.atLeast (Mont.ofBytes b o big) Bn254.p ||
      Mont.atLeast ((Mont.ofBytes b (o + 32) big).set! 7 ((Mont.ofBytes b (o + 32) big)[7]! &&& 0x3FFFFFFF)) Bn254.p) = true := by
    rw [hflags]; rfl
  rw [ite_false_eq _ _ _ h1, ite_true_eq _ _ _ h2]

/-- `Bn254.g1OfBytes` rejects non-canonical x-coordinates (`x ≥ p`). -/
theorem g1OfBytes_rejects_noncanonical_x (b : ByteArray) (o : Nat) (big : Bool)
    (hnz : !(Mont.isZero (Mont.ofBytes b o big) && Mont.isZero (Mont.ofBytes b (o + 32) big)) = true)
    (hge : Mont.atLeast (Mont.ofBytes b o big) Bn254.p = true) :
    Bn254.g1OfBytes b o big = none := by
  rw [Bn254.g1OfBytes]
  have h1 : (Mont.isZero (Mont.ofBytes b o big) && Mont.isZero (Mont.ofBytes b (o + 32) big)) = false := by
    cases h : Mont.isZero (Mont.ofBytes b o big) && Mont.isZero (Mont.ofBytes b (o + 32) big) <;> simp_all
  have h2 : (((Mont.ofBytes b (o + 32) big)[7]! >>> 30 == 3) ||
      Mont.atLeast (Mont.ofBytes b o big) Bn254.p ||
      Mont.atLeast ((Mont.ofBytes b (o + 32) big).set! 7 ((Mont.ofBytes b (o + 32) big)[7]! &&& 0x3FFFFFFF)) Bn254.p) = true := by
    simp [hge]
  rw [ite_false_eq _ _ _ h1, ite_true_eq _ _ _ h2]

theorem g2Double_infinity : Bn254.g2Double Bn254.g2Infinity = Bn254.g2Infinity := by
  unfold Bn254.g2Double Bn254.g2Infinity; rfl

theorem g2Add_infinity_left (b : Bn254.G2) :
    Bn254.g2Add Bn254.g2Infinity b = b := by
  unfold Bn254.g2Add Bn254.g2Infinity; rfl

theorem g2Add_infinity_right (a : Bn254.G2) (ha : a.infinite = false) :
    Bn254.g2Add a Bn254.g2Infinity = a := by
  unfold Bn254.g2Add Bn254.g2Infinity; simp [ha]

theorem g2InSubgroup_infinity : Bn254.g2InSubgroup Bn254.g2Infinity = true := by
  unfold Bn254.g2InSubgroup Bn254.g2Infinity; rfl

-- ============================================================================
-- Section 4: `Fq12`, `pairingCheck`, and `convert` Serialization Invariants
-- ============================================================================

theorem one12_size : Bn254.one12.size = 12 := by
  have hgen : ∀ (v : Bn254.Fq), ((Array.replicate 12 Mont.zero).set! 0 v).size = 12 := by
    intro v; simp
  exact hgen Bn254.one

theorem isOne12_one12 : Bn254.isOne12 Bn254.one12 = true := by
  have hgen : ∀ (v : Bn254.Fq),
      Mont.same v Bn254.one = true →
      Bn254.isOne12 ((Array.replicate 12 Mont.zero).set! 0 v) = true := by
    intro v hsame_v
    unfold Bn254.isOne12
    dsimp only [Id.run, Bind.bind, Pure.pure]
    have h0 : ((Array.replicate 12 Mont.zero).set! 0 v)[0]! = v := by
      rw [Array.set!_eq_setIfInBounds, getElem!_pos _ 0 (by simp), Array.getElem_setIfInBounds]
      · simp
      · simp
    have hsame : Mont.same (((Array.replicate 12 Mont.zero).set! 0 v)[0]!) Bn254.one = true := by
      rw [h0]; exact hsame_v
    simp only [hsame, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hchk := list_forIn_check
      (List.range' [1:12].start [1:12].size [1:12].step)
      (fun i => !Mont.isZero ((Array.replicate 12 Mont.zero).set! 0 v)[i]!)
    rw [hchk]
    have hall : (List.range' [1:12].start [1:12].size [1:12].step).all
        (fun i => !(!Mont.isZero ((Array.replicate 12 Mont.zero).set! 0 v)[i]!)) = true := by
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range'] at hi
      rcases hi with ⟨k, hk, heq⟩
      have hs : [1:12].start = 1 := rfl
      have hst : [1:12].step = 1 := rfl
      have hsz : [1:12].size = 11 := rfl
      rw [hs, hst] at heq; rw [hsz] at hk
      have hget : ((Array.replicate 12 Mont.zero).set! 0 v)[i]! = Mont.zero := by
        rw [Array.set!_eq_setIfInBounds, getElem!_pos _ i (by simp; omega), Array.getElem_setIfInBounds]
        · have hne : 0 ≠ i := by omega
          simp only [hne, ↓reduceIte]
          exact Array.getElem_replicate (by simp; omega)
      rw [hget, mont_isZero_zero]; rfl
    rw [hall]; rfl
  exact hgen Bn254.one (mont_same_refl Bn254.one)

private theorem foldl_push_arr_size {α β : Type} (g : α → β) (l : List α) (acc : Array β) :
    (l.foldl (fun a x => a.push (g x)) acc).size = acc.size + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, List.length_cons, ih, Array.size_push]; omega

theorem conj12_size (x : Bn254.Fq12) : (Bn254.conj12 x).size = 12 := by
  unfold Bn254.conj12; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_push_arr_size]
  simp [List.length_range']

private theorem conj12_eq_arr (x : Bn254.Fq12) :
    Bn254.conj12 x =
      #[x[0]!, Bn254.fneg x[1]!, x[2]!, Bn254.fneg x[3]!, x[4]!, Bn254.fneg x[5]!,
        x[6]!, Bn254.fneg x[7]!, x[8]!, Bn254.fneg x[9]!, x[10]!, Bn254.fneg x[11]!] := by
  unfold Bn254.conj12; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hr : List.range' [0:12].start [0:12].size [0:12].step = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
  rw [hr]; rfl

theorem conj12_getElem {x : Bn254.Fq12} {i : Nat} (hi : i < 12) :
    (Bn254.conj12 x)[i]'(by rw [conj12_size]; exact hi) =
      if i % 2 == 1 then Bn254.fneg x[i]! else x[i]! := by
  have heq := conj12_eq_arr x
  simp only [heq]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl

/-- `Bn254.conj12` (Frobenius `p⁶` conjugation) is an involution on canonical `Fq12` elements. -/
theorem conj12_conj12 {x : Bn254.Fq12} (hx : Fq12Canon x) :
    Bn254.conj12 (Bn254.conj12 x) = x := by
  apply Array.ext (by rw [conj12_size, hx.1])
  intro i hi1 hi2
  have hi : i < 12 := by rw [← hx.1]; exact hi2
  rw [conj12_getElem hi]
  have hget : (Bn254.conj12 x)[i]! = if i % 2 == 1 then Bn254.fneg x[i]! else x[i]! := by
    rw [getElem!_pos (Bn254.conj12 x) i (by rw [conj12_size]; exact hi)]
    exact conj12_getElem hi
  rw [hget]
  have hxi : x[i]! = x[i]'hi2 := getElem!_pos x i hi2
  by_cases hodd : (i % 2 == 1) = true
  · simp only [hodd, ↓reduceIte, hxi]
    exact fq_fneg_fneg (hx.2 i hi2)
  · simp only [hodd, Bool.false_eq_true, ↓reduceIte, hxi]

theorem timesW_size (x : Bn254.Fq12) : (Bn254.timesW x).size = 12 := by
  unfold Bn254.timesW; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_push_arr_size]
  simp [List.length_range']

theorem bytesOf_size (a : Bn254.Fq) : (Bn254.bytesOf a).size = 32 :=
  mont_toBytes_size (Bn254.fq.leave a) true

theorem zeroBytes_size (n : Nat) : (Bn254.zeroBytes n).size = n := by
  unfold Bn254.zeroBytes; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_push_byte_size]
  have h0 : (ByteArray.emptyWithCapacity n).size = 0 := rfl
  simp [h0, List.length_range']

private theorem id_ite_true {α : Type} (c : Bool) (t e : Id α) (hc : c = true) :
    (if c = true then t else e).run = t.run := by rw [hc]; rfl

private theorem id_ite_false {α : Type} (c : Bool) (t e : Id α) (hc : c = false) :
    (if c = true then t else e).run = e.run := by rw [hc]; rfl

/-- Empty pairing input vacuously returns `1` (the identity pairing product). -/
theorem pairingCheck_empty (big : Bool) : Bn254.pairingCheck ByteArray.empty big = 1 := by
  rw [Bn254.pairingCheck]
  have hhave : ∀ {α β : Type} (v : α) (k : α → Id β) (r : β), (k v).run = r → (have x := v; k x).run = r :=
    fun _ _ _ h => h
  have hbind : ∀ {α β : Type} (res : Id α) (k : α → Id β) (r : β), (k res.run).run = r → (res >>= k).run = r :=
    fun _ _ _ h => h
  have hloop : ∀ (f : Nat → Option Nat × Array Bn254.G2 × Array Bn254.Fq × Array Bn254.Fq →
      Id (ForInStep (Option Nat × Array Bn254.G2 × Array Bn254.Fq × Array Bn254.Fq)))
      (init : Option Nat × Array Bn254.G2 × Array Bn254.Fq × Array Bn254.Fq),
      (forIn (m := Id) [0:ByteArray.empty.size / 192] init f).run = init := by
    intro f init
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have h0 : List.range' [0:ByteArray.empty.size / 192].start [0:ByteArray.empty.size / 192].size
        [0:ByteArray.empty.size / 192].step = [] := rfl
    rw [h0]; rfl
  apply hhave; apply hhave; apply hhave
  apply hbind
  rw [hloop]
  apply hhave; apply hhave; apply hhave; apply hhave; apply hhave; apply hhave
  change (if ((Array.emptyWithCapacity 4 : Array Bn254.G2).size == 0) = true then pure (f := Id) 1 else _).run = 1
  have hsz : ((Array.emptyWithCapacity 4 : Array Bn254.G2).size == 0) = true := rfl
  exact id_ite_true _ _ _ hsz

/-- `Bn254.convert` rejects malformed input lengths for all four compression/decompression ops. -/
theorem convert_wrong_length (op : Nat) (input : ByteArray)
    (hbad : input.size ≠ (if (op == 0 || op == 2) = true then 2 * (if op ≥ 2 then 64 else 32)
                          else if op ≥ 2 then 64 else 32)) :
    Bn254.convert op input = ByteArray.empty := by
  rw [Bn254.convert]
  have hc : (input.size != (if (op == 0 || op == 2) = true then 2 * (if op ≥ 2 then 64 else 32)
                            else if op ≥ 2 then 64 else 32)) = true := bne_iff_ne.mpr hbad
  exact id_ite_true _ _ _ hc

/-- `Bn254.convert` maps all-zero encodings (point at infinity) directly to all-zero output of the target size. -/
theorem convert_allZero (op : Nat) (input : ByteArray)
    (hlen : input.size = (if (op == 0 || op == 2) = true then 2 * (if op ≥ 2 then 64 else 32)
                          else if op ≥ 2 then 64 else 32))
    (hz : Bn254.allZero input = true) :
    Bn254.convert op input =
      Bn254.zeroBytes (if (op == 0 || op == 2) = true then (if op ≥ 2 then 64 else 32)
                       else 2 * (if op ≥ 2 then 64 else 32)) := by
  rw [Bn254.convert]
  have hc1 : (input.size != (if (op == 0 || op == 2) = true then 2 * (if op ≥ 2 then 64 else 32)
                             else if op ≥ 2 then 64 else 32)) = false := by
    rw [hlen]; exact bne_self_eq_false _
  rw [id_ite_false _ _ _ hc1, id_ite_true _ _ _ hz]
  rfl

/-- `Bn254.convert` rejects non-zero inputs with invalid compression flags (`0xC0`, i.e., `flags == 3`). -/
theorem convert_rejects_flags_3 (op : Nat) (input : ByteArray)
    (hlen : input.size = (if (op == 0 || op == 2) = true then 2 * (if op ≥ 2 then 64 else 32)
                          else if op ≥ 2 then 64 else 32))
    (hnz : Bn254.allZero input = false)
    (hflags : input[if (op == 0 || op == 2) = true then (if op ≥ 2 then 64 else 32) else 0]! >>> 6 = 3) :
    Bn254.convert op input = ByteArray.empty := by
  rw [Bn254.convert]
  have hc1 : (input.size != (if (op == 0 || op == 2) = true then 2 * (if op ≥ 2 then 64 else 32)
                             else if op ≥ 2 then 64 else 32)) = false := by
    rw [hlen]; exact bne_self_eq_false _
  have hc3 : ((input[if (op == 0 || op == 2) = true then (if op ≥ 2 then 64 else 32) else 0]! >>> 6) == 3) = true := by
    rw [hflags]; rfl
  rw [id_ite_false _ _ _ hc1, id_ite_false _ _ _ hnz, id_ite_true _ _ _ hc3]
  rfl

end Proofs.CryptoCurve.Bn254
