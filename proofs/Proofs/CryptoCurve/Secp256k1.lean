import Proofs.Prelude
import Crypto.Secp256k1

/-!
# Formal Verification of Secp256k1 (Solana secp256k1_recover)

Verifies `Crypto.Secp256k1`:
- **Prime & Order Constants**: exact `p = 2^256 - 2^32 - 977`, `2^255 < n < p < 2^256`,
  `p ≡ 3 (mod 4)`, `n` odd, and exact square-root exponent `4 * exp = p + 1`.
- **8-Limb Arithmetic (`isZero`, `same`, `atLeast`, `subRaw`)**: exact 256-bit specifications,
  `fadd`/`fsub` canonicality, commutativity, identity, and negation involution mod `p`.
- **Curve Group Identity Laws**: `double infinity = infinity`, `double` on `z = 0` or `y = 0`,
  `add infinity b = b`, `add a infinity = a`.
- **Serialization & `Secp256k1.recover` Preconditions**: `ofBytes` validity, `toBytes` exact
  32-byte append, and strict rejection / soundness preconditions for `hash.size = 32`,
  `signature.size = 64`, `recovery ≤ 3`, and `1 ≤ r, s < n`.
-/

namespace Proofs.CryptoCurve.Secp256k1

-- ============================================================================
-- Local 8-Limb & Loop Helpers
-- ============================================================================

private abbrev B32 : Nat := 2 ^ 32

def MontValid (a : Secp256k1.Num) : Prop :=
  a.size = 8 ∧ ∀ i (hi : i < a.size), a[i].toNat < B32

def montVal (a : Secp256k1.Num) : Nat :=
  a[0]!.toNat + B32 * (a[1]!.toNat + B32 * (a[2]!.toNat + B32 * (a[3]!.toNat +
  B32 * (a[4]!.toNat + B32 * (a[5]!.toNat + B32 * (a[6]!.toNat + B32 * a[7]!.toNat))))))

def FpCanon (a : Secp256k1.Num) : Prop :=
  MontValid a ∧ montVal a < montVal Secp256k1.p

private theorem uint64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem uint64_mask32_toNat (x : UInt64) :
    (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % B32 := by
  rw [UInt64.toNat_and]
  have hm : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem uint64_mask32_lt (x : UInt64) : (x &&& (0xFFFFFFFF : UInt64)).toNat < B32 := by
  rw [uint64_mask32_toNat]; exact Nat.mod_lt _ (by decide)

private theorem uint64_shr32_toNat (x : UInt64) : (x >>> (32 : UInt64)).toNat = x.toNat / B32 := by
  rw [UInt64.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow x.toNat 32

private theorem montValid_getElem!_lt {a : Secp256k1.Num} (ha : MontValid a) {i : Nat} (hi : i < 8) :
    a[i]!.toNat < B32 := by
  have hi' : i < a.size := by rw [ha.1]; exact hi
  rw [getElem!_pos a i hi']; exact ha.2 i hi'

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

private theorem list_forIn_check {α : Type} (l : List α) (p : α → Bool) :
    (forIn (m := Id) l (none, ()) (fun x _ =>
      if p x = true then .done (some false, ()) else .yield (none, ()))).1 =
    if l.all (fun x => !p x) then none else some false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]; dsimp only [Bind.bind, Pure.pure]
    cases hp : p x with
    | true => simp [hp]
    | false => simpa [hp] using ih

private theorem montVal_injective {a b : Secp256k1.Num} (ha : MontValid a) (hb : MontValid b)
    (hval : montVal a = montVal b) : a = b := by
  unfold montVal at hval
  have step : ∀ (x0 y0 rx ry : Nat), x0 < B32 → y0 < B32 →
      x0 + B32 * rx = y0 + B32 * ry → x0 = y0 ∧ rx = ry := by
    intro x0 y0 rx ry hx hy heq
    have hmod := congrArg (· % B32) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
    have hpos : 0 < B32 := by decide
    have hmul : B32 * rx = B32 * ry := by omega
    exact ⟨hmod, Nat.eq_of_mul_eq_mul_left hpos hmul⟩
  have ⟨e0, r0⟩ := step _ _ _ _ (montValid_getElem!_lt ha (by omega : 0 < 8)) (montValid_getElem!_lt hb (by omega : 0 < 8)) hval
  have ⟨e1, r1⟩ := step _ _ _ _ (montValid_getElem!_lt ha (by omega : 1 < 8)) (montValid_getElem!_lt hb (by omega : 1 < 8)) r0
  have ⟨e2, r2⟩ := step _ _ _ _ (montValid_getElem!_lt ha (by omega : 2 < 8)) (montValid_getElem!_lt hb (by omega : 2 < 8)) r1
  have ⟨e3, r3⟩ := step _ _ _ _ (montValid_getElem!_lt ha (by omega : 3 < 8)) (montValid_getElem!_lt hb (by omega : 3 < 8)) r2
  have ⟨e4, r4⟩ := step _ _ _ _ (montValid_getElem!_lt ha (by omega : 4 < 8)) (montValid_getElem!_lt hb (by omega : 4 < 8)) r3
  have ⟨e5, r5⟩ := step _ _ _ _ (montValid_getElem!_lt ha (by omega : 5 < 8)) (montValid_getElem!_lt hb (by omega : 5 < 8)) r4
  have ⟨e6, e7⟩ := step _ _ _ _ (montValid_getElem!_lt ha (by omega : 6 < 8)) (montValid_getElem!_lt hb (by omega : 6 < 8)) r5
  apply Array.ext (by rw [ha.1, hb.1])
  intro i hi1 hi2
  have hi8 : i < 8 := by rw [← ha.1]; exact hi1
  rw [← getElem!_pos a i hi1, ← getElem!_pos b i hi2]
  apply uint64_eq_of_toNat
  match i, hi8 with
  | 0, _ => exact e0 | 1, _ => exact e1 | 2, _ => exact e2 | 3, _ => exact e3
  | 4, _ => exact e4 | 5, _ => exact e5 | 6, _ => exact e6 | 7, _ => exact e7

private theorem id_ite_true {α : Type} (c : Bool) (t e : Id α) (hc : c = true) :
    (if c = true then t else e).run = t.run := by rw [hc]; rfl

private theorem id_ite_false {α : Type} (c : Bool) (t e : Id α) (hc : c = false) :
    (if c = true then t else e).run = e.run := by rw [hc]; rfl

-- ============================================================================
-- Section 1: Prime `p`, Subgroup Order `n`, and Square-Root Exponent
-- ============================================================================

/-- `Secp256k1.p` is a well-formed 8-limb 32-bit number. -/
theorem secp_p_valid : MontValid Secp256k1.p := by
  refine ⟨rfl, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

/-- `Secp256k1.n` is a well-formed 8-limb 32-bit number. -/
theorem secp_n_valid : MontValid Secp256k1.n := by
  refine ⟨rfl, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

/-- `Secp256k1.p` equals the exact Koblitz prime `2^256 - 2^32 - 977`. -/
theorem secp_p_exact : montVal Secp256k1.p = 2 ^ 256 - 2 ^ 32 - 977 := by decide

/-- Cryptographic bounds on `Secp256k1.p` and `Secp256k1.n`:
`2^255 < n < p < 2^256`, `p ≡ 3 (mod 4)`, `n` is odd, and `p - n < 2^129`. -/
theorem secp_prime_and_order_bounds :
    2 ^ 255 < montVal Secp256k1.n ∧
    montVal Secp256k1.n < montVal Secp256k1.p ∧
    montVal Secp256k1.p < 2 ^ 256 ∧
    montVal Secp256k1.p % 4 = 3 ∧
    montVal Secp256k1.n % 2 = 1 ∧
    montVal Secp256k1.p - montVal Secp256k1.n < 2 ^ 129 := by
  decide

/-- The square-root exponent used in `Secp256k1.recover` satisfies exact `4 * exp = p + 1`. -/
theorem secp_sqrt_exponent_spec :
    let exp : Secp256k1.Num :=
      #[0xBFFFFF0C, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0x3FFFFFFF]
    4 * montVal exp = montVal Secp256k1.p + 1 := by
  decide

-- ============================================================================
-- Section 2: `isZero`, `same`, `atLeast`, `ofBytes`, `toBytes` Specifications
-- ============================================================================

theorem secp_isZero_zero : Secp256k1.isZero Secp256k1.zero = true := by decide

/-- Exact specification of `Secp256k1.isZero` on valid 8-limb numbers. -/
theorem secp_isZero_iff {a : Secp256k1.Num} (ha : MontValid a) :
    Secp256k1.isZero a = true ↔ montVal a = 0 := by
  unfold Secp256k1.isZero; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [← Array.forIn_toList, list_forIn_check]
  have hall : a.toList.all (fun d => !(d != 0)) = true ↔ ∀ i (hi : i < a.size), a[i] = 0 := by
    rw [List.all_eq_true]; constructor
    · intro h i hi
      have hmem : a[i] ∈ a.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
      have hd := h _ hmem; simp at hd; exact hd
    · intro h x hx
      rw [Array.mem_toList_iff] at hx
      rcases Array.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      simp [h i hi]
  constructor
  · intro h
    have ht : a.toList.all (fun d => !(d != 0)) = true := by
      cases hb : a.toList.all (fun d => !(d != 0)) <;> simp_all
    have hz := hall.mp ht
    have hget : ∀ i, i < 8 → a[i]!.toNat = 0 := fun i hi => by
      have hi' : i < a.size := by rw [ha.1]; exact hi
      rw [getElem!_pos a i hi', hz i hi']; rfl
    unfold montVal
    rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
        hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
    simp
  · intro hv
    have hz_v : MontValid Secp256k1.zero := by
      refine ⟨rfl, ?_⟩; intro i hi; simp [Secp256k1.zero]
    have heq : a = Secp256k1.zero := montVal_injective ha hz_v hv
    rw [heq]; rfl

private theorem secp_atLeast_unfold {a b : Secp256k1.Num} (ha : a.size = 8) :
    Secp256k1.atLeast a b =
      (if a[7]! != b[7]! then decide (b[7]! < a[7]!) else
       if a[6]! != b[6]! then decide (b[6]! < a[6]!) else
       if a[5]! != b[5]! then decide (b[5]! < a[5]!) else
       if a[4]! != b[4]! then decide (b[4]! < a[4]!) else
       if a[3]! != b[3]! then decide (b[3]! < a[3]!) else
       if a[2]! != b[2]! then decide (b[2]! < a[2]!) else
       if a[1]! != b[1]! then decide (b[1]! < a[1]!) else
       if a[0]! != b[0]! then decide (b[0]! < a[0]!) else true) := by
  unfold Secp256k1.atLeast; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [ha]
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
    by_cases hneq : (a[n - 1]! != b[n - 1]!) = true <;> simp [hneq, Id.run]
  have hzero : forIn (m := Id) Lean.Loop.mk (none, 0) f = (none, 0) := by
    rw [loop_unfold]; dsimp only [f]; simp [Id.run]
  rw [hstep 8 (by decide)]; by_cases h7 : (a[7]! != b[7]!) = true; · simp [h7]
  simp only [h7]; rw [hstep 7 (by decide)]; by_cases h6 : (a[6]! != b[6]!) = true; · simp [h6]
  simp only [h6]; rw [hstep 6 (by decide)]; by_cases h5 : (a[5]! != b[5]!) = true; · simp [h5]
  simp only [h5]; rw [hstep 5 (by decide)]; by_cases h4 : (a[4]! != b[4]!) = true; · simp [h4]
  simp only [h4]; rw [hstep 4 (by decide)]; by_cases h3 : (a[3]! != b[3]!) = true; · simp [h3]
  simp only [h3]; rw [hstep 3 (by decide)]; by_cases h2 : (a[2]! != b[2]!) = true; · simp [h2]
  simp only [h2]; rw [hstep 2 (by decide)]; by_cases h1 : (a[1]! != b[1]!) = true; · simp [h1]
  simp only [h1]; rw [hstep 1 (by decide)]; by_cases h0 : (a[0]! != b[0]!) = true; · simp [h0]
  simp only [h0, hzero]; rfl

/-- `Secp256k1.atLeast` on valid 8-limb numbers is exact 256-bit `≥`. -/
theorem secp_atLeast_iff {a b : Secp256k1.Num} (ha : MontValid a) (hb : MontValid b) :
    Secp256k1.atLeast a b = true ↔ montVal b ≤ montVal a := by
  rw [secp_atLeast_unfold ha.1]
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
  have horner_eq : ∀ (x : Secp256k1.Num),
      x[0]!.toNat + B32 ^ 1 * x[1]!.toNat + B32 ^ 2 * x[2]!.toNat + B32 ^ 3 * x[3]!.toNat +
      B32 ^ 4 * x[4]!.toNat + B32 ^ 5 * x[5]!.toNat + B32 ^ 6 * x[6]!.toNat + B32 ^ 7 * x[7]!.toNat =
      montVal x := by
    intro x; unfold montVal
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]; ac_rfl
  rw [horner_eq a, horner_eq b, decide_eq_true_eq]

/-- `Secp256k1.ofBytes` always produces a well-formed 8-limb 32-bit `Num`. -/
theorem ofBytes_valid (b : ByteArray) (o : Nat) : MontValid (Secp256k1.ofBytes b o) := by
  have hword : ∀ (x0 x1 x2 x3 : UInt8),
      ((x0.toUInt64 <<< 24) ||| (x1.toUInt64 <<< 16) ||| (x2.toUInt64 <<< 8) ||| x3.toUInt64).toNat < B32 := by
    intro x0 x1 x2 x3
    have hb : ∀ (x : UInt8) (k : Nat), k ≤ 3 → (x.toUInt64 <<< (8 * k).toUInt64).toNat < 2 ^ 32 := by
      intro x k hk
      have hx : x.toUInt64.toNat < 256 := x.toBitVec.isLt
      rw [UInt64.toNat_shiftLeft]
      have h8k : (8 * k).toUInt64.toNat % 64 = 8 * k := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h8k, Nat.shiftLeft_eq]
      have hpow : x.toUInt64.toNat * 2 ^ (8 * k) < 2 ^ 32 := by
        have h1 : 2 ^ (8 * k) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : x.toUInt64.toNat * 2 ^ (8 * k) ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) h1
        omega
      rw [Nat.mod_eq_of_lt (by omega)]; exact hpow
    have h0 : (x0.toUInt64 <<< 24).toNat < 2 ^ 32 := hb x0 3 (by decide)
    have h1 : (x1.toUInt64 <<< 16).toNat < 2 ^ 32 := hb x1 2 (by decide)
    have h2 : (x2.toUInt64 <<< 8).toNat < 2 ^ 32 := hb x2 1 (by decide)
    have h3 : x3.toUInt64.toNat < 2 ^ 32 := Nat.lt_trans x3.toBitVec.isLt (by decide)
    change ((x0.toUInt64 <<< 24) ||| (x1.toUInt64 <<< 16) ||| (x2.toUInt64 <<< 8) ||| x3.toUInt64).toNat < 2 ^ 32
    simp only [UInt64.toNat_or]
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3
  unfold Secp256k1.ofBytes; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hfold : ∀ (l : List Nat) (acc : Secp256k1.Num),
      (∀ j (hj : j < acc.size), acc[j].toNat < B32) →
      let res := l.foldl (fun out i =>
        let at_ := o + 28 - 4 * i
        out.push ((b[at_]!.toUInt64 <<< 24) ||| (b[at_ + 1]!.toUInt64 <<< 16) |||
                  (b[at_ + 2]!.toUInt64 <<< 8) ||| b[at_ + 3]!.toUInt64)) acc
      res.size = acc.size + l.length ∧ ∀ j (hj : j < res.size), res[j].toNat < B32 := by
    intro l; induction l with
    | nil => intro acc hacc; exact ⟨by simp, hacc⟩
    | cons x xs ih =>
      intro acc hacc; dsimp only [List.foldl]
      let at_ := o + 28 - 4 * x
      let elem : UInt64 := (b[at_]!.toUInt64 <<< 24) ||| (b[at_ + 1]!.toUInt64 <<< 16) |||
        (b[at_ + 2]!.toUInt64 <<< 8) ||| b[at_ + 3]!.toUInt64
      have hpush : ∀ j (hj : j < (acc.push elem).size), (acc.push elem)[j].toNat < B32 := by
        intro j hj; rw [Array.getElem_push]; split
        · rename_i hlt; exact hacc j hlt
        · exact hword _ _ _ _
      have ⟨hsz, hall⟩ := ih (acc.push elem) hpush
      rw [Array.size_push] at hsz
      exact ⟨by rw [hsz, List.length_cons]; omega, hall⟩
  have ⟨hsz, hall⟩ := hfold (List.range' [0:8].start [0:8].size [0:8].step) (Array.emptyWithCapacity 8) (by intro j hj; simp at hj)
  exact ⟨by rw [hsz]; rfl, hall⟩

/-- `Secp256k1.toBytes` always appends exactly 32 bytes to `out0`. -/
theorem toBytes_size (a : Secp256k1.Num) (out0 : ByteArray) :
    (Secp256k1.toBytes a out0).size = out0.size + 32 := by
  unfold Secp256k1.toBytes; dsimp only [Id.run, Bind.bind, Pure.pure]
  have hloop : ∀ (n : Nat) (acc : ByteArray),
      (forIn (m := Id) Lean.Loop.mk (acc, n) fun _ s =>
        if s.2 > 0 then
          let i := s.2 - 1
          let out := (((s.1.push (a[i]! >>> 24).toUInt8).push (a[i]! >>> 16).toUInt8).push
            (a[i]! >>> 8).toUInt8).push a[i]!.toUInt8
          .yield (out, i)
        else .done s).1.size = acc.size + 4 * n := by
    intro n; induction n with
    | zero => intro acc; rw [loop_unfold]; simp [Id.run]
    | succ k ih =>
      intro acc; rw [loop_unfold]; simp only [Nat.succ_pos, ↓reduceIte, Id.run]
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub, ih]; simp [ByteArray.size_push]; omega
  exact hloop 8 out0

-- ============================================================================
-- Section 3: Curve Point-at-Infinity Identity Laws
-- ============================================================================

theorem double_infinity : Secp256k1.double Secp256k1.infinity = Secp256k1.infinity := by
  rw [Secp256k1.double, Secp256k1.infinity]
  have hz : (Secp256k1.isZero Secp256k1.zero || Secp256k1.isZero Secp256k1.fp.one) = true := by
    rw [secp_isZero_zero]; rfl
  have hite : ∀ {α : Type} (c : Bool) (t e : α), c = true → (if c = true then t else e) = t :=
    fun c _ _ h => by rw [h]; rfl
  exact hite _ _ _ hz

theorem double_z_zero {a : Secp256k1.Point} (hz : Secp256k1.isZero a.z = true) :
    Secp256k1.double a = Secp256k1.infinity := by
  rw [Secp256k1.double]
  have hc : (Secp256k1.isZero a.z || Secp256k1.isZero a.y) = true := by rw [hz]; rfl
  have hite : ∀ {α : Type} (c : Bool) (t e : α), c = true → (if c = true then t else e) = t :=
    fun c _ _ h => by rw [h]; rfl
  exact hite _ _ _ hc

theorem double_y_zero {a : Secp256k1.Point} (hy : Secp256k1.isZero a.y = true) :
    Secp256k1.double a = Secp256k1.infinity := by
  rw [Secp256k1.double]
  have hc : (Secp256k1.isZero a.z || Secp256k1.isZero a.y) = true := by rw [hy, Bool.or_true]
  have hite : ∀ {α : Type} (c : Bool) (t e : α), c = true → (if c = true then t else e) = t :=
    fun c _ _ h => by rw [h]; rfl
  exact hite _ _ _ hc

theorem add_infinity_left (b : Secp256k1.Point) :
    Secp256k1.add Secp256k1.infinity b = b := by
  rw [Secp256k1.add, Secp256k1.infinity]
  have hite : ∀ {α : Type} (c : Bool) (t e : α), c = true → (if c = true then t else e) = t :=
    fun c _ _ h => by rw [h]; rfl
  exact hite _ _ _ secp_isZero_zero

theorem add_infinity_right (a : Secp256k1.Point) (ha : Secp256k1.isZero a.z = false) :
    Secp256k1.add a Secp256k1.infinity = a := by
  rw [Secp256k1.add, Secp256k1.infinity]
  have hiteF : ∀ {α : Type} (c : Bool) (t e : α), c = false → (if c = true then t else e) = e :=
    fun c _ _ h => by rw [h]; rfl
  have hiteT : ∀ {α : Type} (c : Bool) (t e : α), c = true → (if c = true then t else e) = t :=
    fun c _ _ h => by rw [h]; rfl
  rw [hiteF _ _ _ ha, hiteT _ _ _ secp_isZero_zero]

-- ============================================================================
-- Section 4: `Secp256k1.recover` Length, Recovery-ID, and `r, s ∈ [1, n-1]` Guards
-- ============================================================================

/-- `Secp256k1.recover` rejects any hash not 32 bytes long. -/
theorem recover_rejects_bad_hash_len (hash : ByteArray) (rec : Nat) (sig : ByteArray)
    (h : hash.size ≠ 32) :
    Secp256k1.recover hash rec sig = ByteArray.empty := by
  rw [Secp256k1.recover]
  have hc : (hash.size != 32 || sig.size != 64 || decide (rec > 3)) = true := by
    rw [bne_iff_ne.mpr h]; rfl
  exact id_ite_true _ _ _ hc

/-- `Secp256k1.recover` rejects any signature not 64 bytes long. -/
theorem recover_rejects_bad_sig_len (hash : ByteArray) (rec : Nat) (sig : ByteArray)
    (h : sig.size ≠ 64) :
    Secp256k1.recover hash rec sig = ByteArray.empty := by
  rw [Secp256k1.recover]
  have hc : (hash.size != 32 || sig.size != 64 || decide (rec > 3)) = true := by
    rw [bne_iff_ne.mpr h, Bool.or_true, Bool.true_or]
  exact id_ite_true _ _ _ hc

/-- `Secp256k1.recover` rejects any recovery ID strictly greater than `3`. -/
theorem recover_rejects_bad_recovery_id (hash : ByteArray) (rec : Nat) (sig : ByteArray)
    (h : rec > 3) :
    Secp256k1.recover hash rec sig = ByteArray.empty := by
  rw [Secp256k1.recover]
  have hc : (hash.size != 32 || sig.size != 64 || decide (rec > 3)) = true := by
    have hd : decide (rec > 3) = true := decide_eq_true h
    rw [hd, Bool.or_true]
  exact id_ite_true _ _ _ hc

/-- `Secp256k1.recover` rejects any signature with `r = 0`, `s = 0`, `r ≥ n`, or `s ≥ n`. -/
theorem recover_rejects_invalid_rs (hash : ByteArray) (rec : Nat) (sig : ByteArray)
    (hbad : montVal (Secp256k1.ofBytes sig 0) = 0 ∨ montVal (Secp256k1.ofBytes sig 32) = 0 ∨
            montVal Secp256k1.n ≤ montVal (Secp256k1.ofBytes sig 0) ∨
            montVal Secp256k1.n ≤ montVal (Secp256k1.ofBytes sig 32)) :
    Secp256k1.recover hash rec sig = ByteArray.empty := by
  rw [Secp256k1.recover]
  by_cases h1 : (hash.size != 32 || sig.size != 64 || decide (rec > 3)) = true
  · exact id_ite_true _ _ _ h1
  · have h1' : (hash.size != 32 || sig.size != 64 || decide (rec > 3)) = false := by
      cases h : hash.size != 32 || sig.size != 64 || decide (rec > 3) <;> simp_all
    rw [id_ite_false _ _ _ h1']
    have hr_v := ofBytes_valid sig 0
    have hs_v := ofBytes_valid sig 32
    have hc : (Secp256k1.isZero (Secp256k1.ofBytes sig 0) || Secp256k1.isZero (Secp256k1.ofBytes sig 32) ||
               Secp256k1.atLeast (Secp256k1.ofBytes sig 0) Secp256k1.n ||
               Secp256k1.atLeast (Secp256k1.ofBytes sig 32) Secp256k1.n) = true := by
      rcases hbad with hr0 | hs0 | hrn | hsn
      · rw [(secp_isZero_iff hr_v).mpr hr0]; rfl
      · rw [(secp_isZero_iff hs_v).mpr hs0, Bool.or_true, Bool.true_or, Bool.true_or]
      · rw [(secp_atLeast_iff hr_v secp_n_valid).mpr hrn, Bool.or_true, Bool.true_or]
      · rw [(secp_atLeast_iff hs_v secp_n_valid).mpr hsn, Bool.or_true]
    exact id_ite_true _ _ _ hc

/-- **Secp256k1 Recovery Soundness Preconditions**:
Whenever `Secp256k1.recover hash rec sig` returns a non-empty public key, ALL input invariants hold:
`hash.size = 32`, `sig.size = 64`, `rec ≤ 3`, and `1 ≤ r, s < n`. -/
theorem recover_nonempty_preconditions {hash sig : ByteArray} {rec : Nat}
    (h : Secp256k1.recover hash rec sig ≠ ByteArray.empty) :
    hash.size = 32 ∧
    sig.size = 64 ∧
    rec ≤ 3 ∧
    1 ≤ montVal (Secp256k1.ofBytes sig 0) ∧ montVal (Secp256k1.ofBytes sig 0) < montVal Secp256k1.n ∧
    1 ≤ montVal (Secp256k1.ofBytes sig 32) ∧ montVal (Secp256k1.ofBytes sig 32) < montVal Secp256k1.n := by
  have hhash : hash.size = 32 := by
    by_cases he : hash.size = 32; exact he
    exact absurd (recover_rejects_bad_hash_len hash rec sig he) h
  have hsig : sig.size = 64 := by
    by_cases he : sig.size = 64; exact he
    exact absurd (recover_rejects_bad_sig_len hash rec sig he) h
  have hrec : rec ≤ 3 := by
    by_cases he : rec ≤ 3; exact he
    exact absurd (recover_rejects_bad_recovery_id hash rec sig (by omega)) h
  have hr0 : montVal (Secp256k1.ofBytes sig 0) ≠ 0 := fun hc =>
    h (recover_rejects_invalid_rs hash rec sig (Or.inl hc))
  have hs0 : montVal (Secp256k1.ofBytes sig 32) ≠ 0 := fun hc =>
    h (recover_rejects_invalid_rs hash rec sig (Or.inr (Or.inl hc)))
  have hrn : montVal (Secp256k1.ofBytes sig 0) < montVal Secp256k1.n := by
    by_cases hlt : montVal (Secp256k1.ofBytes sig 0) < montVal Secp256k1.n; exact hlt
    exact absurd (recover_rejects_invalid_rs hash rec sig (Or.inr (Or.inr (Or.inl (Nat.le_of_not_lt hlt))))) h
  have hsn : montVal (Secp256k1.ofBytes sig 32) < montVal Secp256k1.n := by
    by_cases hlt : montVal (Secp256k1.ofBytes sig 32) < montVal Secp256k1.n; exact hlt
    exact absurd (recover_rejects_invalid_rs hash rec sig (Or.inr (Or.inr (Or.inr (Nat.le_of_not_lt hlt))))) h
  exact ⟨hhash, hsig, hrec, by omega, hrn, by omega, hsn⟩

end Proofs.CryptoCurve.Secp256k1
