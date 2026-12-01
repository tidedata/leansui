import Proofs.Prelude
import Crypto.Ecdsa

/-!
# Formal Verification of ECDSA (`Crypto.Ecdsa` — secp256k1 & secp256r1)

Verifies `Crypto.Ecdsa`:
- Verdict codes `0..7` pairwise distinctness, `Ecdsa.gt` exact `<` spec, `Ecdsa.add256` validity & carry spec.
- **K1 (secp256k1)**: `halfN = (n-1)/2`, `pMinusN = p - n`, `4 * sqrtExp = p + 1`, SEC1 `parse` length
  (33/65), tag (`02`/`03`/`04`/`06`/`07`), and `< p` guards; `compressed` 33-byte & `02`/`03` prefix guarantee;
  **low-S non-malleability (`s ≤ n/2`)**, non-zero `r, s ∈ [1, n-1]`, 64-byte sig enforcement in `verifyParsed`;
  65-byte sig & recovery-ID `0..3` & `r, s ∈ [1, n-1]` enforcement in `recover`.
- **R1 (secp256r1)**: `halfN = (n-1)/2`, SEC1 `parse` length (33/65), tag (`02`/`03`/`05`/`04`) guards;
  `compressed` 33-byte & `02`/`03` prefix guarantee; **low-S non-malleability (`s ≤ n/2`, high-S → `verifyGeneralError`)**,
  `1 ≤ r, s < n`, 64-byte sig enforcement in `verifyParsed`; 65-byte sig & recovery-ID `0..3` & `1 ≤ r, s < n`
  enforcement in `recover`; `verifyMsg` dispatch soundness.
-/

namespace Proofs.CryptoCurve.Ecdsa

-- ============================================================================
-- Local 8-Limb & Loop Helpers
-- ============================================================================

private abbrev B32 : Nat := 2 ^ 32

def MontValid (a : Mont.Num) : Prop :=
  a.size = 8 ∧ ∀ i (hi : i < a.size), a[i].toNat < B32

def montVal (a : Mont.Num) : Nat :=
  a[0]!.toNat + B32 * (a[1]!.toNat + B32 * (a[2]!.toNat + B32 * (a[3]!.toNat +
  B32 * (a[4]!.toNat + B32 * (a[5]!.toNat + B32 * (a[6]!.toNat + B32 * a[7]!.toNat))))))

private theorem uint64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem montValid_getElem!_lt {a : Mont.Num} (ha : MontValid a) {i : Nat} (hi : i < 8) :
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

private theorem montVal_injective {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b)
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

private theorem mont_ofBytes_valid (b : ByteArray) (o : Nat) (bigEndian : Bool) :
    MontValid (Mont.ofBytes b o bigEndian) := by
  have hbyte_or : ∀ (x : UInt8) (k : Nat) (d : UInt64), k < 4 → d.toNat < B32 →
      (d ||| (x.toUInt64 <<< (8 * k).toUInt64)).toNat < B32 := by
    intro x k d hk hd
    have hx : x.toUInt64.toNat < 256 := x.toBitVec.isLt
    have hshift : (x.toUInt64 <<< (8 * k).toUInt64).toNat < B32 := by
      rw [UInt64.toNat_shiftLeft]
      have h8k : (8 * k).toUInt64.toNat % 64 = 8 * k := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h8k, Nat.shiftLeft_eq]
      have hpow : x.toUInt64.toNat * 2 ^ (8 * k) < B32 := by
        have h1 : 2 ^ (8 * k) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : x.toUInt64.toNat * 2 ^ (8 * k) ≤ 255 * 2 ^ 24 := Nat.mul_le_mul (by omega) h1
        unfold B32; omega
      rw [Nat.mod_eq_of_lt (by unfold B32 at hpow; omega)]; exact hpow
    rw [UInt64.toNat_or]
    change d.toNat < 2 ^ 32 at hd
    change (x.toUInt64 <<< (8 * k).toUInt64).toNat < 2 ^ 32 at hshift
    exact Nat.or_lt_two_pow hd hshift
  have hinner : ∀ (i : Nat),
      (forIn (m := Id) [0:4] (0 : UInt64) fun k d =>
        .yield (d ||| (b[if bigEndian = true then o + 31 - (4 * i + k) else o + 4 * i + k]!.toUInt64 <<<
          (8 * k).toUInt64))).toNat < B32 := by
    intro i; rw [range_forIn_yield]
    have hr : List.range' [0:4].start [0:4].size [0:4].step = [0, 1, 2, 3] := rfl
    rw [hr]; simp only [List.foldl]
    apply hbyte_or _ 3 _ (by decide); apply hbyte_or _ 2 _ (by decide)
    apply hbyte_or _ 1 _ (by decide); apply hbyte_or _ 0 _ (by decide); decide
  unfold Mont.ofBytes; dsimp only [Id.run, Bind.bind, Pure.pure]; rw [range_forIn_yield]
  have hfold : ∀ (l : List Nat) (acc : Mont.Num),
      (∀ j (hj : j < acc.size), acc[j].toNat < B32) →
      let res := l.foldl (fun out i =>
        out.push (forIn (m := Id) [0:4] (0 : UInt64) fun k d =>
          .yield (d ||| (b[if bigEndian = true then o + 31 - (4 * i + k) else o + 4 * i + k]!.toUInt64 <<<
            (8 * k).toUInt64)))) acc
      res.size = acc.size + l.length ∧ ∀ j (hj : j < res.size), res[j].toNat < B32 := by
    intro l; induction l with
    | nil => intro acc hacc; exact ⟨by simp, hacc⟩
    | cons x xs ih =>
      intro acc hacc; dsimp only [List.foldl]
      let elem := forIn (m := Id) [0:4] (0 : UInt64) fun k d =>
        .yield (d ||| (b[if bigEndian = true then o + 31 - (4 * x + k) else o + 4 * x + k]!.toUInt64 <<<
          (8 * k).toUInt64))
      have hpush : ∀ j (hj : j < (acc.push elem).size), (acc.push elem)[j].toNat < B32 := by
        intro j hj; rw [Array.getElem_push]; split
        · rename_i hlt; exact hacc j hlt
        · exact hinner x
      have ⟨hsz, hall⟩ := ih (acc.push elem) hpush
      rw [Array.size_push] at hsz; exact ⟨by rw [hsz, List.length_cons]; omega, hall⟩
  have ⟨hsz, hall⟩ := hfold (List.range' [0:8].start [0:8].size [0:8].step) (Array.emptyWithCapacity 8) (by intro j hj; simp at hj)
  exact ⟨by rw [hsz]; rfl, hall⟩

private theorem mont_isZero_iff {a : Mont.Num} (ha : MontValid a) :
    Mont.isZero a = true ↔ montVal a = 0 := by
  unfold Mont.isZero; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [← Array.forIn_toList, list_forIn_check]
  have hall : a.toList.all (fun d => !(d != 0)) = true ↔ ∀ i (hi : i < a.size), a[i] = 0 := by
    rw [List.all_eq_true]; constructor
    · intro h i hi
      have hmem : a[i] ∈ a.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
      have hd := h _ hmem; simp at hd; exact hd
    · intro h x hx
      rw [Array.mem_toList_iff] at hx; rcases Array.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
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
    have hz_v : MontValid Mont.zero := by refine ⟨rfl, ?_⟩; intro i hi; simp [Mont.zero]
    have heq : a = Mont.zero := montVal_injective ha hz_v hv
    rw [heq]; rfl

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
  unfold Mont.atLeast; dsimp only [Id.run, Bind.bind, Pure.pure]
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

private theorem ite_true_pure {α : Type} (c : Bool) (t e : α) (hc : c = true) :
    (if c = true then t else e) = t := by rw [hc]; rfl

private theorem ite_false_pure {α : Type} (c : Bool) (t e : α) (hc : c = false) :
    (if c = true then t else e) = e := by rw [hc]; rfl

private theorem id_ite_true {α : Type} (c : Bool) (t e : Id α) (hc : c = true) :
    (if c = true then t else e).run = t.run := by rw [hc]; rfl

private theorem id_ite_false {α : Type} (c : Bool) (t e : Id α) (hc : c = false) :
    (if c = true then t else e).run = e.run := by rw [hc]; rfl

private theorem id_dite_true {α : Type} (p : Prop) [Decidable p] (t e : Id α) (hp : p) :
    (if p then t else e).run = t.run := by simp [hp]

-- ============================================================================
-- Section 1: Verdict Codes, `gt`, `add256`, and Curve Constants
-- ============================================================================

/-- All eight `Ecdsa` verdict codes (`0..7`) are pairwise distinct. -/
theorem verdict_codes_distinct :
    [Ecdsa.ok, Ecdsa.pkInvalidInput, Ecdsa.sigInvalidInput, Ecdsa.sigInputLengthWrong,
     Ecdsa.verifyInvalidSignature, Ecdsa.verifyInvalidInput, Ecdsa.verifyGeneralError,
     Ecdsa.recoverGeneralOpaqueError].Nodup := by
  decide

/-- `Ecdsa.gt a b = true` iff `montVal b < montVal a` on valid 8-limb numbers. -/
theorem ecdsa_gt_iff {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b) :
    Ecdsa.gt a b = true ↔ montVal b < montVal a := by
  unfold Ecdsa.gt
  cases h : Mont.atLeast b a with
  | true =>
    have hle := (mont_atLeast_iff hb ha).mp h
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]; omega
  | false =>
    simp only [Bool.not_false, true_iff]
    by_cases hlt : montVal b < montVal a; exact hlt
    rw [(mont_atLeast_iff hb ha).mpr (Nat.le_of_not_lt hlt)] at h; cases h

/-- `Ecdsa.add256` always returns a valid 8-limb 32-bit `Mont.Num`. -/
theorem add256_valid (x y : Mont.Num) : MontValid (Ecdsa.add256 x y).1 := by
  unfold Ecdsa.add256; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hmask : ∀ w : UInt64, (w &&& (0xFFFFFFFF : UInt64)).toNat < B32 := fun w => by
    rw [UInt64.toNat_and]
    have hm : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hfold : ∀ (l : List Nat) (acc : Mont.Num) (car : UInt64),
      (∀ j (hj : j < acc.size), acc[j].toNat < B32) →
      let res := l.foldl (fun (s : Mont.Num × UInt64) (i : Nat) =>
        let t := x[i]! + y[i]! + s.2
        (s.1.push (t &&& 0xFFFFFFFF), t >>> 32)) (acc, car)
      res.1.size = acc.size + l.length ∧ ∀ j (hj : j < res.1.size), res.1[j].toNat < B32 := by
    intro l; induction l with
    | nil => intro acc car hacc; exact ⟨by simp, hacc⟩
    | cons k ks ih =>
      intro acc car hacc; dsimp only [List.foldl]
      let elem := (x[k]! + y[k]! + car) &&& 0xFFFFFFFF
      have hpush : ∀ j (hj : j < (acc.push elem).size), (acc.push elem)[j].toNat < B32 := by
        intro j hj; rw [Array.getElem_push]; split
        · rename_i hlt; exact hacc j hlt
        · exact hmask _
      have ⟨hsz, hall⟩ := ih (acc.push elem) ((x[k]! + y[k]! + car) >>> 32) hpush
      rw [Array.size_push] at hsz; exact ⟨by rw [hsz, List.length_cons]; omega, hall⟩
  have ⟨hsz, hall⟩ := hfold (List.range' [0:8].start [0:8].size [0:8].step)
    (Array.emptyWithCapacity 8) 0 (by intro j hj; simp at hj)
  exact ⟨by rw [hsz]; rfl, hall⟩

private theorem k1_p_valid : MontValid Ecdsa.K1.p := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

private theorem k1_n_valid : MontValid Ecdsa.K1.n := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

private theorem k1_halfN_valid : MontValid Ecdsa.K1.halfN := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

private theorem r1_p_valid : MontValid Ecdsa.R1.p := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

private theorem r1_n_valid : MontValid Ecdsa.R1.n := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

private theorem r1_halfN_valid : MontValid Ecdsa.R1.halfN := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

private theorem k1_pMinusN_eval :
    Ecdsa.K1.pMinusN = #[0x2FC9BAEE, 0x402DA172, 0x50B75FC4, 0x45512319, 0x00000001, 0, 0, 0] := by
  unfold Ecdsa.K1.pMinusN Mont.subRaw; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]; rfl

/-- Exact secp256k1 & secp256r1 low-S half-orders, `p - n`, and square-root exponents. -/
theorem ecdsa_constants_spec :
    2 * montVal Ecdsa.K1.halfN + 1 = montVal Ecdsa.K1.n ∧
    montVal Ecdsa.K1.halfN = montVal Ecdsa.K1.n / 2 ∧
    montVal Ecdsa.K1.pMinusN = montVal Ecdsa.K1.p - montVal Ecdsa.K1.n ∧
    4 * montVal Ecdsa.K1.sqrtExp = montVal Ecdsa.K1.p + 1 ∧
    2 * montVal Ecdsa.R1.halfN + 1 = montVal Ecdsa.R1.n ∧
    montVal Ecdsa.R1.halfN = montVal Ecdsa.R1.n / 2 ∧
    4 * montVal Ecdsa.R1.sqrtExp = montVal Ecdsa.R1.p + 1 := by
  rw [k1_pMinusN_eval]; decide

-- ============================================================================
-- Section 2: secp256k1 (`Ecdsa.K1`) SEC1 Parsing, Low-S Non-Malleability & Recovery
-- ============================================================================

/-- `Ecdsa.K1.parse` rejects any key whose length is neither 33 nor 65 bytes. -/
theorem k1_parse_rejects_bad_len {key : ByteArray} (h33 : key.size ≠ 33) (h65 : key.size ≠ 65) :
    Ecdsa.K1.parse key = none := by
  rw [Ecdsa.K1.parse]
  have c1 : (key.size == 33) = false := by
    cases h : key.size == 33 with | false => rfl | true => rw [beq_iff_eq] at h; contradiction
  have c2 : (key.size == 65) = false := by
    cases h : key.size == 65 with | false => rfl | true => rw [beq_iff_eq] at h; contradiction
  rw [ite_false_pure _ _ _ c1, ite_false_pure _ _ _ c2]

/-- `Ecdsa.K1.parse` rejects 33-byte keys without compressed SEC1 prefix `0x02` or `0x03`. -/
theorem k1_parse_33_rejects_bad_tag {key : ByteArray} (h33 : key.size = 33)
    (h2 : key[0]! ≠ 2) (h3 : key[0]! ≠ 3) :
    Ecdsa.K1.parse key = none := by
  rw [Ecdsa.K1.parse]
  have c1 : (key.size == 33) = true := by rw [h33]; rfl
  have c2 : (key[0]! != 2 && key[0]! != 3) = true := by
    rw [bne_iff_ne.mpr h2, bne_iff_ne.mpr h3]; rfl
  rw [ite_true_pure _ _ _ c1, ite_true_pure _ _ _ c2]

/-- `Ecdsa.K1.parse` rejects 65-byte keys without SEC1 prefix `0x04`, `0x06`, or `0x07`. -/
theorem k1_parse_65_rejects_bad_tag {key : ByteArray} (h65 : key.size = 65)
    (h4 : key[0]! ≠ 4) (h6 : key[0]! ≠ 6) (h7 : key[0]! ≠ 7) :
    Ecdsa.K1.parse key = none := by
  rw [Ecdsa.K1.parse]
  have c1 : (key.size == 33) = false := by rw [h65]; rfl
  have c2 : (key.size == 65) = true := by rw [h65]; rfl
  have c3 : (key[0]! != 4 && key[0]! != 6 && key[0]! != 7) = true := by
    rw [bne_iff_ne.mpr h4, bne_iff_ne.mpr h6, bne_iff_ne.mpr h7]; rfl
  rw [ite_false_pure _ _ _ c1, ite_true_pure _ _ _ c2, ite_true_pure _ _ _ c3]

private theorem push_append_getElem0 (cap : Nat) (tag : UInt8) (rest : ByteArray) :
    (((ByteArray.emptyWithCapacity cap).push tag) ++ rest)[0]! = tag := by
  have h1 : ((ByteArray.emptyWithCapacity cap).push tag).size = 1 := rfl
  have hlt : 0 < (((ByteArray.emptyWithCapacity cap).push tag) ++ rest).size := by
    rw [ByteArray.size_append, h1]; omega
  rw [getElem!_pos _ 0 hlt]
  have hget : (((ByteArray.emptyWithCapacity cap).push tag) ++ rest)[0] =
      ((ByteArray.emptyWithCapacity cap).push tag)[0]'(by rw [h1]; decide) :=
    ByteArray.getElem_append_left (by rw [h1]; decide)
  rw [hget]; rfl

/-- `Ecdsa.K1.compressed` always produces 33 bytes prefixed with `0x02` or `0x03`. -/
theorem k1_compressed_size_and_tag (q : Secp256k1.Point) :
    (Ecdsa.K1.compressed q).size = 33 ∧
    ((Ecdsa.K1.compressed q)[0]! = 2 ∨ (Ecdsa.K1.compressed q)[0]! = 3) := by
  rw [Ecdsa.K1.compressed]
  generalize Ecdsa.K1.affine q = p
  rcases p with ⟨x, y⟩; dsimp only
  have hpre_sz : ((ByteArray.emptyWithCapacity 33).push (if y[0]! &&& 1 == 1 then 3 else 2)).size = 1 := rfl
  refine ⟨by rw [ByteArray.size_append, hpre_sz, mont_toBytes_size], ?_⟩
  rw [push_append_getElem0]
  by_cases hodd : (y[0]! &&& 1 == 1) = true <;> simp [hodd]

/-- `Ecdsa.K1.verifyParsed` rejects any signature not 64 bytes long with `sigInputLengthWrong`. -/
theorem k1_verifyParsed_rejects_bad_len (q : Secp256k1.Point) (d sig : ByteArray) (h : sig.size ≠ 64) :
    Ecdsa.K1.verifyParsed q d sig = Ecdsa.sigInputLengthWrong := by
  rw [Ecdsa.K1.verifyParsed]
  exact id_ite_true _ _ _ (bne_iff_ne.mpr h)

/-- `Ecdsa.K1.verifyParsed` rejects out-of-range `r ≥ n` or `s ≥ n` with `sigInvalidInput`. -/
theorem k1_verifyParsed_rejects_ge_n (q : Secp256k1.Point) (d sig : ByteArray)
    (hlen : sig.size = 64)
    (hge : montVal Ecdsa.K1.n ≤ montVal (Ecdsa.be sig 0) ∨ montVal Ecdsa.K1.n ≤ montVal (Ecdsa.be sig 32)) :
    Ecdsa.K1.verifyParsed q d sig = Ecdsa.sigInvalidInput := by
  rw [Ecdsa.K1.verifyParsed]
  have c1 : (sig.size != 64) = false := by rw [hlen]; rfl
  rw [id_ite_false _ _ _ c1]
  have hrv : MontValid (Ecdsa.be sig 0) := mont_ofBytes_valid sig 0 true
  have hsv : MontValid (Ecdsa.be sig 32) := mont_ofBytes_valid sig 32 true
  have c2 : (Mont.atLeast (Ecdsa.be sig 0) Ecdsa.K1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.K1.n) = true := by
    rcases hge with hr | hs
    · rw [(mont_atLeast_iff hrv k1_n_valid).mpr hr]; rfl
    · rw [(mont_atLeast_iff hsv k1_n_valid).mpr hs, Bool.or_true]
  exact id_ite_true _ _ _ c2

/-- **ECDSA secp256k1 Low-S Non-Malleability & Zero Rejection**:
`Ecdsa.K1.verifyParsed` strictly rejects high-S signatures (`s > n / 2`) as well as `r = 0` or `s = 0`
with `verifyInvalidSignature`. -/
theorem k1_verifyParsed_rejects_high_s_or_zero (q : Secp256k1.Point) (d sig : ByteArray)
    (hlen : sig.size = 64)
    (hrn : montVal (Ecdsa.be sig 0) < montVal Ecdsa.K1.n)
    (hsn : montVal (Ecdsa.be sig 32) < montVal Ecdsa.K1.n)
    (hbad : montVal Ecdsa.K1.n / 2 < montVal (Ecdsa.be sig 32) ∨
            montVal (Ecdsa.be sig 0) = 0 ∨ montVal (Ecdsa.be sig 32) = 0) :
    Ecdsa.K1.verifyParsed q d sig = Ecdsa.verifyInvalidSignature := by
  rw [Ecdsa.K1.verifyParsed]
  have c1 : (sig.size != 64) = false := by rw [hlen]; rfl
  have hrv : MontValid (Ecdsa.be sig 0) := mont_ofBytes_valid sig 0 true
  have hsv : MontValid (Ecdsa.be sig 32) := mont_ofBytes_valid sig 32 true
  have c2 : (Mont.atLeast (Ecdsa.be sig 0) Ecdsa.K1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.K1.n) = false := by
    have b1 : Mont.atLeast (Ecdsa.be sig 0) Ecdsa.K1.n = false := by
      cases h : Mont.atLeast (Ecdsa.be sig 0) Ecdsa.K1.n with
      | false => rfl | true => have := (mont_atLeast_iff hrv k1_n_valid).mp h; omega
    have b2 : Mont.atLeast (Ecdsa.be sig 32) Ecdsa.K1.n = false := by
      cases h : Mont.atLeast (Ecdsa.be sig 32) Ecdsa.K1.n with
      | false => rfl | true => have := (mont_atLeast_iff hsv k1_n_valid).mp h; omega
    rw [b1, b2]; rfl
  have c3 : (Ecdsa.gt (Ecdsa.be sig 32) Ecdsa.K1.halfN || Mont.isZero (Ecdsa.be sig 0) ||
             Mont.isZero (Ecdsa.be sig 32)) = true := by
    rcases hbad with hhigh | hr0 | hs0
    · have hh : montVal Ecdsa.K1.halfN < montVal (Ecdsa.be sig 32) := by
        rw [ecdsa_constants_spec.2.1]; exact hhigh
      rw [(ecdsa_gt_iff hsv k1_halfN_valid).mpr hh]; rfl
    · rw [(mont_isZero_iff hrv).mpr hr0, Bool.or_true, Bool.true_or]
    · rw [(mont_isZero_iff hsv).mpr hs0, Bool.or_true]
  rw [id_ite_false _ _ _ c1, id_ite_false _ _ _ c2, id_ite_true _ _ _ c3]; rfl

/-- **ECDSA secp256k1 Soundness Preconditions**:
Whenever `Ecdsa.K1.verifyParsed` accepts (`= Ecdsa.ok`), the signature is 64 bytes, `1 ≤ r < n`,
and `1 ≤ s ≤ n / 2` (low-S canonical). -/
theorem k1_verifyParsed_ok_preconditions {q : Secp256k1.Point} {d sig : ByteArray}
    (h : Ecdsa.K1.verifyParsed q d sig = Ecdsa.ok) :
    sig.size = 64 ∧
    1 ≤ montVal (Ecdsa.be sig 0) ∧ montVal (Ecdsa.be sig 0) < montVal Ecdsa.K1.n ∧
    1 ≤ montVal (Ecdsa.be sig 32) ∧ montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.K1.n / 2 := by
  have hlen : sig.size = 64 := by
    by_cases he : sig.size = 64; exact he
    rw [k1_verifyParsed_rejects_bad_len q d sig he] at h; cases h
  have hrn : montVal (Ecdsa.be sig 0) < montVal Ecdsa.K1.n := by
    by_cases hlt : montVal (Ecdsa.be sig 0) < montVal Ecdsa.K1.n; exact hlt
    rw [k1_verifyParsed_rejects_ge_n q d sig hlen (Or.inl (Nat.le_of_not_lt hlt))] at h; cases h
  have hsn : montVal (Ecdsa.be sig 32) < montVal Ecdsa.K1.n := by
    by_cases hlt : montVal (Ecdsa.be sig 32) < montVal Ecdsa.K1.n; exact hlt
    rw [k1_verifyParsed_rejects_ge_n q d sig hlen (Or.inr (Nat.le_of_not_lt hlt))] at h; cases h
  have hlow : montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.K1.n / 2 := by
    by_cases hle : montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.K1.n / 2; exact hle
    rw [k1_verifyParsed_rejects_high_s_or_zero q d sig hlen hrn hsn (Or.inl (by omega))] at h; cases h
  have hr0 : montVal (Ecdsa.be sig 0) ≠ 0 := fun hc => by
    rw [k1_verifyParsed_rejects_high_s_or_zero q d sig hlen hrn hsn (Or.inr (Or.inl hc))] at h; cases h
  have hs0 : montVal (Ecdsa.be sig 32) ≠ 0 := fun hc => by
    rw [k1_verifyParsed_rejects_high_s_or_zero q d sig hlen hrn hsn (Or.inr (Or.inr hc))] at h; cases h
  exact ⟨hlen, by omega, hrn, by omega, hlow⟩

/-- `Ecdsa.K1.recover` rejects non-65-byte signatures, recovery IDs `> 3`, and `r, s ∉ [1, n-1]`. -/
theorem k1_recover_ok_preconditions {msg sig pk : ByteArray} {keccak : Bool}
    (h : Ecdsa.K1.recover msg sig keccak = (Ecdsa.ok, pk)) :
    sig.size = 65 ∧ sig[64]!.toNat ≤ 3 ∧
    1 ≤ montVal (Ecdsa.be sig 0) ∧ montVal (Ecdsa.be sig 0) < montVal Ecdsa.K1.n ∧
    1 ≤ montVal (Ecdsa.be sig 32) ∧ montVal (Ecdsa.be sig 32) < montVal Ecdsa.K1.n := by
  have hlen : sig.size = 65 := by
    by_cases he : sig.size = 65; exact he
    rw [Ecdsa.K1.recover, id_ite_true _ _ _ (bne_iff_ne.mpr he)] at h; cases h
  have c1 : (sig.size != 65) = false := by rw [hlen]; rfl
  have hrid : sig[64]!.toNat ≤ 3 := by
    by_cases hle : sig[64]!.toNat ≤ 3; exact hle
    rw [Ecdsa.K1.recover, id_ite_false _ _ _ c1, id_dite_true _ _ _ (by omega)] at h; cases h
  have hnot_gt : ¬ (sig[64]!.toNat > 3) := by omega
  have hrv : MontValid (Ecdsa.be sig 0) := mont_ofBytes_valid sig 0 true
  have hsv : MontValid (Ecdsa.be sig 32) := mont_ofBytes_valid sig 32 true
  have hf : ∀ {α : Type} (p : Prop) [Decidable p] (t e : Id α), ¬ p → (if p then t else e).run = e.run := by
    intro α p _ t e np; simp [np]
  have hnot_ge : (Mont.atLeast (Ecdsa.be sig 0) Ecdsa.K1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.K1.n) = true → False := by
    intro hge
    rw [Ecdsa.K1.recover, id_ite_false _ _ _ c1, hf _ _ _ hnot_gt, id_ite_true _ _ _ hge] at h; cases h
  have hrn : montVal (Ecdsa.be sig 0) < montVal Ecdsa.K1.n := by
    by_cases hlt : montVal (Ecdsa.be sig 0) < montVal Ecdsa.K1.n; exact hlt
    exact absurd (by rw [(mont_atLeast_iff hrv k1_n_valid).mpr (Nat.le_of_not_lt hlt)]; rfl) hnot_ge
  have hsn : montVal (Ecdsa.be sig 32) < montVal Ecdsa.K1.n := by
    by_cases hlt : montVal (Ecdsa.be sig 32) < montVal Ecdsa.K1.n; exact hlt
    exact absurd (by rw [(mont_atLeast_iff hsv k1_n_valid).mpr (Nat.le_of_not_lt hlt), Bool.or_true]) hnot_ge
  have c3 : (Mont.atLeast (Ecdsa.be sig 0) Ecdsa.K1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.K1.n) = false := by
    cases hge : Mont.atLeast (Ecdsa.be sig 0) Ecdsa.K1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.K1.n with
    | false => rfl | true => exact absurd hge hnot_ge
  have hnot_z : (Mont.isZero (Ecdsa.be sig 0) || Mont.isZero (Ecdsa.be sig 32)) = true → False := by
    intro hz
    rw [Ecdsa.K1.recover, id_ite_false _ _ _ c1, hf _ _ _ hnot_gt, id_ite_false _ _ _ c3, id_ite_true _ _ _ hz] at h; cases h
  have hr0 : montVal (Ecdsa.be sig 0) ≠ 0 := fun hc =>
    hnot_z (by rw [(mont_isZero_iff hrv).mpr hc]; rfl)
  have hs0 : montVal (Ecdsa.be sig 32) ≠ 0 := fun hc =>
    hnot_z (by rw [(mont_isZero_iff hsv).mpr hc, Bool.or_true])
  exact ⟨hlen, hrid, by omega, hrn, by omega, hsn⟩

-- ============================================================================
-- Section 3: secp256r1 (`Ecdsa.R1`) SEC1 Parsing, Low-S Non-Malleability & Recovery
-- ============================================================================

/-- `Ecdsa.R1.parse` rejects any key whose length is neither 33 nor 65 bytes. -/
theorem r1_parse_rejects_bad_len {key : ByteArray} (h33 : key.size ≠ 33) (h65 : key.size ≠ 65) :
    Ecdsa.R1.parse key = none := by
  rw [Ecdsa.R1.parse]
  have c1 : (key.size == 33) = false := by
    cases h : key.size == 33 with | false => rfl | true => rw [beq_iff_eq] at h; contradiction
  have c2 : (key.size == 65) = false := by
    cases h : key.size == 65 with | false => rfl | true => rw [beq_iff_eq] at h; contradiction
  rw [ite_false_pure _ _ _ c1, ite_false_pure _ _ _ c2]

/-- `Ecdsa.R1.parse` rejects 33-byte keys without compressed/compact SEC1 prefix `0x02`, `0x03`, or `0x05`. -/
theorem r1_parse_33_rejects_bad_tag {key : ByteArray} (h33 : key.size = 33)
    (h2 : key[0]! ≠ 2) (h3 : key[0]! ≠ 3) (h5 : key[0]! ≠ 5) :
    Ecdsa.R1.parse key = none := by
  rw [Ecdsa.R1.parse]
  have c1 : (key.size == 33) = true := by rw [h33]; rfl
  have c2 : (key[0]! != 2 && key[0]! != 3 && key[0]! != 5) = true := by
    rw [bne_iff_ne.mpr h2, bne_iff_ne.mpr h3, bne_iff_ne.mpr h5]; rfl
  rw [ite_true_pure _ _ _ c1, ite_true_pure _ _ _ c2]

/-- `Ecdsa.R1.parse` rejects 65-byte keys without uncompressed SEC1 prefix `0x04`. -/
theorem r1_parse_65_rejects_bad_tag {key : ByteArray} (h65 : key.size = 65) (h4 : key[0]! ≠ 4) :
    Ecdsa.R1.parse key = none := by
  rw [Ecdsa.R1.parse]
  have c1 : (key.size == 33) = false := by rw [h65]; rfl
  have c2 : (key.size == 65) = true := by rw [h65]; rfl
  have c3 : (key[0]! != 4) = true := bne_iff_ne.mpr h4
  rw [ite_false_pure _ _ _ c1, ite_true_pure _ _ _ c2, ite_true_pure _ _ _ c3]

/-- `Ecdsa.R1.compressed` always produces 33 bytes prefixed with `0x02` or `0x03`. -/
theorem r1_compressed_size_and_tag (q : P256.Point) :
    (Ecdsa.R1.compressed q).size = 33 ∧
    ((Ecdsa.R1.compressed q)[0]! = 2 ∨ (Ecdsa.R1.compressed q)[0]! = 3) := by
  rw [Ecdsa.R1.compressed]
  generalize Ecdsa.R1.affine q = p
  rcases p with ⟨x, y⟩; dsimp only
  have hpre_sz : ((ByteArray.emptyWithCapacity 33).push (if y[0]! &&& 1 == 1 then 3 else 2)).size = 1 := rfl
  refine ⟨by rw [ByteArray.size_append, hpre_sz, mont_toBytes_size], ?_⟩
  rw [push_append_getElem0]
  by_cases hodd : (y[0]! &&& 1 == 1) = true <;> simp [hodd]

/-- `Ecdsa.R1.verifyParsed` rejects non-64-byte signatures with `sigInputLengthWrong`. -/
theorem r1_verifyParsed_rejects_bad_len (q : P256.Point) (d sig : ByteArray) (h : sig.size ≠ 64) :
    Ecdsa.R1.verifyParsed q d sig = Ecdsa.sigInputLengthWrong := by
  rw [Ecdsa.R1.verifyParsed]
  exact id_ite_true _ _ _ (bne_iff_ne.mpr h)

/-- `Ecdsa.R1.verifyParsed` rejects `r = 0`, `s = 0`, `r ≥ n`, or `s ≥ n` with `sigInvalidInput`. -/
theorem r1_verifyParsed_rejects_invalid_rs (q : P256.Point) (d sig : ByteArray)
    (hlen : sig.size = 64)
    (hbad : montVal (Ecdsa.be sig 0) = 0 ∨ montVal (Ecdsa.be sig 32) = 0 ∨
            montVal Ecdsa.R1.n ≤ montVal (Ecdsa.be sig 0) ∨ montVal Ecdsa.R1.n ≤ montVal (Ecdsa.be sig 32)) :
    Ecdsa.R1.verifyParsed q d sig = Ecdsa.sigInvalidInput := by
  rw [Ecdsa.R1.verifyParsed]
  have c1 : (sig.size != 64) = false := by rw [hlen]; rfl
  rw [id_ite_false _ _ _ c1]
  have hrv : MontValid (Ecdsa.be sig 0) := mont_ofBytes_valid sig 0 true
  have hsv : MontValid (Ecdsa.be sig 32) := mont_ofBytes_valid sig 32 true
  have c2 : (Mont.isZero (Ecdsa.be sig 0) || Mont.isZero (Ecdsa.be sig 32) ||
             Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.R1.n) = true := by
    rcases hbad with hr0 | hs0 | hrn | hsn
    · rw [(mont_isZero_iff hrv).mpr hr0]; rfl
    · rw [(mont_isZero_iff hsv).mpr hs0, Bool.or_true, Bool.true_or, Bool.true_or]
    · rw [(mont_atLeast_iff hrv r1_n_valid).mpr hrn, Bool.or_true, Bool.true_or]
    · rw [(mont_atLeast_iff hsv r1_n_valid).mpr hsn, Bool.or_true]
  exact id_ite_true _ _ _ c2

/-- **ECDSA secp256r1 Low-S Non-Malleability**:
`Ecdsa.R1.verifyParsed` strictly rejects high-S signatures (`n / 2 < s < n`) with `verifyGeneralError`
BEFORE evaluating the elliptic-curve equation. -/
theorem r1_verifyParsed_rejects_high_s (q : P256.Point) (d sig : ByteArray)
    (hlen : sig.size = 64)
    (hr1 : 1 ≤ montVal (Ecdsa.be sig 0)) (hrn : montVal (Ecdsa.be sig 0) < montVal Ecdsa.R1.n)
    (hs1 : 1 ≤ montVal (Ecdsa.be sig 32)) (hsn : montVal (Ecdsa.be sig 32) < montVal Ecdsa.R1.n)
    (hhigh : montVal Ecdsa.R1.n / 2 < montVal (Ecdsa.be sig 32)) :
    Ecdsa.R1.verifyParsed q d sig = Ecdsa.verifyGeneralError := by
  rw [Ecdsa.R1.verifyParsed]
  have c1 : (sig.size != 64) = false := by rw [hlen]; rfl
  have hrv : MontValid (Ecdsa.be sig 0) := mont_ofBytes_valid sig 0 true
  have hsv : MontValid (Ecdsa.be sig 32) := mont_ofBytes_valid sig 32 true
  have c2 : (Mont.isZero (Ecdsa.be sig 0) || Mont.isZero (Ecdsa.be sig 32) ||
             Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.R1.n) = false := by
    have z1 : Mont.isZero (Ecdsa.be sig 0) = false := by
      cases h : Mont.isZero (Ecdsa.be sig 0) with | false => rfl | true => have := (mont_isZero_iff hrv).mp h; omega
    have z2 : Mont.isZero (Ecdsa.be sig 32) = false := by
      cases h : Mont.isZero (Ecdsa.be sig 32) with | false => rfl | true => have := (mont_isZero_iff hsv).mp h; omega
    have g1 : Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n = false := by
      cases h : Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n with | false => rfl | true => have := (mont_atLeast_iff hrv r1_n_valid).mp h; omega
    have g2 : Mont.atLeast (Ecdsa.be sig 32) Ecdsa.R1.n = false := by
      cases h : Mont.atLeast (Ecdsa.be sig 32) Ecdsa.R1.n with | false => rfl | true => have := (mont_atLeast_iff hsv r1_n_valid).mp h; omega
    rw [z1, z2, g1, g2]; rfl
  have c3 : Ecdsa.gt (Ecdsa.be sig 32) Ecdsa.R1.halfN = true := by
    apply (ecdsa_gt_iff hsv r1_halfN_valid).mpr
    rw [ecdsa_constants_spec.2.2.2.2.2.1]; exact hhigh
  rw [id_ite_false _ _ _ c1, id_ite_false _ _ _ c2, id_ite_true _ _ _ c3]; rfl

/-- **ECDSA secp256r1 Soundness Preconditions**:
Whenever `Ecdsa.R1.verifyParsed` accepts (`= Ecdsa.ok`), `sig.size = 64`, `1 ≤ r < n`, and
`1 ≤ s ≤ n / 2` (low-S canonical). -/
theorem r1_verifyParsed_ok_preconditions {q : P256.Point} {d sig : ByteArray}
    (h : Ecdsa.R1.verifyParsed q d sig = Ecdsa.ok) :
    sig.size = 64 ∧
    1 ≤ montVal (Ecdsa.be sig 0) ∧ montVal (Ecdsa.be sig 0) < montVal Ecdsa.R1.n ∧
    1 ≤ montVal (Ecdsa.be sig 32) ∧ montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.R1.n / 2 := by
  have hlen : sig.size = 64 := by
    by_cases he : sig.size = 64; exact he
    rw [r1_verifyParsed_rejects_bad_len q d sig he] at h; cases h
  have hr0 : montVal (Ecdsa.be sig 0) ≠ 0 := fun hc => by
    rw [r1_verifyParsed_rejects_invalid_rs q d sig hlen (Or.inl hc)] at h; cases h
  have hs0 : montVal (Ecdsa.be sig 32) ≠ 0 := fun hc => by
    rw [r1_verifyParsed_rejects_invalid_rs q d sig hlen (Or.inr (Or.inl hc))] at h; cases h
  have hrn : montVal (Ecdsa.be sig 0) < montVal Ecdsa.R1.n := by
    by_cases hlt : montVal (Ecdsa.be sig 0) < montVal Ecdsa.R1.n; exact hlt
    rw [r1_verifyParsed_rejects_invalid_rs q d sig hlen (Or.inr (Or.inr (Or.inl (Nat.le_of_not_lt hlt))))] at h; cases h
  have hsn : montVal (Ecdsa.be sig 32) < montVal Ecdsa.R1.n := by
    by_cases hlt : montVal (Ecdsa.be sig 32) < montVal Ecdsa.R1.n; exact hlt
    rw [r1_verifyParsed_rejects_invalid_rs q d sig hlen (Or.inr (Or.inr (Or.inr (Nat.le_of_not_lt hlt))))] at h; cases h
  have hlow : montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.R1.n / 2 := by
    by_cases hle : montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.R1.n / 2; exact hle
    rw [r1_verifyParsed_rejects_high_s q d sig hlen (by omega) hrn (by omega) hsn (by omega)] at h; cases h
  exact ⟨hlen, by omega, hrn, by omega, hlow⟩

/-- `Ecdsa.R1.recover` enforces `sig.size = 65`, recovery ID `0..3`, and `1 ≤ r, s < n`. -/
theorem r1_recover_ok_preconditions {msg sig pk : ByteArray} {keccak : Bool}
    (h : Ecdsa.R1.recover msg sig keccak = (Ecdsa.ok, pk)) :
    sig.size = 65 ∧ sig[64]!.toNat ≤ 3 ∧
    1 ≤ montVal (Ecdsa.be sig 0) ∧ montVal (Ecdsa.be sig 0) < montVal Ecdsa.R1.n ∧
    1 ≤ montVal (Ecdsa.be sig 32) ∧ montVal (Ecdsa.be sig 32) < montVal Ecdsa.R1.n := by
  have hlen : sig.size = 65 := by
    by_cases he : sig.size = 65; exact he
    rw [Ecdsa.R1.recover, id_ite_true _ _ _ (bne_iff_ne.mpr he)] at h; cases h
  have c1 : (sig.size != 65) = false := by rw [hlen]; rfl
  have hrid : sig[64]!.toNat ≤ 3 := by
    by_cases hle : sig[64]!.toNat ≤ 3; exact hle
    rw [Ecdsa.R1.recover, id_ite_false _ _ _ c1, id_dite_true _ _ _ (by omega)] at h; cases h
  have hnot_gt : ¬ (sig[64]!.toNat > 3) := by omega
  have hrv : MontValid (Ecdsa.be sig 0) := mont_ofBytes_valid sig 0 true
  have hsv : MontValid (Ecdsa.be sig 32) := mont_ofBytes_valid sig 32 true
  have hf : ∀ {α : Type} (p : Prop) [Decidable p] (t e : Id α), ¬ p → (if p then t else e).run = e.run := by
    intro α p _ t e np; simp [np]
  have hnot_bad : (Mont.isZero (Ecdsa.be sig 0) || Mont.isZero (Ecdsa.be sig 32) ||
      Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.R1.n) = true → False := by
    intro hbad
    rw [Ecdsa.R1.recover, id_ite_false _ _ _ c1, hf _ _ _ hnot_gt, id_ite_true _ _ _ hbad] at h; cases h
  have hr0 : montVal (Ecdsa.be sig 0) ≠ 0 := fun hc =>
    hnot_bad (by rw [(mont_isZero_iff hrv).mpr hc]; rfl)
  have hs0 : montVal (Ecdsa.be sig 32) ≠ 0 := fun hc =>
    hnot_bad (by rw [(mont_isZero_iff hsv).mpr hc, Bool.or_true, Bool.true_or, Bool.true_or])
  have hrn : montVal (Ecdsa.be sig 0) < montVal Ecdsa.R1.n := by
    by_cases hlt : montVal (Ecdsa.be sig 0) < montVal Ecdsa.R1.n; exact hlt
    exact absurd (by rw [(mont_atLeast_iff hrv r1_n_valid).mpr (Nat.le_of_not_lt hlt), Bool.or_true, Bool.true_or]) hnot_bad
  have hsn : montVal (Ecdsa.be sig 32) < montVal Ecdsa.R1.n := by
    by_cases hlt : montVal (Ecdsa.be sig 32) < montVal Ecdsa.R1.n; exact hlt
    exact absurd (by rw [(mont_atLeast_iff hsv r1_n_valid).mpr (Nat.le_of_not_lt hlt), Bool.or_true]) hnot_bad
  exact ⟨hlen, hrid, by omega, hrn, by omega, hsn⟩

/-- `Ecdsa.verifyMsg` dispatches cleanly to `K1.verifyDigest` (for `k1 = true`) and
`R1.verifyDigest` (for `k1 = false`), enforcing low-S non-malleability on both curves. -/
theorem verifyMsg_ok_low_s {k1 keccak : Bool} {key msg sig : ByteArray}
    (h : Ecdsa.verifyMsg k1 key msg sig keccak = Ecdsa.ok) :
    sig.size = 64 ∧
    (if k1 = true then montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.K1.n / 2
     else montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.R1.n / 2) := by
  unfold Ecdsa.verifyMsg at h
  cases k1 with
  | true =>
    simp only [↓reduceIte] at h ⊢
    unfold Ecdsa.K1.verifyDigest at h
    cases hp : Ecdsa.K1.parse key with
    | none => rw [hp] at h; cases h
    | some q =>
      rw [hp] at h
      have ⟨hlen, _, _, _, hlow⟩ := k1_verifyParsed_ok_preconditions h
      exact ⟨hlen, hlow⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    unfold Ecdsa.R1.verifyDigest at h
    cases hp : Ecdsa.R1.parse key with
    | none => rw [hp] at h; cases h
    | some q =>
      rw [hp] at h
      have ⟨hlen, _, _, _, hlow⟩ := r1_verifyParsed_ok_preconditions h
      exact ⟨hlen, hlow⟩

end Proofs.CryptoCurve.Ecdsa
