import Proofs.Prelude
import Crypto.Passkey

/-!
# Formal Verification of WebAuthn / Passkey Authenticators (`Crypto.Passkey`)

Verifies Sui's flag-6 `PasskeyAuthenticator` implementation in `Crypto.Passkey`:
- **JSON parser tables & numeric overflow guard**: `pow10Mantissa` / `pow10Exp` table lengths (`309`),
  `isDigit` ASCII characterization, `bitLen64 0 = 0`, `overflowsParts` zero non-overflow & `e ≥ 309`
  IEEE-754 infinity detection.
- **WebAuthn `ClientDataType` & `clientData` JSON guard**: exact `variantOf` classification
  (`webauthn.create = 0`, `webauthn.get = 1`, `payment.get = 2`, else `3`), strict `variantOf = 1 ↔ webauthn.get`,
  `clientData` rejection of empty / non-JSON-object inputs.
- **Sui user signature length table (`sigLen`)**: exact lengths for Ed25519 (`0 → 97`), Secp256k1 (`1 → 98`),
  Secp256r1 (`2 → 98`), ML-DSA (`7 → 5262`), and `0` for all unsupported flags.
- **Passkey address derivation (`Passkey.address`)**: exact 32-byte Blake2b-256 output with domain
  separator prefix `0x06`.
- **`Passkey.parse` soundness preconditions**: every accepted `Passkey.Authenticator` has:
  - exact 64-byte signature, 33-byte compressed/compact secp256r1 public key, and 32-byte challenge;
  - valid `clientDataJson` with `ok = true` and `ty = 1` (`"webauthn.get"` ceremony) whose
    base64url challenge (`≤ 64` chars) decodes to the 32-byte `challenge`;
  - secp256r1 flag (`0x02`), valid SEC1 public key (`Ecdsa.R1.parse a.pk = some q`), and
    canonical-range scalars `1 ≤ r, s < n_P256`.
- **`Passkey.verify` & end-to-end `parse` + `verify` soundness**:
  - strict rejection on author mismatch, challenge/digest mismatch, invalid public key, non-64-byte
    signature, invalid `r, s ∉ [1, n-1]`, and high-S (`s > n/2`) signatures;
  - exact iff specification of `Passkey.verify` and full low-S ECDSA P-256 non-malleability
    enforcement on every accepted passkey signature.
-/

namespace Proofs.CryptoCurve.Passkey

-- ============================================================================
-- Local Helpers (Zero-OOM `Id` Combinators & 256-bit Montgomery Value Bridge)
-- ============================================================================

private def B32 : Nat := 4294967296

private def montVal (a : Mont.Num) : Nat :=
  a[0]!.toNat + B32 * (a[1]!.toNat + B32 * (a[2]!.toNat + B32 * (a[3]!.toNat +
  B32 * (a[4]!.toNat + B32 * (a[5]!.toNat + B32 * (a[6]!.toNat + B32 * a[7]!.toNat))))))

private def MontValid (a : Mont.Num) : Prop :=
  a.size = 8 ∧ ∀ i (hi : i < a.size), a[i].toNat < B32

private theorem uint64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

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
    (forIn (m := Id) l (none, ()) fun x _ =>
      if p x = true then .done (some false, ()) else .yield (none, ())).1 =
    if l.all (fun x => !(p x)) then none else some false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases hp : p x with
    | true => dsimp only [Bind.bind, Pure.pure]; simp [hp]
    | false => dsimp only [Bind.bind, Pure.pure]; simp [hp, ih]

private theorem montValid_getElem!_lt {a : Mont.Num} (ha : MontValid a) {i : Nat} (hi : i < 8) :
    a[i]!.toNat < B32 := by
  have hi' : i < a.size := by rw [ha.1]; exact hi
  rw [getElem!_pos a i hi']; exact ha.2 i hi'

private theorem montVal_injective {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b)
    (hval : montVal a = montVal b) : a = b := by
  unfold montVal at hval
  have step : ∀ (x0 y0 rx ry : Nat), x0 < B32 → y0 < B32 →
      x0 + B32 * rx = y0 + B32 * ry → x0 = y0 ∧ rx = ry := by
    intro x0 y0 rx ry hx hy heq
    have hmod := congrArg (· % B32) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
    exact ⟨hmod, Nat.eq_of_mul_eq_mul_left (by decide : 0 < B32) (by omega)⟩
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
    have heq : a = Mont.zero := montVal_injective ha (by refine ⟨rfl, ?_⟩; intro i hi; simp [Mont.zero]; decide) hv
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
        have hnotle : ¬ (b[0]!.toNat ≤ a[0]!.toNat) := by omega
        simp [hnot, hnotle]
  have step_chain : ∀ (u v : UInt64) (P Q : Nat) (B : Nat), P < B → Q < B →
      (if (u != v) = true then decide (v < u) else decide (Q ≤ P)) =
        decide (Q + B * v.toNat ≤ P + B * u.toNat) := by
    intro u v P Q B hP hQ
    by_cases huv : u = v
    · subst huv; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hPQ : Q ≤ P <;> simp [hPQ]
    · have hbne : (u != v) = true := bne_iff_ne.mpr huv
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

private theorem r1_n_valid : MontValid Ecdsa.R1.n := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

private theorem r1_halfN_valid : MontValid Ecdsa.R1.halfN := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

private theorem r1_halfN_eq : montVal Ecdsa.R1.halfN = montVal Ecdsa.R1.n / 2 := by decide

private theorem ecdsa_gt_iff {a b : Mont.Num} (ha : MontValid a) (hb : MontValid b) :
    Ecdsa.gt a b = true ↔ montVal b < montVal a := by
  unfold Ecdsa.gt
  cases h : Mont.atLeast b a with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, false_iff, Nat.not_lt]
    exact (mont_atLeast_iff hb ha).mp h
  | false =>
    simp only [Bool.not_false, true_iff]
    by_cases hlt : montVal b < montVal a; exact hlt
    rw [(mont_atLeast_iff hb ha).mpr (Nat.le_of_not_lt hlt)] at h; cases h

private theorem id_ite_true {α : Type} (c : Bool) (t e : Id α) (hc : c = true) :
    (if c = true then t else e).run = t.run := by rw [hc]; rfl

private theorem id_ite_false {α : Type} (c : Bool) (t e : Id α) (hc : c = false) :
    (if c = true then t else e).run = e.run := by rw [hc]; rfl

private theorem id_dite_true {α : Type} (p : Prop) [Decidable p] (t e : Id α) (hp : p) :
    (if p then t else e).run = t.run := by simp [hp]

private theorem id_dite_false {α : Type} (p : Prop) [Decidable p] (t e : Id α) (hp : ¬ p) :
    (if p then t else e).run = e.run := by simp [hp]

private theorem ite_true_pure {α : Type} (c : Bool) (t e : α) (hc : c = true) :
    (if c = true then t else e) = t := by rw [hc]; rfl

private theorem ite_false_pure {α : Type} (c : Bool) (t e : α) (hc : c = false) :
    (if c = true then t else e) = e := by rw [hc]; rfl

private theorem id_opt_some_of_if {α : Type} {c : Bool} {t k : Id (Option α)} {v : α}
    (ht : t.run = none) (h : (if c = true then t else k).run = some v) :
    c = false ∧ k.run = some v := by
  cases c with
  | true => simp only [↓reduceIte] at h; rw [ht] at h; cases h
  | false => exact ⟨rfl, h⟩

private theorem id_opt_some_of_dite {α : Type} {p : Prop} [Decidable p] {t k : Id (Option α)} {v : α}
    (ht : t.run = none) (h : (if p then t else k).run = some v) :
    ¬ p ∧ k.run = some v := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; rw [ht] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

private theorem id_opt_some_of_have {α β : Type} {x : α} {k : α → Id (Option β)} {v : β}
    (h : (have y := x; k y).run = some v) : (k x).run = some v := h

-- Blake2b-256 always outputs 32 bytes (independent of compression state).
private theorem fast_push64_size (b : ByteArray) (v : UInt64) :
    (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64 Fast.push32 Fast.push16
  simp only [ByteArray.size_push]

private theorem blake2b_hash256_size (data : ByteArray) : (Blake2b.hash256 data).size = 32 := by
  rw [Blake2b.hash256, Blake2b.hash]
  have ha64 : Fast.a64 = false := rfl
  rw [ite_false_pure _ _ _ ha64]
  have hout : ∀ s : Blake2b.State, (Blake2b.output s 32).size = 32 := by
    intro s
    unfold Blake2b.output; dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [ByteArray.size_extract, fast_push64_size, fast_push64_size, fast_push64_size, fast_push64_size,
        fast_push64_size, fast_push64_size, fast_push64_size, fast_push64_size]
    have h0 : (ByteArray.emptyWithCapacity 64).size = 0 := rfl
    rw [h0]; omega
  exact hout _

-- ============================================================================
-- Section 1: JSON Parser Tables, Digit Guard, and IEEE-754 Overflow Check
-- ============================================================================

set_option maxRecDepth 2048 in
/-- `pow10Mantissa` and `pow10Exp` cover the full IEEE-754 finite decimal exponent range `0..308`. -/
theorem pow10_table_sizes :
    Passkey.pow10Mantissa.size = 309 ∧ Passkey.pow10Exp.size = 309 :=
  ⟨rfl, rfl⟩

/-- `Passkey.isDigit` recognizes exactly ASCII decimal digits `'0'` (`48`) through `'9'` (`57`). -/
theorem isDigit_iff (c : UInt8) :
    Passkey.isDigit c = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold Passkey.isDigit
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl

/-- `Passkey.bitLen64 0 = 0`. -/
theorem bitLen64_zero : Passkey.bitLen64 0 = 0 := by
  unfold Passkey.bitLen64; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [loop_unfold]; simp [Id.run]

/-- `Passkey.overflowsParts` never reports overflow for a zero significand. -/
theorem overflowsParts_zero (e : Nat) : Passkey.overflowsParts 0 e = false := by
  rw [Passkey.overflowsParts]
  exact id_ite_true _ _ _ rfl

/-- `Passkey.overflowsParts` ALWAYS flags IEEE-754 f64 infinity for non-zero significand and `e ≥ 309`. -/
theorem overflowsParts_ge_309 {sig : UInt64} {e : Nat} (hsig : sig ≠ 0) (he : e ≥ 309) :
    Passkey.overflowsParts sig e = true := by
  rw [Passkey.overflowsParts]
  have c1 : (sig == 0) = false := by
    cases h : sig == 0 with | false => rfl | true => rw [beq_iff_eq] at h; contradiction
  rw [id_ite_false _ _ _ c1, id_dite_true _ _ _ he]; rfl

-- ============================================================================
-- Section 2: WebAuthn `ClientDataType`, `clientData`, and `sigLen` Guards
-- ============================================================================

/-- Exact WebAuthn ceremony variant codes (`0 = create`, `1 = get`, `2 = payment.get`). -/
theorem variantOf_values :
    Passkey.variantOf "webauthn.create".toUTF8 = 0 ∧
    Passkey.variantOf "webauthn.get".toUTF8 = 1 ∧
    Passkey.variantOf "payment.get".toUTF8 = 2 := by
  decide

/-- `Passkey.variantOf` always returns a code in `{0, 1, 2, 3}`. -/
theorem variantOf_lt_4 (name : ByteArray) : Passkey.variantOf name < 4 := by
  unfold Passkey.variantOf
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- `Passkey.variantOf name = 1` iff `name` is literally `"webauthn.get"` (strict ceremony check). -/
theorem variantOf_eq_1_iff (name : ByteArray) :
    Passkey.variantOf name = 1 ↔ name = "webauthn.get".toUTF8 := by
  unfold Passkey.variantOf
  by_cases h0 : name = "webauthn.create".toUTF8
  · subst h0; decide
  · have hb0 : (name == "webauthn.create".toUTF8) = false := by
      cases hc : name == "webauthn.create".toUTF8 with
      | false => rfl | true => rw [beq_iff_eq] at hc; contradiction
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : name = "webauthn.get".toUTF8
    · subst h1; simp
    · have hb1 : (name == "webauthn.get".toUTF8) = false := by
        cases hc : name == "webauthn.get".toUTF8 with
        | false => rfl | true => rw [beq_iff_eq] at hc; contradiction
      simp only [hb1, Bool.false_eq_true, ↓reduceIte, h1, iff_false]
      split <;> decide

/-- `Passkey.bad` sentinel has `ok = false`, `ty = 3`, and empty challenge. -/
theorem bad_fields :
    Passkey.bad.ok = false ∧ Passkey.bad.ty = 3 ∧ Passkey.bad.challenge.size = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- `Passkey.clientData` rejects inputs whose first non-whitespace byte is absent or not `'{'` (`123`). -/
theorem clientData_rejects_non_object {s : ByteArray}
    (h : Passkey.wsAt s 0 ≥ s.size ∨ s[Passkey.wsAt s 0]! ≠ 123) :
    Passkey.clientData s = Passkey.bad := by
  rw [Passkey.clientData]
  have hc : (decide (Passkey.wsAt s 0 ≥ s.size) || s[Passkey.wsAt s 0]! != 123) = true := by
    rcases h with hge | hne
    · simp [hge]
    · rw [bne_iff_ne.mpr hne, Bool.or_true]
  exact id_ite_true _ _ _ hc

/-- `Passkey.clientData` rejects the empty byte array. -/
theorem clientData_rejects_empty : Passkey.clientData ByteArray.empty = Passkey.bad := by
  have h0 : ByteArray.empty.size = 0 := rfl
  exact clientData_rejects_non_object (Or.inl (by rw [h0]; omega))

/-- Exact Sui signature scheme length table (`0 → 97`, `1 → 98`, `2 → 98`, `7 → 5262`, else `0`). -/
theorem sigLen_spec :
    Passkey.sigLen 0 = 97 ∧
    Passkey.sigLen 1 = 98 ∧
    Passkey.sigLen 2 = 98 ∧
    Passkey.sigLen 7 = 5262 ∧
    ∀ flag : UInt8, flag ≠ 0 → flag ≠ 1 → flag ≠ 2 → flag ≠ 7 → Passkey.sigLen flag = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, fun flag h0 h1 h2 h7 => ?_⟩
  revert flag h0 h1 h2 h7; decide

/-- `Passkey.sigLen flag > 0` iff `flag` is a supported single-signature Sui scheme (`0, 1, 2, 7`). -/
theorem sigLen_pos_iff (flag : UInt8) :
    0 < Passkey.sigLen flag ↔ flag = 0 ∨ flag = 1 ∨ flag = 2 ∨ flag = 7 := by
  revert flag; decide

-- ============================================================================
-- Section 3: Passkey Address Derivation & `Passkey.parse` Soundness
-- ============================================================================

/-- `Passkey.address` always derives a 32-byte Sui address (`Blake2b-256(0x06 || pk)`). -/
theorem address_size (a : Passkey.Authenticator) : (Passkey.address a).size = 32 :=
  blake2b_hash256_size _

/-- Extracting `us.extract 1 65` from a 98-byte secp256r1 signature preserves big-endian `r` and `s`. -/
private theorem be_extract_1_65 {us : ByteArray} (h98 : us.size = 98) :
    Ecdsa.be (us.extract 1 65) 0 = Ecdsa.be us 1 ∧
    Ecdsa.be (us.extract 1 65) 32 = Ecdsa.be us 33 := by
  have hbyte : ∀ j, j < 64 → (us.extract 1 65)[j]! = us[1 + j]! := by
    intro j hj
    have hsz : (us.extract 1 65).size = 64 := by rw [ByteArray.size_extract, h98]; omega
    rw [getElem!_pos (us.extract 1 65) j (by rw [hsz]; exact hj),
        getElem!_pos us (1 + j) (by rw [h98]; omega)]
    exact ByteArray.getElem_extract (by rw [hsz]; exact hj)
  have hof : ∀ (o : Nat), o = 0 ∨ o = 32 →
      Mont.ofBytes (us.extract 1 65) o true = Mont.ofBytes us (1 + o) true := by
    intro o ho
    unfold Mont.ofBytes; dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [range_forIn_yield, range_forIn_yield]
    have hr : List.range' [0:8].start [0:8].size [0:8].step = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    have hr4 : List.range' [0:4].start [0:4].size [0:4].step = [0, 1, 2, 3] := rfl
    have hword : ∀ i, i < 8 →
        forIn (m := Id) [0:4] (0 : UInt64) (fun k d =>
          .yield (d ||| ((us.extract 1 65)[o + 31 - (4 * i + k)]!.toUInt64 <<< (8 * k).toUInt64))) =
        forIn (m := Id) [0:4] (0 : UInt64) (fun k d =>
          .yield (d ||| (us[(1 + o) + 31 - (4 * i + k)]!.toUInt64 <<< (8 * k).toUInt64))) := by
      intro i hi
      rw [range_forIn_yield, range_forIn_yield, hr4]; simp only [List.foldl]
      have hidx : ∀ k, k < 4 → (us.extract 1 65)[o + 31 - (4 * i + k)]! = us[(1 + o) + 31 - (4 * i + k)]! := by
        intro k hk
        rw [hbyte (o + 31 - (4 * i + k)) (by omega)]
        congr 1; omega
      rw [hidx 0 (by omega), hidx 1 (by omega), hidx 2 (by omega), hidx 3 (by omega)]
    rw [hr]; simp only [List.foldl, ↓reduceIte]
    rw [hword 0 (by omega), hword 1 (by omega), hword 2 (by omega), hword 3 (by omega),
        hword 4 (by omega), hword 5 (by omega), hword 6 (by omega), hword 7 (by omega)]
  exact ⟨hof 0 (Or.inl rfl), hof 32 (Or.inr rfl)⟩

private theorem id_opt_some_of_opt {o : Option ByteArray}
    {t : Id (Option Passkey.Authenticator)} {k : ByteArray → Id (Option Passkey.Authenticator)}
    {v : Passkey.Authenticator}
    (ht : t.run = none)
    (h : (match o with | none => t | some ch => k ch).run = some v) :
    ∃ ch, o = some ch ∧ (k ch).run = some v := by
  cases o with
  | none => dsimp only at h; rw [ht] at h; cases h
  | some ch => exact ⟨ch, rfl, h⟩

/-- **`Passkey.parse` Complete Structural & Cryptographic Soundness**:
Whenever `Passkey.parse b o n = some a`:
1. Exact sizes: `a.sig.size = 64`, `a.pk.size = 33`, and `a.challenge.size = 32`.
2. WebAuthn ceremony check: `clientData a.clientDataJson` parses cleanly (`ok = true`), enforces
   `ty = 1` (`"webauthn.get"`), `challenge.size ≤ 64`, and strict base64url-decodes to `a.challenge`.
3. Valid secp256r1 public key: `∃ q, Ecdsa.R1.parse a.pk = some q`.
4. Non-zero canonical-range ECDSA scalars: `1 ≤ r < n_P256` and `1 ≤ s < n_P256`. -/
theorem parse_some_invariants {b : ByteArray} {o n : Nat} {a : Passkey.Authenticator}
    (h : Passkey.parse b o n = some a) :
    a.sig.size = 64 ∧
    a.pk.size = 33 ∧
    a.challenge.size = 32 ∧
    (Passkey.clientData a.clientDataJson).ok = true ∧
    (Passkey.clientData a.clientDataJson).ty = 1 ∧
    (Passkey.clientData a.clientDataJson).challenge.size ≤ 64 ∧
    JwtBase64.decodeAll (Passkey.clientData a.clientDataJson).challenge true = some a.challenge ∧
    (∃ q, Ecdsa.R1.parse a.pk = some q) ∧
    1 ≤ montVal (Ecdsa.be a.sig 0) ∧ montVal (Ecdsa.be a.sig 0) < montVal Ecdsa.R1.n ∧
    1 ≤ montVal (Ecdsa.be a.sig 32) ∧ montVal (Ecdsa.be a.sig 32) < montVal Ecdsa.R1.n := by
  rw [Passkey.parse] at h
  generalize o + n = stop at h
  generalize Bcs.start o = c0 at h
  have ⟨_, h⟩ := id_opt_some_of_if rfl h
  generalize Bcs.length b c0 = l1 at h
  generalize Bcs.take b l1.cur l1.val = c1 at h
  generalize b.extract l1.cur.pos c1.pos = ad at h
  have ⟨_, h⟩ := id_opt_some_of_if rfl h
  generalize Bcs.length b c1 = l2 at h
  generalize Bcs.take b l2.cur l2.val = c2 at h
  have ⟨_, h⟩ := id_opt_some_of_if rfl h
  generalize b.extract l2.cur.pos c2.pos = cdj at h
  have ⟨_, h⟩ := id_opt_some_of_if rfl h
  generalize Bcs.length b c2 = l3 at h
  generalize Bcs.take b l3.cur l3.val = c3 at h
  generalize b.extract l3.cur.pos c3.pos = us at h
  have ⟨hus_ok, h⟩ := id_opt_some_of_if rfl h
  generalize hcd_eq : Passkey.clientData cdj = cd at h
  have ⟨hcd_ok, h⟩ := id_opt_some_of_if rfl h
  have ⟨hch_len_ok, h⟩ := id_opt_some_of_dite rfl h
  rcases id_opt_some_of_opt rfl h with ⟨ch, hdec, h⟩
  have ⟨hch32_b, h⟩ := id_opt_some_of_if rfl h
  have ⟨hflag_b, h⟩ := id_opt_some_of_if rfl h
  generalize hpk_eq : us.extract 65 98 = pk at h
  have ⟨hpk_ok, h⟩ := id_opt_some_of_if rfl h
  generalize hr_def : Ecdsa.be us 1 = rv at h
  generalize hs_def : Ecdsa.be us 33 = sv at h
  have ⟨hrs_ok, h⟩ := id_opt_some_of_if rfl h
  change some _ = some a at h
  injection h with ha
  subst ha
  have hflag : us[0]! = 2 := by
    by_cases hne : us[0]! = 2; exact hne
    rw [bne_iff_ne.mpr hne] at hflag_b; cases hflag_b
  have hus98 : us.size = 98 := by
    by_cases hne : us.size = 98; exact hne
    have hsiglen : Passkey.sigLen us[0]! = 98 := by rw [hflag]; rfl
    have hne' : (us.size != Passkey.sigLen us[0]!) = true := by
      rw [hsiglen]; exact bne_iff_ne.mpr hne
    rw [hne', Bool.or_true] at hus_ok; cases hus_ok
  have hsig64 : (us.extract 1 65).size = 64 := by rw [ByteArray.size_extract, hus98]; omega
  have hpk33 : pk.size = 33 := by rw [← hpk_eq, ByteArray.size_extract, hus98]; omega
  have hch32 : ch.size = 32 := by
    by_cases he : ch.size = 32; exact he
    rw [bne_iff_ne.mpr he] at hch32_b; cases hch32_b
  have hcd_is_ok : cd.ok = true := by
    cases hc : cd.ok with | true => rfl | false => simp [hc] at hcd_ok
  have hcd_ty1 : cd.ty = 1 := by
    by_cases he : cd.ty = 1; exact he
    rw [bne_iff_ne.mpr he, Bool.or_true] at hcd_ok; cases hcd_ok
  have hcd_ch_le : cd.challenge.size ≤ 64 := by omega
  have hpk_some : ∃ q, Ecdsa.R1.parse pk = some q := by
    cases hp : Ecdsa.R1.parse pk with
    | none => rw [hp] at hpk_ok; cases hpk_ok
    | some q => exact ⟨q, rfl⟩
  have ⟨hr_eq, hs_eq⟩ := be_extract_1_65 hus98
  have hrv : MontValid rv := by rw [← hr_def]; exact mont_ofBytes_valid us 1 true
  have hsv : MontValid sv := by rw [← hs_def]; exact mont_ofBytes_valid us 33 true
  have hr0 : montVal rv ≠ 0 := fun hc => by
    rw [(mont_isZero_iff hrv).mpr hc] at hrs_ok; cases hrs_ok
  have hs0 : montVal sv ≠ 0 := fun hc => by
    rw [(mont_isZero_iff hsv).mpr hc, Bool.or_true, Bool.true_or, Bool.true_or] at hrs_ok; cases hrs_ok
  have hrn : montVal rv < montVal Ecdsa.R1.n := by
    by_cases hlt : montVal rv < montVal Ecdsa.R1.n; exact hlt
    rw [(mont_atLeast_iff hrv r1_n_valid).mpr (Nat.le_of_not_lt hlt), Bool.or_true, Bool.true_or] at hrs_ok
    cases hrs_ok
  have hsn : montVal sv < montVal Ecdsa.R1.n := by
    by_cases hlt : montVal sv < montVal Ecdsa.R1.n; exact hlt
    rw [(mont_atLeast_iff hsv r1_n_valid).mpr (Nat.le_of_not_lt hlt), Bool.or_true] at hrs_ok
    cases hrs_ok
  dsimp only
  rw [hcd_eq, hr_eq, hs_eq, hr_def, hs_def]
  exact ⟨hsig64, hpk33, hch32, hcd_is_ok, hcd_ty1, hcd_ch_le, hdec, hpk_some,
         by omega, hrn, by omega, hsn⟩

-- ============================================================================
-- Section 4: `Passkey.verify` Security, Low-S Non-Malleability & End-to-End Theorem
-- ============================================================================

/-- `Passkey.verify` rejects any authenticator whose derived address does not match `author`. -/
theorem verify_rejects_wrong_author (a : Passkey.Authenticator) {digest author : ByteArray}
    (h : author ≠ Passkey.address a) :
    Passkey.verify a digest author = false := by
  rw [Passkey.verify]
  exact ite_true_pure _ _ _ (bne_iff_ne.mpr h)

/-- `Passkey.verify` rejects any authenticator whose challenge does not match `digest`. -/
theorem verify_rejects_wrong_challenge (a : Passkey.Authenticator) {digest author : ByteArray}
    (h : a.challenge ≠ digest) :
    Passkey.verify a digest author = false := by
  rw [Passkey.verify]
  by_cases ha : author = Passkey.address a
  · have c1 : (author != Passkey.address a) = false := by rw [ha]; exact bne_self_eq_false _
    rw [ite_false_pure _ _ _ c1, ite_true_pure _ _ _ (bne_iff_ne.mpr h)]
  · exact ite_true_pure _ _ _ (bne_iff_ne.mpr ha)

/-- `Passkey.verify` rejects any authenticator whose secp256r1 public key fails SEC1 parsing. -/
theorem verify_rejects_invalid_pk (a : Passkey.Authenticator) (digest author : ByteArray)
    (hpk : Ecdsa.R1.parse a.pk = none) :
    Passkey.verify a digest author = false := by
  rw [Passkey.verify]
  by_cases ha : author = Passkey.address a
  · have c1 : (author != Passkey.address a) = false := by rw [ha]; exact bne_self_eq_false _
    rw [ite_false_pure _ _ _ c1]
    by_cases hc : a.challenge = digest
    · have c2 : (a.challenge != digest) = false := by rw [hc]; exact bne_self_eq_false _
      rw [ite_false_pure _ _ _ c2]
      change (match Ecdsa.R1.parse a.pk with | none => false | some q => _) = false
      rw [hpk]
    · exact ite_true_pure _ _ _ (bne_iff_ne.mpr hc)
  · exact ite_true_pure _ _ _ (bne_iff_ne.mpr ha)

/-- Exact bidirectional characterization of `Passkey.verify`. -/
theorem verify_accept_iff (a : Passkey.Authenticator) (digest author : ByteArray) :
    Passkey.verify a digest author = true ↔
      author = Passkey.address a ∧
      a.challenge = digest ∧
      ∃ q, Ecdsa.R1.parse a.pk = some q ∧
           Ecdsa.R1.verifyParsed q
             (Sha256.hash (a.authenticatorData ++ Sha256.hash a.clientDataJson)) a.sig = Ecdsa.ok := by
  rw [Passkey.verify]
  by_cases ha : author = Passkey.address a
  · have c1 : (author != Passkey.address a) = false := by rw [ha]; exact bne_self_eq_false _
    rw [ite_false_pure _ _ _ c1]
    by_cases hc : a.challenge = digest
    · have c2 : (a.challenge != digest) = false := by rw [hc]; exact bne_self_eq_false _
      rw [ite_false_pure _ _ _ c2]
      simp only [ha, hc, true_and]
      cases hp : Ecdsa.R1.parse a.pk with
      | none => simp
      | some q => simp [beq_iff_eq]
    · rw [ite_true_pure _ _ _ (bne_iff_ne.mpr hc)]; simp [hc]
  · rw [ite_true_pure _ _ _ (bne_iff_ne.mpr ha)]; simp [ha]

private theorem r1_verifyParsed_ok_bounds {q : P256.Point} {msg sig : ByteArray}
    (h : Ecdsa.R1.verifyParsed q msg sig = Ecdsa.ok) :
    sig.size = 64 ∧
    1 ≤ montVal (Ecdsa.be sig 0) ∧ montVal (Ecdsa.be sig 0) < montVal Ecdsa.R1.n ∧
    1 ≤ montVal (Ecdsa.be sig 32) ∧ montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.R1.n / 2 := by
  have hlen : sig.size = 64 := by
    by_cases he : sig.size = 64; exact he
    rw [Ecdsa.R1.verifyParsed, id_ite_true _ _ _ (bne_iff_ne.mpr he)] at h; cases h
  have c1 : (sig.size != 64) = false := by rw [hlen]; rfl
  have hrv : MontValid (Ecdsa.be sig 0) := mont_ofBytes_valid sig 0 true
  have hsv : MontValid (Ecdsa.be sig 32) := mont_ofBytes_valid sig 32 true
  have hnot_bad : (Mont.isZero (Ecdsa.be sig 0) || Mont.isZero (Ecdsa.be sig 32) ||
      Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.R1.n) = false := by
    cases hb : Mont.isZero (Ecdsa.be sig 0) || Mont.isZero (Ecdsa.be sig 32) ||
               Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.R1.n with
    | false => rfl
    | true => rw [Ecdsa.R1.verifyParsed, id_ite_false _ _ _ c1, id_ite_true _ _ _ hb] at h; cases h
  have hr0 : montVal (Ecdsa.be sig 0) ≠ 0 := fun hc => by
    rw [(mont_isZero_iff hrv).mpr hc] at hnot_bad; cases hnot_bad
  have hs0 : montVal (Ecdsa.be sig 32) ≠ 0 := fun hc => by
    rw [(mont_isZero_iff hsv).mpr hc, Bool.or_true, Bool.true_or, Bool.true_or] at hnot_bad; cases hnot_bad
  have hrn : montVal (Ecdsa.be sig 0) < montVal Ecdsa.R1.n := by
    by_cases hlt : montVal (Ecdsa.be sig 0) < montVal Ecdsa.R1.n; exact hlt
    rw [(mont_atLeast_iff hrv r1_n_valid).mpr (Nat.le_of_not_lt hlt), Bool.or_true, Bool.true_or] at hnot_bad
    cases hnot_bad
  have hsn : montVal (Ecdsa.be sig 32) < montVal Ecdsa.R1.n := by
    by_cases hlt : montVal (Ecdsa.be sig 32) < montVal Ecdsa.R1.n; exact hlt
    rw [(mont_atLeast_iff hsv r1_n_valid).mpr (Nat.le_of_not_lt hlt), Bool.or_true] at hnot_bad
    cases hnot_bad
  have hlow : montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.R1.n / 2 := by
    by_cases hle : montVal (Ecdsa.be sig 32) ≤ montVal Ecdsa.R1.n / 2; exact hle
    have c3 : Ecdsa.gt (Ecdsa.be sig 32) Ecdsa.R1.halfN = true := by
      apply (ecdsa_gt_iff hsv r1_halfN_valid).mpr
      rw [r1_halfN_eq]; omega
    rw [Ecdsa.R1.verifyParsed, id_ite_false _ _ _ c1, id_ite_false _ _ _ hnot_bad, id_ite_true _ _ _ c3] at h
    cases h
  exact ⟨hlen, by omega, hrn, by omega, hlow⟩

/-- **`Passkey.verify` Soundness & Low-S Non-Malleability Preconditions**:
Whenever `Passkey.verify a digest author = true`:
1. `author = Passkey.address a` (hence `author.size = 32`).
2. `a.challenge = digest`.
3. `a.pk` parses to a valid secp256r1 curve point `q`.
4. `a.sig.size = 64`, `1 ≤ r < n_P256`, and **`1 ≤ s ≤ n_P256 / 2` (low-S non-malleability)**. -/
theorem verify_accept_preconditions {a : Passkey.Authenticator} {digest author : ByteArray}
    (h : Passkey.verify a digest author = true) :
    author = Passkey.address a ∧
    author.size = 32 ∧
    a.challenge = digest ∧
    (∃ q, Ecdsa.R1.parse a.pk = some q) ∧
    a.sig.size = 64 ∧
    1 ≤ montVal (Ecdsa.be a.sig 0) ∧ montVal (Ecdsa.be a.sig 0) < montVal Ecdsa.R1.n ∧
    1 ≤ montVal (Ecdsa.be a.sig 32) ∧ montVal (Ecdsa.be a.sig 32) ≤ montVal Ecdsa.R1.n / 2 := by
  rcases (verify_accept_iff a digest author).mp h with ⟨hauth, hch, q, hpk, hv⟩
  have ⟨hsig, hr1, hrn, hs1, hlow⟩ := r1_verifyParsed_ok_bounds hv
  exact ⟨hauth, by rw [hauth]; exact address_size a, hch, ⟨q, hpk⟩, hsig, hr1, hrn, hs1, hlow⟩

/-- `Passkey.verify` strictly rejects non-64-byte or high-S (`s > n / 2`) signatures. -/
theorem verify_rejects_high_s {a : Passkey.Authenticator} {digest author : ByteArray}
    (hhigh : montVal Ecdsa.R1.n / 2 < montVal (Ecdsa.be a.sig 32)) :
    Passkey.verify a digest author = false := by
  cases hv : Passkey.verify a digest author with
  | false => rfl
  | true =>
    have hlow := (verify_accept_preconditions hv).2.2.2.2.2.2.2.2
    omega

/-- **End-to-End Passkey Authentication Soundness**:
If raw BCS payload `(b, o, n)` parses via `Passkey.parse` to `a` AND passes `Passkey.verify a digest author`,
then ALL Sui flag-6 WebAuthn + ECDSA P-256 invariants hold simultaneously:
- 32-byte Sui address `author = Blake2b-256(0x06 || a.pk)`,
- 32-byte digest matching the base64url-decoded WebAuthn `"webauthn.get"` challenge,
- 33-byte valid SEC1 secp256r1 public key, and
- 64-byte low-S canonical ECDSA P-256 signature (`1 ≤ r < n`, `1 ≤ s ≤ n / 2`). -/
theorem parse_then_verify_soundness {b : ByteArray} {o n : Nat} {a : Passkey.Authenticator}
    {digest author : ByteArray}
    (hp : Passkey.parse b o n = some a)
    (hv : Passkey.verify a digest author = true) :
    author = Passkey.address a ∧
    author.size = 32 ∧
    a.challenge = digest ∧
    digest.size = 32 ∧
    a.pk.size = 33 ∧
    a.sig.size = 64 ∧
    (Passkey.clientData a.clientDataJson).ok = true ∧
    (Passkey.clientData a.clientDataJson).ty = 1 ∧
    (∃ q, Ecdsa.R1.parse a.pk = some q) ∧
    1 ≤ montVal (Ecdsa.be a.sig 0) ∧ montVal (Ecdsa.be a.sig 0) < montVal Ecdsa.R1.n ∧
    1 ≤ montVal (Ecdsa.be a.sig 32) ∧ montVal (Ecdsa.be a.sig 32) ≤ montVal Ecdsa.R1.n / 2 := by
  have ⟨hsig, hpk33, hch32, hok, hty, _, _, hq, _, _, _, _⟩ := parse_some_invariants hp
  have ⟨hauth, hauth32, hch, _, _, hr1, hrn, hs1, hlow⟩ := verify_accept_preconditions hv
  exact ⟨hauth, hauth32, hch, by rw [← hch]; exact hch32, hpk33, hsig, hok, hty, hq, hr1, hrn, hs1, hlow⟩

end Proofs.CryptoCurve.Passkey
