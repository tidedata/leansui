import Proofs.Prelude
import Crypto.P256
import Crypto.P384

/-!
# Formal Verification of NIST Curves (P-256 / secp256r1 & P-384 / secp384r1) & ASN.1 DER ECDSA

Verifies `Crypto.P256` and `Crypto.P384`:
- **P-256 Constants & Low-S Non-Malleability**: exact prime `p`, order `n`, `2 * halfN + 1 = n`,
  `4 * sqrtExp = p + 1`, infinity laws (`double`/`add`), SEC1 `decode` 33-byte/tag/`< p` guards,
  exact `P256.inRange` specification (`1 ≤ r < n ∧ 1 ≤ s ≤ n/2`), and `P256.verify` range enforcement.
- **P-384 384-Bit Arithmetic (`U384`), Constants & Curve Laws**: exact `isZero`, `eq`, `ge` specs,
  exact `p384`/`n384`/`sqrtExp` cryptographic bounds, curve infinity laws, SEC1 `parsePublicKey`
  97/49-byte tag guards, `verifyDigestRaw` & `verifyRawSha384` strict length & `[1, n-1]` guards.
- **ASN.1 DER `Ecdsa-Sig-Value` Decoder Bounds & WebPKI Verify**: strict `readDerLen` bounds
  (rejecting empty, indefinite length `0x80`, > 2-byte lengths, non-minimal leading zeros),
  `readDerPosInt` exact `coordLen`-byte output guarantee, `parseDerSig` `0x30` SEQUENCE tag &
  minimum 6-byte length & exact `(r, s)` coordinate lengths, and full `verifyDerDigest` (P-384)
  and `verifyP256DerDigest` (P-256) soundness preconditions.
-/

namespace Proofs.CryptoCurve.NistCurves

-- ============================================================================
-- Local Helpers (8-limb 256-bit & 6-limb 384-bit)
-- ============================================================================

private abbrev B32 : Nat := 2 ^ 32
private abbrev B64 : Nat := 2 ^ 64

def MontValid (a : Mont.Num) : Prop :=
  a.size = 8 ∧ ∀ i (hi : i < a.size), a[i].toNat < B32

def montVal (a : Mont.Num) : Nat :=
  a[0]!.toNat + B32 * (a[1]!.toNat + B32 * (a[2]!.toNat + B32 * (a[3]!.toNat +
  B32 * (a[4]!.toNat + B32 * (a[5]!.toNat + B32 * (a[6]!.toNat + B32 * a[7]!.toNat))))))

def u384Val (a : P384.U384) : Nat :=
  a.l0.toNat + B64 * (a.l1.toNat + B64 * (a.l2.toNat + B64 * (a.l3.toNat +
  B64 * (a.l4.toNat + B64 * a.l5.toNat))))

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

private theorem mont_isZero_zero : Mont.isZero Mont.zero = true := by decide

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
    have heq : a = Mont.zero := montVal_injective ha (by refine ⟨rfl, ?_⟩; intro i hi; simp [Mont.zero]) hv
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

-- ============================================================================
-- Section 1: NIST P-256 (`Crypto.P256`) Constants, Curve Laws & Low-S Guards
-- ============================================================================

theorem p256_p_valid : MontValid P256.p := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

theorem p256_n_valid : MontValid P256.n := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

theorem p256_halfN_valid : MontValid P256.halfN := by
  refine ⟨rfl, ?_⟩; intro i hi
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

/-- Exact cryptographic properties of NIST P-256 constants:
`2^255 < n < p < 2^256`, `p ≡ 3 (mod 4)`, `n` odd, `2 * halfN + 1 = n`, and `4 * sqrtExp = p + 1`. -/
theorem p256_prime_order_bounds :
    2 ^ 255 < montVal P256.n ∧
    montVal P256.n < montVal P256.p ∧
    montVal P256.p < 2 ^ 256 ∧
    montVal P256.p % 4 = 3 ∧
    montVal P256.n % 2 = 1 ∧
    2 * montVal P256.halfN + 1 = montVal P256.n ∧
    4 * montVal #[0x00000000, 0x00000000, 0x40000000, 0x00000000, 0x00000000, 0x40000000, 0xC0000000, 0x3FFFFFFF] =
      montVal P256.p + 1 := by
  decide

theorem p256_double_infinity : P256.double P256.infinity = P256.infinity := by
  rw [P256.double, P256.infinity]
  have hc : (Mont.isZero Mont.zero || Mont.isZero P256.fp.one) = true := by rw [mont_isZero_zero]; rfl
  exact ite_true_pure _ _ _ hc

theorem p256_double_z_zero {a : P256.Point} (hz : Mont.isZero a.z = true) :
    P256.double a = P256.infinity := by
  rw [P256.double]; exact ite_true_pure _ _ _ (by rw [hz]; rfl)

theorem p256_double_y_zero {a : P256.Point} (hy : Mont.isZero a.y = true) :
    P256.double a = P256.infinity := by
  rw [P256.double]; exact ite_true_pure _ _ _ (by rw [hy, Bool.or_true])

theorem p256_add_infinity_left (b : P256.Point) : P256.add P256.infinity b = b := by
  rw [P256.add, P256.infinity]; exact ite_true_pure _ _ _ mont_isZero_zero

theorem p256_add_infinity_right (a : P256.Point) (ha : Mont.isZero a.z = false) :
    P256.add a P256.infinity = a := by
  rw [P256.add, P256.infinity]
  rw [ite_false_pure _ _ _ ha, ite_true_pure _ _ _ mont_isZero_zero]

/-- `P256.decode` rejects any key not 33 bytes long or not prefixed with `0x02`/`0x03`. -/
theorem p256_decode_rejects_bad_header {key : ByteArray}
    (h : key.size ≠ 33 ∨ (key[0]! ≠ 2 ∧ key[0]! ≠ 3)) :
    P256.decode key = none := by
  rw [P256.decode]
  have hc : (key.size != 33 || (key[0]! != 2 && key[0]! != 3)) = true := by
    rcases h with hlen | ⟨h2, h3⟩
    · rw [bne_iff_ne.mpr hlen]; rfl
    · rw [bne_iff_ne.mpr h2, bne_iff_ne.mpr h3]; simp
  exact ite_true_pure _ _ _ hc

/-- `P256.decode` rejects non-canonical x-coordinates (`x ≥ p`). -/
theorem p256_decode_rejects_ge_p {key : ByteArray}
    (hge : montVal P256.p ≤ montVal (Mont.ofBytes key 1 true)) :
    P256.decode key = none := by
  rw [P256.decode]
  by_cases h1 : (key.size != 33 || (key[0]! != 2 && key[0]! != 3)) = true
  · exact ite_true_pure _ _ _ h1
  · have h1' : (key.size != 33 || (key[0]! != 2 && key[0]! != 3)) = false := by
      cases h : key.size != 33 || (key[0]! != 2 && key[0]! != 3) <;> simp_all
    rw [ite_false_pure _ _ _ h1']
    exact ite_true_pure _ _ _ ((mont_atLeast_iff (mont_ofBytes_valid key 1 true) p256_p_valid).mpr hge)

/-- **ECDSA P-256 Low-S Non-Malleability Specification**:
`P256.inRange sig = true` iff `1 ≤ r < n` and `1 ≤ s ≤ n / 2`. -/
theorem p256_inRange_iff (sig : ByteArray) :
    P256.inRange sig = true ↔
      1 ≤ montVal (Mont.ofBytes sig 0 true) ∧ montVal (Mont.ofBytes sig 0 true) < montVal P256.n ∧
      1 ≤ montVal (Mont.ofBytes sig 32 true) ∧ montVal (Mont.ofBytes sig 32 true) ≤ montVal P256.n / 2 := by
  unfold P256.inRange
  have hrv := mont_ofBytes_valid sig 0 true
  have hsv := mont_ofBytes_valid sig 32 true
  have hhalf : montVal P256.halfN = montVal P256.n / 2 := by decide
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  have hnot_zero : ∀ {x : Mont.Num}, MontValid x → (Mont.isZero x = false ↔ 1 ≤ montVal x) := by
    intro x hx; constructor
    · intro hf; by_cases h0 : montVal x = 0
      · rw [(mont_isZero_iff hx).mpr h0] at hf; cases hf
      · omega
    · intro h1; cases hz : Mont.isZero x with
      | false => rfl
      | true => have := (mont_isZero_iff hx).mp hz; omega
  have hnot_ge : ∀ {x : Mont.Num}, MontValid x → (Mont.atLeast x P256.n = false ↔ montVal x < montVal P256.n) := by
    intro x hx; constructor
    · intro hf; by_cases hlt : montVal x < montVal P256.n; exact hlt
      rw [(mont_atLeast_iff hx p256_n_valid).mpr (Nat.le_of_not_lt hlt)] at hf; cases hf
    · intro hlt; cases hg : Mont.atLeast x P256.n with
      | false => rfl
      | true => have := (mont_atLeast_iff hx p256_n_valid).mp hg; omega
  rw [hnot_zero hrv, hnot_ge hrv, hnot_zero hsv, mont_atLeast_iff p256_halfN_valid hsv, hhalf]
  simp only [and_assoc]

/-- `P256.verify` strictly rejects signatures with `r = 0`, `r ≥ n`, `s = 0`, or `s ≥ n`. -/
theorem p256_verify_rejects_invalid_rs (key : P256.Point) (sig msg : ByteArray)
    (hbad : montVal (Mont.ofBytes sig 0 true) = 0 ∨ montVal P256.n ≤ montVal (Mont.ofBytes sig 0 true) ∨
            montVal (Mont.ofBytes sig 32 true) = 0 ∨ montVal P256.n ≤ montVal (Mont.ofBytes sig 32 true)) :
    P256.verify key sig msg = false := by
  rw [P256.verify]
  have hrv := mont_ofBytes_valid sig 0 true
  have hsv := mont_ofBytes_valid sig 32 true
  have hc : (Mont.isZero (Mont.ofBytes sig 0 true) || Mont.atLeast (Mont.ofBytes sig 0 true) P256.n ||
             Mont.isZero (Mont.ofBytes sig 32 true) || Mont.atLeast (Mont.ofBytes sig 32 true) P256.n) = true := by
    rcases hbad with hr0 | hrn | hs0 | hsn
    · rw [(mont_isZero_iff hrv).mpr hr0]; rfl
    · rw [(mont_atLeast_iff hrv p256_n_valid).mpr hrn, Bool.or_true, Bool.true_or, Bool.true_or]
    · rw [(mont_isZero_iff hsv).mpr hs0, Bool.or_true, Bool.true_or]
    · rw [(mont_atLeast_iff hsv p256_n_valid).mpr hsn, Bool.or_true]
  exact ite_true_pure _ _ _ hc

/-- Whenever `P256.verify` accepts, both `r` and `s` satisfy `1 ≤ r, s < n`. -/
theorem p256_verify_accept_preconditions {key : P256.Point} {sig msg : ByteArray}
    (h : P256.verify key sig msg = true) :
    1 ≤ montVal (Mont.ofBytes sig 0 true) ∧ montVal (Mont.ofBytes sig 0 true) < montVal P256.n ∧
    1 ≤ montVal (Mont.ofBytes sig 32 true) ∧ montVal (Mont.ofBytes sig 32 true) < montVal P256.n := by
  have hr0 : montVal (Mont.ofBytes sig 0 true) ≠ 0 := fun hc => by
    rw [p256_verify_rejects_invalid_rs key sig msg (Or.inl hc)] at h; cases h
  have hrn : montVal (Mont.ofBytes sig 0 true) < montVal P256.n := by
    by_cases hlt : montVal (Mont.ofBytes sig 0 true) < montVal P256.n; exact hlt
    rw [p256_verify_rejects_invalid_rs key sig msg (Or.inr (Or.inl (Nat.le_of_not_lt hlt)))] at h; cases h
  have hs0 : montVal (Mont.ofBytes sig 32 true) ≠ 0 := fun hc => by
    rw [p256_verify_rejects_invalid_rs key sig msg (Or.inr (Or.inr (Or.inl hc)))] at h; cases h
  have hsn : montVal (Mont.ofBytes sig 32 true) < montVal P256.n := by
    by_cases hlt : montVal (Mont.ofBytes sig 32 true) < montVal P256.n; exact hlt
    rw [p256_verify_rejects_invalid_rs key sig msg (Or.inr (Or.inr (Or.inr (Nat.le_of_not_lt hlt))))] at h; cases h
  exact ⟨by omega, hrn, by omega, hsn⟩

-- ============================================================================
-- Section 2: NIST P-384 (`Crypto.P384`) 384-Bit Arithmetic, Constants & Curve Laws
-- ============================================================================

/-- Exact cryptographic bounds on NIST P-384 prime `p`, order `n`, and square-root exponent `sqrtExp`. -/
theorem p384_prime_order_bounds :
    2 ^ 256 * 2 ^ 127 < u384Val P384.n ∧
    u384Val P384.n < u384Val P384.p ∧
    u384Val P384.p < 2 ^ 256 * 2 ^ 128 ∧
    u384Val P384.p % 4 = 3 ∧
    u384Val P384.n % 2 = 1 ∧
    4 * u384Val P384.sqrtExp = u384Val P384.p + 1 := by
  decide

private theorem uint64_or_zero_iff (x y : UInt64) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hb : x.toBitVec ||| y.toBitVec = 0#64 := congrArg UInt64.toBitVec h
    constructor
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hj' := congrArg (fun bv => bv.getLsbD j) hb; simp at hj' ⊢; exact hj'.1
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hj' := congrArg (fun bv => bv.getLsbD j) hb; simp at hj' ⊢; exact hj'.2
  · rintro ⟨rfl, rfl⟩; rfl

theorem u384_isZero_zero : P384.isZero P384.zero = true := rfl

/-- Exact 384-bit specification of `P384.isZero`. -/
theorem u384_isZero_iff (a : P384.U384) : P384.isZero a = true ↔ u384Val a = 0 := by
  cases a with | mk l0 l1 l2 l3 l4 l5 =>
  unfold P384.isZero u384Val; dsimp only
  rw [beq_iff_eq, uint64_or_zero_iff, uint64_or_zero_iff, uint64_or_zero_iff,
      uint64_or_zero_iff, uint64_or_zero_iff]
  have hz : ∀ x : UInt64, x = 0 ↔ x.toNat = 0 := fun x =>
    ⟨fun h => by rw [h]; rfl, fun h => uint64_eq_of_toNat h⟩
  simp only [hz]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩; rw [h0, h1, h2, h3, h4, h5]; simp
  · intro h
    have hstep : ∀ x y : Nat, x + B64 * y = 0 → x = 0 ∧ y = 0 := fun x y hxy =>
      ⟨by omega, (Nat.mul_eq_zero.mp (by omega : B64 * y = 0)).resolve_left (by decide)⟩
    have ⟨h0, r1⟩ := hstep _ _ h
    have ⟨h1, r2⟩ := hstep _ _ r1
    have ⟨h2, r3⟩ := hstep _ _ r2
    have ⟨h3, r4⟩ := hstep _ _ r3
    have ⟨h4, h5⟩ := hstep _ _ r4
    exact ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

/-- Exact equality specification of `P384.eq`. -/
theorem u384_eq_iff (a b : P384.U384) : P384.eq a b = true ↔ a = b := by
  cases a; cases b; unfold P384.eq; simp [and_assoc]

/-- Exact 384-bit ordering specification: `P384.ge a b = true ↔ u384Val b ≤ u384Val a`. -/
theorem u384_ge_iff (a b : P384.U384) : P384.ge a b = true ↔ u384Val b ≤ u384Val a := by
  unfold P384.ge
  have hne : ∀ x y : UInt64, ((x != y) = true) ↔ x.toNat ≠ y.toNat := by
    intro x y; rw [bne_iff_ne]; constructor
    · intro h he; exact h (uint64_eq_of_toNat he)
    · intro h he; exact h (congrArg UInt64.toNat he)
  have h0 : (decide (a.l0 ≥ b.l0)) = decide (b.l0.toNat ≤ a.l0.toNat) := rfl
  have step_chain : ∀ (u v : UInt64) (P Q : Nat) (B : Nat), P < B → Q < B →
      (if (u != v) = true then decide (u > v) else decide (Q ≤ P)) =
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
        have hv' : u > v := hv; simp [hv', hle]
      · have h1 : B * (u.toNat + 1) ≤ B * v.toNat := Nat.mul_le_mul_left B (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1
        have hnot : ¬ (Q + B * v.toNat ≤ P + B * u.toNat) := by omega
        have hv' : ¬ (u > v) := hv; simp [hv', hnot]
  have add_pow_lt : ∀ (s x k : Nat), s < B64 ^ k → x < B64 → s + B64 ^ k * x < B64 ^ (k + 1) := by
    intro s x k hs hx; rw [Nat.pow_succ]
    have hmul : B64 ^ k * (x + 1) ≤ B64 ^ k * B64 := Nat.mul_le_mul_left _ hx
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  have hlt : ∀ x : UInt64, x.toNat < B64 := fun x => x.toBitVec.isLt
  have b1a : a.l0.toNat < B64 ^ 1 := by rw [Nat.pow_one]; exact hlt a.l0
  have b1b : b.l0.toNat < B64 ^ 1 := by rw [Nat.pow_one]; exact hlt b.l0
  have b2a := add_pow_lt _ _ 1 b1a (hlt a.l1)
  have b2b := add_pow_lt _ _ 1 b1b (hlt b.l1)
  have b3a := add_pow_lt _ _ 2 b2a (hlt a.l2)
  have b3b := add_pow_lt _ _ 2 b2b (hlt b.l2)
  have b4a := add_pow_lt _ _ 3 b3a (hlt a.l3)
  have b4b := add_pow_lt _ _ 3 b3b (hlt b.l3)
  have b5a := add_pow_lt _ _ 4 b4a (hlt a.l4)
  have b5b := add_pow_lt _ _ 4 b4b (hlt b.l4)
  rw [h0, step_chain a.l1 b.l1 _ _ (B64 ^ 1) b1a b1b,
      step_chain a.l2 b.l2 _ _ (B64 ^ 2) b2a b2b,
      step_chain a.l3 b.l3 _ _ (B64 ^ 3) b3a b3b,
      step_chain a.l4 b.l4 _ _ (B64 ^ 4) b4a b4b,
      step_chain a.l5 b.l5 _ _ (B64 ^ 5) b5a b5b]
  have horner_eq : ∀ (x : P384.U384),
      x.l0.toNat + B64 ^ 1 * x.l1.toNat + B64 ^ 2 * x.l2.toNat + B64 ^ 3 * x.l3.toNat +
      B64 ^ 4 * x.l4.toNat + B64 ^ 5 * x.l5.toNat = u384Val x := by
    intro x; unfold u384Val
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]; ac_rfl
  rw [horner_eq a, horner_eq b, decide_eq_true_eq]

theorem p384_double_infinity : P384.double P384.infinity = P384.infinity := by
  rw [P384.double, P384.infinity]
  exact ite_true_pure _ _ _ (by rw [u384_isZero_zero]; rfl)

theorem p384_double_z_zero {a : P384.Point} (hz : P384.isZero a.z = true) :
    P384.double a = P384.infinity := by
  rw [P384.double]; exact ite_true_pure _ _ _ (by rw [hz]; rfl)

theorem p384_double_y_zero {a : P384.Point} (hy : P384.isZero a.y = true) :
    P384.double a = P384.infinity := by
  rw [P384.double]; exact ite_true_pure _ _ _ (by rw [hy, Bool.or_true])

theorem p384_add_infinity_left (b : P384.Point) : P384.add P384.infinity b = b := by
  rw [P384.add, P384.infinity]; exact ite_true_pure _ _ _ u384_isZero_zero

theorem p384_add_infinity_right (a : P384.Point) (ha : P384.isZero a.z = false) :
    P384.add a P384.infinity = a := by
  rw [P384.add, P384.infinity]
  rw [ite_false_pure _ _ _ ha, ite_true_pure _ _ _ u384_isZero_zero]

/-- `P384.parsePublicKey` strictly rejects keys that are neither 97-byte uncompressed (`0x04`)
nor 49-byte compressed (`0x02`/`0x03`). -/
theorem p384_parsePublicKey_rejects_bad_format {key : ByteArray}
    (h1 : key.size ≠ 97 ∨ key[0]! ≠ 0x04)
    (h2 : key.size ≠ 49 ∨ (key[0]! ≠ 0x02 ∧ key[0]! ≠ 0x03)) :
    P384.parsePublicKey key = none := by
  rw [P384.parsePublicKey]
  have hc1 : (key.size == 97 && key[0]! == 0x04) = false := by
    rcases h1 with h | h <;> simp [h]
  have hc2 : (key.size == 49 && (key[0]! == 0x02 || key[0]! == 0x03)) = false := by
    rcases h2 with h | ⟨ha, hb⟩
    · simp [h]
    · simp [ha, hb]
  rw [ite_false_pure _ _ _ hc1, ite_false_pure _ _ _ hc2]

/-- `P384.verifyDigestRaw` rejects `r` or `s` buffers not 48 bytes long. -/
theorem p384_verifyDigestRaw_rejects_bad_len (q : P384.Point) (digest rBytes sBytes : ByteArray)
    (h : rBytes.size ≠ 48 ∨ sBytes.size ≠ 48) :
    P384.verifyDigestRaw q digest rBytes sBytes = false := by
  rw [P384.verifyDigestRaw]
  have hc : (rBytes.size != 48 || sBytes.size != 48) = true := by
    rcases h with h1 | h2
    · rw [bne_iff_ne.mpr h1]; rfl
    · rw [bne_iff_ne.mpr h2, Bool.or_true]
  exact id_ite_true _ _ _ hc

/-- `P384.verifyDigestRaw` rejects `r = 0`, `s = 0`, `r ≥ n`, or `s ≥ n`. -/
theorem p384_verifyDigestRaw_rejects_invalid_rs (q : P384.Point) (digest rBytes sBytes : ByteArray)
    (hbad : u384Val (P384.ofBe48 rBytes 0) = 0 ∨ u384Val (P384.ofBe48 sBytes 0) = 0 ∨
            u384Val P384.n ≤ u384Val (P384.ofBe48 rBytes 0) ∨
            u384Val P384.n ≤ u384Val (P384.ofBe48 sBytes 0)) :
    P384.verifyDigestRaw q digest rBytes sBytes = false := by
  rw [P384.verifyDigestRaw]
  by_cases h1 : (rBytes.size != 48 || sBytes.size != 48) = true
  · exact id_ite_true _ _ _ h1
  · have h1' : (rBytes.size != 48 || sBytes.size != 48) = false := by
      cases h : rBytes.size != 48 || sBytes.size != 48 <;> simp_all
    rw [id_ite_false _ _ _ h1']
    have hc : (P384.isZero (P384.ofBe48 rBytes 0) || P384.isZero (P384.ofBe48 sBytes 0) ||
               P384.ge (P384.ofBe48 rBytes 0) P384.n || P384.ge (P384.ofBe48 sBytes 0) P384.n) = true := by
      rcases hbad with hr0 | hs0 | hrn | hsn
      · rw [(u384_isZero_iff _).mpr hr0]; rfl
      · rw [(u384_isZero_iff _).mpr hs0, Bool.or_true, Bool.true_or, Bool.true_or]
      · rw [(u384_ge_iff _ _).mpr hrn, Bool.or_true, Bool.true_or]
      · rw [(u384_ge_iff _ _).mpr hsn, Bool.or_true]
    exact id_ite_true _ _ _ hc

/-- `P384.verifyRawSha384` rejects signatures not 96 bytes long. -/
theorem p384_verifyRawSha384_rejects_bad_sig_len (key msg sig : ByteArray) (h : sig.size ≠ 96) :
    P384.verifyRawSha384 key msg sig = false := by
  rw [P384.verifyRawSha384]
  exact ite_true_pure _ _ _ (bne_iff_ne.mpr h)

-- ============================================================================
-- Section 3: Strict ASN.1 DER `Ecdsa-Sig-Value` Decoder Bounds & WebPKI Verify
-- ============================================================================

/-- `P384.readDerLen` rejects empty slices (`pos ≥ stop`). -/
theorem readDerLen_rejects_empty (b : ByteArray) {pos stop : Nat} (h : pos ≥ stop) :
    P384.readDerLen b pos stop = none := by
  unfold P384.readDerLen; dsimp only [Id.run, Bind.bind, Pure.pure]
  simp [h]

/-- `P384.readDerLen` rejects indefinite length (`0x80`), lengths using > 2 length octets,
or length prefixes overflowing `stop`. -/
theorem readDerLen_rejects_bad_long_prefix (b : ByteArray) {pos stop : Nat}
    (hlt : pos < stop)
    (hlong : (b[pos]!.toNat &&& 0x80) ≠ 0)
    (hbad : (b[pos]!.toNat &&& 0x7F) = 0 ∨ (b[pos]!.toNat &&& 0x7F) > 2 ∨
            pos + 1 + (b[pos]!.toNat &&& 0x7F) > stop) :
    P384.readDerLen b pos stop = none := by
  unfold P384.readDerLen; dsimp only [Id.run, Bind.bind, Pure.pure]
  have hge : ¬ (pos ≥ stop) := by omega
  have hnot0 : ((b[pos]!.toNat &&& 0x80) == 0) = false := by
    cases h : (b[pos]!.toNat &&& 0x80) == 0 with | false => rfl | true => rw [beq_iff_eq] at h; contradiction
  simp only [hge, ↓reduceIte, hnot0, Bool.false_eq_true]
  rcases hbad with h0 | h2 | hov
  · simp [h0]
  · simp [h2]
  · simp [hov]

/-- `P384.readDerLen` enforces exact bounds: whenever `readDerLen b pos stop = some (cOff, cLen, nextPos)`,
`pos < cOff`, `nextPos = cOff + cLen`, and `nextPos ≤ stop`. -/
theorem readDerLen_some_bounds {b : ByteArray} {pos stop cOff cLen nextPos : Nat}
    (h : P384.readDerLen b pos stop = some (cOff, cLen, nextPos)) :
    pos < cOff ∧ nextPos = cOff + cLen ∧ nextPos ≤ stop := by
  unfold P384.readDerLen at h; dsimp only [Id.run, Bind.bind, Pure.pure] at h
  by_cases hge : pos ≥ stop
  · simp [hge] at h
  · simp only [hge, ↓reduceIte] at h
    by_cases hshort : (b[pos]!.toNat &&& 0x80) = 0
    · simp only [hshort, beq_self_eq_true, ↓reduceIte] at h
      by_cases hov : pos + 1 + b[pos]!.toNat > stop
      · simp [hov] at h
      · simp only [hov, ↓reduceIte] at h
        injection h with heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg (fun p => p.2.1) heq
        have h3 := congrArg (fun p => p.2.2) heq
        dsimp only at h1 h2 h3
        omega
    · have hshort_f : ((b[pos]!.toNat &&& 0x80) == 0) = false := by
        cases hc : (b[pos]!.toNat &&& 0x80) == 0 with | false => rfl | true => rw [beq_iff_eq] at hc; contradiction
      simp only [hshort_f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hbad1 : (b[pos]!.toNat &&& 0x7F == 0 || decide (b[pos]!.toNat &&& 0x7F > 2) ||
                        decide (pos + 1 + (b[pos]!.toNat &&& 0x7F) > stop)) = true
      · simp [hbad1] at h
      · simp only [hbad1] at h
        by_cases hz : (b[pos + 1]! == 0) = true
        · simp [hz] at h
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · cases h
          · rename_i hnot
            injection h with heq
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg (fun p => p.2.1) heq
            have h3 := congrArg (fun p => p.2.2) heq
            dsimp only at h1 h2 h3
            have hle : ¬ (nextPos > stop) := fun hc => by
              rw [h2] at hnot
              rw [← h3, h2] at hc
              apply hnot; simp [hc]
            omega

/-- `P384.readDerPosInt` rejects empty slices or non-INTEGER tags (`≠ 0x02`). -/
theorem readDerPosInt_rejects_bad_tag (b : ByteArray) {pos stop coordLen : Nat}
    (h : pos ≥ stop ∨ b[pos]! ≠ 0x02) :
    P384.readDerPosInt b pos stop coordLen = none := by
  unfold P384.readDerPosInt; dsimp only [Id.run, Bind.bind, Pure.pure]
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

/-- **DER Positive Integer Fixed-Width Guarantee**:
Whenever `stop ≤ b.size` and `P384.readDerPosInt b pos stop coordLen = some (out, nextPos)`,
`out` ALWAYS has exact length `coordLen` (32 bytes for P-256, 48 bytes for P-384) and `nextPos ≤ stop`. -/
theorem readDerPosInt_some_spec {b : ByteArray} {pos stop coordLen : Nat} {out : ByteArray} {nextPos : Nat}
    (hstop : stop ≤ b.size)
    (h : P384.readDerPosInt b pos stop coordLen = some (out, nextPos)) :
    out.size = coordLen ∧ nextPos ≤ stop := by
  unfold P384.readDerPosInt at h; dsimp only [Id.run, Bind.bind, Pure.pure] at h
  by_cases htag : (decide (pos ≥ stop) || b[pos]! != 0x02) = true
  · simp [htag] at h
  · simp only [htag] at h
    cases hlen : P384.readDerLen b (pos + 1) stop with
    | none => rw [hlen] at h; cases h
    | some triple =>
      rcases triple with ⟨cOff, cLen, np⟩
      rw [hlen] at h
      have ⟨_, hnp_eq, hnp_le⟩ := readDerLen_some_bounds hlen
      by_cases hc0 : (cLen == 0) = true
      · simp [hc0] at h
      · simp only [hc0] at h
        by_cases hneg : ((b[cOff]! &&& 0x80) != 0) = true
        · simp [hneg] at h
        · simp only [hneg] at h
          by_cases hpad : (decide (cLen > 1) && b[cOff]! == 0x00 && (b[cOff + 1]! &&& 0x80 == 0)) = true
          · simp [hpad] at h
          · simp only [hpad] at h
            generalize hst : (if (b[cOff]! == 0x00) = true then cOff + 1 else cOff) = start at h
            generalize hvl_eq : (cOff + cLen) - start = valLen at h
            by_cases hvl : (valLen == 0 || decide (valLen > coordLen)) = true
            · simp [hvl] at h
            · simp only [hvl] at h
              injection h with heq
              have hout := congrArg Prod.fst heq
              have hnp := congrArg Prod.snd heq
              dsimp only at hout hnp
              have hvl_le : valLen ≤ coordLen := by
                by_cases hgt : valLen > coordLen
                · simp [hgt] at hvl
                · omega
              have hstart_le : start ≤ cOff + cLen := by
                rw [← hst]
                have hc_pos : cLen ≠ 0 := fun hc => by simp [hc] at hc0
                split <;> omega
              have hsz : out.size = coordLen := by
                rw [← hout, ByteArray.size_append, range_forIn_yield, foldl_push_byte_size]
                have h0 : (ByteArray.emptyWithCapacity coordLen).size = 0 := rfl
                rw [h0, ByteArray.size_extract]
                have hlr : (List.range' [0:coordLen - valLen].start [0:coordLen - valLen].size
                    [0:coordLen - valLen].step).length = coordLen - valLen := by
                  simp [List.length_range', Std.Legacy.Range.size]
                rw [hlr]
                have hmin : min (cOff + cLen) b.size = cOff + cLen := Nat.min_eq_left (by omega)
                rw [hmin]
                omega
              exact ⟨hsz, by rw [← hnp]; exact hnp_le⟩

/-- `P384.parseDerSig` rejects signatures shorter than 6 bytes or lacking ASN.1 SEQUENCE tag `0x30`. -/
theorem parseDerSig_rejects_short_or_bad_tag (sig : ByteArray) (coordLen : Nat)
    (h : sig.size < 6 ∨ sig[0]! ≠ 0x30) :
    P384.parseDerSig sig coordLen = none := by
  unfold P384.parseDerSig; dsimp only [Id.run, Bind.bind, Pure.pure]
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

/-- **Strict ASN.1 DER `Ecdsa-Sig-Value` Specification**:
Whenever `P384.parseDerSig sig coordLen = some (r, s)`, `sig` is at least 6 bytes, starts with
ASN.1 SEQUENCE tag `0x30`, consumes the exact buffer with no trailing bytes, and outputs fixed-width
`coordLen`-byte `r` and `s` coordinates. -/
theorem parseDerSig_some_spec {sig : ByteArray} {coordLen : Nat} {r s : ByteArray}
    (h : P384.parseDerSig sig coordLen = some (r, s)) :
    6 ≤ sig.size ∧ sig[0]! = 0x30 ∧ r.size = coordLen ∧ s.size = coordLen := by
  unfold P384.parseDerSig at h; dsimp only [Id.run, Bind.bind, Pure.pure] at h
  by_cases hhdr : (decide (sig.size < 6) || sig[0]! != 0x30) = true
  · simp [hhdr] at h
  · simp only [hhdr] at h
    have h6 : 6 ≤ sig.size := by
      by_cases hlt : sig.size < 6; · simp [hlt] at hhdr
      · omega
    have htag : sig[0]! = 0x30 := by
      by_cases hne : sig[0]! = 0x30; · exact hne
      · have hb : (sig[0]! != 0x30) = true := bne_iff_ne.mpr hne
        simp [hb] at hhdr
    cases hlen : P384.readDerLen sig 1 sig.size with
    | none => rw [hlen] at h; cases h
    | some triple =>
      rcases triple with ⟨seqOff, seqLen, seqEnd⟩
      rw [hlen] at h; dsimp only at h
      have ⟨_, hseqEnd_eq, hseqEnd_le⟩ := readDerLen_some_bounds hlen
      by_cases hend : (seqEnd != sig.size) = true
      · simp [hend] at h
      · simp only [hend] at h
        cases hr : P384.readDerPosInt sig seqOff (seqOff + seqLen) coordLen with
        | none => rw [hr] at h; cases h
        | some rp =>
          rcases rp with ⟨rv, afterR⟩
          rw [hr] at h; dsimp only at h
          cases hs : P384.readDerPosInt sig afterR (seqOff + seqLen) coordLen with
          | none => rw [hs] at h; cases h
          | some sp =>
            rcases sp with ⟨sv, afterS⟩
            rw [hs] at h; dsimp only at h
            by_cases htr : (afterS != seqOff + seqLen) = true
            · simp [htr] at h
            · simp only [htr] at h
              injection h with heq
              have hr_eq := congrArg Prod.fst heq
              have hs_eq := congrArg Prod.snd heq
              dsimp only at hr_eq hs_eq
              have ⟨hr_sz, _⟩ := readDerPosInt_some_spec (by omega) hr
              have ⟨hs_sz, _⟩ := readDerPosInt_some_spec (by omega) hs
              exact ⟨h6, htag, by rw [← hr_eq]; exact hr_sz, by rw [← hs_eq]; exact hs_sz⟩

/-- **WebPKI P-384 DER Verification Soundness Preconditions**:
Whenever `P384.verifyDerDigest` accepts, the public key decodes, the DER signature is valid with
48-byte `(r, s)`, and both scalars satisfy `1 ≤ r, s < n384`. -/
theorem verifyDerDigest_accept_preconditions {key digest derSig : ByteArray}
    (h : P384.verifyDerDigest key digest derSig = true) :
    ∃ q r s, P384.parsePublicKey key = some q ∧
      P384.parseDerSig derSig 48 = some (r, s) ∧
      r.size = 48 ∧ s.size = 48 ∧
      1 ≤ u384Val (P384.ofBe48 r 0) ∧ u384Val (P384.ofBe48 r 0) < u384Val P384.n ∧
      1 ≤ u384Val (P384.ofBe48 s 0) ∧ u384Val (P384.ofBe48 s 0) < u384Val P384.n := by
  unfold P384.verifyDerDigest at h
  cases hpk : P384.parsePublicKey key with
  | none => rw [hpk] at h; cases h
  | some q =>
    cases hder : P384.parseDerSig derSig 48 with
    | none => rw [hpk, hder] at h; cases h
    | some rs =>
      rcases rs with ⟨r, s⟩
      rw [hpk, hder] at h; dsimp only at h
      have ⟨_, _, hrsz, hssz⟩ := parseDerSig_some_spec hder
      have hr0 : u384Val (P384.ofBe48 r 0) ≠ 0 := fun hc => by
        rw [p384_verifyDigestRaw_rejects_invalid_rs q digest r s (Or.inl hc)] at h; cases h
      have hs0 : u384Val (P384.ofBe48 s 0) ≠ 0 := fun hc => by
        rw [p384_verifyDigestRaw_rejects_invalid_rs q digest r s (Or.inr (Or.inl hc))] at h; cases h
      have hrn : u384Val (P384.ofBe48 r 0) < u384Val P384.n := by
        by_cases hlt : u384Val (P384.ofBe48 r 0) < u384Val P384.n; exact hlt
        rw [p384_verifyDigestRaw_rejects_invalid_rs q digest r s
          (Or.inr (Or.inr (Or.inl (Nat.le_of_not_lt hlt))))] at h; cases h
      have hsn : u384Val (P384.ofBe48 s 0) < u384Val P384.n := by
        by_cases hlt : u384Val (P384.ofBe48 s 0) < u384Val P384.n; exact hlt
        rw [p384_verifyDigestRaw_rejects_invalid_rs q digest r s
          (Or.inr (Or.inr (Or.inr (Nat.le_of_not_lt hlt))))] at h; cases h
      exact ⟨q, r, s, rfl, rfl, hrsz, hssz, by omega, hrn, by omega, hsn⟩

/-- **WebPKI P-256 DER Verification Soundness Preconditions**:
Whenever `P384.verifyP256DerDigest` accepts, the SEC1 key parses, the DER signature is valid with
32-byte `(r, s)`, and both scalars satisfy `1 ≤ r, s < n256`. -/
theorem verifyP256DerDigest_accept_preconditions {key digest derSig : ByteArray}
    (h : P384.verifyP256DerDigest key digest derSig = true) :
    ∃ q r s, Ecdsa.R1.parse key = some q ∧
      P384.parseDerSig derSig 32 = some (r, s) ∧
      r.size = 32 ∧ s.size = 32 ∧
      1 ≤ montVal (Mont.ofBytes r 0 true) ∧ montVal (Mont.ofBytes r 0 true) < montVal P256.n ∧
      1 ≤ montVal (Mont.ofBytes s 0 true) ∧ montVal (Mont.ofBytes s 0 true) < montVal P256.n := by
  rw [P384.verifyP256DerDigest] at h
  have hmatch : ∀ (oa : Option P256.Point) (ob : Option (ByteArray × ByteArray))
      (k : P256.Point → ByteArray → ByteArray → Bool),
      (match oa, ob with | some q, some (r, s) => k q r s | _, _ => false) = true →
      ∃ q r s, oa = some q ∧ ob = some (r, s) ∧ k q r s = true := by
    intro oa ob k hk
    cases oa with
    | none => cases hk
    | some q => cases ob with
      | none => cases hk
      | some rs => rcases rs with ⟨r, s⟩; exact ⟨q, r, s, rfl, rfl, hk⟩
  rcases hmatch _ _ _ h with ⟨q, r, s, hpk, hder, hk⟩
  have ⟨_, _, hrsz, hssz⟩ := parseDerSig_some_spec hder
  have hif : ∀ {c : Bool} {k : Bool}, (if c = true then false else k) = true → c = false := by
    intro c k hc; cases c <;> simp_all
  have hcond := hif hk
  have hrv := mont_ofBytes_valid r 0 true
  have hsv := mont_ofBytes_valid s 0 true
  have hr0 : montVal (Mont.ofBytes r 0 true) ≠ 0 := fun hc => by
    rw [(mont_isZero_iff hrv).mpr hc] at hcond; cases hcond
  have hs0 : montVal (Mont.ofBytes s 0 true) ≠ 0 := fun hc => by
    rw [(mont_isZero_iff hsv).mpr hc] at hcond; simp at hcond
  have hrn : montVal (Mont.ofBytes r 0 true) < montVal P256.n := by
    by_cases hlt : montVal (Mont.ofBytes r 0 true) < montVal P256.n; exact hlt
    rw [(mont_atLeast_iff hrv p256_n_valid).mpr (Nat.le_of_not_lt hlt)] at hcond; simp at hcond
  have hsn : montVal (Mont.ofBytes s 0 true) < montVal P256.n := by
    by_cases hlt : montVal (Mont.ofBytes s 0 true) < montVal P256.n; exact hlt
    rw [(mont_atLeast_iff hsv p256_n_valid).mpr (Nat.le_of_not_lt hlt)] at hcond; simp at hcond
  exact ⟨q, r, s, hpk, hder, hrsz, hssz, by omega, hrn, by omega, hsn⟩

end Proofs.CryptoCurve.NistCurves
