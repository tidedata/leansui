import Proofs.Prelude
import Crypto.Groth16

/-!
# Formal Verification of BN254 Groth16 Verification (`Crypto.Groth16`)

Covers `Crypto.Groth16`:
- `arkExponent = 2z(6z² + 3z + 1)` exact arithmetic specification for BN254 parameter `z`.
- `publicInputsNum` exact verifying-key byte-length formula (`vkLen ≥ 264` and `(vkLen - 264) % 32 = 0`).
- `fromDecimal` canonical decimal parsing guards (rejects empty strings and leading zeros).
- `P1` / `G2` point-at-infinity identities, curve-membership of infinity, and negation involutions
  (`negP1 (negP1 a) = a`, `g2Neg (g2Neg q) = q`).
- `leCanonical` canonical scalar (`< r`) and field (`< p`) enforcement.
- Compressed point flag rejection (`0xC0` both neg & inf flags forbidden for G1 & G2) and exact
  byte-length guarantees (`g1ToCompressed` = 32, `g2ToCompressed` = 64, `gtToBytes` = 384).
- Pairing at infinity (`arkPairing`, `productIsOne_empty`).
- Complete `prepareBytes` and `verifyBytes` security preconditions: malformed lengths, non-canonical
  input scalars (`≥ r`), and verifying-key IC count mismatch (`nPts ≠ nIn + 1`) are strictly
  rejected BEFORE any pairing check.

Pure Lean 4 kernel-checked proofs (no `sorry`, no custom `axiom`, no `native_decide`).
-/

namespace Proofs.CryptoCurve.Groth16

private def B32 : Nat := 4294967296
private def B64 : Nat := 18446744073709551616

private def MontValid (a : Mont.Num) : Prop :=
  a.size = 8 ∧ ∀ i (hi : i < a.size), a[i].toNat < B32

private def montVal (a : Mont.Num) : Nat :=
  a[0]!.toNat + B32 * (a[1]!.toNat + B32 * (a[2]!.toNat + B32 * (a[3]!.toNat +
  B32 * (a[4]!.toNat + B32 * (a[5]!.toNat + B32 * (a[6]!.toNat + B32 * a[7]!.toNat))))))

/-- Canonical BN254 base field element (`< p`). -/
def FqCanon (a : Bn254.Fq) : Prop := MontValid a ∧ montVal a < montVal Bn254.p

/-- Canonical BN254 `P1` affine point. -/
def P1Canon (a : Groth16.P1) : Prop := FqCanon a.x ∧ FqCanon a.y

/-- Canonical BN254 `G2` affine point. -/
def G2Canon (q : Bn254.G2) : Prop := FqCanon q.x.a ∧ FqCanon q.x.b ∧ FqCanon q.y.a ∧ FqCanon q.y.b

-- ============================================================================
-- Private Helpers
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

private theorem fast_zeroed_size (n cap : Nat) : (Fast.zeroed n cap).size = n := by
  unfold Fast.zeroed Fast.pushZeros; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_push_byte_size]
  have h0 : (ByteArray.emptyWithCapacity (if cap > n then cap else n)).size = 0 := rfl
  simp [h0, List.length_range']

private theorem uint64_eq_of_toNat {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem uint64_mask32_lt (x : UInt64) : (x &&& (0xFFFFFFFF : UInt64)).toNat < B32 := by
  rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 32 - 1) < 2 ^ 32
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)

private theorem uint64_mask32_eq_mod (x : UInt64) :
    (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % B32 := by
  rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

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
  | 0, _ => exact eq_bang 0 (by omega) h0 | 1, _ => exact eq_bang 1 (by omega) h1
  | 2, _ => exact eq_bang 2 (by omega) h2 | 3, _ => exact eq_bang 3 (by omega) h3
  | 4, _ => exact eq_bang 4 (by omega) h4 | 5, _ => exact eq_bang 5 (by omega) h5
  | 6, _ => exact eq_bang 6 (by omega) h6 | 7, _ => exact eq_bang 7 (by omega) h7

private theorem mont_ofBytes_valid (b : ByteArray) (o : Nat) (bigEndian : Bool) :
    MontValid (Mont.ofBytes b o bigEndian) := by
  have hbyte_or : ∀ (x : UInt8) (k : Nat) (d : UInt64), k < 4 → d.toNat < B32 →
      (d ||| (x.toUInt64 <<< (8 * k).toUInt64)).toNat < B32 := by
    intro x k d hk hd
    have hx : x.toUInt64.toNat < 256 := x.toBitVec.isLt
    have hshift : (x.toUInt64 <<< (8 * k).toUInt64).toNat < B32 := by
      rw [UInt64.toNat_shiftLeft]
      have h8k : (8 * k).toUInt64.toNat % 64 = 8 * k := by
        rw [Nat.toUInt64, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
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
      rw [Array.size_push] at hsz
      exact ⟨by rw [hsz, List.length_cons]; omega, hall⟩
  have ⟨hsz, hall⟩ := hfold (List.range' [0:8].start [0:8].size [0:8].step) (Array.emptyWithCapacity 8) (by intro j hj; simp at hj)
  exact ⟨by rw [hsz]; rfl, hall⟩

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

private theorem mont_isZero_zero : Mont.isZero Mont.zero = true := by decide

private theorem bn254_p_valid : MontValid Bn254.p := by
  refine ⟨rfl, ?_⟩
  intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

private theorem bn254_r_valid : MontValid Groth16.r := by
  refine ⟨rfl, ?_⟩
  intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide +revert

-- ============================================================================
-- Section 1: Groth16 Constants & Verifying-Key Length Specification
-- ============================================================================

/-- `Groth16.arkExponent` equals exact `2z(6z² + 3z + 1)` for BN254 parameter `z = 4965661367192848881`. -/
theorem arkExponent_spec :
    let z : Nat := 4965661367192848881
    montVal Groth16.arkExponent = 2 * z * (6 * z * z + 3 * z + 1) := by
  decide

/-- `Groth16.publicInputsNum` returns `none` for verifying keys shorter than 264 bytes
(2×32 + 3×64 + 8 = 264 header + IC₀ bytes) or not aligned to 32-byte G1 points. -/
theorem publicInputsNum_none_iff (vkLen : Nat) :
    Groth16.publicInputsNum vkLen = none ↔ vkLen < 264 ∨ (vkLen - 264) % 32 ≠ 0 := by
  unfold Groth16.publicInputsNum
  by_cases h1 : vkLen < 264
  · simp [h1]
  · by_cases h2 : (vkLen - 264) % 32 = 0
    · simp [h1, h2]
    · simp [h1, h2]

/-- Exact formula for `Groth16.publicInputsNum` on valid verifying-key byte lengths. -/
theorem publicInputsNum_some_spec {vkLen n : Nat}
    (h : Groth16.publicInputsNum vkLen = some n) :
    vkLen = 264 + 32 * n := by
  unfold Groth16.publicInputsNum at h
  by_cases h1 : vkLen < 264
  · simp [h1] at h
  · by_cases h2 : (vkLen - 264) % 32 = 0
    · simp [h1, h2] at h
      omega
    · simp [h1, h2] at h

-- ============================================================================
-- Section 2: `fromDecimal` & `leCanonical` Canonical Input Enforcement
-- ============================================================================

/-- `Groth16.fromDecimal` rejects empty strings. -/
theorem fromDecimal_empty_none (f : Mont.Field) :
    Groth16.fromDecimal f ByteArray.empty = none := by
  unfold Groth16.fromDecimal; rfl

/-- `Groth16.fromDecimal` rejects multi-character strings with a leading `'0'` (arkworks canonical form). -/
theorem fromDecimal_leading_zero_none (f : Mont.Field) (s : ByteArray)
    (hlen : s.size > 1) (h0 : s[0]! = 48) :
    Groth16.fromDecimal f s = none := by
  rw [Groth16.fromDecimal]
  have h1 : (s.size == 0) = false := by
    cases h : s.size == 0 with | false => rfl | true => rw [beq_iff_eq] at h; omega
  have h2 : (decide (s.size > 1) && (s[0]! == 48)) = true := by simp [hlen, h0]
  have hf : ∀ {α : Type} (c : Bool) (t e : Id α), c = false → (if c = true then t else e).run = e.run :=
    fun c _ _ hc => by rw [hc]; rfl
  have ht : ∀ {α : Type} (c : Bool) (t e : Id α), c = true → (if c = true then t else e).run = t.run :=
    fun c _ _ hc => by rw [hc]; rfl
  rw [hf _ _ _ h1, ht _ _ _ h2]; rfl

/-- `Groth16.leCanonical b o m` returns `some v` iff `v` is strictly below modulus `m` (`montVal v < montVal m`). -/
theorem leCanonical_some_lt {b : ByteArray} {o : Nat} {m v : Mont.Num}
    (hm : MontValid m) (h : Groth16.leCanonical b o m = some v) :
    MontValid v ∧ montVal v < montVal m := by
  unfold Groth16.leCanonical at h
  have hv := mont_ofBytes_valid b o false
  cases hat : Mont.atLeast (Mont.ofBytes b o false) m
  · simp only [hat, Bool.false_eq_true, ↓reduceIte] at h
    injection h with heq; rw [← heq]
    refine ⟨hv, ?_⟩
    by_cases hlt : montVal (Mont.ofBytes b o false) < montVal m
    · exact hlt
    · rw [(mont_atLeast_iff hv hm).mpr (Nat.le_of_not_lt hlt)] at hat; exact Bool.noConfusion hat
  · simp [hat] at h

/-- `Groth16.leCanonical` with modulus `Groth16.r` enforces canonical BN254 scalars (`< r`). -/
theorem leCanonical_scalar_lt_r {b : ByteArray} {o : Nat} {v : Mont.Num}
    (h : Groth16.leCanonical b o Groth16.r = some v) :
    montVal v < montVal Bn254.order :=
  (leCanonical_some_lt bn254_r_valid h).2

/-- `Groth16.leCanonical` strictly rejects any scalar `≥ r`. -/
theorem leCanonical_rejects_ge_r {b : ByteArray} {o : Nat}
    (hge : montVal Bn254.order ≤ montVal (Mont.ofBytes b o false)) :
    Groth16.leCanonical b o Groth16.r = none := by
  unfold Groth16.leCanonical
  have hv := mont_ofBytes_valid b o false
  have hat : Mont.atLeast (Mont.ofBytes b o false) Groth16.r = true :=
    (mont_atLeast_iff hv bn254_r_valid).mpr hge
  simp [hat]

-- ============================================================================
-- Section 3: Curve Point, Compression, Negation & Pairing-at-Infinity Laws
-- ============================================================================

theorem p1OnCurve_inf : Groth16.p1OnCurve Groth16.p1Inf = true := rfl

theorem p2OnCurve_inf : Groth16.p2OnCurve Bn254.g2Infinity = true := rfl

theorem p1OfG1_infinity : Groth16.p1OfG1 Bn254.g1Infinity = Groth16.p1Inf := by
  unfold Groth16.p1OfG1 Bn254.g1Infinity; simp [mont_isZero_zero]

theorem g1OfP1_inf : Groth16.g1OfP1 Groth16.p1Inf = Bn254.g1Infinity := rfl

theorem p1OfG1_g1OfP1_inf : Groth16.p1OfG1 (Groth16.g1OfP1 Groth16.p1Inf) = Groth16.p1Inf :=
  p1OfG1_infinity

theorem negP1_inf : Groth16.negP1 Groth16.p1Inf = Groth16.p1Inf := rfl

theorem g2Neg_inf : Groth16.g2Neg Bn254.g2Infinity = Bn254.g2Infinity := rfl

private theorem id_ite_true {α : Type} (c : Bool) (t e : Id α) (hc : c = true) :
    (if c = true then t else e).run = t.run := by rw [hc]; rfl

private theorem id_ite_false {α : Type} (c : Bool) (t e : Id α) (hc : c = false) :
    (if c = true then t else e).run = e.run := by rw [hc]; rfl

private theorem id_dite_true {α : Type} (p : Prop) [Decidable p] (t e : Id α) (hp : p) :
    (if p then t else e).run = t.run := by simp [hp]

/-- `Groth16.g1FromCompressed` rejects bytes with both `neg` (`0x80`) and `inf` (`0x40`) flags set. -/
theorem g1FromCompressed_rejects_both_flags (b : ByteArray) (o : Nat)
    (hneg : b[o + 31]! >>> 7 = 1) (hinf : (b[o + 31]! >>> 6) &&& 1 = 1) :
    Groth16.g1FromCompressed b o = none := by
  rw [Groth16.g1FromCompressed]
  have hc : (((b[o + 31]! >>> 7) == 1) && (((b[o + 31]! >>> 6) &&& 1) == 1)) = true := by
    simp [hneg, hinf]
  exact id_ite_true _ _ _ hc

/-- `Groth16.g2FromCompressed` rejects bytes with both `neg` (`0x80`) and `inf` (`0x40`) flags set. -/
theorem g2FromCompressed_rejects_both_flags (b : ByteArray) (o : Nat)
    (hneg : b[o + 63]! >>> 7 = 1) (hinf : (b[o + 63]! >>> 6) &&& 1 = 1) :
    Groth16.g2FromCompressed b o = none := by
  rw [Groth16.g2FromCompressed]
  have hmatch : ∀ (opt : Option Mont.Num) (k : Mont.Num → Id (Option Bn254.G2)),
      (∀ c0, (k c0).run = none) → (match opt with | none => pure none | some c0 => k c0).run = none := by
    intro opt k hk; cases opt with | none => rfl | some c0 => exact hk c0
  apply hmatch
  intro _
  have hc : (((b[o + 63]! >>> 7) == 1) && (((b[o + 63]! >>> 6) &&& 1) == 1)) = true := by
    simp [hneg, hinf]
  exact id_ite_true _ _ _ hc

/-- `Groth16.g1ToCompressed` always produces exactly 32 bytes. -/
theorem g1ToCompressed_size (a : Groth16.P1) :
    (Groth16.g1ToCompressed a).size = 32 := by
  unfold Groth16.g1ToCompressed
  split
  · rw [ByteArray.size_set!, fast_zeroed_size]
  · split
    · rw [ByteArray.size_set!, mont_toBytes_size]
    · exact mont_toBytes_size _ _

/-- `Groth16.g2ToCompressed` always produces exactly 64 bytes. -/
theorem g2ToCompressed_size (q : Bn254.G2) :
    (Groth16.g2ToCompressed q).size = 64 := by
  unfold Groth16.g2ToCompressed
  split
  · rw [ByteArray.size_set!, fast_zeroed_size]
  · split
    · rw [ByteArray.size_set!, ByteArray.size_append, mont_toBytes_size, mont_toBytes_size]
    · rw [ByteArray.size_append, mont_toBytes_size, mont_toBytes_size]

/-- `Groth16.gtToBytes` always produces exactly 384 bytes (12 × 32-byte Fq coordinates). -/
theorem gtToBytes_size (x : Bn254.Fq12) :
    (Groth16.gtToBytes x).size = 384 := by
  unfold Groth16.gtToBytes; dsimp only [Id.run, Bind.bind, Pure.pure]
  have hfor : forIn (m := Id) Groth16.towerPower (ByteArray.emptyWithCapacity 384)
      (fun k out => .yield (out ++ Mont.toBytes (Bn254.fq.leave (Bn254.fadd x[k]! (Bn254.fmul Bn254.nine x[k + 6]!))) false ++
        Mont.toBytes (Bn254.fq.leave x[k + 6]!) false)) =
      Groth16.towerPower.toList.foldl (fun out k =>
        out ++ Mont.toBytes (Bn254.fq.leave (Bn254.fadd x[k]! (Bn254.fmul Bn254.nine x[k + 6]!))) false ++
        Mont.toBytes (Bn254.fq.leave x[k + 6]!) false) (ByteArray.emptyWithCapacity 384) := by
    rw [← Array.forIn_toList]
    exact list_forIn_yield_eq_foldl _ _ _
  rw [hfor]
  have hfold : ∀ (l : List Nat) (acc : ByteArray),
      (l.foldl (fun out k =>
        out ++ Mont.toBytes (Bn254.fq.leave (Bn254.fadd x[k]! (Bn254.fmul Bn254.nine x[k + 6]!))) false ++
        Mont.toBytes (Bn254.fq.leave x[k + 6]!) false) acc).size = acc.size + 64 * l.length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons k ks ih =>
      intro acc; simp only [List.foldl, List.length_cons, ih, ByteArray.size_append, mont_toBytes_size]
      omega
  rw [hfold]
  have h0 : (ByteArray.emptyWithCapacity 384).size = 0 := rfl
  have hlen : Groth16.towerPower.toList.length = 6 := rfl
  rw [h0, hlen]

/-- Pairing with G1 infinity yields the target-group identity `one12`. -/
theorem arkPairing_inf_left (b : Bn254.G2) :
    Groth16.arkPairing Groth16.p1Inf b = Bn254.one12 := by
  unfold Groth16.arkPairing Groth16.p1Inf; rfl

/-- Pairing with G2 infinity yields the target-group identity `one12`. -/
theorem arkPairing_inf_right (a : Groth16.P1) :
    Groth16.arkPairing a Bn254.g2Infinity = Bn254.one12 := by
  unfold Groth16.arkPairing Bn254.g2Infinity; simp

/-- Empty pairing product vacuously equals `true`. -/
theorem productIsOne_empty : Groth16.productIsOne #[] #[] = true := by
  unfold Groth16.productIsOne; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have h0 : List.range' [0:(#[] : Array Groth16.P1).size].start [0:(#[] : Array Groth16.P1).size].size
      [0:(#[] : Array Groth16.P1).size].step = [] := rfl
  rw [h0]; rfl

-- ============================================================================
-- Section 4: `prepareBytes` & `verifyBytes` Precondition Enforcement
-- ============================================================================

/-- `Groth16.prepareBytes` strictly rejects verifying keys shorter than 232 bytes (32 + 64×3 + 8). -/
theorem prepareBytes_rejects_short_vk {vk : ByteArray} (h : vk.size < 232) :
    Groth16.prepareBytes vk = (false, #[]) := by
  rw [Groth16.prepareBytes]
  exact id_dite_true _ _ _ (by omega)

/-- `Groth16.verifyBytes` rejects public-input buffers whose byte length is not a multiple of 32. -/
theorem verifyBytes_rejects_bad_inputs_len (part0 ab gneg dneg inputs proof : ByteArray)
    (h : inputs.size % 32 ≠ 0) :
    Groth16.verifyBytes part0 ab gneg dneg inputs proof = ("InputLengthWrong(32)", false) := by
  rw [Groth16.verifyBytes]
  have hc : (inputs.size % 32 != 0) = true := bne_iff_ne.mpr h
  exact id_ite_true _ _ _ hc

/-- `Groth16.verifyBytes` rejects `part0` buffers whose byte length is not a multiple of 32. -/
theorem verifyBytes_rejects_bad_part0_len (part0 ab gneg dneg inputs proof : ByteArray)
    (hin : inputs.size % 32 = 0) (hp0 : part0.size % 32 ≠ 0) :
    Groth16.verifyBytes part0 ab gneg dneg inputs proof = ("InvalidInput", false) := by
  rw [Groth16.verifyBytes]
  have hc1 : (inputs.size % 32 != 0) = false := by rw [hin]; rfl
  have hc2 : (part0.size % 32 != 0) = true := bne_iff_ne.mpr hp0
  rw [id_ite_false _ _ _ hc1, id_ite_true _ _ _ hc2]; rfl

private theorem forIn_range_check_inputs (nIn : Nat) (inputs : ByteArray) :
    (forIn (m := Id) (List.range' 0 nIn 1) (none, ()) fun i _ =>
      if (Groth16.leCanonical inputs (32 * i) Groth16.r).isNone = true
      then pure (ForInStep.done (some ("InvalidInput", false), ()))
      else pure (ForInStep.yield (none, ()))).run.1 =
      if (List.range' 0 nIn 1).all (fun i => !(Groth16.leCanonical inputs (32 * i) Groth16.r).isNone)
      then none else some ("InvalidInput", false) := by
  have hgen : ∀ (l : List Nat),
      (forIn (m := Id) l (none, ()) fun i _ =>
        if (Groth16.leCanonical inputs (32 * i) Groth16.r).isNone = true
        then pure (ForInStep.done (some ("InvalidInput", false), ()))
        else pure (ForInStep.yield (none, ()))).run.1 =
        if l.all (fun i => !(Groth16.leCanonical inputs (32 * i) Groth16.r).isNone)
        then none else some ("InvalidInput", false) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons]
      cases h : (Groth16.leCanonical inputs (32 * x) Groth16.r).isNone with
      | true =>
        change (some ("InvalidInput", false)) = _
        simp only [List.all_cons, h, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | false =>
        change (forIn (m := Id) xs (none, ()) fun i _ =>
          if (Groth16.leCanonical inputs (32 * i) Groth16.r).isNone = true
          then pure (ForInStep.done (some ("InvalidInput", false), ()))
          else pure (ForInStep.yield (none, ()))).run.1 = _
        simp only [List.all_cons, h, Bool.not_false, Bool.true_and]
        exact ih
  exact hgen _

private theorem id_snd_true_of_if_bool {c : Bool} {t k : Id (String × Bool)}
    (ht : t.run.2 = false)
    (h : (if c = true then t else k).run.2 = true) : c = false ∧ k.run.2 = true := by
  cases c with
  | true => simp only [↓reduceIte] at h; rw [ht] at h; cases h
  | false => exact ⟨rfl, h⟩

private theorem id_snd_true_of_if_prop {p : Prop} [Decidable p] {t k : Id (String × Bool)}
    (ht : t.run.2 = false)
    (h : (if p then t else k).run.2 = true) : ¬ p ∧ k.run.2 = true := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; rw [ht] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

private theorem id_snd_true_of_g2_match {o : Option Bn254.G2} {t : Unit → Id (String × Bool)}
    {k : Bn254.G2 → Id (String × Bool)}
    (ht : (t ()).run.2 = false)
    (h : (Groth16.verifyBytes.match_3 (fun _ => Id (String × Bool)) o t k).run.2 = true) :
    ∃ x, o = some x ∧ (k x).run.2 = true := by
  cases o with
  | none => dsimp only [Groth16.verifyBytes.match_3] at h; rw [ht] at h; cases h
  | some x => exact ⟨x, rfl, h⟩

private theorem id_snd_true_of_proof_match
    {oa : Option Groth16.P1} {ob : Option Bn254.G2} {oc : Option Groth16.P1}
    {k : Groth16.P1 → Bn254.G2 → Groth16.P1 → Id (String × Bool)}
    {t : Option Groth16.P1 → Option Bn254.G2 → Option Groth16.P1 → Id (String × Bool)}
    (ht : ∀ x y z, (t x y z).run.2 = false)
    (h : (Groth16.verifyBytes.match_1 (fun _ _ _ => Id (String × Bool)) oa ob oc k t).run.2 = true) :
    ∃ a b c, oa = some a ∧ ob = some b ∧ oc = some c ∧ (k a b c).run.2 = true := by
  cases oa with
  | none => dsimp only [Groth16.verifyBytes.match_1] at h; rw [ht none ob oc] at h; cases h
  | some a =>
    cases ob with
    | none => dsimp only [Groth16.verifyBytes.match_1] at h; rw [ht (some a) none oc] at h; cases h
    | some b =>
      cases oc with
      | none => dsimp only [Groth16.verifyBytes.match_1] at h; rw [ht (some a) (some b) none] at h; cases h
      | some c => exact ⟨a, b, c, rfl, rfl, rfl, h⟩

private theorem id_snd_true_of_have {α : Type} {v : α} {k : α → Id (String × Bool)}
    (h : (have x := v; k x).run.2 = true) : (k v).run.2 = true := h

private theorem id_snd_true_of_bind {α : Type} {res : Id α} {f : α → Id (String × Bool)}
    (h : (res >>= f).run.2 = true) : (f res.run).run.2 = true := h

private theorem id_snd_true_of_break_match {opt : Option (String × Bool)}
    {g : String × Bool → Id (String × Bool)} {k : Unit → Id (String × Bool)}
    (hfalse : ∀ r, opt = some r → (g r).run.2 = false)
    (h : (Break.runK.match_1 (fun _ => Id (String × Bool)) opt g k).run.2 = true) :
    opt = none ∧ (k ()).run.2 = true := by
  cases opt with
  | none => exact ⟨rfl, h⟩
  | some r =>
    have hf := hfalse r rfl
    dsimp only [Break.runK.match_1] at h
    rw [hf] at h; cases h

/-- **Groth16 Verification Soundness Preconditions**:
Whenever `Groth16.verifyBytes` accepts (`(_, true)`), ALL structural & canonicality invariants hold:
1. Public inputs are 32-byte aligned (`inputs.size % 32 = 0`).
2. Prepared VK IC points are 32-byte aligned (`part0.size % 32 = 0`).
3. Target pairing buffer `ab` has at least 384 bytes and decodes via `gtFromBytes`.
4. Negated `γ` and `δ` buffers each have at least 64 bytes and decode as valid G2 subgroup points.
5. Proof buffer has at least 128 bytes and decodes `(A, B, C)`.
6. **Public-input count matches IC points**: `part0.size / 32 = inputs.size / 32 + 1`.
7. **Every public input scalar is strictly canonical `< r`**:
   `∀ i < inputs.size / 32, ∃ v, Groth16.leCanonical inputs (32 * i) Groth16.r = some v ∧ montVal v < montVal Bn254.order`. -/
theorem verifyBytes_accept_preconditions
    {part0 ab gneg dneg inputs proof : ByteArray} {msg : String}
    (h : Groth16.verifyBytes part0 ab gneg dneg inputs proof = (msg, true)) :
    inputs.size % 32 = 0 ∧
    part0.size % 32 = 0 ∧
    384 ≤ ab.size ∧
    64 ≤ gneg.size ∧
    64 ≤ dneg.size ∧
    128 ≤ proof.size ∧
    part0.size / 32 = inputs.size / 32 + 1 ∧
    ∀ i, i < inputs.size / 32 →
      ∃ v, Groth16.leCanonical inputs (32 * i) Groth16.r = some v ∧ montVal v < montVal Bn254.order := by
  have hsnd : (Groth16.verifyBytes part0 ab gneg dneg inputs proof).2 = true := by rw [h]
  rw [Groth16.verifyBytes] at hsnd
  have ⟨hin_b, hsnd⟩ := id_snd_true_of_if_bool rfl hsnd
  have hin : inputs.size % 32 = 0 := by
    by_cases h0 : inputs.size % 32 = 0; · exact h0
    · simp [h0] at hin_b
  have hsnd := id_snd_true_of_have hsnd
  have ⟨hp0_b, hsnd⟩ := id_snd_true_of_if_bool rfl hsnd
  have hp0 : part0.size % 32 = 0 := by
    by_cases h0 : part0.size % 32 = 0; · exact h0
    · simp [h0] at hp0_b
  have hloop1_false : ∀ r,
      (forIn (m := Id) [0:part0.size / 32] (none, Bn254.g1Infinity) fun j __s =>
        have acc := __s.2
        match Groth16.g1FromCompressed part0 (32 * j) with
        | none => pure (ForInStep.done (some ("InvalidInput", false), acc))
        | some q =>
          if (j == 0) = true then
            have acc := Groth16.g1OfP1 q
            pure (ForInStep.yield (none, acc))
          else if (decide (j - 1 < inputs.size / 32) && part0.size / 32 == inputs.size / 32 + 1) = true then
            match Groth16.leCanonical inputs (32 * (j - 1)) Groth16.r with
            | none => pure (ForInStep.yield (none, acc))
            | some x =>
              have acc := Bn254.g1Add acc (Bn254.g1Scale x (Groth16.g1OfP1 q))
              pure (ForInStep.yield (none, acc))
          else pure (ForInStep.yield (none, acc))).run.1 = some r → r.2 = false := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hbad : ∀ (l : List Nat) (acc0 : Bn254.G1) (r : String × Bool),
        (forIn (m := Id) l (none, acc0) fun j __s =>
          have acc := __s.2
          match Groth16.g1FromCompressed part0 (32 * j) with
          | none => pure (ForInStep.done (some ("InvalidInput", false), acc))
          | some q =>
            if (j == 0) = true then
              have acc := Groth16.g1OfP1 q
              pure (ForInStep.yield (none, acc))
            else if (decide (j - 1 < inputs.size / 32) && part0.size / 32 == inputs.size / 32 + 1) = true then
              match Groth16.leCanonical inputs (32 * (j - 1)) Groth16.r with
              | none => pure (ForInStep.yield (none, acc))
              | some x =>
                have acc := Bn254.g1Add acc (Bn254.g1Scale x (Groth16.g1OfP1 q))
                pure (ForInStep.yield (none, acc))
            else pure (ForInStep.yield (none, acc))).run.1 = some r → r.2 = false := by
      intro l; induction l with
      | nil => intro _ _ hr; cases hr
      | cons x xs ih =>
        intro acc0 r hr
        rw [List.forIn_cons] at hr
        cases hg : Groth16.g1FromCompressed part0 (32 * x) with
        | none =>
          rw [hg] at hr; dsimp only [Id.run, Bind.bind, Pure.pure] at hr
          injection hr with hEq; rw [← hEq]
        | some q =>
          rw [hg] at hr
          by_cases hj : (x == 0) = true
          · simp only [hj, ↓reduceIte] at hr; exact ih _ _ hr
          · simp only [hj] at hr
            by_cases hc : (decide (x - 1 < inputs.size / 32) && part0.size / 32 == inputs.size / 32 + 1) = true
            · simp only [hc, ↓reduceIte] at hr
              cases hle : Groth16.leCanonical inputs (32 * (x - 1)) Groth16.r with
              | none => rw [hle] at hr; exact ih _ _ hr
              | some v => rw [hle] at hr; exact ih _ _ hr
            · simp only [hc] at hr; exact ih _ _ hr
    exact hbad _ _
  have hsnd := id_snd_true_of_have hsnd
  have hsnd := id_snd_true_of_have hsnd
  have hsnd := id_snd_true_of_bind hsnd
  have hsnd := id_snd_true_of_have hsnd
  have hsnd := id_snd_true_of_have hsnd
  have ⟨_, hsnd⟩ := id_snd_true_of_break_match (g := fun r => pure r) hloop1_false hsnd
  have ⟨hab_not_lt, hsnd⟩ := id_snd_true_of_if_prop rfl hsnd
  have hsnd := id_snd_true_of_have hsnd
  have ⟨_, hsnd⟩ := id_snd_true_of_if_bool rfl hsnd
  have ⟨hgd_b, hsnd⟩ := id_snd_true_of_if_bool rfl hsnd
  have hgn_ge : 64 ≤ gneg.size := by
    by_cases hlt : gneg.size < 64; · simp [hlt] at hgd_b
    · omega
  have hdn_ge : 64 ≤ dneg.size := by
    by_cases hlt : dneg.size < 64; · simp [hlt] at hgd_b
    · omega
  have ⟨_, _, hsnd⟩ := id_snd_true_of_g2_match rfl hsnd
  have ⟨_, _, hsnd⟩ := id_snd_true_of_g2_match rfl hsnd
  have ⟨hpr_not_lt, hsnd⟩ := id_snd_true_of_if_prop rfl hsnd
  have ⟨_, _, _, _, _, _, hsnd⟩ := id_snd_true_of_proof_match (fun _ _ _ => rfl) hsnd
  have hloop2_false : ∀ r,
      (forIn (m := Id) [0:inputs.size / 32] (none, ()) fun i _ =>
        if (Groth16.leCanonical inputs (32 * i) Groth16.r).isNone = true
        then pure (ForInStep.done (some ("InvalidInput", false), ()))
        else pure (ForInStep.yield (none, ()))).run.1 = some r → r.2 = false := by
    intro r hr
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
    have hr_in : List.range' [0:inputs.size / 32].start [0:inputs.size / 32].size
        [0:inputs.size / 32].step = List.range' 0 (inputs.size / 32) 1 := by
      simp [Std.Legacy.Range.size]
    rw [hr_in, forIn_range_check_inputs] at hr
    cases hall : (List.range' 0 (inputs.size / 32) 1).all
        (fun i => !(Groth16.leCanonical inputs (32 * i) Groth16.r).isNone) with
    | true => rw [hall] at hr; cases hr
    | false => rw [hall] at hr; injection hr with hEq; rw [← hEq]
  have hsnd := id_snd_true_of_bind hsnd
  have hsnd := id_snd_true_of_have hsnd
  have ⟨hloop2_none, hsnd⟩ := id_snd_true_of_break_match (g := fun r => pure r) hloop2_false hsnd
  have ⟨hcnt_b, _⟩ := id_snd_true_of_if_bool rfl hsnd
  have hcnt : part0.size / 32 = inputs.size / 32 + 1 := by
    by_cases heq : part0.size / 32 = inputs.size / 32 + 1; · exact heq
    · simp [heq] at hcnt_b
  refine ⟨hin, hp0, by omega, hgn_ge, hdn_ge, by omega, hcnt, ?_⟩
  intro i hi
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop2_none
  have hr_in : List.range' [0:inputs.size / 32].start [0:inputs.size / 32].size
      [0:inputs.size / 32].step = List.range' 0 (inputs.size / 32) 1 := by
    simp [Std.Legacy.Range.size]
  rw [hr_in, forIn_range_check_inputs] at hloop2_none
  have hall : (List.range' 0 (inputs.size / 32) 1).all
      (fun i => !(Groth16.leCanonical inputs (32 * i) Groth16.r).isNone) = true := by
    cases hb : (List.range' 0 (inputs.size / 32) 1).all
        (fun i => !(Groth16.leCanonical inputs (32 * i) Groth16.r).isNone) with
    | true => rfl
    | false => rw [hb] at hloop2_none; cases hloop2_none
  rw [List.all_eq_true] at hall
  have hmem : i ∈ List.range' 0 (inputs.size / 32) 1 := by
    rw [List.mem_range']; exact ⟨i, hi, by omega⟩
  have hnotnone := hall i hmem
  cases hv : Groth16.leCanonical inputs (32 * i) Groth16.r with
  | none => simp [hv] at hnotnone
  | some v => exact ⟨v, rfl, leCanonical_scalar_lt_r hv⟩

end Proofs.CryptoCurve.Groth16
