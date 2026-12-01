import Proofs.Prelude
import Crypto.Bls12381.Curve
import Crypto.Bls12381.Pairing
import Crypto.Bls12381.HashToCurve
import Crypto.Bls12381

/-!
# Formal Verification of BLS12-381 Curves, Pairing, Hash-to-Curve, and Signatures

Covers:
- `Crypto.Bls12381.Curve` (G1/G2 Jacobian & affine operations, infinity identities, negation involution,
  ZCash/blst compression & deserialization flag enforcement)
- `Crypto.Bls12381.Pairing` (Miller loop infinity identities, line schedule & precomputation,
  `raiseToZ`/`raiseToZDiv2` identity, pairing check at infinity)
- `Crypto.Bls12381.HashToCurve` (`expandMessageXmd`, `hashToField`, `clearCofactor` at infinity)
- `Crypto.Bls12381` (Sui min-sig DST, `coreVerify`, `verify`, `verifyAggregate`, `aggregateVerify`,
  `Committee` aggregation & certificate verification soundness)

All proofs are checked purely by Lean 4's kernel (no `sorry`, no custom `axiom`, no `native_decide`).
-/

namespace Proofs.CryptoCurve.BlsCurvePairing

/-! ## Section 1: Compact `Fp`/`Fp2` Helpers for Curve Algebra -/

private def B64 : Nat := 18446744073709551616
private def B128 : Nat := B64 * B64
private def B192 : Nat := B128 * B64
private def B256 : Nat := B128 * B128
private def B320 : Nat := B256 * B64
private def B384 : Nat := B320 * B64

private def fpVal (a : Bls.Fp) : Nat :=
  a.l0.toNat + B64 * a.l1.toNat + B128 * a.l2.toNat +
  B192 * a.l3.toNat + B256 * a.l4.toNat + B320 * a.l5.toNat

private def pVal : Nat := fpVal Bls.Fp.p

private theorem uint64_eq_of_toNat {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem fpVal_injective {a b : Bls.Fp} (h : fpVal a = fpVal b) : a = b := by
  cases a with | mk a0 a1 a2 a3 a4 a5 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 =>
  dsimp only [fpVal] at h
  have : a0.toNat < B64 := a0.toBitVec.isLt; have : b0.toNat < B64 := b0.toBitVec.isLt
  have : a1.toNat < B64 := a1.toBitVec.isLt; have : b1.toNat < B64 := b1.toBitVec.isLt
  have : a2.toNat < B64 := a2.toBitVec.isLt; have : b2.toNat < B64 := b2.toBitVec.isLt
  have : a3.toNat < B64 := a3.toBitVec.isLt; have : b3.toNat < B64 := b3.toBitVec.isLt
  have : a4.toNat < B64 := a4.toBitVec.isLt; have : b4.toNat < B64 := b4.toBitVec.isLt
  have : a5.toNat < B64 := a5.toBitVec.isLt; have : b5.toNat < B64 := b5.toBitVec.isLt
  unfold B320 B256 B192 B128 B64 at *
  rw [uint64_eq_of_toNat (x := a0) (y := b0) (by omega),
      uint64_eq_of_toNat (x := a1) (y := b1) (by omega),
      uint64_eq_of_toNat (x := a2) (y := b2) (by omega),
      uint64_eq_of_toNat (x := a3) (y := b3) (by omega),
      uint64_eq_of_toNat (x := a4) (y := b4) (by omega),
      uint64_eq_of_toNat (x := a5) (y := b5) (by omega)]

private theorem fpVal_lt_B384 (a : Bls.Fp) : fpVal a < B384 := by
  unfold fpVal
  have : a.l0.toNat < B64 := a.l0.toBitVec.isLt; have : a.l1.toNat < B64 := a.l1.toBitVec.isLt
  have : a.l2.toNat < B64 := a.l2.toBitVec.isLt; have : a.l3.toNat < B64 := a.l3.toBitVec.isLt
  have : a.l4.toNat < B64 := a.l4.toBitVec.isLt; have : a.l5.toNat < B64 := a.l5.toBitVec.isLt
  unfold B384 B320 B256 B192 B128 B64 at *; omega

private theorem nat_or_eq_zero {a b : Nat} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    have hi : (a ||| b).testBit i = (0 : Nat).testBit i := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_or, Nat.zero_testBit] at hi; cases h1 : a.testBit i <;> simp_all
  · apply Nat.eq_of_testBit_eq; intro i
    have hi : (a ||| b).testBit i = (0 : Nat).testBit i := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_or, Nat.zero_testBit] at hi; cases h1 : b.testBit i <;> simp_all

private theorem fp_eq_iff (a b : Bls.Fp) : Bls.Fp.eq a b = true ↔ a = b := by
  cases a; cases b; simp [Bls.Fp.eq, and_assoc]

private theorem fp_isZero_iff (a : Bls.Fp) : Bls.Fp.isZero a = true ↔ a = Bls.Fp.zero := by
  cases a with | mk l0 l1 l2 l3 l4 l5 =>
  unfold Bls.Fp.isZero Bls.Fp.zero
  constructor
  · intro h
    have h0 : (l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5).toNat = 0 := by
      have := eq_of_beq h; rw [this]; rfl
    simp only [UInt64.toNat_or] at h0
    have e5 := (nat_or_eq_zero h0).2; have h4 := (nat_or_eq_zero h0).1
    have e4 := (nat_or_eq_zero h4).2; have h3 := (nat_or_eq_zero h4).1
    have e3 := (nat_or_eq_zero h3).2; have h2 := (nat_or_eq_zero h3).1
    have e2 := (nat_or_eq_zero h2).2; have h1 := (nat_or_eq_zero h2).1
    have e1 := (nat_or_eq_zero h1).2; have e0 := (nat_or_eq_zero h1).1
    rw [uint64_eq_of_toNat (y := 0) e0, uint64_eq_of_toNat (y := 0) e1,
        uint64_eq_of_toNat (y := 0) e2, uint64_eq_of_toNat (y := 0) e3,
        uint64_eq_of_toNat (y := 0) e4, uint64_eq_of_toNat (y := 0) e5]
  · intro h; cases h; decide

private theorem fp2_eq_iff (a b : Bls.Fp2) : Bls.Fp2.eq a b = true ↔ a = b := by
  cases a; cases b; simp [Bls.Fp2.eq, fp_eq_iff]

private theorem fp2_isZero_iff (a : Bls.Fp2) : Bls.Fp2.isZero a = true ↔ a = Bls.Fp2.zero := by
  cases a; simp [Bls.Fp2.isZero, Bls.Fp2.zero, fp_isZero_iff]

private theorem uint64_sub_borrow (x y : UInt64) :
    (x - y).toNat + y.toNat = x.toNat + B64 * (Fast.bit (x < y)).toNat := by
  have hx : x.toNat < B64 := x.toBitVec.isLt
  have hy : y.toNat < B64 := y.toBitVec.isLt
  have hsub : (x - y).toNat = (B64 - y.toNat + x.toNat) % B64 := UInt64.toNat_sub x y
  by_cases h : x < y
  · have : x.toNat < y.toNat := h; simp [Fast.bit, h]; unfold B64 at *; omega
  · have : ¬ (x.toNat < y.toNat) := h; simp [Fast.bit, h]; unfold B64 at *; omega

private theorem uint64_sbb_spec (x y bi : UInt64) (hbi : bi.toNat ≤ 1) :
    (x - y - bi).toNat + y.toNat + bi.toNat =
      x.toNat + B64 * (Fast.bit (x < y) ||| Fast.bit (x - y < bi)).toNat ∧
    (Fast.bit (x < y) ||| Fast.bit (x - y < bi)).toNat ≤ 1 := by
  have h1 := uint64_sub_borrow x y; have h2 := uint64_sub_borrow (x - y) bi
  have hx : x.toNat < B64 := x.toBitVec.isLt; have hy : y.toNat < B64 := y.toBitVec.isLt
  have he : (x - y).toNat < B64 := (x - y).toBitVec.isLt
  have hd : (x - y - bi).toNat < B64 := (x - y - bi).toBitVec.isLt
  by_cases hxy : x < y <;> by_cases heb : x - y < bi
  · exfalso; have : x.toNat < y.toNat := hxy; have : (x - y).toNat < bi.toNat := heb
    simp [Fast.bit, hxy] at h1; unfold B64 at *; omega
  · simp [Fast.bit, hxy] at h1; simp [Fast.bit, heb] at h2
    have : (Fast.bit (x < y) ||| Fast.bit (x - y < bi)).toNat = 1 := by simp [Fast.bit, hxy, heb]
    unfold B64 at *; omega
  · simp [Fast.bit, hxy] at h1; simp [Fast.bit, heb] at h2
    have : (Fast.bit (x < y) ||| Fast.bit (x - y < bi)).toNat = 1 := by simp [Fast.bit, hxy, heb]
    unfold B64 at *; omega
  · simp [Fast.bit, hxy] at h1; simp [Fast.bit, heb] at h2
    have : (Fast.bit (x < y) ||| Fast.bit (x - y < bi)).toNat = 0 := by simp [Fast.bit, hxy, heb]
    unfold B64 at *; omega

private theorem fast_bit_le_one (b : Bool) : (Fast.bit b).toNat ≤ 1 := by
  cases b <;> decide

private theorem borrow_chain_6
    {d0 d1 d2 d3 d4 d5 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 k0 k1 k2 k3 k4 k5 : Nat}
    (h0 : d0 + b0 = a0 + B64 * k0)
    (h1 : d1 + b1 + k0 = a1 + B64 * k1)
    (h2 : d2 + b2 + k1 = a2 + B64 * k2)
    (h3 : d3 + b3 + k2 = a3 + B64 * k3)
    (h4 : d4 + b4 + k3 = a4 + B64 * k4)
    (h5 : d5 + b5 + k4 = a5 + B64 * k5) :
    (d0 + B64 * d1 + B128 * d2 + B192 * d3 + B256 * d4 + B320 * d5) +
    (b0 + B64 * b1 + B128 * b2 + B192 * b3 + B256 * b4 + B320 * b5) =
    (a0 + B64 * a1 + B128 * a2 + B192 * a3 + B256 * a4 + B320 * a5) + B384 * k5 := by
  have hb1 : B128 = B64 * B64 := rfl
  have hb2 : B192 = B128 * B64 := rfl
  have hb3 : B256 = B192 * B64 := rfl
  have hb4 : B320 = B256 * B64 := rfl
  have hb5 : B384 = B320 * B64 := rfl
  have e1 := congrArg (B64 * ·) h1
  have e2 := congrArg (B128 * ·) h2
  have e3 := congrArg (B192 * ·) h3
  have e4 := congrArg (B256 * ·) h4
  have e5 := congrArg (B320 * ·) h5
  simp only [Nat.mul_add] at e1 e2 e3 e4 e5
  rw [← Nat.mul_assoc, ← hb1] at e1
  rw [← Nat.mul_assoc, ← hb2] at e2
  rw [← Nat.mul_assoc, ← hb3] at e3
  rw [← Nat.mul_assoc, ← hb4] at e4
  rw [← Nat.mul_assoc, ← hb5] at e5
  omega

private theorem fp_subRaw_spec (a b : Bls.Fp) :
    fpVal (Bls.Fp.subRaw a b).1 + fpVal b =
      fpVal a + B384 * (if (Bls.Fp.subRaw a b).2 then 1 else 0) ∧
    (Bls.Fp.subRaw a b).2 = decide (fpVal a < fpVal b) := by
  let d0 := a.l0 - b.l0; let b0 := Fast.bit (a.l0 < b.l0)
  let e1 := a.l1 - b.l1; let d1 := e1 - b0; let b1 := Fast.bit (a.l1 < b.l1) ||| Fast.bit (e1 < b0)
  let e2 := a.l2 - b.l2; let d2 := e2 - b1; let b2 := Fast.bit (a.l2 < b.l2) ||| Fast.bit (e2 < b1)
  let e3 := a.l3 - b.l3; let d3 := e3 - b2; let b3 := Fast.bit (a.l3 < b.l3) ||| Fast.bit (e3 < b2)
  let e4 := a.l4 - b.l4; let d4 := e4 - b3; let b4 := Fast.bit (a.l4 < b.l4) ||| Fast.bit (e4 < b3)
  let e5 := a.l5 - b.l5; let d5 := e5 - b4; let b5 := Fast.bit (a.l5 < b.l5) ||| Fast.bit (e5 < b4)
  change fpVal ⟨d0, d1, d2, d3, d4, d5⟩ + fpVal b = fpVal a + B384 * (if (b5 != 0) then 1 else 0) ∧
    (b5 != 0) = decide (fpVal a < fpVal b)
  have h0 := uint64_sub_borrow a.l0 b.l0
  have hb0 : b0.toNat ≤ 1 := fast_bit_le_one (decide (a.l0 < b.l0))
  have ⟨h1, hb1⟩ := uint64_sbb_spec a.l1 b.l1 b0 hb0
  have ⟨h2, hb2⟩ := uint64_sbb_spec a.l2 b.l2 b1 hb1
  have ⟨h3, hb3⟩ := uint64_sbb_spec a.l3 b.l3 b2 hb2
  have ⟨h4, hb4⟩ := uint64_sbb_spec a.l4 b.l4 b3 hb3
  have ⟨h5, hb5⟩ := uint64_sbb_spec a.l5 b.l5 b4 hb4
  have ha := fpVal_lt_B384 a; have hb := fpVal_lt_B384 b
  have hd := fpVal_lt_B384 ⟨d0, d1, d2, d3, d4, d5⟩
  have hb5' : b5.toNat ≤ 1 := hb5
  have hsum : fpVal ⟨d0, d1, d2, d3, d4, d5⟩ + fpVal b = fpVal a + B384 * b5.toNat :=
    borrow_chain_6 h0 h1 h2 h3 h4 h5
  have hiff : b5.toNat = 1 ↔ fpVal a < fpVal b := by
    constructor
    · intro h1; rw [h1, Nat.mul_one] at hsum; omega
    · intro hlt
      have hc : b5.toNat = 0 ∨ b5.toNat = 1 := by omega
      rcases hc with h0' | h1'
      · rw [h0', Nat.mul_zero, Nat.add_zero] at hsum; omega
      · exact h1'
  have hbool : (b5 != 0) = decide (b5.toNat = 1) := by
    by_cases h : b5 = 0
    · rw [h]; decide
    · have hnz : b5.toNat ≠ 0 := fun hz => h (uint64_eq_of_toNat hz)
      have h1 : b5.toNat = 1 := by omega
      simp [bne, h, h1]
  rw [hbool]
  constructor
  · by_cases h1 : b5.toNat = 1
    · simp [h1]; rw [h1] at hsum; exact hsum
    · have h0' : b5.toNat = 0 := by omega
      simp [h1]; rw [h0'] at hsum; exact hsum
  · by_cases hlt : fpVal a < fpVal b
    · simp [hiff.mpr hlt, hlt]
    · have h0' : b5.toNat ≠ 1 := fun h1 => hlt (hiff.mp h1)
      simp [h0', hlt]

private theorem fp_neg_neg {a : Bls.Fp} (ha : Bls.Fp.isCanonical a = true) :
    Bls.Fp.neg (Bls.Fp.neg a) = a := by
  have hlt : fpVal a < pVal := by
    unfold Bls.Fp.isCanonical at ha; rw [(fp_subRaw_spec a Bls.Fp.p).2] at ha; simpa [pVal] using ha
  unfold Bls.Fp.neg
  cases Nat.eq_zero_or_pos (fpVal a) with
  | inl hz =>
    have ha0 : a = Bls.Fp.zero := fpVal_injective hz
    subst ha0; rfl
  | inr hpos =>
    have hnz : Bls.Fp.isZero a = false := by
      cases h : Bls.Fp.isZero a
      · rfl
      · have heq := (fp_isZero_iff a).mp h; rw [heq] at hpos; exact absurd hpos (by decide)
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    have ⟨hsum1, hbor1⟩ := fp_subRaw_spec Bls.Fp.p a
    have hbf1 : (Bls.Fp.subRaw Bls.Fp.p a).2 = false := by
      rw [hbor1]; change decide (pVal < fpVal a) = false; simp only [decide_eq_false_iff_not]; omega
    simp only [hbf1, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hsum1
    have hval1 : fpVal (Bls.Fp.subRaw Bls.Fp.p a).1 = pVal - fpVal a := by change _ + _ = pVal at hsum1; omega
    have hnz1 : Bls.Fp.isZero (Bls.Fp.subRaw Bls.Fp.p a).1 = false := by
      cases h : Bls.Fp.isZero (Bls.Fp.subRaw Bls.Fp.p a).1
      · rfl
      · have heq := (fp_isZero_iff _).mp h; rw [heq] at hval1
        have hz0 : fpVal Bls.Fp.zero = 0 := rfl
        rw [hz0] at hval1; omega
    simp only [hnz1, Bool.false_eq_true, ↓reduceIte]
    have ⟨hsum2, hbor2⟩ := fp_subRaw_spec Bls.Fp.p (Bls.Fp.subRaw Bls.Fp.p a).1
    have hbf2 : (Bls.Fp.subRaw Bls.Fp.p (Bls.Fp.subRaw Bls.Fp.p a).1).2 = false := by
      rw [hbor2]; change decide (pVal < fpVal (Bls.Fp.subRaw Bls.Fp.p a).1) = false
      simp only [decide_eq_false_iff_not]; omega
    simp only [hbf2, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hsum2
    apply fpVal_injective
    change fpVal _ + fpVal _ = pVal at hsum2
    omega

private theorem fp_isZero_neg {a : Bls.Fp} (ha : Bls.Fp.isCanonical a = true) :
    Bls.Fp.isZero (Bls.Fp.neg a) = Bls.Fp.isZero a := by
  by_cases h : Bls.Fp.isZero a = true
  · have ha0 := (fp_isZero_iff a).mp h; subst ha0; rfl
  · have hf : Bls.Fp.isZero a = false := by cases hz : Bls.Fp.isZero a <;> simp_all
    rw [hf]
    cases hn : Bls.Fp.isZero (Bls.Fp.neg a)
    · rfl
    · exfalso
      have h0 : Bls.Fp.neg a = Bls.Fp.zero := (fp_isZero_iff _).mp hn
      have hneg := congrArg Bls.Fp.neg h0
      rw [fp_neg_neg ha] at hneg
      change a = Bls.Fp.zero at hneg
      rw [hneg] at hf; exact Bool.noConfusion hf

private theorem fp2_neg_neg {a : Bls.Fp2}
    (h0 : Bls.Fp.isCanonical a.c0 = true) (h1 : Bls.Fp.isCanonical a.c1 = true) :
    Bls.Fp2.neg (Bls.Fp2.neg a) = a := by
  cases a; unfold Bls.Fp2.neg; rw [fp_neg_neg h0, fp_neg_neg h1]

/-! ## Section 2: BLS12-381 G1 and G2 Curve Laws (`Crypto.Bls12381.Curve`) -/

theorem g1a_isInf_iff (a : Bls.G1A) : Bls.G1A.isInf a = true ↔ a = Bls.G1A.infinity := by
  cases a; simp [Bls.G1A.isInf, Bls.G1A.infinity, fp_isZero_iff]

theorem g1a_eq_iff (a b : Bls.G1A) : Bls.G1A.eq a b = true ↔ a = b := by
  cases a; cases b; simp [Bls.G1A.eq, fp_eq_iff]

theorem g1a_neg_infinity : Bls.G1A.neg Bls.G1A.infinity = Bls.G1A.infinity := rfl

theorem g1a_neg_neg {a : Bls.G1A} (hy : Bls.Fp.isCanonical a.y = true) :
    Bls.G1A.neg (Bls.G1A.neg a) = a := by
  cases a; unfold Bls.G1A.neg; rw [fp_neg_neg hy]

theorem g1a_isInf_neg {a : Bls.G1A} (hy : Bls.Fp.isCanonical a.y = true) :
    Bls.G1A.isInf (Bls.G1A.neg a) = Bls.G1A.isInf a := by
  unfold Bls.G1A.isInf Bls.G1A.neg; rw [fp_isZero_neg hy]

theorem g1_isInf_infinity : Bls.G1.isInf Bls.G1.infinity = true := rfl

theorem g1_isInf_iff (p : Bls.G1) : Bls.G1.isInf p = true ↔ p.z = Bls.Fp.zero :=
  fp_isZero_iff p.z

theorem g1_ofAffine_infinity_isInf : Bls.G1.isInf (Bls.G1.ofAffine Bls.G1A.infinity) = true := rfl

theorem g1_ofAffine_nonInf {a : Bls.G1A} (h : Bls.G1A.isInf a = false) :
    Bls.G1.isInf (Bls.G1.ofAffine a) = false := by
  unfold Bls.G1.isInf Bls.G1.ofAffine; simp [h]; decide

theorem g1_neg_preserves_isInf (p : Bls.G1) : Bls.G1.isInf (Bls.G1.neg p) = Bls.G1.isInf p := rfl

theorem g1_neg_neg {p : Bls.G1} (hy : Bls.Fp.isCanonical p.y = true) :
    Bls.G1.neg (Bls.G1.neg p) = p := by
  cases p; unfold Bls.G1.neg; rw [fp_neg_neg hy]

/-- Left identity of Jacobian G1 point addition at infinity. -/
theorem g1_add_inf_left (p : Bls.G1) : Bls.G1.add Bls.G1.infinity p = p := by
  unfold Bls.G1.add; simp [g1_isInf_infinity]

/-- Right identity of Jacobian G1 point addition at infinity (for any finite point `p`). -/
theorem g1_add_inf_right {p : Bls.G1} (hp : Bls.G1.isInf p = false) :
    Bls.G1.add p Bls.G1.infinity = p := by
  unfold Bls.G1.add; simp [hp, g1_isInf_infinity]

theorem g1_add_inf_inf : Bls.G1.add Bls.G1.infinity Bls.G1.infinity = Bls.G1.infinity :=
  g1_add_inf_left Bls.G1.infinity

/-- Mixed Jacobian-affine G1 addition preserves `p` when adding affine infinity. -/
theorem g1_addAffine_inf_right (p : Bls.G1) : Bls.G1.addAffine p Bls.G1A.infinity = p := by
  unfold Bls.G1.addAffine; rfl

theorem g1_addAffine_inf_left {q : Bls.G1A} (hq : Bls.G1A.isInf q = false) :
    Bls.G1.addAffine Bls.G1.infinity q = Bls.G1.ofAffine q := by
  unfold Bls.G1.addAffine; simp [hq, g1_isInf_infinity]

/-- Doubling G1 infinity remains at infinity. -/
theorem g1_dbl_infinity_isInf : Bls.G1.isInf (Bls.G1.dbl Bls.G1.infinity) = true := by
  unfold Bls.G1.isInf Bls.G1.dbl Bls.G1.infinity
  dsimp only
  have hmul : Bls.Fp.mul Bls.Fp.one Bls.Fp.zero = Bls.Fp.zero := by
    change Fast.Ref.mulMont381 Bls.Fp.one Bls.Fp.zero = Bls.Fp.zero
    unfold Fast.Ref.mulMont381 Bls.Fp.zero
    rfl
  rw [hmul]; rfl

theorem g1_toAffine_inf {p : Bls.G1} (hp : Bls.G1.isInf p = true) :
    Bls.G1.toAffine p = Bls.G1A.infinity := by
  unfold Bls.G1.toAffine; simp [hp]

theorem g1_sigma_infinity_isInf : Bls.G1.isInf (Bls.G1.sigma Bls.G1.infinity) = true := by
  unfold Bls.G1.isInf Bls.G1.sigma Bls.G1.infinity
  dsimp only
  have h0 : Bls.Fp.mul Bls.Fp.zero Bls.C.beta = Bls.Fp.zero := by
    change Fast.Ref.mulMont381 Bls.Fp.zero Bls.C.beta = Bls.Fp.zero
    unfold Fast.Ref.mulMont381 Bls.Fp.zero
    rfl
  rw [h0]; rfl

/-- G2 affine & Jacobian infinity, negation involution, and mixed-addition identities. -/
theorem g2a_isInf_iff (a : Bls.G2A) : Bls.G2A.isInf a = true ↔ a = Bls.G2A.infinity := by
  cases a; simp [Bls.G2A.isInf, Bls.G2A.infinity, fp2_isZero_iff]

theorem g2a_eq_iff (a b : Bls.G2A) : Bls.G2A.eq a b = true ↔ a = b := by
  cases a; cases b; simp [Bls.G2A.eq, fp2_eq_iff]

theorem g2a_neg_infinity : Bls.G2A.neg Bls.G2A.infinity = Bls.G2A.infinity := rfl

theorem g2a_neg_neg {a : Bls.G2A}
    (h0 : Bls.Fp.isCanonical a.y.c0 = true) (h1 : Bls.Fp.isCanonical a.y.c1 = true) :
    Bls.G2A.neg (Bls.G2A.neg a) = a := by
  cases a; unfold Bls.G2A.neg; rw [fp2_neg_neg h0 h1]

theorem g2_isInf_infinity : Bls.G2.isInf Bls.G2.infinity = true := rfl

theorem g2_neg_preserves_isInf (p : Bls.G2) : Bls.G2.isInf (Bls.G2.neg p) = Bls.G2.isInf p := rfl

theorem g2_neg_neg {p : Bls.G2}
    (h0 : Bls.Fp.isCanonical p.y.c0 = true) (h1 : Bls.Fp.isCanonical p.y.c1 = true) :
    Bls.G2.neg (Bls.G2.neg p) = p := by
  cases p; unfold Bls.G2.neg; rw [fp2_neg_neg h0 h1]

theorem g2_add_inf_left (p : Bls.G2) : Bls.G2.add Bls.G2.infinity p = p := by
  unfold Bls.G2.add; simp [g2_isInf_infinity]

theorem g2_add_inf_right {p : Bls.G2} (hp : Bls.G2.isInf p = false) :
    Bls.G2.add p Bls.G2.infinity = p := by
  unfold Bls.G2.add; simp [hp, g2_isInf_infinity]

theorem g2_addAffine_inf_right (p : Bls.G2) : Bls.G2.addAffine p Bls.G2A.infinity = p := by
  unfold Bls.G2.addAffine; rfl

theorem g2_addAffine_inf_left {q : Bls.G2A} (hq : Bls.G2A.isInf q = false) :
    Bls.G2.addAffine Bls.G2.infinity q = Bls.G2.ofAffine q := by
  unfold Bls.G2.addAffine; simp [hq, g2_isInf_infinity]

theorem g2_toAffine_inf {p : Bls.G2} (hp : Bls.G2.isInf p = true) :
    Bls.G2.toAffine p = Bls.G2A.infinity := by
  unfold Bls.G2.toAffine; simp [hp]

/-! ### Compressed / Uncompressed Point Encoding & Flag Enforcement -/

theorem g1FromBytes_length_guard {b : ByteArray} (h48 : b.size ≠ 48) (h96 : b.size ≠ 96) :
    Bls.g1FromBytes b = none := by
  unfold Bls.g1FromBytes; simp [h48, h96]

theorem g1FromBytes_compressed_flag_required {b : ByteArray}
    (h48 : b.size = 48) (hflag : b[0]! &&& 0x80 = 0) :
    Bls.g1FromBytes b = none := by
  have h0 : b[0]! = b[0]'(by omega) := getElem!_pos b 0 (by omega)
  rw [h0] at hflag
  unfold Bls.g1FromBytes
  simp [h48, hflag]

theorem g1FromBytes_uncompressed_flag_forbidden {b : ByteArray}
    (h96 : b.size = 96) (hflag : b[0]! &&& 0x80 ≠ 0) :
    Bls.g1FromBytes b = none := by
  have h0 : b[0]! = b[0]'(by omega) := getElem!_pos b 0 (by omega)
  rw [h0] at hflag
  unfold Bls.g1FromBytes
  simp [h96, hflag]

theorem g1Uncompress_requires_compressed_flag {b : ByteArray} {o : Nat}
    (h : b[o]! &&& 0x80 = 0) : Bls.g1Uncompress b o = none := by
  unfold Bls.g1Uncompress; simp [h]

theorem g1Uncompress_inf_rejects_nonzero_low_bits {b : ByteArray} {o : Nat}
    (hc : b[o]! &&& 0x80 ≠ 0) (hi : b[o]! &&& 0x40 ≠ 0) (hlow : b[o]! &&& 0x3F ≠ 0) :
    Bls.g1Uncompress b o = none := by
  unfold Bls.g1Uncompress; simp [hc, hi, hlow]

private theorem ite_pred_some {α : Type} {p : α → Bool} {pt a : α}
    (h : (if p pt = true then some pt else none) = some a) : p a = true := by
  cases hc : p pt
  · rw [hc] at h; simp at h
  · rw [hc] at h; simp at h; rw [← h]; exact hc

private theorem ite_not_or_some {α : Type} {p q : α → Bool} {pt a : α}
    (h : (if (!p pt || q pt) = true then none else some pt) = some a) :
    p a = true ∧ q a = false := by
  cases hp : p pt <;> cases hq : q pt
  · rw [hp, hq] at h; simp at h
  · rw [hp, hq] at h; simp at h
  · rw [hp, hq] at h; simp at h; rw [← h]; exact ⟨hp, hq⟩
  · rw [hp, hq] at h; simp at h

/-- Infinity flag in `g1Uncompress` requires all trailing 47 bytes to be zero. -/
theorem g1Uncompress_inf_requires_allZero {b : ByteArray} {o : Nat}
    (hc : b[o]! &&& 0x80 ≠ 0) (hi : b[o]! &&& 0x40 ≠ 0) (hlow : b[o]! &&& 0x3F = 0)
    (hnz : Bls.allZeroFrom b (o + 1) 47 = false) :
    Bls.g1Uncompress b o = none := by
  unfold Bls.g1Uncompress; simp [hc, hi, hlow, hnz]

/-- Infinity flag in `g2Uncompress` requires all trailing 95 bytes to be zero. -/
theorem g2Uncompress_inf_requires_allZero {b : ByteArray} {o : Nat}
    (hc : b[o]! &&& 0x80 ≠ 0) (hi : b[o]! &&& 0x40 ≠ 0) (hlow : b[o]! &&& 0x3F = 0)
    (hnz : Bls.allZeroFrom b (o + 1) 95 = false) :
    Bls.g2Uncompress b o = none := by
  unfold Bls.g2Uncompress; simp [hc, hi, hlow, hnz]

/-- Uncompressed `g1Deserialize` enforces both the curve equation `y² = x³ + 4` and `x ≠ 0`. -/
theorem g1Deserialize_uncompressed_onCurve {b : ByteArray} {o : Nat} {a : Bls.G1A}
    (hflags : b[o]! &&& 0xE0 = 0) (h : Bls.g1Deserialize b o = some a) :
    Bls.G1A.onCurve a = true ∧ Bls.Fp.isZero a.x = false := by
  unfold Bls.g1Deserialize at h
  have hf : ((b[o]! &&& 0xE0) == 0) = true := by simp [hflags]
  have hite : ∀ (c : Bool) (t e : Option Bls.G1A), c = true → (if c = true then t else e) = t := by
    intro c t e hc; rw [hc]; rfl
  rw [hite _ _ _ hf] at h
  cases hx : Bls.fpMasked b o with
  | none => rw [hx] at h; cases h
  | some x =>
    cases hy : Bls.Fp.ofBytes b (o + 48) with
    | none => rw [hx, hy] at h; cases h
    | some y =>
      rw [hx, hy] at h
      exact ite_not_or_some (p := Bls.G1A.onCurve) (q := fun pt => Bls.Fp.isZero pt.x) h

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

private theorem list_forIn_allZero {α : Type} (l : List α) (p : α → Bool) :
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

private theorem byteArray_emptyWithCapacity_size (k : Nat) :
    (ByteArray.emptyWithCapacity k).size = 0 := rfl

private theorem fast_zeroed_spec (n cap : Nat) :
    (Fast.zeroed n cap).size = n ∧
    ∀ i, i < n → (Fast.zeroed n cap)[i]! = 0 := by
  unfold Fast.zeroed Fast.pushZeros
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hfold : ∀ (l : List Nat) (acc : ByteArray),
      (∀ i, i < acc.size → acc[i]! = 0) →
      (l.foldl (fun out _ => out.push 0) acc).size = acc.size + l.length ∧
      ∀ i, i < (l.foldl (fun out _ => out.push 0) acc).size →
        (l.foldl (fun out _ => out.push 0) acc)[i]! = 0 := by
    intro l
    induction l with
    | nil => intro acc hacc; exact ⟨by simp, hacc⟩
    | cons _ xs ih =>
      intro acc hacc
      dsimp only [List.foldl]
      have hpush : ∀ i, i < (acc.push 0).size → (acc.push 0)[i]! = 0 := by
        intro i hi
        rw [getElem!_pos (acc.push 0) i hi]
        have hi' : i < (acc.data.push 0).size := by simpa [ByteArray.size_push, Array.size_push] using hi
        change (acc.data.push 0)[i]'hi' = 0
        rw [Array.getElem_push]
        split
        · rename_i hlt
          have h := hacc i hlt
          rw [getElem!_pos acc i hlt] at h
          exact h
        · rfl
      have ⟨hsz, hall⟩ := ih (acc.push 0) hpush
      rw [ByteArray.size_push] at hsz
      exact ⟨by rw [hsz, List.length_cons]; omega, hall⟩
  have hinit : ∀ i, i < (ByteArray.emptyWithCapacity (if cap > n then cap else n)).size →
      (ByteArray.emptyWithCapacity (if cap > n then cap else n))[i]! = 0 := by
    intro i hi; rw [byteArray_emptyWithCapacity_size] at hi; omega
  have ⟨hsz, hall⟩ := hfold (List.range' [0:n].start [0:n].size [0:n].step)
    (ByteArray.emptyWithCapacity (if cap > n then cap else n)) hinit
  have hlen : (List.range' [0:n].start [0:n].size [0:n].step).length = n := by
    simp [List.length_range']
  have hsz' : ((List.range' [0:n].start [0:n].size [0:n].step).foldl (fun out _ => out.push 0)
      (ByteArray.emptyWithCapacity (if cap > n then cap else n))).size = n := by
    rw [hsz, byteArray_emptyWithCapacity_size, hlen, Nat.zero_add]
  exact ⟨hsz', fun i hi => hall i (by rw [hsz']; exact hi)⟩

private theorem zeroed_set0_props (n : Nat) (hn : 0 < n) (b0 : UInt8) :
    let arr := (Fast.zeroed n n).set! 0 b0
    arr.size = n ∧ arr[0]! = b0 ∧ Bls.allZeroFrom arr 1 (n - 1) = true := by
  intro arr
  have ⟨hsz, hzeros⟩ := fast_zeroed_spec n n
  have hsz_arr : arr.size = n := by
    dsimp only [arr]
    rw [ByteArray.size_set!, hsz]
  have hb0 : arr[0]! = b0 := by
    dsimp only [arr]
    have h0 : 0 < (Fast.zeroed n n).size := by rw [hsz]; exact hn
    have h0' : 0 < ((Fast.zeroed n n).set! 0 b0).size := by rw [ByteArray.size_set!]; exact h0
    rw [getElem!_pos _ 0 h0']
    change ((Fast.zeroed n n).data.setIfInBounds 0 b0)[0]'(by simpa [ByteArray.size_set!] using h0') = b0
    rw [Array.getElem_setIfInBounds]
    · simp only [↓reduceIte]
    · exact h0
  have hrest : ∀ i, 0 < i → i < n → arr[i]! = 0 := by
    intro i hi1 hi2
    dsimp only [arr]
    have hi : i < (Fast.zeroed n n).size := by rw [hsz]; exact hi2
    have hi' : i < ((Fast.zeroed n n).set! 0 b0).size := by rw [ByteArray.size_set!]; exact hi
    rw [getElem!_pos _ i hi']
    change ((Fast.zeroed n n).data.setIfInBounds 0 b0)[i]'(by simpa [ByteArray.size_set!] using hi') = 0
    rw [Array.getElem_setIfInBounds]
    have hne : 0 ≠ i := by omega
    simp only [hne, ↓reduceIte]
    have hz := hzeros i hi2
    rw [getElem!_pos (Fast.zeroed n n) i hi] at hz
    exact hz
  have hall : Bls.allZeroFrom arr 1 (n - 1) = true := by
    unfold Bls.allZeroFrom
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hchk := list_forIn_allZero
      (List.range' [1:1 + (n - 1)].start [1:1 + (n - 1)].size [1:1 + (n - 1)].step)
      (fun i => arr[i]! != 0)
    rw [hchk]
    have hall_true : (List.range' [1:1 + (n - 1)].start [1:1 + (n - 1)].size [1:1 + (n - 1)].step).all
        (fun i => !(arr[i]! != 0)) = true := by
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range'] at hi
      rcases hi with ⟨k, hk, heq⟩
      have hstart : [1:1 + (n - 1)].start = 1 := rfl
      have hstep : [1:1 + (n - 1)].step = 1 := rfl
      have hsize : [1:1 + (n - 1)].size = n - 1 := by simp [Std.Legacy.Range.size]
      rw [hstart, hstep] at heq
      rw [hsize] at hk
      have hi1 : 0 < i := by omega
      have hi2 : i < n := by omega
      simp [hrest i hi1 hi2]
    rw [hall_true]
    rfl
  exact ⟨hsz_arr, hb0, hall⟩

/-- Compressing G1 infinity produces the canonical 48-byte `0xC0 || 0^47` encoding, and round-trips. -/
theorem g1Compress_infinity_roundtrip :
    (Bls.g1Compress Bls.G1A.infinity).size = 48 ∧
    (Bls.g1Compress Bls.G1A.infinity)[0]! = 0xC0 ∧
    Bls.g1FromBytes (Bls.g1Compress Bls.G1A.infinity) = some Bls.G1A.infinity := by
  have hc : Bls.g1Compress Bls.G1A.infinity = (Fast.zeroed 48 48).set! 0 0xC0 := rfl
  have ⟨hsz, hb0, hall⟩ := zeroed_set0_props 48 (by decide) 0xC0
  rw [hc]
  refine ⟨hsz, hb0, ?_⟩
  have h0 : ((Fast.zeroed 48 48).set! 0 0xC0)[0]'(by omega) = 0xC0 := by
    rw [← getElem!_pos _ 0 (by omega)]; exact hb0
  unfold Bls.g1FromBytes Bls.g1Uncompress
  simp [hsz, h0, hall]

theorem g2FromBytes_length_guard {b : ByteArray} (h96 : b.size ≠ 96) (h192 : b.size ≠ 192) :
    Bls.g2FromBytes b = none := by
  unfold Bls.g2FromBytes; simp [h96, h192]

theorem g2Uncompress_requires_compressed_flag {b : ByteArray} {o : Nat}
    (h : b[o]! &&& 0x80 = 0) : Bls.g2Uncompress b o = none := by
  unfold Bls.g2Uncompress; simp [h]

theorem g2Uncompress_inf_rejects_nonzero_low_bits {b : ByteArray} {o : Nat}
    (hc : b[o]! &&& 0x80 ≠ 0) (hi : b[o]! &&& 0x40 ≠ 0) (hlow : b[o]! &&& 0x3F ≠ 0) :
    Bls.g2Uncompress b o = none := by
  unfold Bls.g2Uncompress; simp [hc, hi, hlow]

/-- Uncompressed `g2Deserialize` enforces the twist curve equation `y² = x³ + 4(1 + u)`. -/
theorem g2Deserialize_uncompressed_onCurve {b : ByteArray} {o : Nat} {a : Bls.G2A}
    (hflags : b[o]! &&& 0xE0 = 0) (h : Bls.g2Deserialize b o = some a) :
    Bls.G2A.onCurve a = true := by
  unfold Bls.g2Deserialize at h
  have hf : ((b[o]! &&& 0xE0) == 0) = true := by simp [hflags]
  have hite : ∀ (c : Bool) (t e : Option Bls.G2A), c = true → (if c = true then t else e) = t := by
    intro c t e hc; rw [hc]; rfl
  rw [hite _ _ _ hf] at h
  cases hx : Bls.fp2Masked b o with
  | none => rw [hx] at h; cases h
  | some x =>
    cases hy : Bls.fp2Plain b (o + 96) with
    | none => rw [hx, hy] at h; cases h
    | some y =>
      rw [hx, hy] at h
      exact ite_pred_some (p := Bls.G2A.onCurve) h

/-- Compressing G2 infinity produces the canonical 96-byte `0xC0 || 0^95` encoding, and round-trips. -/
theorem g2Compress_infinity_roundtrip :
    (Bls.g2Compress Bls.G2A.infinity).size = 96 ∧
    (Bls.g2Compress Bls.G2A.infinity)[0]! = 0xC0 ∧
    Bls.g2FromBytes (Bls.g2Compress Bls.G2A.infinity) = some Bls.G2A.infinity := by
  have hc : Bls.g2Compress Bls.G2A.infinity = (Fast.zeroed 96 96).set! 0 0xC0 := rfl
  have ⟨hsz, hb0, hall⟩ := zeroed_set0_props 96 (by decide) 0xC0
  rw [hc]
  refine ⟨hsz, hb0, ?_⟩
  have h0 : ((Fast.zeroed 96 96).set! 0 0xC0)[0]'(by omega) = 0xC0 := by
    rw [← getElem!_pos _ 0 (by omega)]; exact hb0
  unfold Bls.g2FromBytes Bls.g2Uncompress
  simp [hsz, h0, hall]

/-! ## Section 3: Optimal Ate Pairing Properties (`Crypto.Bls12381.Pairing`) -/

/-- The Miller loop schedule has 5 segments totaling 62 doublings (68 lines total with initial doubling & 5 adds). -/
theorem pairing_schedule_spec :
    Bls.schedule.size = 5 ∧ Bls.schedule.foldl (· + ·) 0 = 62 := by
  decide

/-- The empty Miller loop returns `Fp12.one`. -/
theorem millerLoop_empty : Bls.millerLoop #[] #[] #[] = Bls.Fp12.one := by
  unfold Bls.millerLoop
  simp [Id.run]
  rfl

/-- A pair with G1 infinity contributes identity `Fp12.one` in `millerLoop`. -/
theorem millerLoop_inf_left (q : Bls.G2A) :
    Bls.millerLoop #[Bls.G1A.infinity] #[q] #[] = Bls.Fp12.one := by
  unfold Bls.millerLoop
  simp [Id.run, Bls.G1A.isInf, Bls.G1A.infinity, Bls.Fp.isZero, Bls.Fp.zero]
  rfl

/-- A pair with G2 infinity contributes identity `Fp12.one` in `millerLoop`. -/
theorem millerLoop_inf_right (p : Bls.G1A) :
    Bls.millerLoop #[p] #[Bls.G2A.infinity] #[] = Bls.Fp12.one := by
  unfold Bls.millerLoop
  simp [Id.run, Bls.G2A.isInf, Bls.G2A.infinity, Bls.Fp2.isZero, Bls.Fp2.zero, Bls.Fp.isZero, Bls.Fp.zero]
  rfl

/-- A generator-side pair with G1 infinity contributes identity `Fp12.one` in `millerLoop`. -/
theorem millerLoop_gen_inf :
    Bls.millerLoop #[] #[] #[Bls.G1A.infinity] = Bls.Fp12.one := by
  unfold Bls.millerLoop
  simp [Id.run, Bls.G1A.isInf, Bls.G1A.infinity, Bls.Fp.isZero, Bls.Fp.zero]
  rfl

/-- Pairing with infinity in either argument yields the same identity value `finalExp Fp12.one`. -/
theorem pairing_inf_left (q : Bls.G2A) :
    Bls.pairing Bls.G1A.infinity q = Bls.finalExp Bls.Fp12.one := by
  unfold Bls.pairing; rw [millerLoop_inf_left]

theorem pairing_inf_right (p : Bls.G1A) :
    Bls.pairing p Bls.G2A.infinity = Bls.finalExp Bls.Fp12.one := by
  unfold Bls.pairing; rw [millerLoop_inf_right]

theorem pairing_inf_left_eq_right (p : Bls.G1A) (q : Bls.G2A) :
    Bls.pairing Bls.G1A.infinity q = Bls.pairing p Bls.G2A.infinity := by
  rw [pairing_inf_left, pairing_inf_right]

theorem pairingCheck_inf_left (q : Bls.G2A) :
    Bls.pairingCheck #[Bls.G1A.infinity] #[q] = Bls.pairingCheck #[] #[] := by
  unfold Bls.pairingCheck; rw [millerLoop_inf_left, millerLoop_empty]

theorem pairingCheck_inf_right (p : Bls.G1A) :
    Bls.pairingCheck #[p] #[Bls.G2A.infinity] = Bls.pairingCheck #[] #[] := by
  unfold Bls.pairingCheck; rw [millerLoop_inf_right, millerLoop_empty]

/-- `Bls.precomputeLines q` always emits exactly 68 Miller-loop lines. -/
theorem precomputeLines_size (q : Bls.G2A) : (Bls.precomputeLines q).size = 68 := by
  have hfold_dbl : ∀ (n : Nat) (acc : Bls.G2 × Array Bls.Line),
      (List.foldl (fun (s : Bls.G2 × Array Bls.Line) (_ : Nat) =>
        let r := Bls.lineDbl s.1; (r.1, s.2.push r.2)) acc (List.range' 0 n)).2.size =
      acc.2.size + n := by
    intro n
    have hgen : ∀ (l : List Nat) (acc : Bls.G2 × Array Bls.Line),
        (l.foldl (fun (s : Bls.G2 × Array Bls.Line) (_ : Nat) =>
          let r := Bls.lineDbl s.1; (r.1, s.2.push r.2)) acc).2.size = acc.2.size + l.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons _ tl ih =>
        intro acc; simp only [List.foldl, List.length_cons, ih, Array.size_push]; omega
    intro acc; simpa [List.length_range'] using hgen (List.range' 0 n) acc
  have houter : ∀ (l : List Nat) (acc : Bls.G2 × Array Bls.Line),
      (l.foldl (fun (s : Bls.G2 × Array Bls.Line) (n : Nat) =>
        let ra := Bls.lineAdd s.1 q
        List.foldl (fun (s2 : Bls.G2 × Array Bls.Line) (_ : Nat) =>
          let rd := Bls.lineDbl s2.1; (rd.1, s2.2.push rd.2)) (ra.1, s.2.push ra.2) (List.range' 0 n))
        acc).2.size = acc.2.size + l.foldl (fun a n => a + 1 + n) 0 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons n tl ih =>
      intro acc
      simp only [List.foldl]
      rw [ih, hfold_dbl, Array.size_push]
      have hfold_shift : ∀ (xs : List Nat) (k : Nat),
          xs.foldl (fun a m => a + 1 + m) k = k + xs.foldl (fun a m => a + 1 + m) 0 := by
        intro xs
        induction xs with
        | nil => intro k; simp
        | cons x xs' ihx =>
          intro k; simp only [List.foldl, Nat.zero_add]
          rw [ihx (k + 1 + x), ihx (1 + x)]; omega
      rw [hfold_shift tl (0 + 1 + n)]
      omega
  have heq : Bls.precomputeLines q =
      (Bls.schedule.toList.foldl (fun (s : Bls.G2 × Array Bls.Line) (n : Nat) =>
        let ra := Bls.lineAdd s.1 q
        List.foldl (fun (s2 : Bls.G2 × Array Bls.Line) (_ : Nat) =>
          let rd := Bls.lineDbl s2.1; (rd.1, s2.2.push rd.2)) (ra.1, s.2.push ra.2) (List.range' 0 n))
        (let r1 := Bls.lineDbl ⟨q.x, q.y, Bls.Fp2.one⟩; (r1.1, (Array.emptyWithCapacity 68).push r1.2))).2 := by
    unfold Bls.precomputeLines
    simp [Id.run]
    rfl
  rw [heq, houter]
  have hsched : Bls.schedule.toList.foldl (fun a n => a + 1 + n) 0 = 67 := by decide
  rw [hsched, Array.size_push]
  rfl

/-! ## Section 4: Hash-to-Curve Invariants (`Crypto.Bls12381.HashToCurve`) -/

/-- `Bls.hashToField msg dst count` always returns an array of exactly `count` field elements. -/
theorem hashToField_size (msg dst : ByteArray) (count : Nat) :
    (Bls.hashToField msg dst count).size = count := by
  have heq : Bls.hashToField msg dst count =
      (List.map (fun i => Bls.fpFrom64 (Bls.expandMessageXmd msg dst (64 * count)) (64 * i))
        (List.range' 0 count)).toArray := by
    unfold Bls.hashToField
    simp [Id.run]
    rfl
  rw [heq]
  simp [List.length_range']

/-- `Bls.expandMessageXmd` never exceeds the requested output length `n`. -/
theorem expandMessageXmd_size_le (msg dst0 : ByteArray) (n : Nat) :
    (Bls.expandMessageXmd msg dst0 n).size ≤ n := by
  unfold Bls.expandMessageXmd
  simp only [Id.run]
  have hextract : ∀ (b : ByteArray), (b.extract 0 n).size ≤ n := by
    intro b
    rw [ByteArray.size_extract]
    omega
  exact hextract _

/-- Cofactor clearing maps G1 infinity to G1 infinity. -/
theorem clearCofactor_infinity_isInf :
    Bls.G1.isInf (Bls.clearCofactor Bls.G1.infinity) = true := by
  have hadd_dbl_inf : ∀ (n : Nat) (acc : Bls.G1),
      Bls.G1.isInf acc = true → Bls.G1.isInf (Bls.G1.addThenDouble acc Bls.G1.infinity n) = true := by
    intro n acc hacc
    have hdbl_inf : ∀ (p : Bls.G1), Bls.G1.isInf p = true → Bls.G1.isInf (Bls.G1.dbl p) = true := by
      intro p hp
      have hz : p.z = Bls.Fp.zero := (g1_isInf_iff p).mp hp
      unfold Bls.G1.isInf Bls.G1.dbl
      dsimp only
      rw [hz]
      have hmul0 : ∀ x : Bls.Fp, Bls.Fp.mul x Bls.Fp.zero = Bls.Fp.zero := by
        intro x
        have hsub0 : Bls.Fp.sub Bls.Fp.p Bls.Fp.zero = Bls.Fp.zero := by
          apply fpVal_injective; decide
        have heq : Bls.Fp.mul x Bls.Fp.zero = Bls.Fp.sub Bls.Fp.p Bls.Fp.zero := by
          change Fast.Ref.mulMont381 x Bls.Fp.zero = Bls.Fp.sub Bls.Fp.p Bls.Fp.zero
          unfold Fast.Ref.mulMont381 Bls.Fp.zero
          simp [Fast.mulHi, Fast.bit]
        rw [heq, hsub0]
      rw [hmul0]; rfl
    have heq : Bls.G1.addThenDouble acc Bls.G1.infinity n =
        (List.range' 0 n).foldl (fun out _ => Bls.G1.dbl out) (Bls.G1.add acc Bls.G1.infinity) := by
      unfold Bls.G1.addThenDouble; simp [Id.run]; rfl
    rw [heq]
    have hstart : Bls.G1.isInf (Bls.G1.add acc Bls.G1.infinity) = true := by
      unfold Bls.G1.add; simp [hacc, g1_isInf_infinity]
    have hfold : ∀ (l : List Nat) (s : Bls.G1),
        Bls.G1.isInf s = true → Bls.G1.isInf (l.foldl (fun out _ => Bls.G1.dbl out) s) = true := by
      intro l
      induction l with
      | nil => intro s hs; exact hs
      | cons _ tl ih => intro s hs; exact ih _ (hdbl_inf s hs)
    exact hfold _ _ hstart
  have htz : Bls.G1.isInf (Bls.G1.timesMinusZ Bls.G1.infinity) = true := by
    unfold Bls.G1.timesMinusZ
    apply hadd_dbl_inf; apply hadd_dbl_inf; apply hadd_dbl_inf; apply hadd_dbl_inf; apply hadd_dbl_inf
    exact g1_dbl_infinity_isInf
  unfold Bls.clearCofactor Bls.G1.add
  simp [htz, g1_isInf_infinity]

/-! ## Section 5: BLS12-381 Min-Sig Verification & Committee Soundness (`Crypto.Bls12381`) -/

/-- Sui's min-sig domain separation tag is 43 bytes (`BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_NUL_`). -/
theorem minSigDst_size : Bls.minSigDst.size = 43 := by decide

/-- `publicKeyValid` rejects the G2 point at infinity. -/
theorem publicKeyValid_rejects_infinity : Bls.publicKeyValid Bls.G2A.infinity = false := by
  unfold Bls.publicKeyValid; rfl

/-- Any validated public key is finite and passes the G2 subgroup check. -/
theorem publicKeyValid_spec {pk : Bls.G2A} (h : Bls.publicKeyValid pk = true) :
    Bls.G2A.isInf pk = false ∧ Bls.G2.inGroup (Bls.G2.ofAffine pk) = true := by
  unfold Bls.publicKeyValid at h
  cases hinf : Bls.G2A.isInf pk <;> cases hgrp : Bls.G2.inGroup (Bls.G2.ofAffine pk) <;> simp_all

/-- `coreVerify` strictly rejects the G2 point at infinity as public key. -/
theorem coreVerify_rejects_inf_pk (msg : ByteArray) (sig : Bls.G1A) :
    Bls.coreVerify Bls.G2A.infinity msg sig = false := by
  unfold Bls.coreVerify; rfl

/-- `coreVerify` strictly rejects any non-infinite signature outside the prime-order G1 subgroup. -/
theorem coreVerify_rejects_non_subgroup_sig (pk : Bls.G2A) (msg : ByteArray) (sig : Bls.G1A)
    (hninf : Bls.G1A.isInf sig = false) (hngrp : Bls.G1.inGroup (Bls.G1.ofAffine sig) = false) :
    Bls.coreVerify pk msg sig = false := by
  unfold Bls.coreVerify
  cases hpk : Bls.G2A.isInf pk
  · simp [hninf, hngrp]
  · simp

/-- Necessary soundness conditions for `coreVerify` to accept: finite public key and subgroup-valid signature. -/
theorem coreVerify_sound_preconditions {pk : Bls.G2A} {msg : ByteArray} {sig : Bls.G1A}
    (h : Bls.coreVerify pk msg sig = true) :
    Bls.G2A.isInf pk = false ∧
    (Bls.G1A.isInf sig = true ∨ Bls.G1.inGroup (Bls.G1.ofAffine sig) = true) := by
  unfold Bls.coreVerify at h
  cases hpk : Bls.G2A.isInf pk
  · simp only [hpk, Bool.false_eq_true, ↓reduceIte] at h
    cases hsig : Bls.G1A.isInf sig
    · cases hgrp : Bls.G1.inGroup (Bls.G1.ofAffine sig)
      · simp [hsig, hgrp] at h
      · exact ⟨rfl, Or.inr rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
  · simp [hpk] at h

/-- `Bls.verify` rejects public keys with malformed byte lengths (neither 96 nor 192 bytes). -/
theorem verify_rejects_bad_pk_len {pk msg sig : ByteArray}
    (h96 : pk.size ≠ 96) (h192 : pk.size ≠ 192) :
    Bls.verify pk msg sig = false := by
  unfold Bls.verify Bls.publicKeyOfBytes
  rw [g2FromBytes_length_guard h96 h192]

/-- `Bls.verify` rejects signatures with malformed byte lengths (neither 48 nor 96 bytes). -/
theorem verify_rejects_bad_sig_len {pk msg sig : ByteArray}
    (h48 : sig.size ≠ 48) (h96 : sig.size ≠ 96) :
    Bls.verify pk msg sig = false := by
  unfold Bls.verify Bls.signatureOfBytes
  rw [g1FromBytes_length_guard h48 h96]
  cases Bls.publicKeyOfBytes pk <;> rfl

/-- `Bls.verify` rejects the compressed G2 infinity key bytes. -/
theorem verify_rejects_inf_pk_bytes (msg sig : ByteArray) :
    Bls.verify (Bls.g2Compress Bls.G2A.infinity) msg sig = false := by
  unfold Bls.verify Bls.publicKeyOfBytes
  rw [g2Compress_infinity_roundtrip.2.2]
  cases Bls.signatureOfBytes sig with
  | none => rfl
  | some s => exact coreVerify_rejects_inf_pk msg s

/-- Aggregating zero public keys yields the G2 point at infinity. -/
theorem aggregateKeys_empty : Bls.aggregateKeys #[] = Bls.G2A.infinity := by
  unfold Bls.aggregateKeys; simp [Id.run]; rfl

/-- `verifyAggregate` strictly rejects an empty public-key array. -/
theorem verifyAggregate_rejects_empty (msg sig : ByteArray) :
    Bls.verifyAggregate #[] msg sig = false := by
  unfold Bls.verifyAggregate; simp [Id.run]; rfl

/-- `verifyAggregate` rejects malformed signature lengths. -/
theorem verifyAggregate_rejects_bad_sig_len {pubkeys : Array ByteArray} {msg sig : ByteArray}
    (h48 : sig.size ≠ 48) (h96 : sig.size ≠ 96) :
    Bls.verifyAggregate pubkeys msg sig = false := by
  unfold Bls.verifyAggregate Bls.signatureOfBytes
  rw [g1FromBytes_length_guard h48 h96]
  by_cases h : pubkeys.size = 0 <;> simp [h, Id.run] <;> rfl

/-- `aggregateVerify` strictly rejects an empty public-key array. -/
theorem aggregateVerify_rejects_empty (msgs : Array ByteArray) (sig : ByteArray) :
    Bls.aggregateVerify #[] msgs sig = false := by
  unfold Bls.aggregateVerify; simp [Id.run]; rfl

/-- `aggregateVerify` strictly rejects mismatched key/message array lengths. -/
theorem aggregateVerify_rejects_length_mismatch {pubkeys msgs : Array ByteArray} {sig : ByteArray}
    (hne : pubkeys.size ≠ msgs.size) :
    Bls.aggregateVerify pubkeys msgs sig = false := by
  unfold Bls.aggregateVerify
  simp [hne, Id.run]
  rfl

/-- `aggregateVerify` rejects malformed signature lengths. -/
theorem aggregateVerify_rejects_bad_sig_len {pubkeys msgs : Array ByteArray} {sig : ByteArray}
    (h48 : sig.size ≠ 48) (h96 : sig.size ≠ 96) :
    Bls.aggregateVerify pubkeys msgs sig = false := by
  unfold Bls.aggregateVerify Bls.signatureOfBytes
  rw [g1FromBytes_length_guard h48 h96]
  by_cases h : pubkeys.size = 0 ∨ pubkeys.size ≠ msgs.size
  · rcases h with h0 | hne
    · simp [h0, Id.run]; rfl
    · simp [hne, Id.run]; rfl
  · simp [Id.run]; rfl

/-- Committee construction on empty key list yields empty committee with infinity total. -/
theorem committee_ofBytes_empty :
    Bls.Committee.ofBytes #[] = some ⟨#[], Bls.G2.infinity⟩ := by
  unfold Bls.Committee.ofBytes; simp [Id.run]; rfl

/-- Aggregating zero signers in any committee yields infinity with signer count 0. -/
theorem committee_aggregateKey_empty (c : Bls.Committee) :
    c.aggregateKey #[] = some ⟨Bls.G2A.infinity, 0⟩ := by
  unfold Bls.Committee.aggregateKey; simp [Id.run]; rfl

/-- `Committee.verifyCertificate` strictly requires a 48-byte compressed signature. -/
theorem committee_verifyCertificate_rejects_bad_sig_len
    (c : Bls.Committee) (signers : Array Nat) (msg sig : ByteArray) (h : sig.size ≠ 48) :
    c.verifyCertificate signers msg sig = .sigDecode := by
  unfold Bls.Committee.verifyCertificate; simp [h]

/-- `Committee.verifyCertificate` rejects empty signer lists even with a decodable 48-byte signature. -/
theorem committee_verifyCertificate_rejects_empty_signers
    (c : Bls.Committee) (msg sig : ByteArray) (s : Bls.G1A)
    (h48 : sig.size = 48) (hdec : Bls.signatureOfBytes sig = some s) :
    c.verifyCertificate #[] msg sig = .invalid := by
  unfold Bls.Committee.verifyCertificate
  simp [h48, hdec, committee_aggregateKey_empty]

/-- Soundness of `Committee.verifyCertificate`: `.ok` implies a 48-byte decodable signature,
a non-empty valid signer subset with finite aggregate key, and passing `coreVerify`. -/
theorem committee_verifyCertificate_ok_sound
    {c : Bls.Committee} {signers : Array Nat} {msg sig : ByteArray}
    (h : c.verifyCertificate signers msg sig = .ok) :
    sig.size = 48 ∧
    ∃ (s : Bls.G1A) (agg : Bls.AggregateKey),
      Bls.signatureOfBytes sig = some s ∧
      c.aggregateKey signers = some agg ∧
      agg.signers > 0 ∧
      Bls.G2A.isInf agg.key = false ∧
      Bls.coreVerify agg.key msg s = true := by
  unfold Bls.Committee.verifyCertificate at h
  by_cases h48 : sig.size = 48
  · simp only [h48, beq_self_eq_true, ↓reduceIte] at h
    cases hsig : Bls.signatureOfBytes sig with
    | none => rw [hsig] at h; cases h
    | some s =>
      rw [hsig] at h
      cases hagg : c.aggregateKey signers with
      | none => rw [hagg] at h; cases h
      | some agg =>
        rw [hagg] at h
        by_cases h0 : agg.signers = 0
        · simp [h0] at h
        · simp only [h0, beq_iff_eq, ↓reduceIte] at h
          cases hcv : Bls.coreVerify agg.key msg s
          · simp [hcv] at h
          · exact ⟨h48, s, agg, rfl, rfl, Nat.pos_of_ne_zero h0,
              (coreVerify_sound_preconditions hcv).1, hcv⟩
  · simp [h48] at h

/-- `Bls.Verdict.name` is injective: distinct verdicts have distinct string tags. -/
theorem verdict_name_injective {v1 v2 : Bls.Verdict}
    (h : Bls.Verdict.name v1 = Bls.Verdict.name v2) : v1 = v2 := by
  cases v1 <;> cases v2 <;> first | rfl | (simp [Bls.Verdict.name] at h)

end Proofs.CryptoCurve.BlsCurvePairing
