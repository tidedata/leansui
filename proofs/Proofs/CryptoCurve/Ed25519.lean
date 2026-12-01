import Proofs.Prelude
import Crypto.Ed25519
import Crypto.Ed25519Zip215

/-!
# Formal Verification of Ed25519 (RFC 8032 Strict) & Ed25519Zip215 (Sui ZIP-215)

Verifies `Crypto.Ed25519` and `Crypto.Ed25519Zip215`:
- **Field `GF(2^255 - 19)` (`Fe`)**: 10-limb radix `2^26` wrap-around constant (`2^260 ≡ 608 (mod p)`),
  subtraction offset multiple of `p` preventing underflow, `Fe.carry` limb bounds & exact value
  preservation modulo `p`, `Fe.add` commutativity, `Fe.mul` commutativity, `Fe.sq = Fe.mul a a`,
  `Fe.neg` involution mod `p`, `Fe.fromBytes` bit-255 clearing & `< 2^26` limb invariant,
  `Fe.toBytes` exact 32-byte length.
- **Twisted Edwards Curve (`Point`)**: neutral element `(0, 1, 1, 0)`, negation involution mod `p`,
  `Point.encode` 32-byte guarantee, `Point.decode` & `Point.isOnCurve` strict 32-byte length guard,
  `Point.table` size 16 & `table[0] = identity`, `nibble < 16`.
- **Canonical Scalar `S < L` Non-Malleability**: exact 256-bit `geL` specification (`geL = true ↔ val ≥ L`),
  `scIsCanonical` exact characterization (`< L`), `words`/`scReduce`/`scMulAdd` 32-byte output,
  `scReduce` strict canonicality (`< L`), `expandSeed` RFC 8032 clamping invariants, `publicKey` 32-byte &
  `sign` 64-byte output, strict `Ed25519.verify` length + canonical `S < L` + non-small-order `A, R` enforcement.
- **Sui ZIP-215 (`Ed25519Zip215`)**: `verifyDecoded` / `verify` / `verifySlices` / `verifyBatch`
  exact length, canonical `S < L`, empty/mismatch batch (code 5), and per-item soundness invariants.
-/

namespace Proofs.CryptoCurve.Ed25519

-- ============================================================================
-- Local Helpers
-- ============================================================================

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

private theorem id_ite_true {α : Type} (c : Bool) (t e : Id α) (hc : c = true) :
    (if c = true then t else e).run = t.run := by rw [hc]; rfl

private theorem id_ite_false {α : Type} (c : Bool) (t e : Id α) (hc : c = false) :
    (if c = true then t else e).run = e.run := by rw [hc]; rfl

private theorem foldl_push_byte_size {α : Type} (f : α → UInt8) (l : List α) (b : ByteArray) :
    (l.foldl (fun acc x => acc.push (f x)) b).size = b.size + l.length := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, List.length_cons, ih, ByteArray.size_push]; omega

private theorem foldl_push_arr_size {α β : Type} (f : α → β) (l : List α) (a : Array β) :
    (l.foldl (fun acc x => acc.push (f x)) a).size = a.size + l.length := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, List.length_cons, ih, Array.size_push]; omega

private theorem uint64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

-- ============================================================================
-- Section 1: Field `GF(2^255 - 19)` (`Fe`) Arithmetic & Invariants
-- ============================================================================

/-- Field prime `p = 2^255 - 19`. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- Value of a 10-limb radix-`2^26` field element as a natural number. -/
def feVal (a : Ed25519.Fe) : Nat :=
  a.l0.toNat +
  2 ^ 26 * a.l1.toNat +
  2 ^ 52 * a.l2.toNat +
  2 ^ 78 * a.l3.toNat +
  2 ^ 104 * a.l4.toNat +
  2 ^ 130 * a.l5.toNat +
  2 ^ 156 * a.l6.toNat +
  2 ^ 182 * a.l7.toNat +
  2 ^ 208 * a.l8.toNat +
  2 ^ 234 * a.l9.toNat

/-- Every limb of `a` is strictly below `bound`. -/
def FeBounded (a : Ed25519.Fe) (bound : Nat) : Prop :=
  a.l0.toNat < bound ∧ a.l1.toNat < bound ∧ a.l2.toNat < bound ∧ a.l3.toNat < bound ∧ a.l4.toNat < bound ∧
  a.l5.toNat < bound ∧ a.l6.toNat < bound ∧ a.l7.toNat < bound ∧ a.l8.toNat < bound ∧ a.l9.toNat < bound

/-- The radix-`2^26` wrap-around constant: `2^260 ≡ 608 (mod 2^255 - 19)`. -/
theorem fe_wrap_mod : (2 ^ 255 * 2 ^ 5) % p25519 = 608 := by decide

/-- `p25519 = 2^255 - 19` satisfies `p ≡ 5 (mod 8)` (enabling RFC 8032 `pow22523` square root). -/
theorem p25519_mod_8 : p25519 % 8 = 5 := by decide

/-- The 10-limb subtraction offset in `Ed25519.Fe.sub` is an exact multiple of `2^255 - 19`
and every limb strictly exceeds `2^27`, preventing unsigned underflow. -/
theorem fe_sub_offset_spec :
    (0xbfffb2d + 2 ^ 26 * 0xbfffffd + 2 ^ 52 * 0xbfffffd + 2 ^ 78 * 0xbfffffd + 2 ^ 104 * 0xbfffffd +
     2 ^ 130 * 0xbfffffd + 2 ^ 156 * 0xbfffffd + 2 ^ 182 * 0xbfffffd + 2 ^ 208 * 0xbfffffd +
     2 ^ 234 * 0x81ffffd) % p25519 = 0 ∧
    2 ^ 27 < 0xbfffb2d ∧ 2 ^ 27 < 0xbfffffd ∧ 2 ^ 27 < 0x81ffffd := by
  decide

private theorem uint64_and_mask26_toNat (x : UInt64) :
    (x &&& Ed25519.Fe.mask26).toNat = x.toNat % 2 ^ 26 := by
  rw [UInt64.toNat_and]
  have hm : Ed25519.Fe.mask26.toNat = 2 ^ 26 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem uint64_and_mask26_lt (x : UInt64) :
    (x &&& Ed25519.Fe.mask26).toNat < 2 ^ 26 := by
  rw [uint64_and_mask26_toNat]; exact Nat.mod_lt _ (by decide)

private theorem uint64_shr26_toNat (x : UInt64) :
    (x >>> (26 : UInt64)).toNat = x.toNat / 2 ^ 26 := by
  rw [UInt64.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow x.toNat 26

/-- `Fe.carry` guarantees limbs `0, 2..9` are strictly `< 2^26`, and when inputs are `< 2^62`
limb `1` is strictly `< 2^26 + 2^22 < 2^27` (preserving the no-underflow bound). -/
theorem fe_carry_limbs_bounded {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : UInt64}
    (h0 : r0.toNat < 2 ^ 62) (h1 : r1.toNat < 2 ^ 62) (h2 : r2.toNat < 2 ^ 62)
    (h3 : r3.toNat < 2 ^ 62) (h4 : r4.toNat < 2 ^ 62) (h5 : r5.toNat < 2 ^ 62)
    (h6 : r6.toNat < 2 ^ 62) (h7 : r7.toNat < 2 ^ 62) (h8 : r8.toNat < 2 ^ 62)
    (h9 : r9.toNat < 2 ^ 62) :
    FeBounded (Ed25519.Fe.carry r0 r1 r2 r3 r4 r5 r6 r7 r8 r9) (2 ^ 27) := by
  unfold Ed25519.Fe.carry FeBounded
  dsimp only
  have ha : ∀ x : UInt64, (x &&& Ed25519.Fe.mask26).toNat < 2 ^ 27 := fun x =>
    Nat.lt_trans (uint64_and_mask26_lt x) (by decide)
  refine ⟨ha _, ?_, ha _, ha _, ha _, ha _, ha _, ha _, ha _, ha _⟩
  have hadd_lt : ∀ x y : UInt64, x.toNat < 2 ^ 62 → y.toNat < 2 ^ 63 →
      (x + (y >>> 26)).toNat < 2 ^ 63 := by
    intro x y hx hy
    rw [UInt64.toNat_add, uint64_shr26_toNat]
    have hs : x.toNat + y.toNat / 2 ^ 26 < 2 ^ 63 := by omega
    rw [Nat.mod_eq_of_lt (by omega)]; exact hs
  have hr1 : (r1 + (r0 >>> 26)).toNat < 2 ^ 63 := hadd_lt r1 r0 h1 (by omega)
  have hr2 := hadd_lt r2 _ h2 hr1
  have hr3 := hadd_lt r3 _ h3 hr2
  have hr4 := hadd_lt r4 _ h4 hr3
  have hr5 := hadd_lt r5 _ h5 hr4
  have hr6 := hadd_lt r6 _ h6 hr5
  have hr7 := hadd_lt r7 _ h7 hr6
  have hr8 := hadd_lt r8 _ h8 hr7
  have hr9 := hadd_lt r9 _ h9 hr8
  have ht1_bound : ∀ (s1 s9 : UInt64), s9.toNat < 2 ^ 63 →
      ((s1 &&& Ed25519.Fe.mask26) + (((r0 &&& Ed25519.Fe.mask26) + (608 : UInt64) * (s9 >>> 26)) >>> 26)).toNat < 2 ^ 27 := by
    intro s1 s9 hs9
    have htop : (s9 >>> 26).toNat < 2 ^ 37 := by rw [uint64_shr26_toNat]; omega
    have hmul : ((608 : UInt64) * (s9 >>> 26)).toNat = 608 * (s9 >>> 26).toNat := by
      rw [UInt64.toNat_mul]; change (608 * (s9 >>> 26).toNat) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have ht0 : ((r0 &&& Ed25519.Fe.mask26) + (608 : UInt64) * (s9 >>> 26)).toNat < 2 ^ 47 := by
      rw [UInt64.toNat_add, hmul]
      have hm0 := uint64_and_mask26_lt r0
      have hs : (r0 &&& Ed25519.Fe.mask26).toNat + 608 * (s9 >>> 26).toNat < 2 ^ 47 := by omega
      rw [Nat.mod_eq_of_lt (by omega)]; exact hs
    have hshr : (((r0 &&& Ed25519.Fe.mask26) + (608 : UInt64) * (s9 >>> 26)) >>> 26).toNat < 2 ^ 21 := by
      rw [uint64_shr26_toNat]; omega
    have hm1 := uint64_and_mask26_lt s1
    rw [UInt64.toNat_add]
    have hsum : (s1 &&& Ed25519.Fe.mask26).toNat +
        (((r0 &&& Ed25519.Fe.mask26) + (608 : UInt64) * (s9 >>> 26)) >>> 26).toNat < 2 ^ 27 := by omega
    rw [Nat.mod_eq_of_lt (by omega)]; exact hsum
  exact ht1_bound _ _ hr9

private theorem carry_chain_10 (B K : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 s1 s2 s3 s4 s5 s6 s7 s8 s9 top : Nat)
    (e1 : s1 = r1 + r0 / B) (e2 : s2 = r2 + s1 / B) (e3 : s3 = r3 + s2 / B)
    (e4 : s4 = r4 + s3 / B) (e5 : s5 = r5 + s4 / B) (e6 : s6 = r6 + s5 / B)
    (e7 : s7 = r7 + s6 / B) (e8 : s8 = r8 + s7 / B) (e9 : s9 = r9 + s8 / B)
    (et : top = s9 / B) :
    (r0 % B + K * top) % B +
    B * (s1 % B + (r0 % B + K * top) / B) +
    B ^ 2 * (s2 % B) + B ^ 3 * (s3 % B) + B ^ 4 * (s4 % B) + B ^ 5 * (s5 % B) +
    B ^ 6 * (s6 % B) + B ^ 7 * (s7 % B) + B ^ 8 * (s8 % B) + B ^ 9 * (s9 % B) +
    B ^ 10 * top =
    (r0 + B * r1 + B ^ 2 * r2 + B ^ 3 * r3 + B ^ 4 * r4 + B ^ 5 * r5 +
     B ^ 6 * r6 + B ^ 7 * r7 + B ^ 8 * r8 + B ^ 9 * r9) + K * top := by
  have hdt : (r0 % B + K * top) % B + B * ((r0 % B + K * top) / B) = r0 % B + K * top :=
    Nat.mod_add_div _ B
  have hd0 := Nat.mod_add_div r0 B
  have hd1 := Nat.mod_add_div s1 B
  have hd2 := Nat.mod_add_div s2 B
  have hd3 := Nat.mod_add_div s3 B
  have hd4 := Nat.mod_add_div s4 B
  have hd5 := Nat.mod_add_div s5 B
  have hd6 := Nat.mod_add_div s6 B
  have hd7 := Nat.mod_add_div s7 B
  have hd8 := Nat.mod_add_div s8 B
  have hd9 := Nat.mod_add_div s9 B
  have h9 : B ^ 9 * (s9 % B) + B ^ 10 * top = B ^ 9 * r9 + B ^ 9 * (s8 / B) := by
    rw [et, Nat.pow_succ B 9, Nat.mul_assoc, ← Nat.mul_add, hd9, e9, Nat.mul_add]
  have h8 : B ^ 8 * (s8 % B) + B ^ 9 * (s8 / B) = B ^ 8 * r8 + B ^ 8 * (s7 / B) := by
    rw [Nat.pow_succ B 8, Nat.mul_assoc, ← Nat.mul_add, hd8, e8, Nat.mul_add]
  have h7 : B ^ 7 * (s7 % B) + B ^ 8 * (s7 / B) = B ^ 7 * r7 + B ^ 7 * (s6 / B) := by
    rw [Nat.pow_succ B 7, Nat.mul_assoc, ← Nat.mul_add, hd7, e7, Nat.mul_add]
  have h6 : B ^ 6 * (s6 % B) + B ^ 7 * (s6 / B) = B ^ 6 * r6 + B ^ 6 * (s5 / B) := by
    rw [Nat.pow_succ B 6, Nat.mul_assoc, ← Nat.mul_add, hd6, e6, Nat.mul_add]
  have h5 : B ^ 5 * (s5 % B) + B ^ 6 * (s5 / B) = B ^ 5 * r5 + B ^ 5 * (s4 / B) := by
    rw [Nat.pow_succ B 5, Nat.mul_assoc, ← Nat.mul_add, hd5, e5, Nat.mul_add]
  have h4 : B ^ 4 * (s4 % B) + B ^ 5 * (s4 / B) = B ^ 4 * r4 + B ^ 4 * (s3 / B) := by
    rw [Nat.pow_succ B 4, Nat.mul_assoc, ← Nat.mul_add, hd4, e4, Nat.mul_add]
  have h3 : B ^ 3 * (s3 % B) + B ^ 4 * (s3 / B) = B ^ 3 * r3 + B ^ 3 * (s2 / B) := by
    rw [Nat.pow_succ B 3, Nat.mul_assoc, ← Nat.mul_add, hd3, e3, Nat.mul_add]
  have h2 : B ^ 2 * (s2 % B) + B ^ 3 * (s2 / B) = B ^ 2 * r2 + B ^ 2 * (s1 / B) := by
    rw [Nat.pow_succ B 2, Nat.mul_assoc, ← Nat.mul_add, hd2, e2, Nat.mul_add]
  have h1 : B * (s1 % B) + B ^ 2 * (s1 / B) = B * r1 + B * (r0 / B) := by
    have hp2 : B ^ 2 = B * B := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hp2, Nat.mul_assoc, ← Nat.mul_add, hd1, e1, Nat.mul_add]
  have h0 : (r0 % B + K * top) % B + B * (s1 % B + (r0 % B + K * top) / B) =
      r0 % B + B * (s1 % B) + K * top := by
    rw [Nat.mul_add]
    have : (r0 % B + K * top) % B + (B * (s1 % B) + B * ((r0 % B + K * top) / B)) =
        ((r0 % B + K * top) % B + B * ((r0 % B + K * top) / B)) + B * (s1 % B) := by ac_rfl
    rw [this, hdt]; ac_rfl
  calc
    (r0 % B + K * top) % B + B * (s1 % B + (r0 % B + K * top) / B) +
      B ^ 2 * (s2 % B) + B ^ 3 * (s3 % B) + B ^ 4 * (s4 % B) + B ^ 5 * (s5 % B) +
      B ^ 6 * (s6 % B) + B ^ 7 * (s7 % B) + B ^ 8 * (s8 % B) + B ^ 9 * (s9 % B) +
      B ^ 10 * top
      = (r0 % B + B * (s1 % B) + K * top) +
        B ^ 2 * (s2 % B) + B ^ 3 * (s3 % B) + B ^ 4 * (s4 % B) + B ^ 5 * (s5 % B) +
        B ^ 6 * (s6 % B) + B ^ 7 * (s7 % B) + B ^ 8 * (s8 % B) + (B ^ 9 * (s9 % B) + B ^ 10 * top) := by
          rw [h0]; ac_rfl
    _ = r0 % B + B * (s1 % B) + B ^ 2 * (s2 % B) + B ^ 3 * (s3 % B) + B ^ 4 * (s4 % B) +
        B ^ 5 * (s5 % B) + B ^ 6 * (s6 % B) + B ^ 7 * (s7 % B) + (B ^ 8 * (s8 % B) + B ^ 9 * (s8 / B)) +
        B ^ 9 * r9 + K * top := by rw [h9]; ac_rfl
    _ = r0 % B + B * (s1 % B) + B ^ 2 * (s2 % B) + B ^ 3 * (s3 % B) + B ^ 4 * (s4 % B) +
        B ^ 5 * (s5 % B) + B ^ 6 * (s6 % B) + (B ^ 7 * (s7 % B) + B ^ 8 * (s7 / B)) +
        B ^ 8 * r8 + B ^ 9 * r9 + K * top := by rw [h8]; ac_rfl
    _ = r0 % B + B * (s1 % B) + B ^ 2 * (s2 % B) + B ^ 3 * (s3 % B) + B ^ 4 * (s4 % B) +
        B ^ 5 * (s5 % B) + (B ^ 6 * (s6 % B) + B ^ 7 * (s6 / B)) +
        B ^ 7 * r7 + B ^ 8 * r8 + B ^ 9 * r9 + K * top := by rw [h7]; ac_rfl
    _ = r0 % B + B * (s1 % B) + B ^ 2 * (s2 % B) + B ^ 3 * (s3 % B) + B ^ 4 * (s4 % B) +
        (B ^ 5 * (s5 % B) + B ^ 6 * (s5 / B)) +
        B ^ 6 * r6 + B ^ 7 * r7 + B ^ 8 * r8 + B ^ 9 * r9 + K * top := by rw [h6]; ac_rfl
    _ = r0 % B + B * (s1 % B) + B ^ 2 * (s2 % B) + B ^ 3 * (s3 % B) +
        (B ^ 4 * (s4 % B) + B ^ 5 * (s4 / B)) +
        B ^ 5 * r5 + B ^ 6 * r6 + B ^ 7 * r7 + B ^ 8 * r8 + B ^ 9 * r9 + K * top := by rw [h5]; ac_rfl
    _ = r0 % B + B * (s1 % B) + B ^ 2 * (s2 % B) +
        (B ^ 3 * (s3 % B) + B ^ 4 * (s3 / B)) +
        B ^ 4 * r4 + B ^ 5 * r5 + B ^ 6 * r6 + B ^ 7 * r7 + B ^ 8 * r8 + B ^ 9 * r9 + K * top := by rw [h4]; ac_rfl
    _ = r0 % B + B * (s1 % B) +
        (B ^ 2 * (s2 % B) + B ^ 3 * (s2 / B)) +
        B ^ 3 * r3 + B ^ 4 * r4 + B ^ 5 * r5 + B ^ 6 * r6 + B ^ 7 * r7 + B ^ 8 * r8 + B ^ 9 * r9 + K * top := by rw [h3]; ac_rfl
    _ = r0 % B + (B * (s1 % B) + B ^ 2 * (s1 / B)) +
        B ^ 2 * r2 + B ^ 3 * r3 + B ^ 4 * r4 + B ^ 5 * r5 + B ^ 6 * r6 + B ^ 7 * r7 + B ^ 8 * r8 + B ^ 9 * r9 + K * top := by rw [h2]; ac_rfl
    _ = (r0 % B + B * (r0 / B)) + B * r1 +
        B ^ 2 * r2 + B ^ 3 * r3 + B ^ 4 * r4 + B ^ 5 * r5 + B ^ 6 * r6 + B ^ 7 * r7 + B ^ 8 * r8 + B ^ 9 * r9 + K * top := by rw [h1]; ac_rfl
    _ = (r0 + B * r1 + B ^ 2 * r2 + B ^ 3 * r3 + B ^ 4 * r4 + B ^ 5 * r5 +
        B ^ 6 * r6 + B ^ 7 * r7 + B ^ 8 * r8 + B ^ 9 * r9) + K * top := by rw [hd0]

/-- `Fe.carry` preserves the exact field value modulo `2^255 - 19` whenever inputs are `< 2^62`. -/
theorem fe_carry_val_mod {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : UInt64}
    (h0 : r0.toNat < 2 ^ 62) (h1 : r1.toNat < 2 ^ 62) (h2 : r2.toNat < 2 ^ 62)
    (h3 : r3.toNat < 2 ^ 62) (h4 : r4.toNat < 2 ^ 62) (h5 : r5.toNat < 2 ^ 62)
    (h6 : r6.toNat < 2 ^ 62) (h7 : r7.toNat < 2 ^ 62) (h8 : r8.toNat < 2 ^ 62)
    (h9 : r9.toNat < 2 ^ 62) :
    feVal (Ed25519.Fe.carry r0 r1 r2 r3 r4 r5 r6 r7 r8 r9) % p25519 =
      (r0.toNat + 2 ^ 26 * r1.toNat + 2 ^ 52 * r2.toNat + 2 ^ 78 * r3.toNat + 2 ^ 104 * r4.toNat +
       2 ^ 130 * r5.toNat + 2 ^ 156 * r6.toNat + 2 ^ 182 * r7.toNat + 2 ^ 208 * r8.toNat +
       2 ^ 234 * r9.toNat) % p25519 := by
  unfold Ed25519.Fe.carry feVal; dsimp only
  have hstep : ∀ x y : UInt64, x.toNat < 2 ^ 62 → y.toNat < 2 ^ 63 →
      (x + (y >>> 26)).toNat = x.toNat + y.toNat / 2 ^ 26 ∧ (x + (y >>> 26)).toNat < 2 ^ 63 := by
    intro x y hx hy
    rw [UInt64.toNat_add, uint64_shr26_toNat]
    have hs : x.toNat + y.toNat / 2 ^ 26 < 2 ^ 63 := by omega
    rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, hs⟩
  have ⟨e1, b1⟩ := hstep r1 r0 h1 (by omega)
  have ⟨e2, b2⟩ := hstep r2 _ h2 b1
  have ⟨e3, b3⟩ := hstep r3 _ h3 b2
  have ⟨e4, b4⟩ := hstep r4 _ h4 b3
  have ⟨e5, b5⟩ := hstep r5 _ h5 b4
  have ⟨e6, b6⟩ := hstep r6 _ h6 b5
  have ⟨e7, b7⟩ := hstep r7 _ h7 b6
  have ⟨e8, b8⟩ := hstep r8 _ h8 b7
  have ⟨e9, b9⟩ := hstep r9 _ h9 b8
  have hfin : ∀ (s1 s2 s3 s4 s5 s6 s7 s8 s9 : UInt64),
      s1.toNat = r1.toNat + r0.toNat / 2 ^ 26 →
      s2.toNat = r2.toNat + s1.toNat / 2 ^ 26 →
      s3.toNat = r3.toNat + s2.toNat / 2 ^ 26 →
      s4.toNat = r4.toNat + s3.toNat / 2 ^ 26 →
      s5.toNat = r5.toNat + s4.toNat / 2 ^ 26 →
      s6.toNat = r6.toNat + s5.toNat / 2 ^ 26 →
      s7.toNat = r7.toNat + s6.toNat / 2 ^ 26 →
      s8.toNat = r8.toNat + s7.toNat / 2 ^ 26 →
      s9.toNat = r9.toNat + s8.toNat / 2 ^ 26 →
      s9.toNat < 2 ^ 63 →
      ((((r0 &&& Ed25519.Fe.mask26) + (608 : UInt64) * (s9 >>> 26)) &&& Ed25519.Fe.mask26).toNat +
       2 ^ 26 * ((s1 &&& Ed25519.Fe.mask26) + (((r0 &&& Ed25519.Fe.mask26) + (608 : UInt64) * (s9 >>> 26)) >>> 26)).toNat +
       2 ^ 52 * (s2 &&& Ed25519.Fe.mask26).toNat + 2 ^ 78 * (s3 &&& Ed25519.Fe.mask26).toNat +
       2 ^ 104 * (s4 &&& Ed25519.Fe.mask26).toNat + 2 ^ 130 * (s5 &&& Ed25519.Fe.mask26).toNat +
       2 ^ 156 * (s6 &&& Ed25519.Fe.mask26).toNat + 2 ^ 182 * (s7 &&& Ed25519.Fe.mask26).toNat +
       2 ^ 208 * (s8 &&& Ed25519.Fe.mask26).toNat + 2 ^ 234 * (s9 &&& Ed25519.Fe.mask26).toNat) % p25519 =
      (r0.toNat + 2 ^ 26 * r1.toNat + 2 ^ 52 * r2.toNat + 2 ^ 78 * r3.toNat + 2 ^ 104 * r4.toNat +
       2 ^ 130 * r5.toNat + 2 ^ 156 * r6.toNat + 2 ^ 182 * r7.toNat + 2 ^ 208 * r8.toNat +
       2 ^ 234 * r9.toNat) % p25519 := by
    intro s1 s2 s3 s4 s5 s6 s7 s8 s9 f1 f2 f3 f4 f5 f6 f7 f8 f9 hs9
    have htop : (s9 >>> 26).toNat = s9.toNat / 2 ^ 26 := uint64_shr26_toNat s9
    have hmul : ((608 : UInt64) * (s9 >>> 26)).toNat = 608 * (s9 >>> 26).toNat := by
      rw [UInt64.toNat_mul]; change (608 * (s9 >>> 26).toNat) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have ht0 : ((r0 &&& Ed25519.Fe.mask26) + (608 : UInt64) * (s9 >>> 26)).toNat =
        r0.toNat % 2 ^ 26 + 608 * (s9 >>> 26).toNat := by
      rw [UInt64.toNat_add, uint64_and_mask26_toNat, hmul]
      exact Nat.mod_eq_of_lt (by have := Nat.mod_lt r0.toNat (by decide : 0 < 2 ^ 26); omega)
    have ht1 : ((s1 &&& Ed25519.Fe.mask26) + (((r0 &&& Ed25519.Fe.mask26) + (608 : UInt64) * (s9 >>> 26)) >>> 26)).toNat =
        s1.toNat % 2 ^ 26 + (r0.toNat % 2 ^ 26 + 608 * (s9 >>> 26).toNat) / 2 ^ 26 := by
      rw [UInt64.toNat_add, uint64_and_mask26_toNat, uint64_shr26_toNat, ht0]
      have h1lt := Nat.mod_lt s1.toNat (by decide : 0 < 2 ^ 26)
      have h0lt := Nat.mod_lt r0.toNat (by decide : 0 < 2 ^ 26)
      exact Nat.mod_eq_of_lt (by omega)
    simp only [uint64_and_mask26_toNat, ht0, ht1]
    have hcarry_id := carry_chain_10 (2 ^ 26) 608
      r0.toNat r1.toNat r2.toNat r3.toNat r4.toNat r5.toNat r6.toNat r7.toNat r8.toNat r9.toNat
      s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat s6.toNat s7.toNat s8.toNat s9.toNat (s9 >>> 26).toNat
      f1 f2 f3 f4 f5 f6 f7 f8 f9 htop
    have hp2 : (2 ^ 26) ^ 2 = 2 ^ 52 := rfl
    have hp3 : (2 ^ 26) ^ 3 = 2 ^ 78 := rfl
    have hp4 : (2 ^ 26) ^ 4 = 2 ^ 104 := rfl
    have hp5 : (2 ^ 26) ^ 5 = 2 ^ 130 := rfl
    have hp6 : (2 ^ 26) ^ 6 = 2 ^ 156 := rfl
    have hp7 : (2 ^ 26) ^ 7 = 2 ^ 182 := rfl
    have hp8 : (2 ^ 26) ^ 8 = 2 ^ 208 := rfl
    have hp9 : (2 ^ 26) ^ 9 = 2 ^ 234 := rfl
    have hp10 : (2 ^ 26) ^ 10 = 32 * p25519 + 608 := by
      have hsplit : (2 ^ 26) ^ 10 = (2 ^ 26) ^ 5 * (2 ^ 26) ^ 5 := by
        rw [← Nat.pow_add]
      rw [hsplit]; decide
    rw [hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10] at hcarry_id
    have hmod_eq : ∀ A B P K t : Nat, A + (32 * P + K) * t = B + K * t → A % P = B % P := by
      intro A B P K t h
      have h1 : A + P * (32 * t) + K * t = B + K * t := by
        have hmul' : (32 * P + K) * t = P * (32 * t) + K * t := by
          rw [Nat.add_mul, Nat.mul_comm 32 P, Nat.mul_assoc]
        rw [← h, hmul', Nat.add_assoc]
      have hAB : A + P * (32 * t) = B := Nat.add_right_cancel h1
      rw [← hAB, Nat.add_mul_mod_self_left]
    exact hmod_eq _ _ p25519 608 (s9 >>> 26).toNat hcarry_id
  exact hfin _ _ _ _ _ _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 b9

/-- `Ed25519.Fe.add` is strictly commutative (exact equality of limbs). -/
theorem fe_add_comm (a b : Ed25519.Fe) : Ed25519.Fe.add a b = Ed25519.Fe.add b a := by
  unfold Ed25519.Fe.add
  have hc : ∀ x y : UInt64, x + y = y + x := fun x y => by
    apply uint64_eq_of_toNat; simp [UInt64.toNat_add, Nat.add_comm]
  rw [hc a.l0 b.l0, hc a.l1 b.l1, hc a.l2 b.l2, hc a.l3 b.l3, hc a.l4 b.l4,
      hc a.l5 b.l5, hc a.l6 b.l6, hc a.l7 b.l7, hc a.l8 b.l8, hc a.l9 b.l9]

/-- `Ed25519.Fe.add` preserves field addition modulo `p = 2^255 - 19` and restores `< 2^27` bounds. -/
theorem fe_add_spec {a b : Ed25519.Fe} (ha : FeBounded a (2 ^ 27)) (hb : FeBounded b (2 ^ 27)) :
    FeBounded (Ed25519.Fe.add a b) (2 ^ 27) ∧
    feVal (Ed25519.Fe.add a b) % p25519 = (feVal a + feVal b) % p25519 := by
  unfold Ed25519.Fe.add
  have hs : ∀ x y : UInt64, x.toNat < 2 ^ 27 → y.toNat < 2 ^ 27 →
      (x + y).toNat = x.toNat + y.toNat ∧ (x + y).toNat < 2 ^ 62 := by
    intro x y hx hy; rw [UInt64.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, by omega⟩
  have ⟨e0, b0⟩ := hs a.l0 b.l0 ha.1 hb.1
  have ⟨e1, b1⟩ := hs a.l1 b.l1 ha.2.1 hb.2.1
  have ⟨e2, b2⟩ := hs a.l2 b.l2 ha.2.2.1 hb.2.2.1
  have ⟨e3, b3⟩ := hs a.l3 b.l3 ha.2.2.2.1 hb.2.2.2.1
  have ⟨e4, b4⟩ := hs a.l4 b.l4 ha.2.2.2.2.1 hb.2.2.2.2.1
  have ⟨e5, b5⟩ := hs a.l5 b.l5 ha.2.2.2.2.2.1 hb.2.2.2.2.2.1
  have ⟨e6, b6⟩ := hs a.l6 b.l6 ha.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1
  have ⟨e7, b7⟩ := hs a.l7 b.l7 ha.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1
  have ⟨e8, b8⟩ := hs a.l8 b.l8 ha.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
  have ⟨e9, b9⟩ := hs a.l9 b.l9 ha.2.2.2.2.2.2.2.2.2 hb.2.2.2.2.2.2.2.2.2
  refine ⟨fe_carry_limbs_bounded b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, ?_⟩
  rw [fe_carry_val_mod b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  unfold feVal; congr 1
  simp only [Nat.mul_add]; ac_rfl

/-- `Ed25519.Fe.sub` preserves modular subtraction without underflow and restores `< 2^27` bounds. -/
theorem fe_sub_spec {a b : Ed25519.Fe} (ha : FeBounded a (2 ^ 27)) (hb : FeBounded b (2 ^ 27)) :
    FeBounded (Ed25519.Fe.sub a b) (2 ^ 27) ∧
    (feVal (Ed25519.Fe.sub a b) + feVal b) % p25519 = feVal a % p25519 := by
  unfold Ed25519.Fe.sub
  have hs : ∀ (x y c : UInt64), x.toNat < 2 ^ 27 → y.toNat < 2 ^ 27 →
      2 ^ 27 < c.toNat → c.toNat < 2 ^ 30 →
      (x + c - y).toNat = x.toNat + c.toNat - y.toNat ∧ (x + c - y).toNat < 2 ^ 62 := by
    intro x y c hx hy hc1 hc2
    have hadd : (x + c).toNat = x.toNat + c.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hle : y ≤ x + c := by change y.toNat ≤ (x + c).toNat; omega
    rw [UInt64.toNat_sub_of_le _ _ hle, hadd]
    exact ⟨rfl, by omega⟩
  have ⟨e0, b0⟩ := hs a.l0 b.l0 0xbfffb2d ha.1 hb.1 (by decide) (by decide)
  have ⟨e1, b1⟩ := hs a.l1 b.l1 0xbfffffd ha.2.1 hb.2.1 (by decide) (by decide)
  have ⟨e2, b2⟩ := hs a.l2 b.l2 0xbfffffd ha.2.2.1 hb.2.2.1 (by decide) (by decide)
  have ⟨e3, b3⟩ := hs a.l3 b.l3 0xbfffffd ha.2.2.2.1 hb.2.2.2.1 (by decide) (by decide)
  have ⟨e4, b4⟩ := hs a.l4 b.l4 0xbfffffd ha.2.2.2.2.1 hb.2.2.2.2.1 (by decide) (by decide)
  have ⟨e5, b5⟩ := hs a.l5 b.l5 0xbfffffd ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 (by decide) (by decide)
  have ⟨e6, b6⟩ := hs a.l6 b.l6 0xbfffffd ha.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 (by decide) (by decide)
  have ⟨e7, b7⟩ := hs a.l7 b.l7 0xbfffffd ha.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 (by decide) (by decide)
  have ⟨e8, b8⟩ := hs a.l8 b.l8 0xbfffffd ha.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
  have ⟨e9, b9⟩ := hs a.l9 b.l9 0x81ffffd ha.2.2.2.2.2.2.2.2.2 hb.2.2.2.2.2.2.2.2.2 (by decide) (by decide)
  refine ⟨fe_carry_limbs_bounded b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, ?_⟩
  rw [Nat.add_mod, fe_carry_val_mod b0 b1 b2 b3 b4 b5 b6 b7 b8 b9, ← Nat.add_mod]
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  let off : Nat := 0xbfffb2d + 2 ^ 26 * 0xbfffffd + 2 ^ 52 * 0xbfffffd + 2 ^ 78 * 0xbfffffd +
    2 ^ 104 * 0xbfffffd + 2 ^ 130 * 0xbfffffd + 2 ^ 156 * 0xbfffffd + 2 ^ 182 * 0xbfffffd +
    2 ^ 208 * 0xbfffffd + 2 ^ 234 * 0x81ffffd
  have hlimb : ∀ (w x c y : Nat), y < c → w * (x + c - y) + w * y = w * x + w * c := by
    intro w x c y hy; rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_add]
  have hlimb0 : ∀ (x c y : Nat), y < c → (x + c - y) + y = x + c := fun _ _ _ hy =>
    Nat.sub_add_cancel (by omega)
  have c0 : (0xbfffb2d : UInt64).toNat = 0xbfffb2d := rfl
  have c1 : (0xbfffffd : UInt64).toNat = 0xbfffffd := rfl
  have c9 : (0x81ffffd : UInt64).toNat = 0x81ffffd := rfl
  have hsum :
      (a.l0.toNat + (0xbfffb2d : UInt64).toNat - b.l0.toNat) +
      2 ^ 26 * (a.l1.toNat + (0xbfffffd : UInt64).toNat - b.l1.toNat) +
      2 ^ 52 * (a.l2.toNat + (0xbfffffd : UInt64).toNat - b.l2.toNat) +
      2 ^ 78 * (a.l3.toNat + (0xbfffffd : UInt64).toNat - b.l3.toNat) +
      2 ^ 104 * (a.l4.toNat + (0xbfffffd : UInt64).toNat - b.l4.toNat) +
      2 ^ 130 * (a.l5.toNat + (0xbfffffd : UInt64).toNat - b.l5.toNat) +
      2 ^ 156 * (a.l6.toNat + (0xbfffffd : UInt64).toNat - b.l6.toNat) +
      2 ^ 182 * (a.l7.toNat + (0xbfffffd : UInt64).toNat - b.l7.toNat) +
      2 ^ 208 * (a.l8.toNat + (0xbfffffd : UInt64).toNat - b.l8.toNat) +
      2 ^ 234 * (a.l9.toNat + (0x81ffffd : UInt64).toNat - b.l9.toNat) +
      feVal b = feVal a + off := by
    unfold feVal; rw [c0, c1, c9]
    have h0' : b.l0.toNat < 0xbfffb2d := Nat.lt_trans hb.1 (by decide)
    have h1' : b.l1.toNat < 0xbfffffd := Nat.lt_trans hb.2.1 (by decide)
    have h2' : b.l2.toNat < 0xbfffffd := Nat.lt_trans hb.2.2.1 (by decide)
    have h3' : b.l3.toNat < 0xbfffffd := Nat.lt_trans hb.2.2.2.1 (by decide)
    have h4' : b.l4.toNat < 0xbfffffd := Nat.lt_trans hb.2.2.2.2.1 (by decide)
    have h5' : b.l5.toNat < 0xbfffffd := Nat.lt_trans hb.2.2.2.2.2.1 (by decide)
    have h6' : b.l6.toNat < 0xbfffffd := Nat.lt_trans hb.2.2.2.2.2.2.1 (by decide)
    have h7' : b.l7.toNat < 0xbfffffd := Nat.lt_trans hb.2.2.2.2.2.2.2.1 (by decide)
    have h8' : b.l8.toNat < 0xbfffffd := Nat.lt_trans hb.2.2.2.2.2.2.2.2.1 (by decide)
    have h9' : b.l9.toNat < 0x81ffffd := Nat.lt_trans hb.2.2.2.2.2.2.2.2.2 (by decide)
    have hpair :
        (a.l0.toNat + 0xbfffb2d - b.l0.toNat) +
        2 ^ 26 * (a.l1.toNat + 0xbfffffd - b.l1.toNat) +
        2 ^ 52 * (a.l2.toNat + 0xbfffffd - b.l2.toNat) +
        2 ^ 78 * (a.l3.toNat + 0xbfffffd - b.l3.toNat) +
        2 ^ 104 * (a.l4.toNat + 0xbfffffd - b.l4.toNat) +
        2 ^ 130 * (a.l5.toNat + 0xbfffffd - b.l5.toNat) +
        2 ^ 156 * (a.l6.toNat + 0xbfffffd - b.l6.toNat) +
        2 ^ 182 * (a.l7.toNat + 0xbfffffd - b.l7.toNat) +
        2 ^ 208 * (a.l8.toNat + 0xbfffffd - b.l8.toNat) +
        2 ^ 234 * (a.l9.toNat + 0x81ffffd - b.l9.toNat) +
        (b.l0.toNat + 2 ^ 26 * b.l1.toNat + 2 ^ 52 * b.l2.toNat + 2 ^ 78 * b.l3.toNat +
         2 ^ 104 * b.l4.toNat + 2 ^ 130 * b.l5.toNat + 2 ^ 156 * b.l6.toNat +
         2 ^ 182 * b.l7.toNat + 2 ^ 208 * b.l8.toNat + 2 ^ 234 * b.l9.toNat) =
        ((a.l0.toNat + 0xbfffb2d - b.l0.toNat) + b.l0.toNat) +
        (2 ^ 26 * (a.l1.toNat + 0xbfffffd - b.l1.toNat) + 2 ^ 26 * b.l1.toNat) +
        (2 ^ 52 * (a.l2.toNat + 0xbfffffd - b.l2.toNat) + 2 ^ 52 * b.l2.toNat) +
        (2 ^ 78 * (a.l3.toNat + 0xbfffffd - b.l3.toNat) + 2 ^ 78 * b.l3.toNat) +
        (2 ^ 104 * (a.l4.toNat + 0xbfffffd - b.l4.toNat) + 2 ^ 104 * b.l4.toNat) +
        (2 ^ 130 * (a.l5.toNat + 0xbfffffd - b.l5.toNat) + 2 ^ 130 * b.l5.toNat) +
        (2 ^ 156 * (a.l6.toNat + 0xbfffffd - b.l6.toNat) + 2 ^ 156 * b.l6.toNat) +
        (2 ^ 182 * (a.l7.toNat + 0xbfffffd - b.l7.toNat) + 2 ^ 182 * b.l7.toNat) +
        (2 ^ 208 * (a.l8.toNat + 0xbfffffd - b.l8.toNat) + 2 ^ 208 * b.l8.toNat) +
        (2 ^ 234 * (a.l9.toNat + 0x81ffffd - b.l9.toNat) + 2 ^ 234 * b.l9.toNat) := by ac_rfl
    rw [hpair, hlimb0 _ _ _ h0', hlimb _ _ _ _ h1', hlimb _ _ _ _ h2', hlimb _ _ _ _ h3',
        hlimb _ _ _ _ h4', hlimb _ _ _ _ h5', hlimb _ _ _ _ h6', hlimb _ _ _ _ h7',
        hlimb _ _ _ _ h8', hlimb _ _ _ _ h9']
    dsimp only [off]; ac_rfl
  rw [hsum, Nat.add_mod, fe_sub_offset_spec.1, Nat.add_zero, Nat.mod_mod]

theorem fe_zero_bounded : FeBounded Ed25519.Fe.zero (2 ^ 27) := by
  unfold FeBounded Ed25519.Fe.zero; decide

theorem fe_one_bounded : FeBounded Ed25519.Fe.one (2 ^ 27) := by
  unfold FeBounded Ed25519.Fe.one; decide

/-- Negation involution in `GF(2^255 - 19)`: `-(-a) ≡ a (mod p)` and preserves `< 2^27` bounds. -/
theorem fe_neg_neg_mod {a : Ed25519.Fe} (ha : FeBounded a (2 ^ 27)) :
    FeBounded (Ed25519.Fe.neg (Ed25519.Fe.neg a)) (2 ^ 27) ∧
    feVal (Ed25519.Fe.neg (Ed25519.Fe.neg a)) % p25519 = feVal a % p25519 := by
  have ⟨hb1, h1⟩ := fe_sub_spec fe_zero_bounded ha
  have ⟨hb2, h2⟩ := fe_sub_spec fe_zero_bounded hb1
  refine ⟨hb2, ?_⟩
  have hz : feVal Ed25519.Fe.zero = 0 := rfl
  change (feVal (Ed25519.Fe.neg a) + feVal a) % p25519 = 0 % p25519 at h1
  change (feVal (Ed25519.Fe.neg (Ed25519.Fe.neg a)) + feVal (Ed25519.Fe.neg a)) % p25519 = 0 % p25519 at h2
  have h1' : (feVal (Ed25519.Fe.neg a) % p25519 + feVal a % p25519) % p25519 = 0 := by
    rw [← Nat.add_mod]; exact h1
  have h2' : (feVal (Ed25519.Fe.neg (Ed25519.Fe.neg a)) % p25519 + feVal (Ed25519.Fe.neg a) % p25519) % p25519 = 0 := by
    rw [← Nat.add_mod]; exact h2
  have hp : 0 < p25519 := by decide
  have r1 := Nat.mod_lt (feVal a) hp
  have r2 := Nat.mod_lt (feVal (Ed25519.Fe.neg a)) hp
  have r3 := Nat.mod_lt (feVal (Ed25519.Fe.neg (Ed25519.Fe.neg a))) hp
  -- Both `feVal a % p` and `feVal (-(-a)) % p` are additive inverses of `feVal (-a) % p` in `[0, p)`
  have hinv : ∀ u v : Nat, u < p25519 → v < p25519 → (v + u) % p25519 = 0 →
      u = if v = 0 then 0 else p25519 - v := by
    intro u v hu hv h0
    by_cases hv0 : v = 0
    · subst hv0; simp only [Nat.zero_add, ↓reduceIte] at h0 ⊢; rw [Nat.mod_eq_of_lt hu] at h0; exact h0
    · simp only [hv0, ↓reduceIte]
      by_cases hlt : v + u < p25519
      · rw [Nat.mod_eq_of_lt hlt] at h0; omega
      · have hmod : (v + u) % p25519 = v + u - p25519 := by
          have heq : v + u = (v + u - p25519) + p25519 := by omega
          calc (v + u) % p25519 = ((v + u - p25519) + p25519) % p25519 := congrArg (· % p25519) heq
            _ = (v + u - p25519) % p25519 := Nat.add_mod_right _ _
            _ = v + u - p25519 := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h0; omega
  have ha_eq := hinv _ _ r1 r2 h1'
  rw [Nat.add_comm] at h2'
  have hnn_eq := hinv _ _ r3 r2 h2'
  rw [hnn_eq, ha_eq]

private theorem uint64_mul_comm (x y : UInt64) : x * y = y * x := by
  apply uint64_eq_of_toNat; simp [UInt64.toNat_mul, Nat.mul_comm]

private theorem uint64_add_comm (x y : UInt64) : x + y = y + x := by
  apply uint64_eq_of_toNat; simp [UInt64.toNat_add, Nat.add_comm]

private theorem uint64_add_assoc (x y z : UInt64) : x + y + z = x + (y + z) := by
  apply uint64_eq_of_toNat
  simp [UInt64.toNat_add, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem uint64_two_mul_mul (x y : UInt64) : x * 2 * y = x * y + y * x := by
  apply uint64_eq_of_toNat
  have h2 : (2 : UInt64).toNat = 2 := rfl
  simp only [UInt64.toNat_mul, UInt64.toNat_add, h2, Nat.mod_mul_mod,
    Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  calc x.toNat * 2 * y.toNat = 2 * (x.toNat * y.toNat) := by ac_rfl
    _ = x.toNat * y.toNat + x.toNat * y.toNat := Nat.two_mul _
    _ = x.toNat * y.toNat + y.toNat * x.toNat := by rw [Nat.mul_comm x.toNat y.toNat]

local instance : Std.Associative (α := UInt64) (· + ·) := ⟨uint64_add_assoc⟩
local instance : Std.Commutative (α := UInt64) (· + ·) := ⟨uint64_add_comm⟩

private theorem foldCols_congr
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18
     d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 : UInt64}
    (h0 : c0 = d0) (h1 : c1 = d1) (h2 : c2 = d2) (h3 : c3 = d3) (h4 : c4 = d4)
    (h5 : c5 = d5) (h6 : c6 = d6) (h7 : c7 = d7) (h8 : c8 = d8) (h9 : c9 = d9)
    (h10 : c10 = d10) (h11 : c11 = d11) (h12 : c12 = d12) (h13 : c13 = d13) (h14 : c14 = d14)
    (h15 : c15 = d15) (h16 : c16 = d16) (h17 : c17 = d17) (h18 : c18 = d18) :
    (let c11 := c11 + (c10 >>> 26)
     let c12 := c12 + (c11 >>> 26)
     let c13 := c13 + (c12 >>> 26)
     let c14 := c14 + (c13 >>> 26)
     let c15 := c15 + (c14 >>> 26)
     let c16 := c16 + (c15 >>> 26)
     let c17 := c17 + (c16 >>> 26)
     let c18 := c18 + (c17 >>> 26)
     let c19 := c18 >>> 26
     Ed25519.Fe.carry (c0 + 608 * (c10 &&& Ed25519.Fe.mask26)) (c1 + 608 * (c11 &&& Ed25519.Fe.mask26))
       (c2 + 608 * (c12 &&& Ed25519.Fe.mask26)) (c3 + 608 * (c13 &&& Ed25519.Fe.mask26))
       (c4 + 608 * (c14 &&& Ed25519.Fe.mask26)) (c5 + 608 * (c15 &&& Ed25519.Fe.mask26))
       (c6 + 608 * (c16 &&& Ed25519.Fe.mask26)) (c7 + 608 * (c17 &&& Ed25519.Fe.mask26))
       (c8 + 608 * (c18 &&& Ed25519.Fe.mask26)) (c9 + 608 * c19)) =
    (let c11 := d11 + (d10 >>> 26)
     let c12 := d12 + (c11 >>> 26)
     let c13 := d13 + (c12 >>> 26)
     let c14 := d14 + (c13 >>> 26)
     let c15 := d15 + (c14 >>> 26)
     let c16 := d16 + (c15 >>> 26)
     let c17 := d17 + (c16 >>> 26)
     let c18 := d18 + (c17 >>> 26)
     let c19 := c18 >>> 26
     Ed25519.Fe.carry (d0 + 608 * (d10 &&& Ed25519.Fe.mask26)) (d1 + 608 * (c11 &&& Ed25519.Fe.mask26))
       (d2 + 608 * (c12 &&& Ed25519.Fe.mask26)) (d3 + 608 * (c13 &&& Ed25519.Fe.mask26))
       (d4 + 608 * (c14 &&& Ed25519.Fe.mask26)) (d5 + 608 * (c15 &&& Ed25519.Fe.mask26))
       (d6 + 608 * (c16 &&& Ed25519.Fe.mask26)) (d7 + 608 * (c17 &&& Ed25519.Fe.mask26))
       (d8 + 608 * (c18 &&& Ed25519.Fe.mask26)) (d9 + 608 * c19)) := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18; rfl

/-- `Ed25519.Fe.sq` equals `Ed25519.Fe.mul a a` identically (every limb matches). -/
theorem fe_sq_eq_mul_self (a : Ed25519.Fe) : Ed25519.Fe.sq a = Ed25519.Fe.mul a a := by
  rw [Ed25519.Fe.sq, Fast.sq25519, Fast.Ref.sq25519, Ed25519.Fe.mul, Fast.mul25519, Fast.Ref.mul25519]
  refine foldCols_congr rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl
  all_goals (simp only [uint64_two_mul_mul]; try ac_rfl)

/-- Every limb of `Ed25519.Fe.fromBytes` is strictly below `2^26` (and limb 9 is below `2^21`
since bit 255 is masked off). -/
theorem fe_fromBytes_limbs_lt (b : ByteArray) :
    FeBounded (Ed25519.Fe.fromBytes b) (2 ^ 26) ∧ (Ed25519.Fe.fromBytes b).l9.toNat < 2 ^ 21 := by
  unfold Ed25519.Fe.fromBytes; dsimp only
  refine ⟨⟨uint64_and_mask26_lt _, uint64_and_mask26_lt _, uint64_and_mask26_lt _,
           uint64_and_mask26_lt _, uint64_and_mask26_lt _, uint64_and_mask26_lt _,
           uint64_and_mask26_lt _, uint64_and_mask26_lt _, uint64_and_mask26_lt _,
           uint64_and_mask26_lt _⟩, ?_⟩
  rw [uint64_and_mask26_toNat, UInt64.toNat_shiftRight]
  have hmask : (Ed25519.Fe.le64 b 24 &&& 0x7fffffffffffffff).toNat < 2 ^ 63 := by
    rw [UInt64.toNat_and]
    have hm : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hsh : (42 : UInt64).toNat % 64 = 42 := rfl
  rw [hsh, Nat.shiftRight_eq_div_pow]
  have hdiv : (Ed25519.Fe.le64 b 24 &&& 0x7fffffffffffffff).toNat / 2 ^ 42 < 2 ^ 21 := by omega
  rw [Nat.mod_eq_of_lt (by omega)]; exact hdiv

private def packStep (l : Array UInt64) (s : ByteArray × UInt64 × UInt64) (i : Nat) :
    ByteArray × UInt64 × UInt64 :=
  let out := s.1
  let acc := s.2.1 ||| (l[i]! <<< s.2.2)
  let nbits := s.2.2 + 26
  forIn (m := Id) Lean.Loop.mk (out, acc, nbits) fun _ st =>
    if (decide (st.2.2 ≥ 8) && decide (st.1.size < 32)) = true then
      .yield (st.1.push st.2.1.toUInt8, st.2.1 >>> 8, st.2.2 - 8)
    else .done st

private theorem packStep_spec (l : Array UInt64) (i : Nat) (s : ByteArray × UInt64 × UInt64) (steps : Nat)
    (hle : s.1.size + steps ≤ 32)
    (hlo : steps * 8 ≤ s.2.2.toNat + 26) (hhi : s.2.2.toNat + 26 < (steps + 1) * 8)
    (hnb8 : s.2.2.toNat < 8) :
    (packStep l s i).1.size = s.1.size + steps ∧
    (packStep l s i).2.2.toNat = s.2.2.toNat + 26 - steps * 8 := by
  have hwhile : ∀ (k : Nat) (out : ByteArray) (acc nbits : UInt64),
      out.size + k ≤ 32 →
      k * 8 ≤ nbits.toNat → nbits.toNat < (k + 1) * 8 →
      let r := forIn (m := Id) Lean.Loop.mk (out, acc, nbits) fun _ st =>
        if (decide (st.2.2 ≥ 8) && decide (st.1.size < 32)) = true then
          .yield (st.1.push st.2.1.toUInt8, st.2.1 >>> 8, st.2.2 - 8)
        else .done st
      r.1.size = out.size + k ∧ r.2.2.toNat = nbits.toNat - k * 8 := by
    intro k; induction k with
    | zero =>
      intro out acc nbits _ _ hlt
      dsimp only; rw [loop_unfold]
      have hnot : (decide (nbits ≥ 8) && decide (out.size < 32)) = false := by
        have h : ¬ (nbits ≥ 8) := by change ¬ (8 ≤ nbits.toNat); omega
        simp [h]
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, Id.run]
      omega
    | succ m ih =>
      intro out acc nbits hle' hlo' hhi'
      dsimp only; rw [loop_unfold]
      have hge8 : nbits ≥ 8 := by change 8 ≤ nbits.toNat; omega
      have hlt32 : out.size < 32 := by omega
      have hcond : (decide (nbits ≥ 8) && decide (out.size < 32)) = true := by simp [hge8, hlt32]
      simp only [hcond, ↓reduceIte, Id.run]
      have hsub : (nbits - 8).toNat = nbits.toNat - 8 := by
        rw [UInt64.toNat_sub_of_le _ _ hge8]; rfl
      have ⟨hsz, hnb⟩ := ih (out.push acc.toUInt8) (acc >>> 8) (nbits - 8)
        (by rw [ByteArray.size_push]; omega) (by omega) (by omega)
      rw [ByteArray.size_push] at hsz
      exact ⟨by omega, by omega⟩
  unfold packStep; dsimp only
  have hadd : (s.2.2 + 26).toNat = s.2.2.toNat + 26 := by
    rw [UInt64.toNat_add]; change (s.2.2.toNat + 26) % 2 ^ 64 = s.2.2.toNat + 26
    exact Nat.mod_eq_of_lt (by omega)
  have ⟨h1, h2⟩ := hwhile steps s.1 (s.2.1 ||| (l[i]! <<< s.2.2)) (s.2.2 + 26) hle (by omega) (by omega)
  exact ⟨h1, by omega⟩

/-- `Ed25519.Fe.toBytes` ALWAYS produces a 32-byte canonical field encoding. -/
theorem fe_toBytes_size (a : Ed25519.Fe) : (Ed25519.Fe.toBytes a).size = 32 := by
  have hpack : ∀ (l : Array UInt64),
      ((List.range' 0 10 1).foldl (packStep l) (ByteArray.emptyWithCapacity 32, (0 : UInt64), (0 : UInt64))).1.size = 32 := by
    intro l
    have hlr : List.range' 0 10 1 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
    rw [hlr]; simp only [List.foldl]
    generalize h0 : (ByteArray.emptyWithCapacity 32, (0 : UInt64), (0 : UInt64)) = s0
    have hs0 : s0.1.size = 0 ∧ s0.2.2.toNat = 0 := by rw [← h0]; exact ⟨rfl, rfl⟩
    generalize h1 : packStep l s0 0 = s1
    have hs1 : s1.1.size = 3 ∧ s1.2.2.toNat = 2 := by
      rw [← h1]; have ⟨a, b⟩ := packStep_spec l 0 s0 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h2 : packStep l s1 1 = s2
    have hs2 : s2.1.size = 6 ∧ s2.2.2.toNat = 4 := by
      rw [← h2]; have ⟨a, b⟩ := packStep_spec l 1 s1 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h3 : packStep l s2 2 = s3
    have hs3 : s3.1.size = 9 ∧ s3.2.2.toNat = 6 := by
      rw [← h3]; have ⟨a, b⟩ := packStep_spec l 2 s2 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h4 : packStep l s3 3 = s4
    have hs4 : s4.1.size = 13 ∧ s4.2.2.toNat = 0 := by
      rw [← h4]; have ⟨a, b⟩ := packStep_spec l 3 s3 4 (by omega) (by omega) (by omega) (by omega); omega
    generalize h5 : packStep l s4 4 = s5
    have hs5 : s5.1.size = 16 ∧ s5.2.2.toNat = 2 := by
      rw [← h5]; have ⟨a, b⟩ := packStep_spec l 4 s4 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h6 : packStep l s5 5 = s6
    have hs6 : s6.1.size = 19 ∧ s6.2.2.toNat = 4 := by
      rw [← h6]; have ⟨a, b⟩ := packStep_spec l 5 s5 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h7 : packStep l s6 6 = s7
    have hs7 : s7.1.size = 22 ∧ s7.2.2.toNat = 6 := by
      rw [← h7]; have ⟨a, b⟩ := packStep_spec l 6 s6 3 (by omega) (by omega) (by omega) (by omega); omega
    generalize h8 : packStep l s7 7 = s8
    have hs8 : s8.1.size = 26 ∧ s8.2.2.toNat = 0 := by
      rw [← h8]; have ⟨a, b⟩ := packStep_spec l 7 s7 4 (by omega) (by omega) (by omega) (by omega); omega
    generalize h9 : packStep l s8 8 = s9
    have hs9 : s9.1.size = 29 ∧ s9.2.2.toNat = 2 := by
      rw [← h9]; have ⟨a, b⟩ := packStep_spec l 8 s8 3 (by omega) (by omega) (by omega) (by omega); omega
    have ⟨a, _⟩ := packStep_spec l 9 s9 3 (by omega) (by omega) (by omega) (by omega)
    omega
  have hbind : ∀ {α : Type} {x : Id α} {f : α → Id ByteArray},
      (∀ v, (f v).run.size = 32) → (x >>= f).run.size = 32 := fun h => h _
  rw [Ed25519.Fe.toBytes]
  apply hbind; intro l1
  apply hbind; intro l2
  apply hbind; intro q3
  apply hbind; intro l4
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hr : List.range' [0:10].start [0:10].size [0:10].step = List.range' 0 10 1 := rfl
  rw [hr]
  exact hpack _

-- ============================================================================
-- Section 2: Twisted Edwards Neutral Element, Negation, and Encoding Laws
-- ============================================================================

/-- Neutral element `Point.identity` has affine coordinates `(X/Z, Y/Z) = (0, 1)` and `T = 0`. -/
theorem point_identity_coords :
    Ed25519.Point.identity.x = Ed25519.Fe.zero ∧
    Ed25519.Point.identity.y = Ed25519.Fe.one ∧
    Ed25519.Point.identity.z = Ed25519.Fe.one ∧
    Ed25519.Point.identity.t = Ed25519.Fe.zero :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `Point.neg` preserves `y, z` identically and is an involution modulo `2^255 - 19` on `x, t`. -/
theorem point_neg_neg_mod {p : Ed25519.Point}
    (hx : FeBounded p.x (2 ^ 27)) (ht : FeBounded p.t (2 ^ 27)) :
    (Ed25519.Point.neg (Ed25519.Point.neg p)).y = p.y ∧
    (Ed25519.Point.neg (Ed25519.Point.neg p)).z = p.z ∧
    feVal (Ed25519.Point.neg (Ed25519.Point.neg p)).x % p25519 = feVal p.x % p25519 ∧
    feVal (Ed25519.Point.neg (Ed25519.Point.neg p)).t % p25519 = feVal p.t % p25519 := by
  rw [Ed25519.Point.neg, Ed25519.Point.neg]
  exact ⟨rfl, rfl, (fe_neg_neg_mod hx).2, (fe_neg_neg_mod ht).2⟩

/-- `Point.encode` always outputs a 32-byte compressed point. -/
theorem point_encode_size (p : Ed25519.Point) : (Ed25519.Point.encode p).size = 32 := by
  rw [Ed25519.Point.encode]
  have h : ∀ (y : Ed25519.Fe) (sign : UInt8),
      ((Ed25519.Fe.toBytes y).set! 31 ((Ed25519.Fe.toBytes y)[31]! ||| sign)).size = 32 := by
    intro y sign; rw [ByteArray.size_set!, fe_toBytes_size]
  exact h _ _

/-- `Point.decode` strictly rejects any byte array whose length is not 32. -/
theorem point_decode_rejects_bad_len {b : ByteArray} (h : b.size ≠ 32) :
    Ed25519.Point.decode b = none := by
  rw [Ed25519.Point.decode]
  have hc : (b.size != 32) = true := bne_iff_ne.mpr h
  have hite : ∀ {α : Type} (c : Bool) (t e : α), c = true → (if c = true then t else e) = t :=
    fun c _ _ h => by rw [h]; rfl
  exact hite _ _ _ hc

/-- `Point.isOnCurve` strictly rejects any byte array whose length is not 32. -/
theorem point_isOnCurve_rejects_bad_len {b : ByteArray} (h : b.size ≠ 32) :
    Ed25519.Point.isOnCurve b = false := by
  rw [Ed25519.Point.isOnCurve]
  have hc : (b.size != 32) = true := bne_iff_ne.mpr h
  have hite : ∀ {α : Type} (c : Bool) (t e : α), c = true → (if c = true then t else e) = t :=
    fun c _ _ h => by rw [h]; rfl
  exact hite _ _ _ hc

/-- `Point.table p` always has size 16 (`0P .. 15P`) with `table[0]! = Point.identity`. -/
theorem point_table_size_and_zero (p : Ed25519.Point) :
    (Ed25519.Point.table p).size = 16 ∧ (Ed25519.Point.table p)[0]! = Ed25519.Point.identity := by
  unfold Ed25519.Point.table; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hfold : ∀ (l : List Nat) (acc : Array Ed25519.Point),
      acc.size > 0 → acc[0]! = Ed25519.Point.identity →
      let res := l.foldl (fun t i => t.push (Ed25519.Point.add t[i - 1]! p)) acc
      res.size = acc.size + l.length ∧ res[0]! = Ed25519.Point.identity := by
    intro l; induction l with
    | nil => intro acc _ h0; exact ⟨by simp, h0⟩
    | cons x xs ih =>
      intro acc hpos h0; dsimp only [List.foldl]
      have hpos' : (acc.push (Ed25519.Point.add acc[x - 1]! p)).size > 0 := by rw [Array.size_push]; omega
      have h0' : (acc.push (Ed25519.Point.add acc[x - 1]! p))[0]! = Ed25519.Point.identity := by
        rw [getElem!_pos (acc.push (Ed25519.Point.add acc[x - 1]! p)) 0 hpos', Array.getElem_push_lt hpos, ← getElem!_pos acc 0 hpos]; exact h0
      have ⟨hsz, hget⟩ := ih _ hpos' h0'
      rw [Array.size_push] at hsz
      exact ⟨by rw [hsz, List.length_cons]; omega, hget⟩
  have ⟨hsz, h0⟩ := hfold (List.range' [1:16].start [1:16].size [1:16].step)
    ((Array.emptyWithCapacity 16).push Ed25519.Point.identity) (by decide) rfl
  have hlen : (List.range' [1:16].start [1:16].size [1:16].step).length = 15 := rfl
  have hinit : ((Array.emptyWithCapacity 16).push Ed25519.Point.identity).size = 1 := rfl
  exact ⟨by omega, h0⟩

/-- Every 4-bit scalar digit extracted by `Ed25519.nibble` lies in `[0, 15]`. -/
theorem nibble_lt_16 (s : ByteArray) (i : Nat) : Ed25519.nibble s i < 16 := by
  unfold Ed25519.nibble
  split
  · rw [UInt8.toNat_and]
    have h15 : (15 : UInt8).toNat = 2 ^ 4 - 1 := rfl
    rw [h15, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  · rw [UInt8.toNat_shiftRight]
    have hlt : (s[i / 2]!).toNat < 256 := (s[i / 2]!).toBitVec.isLt
    have h4 : (4 : UInt8).toNat % 8 = 4 := rfl
    rw [h4, Nat.shiftRight_eq_div_pow]; omega

-- ============================================================================
-- Section 3: Canonical Scalar `S < L` Non-Malleability & Strict `Ed25519.verify`
-- ============================================================================

/-- Ed25519 prime-order subgroup size `L = 2^252 + 27742317777372353535851937790883648493`. -/
def orderL : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- Value of four little-endian 64-bit words as a 256-bit natural number. -/
def wordsVal (r0 r1 r2 r3 : UInt64) : Nat :=
  r0.toNat + 2 ^ 64 * r1.toNat + 2 ^ 128 * r2.toNat + 2 ^ 192 * r3.toNat

/-- Value of a 32-byte little-endian scalar. -/
def scalarVal (s : ByteArray) : Nat :=
  wordsVal (Ed25519.Fe.le64 s 0) (Ed25519.Fe.le64 s 8) (Ed25519.Fe.le64 s 16) (Ed25519.Fe.le64 s 24)

/-- `Ed25519.l0, l1, 0, l3` encode the exact Ed25519 group order `L`, with `2^252 < L < 2^253` and `L` odd. -/
theorem orderL_words_spec :
    wordsVal Ed25519.l0 Ed25519.l1 0 Ed25519.l3 = orderL ∧
    2 ^ 252 < orderL ∧ orderL < 2 ^ 253 ∧ orderL % 2 = 1 := by
  decide

/-- **Exact 256-bit comparison specification**: `Ed25519.geL r0 r1 r2 r3 = true ↔ orderL ≤ wordsVal r0 r1 r2 r3`. -/
theorem geL_iff (r0 r1 r2 r3 : UInt64) :
    Ed25519.geL r0 r1 r2 r3 = true ↔ orderL ≤ wordsVal r0 r1 r2 r3 := by
  unfold Ed25519.geL wordsVal
  have hl : orderL = Ed25519.l0.toNat + 2 ^ 64 * Ed25519.l1.toNat + 2 ^ 192 * Ed25519.l3.toNat := by decide
  rw [hl]
  have h0 : r0.toNat < 2 ^ 64 := r0.toBitVec.isLt
  have h1 : r1.toNat < 2 ^ 64 := r1.toBitVec.isLt
  have h2 : r2.toNat < 2 ^ 64 := r2.toBitVec.isLt
  have h3 : r3.toNat < 2 ^ 64 := r3.toBitVec.isLt
  have hl0 : Ed25519.l0.toNat < 2 ^ 64 := by decide
  have hl1 : Ed25519.l1.toNat < 2 ^ 64 := by decide
  have hne : ∀ x y : UInt64, ((x != y) = true) ↔ x.toNat ≠ y.toNat := by
    intro x y; rw [bne_iff_ne]; constructor
    · intro h he; exact h (uint64_eq_of_toNat he)
    · intro h he; exact h (congrArg UInt64.toNat he)
  by_cases h3e : r3 = Ed25519.l3
  · subst h3e
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2e : r2 = 0
    · subst h2e
      have hz : (0 : UInt64).toNat = 0 := rfl
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hz, Nat.mul_zero, Nat.add_zero]
      by_cases h1e : r1 = Ed25519.l1
      · subst h1e
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        change Ed25519.l0.toNat ≤ r0.toNat ↔ _
        omega
      · have h1ne : (r1 != Ed25519.l1) = true := bne_iff_ne.mpr h1e
        have h1nat : r1.toNat ≠ Ed25519.l1.toNat := (hne _ _).mp h1ne
        simp only [h1ne, ↓reduceIte, decide_eq_true_eq]
        change Ed25519.l1.toNat < r1.toNat ↔ _
        omega
    · have h2ne : (r2 != 0) = true := bne_iff_ne.mpr h2e
      have h2nat : r2.toNat ≠ 0 := (hne _ _).mp h2ne
      simp only [h2ne, ↓reduceIte, true_iff]
      omega
  · have h3ne : (r3 != Ed25519.l3) = true := bne_iff_ne.mpr h3e
    have h3nat : r3.toNat ≠ Ed25519.l3.toNat := (hne _ _).mp h3ne
    simp only [h3ne, ↓reduceIte, decide_eq_true_eq]
    change Ed25519.l3.toNat < r3.toNat ↔ _
    omega

/-- **Canonical scalar non-malleability specification**:
`Ed25519.scIsCanonical s = true` if and only if the 256-bit little-endian integer `S` is strictly `< L`. -/
theorem scIsCanonical_iff (s : ByteArray) :
    Ed25519.scIsCanonical s = true ↔ scalarVal s < orderL := by
  unfold Ed25519.scIsCanonical scalarVal
  cases hge : Ed25519.geL (Ed25519.Fe.le64 s 0) (Ed25519.Fe.le64 s 8) (Ed25519.Fe.le64 s 16) (Ed25519.Fe.le64 s 24) with
  | true =>
    have h := (geL_iff _ _ _ _).mp hge
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]; omega
  | false =>
    simp only [Bool.not_false, true_iff]
    by_cases hlt : wordsVal (Ed25519.Fe.le64 s 0) (Ed25519.Fe.le64 s 8) (Ed25519.Fe.le64 s 16) (Ed25519.Fe.le64 s 24) < orderL
    · exact hlt
    · rw [(geL_iff _ _ _ _).mpr (Nat.le_of_not_lt hlt)] at hge; cases hge

/-- `Ed25519.words` always produces a 32-byte little-endian scalar encoding. -/
theorem words_size (r0 r1 r2 r3 : UInt64) : (Ed25519.words r0 r1 r2 r3).size = 32 := by
  unfold Ed25519.words; dsimp only [Id.run, Bind.bind, Pure.pure]
  have hinner : ∀ (w : UInt64) (acc : ByteArray),
      (forIn (m := Id) [0:8] acc fun i out => .yield (out.push (w >>> (i.toUInt64 * 8)).toUInt8)).size =
        acc.size + 8 := by
    intro w acc; rw [range_forIn_yield, foldl_push_byte_size]; simp [List.length_range']
  rw [← Array.forIn_toList, list_forIn_yield_eq_foldl]
  have hl : (#[r0, r1, r2, r3] : Array UInt64).toList = [r0, r1, r2, r3] := rfl
  rw [hl]; simp only [List.foldl, hinner]
  have h0 : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
  omega

/-- `Ed25519.scReduce` always produces a 32-byte scalar. -/
theorem scReduce_size (h : ByteArray) : (Ed25519.scReduce h).size = 32 := by
  unfold Ed25519.scReduce; dsimp only [Id.run, Bind.bind, Pure.pure]
  exact words_size _ _ _ _

/-- `Ed25519.scMulAdd` always produces a 32-byte scalar. -/
theorem scMulAdd_size (a b c : ByteArray) : (Ed25519.scMulAdd a b c).size = 32 := by
  unfold Ed25519.scMulAdd; dsimp only [Id.run, Bind.bind, Pure.pure]
  exact scReduce_size _

/-- `Ed25519.publicKey` always produces a 32-byte public key. -/
theorem publicKey_size (seed : ByteArray) : (Ed25519.publicKey seed).size = 32 :=
  point_encode_size _

/-- `Ed25519.sign` always produces a 64-byte signature (`R || S`). -/
theorem sign_size (seed pk msg : ByteArray) : (Ed25519.sign seed pk msg).size = 64 := by
  unfold Ed25519.sign
  rw [ByteArray.size_append, point_encode_size, scMulAdd_size]

/-- **RFC 8032 §5.1.5 key expansion clamping**: `expandSeed` clears the low 3 bits of byte 0,
clears bit 255, and sets bit 254 on the derived secret scalar. -/
theorem expandSeed_clamping (seed : ByteArray) (hsz : (Sha512.hash seed).size = 64) :
    let a := (Ed25519.expandSeed seed).1
    a.size = 32 ∧ a[0]! &&& 7 = 0 ∧ a[31]! &&& 128 = 0 ∧ a[31]! &&& 64 = 64 := by
  unfold Ed25519.expandSeed; dsimp only
  have hbase : ((Sha512.hash seed).extract 0 32).size = 32 := by
    rw [ByteArray.size_extract, hsz]; omega
  have hs1 : ∀ (v : UInt8), (((Sha512.hash seed).extract 0 32).set! 0 v).size = 32 := fun v => by
    rw [ByteArray.size_set!, hbase]
  have hget_eq : ∀ (b : ByteArray) (i : Nat) (v : UInt8), i < b.size → (b.set! i v)[i]! = v := by
    intro b i v hi; rw [getElem!_pos _ i (by rw [ByteArray.size_set!]; exact hi)]
    exact ByteArray.getElem_set!_self b i v hi
  have hget_ne : ∀ (b : ByteArray) (i j : Nat) (v : UInt8), i ≠ j → j < b.size → (b.set! i v)[j]! = b[j]! := by
    intro b i j v hne hj; rw [getElem!_pos _ j (by rw [ByteArray.size_set!]; exact hj), getElem!_pos b j hj]
    exact ByteArray.getElem_set!_ne b i j v hne hj
  refine ⟨by rw [ByteArray.size_set!, hs1 _], ?_, ?_, ?_⟩
  · rw [hget_ne _ 31 0 _ (by omega) (by rw [hs1 _]; omega), hget_eq _ 0 _ (by omega)]
    have h : ∀ x : UInt8, (x &&& 248) &&& 7 = 0 := by intro x; revert x; decide
    exact h _
  · rw [hget_eq _ 31 _ (by rw [hs1 _]; omega)]
    have h : ∀ x : UInt8, (x &&& 127 ||| 64) &&& 128 = 0 := by intro x; revert x; decide
    exact h _
  · rw [hget_eq _ 31 _ (by rw [hs1 _]; omega)]
    have h : ∀ x : UInt8, (x &&& 127 ||| 64) &&& 64 = 64 := by intro x; revert x; decide
    exact h _

/-- Strict `Ed25519.verify` rejects any public key whose length is not 32 bytes. -/
theorem verify_rejects_bad_pk_len {pk sig msg : ByteArray} (h : pk.size ≠ 32) :
    Ed25519.verify pk sig msg = false := by
  rw [Ed25519.verify]
  have hc : (pk.size != 32 || sig.size != 64) = true := by
    rw [bne_iff_ne.mpr h]; rfl
  exact id_ite_true _ _ _ hc

/-- Strict `Ed25519.verify` rejects any signature whose length is not 64 bytes. -/
theorem verify_rejects_bad_sig_len {pk sig msg : ByteArray} (h : sig.size ≠ 64) :
    Ed25519.verify pk sig msg = false := by
  rw [Ed25519.verify]
  have hc : (pk.size != 32 || sig.size != 64) = true := by
    rw [bne_iff_ne.mpr h, Bool.or_true]
  exact id_ite_true _ _ _ hc

/-- Strict `Ed25519.verify` rejects any signature with non-canonical scalar `S ≥ L` (malleability defense). -/
theorem verify_rejects_noncanonical_s {pk sig msg : ByteArray}
    (hge : orderL ≤ scalarVal (sig.extract 32 64)) :
    Ed25519.verify pk sig msg = false := by
  rw [Ed25519.verify]
  by_cases hlen : (pk.size != 32 || sig.size != 64) = true
  · exact id_ite_true _ _ _ hlen
  · have hlen' : (pk.size != 32 || sig.size != 64) = false := by
      cases h : pk.size != 32 || sig.size != 64 <;> simp_all
    rw [id_ite_false _ _ _ hlen']
    have hnotcan : Ed25519.scIsCanonical (sig.extract 32 64) = false := by
      cases h : Ed25519.scIsCanonical (sig.extract 32 64) with
      | false => rfl
      | true => have hlt := (scIsCanonical_iff _).mp h; omega
    have hc : (!Ed25519.scIsCanonical (sig.extract 32 64)) = true := by rw [hnotcan]; rfl
    exact id_ite_true _ _ _ hc

private theorem id_bool_true_of_if {c : Bool} {t k : Id Bool}
    (ht : t.run = false) (h : (if c = true then t else k).run = true) :
    c = false ∧ k.run = true := by
  cases c with
  | true => simp only [↓reduceIte] at h; rw [ht] at h; cases h
  | false => exact ⟨rfl, h⟩

private theorem id_bool_true_of_have {α : Type} {v : α} {k : α → Id Bool}
    (h : (have x := v; k x).run = true) : (k v).run = true := h

private theorem id_bool_true_of_opt_point {o : Option Ed25519.Point}
    {t : Unit → Id Bool} {k : Ed25519.Point → Id Bool}
    (ht : (t ()).run = false)
    (h : (Ed25519.verify.match_1 (fun _ => Id Bool) o t k).run = true) :
    ∃ p, o = some p ∧ (k p).run = true := by
  cases o with
  | none => dsimp only [Ed25519.verify.match_1] at h; rw [ht] at h; cases h
  | some p => exact ⟨p, rfl, h⟩

/-- **Strict Ed25519 Soundness Preconditions**:
Whenever `Ed25519.verify pk sig msg = true`, ALL RFC 8032 + Solana strict checks hold:
1. `pk.size = 32` and `sig.size = 64`.
2. **Non-malleability**: scalar `S = sig[32..64)` is strictly canonical (`scalarVal < orderL`).
3. Both `pk` and `R = sig[0..32)` decode to valid curve points `a, r`.
4. **Small-order rejection**: neither `a` nor `r` lies in the 8-torsion subgroup. -/
theorem verify_accept_preconditions {pk sig msg : ByteArray}
    (h : Ed25519.verify pk sig msg = true) :
    pk.size = 32 ∧
    sig.size = 64 ∧
    scalarVal (sig.extract 32 64) < orderL ∧
    ∃ a r, Ed25519.Point.decode pk = some a ∧
           Ed25519.Point.decode (sig.extract 0 32) = some r ∧
           Ed25519.Point.isSmallOrder a = false ∧
           Ed25519.Point.isSmallOrder r = false := by
  rw [Ed25519.verify] at h
  have ⟨hlen, h⟩ := id_bool_true_of_if rfl h
  have hpk : pk.size = 32 := by
    by_cases h0 : pk.size = 32; · exact h0
    · simp [h0] at hlen
  have hsig : sig.size = 64 := by
    by_cases h0 : sig.size = 64; · exact h0
    · simp [h0] at hlen
  have h := id_bool_true_of_have h
  have h := id_bool_true_of_have h
  have ⟨hcan_b, h⟩ := id_bool_true_of_if rfl h
  have hcan : scalarVal (sig.extract 32 64) < orderL := by
    apply (scIsCanonical_iff _).mp
    cases hc : Ed25519.scIsCanonical (sig.extract 32 64) <;> simp_all
  have ⟨a, ha, h⟩ := id_bool_true_of_opt_point rfl h
  have ⟨r, hr, h⟩ := id_bool_true_of_opt_point rfl h
  have ⟨hsm, _⟩ := id_bool_true_of_if rfl h
  have hna : Ed25519.Point.isSmallOrder a = false := by
    cases h0 : Ed25519.Point.isSmallOrder a <;> simp_all
  have hnr : Ed25519.Point.isSmallOrder r = false := by
    cases h0 : Ed25519.Point.isSmallOrder r <;> simp_all
  exact ⟨hpk, hsig, hcan, a, r, ha, hr, hna, hnr⟩

-- ============================================================================
-- Section 4: Sui ZIP-215 Verification & Batch Verification (`Ed25519Zip215`)
-- ============================================================================

private theorem ite_true_pure {α : Type} (c : Bool) (t e : α) (hc : c = true) :
    (if c = true then t else e) = t := by rw [hc]; rfl

private theorem ite_false_pure {α : Type} (c : Bool) (t e : α) (hc : c = false) :
    (if c = true then t else e) = e := by rw [hc]; rfl

/-- `Ed25519Zip215.verifyDecoded` strictly rejects signatures whose length is not 64 bytes. -/
theorem zip215_verifyDecoded_rejects_bad_sig_len (a : Ed25519.Point) {pk msg sig : ByteArray}
    (h : sig.size ≠ 64) :
    Ed25519Zip215.verifyDecoded a pk msg sig = false := by
  rw [Ed25519Zip215.verifyDecoded]
  exact ite_true_pure _ _ _ (bne_iff_ne.mpr h)

/-- `Ed25519Zip215.verifyDecoded` strictly rejects non-canonical scalars `S ≥ L` (ZIP-215 non-malleability). -/
theorem zip215_verifyDecoded_rejects_noncanonical_s (a : Ed25519.Point) {pk msg sig : ByteArray}
    (hge : orderL ≤ scalarVal (sig.extract 32 64)) :
    Ed25519Zip215.verifyDecoded a pk msg sig = false := by
  rw [Ed25519Zip215.verifyDecoded]
  by_cases hlen : (sig.size != 64) = true
  · exact ite_true_pure _ _ _ hlen
  · have hlen' : (sig.size != 64) = false := by cases h : sig.size != 64 <;> simp_all
    rw [ite_false_pure _ _ _ hlen']
    have hnotcan : Ed25519.scIsCanonical (sig.extract 32 64) = false := by
      cases h : Ed25519.scIsCanonical (sig.extract 32 64) with
      | false => rfl
      | true => have hlt := (scIsCanonical_iff _).mp h; omega
    have hc : (!Ed25519.scIsCanonical (sig.extract 32 64)) = true := by rw [hnotcan]; rfl
    exact ite_true_pure _ _ _ hc

/-- Whenever `Ed25519Zip215.verifyDecoded` accepts, `sig.size = 64`, `S < L` is canonical, and `R` decodes. -/
theorem zip215_verifyDecoded_accept_preconditions {a : Ed25519.Point} {pk msg sig : ByteArray}
    (h : Ed25519Zip215.verifyDecoded a pk msg sig = true) :
    sig.size = 64 ∧
    scalarVal (sig.extract 32 64) < orderL ∧
    ∃ r, Ed25519.Point.decode (sig.extract 0 32) = some r := by
  rw [Ed25519Zip215.verifyDecoded] at h
  have hif : ∀ {c : Bool} {k : Bool}, (if c = true then false else k) = true → c = false ∧ k = true := by
    intro c k hk; cases c <;> simp_all
  have ⟨hlen, h⟩ := hif h
  have hsig : sig.size = 64 := by
    by_cases h0 : sig.size = 64; · exact h0
    · simp [h0] at hlen
  have ⟨hcan_b, h⟩ := hif h
  have hcan : scalarVal (sig.extract 32 64) < orderL := by
    apply (scIsCanonical_iff _).mp
    cases hc : Ed25519.scIsCanonical (sig.extract 32 64) <;> simp_all
  have hmatch : ∀ (o : Option Ed25519.Point) (k : Ed25519.Point → Bool),
      (match o with | none => false | some r => k r) = true → ∃ r, o = some r := by
    intro o k hk; cases o with | none => simp at hk | some r => exact ⟨r, rfl⟩
  exact ⟨hsig, hcan, hmatch _ _ h⟩

/-- `Ed25519Zip215.verify` returns error code `1` (`pk:InvalidInput`) iff `pk` fails curve decoding. -/
theorem zip215_verify_bad_pk {pk msg sig : ByteArray} (h : Ed25519.Point.decode pk = none) :
    Ed25519Zip215.verify pk msg sig = 1 := by
  unfold Ed25519Zip215.verify; rw [h]

/-- `Ed25519Zip215.verify` accepts (code `0`) iff `pk` decodes to `a` and `verifyDecoded` accepts. -/
theorem zip215_verify_accept_iff (pk msg sig : ByteArray) :
    Ed25519Zip215.verify pk msg sig = 0 ↔
      ∃ a, Ed25519.Point.decode pk = some a ∧ Ed25519Zip215.verifyDecoded a pk msg sig = true := by
  unfold Ed25519Zip215.verify
  cases hd : Ed25519.Point.decode pk with
  | none => simp
  | some a =>
    cases hv : Ed25519Zip215.verifyDecoded a pk msg sig with
    | true => simp
    | false => simp

/-- Whenever `Ed25519Zip215.verify` accepts (`= 0`), `pk` is 32 bytes, `sig` is 64 bytes, and `S < L` is canonical. -/
theorem zip215_verify_accept_preconditions {pk msg sig : ByteArray}
    (h : Ed25519Zip215.verify pk msg sig = 0) :
    pk.size = 32 ∧ sig.size = 64 ∧ scalarVal (sig.extract 32 64) < orderL := by
  rcases (zip215_verify_accept_iff pk msg sig).mp h with ⟨a, ha, hv⟩
  have hpk : pk.size = 32 := by
    by_cases h32 : pk.size = 32; · exact h32
    · rw [point_decode_rejects_bad_len h32] at ha; cases ha
  have ⟨hsig, hcan, _⟩ := zip215_verifyDecoded_accept_preconditions hv
  exact ⟨hpk, hsig, hcan⟩

/-- `Ed25519Zip215.verifySlices` returns code `1` for any key not 32 bytes long. -/
theorem zip215_verifySlices_rejects_bad_pk_len {pk msg sig : ByteArray} (h : pk.size ≠ 32) :
    Ed25519Zip215.verifySlices pk msg sig = 1 := by
  rw [Ed25519Zip215.verifySlices]; exact ite_true_pure _ _ _ (bne_iff_ne.mpr h)

/-- `Ed25519Zip215.verifySlices` returns code `2` (`sig:InvalidInput`) when `pk` decodes but `sig.size ≠ 64`. -/
theorem zip215_verifySlices_rejects_bad_sig_len {pk msg sig : ByteArray} {a : Ed25519.Point}
    (hpk : pk.size = 32) (hsig : sig.size ≠ 64) (hdec : Ed25519.Point.decode pk = some a) :
    Ed25519Zip215.verifySlices pk msg sig = 2 := by
  unfold Ed25519Zip215.verifySlices
  have h1 : (pk.size != 32) = false := by rw [hpk]; rfl
  have h2 : (sig.size != 64) = true := bne_iff_ne.mpr hsig
  simp [h1, h2, hdec]

/-- `Ed25519Zip215.verifySlices` accepts (`= 0`) iff `pk.size = 32`, `sig.size = 64`, and `verify` accepts. -/
theorem zip215_verifySlices_accept_iff (pk msg sig : ByteArray) :
    Ed25519Zip215.verifySlices pk msg sig = 0 ↔
      pk.size = 32 ∧ sig.size = 64 ∧ Ed25519Zip215.verify pk msg sig = 0 := by
  unfold Ed25519Zip215.verifySlices
  by_cases h1 : pk.size = 32
  · have hb1 : (pk.size != 32) = false := by rw [h1]; rfl
    rw [ite_false_pure _ _ _ hb1]
    simp only [h1, true_and]
    by_cases h2 : sig.size = 64
    · have hb2 : (sig.size != 64) = false := by rw [h2]; rfl
      rw [ite_false_pure _ _ _ hb2]; simp [h2]
    · have hb2 : (sig.size != 64) = true := bne_iff_ne.mpr h2
      rw [ite_true_pure _ _ _ hb2]
      simp only [h2, false_and, iff_false]
      cases Ed25519.Point.decode pk <;> simp
  · have hb1 : (pk.size != 32) = true := bne_iff_ne.mpr h1
    rw [ite_true_pure _ _ _ hb1]; simp [h1]

/-- `Ed25519Zip215.verifyBatch` rejects empty batches with error code `5` (`verify:InvalidInput`). -/
theorem zip215_verifyBatch_rejects_empty (pks msgs sigs : Array ByteArray) (h : sigs.size = 0) :
    Ed25519Zip215.verifyBatch pks msgs sigs = 5 := by
  rw [Ed25519Zip215.verifyBatch]
  have hc : (sigs.size == 0 || pks.size != sigs.size || pks.size != msgs.size) = true := by
    rw [h]; rfl
  exact id_ite_true _ _ _ hc

/-- `Ed25519Zip215.verifyBatch` rejects mismatched array lengths with error code `5`. -/
theorem zip215_verifyBatch_rejects_len_mismatch (pks msgs sigs : Array ByteArray)
    (h : pks.size ≠ sigs.size ∨ pks.size ≠ msgs.size) :
    Ed25519Zip215.verifyBatch pks msgs sigs = 5 := by
  rw [Ed25519Zip215.verifyBatch]
  have hc : (sigs.size == 0 || pks.size != sigs.size || pks.size != msgs.size) = true := by
    rcases h with h1 | h2
    · rw [bne_iff_ne.mpr h1, Bool.or_true, Bool.true_or]
    · rw [bne_iff_ne.mpr h2, Bool.or_true]
  exact id_ite_true _ _ _ hc

private theorem forIn_batch_check (l : List Nat) (pks msgs sigs : Array ByteArray) :
    (forIn (m := Id) l (none, ()) fun i _ =>
      if (Ed25519Zip215.verify pks[i]! msgs[i]! sigs[i]! != 0) = true
      then ForInStep.done (some 4, ())
      else ForInStep.yield (none, ())).1 =
    if l.all (fun i => Ed25519Zip215.verify pks[i]! msgs[i]! sigs[i]! == 0) then none else some 4 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases hv : (Ed25519Zip215.verify pks[x]! msgs[x]! sigs[x]! == 0) with
    | false =>
      have hne : (Ed25519Zip215.verify pks[x]! msgs[x]! sigs[x]! != 0) = true := by
        unfold bne; rw [hv]; rfl
      rw [hne]
      change some 4 = _
      simp only [List.all_cons, hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | true =>
      have hne : (Ed25519Zip215.verify pks[x]! msgs[x]! sigs[x]! != 0) = false := by
        unfold bne; rw [hv]; rfl
      rw [hne]
      change (forIn (m := Id) xs (none, ()) fun i _ =>
        if (Ed25519Zip215.verify pks[i]! msgs[i]! sigs[i]! != 0) = true
        then ForInStep.done (some 4, ())
        else ForInStep.yield (none, ())).1 = _
      simp only [List.all_cons, hv, Bool.true_and]
      exact ih

/-- **ZIP-215 Batch Verification Complete Specification**:
`Ed25519Zip215.verifyBatch pks msgs sigs = 0` iff the batch is non-empty, all three arrays have
equal length, and EVERY individual item `(pks[i]!, msgs[i]!, sigs[i]!)` passes `Ed25519Zip215.verify`. -/
theorem zip215_verifyBatch_accept_iff (pks msgs sigs : Array ByteArray) :
    Ed25519Zip215.verifyBatch pks msgs sigs = 0 ↔
      sigs.size ≠ 0 ∧ pks.size = sigs.size ∧ pks.size = msgs.size ∧
      ∀ i, i < pks.size → Ed25519Zip215.verify pks[i]! msgs[i]! sigs[i]! = 0 := by
  unfold Ed25519Zip215.verifyBatch
  by_cases hbad : sigs.size = 0 ∨ pks.size ≠ sigs.size ∨ pks.size ≠ msgs.size
  · have hc : (sigs.size == 0 || pks.size != sigs.size || pks.size != msgs.size) = true := by
      rcases hbad with h0 | h1 | h2
      · rw [h0]; rfl
      · rw [bne_iff_ne.mpr h1, Bool.or_true, Bool.true_or]
      · rw [bne_iff_ne.mpr h2, Bool.or_true]
    rw [id_ite_true _ _ _ hc]
    constructor
    · intro h5; cases h5
    · rintro ⟨h0, h1, h2, _⟩; rcases hbad with h | h | h <;> contradiction
  · have h0 : sigs.size ≠ 0 := fun c => hbad (Or.inl c)
    have h1 : pks.size = sigs.size := by
      by_cases he : pks.size = sigs.size; exact he; exact absurd (Or.inr (Or.inl he)) hbad
    have h2 : pks.size = msgs.size := by
      by_cases he : pks.size = msgs.size; exact he; exact absurd (Or.inr (Or.inr he)) hbad
    have hc : (sigs.size == 0 || pks.size != sigs.size || pks.size != msgs.size) = false := by
      have b0 : (sigs.size == 0) = false := by
        cases h : sigs.size == 0 with | false => rfl | true => rw [beq_iff_eq] at h; exact absurd h h0
      rw [b0, h1, bne_self_eq_false, ← h1, h2, bne_self_eq_false]; rfl
    rw [id_ite_false _ _ _ hc]
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hr : List.range' [0:pks.size].start [0:pks.size].size [0:pks.size].step =
        List.range' 0 pks.size 1 := by simp [Std.Legacy.Range.size]
    rw [hr, forIn_batch_check]
    cases hall : (List.range' 0 pks.size 1).all (fun i => Ed25519Zip215.verify pks[i]! msgs[i]! sigs[i]! == 0) with
    | true =>
      simp only [↓reduceIte, true_iff]
      refine ⟨h0, h1, h2, fun i hi => ?_⟩
      rw [List.all_eq_true] at hall
      have hmem : i ∈ List.range' 0 pks.size 1 := by rw [List.mem_range']; exact ⟨i, hi, by omega⟩
      exact beq_iff_eq.mp (hall i hmem)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h4; cases h4
      · rintro ⟨_, _, _, hall'⟩
        have ht : (List.range' 0 pks.size 1).all (fun i => Ed25519Zip215.verify pks[i]! msgs[i]! sigs[i]! == 0) = true := by
          rw [List.all_eq_true]; intro i hi
          rw [List.mem_range'] at hi; rcases hi with ⟨k, hk, rfl⟩
          rw [beq_iff_eq]; exact hall' (0 + 1 * k) (by omega)
        rw [ht] at hall; cases hall

end Proofs.CryptoCurve.Ed25519
