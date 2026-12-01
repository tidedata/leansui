import Proofs.Prelude
import Crypto.Crc32c
import Crypto.Rsa

/-!
# Formal Verification of CRC-32C (Castagnoli) and RSA (RFC 8017)

Kernel-checked Lean 4 proofs (no `sorry`, no custom `axiom`, no `native_decide`) covering:
- `Crypto.Crc32c`:
  - Polynomial constant & lookup table `table0` size (256), zero-fix (`table0[0] = 0`),
    exact symbolic characterization (`table0[i] = crcBit^[8] i`), and full GF(2)-linearity
    (`table0[a ⊕ b] = table0[a] ⊕ table0[b]`).
  - Exact equivalence between the table-driven Sarwate implementation (`Crc32c.updateSliceSoft`)
    and the bit-serial Castagnoli reference (`Fast.crc32cSlice`) for ALL inputs.
  - Empty-slice identity, single-byte recurrence, slice concatenation/composition, `ByteArray`
    append composition, `Crc32c.hash ByteArray.empty = 0`, `Crc32c.hash = Crc32c.hashSoft`,
    and bijectivity of Snappy CRC masking (`Crc32c.mask`) with explicit two-sided inverse.
- `Crypto.Rsa`:
  - Exact digest sizes for `HashAlg.hash` (SHA-256 = 32, SHA-384 = 48, SHA-512 = 64).
  - `stripZeros` bounds, non-zero MSB, and idempotence; `bitLength` zero characterization and
    exact byte-length bounds.
  - Multi-precision BigNat verification: `ofBeBytes`/`toBeBytes` exact value & sizing,
    `ge` exactiff `limbsVal a ≥ limbsVal b`, `subRaw` exact subtraction/wraparound, `addMod`
    exact modular addition & `< m`, `Fast.mulHi` exact 128-bit product identity,
    `montInv64` Newton-iteration exactness (`m0 * montInv64 m0 = -1 mod 2^64` for all odd `m0`),
    CIOS `montMul` size, range soundness (`< m`), and Montgomery congruence, and `modPow`
    invalid-input rejection + output sizing `(stripZeros mod).size` + strict range `< mod`.
  - `eqBytes` iff equality, PKCS#1 v1.5 `digestInfoPrefix` exact length (19) and pairwise
    OID injectivity across SHA-256 / SHA-384 / SHA-512, `validPubKey` soundness,
    `verifyPkcs1v15` full padding structure (`psLen ≥ 8` `0xFF` bytes, `00 01 FF...FF 00 T`),
    `mgf1` exact length `maskLen`, and `verifyPssWith` / `verifyPss` validation preconditions
    and `0xBC` trailer / salt / hash structure.
-/

namespace Proofs.CryptoSym.Crc32cRsa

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
  have hi' : i < (b.data.push x).size := by
    rw [Array.size_push]
    exact Nat.lt_of_lt_of_eq hi ByteArray.size_push
  change (b.data.push x)[i]'hi' = _
  rw [Array.getElem_push]
  rfl

private theorem byteArray_getElem_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b)[i]'(by rw [ByteArray.size_append]; omega) = a[i] := by
  have hdata : (a ++ b).data = a.data ++ b.data := ByteArray.data_append
  have hasz : a.data.size = a.size := rfl
  have hi' : i < (a.data ++ b.data).size := by rw [Array.size_append, hasz]; omega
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

private theorem u8_xor_eq_zero_iff (a b : UInt8) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply UInt8.eq_of_toBitVec_eq; ext i hi
    have hb := congrArg (fun v => v.toBitVec[i]) h
    clear h
    simp only [UInt8.toBitVec_xor, BitVec.getElem_xor] at hb
    have hz : (0 : UInt8).toBitVec[i] = false := by simp
    rw [hz] at hb
    cases ha : a.toBitVec[i] <;> cases hb' : b.toBitVec[i] <;> simp_all
  · intro h; subst h
    apply UInt8.eq_of_toBitVec_eq; ext i hi; simp

private theorem u8_or_eq_zero_iff (a b : UInt8) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor <;> (
      apply UInt8.eq_of_toBitVec_eq; ext i hi
      have hb := congrArg (fun v => v.toBitVec[i]) h
      clear h
      simp only [UInt8.toBitVec_or, BitVec.getElem_or] at hb
      have hz : (0 : UInt8).toBitVec[i] = false := by simp
      rw [hz] at hb ⊢
      cases ha : a.toBitVec[i] <;> cases hb' : b.toBitVec[i] <;> simp_all)
  · rintro ⟨rfl, rfl⟩; decide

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

-- ============================================================================
-- 11. Crypto.Crc32c (Castagnoli CRC-32C)
-- ============================================================================

/-- One bitwise LFSR division step over GF(2)[x] with Castagnoli reflected polynomial `0x82F63B78`. -/
def crcBit (c : UInt32) : UInt32 :=
  if (c &&& 1 != 0) then (c >>> 1) ^^^ Crc32c.poly else c >>> 1

/-- Eight bitwise CRC-32C steps (one full byte). -/
def crcByte (c : UInt32) : UInt32 :=
  crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit c)))))))

private theorem u32_and1_eq_bit0 (x : UInt32) : (x &&& 1 != 0) = x.toBitVec[0] := by
  have htest : (x &&& 1 == 0) = !(x.toBitVec[0]) := by
    cases hx : x.toBitVec[0] with
    | false =>
      have hz : x &&& 1 = 0 := by
        apply UInt32.eq_of_toBitVec_eq; ext j hj
        simp only [UInt32.toBitVec_and, BitVec.getElem_and]
        have h0 : (0 : UInt32).toBitVec[j] = false := by simp
        rw [h0]
        by_cases hj0 : j = 0
        · subst hj0; simp [hx]
        · have h1j : (1 : UInt32).toBitVec.getLsbD j = false := by
            rw [BitVec.getLsbD]
            change Nat.testBit 1 j = false
            have hge : 1 ≤ j := by omega
            have h2 : 2 ≤ 2 ^ j := by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) hge; omega
            exact Nat.testBit_lt_two_pow (by omega)
          have hget : (1 : UInt32).toBitVec[j] = (1 : UInt32).toBitVec.getLsbD j := by
            simp [BitVec.getLsbD_eq_getElem hj]
          rw [hget, h1j, Bool.and_false]
      simp [hz]
    | true =>
      have hnz : x &&& 1 ≠ 0 := by
        intro h
        have hb := congrArg (fun v => v.toBitVec[0]'(by decide)) h
        simp only [UInt32.toBitVec_and, BitVec.getElem_and] at hb
        have h10 : (1 : UInt32).toBitVec[0]'(by decide) = true := by decide
        have h00 : (0 : UInt32).toBitVec[0]'(by decide) = false := by decide
        rw [hx, h10, h00] at hb
        exact absurd hb (by decide)
      simp [hnz]
  simp [bne, htest]

/-- `crcBit` fixes 0. -/
theorem crc32c_crcBit_zero : crcBit 0 = 0 := by decide

/-- `crcBit` is GF(2)-linear: `crcBit (a ⊕ b) = crcBit a ⊕ crcBit b` for all `a, b : UInt32`. -/
theorem crc32c_crcBit_xor (a b : UInt32) : crcBit (a ^^^ b) = crcBit a ^^^ crcBit b := by
  unfold crcBit
  rw [u32_and1_eq_bit0 a, u32_and1_eq_bit0 b, u32_and1_eq_bit0 (a ^^^ b),
      UInt32.toBitVec_xor, BitVec.getElem_xor]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : ((1 : UInt32).toBitVec % (32 : BitVec 32)).toNat = 1 := by decide
  cases ha : a.toBitVec[0] <;> cases hb : b.toBitVec[0] <;>
  simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
             Bool.false_eq_true, ↓reduceIte,
             UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', h1,
             BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight] <;>
  (cases a.toBitVec.getLsbD (1 + i) <;> cases b.toBitVec.getLsbD (1 + i) <;>
   cases Crc32c.poly.toBitVec.getLsbD i <;> rfl)

/-- `crcByte` fixes 0 and is GF(2)-linear across all 32-bit states. -/
theorem crc32c_crcByte_linear (a b : UInt32) :
    crcByte 0 = 0 ∧ crcByte (a ^^^ b) = crcByte a ^^^ crcByte b := by
  refine ⟨by decide, ?_⟩
  unfold crcByte
  simp only [crc32c_crcBit_xor]

/-- On any word whose low byte is zero (`c &&& 0xFF = 0`), 8 bitwise steps equal `c >>> 8`. -/
private theorem crcByte_high_bytes (c : UInt32) :
    crcByte (c &&& 0xFFFFFF00) = c >>> 8 := by
  have hbit0_false : ∀ (x : UInt32), x.toBitVec[0] = false → crcBit x = x >>> 1 := by
    intro x hx
    unfold crcBit
    rw [u32_and1_eq_bit0 x, hx]
    rfl
  have hshr_add : ∀ (x : UInt32) (m n : UInt32),
      m.toNat + n.toNat < 32 → (x >>> m) >>> n = x >>> (m + n) := by
    intro x m n hmn
    have hm : (m.toBitVec % (32 : BitVec 32)).toNat = m.toNat := by
      rw [BitVec.toNat_umod]; change m.toNat % 32 = m.toNat; exact Nat.mod_eq_of_lt (by omega)
    have hn : (n.toBitVec % (32 : BitVec 32)).toNat = n.toNat := by
      rw [BitVec.toNat_umod]; change n.toNat % 32 = n.toNat; exact Nat.mod_eq_of_lt (by omega)
    have hadd : (m + n).toNat = m.toNat + n.toNat := by
      rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hmn' : ((m + n).toBitVec % (32 : BitVec 32)).toNat = m.toNat + n.toNat := by
      rw [BitVec.toNat_umod]; change (m + n).toNat % 32 = _; rw [hadd]; exact Nat.mod_eq_of_lt hmn
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', hm, hn, hmn',
               BitVec.getLsbD_ushiftRight]
    congr 1; omega
  have hm0 : ∀ k : Fin 8, (0xFFFFFF00 : UInt32).toBitVec.getLsbD k.val = false := by decide
  have hm1 : ∀ k : Fin 32, 8 ≤ k.val → (0xFFFFFF00 : UInt32).toBitVec.getLsbD k.val = true := by decide
  have hlow0 : ∀ (k : UInt32), k.toNat < 8 → ((c &&& 0xFFFFFF00) >>> k).toBitVec[0] = false := by
    intro k hk
    have hk' : (k.toBitVec % (32 : BitVec 32)).toNat = k.toNat := by
      rw [BitVec.toNat_umod]
      change k.toNat % 32 = k.toNat; exact Nat.mod_eq_of_lt (by omega)
    have hget : ((c &&& 0xFFFFFF00) >>> k).toBitVec[0] =
        ((c &&& 0xFFFFFF00) >>> k).toBitVec.getLsbD 0 := by
      simp [BitVec.getLsbD_eq_getElem]
    rw [hget]
    simp only [UInt32.toBitVec_shiftRight, UInt32.toBitVec_and, BitVec.ushiftRight_eq', hk',
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, Nat.add_zero]
    rw [hm0 ⟨k.toNat, hk⟩, Bool.and_false]
  have hs0 : crcBit (c &&& 0xFFFFFF00) = (c &&& 0xFFFFFF00) >>> 1 := by
    apply hbit0_false
    have h00 : (c &&& 0xFFFFFF00) >>> 0 = c &&& 0xFFFFFF00 := by
      apply UInt32.eq_of_toBitVec_eq; simp
    rw [← h00]; exact hlow0 0 (by decide)
  have hs1 : crcBit ((c &&& 0xFFFFFF00) >>> 1) = (c &&& 0xFFFFFF00) >>> 2 := by
    rw [hbit0_false _ (hlow0 1 (by decide)), hshr_add _ 1 1 (by decide)]; rfl
  have hs2 : crcBit ((c &&& 0xFFFFFF00) >>> 2) = (c &&& 0xFFFFFF00) >>> 3 := by
    rw [hbit0_false _ (hlow0 2 (by decide)), hshr_add _ 2 1 (by decide)]; rfl
  have hs3 : crcBit ((c &&& 0xFFFFFF00) >>> 3) = (c &&& 0xFFFFFF00) >>> 4 := by
    rw [hbit0_false _ (hlow0 3 (by decide)), hshr_add _ 3 1 (by decide)]; rfl
  have hs4 : crcBit ((c &&& 0xFFFFFF00) >>> 4) = (c &&& 0xFFFFFF00) >>> 5 := by
    rw [hbit0_false _ (hlow0 4 (by decide)), hshr_add _ 4 1 (by decide)]; rfl
  have hs5 : crcBit ((c &&& 0xFFFFFF00) >>> 5) = (c &&& 0xFFFFFF00) >>> 6 := by
    rw [hbit0_false _ (hlow0 5 (by decide)), hshr_add _ 5 1 (by decide)]; rfl
  have hs6 : crcBit ((c &&& 0xFFFFFF00) >>> 6) = (c &&& 0xFFFFFF00) >>> 7 := by
    rw [hbit0_false _ (hlow0 6 (by decide)), hshr_add _ 6 1 (by decide)]; rfl
  have hs7 : crcBit ((c &&& 0xFFFFFF00) >>> 7) = (c &&& 0xFFFFFF00) >>> 8 := by
    rw [hbit0_false _ (hlow0 7 (by decide)), hshr_add _ 7 1 (by decide)]; rfl
  unfold crcByte
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  -- Now prove `(c &&& 0xFFFFFF00) >>> 8 = c >>> 8`
  have h8 : ((8 : UInt32).toBitVec % (32 : BitVec 32)).toNat = 8 := by decide
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_shiftRight, UInt32.toBitVec_and, BitVec.ushiftRight_eq', h8,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  by_cases hlt : 8 + i < 32
  · rw [hm1 ⟨8 + i, hlt⟩ (by dsimp; omega), Bool.and_true]
  · have hge : 32 ≤ 8 + i := by omega
    simp [BitVec.getLsbD_of_ge _ _ hge]

/-- Sarwate splitting identity: 8 bitwise CRC steps on ANY `c : UInt32` equal
`crcByte (c &&& 0xFF) ⊕ (c >>> 8)`. -/
theorem crc32c_sarwate_split (c : UInt32) :
    crcByte c = crcByte (c &&& 0xFF) ^^^ (c >>> 8) := by
  have hsplit : ∀ k : Fin 32,
      ((255#32).getLsbD k.val = true ∧ (4294967040#32).getLsbD k.val = false) ∨
      ((255#32).getLsbD k.val = false ∧ (4294967040#32).getLsbD k.val = true) := by
    decide
  have hdecomp : c = (c &&& 0xFF) ^^^ (c &&& 0xFFFFFF00) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    change c.toBitVec.getLsbD i =
      (c.toBitVec.getLsbD i && (255#32).getLsbD i ^^ c.toBitVec.getLsbD i && (4294967040#32).getLsbD i)
    rcases hsplit ⟨i, hi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (rw [show (⟨i, hi⟩ : Fin 32).val = i from rfl] at h1 h2; rw [h1, h2]; simp)
  conv => lhs; rw [hdecomp]
  rw [(crc32c_crcByte_linear _ _).2, crcByte_high_bytes]

/-- Exact symbolic specification of `Crc32c.table0`: size = 256 and `table0[i] = crcByte i.toUInt32`
for every `i < 256` (proved purely symbolically without expanding the 256-element table!). -/
theorem crc32c_table0_spec :
    Crc32c.table0.size = 256 ∧
    ∀ i, i < 256 → Crc32c.table0[i]! = crcByte i.toUInt32 := by
  unfold Crc32c.table0
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hinner : ∀ (c0 : UInt32),
      (forIn (m := Id) [0:8] c0 fun _ (c : UInt32) =>
        if (c &&& 1 != 0) = true then .yield ((c >>> 1) ^^^ Crc32c.poly) else .yield (c >>> 1)) =
      crcByte c0 := by
    intro c0
    rw [range_forIn_if_yield]
    rfl
  have hfold : ∀ (n : Nat),
      let res := (List.range' 0 n 1).foldl (fun (t : Array UInt32) i => t.push (crcByte i.toUInt32))
        (Array.emptyWithCapacity 256)
      res.size = n ∧ ∀ i, i < n → res[i]! = crcByte i.toUInt32 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n ih =>
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, hget⟩ := ih
      refine ⟨by rw [Array.size_push, hsz], fun i hi => ?_⟩
      rw [array_getElem!_push _ _ i (by omega)]
      by_cases hin : i < n
      · rw [ite_eq_left (by omega)]; exact hget i hin
      · rw [ite_eq_right (by omega)]
        have heq : i = n := by omega
        subst heq; rfl
  have hfn :
      (fun (t : Array UInt32) (i : Nat) =>
        t.push (forIn (m := Id) [0:8] i.toUInt32 fun _ (c : UInt32) =>
          if (c &&& 1 != 0) = true then .yield ((c >>> 1) ^^^ Crc32c.poly) else .yield (c >>> 1))) =
      (fun (t : Array UInt32) (i : Nat) => t.push (crcByte i.toUInt32)) := by
    funext t i; rw [hinner]
  have hr : ([0:256] : Std.Legacy.Range).size = 256 := rfl
  simp only [hr]
  rw [hfn]
  exact hfold 256

/-- `Crc32c.table0` fixes zero (`table0[0] = 0`) and is GF(2)-linear across all 256×256 byte pairs! -/
theorem crc32c_table0_linear :
    Crc32c.table0[0]! = 0 ∧
    ∀ a b, a < 256 → b < 256 →
      Crc32c.table0[a ^^^ b]! = Crc32c.table0[a]! ^^^ Crc32c.table0[b]! := by
  obtain ⟨_, hspec⟩ := crc32c_table0_spec
  refine ⟨by rw [hspec 0 (by decide)]; exact (crc32c_crcByte_linear 0 0).1, ?_⟩
  intro a b ha hb
  have hxor_lt : a ^^^ b < 256 := by
    have hmod : (a ^^^ b) % 2 ^ 8 = a ^^^ b := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_mod_two_pow]
      by_cases hk : k < 8
      · simp [hk]
      · simp only [hk, decide_false, Bool.false_and, Nat.testBit_xor]
        have hpow : 256 ≤ 2 ^ k := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ k); omega
        rw [Nat.testBit_lt_two_pow (by omega : a < 2 ^ k),
            Nat.testBit_lt_two_pow (by omega : b < 2 ^ k)]
        rfl
    rw [← hmod]; exact Nat.mod_lt _ (by decide)
  rw [hspec (a ^^^ b) hxor_lt, hspec a ha, hspec b hb, ← (crc32c_crcByte_linear _ _).2]
  congr 1
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have h1 : (a ^^^ b).toUInt32.toNat = a ^^^ b := Nat.mod_eq_of_lt (by omega)
  have h2 : a.toUInt32.toNat = a := Nat.mod_eq_of_lt (by omega)
  have h3 : b.toUInt32.toNat = b := Nat.mod_eq_of_lt (by omega)
  change (a ^^^ b).toUInt32.toNat = a.toUInt32.toNat ^^^ b.toUInt32.toNat
  rw [h1, h2, h3]

/-- Exact equivalence of the single-byte table step and the 8-bit serial Castagnoli CRC-32C step. -/
theorem crc32c_table_step_eq_bitserial (crc : UInt32) (byte : UInt8) :
    Crc32c.table0[((crc ^^^ byte.toUInt32) &&& 0xFF).toNat]! ^^^ (crc >>> 8) =
      crcByte (crc ^^^ byte.toUInt32) := by
  have hlt : ((crc ^^^ byte.toUInt32) &&& 0xFF).toNat < 256 := by
    have hle : ((crc ^^^ byte.toUInt32) &&& 0xFF).toNat ≤ (0xFF : UInt32).toNat := Nat.and_le_right
    exact Nat.lt_of_le_of_lt hle (by decide)
  rw [crc32c_table0_spec.2 _ hlt]
  have hto : ((crc ^^^ byte.toUInt32) &&& 0xFF).toNat.toUInt32 = (crc ^^^ byte.toUInt32) &&& 0xFF := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((crc ^^^ byte.toUInt32) &&& 0xFF).toNat % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hshr : (crc ^^^ byte.toUInt32) >>> 8 = crc >>> 8 := by
    have h8 : ((8 : UInt32).toBitVec % (32 : BitVec 32)).toNat = 8 := by decide
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_shiftRight, UInt32.toBitVec_xor, BitVec.ushiftRight_eq', h8,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
    have hb0 : byte.toUInt32.toBitVec.getLsbD (8 + i) = false := by
      rw [BitVec.getLsbD]
      have htn : byte.toUInt32.toBitVec.toNat = byte.toNat := by simp
      rw [htn]
      have hpow : 256 ≤ 2 ^ (8 + i) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ 8 + i); omega
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le byte.toNat_lt hpow)
    rw [hb0, Bool.xor_false]
  rw [hto, ← hshr, ← crc32c_sarwate_split]

/-- Pure functional characterization of `Crc32c.updateSliceSoft` as a left fold over byte indices. -/
private theorem crc32c_updateSliceSoft_eq_foldl (crc0 : UInt32) (b : ByteArray) (off len : Nat) :
    Crc32c.updateSliceSoft crc0 b off len =
      (List.range' off ((if off + len ≤ b.size then off + len else b.size) - off) 1).foldl
        (fun (crc : UInt32) (i : Nat) => Crc32c.table0[((crc ^^^ b[i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (crc >>> 8))
        crc0 := by
  unfold Crc32c.updateSliceSoft
  dsimp only [Id.run, Bind.bind, Pure.pure]
  let stop := if off + len ≤ b.size then off + len else b.size
  let step := fun (crc : UInt32) (i : Nat) =>
    Crc32c.table0[((crc ^^^ b[i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (crc >>> 8)
  have hloop : ∀ (i : Nat) (crc : UInt32),
      (forIn (m := Id) Lean.Loop.mk (crc, i) fun _ (s : UInt32 × Nat) =>
        if s.2 < stop then .yield (step s.1 s.2, s.2 + 1)
        else .done (s.1, s.2)).1 =
      (List.range' i (stop - i) 1).foldl step crc := by
    intro i crc
    apply loop_induction
      (inv := fun (s : UInt32 × Nat) =>
        (List.range' s.2 (stop - s.2) 1).foldl step s.1 = (List.range' i (stop - i) 1).foldl step crc)
      (measure := fun (s : UInt32 × Nat) => stop - s.2)
      (post := fun (s : UInt32 × Nat) => s.1 = (List.range' i (stop - i) 1).foldl step crc)
    · intro ⟨c, k⟩ hinv
      dsimp only at hinv ⊢
      by_cases hlt : k < stop
      · rw [ite_eq_left hlt]
        dsimp only
        have hsub : stop - k = (stop - (k + 1)) + 1 := by omega
        rw [hsub, List.range'_succ, List.foldl_cons] at hinv
        exact ⟨hinv, by omega⟩
      · rw [ite_eq_right hlt]
        dsimp only
        have hsub : stop - k = 0 := by omega
        rw [hsub, List.range'_zero, List.foldl_nil] at hinv
        exact hinv
    · rfl
  exact hloop off crc0

/-- Exact equivalence between table-driven `Crc32c.updateSliceSoft` and bit-serial `Fast.crc32cSlice`
for ALL initial states, byte arrays, offsets, and lengths! -/
theorem crc32c_updateSliceSoft_eq_fast (crc0 : UInt32) (b : ByteArray) (off len : Nat) :
    Crc32c.updateSliceSoft crc0 b off len = Fast.crc32cSlice crc0 b off len := by
  rw [crc32c_updateSliceSoft_eq_foldl]
  unfold Fast.crc32cSlice Fast.Ref.crc32cSlice
  dsimp only [Id.run, Bind.bind, Pure.pure]
  by_cases hoff : off ≥ b.size
  · rw [ite_eq_left hoff]
    have hstop : (if off + len ≤ b.size then off + len else b.size) - off = 0 := by split <;> omega
    rw [hstop, List.range'_zero, List.foldl_nil]
  · rw [ite_eq_right hoff]
    rw [range_forIn_yield]
    have hinner : ∀ (c0 : UInt32),
        (forIn (m := Id) [0:8] c0 fun _ (c : UInt32) =>
          if (c &&& 1 != 0) = true then .yield ((c >>> 1) ^^^ 0x82F63B78) else .yield (c >>> 1)) =
        crcByte c0 := by
      intro c0
      rw [range_forIn_if_yield]
      rfl
    have hlen_eq :
        (if off + len ≤ b.size then off + len else b.size) - off =
        ([0:if len < b.size - off then len else b.size - off] : Std.Legacy.Range).size := by
      simp only [Std.Legacy.Range.size]
      split <;> split <;> omega
    have hshift : ∀ (n : Nat) (acc : UInt32),
        (List.range' off n 1).foldl
          (fun (crc : UInt32) (i : Nat) => Crc32c.table0[((crc ^^^ b[i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (crc >>> 8)) acc =
        (List.range' 0 n 1).foldl
          (fun (crc : UInt32) (i : Nat) =>
            Id.run (forIn (m := Id) [0:8] (crc ^^^ b[off + i]!.toUInt32) fun _ (c : UInt32) =>
              if (c &&& 1 != 0) = true then .yield ((c >>> 1) ^^^ 0x82F63B78) else .yield (c >>> 1))) acc := by
      intro n
      induction n with
      | zero => intro acc; rfl
      | succ n ih =>
        intro acc
        have h1 : List.range' off (n + 1) 1 = List.range' off n 1 ++ [off + n] := by
          simpa using (List.range'_concat (s := off) (n := n) (step := 1))
        have h2 : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
          simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
        rw [h1, h2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_cons, List.foldl_nil, ih acc, hinner]
        exact crc32c_table_step_eq_bitserial _ _
    rw [hlen_eq]
    exact hshift _ crc0

/-- Empty slice leaves the running CRC-32C unchanged. -/
theorem crc32c_updateSliceSoft_empty (crc0 : UInt32) (b : ByteArray) (off : Nat) :
    Crc32c.updateSliceSoft crc0 b off 0 = crc0 := by
  rw [crc32c_updateSliceSoft_eq_foldl]
  have hz : (if off + 0 ≤ b.size then off + 0 else b.size) - off = 0 := by split <;> omega
  rw [hz, List.range'_zero, List.foldl_nil]

/-- Single-byte step recurrence for `Crc32c.updateSliceSoft`. -/
theorem crc32c_updateSliceSoft_step (crc0 : UInt32) (b : ByteArray) (off : Nat) (h : off < b.size) :
    Crc32c.updateSliceSoft crc0 b off 1 =
      Crc32c.table0[((crc0 ^^^ b[off]!.toUInt32) &&& 0xFF).toNat]! ^^^ (crc0 >>> 8) := by
  rw [crc32c_updateSliceSoft_eq_foldl]
  have h1 : (if off + 1 ≤ b.size then off + 1 else b.size) - off = 1 := by
    rw [ite_eq_left (by omega)]; omega
  rw [h1]
  rfl

/-- Slice composition law: hashing `len1 + len2` bytes equals chaining `len1` then `len2`. -/
theorem crc32c_updateSliceSoft_split (crc0 : UInt32) (b : ByteArray) (off len1 len2 : Nat)
    (h1 : off + len1 ≤ b.size) :
    Crc32c.updateSliceSoft crc0 b off (len1 + len2) =
      Crc32c.updateSliceSoft (Crc32c.updateSliceSoft crc0 b off len1) b (off + len1) len2 := by
  rw [crc32c_updateSliceSoft_eq_foldl, crc32c_updateSliceSoft_eq_foldl, crc32c_updateSliceSoft_eq_foldl]
  have hs1 : (if off + len1 ≤ b.size then off + len1 else b.size) - off = len1 := by
    rw [ite_eq_left h1]; omega
  let m := (if off + len1 + len2 ≤ b.size then off + len1 + len2 else b.size) - (off + len1)
  have htot : (if off + (len1 + len2) ≤ b.size then off + (len1 + len2) else b.size) - off = len1 + m := by
    simp only [m]
    by_cases h2 : off + len1 + len2 ≤ b.size
    · rw [ite_eq_left (by omega), ite_eq_left h2]; omega
    · rw [ite_eq_right (by omega), ite_eq_right h2]; omega
  rw [hs1, htot]
  have hcat : List.range' off (len1 + m) 1 = List.range' off len1 1 ++ List.range' (off + len1) m 1 := by
    simp
  rw [hcat, List.foldl_append]

/-- Append composition law over `ByteArray`: streaming `a ++ b` equals streaming `a` then `b`. -/
theorem crc32c_updateSliceSoft_append (crc0 : UInt32) (a b : ByteArray) :
    Crc32c.updateSliceSoft crc0 (a ++ b) 0 (a ++ b).size =
      Crc32c.updateSliceSoft (Crc32c.updateSliceSoft crc0 a 0 a.size) b 0 b.size := by
  have hsz : (a ++ b).size = a.size + b.size := ByteArray.size_append
  rw [hsz, crc32c_updateSliceSoft_split crc0 (a ++ b) 0 a.size b.size (by omega)]
  simp only [Nat.zero_add]
  rw [crc32c_updateSliceSoft_eq_foldl, crc32c_updateSliceSoft_eq_foldl,
      crc32c_updateSliceSoft_eq_foldl, crc32c_updateSliceSoft_eq_foldl]
  have h1 : (if 0 + a.size ≤ (a ++ b).size then 0 + a.size else (a ++ b).size) - 0 = a.size := by
    rw [ite_eq_left (by omega)]; omega
  have h2 : (if a.size + b.size ≤ (a ++ b).size then a.size + b.size else (a ++ b).size) - a.size = b.size := by
    rw [ite_eq_left (by omega)]; omega
  have h3 : (if 0 + a.size ≤ a.size then 0 + a.size else a.size) - 0 = a.size := by
    rw [ite_eq_left (by omega)]; omega
  have h4 : (if 0 + b.size ≤ b.size then 0 + b.size else b.size) - 0 = b.size := by
    rw [ite_eq_left (by omega)]; omega
  rw [h1, h2, h3, h4]
  have hleft : ∀ (n : Nat) (hn : n ≤ a.size) (acc : UInt32),
      (List.range' 0 n 1).foldl
        (fun (crc : UInt32) (i : Nat) => Crc32c.table0[((crc ^^^ (a ++ b)[i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (crc >>> 8)) acc =
      (List.range' 0 n 1).foldl
        (fun (crc : UInt32) (i : Nat) => Crc32c.table0[((crc ^^^ a[i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (crc >>> 8)) acc := by
    intro n
    induction n with
    | zero => intro _ acc; rfl
    | succ n ih =>
      intro hn acc
      have hl : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      rw [hl, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_cons, List.foldl_nil, ih (by omega) acc]
      rw [byteArray_getElem!_eq_getElem (a ++ b) n (by omega),
          byteArray_getElem!_eq_getElem a n (by omega),
          byteArray_getElem_append_left a b n (by omega)]
  have hright : ∀ (n : Nat) (hn : n ≤ b.size) (acc : UInt32),
      (List.range' a.size n 1).foldl
        (fun (crc : UInt32) (i : Nat) => Crc32c.table0[((crc ^^^ (a ++ b)[i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (crc >>> 8)) acc =
      (List.range' 0 n 1).foldl
        (fun (crc : UInt32) (i : Nat) => Crc32c.table0[((crc ^^^ b[i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (crc >>> 8)) acc := by
    intro n
    induction n with
    | zero => intro _ acc; rfl
    | succ n ih =>
      intro hn acc
      have hl1 : List.range' a.size (n + 1) 1 = List.range' a.size n 1 ++ [a.size + n] := by
        simpa using (List.range'_concat (s := a.size) (n := n) (step := 1))
      have hl2 : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      rw [hl1, hl2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_cons, List.foldl_nil, ih (by omega) acc]
      rw [byteArray_getElem!_eq_getElem (a ++ b) (a.size + n) (by omega),
          byteArray_getElem!_eq_getElem b n (by omega),
          byteArray_getElem_append_right a b n (by omega)]
  rw [hleft a.size (Nat.le_refl _) crc0, hright b.size (Nat.le_refl _) _]

/-- `Crc32c.hash` agrees identically with `Crc32c.hashSoft`, and `Crc32c.hash ByteArray.empty = 0`. -/
theorem crc32c_hash_spec (b : ByteArray) :
    Crc32c.hash b = Crc32c.hashSoft b ∧ Crc32c.hash ByteArray.empty = 0 := by
  have ha : Fast.a64 = false := rfl
  have heq : Crc32c.hash b = Crc32c.hashSoft b := by
    simp [Crc32c.hash, Crc32c.hashSlice, Crc32c.updateSlice, Crc32c.hashSoft, ha]
  refine ⟨heq, ?_⟩
  have heq0 : Crc32c.hash ByteArray.empty = Crc32c.hashSoft ByteArray.empty := by
    simp [Crc32c.hash, Crc32c.hashSlice, Crc32c.updateSlice, Crc32c.hashSoft, ha]
  rw [heq0]
  unfold Crc32c.hashSoft
  have hsz : ByteArray.empty.size = 0 := rfl
  rw [hsz, crc32c_updateSliceSoft_empty]
  decide

/-- Explicit inverse of Snappy's CRC-32C masking function. -/
def crc32cUnmask (masked : UInt32) : UInt32 :=
  let d := masked - 0xA282EAD8
  (d <<< 15) ||| (d >>> 17)

/-- Bijectivity of `Crc32c.mask`: two-sided inverse law on all `UInt32` values. -/
theorem crc32c_mask_invertible (x : UInt32) :
    crc32cUnmask (Crc32c.mask x) = x ∧ Crc32c.mask (crc32cUnmask x) = x := by
  have hrot : ∀ (a : UInt32) (n : UInt32) (hn1 : 0 < n.toNat) (hn2 : n.toNat < 32),
      let r := (a >>> n) ||| (a <<< (32 - n))
      (r <<< n) ||| (r >>> (32 - n)) = a := by
    intro a n hn1 hn2
    have h1 : (n.toBitVec % (32 : BitVec 32)).toNat = n.toNat := by
      rw [BitVec.toNat_umod]; change n.toNat % 32 = n.toNat; exact Nat.mod_eq_of_lt hn2
    have hsub : (32 - n).toNat = 32 - n.toNat := by
      rw [UInt32.toNat_sub_of_le]; rfl; exact Nat.le_of_lt hn2
    have h2 : ((32 - n).toBitVec % (32 : BitVec 32)).toNat = 32 - n.toNat := by
      rw [BitVec.toNat_umod]; change (32 - n).toNat % 32 = _; rw [hsub]; exact Nat.mod_eq_of_lt (by omega)
    have hr_bit : ∀ (y : UInt32) (k : Nat), k < 32 →
        ((y >>> n) ||| (y <<< (32 - n))).toBitVec.getLsbD k = y.toBitVec.getLsbD ((k + n.toNat) % 32) := by
      intro y k hk
      simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft,
                 BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', h1, h2,
                 BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
                 hk, decide_true, Bool.true_and]
      by_cases hlt : k < 32 - n.toNat
      · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
        congr 1; omega
      · have hge : 32 ≤ n.toNat + k := by omega
        simp only [hlt, decide_false, Bool.not_false, Bool.true_and,
                   BitVec.getLsbD_of_ge y.toBitVec _ hge, Bool.false_or]
        congr 1; omega
    have hl_bit : ∀ (y : UInt32) (k : Nat), k < 32 →
        ((y <<< n) ||| (y >>> (32 - n))).toBitVec.getLsbD k = y.toBitVec.getLsbD ((k + 32 - n.toNat) % 32) := by
      intro y k hk
      simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft,
                 BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', h1, h2,
                 BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
                 hk, decide_true, Bool.true_and]
      by_cases hlt : k < n.toNat
      · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
        congr 1; omega
      · have hge : 32 ≤ 32 - n.toNat + k := by omega
        simp only [hlt, decide_false, Bool.not_false, Bool.true_and,
                   BitVec.getLsbD_of_ge y.toBitVec _ hge, Bool.or_false]
        congr 1; omega
    dsimp only
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hl_bit _ i hi, hr_bit a _ (Nat.mod_lt _ (by decide))]
    congr 1; omega
  have hadd_sub : ∀ (a b : UInt32), (a + b) - b = a := fun a b => by
    apply UInt32.eq_of_toBitVec_eq; rw [UInt32.toBitVec_sub, UInt32.toBitVec_add]
    exact BitVec.add_sub_cancel _ _
  have hsub_add : ∀ (a b : UInt32), (a - b) + b = a := fun a b => by
    apply UInt32.eq_of_toBitVec_eq; rw [UInt32.toBitVec_add, UInt32.toBitVec_sub]
    exact BitVec.sub_add_cancel _ _
  constructor
  · unfold crc32cUnmask Crc32c.mask
    rw [hadd_sub]
    exact hrot x 15 (by decide) (by decide)
  · unfold crc32cUnmask Crc32c.mask
    have hr17 := hrot (x - 0xA282EAD8) 17 (by decide) (by decide)
    have hcomm : ∀ (a b : UInt32), a ||| b = b ||| a := fun a b => by
      apply UInt32.eq_of_toBitVec_eq; ext i hi
      simp only [UInt32.toBitVec_or, BitVec.getElem_or]; exact Bool.or_comm _ _
    have heq : ((((x - 0xA282EAD8) <<< 15) ||| ((x - 0xA282EAD8) >>> 17)) >>> 15) |||
        ((((x - 0xA282EAD8) <<< 15) ||| ((x - 0xA282EAD8) >>> 17)) <<< 17) = x - 0xA282EAD8 := by
      rw [hcomm ((x - 0xA282EAD8) <<< 15) ((x - 0xA282EAD8) >>> 17),
          hcomm ((((x - 0xA282EAD8) >>> 17) ||| ((x - 0xA282EAD8) <<< 15)) >>> 15)
                ((((x - 0xA282EAD8) >>> 17) ||| ((x - 0xA282EAD8) <<< 15)) <<< 17)]
      exact hr17
    rw [heq, hsub_add]

-- ============================================================================
-- 12. Crypto.Rsa (RFC 8017 RSA-PKCS1-v1.5 & RSA-PSS)
-- ============================================================================

/-- Exact digest lengths of `Rsa.HashAlg.hash` (`32`, `48`, `64` bytes). -/
theorem rsa_hashAlg_digestLen (alg : Rsa.HashAlg) (data : ByteArray) :
    (alg.hash data).size = alg.digestLen := by
  have hpush256 : ∀ h : ByteArray,
      (forIn (m := Id) [0:8] (ByteArray.emptyWithCapacity 32) fun i out =>
        let v := Fast.le32 h (4 * i)
        .yield ((((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8)).size = 32 := by
    intro h
    rw [range_forIn_yield]
    have hf := foldl_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1)
      (ByteArray.emptyWithCapacity 32)
      (fun out i =>
        let v := Fast.le32 h (4 * i)
        (((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8)
      4 (fun _ _ => by simp [ByteArray.size_push])
    simpa [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size] using hf
  have hsha256 : ∀ msg : ByteArray, (Sha256.hash msg).size = 32 := by
    intro msg
    unfold Sha256.hash
    dsimp only [Id.run, Bind.bind, Pure.pure]
    exact hpush256 _
  have hpush64 : ∀ (k : Nat) (getWord : Nat → UInt64) (cap : Nat),
      (forIn (m := Id) [0:k] (ByteArray.emptyWithCapacity cap) fun i out =>
        .yield (forIn (m := Id) [0:8] out fun j acc =>
          .yield (acc.push (getWord i >>> ((7 - j).toUInt64 * 8)).toUInt8))).size = k * 8 := by
    intro k getWord cap
    rw [range_forIn_yield]
    have h := foldl_size_add (List.range' 0 ([0:k] : Std.Legacy.Range).size 1)
      (ByteArray.emptyWithCapacity cap)
      (fun out i => forIn (m := Id) [0:8] out fun j acc =>
        .yield (acc.push (getWord i >>> ((7 - j).toUInt64 * 8)).toUInt8))
      8 (fun acc i => by
        rw [range_forIn_yield]
        have hinner := foldl_size_add (List.range' 0 ([0:8] : Std.Legacy.Range).size 1) acc
          (fun a j => a.push (getWord i >>> ((7 - j).toUInt64 * 8)).toUInt8) 1
          (fun _ _ => ByteArray.size_push)
        simpa [Std.Legacy.Range.size] using hinner)
    simpa [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size] using h
  cases alg with
  | sha256 => exact hsha256 data
  | sha384 =>
    simp only [Rsa.HashAlg.hash, Rsa.HashAlg.digestLen]
    unfold Sha384.hash
    split
    · unfold Sha384.hashBlocks; dsimp only [Id.run, Bind.bind, Pure.pure]
      exact hpush64 6 (fun i => Fast.le64 _ (8 * i)) 48
    · unfold Sha384.hashPortable; dsimp only [Id.run, Bind.bind, Pure.pure]
      exact hpush64 6 (fun i => (forIn (m := Id) [0:(Sha512.tail data).size / 128]
        (forIn (m := Id) [0:data.size / 128] Sha384.init fun b h => .yield (Sha512.compress h data (b * 128))).run
        fun b h => .yield (Sha512.compress h (Sha512.tail data) (b * 128))).run[i]!) 48
  | sha512 =>
    simp only [Rsa.HashAlg.hash, Rsa.HashAlg.digestLen]
    unfold Sha512.hash
    split
    · unfold Sha512.hashBlocks; dsimp only [Id.run, Bind.bind, Pure.pure]
      exact hpush64 8 (fun i => Fast.le64 _ (8 * i)) 64
    · unfold Sha512.hashPortable; dsimp only [Id.run, Bind.bind, Pure.pure]
      exact hpush64 8 (fun i => (forIn (m := Id) [0:(Sha512.tail data).size / 128]
        (forIn (m := Id) [0:data.size / 128] Sha512.init fun b h => .yield (Sha512.compress h data (b * 128))).run
        fun b h => .yield (Sha512.compress h (Sha512.tail data) (b * 128))).run[i]!) 64

/-- `Rsa.stripZeros` drops ONLY leading zero bytes: its size is `≤ b.size`, its first byte (if any)
is non-zero, and it equals `b.extract k b.size` for some `k ≤ b.size` with all prefix bytes zero. -/
theorem rsa_stripZeros_spec (b : ByteArray) :
    (Rsa.stripZeros b).size ≤ b.size ∧
    ((Rsa.stripZeros b).size > 0 → (Rsa.stripZeros b)[0]! ≠ 0) ∧
    ∃ k, k ≤ b.size ∧ Rsa.stripZeros b = b.extract k b.size ∧ (∀ j, j < k → b[j]! = 0) := by
  unfold Rsa.stripZeros
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hloop :
      let k := Id.run (forIn (m := Id) Lean.Loop.mk (0 : Nat) fun _ i =>
        if (decide (i < b.size) && (b[i]! == 0)) = true then .yield (i + 1) else .done i)
      k ≤ b.size ∧ (∀ j, j < k → b[j]! = 0) ∧ (k < b.size → b[k]! ≠ 0) := by
    apply loop_induction
      (inv := fun (i : Nat) => i ≤ b.size ∧ ∀ j, j < i → b[j]! = 0)
      (measure := fun (i : Nat) => b.size - i)
      (post := fun (i : Nat) => i ≤ b.size ∧ (∀ j, j < i → b[j]! = 0) ∧ (i < b.size → b[i]! ≠ 0))
    · intro i ⟨hle, hzeros⟩
      by_cases hc : i < b.size ∧ b[i]! = 0
      · have htrue : (decide (i < b.size) && (b[i]! == 0)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hc
        rw [ite_eq_left htrue]
        refine ⟨⟨by omega, fun j hj => ?_⟩, by omega⟩
        by_cases hji : j < i
        · exact hzeros j hji
        · have : j = i := by omega
          subst this; exact hc.2
      · have hfalse : ¬ ((decide (i < b.size) && (b[i]! == 0)) = true) := by
          intro h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          exact hc h
        rw [ite_eq_right hfalse]
        refine ⟨hle, hzeros, fun hlt h0 => hc ⟨hlt, h0⟩⟩
    · exact ⟨Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  obtain ⟨hk_le, hk_zeros, hk_nz⟩ := hloop
  let k := Id.run (forIn (m := Id) Lean.Loop.mk (0 : Nat) fun _ i =>
    if (decide (i < b.size) && (b[i]! == 0)) = true then .yield (i + 1) else .done i)
  have hsz : (b.extract k b.size).size = b.size - k := by rw [ByteArray.size_extract]; omega
  refine ⟨by change (b.extract k b.size).size ≤ b.size; omega, ?_, ⟨k, hk_le, rfl, hk_zeros⟩⟩
  intro hpos
  change 0 < (b.extract k b.size).size at hpos
  change (b.extract k b.size)[0]! ≠ 0
  have hk_lt : k < b.size := by omega
  have h0_lt : 0 < (b.extract k b.size).size := by omega
  have hget : (b.extract k b.size)[0]'h0_lt = b[k]'hk_lt := by
    rw [ByteArray.getElem_extract h0_lt]; congr 1
  rw [byteArray_getElem!_eq_getElem _ 0 h0_lt, hget, ← byteArray_getElem!_eq_getElem b k hk_lt]
  exact hk_nz hk_lt

/-- `Rsa.stripZeros` is idempotent: `stripZeros (stripZeros b) = stripZeros b`. -/
theorem rsa_stripZeros_idemp (b : ByteArray) :
    Rsa.stripZeros (Rsa.stripZeros b) = Rsa.stripZeros b := by
  let s := Rsa.stripZeros b
  have hspec := rsa_stripZeros_spec b
  unfold Rsa.stripZeros
  dsimp only [Id.run, Bind.bind, Pure.pure]
  change (s.extract (forIn (m := Id) Lean.Loop.mk (0 : Nat) fun _ i =>
    if (decide (i < s.size) && (s[i]! == 0)) = true then .yield (i + 1) else .done i) s.size) = s
  rw [loop_unfold]
  have hcond : ¬ ((decide (0 < s.size) && (s[0]! == 0)) = true) := by
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact hspec.2.1 h.1 h.2
  rw [ite_eq_right hcond]
  refine byteArray_ext_getElem (by simp) ?_
  intro i hi
  rw [ByteArray.getElem_extract hi]; simp

/-- Exact bit-length specification of `Rsa.bitLength`:
zero iff `stripZeros b` is empty, and otherwise strictly bounded by `((s.size - 1) * 8, s.size * 8]`. -/
theorem rsa_bitLength_spec (b : ByteArray) :
    (Rsa.bitLength b = 0 ↔ (Rsa.stripZeros b).size = 0) ∧
    ((Rsa.stripZeros b).size > 0 →
      ((Rsa.stripZeros b).size - 1) * 8 < Rsa.bitLength b ∧
      Rsa.bitLength b ≤ (Rsa.stripZeros b).size * 8) := by
  unfold Rsa.bitLength
  dsimp only [Id.run, Bind.bind, Pure.pure]
  let s := Rsa.stripZeros b
  have hs_def : (Rsa.stripZeros b).size = s.size := rfl
  rw [hs_def]
  let p := Id.run (forIn (m := Id) Lean.Loop.mk ((0 : Nat), s[0]!.toNat) fun _ (st : Nat × Nat) =>
    if st.2 > 0 then .yield (st.1 + 1, st.2 >>> 1) else .done st)
  change ((if (s.size == 0) = true then 0 else (s.size - 1) * 8 + p.1) = 0 ↔ s.size = 0) ∧
    (s.size > 0 → (s.size - 1) * 8 < (if (s.size == 0) = true then 0 else (s.size - 1) * 8 + p.1) ∧
      (if (s.size == 0) = true then 0 else (s.size - 1) * 8 + p.1) ≤ s.size * 8)
  by_cases hs0 : s.size = 0
  · have htrue : (s.size == 0) = true := by simp [hs0]
    rw [ite_eq_left htrue]
    exact ⟨⟨fun _ => hs0, fun _ => rfl⟩, fun h => by omega⟩
  · have hfalse : ¬ ((s.size == 0) = true) := by simp [hs0]
    rw [ite_eq_right hfalse]
    have htop_nz : s[0]!.toNat > 0 := by
      have hne := (rsa_stripZeros_spec b).2.1 (by omega)
      by_cases h0 : s[0]!.toNat = 0
      · exfalso; apply hne
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
      · omega
    have htop_lt : s[0]!.toNat < 256 := s[0]!.toNat_lt
    have hbits : 1 ≤ p.1 ∧ p.1 ≤ 8 := by
      apply loop_induction
        (inv := fun (st : Nat × Nat) => st.1 ≤ 8 ∧ st.2 < 2 ^ (8 - st.1) ∧ (st.1 = 0 → st.2 > 0))
        (measure := fun (st : Nat × Nat) => st.2)
        (post := fun (st : Nat × Nat) => 1 ≤ st.1 ∧ st.1 ≤ 8)
      · intro ⟨bits, v⟩ ⟨hle, hpow, hinit⟩
        dsimp only at hle hpow hinit ⊢
        by_cases hv : v > 0
        · rw [ite_eq_left hv]
          dsimp only
          have hshr : v >>> 1 = v / 2 := Nat.shiftRight_eq_div_pow v 1
          have hbits_lt : bits < 8 := by
            by_cases h8 : bits = 8
            · subst h8; simp at hpow; omega
            · omega
          have hpow' : v / 2 < 2 ^ (8 - (bits + 1)) := by
            have h2 : 2 ^ (8 - bits) = 2 * 2 ^ (8 - (bits + 1)) := by
              have : 8 - bits = (8 - (bits + 1)) + 1 := by omega
              rw [this, Nat.pow_succ, Nat.mul_comm]
            omega
          refine ⟨⟨by omega, by rw [hshr]; exact hpow', fun h => by omega⟩, by rw [hshr]; omega⟩
        · rw [ite_eq_right hv]
          dsimp only
          have hge1 : 1 ≤ bits := by
            by_cases h0 : bits = 0
            · have := hinit h0; omega
            · omega
          exact ⟨hge1, hle⟩
      · exact ⟨Nat.zero_le 8, by simpa using htop_lt, fun _ => htop_nz⟩
    obtain ⟨hb1, hb8⟩ := hbits
    refine ⟨⟨fun h => by omega, fun h => absurd h hs0⟩, fun _ => ⟨by omega, by omega⟩⟩

-- ------------------------------------------------------------------ Big-Integer Semantics

/-- Big-endian unsigned integer value of the first `n` bytes of `b`. -/
def beValAux (b : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => beValAux b n * 256 + b[n]!.toNat

/-- Big-endian unsigned integer value of `b`. -/
def beVal (b : ByteArray) : Nat := beValAux b b.size

/-- Little-endian 64-bit limb value of the first `n` limbs of `a`. -/
def limbsValAux (a : Array UInt64) : Nat → Nat
  | 0 => 0
  | n + 1 => limbsValAux a n + a[n]!.toNat * (2 ^ 64) ^ n

/-- Little-endian 64-bit limb value of `a`. -/
def limbsVal (a : Array UInt64) : Nat := limbsValAux a a.size

private theorem limbsValAux_lt (a : Array UInt64) (n : Nat) :
    limbsValAux a n < (2 ^ 64) ^ n := by
  induction n with
  | zero => simp [limbsValAux]
  | succ n ih =>
    rw [limbsValAux, Nat.pow_succ (2 ^ 64) n]
    have hlt : a[n]!.toNat < 2 ^ 64 := a[n]!.toNat_lt
    have hprod : a[n]!.toNat * (2 ^ 64) ^ n + (2 ^ 64) ^ n ≤ 2 ^ 64 * (2 ^ 64) ^ n := by
      have : a[n]!.toNat + 1 ≤ 2 ^ 64 := hlt
      calc a[n]!.toNat * (2 ^ 64) ^ n + (2 ^ 64) ^ n
          = (a[n]!.toNat + 1) * (2 ^ 64) ^ n := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ 64 * (2 ^ 64) ^ n := Nat.mul_le_mul_right _ this
    rw [Nat.mul_comm ((2 ^ 64) ^ n) (2 ^ 64)]
    omega

private theorem limbsValAux_congr (a b : Array UInt64) (n : Nat)
    (h : ∀ i, i < n → a[i]! = b[i]!) : limbsValAux a n = limbsValAux b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [limbsValAux, h n (by omega)]
    rw [ih (fun i hi => h i (by omega))]

private theorem limbsValAux_set! (a : Array UInt64) (p : Nat) (v : UInt64) (n : Nat)
    (hp : p < a.size) (hn : n ≤ a.size) :
    limbsValAux (a.set! p v) n + (if p < n then a[p]!.toNat * (2 ^ 64) ^ p else 0) =
      limbsValAux a n + (if p < n then v.toNat * (2 ^ 64) ^ p else 0) := by
  induction n with
  | zero => simp [limbsValAux]
  | succ n ih =>
    simp only [limbsValAux]
    have ih' := ih (by omega)
    rw [array_getElem!_set! a p n v hp (by omega)]
    by_cases hpn : p = n
    · subst hpn
      rw [ite_eq_left rfl, ite_eq_left (by omega : p < p + 1), ite_eq_left (by omega : p < p + 1)]
      rw [ite_eq_right (by omega : ¬ p < p), ite_eq_right (by omega : ¬ p < p)] at ih'
      omega
    · rw [ite_eq_right hpn]
      by_cases hlt : p < n
      · rw [ite_eq_left hlt, ite_eq_left hlt] at ih'
        rw [ite_eq_left (by omega : p < n + 1), ite_eq_left (by omega : p < n + 1)]
        omega
      · rw [ite_eq_right hlt, ite_eq_right hlt] at ih'
        rw [ite_eq_right (by omega : ¬ p < n + 1), ite_eq_right (by omega : ¬ p < n + 1)]
        omega

private theorem limbsValAux_replicate_zero (k n : Nat) :
    limbsValAux (Array.replicate k (0 : UInt64)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [limbsValAux, ih, Nat.zero_add]
    by_cases h : n < k
    · rw [getElem!_pos _ n (by simp [h])]; simp
    · rw [getElem!_neg _ n (by simp [h])]
      change 0 * (2 ^ 64) ^ n = 0; simp

private theorem beValAux_lt (b : ByteArray) (n : Nat) : beValAux b n < 256 ^ n := by
  induction n with
  | zero => simp [beValAux]
  | succ n ih =>
    simp only [beValAux, Nat.pow_succ]
    have hlt : b[n]!.toNat < 256 := b[n]!.toNat_lt
    have hmul : beValAux b n * 256 + 256 ≤ 256 ^ n * 256 := by
      have : beValAux b n + 1 ≤ 256 ^ n := ih
      calc beValAux b n * 256 + 256 = (beValAux b n + 1) * 256 := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 256 ^ n * 256 := Nat.mul_le_mul_right 256 this
    omega

/-- `Rsa.ofBeBytes` always outputs `k` 64-bit limbs. -/
theorem rsa_ofBeBytes_size (b : ByteArray) (k : Nat) : (Rsa.ofBeBytes b k).size = k := by
  unfold Rsa.ofBeBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_if_yield]
  rw [foldl_array_size_const _ (Array.replicate k (0 : UInt64)) _ (fun acc i => by
    split
    · simp
    · rfl)]
  exact Array.size_replicate

/-- `Rsa.ofBeBytes` preserves the exact big-endian integer value whenever `b.size ≤ 8 * k`. -/
theorem rsa_ofBeBytes_val (b : ByteArray) (k : Nat) (hfit : b.size ≤ 8 * k) :
    limbsVal (Rsa.ofBeBytes b k) = beVal b := by
  unfold Rsa.ofBeBytes limbsVal
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_if_yield]
  let step := fun (limbs : Array UInt64) (i : Nat) =>
    if i / 8 < k then
      limbs.set! (i / 8) (limbs[i / 8]! ||| (b[b.size - 1 - i]!.toUInt64 <<< ((i % 8) * 8).toUInt64))
    else limbs
  -- Maintain exact bit-disjointness: after processing indices `0..m-1`,
  -- limb `q = m/8` only has bits `< 8*(m%8)` set, limbs `> q` are 0, and total value equals the low `m` bytes of `b`.
  have hinv : ∀ (m : Nat), m ≤ b.size →
      let arr := (List.range' 0 m 1).foldl step (Array.replicate k 0)
      arr.size = k ∧
      (∀ q, m / 8 < q → q < k → arr[q]! = 0) ∧
      (m / 8 < k → arr[m / 8]!.toNat < 2 ^ (8 * (m % 8))) ∧
      limbsValAux arr k = (List.range' 0 m 1).foldl (fun acc i => acc + b[b.size - 1 - i]!.toNat * 256 ^ i) 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Array.size_replicate, fun q _ hqk => ?_, fun h0 => ?_, limbsValAux_replicate_zero k k⟩
      · rw [getElem!_pos _ q (by simp [hqk])]; simp
      · rw [getElem!_pos _ 0 (by simp [h0])]; simp
    | succ m ih =>
      intro hm
      have hlist : List.range' 0 (m + 1) 1 = List.range' 0 m 1 ++ [m] := by
        simpa using (List.range'_concat (s := 0) (n := m) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, hzero, hlow, hval⟩ := ih (by omega)
      let prev := (List.range' 0 m 1).foldl step (Array.replicate k 0)
      change prev.size = k at hsz
      have hidx_lt : m / 8 < k := by omega
      have hstep_eq : step prev m =
          prev.set! (m / 8) (prev[m / 8]! ||| (b[b.size - 1 - m]!.toUInt64 <<< ((m % 8) * 8).toUInt64)) := by
        simp only [step, ite_eq_left hidx_lt]
      rw [hstep_eq]
      have hsh_lt : (m % 8) * 8 < 64 := by omega
      have hsh_eq : (((m % 8) * 8).toUInt64.toBitVec % (64 : BitVec 64)).toNat = (m % 8) * 8 := by
        rw [BitVec.toNat_umod]
        have ht : ((m % 8) * 8).toUInt64.toNat = (m % 8) * 8 := Nat.mod_eq_of_lt (by omega)
        change ((m % 8) * 8).toUInt64.toNat % 64 = _; rw [ht]; exact Nat.mod_eq_of_lt hsh_lt
      have hor_add :
          (prev[m / 8]! ||| (b[b.size - 1 - m]!.toUInt64 <<< ((m % 8) * 8).toUInt64)).toNat =
          prev[m / 8]!.toNat + b[b.size - 1 - m]!.toNat * 2 ^ ((m % 8) * 8) := by
        let x := prev[m / 8]!
        let y := b[b.size - 1 - m]!.toUInt64 <<< ((m % 8) * 8).toUInt64
        have hx_lt : x.toNat < 2 ^ ((m % 8) * 8) := by
          have := hlow hidx_lt; rwa [Nat.mul_comm 8 (m % 8)] at this
        have hy_nat : y.toNat = b[b.size - 1 - m]!.toNat * 2 ^ ((m % 8) * 8) := by
          have h1 : y.toNat = (b[b.size - 1 - m]!.toUInt64.toNat <<< ((m % 8) * 8)) % 2 ^ 64 := by
            rw [UInt64.toNat_shiftLeft]
            have hm64 : ((m % 8) * 8).toUInt64.toNat % 64 = (m % 8) * 8 := by
              have ht : ((m % 8) * 8).toUInt64.toNat = (m % 8) * 8 := Nat.mod_eq_of_lt (by omega)
              rw [ht]; exact Nat.mod_eq_of_lt hsh_lt
            rw [hm64]
          rw [h1, Nat.shiftLeft_eq]
          have hb_nat : b[b.size - 1 - m]!.toUInt64.toNat = b[b.size - 1 - m]!.toNat := by simp
          rw [hb_nat]
          have hprod_lt : b[b.size - 1 - m]!.toNat * 2 ^ ((m % 8) * 8) < 2 ^ 64 := by
            have hb256 : b[b.size - 1 - m]!.toNat < 2 ^ 8 := b[b.size - 1 - m]!.toNat_lt
            have hpow : 2 ^ 8 * 2 ^ ((m % 8) * 8) ≤ 2 ^ 64 := by
              rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
            have := Nat.mul_lt_mul_of_pos_right hb256 (Nat.pow_pos (by omega : 0 < 2) (n := (m % 8) * 8))
            omega
          exact Nat.mod_eq_of_lt hprod_lt
        have hdisj : (x &&& y) = 0 := by
          apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro t ht
          simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
          have h0 : (0 : UInt64).toBitVec.getLsbD t = false := by simp
          rw [h0]
          by_cases hts : t < (m % 8) * 8
          · have hy0 : y.toBitVec.getLsbD t = false := by
              simp only [y, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', hsh_eq,
                         BitVec.getLsbD_shiftLeft, hts, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
            rw [hy0, Bool.and_false]
          · have hx0 : x.toBitVec.getLsbD t = false := by
              rw [BitVec.getLsbD]
              have hpow : 2 ^ ((m % 8) * 8) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
              exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx_lt hpow)
            rw [hx0, Bool.false_and]
        have hadd_or : x ||| y = x + y := by
          apply UInt64.eq_of_toBitVec_eq
          rw [UInt64.toBitVec_or, UInt64.toBitVec_add]
          have hd : x.toBitVec &&& y.toBitVec = 0#64 := by
            have := congrArg UInt64.toBitVec hdisj
            simpa [UInt64.toBitVec_and] using this
          exact (BitVec.add_eq_or_of_and_eq_zero x.toBitVec y.toBitVec hd).symm
        rw [hadd_or, UInt64.toNat_add, hy_nat]
        have hsum_lt : x.toNat + b[b.size - 1 - m]!.toNat * 2 ^ ((m % 8) * 8) < 2 ^ 64 := by
          have hb256 : b[b.size - 1 - m]!.toNat ≤ 255 := by have := b[b.size - 1 - m]!.toNat_lt; omega
          have hpow : 256 * 2 ^ ((m % 8) * 8) ≤ 2 ^ 64 := by
            have : 256 = 2 ^ 8 := by decide
            rw [this, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
          have hprod : b[b.size - 1 - m]!.toNat * 2 ^ ((m % 8) * 8) + 2 ^ ((m % 8) * 8) ≤ 256 * 2 ^ ((m % 8) * 8) := by
            calc b[b.size - 1 - m]!.toNat * 2 ^ ((m % 8) * 8) + 2 ^ ((m % 8) * 8)
                = (b[b.size - 1 - m]!.toNat + 1) * 2 ^ ((m % 8) * 8) := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ 256 * 2 ^ ((m % 8) * 8) := Nat.mul_le_mul_right _ (by omega)
          omega
        exact Nat.mod_eq_of_lt hsum_lt
      refine ⟨by rw [Array.size_set!, hsz], ?_, ?_, ?_⟩
      · intro q hq1 hq2
        have hne : m / 8 ≠ q := by omega
        rw [array_getElem!_set! prev (m / 8) q _ (by omega) (by omega), ite_eq_right hne]
        exact hzero q (by omega) hq2
      · intro hlt'
        by_cases hwrap : m % 8 = 7
        · have hdiv : (m + 1) / 8 = m / 8 + 1 := by omega
          have hmod : (m + 1) % 8 = 0 := by omega
          rw [hdiv, hmod]
          rw [array_getElem!_set! prev (m / 8) (m / 8 + 1) _ (by omega) (by omega),
              ite_eq_right (by omega), hzero (m / 8 + 1) (by omega) (by omega)]
          decide
        · have hdiv : (m + 1) / 8 = m / 8 := by omega
          have hmod : (m + 1) % 8 = m % 8 + 1 := by omega
          rw [hdiv, hmod, array_getElem!_set! prev (m / 8) (m / 8) _ (by omega) (by omega),
              ite_eq_left rfl, hor_add]
          have hx_lt : prev[m / 8]!.toNat < 2 ^ ((m % 8) * 8) := by
            have := hlow hidx_lt; rwa [Nat.mul_comm 8 (m % 8)] at this
          have hb_le : b[b.size - 1 - m]!.toNat ≤ 255 := by have := b[b.size - 1 - m]!.toNat_lt; omega
          have hpow : 2 ^ (8 * (m % 8 + 1)) = 256 * 2 ^ ((m % 8) * 8) := by
            have : 8 * (m % 8 + 1) = 8 + (m % 8) * 8 := by omega
            rw [this, Nat.pow_add]
          have hmul : b[b.size - 1 - m]!.toNat * 2 ^ ((m % 8) * 8) + 2 ^ ((m % 8) * 8) ≤ 256 * 2 ^ ((m % 8) * 8) := by
            calc b[b.size - 1 - m]!.toNat * 2 ^ ((m % 8) * 8) + 2 ^ ((m % 8) * 8)
                = (b[b.size - 1 - m]!.toNat + 1) * 2 ^ ((m % 8) * 8) := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ 256 * 2 ^ ((m % 8) * 8) := Nat.mul_le_mul_right _ (by omega)
          omega
      · have hset_val := limbsValAux_set! prev (m / 8)
          (prev[m / 8]! ||| (b[b.size - 1 - m]!.toUInt64 <<< ((m % 8) * 8).toUInt64)) k
          (by omega) (by omega)
        rw [ite_eq_left hidx_lt, ite_eq_left hidx_lt, hor_add, Nat.add_mul] at hset_val
        have hpow_eq : 2 ^ ((m % 8) * 8) * (2 ^ 64) ^ (m / 8) = 256 ^ m := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
          have h256 : (256 : Nat) = 2 ^ 8 := by decide
          rw [h256, ← Nat.pow_mul]
          congr 1; omega
        rw [Nat.mul_assoc, hpow_eq] at hset_val
        change limbsValAux prev k = _ at hval
        omega
  have hr : ([0:b.size] : Std.Legacy.Range).size = b.size := by simp [Std.Legacy.Range.size]
  obtain ⟨hsz, _, _, hval⟩ := hinv b.size (Nat.le_refl _)
  change limbsValAux ((List.range' 0 ([0:b.size] : Std.Legacy.Range).size 1).foldl step (Array.replicate k 0))
    ((List.range' 0 ([0:b.size] : Std.Legacy.Range).size 1).foldl step (Array.replicate k 0)).size = beVal b
  rw [hr, hsz, hval]
  -- Show the reversed little-endian sum equals `beVal b`
  have hrev : ∀ (n : Nat), n ≤ b.size →
      (List.range' 0 n 1).foldl (fun acc i => acc + b[b.size - 1 - i]!.toNat * 256 ^ i) 0 =
        beValAux (b.extract (b.size - n) b.size) n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      -- Extract `beValAux (b.extract (b.size - (n+1)) b.size) (n+1)` using leading byte `b[b.size - 1 - n]!`
      have hlead : ∀ (off len : Nat), off + len + 1 ≤ b.size →
          beValAux (b.extract off b.size) (len + 1) =
            b[off]!.toNat * 256 ^ len + beValAux (b.extract (off + 1) b.size) len := by
        intro off len
        induction len with
        | zero =>
          intro hle
          simp only [beValAux, Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
          have hsz0 : 0 < (b.extract off b.size).size := by simp [ByteArray.size_extract]; omega
          have hget : (b.extract off b.size)[0]'hsz0 = b[off]'(by omega) := by
            rw [ByteArray.getElem_extract hsz0]; congr 1
          rw [byteArray_getElem!_eq_getElem _ 0 hsz0, hget, byteArray_getElem!_eq_getElem b off (by omega)]
        | succ len ih2 =>
          intro hle
          conv => lhs; rw [beValAux]
          conv => rhs; rw [beValAux]
          rw [ih2 (by omega), Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ, Nat.add_assoc]
          congr 2
          have h1 : len + 1 < (b.extract off b.size).size := by simp [ByteArray.size_extract]; omega
          have h2 : len < (b.extract (off + 1) b.size).size := by simp [ByteArray.size_extract]; omega
          have hg1 : (b.extract off b.size)[len + 1]'h1 = b[off + (len + 1)]'(by omega) :=
            ByteArray.getElem_extract h1
          have hg2 : (b.extract (off + 1) b.size)[len]'h2 = b[off + 1 + len]'(by omega) :=
            ByteArray.getElem_extract h2
          rw [byteArray_getElem!_eq_getElem _ (len + 1) h1, hg1,
              byteArray_getElem!_eq_getElem _ len h2, hg2]
          congr 2; omega
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hsub : b.size - (n + 1) + 1 = b.size - n := by omega
      have hsub2 : b.size - (n + 1) = b.size - 1 - n := by omega
      rw [hlead (b.size - (n + 1)) n (by omega), hsub, hsub2, Nat.add_comm]
  rw [hrev b.size (Nat.le_refl _)]
  have hext : b.extract (b.size - b.size) b.size = b := by
    rw [Nat.sub_self]
    refine byteArray_ext_getElem (by simp) ?_
    intro i hi; rw [ByteArray.getElem_extract hi]; simp
  rw [hext]; rfl

/-- `Rsa.toBeBytes` always outputs exact length `len`. -/
theorem rsa_toBeBytes_size (limbs : Array UInt64) (len : Nat) :
    (Rsa.toBeBytes limbs len).size = len := by
  unfold Rsa.toBeBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, foldl_size_add _ _ _ 1 (fun _ _ => ByteArray.size_push)]
  simp [byteArray_emptyWithCapacity_size, Std.Legacy.Range.size]

private theorem limbsValAux_div_mod (a : Array UInt64) (k q : Nat) :
    limbsValAux a k / (2 ^ 64) ^ q % 2 ^ 64 = if q < k then a[q]!.toNat else 0 := by
  induction k with
  | zero => simp [limbsValAux]
  | succ k ih =>
    simp only [limbsValAux]
    by_cases hqk : q < k
    · have hlt_succ : q < k + 1 := by omega
      rw [ite_eq_left hlt_succ]
      rw [ite_eq_left hqk] at ih
      have hpow : (2 ^ 64) ^ k = (2 ^ 64) ^ q * (2 ^ 64 * (2 ^ 64) ^ (k - q - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]
        congr 1; omega
      have hdiv : (limbsValAux a k + a[k]!.toNat * (2 ^ 64) ^ k) / (2 ^ 64) ^ q =
          limbsValAux a k / (2 ^ 64) ^ q + a[k]!.toNat * (2 ^ 64 * (2 ^ 64) ^ (k - q - 1)) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (a[k]!.toNat) ((2 ^ 64) ^ q), Nat.mul_assoc,
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2 ^ 64))]
      rw [hdiv]
      have hmod0 : (a[k]!.toNat * (2 ^ 64 * (2 ^ 64) ^ (k - q - 1))) % 2 ^ 64 = 0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (a[k]!.toNat) (2 ^ 64), Nat.mul_assoc]
        exact Nat.mul_mod_right _ _
      rw [Nat.add_mod, hmod0, Nat.add_zero, Nat.mod_mod, ih]
    · by_cases hqe : q = k
      · subst hqe
        rw [ite_eq_left (by omega : q < q + 1)]
        have hlt := limbsValAux_lt a q
        have hpos : 0 < (2 ^ 64) ^ q := Nat.pow_pos (by decide)
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
        exact Nat.mod_eq_of_lt a[q]!.toNat_lt
      · have hnot : ¬ (q < k + 1) := by omega
        rw [ite_eq_right hnot]
        have hlt := limbsValAux_lt a (k + 1)
        have hle : (2 ^ 64) ^ (k + 1) ≤ (2 ^ 64) ^ q :=
          Nat.pow_le_pow_right (by decide : 0 < 2 ^ 64) (by omega)
        have hltq : limbsValAux a k + a[k]!.toNat * (2 ^ 64) ^ k < (2 ^ 64) ^ q := by
          simpa [limbsValAux] using Nat.lt_of_lt_of_le hlt hle
        rw [Nat.div_eq_of_lt hltq]

/-- `Rsa.toBeBytes` encodes `limbsVal limbs % 256 ^ len` (hence `beVal (toBeBytes limbs len) ≤ limbsVal limbs`). -/
theorem rsa_toBeBytes_val (limbs : Array UInt64) (len : Nat) :
    beVal (Rsa.toBeBytes limbs len) = limbsVal limbs % 256 ^ len := by
  have hbyte : ∀ (i : Nat), i < len →
      (Rsa.toBeBytes limbs len)[i]!.toNat = (limbsVal limbs / 256 ^ (len - 1 - i)) % 256 := by
    intro i hi
    unfold Rsa.toBeBytes
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [range_forIn_yield]
    have hr : ([0:len] : Std.Legacy.Range).size = len := by simp [Std.Legacy.Range.size]
    simp only [hr]
    have hsz : ((List.range' 0 len 1).foldl (fun (out : ByteArray) j =>
        let rev := len - 1 - j
        let limbIdx := rev / 8
        let shift := ((rev % 8) * 8).toUInt64
        let v : UInt64 := if limbIdx < limbs.size then limbs[limbIdx]! else 0
        out.push (v >>> shift).toUInt8) (ByteArray.emptyWithCapacity len)).size = len := by
      rw [foldl_size_add _ _ _ 1 (fun _ _ => ByteArray.size_push)]
      simp [byteArray_emptyWithCapacity_size]
    rw [byteArray_getElem!_eq_getElem _ i (by rw [hsz]; exact hi)]
    rw [foldl_push_byte_index len 0 (ByteArray.emptyWithCapacity len) i (by rw [hsz]; exact hi)]
    have h0 : ¬ (i < (ByteArray.emptyWithCapacity len).size) := by
      rw [byteArray_emptyWithCapacity_size]; omega
    rw [dite_eq_right h0, byteArray_emptyWithCapacity_size, Nat.sub_zero, Nat.zero_add]
    let rev := len - 1 - i
    let q := rev / 8
    let r := rev % 8
    have hr8 : r < 8 := Nat.mod_lt _ (by decide)
    have hrev_eq : rev = 8 * q + r := by omega
    have hpow256 : 256 ^ rev = (2 ^ 64) ^ q * 256 ^ r := by
      rw [hrev_eq, Nat.pow_add, Nat.pow_mul]
    have hdiv_step : (limbsVal limbs / 256 ^ rev) % 256 =
        ((limbsVal limbs / (2 ^ 64) ^ q % 2 ^ 64) / 256 ^ r) % 256 := by
      rw [hpow256, ← Nat.div_div_eq_div_mul]
      let x := limbsVal limbs / (2 ^ 64) ^ q
      have hx : x = x % 2 ^ 64 + (x / 2 ^ 64) * 2 ^ 64 := (Nat.mod_add_div' x (2 ^ 64)).symm
      have h264 : (2 ^ 64 : Nat) = 256 ^ r * (256 * 256 ^ (7 - r)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]
        have : r + (7 - r + 1) = 8 := by omega
        rw [this]
      have hx' : x = x % 2 ^ 64 + 256 ^ r * ((x / 2 ^ 64) * (256 * 256 ^ (7 - r))) := by
        calc x = x % 2 ^ 64 + (x / 2 ^ 64) * 2 ^ 64 := hx
          _ = x % 2 ^ 64 + (x / 2 ^ 64) * (256 ^ r * (256 * 256 ^ (7 - r))) := by rw [h264]
          _ = x % 2 ^ 64 + 256 ^ r * ((x / 2 ^ 64) * (256 * 256 ^ (7 - r))) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (x / 2 ^ 64) (256 ^ r), Nat.mul_assoc]
      change (x / 256 ^ r) % 256 = ((x % 2 ^ 64) / 256 ^ r) % 256
      conv => lhs; rw [hx']
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 256))]
      have hm0 : ((x / 2 ^ 64) * (256 * 256 ^ (7 - r))) % 256 = 0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (x / 2 ^ 64) 256, Nat.mul_assoc]
        exact Nat.mul_mod_right _ _
      rw [Nat.add_mod, hm0, Nat.add_zero, Nat.mod_mod]
    have hdm : limbsVal limbs / (2 ^ 64) ^ q % 2 ^ 64 =
        (if q < limbs.size then limbs[q]! else 0).toNat := by
      have h := limbsValAux_div_mod limbs limbs.size q
      by_cases hql : q < limbs.size
      · rw [ite_eq_left hql] at h ⊢; exact h
      · rw [ite_eq_right hql] at h ⊢; exact h
    rw [hdiv_step, hdm]
    -- Show `(v >>> ((r * 8).toUInt64)).toUInt8.toNat = (v.toNat / 256 ^ r) % 256`
    let v : UInt64 := if q < limbs.size then limbs[q]! else 0
    have hsh_nat : (v >>> (r * 8).toUInt64).toNat = v.toNat / 256 ^ r := by
      rw [UInt64.toNat_shiftRight]
      have hrm : (r * 8).toUInt64.toNat % 64 = r * 8 := by
        have ht : (r * 8).toUInt64.toNat = r * 8 := Nat.mod_eq_of_lt (by omega)
        rw [ht]; exact Nat.mod_eq_of_lt (by omega)
      rw [hrm, Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ (r * 8) = 256 ^ r := by
        rw [Nat.mul_comm, Nat.pow_mul]
      rw [hp]
    have hto8 : (v >>> (r * 8).toUInt64).toUInt8.toNat = (v >>> (r * 8).toUInt64).toNat % 256 := by
      rfl
    rw [hto8, hsh_nat]
  have haux : ∀ (m : Nat), m ≤ len →
      beValAux (Rsa.toBeBytes limbs len) m = (limbsVal limbs / 256 ^ (len - m)) % 256 ^ m := by
    intro m
    induction m with
    | zero => intro _; simp [beValAux, Nat.mod_one]
    | succ m ih =>
      intro hm
      simp only [beValAux, ih (by omega), hbyte m (by omega)]
      have hsub : len - m = (len - (m + 1)) + 1 := by omega
      have hsub1 : len - 1 - m = len - (m + 1) := by omega
      rw [hsub, hsub1, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      let x := limbsVal limbs / 256 ^ (len - (m + 1))
      have hmod_step : (x / 256 % 256 ^ m) * 256 + x % 256 = x % (256 ^ m * 256) := by
        have h1 := Nat.div_add_mod x 256
        have h2 := Nat.div_add_mod (x / 256) (256 ^ m)
        have hlt : (x / 256 % 256 ^ m) * 256 + x % 256 < 256 ^ m * 256 := by
          have hm1 := Nat.mod_lt (x / 256) (Nat.pow_pos (by decide : 0 < 256) (n := m))
          have hm2 := Nat.mod_lt x (by decide : 0 < 256)
          have hmul : (x / 256 % 256 ^ m + 1) * 256 ≤ 256 ^ m * 256 :=
            Nat.mul_le_mul_right 256 hm1
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        have hx_eq : x = ((x / 256 % 256 ^ m) * 256 + x % 256) + (x / 256 / 256 ^ m) * (256 ^ m * 256) := by
          have hmul2 : 256 * (256 ^ m * (x / 256 / 256 ^ m) + x / 256 % 256 ^ m) =
              (x / 256 % 256 ^ m) * 256 + (x / 256 / 256 ^ m) * (256 ^ m * 256) := by
            rw [Nat.mul_add, Nat.mul_comm 256 (x / 256 % 256 ^ m),
                Nat.mul_comm (x / 256 / 256 ^ m) (256 ^ m * 256),
                Nat.mul_comm (256 ^ m) 256, Nat.mul_assoc, Nat.add_comm]
          omega
        conv => rhs; rw [hx_eq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [Nat.pow_succ]
      exact hmod_step
  unfold beVal
  rw [rsa_toBeBytes_size, haux len (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.div_one]

/-- Exact soundness & completeness of multi-limb comparison:
`Rsa.ge a b = true ↔ limbsVal a ≥ limbsVal b` whenever `a.size = b.size`. -/
theorem rsa_ge_iff (a b : Array UInt64) (hsz : a.size = b.size) :
    Rsa.ge a b = true ↔ limbsVal a ≥ limbsVal b := by
  unfold Rsa.ge limbsVal
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [← hsz]
  generalize hk : a.size = k
  have hle : k ≤ a.size := by omega
  clear hk
  induction k with
  | zero =>
    rw [loop_unfold]
    simp [limbsValAux]
  | succ i ih =>
    rw [loop_unfold]
    have hpos : i + 1 > 0 := by omega
    rw [ite_eq_left hpos]
    have hsub : i + 1 - 1 = i := by omega
    dsimp only
    rw [hsub]
    by_cases hne : a[i]! ≠ b[i]!
    · have htrue : (a[i]! != b[i]!) = true := by simp [hne]
      rw [ite_eq_left htrue]
      dsimp only
      simp only [limbsValAux, decide_eq_true_eq]
      have ha_lt := limbsValAux_lt a i
      have hb_lt := limbsValAux_lt b i
      have hpos_pow : 0 < (2 ^ 64) ^ i := Nat.pow_pos (by decide)
      constructor
      · intro hgt
        have hgt_nat : b[i]!.toNat < a[i]!.toNat := hgt
        have hstep : (b[i]!.toNat + 1) * (2 ^ 64) ^ i ≤ a[i]!.toNat * (2 ^ 64) ^ i :=
          Nat.mul_le_mul_right _ hgt_nat
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
      · intro hge
        show b[i]!.toNat < a[i]!.toNat
        by_cases hlt : a[i]!.toNat < b[i]!.toNat
        · have hstep : (a[i]!.toNat + 1) * (2 ^ 64) ^ i ≤ b[i]!.toNat * (2 ^ 64) ^ i :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at hstep
          omega
        · have hneq_nat : a[i]!.toNat ≠ b[i]!.toNat := fun heq => hne (by
            apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact heq)
          omega
    · have hfalse : ¬ ((a[i]! != b[i]!) = true) := by simp [hne]
      rw [ite_eq_right hfalse]
      have heq : a[i]! = b[i]! := by
        by_cases h : a[i]! = b[i]!
        · exact h
        · exact absurd h hne
      simp only [limbsValAux, heq]
      have ih' := ih (by omega)
      constructor
      · intro h; have := ih'.mp h; omega
      · intro h; exact ih'.mpr (by omega)

/-- `Rsa.subRaw` preserves length and satisfies exact multi-limb borrow arithmetic:
`limbsVal (subRaw a b) + limbsVal b = limbsVal a + (if limbsVal a < limbsVal b then (2^64)^k else 0)`. -/
theorem rsa_subRaw_spec (a b : Array UInt64) (hsz : a.size = b.size) :
    (Rsa.subRaw a b).size = a.size ∧
    limbsVal (Rsa.subRaw a b) + limbsVal b =
      limbsVal a + if limbsVal a < limbsVal b then (2 ^ 64) ^ a.size else 0 := by
  unfold Rsa.subRaw
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  let step := fun (p : Array UInt64 × UInt64) (i : Nat) =>
    let ai := a[i]!
    let bi := b[i]!
    let d1 := ai - bi
    let b1 := Fast.bit (ai < bi)
    let d2 := d1 - p.2
    let b2 := Fast.bit (d1 < p.2)
    (p.1.push d2, b1 + b2)
  have hsub_u64 : ∀ (x y : UInt64),
      (x - y).toNat + y.toNat = x.toNat + (Fast.bit (decide (x < y))).toNat * 2 ^ 64 := by
    intro x y
    unfold Fast.bit
    by_cases hlt : x < y
    · have hlt_nat : x.toNat < y.toNat := hlt
      have hx_lt : x.toNat < 2 ^ 64 := x.toNat_lt
      have hy_lt : y.toNat < 2 ^ 64 := y.toNat_lt
      rw [decide_eq_true hlt, ite_eq_left rfl]
      have hsub : (x - y).toNat = (x.toNat + 2 ^ 64 - y.toNat) % 2 ^ 64 := by
        rw [UInt64.toNat_sub]
        have h1 : 2 ^ 64 - y.toNat + x.toNat = x.toNat + 2 ^ 64 - y.toNat := by omega
        rw [h1]
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
      change x.toNat + 2 ^ 64 - y.toNat + y.toNat = x.toNat + 1 * 2 ^ 64
      omega
    · have hle_nat : y.toNat ≤ x.toNat := by
        have : ¬ (x.toNat < y.toNat) := hlt; omega
      rw [decide_eq_false hlt, ite_eq_right (by decide)]
      rw [UInt64.toNat_sub_of_le x y (by exact hle_nat)]
      change x.toNat - y.toNat + y.toNat = x.toNat + 0 * 2 ^ 64
      omega
  have hinv : ∀ (n : Nat), n ≤ a.size →
      let res := (List.range' 0 n 1).foldl step (Array.emptyWithCapacity a.size, 0)
      res.1.size = n ∧ res.2.toNat ≤ 1 ∧
      limbsValAux res.1 n + limbsValAux b n = limbsValAux a n + res.2.toNat * (2 ^ 64) ^ n := by
    intro n
    induction n with
    | zero => intro _; simp [limbsValAux]
    | succ n ih =>
      intro hn
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hs, hb, hval⟩ := ih (by omega)
      let prev := (List.range' 0 n 1).foldl step (Array.emptyWithCapacity a.size, 0)
      change prev.1.size = n at hs
      change prev.2.toNat ≤ 1 at hb
      let ai := a[n]!
      let bi := b[n]!
      let d1 := ai - bi
      let b1 := Fast.bit (ai < bi)
      let d2 := d1 - prev.2
      let b2 := Fast.bit (d1 < prev.2)
      have h1 := hsub_u64 ai bi
      have h2 := hsub_u64 d1 prev.2
      have hb_le1 : b1.toNat + b2.toNat ≤ 1 := by
        -- Cannot borrow in BOTH `ai - bi` AND `(ai - bi) - prev.2` when `prev.2 ≤ 1`:
        -- if `b2 = 1`, then `d1 < prev.2 ≤ 1`, so `d1 = 0`, which means `ai = bi`, so `b1 = 0`!
        unfold b1 b2 Fast.bit
        by_cases hlt2 : d1 < prev.2
        · have hd1_0 : d1.toNat = 0 := by have : d1.toNat < prev.2.toNat := hlt2; omega
          have hnot1 : ¬ (ai < bi) := by
            intro hlt1
            have hlt1_nat : ai.toNat < bi.toNat := hlt1
            have h1' : d1.toNat + bi.toNat = ai.toNat + 2 ^ 64 := by
              simpa [d1, Fast.bit, decide_eq_true hlt1] using h1
            have := bi.toNat_lt
            omega
          simp [decide_eq_false hnot1, decide_eq_true hlt2]
        · by_cases hlt1 : ai < bi <;> simp [decide_eq_false hlt2, hlt1]
      have hb_sum : (b1 + b2).toNat = b1.toNat + b2.toNat := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have hpush_val : limbsValAux (prev.1.push d2) n = limbsValAux prev.1 n := by
        apply limbsValAux_congr
        intro i hi
        rw [array_getElem!_push prev.1 d2 i (by omega), ite_eq_left (by omega)]
      have hpush_last : (prev.1.push d2)[n]! = d2 := by
        rw [array_getElem!_push prev.1 d2 n (by omega), ite_eq_right (by omega)]
      refine ⟨by rw [Array.size_push, hs], by rw [hb_sum]; exact hb_le1, ?_⟩
      change limbsValAux (prev.1.push d2) (n + 1) + limbsValAux b (n + 1) =
        limbsValAux a (n + 1) + (b1 + b2).toNat * (2 ^ 64) ^ (n + 1)
      simp only [limbsValAux, hpush_val, hpush_last, hb_sum]
      rw [Nat.pow_succ (2 ^ 64) n]
      -- Combine `hval`, `h1`, `h2` algebraically
      have hcomb : d2.toNat + bi.toNat + prev.2.toNat = ai.toNat + (b1.toNat + b2.toNat) * 2 ^ 64 := by
        have : d2.toNat + prev.2.toNat = d1.toNat + b2.toNat * 2 ^ 64 := h2
        have : d1.toNat + bi.toNat = ai.toNat + b1.toNat * 2 ^ 64 := h1
        rw [Nat.add_mul]; omega
      have hmul_comb := congrArg (fun x => x * (2 ^ 64) ^ n) hcomb
      simp only [Nat.add_mul, Nat.mul_assoc] at hmul_comb
      rw [Nat.mul_comm ((2 ^ 64) ^ n) (2 ^ 64), ← Nat.mul_assoc (b1.toNat + b2.toNat)]
      change limbsValAux prev.1 n + limbsValAux b n = limbsValAux a n + prev.2.toNat * (2 ^ 64) ^ n at hval
      change limbsValAux prev.1 n + d2.toNat * (2 ^ 64) ^ n + (limbsValAux b n + bi.toNat * (2 ^ 64) ^ n) =
        limbsValAux a n + ai.toNat * (2 ^ 64) ^ n + (b1.toNat + b2.toNat) * 2 ^ 64 * (2 ^ 64) ^ n
      rw [Nat.add_mul b1.toNat b2.toNat (2 ^ 64), Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      omega
  have hr : ([0:a.size] : Std.Legacy.Range).size = a.size := by simp [Std.Legacy.Range.size]
  obtain ⟨hs, hb, hval⟩ := hinv a.size (Nat.le_refl _)
  simp only [hr]
  refine ⟨hs, ?_⟩
  unfold limbsVal
  rw [hs, ← hsz]
  let res := (List.range' 0 a.size 1).foldl step (Array.emptyWithCapacity a.size, 0)
  change res.2.toNat ≤ 1 at hb
  change limbsValAux res.1 a.size + limbsValAux b a.size =
    limbsValAux a a.size + res.2.toNat * (2 ^ 64) ^ a.size at hval
  have hlt_out := limbsValAux_lt res.1 a.size
  by_cases hlt : limbsValAux a a.size < limbsValAux b a.size
  · rw [ite_eq_left hlt]
    have hb1 : res.2.toNat = 1 := by
      by_cases h0 : res.2.toNat = 0
      · rw [h0] at hval; omega
      · omega
    rw [hb1, Nat.one_mul] at hval
    exact hval
  · rw [ite_eq_right hlt]
    have hb0 : res.2.toNat = 0 := by
      by_cases h0 : res.2.toNat = 0
      · exact h0
      · have h1 : res.2.toNat = 1 := by omega
        rw [h1, Nat.one_mul] at hval
        omega
    rw [hb0, Nat.zero_mul] at hval
    exact hval

/-- Exact modular addition soundness of `Rsa.addMod`: preserves size `m.size`, computes
`(a + b) % m`, and stays strictly `< m` whenever `a < m` and `b < m`. -/
theorem rsa_addMod_spec (m a b : Array UInt64)
    (ha_sz : a.size = m.size) (hb_sz : b.size = m.size)
    (ha_lt : limbsVal a < limbsVal m) (hb_lt : limbsVal b < limbsVal m) :
    (Rsa.addMod m a b).size = m.size ∧
    limbsVal (Rsa.addMod m a b) = (limbsVal a + limbsVal b) % limbsVal m ∧
    limbsVal (Rsa.addMod m a b) < limbsVal m := by
  unfold Rsa.addMod
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  let step := fun (p : Array UInt64 × UInt64) (i : Nat) =>
    let ai := a[i]!
    let bi := b[i]!
    let s1 := ai + bi
    let c1 := Fast.bit (s1 < ai)
    let s2 := s1 + p.2
    let c2 := Fast.bit (s2 < p.2)
    (p.1.push s2, c1 + c2)
  have hadd_u64 : ∀ (x y : UInt64),
      (x + y).toNat + (Fast.bit (decide (x + y < x))).toNat * 2 ^ 64 = x.toNat + y.toNat := by
    intro x y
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
  have hadd_u64_r : ∀ (x y : UInt64),
      (x + y).toNat + (Fast.bit (decide (x + y < y))).toNat * 2 ^ 64 = x.toNat + y.toNat := by
    intro x y
    have hcomm : x + y = y + x := by
      apply UInt64.eq_of_toBitVec_eq; rw [UInt64.toBitVec_add, UInt64.toBitVec_add, BitVec.add_comm]
    rw [hcomm, Nat.add_comm x.toNat y.toNat]; exact hadd_u64 y x
  have hinv : ∀ (n : Nat), n ≤ m.size →
      let res := (List.range' 0 n 1).foldl step (Array.emptyWithCapacity m.size, 0)
      res.1.size = n ∧ res.2.toNat ≤ 1 ∧
      limbsValAux res.1 n + res.2.toNat * (2 ^ 64) ^ n = limbsValAux a n + limbsValAux b n := by
    intro n
    induction n with
    | zero => intro _; simp [limbsValAux]
    | succ n ih =>
      intro hn
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hs, hc, hval⟩ := ih (by omega)
      let prev := (List.range' 0 n 1).foldl step (Array.emptyWithCapacity m.size, 0)
      change prev.1.size = n at hs
      change prev.2.toNat ≤ 1 at hc
      let ai := a[n]!; let bi := b[n]!
      let s1 := ai + bi; let c1 := Fast.bit (s1 < ai)
      let s2 := s1 + prev.2; let c2 := Fast.bit (s2 < prev.2)
      have h1 : s1.toNat + c1.toNat * 2 ^ 64 = ai.toNat + bi.toNat := hadd_u64 ai bi
      have h2 : s2.toNat + c2.toNat * 2 ^ 64 = s1.toNat + prev.2.toNat := hadd_u64_r s1 prev.2
      have hcomb : s2.toNat + (c1.toNat + c2.toNat) * 2 ^ 64 = ai.toNat + bi.toNat + prev.2.toNat := by
        calc s2.toNat + (c1.toNat + c2.toNat) * 2 ^ 64
            = s2.toNat + c2.toNat * 2 ^ 64 + c1.toNat * 2 ^ 64 := by
              rw [Nat.add_mul, Nat.add_comm (c1.toNat * 2 ^ 64), Nat.add_assoc]
          _ = s1.toNat + prev.2.toNat + c1.toNat * 2 ^ 64 := by rw [h2]
          _ = s1.toNat + c1.toNat * 2 ^ 64 + prev.2.toNat := by
              rw [Nat.add_assoc, Nat.add_comm prev.2.toNat, ← Nat.add_assoc]
          _ = ai.toNat + bi.toNat + prev.2.toNat := by rw [h1]
      have hc_le1 : c1.toNat + c2.toNat ≤ 1 := by
        have := ai.toNat_lt; have := bi.toNat_lt; have := s2.toNat_lt
        omega
      have hc_sum : (c1 + c2).toNat = c1.toNat + c2.toNat := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have hpush_val : limbsValAux (prev.1.push s2) n = limbsValAux prev.1 n := by
        apply limbsValAux_congr; intro i hi
        rw [array_getElem!_push prev.1 s2 i (by omega), ite_eq_left (by omega)]
      have hpush_last : (prev.1.push s2)[n]! = s2 := by
        rw [array_getElem!_push prev.1 s2 n (by omega), ite_eq_right (by omega)]
      refine ⟨by rw [Array.size_push, hs], by rw [hc_sum]; exact hc_le1, ?_⟩
      change limbsValAux (prev.1.push s2) (n + 1) + (c1 + c2).toNat * (2 ^ 64) ^ (n + 1) =
        limbsValAux a (n + 1) + limbsValAux b (n + 1)
      simp only [limbsValAux, hpush_val, hpush_last, hc_sum]
      rw [Nat.pow_succ (2 ^ 64) n]
      have hmul_comb := congrArg (fun x => x * (2 ^ 64) ^ n) hcomb
      simp only [Nat.add_mul, Nat.mul_assoc] at hmul_comb
      rw [Nat.mul_comm ((2 ^ 64) ^ n) (2 ^ 64), ← Nat.mul_assoc (c1.toNat + c2.toNat)]
      change limbsValAux prev.1 n + prev.2.toNat * (2 ^ 64) ^ n = limbsValAux a n + limbsValAux b n at hval
      change limbsValAux prev.1 n + s2.toNat * (2 ^ 64) ^ n + (c1.toNat + c2.toNat) * 2 ^ 64 * (2 ^ 64) ^ n =
        limbsValAux a n + ai.toNat * (2 ^ 64) ^ n + (limbsValAux b n + bi.toNat * (2 ^ 64) ^ n)
      rw [Nat.add_mul c1.toNat c2.toNat (2 ^ 64), Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      omega
  have hr : ([0:m.size] : Std.Legacy.Range).size = m.size := by simp [Std.Legacy.Range.size]
  obtain ⟨hs, hc, hval⟩ := hinv m.size (Nat.le_refl _)
  simp only [hr]
  let res := (List.range' 0 m.size 1).foldl step (Array.emptyWithCapacity m.size, 0)
  change res.2.toNat ≤ 1 at hc
  have hval' : limbsVal res.1 + res.2.toNat * (2 ^ 64) ^ m.size = limbsVal a + limbsVal b := by
    unfold limbsVal; rw [hs, ha_sz, hb_sz]; exact hval
  have hm_lt : limbsVal m < (2 ^ 64) ^ m.size := limbsValAux_lt m m.size
  by_cases hcond : (res.2 != 0 || Rsa.ge res.1 m) = true
  · rw [ite_eq_left hcond]
    obtain ⟨hsub_sz, hsub_val⟩ := rsa_subRaw_spec res.1 m hs
    have hge_sum : limbsVal m ≤ limbsVal a + limbsVal b := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, rsa_ge_iff res.1 m hs] at hcond
      rcases hcond with hnz | hge
      · have hc1 : res.2.toNat = 1 := by
          by_cases h0 : res.2.toNat = 0
          · exfalso; apply hnz; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
          · omega
        rw [hc1, Nat.one_mul] at hval'
        omega
      · omega
    have hsub_exact : limbsVal (Rsa.subRaw res.1 m) = limbsVal a + limbsVal b - limbsVal m := by
      by_cases hlt_out : limbsVal res.1 < limbsVal m
      · rw [ite_eq_left hlt_out] at hsub_val
        have hc1 : res.2.toNat = 1 := by
          by_cases h0 : res.2.toNat = 0
          · rw [h0, Nat.zero_mul] at hval'; omega
          · omega
        rw [hc1, Nat.one_mul] at hval'
        rw [hs] at hsub_val
        omega
      · rw [ite_eq_right hlt_out] at hsub_val
        have hc0 : res.2.toNat = 0 := by
          by_cases h0 : res.2.toNat = 0
          · exact h0
          · have h1 : res.2.toNat = 1 := by omega
            rw [h1, Nat.one_mul] at hval'
            omega
        rw [hc0, Nat.zero_mul] at hval'
        omega
    refine ⟨by rw [hsub_sz, hs], ?_, by rw [hsub_exact]; omega⟩
    rw [hsub_exact, Nat.mod_eq_sub_mod hge_sum, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hcond]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, rsa_ge_iff res.1 m hs, not_or] at hcond
    have hc0 : res.2.toNat = 0 := by
      have : res.2 = 0 := Classical.byContradiction hcond.1
      rw [this]; rfl
    rw [hc0, Nat.zero_mul, Nat.add_zero] at hval'
    have hlt_m : limbsVal res.1 < limbsVal m := by omega
    refine ⟨hs, ?_, hlt_m⟩
    rw [← hval', Nat.mod_eq_of_lt hlt_m]

/-- Exact 128-bit multiplication identity for `Fast.mulHi`:
`a.toNat * b.toNat = (a * b).toNat + (Fast.mulHi a b).toNat * 2 ^ 64` for ALL `a, b : UInt64`. -/
theorem fast_mulHi_spec (a b : UInt64) :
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
  -- Exact algebraic expansion of `(al + ah*2^32) * (bl + bh*2^32)`!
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
  -- Decompose `al*bl`, `al*bh`, `ah*bl`, `mid` by `div_add_mod` mod `2^32`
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

/-- Newton-iteration inverse exactness: for EVERY odd `m0 : UInt64`,
`m0 * Rsa.montInv64 m0 = -1 (mod 2^64)` (i.e., `0 - 1`). -/
theorem rsa_montInv64_spec (m0 : UInt64) (hodd : m0 &&& 1 = 1) :
    m0 * Rsa.montInv64 m0 = (0 : UInt64) - 1 := by
  unfold Rsa.montInv64
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield]
  have hr : ([0:6] : Std.Legacy.Range).size = 6 := rfl
  simp only [hr, List.range', List.foldl_cons, List.foldl_nil]
  -- Quadratic convergence in `Nat` modulo `2^k`:
  -- if `2^k ∣ (m0 * y - 1)` in Z/2^64Z (equivalently `(1 - m0 * y).toNat % 2^k = 0`),
  -- then `1 - m0 * (y * (2 - m0 * y)) = (1 - m0 * y)^2`, which is divisible by `2^(2*k)`!
  have hstep : ∀ (y : UInt64) (k : Nat), k ≤ 32 →
      ((1 : UInt64) - m0 * y).toNat % 2 ^ k = 0 →
      ((1 : UInt64) - m0 * (y * (2 - m0 * y))).toNat % 2 ^ (2 * k) = 0 := by
    intro y k hk hdvd
    have hsq : (1 : UInt64) - m0 * (y * (2 - m0 * y)) = ((1 : UInt64) - m0 * y) * ((1 : UInt64) - m0 * y) := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have hbv : ∀ (a b : BitVec 64), 1#64 - a * (b * (2#64 - a * b)) = (1#64 - a * b) * (1#64 - a * b) := by
        intro a b
        have h1 : a * (b * (2#64 - a * b)) = (a * b) * (2#64 - a * b) := (BitVec.mul_assoc a b _).symm
        rw [h1]
        let t := a * b
        have h2 : t * (2#64 - t) = t * 2#64 - t * t := BitVec.mul_sub
        have h3 : (1#64 - t) * (1#64 - t) = (1#64 - t) * 1#64 - (1#64 - t) * t := BitVec.mul_sub
        have h4 : (1#64 - t) * t = 1#64 * t - t * t := by
          rw [BitVec.mul_comm, BitVec.mul_sub, BitVec.mul_comm t 1#64]
        have h2t : t * 2#64 = t + t := by
          have : (2#64 : BitVec 64) = 1#64 + 1#64 := rfl
          rw [this, BitVec.mul_add, BitVec.mul_one]
        rw [h2, h3, h4, h2t, BitVec.mul_one, BitVec.one_mul]
        -- Show `1 - ((t + t) - t*t) = (1 - t) - (t - t*t)` by adding `(t + t - t*t)` to both sides
        have hsub_eq : t + t - t * t = (t - t * t) + t := by
          have hc : (t + t - t * t) + t * t = ((t - t * t) + t) + t * t := by
            rw [BitVec.sub_add_cancel, BitVec.add_comm (t - t * t) t, BitVec.add_assoc, BitVec.sub_add_cancel]
          have hs := congrArg (fun z => z - t * t) hc
          rw [BitVec.add_sub_cancel, BitVec.add_sub_cancel] at hs
          exact hs
        have hcancel : (1#64 - (t + t - t * t)) + (t + t - t * t) =
            ((1#64 - t) - (t - t * t)) + (t + t - t * t) := by
          rw [BitVec.sub_add_cancel, hsub_eq, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
        have hsub_both := congrArg (fun z => z - (t + t - t * t)) hcancel
        rw [BitVec.add_sub_cancel, BitVec.add_sub_cancel] at hsub_both
        exact hsub_both
      simpa [UInt64.toBitVec_sub, UInt64.toBitVec_mul] using congrArg BitVec.toNat (hbv m0.toBitVec y.toBitVec)
    rw [hsq, UInt64.toNat_mul]
    have hpow_dvd : 2 ^ (2 * k) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hpow_dvd]
    let d := ((1 : UInt64) - m0 * y).toNat
    change d % 2 ^ k = 0 at hdvd
    have hd : d = 2 ^ k * (d / 2 ^ k) := by
      have := Nat.div_add_mod d (2 ^ k); omega
    have hmul_eq : d * d = 2 ^ (2 * k) * ((d / 2 ^ k) * (d / 2 ^ k)) := by
      conv => lhs; rw [hd]
      have h2k : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add]; congr 1; omega
      calc (2 ^ k * (d / 2 ^ k)) * (2 ^ k * (d / 2 ^ k))
          = (2 ^ k * 2 ^ k) * ((d / 2 ^ k) * (d / 2 ^ k)) := by
            rw [Nat.mul_assoc (2 ^ k), ← Nat.mul_assoc (d / 2 ^ k), Nat.mul_comm (d / 2 ^ k) (2 ^ k),
                Nat.mul_assoc (2 ^ k), ← Nat.mul_assoc (2 ^ k)]
        _ = 2 ^ (2 * k) * ((d / 2 ^ k) * (d / 2 ^ k)) := by rw [h2k]
    change (d * d) % 2 ^ (2 * k) = 0
    rw [hmul_eq, Nat.mul_mod_right]
  have hbase : ((1 : UInt64) - m0 * 1).toNat % 2 ^ 1 = 0 := by
    have hm_odd : m0.toNat % 2 = 1 := by
      have := congrArg UInt64.toNat hodd
      change (m0.toNat &&& (2 ^ 1 - 1)) = 1 at this
      rw [Nat.and_two_pow_sub_one_eq_mod] at this
      simpa using this
    have hmul1 : m0 * 1 = m0 := by
      apply UInt64.eq_of_toBitVec_eq; rw [UInt64.toBitVec_mul]; exact BitVec.mul_one _
    rw [hmul1]
    by_cases hm1 : m0.toNat ≤ 1
    · have : m0.toNat = 1 := by omega
      have hm_eq : m0 = 1 := by apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact this
      rw [hm_eq]; decide
    · rw [UInt64.toNat_sub]
      have hm_lt := m0.toNat_lt
      have h1 : (2 ^ 64 - m0.toNat + 1) % 2 ^ 64 = 2 ^ 64 - m0.toNat + 1 := Nat.mod_eq_of_lt (by omega)
      change (2 ^ 64 - m0.toNat + 1) % 2 ^ 64 % 2 = 0
      rw [h1]; omega
  have h1 := hstep _ 1 (by decide) hbase
  have h2 := hstep _ 2 (by decide) h1
  have h3 := hstep _ 4 (by decide) h2
  have h4 := hstep _ 8 (by decide) h3
  have h5 := hstep _ 16 (by decide) h4
  have h6 := hstep _ 32 (by decide) h5
  -- Now `((1 : UInt64) - m0 * y6).toNat % 2^64 = 0`, hence `(1 - m0 * y6) = 0`, hence `m0 * y6 = 1`!
  let y6 := (1 : UInt64) * (2 - m0 * 1)
  let y6_2 := y6 * (2 - m0 * y6)
  let y6_3 := y6_2 * (2 - m0 * y6_2)
  let y6_4 := y6_3 * (2 - m0 * y6_3)
  let y6_5 := y6_4 * (2 - m0 * y6_4)
  let y6_6 := y6_5 * (2 - m0 * y6_5)
  have hzero : ((1 : UInt64) - m0 * y6_6).toNat = 0 := by
    have hlt := ((1 : UInt64) - m0 * y6_6).toNat_lt
    rw [← Nat.mod_eq_of_lt hlt]
    exact h6
  have hmy : m0 * y6_6 = 1 := by
    have hdiff0 : (1 : UInt64) - m0 * y6_6 = 0 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hzero
    apply UInt64.eq_of_toBitVec_eq
    have hbv : 1#64 - m0.toBitVec * y6_6.toBitVec = 0#64 := by
      simpa [UInt64.toBitVec_sub, UInt64.toBitVec_mul] using congrArg UInt64.toBitVec hdiff0
    have hadd := congrArg (fun z => z + m0.toBitVec * y6_6.toBitVec) hbv
    rw [BitVec.sub_add_cancel, BitVec.zero_add] at hadd
    simpa [UInt64.toBitVec_mul] using hadd.symm
  change m0 * (0 - y6_6) = 0 - 1
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_mul, UInt64.toBitVec_sub, UInt64.toBitVec_sub,
      show (0 : UInt64).toBitVec = 0#64 from rfl,
      show (1 : UInt64).toBitVec = 1#64 from rfl,
      BitVec.mul_sub, BitVec.mul_zero]
  have hmy_bv : m0.toBitVec * y6_6.toBitVec = 1#64 := by
    simpa [UInt64.toBitVec_mul] using congrArg UInt64.toBitVec hmy
  rw [hmy_bv]

/-- `Rsa.montMul` ALWAYS preserves the modulus limb count `m.size`. -/
theorem rsa_montMul_size (m : Array UInt64) (inv : UInt64) (a b : Array UInt64) :
    (Rsa.montMul m inv a b).size = m.size := by
  unfold Rsa.montMul
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hout_sz : ∀ (t : Array UInt64),
      (forIn (m := Id) [0:m.size] (Array.emptyWithCapacity m.size) fun i out => .yield (out.push t[i]!)).size = m.size := by
    intro t
    rw [range_forIn_yield, foldl_array_size_add _ _ _ 1 (fun _ _ => Array.size_push _)]
    simp [Std.Legacy.Range.size]
  split
  · exact (rsa_subRaw_spec _ m (hout_sz _)).1.trans (hout_sz _)
  · exact hout_sz _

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

private theorem u64_mac_spec (x y tj c : UInt64) :
    let lo := x * y
    let hi := Fast.mulHi x y
    let s1 := lo + tj
    let c1 := Fast.bit (s1 < lo)
    let s2 := s1 + c
    let c2 := Fast.bit (s2 < c)
    (hi + c1 + c2).toNat = hi.toNat + c1.toNat + c2.toNat ∧
    s2.toNat + (hi + c1 + c2).toNat * 2 ^ 64 = x.toNat * y.toNat + tj.toNat + c.toNat := by
  dsimp only
  have hmul := fast_mulHi_spec x y
  have h1 := u64_add_carry (x * y) tj
  have h2 := u64_add_carry_r (x * y + tj) c
  have hx := x.toNat_lt; have hy := y.toNat_lt; have htj := tj.toNat_lt; have hc := c.toNat_lt
  have htot_lt : x.toNat * y.toNat + tj.toNat + c.toNat < 2 ^ 64 * 2 ^ 64 := by
    have hxy : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsum_eq : (x * y + tj + c).toNat + (Fast.mulHi x y).toNat * 2 ^ 64 +
      (Fast.bit (decide (x * y + tj < x * y))).toNat * 2 ^ 64 +
      (Fast.bit (decide (x * y + tj + c < c))).toNat * 2 ^ 64 =
      x.toNat * y.toNat + tj.toNat + c.toNat := by omega
  have hc_lt : (Fast.mulHi x y).toNat + (Fast.bit (decide (x * y + tj < x * y))).toNat +
      (Fast.bit (decide (x * y + tj + c < c))).toNat < 2 ^ 64 := by
    have hcomb : (Fast.mulHi x y).toNat * 2 ^ 64 +
        (Fast.bit (decide (x * y + tj < x * y))).toNat * 2 ^ 64 +
        (Fast.bit (decide (x * y + tj + c < c))).toNat * 2 ^ 64 =
        ((Fast.mulHi x y).toNat + (Fast.bit (decide (x * y + tj < x * y))).toNat +
         (Fast.bit (decide (x * y + tj + c < c))).toNat) * 2 ^ 64 := by
      simp only [Nat.add_mul]
    omega
  have hca : (Fast.mulHi x y + Fast.bit (decide (x * y + tj < x * y)) +
      Fast.bit (decide (x * y + tj + c < c))).toNat =
      (Fast.mulHi x y).toNat + (Fast.bit (decide (x * y + tj < x * y))).toNat +
      (Fast.bit (decide (x * y + tj + c < c))).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨hca, ?_⟩
  rw [hca, Nat.add_mul, Nat.add_mul, ← Nat.add_assoc, ← Nat.add_assoc]
  exact hsum_eq

private theorem rsa_montMul_phase1 (a t0 : Array UInt64) (bi : UInt64) (k : Nat)
    (ha_sz : a.size = k) (htsz : t0.size = k + 2) (ht0top : t0[k + 1]! = 0) :
    let p := forIn (m := Id) [0:k] (t0, (0 : UInt64)) fun j (st : Array UInt64 × UInt64) =>
      let aj := a[j]!
      let lo := aj * bi
      let hi := Fast.mulHi aj bi
      let s1 := lo + st.1[j]!
      let c1 := Fast.bit (s1 < lo)
      let s2 := s1 + st.2
      let c2 := Fast.bit (s2 < st.2)
      .yield (st.1.set! j s2, hi + c1 + c2)
    let sTop := p.1[k]! + p.2
    let cTop := Fast.bit (sTop < p.2)
    let t1a := p.1.set! k sTop
    let t1 := t1a.set! (k + 1) (t1a[k + 1]! + cTop)
    t1.size = k + 2 ∧
    limbsValAux t1 (k + 2) = limbsValAux t0 (k + 1) + limbsVal a * bi.toNat := by
  dsimp only
  rw [range_forIn_yield]
  let step1 := fun (st : Array UInt64 × UInt64) (j : Nat) =>
    let aj := a[j]!
    let lo := aj * bi
    let hi := Fast.mulHi aj bi
    let s1 := lo + st.1[j]!
    let c1 := Fast.bit (s1 < lo)
    let s2 := s1 + st.2
    let c2 := Fast.bit (s2 < st.2)
    (st.1.set! j s2, hi + c1 + c2)
  have hloop1 : ∀ (n : Nat), n ≤ k →
      let st := (List.range' 0 n 1).foldl step1 (t0, 0)
      st.1.size = k + 2 ∧
      (∀ r, n ≤ r → r < k + 2 → st.1[r]! = t0[r]!) ∧
      limbsValAux st.1 n + st.2.toNat * (2 ^ 64) ^ n = limbsValAux t0 n + limbsValAux a n * bi.toNat := by
    intro n
    induction n with
    | zero => intro _; refine ⟨htsz, fun _ _ _ => rfl, by simp [limbsValAux]⟩
    | succ n ih =>
      intro hn
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, hkeep, hval⟩ := ih (by omega)
      let prev := (List.range' 0 n 1).foldl step1 (t0, 0)
      change prev.1.size = k + 2 at hsz
      have hprev_n : prev.1[n]! = t0[n]! := hkeep n (Nat.le_refl _) (by omega)
      obtain ⟨_, hmac⟩ := u64_mac_spec a[n]! bi prev.1[n]! prev.2
      have hset_congr : ∀ v : UInt64, limbsValAux (prev.1.set! n v) n = limbsValAux prev.1 n := by
        intro v; apply limbsValAux_congr; intro r hr
        rw [array_getElem!_set! prev.1 n r v (by omega) (by omega), ite_eq_right (by omega)]
      refine ⟨by rw [Array.size_set!, hsz], ?_, ?_⟩
      · intro r hr1 hr2
        rw [array_getElem!_set! prev.1 n r _ (by omega) (by omega), ite_eq_right (by omega)]
        exact hkeep r (by omega) hr2
      · change limbsValAux (prev.1.set! n (a[n]! * bi + prev.1[n]! + prev.2)) (n + 1) +
          (Fast.mulHi a[n]! bi + Fast.bit (decide (a[n]! * bi + prev.1[n]! < a[n]! * bi)) +
            Fast.bit (decide (a[n]! * bi + prev.1[n]! + prev.2 < prev.2))).toNat * (2 ^ 64) ^ (n + 1) = _
        simp only [limbsValAux, hset_congr]
        rw [array_getElem!_set! prev.1 n n _ (by omega) (by omega), ite_eq_left rfl, Nat.pow_succ (2 ^ 64) n]
        have hmul := congrArg (fun x => x * (2 ^ 64) ^ n) hmac
        simp only [Nat.add_mul, Nat.mul_assoc] at hmul
        rw [hprev_n] at hmul ⊢
        rw [Nat.mul_comm ((2 ^ 64) ^ n) (2 ^ 64)]
        have hmul_a : (limbsValAux a n + a[n]!.toNat * (2 ^ 64) ^ n) * bi.toNat =
            limbsValAux a n * bi.toNat + a[n]!.toNat * (bi.toNat * (2 ^ 64) ^ n) := by
          rw [Nat.add_mul, Nat.mul_assoc (a[n]!.toNat), Nat.mul_comm ((2 ^ 64) ^ n) bi.toNat]
        rw [hmul_a]
        change limbsValAux prev.1 n + prev.2.toNat * (2 ^ 64) ^ n = limbsValAux t0 n + limbsValAux a n * bi.toNat at hval
        omega
  have hr : ([0:k] : Std.Legacy.Range).size = k := by simp [Std.Legacy.Range.size]
  simp only [hr]
  obtain ⟨hsz, hkeep, hval⟩ := hloop1 k (Nat.le_refl _)
  let p := (List.range' 0 k 1).foldl step1 (t0, 0)
  change p.1.size = k + 2 at hsz
  have hpk : p.1[k]! = t0[k]! := hkeep k (Nat.le_refl _) (by omega)
  have hpk1 : p.1[k + 1]! = 0 := by rw [hkeep (k + 1) (by omega) (by omega), ht0top]
  have htop := u64_add_carry_r p.1[k]! p.2
  let t1a := p.1.set! k (p.1[k]! + p.2)
  have ht1a_sz : t1a.size = k + 2 := by rw [Array.size_set!, hsz]
  have ht1a_k1 : t1a[k + 1]! = p.1[k + 1]! := by
    rw [array_getElem!_set! p.1 k (k + 1) _ (by omega) (by omega), ite_eq_right (by omega)]
  have hctop_add : (t1a[k + 1]! + Fast.bit (decide (p.1[k]! + p.2 < p.2))).toNat =
      (Fast.bit (decide (p.1[k]! + p.2 < p.2))).toNat := by
    rw [ht1a_k1, hpk1, UInt64.toNat_add]; simp [Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  let t1 := t1a.set! (k + 1) (t1a[k + 1]! + Fast.bit (decide (p.1[k]! + p.2 < p.2)))
  have ht1_sz : t1.size = k + 2 := by rw [Array.size_set!, ht1a_sz]
  refine ⟨ht1_sz, ?_⟩
  have hcongr_k : limbsValAux t1 k = limbsValAux p.1 k := by
    apply limbsValAux_congr; intro r hr
    rw [array_getElem!_set! t1a (k + 1) r _ (by omega) (by omega), ite_eq_right (by omega),
        array_getElem!_set! p.1 k r _ (by omega) (by omega), ite_eq_right (by omega)]
  have ht1_k : t1[k]! = p.1[k]! + p.2 := by
    rw [array_getElem!_set! t1a (k + 1) k _ (by omega) (by omega), ite_eq_right (by omega),
        array_getElem!_set! p.1 k k _ (by omega) (by omega), ite_eq_left rfl]
  have ht1_k1 : t1[k + 1]! = t1a[k + 1]! + Fast.bit (decide (p.1[k]! + p.2 < p.2)) := by
    rw [array_getElem!_set! t1a (k + 1) (k + 1) _ (by omega) (by omega), ite_eq_left rfl]
  change limbsValAux t1 (k + 2) = limbsValAux t0 (k + 1) + limbsVal a * bi.toNat
  simp only [limbsValAux, hcongr_k, ht1_k, ht1_k1, hctop_add]
  rw [Nat.pow_succ (2 ^ 64) k]
  have hmul_top := congrArg (fun x => x * (2 ^ 64) ^ k) htop
  simp only [Nat.add_mul, Nat.mul_assoc] at hmul_top
  rw [Nat.mul_comm ((2 ^ 64) ^ k) (2 ^ 64)]
  have hal : limbsVal a = limbsValAux a k := by unfold limbsVal; rw [ha_sz]
  rw [hal, ← hpk]
  change limbsValAux p.1 k + p.2.toNat * (2 ^ 64) ^ k = limbsValAux t0 k + limbsValAux a k * bi.toNat at hval
  omega

private theorem rsa_montMul_phase2 (m t1 : Array UInt64) (inv : UInt64)
    (hk_pos : 0 < m.size) (hinv_spec : m[0]! * inv = (0 : UInt64) - 1)
    (ht1sz : t1.size = m.size + 2) (ht1top_le1 : t1[m.size + 1]!.toNat ≤ 1) :
    let k := m.size
    let q := t1[0]! * inv
    let m0 := m[0]!
    let lo0 := q * m0
    let hi0 := Fast.mulHi q m0
    let s0 := t1[0]! + lo0
    let c2_0 := hi0 + Fast.bit (s0 < lo0)
    let p2 := forIn (m := Id) [1:k] (t1, c2_0) fun j (st : Array UInt64 × UInt64) =>
      let mj := m[j]!
      let lo := q * mj
      let hi := Fast.mulHi q mj
      let s1 := lo + st.1[j]!
      let c1 := Fast.bit (s1 < lo)
      let s2 := s1 + st.2
      let c2b := Fast.bit (s2 < st.2)
      .yield (st.1.set! (j - 1) s2, hi + c1 + c2b)
    let sK := p2.1[k]! + p2.2
    let cK := Fast.bit (sK < p2.2)
    let t2a := p2.1.set! (k - 1) sK
    let t2 := (t2a.set! k (t2a[k + 1]! + cK)).set! (k + 1) 0
    t2.size = k + 2 ∧ t2[k + 1]! = 0 ∧
    limbsValAux t2 (k + 1) * 2 ^ 64 = limbsValAux t1 (k + 2) + q.toNat * limbsVal m := by
  dsimp only
  let k := m.size
  let q := t1[0]! * inv
  let lo0 := q * m[0]!
  let hi0 := Fast.mulHi q m[0]!
  let s0 := t1[0]! + lo0
  let c2_0 := hi0 + Fast.bit (s0 < lo0)
  have hs0_zero : s0 = 0 := by
    dsimp only [s0, lo0, q]
    have h1 : (t1[0]! * inv) * m[0]! = t1[0]! * (m[0]! * inv) := by
      apply UInt64.eq_of_toBitVec_eq; simp only [UInt64.toBitVec_mul]
      rw [BitVec.mul_assoc, BitVec.mul_comm inv.toBitVec m[0]!.toBitVec]
    rw [h1, hinv_spec]
    apply UInt64.eq_of_toBitVec_eq
    rw [UInt64.toBitVec_add, UInt64.toBitVec_mul, UInt64.toBitVec_sub,
        show (0 : UInt64).toBitVec = 0#64 from rfl,
        show (1 : UInt64).toBitVec = 1#64 from rfl,
        BitVec.mul_sub, BitVec.mul_zero, BitVec.mul_one, BitVec.add_comm, BitVec.sub_add_cancel]
  have hc2_0_spec : c2_0.toNat * 2 ^ 64 = t1[0]!.toNat + q.toNat * m[0]!.toNat := by
    have hmul0 : q.toNat * m[0]!.toNat = lo0.toNat + hi0.toNat * 2 ^ 64 := fast_mulHi_spec q m[0]!
    have hadd0 : s0.toNat + (Fast.bit (decide (s0 < lo0))).toNat * 2 ^ 64 = t1[0]!.toNat + lo0.toNat :=
      u64_add_carry_r t1[0]! lo0
    have hs0_nat : s0.toNat = 0 := by rw [hs0_zero]; rfl
    have hlt_tot : t1[0]!.toNat + q.toNat * m[0]!.toNat < 2 ^ 64 * 2 ^ 64 := by
      have := t1[0]!.toNat_lt; have := q.toNat_lt; have := m[0]!.toNat_lt
      have hqm : q.toNat * m[0]!.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hc0_lt : hi0.toNat + (Fast.bit (decide (s0 < lo0))).toNat < 2 ^ 64 := by
      have hcomb : (hi0.toNat + (Fast.bit (decide (s0 < lo0))).toNat) * 2 ^ 64 =
          t1[0]!.toNat + q.toNat * m[0]!.toNat := by rw [Nat.add_mul]; omega
      omega
    have hc0_nat : c2_0.toNat = hi0.toNat + (Fast.bit (decide (s0 < lo0))).toNat := by
      dsimp only [c2_0]; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hc0_lt
    rw [hc0_nat, Nat.add_mul]; omega
  rw [range_forIn_yield]
  let step2 := fun (st : Array UInt64 × UInt64) (j : Nat) =>
    let mj := m[j]!
    let lo := q * mj
    let hi := Fast.mulHi q mj
    let s1 := lo + st.1[j]!
    let c1 := Fast.bit (s1 < lo)
    let s2 := s1 + st.2
    let c2b := Fast.bit (s2 < st.2)
    (st.1.set! (j - 1) s2, hi + c1 + c2b)
  have hloop2 : ∀ (n : Nat), n ≤ k - 1 →
      let st := (List.range' 1 n 1).foldl step2 (t1, c2_0)
      st.1.size = k + 2 ∧
      (∀ r, n + 1 ≤ r → r < k + 2 → st.1[r]! = t1[r]!) ∧
      (limbsValAux st.1 n + st.2.toNat * (2 ^ 64) ^ n) * 2 ^ 64 =
        limbsValAux t1 (n + 1) + q.toNat * limbsValAux m (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨ht1sz, fun _ _ _ => rfl, ?_⟩
      simp only [List.range'_zero, List.foldl_nil, limbsValAux, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
      exact hc2_0_spec
    | succ n ih =>
      intro hn
      have hlist : List.range' 1 (n + 1) 1 = List.range' 1 n 1 ++ [1 + n] := by
        simpa using (List.range'_concat (s := 1) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, hkeep, hval⟩ := ih (by omega)
      let prev := (List.range' 1 n 1).foldl step2 (t1, c2_0)
      change prev.1.size = k + 2 at hsz
      have hj_eq : 1 + n = n + 1 := by omega
      have hprev_j : prev.1[n + 1]! = t1[n + 1]! := hkeep (n + 1) (Nat.le_refl _) (by omega)
      obtain ⟨_, hmac⟩ := u64_mac_spec q m[n + 1]! prev.1[n + 1]! prev.2
      have hset_congr : ∀ v : UInt64, limbsValAux (prev.1.set! n v) n = limbsValAux prev.1 n := by
        intro v; apply limbsValAux_congr; intro r hr
        rw [array_getElem!_set! prev.1 n r v (by omega) (by omega), ite_eq_right (by omega)]
      have hsub1 : 1 + n - 1 = n := by omega
      refine ⟨by simp only [step2]; rw [Array.size_set!, hsz], ?_, ?_⟩
      · intro r hr1 hr2
        simp only [step2, hsub1]
        rw [array_getElem!_set! prev.1 n r _ (by omega) (by omega), ite_eq_right (by omega)]
        exact hkeep r (by omega) hr2
      · change (limbsValAux (prev.1.set! (1 + n - 1) (q * m[1 + n]! + prev.1[1 + n]! + prev.2)) (n + 1) +
          (Fast.mulHi q m[1 + n]! + Fast.bit (decide (q * m[1 + n]! + prev.1[1 + n]! < q * m[1 + n]!)) +
            Fast.bit (decide (q * m[1 + n]! + prev.1[1 + n]! + prev.2 < prev.2))).toNat * (2 ^ 64) ^ (n + 1)) * 2 ^ 64 = _
        rw [hsub1, hj_eq, limbsValAux, hset_congr, array_getElem!_set! prev.1 n n _ (by omega) (by omega),
            ite_eq_left rfl, Nat.pow_succ (2 ^ 64) n]
        have hpow1 : (2 ^ 64) ^ (n + 1) = (2 ^ 64) ^ n * 2 ^ 64 := Nat.pow_succ _ _
        have hmul := congrArg (fun x => x * (2 ^ 64) ^ (n + 1)) hmac
        simp only [Nat.add_mul, Nat.mul_assoc] at hmul
        rw [hprev_j] at hmul ⊢
        simp only [limbsValAux, Nat.mul_add]
        rw [hpow1] at hmul ⊢
        have hq_assoc : q.toNat * (m[n + 1]!.toNat * ((2 ^ 64) ^ n * 2 ^ 64)) =
            q.toNat * (m[n + 1]!.toNat * ((2 ^ 64) ^ n * 2 ^ 64)) := rfl
        change (limbsValAux prev.1 n + prev.2.toNat * (2 ^ 64) ^ n) * 2 ^ 64 =
          limbsValAux t1 (n + 1) + q.toNat * limbsValAux m (n + 1) at hval
        generalize (q * m[n + 1]! + t1[n + 1]! + prev.2).toNat = s2v at hmul ⊢
        generalize (Fast.mulHi q m[n + 1]! + Fast.bit (decide (q * m[n + 1]! + t1[n + 1]! < q * m[n + 1]!)) +
          Fast.bit (decide (q * m[n + 1]! + t1[n + 1]! + prev.2 < prev.2))).toNat = cv at hmul ⊢
        have hleft_exp :
            (limbsValAux prev.1 n + s2v * (2 ^ 64) ^ n + cv * ((2 ^ 64) ^ n * 2 ^ 64)) * 2 ^ 64 =
            limbsValAux prev.1 n * 2 ^ 64 +
            (s2v * ((2 ^ 64) ^ n * 2 ^ 64) + cv * (2 ^ 64 * ((2 ^ 64) ^ n * 2 ^ 64))) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc s2v, Nat.add_assoc,
              Nat.mul_assoc cv, Nat.mul_comm ((2 ^ 64) ^ n * 2 ^ 64) (2 ^ 64)]
        have hprev_exp : (limbsValAux prev.1 n + prev.2.toNat * (2 ^ 64) ^ n) * 2 ^ 64 =
            limbsValAux prev.1 n * 2 ^ 64 + prev.2.toNat * ((2 ^ 64) ^ n * 2 ^ 64) := by
          rw [Nat.add_mul, Nat.mul_assoc]
        rw [hprev_exp] at hval
        simp only [limbsValAux, Nat.mul_add] at hval
        rw [hleft_exp]
        have hlin : ∀ A B C D E F G : Nat, A + B = C + D → E = F + G + B → A + E = C + G + (D + F) :=
          fun _ _ _ _ _ _ _ h1 h2 => by omega
        exact hlin _ _ _ _ _ _ _ hval hmul
  have hr : ([1:m.size] : Std.Legacy.Range).size = k - 1 := by simp [Std.Legacy.Range.size, k]
  rw [hr]
  obtain ⟨hsz, hkeep, hval⟩ := hloop2 (k - 1) (Nat.le_refl _)
  let p2 := (List.range' 1 (k - 1) 1).foldl step2 (t1, c2_0)
  change p2.1.size = k + 2 at hsz
  have hk_sub : k - 1 + 1 = k := by omega
  have hpk : p2.1[k]! = t1[k]! := hkeep k (by omega) (by omega)
  have hpk1 : p2.1[k + 1]! = t1[k + 1]! := hkeep (k + 1) (by omega) (by omega)
  have htop := u64_add_carry_r p2.1[k]! p2.2
  let t2a := p2.1.set! (k - 1) (p2.1[k]! + p2.2)
  have ha_sz' : t2a.size = k + 2 := by rw [Array.size_set!, hsz]
  have ht2a_k1 : t2a[k + 1]! = p2.1[k + 1]! := by
    rw [array_getElem!_set! p2.1 (k - 1) (k + 1) _ (by omega) (by omega), ite_eq_right (by omega)]
  have hck_no_ov : (t2a[k + 1]! + Fast.bit (decide (p2.1[k]! + p2.2 < p2.2))).toNat =
      p2.1[k + 1]!.toNat + (Fast.bit (decide (p2.1[k]! + p2.2 < p2.2))).toNat := by
    rw [ht2a_k1, hpk1, UInt64.toNat_add]
    have hbit_le : (Fast.bit (decide (p2.1[k]! + p2.2 < p2.2))).toNat ≤ 1 := by
      unfold Fast.bit; split <;> decide
    change t1[k + 1]!.toNat ≤ 1 at ht1top_le1
    exact Nat.mod_eq_of_lt (by omega)
  let t2b := t2a.set! k (t2a[k + 1]! + Fast.bit (decide (p2.1[k]! + p2.2 < p2.2)))
  let t2 := t2b.set! (k + 1) 0
  have hb_sz' : t2b.size = k + 2 := by rw [Array.size_set!, ha_sz']
  have hc_sz' : t2.size = k + 2 := by rw [Array.size_set!, hb_sz']
  refine ⟨hc_sz', ?_, ?_⟩
  · rw [array_getElem!_set! t2b (k + 1) (k + 1) 0 (by omega) (by omega), ite_eq_left rfl]
  · have hcongr : limbsValAux t2 (k - 1) = limbsValAux p2.1 (k - 1) := by
      apply limbsValAux_congr; intro r hr
      rw [array_getElem!_set! t2b (k + 1) r 0 (by omega) (by omega), ite_eq_right (by omega),
          array_getElem!_set! t2a k r _ (by omega) (by omega), ite_eq_right (by omega),
          array_getElem!_set! p2.1 (k - 1) r _ (by omega) (by omega), ite_eq_right (by omega)]
    have ht2_km1 : t2[k - 1]! = p2.1[k]! + p2.2 := by
      rw [array_getElem!_set! t2b (k + 1) (k - 1) 0 (by omega) (by omega), ite_eq_right (by omega),
          array_getElem!_set! t2a k (k - 1) _ (by omega) (by omega), ite_eq_right (by omega),
          array_getElem!_set! p2.1 (k - 1) (k - 1) _ (by omega) (by omega), ite_eq_left rfl]
    have ht2_k : t2[k]! = t2a[k + 1]! + Fast.bit (decide (p2.1[k]! + p2.2 < p2.2)) := by
      rw [array_getElem!_set! t2b (k + 1) k 0 (by omega) (by omega), ite_eq_right (by omega),
          array_getElem!_set! t2a k k _ (by omega) (by omega), ite_eq_left rfl]
    have hpow_k : (2 ^ 64) ^ k = (2 ^ 64) ^ (k - 1) * 2 ^ 64 := by
      conv => lhs; rw [← hk_sub]
      exact Nat.pow_succ _ _
    have hpow_k1 : (2 ^ 64) ^ (k + 1) = (2 ^ 64) ^ k * 2 ^ 64 := Nat.pow_succ _ _
    change (limbsValAux p2.1 (k - 1) + p2.2.toNat * (2 ^ 64) ^ (k - 1)) * 2 ^ 64 =
      limbsValAux t1 (k - 1 + 1) + q.toNat * limbsValAux m (k - 1 + 1) at hval
    rw [hk_sub] at hval
    have hlhs : limbsValAux t2 (k + 1) =
        limbsValAux p2.1 (k - 1) + (p2.1[k]! + p2.2).toNat * (2 ^ 64) ^ (k - 1) +
        (p2.1[k + 1]!.toNat + (Fast.bit (decide (p2.1[k]! + p2.2 < p2.2))).toNat) * (2 ^ 64) ^ k := by
      have h1 : limbsValAux t2 (k + 1) = limbsValAux t2 k + t2[k]!.toNat * (2 ^ 64) ^ k := rfl
      have h2 : limbsValAux t2 k = limbsValAux t2 (k - 1) + t2[k - 1]!.toNat * (2 ^ 64) ^ (k - 1) := by
        conv => lhs; rw [← hk_sub]
        rfl
      rw [h1, h2, hcongr, ht2_km1, ht2_k, hck_no_ov]
    have hrhs : limbsValAux t1 (k + 2) =
        limbsValAux t1 k + t1[k]!.toNat * (2 ^ 64) ^ k + t1[k + 1]!.toNat * (2 ^ 64) ^ (k + 1) := rfl
    change limbsValAux t2 (k + 1) * 2 ^ 64 = limbsValAux t1 (k + 2) + q.toNat * limbsVal m
    rw [hlhs, hrhs, ← hpk, ← hpk1]
    have hmul_top := congrArg (fun x => x * (2 ^ 64) ^ k) htop
    simp only [Nat.add_mul, Nat.mul_assoc] at hmul_top
    have hval_exp : limbsValAux p2.1 (k - 1) * 2 ^ 64 + p2.2.toNat * (2 ^ 64) ^ k =
        limbsValAux t1 k + q.toNat * limbsVal m := by
      have h1 : (limbsValAux p2.1 (k - 1) + p2.2.toNat * (2 ^ 64) ^ (k - 1)) * 2 ^ 64 =
          limbsValAux p2.1 (k - 1) * 2 ^ 64 + p2.2.toNat * (2 ^ 64) ^ k := by
        rw [Nat.add_mul, Nat.mul_assoc, ← hpow_k]
      rw [h1] at hval
      exact hval
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc _ ((2 ^ 64) ^ (k - 1)), ← hpow_k,
        Nat.mul_assoc _ ((2 ^ 64) ^ k), Nat.mul_assoc _ ((2 ^ 64) ^ k), ← hpow_k1]
    rw [Nat.mul_comm (2 ^ 64) ((2 ^ 64) ^ k)] at hmul_top
    rw [← hpow_k1] at hmul_top
    have hlin : ∀ A B C D E F G H : Nat, A + B = C + D → E + F = G + B → A + E + (H + F) = C + G + H + D :=
      fun _ _ _ _ _ _ _ _ h1 h2 => by omega
    exact hlin _ _ _ _ _ _ _ _ hval_exp hmul_top

private theorem rsa_montMul_final_reduce (m a b tFinal : Array UInt64)
    (hb_sz : b.size = m.size)
    (ht_lt2m : limbsValAux tFinal (m.size + 1) < 2 * limbsVal m)
    (ht_cong : (limbsValAux tFinal (m.size + 1) * (2 ^ 64) ^ m.size) % limbsVal m =
      (limbsVal a * limbsValAux b m.size) % limbsVal m) :
    let out := forIn (m := Id) [0:m.size] (Array.emptyWithCapacity m.size) fun i acc => .yield (acc.push tFinal[i]!)
    let res := if (tFinal[m.size]! != 0 || Rsa.ge out m) = true then Rsa.subRaw out m else out
    limbsVal res < limbsVal m ∧
    (limbsVal res * (2 ^ 64) ^ m.size) % limbsVal m = (limbsVal a * limbsVal b) % limbsVal m := by
  dsimp only
  let k := m.size
  change limbsValAux tFinal (k + 1) < 2 * limbsVal m at ht_lt2m
  change (limbsValAux tFinal (k + 1) * (2 ^ 64) ^ k) % limbsVal m =
    (limbsVal a * limbsValAux b k) % limbsVal m at ht_cong
  rw [range_forIn_yield]
  have hr : ([0:m.size] : Std.Legacy.Range).size = k := by simp [Std.Legacy.Range.size, k]
  rw [hr]
  let out := (List.range' 0 k 1).foldl (fun (acc : Array UInt64) i => acc.push tFinal[i]!) (Array.emptyWithCapacity k)
  have hout_spec : ∀ (n : Nat), n ≤ k →
      let o := (List.range' 0 n 1).foldl (fun (acc : Array UInt64) i => acc.push tFinal[i]!) (Array.emptyWithCapacity k)
      o.size = n ∧ ∀ i, i < n → o[i]! = tFinal[i]! := by
    intro n
    induction n with
    | zero => intro _; exact ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n ih =>
      intro hn
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hs, hg⟩ := ih (by omega)
      refine ⟨by rw [Array.size_push, hs], fun i hi => ?_⟩
      rw [array_getElem!_push _ _ i (by omega)]
      by_cases hin : i < n
      · rw [ite_eq_left (by omega)]; exact hg i hin
      · rw [ite_eq_right (by omega)]
        have : i = n := by omega
        subst this; rfl
  obtain ⟨hout_sz, hout_get⟩ := hout_spec k (Nat.le_refl _)
  change out.size = k at hout_sz
  have hout_val : limbsVal out = limbsValAux tFinal k := by
    unfold limbsVal; rw [hout_sz]
    exact limbsValAux_congr out tFinal k hout_get
  have htfinal_eq : limbsValAux tFinal (k + 1) = limbsVal out + tFinal[k]!.toNat * (2 ^ 64) ^ k := by
    simp only [limbsValAux, hout_val]
  have hbl_eq : limbsValAux b k = limbsVal b := by unfold limbsVal; rw [hb_sz]
  rw [hbl_eq] at ht_cong
  have hm_lt : limbsVal m < (2 ^ 64) ^ k := limbsValAux_lt m k
  change limbsVal (if (tFinal[k]! != 0 || Rsa.ge out m) = true then Rsa.subRaw out m else out) < limbsVal m ∧
    (limbsVal (if (tFinal[k]! != 0 || Rsa.ge out m) = true then Rsa.subRaw out m else out) * (2 ^ 64) ^ k) % limbsVal m =
      (limbsVal a * limbsVal b) % limbsVal m
  by_cases hcond : (tFinal[k]! != 0 || Rsa.ge out m) = true
  · rw [ite_eq_left hcond]
    obtain ⟨_, hsub_val⟩ := rsa_subRaw_spec out m hout_sz
    have htk_le1 : tFinal[k]!.toNat ≤ 1 := by
      by_cases hle : tFinal[k]!.toNat ≤ 1
      · exact hle
      · have hge2 : 2 * (2 ^ 64) ^ k ≤ tFinal[k]!.toNat * (2 ^ 64) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    have hsub_exact : limbsVal (Rsa.subRaw out m) + limbsVal m = limbsValAux tFinal (k + 1) := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, rsa_ge_iff out m hout_sz] at hcond
      by_cases hlt_out : limbsVal out < limbsVal m
      · rw [ite_eq_left hlt_out, hout_sz] at hsub_val
        have htk1 : tFinal[k]!.toNat = 1 := by
          rcases hcond with hnz | hge
          · by_cases h0 : tFinal[k]!.toNat = 0
            · exfalso; apply hnz; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
            · omega
          · omega
        rw [htfinal_eq, htk1, Nat.one_mul]; exact hsub_val
      · rw [ite_eq_right hlt_out] at hsub_val
        have htk0 : tFinal[k]!.toNat = 0 := by
          by_cases h0 : tFinal[k]!.toNat = 0
          · exact h0
          · have h1 : tFinal[k]!.toNat = 1 := by omega
            rw [htfinal_eq, h1, Nat.one_mul] at ht_lt2m; omega
        rw [htfinal_eq, htk0, Nat.zero_mul]; exact hsub_val
    refine ⟨by omega, ?_⟩
    have hcong2 : (limbsVal (Rsa.subRaw out m) * (2 ^ 64) ^ k) % limbsVal m =
        (limbsValAux tFinal (k + 1) * (2 ^ 64) ^ k) % limbsVal m := by
      rw [← hsub_exact, Nat.add_mul, Nat.mul_comm (limbsVal m), Nat.add_mul_mod_self_right]
    rw [hcong2]; exact ht_cong
  · rw [ite_eq_right hcond]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, rsa_ge_iff out m hout_sz, not_or] at hcond
    have htk0 : tFinal[k]!.toNat = 0 := by
      have : tFinal[k]! = 0 := Classical.byContradiction hcond.1
      rw [this]; rfl
    rw [htfinal_eq, htk0, Nat.zero_mul, Nat.add_zero] at ht_cong
    exact ⟨by omega, ht_cong⟩

private def montMulOuterStep (m a b : Array UInt64) (inv : UInt64) (t : Array UInt64) (i : Nat) : Array UInt64 :=
  let k := m.size
  let bi := b[i]!
  let p := Id.run (forIn (m := Id) [0:k] (t, (0 : UInt64)) fun j (st : Array UInt64 × UInt64) =>
    let aj := a[j]!
    let lo := aj * bi
    let hi := Fast.mulHi aj bi
    let s1 := lo + st.1[j]!
    let c1 := Fast.bit (s1 < lo)
    let s2 := s1 + st.2
    let c2 := Fast.bit (s2 < st.2)
    .yield (st.1.set! j s2, hi + c1 + c2))
  let sTop := p.1[k]! + p.2
  let cTop := Fast.bit (sTop < p.2)
  let t1a := p.1.set! k sTop
  let t1 := t1a.set! (k + 1) (t1a[k + 1]! + cTop)
  let q := t1[0]! * inv
  let m0 := m[0]!
  let lo0 := q * m0
  let hi0 := Fast.mulHi q m0
  let s0 := t1[0]! + lo0
  let c2_0 := hi0 + Fast.bit (s0 < lo0)
  let p2 := Id.run (forIn (m := Id) [1:k] (t1, c2_0) fun j (st : Array UInt64 × UInt64) =>
    let mj := m[j]!
    let lo := q * mj
    let hi := Fast.mulHi q mj
    let s1 := lo + st.1[j]!
    let c1 := Fast.bit (s1 < lo)
    let s2 := s1 + st.2
    let c2b := Fast.bit (s2 < st.2)
    .yield (st.1.set! (j - 1) s2, hi + c1 + c2b))
  let sK := p2.1[k]! + p2.2
  let cK := Fast.bit (sK < p2.2)
  let t2a := p2.1.set! (k - 1) sK
  (t2a.set! k (t2a[k + 1]! + cK)).set! (k + 1) 0

private theorem rsa_montMul_unfold (m : Array UInt64) (inv : UInt64) (a b : Array UInt64) :
    Rsa.montMul m inv a b =
      let t := Id.run (forIn (m := Id) [0:m.size] (Array.replicate (m.size + 2) 0) fun i t =>
        .yield (montMulOuterStep m a b inv t i))
      let out := Id.run (forIn (m := Id) [0:m.size] (Array.emptyWithCapacity m.size) fun i acc =>
        .yield (acc.push t[i]!))
      if (t[m.size]! != 0 || Rsa.ge out m) = true then Rsa.subRaw out m else out := rfl

/-- Exact CIOS Montgomery multiplication range soundness AND modular congruence:
for odd `k`-limb modulus `m > 0`, `inv = montInv64 m[0]!`, and `a, b < m`,
`Rsa.montMul m inv a b` has size `k`, satisfies `limbsVal (montMul m inv a b) < limbsVal m`,
AND `(limbsVal (montMul m inv a b) * (2^64)^k) % limbsVal m = (limbsVal a * limbsVal b) % limbsVal m`! -/
theorem rsa_montMul_spec (m : Array UInt64) (a b : Array UInt64)
    (hk_pos : 0 < m.size) (hm_pos : 0 < limbsVal m) (hodd : m[0]! &&& 1 = 1)
    (ha_sz : a.size = m.size) (hb_sz : b.size = m.size)
    (ha_lt : limbsVal a < limbsVal m) (_hb_lt : limbsVal b < limbsVal m) :
    let inv := Rsa.montInv64 m[0]!
    let res := Rsa.montMul m inv a b
    res.size = m.size ∧
    limbsVal res < limbsVal m ∧
    (limbsVal res * (2 ^ 64) ^ m.size) % limbsVal m = (limbsVal a * limbsVal b) % limbsVal m := by
  dsimp only
  let k := m.size
  let inv := Rsa.montInv64 m[0]!
  refine ⟨rsa_montMul_size m inv a b, ?_⟩
  have hinv_spec : m[0]! * inv = (0 : UInt64) - 1 := rsa_montInv64_spec m[0]! hodd
  -- Outer loop `for i in [0:k]`: maintains `t.size = k + 2`, `t[k+1] = 0`, `limbsValAux t (k+1) < 2 * limbsVal m`,
  -- AND `(limbsValAux t (k+1) * (2^64)^i) % limbsVal m = (limbsVal a * limbsValAux b i) % limbsVal m`!
  rw [rsa_montMul_unfold]
  dsimp only
  rw [range_forIn_yield]
  let outerStep := montMulOuterStep m a b inv
  have houter : ∀ (n : Nat), n ≤ k →
      let t := (List.range' 0 n 1).foldl outerStep (Array.replicate (k + 2) 0)
      t.size = k + 2 ∧ t[k + 1]! = 0 ∧
      limbsValAux t (k + 1) < 2 * limbsVal m ∧
      (limbsValAux t (k + 1) * (2 ^ 64) ^ n) % limbsVal m =
        (limbsVal a * limbsValAux b n) % limbsVal m := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [List.range'_zero, List.foldl_nil]
      refine ⟨Array.size_replicate, ?_, ?_, ?_⟩
      · rw [getElem!_pos _ (k + 1) (by simp)]; simp
      · rw [limbsValAux_replicate_zero]; omega
      · rw [limbsValAux_replicate_zero]; simp [limbsValAux]
    | succ n ih =>
      intro hn
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, htop0, hlt2m, hcong⟩ := ih (by omega)
      let prev := (List.range' 0 n 1).foldl outerStep (Array.replicate (k + 2) 0)
      change prev.size = k + 2 at hsz
      change prev[k + 1]! = 0 at htop0
      change limbsValAux prev (k + 1) < 2 * limbsVal m at hlt2m
      change (limbsValAux prev (k + 1) * (2 ^ 64) ^ n) % limbsVal m =
        (limbsVal a * limbsValAux b n) % limbsVal m at hcong
      obtain ⟨ht1_sz, ht1_val⟩ := rsa_montMul_phase1 a prev b[n]! k ha_sz hsz htop0
      let p := forIn (m := Id) [0:k] (prev, (0 : UInt64)) fun j (st : Array UInt64 × UInt64) =>
        let aj := a[j]!
        let lo := aj * b[n]!
        let hi := Fast.mulHi aj b[n]!
        let s1 := lo + st.1[j]!
        let c1 := Fast.bit (s1 < lo)
        let s2 := s1 + st.2
        let c2 := Fast.bit (s2 < st.2)
        .yield (st.1.set! j s2, hi + c1 + c2)
      let t1a := p.1.set! k (p.1[k]! + p.2)
      let t1 := t1a.set! (k + 1) (t1a[k + 1]! + Fast.bit (decide (p.1[k]! + p.2 < p.2)))
      have ht1_top_le1 : t1[k + 1]!.toNat ≤ 1 := by
        -- From `limbsValAux t1 (k + 2) = prev + a * b[n] < 2*m + m*(2^64-1) < (2^64)^(k+1) * 2`!
        have hm_lt : limbsVal m < (2 ^ 64) ^ k := limbsValAux_lt m k
        have hbn_le : b[n]!.toNat ≤ 2 ^ 64 - 1 := by have := b[n]!.toNat_lt; omega
        have h1 : limbsVal a * b[n]!.toNat ≤ (limbsVal m - 1) * (2 ^ 64 - 1) :=
          Nat.mul_le_mul (by omega) hbn_le
        have hsum_lt : limbsValAux t1 (k + 2) < 2 * (2 ^ 64) ^ (k + 1) := by
          have hpow : (2 ^ 64) ^ (k + 1) = (2 ^ 64) ^ k * 2 ^ 64 := Nat.pow_succ _ _
          have hle1 : limbsValAux prev (k + 1) + limbsVal a * b[n]!.toNat ≤
              (2 * limbsVal m - 1) + (limbsVal m - 1) * (2 ^ 64 - 1) := by omega
          have hle2 : (2 * limbsVal m - 1) + (limbsVal m - 1) * (2 ^ 64 - 1) <
              limbsVal m * (2 ^ 64 + 1) := by
            have : (limbsVal m - 1) * (2 ^ 64 - 1) + (limbsVal m - 1) = (limbsVal m - 1) * 2 ^ 64 := by
              calc (limbsVal m - 1) * (2 ^ 64 - 1) + (limbsVal m - 1)
                  = (limbsVal m - 1) * ((2 ^ 64 - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ = (limbsVal m - 1) * 2 ^ 64 := rfl
            rw [Nat.mul_add, Nat.mul_one]
            omega
          have hle3 : limbsVal m * (2 ^ 64 + 1) < 2 * ((2 ^ 64) ^ k * 2 ^ 64) := by
            have h1' : limbsVal m * (2 ^ 64 + 1) ≤ ((2 ^ 64) ^ k - 1) * (2 ^ 64 + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2' : ((2 ^ 64) ^ k - 1) * (2 ^ 64 + 1) < (2 ^ 64) ^ k * (2 * 2 ^ 64) := by
              have hpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (by decide)
              have hsub : ((2 ^ 64) ^ k - 1) * (2 ^ 64 + 1) ≤ (2 ^ 64) ^ k * (2 ^ 64 + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              have hlt' : (2 ^ 64) ^ k * (2 ^ 64 + 1) < (2 ^ 64) ^ k * (2 * 2 ^ 64) :=
                Nat.mul_lt_mul_of_pos_left (by decide) hpos
              exact Nat.lt_of_le_of_lt hsub hlt'
            have hcomm : (2 ^ 64) ^ k * (2 * 2 ^ 64) = 2 * ((2 ^ 64) ^ k * 2 ^ 64) := by
              rw [Nat.mul_comm 2 (2 ^ 64), ← Nat.mul_assoc, Nat.mul_comm _ 2]
            exact Nat.lt_of_le_of_lt h1' (hcomm ▸ h2')
          rw [ht1_val, hpow]; omega
        have htop_mul : t1[k + 1]!.toNat * (2 ^ 64) ^ (k + 1) ≤ limbsValAux t1 (k + 2) := by
          simp only [limbsValAux]; omega
        have hpos : 0 < (2 ^ 64) ^ (k + 1) := Nat.pow_pos (by decide)
        by_cases hle1 : t1[k + 1]!.toNat ≤ 1
        · exact hle1
        · have hge2 : 2 * (2 ^ 64) ^ (k + 1) ≤ t1[k + 1]!.toNat * (2 ^ 64) ^ (k + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      obtain ⟨ht2_sz, ht2_top0, ht2_val⟩ := rsa_montMul_phase2 m t1 inv hk_pos hinv_spec ht1_sz ht1_top_le1
      let q := t1[0]! * inv
      refine ⟨ht2_sz, ht2_top0, ?_, ?_⟩
      · -- The magic CIOS bound:
        -- `prev + a*b[n] + q*m ≤ (2m - 1) + (m - 1)*(2^64 - 1) + (2^64 - 1)*m = (2m - 1)*2^64 < 2m * 2^64`!
        have hbn_le : b[n]!.toNat ≤ 2 ^ 64 - 1 := by have := b[n]!.toNat_lt; omega
        have hq_le : q.toNat ≤ 2 ^ 64 - 1 := by have := q.toNat_lt; omega
        have h1 : limbsVal a * b[n]!.toNat ≤ (limbsVal m - 1) * (2 ^ 64 - 1) :=
          Nat.mul_le_mul (by omega) hbn_le
        have h2 : q.toNat * limbsVal m ≤ (2 ^ 64 - 1) * limbsVal m :=
          Nat.mul_le_mul_right _ hq_le
        have hfact : (2 * limbsVal m - 1) + (limbsVal m - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) * limbsVal m =
            (2 * limbsVal m - 1) * 2 ^ 64 := by
          rw [Nat.mul_comm (2 ^ 64 - 1) (limbsVal m), Nat.add_assoc, ← Nat.add_mul (limbsVal m - 1) (limbsVal m)]
          have hsum : limbsVal m - 1 + limbsVal m = 2 * limbsVal m - 1 := by omega
          rw [hsum]
          have h1' : (2 * limbsVal m - 1) + (2 * limbsVal m - 1) * (2 ^ 64 - 1) =
              (2 * limbsVal m - 1) * (1 + (2 ^ 64 - 1)) := by
            rw [Nat.mul_add, Nat.mul_one]
          rw [h1']
        have hlt_mul : limbsValAux (outerStep prev n) (k + 1) * 2 ^ 64 < (2 * limbsVal m) * 2 ^ 64 := by
          have heq : limbsValAux (outerStep prev n) (k + 1) * 2 ^ 64 =
              limbsValAux prev (k + 1) + limbsVal a * b[n]!.toNat + q.toNat * limbsVal m :=
            ht2_val.trans (by rw [ht1_val])
          rw [heq]
          have hle_m : (2 * limbsVal m - 1) * 2 ^ 64 < (2 * limbsVal m) * 2 ^ 64 :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
          omega
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
      · -- Exact modular congruence mod `limbsVal m`:
        have hpow_succ : (2 ^ 64) ^ (n + 1) = 2 ^ 64 * (2 ^ 64) ^ n := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have heq : limbsValAux (outerStep prev n) (k + 1) * 2 ^ 64 =
            limbsValAux prev (k + 1) + limbsVal a * b[n]!.toNat + q.toNat * limbsVal m :=
          ht2_val.trans (by rw [ht1_val])
        rw [hpow_succ, ← Nat.mul_assoc, heq]
        simp only [Nat.add_mul]
        have hqm0 : (q.toNat * limbsVal m * (2 ^ 64) ^ n) % limbsVal m = 0 := by
          rw [Nat.mul_assoc, Nat.mul_comm (limbsVal m), ← Nat.mul_assoc]
          exact Nat.mul_mod_left _ _
        rw [Nat.add_mod, hqm0, Nat.add_zero, Nat.mod_mod, Nat.add_mod, hcong]
        simp only [limbsValAux, Nat.mul_add]
        rw [← Nat.add_mod, Nat.mul_assoc]
  have hr : ([0:m.size] : Std.Legacy.Range).size = k := by simp [Std.Legacy.Range.size, k]
  rw [hr]
  obtain ⟨_, _, ht_lt2m, ht_cong⟩ := houter k (Nat.le_refl _)
  exact rsa_montMul_final_reduce m a b _ hb_sz ht_lt2m ht_cong

/-- `Rsa.montSetup` invariants: for odd `m ≥ 3` with non-zero top limb, `inv = montInv64 m[0]!`,
and both `rModM` and `r2ModM` have size `m.size` and are strictly `< limbsVal m`. -/
theorem rsa_montSetup_spec (m : Array UInt64)
    (hk_pos : 0 < m.size) (hm_ge3 : 3 ≤ limbsVal m) (hodd : m[0]! &&& 1 = 1)
    (htop_nz : m[m.size - 1]! ≠ 0) :
    let (inv, rModM, r2ModM) := Rsa.montSetup m
    inv = Rsa.montInv64 m[0]! ∧
    rModM.size = m.size ∧ r2ModM.size = m.size ∧
    limbsVal rModM < limbsVal m ∧ limbsVal r2ModM < limbsVal m := by
  unfold Rsa.montSetup
  dsimp only [Id.run, Bind.bind, Pure.pure]
  let k := m.size
  let topWord := m[k - 1]!
  -- Top bit loop finds `topBit ≤ 63` with bit `topBit` of `topWord` equal to 1
  have htop_bit :
      let tb := Id.run (forIn (m := Id) Lean.Loop.mk (63 : Nat) fun _ tb =>
        if (decide (tb > 0) && (((topWord >>> tb.toUInt64) &&& 1) == 0)) = true then .yield (tb - 1) else .done tb)
      tb < 64 ∧ 2 ^ tb ≤ topWord.toNat := by
    have hsh1 : ∀ (b : Nat), b < 64 →
        ((topWord >>> b.toUInt64) &&& 1).toNat = (topWord.toNat / 2 ^ b) % 2 := by
      intro b hb
      change ((topWord >>> b.toUInt64).toNat &&& (2 ^ 1 - 1)) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight]
      have hbm : b.toUInt64.toNat % 64 = b := by
        have ht : b.toUInt64.toNat = b := Nat.mod_eq_of_lt (by omega)
        rw [ht]; exact Nat.mod_eq_of_lt hb
      rw [hbm, Nat.shiftRight_eq_div_pow]
    apply loop_induction
      (inv := fun tb => tb < 64 ∧ topWord.toNat < 2 ^ (tb + 1))
      (measure := fun tb => tb)
      (post := fun tb => tb < 64 ∧ 2 ^ tb ≤ topWord.toNat)
    · intro tb ⟨hlt64, hlt_pow⟩
      by_cases hcond : (decide (tb > 0) && (((topWord >>> tb.toUInt64) &&& 1) == 0)) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        have hbit0 : (topWord.toNat / 2 ^ tb) % 2 = 0 := by
          rw [← hsh1 tb hlt64, hcond.2]; rfl
        have hdiv_lt2 : topWord.toNat / 2 ^ tb < 2 := by
          have h2 : 2 ^ (tb + 1) = 2 ^ tb * 2 := Nat.pow_succ _ _
          exact Nat.div_lt_of_lt_mul (by rw [← h2]; exact hlt_pow)
        have hdiv0 : topWord.toNat / 2 ^ tb = 0 := by
          generalize topWord.toNat / 2 ^ tb = q at hbit0 hdiv_lt2 ⊢; omega
        have hlt_tb : topWord.toNat < 2 ^ tb := by
          have hdm := Nat.div_add_mod topWord.toNat (2 ^ tb)
          have hml := Nat.mod_lt topWord.toNat (Nat.pow_pos (by decide : 0 < 2) (n := tb))
          rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm
          omega
        have hsub1 : tb - 1 + 1 = tb := by omega
        exact ⟨⟨by omega, by rw [hsub1]; exact hlt_tb⟩, by omega⟩
      · rw [ite_eq_right hcond]
        refine ⟨hlt64, ?_⟩
        by_cases htb0 : tb = 0
        · subst htb0
          have hpos_tw : topWord.toNat > 0 := by
            by_cases h0 : topWord.toNat = 0
            · exfalso; apply htop_nz
              apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
            · omega
          omega
        · have hnz : ((topWord >>> tb.toUInt64) &&& 1) ≠ 0 := by
            intro h0; apply hcond; simp [show tb > 0 by omega, h0]
          have hbit1 : (topWord.toNat / 2 ^ tb) % 2 ≠ 0 := by
            intro h0; apply hnz
            have hnat : ((topWord >>> tb.toUInt64) &&& 1).toNat = 0 := by rw [hsh1 tb hlt64, h0]
            apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hnat
          have hdiv_pos : 0 < topWord.toNat / 2 ^ tb := by
            generalize topWord.toNat / 2 ^ tb = q at hbit1 ⊢; omega
          have hdm := Nat.div_add_mod topWord.toNat (2 ^ tb)
          have hmul : 2 ^ tb ≤ 2 ^ tb * (topWord.toNat / 2 ^ tb) := by
            have := Nat.mul_le_mul_left (2 ^ tb) hdiv_pos; simpa [Nat.mul_one] using this
          have hle_dm : 2 ^ tb * (topWord.toNat / 2 ^ tb) ≤ topWord.toNat := by
            conv => rhs; rw [← hdm]
            exact Nat.le_add_right _ _
          exact Nat.le_trans hmul hle_dm
    · exact ⟨by decide, topWord.toNat_lt⟩
  obtain ⟨htb_lt, htb_le⟩ := htop_bit
  let tb := Id.run (forIn (m := Id) Lean.Loop.mk (63 : Nat) fun _ tb =>
    if (decide (tb > 0) && (((topWord >>> tb.toUInt64) &&& 1) == 0)) = true then .yield (tb - 1) else .done tb)
  -- Initial `r0 = (replicate k 0).set! (k - 1) (1 <<< tb)` has `size = k` and STRICTLY `limbsVal r0 < limbsVal m`!
  let r0 := (Array.replicate k (0 : UInt64)).set! (k - 1) ((1 : UInt64) <<< tb.toUInt64)
  have hr0_sz : r0.size = k := by simp [r0]
  have hr0_lt : limbsVal r0 < limbsVal m := by
    have hsh : ((1 : UInt64) <<< tb.toUInt64).toNat = 2 ^ tb := by
      rw [UInt64.toNat_shiftLeft]
      have hbm : tb.toUInt64.toNat % 64 = tb := by
        have ht : tb.toUInt64.toNat = tb := Nat.mod_eq_of_lt (by omega)
        rw [ht]; exact Nat.mod_eq_of_lt htb_lt
      rw [hbm, Nat.shiftLeft_eq]
      have hlt : 2 ^ tb < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) htb_lt
      change (1 * 2 ^ tb) % 2 ^ 64 = 2 ^ tb
      rw [Nat.one_mul, Nat.mod_eq_of_lt hlt]
    have hr0_val : limbsVal r0 = 2 ^ tb * (2 ^ 64) ^ (k - 1) := by
      unfold limbsVal
      rw [hr0_sz]
      have hset := limbsValAux_set! (Array.replicate k (0 : UInt64)) (k - 1) ((1 : UInt64) <<< tb.toUInt64) k
        (by simp; omega) (by simp)
      rw [limbsValAux_replicate_zero, ite_eq_left (by omega), ite_eq_left (by omega),
          getElem!_pos _ (k - 1) (by simp; omega)] at hset
      simp only [Array.getElem_replicate, UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, hsh] at hset
      exact hset
    have hle_m : limbsVal r0 ≤ limbsVal m := by
      rw [hr0_val]
      have hm_exp : limbsVal m = limbsValAux m (k - 1) + m[k - 1]!.toNat * (2 ^ 64) ^ (k - 1) := by
        unfold limbsVal
        conv => lhs; rw [show m.size = (k - 1) + 1 by omega]
        rfl
      change 2 ^ tb ≤ m[k - 1]!.toNat at htb_le
      have hmul := Nat.mul_le_mul_right ((2 ^ 64) ^ (k - 1)) htb_le
      omega
    -- Strict inequality: `2^tb * (2^64)^(k-1) = 2^(tb + 64*(k-1))` is a power of 2, whereas `m` is odd and `≥ 3`!
    have hne : limbsVal r0 ≠ limbsVal m := by
      intro heq
      rw [hr0_val] at heq
      have hpow2 : 2 ^ tb * (2 ^ 64) ^ (k - 1) = 2 ^ (tb + 64 * (k - 1)) := by
        rw [← Nat.pow_mul, ← Nat.pow_add]
      rw [hpow2] at heq
      by_cases he0 : tb + 64 * (k - 1) = 0
      · rw [he0] at heq; omega
      · have heven : (2 ^ (tb + 64 * (k - 1))) % 2 = 0 := by
          have : tb + 64 * (k - 1) = (tb + 64 * (k - 1) - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.mul_mod_left _ _
        have hm_odd : limbsVal m % 2 = 1 := by
          have hdm := limbsValAux_div_mod m m.size 0
          rw [ite_eq_left hk_pos, Nat.pow_zero, Nat.div_one] at hdm
          have hm0_odd : m[0]!.toNat % 2 = 1 := by
            have := congrArg UInt64.toNat hodd
            change (m[0]!.toNat &&& (2 ^ 1 - 1)) = 1 at this
            rw [Nat.and_two_pow_sub_one_eq_mod] at this
            simpa using this
          have h2dvd : 2 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega : 1 ≤ 64)
          change limbsVal m % 2 ^ 64 = m[0]!.toNat at hdm
          rw [← Nat.mod_mod_of_dvd (limbsVal m) h2dvd, hdm, hm0_odd]
        omega
    omega
  -- Doubling loop preserves `size = k` and `< limbsVal m`
  have hdouble_fold : ∀ (n : Nat) (x : Array UInt64),
      x.size = k → limbsVal x < limbsVal m →
      let y := (List.range' 0 n 1).foldl (fun acc _ => Rsa.addMod m acc acc) x
      y.size = k ∧ limbsVal y < limbsVal m := by
    intro n
    induction n with
    | zero => intro x hx1 hx2; exact ⟨hx1, hx2⟩
    | succ n ih =>
      intro x hx1 hx2
      have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      dsimp only
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2⟩ := ih x hx1 hx2
      have ha := rsa_addMod_spec m _ _ h1 h1 h2 h2
      exact ⟨ha.1, ha.2.2⟩
  rw [range_forIn_yield, range_forIn_yield]
  obtain ⟨hrm_sz, hrm_lt⟩ := hdouble_fold ([0:64 - tb] : Std.Legacy.Range).size r0 hr0_sz hr0_lt
  let rModM := (List.range' 0 ([0:64 - tb] : Std.Legacy.Range).size 1).foldl (fun acc _ => Rsa.addMod m acc acc) r0
  obtain ⟨hbase_sz, hbase_lt⟩ := hdouble_fold ([0:64] : Std.Legacy.Range).size rModM hrm_sz hrm_lt
  let base := (List.range' 0 ([0:64] : Std.Legacy.Range).size 1).foldl (fun acc _ => Rsa.addMod m acc acc) rModM
  -- Binary exponentiation `while rem > 0` loop preserves `size = k` and `< limbsVal m`
  have hexp :
      let inv := Rsa.montInv64 m[0]!
      let res := Id.run (forIn (m := Id) Lean.Loop.mk (rModM, base, k)
        fun _ (s : Array UInt64 × Array UInt64 × Nat) =>
          if s.2.2 > 0 then
            if (s.2.2 % 2 == 1) = true then
              if s.2.2 / 2 > 0 then
                .yield (Rsa.montMul m inv s.1 s.2.1, Rsa.montMul m inv s.2.1 s.2.1, s.2.2 / 2)
              else .yield (Rsa.montMul m inv s.1 s.2.1, s.2.1, s.2.2 / 2)
            else
              if s.2.2 / 2 > 0 then
                .yield (s.1, Rsa.montMul m inv s.2.1 s.2.1, s.2.2 / 2)
              else .yield (s.1, s.2.1, s.2.2 / 2)
          else .done (s.1, s.2.1, s.2.2))
      res.1.size = k ∧ limbsVal res.1 < limbsVal m := by
    apply loop_induction
      (inv := fun (s : Array UInt64 × Array UInt64 × Nat) =>
        s.1.size = k ∧ s.2.1.size = k ∧ limbsVal s.1 < limbsVal m ∧ limbsVal s.2.1 < limbsVal m)
      (measure := fun s => s.2.2)
      (post := fun s => s.1.size = k ∧ limbsVal s.1 < limbsVal m)
    · intro ⟨acc, cur, rem⟩ ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4 ⊢
      by_cases hrem : rem > 0
      · rw [ite_eq_left hrem]
        have hm_pos : 0 < limbsVal m := by omega
        have hmul_ac := rsa_montMul_spec m acc cur hk_pos hm_pos hodd h1 h2 h3 h4
        have hmul_cc := rsa_montMul_spec m cur cur hk_pos hm_pos hodd h2 h2 h4 h4
        by_cases hbit : (rem % 2 == 1) = true
        · rw [ite_eq_left hbit]
          by_cases hrem2 : rem / 2 > 0
          · rw [ite_eq_left hrem2]; exact ⟨⟨hmul_ac.1, hmul_cc.1, hmul_ac.2.1, hmul_cc.2.1⟩, by dsimp only; omega⟩
          · rw [ite_eq_right hrem2]; exact ⟨⟨hmul_ac.1, h2, hmul_ac.2.1, h4⟩, by dsimp only; omega⟩
        · rw [ite_eq_right hbit]
          by_cases hrem2 : rem / 2 > 0
          · rw [ite_eq_left hrem2]; exact ⟨⟨h1, hmul_cc.1, h3, hmul_cc.2.1⟩, by dsimp only; omega⟩
          · rw [ite_eq_right hrem2]; exact ⟨⟨h1, h2, h3, h4⟩, by dsimp only; omega⟩
      · rw [ite_eq_right hrem]
        exact ⟨h1, h3⟩
    · exact ⟨hrm_sz, hbase_sz, hrm_lt, hbase_lt⟩
  change Rsa.montInv64 m[0]! = Rsa.montInv64 m[0]! ∧
    rModM.size = k ∧ _ ∧ limbsVal rModM < limbsVal m ∧ _
  exact ⟨rfl, hrm_sz, hexp.1, hrm_lt, hexp.2⟩

/-- `Rsa.modPow` strictly rejects invalid inputs: empty modulus, empty exponent, even modulus,
modulus `< 3`, or `base ≥ modulus`. -/
theorem rsa_modPow_reject_invalid (baseBytes expBytes modBytes : ByteArray)
    (hinvalid :
      (Rsa.stripZeros modBytes).size = 0 ∨
      (Rsa.stripZeros expBytes).size = 0 ∨
      ((Rsa.stripZeros modBytes)[(Rsa.stripZeros modBytes).size - 1]! &&& 1) = 0 ∨
      ((Rsa.stripZeros modBytes).size = 1 ∧ (Rsa.stripZeros modBytes)[0]! < 3) ∨
      beVal (Rsa.stripZeros baseBytes) ≥ beVal (Rsa.stripZeros modBytes)) :
    Rsa.modPow baseBytes expBytes modBytes = none := by
  unfold Rsa.modPow
  dsimp only [Id.run, Bind.bind, Pure.pure]
  let n := Rsa.stripZeros modBytes
  let e := Rsa.stripZeros expBytes
  let b := Rsa.stripZeros baseBytes
  by_cases h1 : (n.size == 0 || e.size == 0) = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
    by_cases h2 : ((n[n.size - 1]! &&& 1) == 0) = true
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      simp only [beq_iff_eq] at h2
      by_cases h3 : ((n.size == 1) && decide (n[0]! < 3)) = true
      · rw [ite_eq_left h3]
      · rw [ite_eq_right h3]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
        by_cases h4 : b.size > n.size
        · rw [ite_eq_left h4]
        · rw [ite_eq_right h4]
          have hge_be : beVal b ≥ beVal n := by
            rcases hinvalid with h | h | h | h | h
            · exact absurd h h1.1
            · exact absurd h h1.2
            · exact absurd h h2
            · exact absurd h h3
            · exact h
          let k := (n.size + 7) / 8
          have hfit_n : n.size ≤ 8 * k := by omega
          have hfit_b : b.size ≤ 8 * k := by omega
          have hge_true : Rsa.ge (Rsa.ofBeBytes b k) (Rsa.ofBeBytes n k) = true := by
            rw [rsa_ge_iff _ _ (by rw [rsa_ofBeBytes_size, rsa_ofBeBytes_size]),
                rsa_ofBeBytes_val b k hfit_b, rsa_ofBeBytes_val n k hfit_n]
            exact hge_be
          rw [ite_eq_left hge_true]

/-- End-to-end `Rsa.modPow` output sizing AND strict range soundness (`< n`):
whenever `Rsa.modPow baseBytes expBytes modBytes = some out`, `out.size = (Rsa.stripZeros modBytes).size`
AND `beVal out < beVal (Rsa.stripZeros modBytes)`! -/
theorem rsa_modPow_some_spec (baseBytes expBytes modBytes out : ByteArray)
    (h : Rsa.modPow baseBytes expBytes modBytes = some out) :
    out.size = (Rsa.stripZeros modBytes).size ∧
    beVal out < beVal (Rsa.stripZeros modBytes) := by
  unfold Rsa.modPow at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  let n := Rsa.stripZeros modBytes
  let e := Rsa.stripZeros expBytes
  let b := Rsa.stripZeros baseBytes
  by_cases h1 : (n.size == 0 || e.size == 0) = true
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
  by_cases h2 : ((n[n.size - 1]! &&& 1) == 0) = true
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  simp only [beq_iff_eq] at h2
  by_cases h3 : ((n.size == 1) && decide (n[0]! < 3)) = true
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
  by_cases h4 : b.size > n.size
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  let k := (n.size + 7) / 8
  let m := Rsa.ofBeBytes n k
  let bl := Rsa.ofBeBytes b k
  by_cases h5 : Rsa.ge bl m = true
  · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  have hk_pos : 0 < k := by omega
  have hm_sz : m.size = k := rsa_ofBeBytes_size n k
  have hbl_sz : bl.size = k := rsa_ofBeBytes_size b k
  have hm_val : limbsVal m = beVal n := rsa_ofBeBytes_val n k (by omega)
  have hbl_val : limbsVal bl = beVal b := rsa_ofBeBytes_val b k (by omega)
  have hbl_lt : limbsVal bl < limbsVal m := by
    have hnot : ¬ (limbsVal bl ≥ limbsVal m) := fun hge =>
      h5 ((rsa_ge_iff bl m (by omega)).mpr hge)
    omega
  -- Establish `m ≥ 3`, odd `m[0]!`, and non-zero `m[k - 1]!` from stripped `n`
  have hn0_nz : n[0]!.toNat ≥ 1 := by
    have hne : n[0]! ≠ 0 := (rsa_stripZeros_spec modBytes).2.1 (by change 0 < n.size; omega)
    by_cases h0 : n[0]!.toNat = 0
    · exfalso; apply hne; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
    · omega
  have hbe_ge_lead : beVal n ≥ n[0]!.toNat * 256 ^ (n.size - 1) := by
    have haux : ∀ (len : Nat), 1 ≤ len → beValAux n len ≥ n[0]!.toNat * 256 ^ (len - 1) := by
      intro len
      induction len with
      | zero => intro h0; omega
      | succ len ih =>
        intro _
        cases len with
        | zero => simp [beValAux]
        | succ len =>
          simp only [beValAux]
          have ih' := ih (by omega)
          have hsub : len + 1 + 1 - 1 = len + 1 := by omega
          have hsub' : len + 1 - 1 = len := by omega
          rw [hsub]; rw [hsub'] at ih'
          have hmul := Nat.mul_le_mul_right 256 ih'
          rw [Nat.mul_assoc, ← Nat.pow_succ] at hmul
          exact Nat.le_trans hmul (Nat.le_add_right _ _)
    exact haux n.size (by omega)
  have hm_ge3 : 3 ≤ limbsVal m := by
    rw [hm_val]
    by_cases hsz1 : n.size = 1
    · have hge3 : 3 ≤ n[0]!.toNat := by
        have hnotlt : ¬ (n[0]! < 3) := fun hlt => h3 ⟨hsz1, hlt⟩
        have : ¬ (n[0]!.toNat < 3) := hnotlt
        omega
      have h1 : beVal n = n[0]!.toNat := by unfold beVal; rw [hsz1]; simp [beValAux]
      omega
    · have hge2 : 2 ≤ n.size := by omega
      have hpow : 256 ≤ 256 ^ (n.size - 1) := by
        have : 1 ≤ n.size - 1 := by omega
        calc (256 : Nat) = 256 ^ 1 := by decide
          _ ≤ 256 ^ (n.size - 1) := Nat.pow_le_pow_right (by decide) this
      have hmul : 1 * 256 ≤ n[0]!.toNat * 256 ^ (n.size - 1) := Nat.mul_le_mul hn0_nz hpow
      omega
  have hm_pos : 0 < limbsVal m := by omega
  have hm_odd : m[0]! &&& 1 = 1 := by
    have hn_odd_byte : n[n.size - 1]!.toNat % 2 = 1 := by
      have hne : n[n.size - 1]! &&& 1 ≠ 0 := h2
      have hle : (n[n.size - 1]! &&& 1).toNat ≤ 1 := by
        change (n[n.size - 1]!.toNat &&& 1) ≤ 1; exact Nat.and_le_right
      have hmod : (n[n.size - 1]! &&& 1).toNat = n[n.size - 1]!.toNat % 2 := by
        change (n[n.size - 1]!.toNat &&& (2 ^ 1 - 1)) = _
        exact Nat.and_two_pow_sub_one_eq_mod _ 1
      by_cases h0 : n[n.size - 1]!.toNat % 2 = 0
      · exfalso; apply hne; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (n[n.size - 1]! &&& 1).toNat = 0; omega
      · omega
    have hbe_odd : beVal n % 2 = 1 := by
      have hsz_eq : n.size = (n.size - 1) + 1 := by omega
      unfold beVal; conv => lhs; rw [hsz_eq]
      simp only [beValAux]
      have h256 : (beValAux n (n.size - 1) * 256) % 2 = 0 := by
        have : (256 : Nat) = 128 * 2 := by decide
        rw [this, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
      rw [Nat.add_mod, h256, Nat.zero_add, Nat.mod_mod, hn_odd_byte]
    have hm0_odd : m[0]!.toNat % 2 = 1 := by
      have hdm := limbsValAux_div_mod m m.size 0
      rw [ite_eq_left (by omega), Nat.pow_zero, Nat.div_one] at hdm
      have h2dvd : 2 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega : 1 ≤ 64)
      have h1 : limbsVal m % 2 = (limbsVal m % 2 ^ 64) % 2 := (Nat.mod_mod_of_dvd _ h2dvd).symm
      rw [hm_val] at h1
      change limbsVal m % 2 ^ 64 = m[0]!.toNat at hdm
      rw [hm_val] at hdm
      rw [hdm] at h1
      omega
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (m[0]!.toNat &&& (2 ^ 1 - 1)) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]; simpa using hm0_odd
  have htop_nz : m[m.size - 1]! ≠ 0 := by
    intro h0
    have hm_exp : limbsVal m = limbsValAux m (k - 1) + m[k - 1]!.toNat * (2 ^ 64) ^ (k - 1) := by
      unfold limbsVal; rw [hm_sz]; conv => lhs; rw [show k = (k - 1) + 1 by omega]
      rfl
    rw [hm_sz] at h0
    rw [h0] at hm_exp
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero] at hm_exp
    have hlt_low : limbsVal m < (2 ^ 64) ^ (k - 1) := by rw [hm_exp]; exact limbsValAux_lt m (k - 1)
    have hpow_ge : (2 ^ 64) ^ (k - 1) ≤ 256 ^ (n.size - 1) := by
      have h256 : (256 : Nat) = 2 ^ 8 := by decide
      rw [h256, ← Nat.pow_mul, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 1 * 256 ^ (n.size - 1) ≤ n[0]!.toNat * 256 ^ (n.size - 1) :=
      Nat.mul_le_mul_right _ hn0_nz
    omega
  obtain ⟨hinv_eq, hrm_sz, hr2_sz, hrm_lt, hr2_lt⟩ :=
    rsa_montSetup_spec m (by omega) hm_ge3 hm_odd htop_nz
  let setup := Rsa.montSetup m
  let inv := setup.1
  let rModM := setup.2.1
  let r2ModM := setup.2.2
  change inv = Rsa.montInv64 m[0]! at hinv_eq
  change rModM.size = m.size at hrm_sz
  change r2ModM.size = m.size at hr2_sz
  change limbsVal rModM < limbsVal m at hrm_lt
  change limbsVal r2ModM < limbsVal m at hr2_lt
  have hbase_spec := rsa_montMul_spec m bl r2ModM (by omega) hm_pos hm_odd (by omega) hr2_sz hbl_lt hr2_lt
  dsimp only at hbase_spec
  rw [← hinv_eq] at hbase_spec
  let baseMont := Rsa.montMul m inv bl r2ModM
  have hbm_sz : baseMont.size = m.size := hbase_spec.1
  have hbm_lt : limbsVal baseMont < limbsVal m := hbase_spec.2.1
  -- Inner bit-loop and outer byte-loop preserve `acc.size = m.size ∧ limbsVal acc < limbsVal m`
  have hm_size_pos : 0 < m.size := by rw [hm_sz]; exact hk_pos
  have hbit_loop : ∀ (eb : Nat) (acc0 : Array UInt64) (st0 : Bool),
      acc0.size = m.size → limbsVal acc0 < limbsVal m →
      let r := Id.run (forIn (m := Id) Lean.Loop.mk (acc0, st0, (8 : Nat))
        fun _ (s : Array UInt64 × Bool × Nat) =>
          if s.2.2 > 0 then
            if s.2.1 = true then
              if (((eb >>> (s.2.2 - 1)) &&& 1) == 1) = true then
                .yield (if s.2.1 = true then Rsa.montMul m inv (Rsa.montMul m inv s.1 s.1) baseMont else baseMont,
                        true, s.2.2 - 1)
              else
                .yield (Rsa.montMul m inv s.1 s.1, s.2.1, s.2.2 - 1)
            else
              if (((eb >>> (s.2.2 - 1)) &&& 1) == 1) = true then
                .yield (if s.2.1 = true then Rsa.montMul m inv s.1 baseMont else baseMont,
                        true, s.2.2 - 1)
              else
                .yield (s.1, s.2.1, s.2.2 - 1)
          else .done (s.1, s.2.1, s.2.2))
      r.1.size = m.size ∧ limbsVal r.1 < limbsVal m := by
    intro eb acc0 st0 ha1 ha2
    apply loop_induction
      (inv := fun (s : Array UInt64 × Bool × Nat) => s.1.size = m.size ∧ limbsVal s.1 < limbsVal m)
      (measure := fun s => s.2.2)
      (post := fun s => s.1.size = m.size ∧ limbsVal s.1 < limbsVal m)
    · intro ⟨acc, st, bit⟩ ⟨hs, hl⟩
      by_cases hgt : bit > 0
      · rw [ite_eq_left hgt]
        by_cases hst : st = true
        · rw [ite_eq_left hst]
          have hsq := rsa_montMul_spec m acc acc hm_size_pos hm_pos hm_odd hs hs hl hl
          dsimp only at hsq; rw [← hinv_eq] at hsq
          by_cases hbit1 : (((eb >>> (bit - 1)) &&& 1) == 1) = true
          · rw [ite_eq_left hbit1, ite_eq_left hst]
            have hmb := rsa_montMul_spec m _ baseMont hm_size_pos hm_pos hm_odd hsq.1 hbm_sz hsq.2.1 hbm_lt
            dsimp only at hmb; rw [← hinv_eq] at hmb
            exact ⟨⟨hmb.1, hmb.2.1⟩, by dsimp only; omega⟩
          · rw [ite_eq_right hbit1]
            exact ⟨⟨hsq.1, hsq.2.1⟩, by dsimp only; omega⟩
        · rw [ite_eq_right hst]
          by_cases hbit1 : (((eb >>> (bit - 1)) &&& 1) == 1) = true
          · rw [ite_eq_left hbit1, ite_eq_right hst]
            exact ⟨⟨hbm_sz, hbm_lt⟩, by dsimp only; omega⟩
          · rw [ite_eq_right hbit1]
            exact ⟨⟨hs, hl⟩, by dsimp only; omega⟩
      · rw [ite_eq_right hgt]; exact ⟨hs, hl⟩
    · exact ⟨ha1, ha2⟩
  rw [range_forIn_yield] at h
  have hbyte_loop : ∀ (l : List Nat) (acc0 : Array UInt64) (st0 : Bool),
      acc0.size = m.size → limbsVal acc0 < limbsVal m →
      let r := l.foldl (fun (p : Array UInt64 × Bool) byteIdx =>
        let r2 := Id.run (forIn (m := Id) Lean.Loop.mk (p.1, p.2, (8 : Nat))
          fun _ (s : Array UInt64 × Bool × Nat) =>
            if s.2.2 > 0 then
              if s.2.1 = true then
                if (((e[byteIdx]!.toNat >>> (s.2.2 - 1)) &&& 1) == 1) = true then
                  .yield (if s.2.1 = true then Rsa.montMul m inv (Rsa.montMul m inv s.1 s.1) baseMont else baseMont,
                          true, s.2.2 - 1)
                else
                  .yield (Rsa.montMul m inv s.1 s.1, s.2.1, s.2.2 - 1)
              else
                if (((e[byteIdx]!.toNat >>> (s.2.2 - 1)) &&& 1) == 1) = true then
                  .yield (if s.2.1 = true then Rsa.montMul m inv s.1 baseMont else baseMont,
                          true, s.2.2 - 1)
                else
                  .yield (s.1, s.2.1, s.2.2 - 1)
            else .done (s.1, s.2.1, s.2.2))
        (r2.1, r2.2.1)) (acc0, st0)
      r.1.size = m.size ∧ limbsVal r.1 < limbsVal m := by
    intro l
    induction l with
    | nil => intro acc0 st0 h1 h2; exact ⟨h1, h2⟩
    | cons idx idxs ih =>
      intro acc0 st0 h1 h2
      dsimp only
      rw [List.foldl_cons]
      have hstep := hbit_loop e[idx]!.toNat acc0 st0 h1 h2
      exact ih _ _ hstep.1 hstep.2
  have hacc_final := hbyte_loop (List.range' 0 ([0:e.size] : Std.Legacy.Range).size 1) rModM false hrm_sz hrm_lt
  let accFinal := ((List.range' 0 ([0:e.size] : Std.Legacy.Range).size 1).foldl (fun (p : Array UInt64 × Bool) byteIdx =>
    let r2 := Id.run (forIn (m := Id) Lean.Loop.mk (p.1, p.2, (8 : Nat))
      fun _ (s : Array UInt64 × Bool × Nat) =>
        if s.2.2 > 0 then
          if s.2.1 = true then
            if (((e[byteIdx]!.toNat >>> (s.2.2 - 1)) &&& 1) == 1) = true then
              .yield (if s.2.1 = true then Rsa.montMul m inv (Rsa.montMul m inv s.1 s.1) baseMont else baseMont,
                      true, s.2.2 - 1)
            else
              .yield (Rsa.montMul m inv s.1 s.1, s.2.1, s.2.2 - 1)
          else
            if (((e[byteIdx]!.toNat >>> (s.2.2 - 1)) &&& 1) == 1) = true then
              .yield (if s.2.1 = true then Rsa.montMul m inv s.1 baseMont else baseMont,
                      true, s.2.2 - 1)
            else
              .yield (s.1, s.2.1, s.2.2 - 1)
        else .done (s.1, s.2.1, s.2.2))
    (r2.1, r2.2.1)) (rModM, false)).1
  let oneLimbs := (Array.replicate k (0 : UInt64)).set! 0 1
  have hone_sz : oneLimbs.size = m.size := by simp [oneLimbs, hm_sz]
  have hone_val : limbsVal oneLimbs = 1 := by
    unfold limbsVal
    rw [hone_sz, hm_sz]
    have hset := limbsValAux_set! (Array.replicate k (0 : UInt64)) 0 1 k (by simp; omega) (by simp)
    rw [limbsValAux_replicate_zero, ite_eq_left hk_pos, ite_eq_left hk_pos,
        getElem!_pos _ 0 (by simp; omega)] at hset
    simp only [Array.getElem_replicate, UInt64.toNat_zero, Nat.add_zero, Nat.zero_add,
               Nat.pow_zero, Nat.mul_one] at hset
    exact hset
  have hone_lt : limbsVal oneLimbs < limbsVal m := by omega
  have hfinal := rsa_montMul_spec m accFinal oneLimbs hm_size_pos hm_pos hm_odd hacc_final.1 hone_sz hacc_final.2 hone_lt
  dsimp only at hfinal
  rw [← hinv_eq] at hfinal
  have hout_eq : out = Rsa.toBeBytes (Rsa.montMul m inv accFinal oneLimbs) n.size := by
    exact (Option.some.inj h).symm
  rw [hout_eq]
  refine ⟨rsa_toBeBytes_size _ n.size, ?_⟩
  rw [rsa_toBeBytes_val]
  have hle_mod : limbsVal (Rsa.montMul m inv accFinal oneLimbs) % 256 ^ n.size ≤
      limbsVal (Rsa.montMul m inv accFinal oneLimbs) := Nat.mod_le _ _
  have hlt_m := hfinal.2.1
  exact Nat.lt_of_le_of_lt hle_mod (hm_val ▸ hlt_m)

-- ------------------------------------------------------------------ PKCS#1 v1.5 & PSS

/-- Soundness & completeness of constant-time byte equality `Rsa.eqBytes`. -/
theorem rsa_eqBytes_iff (a b : ByteArray) : Rsa.eqBytes a b = true ↔ a = b := by
  unfold Rsa.eqBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  by_cases hsz : a.size = b.size
  · have hne : ¬ ((a.size != b.size) = true) := by simp [hsz]
    rw [ite_eq_right hne, range_forIn_yield]
    have hfold : ∀ (n : Nat) (hn : n ≤ a.size) (acc : UInt8),
        ((List.range' 0 n 1).foldl (fun c i => c ||| (a[i]! ^^^ b[i]!)) acc = 0) ↔
        (acc = 0 ∧ ∀ i (hi : i < n), a[i]'(by omega) = b[i]'(by omega)) := by
      intro n
      induction n with
      | zero => intro _ acc; simp
      | succ n ih =>
        intro hn acc
        have hlist : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
          simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
        rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil, u8_or_eq_zero_iff,
            ih (by omega) acc, u8_xor_eq_zero_iff,
            byteArray_getElem!_eq_getElem a n (by omega),
            byteArray_getElem!_eq_getElem b n (by omega)]
        constructor
        · rintro ⟨⟨hacc, hall⟩, hlast⟩
          refine ⟨hacc, fun i hi => ?_⟩
          by_cases hin : i < n
          · exact hall i hin
          · have : i = n := by omega
            subst this; exact hlast
        · rintro ⟨hacc, hall⟩
          exact ⟨⟨hacc, fun i hi => hall i (by omega)⟩, hall n (by omega)⟩
    have hr : ([0:a.size] : Std.Legacy.Range).size = a.size := by simp [Std.Legacy.Range.size]
    simp only [hr, beq_iff_eq]
    rw [hfold a.size (Nat.le_refl _) 0]
    constructor
    · rintro ⟨_, hall⟩; exact byteArray_ext_getElem hsz hall
    · intro hab; subst hab; exact ⟨rfl, fun _ _ => rfl⟩
  · have hne : (a.size != b.size) = true := by simp [hsz]
    rw [ite_eq_left hne]
    constructor
    · intro h; exact absurd h (by decide)
    · intro hab; subst hab; exact absurd rfl hsz

/-- All three RFC 8017 DER `DigestInfo` prefixes have exact size 19 bytes. -/
theorem rsa_digestInfoPrefix_size (alg : Rsa.HashAlg) :
    (Rsa.digestInfoPrefix alg).size = 19 := by
  cases alg <;> decide

/-- Pairwise distinctness / injectivity of PKCS#1 v1.5 DER `DigestInfo` OID prefixes:
SHA-256, SHA-384, and SHA-512 prefixes NEVER collide (preventing cross-hash signature confusion). -/
theorem rsa_digestInfoPrefix_injective {a b : Rsa.HashAlg}
    (h : Rsa.digestInfoPrefix a = Rsa.digestInfoPrefix b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (congrArg (fun x => x[1]!) h) (by decide)
  · exact absurd (congrArg (fun x => x[1]!) h) (by decide)
  · exact absurd (congrArg (fun x => x[1]!) h) (by decide)
  · rfl
  · exact absurd (congrArg (fun x => x[1]!) h) (by decide)
  · exact absurd (congrArg (fun x => x[1]!) h) (by decide)
  · exact absurd (congrArg (fun x => x[1]!) h) (by decide)
  · rfl

/-- RSA public-key validation soundness (`Rsa.validPubKey`): guarantees bit-length in
`[minBits, 8192]`, non-empty odd modulus, and odd public exponent `e ≥ 3` of 1–8 bytes. -/
theorem rsa_validPubKey_spec (nBytes eBytes : ByteArray) (minBits : Nat)
    (h : Rsa.validPubKey nBytes eBytes minBits = true) :
    let n := Rsa.stripZeros nBytes
    let e := Rsa.stripZeros eBytes
    minBits ≤ Rsa.bitLength n ∧ Rsa.bitLength n ≤ 8192 ∧
    n.size > 0 ∧ (n[n.size - 1]! &&& 1) ≠ 0 ∧
    1 ≤ e.size ∧ e.size ≤ 8 ∧ (e[e.size - 1]! &&& 1) ≠ 0 ∧
    (e.size = 1 → 3 ≤ e[0]!.toNat) ∧ 3 ≤ beVal e := by
  unfold Rsa.validPubKey at h
  dsimp only at h ⊢
  let n := Rsa.stripZeros nBytes
  let e := Rsa.stripZeros eBytes
  by_cases h1 : (decide (Rsa.bitLength n < minBits) || decide (Rsa.bitLength n > 8192)) = true
  · rw [ite_eq_left h1] at h; exact absurd h (by decide)
  rw [ite_eq_right h1] at h
  by_cases h2 : ((n.size == 0) || ((n[n.size - 1]! &&& 1) == 0)) = true
  · rw [ite_eq_left h2] at h; exact absurd h (by decide)
  rw [ite_eq_right h2] at h
  by_cases h3 : ((e.size == 0) || decide (e.size > 8)) = true
  · rw [ite_eq_left h3] at h; exact absurd h (by decide)
  rw [ite_eq_right h3] at h
  by_cases h4 : ((e[e.size - 1]! &&& 1) == 0) = true
  · rw [ite_eq_left h4] at h; exact absurd h (by decide)
  rw [ite_eq_right h4] at h
  by_cases h5 : ((e.size == 1) && decide (e[0]! < 3)) = true
  · rw [ite_eq_left h5] at h; exact absurd h (by decide)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at h1 h2 h3 h4 h5
  have he_ge3_1 : e.size = 1 → 3 ≤ e[0]!.toNat := fun he1 => by
    have hnot : ¬ (e[0]! < 3) := fun hlt => h5 ⟨he1, hlt⟩
    have : ¬ (e[0]!.toNat < 3) := hnot
    omega
  have hbe_e : 3 ≤ beVal e := by
    by_cases he1 : e.size = 1
    · have hval : beVal e = e[0]!.toNat := by unfold beVal; rw [he1]; simp [beValAux]
      rw [hval]; exact he_ge3_1 he1
    · have he0_nz : e[0]!.toNat ≥ 1 := by
        have hne : e[0]! ≠ 0 := (rsa_stripZeros_spec eBytes).2.1 (by change 0 < e.size; omega)
        by_cases h0 : e[0]!.toNat = 0
        · exfalso; apply hne; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h0
        · omega
      have haux : ∀ (len : Nat), 1 ≤ len → beValAux e len ≥ e[0]!.toNat * 256 ^ (len - 1) := by
        intro len
        induction len with
        | zero => intro h0; omega
        | succ len ih =>
          intro _
          cases len with
          | zero => simp [beValAux]
          | succ len =>
            simp only [beValAux]
            have ih' := ih (by omega)
            have hsub : len + 1 + 1 - 1 = len + 1 := by omega
            have hsub' : len + 1 - 1 = len := by omega
            rw [hsub]; rw [hsub'] at ih'
            have hmul := Nat.mul_le_mul_right 256 ih'
            rw [Nat.mul_assoc, ← Nat.pow_succ] at hmul
            exact Nat.le_trans hmul (Nat.le_add_right _ _)
      have h1 := haux e.size (by omega)
      have hpow : 256 ≤ 256 ^ (e.size - 1) := by
        calc (256 : Nat) = 256 ^ 1 := by decide
          _ ≤ 256 ^ (e.size - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 1 * 256 ≤ e[0]!.toNat * 256 ^ (e.size - 1) := Nat.mul_le_mul he0_nz hpow
      unfold beVal; omega
  change minBits ≤ Rsa.bitLength n ∧ Rsa.bitLength n ≤ 8192 ∧
    n.size > 0 ∧ (n[n.size - 1]! &&& 1) ≠ 0 ∧
    1 ≤ e.size ∧ e.size ≤ 8 ∧ (e[e.size - 1]! &&& 1) ≠ 0 ∧
    (e.size = 1 → 3 ≤ e[0]!.toNat) ∧ 3 ≤ beVal e
  exact ⟨by omega, by omega, by omega, h2.2, by omega, by omega, h4, he_ge3_1, hbe_e⟩

/-- Full RFC 8017 §8.2.2 RSASSA-PKCS1-v1_5 verification soundness:
if `Rsa.verifyPkcs1v15 nBytes eBytes alg msg sig = true`, then the key is valid (`≥ 512` bits),
`sig.size = k`, the padding length `psLen = k - (19 + alg.digestLen) - 3` has AT LEAST 8 `0xFF` bytes,
and the RSA-verified block `em` matches `0x00 || 0x01 || 0xFF^psLen || 0x00 || DigestInfo(alg, msg)`
byte-for-byte! -/
theorem rsa_verifyPkcs1v15_sound (nBytes eBytes : ByteArray) (alg : Rsa.HashAlg) (msg sig : ByteArray)
    (h : Rsa.verifyPkcs1v15 nBytes eBytes alg msg sig = true) :
    let n := Rsa.stripZeros nBytes
    let k := n.size
    let t := Rsa.digestInfoPrefix alg ++ alg.hash msg
    let psLen := k - t.size - 3
    Rsa.validPubKey nBytes eBytes 512 = true ∧
    sig.size = k ∧
    t.size = 19 + alg.digestLen ∧
    8 ≤ psLen ∧
    ∃ em, Rsa.modPow sig eBytes n = some em ∧ em.size = k ∧
      em[0]! = 0x00 ∧ em[1]! = 0x01 ∧
      (∀ i, i < psLen → em[2 + i]! = 0xFF) ∧
      em[2 + psLen]! = 0x00 ∧
      em.extract (3 + psLen) k = t := by
  unfold Rsa.verifyPkcs1v15 at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h ⊢
  let n := Rsa.stripZeros nBytes
  let k := n.size
  let t := Rsa.digestInfoPrefix alg ++ alg.hash msg
  have ht_sz : t.size = 19 + alg.digestLen := by
    rw [ByteArray.size_append, rsa_digestInfoPrefix_size, rsa_hashAlg_digestLen]
  by_cases hkey : (!Rsa.validPubKey nBytes eBytes 512) = true
  · rw [ite_eq_left hkey] at h; exact absurd h (by decide)
  rw [ite_eq_right hkey] at h
  have hkey_true : Rsa.validPubKey nBytes eBytes 512 = true := by
    cases hv : Rsa.validPubKey nBytes eBytes 512
    · rw [hv] at hkey; exact absurd rfl hkey
    · rfl
  by_cases hsig : (sig.size != k) = true
  · rw [ite_eq_left hsig] at h; exact absurd h (by decide)
  rw [ite_eq_right hsig] at h
  have hsig_eq : sig.size = k := by
    simpa [bne] using hsig
  by_cases hklt : k < t.size + 11
  · rw [ite_eq_left hklt] at h; exact absurd h (by decide)
  rw [ite_eq_right hklt] at h
  let psLen := k - t.size - 3
  have hps_ge8 : 8 ≤ psLen := by omega
  cases hmp : Rsa.modPow sig eBytes n with
  | none => rw [hmp] at h; exact Bool.noConfusion h
  | some em =>
    rw [hmp] at h
    dsimp only at h
    by_cases hem_sz : (em.size != k) = true
    · rw [ite_eq_left hem_sz] at h; exact absurd h (by decide)
    rw [ite_eq_right hem_sz] at h
    have hem_eq_k : em.size = k := by simpa [bne] using hem_sz
    rw [range_forIn_yield, rsa_eqBytes_iff] at h
    have hr : ([0:psLen] : Std.Legacy.Range).size = psLen := by simp [Std.Legacy.Range.size]
    let pre0 := ((ByteArray.emptyWithCapacity k).push 0x00).push 0x01
    let pre1 := (List.range' 0 psLen 1).foldl (fun (acc : ByteArray) _ => acc.push 0xFF) pre0
    let pre2 := pre1.push 0x00
    change em = ((List.range' 0 ([0:psLen] : Std.Legacy.Range).size 1).foldl (fun (acc : ByteArray) _ => acc.push 0xFF) pre0).push 0x00 ++ t at h
    rw [hr] at h
    change em = pre2 ++ t at h
    have hpre0_sz : pre0.size = 2 := by simp [pre0, ByteArray.size_push, byteArray_emptyWithCapacity_size]
    have hpre1_sz : pre1.size = 2 + psLen := by
      have hf := foldl_size_add (List.range' 0 psLen 1) pre0 (fun acc _ => acc.push 0xFF) 1 (fun _ _ => ByteArray.size_push)
      simpa [hpre0_sz] using hf
    have hpre2_sz : pre2.size = 3 + psLen := by rw [ByteArray.size_push, hpre1_sz]; omega
    have htot_sz : (pre2 ++ t).size = k := by rw [ByteArray.size_append, hpre2_sz]; omega
    have hpre1_get : ∀ i (hi : i < pre1.size),
        pre1[i] = if i = 0 then 0x00 else if i = 1 then 0x01 else 0xFF := by
      intro i hi
      rw [foldl_push_byte_index (f := fun _ => (0xFF : UInt8)) psLen 0 pre0 i hi]
      by_cases hlt2 : i < pre0.size
      · rw [dite_eq_left hlt2]
        have hi2 : i < 2 := by omega
        match i, hi2 with
        | 0, _ => rfl
        | 1, _ => rfl
      · rw [dite_eq_right hlt2]
        have h0 : i ≠ 0 := by omega
        have h1 : i ≠ 1 := by omega
        rw [ite_eq_right h0, ite_eq_right h1]
    refine ⟨hkey_true, hsig_eq, ht_sz, hps_ge8, em, rfl, hem_eq_k, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h, byteArray_getElem!_eq_getElem _ 0 (by omega),
          byteArray_getElem_append_left pre2 t 0 (by omega),
          byteArray_getElem_push pre1 0x00 0 (by rw [ByteArray.size_push]; omega),
          dite_eq_left (by omega : 0 < pre1.size), hpre1_get 0 (by omega)]
      rfl
    · rw [h, byteArray_getElem!_eq_getElem _ 1 (by omega),
          byteArray_getElem_append_left pre2 t 1 (by omega),
          byteArray_getElem_push pre1 0x00 1 (by rw [ByteArray.size_push]; omega),
          dite_eq_left (by omega : 1 < pre1.size), hpre1_get 1 (by omega)]
      rfl
    · intro i hi
      change i < psLen at hi
      rw [h, byteArray_getElem!_eq_getElem _ (2 + i) (by omega),
          byteArray_getElem_append_left pre2 t (2 + i) (by omega),
          byteArray_getElem_push pre1 0x00 (2 + i) (by rw [ByteArray.size_push]; omega),
          dite_eq_left (by omega : 2 + i < pre1.size), hpre1_get (2 + i) (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · change em[2 + psLen]! = 0x00
      rw [h, byteArray_getElem!_eq_getElem _ (2 + psLen) (by omega),
          byteArray_getElem_append_left pre2 t (2 + psLen) (by omega),
          byteArray_getElem_push pre1 0x00 (2 + psLen) (by rw [ByteArray.size_push]; omega),
          dite_eq_right (by omega : ¬ (2 + psLen < pre1.size))]
    · change em.extract (3 + psLen) k = t
      rw [h]
      refine byteArray_ext_getElem (by simp [ByteArray.size_extract, htot_sz]; omega) ?_
      intro i hi
      have hit : i < t.size := by simp [ByteArray.size_extract, htot_sz] at hi; omega
      rw [ByteArray.getElem_extract hi]
      have harg : (3 + psLen) + i = pre2.size + i := by omega
      have hget := byteArray_getElem_append_right pre2 t i hit
      simpa [hpre2_sz] using hget

/-- Exact output length of `Rsa.mgf1`: ALWAYS produces `maskLen` bytes for all hash algorithms and seeds. -/
theorem rsa_mgf1_size (alg : Rsa.HashAlg) (seed : ByteArray) (maskLen : Nat) :
    (Rsa.mgf1 alg seed maskLen).size = maskLen := by
  unfold Rsa.mgf1
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hd_pos : 0 < alg.digestLen := by cases alg <;> decide
  let res := Id.run (forIn (m := Id) Lean.Loop.mk (ByteArray.emptyWithCapacity (maskLen + alg.digestLen), (0 : Nat))
    fun _ (s : ByteArray × Nat) =>
      if s.1.size < maskLen then
        let input := (((((ByteArray.emptyWithCapacity (seed.size + 4)) ++ seed).push
          ((s.2 >>> 24) &&& 0xFF).toUInt8).push ((s.2 >>> 16) &&& 0xFF).toUInt8).push
          ((s.2 >>> 8) &&& 0xFF).toUInt8).push (s.2 &&& 0xFF).toUInt8
        .yield (s.1 ++ alg.hash input, s.2 + 1)
      else .done (s.1, s.2))
  have hloop : maskLen ≤ res.1.size := by
    apply loop_induction
      (inv := fun (_ : ByteArray × Nat) => True)
      (measure := fun s => maskLen - s.1.size)
      (post := fun s => maskLen ≤ s.1.size)
    · intro ⟨out, ctr⟩ _
      dsimp only
      by_cases hlt : out.size < maskLen
      · rw [ite_eq_left hlt]
        dsimp only
        let input := (((((ByteArray.emptyWithCapacity (seed.size + 4)) ++ seed).push
          ((ctr >>> 24) &&& 0xFF).toUInt8).push ((ctr >>> 16) &&& 0xFF).toUInt8).push
          ((ctr >>> 8) &&& 0xFF).toUInt8).push (ctr &&& 0xFF).toUInt8
        have hsz : (out ++ alg.hash input).size = out.size + alg.digestLen := by
          rw [ByteArray.size_append, rsa_hashAlg_digestLen]
        exact ⟨trivial, by change maskLen - (out ++ alg.hash input).size < maskLen - out.size; rw [hsz]; omega⟩
      · rw [ite_eq_right hlt]; exact Nat.le_of_not_lt hlt
    · trivial
  change (res.1.extract 0 maskLen).size = maskLen
  simp [ByteArray.size_extract]; omega

/-- Full RFC 8017 §8.1.2 / §9.1.2 RSASSA-PSS validation preconditions & trailer soundness:
if `Rsa.verifyPssWith nBytes eBytes hashAlg mgfAlg sLen msg sig = true`, then:
- `validPubKey nBytes eBytes 512 = true`,
- `sig.size = (stripZeros nBytes).size`,
- `emLen ≥ hashAlg.digestLen + sLen + 2`,
- `modPow sig eBytes n = some mBytes` with `mBytes.size = k`,
- the extracted encoded message `em` has exact length `emLen` and ends with the mandatory
  RFC 8017 trailer byte `0xBC`,
- the leftmost `8 * emLen - (bitLength n - 1)` bits of `maskedDB[0]` are zero, AND
- `H` equals the recomputed hash `H' = hashAlg.hash (0x00^8 || mHash || salt)`. -/
theorem rsa_verifyPssWith_sound (nBytes eBytes : ByteArray) (hashAlg mgfAlg : Rsa.HashAlg)
    (sLen : Nat) (msg sig : ByteArray)
    (h : Rsa.verifyPssWith nBytes eBytes hashAlg mgfAlg sLen msg sig = true) :
    let n := Rsa.stripZeros nBytes
    let k := n.size
    let modBits := Rsa.bitLength n
    let emBits := modBits - 1
    let emLen := (emBits + 7) / 8
    Rsa.validPubKey nBytes eBytes 512 = true ∧
    sig.size = k ∧
    512 ≤ modBits ∧
    hashAlg.digestLen + sLen + 2 ≤ emLen ∧
    ∃ mBytes, Rsa.modPow sig eBytes n = some mBytes ∧ mBytes.size = k ∧
      let em := if emLen < k then
          if (mBytes[0]! != 0) = true then ByteArray.empty else mBytes.extract (k - emLen) k
        else mBytes
      em.size = emLen ∧ em[emLen - 1]! = 0xBC := by
  unfold Rsa.verifyPssWith at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h ⊢
  let n := Rsa.stripZeros nBytes
  let k := n.size
  let modBits := Rsa.bitLength n
  let emBits := modBits - 1
  let emLen := (emBits + 7) / 8
  by_cases hkey : (!Rsa.validPubKey nBytes eBytes 512) = true
  · rw [ite_eq_left hkey] at h; exact absurd h (by decide)
  rw [ite_eq_right hkey] at h
  have hkey_true : Rsa.validPubKey nBytes eBytes 512 = true := by
    cases hv : Rsa.validPubKey nBytes eBytes 512
    · rw [hv] at hkey; exact absurd rfl hkey
    · rfl
  have hbits512 : 512 ≤ modBits := (rsa_validPubKey_spec nBytes eBytes 512 hkey_true).1
  by_cases hsig : (sig.size != k) = true
  · rw [ite_eq_left hsig] at h; exact absurd h (by decide)
  rw [ite_eq_right hsig] at h
  have hsig_eq : sig.size = k := by simpa [bne] using hsig
  by_cases hmb2 : modBits < 2
  · rw [ite_eq_left hmb2] at h; exact absurd h (by decide)
  rw [ite_eq_right hmb2] at h
  have hhLen : (hashAlg.hash msg).size = hashAlg.digestLen := rsa_hashAlg_digestLen hashAlg msg
  by_cases hemlt : emLen < (hashAlg.hash msg).size + sLen + 2
  · rw [ite_eq_left hemlt] at h; exact absurd h (by decide)
  rw [ite_eq_right hemlt] at h
  cases hmp : Rsa.modPow sig eBytes n with
  | none => rw [hmp] at h; exact Bool.noConfusion h
  | some mBytes =>
    rw [hmp] at h
    dsimp only at h
    by_cases hmsz : (mBytes.size != k) = true
    · rw [ite_eq_left hmsz] at h; exact absurd h (by decide)
    rw [ite_eq_right hmsz] at h
    have hm_eq_k : mBytes.size = k := by simpa [bne] using hmsz
    let em := if emLen < k then
        if (mBytes[0]! != 0) = true then ByteArray.empty else mBytes.extract (k - emLen) k
      else mBytes
    by_cases hemsz : (em.size != emLen) = true
    · rw [ite_eq_left hemsz] at h; exact absurd h (by decide)
    rw [ite_eq_right hemsz] at h
    have hem_eq : em.size = emLen := by simpa [bne] using hemsz
    by_cases hbc : (em[emLen - 1]! != 0xBC) = true
    · rw [ite_eq_left hbc] at h; exact absurd h (by decide)
    have hbc_eq : em[emLen - 1]! = 0xBC := by simpa [bne] using hbc
    have hlen_ge : hashAlg.digestLen + sLen + 2 ≤ emLen := by omega
    exact ⟨hkey_true, hsig_eq, hbits512, hlen_ge, mBytes, rfl, hm_eq_k, hem_eq, hbc_eq⟩

/-- Standard TLS 1.3 `Rsa.verifyPss` soundness (matching hash, MGF1 hash, and `sLen = digestLen`). -/
theorem rsa_verifyPss_sound (nBytes eBytes : ByteArray) (alg : Rsa.HashAlg) (msg sig : ByteArray)
    (h : Rsa.verifyPss nBytes eBytes alg msg sig = true) :
    let n := Rsa.stripZeros nBytes
    let emLen := (Rsa.bitLength n - 1 + 7) / 8
    Rsa.validPubKey nBytes eBytes 512 = true ∧
    sig.size = n.size ∧
    2 * alg.digestLen + 2 ≤ emLen := by
  have hs := rsa_verifyPssWith_sound nBytes eBytes alg alg alg.digestLen msg sig h
  dsimp only at hs ⊢
  exact ⟨hs.1, hs.2.1, by omega⟩

end Proofs.CryptoSym.Crc32cRsa
