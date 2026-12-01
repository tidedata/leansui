import Proofs.Prelude
import Encoding.Hex
import Encoding.Base58
import Encoding.Base64
import Encoding.JwtBase64

/-!
# Formal Verification of Hex, Base58, Base64, and Strict JWT Base64

Kernel-checked theorems covering all 4 base-encoding modules:
- `Encoding.Hex` (`Hex.digit`, `Hex.value`, `Hex.encode`, `Hex.decode`)
- `Encoding.Base58` (`Base58.alphabet`, `Base58.encode`, `Base58.decode`)
- `Encoding.Base64` (`Base64.alphabet`, `Base64.value`, `Base64.encode`, `Base64.decode`)
- `Encoding.JwtBase64` (`JwtBase64.alphabetUrl`, `JwtBase64.value`, `JwtBase64.decode`,
  `JwtBase64.decodeAll`, `JwtBase64.encodeUrl`, `JwtBase64.utf8Valid`, `JwtBase64.decodeBits`)

Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

namespace Proofs.EncodingCore.HexBase

-- ============================================================================
-- Shared internal loop, bitwise, and UTF-8 helpers (private to this module)
-- ============================================================================

private theorem isValidUTF8_push_ascii {b : ByteArray} (hb : b.IsValidUTF8) {c : UInt8}
    (hc : c < 0x80) : (b.push c).IsValidUTF8 := by
  have h1 : (Char.ofUInt8 c).utf8Size = 1 := by revert c hc; decide
  have h2 : (Char.ofUInt8 c).toUInt8 = c := by revert c; decide
  rw [← h2]
  exact ByteArray.IsValidUTF8.push hb h1

private theorem string_toUTF8_fromUTF8_bang {a : ByteArray} (ha : a.IsValidUTF8) :
    (String.fromUTF8! a).toUTF8 = a := by
  simp [String.fromUTF8!, ha, String.toUTF8_eq_toByteArray, String.fromUTF8_eq_ofByteArray]

private theorem getElem!_eq_getElem_of_lt {b : ByteArray} {i : Nat} (h : i < b.size) :
    b[i]! = b[i] := by
  simp [getElem!_pos, h]

private theorem byteArray_eq_of_getElem! {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · exact hsz
  · intro i h1 h2
    have h := hget i h1
    rw [getElem!_eq_getElem_of_lt h1, getElem!_eq_getElem_of_lt (hsz ▸ h1)] at h
    exact h

private theorem nat_shiftLeft_or_eq_add (a b n : Nat) (hb : b < 2 ^ n) :
    (a <<< n) ||| b = a * 2 ^ n + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_comm a (2 ^ n),
      Nat.testBit_two_pow_mul_add (a := a) (b := b) (i := n) hb]
  by_cases hi : n ≤ i
  · have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hi))
    simp [hi, hb0]
  · simp [hi, Nat.lt_of_not_ge hi]

/-- General well-founded induction principle for `Id`-monad `while` loops (`forIn {}`). -/
private theorem while_ind {β : Type} (P : β → Prop) (Q : β → Prop) (m : β → Nat)
    (f : Unit → β → Id (ForInStep β))
    (hstep : ∀ b, P b → match Id.run (f () b) with
      | .done b' => Q b'
      | .yield b' => P b' ∧ m b' < m b) :
    ∀ b, P b → Q (Id.run (forIn (Lean.Loop.mk) b f)) := by
  intro b
  induction hn : m b using Nat.strongRecOn generalizing b with
  | ind k ih =>
    intro hb
    change Q (Lean.Loop.forIn (m := Id) {} b f)
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have hs := hstep b hb
    cases h : f () b with
    | done b' =>
      change Q b'
      rw [h] at hs
      exact hs
    | yield b' =>
      rw [h] at hs
      exact ih (m b') (hn ▸ hs.2) b' rfl hs.1

private theorem ba_forIn_loop_congr_idx {β : Type} (as : ByteArray) (f : UInt8 → β → Id (ForInStep β))
    {i j : Nat} (hij : i = j) (hi : i ≤ as.size) (hj : j ≤ as.size) (b : β) :
    Id.run (ByteArray.forIn.loop as f i hi b) = Id.run (ByteArray.forIn.loop as f j hj b) := by
  subst hij; rfl

private theorem ba_forIn_loop_zero {β : Type} (as : ByteArray) (f : UInt8 → β → Id (ForInStep β))
    (h : 0 ≤ as.size) (b : β) :
    Id.run (ByteArray.forIn.loop as f 0 h b) = b := by
  unfold ByteArray.forIn.loop; rfl

private theorem ba_forIn_loop_succ {β : Type} (as : ByteArray) (f : UInt8 → β → Id (ForInStep β))
    (i : Nat) (h : i + 1 ≤ as.size) (b : β) :
    Id.run (ByteArray.forIn.loop as f (i + 1) h b) =
      match Id.run (f as[as.size - 1 - i] b) with
      | .done b' => b'
      | .yield b' => Id.run (ByteArray.forIn.loop as f i (Nat.le_of_succ_le h) b') := by
  conv => lhs; unfold ByteArray.forIn.loop
  simp only [Id.run_bind]
  cases hstep : Id.run (f as[as.size - 1 - i] b) <;> rfl

private theorem ba_forIn_loop_yield_ind {β : Type} (as : ByteArray) (g : UInt8 → β → β)
    (P : Nat → β → Prop)
    (hstep : ∀ k (hk : k < as.size) b, P k b → P (k + 1) (g as[k] b)) :
    ∀ i (h : i ≤ as.size) b, P (as.size - i) b →
      P as.size (Id.run (ByteArray.forIn.loop as (fun x acc => pure (ForInStep.yield (g x acc))) i h b)) := by
  intro i
  induction i with
  | zero =>
    intro h b hb
    rw [ba_forIn_loop_zero]
    simpa using hb
  | succ i ih =>
    intro h b hb
    rw [ba_forIn_loop_succ]
    simp only [Id.run_pure]
    have hidx : as.size - 1 - i = as.size - (i + 1) := by omega
    have hlt : as.size - 1 - i < as.size := by omega
    have hnext : as.size - 1 - i + 1 = as.size - i := by omega
    have hp := hstep (as.size - 1 - i) hlt b (hidx ▸ hb)
    rw [hnext] at hp
    exact ih (Nat.le_of_succ_le h) _ hp

private theorem ba_forIn_yield_ind {β : Type} (as : ByteArray) (g : UInt8 → β → β)
    (P : Nat → β → Prop) (b0 : β)
    (h0 : P 0 b0)
    (hstep : ∀ k (hk : k < as.size) b, P k b → P (k + 1) (g as[k] b)) :
    P as.size (Id.run (forIn as b0 (fun x acc => pure (ForInStep.yield (g x acc))))) := by
  change P as.size (Id.run (ByteArray.forIn.loop as _ as.size (Nat.le_refl _) b0))
  apply ba_forIn_loop_yield_ind as g P hstep as.size (Nat.le_refl _) b0
  simpa using h0

private theorem ba_forIn_loop_ind {β : Type} (as : ByteArray) (f : UInt8 → β → Id (ForInStep β))
    (P : Nat → β → Prop) (Q : β → Prop)
    (hstep : ∀ k (hk : k < as.size) b, P k b →
      match Id.run (f as[k] b) with
      | .done b' => Q b'
      | .yield b' => P (k + 1) b')
    (hend : ∀ b, P as.size b → Q b) :
    ∀ i (h : i ≤ as.size) b, P (as.size - i) b →
      Q (Id.run (ByteArray.forIn.loop as f i h b)) := by
  intro i
  induction i with
  | zero =>
    intro h b hb
    rw [ba_forIn_loop_zero]
    exact hend b (by simpa using hb)
  | succ i ih =>
    intro h b hb
    rw [ba_forIn_loop_succ]
    have hidx : as.size - 1 - i = as.size - (i + 1) := by omega
    have hlt : as.size - 1 - i < as.size := by omega
    have hnext : as.size - 1 - i + 1 = as.size - i := by omega
    have hs := hstep (as.size - 1 - i) hlt b (hidx ▸ hb)
    cases hf : Id.run (f as[as.size - 1 - i] b) with
    | done b' => simpa [hf] using hs
    | yield b' =>
      have hp' : P (as.size - i) b' := by
        have : P (as.size - 1 - i + 1) b' := by simpa [hf] using hs
        rwa [hnext] at this
      exact ih (Nat.le_of_succ_le h) b' hp'

private theorem ba_forIn_ind {β : Type} (as : ByteArray) (f : UInt8 → β → Id (ForInStep β))
    (P : Nat → β → Prop) (Q : β → Prop) (b0 : β)
    (h0 : P 0 b0)
    (hstep : ∀ k (hk : k < as.size) b, P k b →
      match Id.run (f as[k] b) with
      | .done b' => Q b'
      | .yield b' => P (k + 1) b')
    (hend : ∀ b, P as.size b → Q b) :
    Q (Id.run (forIn as b0 f)) := by
  change Q (Id.run (ByteArray.forIn.loop as f as.size (Nat.le_refl _) b0))
  exact ba_forIn_loop_ind as f P Q hstep hend as.size (Nat.le_refl _) b0 (by simpa using h0)

/-- General push-composition law for early-return `ByteArray.forIn` loops on `Option α × σ`. -/
private theorem ba_forIn_push_opt {α σ : Type}
    (f : UInt8 → Option α × σ → Id (ForInStep (Option α × σ)))
    (hdone : ∀ x s r, Id.run (f x s) = .done r → r.1.isSome = true)
    (hyield : ∀ x s r, Id.run (f x s) = .yield r → r.1 = none)
    (arr : ByteArray) (c : UInt8) (s0 s1 : Option α × σ)
    (hs0 : s0.1 = none)
    (harr : Id.run (forIn arr s0 f) = s1) (hs1 : s1.1 = none) :
    Id.run (forIn (arr.push c) s0 f) =
      match Id.run (f c s1) with | .done r => r | .yield r => r := by
  suffices hgen : ∀ (k : Nat) (hk : k ≤ arr.size) (s : Option α × σ), s.1 = none →
      Id.run (ByteArray.forIn.loop (arr.push c) f (k + 1)
        (by simp [ByteArray.size_push]; omega) s) =
      let mid := Id.run (ByteArray.forIn.loop arr f k hk s)
      if mid.1.isSome then mid
      else match Id.run (f c mid) with | .done r => r | .yield r => r by
    have h := hgen arr.size (Nat.le_refl _) s0 hs0
    change Id.run (ByteArray.forIn.loop (arr.push c) f (arr.push c).size (Nat.le_refl _) s0) = _
    rw [ba_forIn_loop_congr_idx (arr.push c) f ByteArray.size_push (Nat.le_refl _)
          (by simp [ByteArray.size_push]) s0, h]
    have hmid : Id.run (ByteArray.forIn.loop arr f arr.size (Nat.le_refl _) s0) = s1 := harr
    rw [hmid]
    simp [hs1]
  intro k
  induction k with
  | zero =>
    intro hk s hs
    rw [ba_forIn_loop_succ, ba_forIn_loop_zero]
    have hget : (arr.push c)[(arr.push c).size - 1 - 0] = c := by
      have hlt : (arr.push c).size - 1 - 0 < (arr.push c).size := by simp [ByteArray.size_push]
      rw [← getElem!_eq_getElem_of_lt hlt]
      have hidx : (arr.push c).size - 1 - 0 = arr.size := by simp [ByteArray.size_push]
      rw [hidx, ByteArray.getElem!_push_eq]
    rw [hget]
    simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases hst : Id.run (f c s) with
    | done r => rfl
    | yield r => simp only [ba_forIn_loop_zero]
  | succ k ih =>
    intro hk s hs
    rw [ba_forIn_loop_succ, ba_forIn_loop_succ]
    have hidx : (arr.push c).size - 1 - (k + 1) = arr.size - 1 - k := by
      simp [ByteArray.size_push]; omega
    have hlt1 : (arr.push c).size - 1 - (k + 1) < (arr.push c).size := by
      simp [ByteArray.size_push]; omega
    have hlt2 : arr.size - 1 - k < arr.size := by omega
    have hget : (arr.push c)[(arr.push c).size - 1 - (k + 1)] = arr[arr.size - 1 - k] := by
      rw [← getElem!_eq_getElem_of_lt hlt1, ← getElem!_eq_getElem_of_lt hlt2, hidx]
      exact ByteArray.getElem!_push_lt arr c _ hlt2
    rw [hget]
    cases hst : Id.run (f arr[arr.size - 1 - k] s) with
    | done r =>
      have hsome : r.1.isSome = true := hdone _ _ _ hst
      simp [hsome]
    | yield r =>
      have hnone : r.1 = none := hyield _ _ _ hst
      exact ih (Nat.le_of_succ_le hk) r hnone

private theorem list_foldl_range'_ind {β : Type} (g : β → Nat → β)
    (P : Nat → β → Prop) :
    ∀ n s b, P s b →
      (∀ k, s ≤ k → k < s + n → ∀ acc, P k acc → P (k + 1) (g acc k)) →
      P (s + n) (List.foldl g b (List.range' s n 1)) := by
  intro n
  induction n with
  | zero =>
    intro s b hb _
    simpa [List.range'] using hb
  | succ n ih =>
    intro s b hb hstep
    simp only [List.range', List.foldl_cons]
    have h1 := hstep s (Nat.le_refl _) (by omega) b hb
    have h2 := ih (s + 1) (g b s) h1 (fun k hk1 hk2 acc hacc => hstep k (by omega) (by omega) acc hacc)
    have heq : s + 1 + n = s + (n + 1) := by omega
    rwa [heq] at h2

-- ============================================================================
-- 1. Encoding.Hex
-- ============================================================================

/-- `Hex.digit` always produces a lowercase ASCII hex byte (`'0'..'9'` or `'a'..'f'`), strictly `< 0x80`. -/
theorem hex_digit_ascii (n : UInt8) (hn : n < 16) :
    Hex.digit n < 0x80 ∧
    ((48 ≤ Hex.digit n ∧ Hex.digit n ≤ 57) ∨ (97 ≤ Hex.digit n ∧ Hex.digit n ≤ 102)) := by
  revert n hn; decide

/-- Exact nibble round-trip: `Hex.value (Hex.digit n) = n` for all `n < 16`. -/
theorem hex_value_digit (n : UInt8) (hn : n < 16) : Hex.value (Hex.digit n) = n := by
  revert n hn; decide

/-- Uppercase ASCII hex letters `'A'..'F'` decode to `10..15`. -/
theorem hex_value_upper (n : UInt8) (hlo : 10 ≤ n) (hhi : n < 16) :
    Hex.value (55 + n) = n := by
  revert n hlo hhi; decide

/-- `Hex.digit` is injective on nibbles (`0..15`). -/
theorem hex_digit_injective {a b : UInt8} (ha : a < 16) (hb : b < 16)
    (h : Hex.digit a = Hex.digit b) : a = b := by
  have := congrArg Hex.value h
  rwa [hex_value_digit a ha, hex_value_digit b hb] at this

/-- `Hex.value` always returns a 4-bit nibble (`< 16`). -/
theorem hex_value_lt_16 (c : UInt8) : Hex.value c < 16 := by
  revert c; decide

/-- Any non-hex byte maps to `0` under `Hex.value`. -/
theorem hex_value_non_hex (c : UInt8)
    (h0 : ¬ (48 ≤ c ∧ c ≤ 57))
    (h1 : ¬ (97 ≤ c ∧ c ≤ 102))
    (h2 : ¬ (65 ≤ c ∧ c ≤ 70)) : Hex.value c = 0 := by
  revert c h0 h1 h2; decide

/-- Single-byte nibble reassembly: decoding the two hex digits of any byte `x` recovers `x`. -/
theorem hex_byte_roundtrip (x : UInt8) :
    (Hex.value (Hex.digit (x >>> 4)) <<< 4) ||| Hex.value (Hex.digit (x &&& 15)) = x := by
  revert x; decide

private theorem hexEncode_body_spec (b : ByteArray) :
    let out := Id.run (forIn b (ByteArray.emptyWithCapacity (b.size * 2))
      (fun (x : UInt8) out => pure (ForInStep.yield ((out.push (Hex.digit (x >>> 4))).push (Hex.digit (x &&& 15))))))
    out.IsValidUTF8 ∧
    out.size = 2 * b.size ∧
    ∀ i, i < b.size →
      out[2 * i]! = Hex.digit (b[i]! >>> 4) ∧
      out[2 * i + 1]! = Hex.digit (b[i]! &&& 15) := by
  let g : UInt8 → ByteArray → ByteArray := fun x out =>
    (out.push (Hex.digit (x >>> 4))).push (Hex.digit (x &&& 15))
  let P : Nat → ByteArray → Prop := fun k out =>
    out.IsValidUTF8 ∧
    out.size = 2 * k ∧
    ∀ i, i < k →
      out[2 * i]! = Hex.digit (b[i]! >>> 4) ∧
      out[2 * i + 1]! = Hex.digit (b[i]! &&& 15)
  exact ba_forIn_yield_ind b g P (ByteArray.emptyWithCapacity (b.size * 2))
    ⟨ByteArray.isValidUTF8_empty, rfl, fun _ h => by omega⟩
    (fun k hk out ⟨hutf, hsize, hget⟩ => by
      have hhi : b[k] >>> 4 < 16 := (by decide : ∀ x : UInt8, x >>> 4 < 16) b[k]
      have hlo : b[k] &&& 15 < 16 := (by decide : ∀ x : UInt8, x &&& 15 < 16) b[k]
      refine ⟨isValidUTF8_push_ascii (isValidUTF8_push_ascii hutf (hex_digit_ascii _ hhi).1)
                (hex_digit_ascii _ hlo).1, ?_, ?_⟩
      · simp [g, ByteArray.size_push, hsize]; omega
      · intro i hi
        by_cases hik : i < k
        · have h1 : 2 * i < (out.push (Hex.digit (b[k] >>> 4))).size := by
            simp [ByteArray.size_push, hsize]; omega
          have h2 : 2 * i < out.size := by omega
          have h3 : 2 * i + 1 < (out.push (Hex.digit (b[k] >>> 4))).size := by
            simp [ByteArray.size_push, hsize]; omega
          have h4 : 2 * i + 1 < out.size := by omega
          simp only [g, ByteArray.getElem!_push_lt _ _ _ h1, ByteArray.getElem!_push_lt _ _ _ h2,
            ByteArray.getElem!_push_lt _ _ _ h3, ByteArray.getElem!_push_lt _ _ _ h4]
          exact hget i hik
        · have heq : i = k := by omega
          subst heq
          have hsz1 : 2 * i < (out.push (Hex.digit (b[i] >>> 4))).size := by
            simp [ByteArray.size_push, hsize]
          have hsz2 : (out.push (Hex.digit (b[i] >>> 4))).size = 2 * i + 1 := by
            simp [ByteArray.size_push, hsize]
          simp only [g]
          constructor
          · rw [ByteArray.getElem!_push_lt _ _ _ hsz1, ← hsize, ByteArray.getElem!_push_eq,
                getElem!_eq_getElem_of_lt hk]
          · rw [← hsz2, ByteArray.getElem!_push_eq, getElem!_eq_getElem_of_lt hk])

/-- `Hex.encode b` always produces a UTF-8 string of exact byte length `2 * b.size`. -/
theorem hex_encode_utf8_size (b : ByteArray) : (Hex.encode b).toUTF8.size = 2 * b.size := by
  have ⟨hutf, hsize, _⟩ := hexEncode_body_spec b
  unfold Hex.encode
  simp only [Id.run_bind, Id.run_pure]
  rw [string_toUTF8_fromUTF8_bang hutf, hsize]

/-- Exact byte-level characterization of `(Hex.encode b).toUTF8`. -/
theorem hex_encode_getElem (b : ByteArray) (i : Nat) (hi : i < b.size) :
    (Hex.encode b).toUTF8[2 * i]! = Hex.digit (b[i]! >>> 4) ∧
    (Hex.encode b).toUTF8[2 * i + 1]! = Hex.digit (b[i]! &&& 15) := by
  have ⟨hutf, _, hget⟩ := hexEncode_body_spec b
  unfold Hex.encode
  simp only [Id.run_bind, Id.run_pure]
  rw [string_toUTF8_fromUTF8_bang hutf]
  exact hget i hi

/-- `Hex.decode s` always produces a `ByteArray` of exact size `s.toUTF8.size / 2`. -/
theorem hex_decode_size (s : String) : (Hex.decode s).size = s.toUTF8.size / 2 := by
  unfold Hex.decode
  simp only [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  let g : ByteArray → Nat → ByteArray := fun out i =>
    out.push ((Hex.value s.toUTF8[2 * i]! <<< 4) ||| Hex.value s.toUTF8[2 * i + 1]!)
  have h := list_foldl_range'_ind g (fun k out => out.size = k) (s.toUTF8.size / 2) 0
    (ByteArray.emptyWithCapacity (s.toUTF8.size / 2)) rfl
    (fun k _ _ acc hacc => by simp [g, ByteArray.size_push, hacc])
  simpa [g] using h

/-- Full hex round-trip theorem: `Hex.decode (Hex.encode b) = b` for every `ByteArray`. -/
theorem hex_decode_encode (b : ByteArray) : Hex.decode (Hex.encode b) = b := by
  have hsz := hex_encode_utf8_size b
  have hget := hex_encode_getElem b
  unfold Hex.decode
  simp only [Id.run_bind, Id.run_pure, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have hdiv : (Hex.encode b).toUTF8.size / 2 = b.size := by omega
  let g : ByteArray → Nat → ByteArray := fun out i =>
    out.push ((Hex.value (Hex.encode b).toUTF8[2 * i]! <<< 4) |||
              Hex.value (Hex.encode b).toUTF8[2 * i + 1]!)
  let P : Nat → ByteArray → Prop := fun k out =>
    out.size = k ∧ ∀ j, j < k → out[j]! = b[j]!
  have hloop := list_foldl_range'_ind g P ((Hex.encode b).toUTF8.size / 2) 0
    (ByteArray.emptyWithCapacity ((Hex.encode b).toUTF8.size / 2))
    ⟨rfl, fun _ h => by omega⟩
    (fun k _ hk acc ⟨haccSz, haccGet⟩ => by
      have hkb : k < b.size := by omega
      refine ⟨by simp [g, ByteArray.size_push, haccSz], ?_⟩
      intro j hj
      by_cases hjk : j < k
      · simp only [g, ByteArray.getElem!_push_lt _ _ _ (by omega : j < acc.size)]
        exact haccGet j hjk
      · have hjeq : j = k := by omega
        subst hjeq
        simp only [g]
        have hpushEq : (acc.push (Hex.value (Hex.encode b).toUTF8[2 * j]! <<< 4 |||
            Hex.value (Hex.encode b).toUTF8[2 * j + 1]!))[j]! =
            (Hex.value (Hex.encode b).toUTF8[2 * j]! <<< 4 |||
             Hex.value (Hex.encode b).toUTF8[2 * j + 1]!) := by
          rw [← haccSz]; exact ByteArray.getElem!_push_eq acc _
        rw [hpushEq]
        have ⟨h0, h1⟩ := hget j hkb
        rw [h0, h1, hex_byte_roundtrip])
  have ⟨hfSz, hfGet⟩ := hloop
  apply byteArray_eq_of_getElem!
  · have h1 : (List.foldl g (ByteArray.emptyWithCapacity ((Hex.encode b).toUTF8.size / 2))
      (List.range' 0 ((Hex.encode b).toUTF8.size / 2) 1)).size = b.size := by
      rw [hfSz]; omega
    exact h1
  · intro i hi
    have hi' : i < 0 + (Hex.encode b).toUTF8.size / 2 := by
      have hcur : (List.foldl g (ByteArray.emptyWithCapacity ((Hex.encode b).toUTF8.size / 2))
        (List.range' 0 ((Hex.encode b).toUTF8.size / 2) 1)).size = 0 + (Hex.encode b).toUTF8.size / 2 := hfSz
      have hi2 : i < (List.foldl g (ByteArray.emptyWithCapacity ((Hex.encode b).toUTF8.size / 2))
        (List.range' 0 ((Hex.encode b).toUTF8.size / 2) 1)).size := hi
      omega
    exact hfGet i hi'

/-- `Hex.encode` is injective on all `ByteArray`s. -/
theorem hex_encode_injective {a b : ByteArray} (h : Hex.encode a = Hex.encode b) : a = b := by
  have := congrArg Hex.decode h
  rwa [hex_decode_encode, hex_decode_encode] at this

-- ============================================================================
-- 2. Encoding.Base58
-- ============================================================================

private def base58FindList (c : UInt8) : UInt64 :=
  Id.run (forIn (List.range' 0 58 1) (58 : UInt64) fun k carry =>
    if Base58.alphabet[k]! == c then pure (ForInStep.yield k.toUInt64) else pure (ForInStep.yield carry))

private theorem base58Find_eq_list (c : UInt8) :
    Id.run (forIn [:58] (58 : UInt64) fun k carry =>
      if Base58.alphabet[k]! == c then pure (ForInStep.yield k.toUInt64) else pure (ForInStep.yield carry)) =
    base58FindList c := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, base58FindList]

private theorem base58FindList_alphabet (i : Fin 58) :
    base58FindList Base58.alphabet[i.val]! = i.val.toUInt64 := by
  revert i; decide

private theorem base58FindList_eq_58_iff (c : UInt8) :
    base58FindList c = 58 ↔ ∀ k : Fin 58, Base58.alphabet[k.val]! ≠ c := by
  revert c; decide

private theorem base58FindList_one : base58FindList 49 = 0 := by decide

/-- Bitcoin Base58 alphabet has exactly 58 characters. -/
theorem base58_alphabet_size : Base58.alphabet.size = 58 := by decide

/-- Every character in the Base58 alphabet is printable ASCII (`< 0x80`). -/
theorem base58_alphabet_ascii (i : Fin 58) : Base58.alphabet[i.val]! < 0x80 := by
  revert i; decide

/-- Base58 excludes visually ambiguous ASCII characters `'0'`, `'O'`, `'I'`, `'l'`. -/
theorem base58_alphabet_no_ambiguous (i : Fin 58) :
    Base58.alphabet[i.val]! ≠ 48 ∧
    Base58.alphabet[i.val]! ≠ 79 ∧
    Base58.alphabet[i.val]! ≠ 73 ∧
    Base58.alphabet[i.val]! ≠ 108 := by
  revert i; decide

/-- All 58 characters of `Base58.alphabet` are pairwise distinct (bijectivity onto its image). -/
theorem base58_alphabet_injective (i j : Fin 58)
    (h : Base58.alphabet[i.val]! = Base58.alphabet[j.val]!) : i = j := by
  have h1 := congrArg base58FindList h
  rw [base58FindList_alphabet i, base58FindList_alphabet j] at h1
  have hnat := congrArg UInt64.toNat h1
  have hi := i.isLt
  have hj := j.isLt
  simp only [Nat.toUInt64, UInt64.toNat_ofNat'] at hnat
  apply Fin.ext
  omega

/-- Index 0 of `Base58.alphabet` is `'1'` (ASCII 49). -/
theorem base58_alphabet_zero : Base58.alphabet[0]! = 49 := by decide

/-- Leading zero-byte preservation: encoding `n` zero bytes yields `n` ASCII `'1'` bytes. -/
theorem base58_encode_zeros (n : Nat) :
    let enc := Base58.encode ⟨Array.replicate n 0⟩
    enc.toUTF8.size = n ∧ ∀ i, i < n → enc.toUTF8[i]! = 49 := by
  let data : ByteArray := ⟨Array.replicate n 0⟩
  have hsz : data.size = n := by simp [data, ByteArray.size]
  have hzero : ∀ i, i < n → data[i]! = 0 := by
    intro i hi
    have hlt : i < data.size := by omega
    rw [getElem!_eq_getElem_of_lt hlt]
    simp [data, ByteArray.getElem_eq_getElem_data]
  have hcount : Id.run (forIn Lean.Loop.mk (0 : Nat)
      (fun _ z => if (decide (z < data.size) && data[z]! == 0) = true
        then pure (ForInStep.yield (z + 1)) else pure (ForInStep.done z))) = n := by
    apply while_ind (fun z => z ≤ n) (fun z => z = n) (fun z => n - z)
    · intro z hz
      by_cases hzn : z < n
      · have h0' : data[z] = 0 := by
          have hlt : z < data.size := by omega
          rw [← getElem!_eq_getElem_of_lt hlt]
          exact hzero z hzn
        have hcond : (decide (z < data.size) && data[z]! == 0) = true := by
          simp [hsz, hzn, h0']
        simp only [hcond, ↓reduceIte, Id.run_pure]
        exact ⟨by omega, by omega⟩
      · have hcond : (decide (z < data.size) && data[z]! == 0) = false := by
          simp [hsz, hzn]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
        omega
    · omega
  let b58EncStep : UInt8 → Array UInt64 → Id (ForInStep (Array UInt64)) :=
    fun byte digits => do
      let r ← forIn [:digits.size] (digits, byte.toUInt64) fun j s =>
        pure (ForInStep.yield (s.1.set! j ((s.1[j]! * 256 + s.2) % 58), (s.1[j]! * 256 + s.2) / 58))
      let r2 ← forIn Lean.Loop.mk (r.1, r.2) fun _ s =>
        if s.2 > 0 then pure (ForInStep.yield (s.1.push (s.2 % 58), s.2 / 58))
        else pure (ForInStep.done (s.1, s.2))
      pure (ForInStep.yield r2.1)
  have hdigits : (Id.run (forIn data (Array.emptyWithCapacity 48 : Array UInt64) b58EncStep)).size = 0 := by
    apply ba_forIn_ind data b58EncStep (fun _ d => d.size = 0) (fun d => d.size = 0)
      (Array.emptyWithCapacity 48) rfl
      (fun k hk d hd => by
        have hbk : data[k] = 0 := by
          have := hzero k (by omega)
          rwa [getElem!_eq_getElem_of_lt hk] at this
        have hw : Id.run (forIn Lean.Loop.mk (d, (0 : UInt8).toUInt64)
            (fun _ s => if s.2 > 0 then pure (ForInStep.yield (s.1.push (s.2 % 58), s.2 / 58))
              else pure (ForInStep.done (s.1, s.2)))) = (d, 0) := by
          change Id.run (Lean.Loop.forIn {} (d, (0 : UInt8).toUInt64) _) = (d, 0)
          rw [Lean.Loop.forIn_eq_of_monadTail]; simp
        have hstep : Id.run (b58EncStep data[k] d) = .yield d := by
          unfold b58EncStep
          simp only [hbk, Id.run_bind, hd, Std.Legacy.Range.forIn_eq_forIn_range',
            Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range',
            List.forIn_nil, Id.run_pure]
          rw [hw]
        rw [hstep]
        exact hd)
      (fun _ h => h)
  let g : ByteArray → Nat → ByteArray := fun o _ => o.push 49
  have hencEq : Base58.encode data = String.fromUTF8! (List.foldl g (ByteArray.emptyWithCapacity n) (List.range' 0 n 1)) := by
    unfold Base58.encode
    simp only [Id.run_bind]
    change String.fromUTF8! (Id.run (forIn [:(Id.run (forIn data (Array.emptyWithCapacity 48) b58EncStep)).size]
        (Id.run (forIn [:(Id.run (forIn Lean.Loop.mk 0 fun _ z =>
            if (decide (z < data.size) && data[z]! == 0) = true then pure (ForInStep.yield (z + 1))
            else pure (ForInStep.done z)))]
          (ByteArray.emptyWithCapacity ((Id.run (forIn Lean.Loop.mk 0 fun _ z =>
            if (decide (z < data.size) && data[z]! == 0) = true then pure (ForInStep.yield (z + 1))
            else pure (ForInStep.done z))) + (Id.run (forIn data (Array.emptyWithCapacity 48) b58EncStep)).size))
          fun _ o => pure (ForInStep.yield (o.push 49))))
        fun i o => pure (ForInStep.yield (o.push Base58.alphabet[(Id.run (forIn data (Array.emptyWithCapacity 48) b58EncStep))[(Id.run (forIn data (Array.emptyWithCapacity 48) b58EncStep)).size - 1 - i]!.toNat]!)))) = _
    rw [hcount, hdigits]
    simp only [Nat.add_zero, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range', List.forIn_pure_yield_eq_foldl,
      List.foldl_nil, Id.run_pure, g]
  let P : Nat → ByteArray → Prop := fun k o =>
    o.IsValidUTF8 ∧ o.size = k ∧ ∀ i, i < k → o[i]! = 49
  have hout := list_foldl_range'_ind g P n 0 (ByteArray.emptyWithCapacity n)
    ⟨ByteArray.isValidUTF8_empty, rfl, fun _ h => by omega⟩
    (fun k _ _ acc ⟨hu, hs, hg⟩ => by
      refine ⟨isValidUTF8_push_ascii hu (by decide), by simp [g, ByteArray.size_push, hs], ?_⟩
      intro i hi
      by_cases hik : i < k
      · simp only [g, ByteArray.getElem!_push_lt _ _ _ (by omega : i < acc.size)]
        exact hg i hik
      · have hieq : i = k := by omega
        subst hieq
        simp only [g, ← hs, ByteArray.getElem!_push_eq])
  have ⟨hu, hs, hg⟩ := hout
  simp only [Nat.zero_add] at hs hg
  have hraw : (String.fromUTF8! (List.foldl g (ByteArray.emptyWithCapacity n) (List.range' 0 n 1))).toUTF8 =
      List.foldl g (ByteArray.emptyWithCapacity n) (List.range' 0 n 1) :=
    string_toUTF8_fromUTF8_bang hu
  change (Base58.encode data).toUTF8.size = n ∧ ∀ i, i < n → (Base58.encode data).toUTF8[i]! = 49
  rw [hencEq, hraw]
  exact ⟨hs, hg⟩

/-- Encoding `ByteArray.empty` produces the empty string `""`. -/
theorem base58_encode_empty : Base58.encode ByteArray.empty = "" := by
  have ⟨hsz, _⟩ := base58_encode_zeros 0
  have hemp : (ByteArray.mk (Array.replicate 0 0)) = ByteArray.empty := rfl
  rw [hemp] at hsz
  have hba : (Base58.encode ByteArray.empty).toUTF8 = ByteArray.empty := by
    apply byteArray_eq_of_getElem!
    · exact hsz
    · intro i hi; omega
  cases h : Base58.encode ByteArray.empty with
  | ofByteArray ba hv =>
    have : ba = ByteArray.empty := by simpa [h, String.toUTF8_eq_toByteArray] using hba
    subst this
    rfl

private theorem replicate_49_validUTF8 (n : Nat) :
    (ByteArray.mk (Array.replicate n 49)).IsValidUTF8 := by
  induction n with
  | zero => exact ByteArray.isValidUTF8_empty
  | succ n ih =>
    have hpush : ByteArray.mk (Array.replicate (n + 1) 49) =
        (ByteArray.mk (Array.replicate n 49)).push 49 := by
      apply Proofs.byteArray_ext
      simp [ByteArray.data_push, Array.replicate_succ]
    rw [hpush]
    exact isValidUTF8_push_ascii ih (by decide)

private def b58DecStep (c : UInt8) (s : Option ByteArray × Array UInt64) :
    Id (ForInStep (Option ByteArray × Array UInt64)) := do
  let carry ← forIn [:58] (58 : UInt64) fun k carry =>
    if Base58.alphabet[k]! == c then pure (ForInStep.yield k.toUInt64) else pure (ForInStep.yield carry)
  if carry == 58 then
    pure (ForInStep.done (some ByteArray.empty, s.2))
  else do
    let r ← forIn [:s.2.size] (s.2, carry) fun j st =>
      let v := st.1[j]! * 58 + st.2
      pure (ForInStep.yield (st.1.set! j (v &&& 0xFF), v >>> 8))
    let r2 ← forIn Lean.Loop.mk (r.1, r.2) fun _ st =>
      if st.2 > 0 then pure (ForInStep.yield (st.1.push (st.2 &&& 0xFF), st.2 >>> 8))
      else pure (ForInStep.done (st.1, st.2))
    pure (ForInStep.yield (none, r2.1))

private theorem base58_decode_eq (text : String) :
    Base58.decode text =
      let chars := text.toUTF8
      let zeros := Id.run (forIn Lean.Loop.mk (0 : Nat) fun _ z =>
        if (decide (z < chars.size) && chars[z]! == 49) = true then pure (ForInStep.yield (z + 1))
        else pure (ForInStep.done z))
      let r := Id.run (forIn chars (none, Array.emptyWithCapacity 40) b58DecStep)
      match r.1 with
      | some v => v
      | none =>
        let out := Id.run (forIn [:zeros] (ByteArray.emptyWithCapacity (zeros + r.2.size))
          fun _ o => pure (ForInStep.yield (o.push 0)))
        Id.run (forIn [:r.2.size] out fun i o => pure (ForInStep.yield (o.push r.2[r.2.size - 1 - i]!.toUInt8))) := by
  unfold Base58.decode
  simp only [Id.run_bind]
  have hfn : (fun (c : UInt8) (__s : Option ByteArray × Array UInt64) => do
      let __s_1 ← forIn [:58] (58 : UInt64) fun k __s =>
        if (Base58.alphabet[k]! == c) = true then pure (ForInStep.yield k.toUInt64) else pure (ForInStep.yield __s)
      if (__s_1 == 58) = true then pure (ForInStep.done (some ByteArray.empty, __s.snd))
      else do
        let __s_2 ← forIn [:__s.snd.size] (__s.snd, __s_1) fun j __s =>
          pure (ForInStep.yield (__s.fst.set! j ((__s.fst[j]! * 58 + __s.snd) &&& 255), (__s.fst[j]! * 58 + __s.snd) >>> 8))
        let __s_3 ← forIn Lean.Loop.mk (__s_2.fst, __s_2.snd) fun _ __s =>
          if __s.snd > 0 then pure (ForInStep.yield (__s.fst.push (__s.snd &&& 255), __s.snd >>> 8))
          else pure (ForInStep.done (__s.fst, __s.snd))
        pure (ForInStep.yield (none, __s_3.fst))) = b58DecStep := by
    funext c s; rfl
  simp only [hfn]
  cases (forIn text.toUTF8 (none, Array.emptyWithCapacity 40) b58DecStep).run.fst <;> simp

/-- Leading `'1'` preservation in `Base58.decode`: `n` `'1'` characters decode to `n` zero bytes. -/
theorem base58_decode_ones (n : Nat) :
    Base58.decode (String.fromUTF8 ⟨Array.replicate n 49⟩ (replicate_49_validUTF8 n)) =
      ⟨Array.replicate n 0⟩ := by
  let raw : ByteArray := ⟨Array.replicate n 49⟩
  have hraw : (String.fromUTF8 raw (replicate_49_validUTF8 n)).toUTF8 = raw := by
    simp [String.toUTF8_eq_toByteArray, String.fromUTF8_eq_ofByteArray]
  have hsz : raw.size = n := by simp [raw, ByteArray.size]
  have hone : ∀ i, i < n → raw[i]! = 49 := by
    intro i hi
    have hlt : i < raw.size := by omega
    rw [getElem!_eq_getElem_of_lt hlt]
    simp [raw, ByteArray.getElem_eq_getElem_data]
  have hcount : Id.run (forIn Lean.Loop.mk (0 : Nat)
      (fun _ z => if (decide (z < raw.size) && raw[z]! == 49) = true
        then pure (ForInStep.yield (z + 1)) else pure (ForInStep.done z))) = n := by
    apply while_ind (fun z => z ≤ n) (fun z => z = n) (fun z => n - z)
    · intro z hz
      by_cases hzn : z < n
      · have h49' : raw[z] = 49 := by
          have hlt : z < raw.size := by omega
          rw [← getElem!_eq_getElem_of_lt hlt]
          exact hone z hzn
        have hcond : (decide (z < raw.size) && raw[z]! == 49) = true := by
          simp [hsz, hzn, h49']
        simp only [hcond, ↓reduceIte, Id.run_pure]
        exact ⟨by omega, by omega⟩
      · have hcond : (decide (z < raw.size) && raw[z]! == 49) = false := by
          simp [hsz, hzn]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
        omega
    · omega
  have hloop : (fun s : Option ByteArray × Array UInt64 => s.1 = none ∧ s.2.size = 0)
      (Id.run (forIn raw (none, Array.emptyWithCapacity 40) b58DecStep)) := by
    apply ba_forIn_ind raw b58DecStep (fun _ s => s.1 = none ∧ s.2.size = 0)
      (fun s => s.1 = none ∧ s.2.size = 0) (none, Array.emptyWithCapacity 40)
      ⟨rfl, rfl⟩
      (fun k hk s ⟨_, hssz⟩ => by
        have hck : raw[k] = 49 := by
          have := hone k (by omega)
          rwa [getElem!_eq_getElem_of_lt hk] at this
        have hfind : Id.run (forIn [:58] (58 : UInt64) fun j carry =>
            if Base58.alphabet[j]! == raw[k] then pure (ForInStep.yield j.toUInt64)
            else pure (ForInStep.yield carry)) = 0 := by
          rw [base58Find_eq_list, hck]; exact base58FindList_one
        have hw : Id.run (forIn Lean.Loop.mk (s.2, (0 : UInt64)) (fun _ st =>
            if st.2 > 0 then pure (ForInStep.yield (st.1.push (st.2 &&& 0xFF), st.2 >>> 8))
            else pure (ForInStep.done (st.1, st.2)))) = (s.2, 0) := by
          change Id.run (Lean.Loop.forIn {} (s.2, (0 : UInt64)) _) = (s.2, 0)
          rw [Lean.Loop.forIn_eq_of_monadTail]; simp
        have hstep : Id.run (b58DecStep raw[k] s) = .yield (none, s.2) := by
          unfold b58DecStep
          simp only [Id.run_bind]
          rw [hfind]
          have hne58 : ((0 : UInt64) == 58) = false := by decide
          simp only [hne58, Bool.false_eq_true, ↓reduceIte, hssz, Std.Legacy.Range.forIn_eq_forIn_range',
            Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range',
            List.forIn_nil]
          change ForInStep.yield (none, (Id.run (forIn Lean.Loop.mk (s.2, (0 : UInt64)) _)).1) = _
          rw [hw]
        rw [hstep]
        exact ⟨rfl, hssz⟩)
      (fun _ h => h)
  rw [base58_decode_eq]
  dsimp only
  rw [hraw, hcount, hloop.1, hloop.2]
  simp only [Nat.add_zero, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range',
    List.forIn_pure_yield_eq_foldl, List.foldl_nil, Id.run_pure]
  have hout := list_foldl_range'_ind (fun (o : ByteArray) _ => o.push 0)
    (fun k o => o = ⟨Array.replicate k 0⟩) n 0 (ByteArray.emptyWithCapacity n) rfl
    (fun k _ _ acc hacc => by
      rw [hacc]
      apply Proofs.byteArray_ext
      simp [ByteArray.data_push, Array.replicate_succ])
  simpa only [Nat.zero_add] using hout

/-- Decoding the empty string yields `ByteArray.empty`. -/
theorem base58_decode_empty : Base58.decode "" = ByteArray.empty := by
  have h := base58_decode_ones 0
  have hs : String.fromUTF8 ⟨Array.replicate 0 49⟩ (replicate_49_validUTF8 0) = "" := by
    simp [String.fromUTF8_eq_ofByteArray]; rfl
  rwa [hs] at h

/-- Invalid character rejection: if `text` contains any byte outside `Base58.alphabet`,
`Base58.decode text = ByteArray.empty`. -/
theorem base58_decode_rejects_invalid (text : String)
    (hbad : ∃ i, i < text.toUTF8.size ∧ ∀ k : Fin 58, Base58.alphabet[k.val]! ≠ text.toUTF8[i]!) :
    Base58.decode text = ByteArray.empty := by
  obtain ⟨badIdx, hbadLt, hbadChar⟩ := hbad
  let chars := text.toUTF8
  have hcharsSz : chars.size = text.toUTF8.size := rfl
  have hloop : (Id.run (forIn chars (none, Array.emptyWithCapacity 40) b58DecStep)).1 =
      some ByteArray.empty := by
    apply ba_forIn_ind chars b58DecStep (fun k _ => k ≤ badIdx)
      (fun s => s.1 = some ByteArray.empty) (none, Array.emptyWithCapacity 40)
      (Nat.zero_le _)
      (fun k hk s hkLe => by
        unfold b58DecStep
        simp only [Id.run_bind]
        rw [base58Find_eq_list chars[k]]
        by_cases hkeq : k = badIdx
        · subst hkeq
          have h58 : base58FindList chars[k] = 58 := by
            rw [base58FindList_eq_58_iff]
            intro j
            have := hbadChar j
            rwa [getElem!_eq_getElem_of_lt hk] at this
          simp [h58]
        · have hlt : k + 1 ≤ badIdx := by omega
          by_cases hc : (base58FindList chars[k] == 58) = true
          · simp [hc]
          · simp [hc, hlt])
      (fun _ h => by omega)
  rw [base58_decode_eq]
  dsimp only
  change (match (Id.run (forIn chars (none, Array.emptyWithCapacity 40) b58DecStep)).1 with
    | some v => v | none => _) = ByteArray.empty
  rw [hloop]

-- ============================================================================
-- 3. Encoding.Base64
-- ============================================================================

/-- Standard RFC 4648 Base64 alphabet has exactly 64 characters. -/
theorem base64_alphabet_size : Base64.alphabet.size = 64 := by decide

/-- Every character in `Base64.alphabet` is ASCII (`< 0x80`). -/
theorem base64_alphabet_ascii (i : Fin 64) : Base64.alphabet[i.val]! < 0x80 := by
  revert i; decide

/-- No character in `Base64.alphabet` is `'='` (61) or ignored whitespace (`\n`, `\r`, `' '`). -/
theorem base64_alphabet_not_ignored (i : Fin 64) :
    let c := Base64.alphabet[i.val]!
    c ≠ 61 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 := by
  revert i; decide

/-- Exact 6-bit bijection: `Base64.value Base64.alphabet[i]! = i` for all `i < 64`. -/
theorem base64_value_alphabet (i : Fin 64) : Base64.value Base64.alphabet[i.val]! = i.val := by
  revert i; decide

/-- `Base64.alphabet` is strictly injective on `0..63`. -/
theorem base64_alphabet_injective (i j : Fin 64)
    (h : Base64.alphabet[i.val]! = Base64.alphabet[j.val]!) : i = j := by
  have hv := congrArg Base64.value h
  rw [base64_value_alphabet i, base64_value_alphabet j] at hv
  exact Fin.ext hv

/-- `Base64.value` accepts URL-safe `'-'` (62) and `'_'` (63), rejects `'='` (64), and is always `≤ 64`. -/
theorem base64_value_url_and_bounds (c : UInt8) :
    Base64.value 45 = 62 ∧ Base64.value 95 = 63 ∧ Base64.value 61 = 64 ∧ Base64.value c ≤ 64 := by
  revert c; decide

private def base64DecStep (c : UInt8) (st : Option ByteArray × ByteArray × Nat × Nat) :
    Id (ForInStep (Option ByteArray × ByteArray × Nat × Nat)) :=
  if (!(c == 61 || c == 10 || c == 13 || c == 32)) = true then
    let v := Base64.value c
    if (v == 64) = true then pure (ForInStep.done (some ByteArray.empty, st.2.1, st.2.2.1, st.2.2.2))
    else
      let acc' := (st.2.2.1 * 64 + v) % 16777216
      let bits' := st.2.2.2 + 6
      if bits' ≥ 8 then
        let bits'' := bits' - 8
        let out' := st.2.1.push ((acc' / (if (bits'' == 0) = true then 1 else if (bits'' == 2) = true then 4 else 16)) % 256).toUInt8
        pure (ForInStep.yield (none, out', acc', bits''))
      else pure (ForInStep.yield (none, st.2.1, acc', bits'))
  else pure (ForInStep.yield (none, st.2.1, st.2.2.1, st.2.2.2))

private theorem base64DecStep_done (c : UInt8) (st r : Option ByteArray × ByteArray × Nat × Nat)
    (h : Id.run (base64DecStep c st) = .done r) : r.1.isSome = true := by
  unfold base64DecStep at h
  by_cases h1 : (!(c == 61 || c == 10 || c == 13 || c == 32)) = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : (Base64.value c == 64) = true
    · simp only [h2, ↓reduceIte] at h
      injection h with heq; rw [← heq]; rfl
    · simp only [h2] at h
      by_cases h3 : st.2.2.2 + 6 ≥ 8 <;> simp [h3] at h
  · simp [h1] at h

private theorem base64DecStep_yield (c : UInt8) (st r : Option ByteArray × ByteArray × Nat × Nat)
    (h : Id.run (base64DecStep c st) = .yield r) : r.1 = none := by
  unfold base64DecStep at h
  by_cases h1 : (!(c == 61 || c == 10 || c == 13 || c == 32)) = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : (Base64.value c == 64) = true
    · simp [h2] at h
    · simp only [h2] at h
      by_cases h3 : st.2.2.2 + 6 ≥ 8
      · simp only [h3, ↓reduceIte] at h
        injection h with heq; rw [← heq]
      · simp only [h3, ↓reduceIte] at h
        injection h with heq; rw [← heq]
  · simp only [h1] at h
    injection h with heq; rw [← heq]

private theorem base64DecStep_alpha_0 (i : Fin 64) (out : ByteArray) (acc : Nat) :
    Id.run (base64DecStep Base64.alphabet[i.val]! (none, out, acc, 0)) =
      .yield (none, out, (acc * 64 + i.val) % 16777216, 6) := by
  have hni := base64_alphabet_not_ignored i
  have hv := base64_value_alphabet i
  have hb : (!(Base64.alphabet[i.val]! == 61 || Base64.alphabet[i.val]! == 10 ||
      Base64.alphabet[i.val]! == 13 || Base64.alphabet[i.val]! == 32)) = true := by
    simp [hni.1, hni.2.1, hni.2.2.1, hni.2.2.2]
  have hne : (i.val == 64) = false := by simp; omega
  simp [base64DecStep, hb, hv, hne]

private theorem base64DecStep_alpha_6 (i : Fin 64) (out : ByteArray) (acc : Nat) :
    Id.run (base64DecStep Base64.alphabet[i.val]! (none, out, acc, 6)) =
      let acc' := (acc * 64 + i.val) % 16777216
      .yield (none, out.push ((acc' / 16) % 256).toUInt8, acc', 4) := by
  have hni := base64_alphabet_not_ignored i
  have hv := base64_value_alphabet i
  have hb : (!(Base64.alphabet[i.val]! == 61 || Base64.alphabet[i.val]! == 10 ||
      Base64.alphabet[i.val]! == 13 || Base64.alphabet[i.val]! == 32)) = true := by
    simp [hni.1, hni.2.1, hni.2.2.1, hni.2.2.2]
  have hne : (i.val == 64) = false := by simp; omega
  simp [base64DecStep, hb, hv, hne]

private theorem base64DecStep_alpha_4 (i : Fin 64) (out : ByteArray) (acc : Nat) :
    Id.run (base64DecStep Base64.alphabet[i.val]! (none, out, acc, 4)) =
      let acc' := (acc * 64 + i.val) % 16777216
      .yield (none, out.push ((acc' / 4) % 256).toUInt8, acc', 2) := by
  have hni := base64_alphabet_not_ignored i
  have hv := base64_value_alphabet i
  have hb : (!(Base64.alphabet[i.val]! == 61 || Base64.alphabet[i.val]! == 10 ||
      Base64.alphabet[i.val]! == 13 || Base64.alphabet[i.val]! == 32)) = true := by
    simp [hni.1, hni.2.1, hni.2.2.1, hni.2.2.2]
  have hne : (i.val == 64) = false := by simp; omega
  simp [base64DecStep, hb, hv, hne]

private theorem base64DecStep_alpha_2 (i : Fin 64) (out : ByteArray) (acc : Nat) :
    Id.run (base64DecStep Base64.alphabet[i.val]! (none, out, acc, 2)) =
      let acc' := (acc * 64 + i.val) % 16777216
      .yield (none, out.push (acc' % 256).toUInt8, acc', 0) := by
  have hni := base64_alphabet_not_ignored i
  have hv := base64_value_alphabet i
  have hb : (!(Base64.alphabet[i.val]! == 61 || Base64.alphabet[i.val]! == 10 ||
      Base64.alphabet[i.val]! == 13 || Base64.alphabet[i.val]! == 32)) = true := by
    simp [hni.1, hni.2.1, hni.2.2.1, hni.2.2.2]
  have hne : (i.val == 64) = false := by simp; omega
  simp [base64DecStep, hb, hv, hne]

private theorem base64DecStep_pad (out : ByteArray) (acc bits : Nat) :
    Id.run (base64DecStep 61 (none, out, acc, bits)) = .yield (none, out, acc, bits) := by
  simp [base64DecStep]

private theorem ba_emptyWithCapacity_size (n : Nat) : (ByteArray.emptyWithCapacity n).size = 0 := by
  simp only [ByteArray.emptyWithCapacity, ByteArray.size]
  rfl

private theorem base64_encode_body_spec (b : ByteArray) :
    let raw := (Id.run (forIn Lean.Loop.mk (ByteArray.emptyWithCapacity ((b.size + 2) / 3 * 4), 0)
      fun _ s =>
        if s.2 < b.size then
          let have_ := b.size - s.2
          let x := b[s.2]!.toNat
          let y := if have_ > 1 then b[s.2 + 1]!.toNat else 0
          let z := if have_ > 2 then b[s.2 + 2]!.toNat else 0
          let out := (((s.1.push Base64.alphabet[x / 4]!).push
            Base64.alphabet[(x % 4) * 16 + y / 16]!).push
            (if have_ > 1 then Base64.alphabet[(y % 16) * 4 + z / 64]! else 61)).push
            (if have_ > 2 then Base64.alphabet[z % 64]! else 61)
          pure (ForInStep.yield (out, s.2 + 3))
        else pure (ForInStep.done s))).1
    raw.IsValidUTF8 ∧
    raw.size = (b.size + 2) / 3 * 4 ∧
    (∀ initOut : ByteArray, initOut.size = 0 →
      ∃ acc1 bits1,
        Id.run (forIn raw (none, initOut, 0, 0) base64DecStep) = (none, b, acc1, bits1)) := by
  let P : ByteArray × Nat → Prop := fun s =>
    s.1.IsValidUTF8 ∧
    s.2 % 3 = 0 ∧
    (s.2 < b.size → s.1.size = s.2 / 3 * 4) ∧
    (s.2 ≥ b.size → s.1.size = (b.size + 2) / 3 * 4) ∧
    ∀ initOut : ByteArray, initOut.size = 0 →
      ∃ decOut acc1 bits1,
        Id.run (forIn s.1 (none, initOut, 0, 0) base64DecStep) = (none, decOut, acc1, bits1) ∧
        (s.2 < b.size → bits1 = 0) ∧
        decOut.size = min s.2 b.size ∧
        ∀ j, j < min s.2 b.size → decOut[j]! = b[j]!
  let Q : ByteArray × Nat → Prop := fun s =>
    s.1.IsValidUTF8 ∧
    s.1.size = (b.size + 2) / 3 * 4 ∧
    ∀ initOut : ByteArray, initOut.size = 0 →
      ∃ acc1 bits1,
        Id.run (forIn s.1 (none, initOut, 0, 0) base64DecStep) = (none, b, acc1, bits1)
  have hmain : Q (Id.run (forIn Lean.Loop.mk (ByteArray.emptyWithCapacity ((b.size + 2) / 3 * 4), 0)
      fun _ s =>
        if s.2 < b.size then
          let have_ := b.size - s.2
          let x := b[s.2]!.toNat
          let y := if have_ > 1 then b[s.2 + 1]!.toNat else 0
          let z := if have_ > 2 then b[s.2 + 2]!.toNat else 0
          let out := (((s.1.push Base64.alphabet[x / 4]!).push
            Base64.alphabet[(x % 4) * 16 + y / 16]!).push
            (if have_ > 1 then Base64.alphabet[(y % 16) * 4 + z / 64]! else 61)).push
            (if have_ > 2 then Base64.alphabet[z % 64]! else 61)
          pure (ForInStep.yield (out, s.2 + 3))
        else pure (ForInStep.done s))) := by
    apply while_ind P Q (fun s => b.size - s.2)
    · intro ⟨raw, i⟩ ⟨hutf, hmod, hltSz, hgeSz, hdec⟩
      by_cases hi : i < b.size
      · simp only [hi, ↓reduceIte, Id.run_pure]
        have hxlt := b[i]!.toNat_lt
        have hylt : (if b.size - i > 1 then b[i + 1]!.toNat else 0) < 256 := by
          split
          · exact b[i + 1]!.toNat_lt
          · omega
        have hzlt : (if b.size - i > 2 then b[i + 2]!.toNat else 0) < 256 := by
          split
          · exact b[i + 2]!.toNat_lt
          · omega
        let x := b[i]!.toNat
        let y := if b.size - i > 1 then b[i + 1]!.toNat else 0
        let z := if b.size - i > 2 then b[i + 2]!.toNat else 0
        let c0 := Base64.alphabet[x / 4]!
        let c1 := Base64.alphabet[(x % 4) * 16 + y / 16]!
        let c2 := if b.size - i > 1 then Base64.alphabet[(y % 16) * 4 + z / 64]! else 61
        let c3 := if b.size - i > 2 then Base64.alphabet[z % 64]! else 61
        have hc0 : c0 < 0x80 := base64_alphabet_ascii ⟨x / 4, by omega⟩
        have hc1 : c1 < 0x80 := base64_alphabet_ascii ⟨(x % 4) * 16 + y / 16, by omega⟩
        have hc2 : c2 < 0x80 := by
          dsimp [c2]; split
          · exact base64_alphabet_ascii ⟨(y % 16) * 4 + z / 64, by omega⟩
          · decide
        have hc3 : c3 < 0x80 := by
          dsimp [c3]; split
          · exact base64_alphabet_ascii ⟨z % 64, by omega⟩
          · decide
        have hutf' : ((((raw.push c0).push c1).push c2).push c3).IsValidUTF8 :=
          isValidUTF8_push_ascii (isValidUTF8_push_ascii (isValidUTF8_push_ascii
            (isValidUTF8_push_ascii hutf hc0) hc1) hc2) hc3
        have hszRaw : raw.size = i / 3 * 4 := hltSz hi
        have hsz' : ((((raw.push c0).push c1).push c2).push c3).size = i / 3 * 4 + 4 := by
          simp [ByteArray.size_push, hszRaw]
        refine ⟨⟨hutf', by omega, ?_, ?_, ?_⟩, by omega⟩
        · intro _; rw [hsz']; omega
        · intro hge; rw [hsz']; omega
        · intro initOut hinitSz
          obtain ⟨decOut, acc1, bits1, hfor, hbits, hdecSz, hdecGet⟩ := hdec initOut hinitSz
          have hbits0 : bits1 = 0 := hbits hi
          subst hbits0
          have hdecSzEq : decOut.size = i := by omega
          have hst0 := base64DecStep_alpha_0 ⟨x / 4, by omega⟩ decOut acc1
          have h1 := ba_forIn_push_opt base64DecStep base64DecStep_done base64DecStep_yield raw c0
            (none, initOut, 0, 0) (none, decOut, acc1, 0) rfl hfor rfl
          rw [hst0] at h1
          let a1 := (acc1 * 64 + x / 4) % 16777216
          have hst1 := base64DecStep_alpha_6 ⟨(x % 4) * 16 + y / 16, by omega⟩ decOut a1
          have h2 := ba_forIn_push_opt base64DecStep base64DecStep_done base64DecStep_yield (raw.push c0) c1
            (none, initOut, 0, 0) (none, decOut, a1, 6) rfl h1 rfl
          rw [hst1] at h2
          let a2 := (a1 * 64 + ((x % 4) * 16 + y / 16)) % 16777216
          have hxEq : ((a2 / 16) % 256).toUInt8 = b[i]! := by
            apply UInt8.toNat_inj.mp
            simp only [Nat.toUInt8, UInt8.toNat_ofNat', a2, a1]
            omega
          have h2' : Id.run (forIn ((raw.push c0).push c1) (none, initOut, 0, 0) base64DecStep) =
              (none, decOut.push b[i]!, a2, 4) := by
            rw [← hxEq]; exact h2
          by_cases hgt2 : b.size - i > 2
          · have hgt1 : b.size - i > 1 := by omega
            have hyEqVal : y = b[i + 1]!.toNat := by simp [y, hgt1]
            have hzEqVal : z = b[i + 2]!.toNat := by simp [z, hgt2]
            have hc2eq : c2 = Base64.alphabet[(y % 16) * 4 + z / 64]! := by simp [c2, hgt1]
            have hc3eq : c3 = Base64.alphabet[z % 64]! := by simp [c3, hgt2]
            have h3 := ba_forIn_push_opt base64DecStep base64DecStep_done base64DecStep_yield
              ((raw.push c0).push c1) c2 (none, initOut, 0, 0) (none, decOut.push b[i]!, a2, 4) rfl h2' rfl
            rw [hc2eq, base64DecStep_alpha_4 ⟨(y % 16) * 4 + z / 64, by omega⟩] at h3
            let a3 := (a2 * 64 + ((y % 16) * 4 + z / 64)) % 16777216
            have hyEq : ((a3 / 4) % 256).toUInt8 = b[i + 1]! := by
              apply UInt8.toNat_inj.mp
              simp only [Nat.toUInt8, UInt8.toNat_ofNat', a3, a2]
              omega
            have h3' : Id.run (forIn (((raw.push c0).push c1).push c2) (none, initOut, 0, 0) base64DecStep) =
                (none, (decOut.push b[i]!).push b[i + 1]!, a3, 2) := by
              rw [← hyEq]; simpa only [hc2eq] using h3
            have h4 := ba_forIn_push_opt base64DecStep base64DecStep_done base64DecStep_yield
              (((raw.push c0).push c1).push c2) c3
              (none, initOut, 0, 0) (none, (decOut.push b[i]!).push b[i + 1]!, a3, 2) rfl h3' rfl
            rw [hc3eq, base64DecStep_alpha_2 ⟨z % 64, by omega⟩] at h4
            let a4 := (a3 * 64 + z % 64) % 16777216
            have hzEq : (a4 % 256).toUInt8 = b[i + 2]! := by
              apply UInt8.toNat_inj.mp
              simp only [Nat.toUInt8, UInt8.toNat_ofNat', a4, a3]
              omega
            have h4' : Id.run (forIn ((((raw.push c0).push c1).push c2).push c3) (none, initOut, 0, 0) base64DecStep) =
                (none, ((decOut.push b[i]!).push b[i + 1]!).push b[i + 2]!, a4, 0) := by
              rw [← hzEq]; simpa only [hc3eq] using h4
            refine ⟨((decOut.push b[i]!).push b[i + 1]!).push b[i + 2]!, a4, 0, h4', fun _ => rfl, ?_, ?_⟩
            · simp [ByteArray.size_push, hdecSzEq]; omega
            · intro j hj
              by_cases hji : j < i
              · rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hdecSzEq]; omega),
                    ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hdecSzEq]; omega),
                    ByteArray.getElem!_push_lt _ _ _ (by omega : j < decOut.size)]
                exact hdecGet j (by omega)
              · by_cases hji1 : j = i
                · subst hji1
                  rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hdecSzEq]; omega),
                      ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hdecSzEq]),
                      ← hdecSzEq, ByteArray.getElem!_push_eq]
                · by_cases hji2 : j = i + 1
                  · subst hji2
                    have hs1 : (decOut.push b[i]!).size = i + 1 := by simp [ByteArray.size_push, hdecSzEq]
                    rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hs1]),
                        ← hs1, ByteArray.getElem!_push_eq]
                  · have hji3 : j = i + 2 := by omega
                    subst hji3
                    have hs2 : ((decOut.push b[i]!).push b[i + 1]!).size = i + 2 := by
                      simp [ByteArray.size_push, hdecSzEq]
                    rw [← hs2, ByteArray.getElem!_push_eq]
          · by_cases hgt1 : b.size - i > 1
            · have hyEqVal : y = b[i + 1]!.toNat := by simp [y, hgt1]
              have hzEqVal : z = 0 := by simp [z, hgt2]
              have hc2eq : c2 = Base64.alphabet[(y % 16) * 4 + z / 64]! := by simp [c2, hgt1]
              have hc3eq : c3 = 61 := by simp [c3, hgt2]
              have h3 := ba_forIn_push_opt base64DecStep base64DecStep_done base64DecStep_yield
                ((raw.push c0).push c1) c2 (none, initOut, 0, 0) (none, decOut.push b[i]!, a2, 4) rfl h2' rfl
              rw [hc2eq, base64DecStep_alpha_4 ⟨(y % 16) * 4 + z / 64, by omega⟩] at h3
              let a3 := (a2 * 64 + ((y % 16) * 4 + z / 64)) % 16777216
              have hyEq : ((a3 / 4) % 256).toUInt8 = b[i + 1]! := by
                apply UInt8.toNat_inj.mp
                simp only [Nat.toUInt8, UInt8.toNat_ofNat', a3, a2]
                omega
              have h3' : Id.run (forIn (((raw.push c0).push c1).push c2) (none, initOut, 0, 0) base64DecStep) =
                  (none, (decOut.push b[i]!).push b[i + 1]!, a3, 2) := by
                rw [← hyEq]; simpa only [hc2eq] using h3
              have h4 := ba_forIn_push_opt base64DecStep base64DecStep_done base64DecStep_yield
                (((raw.push c0).push c1).push c2) c3
                (none, initOut, 0, 0) (none, (decOut.push b[i]!).push b[i + 1]!, a3, 2) rfl h3' rfl
              rw [hc3eq, base64DecStep_pad] at h4
              have h4' : Id.run (forIn ((((raw.push c0).push c1).push c2).push c3) (none, initOut, 0, 0) base64DecStep) =
                  (none, (decOut.push b[i]!).push b[i + 1]!, a3, 2) := by
                simpa only [hc3eq] using h4
              refine ⟨(decOut.push b[i]!).push b[i + 1]!, a3, 2, h4', fun h => by omega, ?_, ?_⟩
              · simp [ByteArray.size_push, hdecSzEq]; omega
              · intro j hj
                by_cases hji : j < i
                · rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hdecSzEq]; omega),
                      ByteArray.getElem!_push_lt _ _ _ (by omega : j < decOut.size)]
                  exact hdecGet j (by omega)
                · by_cases hji1 : j = i
                  · subst hji1
                    rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hdecSzEq]),
                        ← hdecSzEq, ByteArray.getElem!_push_eq]
                  · have hji2 : j = i + 1 := by omega
                    subst hji2
                    have hs1 : (decOut.push b[i]!).size = i + 1 := by simp [ByteArray.size_push, hdecSzEq]
                    rw [← hs1, ByteArray.getElem!_push_eq]
            · have hc2eq : c2 = 61 := by simp [c2, hgt1]
              have hc3eq : c3 = 61 := by simp [c3, hgt2]
              have h3 := ba_forIn_push_opt base64DecStep base64DecStep_done base64DecStep_yield
                ((raw.push c0).push c1) c2 (none, initOut, 0, 0) (none, decOut.push b[i]!, a2, 4) rfl h2' rfl
              rw [hc2eq, base64DecStep_pad] at h3
              have h3' : Id.run (forIn (((raw.push c0).push c1).push c2) (none, initOut, 0, 0) base64DecStep) =
                  (none, decOut.push b[i]!, a2, 4) := by
                simpa only [hc2eq] using h3
              have h4 := ba_forIn_push_opt base64DecStep base64DecStep_done base64DecStep_yield
                (((raw.push c0).push c1).push c2) c3
                (none, initOut, 0, 0) (none, decOut.push b[i]!, a2, 4) rfl h3' rfl
              rw [hc3eq, base64DecStep_pad] at h4
              have h4' : Id.run (forIn ((((raw.push c0).push c1).push c2).push c3) (none, initOut, 0, 0) base64DecStep) =
                  (none, decOut.push b[i]!, a2, 4) := by
                simpa only [hc3eq] using h4
              refine ⟨decOut.push b[i]!, a2, 4, h4', fun h => by omega, ?_, ?_⟩
              · simp [ByteArray.size_push, hdecSzEq]; omega
              · intro j hj
                by_cases hji : j < i
                · rw [ByteArray.getElem!_push_lt _ _ _ (by omega : j < decOut.size)]
                  exact hdecGet j (by omega)
                · have hji1 : j = i := by omega
                  subst hji1
                  rw [← hdecSzEq, ByteArray.getElem!_push_eq]
      · simp only [hi, ↓reduceIte, Id.run_pure]
        have hge : i ≥ b.size := by omega
        refine ⟨hutf, hgeSz hge, ?_⟩
        intro initOut hinitSz
        obtain ⟨decOut, acc1, bits1, hfor, _, hdecSz, hdecGet⟩ := hdec initOut hinitSz
        have hmin : min i b.size = b.size := by omega
        rw [hmin] at hdecSz hdecGet
        have heq : decOut = b := byteArray_eq_of_getElem! hdecSz (fun j hj => hdecGet j (hdecSz ▸ hj))
        rw [heq] at hfor
        exact ⟨acc1, bits1, hfor⟩
    · refine ⟨ByteArray.isValidUTF8_empty, rfl, fun _ => by dsimp only; rw [ba_emptyWithCapacity_size], fun h => ?_, ?_⟩
      · have h0 : b.size = 0 := by omega
        rw [h0, ba_emptyWithCapacity_size]
      · intro initOut hinitSz
        refine ⟨initOut, 0, 0, ?_, fun _ => rfl, by simpa using hinitSz, fun _ h => by omega⟩
        change Id.run (ByteArray.forIn.loop (ByteArray.emptyWithCapacity ((b.size + 2) / 3 * 4)) base64DecStep 0 (Nat.le_refl _) _) = _
        exact ba_forIn_loop_zero _ _ _ _
  exact hmain

private theorem base64_decode_eq (text : String) :
    Base64.decode text =
      let raw := text.toUTF8
      let r := Id.run (forIn raw (none, ByteArray.emptyWithCapacity (raw.size / 4 * 3 + 3), 0, 0) base64DecStep)
      match r.1 with
      | some v => v
      | none => r.2.1 := by
  unfold Base64.decode
  simp only [Id.run_bind]
  have hfn : (fun (c : UInt8) (__s : Option ByteArray × ByteArray × Nat × Nat) =>
      if (!(c == 61 || c == 10 || c == 13 || c == 32)) = true then
        if (Base64.value c == 64) = true then
          pure (ForInStep.done (some ByteArray.empty, __s.snd.fst, __s.snd.snd.fst, __s.snd.snd.snd))
        else if __s.snd.snd.snd + 6 ≥ 8 then
          pure (ForInStep.yield (none,
            __s.snd.fst.push (((__s.snd.snd.fst * 64 + Base64.value c) % 16777216 /
              if (__s.snd.snd.snd + 6 - 8 == 0) = true then 1 else if (__s.snd.snd.snd + 6 - 8 == 2) = true then 4 else 16) % 256).toUInt8,
            (__s.snd.snd.fst * 64 + Base64.value c) % 16777216, __s.snd.snd.snd + 6 - 8))
        else pure (ForInStep.yield (none, __s.snd.fst, (__s.snd.snd.fst * 64 + Base64.value c) % 16777216, __s.snd.snd.snd + 6))
      else pure (ForInStep.yield (none, __s.snd.fst, __s.snd.snd.fst, __s.snd.snd.snd))) = base64DecStep := by
    funext c st; rfl
  simp only [hfn]
  cases (forIn text.toUTF8 (none, ByteArray.emptyWithCapacity (text.toUTF8.size / 4 * 3 + 3), 0, 0) base64DecStep).run.fst <;> rfl

/-- `Base64.encode b` always produces a UTF-8 string of exact padded length `((b.size + 2) / 3) * 4`. -/
theorem base64_encode_size (b : ByteArray) :
    (Base64.encode b).toUTF8.size = (b.size + 2) / 3 * 4 := by
  have ⟨hutf, hsz, _⟩ := base64_encode_body_spec b
  unfold Base64.encode
  simp only [Id.run_bind, Id.run_pure]
  rw [string_toUTF8_fromUTF8_bang hutf, hsz]

/-- Full Base64 round-trip theorem: `Base64.decode (Base64.encode b) = b` for every `ByteArray`. -/
theorem base64_decode_encode (b : ByteArray) : Base64.decode (Base64.encode b) = b := by
  have ⟨hutf, _, hdec⟩ := base64_encode_body_spec b
  let raw := (Id.run (forIn Lean.Loop.mk (ByteArray.emptyWithCapacity ((b.size + 2) / 3 * 4), 0)
    fun _ s =>
      if s.2 < b.size then
        let have_ := b.size - s.2
        let x := b[s.2]!.toNat
        let y := if have_ > 1 then b[s.2 + 1]!.toNat else 0
        let z := if have_ > 2 then b[s.2 + 2]!.toNat else 0
        let out := (((s.1.push Base64.alphabet[x / 4]!).push
          Base64.alphabet[(x % 4) * 16 + y / 16]!).push
          (if have_ > 1 then Base64.alphabet[(y % 16) * 4 + z / 64]! else 61)).push
          (if have_ > 2 then Base64.alphabet[z % 64]! else 61)
        pure (ForInStep.yield (out, s.2 + 3))
      else pure (ForInStep.done s))).1
  have hraw : (Base64.encode b).toUTF8 = raw := by
    unfold Base64.encode
    simp only [Id.run_bind, Id.run_pure]
    exact string_toUTF8_fromUTF8_bang hutf
  rw [base64_decode_eq]
  simp only [hraw]
  obtain ⟨acc1, bits1, hfor⟩ := hdec (ByteArray.emptyWithCapacity (raw.size / 4 * 3 + 3)) rfl
  rw [hfor]

/-- `Base64.encode` is injective on all `ByteArray`s. -/
theorem base64_encode_injective {a b : ByteArray} (h : Base64.encode a = Base64.encode b) : a = b := by
  have := congrArg Base64.decode h
  rwa [base64_decode_encode, base64_decode_encode] at this

/-- Invalid character rejection: any non-ignored byte with `Base64.value c = 64` causes
`Base64.decode` to return `ByteArray.empty`. -/
theorem base64_decode_rejects_invalid (text : String)
    (hbad : ∃ i, i < text.toUTF8.size ∧
      let c := text.toUTF8[i]!
      c ≠ 61 ∧ c ≠ 10 ∧ c ≠ 13 ∧ c ≠ 32 ∧ Base64.value c = 64) :
    Base64.decode text = ByteArray.empty := by
  obtain ⟨badIdx, hbadLt, hne1, hne2, hne3, hne4, hv64⟩ := hbad
  let raw := text.toUTF8
  have hrawSz : raw.size = text.toUTF8.size := rfl
  have hloop : (Id.run (forIn raw (none, ByteArray.emptyWithCapacity (raw.size / 4 * 3 + 3), 0, 0)
      base64DecStep)).1 = some ByteArray.empty := by
    apply ba_forIn_ind raw base64DecStep
      (fun k _ => k ≤ badIdx)
      (fun s => s.1 = some ByteArray.empty)
      (none, ByteArray.emptyWithCapacity (raw.size / 4 * 3 + 3), 0, 0)
      (Nat.zero_le _)
      (fun k hk s hkLe => by
        by_cases hkeq : k = badIdx
        · subst hkeq
          rw [getElem!_eq_getElem_of_lt hk] at hne1 hne2 hne3 hne4 hv64
          have hni : (!(raw[k] == 61 || raw[k] == 10 || raw[k] == 13 || raw[k] == 32)) = true := by
            simp [hne1, hne2, hne3, hne4]
          simp [base64DecStep, hni, hv64]
        · have hlt : k + 1 ≤ badIdx := by omega
          cases hst : Id.run (base64DecStep raw[k] s) with
          | done r =>
            unfold base64DecStep at hst
            by_cases h1 : (!(raw[k] == 61 || raw[k] == 10 || raw[k] == 13 || raw[k] == 32)) = true
            · simp only [h1, ↓reduceIte] at hst
              by_cases h2 : (Base64.value raw[k] == 64) = true
              · simp only [h2, ↓reduceIte] at hst
                injection hst with heq; rw [← heq]
              · simp only [h2] at hst
                by_cases h3 : s.2.2.2 + 6 ≥ 8 <;> simp [h3] at hst
            · simp [h1] at hst
          | yield r => exact hlt)
      (fun _ h => by omega)
  rw [base64_decode_eq]
  dsimp only
  change (match (Id.run (forIn raw (none, ByteArray.emptyWithCapacity (raw.size / 4 * 3 + 3), 0, 0) base64DecStep)).1 with
    | some v => v | none => _) = ByteArray.empty
  rw [hloop]

-- ============================================================================
-- 4. Encoding.JwtBase64
-- ============================================================================

/-- URL-safe Base64 alphabet has exactly 64 characters. -/
theorem jwtBase64_alphabetUrl_size : JwtBase64.alphabetUrl.size = 64 := by decide

/-- Exact 6-bit bijection for URL-safe Base64: `JwtBase64.value JwtBase64.alphabetUrl[i]! true = i`. -/
theorem jwtBase64_value_alphabetUrl (i : Fin 64) :
    JwtBase64.value JwtBase64.alphabetUrl[i.val]! true = i.val := by
  revert i; decide

/-- `JwtBase64.alphabetUrl` is strictly injective on `0..63`. -/
theorem jwtBase64_alphabetUrl_injective (i j : Fin 64)
    (h : JwtBase64.alphabetUrl[i.val]! = JwtBase64.alphabetUrl[j.val]!) : i = j := by
  have hv := congrArg (fun c => JwtBase64.value c true) h
  rw [jwtBase64_value_alphabetUrl i, jwtBase64_value_alphabetUrl j] at hv
  exact Fin.ext hv

/-- Standard and URL-safe alphabets strictly separate `('+', '/')` from `('-', '_')`. -/
theorem jwtBase64_std_url_alphabet_separation :
    JwtBase64.value 43 false = 62 ∧ JwtBase64.value 47 false = 63 ∧
    JwtBase64.value 43 true = 64 ∧ JwtBase64.value 47 true = 64 ∧
    JwtBase64.value 45 true = 62 ∧ JwtBase64.value 95 true = 63 ∧
    JwtBase64.value 45 false = 64 ∧ JwtBase64.value 95 false = 64 ∧
    JwtBase64.value 61 false = 64 ∧ JwtBase64.value 61 true = 64 := by
  decide

/-- `JwtBase64.value` is always bounded by `64` (`64` = sentinel for invalid character). -/
theorem jwtBase64_value_bound (c : UInt8) (url : Bool) : JwtBase64.value c url ≤ 64 := by
  revert c url; decide

/-- Standard Base64 (`url = false`) rejects every length that is not a multiple of 4. -/
theorem jwtBase64_decode_std_requires_mult4 (s : ByteArray) (o n : Nat) (h : n % 4 ≠ 0) :
    JwtBase64.decode s o n false = none := by
  unfold JwtBase64.decode
  have hne : (n % 4 != 0) = true := by simp [h]
  simp [hne]

/-- URL-safe unpadded Base64 (`url = true`) rejects every length `n ≡ 1 (mod 4)`. -/
theorem jwtBase64_decode_url_rejects_rem1 (s : ByteArray) (o n : Nat) (h : n % 4 = 1) :
    JwtBase64.decode s o n true = none := by
  unfold JwtBase64.decode
  simp [h]

private theorem pack3_arith (x y z : Nat) (_hx : x < 256) (hy : y < 256) (hz : z < 256) :
    ((x <<< 16) ||| (y <<< 8) ||| z) = x * 65536 + y * 256 + z := by
  have h1 : (x <<< 16) ||| (y <<< 8) = x * 65536 + y * 256 := by
    have hlt : (y <<< 8) < 2 ^ 16 := by simp [Nat.shiftLeft_eq]; omega
    rw [nat_shiftLeft_or_eq_add x (y <<< 8) 16 hlt]
    simp [Nat.shiftLeft_eq]
  rw [h1]
  have h2 : ((x * 256 + y) <<< 8) = x * 65536 + y * 256 := by simp [Nat.shiftLeft_eq]; omega
  rw [← h2, nat_shiftLeft_or_eq_add (x * 256 + y) z 8 (by omega)]
  omega

private theorem pack3_nibbles (x y z : Nat) (hx : x < 256) (hy : y < 256) (hz : z < 256) :
    let v := (x <<< 16) ||| (y <<< 8) ||| z
    (v >>> 18) % 64 = x / 4 ∧
    (v >>> 12) % 64 = (x % 4) * 16 + y / 16 ∧
    (v >>> 6) % 64 = (y % 16) * 4 + z / 64 ∧
    v % 64 = z % 64 := by
  have hv := pack3_arith x y z hx hy hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hv, Nat.shiftRight_eq_div_pow] <;> omega

private theorem jwtEncodeUrl_loop_spec (b : ByteArray) :
    let st := Id.run (forIn Lean.Loop.mk (ByteArray.emptyWithCapacity (b.size * 4 / 3 + 4), 0)
      fun _ s =>
        if s.2 + 3 ≤ b.size then
          let v := (b[s.2]!.toNat <<< 16) ||| (b[s.2 + 1]!.toNat <<< 8) ||| b[s.2 + 2]!.toNat
          let out := (((s.1.push JwtBase64.alphabetUrl[(v >>> 18) % 64]!).push
            JwtBase64.alphabetUrl[(v >>> 12) % 64]!).push
            JwtBase64.alphabetUrl[(v >>> 6) % 64]!).push
            JwtBase64.alphabetUrl[v % 64]!
          pure (ForInStep.yield (out, s.2 + 3))
        else pure (ForInStep.done s))
    st.2 = (b.size / 3) * 3 ∧
    st.1.size = (b.size / 3) * 4 ∧
    ∀ q, q < b.size / 3 →
      let x := b[3 * q]!.toNat
      let y := b[3 * q + 1]!.toNat
      let z := b[3 * q + 2]!.toNat
      st.1[4 * q]! = JwtBase64.alphabetUrl[x / 4]! ∧
      st.1[4 * q + 1]! = JwtBase64.alphabetUrl[(x % 4) * 16 + y / 16]! ∧
      st.1[4 * q + 2]! = JwtBase64.alphabetUrl[(y % 16) * 4 + z / 64]! ∧
      st.1[4 * q + 3]! = JwtBase64.alphabetUrl[z % 64]! := by
  let P : ByteArray × Nat → Prop := fun s =>
    s.2 % 3 = 0 ∧ s.2 ≤ b.size ∧ s.1.size = s.2 / 3 * 4 ∧
    ∀ q, q < s.2 / 3 →
      let x := b[3 * q]!.toNat
      let y := b[3 * q + 1]!.toNat
      let z := b[3 * q + 2]!.toNat
      s.1[4 * q]! = JwtBase64.alphabetUrl[x / 4]! ∧
      s.1[4 * q + 1]! = JwtBase64.alphabetUrl[(x % 4) * 16 + y / 16]! ∧
      s.1[4 * q + 2]! = JwtBase64.alphabetUrl[(y % 16) * 4 + z / 64]! ∧
      s.1[4 * q + 3]! = JwtBase64.alphabetUrl[z % 64]!
  let Q : ByteArray × Nat → Prop := fun st =>
    st.2 = (b.size / 3) * 3 ∧ st.1.size = (b.size / 3) * 4 ∧
    ∀ q, q < b.size / 3 →
      let x := b[3 * q]!.toNat
      let y := b[3 * q + 1]!.toNat
      let z := b[3 * q + 2]!.toNat
      st.1[4 * q]! = JwtBase64.alphabetUrl[x / 4]! ∧
      st.1[4 * q + 1]! = JwtBase64.alphabetUrl[(x % 4) * 16 + y / 16]! ∧
      st.1[4 * q + 2]! = JwtBase64.alphabetUrl[(y % 16) * 4 + z / 64]! ∧
      st.1[4 * q + 3]! = JwtBase64.alphabetUrl[z % 64]!
  apply while_ind P Q (fun s => b.size - s.2)
  · intro ⟨out, i⟩ ⟨hmod, hle, hsz, hget⟩
    by_cases h3 : i + 3 ≤ b.size
    · simp only [h3, ↓reduceIte, Id.run_pure]
      have hx := b[i]!.toNat_lt
      have hy := b[i + 1]!.toNat_lt
      have hz := b[i + 2]!.toNat_lt
      have ⟨hn0, hn1, hn2, hn3⟩ := pack3_nibbles b[i]!.toNat b[i + 1]!.toNat b[i + 2]!.toNat hx hy hz
      refine ⟨⟨by omega, by omega, by simp [ByteArray.size_push, hsz]; omega, ?_⟩, by omega⟩
      intro q hq
      by_cases hqlt : q < i / 3
      · simp only [ByteArray.getElem!_push_lt, ByteArray.size_push, hsz,
          (by omega : 4 * q < i / 3 * 4), (by omega : 4 * q < i / 3 * 4 + 1),
          (by omega : 4 * q < i / 3 * 4 + 2), (by omega : 4 * q < i / 3 * 4 + 3),
          (by omega : 4 * q + 1 < i / 3 * 4), (by omega : 4 * q + 1 < i / 3 * 4 + 1),
          (by omega : 4 * q + 1 < i / 3 * 4 + 2), (by omega : 4 * q + 1 < i / 3 * 4 + 3),
          (by omega : 4 * q + 2 < i / 3 * 4), (by omega : 4 * q + 2 < i / 3 * 4 + 1),
          (by omega : 4 * q + 2 < i / 3 * 4 + 2), (by omega : 4 * q + 2 < i / 3 * 4 + 3),
          (by omega : 4 * q + 3 < i / 3 * 4), (by omega : 4 * q + 3 < i / 3 * 4 + 1),
          (by omega : 4 * q + 3 < i / 3 * 4 + 2), (by omega : 4 * q + 3 < i / 3 * 4 + 3)]
        exact hget q hqlt
      · have hqeq : q = i / 3 := by omega
        subst hqeq
        have h3q : 3 * (i / 3) = i := by omega
        have h4q : 4 * (i / 3) = out.size := by dsimp only at hsz; omega
        simp only [h3q, hn0, hn1, hn2, hn3]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ByteArray.getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push, hsz]; omega),
              ByteArray.getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push, hsz]; omega),
              ByteArray.getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push, hsz]; omega),
              h4q, ByteArray.getElem!_push_eq]
        · rw [ByteArray.getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push, hsz]; omega),
              ByteArray.getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push, hsz]; omega),
              show 4 * (i / 3) + 1 = (out.push _).size by simp [ByteArray.size_push, h4q],
              ByteArray.getElem!_push_eq]
        · rw [ByteArray.getElem!_push_lt _ _ _ (by simp only [ByteArray.size_push, hsz]; omega),
              show 4 * (i / 3) + 2 = ((out.push _).push _).size by simp [ByteArray.size_push, h4q],
              ByteArray.getElem!_push_eq]
        · rw [show 4 * (i / 3) + 3 = (((out.push _).push _).push _).size by simp [ByteArray.size_push, h4q],
              ByteArray.getElem!_push_eq]
    · simp only [h3, ↓reduceIte, Id.run_pure]
      have hiEq : i = b.size / 3 * 3 := by omega
      have hdivEq : i / 3 = b.size / 3 := by omega
      refine ⟨hiEq, by rwa [hdivEq] at hsz, fun q hq => hget q (by omega)⟩
  · exact ⟨rfl, Nat.zero_le _, by dsimp only; rw [ba_emptyWithCapacity_size], fun _ h => by omega⟩

/-- Exact output length of unpadded URL-safe Base64 encoding `JwtBase64.encodeUrl`. -/
theorem jwtBase64_encodeUrl_size (b : ByteArray) :
    (JwtBase64.encodeUrl b).size =
      (b.size / 3) * 4 + (if b.size % 3 == 0 then 0 else b.size % 3 + 1) := by
  have ⟨hi, hsz, _⟩ := jwtEncodeUrl_loop_spec b
  unfold JwtBase64.encodeUrl
  simp only [Id.run_bind]
  generalize hst : Id.run (forIn Lean.Loop.mk (ByteArray.emptyWithCapacity (b.size * 4 / 3 + 4), 0) _) = st
  have hi' : st.2 = b.size / 3 * 3 := hst ▸ hi
  have hsz' : st.1.size = b.size / 3 * 4 := hst ▸ hsz
  have hrem : b.size - st.2 = b.size % 3 := by omega
  have hcases : b.size % 3 = 0 ∨ b.size % 3 = 1 ∨ b.size % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · simp [hrem, h0, hsz']
  · simp [hrem, h1, ByteArray.size_push, hsz']
  · simp [hrem, h2, ByteArray.size_push, hsz']

private def jwtUrlDecStep (s : ByteArray) (i : Nat)
    (st : Option (Option ByteArray) × ByteArray × Nat × Nat) :
    Id (ForInStep (Option (Option ByteArray) × ByteArray × Nat × Nat)) :=
  let v := JwtBase64.value s[0 + i]! true
  if (v == 64) = true then
    pure (ForInStep.done (some none, st.2.1, st.2.2.1, st.2.2.2))
  else
    let acc' := st.2.2.1 * 64 + v
    let bits' := st.2.2.2 + 6
    if bits' ≥ 8 then
      let bits'' := bits' - 8
      pure (ForInStep.yield (none, st.2.1.push (acc' >>> bits'').toUInt8, acc' % (1 <<< bits''), bits''))
    else
      pure (ForInStep.yield (none, st.2.1, acc', bits'))

private theorem jwtUrlDecStep_alpha_0 (s : ByteArray) (i : Nat) (k : Fin 64)
    (hk : s[i]! = JwtBase64.alphabetUrl[k.val]!) (out : ByteArray) (acc : Nat) :
    Id.run (jwtUrlDecStep s i (none, out, acc, 0)) = .yield (none, out, acc * 64 + k.val, 6) := by
  have hv : JwtBase64.value s[i]! true = k.val := by rw [hk]; exact jwtBase64_value_alphabetUrl k
  have hne : (k.val == 64) = false := by simp; omega
  simp [jwtUrlDecStep, hv, hne]

private theorem jwtUrlDecStep_alpha_6 (s : ByteArray) (i : Nat) (k : Fin 64)
    (hk : s[i]! = JwtBase64.alphabetUrl[k.val]!) (out : ByteArray) (acc : Nat) :
    Id.run (jwtUrlDecStep s i (none, out, acc, 6)) =
      let acc' := acc * 64 + k.val
      .yield (none, out.push (acc' >>> 4).toUInt8, acc' % (1 <<< 4), 4) := by
  have hv : JwtBase64.value s[i]! true = k.val := by rw [hk]; exact jwtBase64_value_alphabetUrl k
  have hne : (k.val == 64) = false := by simp; omega
  simp [jwtUrlDecStep, hv, hne]

private theorem jwtUrlDecStep_alpha_4 (s : ByteArray) (i : Nat) (k : Fin 64)
    (hk : s[i]! = JwtBase64.alphabetUrl[k.val]!) (out : ByteArray) (acc : Nat) :
    Id.run (jwtUrlDecStep s i (none, out, acc, 4)) =
      let acc' := acc * 64 + k.val
      .yield (none, out.push (acc' >>> 2).toUInt8, acc' % (1 <<< 2), 2) := by
  have hv : JwtBase64.value s[i]! true = k.val := by rw [hk]; exact jwtBase64_value_alphabetUrl k
  have hne : (k.val == 64) = false := by simp; omega
  simp [jwtUrlDecStep, hv, hne]

private theorem jwtUrlDecStep_alpha_2 (s : ByteArray) (i : Nat) (k : Fin 64)
    (hk : s[i]! = JwtBase64.alphabetUrl[k.val]!) (out : ByteArray) (acc : Nat) :
    Id.run (jwtUrlDecStep s i (none, out, acc, 2)) =
      let acc' := acc * 64 + k.val
      .yield (none, out.push (acc' >>> 0).toUInt8, acc' % (1 <<< 0), 0) := by
  have hv : JwtBase64.value s[i]! true = k.val := by rw [hk]; exact jwtBase64_value_alphabetUrl k
  have hne : (k.val == 64) = false := by simp; omega
  simp [jwtUrlDecStep, hv, hne]

private theorem jwtBase64_decodeAll_url_eq (s : ByteArray) (hrem : (s.size % 4 == 1) = false) :
    JwtBase64.decodeAll s true =
      let r := Id.run (forIn (List.range' 0 s.size 1)
        (none, ByteArray.emptyWithCapacity (s.size / 4 * 3 + 2), 0, 0) (jwtUrlDecStep s))
      match r.1 with
      | some v => v
      | none => if (r.2.2.1 != 0) = true then none else some r.2.1 := by
  unfold JwtBase64.decodeAll JwtBase64.decode
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrem,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Id.run_bind]
  have hfn : (fun (i : Nat) (__s : Option (Option ByteArray) × ByteArray × Nat × Nat) =>
      if (JwtBase64.value s[0 + i]! true == 64) = true then
        pure (ForInStep.done (some none, __s.snd.fst, __s.snd.snd.fst, __s.snd.snd.snd))
      else if __s.snd.snd.snd + 6 ≥ 8 then
        pure (ForInStep.yield (none,
          __s.snd.fst.push ((__s.snd.snd.fst * 64 + JwtBase64.value s[0 + i]! true) >>> (__s.snd.snd.snd + 6 - 8)).toUInt8,
          (__s.snd.snd.fst * 64 + JwtBase64.value s[0 + i]! true) % (1 <<< (__s.snd.snd.snd + 6 - 8)),
          __s.snd.snd.snd + 6 - 8))
      else pure (ForInStep.yield (none, __s.snd.fst,
        __s.snd.snd.fst * 64 + JwtBase64.value s[0 + i]! true, __s.snd.snd.snd + 6))) = jwtUrlDecStep s := by
    funext i st; rfl
  simp only [hfn]
  cases (forIn (List.range' 0 s.size 1) (none, ByteArray.emptyWithCapacity (s.size / 4 * 3 + 2), 0, 0) (jwtUrlDecStep s)).run.fst with
  | some v => rfl
  | none =>
    by_cases hacc : ((forIn (List.range' 0 s.size 1) (none, ByteArray.emptyWithCapacity (s.size / 4 * 3 + 2), 0, 0) (jwtUrlDecStep s)).run.snd.snd.fst != 0) = true <;>
      simp [hacc]

/-- Full canonical round-trip theorem for URL-safe unpadded Base64:
`JwtBase64.decodeAll (JwtBase64.encodeUrl b) true = some b` for every `ByteArray`. -/
theorem jwtBase64_decodeAll_encodeUrl (b : ByteArray) :
    JwtBase64.decodeAll (JwtBase64.encodeUrl b) true = some b := by
  have ⟨hi, hsz, hget⟩ := jwtEncodeUrl_loop_spec b
  let enc := JwtBase64.encodeUrl b
  have hencSz : enc.size = b.size / 3 * 4 + (if b.size % 3 == 0 then 0 else b.size % 3 + 1) :=
    jwtBase64_encodeUrl_size b
  have hrem1 : ((JwtBase64.encodeUrl b).size % 4 == 1) = false := by
    have : b.size % 3 = 0 ∨ b.size % 3 = 1 ∨ b.size % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [hencSz, enc, h] <;> omega
  have hencBytes :
      (∀ q, q < b.size / 3 →
        let x := b[3 * q]!.toNat
        let y := b[3 * q + 1]!.toNat
        let z := b[3 * q + 2]!.toNat
        enc[4 * q]! = JwtBase64.alphabetUrl[x / 4]! ∧
        enc[4 * q + 1]! = JwtBase64.alphabetUrl[(x % 4) * 16 + y / 16]! ∧
        enc[4 * q + 2]! = JwtBase64.alphabetUrl[(y % 16) * 4 + z / 64]! ∧
        enc[4 * q + 3]! = JwtBase64.alphabetUrl[z % 64]!) ∧
      (b.size % 3 = 1 →
        let x := b[b.size / 3 * 3]!.toNat
        enc[b.size / 3 * 4]! = JwtBase64.alphabetUrl[x / 4]! ∧
        enc[b.size / 3 * 4 + 1]! = JwtBase64.alphabetUrl[(x % 4) * 16]!) ∧
      (b.size % 3 = 2 →
        let x := b[b.size / 3 * 3]!.toNat
        let y := b[b.size / 3 * 3 + 1]!.toNat
        enc[b.size / 3 * 4]! = JwtBase64.alphabetUrl[x / 4]! ∧
        enc[b.size / 3 * 4 + 1]! = JwtBase64.alphabetUrl[(x % 4) * 16 + y / 16]! ∧
        enc[b.size / 3 * 4 + 2]! = JwtBase64.alphabetUrl[(y % 16) * 4]!) := by
    have hdef : enc = (let st := Id.run (forIn Lean.Loop.mk (ByteArray.emptyWithCapacity (b.size * 4 / 3 + 4), 0)
        fun _ s =>
          if s.2 + 3 ≤ b.size then
            let v := (b[s.2]!.toNat <<< 16) ||| (b[s.2 + 1]!.toNat <<< 8) ||| b[s.2 + 2]!.toNat
            let out := (((s.1.push JwtBase64.alphabetUrl[(v >>> 18) % 64]!).push
              JwtBase64.alphabetUrl[(v >>> 12) % 64]!).push
              JwtBase64.alphabetUrl[(v >>> 6) % 64]!).push
              JwtBase64.alphabetUrl[v % 64]!
            pure (ForInStep.yield (out, s.2 + 3))
          else pure (ForInStep.done s))
      let rem := b.size - st.2
      if rem == 1 then
        let v := b[st.2]!.toNat <<< 16
        (st.1.push JwtBase64.alphabetUrl[(v >>> 18) % 64]!).push JwtBase64.alphabetUrl[(v >>> 12) % 64]!
      else if rem == 2 then
        let v := (b[st.2]!.toNat <<< 16) ||| (b[st.2 + 1]!.toNat <<< 8)
        ((st.1.push JwtBase64.alphabetUrl[(v >>> 18) % 64]!).push JwtBase64.alphabetUrl[(v >>> 12) % 64]!).push
          JwtBase64.alphabetUrl[(v >>> 6) % 64]!
      else st.1) := by
      unfold enc JwtBase64.encodeUrl
      simp only [Id.run_bind]
      rfl
    change (∀ q, q < b.size / 3 → _) ∧ _
    generalize heqEnc : enc = enc'
    have hdef' : enc' = _ := heqEnc ▸ hdef
    rw [hdef']
    generalize hst : Id.run (forIn Lean.Loop.mk (ByteArray.emptyWithCapacity (b.size * 4 / 3 + 4), 0) _) = st
    have hi' : st.2 = b.size / 3 * 3 := hst ▸ hi
    have hsz' : st.1.size = b.size / 3 * 4 := hst ▸ hsz
    have hget' := hst ▸ hget
    have hrem : b.size - st.2 = b.size % 3 := by omega
    have hcases : b.size % 3 = 0 ∨ b.size % 3 = 1 ∨ b.size % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp only [hrem, h0, show (0 == 1) = false by decide, show (0 == 2) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨hget', fun h => by omega, fun h => by omega⟩
    · simp only [hrem, h1, beq_self_eq_true, ↓reduceIte]
      have hx := b[st.2]!.toNat_lt
      have ⟨hn0, hn1, _, _⟩ := pack3_nibbles b[st.2]!.toNat 0 0 hx (by omega) (by omega)
      have hv0 : ((b[st.2]!.toNat <<< 16) >>> 18) % 64 = b[st.2]!.toNat / 4 := by
        simpa using hn0
      have hv1 : ((b[st.2]!.toNat <<< 16) >>> 12) % 64 = (b[st.2]!.toNat % 4) * 16 := by
        simpa using hn1
      refine ⟨fun q hq => ?_, fun _ => ?_, fun h => by omega⟩
      · simp only [ByteArray.getElem!_push_lt, ByteArray.size_push, hsz',
          (by omega : 4 * q < b.size / 3 * 4), (by omega : 4 * q < b.size / 3 * 4 + 1),
          (by omega : 4 * q + 1 < b.size / 3 * 4), (by omega : 4 * q + 1 < b.size / 3 * 4 + 1),
          (by omega : 4 * q + 2 < b.size / 3 * 4), (by omega : 4 * q + 2 < b.size / 3 * 4 + 1),
          (by omega : 4 * q + 3 < b.size / 3 * 4), (by omega : 4 * q + 3 < b.size / 3 * 4 + 1)]
        exact hget' q hq
      · rw [hv0, hv1, hi']
        constructor
        · rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hsz']),
              ← hsz', ByteArray.getElem!_push_eq]
        · rw [show b.size / 3 * 4 + 1 = (st.1.push _).size by simp [ByteArray.size_push, hsz'],
              ByteArray.getElem!_push_eq]
    · simp only [hrem, h2, beq_self_eq_true, ↓reduceIte, show (2 == 1) = false by decide, Bool.false_eq_true]
      have hx := b[st.2]!.toNat_lt
      have hy := b[st.2 + 1]!.toNat_lt
      have ⟨hn0, hn1, hn2, _⟩ := pack3_nibbles b[st.2]!.toNat b[st.2 + 1]!.toNat 0 hx hy (by omega)
      have hv0 : (((b[st.2]!.toNat <<< 16) ||| (b[st.2 + 1]!.toNat <<< 8)) >>> 18) % 64 = b[st.2]!.toNat / 4 := by
        simpa using hn0
      have hv1 : (((b[st.2]!.toNat <<< 16) ||| (b[st.2 + 1]!.toNat <<< 8)) >>> 12) % 64 =
          (b[st.2]!.toNat % 4) * 16 + b[st.2 + 1]!.toNat / 16 := by
        simpa using hn1
      have hv2 : (((b[st.2]!.toNat <<< 16) ||| (b[st.2 + 1]!.toNat <<< 8)) >>> 6) % 64 =
          (b[st.2 + 1]!.toNat % 16) * 4 := by
        simpa using hn2
      refine ⟨fun q hq => ?_, fun h => by omega, fun _ => ?_⟩
      · simp only [ByteArray.getElem!_push_lt, ByteArray.size_push, hsz',
          (by omega : 4 * q < b.size / 3 * 4), (by omega : 4 * q < b.size / 3 * 4 + 1),
          (by omega : 4 * q < b.size / 3 * 4 + 2),
          (by omega : 4 * q + 1 < b.size / 3 * 4), (by omega : 4 * q + 1 < b.size / 3 * 4 + 1),
          (by omega : 4 * q + 1 < b.size / 3 * 4 + 2),
          (by omega : 4 * q + 2 < b.size / 3 * 4), (by omega : 4 * q + 2 < b.size / 3 * 4 + 1),
          (by omega : 4 * q + 2 < b.size / 3 * 4 + 2),
          (by omega : 4 * q + 3 < b.size / 3 * 4), (by omega : 4 * q + 3 < b.size / 3 * 4 + 1),
          (by omega : 4 * q + 3 < b.size / 3 * 4 + 2)]
        exact hget' q hq
      · rw [hv0, hv1, hv2, hi']
        refine ⟨?_, ?_, ?_⟩
        · rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hsz']; omega),
              ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hsz']),
              ← hsz', ByteArray.getElem!_push_eq]
        · rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hsz']),
              show b.size / 3 * 4 + 1 = (st.1.push _).size by simp [ByteArray.size_push, hsz'],
              ByteArray.getElem!_push_eq]
        · rw [show b.size / 3 * 4 + 2 = ((st.1.push _).push _).size by simp [ByteArray.size_push, hsz'],
              ByteArray.getElem!_push_eq]
  obtain ⟨hFull, hRem1, hRem2⟩ := hencBytes
  have hcompList : ∀ (l1 l2 : List Nat) (s0 s1 : Option (Option ByteArray) × ByteArray × Nat × Nat),
      (∀ i, i ∈ l1 → ∀ st, st.1 = none → ∃ st', Id.run (jwtUrlDecStep enc i st) = .yield st' ∧ st'.1 = none) →
      Id.run (forIn l1 s0 (jwtUrlDecStep enc)) = s1 → s0.1 = none →
      Id.run (forIn (l1 ++ l2) s0 (jwtUrlDecStep enc)) = Id.run (forIn l2 s1 (jwtUrlDecStep enc)) := by
    intro l1 l2 s0 s1 hok h1 hs0
    induction l1 generalizing s0 with
    | nil => simp only [List.forIn_nil, Id.run_pure] at h1; subst h1; rfl
    | cons a t iht =>
      simp only [List.cons_append, List.forIn_cons, Id.run_bind] at h1 ⊢
      obtain ⟨s', hs', hs'none⟩ := hok a List.mem_cons_self s0 hs0
      rw [hs'] at h1 ⊢
      exact iht s' (fun i hi => hok i (List.mem_cons_of_mem a hi)) h1 hs'none
  have hvalidPrefix : ∀ m, m ≤ b.size / 3 → ∀ i, i ∈ List.range' 0 (4 * m) 1 →
      ∀ st, st.1 = none → ∃ st', Id.run (jwtUrlDecStep enc i st) = .yield st' ∧ st'.1 = none := by
    intro m hm i hi st _
    simp only [List.mem_range'] at hi
    have hq : i / 4 < b.size / 3 := by omega
    have ⟨he0, he1, he2, he3⟩ := hFull (i / 4) hq
    have hx := b[3 * (i / 4)]!.toNat_lt
    have hy := b[3 * (i / 4) + 1]!.toNat_lt
    have hz := b[3 * (i / 4) + 2]!.toNat_lt
    have hrem4 : i = 4 * (i / 4) ∨ i = 4 * (i / 4) + 1 ∨ i = 4 * (i / 4) + 2 ∨ i = 4 * (i / 4) + 3 := by omega
    have hne64 : JwtBase64.value enc[i]! true ≠ 64 := by
      rcases hrem4 with hr | hr | hr | hr <;> rw [hr]
      · rw [he0, jwtBase64_value_alphabetUrl ⟨b[3 * (i / 4)]!.toNat / 4, by omega⟩]; omega
      · rw [he1, jwtBase64_value_alphabetUrl ⟨(b[3 * (i / 4)]!.toNat % 4) * 16 + b[3 * (i / 4) + 1]!.toNat / 16, by omega⟩]; omega
      · rw [he2, jwtBase64_value_alphabetUrl ⟨(b[3 * (i / 4) + 1]!.toNat % 16) * 4 + b[3 * (i / 4) + 2]!.toNat / 64, by omega⟩]; omega
      · rw [he3, jwtBase64_value_alphabetUrl ⟨b[3 * (i / 4) + 2]!.toNat % 64, by omega⟩]; omega
    unfold jwtUrlDecStep
    have hbeq : (JwtBase64.value enc[0 + i]! true == 64) = false := by simp [hne64]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hge : st.2.2.2 + 6 ≥ 8
    · simp only [hge, ↓reduceIte, Id.run_pure]
      exact ⟨_, rfl, rfl⟩
    · simp only [hge, ↓reduceIte, Id.run_pure]
      exact ⟨_, rfl, rfl⟩
  have hprefix : ∀ m, m ≤ b.size / 3 →
      ∃ out : ByteArray,
        Id.run (forIn (List.range' 0 (4 * m) 1)
          (none, ByteArray.emptyWithCapacity (enc.size / 4 * 3 + 2), 0, 0) (jwtUrlDecStep enc)) =
            (none, out, 0, 0) ∧
        out.size = 3 * m ∧
        ∀ j, j < 3 * m → out[j]! = b[j]! := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨ByteArray.emptyWithCapacity (enc.size / 4 * 3 + 2), rfl, rfl, fun _ h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨out, hfor, houtSz, houtGet⟩ := ih (by omega)
      have hsplit : List.range' 0 (4 * (m + 1)) 1 =
          List.range' 0 (4 * m) 1 ++ [4 * m, 4 * m + 1, 4 * m + 2, 4 * m + 3] := by
        have hlen : 4 * (m + 1) = 4 * m + 4 := by omega
        rw [hlen, ← List.range'_append]
        simp [List.range']
      rw [hsplit, hcompList _ _ _ _ (hvalidPrefix m (by omega)) hfor rfl]
      have ⟨he0, he1, he2, he3⟩ := hFull m (by omega)
      have hx := b[3 * m]!.toNat_lt
      have hy := b[3 * m + 1]!.toNat_lt
      have hz := b[3 * m + 2]!.toNat_lt
      let x := b[3 * m]!.toNat
      let y := b[3 * m + 1]!.toNat
      let z := b[3 * m + 2]!.toNat
      simp only [List.forIn_cons, List.forIn_nil, Id.run_bind]
      rw [jwtUrlDecStep_alpha_0 enc (4 * m) ⟨x / 4, by omega⟩ he0]
      simp only [Id.run_bind]
      rw [jwtUrlDecStep_alpha_6 enc (4 * m + 1) ⟨(x % 4) * 16 + y / 16, by omega⟩ he1]
      simp only [Id.run_bind]
      rw [jwtUrlDecStep_alpha_4 enc (4 * m + 2) ⟨(y % 16) * 4 + z / 64, by omega⟩ he2]
      simp only [Id.run_bind]
      rw [jwtUrlDecStep_alpha_2 enc (4 * m + 3) ⟨z % 64, by omega⟩ he3]
      simp only [Id.run_pure]
      have hxEq : (((x / 4 * 64 + ((x % 4) * 16 + y / 16)) >>> 4)).toUInt8 = b[3 * m]! := by
        apply UInt8.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow, x]; omega
      have hacc1 : (x / 4 * 64 + ((x % 4) * 16 + y / 16)) % (1 <<< 4) = y / 16 := by
        simp [Nat.shiftLeft_eq]; omega
      have hyEq : ((y / 16 * 64 + ((y % 16) * 4 + z / 64)) >>> 2).toUInt8 = b[3 * m + 1]! := by
        apply UInt8.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow, y]; omega
      have hacc2 : (y / 16 * 64 + ((y % 16) * 4 + z / 64)) % (1 <<< 2) = z / 64 := by
        simp [Nat.shiftLeft_eq]; omega
      have hzEq : ((z / 64 * 64 + z % 64) >>> 0).toUInt8 = b[3 * m + 2]! := by
        apply UInt8.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat, z]; omega
      have hacc3 : (z / 64 * 64 + z % 64) % (1 <<< 0) = 0 := by simp [Nat.shiftLeft_eq] ; omega
      have hfinal : ((none : Option (Option ByteArray)),
          ((out.push (((0 * 64 + x / 4) * 64 + ((x % 4) * 16 + y / 16)) >>> 4).toUInt8).push
            ((((0 * 64 + x / 4) * 64 + ((x % 4) * 16 + y / 16)) % (1 <<< 4) * 64 +
              ((y % 16) * 4 + z / 64)) >>> 2).toUInt8).push
            ((((((0 * 64 + x / 4) * 64 + ((x % 4) * 16 + y / 16)) % (1 <<< 4) * 64 +
              ((y % 16) * 4 + z / 64)) % (1 <<< 2)) * 64 + z % 64) >>> 0).toUInt8,
          (((((0 * 64 + x / 4) * 64 + ((x % 4) * 16 + y / 16)) % (1 <<< 4) * 64 +
            ((y % 16) * 4 + z / 64)) % (1 <<< 2)) * 64 + z % 64) % (1 <<< 0), 0) =
          (none, ((out.push b[3 * m]!).push b[3 * m + 1]!).push b[3 * m + 2]!, 0, 0) := by
        simp only [Nat.zero_mul, Nat.zero_add, hxEq, hacc1, hyEq, hacc2, hzEq, hacc3]
      refine ⟨((out.push b[3 * m]!).push b[3 * m + 1]!).push b[3 * m + 2]!, hfinal,
        by simp [ByteArray.size_push, houtSz]; omega, ?_⟩
      intro j hj
      by_cases hjm : j < 3 * m
      · simp only [ByteArray.getElem!_push_lt, ByteArray.size_push, houtSz,
          (by omega : j < 3 * m), (by omega : j < 3 * m + 1), (by omega : j < 3 * m + 2)]
        exact houtGet j hjm
      · by_cases hj0 : j = 3 * m
        · subst hj0
          rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, houtSz]; omega),
              ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, houtSz]),
              ← houtSz, ByteArray.getElem!_push_eq]
        · by_cases hj1 : j = 3 * m + 1
          · subst hj1
            have hs1 : (out.push b[3 * m]!).size = 3 * m + 1 := by simp [ByteArray.size_push, houtSz]
            rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, hs1]),
                ← hs1, ByteArray.getElem!_push_eq]
          · have hj2 : j = 3 * m + 2 := by omega
            subst hj2
            have hs2 : ((out.push b[3 * m]!).push b[3 * m + 1]!).size = 3 * m + 2 := by
              simp [ByteArray.size_push, houtSz]
            rw [← hs2, ByteArray.getElem!_push_eq]
  obtain ⟨out, hfor, houtSz, houtGet⟩ := hprefix (b.size / 3) (Nat.le_refl _)
  rw [jwtBase64_decodeAll_url_eq enc hrem1]
  have hcases : b.size % 3 = 0 ∨ b.size % 3 = 1 ∨ b.size % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hszEq : enc.size = 4 * (b.size / 3) := by simp [hencSz, h0]; omega
    have hrange : List.range' 0 enc.size 1 = List.range' 0 (4 * (b.size / 3)) 1 := by rw [hszEq]
    rw [hrange, hfor]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply byteArray_eq_of_getElem!
    · omega
    · intro j hj; exact houtGet j (by omega)
  · have hszEq : enc.size = 4 * (b.size / 3) + 2 := by simp [hencSz, h1]; omega
    have hrange : List.range' 0 enc.size 1 =
        List.range' 0 (4 * (b.size / 3)) 1 ++ [b.size / 3 * 4, b.size / 3 * 4 + 1] := by
      rw [hszEq, ← List.range'_append]; simp [List.range', Nat.mul_comm]
    rw [hrange, hcompList _ _ _ _ (hvalidPrefix (b.size / 3) (Nat.le_refl _)) hfor rfl]
    have ⟨he0, he1⟩ := hRem1 h1
    have hx := b[b.size / 3 * 3]!.toNat_lt
    let x := b[b.size / 3 * 3]!.toNat
    simp only [List.forIn_cons, List.forIn_nil, Id.run_bind]
    rw [jwtUrlDecStep_alpha_0 enc (b.size / 3 * 4) ⟨x / 4, by omega⟩ he0]
    simp only [Id.run_bind]
    rw [jwtUrlDecStep_alpha_6 enc (b.size / 3 * 4 + 1) ⟨(x % 4) * 16, by omega⟩ he1]
    simp only [Id.run_pure, Nat.zero_mul, Nat.zero_add]
    have hxEq : ((x / 4 * 64 + (x % 4) * 16) >>> 4).toUInt8 = b[b.size / 3 * 3]! := by
      apply UInt8.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow, x]; omega
    have hacc0 : (x / 4 * 64 + (x % 4) * 16) % (1 <<< 4) = 0 := by simp [Nat.shiftLeft_eq]; omega
    simp only [hxEq, hacc0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply byteArray_eq_of_getElem!
    · simp [ByteArray.size_push, houtSz]; omega
    · intro j hj
      have hj' : j < 3 * (b.size / 3) + 1 := by simp [ByteArray.size_push, houtSz] at hj; omega
      by_cases hjl : j < 3 * (b.size / 3)
      · rw [ByteArray.getElem!_push_lt _ _ _ (by omega : j < out.size)]
        exact houtGet j hjl
      · have hjeq : j = out.size := by omega
        rw [hjeq, ByteArray.getElem!_push_eq]
        have hidxEq : out.size = b.size / 3 * 3 := by omega
        rw [hidxEq]
  · have hszEq : enc.size = 4 * (b.size / 3) + 3 := by simp [hencSz, h2]; omega
    have hrange : List.range' 0 enc.size 1 =
        List.range' 0 (4 * (b.size / 3)) 1 ++ [b.size / 3 * 4, b.size / 3 * 4 + 1, b.size / 3 * 4 + 2] := by
      rw [hszEq, ← List.range'_append]; simp [List.range', Nat.mul_comm]
    rw [hrange, hcompList _ _ _ _ (hvalidPrefix (b.size / 3) (Nat.le_refl _)) hfor rfl]
    have ⟨he0, he1, he2⟩ := hRem2 h2
    have hx := b[b.size / 3 * 3]!.toNat_lt
    have hy := b[b.size / 3 * 3 + 1]!.toNat_lt
    let x := b[b.size / 3 * 3]!.toNat
    let y := b[b.size / 3 * 3 + 1]!.toNat
    simp only [List.forIn_cons, List.forIn_nil, Id.run_bind]
    rw [jwtUrlDecStep_alpha_0 enc (b.size / 3 * 4) ⟨x / 4, by omega⟩ he0]
    simp only [Id.run_bind]
    rw [jwtUrlDecStep_alpha_6 enc (b.size / 3 * 4 + 1) ⟨(x % 4) * 16 + y / 16, by omega⟩ he1]
    simp only [Id.run_bind]
    rw [jwtUrlDecStep_alpha_4 enc (b.size / 3 * 4 + 2) ⟨(y % 16) * 4, by omega⟩ he2]
    simp only [Id.run_pure, Nat.zero_mul, Nat.zero_add]
    have hxEq : ((x / 4 * 64 + ((x % 4) * 16 + y / 16)) >>> 4).toUInt8 = b[b.size / 3 * 3]! := by
      apply UInt8.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow, x]; omega
    have hacc1 : (x / 4 * 64 + ((x % 4) * 16 + y / 16)) % (1 <<< 4) = y / 16 := by
      simp [Nat.shiftLeft_eq]; omega
    have hyEq : ((y / 16 * 64 + (y % 16) * 4) >>> 2).toUInt8 = b[b.size / 3 * 3 + 1]! := by
      apply UInt8.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow, y]; omega
    have hacc0 : (y / 16 * 64 + (y % 16) * 4) % (1 <<< 2) = 0 := by simp [Nat.shiftLeft_eq]; omega
    simp only [hxEq, hacc1, hyEq, hacc0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply byteArray_eq_of_getElem!
    · simp [ByteArray.size_push, houtSz]; omega
    · intro j hj
      have hj' : j < 3 * (b.size / 3) + 2 := by simp [ByteArray.size_push, houtSz] at hj; omega
      by_cases hjl : j < 3 * (b.size / 3)
      · rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, houtSz]; omega),
            ByteArray.getElem!_push_lt _ _ _ (by omega : j < out.size)]
        exact houtGet j hjl
      · by_cases hj0 : j = 3 * (b.size / 3)
        · have hjeq : j = out.size := by omega
          rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push, houtSz]; omega),
              hjeq, ByteArray.getElem!_push_eq]
          have hidxEq : out.size = b.size / 3 * 3 := by omega
          rw [hidxEq]
        · have hs1 : (out.push b[b.size / 3 * 3]!).size = 3 * (b.size / 3) + 1 := by
            simp [ByteArray.size_push, houtSz]
          have hjeq : j = (out.push b[b.size / 3 * 3]!).size := by omega
          rw [hjeq, ByteArray.getElem!_push_eq]
          have hidxEq : (out.push b[b.size / 3 * 3]!).size = b.size / 3 * 3 + 1 := by omega
          rw [hidxEq]

/-- `JwtBase64.encodeUrl` is injective on all `ByteArray`s. -/
theorem jwtBase64_encodeUrl_injective {a b : ByteArray}
    (h : JwtBase64.encodeUrl a = JwtBase64.encodeUrl b) : a = b := by
  have := congrArg (fun x => JwtBase64.decodeAll x true) h
  rw [jwtBase64_decodeAll_encodeUrl, jwtBase64_decodeAll_encodeUrl] at this
  exact Option.some.inj this

/-- Canonical non-malleability (2-char block): any 2-byte URL-safe Base64 input whose second
character has non-zero low 4 trailing bits (`v1 % 16 ≠ 0`) is rejected (`= none`). -/
theorem jwtBase64_decode_rejects_noncanonical_2 (c0 c1 : UInt8)
    (h0 : JwtBase64.value c0 true < 64) (h1 : JwtBase64.value c1 true < 64)
    (htrail : JwtBase64.value c1 true % 16 ≠ 0) :
    JwtBase64.decodeAll ((ByteArray.empty.push c0).push c1) true = none := by
  let arr := (ByteArray.empty.push c0).push c1
  have hsz : arr.size = 2 := by simp [arr, ByteArray.size_push]
  rw [jwtBase64_decodeAll_url_eq arr (by simp [hsz])]
  have hrange : List.range' 0 arr.size 1 = [0, 1] := by rw [hsz]; rfl
  rw [hrange]
  have hg0 : arr[0]! = c0 := by
    dsimp [arr]
    rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push])]
    exact ByteArray.getElem!_push_eq ByteArray.empty c0
  have hg1 : arr[1]! = c1 := by
    dsimp [arr]
    have : (ByteArray.empty.push c0).size = 1 := by simp [ByteArray.size_push]
    rw [← this, ByteArray.getElem!_push_eq]
  have hne0 : (JwtBase64.value c0 true == 64) = false := by simp; omega
  have hne1 : (JwtBase64.value c1 true == 64) = false := by simp; omega
  simp [jwtUrlDecStep, List.forIn_cons, List.forIn_nil, hg0, hg1, hne0, hne1]
  omega

/-- Canonical non-malleability (3-char block): any 3-byte URL-safe Base64 input whose third
character has non-zero low 2 trailing bits (`v2 % 4 ≠ 0`) is rejected (`= none`). -/
theorem jwtBase64_decode_rejects_noncanonical_3 (c0 c1 c2 : UInt8)
    (h0 : JwtBase64.value c0 true < 64) (h1 : JwtBase64.value c1 true < 64)
    (h2 : JwtBase64.value c2 true < 64) (htrail : JwtBase64.value c2 true % 4 ≠ 0) :
    JwtBase64.decodeAll (((ByteArray.empty.push c0).push c1).push c2) true = none := by
  let arr := ((ByteArray.empty.push c0).push c1).push c2
  have hsz : arr.size = 3 := by simp [arr, ByteArray.size_push]
  rw [jwtBase64_decodeAll_url_eq arr (by simp [hsz])]
  have hrange : List.range' 0 arr.size 1 = [0, 1, 2] := by rw [hsz]; rfl
  rw [hrange]
  have hg0 : arr[0]! = c0 := by
    dsimp [arr]
    rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]),
        ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push])]
    exact ByteArray.getElem!_push_eq ByteArray.empty c0
  have hg1 : arr[1]! = c1 := by
    dsimp [arr]
    rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push])]
    have : (ByteArray.empty.push c0).size = 1 := by simp [ByteArray.size_push]
    rw [← this, ByteArray.getElem!_push_eq]
  have hg2 : arr[2]! = c2 := by
    dsimp [arr]
    have : ((ByteArray.empty.push c0).push c1).size = 2 := by simp [ByteArray.size_push]
    rw [← this, ByteArray.getElem!_push_eq]
  have hne0 : (JwtBase64.value c0 true == 64) = false := by simp; omega
  have hne1 : (JwtBase64.value c1 true == 64) = false := by simp; omega
  have hne2 : (JwtBase64.value c2 true == 64) = false := by simp; omega
  simp [jwtUrlDecStep, List.forIn_cons, List.forIn_nil, hg0, hg1, hg2, hne0, hne1, hne2]
  omega

/-- Pure ASCII byte slices are always accepted by `JwtBase64.utf8Valid`. -/
theorem jwtBase64_utf8Valid_ascii (b : ByteArray) (o n : Nat)
    (hascii : ∀ i, o ≤ i → i < o + n → b[i]! < 0x80) :
    JwtBase64.utf8Valid b o n = true := by
  unfold JwtBase64.utf8Valid
  simp only [Id.run_bind]
  split
  · rename_i v h
    have hcontra : (some v : Option Bool) = none := by
      rw [← h]
      apply while_ind
        (fun s : Option Bool × Nat => s.1 = none ∧ o ≤ s.2 ∧ s.2 ≤ o + n)
        (fun s : Option Bool × Nat => s.1 = none)
        (fun s : Option Bool × Nat => o + n - s.2)
      · intro ⟨_, i⟩ ⟨_, hlo, hhi⟩
        by_cases hilt : i < o + n
        · have hc := hascii i hlo hilt
          simp only [hilt, hc, ↓reduceIte, Id.run_pure]
          exact ⟨⟨trivial, by omega, by omega⟩, by omega⟩
        · simp only [hilt, ↓reduceIte, Id.run_pure]
      · exact ⟨rfl, Nat.le_refl _, by omega⟩
    cases hcontra
  · rfl

/-- `JwtBase64.decodeBits` rejects any input shorter than 2 bytes. -/
theorem jwtBase64_decodeBits_too_short (s : ByteArray) (idx : Nat) (h : s.size < 2) :
    (JwtBase64.decodeBits s idx).1 ≠ ZkFail.success ∧
    (JwtBase64.decodeBits s idx).2 = ByteArray.empty := by
  unfold JwtBase64.decodeBits
  simp [h, ZkFail.general, ZkFail.success]

/-- `JwtBase64.decodeBits` rejects any input of length `≥ 2` containing a non-URL-Base64 character. -/
theorem jwtBase64_decodeBits_invalid_char (s : ByteArray) (idx : Nat) (hlen : 2 ≤ s.size)
    (hbad : ∃ i, i < s.size ∧ JwtBase64.value s[i]! true = 64) :
    JwtBase64.decodeBits s idx = (ZkFail.invalidInput, ByteArray.empty) := by
  obtain ⟨badIdx, hbadLt, hbadVal⟩ := hbad
  unfold JwtBase64.decodeBits
  have hnotlt : ¬ s.size < 2 := by omega
  simp only [Id.run_bind, hnotlt, ↓reduceIte]
  let checkStep : UInt8 → Option (ZkFail.Fail × ByteArray) × PUnit →
      Id (ForInStep (Option (ZkFail.Fail × ByteArray) × PUnit)) := fun c _ =>
    if (JwtBase64.value c true == 64) = true
    then pure (ForInStep.done (some (ZkFail.invalidInput, ByteArray.empty), ()))
    else pure (ForInStep.yield (none, ()))
  have hloop : (fun r : Option (ZkFail.Fail × ByteArray) × PUnit =>
      r.1 = some (ZkFail.invalidInput, ByteArray.empty))
      (Id.run (forIn s (none, ()) checkStep)) := by
    apply ba_forIn_ind s checkStep (fun k _ => k ≤ badIdx)
      (fun r => r.1 = some (ZkFail.invalidInput, ByteArray.empty)) (none, ()) (Nat.zero_le _)
      (fun k hk r hkLe => by
        by_cases hkeq : k = badIdx
        · subst hkeq
          rw [getElem!_eq_getElem_of_lt hk] at hbadVal
          have hbeq : (JwtBase64.value s[k] true == 64) = true := by simp [hbadVal]
          simp only [checkStep, hbeq, ↓reduceIte, Id.run_pure]
        · by_cases hv : (JwtBase64.value s[k] true == 64) = true
          · simp only [checkStep, hv, ↓reduceIte, Id.run_pure]
          · have hfv : (JwtBase64.value s[k] true == 64) = false := Bool.eq_false_iff.mpr hv
            simp only [checkStep, hfv, Bool.false_eq_true, ↓reduceIte, Id.run_pure]; omega)
      (fun _ h => by omega)
  have hr : (Id.run (forIn s (none, ()) checkStep)).1 = some (ZkFail.invalidInput, ByteArray.empty) := hloop
  have hfn : (fun (c : UInt8) (_ : Option (ZkFail.Fail × ByteArray) × PUnit) =>
      if (JwtBase64.value c true == 64) = true
      then pure (ForInStep.done (some (ZkFail.invalidInput, ByteArray.empty), ()))
      else pure (ForInStep.yield (none, ()))) = checkStep := by
    funext c _; rfl
  simp only [hfn, hr]
  rfl

/-- `JwtBase64.decodeBits` rejects any invalid `indexMod4 ≥ 3` on valid URL-Base64 inputs of length `≥ 2`. -/
theorem jwtBase64_decodeBits_invalid_offset (s : ByteArray) (idx : Nat)
    (hlen : 2 ≤ s.size) (hvalid : ∀ i, i < s.size → JwtBase64.value s[i]! true < 64)
    (hidx : 3 ≤ idx) :
    (JwtBase64.decodeBits s idx).1 ≠ ZkFail.success ∧
    (JwtBase64.decodeBits s idx).2 = ByteArray.empty := by
  let checkStep : UInt8 → Option (ZkFail.Fail × ByteArray) × PUnit →
      Id (ForInStep (Option (ZkFail.Fail × ByteArray) × PUnit)) := fun c _ =>
    if (JwtBase64.value c true == 64) = true
    then pure (ForInStep.done (some (ZkFail.invalidInput, ByteArray.empty), ()))
    else pure (ForInStep.yield (none, ()))
  have hloop : (fun r : Option (ZkFail.Fail × ByteArray) × PUnit => r.1 = none)
      (Id.run (forIn s (none, ()) checkStep)) := by
    apply ba_forIn_ind s checkStep (fun _ r => r.1 = none) (fun r => r.1 = none) (none, ()) rfl
      (fun k hk r _ => by
        have hv := hvalid k hk
        rw [getElem!_eq_getElem_of_lt hk] at hv
        have hne : (JwtBase64.value s[k] true == 64) = false := by simp; omega
        simp only [checkStep, hne, Bool.false_eq_true, ↓reduceIte, Id.run_pure])
      (fun _ h => h)
  have hr : (Id.run (forIn s (none, ()) checkStep)).1 = none := hloop
  have h0 : (idx == 0) = false := by simp; omega
  have h1 : (idx == 1) = false := by simp; omega
  have h2 : (idx == 2) = false := by simp; omega
  have hfn : (fun (c : UInt8) (_ : Option (ZkFail.Fail × ByteArray) × PUnit) =>
      if (JwtBase64.value c true == 64) = true
      then pure (ForInStep.done (some (ZkFail.invalidInput, ByteArray.empty), ()))
      else pure (ForInStep.yield (none, ()))) = checkStep := by
    funext c _; rfl
  have heq : JwtBase64.decodeBits s idx = (ZkFail.general "Invalid first_char_offset", ByteArray.empty) := by
    unfold JwtBase64.decodeBits
    have hnotlt : ¬ s.size < 2 := by omega
    simp only [Id.run_bind, hnotlt, ↓reduceIte, hfn, hr]
    simp [h0, h1, h2]
  rw [heq]
  simp [ZkFail.general, ZkFail.success]

end Proofs.EncodingCore.HexBase
