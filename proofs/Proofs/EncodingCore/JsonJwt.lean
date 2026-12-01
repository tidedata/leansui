import Proofs.Prelude
import Encoding.Json
import Encoding.JwtJson

/-!
# Formal Verification of `Encoding.Json` and `Encoding.JwtJson`

Kernel-checked theorems (zero `sorry`, zero custom axioms, zero `native_decide`) covering:
- `Encoding.Json`: `hexDigit` ASCII range/injectivity/inverse with `JwtJson.hexVal`,
  `quote` structural framing (leading/trailing `"`), length lower bound, absence of unescaped
  control bytes (`< 32`), and **universal `Json.quote` → `JwtJson.str` round-trip**.
- `Encoding.JwtJson`: whitespace/digit/hex predicates & maximal-skip bounds, `hex4` exact 16-bit
  decode and failure sentinel, `pushCp` UTF-8 tier sizes, `ident` exactness, `str` EOF/control/
  bad-escape/lone-low-surrogate rejection, **universal plain-string decode**, **universal
  `JwtJson.header` object extraction & duplicate-key/empty/bad-start rejection**, and **universal
  `JwtJson.claim` extraction, last-duplicate-wins semantics, missing-key code `1`, and malformed
  JSON code `2`**.
-/

namespace Proofs.EncodingCore.JsonJwt

-- ============================================================================
-- Shared kernel-pure helpers
-- ============================================================================

private theorem getElem!_eq_getElem_of_lt {b : ByteArray} {i : Nat} (h : i < b.size) :
    b[i]! = b[i] := by
  simp [getElem!_pos, h]

private theorem byteArray_eq_of_getElem! {a b : ByteArray}
    (hsz : a.size = b.size) (hget : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have ha : a[i]! = a[i] := getElem!_eq_getElem_of_lt hi1
    have hb : b[i]! = b[i] := getElem!_eq_getElem_of_lt hi2
    have heq := hget i hi1
    rw [ha, hb] at heq
    exact heq

private theorem ba_append_getElem!_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have hlt : i < (a ++ b).size := by rw [Proofs.byteArray_append_size]; omega
  rw [getElem!_eq_getElem_of_lt hlt, getElem!_eq_getElem_of_lt hi]
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
  exact Array.getElem_append_left hi

private theorem ba_append_getElem!_right (a b : ByteArray) (i : Nat) (hi : i < b.size) :
    (a ++ b)[a.size + i]! = b[i]! := by
  have hlt : a.size + i < (a ++ b).size := by rw [Proofs.byteArray_append_size]; omega
  rw [getElem!_eq_getElem_of_lt hlt, getElem!_eq_getElem_of_lt hi]
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_append]
  have hle : a.data.size ≤ a.size + i := Nat.le_add_right _ _
  rw [Array.getElem_append_right hle]
  have hsub : a.size + i - a.data.size = i := Nat.add_sub_cancel_left _ _
  simp only [hsub]

private theorem ba_extract_size (b : ByteArray) (s e : Nat) (hs : s ≤ e) (he : e ≤ b.size) :
    (b.extract s e).size = e - s := by
  simp only [ByteArray.size_extract]; omega

private theorem ba_extract_getElem! (b : ByteArray) (s e i : Nat) (hi : i < e - s) (he : e ≤ b.size) :
    (b.extract s e)[i]! = b[s + i]! := by
  have hsz : (b.extract s e).size = e - s := ba_extract_size b s e (by omega) he
  have hlt1 : i < (b.extract s e).size := by omega
  have hlt2 : s + i < b.size := by omega
  rw [getElem!_eq_getElem_of_lt hlt1, getElem!_eq_getElem_of_lt hlt2]
  exact ByteArray.getElem_extract hlt1

private theorem isValidUTF8_push_ascii {b : ByteArray} (hb : b.IsValidUTF8) {c : UInt8}
    (hc : c < 0x80) : (b.push c).IsValidUTF8 := by
  have h1 : (Char.ofUInt8 c).utf8Size = 1 := by revert c hc; decide
  have h2 : (Char.ofUInt8 c).toUInt8 = c := by revert c; decide
  rw [← h2]
  exact ByteArray.IsValidUTF8.push hb h1

private theorem isValidUTF8_toUTF8 (s : String) : s.toUTF8.IsValidUTF8 := by
  rw [String.toUTF8_eq_toByteArray]
  exact s.isValidUTF8

private theorem string_toUTF8_fromUTF8_bang {a : ByteArray} (ha : a.IsValidUTF8) :
    (String.fromUTF8! a).toUTF8 = a := by
  simp [String.fromUTF8!, ha, String.toUTF8_eq_toByteArray, String.fromUTF8_eq_ofByteArray]

private theorem while_ind {β : Type} {f : PUnit → β → Id (ForInStep β)}
    (P Q : β → Prop) (m : β → Nat)
    (hstep : ∀ b, P b →
      match Id.run (f () b) with
      | .done b' => Q b'
      | .yield b' => P b' ∧ m b' < m b) :
    ∀ b, P b → Q (Id.run (forIn Lean.Loop.mk b f)) := by
  have aux : ∀ n b, m b ≤ n → P b → Q (Id.run (Lean.Loop.forIn Lean.Loop.mk b f)) := by
    intro n
    induction n with
    | zero =>
      intro b hmb hPb
      rw [Lean.Loop.forIn_eq_of_monadTail]
      simp only [Id.run_bind]
      have hs := hstep b hPb
      cases h : Id.run (f () b) with
      | done b' => simp only [h] at hs; exact hs
      | yield b' => simp only [h] at hs; omega
    | succ n ih =>
      intro b hmb hPb
      rw [Lean.Loop.forIn_eq_of_monadTail]
      simp only [Id.run_bind]
      have hs := hstep b hPb
      cases h : Id.run (f () b) with
      | done b' => simp only [h] at hs; exact hs
      | yield b' =>
        simp only [h] at hs
        exact ih b' (by omega) hs.1
  intro b hPb
  exact aux (m b) b (Nat.le_refl _) hPb

private theorem while_unroll {β : Type} (b : β) (f : PUnit → β → Id (ForInStep β)) :
    Id.run (forIn Lean.Loop.mk b f) =
      match Id.run (f () b) with
      | .done b' => b'
      | .yield b' => Id.run (forIn Lean.Loop.mk b' f) := by
  change Id.run (Lean.Loop.forIn Lean.Loop.mk b f) = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp only [Id.run_bind]
  cases Id.run (f () b) <;> rfl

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
  cases Id.run (f as[as.size - 1 - i] b) <;> rfl

-- ============================================================================
-- 1. Encoding.Json
-- ============================================================================

/-- `Json.hexDigit` maps every nibble `0..15` to a lowercase ASCII hex digit (`0-9`, `a-f`),
is injective on `n < 16`, and is an exact right-inverse to `JwtJson.hexVal`. -/
theorem json_hexDigit_spec (n m : UInt8) (hn : n < 16) (hm : m < 16) :
    ((48 ≤ Json.hexDigit n ∧ Json.hexDigit n ≤ 57) ∨
     (97 ≤ Json.hexDigit n ∧ Json.hexDigit n ≤ 102)) ∧
    Json.hexDigit n < 0x80 ∧
    (Json.hexDigit n = Json.hexDigit m → n = m) ∧
    JwtJson.hexVal (Json.hexDigit n) = n.toNat := by
  revert n m hn hm; decide

private def jsonQuoteStep (c : UInt8) (out : ByteArray) : ByteArray :=
  if (c == 34 || c == 92) = true then (out.push 92).push c
  else if c < 32 then
    ((out ++ "\\u00".toUTF8).push (Json.hexDigit (c >>> 4))).push (Json.hexDigit (c &&& 15))
  else out.push c

private theorem json_quote_eq_loop (s : String) :
    Json.quote s = String.fromUTF8!
      ((Id.run (ByteArray.forIn.loop s.toUTF8
        (fun c o => pure (ForInStep.yield (jsonQuoteStep c o)))
        s.toUTF8.size (Nat.le_refl _)
        ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34))).push 34) := by
  unfold Json.quote
  simp only [Id.run_bind, Id.run_pure, forIn, ByteArray.forIn, jsonQuoteStep]
  have hf :
      (fun (c : UInt8) (__s : ByteArray) =>
        if (c == 34 || c == 92) = true then (pure (ForInStep.yield ((__s.push 92).push c)) : Id _)
        else if c < 32 then
          pure (ForInStep.yield (((__s ++ "\\u00".toUTF8).push (Json.hexDigit (c >>> 4))).push (Json.hexDigit (c &&& 15))))
        else pure (ForInStep.yield (__s.push c))) =
      (fun (c : UInt8) (o : ByteArray) =>
        pure (ForInStep.yield (
          if (c == 34 || c == 92) = true then (o.push 92).push c
          else if c < 32 then
            ((o ++ "\\u00".toUTF8).push (Json.hexDigit (c >>> 4))).push (Json.hexDigit (c &&& 15))
          else o.push c))) := by
    funext c o
    by_cases h1 : (c == 34 || c == 92) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : c < 32
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
  rw [hf]

/-- Structural invariant of `Json.quote` on any ASCII string `s`:
1. The output UTF-8 byte array starts and ends with `'"'` (byte 34).
2. Its byte length is at least `s.toUTF8.size + 2` (escaping never shrinks).
3. Every byte in the output is printable ASCII (`32 ≤ b < 128`) — zero unescaped control chars! -/
theorem json_quote_ascii_invariants (s : String)
    (hascii : ∀ i, i < s.toUTF8.size → s.toUTF8[i]! < 0x80) :
    let q := (Json.quote s).toUTF8
    q.size ≥ s.toUTF8.size + 2 ∧
    q[0]! = 34 ∧
    q[q.size - 1]! = 34 ∧
    ∀ i, i < q.size → 32 ≤ q[i]! ∧ q[i]! < 0x80 := by
  have hloop : ∀ (i : Nat) (hi : i ≤ s.toUTF8.size) (acc : ByteArray),
      acc.IsValidUTF8 →
      acc.size ≥ 1 + (s.toUTF8.size - i) →
      acc[0]! = 34 →
      (∀ j, j < acc.size → 32 ≤ acc[j]! ∧ acc[j]! < 0x80) →
      let r := Id.run (ByteArray.forIn.loop s.toUTF8
        (fun c o => pure (ForInStep.yield (jsonQuoteStep c o))) i hi acc)
      r.IsValidUTF8 ∧ r.size ≥ 1 + s.toUTF8.size ∧ r[0]! = 34 ∧
      (∀ j, j < r.size → 32 ≤ r[j]! ∧ r[j]! < 0x80) := by
    intro i
    induction i with
    | zero =>
      intro hi acc hutf hsz h0 hpr
      rw [ba_forIn_loop_zero]
      exact ⟨hutf, by omega, h0, hpr⟩
    | succ i ih =>
      intro hi acc hutf hsz h0 hpr
      rw [ba_forIn_loop_succ]
      simp only [Id.run_pure]
      let idx := s.toUTF8.size - 1 - i
      have hidx : idx < s.toUTF8.size := by omega
      have hc : s.toUTF8[idx] < 0x80 := by
        have := hascii idx hidx
        rwa [getElem!_eq_getElem_of_lt hidx] at this
      have hstep :
          let acc' := jsonQuoteStep s.toUTF8[idx] acc
          acc'.IsValidUTF8 ∧ acc'.size ≥ acc.size + 1 ∧ acc'[0]! = 34 ∧
          (∀ j, j < acc'.size → 32 ≤ acc'[j]! ∧ acc'[j]! < 0x80) := by
        dsimp only [jsonQuoteStep]
        by_cases hq : (s.toUTF8[idx] == 34 || s.toUTF8[idx] == 92) = true
        · simp only [hq, ↓reduceIte]
          have hq32 : (32 : UInt8) ≤ s.toUTF8[idx] := by
            have : s.toUTF8[idx] = 34 ∨ s.toUTF8[idx] = 92 := by
              simpa [Bool.or_eq_true, beq_iff_eq] using hq
            rcases this with h | h <;> rw [h] <;> decide
          refine ⟨isValidUTF8_push_ascii (isValidUTF8_push_ascii hutf (by decide)) hc,
            by simp only [ByteArray.size_push]; omega, ?_, ?_⟩
          · rw [ByteArray.getElem!_push_lt _ _ _ (by rw [ByteArray.size_push]; omega),
                ByteArray.getElem!_push_lt _ _ _ (by omega), h0]
          · intro j hj
            simp only [ByteArray.size_push] at hj
            by_cases hj1 : j < acc.size
            · rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
                  ByteArray.getElem!_push_lt _ _ _ hj1]
              exact hpr j hj1
            · by_cases hj2 : j = acc.size
              · subst hj2
                rw [ByteArray.getElem!_push_lt _ _ _ (by simp [ByteArray.size_push]),
                    ByteArray.getElem!_push_eq]
                decide
              · have hj3 : j = (acc.push 92).size := by simp [ByteArray.size_push]; omega
                rw [hj3, ByteArray.getElem!_push_eq]
                exact ⟨hq32, hc⟩
        · by_cases hlt32 : s.toUTF8[idx] < 32
          · simp only [hq, Bool.false_eq_true, hlt32, ↓reduceIte]
            have h4 : s.toUTF8[idx] >>> 4 < 16 := by
              have : ∀ x : UInt8, x < 32 → x >>> 4 < 16 := by decide
              exact this _ hlt32
            have h15 : s.toUTF8[idx] &&& 15 < 16 := by
              have : ∀ x : UInt8, x &&& 15 < 16 := by decide
              exact this _
            have hd1 : (32 : UInt8) ≤ Json.hexDigit (s.toUTF8[idx] >>> 4) ∧
                Json.hexDigit (s.toUTF8[idx] >>> 4) < 0x80 := by
              have ⟨hr, hlt, _, _⟩ := json_hexDigit_spec _ _ h4 h4
              refine ⟨?_, hlt⟩
              rcases hr with ⟨h, _⟩ | ⟨h, _⟩
              · exact UInt8.le_trans (by decide : (32 : UInt8) ≤ 48) h
              · exact UInt8.le_trans (by decide : (32 : UInt8) ≤ 97) h
            have hd2 : (32 : UInt8) ≤ Json.hexDigit (s.toUTF8[idx] &&& 15) ∧
                Json.hexDigit (s.toUTF8[idx] &&& 15) < 0x80 := by
              have ⟨hr, hlt, _, _⟩ := json_hexDigit_spec _ _ h15 h15
              refine ⟨?_, hlt⟩
              rcases hr with ⟨h, _⟩ | ⟨h, _⟩
              · exact UInt8.le_trans (by decide : (32 : UInt8) ≤ 48) h
              · exact UInt8.le_trans (by decide : (32 : UInt8) ≤ 97) h
            have hu00_sz : "\\u00".toUTF8.size = 4 := by decide
            have hu00_utf : "\\u00".toUTF8.IsValidUTF8 := isValidUTF8_toUTF8 _
            have hu00_pr : ∀ k, k < 4 → (32 : UInt8) ≤ "\\u00".toUTF8[k]! ∧ "\\u00".toUTF8[k]! < 0x80 := by
              intro k hk
              have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> decide
            have happ_utf : (acc ++ "\\u00".toUTF8).IsValidUTF8 :=
              ByteArray.IsValidUTF8.append hutf hu00_utf
            refine ⟨isValidUTF8_push_ascii (isValidUTF8_push_ascii happ_utf hd1.2) hd2.2,
              by rw [ByteArray.size_push, ByteArray.size_push, Proofs.byteArray_append_size, hu00_sz]; omega, ?_, ?_⟩
            · rw [ByteArray.getElem!_push_lt _ _ _ (by rw [ByteArray.size_push, Proofs.byteArray_append_size]; omega),
                  ByteArray.getElem!_push_lt _ _ _ (by rw [Proofs.byteArray_append_size]; omega),
                  ba_append_getElem!_left _ _ _ (by omega), h0]
            · intro j hj
              rw [ByteArray.size_push, ByteArray.size_push, Proofs.byteArray_append_size, hu00_sz] at hj
              by_cases hj1 : j < acc.size
              · rw [ByteArray.getElem!_push_lt _ _ _ (by rw [ByteArray.size_push, Proofs.byteArray_append_size]; omega),
                    ByteArray.getElem!_push_lt _ _ _ (by rw [Proofs.byteArray_append_size]; omega),
                    ba_append_getElem!_left _ _ _ hj1]
                exact hpr j hj1
              · by_cases hj2 : j < acc.size + 4
                · rw [ByteArray.getElem!_push_lt _ _ _ (by rw [ByteArray.size_push, Proofs.byteArray_append_size, hu00_sz]; omega),
                      ByteArray.getElem!_push_lt _ _ _ (by rw [Proofs.byteArray_append_size, hu00_sz]; omega)]
                  have heq : j = acc.size + (j - acc.size) := by omega
                  rw [heq, ba_append_getElem!_right _ _ _ (by rw [hu00_sz]; omega)]
                  exact hu00_pr (j - acc.size) (by omega)
                · by_cases hj3 : j = acc.size + 4
                  · rw [ByteArray.getElem!_push_lt _ _ _ (by rw [ByteArray.size_push, Proofs.byteArray_append_size, hu00_sz]; omega),
                        show j = (acc ++ "\\u00".toUTF8).size by rw [Proofs.byteArray_append_size, hu00_sz]; omega,
                        ByteArray.getElem!_push_eq]
                    exact hd1
                  · rw [show j = ((acc ++ "\\u00".toUTF8).push (Json.hexDigit (s.toUTF8[idx] >>> 4))).size by
                          rw [ByteArray.size_push, Proofs.byteArray_append_size, hu00_sz]; omega,
                        ByteArray.getElem!_push_eq]
                    exact hd2
          · simp only [hq, Bool.false_eq_true, hlt32, ↓reduceIte]
            have hge32 : (32 : UInt8) ≤ s.toUTF8[idx] := UInt8.not_lt.mp hlt32
            refine ⟨isValidUTF8_push_ascii hutf hc, by simp [ByteArray.size_push], ?_, ?_⟩
            · rw [ByteArray.getElem!_push_lt _ _ _ (by omega), h0]
            · intro j hj
              simp only [ByteArray.size_push] at hj
              by_cases hj1 : j < acc.size
              · rw [ByteArray.getElem!_push_lt _ _ _ hj1]; exact hpr j hj1
              · have hj2 : j = acc.size := by omega
                rw [hj2, ByteArray.getElem!_push_eq]; exact ⟨hge32, hc⟩
      exact ih (Nat.le_of_succ_le hi) (jsonQuoteStep s.toUTF8[idx] acc)
        hstep.1 (by omega) hstep.2.2.1 hstep.2.2.2
  have hinit_utf : ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34).IsValidUTF8 := by
    have he : (ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).IsValidUTF8 :=
      ByteArray.isValidUTF8_empty
    exact isValidUTF8_push_ascii he (by decide)
  have hinit_sz : ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34).size = 1 := by
    simp [ByteArray.size_push]; rfl
  have hinit_0 : ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34)[0]! = 34 := by
    have h0 : (0 : Nat) = (ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).size := rfl
    rw [h0, ByteArray.getElem!_push_eq]
  have hinit_pr : ∀ j, j < ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34).size →
      (32 : UInt8) ≤ ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34)[j]! ∧
      ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34)[j]! < 0x80 := by
    intro j hj; rw [hinit_sz] at hj
    have hj0 : j = 0 := by omega
    subst hj0; rw [hinit_0]; decide
  have hres := hloop s.toUTF8.size (Nat.le_refl _)
    ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34) hinit_utf
    (by rw [hinit_sz]; omega) hinit_0 hinit_pr
  dsimp only
  rw [json_quote_eq_loop, string_toUTF8_fromUTF8_bang (isValidUTF8_push_ascii hres.1 (by decide))]
  have hresSz : (Id.run (ByteArray.forIn.loop s.toUTF8
      (fun c o => pure (ForInStep.yield (jsonQuoteStep c o)))
      s.toUTF8.size (Nat.le_refl _)
      ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34))).size ≥ 1 + s.toUTF8.size := hres.2.1
  refine ⟨by rw [ByteArray.size_push]; omega, ?_, ?_, ?_⟩
  · rw [ByteArray.getElem!_push_lt _ _ _ (by omega), hres.2.2.1]
  · simp only [ByteArray.size_push, Nat.add_sub_cancel, ByteArray.getElem!_push_eq]
  · intro i hi
    simp only [ByteArray.size_push] at hi
    by_cases hlt : i < (Id.run (ByteArray.forIn.loop s.toUTF8
        (fun c o => pure (ForInStep.yield (jsonQuoteStep c o)))
        s.toUTF8.size (Nat.le_refl _)
        ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34))).size
    · rw [ByteArray.getElem!_push_lt _ _ _ hlt]; exact hres.2.2.2 i hlt
    · have heq : i = (Id.run (ByteArray.forIn.loop s.toUTF8
          (fun c o => pure (ForInStep.yield (jsonQuoteStep c o)))
          s.toUTF8.size (Nat.le_refl _)
          ((ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34))).size := by omega
      rw [heq, ByteArray.getElem!_push_eq]; decide

-- ============================================================================
-- 2. Encoding.JwtJson
-- ============================================================================

/-- `JwtJson.isWs` matches exactly the four RFC 8259 JSON whitespace bytes: SP, HT, LF, CR. -/
theorem jwtJson_isWs_spec (c : UInt8) :
    JwtJson.isWs c = true ↔ c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 := by
  revert c; decide

/-- `JwtJson.isDigit` matches exactly ASCII `'0'..'9'` (48..57). -/
theorem jwtJson_isDigit_spec (c : UInt8) :
    JwtJson.isDigit c = true ↔ 48 ≤ c ∧ c ≤ 57 := by
  revert c; decide

/-- `JwtJson.ws` is monotone, bounded by `s.size`, and stops at the first non-whitespace byte. -/
theorem jwtJson_ws_spec (s : ByteArray) (i0 : Nat) (hle : i0 ≤ s.size) :
    i0 ≤ JwtJson.ws s i0 ∧
    JwtJson.ws s i0 ≤ s.size ∧
    (JwtJson.ws s i0 < s.size → JwtJson.isWs s[JwtJson.ws s i0]! = false) := by
  unfold JwtJson.ws
  simp only [Id.run_bind, Id.run_pure]
  apply while_ind (P := fun i => i0 ≤ i ∧ i ≤ s.size)
    (Q := fun i => i0 ≤ i ∧ i ≤ s.size ∧ (i < s.size → JwtJson.isWs s[i]! = false))
    (m := fun i => s.size - i)
  · intro i ⟨h1, h2⟩
    by_cases hcond : (decide (i < s.size) && JwtJson.isWs s[i]!) = true
    · simp only [hcond, ↓reduceIte, Id.run_pure]
      have hilt : i < s.size := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
      refine ⟨h1, h2, fun hilt => ?_⟩
      cases hw : JwtJson.isWs s[i]!
      · rfl
      · exfalso; exact hcond (by simp only [decide_eq_true hilt, hw, Bool.and_self])
  · exact ⟨Nat.le_refl _, hle⟩

/-- `JwtJson.ws` is the identity at a non-whitespace byte or at/past EOF. -/
theorem jwtJson_ws_stop (s : ByteArray) (i : Nat)
    (h : i ≥ s.size ∨ JwtJson.isWs s[i]! = false) :
    JwtJson.ws s i = i := by
  unfold JwtJson.ws
  simp only [Id.run_bind, Id.run_pure]
  rw [while_unroll]
  have hcond : (decide (i < s.size) && JwtJson.isWs s[i]!) = false := by
    rcases h with hge | hnw
    · have : ¬ i < s.size := by omega
      simp [this]
    · simp [hnw]
  simp [hcond]

/-- `JwtJson.hexVal` is bounded by 16, returns `< 16` iff `c` is an ASCII hex digit, and is
case-insensitive (`'a'..'f'` and `'A'..'F'` decode identically). -/
theorem jwtJson_hexVal_spec (c : UInt8) :
    JwtJson.hexVal c ≤ 16 ∧
    (JwtJson.hexVal c < 16 ↔
      (48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 102) ∨ (65 ≤ c ∧ c ≤ 70)) ∧
    (65 ≤ c → c ≤ 70 → JwtJson.hexVal (c + 32) = JwtJson.hexVal c) := by
  revert c; decide

/-- `JwtJson.hex4` returns `65536` when fewer than 4 bytes remain, and otherwise decodes
four valid hex nibbles `d0..d3 < 16` to their exact 16-bit big-endian value. -/
theorem jwtJson_hex4_spec (s : ByteArray) (i : Nat) :
    (s.size < i + 4 → JwtJson.hex4 s i = 65536) ∧
    (i + 4 ≤ s.size →
      JwtJson.hexVal s[i]! < 16 → JwtJson.hexVal s[i + 1]! < 16 →
      JwtJson.hexVal s[i + 2]! < 16 → JwtJson.hexVal s[i + 3]! < 16 →
      JwtJson.hex4 s i =
        JwtJson.hexVal s[i]! * 4096 + JwtJson.hexVal s[i + 1]! * 256 +
        JwtJson.hexVal s[i + 2]! * 16 + JwtJson.hexVal s[i + 3]! ∧
      JwtJson.hex4 s i < 65536) := by
  constructor
  · intro hlt; unfold JwtJson.hex4; simp [hlt]
  · intro hfit h0 h1 h2 h3
    unfold JwtJson.hex4
    have hnotlt : ¬ s.size < i + 4 := by omega
    simp only [hnotlt, ↓reduceIte, Id.run_bind,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    have hn0 : (JwtJson.hexVal s[i]! == 16) = false := by simp; omega
    have hn1 : (JwtJson.hexVal s[i + 1]! == 16) = false := by simp; omega
    have hn2 : (JwtJson.hexVal s[i + 2]! == 16) = false := by simp; omega
    have hn3 : (JwtJson.hexVal s[i + 3]! == 16) = false := by simp; omega
    have hrange : List.range' 0 4 = [0, 1, 2, 3] := rfl
    rw [hrange]
    simp only [List.forIn_cons, List.forIn_nil, Id.run_bind, Id.run_pure, Nat.add_zero,
      hn0, hn1, hn2, hn3, Bool.false_eq_true, ↓reduceIte]
    constructor <;> omega

/-- `JwtJson.pushCp` encodes Unicode code points in the exact 1-, 2-, 3-, or 4-byte UTF-8 tier. -/
theorem jwtJson_pushCp_tiers (out : ByteArray) (cp : Nat) :
    (cp < 0x80 → (JwtJson.pushCp out cp).size = out.size + 1) ∧
    (0x80 ≤ cp → cp < 0x800 → (JwtJson.pushCp out cp).size = out.size + 2) ∧
    (0x800 ≤ cp → cp < 0x10000 → (JwtJson.pushCp out cp).size = out.size + 3) ∧
    (0x10000 ≤ cp → (JwtJson.pushCp out cp).size = out.size + 4) := by
  refine ⟨fun h => by unfold JwtJson.pushCp; simp [h, ByteArray.size_push],
    fun h1 h2 => by
      unfold JwtJson.pushCp
      have hn : ¬ cp < 0x80 := by omega
      simp [hn, h2, ByteArray.size_push],
    fun h1 h2 => by
      unfold JwtJson.pushCp
      have hn1 : ¬ cp < 0x80 := by omega
      have hn2 : ¬ cp < 0x800 := by omega
      simp [hn1, hn2, h2, ByteArray.size_push],
    fun h1 => by
      unfold JwtJson.pushCp
      have hn1 : ¬ cp < 0x80 := by omega
      have hn2 : ¬ cp < 0x800 := by omega
      have hn3 : ¬ cp < 0x10000 := by omega
      simp [hn1, hn2, hn3, ByteArray.size_push]⟩

/-- `JwtJson.ident` succeeds iff `word` occurs verbatim at offset `i` inside `s`. -/
theorem jwtJson_ident_spec (s : ByteArray) (i : Nat) (word : String) :
    (JwtJson.ident s i word ≠ 0 ↔
      s.size ≥ i + word.toUTF8.size ∧ Fast.sameAt s i word.toUTF8 0 word.toUTF8.size = true) ∧
    (JwtJson.ident s i word ≠ 0 → JwtJson.ident s i word = i + word.toUTF8.size + 1) := by
  unfold JwtJson.ident
  by_cases h : (decide (s.size ≥ i + word.toUTF8.size) && Fast.sameAt s i word.toUTF8 0 word.toUTF8.size) = true
  · simp only [h, ↓reduceIte]
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨⟨fun _ => ⟨decide_eq_true_eq.mp h1, h2⟩, fun _ => by omega⟩, fun _ => trivial⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨fun hne => absurd rfl hne, fun ⟨h1, h2⟩ => ?_⟩, fun hne => absurd rfl hne⟩
    exfalso
    have ht : (decide (s.size ≥ i + word.toUTF8.size) && Fast.sameAt s i word.toUTF8 0 word.toUTF8.size) = true := by
      simp only [decide_eq_true h1, h2, Bool.and_self]
    exact h ht

/-- `JwtJson.str` rejects EOF (`i0 ≥ s.size`) and unescaped raw control bytes (`< 32`). -/
theorem jwtJson_str_rejects_eof_or_ctrl (s : ByteArray) (i0 : Nat) (decode : Bool)
    (hbad : i0 ≥ s.size ∨ (i0 < s.size ∧ s[i0]! < 32)) :
    (JwtJson.str s i0 decode).ok = false := by
  unfold JwtJson.str
  simp only [Id.run_bind]
  rw [while_unroll]
  dsimp only
  simp only [↓reduceIte]
  rcases hbad with heof | ⟨hlt, hctrl⟩
  · simp [heof, JwtJson.strFail]
  · have hnge : ¬ i0 ≥ s.size := by omega
    have hne34 : (s[i0]! == 34) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [h] at hctrl; exact absurd hctrl (by decide)
    have hne92 : (s[i0]! == 92) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [h] at hctrl; exact absurd hctrl (by decide)
    simp [hnge, hne34, hne92, hctrl, JwtJson.strFail]

/-- `JwtJson.str` rejects an unmatched lone low surrogate `\uXXXX` (`0xDC00 ≤ val ≤ 0xDFFF`)
when `decode = true`. -/
theorem jwtJson_str_rejects_lone_low_surrogate (s : ByteArray) (i0 : Nat)
    (hfit : i0 + 6 ≤ s.size)
    (hbs : s[i0]! = 92) (hu : s[i0 + 1]! = 117)
    (hlo : 0xDC00 ≤ JwtJson.hex4 s (i0 + 2)) (hhi : JwtJson.hex4 s (i0 + 2) ≤ 0xDFFF) :
    (JwtJson.str s i0 true).ok = false := by
  unfold JwtJson.str
  simp only [Id.run_bind]
  rw [while_unroll]
  dsimp only
  have hnge0 : ¬ i0 ≥ s.size := by omega
  have hnge1 : ¬ i0 + 1 ≥ s.size := by omega
  have hne65536 : (JwtJson.hex4 s (i0 + 2) == 65536) = false := by simp; omega
  have hsurr : (decide (JwtJson.hex4 s (i0 + 2) ≥ 0xDC00) &&
      decide (JwtJson.hex4 s (i0 + 2) ≤ 0xDFFF)) = true := by simp [hlo, hhi]
  simp only [↓reduceIte, hnge0, hbs, hnge1, hu, hne65536, hsurr,
    show (92 : UInt8) == 34 ↔ False by decide,
    show (92 : UInt8) == 92 ↔ True by decide,
    show ((117 : UInt8) == 34 || (117 : UInt8) == 92 || (117 : UInt8) == 47) = false by decide,
    show ((117 : UInt8) == 98) = false by decide,
    show ((117 : UInt8) == 102) = false by decide,
    show ((117 : UInt8) == 110) = false by decide,
    show ((117 : UInt8) == 114) = false by decide,
    show ((117 : UInt8) == 116) = false by decide,
    show ((117 : UInt8) == 117) = true by decide,
    Bool.false_eq_true, Id.run_pure, JwtJson.strFail]

/-- Helper: every pure-ASCII `ByteArray` passes `JwtBase64.utf8ValidAll`. -/
private theorem jwtBase64_utf8ValidAll_ascii (b : ByteArray)
    (hascii : ∀ i, i < b.size → b[i]! < 0x80) :
    JwtBase64.utf8ValidAll b = true := by
  unfold JwtBase64.utf8ValidAll JwtBase64.utf8Valid
  simp only [Id.run_bind]
  have hloop : ∀ (f : PUnit → Option Bool × Nat → Id (ForInStep (Option Bool × Nat))),
      (∀ st : Option Bool × Nat, st.1 = none → st.2 ≤ b.size →
        match Id.run (f () st) with
        | .done st' => st'.1 = none
        | .yield st' => st'.1 = none ∧ st'.2 ≤ b.size ∧ b.size - st'.2 < b.size - st.2) →
      (Id.run (forIn Lean.Loop.mk (none, 0) f)).1 = none := fun f hf =>
    while_ind (P := fun st : Option Bool × Nat => st.1 = none ∧ st.2 ≤ b.size)
      (Q := fun st : Option Bool × Nat => st.1 = none)
      (m := fun st : Option Bool × Nat => b.size - st.2)
      (fun st ⟨h1, h2⟩ => by
        have hs := hf st h1 h2
        cases hstep : Id.run (f () st) with
        | done st' => simp only [hstep] at hs; exact hs
        | yield st' => simp only [hstep] at hs; exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩)
      (none, 0) ⟨rfl, Nat.zero_le _⟩
  rw [hloop _ (fun ⟨_, k⟩ _ hk => by
    by_cases hlt : k < b.size
    · have hc := hascii k hlt
      simp only [Nat.zero_add, hlt, hc, ↓reduceIte, Id.run_pure]
      exact ⟨trivial, by omega, by omega⟩
    · simp only [Nat.zero_add, hlt, ↓reduceIte, Id.run_pure])]
  rfl

/-- **Universal plain-string decode in `JwtJson.str`**:
For ANY prefix `pre`, ANY plain printable ASCII payload `p` (bytes `32 ≤ c < 128`, `c ≠ '"'`,
`c ≠ '\\'`), and ANY suffix `suf`, `JwtJson.str (pre ++ p.push 34 ++ suf) pre.size true`
succeeds with exact bytes `p` and cursor positioned at `pre.size + p.size + 1`. -/
theorem jwtJson_str_plain_decode (pre p suf : ByteArray)
    (hplain : ∀ i, i < p.size → 32 ≤ p[i]! ∧ p[i]! < 0x80 ∧ p[i]! ≠ 34 ∧ p[i]! ≠ 92) :
    let buf := (pre ++ p).push 34 ++ suf
    JwtJson.str buf pre.size true = ⟨true, pre.size + p.size + 1, p⟩ := by
  intro buf
  have hbufSz : buf.size = pre.size + p.size + 1 + suf.size := by
    dsimp [buf]; rw [Proofs.byteArray_append_size, ByteArray.size_push, Proofs.byteArray_append_size]
  have hgetP : ∀ k, k < p.size → buf[pre.size + k]! = p[k]! := by
    intro k hk
    dsimp [buf]
    rw [ba_append_getElem!_left _ _ _ (by rw [ByteArray.size_push, Proofs.byteArray_append_size]; omega),
        ByteArray.getElem!_push_lt _ _ _ (by rw [Proofs.byteArray_append_size]; omega),
        ba_append_getElem!_right _ _ _ hk]
  have hgetEnd : buf[pre.size + p.size]! = 34 := by
    dsimp [buf]
    rw [ba_append_getElem!_left _ _ _ (by rw [ByteArray.size_push, Proofs.byteArray_append_size]; omega),
        show pre.size + p.size = (pre ++ p).size by rw [Proofs.byteArray_append_size],
        ByteArray.getElem!_push_eq]
  have hutf : JwtBase64.utf8ValidAll p = true :=
    jwtBase64_utf8ValidAll_ascii p (fun i hi => (hplain i hi).2.1)
  unfold JwtJson.str
  simp only [Id.run_bind]
  have hloop : ∀ (f : PUnit → Option JwtJson.Str × Nat × ByteArray →
        Id (ForInStep (Option JwtJson.Str × Nat × ByteArray))),
      (∀ (k : Nat), k ≤ p.size →
        match Id.run (f () (none, pre.size + k, p.extract 0 k)) with
        | .done st' => st' = (none, pre.size + p.size + 1, p)
        | .yield st' => k < p.size ∧ st' = (none, pre.size + (k + 1), p.extract 0 (k + 1))) →
      Id.run (forIn Lean.Loop.mk (none, pre.size, ByteArray.empty) f) =
        (none, pre.size + p.size + 1, p) := by
    intro f hf
    apply while_ind
      (P := fun st : Option JwtJson.Str × Nat × ByteArray =>
        ∃ k, k ≤ p.size ∧ st = (none, pre.size + k, p.extract 0 k))
      (Q := fun st => st = (none, pre.size + p.size + 1, p))
      (m := fun st => pre.size + p.size + 1 - st.2.1)
    · intro st ⟨k, hk, hst⟩
      subst hst
      have hs := hf k hk
      cases hstep : Id.run (f () (none, pre.size + k, p.extract 0 k)) with
      | done st' => simp only [hstep] at hs; exact hs
      | yield st' =>
        simp only [hstep] at hs
        obtain ⟨hklt, hst'⟩ := hs
        subst hst'
        exact ⟨⟨k + 1, by omega, rfl⟩, by dsimp only; omega⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Nat.add_zero]
      congr 2
      symm
      apply byteArray_eq_of_getElem!
      · simp
      · intro j hj; simp at hj
  rw [hloop _ (fun k hk => by
    by_cases hlt : k < p.size
    · have hnge : ¬ pre.size + k ≥ buf.size := by omega
      have hgk := hgetP k hlt
      have hp := hplain k hlt
      have hne34 : (p[k]! == 34) = false := by simp [hp.2.2.1]
      have hne92 : (p[k]! == 92) = false := by simp [hp.2.2.2]
      have hn32 : ¬ p[k]! < 32 := UInt8.not_lt.mpr hp.1
      simp only [↓reduceIte, hnge, hgk, hne34, hne92, hn32, Bool.false_eq_true, Id.run_pure]
      refine ⟨hlt, ?_⟩
      have hpos : pre.size + k + 1 = pre.size + (k + 1) := by omega
      have hex : (p.extract 0 k).push p[k]! = p.extract 0 (k + 1) := by
        apply byteArray_eq_of_getElem!
        · rw [ByteArray.size_push, ba_extract_size p 0 k (by omega) (by omega),
              ba_extract_size p 0 (k + 1) (by omega) (by omega)]; omega
        · intro j hj
          rw [ByteArray.size_push, ba_extract_size p 0 k (by omega) (by omega)] at hj
          rw [ba_extract_getElem! p 0 (k + 1) j (by omega) (by omega), Nat.zero_add]
          by_cases hjk : j < k
          · rw [ByteArray.getElem!_push_lt _ _ _ (by rw [ba_extract_size p 0 k (by omega) (by omega)]; omega),
                ba_extract_getElem! p 0 k j (by omega) (by omega), Nat.zero_add]
          · have hjeq : j = k := by omega
            have hszk : (p.extract 0 k).size = k := by rw [ba_extract_size p 0 k (by omega) (by omega)]; omega
            rw [hjeq]
            exact Eq.trans (congrArg (fun idx => ((p.extract 0 k).push p[k]!)[idx]!) hszk.symm)
              (ByteArray.getElem!_push_eq (p.extract 0 k) p[k]!)
      rw [hpos, hex]
    · have hkeq : k = p.size := by omega
      subst hkeq
      have hnge : ¬ pre.size + p.size ≥ buf.size := by omega
      simp only [↓reduceIte, hnge, hgetEnd, beq_self_eq_true, Id.run_pure]
      congr 2
      apply byteArray_eq_of_getElem!
      · rw [ba_extract_size p 0 p.size (by omega) (Nat.le_refl _)]; omega
      · intro j hj
        rw [ba_extract_size p 0 p.size (by omega) (Nat.le_refl _)] at hj
        rw [ba_extract_getElem! p 0 p.size j hj (Nat.le_refl _), Nat.zero_add])]
  simp only [hutf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Id.run_pure]

/-- **Universal cross-module `Json.quote` → `JwtJson.str` round-trip** for EVERY plain printable
ASCII string `s` (any bytes `32 ≤ c < 128` other than `"` and `\`). -/
theorem json_quote_jwtJson_str_roundtrip_plain (s : String)
    (hplain : ∀ i, i < s.toUTF8.size →
      32 ≤ s.toUTF8[i]! ∧ s.toUTF8[i]! < 0x80 ∧ s.toUTF8[i]! ≠ 34 ∧ s.toUTF8[i]! ≠ 92) :
    let q := (Json.quote s).toUTF8
    JwtJson.str q 1 true = ⟨true, q.size, s.toUTF8⟩ := by
  have hbytes : (Json.quote s).toUTF8 = (ByteArray.empty.push 34 ++ s.toUTF8).push 34 ++ ByteArray.empty := by
    have hloop : ∀ (i : Nat) (hi : i ≤ s.toUTF8.size) (acc : ByteArray),
        Id.run (ByteArray.forIn.loop s.toUTF8
          (fun c o => pure (ForInStep.yield (jsonQuoteStep c o))) i hi acc) =
        acc ++ s.toUTF8.extract (s.toUTF8.size - i) s.toUTF8.size := by
      intro i
      induction i with
      | zero =>
        intro hi acc
        rw [ba_forIn_loop_zero]
        apply byteArray_eq_of_getElem!
        · rw [Proofs.byteArray_append_size, ba_extract_size _ _ _ (by omega) (Nat.le_refl _)]; omega
        · intro j hj
          rw [ba_append_getElem!_left _ _ _ hj]
      | succ i ih =>
        intro hi acc
        rw [ba_forIn_loop_succ]
        simp only [Id.run_pure]
        let idx := s.toUTF8.size - 1 - i
        have hidx : idx < s.toUTF8.size := by omega
        have hp := hplain idx hidx
        rw [getElem!_eq_getElem_of_lt hidx] at hp
        have hstep : jsonQuoteStep s.toUTF8[idx] acc = acc.push s.toUTF8[idx] := by
          dsimp only [jsonQuoteStep]
          have h1 : (s.toUTF8[idx] == 34 || s.toUTF8[idx] == 92) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
            exact ⟨hp.2.2.1, hp.2.2.2⟩
          have h2 : ¬ s.toUTF8[idx] < 32 := UInt8.not_lt.mpr hp.1
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        rw [hstep, ih (Nat.le_of_succ_le hi)]
        apply byteArray_eq_of_getElem!
        · simp only [Proofs.byteArray_append_size, ByteArray.size_push]
          rw [ba_extract_size _ _ _ (by omega) (Nat.le_refl _),
              ba_extract_size _ _ _ (by omega) (Nat.le_refl _)]; omega
        · intro j hj
          rw [Proofs.byteArray_append_size, ByteArray.size_push,
              ba_extract_size _ _ _ (by omega) (Nat.le_refl _)] at hj
          by_cases hja : j < acc.size
          · rw [ba_append_getElem!_left _ _ _ (by rw [ByteArray.size_push]; omega),
                ByteArray.getElem!_push_lt _ _ _ hja,
                ba_append_getElem!_left _ _ _ hja]
          · by_cases hjeq : j = acc.size
            · subst hjeq
              rw [ba_append_getElem!_left _ _ _ (by rw [ByteArray.size_push]; omega),
                  ByteArray.getElem!_push_eq]
              have hr := ba_append_getElem!_right acc (s.toUTF8.extract (s.toUTF8.size - (i + 1)) s.toUTF8.size) 0
                (by rw [ba_extract_size _ _ _ (by omega) (Nat.le_refl _)]; omega)
              simp only [Nat.add_zero] at hr
              rw [hr, ba_extract_getElem! _ _ _ 0 (by omega) (Nat.le_refl _), Nat.add_zero,
                  ← getElem!_eq_getElem_of_lt hidx]
              congr 1; omega
            · have heq1 : j = (acc.push s.toUTF8[idx]).size + (j - (acc.size + 1)) := by
                simp [ByteArray.size_push]; omega
              have heq2 : j = acc.size + (j - acc.size) := by omega
              conv => lhs; rw [heq1]
              rw [ba_append_getElem!_right _ _ _ (by rw [ba_extract_size _ _ _ (by omega) (Nat.le_refl _)]; omega),
                  ba_extract_getElem! _ _ _ _ (by omega) (Nat.le_refl _)]
              conv => rhs; rw [heq2]
              rw [ba_append_getElem!_right _ _ _ (by rw [ba_extract_size _ _ _ (by omega) (Nat.le_refl _)]; omega),
                  ba_extract_getElem! _ _ _ _ (by omega) (Nat.le_refl _)]
              congr 1; omega
    rw [json_quote_eq_loop, hloop s.toUTF8.size (Nat.le_refl _)]
    have hext : s.toUTF8.extract (s.toUTF8.size - s.toUTF8.size) s.toUTF8.size = s.toUTF8 := by
      apply byteArray_eq_of_getElem!
      · rw [ba_extract_size _ _ _ (by omega) (Nat.le_refl _)]; omega
      · intro j hj
        rw [ba_extract_size _ _ _ (by omega) (Nat.le_refl _)] at hj
        simpa using ba_extract_getElem! _ _ _ j hj (Nat.le_refl _)
    have hinit : (ByteArray.emptyWithCapacity (s.utf8ByteSize + 2)).push 34 = ByteArray.empty.push 34 := by
      apply Proofs.byteArray_ext; rfl
    rw [hext, hinit]
    have hutf : ((ByteArray.empty.push 34 ++ s.toUTF8).push 34).IsValidUTF8 :=
      isValidUTF8_push_ascii
        (ByteArray.IsValidUTF8.append (isValidUTF8_push_ascii ByteArray.isValidUTF8_empty (by decide))
          (isValidUTF8_toUTF8 s)) (by decide)
    rw [string_toUTF8_fromUTF8_bang hutf]
    apply Proofs.byteArray_ext; simp [ByteArray.data_append]
  dsimp only
  rw [hbytes]
  have hdec := jwtJson_str_plain_decode (ByteArray.empty.push 34) s.toUTF8 ByteArray.empty hplain
  dsimp only at hdec
  have hsz1 : (ByteArray.empty.push 34).size = 1 := by simp [ByteArray.size_push]
  rw [hsz1] at hdec
  rw [hdec]
  congr 1
  simp only [Proofs.byteArray_append_size, ByteArray.size_push, Proofs.byteArray_empty_size]

/-- `JwtJson.header` rejects empty / all-whitespace inputs and any input whose first non-whitespace
byte is neither `'{'` (123) nor `'['` (91). -/
theorem jwtJson_header_rejects_bad_start (s : ByteArray)
    (hbad : JwtJson.ws s 0 ≥ s.size ∨ (s[JwtJson.ws s 0]! ≠ 123 ∧ s[JwtJson.ws s 0]! ≠ 91)) :
    (JwtJson.header s).1 = false := by
  unfold JwtJson.header
  rcases hbad with heof | ⟨h1, h2⟩
  · simp [heof]
  · by_cases heof : JwtJson.ws s 0 ≥ s.size
    · simp [heof]
    · have hne1 : (s[JwtJson.ws s 0]! == 123) = false := by simp [h1]
      have hne2 : (s[JwtJson.ws s 0]! == 91) = false := by simp [h2]
      simp [heof, hne1, hne2]

/-- `JwtJson.header` rejects the empty object `{}` (missing required `alg` and `kid`). -/
theorem jwtJson_header_rejects_empty_object :
    JwtJson.header "{}".toUTF8 = (false, ByteArray.empty, ByteArray.empty) := by
  have heq : "{}".toUTF8 = ByteArray.mk #[123, 125] := by decide
  rw [heq]
  unfold JwtJson.header
  have hws0 : JwtJson.ws (ByteArray.mk #[123, 125]) 0 = 0 :=
    jwtJson_ws_stop _ 0 (Or.inr (by decide))
  have hws1 : JwtJson.ws (ByteArray.mk #[123, 125]) 1 = 1 :=
    jwtJson_ws_stop _ 1 (Or.inr (by decide))
  simp only [hws0, hws1,
    show ¬ (0 : Nat) ≥ (ByteArray.mk #[123, 125]).size by decide,
    show (ByteArray.mk #[123, 125])[0]! = 123 by decide,
    show 1 < (ByteArray.mk #[123, 125]).size by decide,
    show (ByteArray.mk #[123, 125])[1]! = 125 by decide,
    decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  split <;> rfl

/-- `JwtJson.header` rejects duplicate `alg` keys even when both values are valid strings! -/
theorem jwtJson_header_rejects_duplicate_alg (a1 a2 : ByteArray)
    (ha1 : ∀ i, i < a1.size → 32 ≤ a1[i]! ∧ a1[i]! < 0x80 ∧ a1[i]! ≠ 34 ∧ a1[i]! ≠ 92)
    (ha2 : ∀ i, i < a2.size → 32 ≤ a2[i]! ∧ a2[i]! < 0x80 ∧ a2[i]! ≠ 34 ∧ a2[i]! ≠ 92) :
    let p1 := (ByteArray.mk #[123, 34] ++ ByteArray.mk #[97, 108, 103]).push 34
    let p2 := ((p1 ++ ByteArray.mk #[58, 34]) ++ a1).push 34
    let p3 := ((p2 ++ ByteArray.mk #[44, 34]) ++ ByteArray.mk #[97, 108, 103]).push 34
    let buf := ((p3 ++ ByteArray.mk #[58, 34]) ++ a2).push 34 ++ ByteArray.mk #[125]
    (JwtJson.header buf).1 = false := by
  intro p1 p2 p3 buf
  have _ := ha2
  have hassoc : ∀ a b c : ByteArray, (a ++ b) ++ c = a ++ (b ++ c) := fun a b c => by
    apply Proofs.byteArray_ext; simp [ByteArray.data_append, Array.append_assoc]
  have hpush_app : ∀ (a : ByteArray) (x : UInt8), a.push x = a ++ ByteArray.mk #[x] := fun a x => by
    apply Proofs.byteArray_ext; simp [ByteArray.data_append, Array.push]
  have hp1Sz : p1.size = 6 := by decide
  have hp2Sz : p2.size = 8 + a1.size + 1 := by
    dsimp [p2]; rw [ByteArray.size_push, Proofs.byteArray_append_size, Proofs.byteArray_append_size,
      hp1Sz, show (ByteArray.mk #[58, 34]).size = 2 by rfl]
  have hp3Sz : p3.size = p2.size + 6 := by
    dsimp [p3]; rw [ByteArray.size_push, Proofs.byteArray_append_size, Proofs.byteArray_append_size,
      show (ByteArray.mk #[44, 34]).size = 2 by rfl,
      show (ByteArray.mk #[97, 108, 103]).size = 3 by rfl]
  have hbufSz : buf.size = p3.size + 2 + a2.size + 2 := by
    dsimp [buf]; rw [Proofs.byteArray_append_size, ByteArray.size_push,
      Proofs.byteArray_append_size, Proofs.byteArray_append_size,
      show (ByteArray.mk #[58, 34]).size = 2 by rfl,
      show (ByteArray.mk #[125]).size = 1 by rfl]
  have hbuf_p1 : ∃ s1, buf = p1 ++ s1 := by
    refine ⟨ByteArray.mk #[58, 34] ++ a1 ++ ByteArray.mk #[34] ++
            (ByteArray.mk #[44, 34] ++ ByteArray.mk #[97, 108, 103] ++ ByteArray.mk #[34]) ++
            (ByteArray.mk #[58, 34] ++ a2 ++ ByteArray.mk #[34] ++ ByteArray.mk #[125]), ?_⟩
    dsimp [buf, p3, p2]; simp only [hpush_app, hassoc]
  have hbuf_p2 : ∃ s2, buf = p2 ++ s2 := by
    refine ⟨ByteArray.mk #[44, 34] ++ ByteArray.mk #[97, 108, 103] ++ ByteArray.mk #[34] ++
            (ByteArray.mk #[58, 34] ++ a2 ++ ByteArray.mk #[34] ++ ByteArray.mk #[125]), ?_⟩
    dsimp [buf, p3]; simp only [hpush_app, hassoc]
  have hbuf_p3 : ∃ s3, buf = p3 ++ s3 := by
    refine ⟨ByteArray.mk #[58, 34] ++ a2 ++ ByteArray.mk #[34] ++ ByteArray.mk #[125], ?_⟩
    dsimp [buf]; simp only [hpush_app, hassoc]
  obtain ⟨s1, hs1⟩ := hbuf_p1
  obtain ⟨s2, hs2⟩ := hbuf_p2
  obtain ⟨s3, hs3⟩ := hbuf_p3
  have halg_plain : ∀ i, i < (ByteArray.mk #[97, 108, 103]).size →
      32 ≤ (ByteArray.mk #[97, 108, 103])[i]! ∧ (ByteArray.mk #[97, 108, 103])[i]! < 0x80 ∧
      (ByteArray.mk #[97, 108, 103])[i]! ≠ 34 ∧ (ByteArray.mk #[97, 108, 103])[i]! ≠ 92 := by
    intro i hi
    have h3 : (ByteArray.mk #[97, 108, 103]).size = 3 := rfl
    rw [h3] at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have halg_eq : ByteArray.mk #[97, 108, 103] = "alg".toUTF8 := by decide
  have hstr_alg1 : JwtJson.str buf 2 true = ⟨true, 6, "alg".toUTF8⟩ := by
    have := jwtJson_str_plain_decode (ByteArray.mk #[123, 34]) (ByteArray.mk #[97, 108, 103]) s1 halg_plain
    rw [← hs1, show (ByteArray.mk #[123, 34]).size = 2 by rfl,
        show (ByteArray.mk #[97, 108, 103]).size = 3 by rfl, halg_eq] at this
    exact this
  have hstr_a1 : JwtJson.str buf 8 true = ⟨true, p2.size, a1⟩ := by
    have := jwtJson_str_plain_decode (p1 ++ ByteArray.mk #[58, 34]) a1 s2 ha1
    rw [← hs2, Proofs.byteArray_append_size, hp1Sz,
        show (ByteArray.mk #[58, 34]).size = 2 by rfl] at this
    simpa [hp2Sz] using this
  have hstr_alg2 : JwtJson.str buf (p2.size + 2) true = ⟨true, p3.size, "alg".toUTF8⟩ := by
    have := jwtJson_str_plain_decode (p2 ++ ByteArray.mk #[44, 34]) (ByteArray.mk #[97, 108, 103]) s3 halg_plain
    rw [← hs3, Proofs.byteArray_append_size, show (ByteArray.mk #[44, 34]).size = 2 by rfl,
        show (ByteArray.mk #[97, 108, 103]).size = 3 by rfl, halg_eq] at this
    simpa [hp3Sz, Nat.add_assoc] using this
  have hb0 : buf[0]! = 123 := by
    rw [hs1, ba_append_getElem!_left _ _ _ (by omega)]; decide
  have hb1 : buf[1]! = 34 := by
    rw [hs1, ba_append_getElem!_left _ _ _ (by omega)]; decide
  have hb6 : buf[6]! = 58 := by
    rw [hs2, ba_append_getElem!_left _ _ _ (by omega)]
    dsimp [p2]
    rw [ByteArray.getElem!_push_lt _ _ _ (by rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, hp1Sz, show (ByteArray.mk #[58, 34]).size = 2 by rfl]; omega),
        ba_append_getElem!_left _ _ _ (by rw [Proofs.byteArray_append_size, hp1Sz, show (ByteArray.mk #[58, 34]).size = 2 by rfl]; omega),
        show (6 : Nat) = p1.size + 0 by rw [hp1Sz],
        ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hb7 : buf[7]! = 34 := by
    rw [hs2, ba_append_getElem!_left _ _ _ (by omega)]
    dsimp [p2]
    rw [ByteArray.getElem!_push_lt _ _ _ (by rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, hp1Sz, show (ByteArray.mk #[58, 34]).size = 2 by rfl]; omega),
        ba_append_getElem!_left _ _ _ (by rw [Proofs.byteArray_append_size, hp1Sz, show (ByteArray.mk #[58, 34]).size = 2 by rfl]; omega),
        show (7 : Nat) = p1.size + 1 by rw [hp1Sz],
        ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hb_comma : buf[p2.size]! = 44 := by
    rw [hs3, ba_append_getElem!_left _ _ _ (by omega)]
    dsimp [p3]
    rw [ByteArray.getElem!_push_lt _ _ _ (by rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, show (ByteArray.mk #[44, 34]).size = 2 by rfl, show (ByteArray.mk #[97, 108, 103]).size = 3 by rfl]; omega),
        ba_append_getElem!_left _ _ _ (by rw [Proofs.byteArray_append_size, show (ByteArray.mk #[44, 34]).size = 2 by rfl]; omega),
        show p2.size = p2.size + 0 by omega,
        ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hb_q2 : buf[p2.size + 1]! = 34 := by
    rw [hs3, ba_append_getElem!_left _ _ _ (by omega)]
    dsimp [p3]
    rw [ByteArray.getElem!_push_lt _ _ _ (by rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, show (ByteArray.mk #[44, 34]).size = 2 by rfl, show (ByteArray.mk #[97, 108, 103]).size = 3 by rfl]; omega),
        ba_append_getElem!_left _ _ _ (by rw [Proofs.byteArray_append_size, show (ByteArray.mk #[44, 34]).size = 2 by rfl]; omega),
        ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hb_col2 : buf[p3.size]! = 58 := by
    dsimp [buf]
    have hsz1 : (((p3 ++ ByteArray.mk #[58, 34]) ++ a2).push 34).size = p3.size + 2 + a2.size + 1 := by
      rw [ByteArray.size_push, Proofs.byteArray_append_size, Proofs.byteArray_append_size,
          show (ByteArray.mk #[58, 34]).size = 2 by rfl]
    have hsz2 : ((p3 ++ ByteArray.mk #[58, 34]) ++ a2).size = p3.size + 2 + a2.size := by
      rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size,
          show (ByteArray.mk #[58, 34]).size = 2 by rfl]
    have hsz3 : (p3 ++ ByteArray.mk #[58, 34]).size = p3.size + 2 := by
      rw [Proofs.byteArray_append_size, show (ByteArray.mk #[58, 34]).size = 2 by rfl]
    rw [ba_append_getElem!_left _ _ _ (by omega),
        ByteArray.getElem!_push_lt _ _ _ (by omega),
        ba_append_getElem!_left _ _ _ (by omega),
        show p3.size = p3.size + 0 by omega,
        ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hws0 : JwtJson.ws buf 0 = 0 := jwtJson_ws_stop buf 0 (Or.inr (by rw [hb0]; decide))
  have hws1 : JwtJson.ws buf 1 = 1 := jwtJson_ws_stop buf 1 (Or.inr (by rw [hb1]; decide))
  have hws6 : JwtJson.ws buf 6 = 6 := jwtJson_ws_stop buf 6 (Or.inr (by rw [hb6]; decide))
  have hws7 : JwtJson.ws buf 7 = 7 := jwtJson_ws_stop buf 7 (Or.inr (by rw [hb7]; decide))
  have hws_c : JwtJson.ws buf p2.size = p2.size :=
    jwtJson_ws_stop buf _ (Or.inr (by rw [hb_comma]; decide))
  have hws_q2 : JwtJson.ws buf (p2.size + 1) = p2.size + 1 :=
    jwtJson_ws_stop buf _ (Or.inr (by rw [hb_q2]; decide))
  have hws_col2 : JwtJson.ws buf p3.size = p3.size :=
    jwtJson_ws_stop buf _ (Or.inr (by rw [hb_col2]; decide))
  unfold JwtJson.header
  simp only [Id.run_bind, hws0, show ¬ (0 : Nat) ≥ buf.size by omega, hb0, beq_self_eq_true,
    ↓reduceIte, hws1, show 1 < buf.size by omega, hb1,
    show ((34 : UInt8) == 125) = false by decide, decide_true, Bool.and_false, Bool.false_eq_true]
  -- Iteration 1 of `while true do`: reads `"alg" : a1 ,`
  rw [while_unroll]
  simp only [↓reduceIte, hws1, show ¬ (1 : Nat) ≥ buf.size by omega, hb1, bne_self_eq_false,
    decide_false, Bool.or_self, Bool.false_eq_true, hstr_alg1, Bool.not_true, beq_self_eq_true,
    hws6, show ¬ (6 : Nat) ≥ buf.size by omega, hb6, hws7, show ¬ (7 : Nat) ≥ buf.size by omega,
    hb7, hstr_a1, Option.isSome_none, Bool.and_false, Bool.true_or,
    hws_c, show ¬ p2.size ≥ buf.size by omega, hb_comma,
    show ((44 : UInt8) == 125) = false by decide,
    Id.run_pure]
  -- Iteration 2 of `while true do`: reads `"alg" :`, hits duplicate `alg.isSome = true`, returns `bad`!
  rw [while_unroll]
  simp only [↓reduceIte, hws_q2,
    show ¬ (p2.size + 1) ≥ buf.size by omega, hb_q2, bne_self_eq_false, decide_false, Bool.or_self,
    Bool.false_eq_true, show p2.size + 1 + 1 = p2.size + 2 by omega, hstr_alg2,
    Bool.not_true, beq_self_eq_true, hws_col2, show ¬ p3.size ≥ buf.size by omega,
    hb_col2, Option.isSome_some, Bool.true_and, Bool.true_or, Id.run_pure]

/-- `JwtJson.claim` returns `(1, ByteArray.empty)` on an empty JSON object `{}` for EVERY key. -/
theorem jwtJson_claim_empty_object (key : ByteArray) :
    JwtJson.claim "{}".toUTF8 key = (1, ByteArray.empty) := by
  have heq : "{}".toUTF8 = ByteArray.mk #[123, 125] := by decide
  rw [heq]
  unfold JwtJson.claim
  have hws0 : JwtJson.ws (ByteArray.mk #[123, 125]) 0 = 0 := jwtJson_ws_stop _ 0 (Or.inr (by decide))
  have hws1 : JwtJson.ws (ByteArray.mk #[123, 125]) 1 = 1 := jwtJson_ws_stop _ 1 (Or.inr (by decide))
  have hws2 : JwtJson.ws (ByteArray.mk #[123, 125]) 2 = 2 := jwtJson_ws_stop _ 2 (Or.inl (by decide))
  simp only [Id.run_pure, hws0, hws1, hws2,
    show ¬ (0 : Nat) ≥ (ByteArray.mk #[123, 125]).size by decide,
    show (ByteArray.mk #[123, 125])[0]! = 123 by decide,
    show 1 < (ByteArray.mk #[123, 125]).size by decide,
    show (ByteArray.mk #[123, 125])[1]! = 125 by decide,
    show (2 != (ByteArray.mk #[123, 125]).size) = false by decide,
    decide_false, decide_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]
  split <;> rfl

/-- `JwtJson.claim` rejects a malformed object `{:` (non-string key) with error code `2`,
and rejects trailing garbage after `{}` with error code `2`. -/
theorem jwtJson_claim_rejects_malformed (key : ByteArray) :
    JwtJson.claim "{:}".toUTF8 key = (2, ByteArray.empty) ∧
    JwtJson.claim "{}x".toUTF8 key = (2, ByteArray.empty) := by
  constructor
  · have heq : "{:}".toUTF8 = ByteArray.mk #[123, 58, 125] := by decide
    rw [heq]
    unfold JwtJson.claim
    have hws0 : JwtJson.ws (ByteArray.mk #[123, 58, 125]) 0 = 0 := jwtJson_ws_stop _ 0 (Or.inr (by decide))
    have hws1 : JwtJson.ws (ByteArray.mk #[123, 58, 125]) 1 = 1 := jwtJson_ws_stop _ 1 (Or.inr (by decide))
    simp only [Id.run_bind, hws0, show ¬ (0 : Nat) ≥ (ByteArray.mk #[123, 58, 125]).size by decide,
      show (ByteArray.mk #[123, 58, 125])[0]! = 123 by decide, decide_false, decide_true,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hws1,
      show 1 < (ByteArray.mk #[123, 58, 125]).size by decide,
      show (ByteArray.mk #[123, 58, 125])[1]! = 58 by decide,
      show ((58 : UInt8) == 125) = false by decide, Bool.and_false]
    rw [while_unroll]
    simp only [↓reduceIte, hws1, show ¬ (1 : Nat) ≥ (ByteArray.mk #[123, 58, 125]).size by decide,
      show (ByteArray.mk #[123, 58, 125])[1]! = 58 by decide,
      show ((58 : UInt8) != 34) = true by decide, decide_false, Bool.or_true, Id.run_pure]
  · have heq : "{}x".toUTF8 = ByteArray.mk #[123, 125, 120] := by decide
    rw [heq]
    unfold JwtJson.claim
    have hws0 : JwtJson.ws (ByteArray.mk #[123, 125, 120]) 0 = 0 := jwtJson_ws_stop _ 0 (Or.inr (by decide))
    have hws1 : JwtJson.ws (ByteArray.mk #[123, 125, 120]) 1 = 1 := jwtJson_ws_stop _ 1 (Or.inr (by decide))
    have hws2 : JwtJson.ws (ByteArray.mk #[123, 125, 120]) 2 = 2 := jwtJson_ws_stop _ 2 (Or.inr (by decide))
    simp only [Id.run_pure, hws0, hws1, hws2,
      show ¬ (0 : Nat) ≥ (ByteArray.mk #[123, 125, 120]).size by decide,
      show (ByteArray.mk #[123, 125, 120])[0]! = 123 by decide,
      show 1 < (ByteArray.mk #[123, 125, 120]).size by decide,
      show (ByteArray.mk #[123, 125, 120])[1]! = 125 by decide,
      show (2 != (ByteArray.mk #[123, 125, 120]).size) = true by decide,
      decide_false, decide_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]

/-- **Universal `JwtJson.claim` extraction & serde_json last-duplicate-wins soundness**:
For EVERY plain ASCII key `k` and plain ASCII string values `v1, v2`,
`JwtJson.claim "{\"k\":\"v1\",\"k\":\"v2\"}" k` returns `(0, v2)`! -/
theorem jwtJson_claim_last_duplicate_wins (k v1 v2 : ByteArray)
    (hk : ∀ i, i < k.size → 32 ≤ k[i]! ∧ k[i]! < 0x80 ∧ k[i]! ≠ 34 ∧ k[i]! ≠ 92)
    (hv1 : ∀ i, i < v1.size → 32 ≤ v1[i]! ∧ v1[i]! < 0x80 ∧ v1[i]! ≠ 34 ∧ v1[i]! ≠ 92)
    (hv2 : ∀ i, i < v2.size → 32 ≤ v2[i]! ∧ v2[i]! < 0x80 ∧ v2[i]! ≠ 34 ∧ v2[i]! ≠ 92) :
    let p1 := (ByteArray.mk #[123, 34] ++ k).push 34
    let p2 := ((p1 ++ ByteArray.mk #[58, 34]) ++ v1).push 34
    let p3 := ((p2 ++ ByteArray.mk #[44, 34]) ++ k).push 34
    let buf := ((p3 ++ ByteArray.mk #[58, 34]) ++ v2).push 34 ++ ByteArray.mk #[125]
    JwtJson.claim buf k = (0, v2) := by
  intro p1 p2 p3 buf
  have hassoc : ∀ a b c : ByteArray, (a ++ b) ++ c = a ++ (b ++ c) := fun a b c => by
    apply Proofs.byteArray_ext; simp [ByteArray.data_append, Array.append_assoc]
  have hpush_app : ∀ (a : ByteArray) (x : UInt8), a.push x = a ++ ByteArray.mk #[x] := fun a x => by
    apply Proofs.byteArray_ext; simp [ByteArray.data_append, Array.push]
  have hp1Sz : p1.size = 2 + k.size + 1 := by
    dsimp [p1]; simp [ByteArray.size_push]; rfl
  have hp2Sz : p2.size = p1.size + 2 + v1.size + 1 := by
    dsimp [p2]; simp [ByteArray.size_push]; rfl
  have hp3Sz : p3.size = p2.size + 2 + k.size + 1 := by
    dsimp [p3]; simp [ByteArray.size_push]; rfl
  have hbufSz : buf.size = p3.size + 2 + v2.size + 1 + 1 := by
    dsimp [buf]; simp [ByteArray.size_push]; rfl
  have hbuf_p1 : ∃ s1, buf = p1 ++ s1 := by
    refine ⟨ByteArray.mk #[58, 34] ++ v1 ++ ByteArray.mk #[34] ++
            (ByteArray.mk #[44, 34] ++ k ++ ByteArray.mk #[34]) ++
            (ByteArray.mk #[58, 34] ++ v2 ++ ByteArray.mk #[34] ++ ByteArray.mk #[125]), ?_⟩
    dsimp [buf, p3, p2]; simp only [hpush_app, hassoc]
  have hbuf_p2 : ∃ s2, buf = p2 ++ s2 := by
    refine ⟨ByteArray.mk #[44, 34] ++ k ++ ByteArray.mk #[34] ++
            (ByteArray.mk #[58, 34] ++ v2 ++ ByteArray.mk #[34] ++ ByteArray.mk #[125]), ?_⟩
    dsimp [buf, p3]; simp only [hpush_app, hassoc]
  have hbuf_p3 : ∃ s3, buf = p3 ++ s3 := by
    refine ⟨ByteArray.mk #[58, 34] ++ v2 ++ ByteArray.mk #[34] ++ ByteArray.mk #[125], ?_⟩
    dsimp [buf]; simp only [hpush_app, hassoc]
  obtain ⟨s1, hs1⟩ := hbuf_p1
  obtain ⟨s2, hs2⟩ := hbuf_p2
  obtain ⟨s3, hs3⟩ := hbuf_p3
  have hstr_k1 : JwtJson.str buf 2 true = ⟨true, p1.size, k⟩ := by
    have := jwtJson_str_plain_decode (ByteArray.mk #[123, 34]) k s1 hk
    simpa [← hs1, p1, hp1Sz, show (ByteArray.mk #[123, 34]).size = 2 by rfl] using this
  have hstr_v1 : JwtJson.str buf (p1.size + 2) true = ⟨true, p2.size, v1⟩ := by
    have := jwtJson_str_plain_decode (p1 ++ ByteArray.mk #[58, 34]) v1 s2 hv1
    simpa [← hs2, p2, hp2Sz, Proofs.byteArray_append_size, show (ByteArray.mk #[58, 34]).size = 2 by rfl] using this
  have hstr_k2 : JwtJson.str buf (p2.size + 2) true = ⟨true, p3.size, k⟩ := by
    have := jwtJson_str_plain_decode (p2 ++ ByteArray.mk #[44, 34]) k s3 hk
    simpa [← hs3, p3, hp3Sz, Proofs.byteArray_append_size, show (ByteArray.mk #[44, 34]).size = 2 by rfl] using this
  have hstr_v2 : JwtJson.str buf (p3.size + 2) true = ⟨true, p3.size + 2 + v2.size + 1, v2⟩ := by
    have := jwtJson_str_plain_decode (p3 ++ ByteArray.mk #[58, 34]) v2 (ByteArray.mk #[125]) hv2
    simpa [buf, Proofs.byteArray_append_size, show (ByteArray.mk #[58, 34]).size = 2 by rfl] using this
  have hsz_123 : (ByteArray.mk #[123, 34]).size = 2 := rfl
  have hsz_58 : (ByteArray.mk #[58, 34]).size = 2 := rfl
  have hsz_44 : (ByteArray.mk #[44, 34]).size = 2 := rfl
  have hb0 : buf[0]! = 123 := by
    rw [hs1, ba_append_getElem!_left _ _ _ (by omega)]
    dsimp [p1]
    have hsz : (ByteArray.mk #[123, 34] ++ k).size = 2 + k.size := by
      rw [Proofs.byteArray_append_size, hsz_123]
    rw [ByteArray.getElem!_push_lt _ _ _ (by omega),
        ba_append_getElem!_left _ _ _ (by decide)]; decide
  have hb1 : buf[1]! = 34 := by
    rw [hs1, ba_append_getElem!_left _ _ _ (by omega)]
    dsimp [p1]
    have hsz : (ByteArray.mk #[123, 34] ++ k).size = 2 + k.size := by
      rw [Proofs.byteArray_append_size, hsz_123]
    rw [ByteArray.getElem!_push_lt _ _ _ (by omega),
        ba_append_getElem!_left _ _ _ (by decide)]; decide
  have hb_c1 : buf[p1.size]! = 58 := by
    rw [hs2, ba_append_getElem!_left _ _ _ (by omega)]
    dsimp [p2]
    have hszA : ((p1 ++ ByteArray.mk #[58, 34]) ++ v1).size = p1.size + 2 + v1.size := by
      rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, hsz_58]
    have hszB : (p1 ++ ByteArray.mk #[58, 34]).size = p1.size + 2 := by
      rw [Proofs.byteArray_append_size, hsz_58]
    rw [ByteArray.getElem!_push_lt _ _ _ (by omega),
        ba_append_getElem!_left _ _ _ (by omega),
        show p1.size = p1.size + 0 by omega, ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hb_q1 : buf[p1.size + 1]! = 34 := by
    rw [hs2, ba_append_getElem!_left _ _ _ (by omega)]
    dsimp [p2]
    have hszA : ((p1 ++ ByteArray.mk #[58, 34]) ++ v1).size = p1.size + 2 + v1.size := by
      rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, hsz_58]
    have hszB : (p1 ++ ByteArray.mk #[58, 34]).size = p1.size + 2 := by
      rw [Proofs.byteArray_append_size, hsz_58]
    rw [ByteArray.getElem!_push_lt _ _ _ (by omega),
        ba_append_getElem!_left _ _ _ (by omega),
        ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hb_comma : buf[p2.size]! = 44 := by
    rw [hs3, ba_append_getElem!_left _ _ _ (by omega)]
    dsimp [p3]
    have hszA : ((p2 ++ ByteArray.mk #[44, 34]) ++ k).size = p2.size + 2 + k.size := by
      rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, hsz_44]
    have hszB : (p2 ++ ByteArray.mk #[44, 34]).size = p2.size + 2 := by
      rw [Proofs.byteArray_append_size, hsz_44]
    rw [ByteArray.getElem!_push_lt _ _ _ (by omega),
        ba_append_getElem!_left _ _ _ (by omega),
        show p2.size = p2.size + 0 by omega, ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hb_q2 : buf[p2.size + 1]! = 34 := by
    rw [hs3, ba_append_getElem!_left _ _ _ (by omega)]
    dsimp [p3]
    have hszA : ((p2 ++ ByteArray.mk #[44, 34]) ++ k).size = p2.size + 2 + k.size := by
      rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, hsz_44]
    have hszB : (p2 ++ ByteArray.mk #[44, 34]).size = p2.size + 2 := by
      rw [Proofs.byteArray_append_size, hsz_44]
    rw [ByteArray.getElem!_push_lt _ _ _ (by omega),
        ba_append_getElem!_left _ _ _ (by omega),
        ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hb_c2 : buf[p3.size]! = 58 := by
    dsimp [buf]
    have hszP : (((p3 ++ ByteArray.mk #[58, 34]) ++ v2).push 34).size = p3.size + 2 + v2.size + 1 := by
      rw [ByteArray.size_push, Proofs.byteArray_append_size, Proofs.byteArray_append_size, hsz_58]
    have hszA : ((p3 ++ ByteArray.mk #[58, 34]) ++ v2).size = p3.size + 2 + v2.size := by
      rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, hsz_58]
    have hszB : (p3 ++ ByteArray.mk #[58, 34]).size = p3.size + 2 := by
      rw [Proofs.byteArray_append_size, hsz_58]
    rw [ba_append_getElem!_left _ _ _ (by omega),
        ByteArray.getElem!_push_lt _ _ _ (by omega),
        ba_append_getElem!_left _ _ _ (by omega),
        show p3.size = p3.size + 0 by omega, ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hb_q3 : buf[p3.size + 1]! = 34 := by
    dsimp [buf]
    have hszP : (((p3 ++ ByteArray.mk #[58, 34]) ++ v2).push 34).size = p3.size + 2 + v2.size + 1 := by
      rw [ByteArray.size_push, Proofs.byteArray_append_size, Proofs.byteArray_append_size, hsz_58]
    have hszA : ((p3 ++ ByteArray.mk #[58, 34]) ++ v2).size = p3.size + 2 + v2.size := by
      rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, hsz_58]
    have hszB : (p3 ++ ByteArray.mk #[58, 34]).size = p3.size + 2 := by
      rw [Proofs.byteArray_append_size, hsz_58]
    rw [ba_append_getElem!_left _ _ _ (by omega),
        ByteArray.getElem!_push_lt _ _ _ (by omega),
        ba_append_getElem!_left _ _ _ (by omega),
        ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hb_end : buf[p3.size + 2 + v2.size + 1]! = 125 := by
    dsimp [buf]
    have hszP : (((p3 ++ ByteArray.mk #[58, 34]) ++ v2).push 34).size = p3.size + 2 + v2.size + 1 := by
      rw [ByteArray.size_push, Proofs.byteArray_append_size, Proofs.byteArray_append_size, hsz_58]
    rw [show p3.size + 2 + v2.size + 1 = (((p3 ++ ByteArray.mk #[58, 34]) ++ v2).push 34).size + 0 by omega,
        ba_append_getElem!_right _ _ _ (by decide)]; decide
  have hcore : ∀ (b : ByteArray) (n1 n2 n3 n4 : Nat),
      n1 < b.size → n1 + 1 < b.size → n2 < b.size → n2 + 1 < b.size →
      n3 < b.size → n3 + 1 < b.size → n4 < b.size → n4 + 1 = b.size →
      1 < b.size →
      b[0]! = 123 → b[1]! = 34 → b[n1]! = 58 → b[n1 + 1]! = 34 →
      b[n2]! = 44 → b[n2 + 1]! = 34 → b[n3]! = 58 → b[n3 + 1]! = 34 → b[n4]! = 125 →
      JwtJson.str b 2 true = ⟨true, n1, k⟩ →
      JwtJson.str b (n1 + 2) true = ⟨true, n2, v1⟩ →
      JwtJson.str b (n2 + 2) true = ⟨true, n3, k⟩ →
      JwtJson.str b (n3 + 2) true = ⟨true, n4, v2⟩ →
      JwtJson.claim b k = (0, v2) := by
    intro b n1 n2 n3 n4 hn1 hn1p hn2 hn2p hn3 hn3p hn4 hn4e h1lt
      c0 c1 cc1 cq1 ccom cq2 cc2 cq3 cend sk1 sv1 sk2 sv2
    have w0 : JwtJson.ws b 0 = 0 := jwtJson_ws_stop b 0 (Or.inr (by rw [c0]; decide))
    have w1 : JwtJson.ws b 1 = 1 := jwtJson_ws_stop b 1 (Or.inr (by rw [c1]; decide))
    have wc1 : JwtJson.ws b n1 = n1 := jwtJson_ws_stop b _ (Or.inr (by rw [cc1]; decide))
    have wq1 : JwtJson.ws b (n1 + 1) = n1 + 1 := jwtJson_ws_stop b _ (Or.inr (by rw [cq1]; decide))
    have wcom : JwtJson.ws b n2 = n2 := jwtJson_ws_stop b _ (Or.inr (by rw [ccom]; decide))
    have wq2 : JwtJson.ws b (n2 + 1) = n2 + 1 := jwtJson_ws_stop b _ (Or.inr (by rw [cq2]; decide))
    have wc2 : JwtJson.ws b n3 = n3 := jwtJson_ws_stop b _ (Or.inr (by rw [cc2]; decide))
    have wq3 : JwtJson.ws b (n3 + 1) = n3 + 1 := jwtJson_ws_stop b _ (Or.inr (by rw [cq3]; decide))
    have wend : JwtJson.ws b n4 = n4 := jwtJson_ws_stop b _ (Or.inr (by rw [cend]; decide))
    have weof : JwtJson.ws b (n4 + 1) = n4 + 1 := jwtJson_ws_stop b _ (Or.inl (by omega))
    unfold JwtJson.claim
    simp only [Id.run_bind, w0, show ¬ (0 : Nat) ≥ b.size by omega, c0, decide_false, decide_true,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, w1,
      h1lt, c1, show ((34 : UInt8) == 125) = false by decide, Bool.and_false]
    rw [while_unroll]
    simp only [↓reduceIte, w1, show ¬ (1 : Nat) ≥ b.size by omega, c1, decide_false, decide_true,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, sk1, Bool.not_true, wc1,
      show ¬ n1 ≥ b.size by omega, cc1, wq1, hn1p,
      cq1, beq_self_eq_true, Bool.and_self, show n1 + 1 + 1 = n1 + 2 by omega,
      sv1, wcom, show ¬ n2 ≥ b.size by omega, ccom,
      show ((44 : UInt8) == 125) = false by decide, Id.run_pure]
    rw [while_unroll]
    simp only [↓reduceIte, wq2, show ¬ n2 + 1 ≥ b.size by omega, cq2, decide_false,
      decide_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      show n2 + 1 + 1 = n2 + 2 by omega, sk2,
      Bool.not_true, wc2, show ¬ n3 ≥ b.size by omega, cc2, wq3,
      hn3p, cq3, beq_self_eq_true, Bool.and_self,
      show n3 + 1 + 1 = n3 + 2 by omega, sv2, wend,
      show ¬ n4 ≥ b.size by omega, cend, Id.run_pure]
    simp only [weof, show (n4 + 1 != b.size) = false by simp [hn4e],
      Bool.false_eq_true, ↓reduceIte, Id.run_pure]
  exact hcore buf p1.size p2.size p3.size (p3.size + 2 + v2.size + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hb0 hb1 hb_c1 hb_q1 hb_comma hb_q2 hb_c2 hb_q3 hb_end
    hstr_k1 hstr_v1 hstr_k2 hstr_v2

end Proofs.EncodingCore.JsonJwt
