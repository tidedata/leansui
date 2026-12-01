import Proofs.Prelude
import Net.Quic

/-!
# Formal Verification of QUIC v1 (`Net.Quic`)

Kernel-checked Lean 4 proofs directly over the production implementation in `Net.Quic`:
- **RFC 9000 §16 Variable-Length Integers (`varintLen`, `pushVarint`, `readVarint`):**
  exact minimal-width boundaries (`2^6`, `2^14`, `2^30`, `2^62`), exact encoded length,
  universal 1/2/4/8-byte encode/decode bijection for all 62-bit values and trailing streams,
  prefix-free injectivity, decoder progress/62-bit range bounds, and short-buffer rejection.
- **Big-Endian Fixed-Width Encoders (`be16`/`pushBe16`, `be32`/`pushBe32`):**
  exact round-trip inversions across arbitrary prefixes and tails.
- **RFC 9000 Appendix A.3 Packet Number Reconstruction (`expandPn`):**
  no-largest identity, universal exact recovery for all `1 ≤ nbits ≤ 32` across the full
  62-bit packet number space within the RFC 9000 half-window, plus the official Appendix A.3
  worked vector.
- **Per-Packet AEAD Nonce Uniqueness (`makeNonce`):**
  exact 12-byte XOR specification and universal injectivity in the 64-bit packet number.
- **RFC 9001 §5.4 Header Protection & Packet Header Flags:**
  first-byte XOR mask involution, top-4-bit (long header) and top-3-bit (short header)
  preservation, Initial/Handshake/1-RTT fixed-bit & PN-length flags, and key-update
  header-protection key invariance (`PacketKeys.nextGeneration`).
- **Connection & Stream Safety (`ctEq`, `openBidi`, `getSpace`/`setSpace`, `pollTransmit`):**
  constant-time equality iff equality, RFC 9000 §2.1 client-initiated bidirectional stream ID
  allocation invariants (`id &&& 3 = 0`, `+ 4` stride, peer limit enforcement), packet-number
  space lens laws, and closed/draining transmit silence.
-/

namespace Proofs.Net.Quic

-- ============================================================================
-- Local ByteArray & Bitwise Helpers
-- ============================================================================

private theorem byteArray_getBang_eq {b : ByteArray} {i : Nat} (h : i < b.size) :
    b[i]! = b[i] := by simp [getElem!_pos, h]

private theorem byteArray_size_setBang (b : ByteArray) (i : Nat) (x : UInt8) :
    (b.set! i x).size = b.size := by
  cases b with | mk d => change (d.setIfInBounds i x).size = d.size; simp

private theorem byteArray_getBang_setBang_eq {b : ByteArray} {i : Nat} {x : UInt8}
    (hi : i < b.size) : (b.set! i x)[i]! = x := by
  have h1 : i < (b.set! i x).size := by rw [byteArray_size_setBang]; exact hi
  rw [byteArray_getBang_eq h1]
  cases b with | mk d =>
  change i < d.size at hi
  change (d.setIfInBounds i x)[i]'(by simp; exact hi) = x
  simp [Array.setIfInBounds, hi]

private theorem byteArray_getBang_setBang_ne {b : ByteArray} {i j : Nat} {x : UInt8}
    (hj : j < b.size) (hne : i ≠ j) :
    (b.set! i x)[j]! = b[j]! := by
  have h1 : j < (b.set! i x).size := by rw [byteArray_size_setBang]; exact hj
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq hj]
  cases b with | mk d =>
  change (d.setIfInBounds i x)[j]'(by simp; exact hj) = d[j]'hj
  by_cases hi : i < d.size
  · simp [Array.setIfInBounds, hi, Array.getElem_set, hne]
  · simp [Array.setIfInBounds, hi]

private theorem byteArray_getBang_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have h1 : i < (a ++ b).size := by simp [ByteArray.size_append]; omega
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq h]
  exact ByteArray.getElem_append_left h

private theorem byteArray_getBang_append_right {a b : ByteArray} {i : Nat} (h : i < b.size) :
    (a ++ b)[a.size + i]! = b[i]! := by
  have h1 : a.size + i < (a ++ b).size := by simp [ByteArray.size_append]; omega
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq h]
  rw [ByteArray.getElem_append_right (Nat.le_add_right a.size i)]
  simp

private theorem byteArray_getBang_mid {a b c : ByteArray} {i : Nat} (hi : i < b.size) :
    (a ++ (b ++ c))[a.size + i]! = b[i]! := by
  rw [byteArray_getBang_append_right (by rw [ByteArray.size_append]; omega),
      byteArray_getBang_append_left hi]

private theorem byteArray_ext_getBang (a b : ByteArray)
    (hsz : a.size = b.size) (hget : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply ByteArray.ext; apply Array.ext
  · exact hsz
  · intro i h1 h2
    have h := hget i h1
    rwa [byteArray_getBang_eq h1, byteArray_getBang_eq h2] at h

private theorem byteArray_push_eq_append (a : ByteArray) (x : UInt8) :
    a.push x = a ++ ByteArray.mk #[x] := by
  apply ByteArray.ext; apply Array.ext'; simp [ByteArray.push]

private theorem byteArray_append_assoc (a b c : ByteArray) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext; apply Array.ext'; simp [Array.toList_append]

private theorem byteArray_append_cancel_left {a b c : ByteArray} (h : a ++ b = a ++ c) : b = c := by
  apply byteArray_ext_getBang
  · have hsz := congrArg ByteArray.size h; simp only [ByteArray.size_append] at hsz; omega
  · intro i hi
    have hsz := congrArg ByteArray.size h; simp only [ByteArray.size_append] at hsz
    have hg := congrArg (fun x : ByteArray => x[a.size + i]!) h
    rwa [byteArray_getBang_append_right hi, byteArray_getBang_append_right (by omega)] at hg

private theorem u64_shl8_or_byte_testBit (x : UInt64) (y : UInt8) (k : Nat) (hk : k < 64) :
    Nat.testBit ((x <<< 8) ||| y.toUInt64).toNat k =
      if k < 8 then Nat.testBit y.toNat k else Nat.testBit x.toNat (k - 8) := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  have hm8 : (8 : UInt64).toNat % 64 = 8 := rfl
  rw [hm8]
  by_cases h8 : k < 8
  · simp [h8, show ¬(8 ≤ k) by omega]
  · have hy0 : Nat.testBit y.toNat k = false := by
      apply Nat.testBit_lt_two_pow
      have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hylt : y.toNat < 2 ^ 8 := y.toBitVec.isLt; omega
    simp [h8, hk, show 8 ≤ k by omega, hy0]

private theorem u64_byte_shr_testBit (v : UInt64) (sh : UInt64) (hsh : sh.toNat < 64)
    (k : Nat) (hk : k < 8) :
    Nat.testBit (((v >>> sh) &&& 0xFF).toUInt8.toNat) k = Nat.testBit v.toNat (sh.toNat + k) := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight]
  have hff : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
  rw [hff, Nat.mod_eq_of_lt hsh, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hk]

private theorem u64_testBit_ge64 (v : UInt64) (k : Nat) (hk : ¬(k < 64)) :
    Nat.testBit v.toNat k = false := by
  apply Nat.testBit_lt_two_pow
  have hp : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : v.toNat < 2 ^ 64 := v.toBitVec.isLt; omega

private theorem nat_two_pow_add_eq_or {k m : Nat} (hm : m < 2 ^ k) :
    2 ^ k + m = (2 ^ k) ||| m := by
  have h := Nat.two_pow_add_eq_or_of_lt hm 1
  rwa [Nat.mul_one] at h

-- ============================================================================
-- Section 1: RFC 9000 §16 Variable-Length Integers & Big-Endian Encoders
-- ============================================================================

/-- **RFC 9000 §16 Variable-Length Integer Minimal-Width Boundaries:**
`Quic.varintLen` maps `[0, 2^6)` to 1 byte, `[2^6, 2^14)` to 2 bytes,
`[2^14, 2^30)` to 4 bytes, and `[2^30, 2^62)` to 8 bytes. -/
theorem quic_varintLen_boundaries (v : UInt64) :
    (v.toNat < 2 ^ 6 → Quic.varintLen v = 1) ∧
    (2 ^ 6 ≤ v.toNat → v.toNat < 2 ^ 14 → Quic.varintLen v = 2) ∧
    (2 ^ 14 ≤ v.toNat → v.toNat < 2 ^ 30 → Quic.varintLen v = 4) ∧
    (2 ^ 30 ≤ v.toNat → Quic.varintLen v = 8) := by
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h16k : (16384 : UInt64).toNat = 16384 := rfl
  have h1g : (1073741824 : UInt64).toNat = 1073741824 := rfl
  unfold Quic.varintLen
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [UInt64.lt_iff_toNat_lt, h64]; omega
  · intro h1 h2
    have hn1 : ¬(v < 64) := by rw [UInt64.lt_iff_toNat_lt, h64]; omega
    have h2' : v < 16384 := by rw [UInt64.lt_iff_toNat_lt, h16k]; omega
    simp [hn1, h2']
  · intro h1 h2
    have hn1 : ¬(v < 64) := by rw [UInt64.lt_iff_toNat_lt, h64]; omega
    have hn2 : ¬(v < 16384) := by rw [UInt64.lt_iff_toNat_lt, h16k]; omega
    have h3' : v < 1073741824 := by rw [UInt64.lt_iff_toNat_lt, h1g]; omega
    simp [hn1, hn2, h3']
  · intro h1
    have hn1 : ¬(v < 64) := by rw [UInt64.lt_iff_toNat_lt, h64]; omega
    have hn2 : ¬(v < 16384) := by rw [UInt64.lt_iff_toNat_lt, h16k]; omega
    have hn3 : ¬(v < 1073741824) := by rw [UInt64.lt_iff_toNat_lt, h1g]; omega
    simp [hn1, hn2, hn3]

/-- Exact byte length appended by `Quic.pushVarint` equals `Quic.varintLen`. -/
theorem quic_pushVarint_size (out : ByteArray) (v : UInt64) :
    (Quic.pushVarint out v).size = out.size + Quic.varintLen v := by
  unfold Quic.pushVarint Quic.varintLen Quic.pushBe64 Quic.pushBe32 Quic.pushBe16
  split
  · simp only [ByteArray.size_push]
  · split
    · simp only [ByteArray.size_push]
    · split
      · simp only [ByteArray.size_push]
      · simp only [ByteArray.size_push]

private theorem quic_pushBe16_bytes (out : ByteArray) (v : Nat) :
    Quic.pushBe16 out v = out ++ ByteArray.mk #[((v >>> 8) &&& 0xFF).toUInt8, (v &&& 0xFF).toUInt8] := by
  unfold Quic.pushBe16
  rw [byteArray_push_eq_append, byteArray_push_eq_append, byteArray_append_assoc]; rfl

private theorem quic_pushBe32_bytes (out : ByteArray) (v : UInt64) :
    Quic.pushBe32 out v = out ++ ByteArray.mk
      #[((v >>> 24) &&& 0xFF).toUInt8, ((v >>> 16) &&& 0xFF).toUInt8,
        ((v >>> 8) &&& 0xFF).toUInt8, (v &&& 0xFF).toUInt8] := by
  unfold Quic.pushBe32
  repeat rw [byteArray_push_eq_append]
  repeat rw [byteArray_append_assoc]
  rfl

private theorem quic_pushBe64_bytes (out : ByteArray) (v : UInt64) :
    Quic.pushBe64 out v = out ++ ByteArray.mk
      #[((v >>> 56) &&& 0xFF).toUInt8, ((v >>> 48) &&& 0xFF).toUInt8,
        ((v >>> 40) &&& 0xFF).toUInt8, ((v >>> 32) &&& 0xFF).toUInt8,
        ((v >>> 24) &&& 0xFF).toUInt8, ((v >>> 16) &&& 0xFF).toUInt8,
        ((v >>> 8) &&& 0xFF).toUInt8, (v &&& 0xFF).toUInt8] := by
  have hsh (a c : UInt64) (ha : a.toNat < 64) (hc : c.toNat < 64) (hac : a.toNat + c.toNat < 64) :
      ((v >>> a) >>> c) = v >>> (a + c) := by
    apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
    simp only [UInt64.toNat_shiftRight, Nat.testBit_shiftRight, UInt64.toNat_add]
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc,
        Nat.mod_eq_of_lt (by omega : a.toNat + c.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt hac, show a.toNat + (c.toNat + k) = a.toNat + c.toNat + k by omega]
  unfold Quic.pushBe64
  rw [quic_pushBe32_bytes, quic_pushBe32_bytes, byteArray_append_assoc]
  apply congrArg (out ++ ·)
  apply ByteArray.ext; apply Array.ext'
  simp only [ByteArray.data_append, Array.toList_append, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsh 32 24 (by decide) (by decide) (by decide)]; rfl
  · rw [hsh 32 16 (by decide) (by decide) (by decide)]; rfl
  · rw [hsh 32 8 (by decide) (by decide) (by decide)]; rfl

/-- `Quic.be16` is the exact inverse of `Quic.pushBe16` for all 16-bit values. -/
theorem quic_be16_pushBe16_roundtrip (out tail : ByteArray) (v : Nat) (hv : v < 65536) :
    Quic.be16 (Quic.pushBe16 out v ++ tail) out.size = v := by
  rw [quic_pushBe16_bytes, byteArray_append_assoc]
  generalize hb2 : ByteArray.mk #[((v >>> 8) &&& 0xFF).toUInt8, (v &&& 0xFF).toUInt8] = b2
  have hb2sz : b2.size = 2 := by rw [← hb2]; rfl
  have hsz : (out ++ (b2 ++ tail)).size = out.size + (2 + tail.size) := by
    rw [ByteArray.size_append, ByteArray.size_append, hb2sz]
  have hg0 : (out ++ (b2 ++ tail))[out.size]! = ((v >>> 8) &&& 0xFF).toUInt8 := by
    have := @byteArray_getBang_mid out b2 tail 0 (by omega)
    rw [Nat.add_zero] at this; rw [this, ← hb2]; rfl
  have hg1 : (out ++ (b2 ++ tail))[out.size + 1]! = (v &&& 0xFF).toUInt8 := by
    have := @byteArray_getBang_mid out b2 tail 1 (by omega)
    rw [this, ← hb2]; rfl
  unfold Quic.be16
  simp only [hsz, show out.size + 2 ≤ out.size + (2 + tail.size) by omega, ↓reduceIte, hg0, hg1]
  apply Nat.eq_of_testBit_eq; intro k
  have htoNat (n : Nat) : (n &&& 0xFF).toUInt8.toNat = n % 2 ^ 8 := by
    have hff : (0xFF : Nat) = 2 ^ 8 - 1 := rfl
    rw [hff, Nat.and_two_pow_sub_one_eq_mod]; simp [Nat.toUInt8]
  simp only [htoNat, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases h8 : k < 8
  · simp [h8, show ¬(8 ≤ k) by omega]
  · by_cases h16 : k < 16
    · simp [h8, show 8 ≤ k by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
    · have hv0 : Nat.testBit v k = false := by
        apply Nat.testBit_lt_two_pow
        have hpow : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
      simp [h8, show ¬(k - 8 < 8) by omega, hv0]

/-- `Quic.be32` is the exact inverse of `Quic.pushBe32` for all 32-bit values. -/
theorem quic_be32_pushBe32_roundtrip (out tail : ByteArray) (v : UInt64) (hv : v.toNat < 2 ^ 32) :
    Quic.be32 (Quic.pushBe32 out v ++ tail) out.size = v := by
  rw [quic_pushBe32_bytes, byteArray_append_assoc]
  generalize hb4 : ByteArray.mk
    #[((v >>> 24) &&& 0xFF).toUInt8, ((v >>> 16) &&& 0xFF).toUInt8,
      ((v >>> 8) &&& 0xFF).toUInt8, (v &&& 0xFF).toUInt8] = b4
  have hb4sz : b4.size = 4 := by rw [← hb4]; rfl
  have hsz : (out ++ (b4 ++ tail)).size = out.size + (4 + tail.size) := by
    rw [ByteArray.size_append, ByteArray.size_append, hb4sz]
  have hb0 : b4[0]! = ((v >>> 24) &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
  have hb1 : b4[1]! = ((v >>> 16) &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
  have hb2 : b4[2]! = ((v >>> 8) &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
  have hb3 : b4[3]! = (v &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
  have hget : ∀ i < 4, (out ++ (b4 ++ tail))[out.size + i]! = b4[i]! :=
    fun i hi => byteArray_getBang_mid (by omega)
  have hg0 := hget 0 (by omega); rw [Nat.add_zero] at hg0
  unfold Quic.be32
  simp only [hsz, show out.size + 4 ≤ out.size + (4 + tail.size) by omega, ↓reduceIte,
    hg0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega), hb0, hb1, hb2, hb3]
  apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
  have hbyte (x : UInt64) : (x &&& 0xFF).toUInt8.toUInt64.toNat = x.toNat % 2 ^ 8 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_and]
    have : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, hbyte, UInt64.toNat_shiftRight,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hm24 : (24 : UInt64).toNat % 64 = 24 := rfl
  have hm16 : (16 : UInt64).toNat % 64 = 16 := rfl
  have hm8 : (8 : UInt64).toNat % 64 = 8 := rfl
  rw [hm24, hm16, hm8]
  by_cases h8 : k < 8
  · simp [h8, show ¬(8 ≤ k) by omega, show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega]
  · by_cases h16 : k < 16
    · simp [h8, show k < 64 by omega, show 8 ≤ k by omega, show k - 8 < 8 by omega,
        show 8 + (k - 8) = k by omega, show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega]
    · by_cases h24 : k < 24
      · simp [h8, show k < 64 by omega, show ¬(k - 8 < 8) by omega, show 16 ≤ k by omega,
          show k - 16 < 8 by omega, show 16 + (k - 16) = k by omega, show ¬(24 ≤ k) by omega]
      · by_cases h32 : k < 32
        · simp [h8, show k < 64 by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
            show 24 ≤ k by omega, show k - 24 < 8 by omega, show 24 + (k - 24) = k by omega]
        · have hv0 : Nat.testBit v.toNat k = false := by
            apply Nat.testBit_lt_two_pow
            have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
          simp [h8, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
            show ¬(k - 24 < 8) by omega, hv0]

/-- **Universal RFC 9000 §16 QUIC Variable-Length Integer Exact Bijection:**
For ALL prefixes `out`, ALL trailing streams `tail`, and ALL 62-bit values `v < 2^62`
across all four encoding widths (1, 2, 4, and 8 bytes), `Quic.readVarint` decodes
`Quic.pushVarint out v ++ tail` at `out.size` back to the exact value `v` and exact
next offset `out.size + Quic.varintLen v`. -/
theorem quic_readVarint_pushVarint_roundtrip (out tail : ByteArray) (v : UInt64)
    (hv : v.toNat < 2 ^ 62) :
    Quic.readVarint (Quic.pushVarint out v ++ tail) out.size =
      ⟨true, v, out.size + Quic.varintLen v⟩ := by
  have hbyte (x : UInt64) : (x &&& 0xFF).toUInt8.toNat = x.toNat % 2 ^ 8 := by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and]
    have : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  unfold Quic.pushVarint Quic.varintLen
  by_cases h1 : v < 64
  · -- 1-byte varint: 0 ≤ v < 2^6
    have hv6 : v.toNat < 64 := by
      have h64 : (64 : UInt64).toNat = 64 := rfl
      rw [UInt64.lt_iff_toNat_lt, h64] at h1; exact h1
    simp only [h1, ↓reduceIte]
    rw [byteArray_push_eq_append, byteArray_append_assoc]
    generalize hb1 : ByteArray.mk #[v.toUInt8] = b1
    have hb1sz : b1.size = 1 := by rw [← hb1]; rfl
    have hsz : (out ++ (b1 ++ tail)).size = out.size + (1 + tail.size) := by
      rw [ByteArray.size_append, ByteArray.size_append, hb1sz]
    have hg0 : (out ++ (b1 ++ tail))[out.size]! = v.toUInt8 := by
      have := @byteArray_getBang_mid out b1 tail 0 (by omega)
      rw [Nat.add_zero] at this; rw [this, ← hb1]; rfl
    have htop : (v.toUInt8 >>> 6).toNat = 0 := by
      rw [UInt8.toNat_shiftRight, UInt64.toNat_toUInt8]
      have h6 : (6 : UInt8).toNat % 8 = 6 := rfl
      rw [h6, Nat.shiftRight_eq_div_pow]; omega
    have hlow : (v.toUInt8 &&& 0x3F).toUInt64 = v := by
      apply UInt64.toNat_inj.mp
      rw [UInt8.toNat_toUInt64, UInt8.toNat_and, UInt64.toNat_toUInt8]
      have h3f : (0x3F : UInt8).toNat = 2 ^ 6 - 1 := rfl
      rw [h3f, Nat.and_two_pow_sub_one_eq_mod]; omega
    unfold Quic.readVarint
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hsz,
      show ¬(out.size ≥ out.size + (1 + tail.size)) by omega, ↓reduceIte, hg0, htop,
      show 1 <<< 0 = 1 from rfl, show ¬(out.size + (1 + tail.size) - out.size < 1) by omega,
      hlow, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      show (1 - 1 + 1 - 1) / 1 = 0 from rfl, List.range'_zero, List.forIn_nil]
  · by_cases h2 : v < 16384
    · -- 2-byte varint: 2^6 ≤ v < 2^14
      have hv14 : v.toNat < 2 ^ 14 := by
        have h16k : (16384 : UInt64).toNat = 2 ^ 14 := rfl
        rw [UInt64.lt_iff_toNat_lt, h16k] at h2; exact h2
      simp only [h1, h2, ↓reduceIte]
      rw [quic_pushBe16_bytes, byteArray_append_assoc]
      let w : Nat := v.toNat ||| 0x4000
      generalize hb2 : ByteArray.mk #[((w >>> 8) &&& 0xFF).toUInt8, (w &&& 0xFF).toUInt8] = b2
      have hb2sz : b2.size = 2 := by rw [← hb2]; rfl
      have hsz : (out ++ (b2 ++ tail)).size = out.size + (2 + tail.size) := by
        rw [ByteArray.size_append, ByteArray.size_append, hb2sz]
      have hg0 : (out ++ (b2 ++ tail))[out.size]! = ((w >>> 8) &&& 0xFF).toUInt8 := by
        have := @byteArray_getBang_mid out b2 tail 0 (by omega)
        rw [Nat.add_zero] at this; rw [this, ← hb2]; rfl
      have hg1 : (out ++ (b2 ++ tail))[out.size + 1]! = (w &&& 0xFF).toUInt8 := by
        have := @byteArray_getBang_mid out b2 tail 1 (by omega)
        rw [this, ← hb2]; rfl
      have hwEq : w = v.toNat + 16384 := by
        dsimp only [w]
        have h40 : (0x4000 : Nat) = 2 ^ 14 := rfl
        rw [h40, Nat.or_comm, ← nat_two_pow_add_eq_or hv14, Nat.add_comm]
      have hhi : ((w >>> 8) &&& 0xFF).toUInt8.toNat = v.toNat / 256 + 64 := by
        have hff : (0xFF : Nat) = 2 ^ 8 - 1 := rfl
        rw [hff, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, hwEq]
        simp [Nat.toUInt8]; omega
      have htop : (((w >>> 8) &&& 0xFF).toUInt8 >>> 6).toNat = 1 := by
        rw [UInt8.toNat_shiftRight, hhi]
        have h6 : (6 : UInt8).toNat % 8 = 6 := rfl
        rw [h6, Nat.shiftRight_eq_div_pow]; omega
      have hrecomb : (((((w >>> 8) &&& 0xFF).toUInt8 &&& 0x3F).toUInt64 <<< 8) |||
          (w &&& 0xFF).toUInt8.toUInt64) = v := by
        apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 64
        · rw [u64_shl8_or_byte_testBit _ _ k hk]
          by_cases h8 : k < 8
          · simp only [h8, ↓reduceIte]
            have hlo : (w &&& 0xFF).toUInt8.toNat = v.toNat % 2 ^ 8 := by
              have hff : (0xFF : Nat) = 2 ^ 8 - 1 := rfl
              rw [hff, Nat.and_two_pow_sub_one_eq_mod, hwEq]; simp [Nat.toUInt8]; omega
            rw [hlo, Nat.testBit_mod_two_pow]; simp [h8]
          · simp only [h8, ↓reduceIte, UInt8.toNat_toUInt64, UInt8.toNat_and, hhi]
            have h3f : (0x3F : UInt8).toNat = 2 ^ 6 - 1 := rfl
            rw [h3f, Nat.and_two_pow_sub_one_eq_mod,
                show (v.toNat / 256 + 64) % 2 ^ 6 = (v.toNat / 2 ^ 8) % 2 ^ 6 by omega,
                Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
            by_cases h14 : k < 14
            · simp [show k - 8 < 6 by omega, show k - 8 + 8 = k by omega]
            · have hv0 : Nat.testBit v.toNat k = false := by
                apply Nat.testBit_lt_two_pow
                have hp : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
              simp [show ¬(k - 8 < 6) by omega, hv0]
        · rw [u64_testBit_ge64 _ k hk, u64_testBit_ge64 _ k hk]
      unfold Quic.readVarint
      simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hsz,
        show ¬(out.size ≥ out.size + (2 + tail.size)) by omega, ↓reduceIte, hg0, htop,
        show 1 <<< 1 = 2 from rfl, show ¬(out.size + (2 + tail.size) - out.size < 2) by omega,
        Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        show (2 - 1 + 1 - 1) / 1 = 1 from rfl,
        show List.range' 1 1 = [1] from rfl, List.forIn_cons, List.forIn_nil, hg1, hrecomb]
    · by_cases h4 : v < 1073741824
      · -- 4-byte varint: 2^14 ≤ v < 2^30
        have hv30 : v.toNat < 2 ^ 30 := by
          have h1g : (1073741824 : UInt64).toNat = 2 ^ 30 := rfl
          rw [UInt64.lt_iff_toNat_lt, h1g] at h4; exact h4
        simp only [h1, h2, h4, ↓reduceIte]
        rw [quic_pushBe32_bytes, byteArray_append_assoc]
        let w : UInt64 := v ||| 0x80000000
        generalize hb4 : ByteArray.mk
          #[((w >>> 24) &&& 0xFF).toUInt8, ((w >>> 16) &&& 0xFF).toUInt8,
            ((w >>> 8) &&& 0xFF).toUInt8, (w &&& 0xFF).toUInt8] = b4
        have hb4sz : b4.size = 4 := by rw [← hb4]; rfl
        have hb0 : b4[0]! = ((w >>> 24) &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
        have hb1 : b4[1]! = ((w >>> 16) &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
        have hb2 : b4[2]! = ((w >>> 8) &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
        have hb3 : b4[3]! = (w &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
        have hsz : (out ++ (b4 ++ tail)).size = out.size + (4 + tail.size) := by
          rw [ByteArray.size_append, ByteArray.size_append, hb4sz]
        have hget : ∀ i < 4, (out ++ (b4 ++ tail))[out.size + i]! = b4[i]! :=
          fun i hi => byteArray_getBang_mid (by omega)
        have hg0 := hget 0 (by omega); rw [Nat.add_zero] at hg0
        have hwNat : w.toNat = v.toNat + 2 ^ 31 := by
          dsimp only [w]; rw [UInt64.toNat_or]
          have h80 : (0x80000000 : UInt64).toNat = 2 ^ 31 := rfl
          rw [h80, Nat.or_comm, ← nat_two_pow_add_eq_or (by omega : v.toNat < 2 ^ 31), Nat.add_comm]
        have hhi : ((w >>> 24) &&& 0xFF).toUInt8.toNat = v.toNat / 2 ^ 24 + 128 := by
          rw [hbyte, UInt64.toNat_shiftRight]
          have hm24 : (24 : UInt64).toNat % 64 = 24 := rfl
          rw [hm24, hwNat, Nat.shiftRight_eq_div_pow]; omega
        have htop : (b4[0]! >>> 6).toNat = 2 := by
          rw [hb0, UInt8.toNat_shiftRight, hhi]
          have h6 : (6 : UInt8).toNat % 8 = 6 := rfl
          rw [h6, Nat.shiftRight_eq_div_pow]; omega
        have hw_bit (j : Nat) (hj : j < 30) : Nat.testBit w.toNat j = Nat.testBit v.toNat j := by
          dsimp only [w]; rw [UInt64.toNat_or, Nat.testBit_or]
          have h80 : (0x80000000 : UInt64).toNat = 2 ^ 31 := rfl
          rw [h80, Nat.testBit_two_pow]; simp [show 31 ≠ j by omega]
        have hrecomb : ((((((b4[0]! &&& 0x3F).toUInt64 <<< 8) ||| b4[1]!.toUInt64) <<< 8) |||
            b4[2]!.toUInt64) <<< 8) ||| b4[3]!.toUInt64 = v := by
          rw [hb0, hb1, hb2, hb3]
          apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 64
          · rw [u64_shl8_or_byte_testBit _ _ k hk]
            by_cases h8 : k < 8
            · simp only [h8, ↓reduceIte, hbyte, Nat.testBit_mod_two_pow]; simp [hw_bit k (by omega)]
            · simp only [h8, ↓reduceIte]
              rw [u64_shl8_or_byte_testBit _ _ (k - 8) (by omega)]
              by_cases h16 : k < 16
              · simp only [show k - 8 < 8 by omega, ↓reduceIte]
                rw [u64_byte_shr_testBit w 8 (by decide) (k - 8) (by omega)]
                have hk8 : (8 : UInt64).toNat + (k - 8) = k := by
                  have : (8 : UInt64).toNat = 8 := rfl; omega
                rw [hk8, hw_bit k (by omega)]
              · simp only [show ¬(k - 8 < 8) by omega, ↓reduceIte]
                rw [u64_shl8_or_byte_testBit _ _ (k - 8 - 8) (by omega)]
                by_cases h24 : k < 24
                · simp only [show k - 8 - 8 < 8 by omega, ↓reduceIte]
                  rw [u64_byte_shr_testBit w 16 (by decide) (k - 8 - 8) (by omega)]
                  have hk16 : (16 : UInt64).toNat + (k - 8 - 8) = k := by
                    have : (16 : UInt64).toNat = 16 := rfl; omega
                  rw [hk16, hw_bit k (by omega)]
                · simp only [show ¬(k - 8 - 8 < 8) by omega, ↓reduceIte, UInt8.toNat_toUInt64,
                    UInt8.toNat_and, hhi]
                  have h3f : (0x3F : UInt8).toNat = 2 ^ 6 - 1 := rfl
                  rw [h3f, Nat.and_two_pow_sub_one_eq_mod,
                      show (v.toNat / 2 ^ 24 + 128) % 2 ^ 6 = (v.toNat / 2 ^ 24) % 2 ^ 6 by omega,
                      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
                  by_cases h30 : k < 30
                  · simp [show k - 8 - 8 - 8 < 6 by omega, show k - 8 - 8 - 8 + 24 = k by omega]
                  · have hv0 : Nat.testBit v.toNat k = false := by
                      apply Nat.testBit_lt_two_pow
                      have hp : 2 ^ 30 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
                    simp [show ¬(k - 8 - 8 - 8 < 6) by omega, hv0]
          · rw [u64_testBit_ge64 _ k hk, u64_testBit_ge64 _ k hk]
        unfold Quic.readVarint
        simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hsz,
          show ¬(out.size ≥ out.size + (4 + tail.size)) by omega, ↓reduceIte, hg0, htop,
          show 1 <<< 2 = 4 from rfl, show ¬(out.size + (4 + tail.size) - out.size < 4) by omega,
          Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
          show (4 - 1 + 1 - 1) / 1 = 3 from rfl,
          show List.range' 1 3 = [1, 2, 3] from rfl, List.forIn_cons, List.forIn_nil,
          hget 1 (by omega), hget 2 (by omega), hget 3 (by omega), hrecomb]
      · -- 8-byte varint: 2^30 ≤ v < 2^62
        simp only [h1, h2, h4, ↓reduceIte]
        rw [quic_pushBe64_bytes, byteArray_append_assoc]
        let w : UInt64 := v ||| 0xC000000000000000
        generalize hb8 : ByteArray.mk
          #[((w >>> 56) &&& 0xFF).toUInt8, ((w >>> 48) &&& 0xFF).toUInt8,
            ((w >>> 40) &&& 0xFF).toUInt8, ((w >>> 32) &&& 0xFF).toUInt8,
            ((w >>> 24) &&& 0xFF).toUInt8, ((w >>> 16) &&& 0xFF).toUInt8,
            ((w >>> 8) &&& 0xFF).toUInt8, (w &&& 0xFF).toUInt8] = b8
        have hb8sz : b8.size = 8 := by rw [← hb8]; rfl
        have hb0 : b8[0]! = ((w >>> 56) &&& 0xFF).toUInt8 := by rw [← hb8]; rfl
        have hb1 : b8[1]! = ((w >>> 48) &&& 0xFF).toUInt8 := by rw [← hb8]; rfl
        have hb2 : b8[2]! = ((w >>> 40) &&& 0xFF).toUInt8 := by rw [← hb8]; rfl
        have hb3 : b8[3]! = ((w >>> 32) &&& 0xFF).toUInt8 := by rw [← hb8]; rfl
        have hb4 : b8[4]! = ((w >>> 24) &&& 0xFF).toUInt8 := by rw [← hb8]; rfl
        have hb5 : b8[5]! = ((w >>> 16) &&& 0xFF).toUInt8 := by rw [← hb8]; rfl
        have hb6 : b8[6]! = ((w >>> 8) &&& 0xFF).toUInt8 := by rw [← hb8]; rfl
        have hb7 : b8[7]! = (w &&& 0xFF).toUInt8 := by rw [← hb8]; rfl
        have hsz : (out ++ (b8 ++ tail)).size = out.size + (8 + tail.size) := by
          rw [ByteArray.size_append, ByteArray.size_append, hb8sz]
        have hget : ∀ i < 8, (out ++ (b8 ++ tail))[out.size + i]! = b8[i]! :=
          fun i hi => byteArray_getBang_mid (by omega)
        have hg0 := hget 0 (by omega); rw [Nat.add_zero] at hg0
        have hwNat : w.toNat = v.toNat + 3 * 2 ^ 62 := by
          dsimp only [w]
          have hc0 : (0xC000000000000000 : UInt64).toNat = 3 * 2 ^ 62 := rfl
          rw [UInt64.toNat_or, hc0]
          have h1' : 2 ^ 62 + v.toNat = 2 ^ 62 ||| v.toNat := nat_two_pow_add_eq_or hv
          have h2' : 2 ^ 63 + (2 ^ 62 + v.toNat) = 2 ^ 63 ||| (2 ^ 62 + v.toNat) :=
            nat_two_pow_add_eq_or (by omega)
          have h3' : 2 ^ 63 + 2 ^ 62 = 2 ^ 63 ||| 2 ^ 62 := nat_two_pow_add_eq_or (by omega)
          rw [show v.toNat + 3 * 2 ^ 62 = 2 ^ 63 + (2 ^ 62 + v.toNat) by omega, h2', h1',
              show 3 * 2 ^ 62 = 2 ^ 63 + 2 ^ 62 by omega, h3']
          apply Nat.eq_of_testBit_eq; intro j
          simp only [Nat.testBit_or]
          cases Nat.testBit v.toNat j <;> cases Nat.testBit (2 ^ 63) j <;>
            cases Nat.testBit (2 ^ 62) j <;> rfl
        have hhi : ((w >>> 56) &&& 0xFF).toUInt8.toNat = v.toNat / 2 ^ 56 + 192 := by
          rw [hbyte, UInt64.toNat_shiftRight]
          have hm56 : (56 : UInt64).toNat % 64 = 56 := rfl
          rw [hm56, hwNat, Nat.shiftRight_eq_div_pow]; omega
        have htop : (b8[0]! >>> 6).toNat = 3 := by
          rw [hb0, UInt8.toNat_shiftRight, hhi]
          have h6 : (6 : UInt8).toNat % 8 = 6 := rfl
          rw [h6, Nat.shiftRight_eq_div_pow]; omega
        have hw_bit (j : Nat) (hj : j < 62) : Nat.testBit w.toNat j = Nat.testBit v.toNat j := by
          dsimp only [w]; rw [UInt64.toNat_or, Nat.testBit_or]
          have hc0 : (0xC000000000000000 : UInt64).toNat = 2 ^ 63 ||| 2 ^ 62 := by decide
          rw [hc0, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
          simp [show 63 ≠ j by omega, show 62 ≠ j by omega]
        have hrecomb :
            ((((((((((((((b8[0]! &&& 0x3F).toUInt64 <<< 8) ||| b8[1]!.toUInt64) <<< 8) |||
              b8[2]!.toUInt64) <<< 8) ||| b8[3]!.toUInt64) <<< 8) |||
              b8[4]!.toUInt64) <<< 8) ||| b8[5]!.toUInt64) <<< 8) |||
              b8[6]!.toUInt64) <<< 8) ||| b8[7]!.toUInt64 = v := by
          rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
          apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 64
          · rw [u64_shl8_or_byte_testBit _ _ k hk]
            by_cases h8 : k < 8
            · simp only [h8, ↓reduceIte, hbyte, Nat.testBit_mod_two_pow]; simp [hw_bit k (by omega)]
            · simp only [h8, ↓reduceIte]
              rw [u64_shl8_or_byte_testBit _ _ (k - 8) (by omega)]
              by_cases h16 : k < 16
              · simp only [show k - 8 < 8 by omega, ↓reduceIte]
                rw [u64_byte_shr_testBit w 8 (by decide) (k - 8) (by omega)]
                have hs : (8 : UInt64).toNat + (k - 8) = k := by have : (8 : UInt64).toNat = 8 := rfl; omega
                rw [hs, hw_bit k (by omega)]
              · simp only [show ¬(k - 8 < 8) by omega, ↓reduceIte]
                rw [u64_shl8_or_byte_testBit _ _ (k - 8 - 8) (by omega)]
                by_cases h24 : k < 24
                · simp only [show k - 8 - 8 < 8 by omega, ↓reduceIte]
                  rw [u64_byte_shr_testBit w 16 (by decide) (k - 8 - 8) (by omega)]
                  have hs : (16 : UInt64).toNat + (k - 8 - 8) = k := by have : (16 : UInt64).toNat = 16 := rfl; omega
                  rw [hs, hw_bit k (by omega)]
                · simp only [show ¬(k - 8 - 8 < 8) by omega, ↓reduceIte]
                  rw [u64_shl8_or_byte_testBit _ _ (k - 8 - 8 - 8) (by omega)]
                  by_cases h32 : k < 32
                  · simp only [show k - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                    rw [u64_byte_shr_testBit w 24 (by decide) (k - 8 - 8 - 8) (by omega)]
                    have hs : (24 : UInt64).toNat + (k - 8 - 8 - 8) = k := by have : (24 : UInt64).toNat = 24 := rfl; omega
                    rw [hs, hw_bit k (by omega)]
                  · simp only [show ¬(k - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
                    rw [u64_shl8_or_byte_testBit _ _ (k - 8 - 8 - 8 - 8) (by omega)]
                    by_cases h40 : k < 40
                    · simp only [show k - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                      rw [u64_byte_shr_testBit w 32 (by decide) (k - 8 - 8 - 8 - 8) (by omega)]
                      have hs : (32 : UInt64).toNat + (k - 8 - 8 - 8 - 8) = k := by have : (32 : UInt64).toNat = 32 := rfl; omega
                      rw [hs, hw_bit k (by omega)]
                    · simp only [show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
                      rw [u64_shl8_or_byte_testBit _ _ (k - 8 - 8 - 8 - 8 - 8) (by omega)]
                      by_cases h48 : k < 48
                      · simp only [show k - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                        rw [u64_byte_shr_testBit w 40 (by decide) (k - 8 - 8 - 8 - 8 - 8) (by omega)]
                        have hs : (40 : UInt64).toNat + (k - 8 - 8 - 8 - 8 - 8) = k := by have : (40 : UInt64).toNat = 40 := rfl; omega
                        rw [hs, hw_bit k (by omega)]
                      · simp only [show ¬(k - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
                        rw [u64_shl8_or_byte_testBit _ _ (k - 8 - 8 - 8 - 8 - 8 - 8) (by omega)]
                        by_cases h56 : k < 56
                        · simp only [show k - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                          rw [u64_byte_shr_testBit w 48 (by decide) (k - 8 - 8 - 8 - 8 - 8 - 8) (by omega)]
                          have hs : (48 : UInt64).toNat + (k - 8 - 8 - 8 - 8 - 8 - 8) = k := by have : (48 : UInt64).toNat = 48 := rfl; omega
                          rw [hs, hw_bit k (by omega)]
                        · simp only [show ¬(k - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte,
                            UInt8.toNat_toUInt64, UInt8.toNat_and, hhi]
                          have h3f : (0x3F : UInt8).toNat = 2 ^ 6 - 1 := rfl
                          rw [h3f, Nat.and_two_pow_sub_one_eq_mod,
                              show (v.toNat / 2 ^ 56 + 192) % 2 ^ 6 = (v.toNat / 2 ^ 56) % 2 ^ 6 by omega,
                              Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
                          by_cases h62 : k < 62
                          · simp [show k - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 6 by omega,
                              show k - 8 - 8 - 8 - 8 - 8 - 8 - 8 + 56 = k by omega]
                          · have hv0 : Nat.testBit v.toNat k = false := by
                              apply Nat.testBit_lt_two_pow
                              have hp : 2 ^ 62 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
                            simp [show ¬(k - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 6) by omega, hv0]
          · rw [u64_testBit_ge64 _ k hk, u64_testBit_ge64 _ k hk]
        unfold Quic.readVarint
        simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hsz,
          show ¬(out.size ≥ out.size + (8 + tail.size)) by omega, ↓reduceIte, hg0, htop,
          show 1 <<< 3 = 8 from rfl, show ¬(out.size + (8 + tail.size) - out.size < 8) by omega,
          Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
          show (8 - 1 + 1 - 1) / 1 = 7 from rfl,
          show List.range' 1 7 = [1, 2, 3, 4, 5, 6, 7] from rfl, List.forIn_cons, List.forIn_nil,
          hget 1 (by omega), hget 2 (by omega), hget 3 (by omega), hget 4 (by omega),
          hget 5 (by omega), hget 6 (by omega), hget 7 (by omega), hrecomb]

/-- **Prefix-Free Injectivity of QUIC Variable-Length Integers:**
If two encoded varints (with arbitrary trailing payloads) produce equal byte streams,
both the 62-bit integer values AND the remaining trailing byte streams are identical. -/
theorem quic_pushVarint_prefix_free_injective (out t1 t2 : ByteArray) (v1 v2 : UInt64)
    (hv1 : v1.toNat < 2 ^ 62) (hv2 : v2.toNat < 2 ^ 62)
    (heq : Quic.pushVarint out v1 ++ t1 = Quic.pushVarint out v2 ++ t2) :
    v1 = v2 ∧ t1 = t2 := by
  have r1 := quic_readVarint_pushVarint_roundtrip out t1 v1 hv1
  have r2 := quic_readVarint_pushVarint_roundtrip out t2 v2 hv2
  rw [heq] at r1; rw [r1] at r2
  injection r2 with _ hvEq _
  subst hvEq
  exact ⟨rfl, byteArray_append_cancel_left heq⟩

/-- **Bounds & 62-Bit Range Safety of `Quic.readVarint`:**
Whenever `Quic.readVarint b pos` succeeds, it strictly advances `pos` by `1, 2, 4,` or `8`
bytes within `b.size`, and the decoded value is strictly below `2 ^ 62`; conversely, out-of-bounds
or truncated inputs always fail closed with `ok = false`. -/
theorem quic_readVarint_bounds (b : ByteArray) (pos : Nat) :
    let r := Quic.readVarint b pos
    (pos ≥ b.size → r.ok = false) ∧
    (r.ok = true →
      pos < r.nextPos ∧ r.nextPos ≤ b.size ∧
      (r.nextPos - pos = 1 ∨ r.nextPos - pos = 2 ∨ r.nextPos - pos = 4 ∨ r.nextPos - pos = 8) ∧
      r.val.toNat < 2 ^ 62) := by
  intro r
  constructor
  · intro hge; dsimp only [r, Quic.readVarint]; simp [Id.run, pure, Pure.pure, hge]
  · intro hok
    dsimp only [r, Quic.readVarint] at hok ⊢
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind] at hok ⊢
    by_cases h1 : pos ≥ b.size
    · simp [h1] at hok
    · simp only [h1, ↓reduceIte] at hok ⊢
      have hshift : (b[pos]! >>> 6).toNat < 4 := by
        rw [UInt8.toNat_shiftRight]
        have h6 : (6 : UInt8).toNat % 8 = 6 := rfl
        have hlt : b[pos]!.toNat < 256 := b[pos]!.toBitVec.isLt
        rw [h6, Nat.shiftRight_eq_div_pow]; omega
      generalize hshDef : (b[pos]! >>> 6).toNat = shift at hshift hok ⊢
      have hnVal : (1 <<< shift) = 1 ∨ (1 <<< shift) = 2 ∨ (1 <<< shift) = 4 ∨ (1 <<< shift) = 8 := by
        match shift with
        | 0 => left; rfl
        | 1 => right; left; rfl
        | 2 => right; right; left; rfl
        | 3 => right; right; right; rfl
        | _ + 4 => omega
      generalize hnDef : (1 <<< shift) = n at hnVal hok ⊢
      have hnpos : n ≥ 1 := by rcases hnVal with h | h | h | h <;> omega
      have hnle8 : n ≤ 8 := by rcases hnVal with h | h | h | h <;> omega
      by_cases h2 : b.size - pos < n
      · simp [h2] at hok
      · simp only [h2, ↓reduceIte] at hok ⊢
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rcases hnVal with h | h | h | h
          · left; omega
          · right; left; omega
          · right; right; left; omega
          · right; right; right; omega
        · have hstepBound : ∀ (k : Nat) (x : UInt64) (y : UInt8),
              x.toNat < 2 ^ k → k + 8 ≤ 64 →
              ((x <<< 8) ||| y.toUInt64).toNat < 2 ^ (k + 8) := by
            intro k x y hx hk
            rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
            have hm8 : (8 : UInt64).toNat % 64 = 8 := rfl
            rw [hm8, Nat.shiftLeft_eq]
            have hxsh : x.toNat * 2 ^ 8 < 2 ^ (k + 8) := by
              rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (by omega)
            have hpow64 : 2 ^ (k + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
            rw [Nat.mod_eq_of_lt (by omega)]
            have hy : y.toNat < 2 ^ (k + 8) := by
              have hy8 : y.toNat < 2 ^ 8 := y.toBitVec.isLt
              have hp : 2 ^ 8 ≤ 2 ^ (k + 8) := Nat.pow_le_pow_right (by omega) (by omega); omega
            exact Nat.or_lt_two_pow hxsh hy
          have hloopBound : ∀ (m start k : Nat) (acc : UInt64),
              acc.toNat < 2 ^ k → k + 8 * m ≤ 64 →
              (forIn (m := Id) (List.range' start m) acc
                (fun i cur => ForInStep.yield ((cur <<< 8) ||| b[pos + i]!.toUInt64)) : UInt64).toNat
                < 2 ^ (k + 8 * m) := by
            intro m
            induction m with
            | zero =>
              intro start k acc hacc _
              simp only [List.range'_zero, List.forIn_nil, pure, Pure.pure, Nat.mul_zero, Nat.add_zero]
              exact hacc
            | succ m' ih =>
              intro start k acc hacc hk
              rw [List.range'_succ, List.forIn_cons]; simp only [bind, Bind.bind]
              have h1' := hstepBound k acc b[pos + start]! hacc (by omega)
              have h2' := ih (start + 1) (k + 8) ((acc <<< 8) ||| b[pos + start]!.toUInt64) h1' (by omega)
              rwa [show k + 8 + 8 * m' = k + 8 * (m' + 1) by omega] at h2'
          have hinit : (b[pos]! &&& 0x3F).toUInt64.toNat < 2 ^ 6 := by
            rw [UInt8.toNat_toUInt64, UInt8.toNat_and]
            have h3f : (0x3F : UInt8).toNat = 2 ^ 6 - 1 := rfl
            rw [h3f, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
          simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
          have hcnt : (n - 1 + 1 - 1) / 1 = n - 1 := by omega
          rw [hcnt]
          have hres := hloopBound (n - 1) 1 6 (b[pos]! &&& 0x3F).toUInt64 hinit (by omega)
          have hpow : 2 ^ (6 + 8 * (n - 1)) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
          omega

-- ============================================================================
-- Section 2: RFC 9000 Appendix A.3 Packet Number Reconstruction
-- ============================================================================

/-- When no prior packet has been received (`hasLargest = false`), `Quic.expandPn` returns
`truncated` unchanged for any valid `nbits` (`1 ≤ nbits ≤ 32`) and `truncated < 2^nbits`. -/
theorem quic_expandPn_no_largest (largest truncated : UInt64) (nbits : Nat)
    (hnb1 : 1 ≤ nbits) (hnb32 : nbits ≤ 32) (htrunc : truncated.toNat < 2 ^ nbits) :
    Quic.expandPn false largest truncated nbits = truncated := by
  unfold Quic.expandPn
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h0and : (0 : UInt64) &&& (0xFFFFFFFFFFFFFFFF ^^^ (((1 : UInt64) <<< nbits.toUInt64) - 1)) = 0 := by
    apply UInt64.toNat_inj.mp; simp
  have h0or : (0 : UInt64) ||| truncated = truncated := by apply UInt64.toNat_inj.mp; simp
  rw [h0and, h0or]
  have hwinNat : ((1 : UInt64) <<< nbits.toUInt64).toNat = 2 ^ nbits := by
    rw [UInt64.toNat_shiftLeft]
    have hnbMod : nbits.toUInt64.toNat % 64 = nbits := by simp [Nat.toUInt64]; omega
    rw [hnbMod, UInt64.toNat_one, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  have hhwinNat : (((1 : UInt64) <<< nbits.toUInt64) >>> 1).toNat = 2 ^ (nbits - 1) := by
    rw [UInt64.toNat_shiftRight, hwinNat]
    have h1m : (1 : UInt64).toNat % 64 = 1 := rfl
    rw [h1m, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hpow : 2 ^ nbits = 2 ^ (nbits - 1) * 2 := by
      rw [← Nat.pow_succ, show (nbits - 1).succ = nbits by omega]
    rw [hpow, Nat.mul_div_cancel _ (by omega)]
  have hlt264 : truncated.toNat + 2 ^ (nbits - 1) < 2 ^ 64 := by
    have hp1 : 2 ^ nbits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hnb32
    have hp2 : 2 ^ (nbits - 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega); omega
  have hg1 : ¬(truncated + (((1 : UInt64) <<< nbits.toUInt64) >>> 1) ≤ 0) := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, hhwinNat, Nat.mod_eq_of_lt hlt264]
    have hp : 2 ^ (nbits - 1) ≥ 1 := Nat.one_le_two_pow
    have h0 : (0 : UInt64).toNat = 0 := rfl; omega
  have hg2 : ¬(truncated ≥ (1 : UInt64) <<< nbits.toUInt64) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, hwinNat]; omega
  simp [hg1, hg2]

/-- **Universal RFC 9000 Appendix A.3 Packet Number Reconstruction Theorem:**
For ANY packet-number width `1 ≤ nbits ≤ 32` (covering 1/2/3/4-byte wire packet numbers:
`nbits = 8, 16, 24, 32`), ANY largest acknowledged packet number `largest` with
`largest + 1 < 2^62`, and ANY true packet number `pn < 2^62` within the RFC 9000 half-window
`(expected - 2^(nbits - 1), expected + 2^(nbits - 1)]` around `expected := largest + 1`,
`Quic.expandPn true largest (pn &&& (2^nbits - 1)) nbits` ALWAYS reconstructs the exact
full 62-bit packet number `pn`. -/
theorem quic_expandPn_exact_recovery (largest pn : UInt64) (nbits : Nat)
    (hnb1 : 1 ≤ nbits) (hnb32 : nbits ≤ 32)
    (hlargest : largest.toNat + 1 < 2 ^ 62) (hpn : pn.toNat < 2 ^ 62)
    (hlo : largest.toNat + 1 < pn.toNat + 2 ^ (nbits - 1))
    (hhi : pn.toNat ≤ largest.toNat + 1 + 2 ^ (nbits - 1)) :
    let win : UInt64 := (1 : UInt64) <<< nbits.toUInt64
    let truncated : UInt64 := pn &&& (win - 1)
    Quic.expandPn true largest truncated nbits = pn := by
  intro win truncated
  have hWpow : 2 ^ nbits = 2 * 2 ^ (nbits - 1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ, show (nbits - 1).succ = nbits by omega]
  have hWle32 : 2 ^ nbits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hnb32
  have hWpos : 2 ^ nbits ≥ 2 := by
    have : 2 ^ 1 ≤ 2 ^ nbits := Nat.pow_le_pow_right (by omega) hnb1; omega
  have hHpos : 2 ^ (nbits - 1) ≥ 1 := Nat.one_le_two_pow
  have hwinNat : win.toNat = 2 ^ nbits := by
    dsimp only [win]; rw [UInt64.toNat_shiftLeft]
    have hnbMod : nbits.toUInt64.toNat % 64 = nbits := by simp [Nat.toUInt64]; omega
    rw [hnbMod, UInt64.toNat_one, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (by omega : 2 ^ nbits < 2 ^ 64)]
  have hhwinNat : (win >>> 1).toNat = 2 ^ (nbits - 1) := by
    rw [UInt64.toNat_shiftRight, hwinNat]
    have h1m : (1 : UInt64).toNat % 64 = 1 := rfl
    rw [h1m, Nat.shiftRight_eq_div_pow, Nat.pow_one, hWpow, Nat.mul_div_cancel_left _ (by omega)]
  have hmaskNat : (win - 1).toNat = 2 ^ nbits - 1 := by
    have hle1 : (1 : UInt64) ≤ win := by
      rw [UInt64.le_iff_toNat_le, hwinNat, UInt64.toNat_one]; omega
    rw [UInt64.toNat_sub_of_le win 1 hle1, hwinNat, UInt64.toNat_one]
  have hexpNat : (largest + 1).toNat = largest.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have htruncNat : truncated.toNat = pn.toNat % 2 ^ nbits := by
    dsimp only [truncated]; rw [UInt64.toNat_and, hmaskNat, Nat.and_two_pow_sub_one_eq_mod]
  let E := largest.toNat + 1
  let W := 2 ^ nbits
  let H := 2 ^ (nbits - 1)
  let cand : UInt64 := ((largest + 1) &&& (0xFFFFFFFFFFFFFFFF ^^^ (win - 1))) ||| truncated
  have hcandNat : cand.toNat = (E / W) * W + pn.toNat % W := by
    have hnotMask : ∀ k < 64,
        Nat.testBit (0xFFFFFFFFFFFFFFFF ^^^ (win - 1)).toNat k = decide (nbits ≤ k) := by
      intro k hk
      rw [UInt64.toNat_xor, Nat.testBit_xor, hmaskNat]
      have hff : Nat.testBit (0xFFFFFFFFFFFFFFFF : UInt64).toNat k = true := by
        have : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; simp [hk]
      rw [hff, Nat.testBit_two_pow_sub_one]
      by_cases hkn : k < nbits
      · simp [hkn, show ¬(nbits ≤ k) by omega]
      · simp [hkn, show nbits ≤ k by omega]
    have hsum_or : (E / W) * W + pn.toNat % W = ((E / W) * W) ||| (pn.toNat % W) := by
      apply Nat.eq_of_testBit_eq; intro k
      have h1 : (E / W) * W = (E / W) <<< nbits := by dsimp only [W]; rw [Nat.shiftLeft_eq]
      have h2 : Nat.testBit ((E / W) * W + pn.toNat % W) k =
          if k < nbits then Nat.testBit (pn.toNat % W) k else Nat.testBit (E / W) (k - nbits) := by
        have hlt : pn.toNat % W < W := Nat.mod_lt _ (by omega)
        by_cases hkn : k < nbits
        · simp only [hkn, ↓reduceIte, Nat.testBit]
          have hdvd : 2 ^ k ∣ W := Nat.pow_dvd_pow 2 (by omega)
          rcases hdvd with ⟨q, hq⟩
          have hqeven : 2 ∣ q := by
            have hpow : 2 ^ (k + 1) ∣ W := Nat.pow_dvd_pow 2 (by omega)
            rcases hpow with ⟨q', hq'⟩
            have hmul : 2 ^ k * q = 2 ^ k * (2 * q') := by
              rw [← hq, hq', Nat.pow_succ, Nat.mul_assoc]
            exact ⟨q', Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) hmul⟩
          rcases hqeven with ⟨q2, rfl⟩
          have hshift : ((E / W) * W + pn.toNat % W) >>> k =
              (pn.toNat % W) >>> k + 2 * ((E / W) * q2) := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hrew : (E / W) * W + pn.toNat % W =
                pn.toNat % W + 2 ^ k * (2 * ((E / W) * q2)) := by
              rw [Nat.add_comm]; congr 1
              rw [hq, Nat.mul_left_comm]; congr 1; rw [Nat.mul_left_comm]
            rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
          rw [hshift]; simp
        · simp only [hkn, ↓reduceIte, Nat.testBit]
          have hpow : 2 ^ k = W * 2 ^ (k - nbits) := by
            dsimp only [W]; rw [← Nat.pow_add, show nbits + (k - nbits) = k by omega]
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hpow,
              ← Nat.div_div_eq_div_mul, Nat.add_comm,
              Nat.add_mul_div_right _ _ (by omega : 0 < W),
              Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [h2, Nat.testBit_or, h1, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      by_cases hkn : k < nbits
      · simp [hkn, show ¬(nbits ≤ k) by omega]
      · simp [hkn, show nbits ≤ k by omega]
    apply Nat.eq_of_testBit_eq; intro k
    rw [hsum_or]; dsimp only [cand]
    rw [UInt64.toNat_or, UInt64.toNat_and, htruncNat, hexpNat, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_or]
    have hmul : (E / W) * W = (E / W) <<< nbits := by dsimp only [W]; rw [Nat.shiftLeft_eq]
    rw [hmul, Nat.testBit_shiftLeft]
    by_cases hk64 : k < 64
    · rw [hnotMask k hk64]
      by_cases hkn : k < nbits
      · dsimp only [W]
        rw [Nat.testBit_mod_two_pow]
        simp [hkn, show ¬(nbits ≤ k) by omega]
      · have hdiv : Nat.testBit (E / W) (k - nbits) = Nat.testBit E k := by
          dsimp only [W]; rw [Nat.testBit_div_two_pow, show k - nbits + nbits = k by omega]
        have hmod : Nat.testBit (pn.toNat % 2 ^ nbits) k = false := by
          rw [Nat.testBit_mod_two_pow]; simp [hkn]
        dsimp only [E, W] at hdiv ⊢
        simp [show nbits ≤ k by omega, hdiv, hmod]
    · have hE0 : Nat.testBit (largest.toNat + 1) k = false := by
        apply Nat.testBit_lt_two_pow
        have hpow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
      have hdiv0 : Nat.testBit (E / W) (k - nbits) = false := by
        apply Nat.testBit_lt_two_pow
        have hpow : 2 ^ (64 - nbits) ≤ 2 ^ (k - nbits) := Nat.pow_le_pow_right (by omega) (by omega)
        have hq : E / W < 2 ^ (64 - nbits) := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < W)]
          have : 2 ^ (64 - nbits) * W = 2 ^ 64 := by
            dsimp only [W]; rw [← Nat.pow_add, show 64 - nbits + nbits = 64 by omega]
          omega
        omega
      have hmod0 : Nat.testBit (pn.toNat % 2 ^ nbits) k = false := by
        rw [Nat.testBit_mod_two_pow]; simp [show ¬(k < nbits) by omega]
      dsimp only [W] at hdiv0 ⊢
      simp [hE0, hdiv0, hmod0]
  have hmaxPn : ((1 : UInt64) <<< 62).toNat = 2 ^ 62 := by decide
  have hcandLt : cand.toNat < 2 ^ 62 + W := by
    have h1 : (E / W) * W ≤ E := Nat.div_mul_le_self E W
    have h2 : pn.toNat % W < W := Nat.mod_lt _ (by omega); omega
  have hqE : E = (E / W) * W + E % W := by rw [Nat.mul_comm]; exact (Nat.div_add_mod E W).symm
  have hqP : pn.toNat = (pn.toNat / W) * W + pn.toNat % W := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod pn.toNat W).symm
  have hmodE : E % W < W := Nat.mod_lt _ (by omega)
  have hmodP : pn.toNat % W < W := Nat.mod_lt _ (by omega)
  have hqdiff : pn.toNat / W = E / W ∨ pn.toNat / W = E / W + 1 ∨ pn.toNat / W + 1 = E / W := by
    by_cases h1 : pn.toNat / W ≥ E / W + 2
    · have : (pn.toNat / W) * W ≥ (E / W + 2) * W := Nat.mul_le_mul_right W h1
      rw [Nat.add_mul] at this; omega
    · by_cases h2 : E / W ≥ pn.toNat / W + 2
      · have : (E / W) * W ≥ (pn.toNat / W + 2) * W := Nat.mul_le_mul_right W h2
        rw [Nat.add_mul] at this; omega
      · omega
  unfold Quic.expandPn
  simp only [↓reduceIte]
  change (if cand + (win >>> 1) ≤ largest + (1 : UInt64) && cand < ((1 : UInt64) <<< 62) - win then cand + win
    else if cand > largest + (1 : UInt64) + (win >>> 1) && cand ≥ win then cand - win
    else cand) = pn
  have hcandAddH : (cand + (win >>> 1)).toNat = cand.toNat + H := by
    rw [UInt64.toNat_add, hhwinNat, Nat.mod_eq_of_lt (by omega)]
  have hexpAddH : (largest + (1 : UInt64) + (win >>> 1)).toNat = E + H := by
    rw [UInt64.toNat_add, hexpNat, hhwinNat, Nat.mod_eq_of_lt (by omega)]
  have hmaxSub : (((1 : UInt64) <<< 62) - win).toNat = 2 ^ 62 - W := by
    have hleW : win ≤ (1 : UInt64) <<< 62 := by
      rw [UInt64.le_iff_toNat_le, hmaxPn, hwinNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ hleW, hmaxPn, hwinNat]
  rcases hqdiff with hEq | hPlus | hMinus
  · have hcp : cand.toNat = pn.toNat := by rw [hcandNat, ← hEq]; omega
    have hg1 : ¬(cand + (win >>> 1) ≤ largest + (1 : UInt64)) := by
      rw [UInt64.le_iff_toNat_le, hcandAddH, hexpNat]; omega
    have hg2 : ¬(cand > largest + (1 : UInt64) + (win >>> 1)) := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hexpAddH]; omega
    simp only [hg1, hg2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact UInt64.toNat_inj.mp hcp
  · have hcp : pn.toNat = cand.toNat + W := by
      rw [hqP, hPlus, Nat.add_mul, Nat.one_mul, hcandNat]; omega
    have hg1a : cand + (win >>> 1) ≤ largest + (1 : UInt64) := by
      rw [UInt64.le_iff_toNat_le, hcandAddH, hexpNat]; omega
    have hg1b : cand < ((1 : UInt64) <<< 62) - win := by
      rw [UInt64.lt_iff_toNat_lt, hmaxSub]; omega
    simp only [hg1a, hg1b, decide_true, Bool.and_self, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hwinNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have hcp : cand.toNat = pn.toNat + W := by
      rw [hcandNat, ← hMinus, Nat.add_mul, Nat.one_mul]; omega
    have hg1 : ¬(cand + (win >>> 1) ≤ largest + (1 : UInt64)) := by
      rw [UInt64.le_iff_toNat_le, hcandAddH, hexpNat]; omega
    have hg2a : cand > largest + (1 : UInt64) + (win >>> 1) := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hexpAddH]; omega
    have hg2b : win ≤ cand := by rw [UInt64.le_iff_toNat_le, hwinNat]; omega
    simp only [hg1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hg2a, show cand ≥ win from hg2b, decide_true, Bool.and_self]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le cand win hg2b, hwinNat]; omega

/-- Official RFC 9000 Appendix A.3 worked example (`largest = 0xa82f30ea`, `truncated = 0x9b32`,
`nbits = 16` reconstructs `0xa82f9b32`). -/
theorem quic_expandPn_rfc9000_appendix_a3_example :
    Quic.expandPn true 0xa82f30ea 0x9b32 16 = 0xa82f9b32 := by decide

-- ============================================================================
-- Section 3: AEAD Nonce Uniqueness, Header Protection & Connection Safety
-- ============================================================================

/-- Exact 12-byte specification of `Quic.makeNonce`: preserves length 12, leaves IV bytes `0..3`
intact, and XORs the big-endian 64-bit packet number `pn` into bytes `4..11`. -/
theorem quic_makeNonce_spec (iv : ByteArray) (pn : UInt64) (hiv : iv.size = 12) :
    let n := Quic.makeNonce iv pn
    n.size = 12 ∧
    (∀ i < 4, n[i]! = iv[i]!) ∧
    (∀ k < 8, n[4 + k]! = iv[4 + k]! ^^^ (pn >>> (8 * (7 - k)).toUInt64).toUInt8) := by
  have hgen : ∀ (m n : Nat) (acc : ByteArray),
      n + m = 8 → acc.size = 12 →
      (∀ i < 4, acc[i]! = iv[i]!) →
      (∀ k < n, acc[4 + k]! = iv[4 + k]! ^^^ (pn >>> (8 * (7 - k)).toUInt64).toUInt8) →
      (∀ k, n ≤ k → k < 8 → acc[4 + k]! = iv[4 + k]!) →
      let out : ByteArray := forIn (m := Id) (List.range' n m) acc fun i cur =>
        ForInStep.yield (cur.set! (4 + i) (cur[4 + i]! ^^^ (pn >>> (8 * (7 - i)).toUInt64).toUInt8))
      out.size = 12 ∧
      (∀ i < 4, out[i]! = iv[i]!) ∧
      (∀ k < 8, out[4 + k]! = iv[4 + k]! ^^^ (pn >>> (8 * (7 - k)).toUInt64).toUInt8) := by
    intro m
    induction m with
    | zero =>
      intro n acc hnm hsz hpfx hdone _
      simp only [List.range'_zero, List.forIn_nil, pure, Pure.pure]
      exact ⟨hsz, hpfx, fun k hk => hdone k (by omega)⟩
    | succ m' ih =>
      intro n acc hnm hsz hpfx hdone hrem
      let acc' := acc.set! (4 + n) (acc[4 + n]! ^^^ (pn >>> (8 * (7 - n)).toUInt64).toUInt8)
      have hstep : (forIn (m := Id) (List.range' n (m' + 1)) acc fun i cur =>
          ForInStep.yield (cur.set! (4 + i) (cur[4 + i]! ^^^ (pn >>> (8 * (7 - i)).toUInt64).toUInt8))) =
        forIn (m := Id) (List.range' (n + 1) m') acc' fun i cur =>
          ForInStep.yield (cur.set! (4 + i) (cur[4 + i]! ^^^ (pn >>> (8 * (7 - i)).toUInt64).toUInt8)) := by
        rw [List.range'_succ, List.forIn_cons]; rfl
      dsimp only; rw [hstep]
      apply ih (n + 1) acc' (by omega)
      · rw [byteArray_size_setBang]; exact hsz
      · intro i hi; rw [byteArray_getBang_setBang_ne (by omega) (by omega)]; exact hpfx i hi
      · intro k hk
        by_cases hkn : k = n
        · subst hkn; rw [byteArray_getBang_setBang_eq (by omega), hrem k (Nat.le_refl _) (by omega)]
        · rw [byteArray_getBang_setBang_ne (by omega) (by omega)]; exact hdone k (by omega)
      · intro k hk1 hk2; rw [byteArray_getBang_setBang_ne (by omega) (by omega)]; exact hrem k (by omega) hk2
  unfold Quic.makeNonce
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  exact hgen 8 0 iv (by omega) hiv (fun _ _ => rfl) (fun _ hk => by omega) (fun _ _ _ => rfl)

/-- **Per-Packet AEAD Nonce Uniqueness (`Quic.makeNonce` Injectivity):**
For any 12-byte QUIC packet protection IV, distinct 64-bit packet numbers ALWAYS yield
distinct 12-byte AEAD nonces. -/
theorem quic_makeNonce_injective (iv : ByteArray) (pn1 pn2 : UInt64)
    (hiv : iv.size = 12) (heq : Quic.makeNonce iv pn1 = Quic.makeNonce iv pn2) :
    pn1 = pn2 := by
  have s1 := quic_makeNonce_spec iv pn1 hiv
  have s2 := quic_makeNonce_spec iv pn2 hiv
  have hbyte : ∀ k < 8,
      (pn1 >>> (8 * (7 - k)).toUInt64).toUInt8 = (pn2 >>> (8 * (7 - k)).toUInt64).toUInt8 := by
    intro k hk
    have hg := congrArg (fun b : ByteArray => b[4 + k]!) heq
    rw [s1.2.2 k hk, s2.2.2 k hk] at hg
    apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro b
    have hbit := congrArg (fun x : UInt8 => Nat.testBit x.toNat b) hg
    simp only [UInt8.toNat_xor, Nat.testBit_xor] at hbit
    revert hbit
    generalize Nat.testBit iv[4 + k]!.toNat b = a
    generalize Nat.testBit (pn1 >>> (8 * (7 - k)).toUInt64).toUInt8.toNat b = x
    generalize Nat.testBit (pn2 >>> (8 * (7 - k)).toUInt64).toUInt8.toNat b = y
    cases a <;> cases x <;> cases y <;> decide
  apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 64
  · let k := 7 - b / 8
    have hk : k < 8 := by omega
    have hrem : b % 8 < 8 := Nat.mod_lt b (by omega)
    have hbit := congrArg (fun x : UInt8 => Nat.testBit x.toNat (b % 8)) (hbyte k hk)
    have hmod64 : ((8 * (7 - k)).toUInt64).toNat % 64 = 8 * (b / 8) := by
      have : ((8 * (7 - k)).toUInt64).toNat = 8 * (7 - k) := by simp [Nat.toUInt64]; omega
      rw [this]; omega
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, hrem, decide_true, Bool.true_and, hmod64] at hbit
    have hrecomb : 8 * (b / 8) + b % 8 = b := by omega
    simpa [hrecomb] using hbit
  · rw [u64_testBit_ge64 _ b hb, u64_testBit_ge64 _ b hb]

/-- **RFC 9001 §5.4 Header Protection First-Byte Mask Invariants:**
Header protection XOR (`firstMask = if (b0 &&& 0x80) != 0 then 0x0F else 0x1F`) is an exact
involution, preserves the top 4 bits (Header Form, Fixed Bit, Long Packet Type) on long
headers, and preserves the top 3 bits (Header Form, Fixed Bit, Spin Bit) on short headers. -/
theorem quic_header_protection_first_byte_invariants (b0 m0 : UInt8) :
    let firstMask : UInt8 := if (b0 &&& 0x80) != 0 then 0x0F else 0x1F
    let masked := b0 ^^^ (m0 &&& firstMask)
    (masked ^^^ (m0 &&& firstMask) = b0) ∧
    ((b0 &&& 0x80) ≠ 0 → (masked &&& 0xF0) = (b0 &&& 0xF0)) ∧
    ((b0 &&& 0x80) = 0 → (masked &&& 0xE0) = (b0 &&& 0xE0)) := by
  intro firstMask masked
  refine ⟨?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
    simp only [masked, UInt8.toNat_xor, Nat.testBit_xor]
    cases Nat.testBit b0.toNat k <;> cases Nat.testBit (m0 &&& firstMask).toNat k <;> rfl
  · intro hlong
    have hfm : firstMask = 0x0F := by dsimp only [firstMask]; simp [bne_iff_ne, hlong]
    apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
    simp only [masked, hfm, UInt8.toNat_and, UInt8.toNat_xor, Nat.testBit_and, Nat.testBit_xor]
    have h0f : Nat.testBit (0x0F : UInt8).toNat k = decide (k < 4) := by
      have : (0x0F : UInt8).toNat = 2 ^ 4 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]
    have hf0 : Nat.testBit (0xF0 : UInt8).toNat k = (decide (4 ≤ k) && decide (k < 8)) := by
      by_cases hk : k < 8
      · revert hk; match k with
        | 0 => decide | 1 => decide | 2 => decide | 3 => decide
        | 4 => decide | 5 => decide | 6 => decide | 7 => decide
        | _ + 8 => intro h; omega
      · have h0 : Nat.testBit (0xF0 : UInt8).toNat k = false := by
          apply Nat.testBit_lt_two_pow
          have hp : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have hlt : (0xF0 : UInt8).toNat < 2 ^ 8 := by decide
          omega
        rw [h0]; simp [hk]
    rw [h0f, hf0]
    by_cases hk4 : k < 4
    · simp [hk4, show ¬(4 ≤ k) by omega]
    · simp [hk4]
  · intro hshort
    have hfm : firstMask = 0x1F := by dsimp only [firstMask]; simp [hshort]
    apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
    simp only [masked, hfm, UInt8.toNat_and, UInt8.toNat_xor, Nat.testBit_and, Nat.testBit_xor]
    have h1f : Nat.testBit (0x1F : UInt8).toNat k = decide (k < 5) := by
      have : (0x1F : UInt8).toNat = 2 ^ 5 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]
    have he0 : Nat.testBit (0xE0 : UInt8).toNat k = (decide (5 ≤ k) && decide (k < 8)) := by
      by_cases hk : k < 8
      · revert hk; match k with
        | 0 => decide | 1 => decide | 2 => decide | 3 => decide
        | 4 => decide | 5 => decide | 6 => decide | 7 => decide
        | _ + 8 => intro h; omega
      · have h0 : Nat.testBit (0xE0 : UInt8).toNat k = false := by
          apply Nat.testBit_lt_two_pow
          have hp : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have hlt : (0xE0 : UInt8).toNat < 2 ^ 8 := by decide
          omega
        rw [h0]; simp [hk]
    rw [h1f, he0]
    by_cases hk5 : k < 5
    · simp [hk5, show ¬(5 ≤ k) by omega]
    · simp [hk5]

/-- **RFC 9000 Packet Header Flags & Key-Update Invariants:**
Initial (`0xC3`), Handshake (`0xE3`), and 1-RTT (`0x43`/`0x47`) header first bytes all set
the QUIC Fixed Bit (`0x40`) and 4-byte packet number length (`0x03`); `PacketKeys.nextGeneration`
preserves header protection keys per RFC 9001 §6; RFC 9000/9001 constants have exact sizes. -/
theorem quic_header_flags_and_crypto_constants (k : Quic.PacketKeys) :
    ((0xC0 : UInt8) ||| ((0 : UInt8) <<< 4) ||| 0x03) = 0xC3 ∧
    ((0xC0 : UInt8) ||| ((2 : UInt8) <<< 4) ||| 0x03) = 0xE3 ∧
    ((0x40 : UInt8) ||| 0x03 ||| 0x00) = 0x43 ∧
    ((0x40 : UInt8) ||| 0x03 ||| 0x04) = 0x47 ∧
    k.nextGeneration.hp = k.hp ∧
    k.nextGeneration.hpRk = k.hpRk ∧
    k.nextGeneration.hpChaCha = k.hpChaCha ∧
    k.nextGeneration.suite = k.suite ∧
    Quic.maxDatagram = 1200 ∧
    Quic.initialSaltV1.size = 20 ∧
    Quic.retryKeyV1.size = 16 ∧
    Quic.retryNonceV1.size = 12 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- **Constant-Time Equality Soundness & Completeness (`Quic.ctEq`):**
`Quic.ctEq a b = true` if and only if `a = b`. -/
theorem quic_ctEq_iff (a b : ByteArray) : Quic.ctEq a b = true ↔ a = b := by
  unfold Quic.ctEq
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  by_cases hsz : a.size = b.size
  · have hne : (a.size != b.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    have hloop : ∀ (m start : Nat) (acc : UInt8),
        (forIn (m := Id) (List.range' start m) acc
          (fun i cur => ForInStep.yield (cur ||| (a[i]! ^^^ b[i]!))) : UInt8) = 0 ↔
        acc = 0 ∧ ∀ i, start ≤ i → i < start + m → a[i]! = b[i]! := by
      intro m
      induction m with
      | zero =>
        intro start acc
        simp only [List.range'_zero, List.forIn_nil, pure, Pure.pure]
        exact ⟨fun h => ⟨h, fun _ h1 h2 => by omega⟩, fun h => h.1⟩
      | succ m' ih =>
        intro start acc
        have hstep : (forIn (m := Id) (List.range' start (m' + 1)) acc
            (fun i cur => ForInStep.yield (cur ||| (a[i]! ^^^ b[i]!))) : UInt8) =
          forIn (m := Id) (List.range' (start + 1) m') (acc ||| (a[start]! ^^^ b[start]!))
            (fun i cur => ForInStep.yield (cur ||| (a[i]! ^^^ b[i]!))) := by
          rw [List.range'_succ, List.forIn_cons]; rfl
        rw [hstep, ih (start + 1)]
        have hor0 : (acc ||| (a[start]! ^^^ b[start]!)) = 0 ↔ acc = 0 ∧ a[start]! = b[start]! := by
          constructor
          · intro h
            have h1 : acc = 0 := by
              apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
              have hk := congrArg (fun x : UInt8 => Nat.testBit x.toNat k) h
              simp only [UInt8.toNat_or, Nat.testBit_or, UInt8.toNat_zero, Nat.zero_testBit] at hk ⊢
              revert hk; generalize Nat.testBit acc.toNat k = x
              generalize Nat.testBit (a[start]! ^^^ b[start]!).toNat k = y
              cases x <;> cases y <;> decide
            have h2 : a[start]! = b[start]! := by
              apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
              have hk := congrArg (fun x : UInt8 => Nat.testBit x.toNat k) h
              simp only [UInt8.toNat_or, UInt8.toNat_xor, Nat.testBit_or, Nat.testBit_xor,
                UInt8.toNat_zero, Nat.zero_testBit] at hk
              revert hk; generalize Nat.testBit acc.toNat k = z
              generalize Nat.testBit a[start]!.toNat k = x
              generalize Nat.testBit b[start]!.toNat k = y
              cases z <;> cases x <;> cases y <;> decide
            exact ⟨h1, h2⟩
          · intro ⟨h1, h2⟩; subst h1; rw [h2]; simp
        rw [hor0]
        constructor
        · intro ⟨⟨ha, hcur⟩, hrest⟩
          refine ⟨ha, fun i hi1 hi2 => ?_⟩
          by_cases hi : i = start
          · subst hi; exact hcur
          · exact hrest i (by omega) (by omega)
        · intro ⟨ha, hall⟩
          exact ⟨⟨ha, hall start (Nat.le_refl _) (by omega)⟩, fun i hi1 hi2 => hall i (by omega) (by omega)⟩
    change (forIn (m := Id) (List.range' 0 a.size) 0 _ : UInt8) = 0 ↔ a = b
    rw [hloop a.size 0 0]
    constructor
    · intro ⟨_, hall⟩; exact byteArray_ext_getBang a b hsz (fun i hi => hall i (Nat.zero_le i) (by omega))
    · intro heq; subst heq; exact ⟨rfl, fun _ _ _ => rfl⟩
  · have hne : (a.size != b.size) = true := by simp [bne_iff_ne, hsz]
    simp only [hne, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro heq; subst heq; exact hsz rfl

/-- **QUIC Bidirectional Stream Allocation & RFC 9000 §2.1 Stream ID Invariants (`Quic.Connection.openBidi`):**
Refuses unless established and below `peer.maxStreamsBidi`; otherwise returns `some c.nextBidi`,
advances `nextBidi` by `+ 4` (preserving `id &&& 0x03 = 0`), and increments `streams.size`. -/
theorem quic_openBidi_invariants (c : Quic.Connection) :
    (c.state ≠ Quic.connEstablished → c.openBidi = (none, c)) ∧
    ((c.nextBidi >>> 2) ≥ c.peer.maxStreamsBidi → c.openBidi = (none, c)) ∧
    (c.state = Quic.connEstablished → (c.nextBidi >>> 2) < c.peer.maxStreamsBidi →
      let (idOpt, c') := c.openBidi
      idOpt = some c.nextBidi ∧
      c'.nextBidi = c.nextBidi + 4 ∧
      c'.streams.size = c.streams.size + 1 ∧
      ((c.nextBidi &&& 3) = 0 → (c'.nextBidi &&& 3) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne; unfold Quic.Connection.openBidi; simp [bne_iff_ne, hne]
  · intro hmax; unfold Quic.Connection.openBidi
    by_cases hs : c.state != Quic.connEstablished <;> simp [hs, hmax]
  · intro hs hlt
    unfold Quic.Connection.openBidi
    have hnot : ¬((c.nextBidi >>> 2) ≥ c.peer.maxStreamsBidi) := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hlt; omega
    simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnot, Array.size_push, true_and]
    intro h0
    apply UInt64.toNat_inj.mp
    have h3 : (3 : UInt64).toNat = 2 ^ 2 - 1 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hz : (0 : UInt64).toNat = 0 := rfl
    have h0n : c.nextBidi.toNat % 4 = 0 := by
      have := congrArg UInt64.toNat h0
      rw [UInt64.toNat_and, h3, hz, Nat.and_two_pow_sub_one_eq_mod] at this; exact this
    rw [UInt64.toNat_and, UInt64.toNat_add, h3, h4, hz, Nat.and_two_pow_sub_one_eq_mod]
    have hmod : (c.nextBidi.toNat + 4) % 2 ^ 64 % 4 = (c.nextBidi.toNat + 4) % 4 :=
      Nat.mod_mod_of_dvd _ ⟨2 ^ 62, by decide⟩
    rw [show 2 ^ 2 = 4 from rfl, hmod]; omega

/-- **Packet-Number Space Lens Laws & Closed/Draining Silence (`Quic.Connection`):**
`getSpace`/`setSpace` obey get-put and non-interference across all 3 packet spaces, and
`pollTransmit` never transmits when closed or draining. -/
theorem quic_space_lens_and_pollTransmit_closed (c : Quic.Connection) (s : Quic.SpaceState)
    (nowUs : UInt64) :
    (c.setSpace Quic.spaceInitial s).getSpace Quic.spaceInitial = s ∧
    (c.setSpace Quic.spaceHandshake s).getSpace Quic.spaceHandshake = s ∧
    (c.setSpace Quic.spaceApp s).getSpace Quic.spaceApp = s ∧
    (c.setSpace Quic.spaceInitial s).getSpace Quic.spaceHandshake = c.getSpace Quic.spaceHandshake ∧
    (c.setSpace Quic.spaceHandshake s).getSpace Quic.spaceApp = c.getSpace Quic.spaceApp ∧
    ((c.state = Quic.connClosed ∨ c.state = Quic.connDraining) → c.pollTransmit nowUs = (none, c)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro hst; unfold Quic.Connection.pollTransmit
  rcases hst with h | h <;> simp [Id.run, pure, Pure.pure, h, Quic.connClosed, Quic.connDraining]

end Proofs.Net.Quic
