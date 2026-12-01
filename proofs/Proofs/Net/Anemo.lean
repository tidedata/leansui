import Proofs.Prelude
import Net.AnemoWire
import Net.Anemo

/-!
# Formal Verification of Anemo Wire Protocol & Sui P2P Client (`Net.AnemoWire`, `Net.Anemo`)

Kernel-checked Lean 4 proofs directly over the production implementations in `Net.AnemoWire`
and `Net.Anemo`:
- **`Net.AnemoWire`:**
  - 8-byte `"anemo\x00\x01\x00"` version handshake framing (`versionFrame` & `checkVersionFrame`).
  - 4-byte big-endian length-prefixed framing (`pushBe32`/`be32` and `appendFrame`/`nextFrame`
    exact round-trip plus incomplete-buffer and oversize fail-closed rejection).
  - Full wire-protocol round-trips for both `parseResponse ∘ encodeResponse` and
    `parseRequest ∘ encodeRequest` across arbitrary trailing streams `tail`.
  - Short-buffer and bad-version rejection for `parseRequest` and `parseResponse`.
  - StateSync `CheckpointId` BCS tag injectivity & exact framing (`bcsSummaryRequest`),
    complete `Option<T>` BCS tag characterization (`optionPayload`), and `splitAvailability`
    round-trip.
  - Exact characterization of `validStatus` (all 8 valid Anemo status codes), pairwise
    distinctness of all 10 Sui RPC route strings, and `parseMultiaddr` invariants.
- **`Net.Anemo`:**
  - Sui mainnet seed peer integrity (`mainnetSeeds`: all 10 peers on UDP port 8084 with
    non-empty hostnames and exact 64-hex-char 32-byte Ed25519 PeerIds).
  - `emptyClient` & `defaultTimeoutHeaders` safety defaults.
  - `serviceInbound` endpoint, authenticated PeerId, handshake flag, and frame-limit
    identity preservation across all 4 sequential inbound-processing loops.
-/

namespace Proofs.Net.Anemo

-- ============================================================================
-- Local ByteArray, Bitwise & Fast Little-Endian Helpers
-- ============================================================================

private theorem byteArray_getBang_eq {b : ByteArray} {i : Nat} (h : i < b.size) :
    b[i]! = b[i] := by simp [getElem!_pos, h]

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

private theorem byteArray_extract_getBang {b : ByteArray} {s e i : Nat}
    (hi : i < e - s) (he : e ≤ b.size) :
    (b.extract s e)[i]! = b[s + i]! := by
  have hsz : i < (b.extract s e).size := by rw [ByteArray.size_extract]; omega
  have hsi : s + i < b.size := by omega
  rw [byteArray_getBang_eq hsz, byteArray_getBang_eq hsi]
  exact ByteArray.getElem_extract (by omega)

private theorem byteArray_ext_getBang (a b : ByteArray)
    (hsz : a.size = b.size) (hget : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply ByteArray.ext; apply Array.ext
  · exact hsz
  · intro i h1 h2
    have h := hget i h1
    rwa [byteArray_getBang_eq h1, byteArray_getBang_eq h2] at h

private theorem byteArray_copySlice_append_eq (hdr content : ByteArray) :
    content.copySlice 0 hdr hdr.size content.size = hdr ++ content := by
  unfold ByteArray.copySlice
  apply ByteArray.ext; apply Array.ext'
  change (hdr.data.extract 0 hdr.data.size ++ content.data.extract 0 (0 + content.data.size) ++
      hdr.data.extract (hdr.data.size + min content.data.size (content.data.size - 0)) hdr.data.size).toList =
      hdr.data.toList ++ content.data.toList
  rw [Array.extract_eq_self_of_le (Nat.le_refl _), Nat.zero_add,
      Array.extract_eq_self_of_le (Nat.le_refl _),
      Array.extract_eq_empty_of_le (by omega)]
  simp

private theorem byteArray_push_eq_append (a : ByteArray) (x : UInt8) :
    a.push x = a ++ ByteArray.mk #[x] := by
  apply ByteArray.ext; apply Array.ext'; simp [ByteArray.push]

private theorem byteArray_append_assoc (a b c : ByteArray) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext; apply Array.ext'; simp [Array.toList_append]

private theorem byteArray_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ByteArray.ext; apply Array.ext'; simp

private theorem byteArray_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ByteArray.ext; apply Array.ext'; simp

private theorem byteArray_emptyWithCapacity_eq (n : Nat) :
    ByteArray.emptyWithCapacity n = ByteArray.empty := rfl

private theorem byteArray_append_cancel_left {a b c : ByteArray} (h : a ++ b = a ++ c) : b = c := by
  apply byteArray_ext_getBang
  · have hsz := congrArg ByteArray.size h; simp only [ByteArray.size_append] at hsz; omega
  · intro i hi
    have hsz := congrArg ByteArray.size h; simp only [ByteArray.size_append] at hsz
    have hg := congrArg (fun x : ByteArray => x[a.size + i]!) h
    rwa [byteArray_getBang_append_right hi, byteArray_getBang_append_right (by omega)] at hg

private theorem byteArray_extract_middle (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  apply byteArray_ext_getBang
  · rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]; omega
  · intro i hi
    rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append] at hi
    rw [byteArray_extract_getBang (by omega) (by rw [ByteArray.size_append, ByteArray.size_append]; omega),
        byteArray_getBang_append_left (by rw [ByteArray.size_append]; omega),
        byteArray_getBang_append_right (by omega)]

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

private theorem u64_shr_toUInt8_testBit (v : UInt64) (sh : UInt64) (hsh : sh.toNat < 64)
    (k : Nat) (hk : k < 8) :
    Nat.testBit ((v >>> sh).toUInt8.toNat) k = Nat.testBit v.toNat (sh.toNat + k) := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hsh,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hk]

private theorem u64_testBit_ge64 (v : UInt64) (k : Nat) (hk : ¬(k < 64)) :
    Nat.testBit v.toNat k = false := by
  apply Nat.testBit_lt_two_pow
  have hp : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : v.toNat < 2 ^ 64 := v.toBitVec.isLt; omega

private theorem fast_sameAt_refl (b c : ByteArray) (o p n : Nat)
    (ho : o + n ≤ b.size) (hp : p + n ≤ c.size)
    (heq : ∀ i < n, b[o + i]! = c[p + i]!) :
    Fast.sameAt b o c p n = true := by
  unfold Fast.sameAt
  have hbounds : (decide (o + n > b.size) || decide (p + n > c.size)) = false := by
    simp [show ¬(o + n > b.size) by omega, show ¬(p + n > c.size) by omega]
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hbounds, Bool.false_eq_true, ↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one]
  have hloop : ∀ (m start : Nat), start + m ≤ n →
      ((forIn (m := Id) (List.range' start m) ((none : Option Bool), ()) fun i _ =>
        if (b[o + i]! != c[p + i]!) = true then ForInStep.done (some false, ())
        else ForInStep.yield (none, ())) : Option Bool × Unit).1 = none := by
    intro m
    induction m with
    | zero => intro start _; simp only [List.range'_zero, List.forIn_nil, pure, Pure.pure]
    | succ m' ih =>
      intro start hsm
      rw [List.range'_succ, List.forIn_cons]; simp only [bind, Bind.bind]
      have hne : (b[o + start]! != c[p + start]!) = false := by simp [heq start (by omega)]
      rw [hne]; exact ih (start + 1) (by omega)
  rw [hloop n 0 (by omega)]

private theorem fast_push16_size (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16; simp [ByteArray.size_push]

private theorem fast_push32_size (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32; simp [fast_push16_size, Nat.add_assoc]

private theorem fast_push64_size (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64; simp [fast_push32_size, Nat.add_assoc]

private theorem fast_push16_bytes (b : ByteArray) (v : UInt64) :
    Fast.push16 b v = b ++ ByteArray.mk #[v.toUInt8, (v >>> 8).toUInt8] := by
  unfold Fast.push16; rw [byteArray_push_eq_append, byteArray_push_eq_append, byteArray_append_assoc]; rfl

private theorem fast_push64_bytes (b : ByteArray) (v : UInt64) :
    Fast.push64 b v = b ++ ByteArray.mk
      #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
        (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8] := by
  have hsh (a c : UInt64) (ha : a.toNat < 64) (hc : c.toNat < 64) (hac : a.toNat + c.toNat < 64) :
      ((v >>> a) >>> c) = v >>> (a + c) := by
    apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
    simp only [UInt64.toNat_shiftRight, Nat.testBit_shiftRight, UInt64.toNat_add]
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc,
        Nat.mod_eq_of_lt (by omega : a.toNat + c.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt hac, show a.toNat + (c.toNat + k) = a.toNat + c.toNat + k by omega]
  unfold Fast.push64 Fast.push32 Fast.push16
  repeat rw [byteArray_push_eq_append]
  repeat rw [byteArray_append_assoc]
  apply congrArg (b ++ ·)
  apply ByteArray.ext; apply Array.ext'
  simp only [ByteArray.data_append, Array.toList_append, List.cons_append, List.nil_append,
    List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsh 16 8 (by decide) (by decide) (by decide)]; rfl
  · rw [hsh 32 8 (by decide) (by decide) (by decide)]; rfl
  · rw [hsh 32 16 (by decide) (by decide) (by decide)]; rfl
  · rw [hsh 32 16 (by decide) (by decide) (by decide),
        show (32 : UInt64) + 16 = 48 by decide,
        hsh 48 8 (by decide) (by decide) (by decide)]; rfl

private theorem fast_le16_push16 (out tail : ByteArray) (v : UInt64) (hv : v.toNat < 65536) :
    Fast.le16 (Fast.push16 out v ++ tail) out.size = v := by
  rw [fast_push16_bytes, byteArray_append_assoc]
  generalize hb2 : ByteArray.mk #[v.toUInt8, (v >>> 8).toUInt8] = b2
  have hb2sz : b2.size = 2 := by rw [← hb2]; rfl
  have hsz : (out ++ (b2 ++ tail)).size = out.size + (2 + tail.size) := by
    rw [ByteArray.size_append, ByteArray.size_append, hb2sz]
  have hg0 : (out ++ (b2 ++ tail))[out.size]! = v.toUInt8 := by
    have := @byteArray_getBang_mid out b2 tail 0 (by omega)
    rw [Nat.add_zero] at this; rw [this, ← hb2]; rfl
  have hg1 : (out ++ (b2 ++ tail))[out.size + 1]! = (v >>> 8).toUInt8 := by
    have := @byteArray_getBang_mid out b2 tail 1 (by omega)
    rw [this, ← hb2]; rfl
  unfold Fast.le16 Fast.byte
  simp only [hsz, show out.size < out.size + (2 + tail.size) by omega,
    show out.size + 1 < out.size + (2 + tail.size) by omega, ↓reduceIte, hg0, hg1]
  apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 64
  · rw [UInt64.or_comm, u64_shl8_or_byte_testBit _ _ k hk]
    by_cases h8 : k < 8
    · simp only [h8, ↓reduceIte, UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow]; simp
    · simp only [h8, ↓reduceIte, UInt8.toNat_toUInt64]
      by_cases h16 : k < 16
      · rw [u64_shr_toUInt8_testBit v 8 (by decide) (k - 8) (by omega)]
        have hs : (8 : UInt64).toNat + (k - 8) = k := by have : (8 : UInt64).toNat = 8 := rfl; omega
        rw [hs]
      · have h1 : Nat.testBit (v >>> 8).toUInt8.toNat (k - 8) = false := by
          apply Nat.testBit_lt_two_pow
          have hp : 2 ^ 8 ≤ 2 ^ (k - 8) := Nat.pow_le_pow_right (by omega) (by omega)
          have hlt : (v >>> 8).toUInt8.toNat < 2 ^ 8 := (v >>> 8).toUInt8.toBitVec.isLt; omega
        have h2 : Nat.testBit v.toNat k = false := by
          apply Nat.testBit_lt_two_pow
          have hp : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
        rw [h1, h2]
  · rw [u64_testBit_ge64 _ k hk, u64_testBit_ge64 _ k hk]

private theorem fast_le64_push64 (out tail : ByteArray) (v : UInt64) :
    Fast.le64 (Fast.push64 out v ++ tail) out.size = v := by
  rw [fast_push64_bytes, byteArray_append_assoc]
  generalize hb8 : ByteArray.mk
    #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
      (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8] = b8
  have hb8sz : b8.size = 8 := by rw [← hb8]; rfl
  have hsz : (out ++ (b8 ++ tail)).size = out.size + (8 + tail.size) := by
    rw [ByteArray.size_append, ByteArray.size_append, hb8sz]
  have hbyte (i : Nat) (hi : i < 8) :
      Fast.byte (out ++ (b8 ++ tail)) (out.size + i) = (v >>> (8 * i).toUInt64).toUInt8.toUInt64 := by
    unfold Fast.byte
    simp only [hsz, show out.size + i < out.size + (8 + tail.size) by omega, ↓reduceIte]
    rw [byteArray_getBang_mid (by omega), ← hb8]
    match i, hi with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  have hloop : ∀ (m start : Nat) (acc : UInt64),
      start + m ≤ 8 →
      (∀ k < 64, Nat.testBit acc.toNat k = (decide (k < 8 * start) && Nat.testBit v.toNat k)) →
      ∀ k < 64,
      Nat.testBit ((forIn (m := Id) (List.range' start m) acc fun i cur =>
        ForInStep.yield (cur ||| (Fast.byte (out ++ (b8 ++ tail)) (out.size + i) <<< (8 * i).toUInt64))) : UInt64).toNat k =
        (decide (k < 8 * (start + m)) && Nat.testBit v.toNat k) := by
    intro m
    induction m with
    | zero =>
      intro start acc _ hacc k hk
      simp only [List.range'_zero, List.forIn_nil, pure, Pure.pure, Nat.add_zero]
      exact hacc k hk
    | succ m' ih =>
      intro start acc hsm hacc k hk
      rw [List.range'_succ, List.forIn_cons]; simp only [bind, Bind.bind]
      have hstepAcc : ∀ j < 64,
          Nat.testBit (acc ||| (Fast.byte (out ++ (b8 ++ tail)) (out.size + start) <<< (8 * start).toUInt64)).toNat j =
            (decide (j < 8 * (start + 1)) && Nat.testBit v.toNat j) := by
        intro j hj
        rw [UInt64.toNat_or, Nat.testBit_or, hacc j hj, hbyte start (by omega),
            UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
            UInt8.toNat_toUInt64]
        have hsh : (8 * start).toUInt64.toNat % 64 = 8 * start := by simp [Nat.toUInt64]; omega
        rw [hsh]
        by_cases hj1 : j < 8 * start
        · simp [hj1, show j < 8 * (start + 1) by omega, show ¬(8 * start ≤ j) by omega]
        · by_cases hj2 : j < 8 * (start + 1)
          · have hshLt : (8 * start).toUInt64.toNat < 64 := by simp [Nat.toUInt64]; omega
            rw [u64_shr_toUInt8_testBit v (8 * start).toUInt64 hshLt (j - 8 * start) (by omega)]
            have hsum : (8 * start).toUInt64.toNat + (j - 8 * start) = j := by simp [Nat.toUInt64]; omega
            rw [hsum]; simp [hj1, hj2, hj, show 8 * start ≤ j by omega]
          · have hb0 : Nat.testBit (v >>> (8 * start).toUInt64).toUInt8.toNat (j - 8 * start) = false := by
              apply Nat.testBit_lt_two_pow
              have hp : 2 ^ 8 ≤ 2 ^ (j - 8 * start) := Nat.pow_le_pow_right (by omega) (by omega)
              have hlt : (v >>> (8 * start).toUInt64).toUInt8.toNat < 2 ^ 8 :=
                (v >>> (8 * start).toUInt64).toUInt8.toBitVec.isLt; omega
            rw [hb0]; simp [hj1, hj2]
      have hnext := ih (start + 1)
        (acc ||| (Fast.byte (out ++ (b8 ++ tail)) (out.size + start) <<< (8 * start).toUInt64))
        (by omega) hstepAcc k hk
      rwa [show start + 1 + m' = start + (m' + 1) by omega] at hnext
  unfold Fast.le64
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one]
  apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 64
  · have hinit : ∀ j < 64, Nat.testBit (0 : UInt64).toNat j = (decide (j < 8 * 0) && Nat.testBit v.toNat j) := by
      intro j _; simp
    have hres := hloop 8 0 0 (by omega) hinit k hk
    simpa [hk] using hres
  · rw [u64_testBit_ge64 _ k hk, u64_testBit_ge64 _ k hk]

-- ============================================================================
-- Section 1: Net.AnemoWire — Framing, Request/Response Round-Trip & StateSync
-- ============================================================================

/-- **Anemo 8-Byte Version Handshake Frame (`AnemoWire.versionFrame` & `checkVersionFrame`):**
`versionFrame` is the exact 8-byte `"anemo\x00\x01\x00"` header, and `checkVersionFrame`
accepts `versionFrame ++ tail` at offset 0 for ANY trailing stream `tail`. -/
theorem anemoWire_versionFrame_spec (tail : ByteArray) :
    AnemoWire.versionFrame.size = 8 ∧
    AnemoWire.versionFrame.extract 0 5 = "anemo".toUTF8 ∧
    AnemoWire.versionFrame[5]! = 0x00 ∧
    AnemoWire.versionFrame[6]! = 0x01 ∧
    AnemoWire.versionFrame[7]! = 0x00 ∧
    AnemoWire.checkVersionFrame (AnemoWire.versionFrame ++ tail) 0 = true := by
  have hvsz : AnemoWire.versionFrame.size = 8 := by decide
  refine ⟨hvsz, by decide, by decide, by decide, by decide, ?_⟩
  unfold AnemoWire.checkVersionFrame
  have hle : 0 + 8 ≤ (AnemoWire.versionFrame ++ tail).size := by
    rw [ByteArray.size_append, hvsz]; omega
  simp only [hle, decide_true, Bool.true_and]
  apply fast_sameAt_refl _ _ 0 0 8 hle (by omega)
  intro i hi; simp only [Nat.zero_add]; exact byteArray_getBang_append_left (by omega)

/-- `AnemoWire.be32` is the exact inverse of `AnemoWire.pushBe32` for all 32-bit lengths. -/
theorem anemoWire_be32_pushBe32_roundtrip (out tail : ByteArray) (v : Nat) (hv : v < 2 ^ 32) :
    (AnemoWire.pushBe32 out v).size = out.size + 4 ∧
    AnemoWire.be32 (AnemoWire.pushBe32 out v ++ tail) out.size = v := by
  have hbytes : AnemoWire.pushBe32 out v = out ++ ByteArray.mk
      #[((v >>> 24) &&& 0xFF).toUInt8, ((v >>> 16) &&& 0xFF).toUInt8,
        ((v >>> 8) &&& 0xFF).toUInt8, (v &&& 0xFF).toUInt8] := by
    unfold AnemoWire.pushBe32
    repeat rw [byteArray_push_eq_append]
    repeat rw [byteArray_append_assoc]
    rfl
  refine ⟨by rw [hbytes, ByteArray.size_append]; rfl, ?_⟩
  rw [hbytes, byteArray_append_assoc]
  generalize hb4 : ByteArray.mk
    #[((v >>> 24) &&& 0xFF).toUInt8, ((v >>> 16) &&& 0xFF).toUInt8,
      ((v >>> 8) &&& 0xFF).toUInt8, (v &&& 0xFF).toUInt8] = b4
  have hb4sz : b4.size = 4 := by rw [← hb4]; rfl
  have hb0 : b4[0]! = ((v >>> 24) &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
  have hb1 : b4[1]! = ((v >>> 16) &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
  have hb2 : b4[2]! = ((v >>> 8) &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
  have hb3 : b4[3]! = (v &&& 0xFF).toUInt8 := by rw [← hb4]; rfl
  have hget : ∀ i < 4, (out ++ (b4 ++ tail))[out.size + i]! = b4[i]! :=
    fun i hi => byteArray_getBang_mid (by omega)
  have hg0 := hget 0 (by omega); rw [Nat.add_zero] at hg0
  unfold AnemoWire.be32
  rw [hg0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega), hb0, hb1, hb2, hb3]
  apply Nat.eq_of_testBit_eq; intro k
  have hbyte (n : Nat) : (n &&& 0xFF).toUInt8.toNat = n % 2 ^ 8 := by
    have hff : (0xFF : Nat) = 2 ^ 8 - 1 := rfl
    rw [hff, Nat.and_two_pow_sub_one_eq_mod]; simp [Nat.toUInt8]
  simp only [hbyte, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases h8 : k < 8
  · simp [h8, show ¬(8 ≤ k) by omega, show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega]
  · by_cases h16 : k < 16
    · simp [h8, show 8 ≤ k by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega,
        show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega]
    · by_cases h24 : k < 24
      · simp [h8, show ¬(k - 8 < 8) by omega, show 16 ≤ k by omega, show k - 16 < 8 by omega,
          show 16 + (k - 16) = k by omega, show ¬(24 ≤ k) by omega]
      · by_cases h32 : k < 32
        · simp [h8, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
            show 24 ≤ k by omega, show k - 24 < 8 by omega, show 24 + (k - 24) = k by omega]
        · have hv0 : Nat.testBit v k = false := by
            apply Nat.testBit_lt_two_pow
            have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
          simp [h8, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
            show ¬(k - 24 < 8) by omega, hv0]

/-- **Anemo 4-Byte Length-Prefixed Frame Round-Trip (`AnemoWire.nextFrame` ∘ `appendFrame`):**
For ALL prefixes `out`, payloads `payload` (`payload.size ≤ maxFrame`, `< 2^32`), and
arbitrary trailing bytes `tail`, `nextFrame` recovers `payload` and advances `pos` by `4 + payload.size`. -/
theorem anemoWire_nextFrame_appendFrame_roundtrip (out payload tail : ByteArray) (maxFrame : Nat)
    (hle : payload.size ≤ maxFrame) (h32 : payload.size < 2 ^ 32) :
    AnemoWire.nextFrame (AnemoWire.appendFrame out payload ++ tail) out.size maxFrame =
      ⟨1, payload, out.size + 4 + payload.size, ""⟩ := by
  have happ : AnemoWire.appendFrame out payload = AnemoWire.pushBe32 out payload.size ++ payload :=
    byteArray_copySlice_append_eq _ _
  have hbe := anemoWire_be32_pushBe32_roundtrip out (payload ++ tail) payload.size h32
  rw [happ, byteArray_append_assoc]
  have hsz : (AnemoWire.pushBe32 out payload.size ++ (payload ++ tail)).size =
      out.size + 4 + payload.size + tail.size := by
    rw [ByteArray.size_append, ByteArray.size_append, hbe.1]; omega
  unfold AnemoWire.nextFrame
  simp only [hsz, show ¬(out.size + 4 + payload.size + tail.size - out.size < 4) by omega,
    ↓reduceIte, hbe.2, show ¬(payload.size > maxFrame) by omega,
    show ¬(out.size + 4 + payload.size + tail.size - out.size - 4 < payload.size) by omega]
  congr 1; rw [← byteArray_append_assoc]
  have hmid := byteArray_extract_middle (AnemoWire.pushBe32 out payload.size) payload tail
  rwa [hbe.1] at hmid

/-- **`AnemoWire.nextFrame` Incomplete & Oversize Safety:**
Truncated headers/payloads return `state = 0`; frames exceeding `maxFrame` fail closed with
`state = 2` (`"frame too large"`). -/
theorem anemoWire_nextFrame_incomplete_and_oversize (buf : ByteArray) (pos maxFrame : Nat) :
    (buf.size - pos < 4 → AnemoWire.nextFrame buf pos maxFrame = ⟨0, ByteArray.empty, pos, ""⟩) ∧
    (buf.size - pos ≥ 4 → AnemoWire.be32 buf pos > maxFrame →
      AnemoWire.nextFrame buf pos maxFrame = ⟨2, ByteArray.empty, pos, "frame too large"⟩) ∧
    (buf.size - pos ≥ 4 → AnemoWire.be32 buf pos ≤ maxFrame →
      buf.size - pos - 4 < AnemoWire.be32 buf pos →
      AnemoWire.nextFrame buf pos maxFrame = ⟨0, ByteArray.empty, pos, ""⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; unfold AnemoWire.nextFrame; simp [h]
  · intro h1 h2; unfold AnemoWire.nextFrame; simp [show ¬(buf.size - pos < 4) by omega, h2]
  · intro h1 h2 h3; unfold AnemoWire.nextFrame
    simp [show ¬(buf.size - pos < 4) by omega, show ¬(AnemoWire.be32 buf pos > maxFrame) by omega, h3]

private theorem anemoWire_pushBe32_split (a : ByteArray) (n : Nat) :
    AnemoWire.pushBe32 a n = a ++ AnemoWire.pushBe32 ByteArray.empty n := by
  unfold AnemoWire.pushBe32
  repeat rw [byteArray_push_eq_append]
  repeat rw [byteArray_append_assoc]
  rw [byteArray_empty_append]

private theorem anemoWire_versionFrame_copy (cap : Nat) :
    AnemoWire.versionFrame.copySlice 0 (ByteArray.emptyWithCapacity cap) 0 8 = AnemoWire.versionFrame := by
  have hv8 : AnemoWire.versionFrame.size = 8 := by decide
  have h0 : ByteArray.empty.size = 0 := rfl
  have h := byteArray_copySlice_append_eq ByteArray.empty AnemoWire.versionFrame
  rw [h0, hv8, byteArray_empty_append] at h
  rw [byteArray_emptyWithCapacity_eq cap, h]

/-- **Full Anemo Wire Response Encode/Decode Round-Trip (`parseResponse` ∘ `encodeResponse`):**
For ANY valid Anemo status code `status`, ANY response payload `body` (`body.size ≤ maxFrame`,
`< 2^32`, `10 ≤ maxFrame`), and ANY trailing stream `tail`, `parseResponse` decodes
`encodeResponse status #[] body ++ tail` back to the exact status, headers, body, and length. -/
theorem anemoWire_parseResponse_encodeResponse_roundtrip (status : Nat) (body tail : ByteArray)
    (maxFrame : Nat)
    (hstat : AnemoWire.validStatus status = true)
    (hmax10 : 10 ≤ maxFrame)
    (hbodyMax : body.size ≤ maxFrame) (hbody32 : body.size < 2 ^ 32) :
    let wire := AnemoWire.encodeResponse status #[] body
    AnemoWire.parseResponse (wire ++ tail) maxFrame = ⟨1, ⟨status, #[], body⟩, wire.size, ""⟩ := by
  have hstat16 : status < 65536 := by
    unfold AnemoWire.validStatus at hstat; simp only [Bool.or_eq_true, beq_iff_eq] at hstat; omega
  let hdr := AnemoWire.encodeResponseHeader status #[]
  have hhdrEq : hdr = Fast.push64 (Fast.push16 ByteArray.empty status.toUInt64) 0 := by
    unfold hdr AnemoWire.encodeResponseHeader AnemoWire.pushBincodeHeaders
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind, Array.size_empty,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      show (0 + 1 - 1) / 1 = 0 from rfl, List.range'_zero, List.forIn_nil]
    rw [byteArray_emptyWithCapacity_eq 64]; rfl
  have hhdrSz : hdr.size = 10 := by rw [hhdrEq, fast_push64_size, fast_push16_size]; rfl
  let wire := AnemoWire.encodeResponse status #[] body
  have hwireEq : wire = AnemoWire.appendFrame (AnemoWire.appendFrame AnemoWire.versionFrame hdr) body := by
    unfold wire AnemoWire.encodeResponse; dsimp only; rw [anemoWire_versionFrame_copy]
  have hwireSz : wire.size = 26 + body.size := by
    rw [hwireEq]; unfold AnemoWire.appendFrame; dsimp only
    rw [byteArray_copySlice_append_eq, byteArray_copySlice_append_eq, ByteArray.size_append,
        (anemoWire_be32_pushBe32_roundtrip _ ByteArray.empty _ hbody32).1,
        ByteArray.size_append,
        (anemoWire_be32_pushBe32_roundtrip _ ByteArray.empty _ (by rw [hhdrSz]; omega)).1,
        show AnemoWire.versionFrame.size = 8 by decide, hhdrSz]
  have hver : AnemoWire.checkVersionFrame (wire ++ tail) 0 = true := by
    have hsplit : wire ++ tail = AnemoWire.versionFrame ++
        ((AnemoWire.pushBe32 ByteArray.empty hdr.size ++ hdr) ++
         (AnemoWire.pushBe32 ByteArray.empty body.size ++ body) ++ tail) := by
      rw [hwireEq]; unfold AnemoWire.appendFrame; dsimp only
      rw [byteArray_copySlice_append_eq, byteArray_copySlice_append_eq,
          anemoWire_pushBe32_split, anemoWire_pushBe32_split]
      repeat rw [byteArray_append_assoc]
    rw [hsplit]; exact (anemoWire_versionFrame_spec _).2.2.2.2.2
  have hf1 : AnemoWire.nextFrame (wire ++ tail) 8 maxFrame = ⟨1, hdr, 22, ""⟩ := by
    have hpre : AnemoWire.versionFrame.size = 8 := by decide
    have hsplit : wire ++ tail =
        AnemoWire.appendFrame AnemoWire.versionFrame hdr ++
          (AnemoWire.pushBe32 ByteArray.empty body.size ++ body ++ tail) := by
      rw [hwireEq]; unfold AnemoWire.appendFrame; dsimp only
      rw [byteArray_copySlice_append_eq, anemoWire_pushBe32_split]
      repeat rw [byteArray_append_assoc]
    rw [hsplit, ← hpre, anemoWire_nextFrame_appendFrame_roundtrip _ _ _ _ (by omega) (by omega),
        hpre, hhdrSz]
  have hf2 : AnemoWire.nextFrame (wire ++ tail) 22 maxFrame = ⟨1, body, wire.size, ""⟩ := by
    have hpreSz : (AnemoWire.appendFrame AnemoWire.versionFrame hdr).size = 22 := by
      unfold AnemoWire.appendFrame; dsimp only
      rw [byteArray_copySlice_append_eq, ByteArray.size_append,
          (anemoWire_be32_pushBe32_roundtrip _ ByteArray.empty _ (by rw [hhdrSz]; omega)).1,
          show AnemoWire.versionFrame.size = 8 by decide, hhdrSz]
    rw [hwireEq, ← hpreSz, anemoWire_nextFrame_appendFrame_roundtrip _ _ _ _ hbodyMax hbody32,
        hpreSz, ← hwireEq, hwireSz]
  have hcode : (Fast.le16 hdr 0).toNat = status := by
    have h16 : hdr = Fast.push16 ByteArray.empty status.toUInt64 ++ Fast.push64 ByteArray.empty 0 := by
      rw [hhdrEq, fast_push64_bytes, fast_push64_bytes, byteArray_empty_append]
    have h0 : ByteArray.empty.size = 0 := rfl
    rw [h16, ← h0, fast_le16_push16 ByteArray.empty _ status.toUInt64 (by simp [Nat.toUInt64]; omega)]
    simp [Nat.toUInt64]; omega
  have hhdrs : AnemoWire.readBincodeHeaders hdr 2 = ⟨true, #[], 10, ""⟩ := by
    have h2 : (Fast.push16 ByteArray.empty status.toUInt64).size = 2 := by rw [fast_push16_size]; rfl
    have hle64 : Fast.le64 hdr 2 = 0 := by
      rw [← byteArray_append_empty hdr, hhdrEq, ← h2]; exact fast_le64_push64 _ ByteArray.empty 0
    unfold AnemoWire.readBincodeHeaders
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hhdrSz, show ¬(10 - 2 < 8) by omega,
      ↓reduceIte, hle64, show ¬((0 : UInt64) > AnemoWire.maxHeaders.toUInt64) by decide,
      show (0 : UInt64).toNat = 0 from rfl, show ¬(0 > (10 - (2 + 8)) / 16) by omega,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      show (0 + 1 - 1) / 1 = 0 from rfl, List.range'_zero, List.forIn_nil]; rfl
  change AnemoWire.parseResponse (wire ++ tail) maxFrame = ⟨1, ⟨status, #[], body⟩, wire.size, ""⟩
  unfold AnemoWire.parseResponse
  have hge8 : ¬((wire ++ tail).size < 8) := by rw [ByteArray.size_append, hwireSz]; omega
  simp only [hge8, ↓reduceIte, hver, Bool.not_true, Bool.false_eq_true, hf1, hf2, hhdrSz,
    show ¬(10 < 2) by omega, hcode, hstat, hhdrs,
    show ((1 : Nat) == 0) = false from rfl, show ((1 : Nat) == 2) = false from rfl]

/-- **Full Anemo Wire Request Encode/Decode Round-Trip (`parseRequest` ∘ `encodeRequest`):**
For ANY `route` whose bincode slice passes `Bcs.utf8Valid`, ANY `body` (`body.size ≤ maxFrame`,
`< 2^32`), and ANY trailing bytes `tail`, `parseRequest` decodes
`encodeRequest route #[] body ++ tail` back to the exact route, headers, body, and consumed length. -/
theorem anemoWire_parseRequest_encodeRequest_roundtrip (route : String) (body tail : ByteArray)
    (maxFrame : Nat)
    (hutf8 : Bcs.utf8Valid (AnemoWire.encodeRequestHeader route #[]) 8 (8 + route.toUTF8.size) = true)
    (hhdrMax : 16 + route.toUTF8.size ≤ maxFrame)
    (hhdr32 : 16 + route.toUTF8.size < 2 ^ 32)
    (hbodyMax : body.size ≤ maxFrame) (hbody32 : body.size < 2 ^ 32) :
    let wire := AnemoWire.encodeRequest route #[] body
    AnemoWire.parseRequest (wire ++ tail) maxFrame =
      ⟨1, ⟨String.fromUTF8! route.toUTF8, #[], body⟩, wire.size, ""⟩ := by
  let rb := route.toUTF8
  let hdr := AnemoWire.encodeRequestHeader route #[]
  have hrbMax : 16 + rb.size ≤ maxFrame := hhdrMax
  have hrb32 : 16 + rb.size < 2 ^ 32 := hhdr32
  have hutf8' : Bcs.utf8Valid hdr 8 (8 + rb.size) = true := hutf8
  have hstrPart : AnemoWire.pushBincodeString (ByteArray.emptyWithCapacity 64) route =
      Fast.push64 ByteArray.empty rb.size.toUInt64 ++ rb := by
    unfold AnemoWire.pushBincodeString; dsimp only
    rw [byteArray_emptyWithCapacity_eq 64]
    exact byteArray_copySlice_append_eq _ _
  have hhdrEq : hdr = Fast.push64 (Fast.push64 ByteArray.empty rb.size.toUInt64 ++ rb) 0 := by
    unfold hdr AnemoWire.encodeRequestHeader AnemoWire.pushBincodeHeaders
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind, Array.size_empty,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      show (0 + 1 - 1) / 1 = 0 from rfl, List.range'_zero, List.forIn_nil]
    rw [hstrPart]; rfl
  have hhdrSz : hdr.size = 16 + rb.size := by
    rw [hhdrEq, fast_push64_size, ByteArray.size_append, fast_push64_size]
    have h0 : ByteArray.empty.size = 0 := rfl; omega
  let wire := AnemoWire.encodeRequest route #[] body
  have hwireEq : wire = AnemoWire.appendFrame (AnemoWire.appendFrame AnemoWire.versionFrame hdr) body := by
    unfold wire AnemoWire.encodeRequest; dsimp only; rw [anemoWire_versionFrame_copy]
  have hwireSz : wire.size = 16 + hdr.size + body.size := by
    rw [hwireEq]; unfold AnemoWire.appendFrame; dsimp only
    rw [byteArray_copySlice_append_eq, byteArray_copySlice_append_eq, ByteArray.size_append,
        (anemoWire_be32_pushBe32_roundtrip _ ByteArray.empty _ hbody32).1,
        ByteArray.size_append,
        (anemoWire_be32_pushBe32_roundtrip _ ByteArray.empty _ (by rw [hhdrSz]; omega)).1,
        show AnemoWire.versionFrame.size = 8 by decide]
    omega
  have hver : AnemoWire.checkVersionFrame (wire ++ tail) 0 = true := by
    have hsplit : wire ++ tail = AnemoWire.versionFrame ++
        ((AnemoWire.pushBe32 ByteArray.empty hdr.size ++ hdr) ++
         (AnemoWire.pushBe32 ByteArray.empty body.size ++ body) ++ tail) := by
      rw [hwireEq]; unfold AnemoWire.appendFrame; dsimp only
      rw [byteArray_copySlice_append_eq, byteArray_copySlice_append_eq,
          anemoWire_pushBe32_split, anemoWire_pushBe32_split]
      repeat rw [byteArray_append_assoc]
    rw [hsplit]; exact (anemoWire_versionFrame_spec _).2.2.2.2.2
  have hf1 : AnemoWire.nextFrame (wire ++ tail) 8 maxFrame = ⟨1, hdr, 12 + hdr.size, ""⟩ := by
    have hpre : AnemoWire.versionFrame.size = 8 := by decide
    have hsplit : wire ++ tail =
        AnemoWire.appendFrame AnemoWire.versionFrame hdr ++
          (AnemoWire.pushBe32 ByteArray.empty body.size ++ body ++ tail) := by
      rw [hwireEq]; unfold AnemoWire.appendFrame; dsimp only
      rw [byteArray_copySlice_append_eq, anemoWire_pushBe32_split]
      repeat rw [byteArray_append_assoc]
    rw [hsplit, ← hpre, anemoWire_nextFrame_appendFrame_roundtrip _ _ _ _ (by omega) (by omega), hpre]
  have hf2 : AnemoWire.nextFrame (wire ++ tail) (12 + hdr.size) maxFrame = ⟨1, body, wire.size, ""⟩ := by
    have hpreSz : (AnemoWire.appendFrame AnemoWire.versionFrame hdr).size = 12 + hdr.size := by
      unfold AnemoWire.appendFrame; dsimp only
      rw [byteArray_copySlice_append_eq, ByteArray.size_append,
          (anemoWire_be32_pushBe32_roundtrip _ ByteArray.empty _ (by rw [hhdrSz]; omega)).1,
          show AnemoWire.versionFrame.size = 8 by decide]
    rw [hwireEq, ← hpreSz, anemoWire_nextFrame_appendFrame_roundtrip _ _ _ _ hbodyMax hbody32,
        hpreSz, ← hwireEq, hwireSz]
    congr 1; omega
  have hreadStr : AnemoWire.readBincodeString hdr 0 =
      ⟨true, String.fromUTF8! rb, 8 + rb.size⟩ := by
    have hhdrSplit : hdr = Fast.push64 ByteArray.empty rb.size.toUInt64 ++ (rb ++ Fast.push64 ByteArray.empty 0) := by
      rw [hhdrEq, fast_push64_bytes _ 0, fast_push64_bytes ByteArray.empty 0,
          byteArray_empty_append, byteArray_append_assoc]
    have hle64 : Fast.le64 hdr 0 = rb.size.toUInt64 := by
      have h0 : ByteArray.empty.size = 0 := rfl
      rw [hhdrSplit, ← h0]; exact fast_le64_push64 ByteArray.empty _ _
    have htoNat : rb.size.toUInt64.toNat = rb.size := by simp [Nat.toUInt64]; omega
    have hnotGt : ¬(rb.size.toUInt64 > (16 + rb.size - 8).toUInt64) := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, htoNat]
      have : (16 + rb.size - 8).toUInt64.toNat = 16 + rb.size - 8 := by simp [Nat.toUInt64]; omega
      rw [this]; omega
    have hhdrExt : hdr.extract 8 (8 + rb.size) = rb := by
      have hsz8 : (Fast.push64 ByteArray.empty rb.size.toUInt64).size = 8 := by
        rw [fast_push64_size]; rfl
      rw [hhdrSplit, ← byteArray_append_assoc, ← hsz8]
      exact byteArray_extract_middle _ _ _
    unfold AnemoWire.readBincodeString AnemoWire.stringOfSlice
    simp only [hhdrSz, show ¬(16 + rb.size - 0 < 8) by omega, ↓reduceIte, hle64,
      Nat.zero_add, hnotGt, htoNat, hutf8', Bool.not_true, Bool.false_eq_true, hhdrExt]
  have hreadHdrs : AnemoWire.readBincodeHeaders hdr (8 + rb.size) = ⟨true, #[], 16 + rb.size, ""⟩ := by
    have hpreSz : (Fast.push64 ByteArray.empty rb.size.toUInt64 ++ rb).size = 8 + rb.size := by
      rw [ByteArray.size_append, fast_push64_size]; rfl
    have hle64 : Fast.le64 hdr (8 + rb.size) = 0 := by
      rw [← byteArray_append_empty hdr, hhdrEq, ← hpreSz]; exact fast_le64_push64 _ ByteArray.empty 0
    unfold AnemoWire.readBincodeHeaders
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hhdrSz,
      show ¬(16 + rb.size - (8 + rb.size) < 8) by omega, ↓reduceIte, hle64,
      show ¬((0 : UInt64) > AnemoWire.maxHeaders.toUInt64) by decide,
      show (0 : UInt64).toNat = 0 from rfl,
      show ¬(0 > (16 + rb.size - (8 + rb.size + 8)) / 16) by omega,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      show (0 + 1 - 1) / 1 = 0 from rfl, List.range'_zero, List.forIn_nil]
    have hsum : 8 + rb.size + 8 = 16 + rb.size := by omega
    rw [hsum]; rfl
  change AnemoWire.parseRequest (wire ++ tail) maxFrame =
    ⟨1, ⟨String.fromUTF8! rb, #[], body⟩, wire.size, ""⟩
  unfold AnemoWire.parseRequest
  have hge8 : ¬((wire ++ tail).size < 8) := by rw [ByteArray.size_append, hwireSz]; omega
  simp only [hge8, ↓reduceIte, hver, Bool.not_true, Bool.false_eq_true, hf1, hf2, hreadStr, hreadHdrs,
    show ((1 : Nat) == 0) = false from rfl, show ((1 : Nat) == 2) = false from rfl]

/-- `parseRequest` and `parseResponse` return `state = 0` on buffers shorter than 8 bytes and
reject any buffer of size `≥ 8` lacking the Anemo version frame (`"bad version"`). -/
theorem anemoWire_parse_rejects_short_and_bad_version (buf : ByteArray) (maxFrame : Nat) :
    (buf.size < 8 →
      (AnemoWire.parseRequest buf maxFrame).state = 0 ∧
      (AnemoWire.parseResponse buf maxFrame).state = 0) ∧
    (buf.size ≥ 8 → AnemoWire.checkVersionFrame buf 0 = false →
      AnemoWire.parseRequest buf maxFrame = ⟨2, AnemoWire.emptyReq, 0, "bad version"⟩ ∧
      AnemoWire.parseResponse buf maxFrame = ⟨2, AnemoWire.emptyResp, 0, "bad version"⟩) := by
  refine ⟨?_, ?_⟩
  · intro h; unfold AnemoWire.parseRequest AnemoWire.parseResponse; simp [h]
  · intro h1 h2; unfold AnemoWire.parseRequest AnemoWire.parseResponse
    simp [show ¬(buf.size < 8) by omega, h2]

/-- **StateSync `CheckpointId` BCS Tag Injectivity & Exact Framing (`AnemoWire.bcsSummaryRequest`):**
`.latest` → 1 byte (`#[0]`), `.digest d` → 34 bytes (`#[1, 32] ++ d`), `.seq n` → 9 bytes
(`#[2] ++ le64(n)`), and distinct valid `CheckpointId`s ALWAYS produce distinct BCS bytes. -/
theorem anemoWire_bcsSummaryRequest_spec_and_injective :
    (AnemoWire.bcsSummaryRequest .latest = ByteArray.mk #[0]) ∧
    (∀ d : ByteArray, d.size = 32 →
      AnemoWire.bcsSummaryRequest (.digest d) = ByteArray.mk #[1, 32] ++ d) ∧
    (∀ n : UInt64,
      AnemoWire.bcsSummaryRequest (.seq n) = Fast.push64 (ByteArray.mk #[2]) n) ∧
    (∀ id1 id2 : AnemoWire.CheckpointId,
      (match id1 with | .digest d => d.size = 32 | _ => True) →
      (match id2 with | .digest d => d.size = 32 | _ => True) →
      AnemoWire.bcsSummaryRequest id1 = AnemoWire.bcsSummaryRequest id2 → id1 = id2) := by
  have hlat : AnemoWire.bcsSummaryRequest .latest = ByteArray.mk #[0] := rfl
  have hdig : ∀ d : ByteArray, d.size = 32 →
      AnemoWire.bcsSummaryRequest (.digest d) = ByteArray.mk #[1, 32] ++ d := by
    intro d hd; unfold AnemoWire.bcsSummaryRequest; dsimp only
    have hp : ((ByteArray.emptyWithCapacity 34).push 1).push 32 = ByteArray.mk #[1, 32] := by
      rw [byteArray_emptyWithCapacity_eq 34]; rfl
    have h2 : (ByteArray.mk #[1, 32]).size = 2 := rfl
    rw [hp, ← hd, ← h2]; exact byteArray_copySlice_append_eq (ByteArray.mk #[1, 32]) d
  have hseq : ∀ n : UInt64,
      AnemoWire.bcsSummaryRequest (.seq n) = Fast.push64 (ByteArray.mk #[2]) n := by
    intro n; unfold AnemoWire.bcsSummaryRequest; dsimp only
    rw [byteArray_emptyWithCapacity_eq 9]; rfl
  have hsz1 : (ByteArray.mk #[0]).size = 1 := rfl
  have hsz2 : (ByteArray.mk #[1, 32]).size = 2 := rfl
  have hsz3 : (ByteArray.mk #[2]).size = 1 := rfl
  refine ⟨hlat, hdig, hseq, ?_⟩
  intro id1 id2 h1 h2 heq
  cases id1 with
  | latest =>
    cases id2 with
    | latest => rfl
    | digest d2 =>
      rw [hlat, hdig d2 h2] at heq
      have hsz := congrArg ByteArray.size heq
      rw [ByteArray.size_append, hsz1, hsz2, h2] at hsz; omega
    | seq n2 =>
      rw [hlat, hseq n2] at heq
      have hsz := congrArg ByteArray.size heq
      rw [fast_push64_size, hsz1, hsz3] at hsz; omega
  | digest d1 =>
    cases id2 with
    | latest =>
      rw [hdig d1 h1, hlat] at heq
      have hsz := congrArg ByteArray.size heq
      rw [ByteArray.size_append, hsz1, hsz2, h1] at hsz; omega
    | digest d2 =>
      rw [hdig d1 h1, hdig d2 h2] at heq
      exact congrArg AnemoWire.CheckpointId.digest (byteArray_append_cancel_left heq)
    | seq n2 =>
      rw [hdig d1 h1, hseq n2] at heq
      have hsz := congrArg ByteArray.size heq
      rw [ByteArray.size_append, fast_push64_size, hsz2, hsz3, h1] at hsz; omega
  | seq n1 =>
    cases id2 with
    | latest =>
      rw [hseq n1, hlat] at heq
      have hsz := congrArg ByteArray.size heq
      rw [fast_push64_size, hsz1, hsz3] at hsz; omega
    | digest d2 =>
      rw [hseq n1, hdig d2 h2] at heq
      have hsz := congrArg ByteArray.size heq
      rw [fast_push64_size, ByteArray.size_append, hsz2, hsz3, h2] at hsz; omega
    | seq n2 =>
      rw [hseq n1, hseq n2] at heq
      have hr1 := fast_le64_push64 (ByteArray.mk #[2]) ByteArray.empty n1
      have hr2 := fast_le64_push64 (ByteArray.mk #[2]) ByteArray.empty n2
      rw [heq] at hr1
      exact congrArg AnemoWire.CheckpointId.seq (hr1.symm.trans hr2)

/-- **Complete Characterization of BCS `Option<T>` Decoding (`AnemoWire.optionPayload`):**
`#[0]` → `None` (`state = 1`), `#[1] ++ payload` → `Some payload` (`state = 2`), while empty
buffers, trailing bytes after `0`, and any tag `≥ 2` fail closed with `state = 0`. -/
theorem anemoWire_optionPayload_spec (p : ByteArray) (tag : UInt8) :
    AnemoWire.optionPayload ByteArray.empty = ⟨0, ByteArray.empty⟩ ∧
    AnemoWire.optionPayload (ByteArray.mk #[0]) = ⟨1, ByteArray.empty⟩ ∧
    (p.size > 0 → AnemoWire.optionPayload (ByteArray.mk #[0] ++ p) = ⟨0, ByteArray.empty⟩) ∧
    AnemoWire.optionPayload (ByteArray.mk #[1] ++ p) = ⟨2, p⟩ ∧
    (tag ≠ 0 → tag ≠ 1 → AnemoWire.optionPayload (ByteArray.mk #[tag] ++ p) = ⟨0, ByteArray.empty⟩) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro hp; unfold AnemoWire.optionPayload
    have hsz : (ByteArray.mk #[0] ++ p).size = 1 + p.size := by rw [ByteArray.size_append]; rfl
    have hg0 : (ByteArray.mk #[0] ++ p)[0]! = 0 := by rw [byteArray_getBang_append_left (by decide)]; rfl
    have hne : p ≠ ByteArray.empty := by intro h; rw [h] at hp; exact Nat.not_lt_zero 0 hp
    simp [hsz, hg0, hne]
  · unfold AnemoWire.optionPayload
    have hsz : (ByteArray.mk #[1] ++ p).size = 1 + p.size := by rw [ByteArray.size_append]; rfl
    have hg0 : (ByteArray.mk #[1] ++ p)[0]! = 1 := by rw [byteArray_getBang_append_left (by decide)]; rfl
    simp only [hsz, show (1 + p.size == 0) = false by simp, Bool.false_eq_true, ↓reduceIte,
      hg0, show ((1 : UInt8) == 0) = false from rfl, beq_self_eq_true]
    congr 1
    have h1 : (ByteArray.mk #[1]).size = 1 := rfl
    have hmid := byteArray_extract_middle (ByteArray.mk #[1]) p ByteArray.empty
    rw [byteArray_append_empty, h1] at hmid; exact hmid
  · intro h0 h1; unfold AnemoWire.optionPayload
    have hsz1 : (ByteArray.mk #[tag]).size = 1 := rfl
    have hsz : (ByteArray.mk #[tag] ++ p).size = 1 + p.size := by rw [ByteArray.size_append, hsz1]
    have hg0 : (ByteArray.mk #[tag] ++ p)[0]! = tag := by
      rw [byteArray_getBang_append_left (by rw [hsz1]; omega)]; rfl
    simp [hsz, hg0, h0, h1]

/-- **`AnemoWire.splitAvailability` Exact Round-Trip & Short-Input Rejection:**
Splits `summary ++ le64(lowest)` back into `some ⟨summary, lowest⟩`, and returns `none` for `< 8` bytes. -/
theorem anemoWire_splitAvailability_roundtrip (summary : ByteArray) (lowest : UInt64) :
    AnemoWire.splitAvailability (Fast.push64 summary lowest) = some ⟨summary, lowest⟩ ∧
    (∀ b : ByteArray, b.size < 8 → AnemoWire.splitAvailability b = none) := by
  constructor
  · unfold AnemoWire.splitAvailability
    have hsz : (Fast.push64 summary lowest).size = summary.size + 8 := fast_push64_size summary lowest
    have hsub : summary.size + 8 - 8 = summary.size := by omega
    have hle : Fast.le64 (Fast.push64 summary lowest) summary.size = lowest := by
      rw [← byteArray_append_empty (Fast.push64 summary lowest)]
      exact fast_le64_push64 summary ByteArray.empty lowest
    have hext : (Fast.push64 summary lowest).extract 0 summary.size = summary := by
      rw [fast_push64_bytes]
      have hmid := byteArray_extract_middle ByteArray.empty summary
        (ByteArray.mk #[lowest.toUInt8, (lowest >>> 8).toUInt8, (lowest >>> 16).toUInt8,
          (lowest >>> 24).toUInt8, (lowest >>> 32).toUInt8, (lowest >>> 40).toUInt8,
          (lowest >>> 48).toUInt8, (lowest >>> 56).toUInt8])
      have h0 : ByteArray.empty.size = 0 := rfl
      rw [h0, Nat.zero_add, byteArray_empty_append] at hmid; exact hmid
    simp only [hsz, show ¬(summary.size + 8 < 8) by omega, ↓reduceIte, hsub, hle, hext]
  · intro b hb; unfold AnemoWire.splitAvailability; simp [hb]

/-- Exact characterization of `AnemoWire.validStatus` and pairwise distinctness of all 10 Sui
Anemo RPC route strings. -/
theorem anemoWire_validStatus_and_routes_distinct (code : Nat) :
    (AnemoWire.validStatus code = true ↔
      code = 200 ∨ code = 400 ∨ code = 404 ∨ code = 408 ∨
      code = 429 ∨ code = 500 ∨ code = 505 ∨ code = 520) ∧
    (let routes := [AnemoWire.routePushCheckpointSummary, AnemoWire.routeGetCheckpointSummary,
      AnemoWire.routeGetCheckpointContents, AnemoWire.routeGetCheckpointContentsV2,
      AnemoWire.routeGetCheckpointContentsDigests, AnemoWire.routeGetCheckpointTransactions,
      AnemoWire.routeGetCheckpointAvailability, AnemoWire.routeGetKnownPeersV2,
      AnemoWire.routeGetKnownPeersV3, AnemoWire.routeSendSignatures]
     routes.Nodup ∧ routes.length = 10) := by
  constructor
  · unfold AnemoWire.validStatus; simp only [Bool.or_eq_true, beq_iff_eq]; omega
  · decide

/-- **`AnemoWire.parseMultiaddr` Invariants:**
Rejects empty or non-slash-prefixed strings; parses valid `/ip4/.../udp/...` and
`/dns/.../udp/...`; rejects ports `> 65535` and non-canonical leading-zero IPv4 octets. -/
theorem anemoWire_parseMultiaddr_invariants (s : String) :
    ((s.toUTF8.size = 0 ∨ s.toUTF8[0]! ≠ 47) → AnemoWire.parseMultiaddr s = none) ∧
    (AnemoWire.parseMultiaddr "/ip4/1.2.3.4/udp/8084" = some (.ip4 0x01020304 8084)) ∧
    (AnemoWire.parseMultiaddr "/dns/mel-00.mainnet.sui.io/udp/8084" =
      some (.dns "mel-00.mainnet.sui.io" 8084)) ∧
    (AnemoWire.parseMultiaddr "/ip4/1.2.3.4/udp/65536" = none) ∧
    (AnemoWire.parseMultiaddr "/ip4/01.2.3.4/udp/8084" = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold AnemoWire.parseMultiaddr
    have hc : (s.toUTF8.size == 0 || s.toUTF8[0]! != 47) = true := by
      rcases h with h0 | hne
      · rw [h0]; rfl
      · have h2 : (s.toUTF8[0]! != 47) = true := bne_iff_ne.mpr hne
        rw [h2, Bool.or_true]
    simp only [Id.run, pure, Pure.pure, hc, ↓reduceIte]
  · simp only [AnemoWire.parseMultiaddr, AnemoWire.eqAsciiAt, AnemoWire.parsePortAt,
      AnemoWire.parseIpv4Strict, Fast.sameAt, Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  · simp only [AnemoWire.parseMultiaddr, AnemoWire.eqAsciiAt, AnemoWire.parsePortAt,
      AnemoWire.stringOfSlice, Fast.sameAt, Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  · simp only [AnemoWire.parseMultiaddr, AnemoWire.eqAsciiAt, AnemoWire.parsePortAt,
      Fast.sameAt, Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  · simp only [AnemoWire.parseMultiaddr, AnemoWire.eqAsciiAt, AnemoWire.parsePortAt,
      AnemoWire.parseIpv4Strict, Fast.sameAt, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

-- ============================================================================
-- Section 2: Net.Anemo — Mainnet Seed Peers, Client Defaults & Inbound Safety
-- ============================================================================

/-- **Sui Mainnet Seed Peer Integrity (`Anemo.mainnetSeeds`):**
All 10 hardcoded Sui mainnet state-sync seed peers target Anemo UDP port 8084, have non-empty
hostnames, and carry exact 64-character hex Ed25519 PeerIds (32-byte public keys). -/
theorem anemo_mainnetSeeds_valid :
    Anemo.mainnetSeeds.size = 10 ∧
    (∀ i (hi : i < Anemo.mainnetSeeds.size),
      Anemo.mainnetSeeds[i].port = 8084 ∧
      Anemo.mainnetSeeds[i].host.length > 0 ∧
      Anemo.mainnetSeeds[i].peerIdHex.length = 64) := by
  refine ⟨rfl, ?_⟩
  intro i hi
  have hi10 : i < 10 := hi
  match i, hi10 with
  | 0, _ => exact (by decide : (Anemo.mainnetSeeds[0]'(by decide)).port = 8084 ∧ (Anemo.mainnetSeeds[0]'(by decide)).host.length > 0 ∧ (Anemo.mainnetSeeds[0]'(by decide)).peerIdHex.length = 64)
  | 1, _ => exact (by decide : (Anemo.mainnetSeeds[1]'(by decide)).port = 8084 ∧ (Anemo.mainnetSeeds[1]'(by decide)).host.length > 0 ∧ (Anemo.mainnetSeeds[1]'(by decide)).peerIdHex.length = 64)
  | 2, _ => exact (by decide : (Anemo.mainnetSeeds[2]'(by decide)).port = 8084 ∧ (Anemo.mainnetSeeds[2]'(by decide)).host.length > 0 ∧ (Anemo.mainnetSeeds[2]'(by decide)).peerIdHex.length = 64)
  | 3, _ => exact (by decide : (Anemo.mainnetSeeds[3]'(by decide)).port = 8084 ∧ (Anemo.mainnetSeeds[3]'(by decide)).host.length > 0 ∧ (Anemo.mainnetSeeds[3]'(by decide)).peerIdHex.length = 64)
  | 4, _ => exact (by decide : (Anemo.mainnetSeeds[4]'(by decide)).port = 8084 ∧ (Anemo.mainnetSeeds[4]'(by decide)).host.length > 0 ∧ (Anemo.mainnetSeeds[4]'(by decide)).peerIdHex.length = 64)
  | 5, _ => exact (by decide : (Anemo.mainnetSeeds[5]'(by decide)).port = 8084 ∧ (Anemo.mainnetSeeds[5]'(by decide)).host.length > 0 ∧ (Anemo.mainnetSeeds[5]'(by decide)).peerIdHex.length = 64)
  | 6, _ => exact (by decide : (Anemo.mainnetSeeds[6]'(by decide)).port = 8084 ∧ (Anemo.mainnetSeeds[6]'(by decide)).host.length > 0 ∧ (Anemo.mainnetSeeds[6]'(by decide)).peerIdHex.length = 64)
  | 7, _ => exact (by decide : (Anemo.mainnetSeeds[7]'(by decide)).port = 8084 ∧ (Anemo.mainnetSeeds[7]'(by decide)).host.length > 0 ∧ (Anemo.mainnetSeeds[7]'(by decide)).peerIdHex.length = 64)
  | 8, _ => exact (by decide : (Anemo.mainnetSeeds[8]'(by decide)).port = 8084 ∧ (Anemo.mainnetSeeds[8]'(by decide)).host.length > 0 ∧ (Anemo.mainnetSeeds[8]'(by decide)).peerIdHex.length = 64)
  | 9, _ => exact (by decide : (Anemo.mainnetSeeds[9]'(by decide)).port = 8084 ∧ (Anemo.mainnetSeeds[9]'(by decide)).host.length > 0 ∧ (Anemo.mainnetSeeds[9]'(by decide)).peerIdHex.length = 64)

/-- **`Anemo.emptyClient` & `defaultTimeoutHeaders` Safety Defaults:**
`emptyClient` starts closed (`conn.isClosed = true`), with uncompleted handshake, empty stream
queues, and response cap `suiMaxResponseFrame`; `defaultTimeoutHeaders` has `"timeout"`. -/
theorem anemo_emptyClient_and_timeout_defaults :
    Anemo.emptyClient.conn.isClosed = true ∧
    Anemo.emptyClient.conn.isEstablished = false ∧
    Anemo.emptyClient.helloDone = false ∧
    Anemo.emptyClient.hasHelloStream = false ∧
    Anemo.emptyClient.inboundBidi = #[] ∧
    Anemo.emptyClient.closingInbound = #[] ∧
    Anemo.emptyClient.maxResponseFrame = AnemoWire.suiMaxResponseFrame ∧
    Anemo.defaultTimeoutHeaders.size = 1 ∧
    Anemo.defaultTimeoutHeaders[0]!.name = AnemoWire.timeoutHeader := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`Anemo.serviceInbound` Endpoint & Handshake Identity Preservation:**
Servicing inbound QUIC streams on any Anemo client NEVER alters its remote endpoint
(`ip`, `port`), transport handle, authenticated `peerId`, Anemo hello handshake flags
(`helloDone`, `hasHelloStream`, `helloStream`), or `maxResponseFrame`. -/
theorem anemo_serviceInbound_preserves_identity (c : Anemo.Client) :
    let c' := Anemo.serviceInbound c
    c'.transport = c.transport ∧
    c'.ip = c.ip ∧
    c'.port = c.port ∧
    c'.peerId = c.peerId ∧
    c'.helloDone = c.helloDone ∧
    c'.hasHelloStream = c.hasHelloStream ∧
    c'.helloStream = c.helloStream ∧
    c'.maxResponseFrame = c.maxResponseFrame := by
  let P (x : Anemo.Client) : Prop :=
    x.transport = c.transport ∧ x.ip = c.ip ∧ x.port = c.port ∧ x.peerId = c.peerId ∧
    x.helloDone = c.helloDone ∧ x.hasHelloStream = c.hasHelloStream ∧
    x.helloStream = c.helloStream ∧ x.maxResponseFrame = c.maxResponseFrame
  have hP0 : P c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hforIn {α β : Type} (l : List α) (init : β) (Q : β → Prop)
      (f : α → β → Id (ForInStep β)) (hinit : Q init)
      (hstep : ∀ a b, Q b → match f a b with | ForInStep.done b' => Q b' | ForInStep.yield b' => Q b') :
      Q (forIn (m := Id) l init f) := by
    induction l generalizing init with
    | nil => simpa [List.forIn_nil, pure, Pure.pure] using hinit
    | cons x xs ih =>
      rw [List.forIn_cons]; simp only [bind, Bind.bind]
      have hx := hstep x init hinit
      cases hf : f x init with
      | done b' => rw [hf] at hx; exact hx
      | yield b' => rw [hf] at hx; exact ih b' hx
  have htail : ∀ (c1 : Anemo.Client), P c1 →
      P (Id.run do
        let mut c := c1
        for _ in [0:16] do
          let (idOpt, conn') := c.conn.acceptBidi
          c := { c with conn := conn' }
          match idOpt with
          | none => break
          | some id => c := { c with inboundBidi := c.inboundBidi.push id }
        let mut keep : Array UInt64 := #[]
        let mut closing := c.closingInbound
        for i in [0:c.inboundBidi.size] do
          let id := c.inboundBidi[i]!
          match c.conn.streamReset id with
          | some _ => c := { c with conn := c.conn.streamFree id }
          | none =>
            let data := c.conn.streamContiguous id
            let pr := AnemoWire.parseRequest data AnemoWire.suiMaxRequestFrame
            if pr.state == 0 then
              keep := keep.push id
            else if pr.state == 2 then
              c := { c with conn := c.conn.streamFree id }
            else
              let st := if pr.req.route == AnemoWire.routePushCheckpointSummary then AnemoWire.statusSuccess else AnemoWire.statusNotFound
              let resp := AnemoWire.encodeResponse st #[] ByteArray.empty
              let conn1 := c.conn.streamConsume id data.size
              c := { c with conn := conn1.streamWrite id resp true }
              closing := closing.push id
        let mut keepClosing : Array UInt64 := #[]
        for i in [0:closing.size] do
          let id := closing[i]!
          if c.conn.streamSendDrained id then
            c := { c with conn := c.conn.streamFree id }
          else
            keepClosing := keepClosing.push id
        return { c with inboundBidi := keep, closingInbound := keepClosing }) := by
    intro c1 hc1
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size]
    refine hforIn _ _ (fun s : Anemo.Client × Array UInt64 => P s.1) _ ?_ ?_
    · refine hforIn _ _ (fun s : Anemo.Client × Array UInt64 × Array UInt64 => P s.1) _ ?_ ?_
      · refine hforIn _ c1 P _ hc1 ?_
        intro _ b hb; cases b.conn.acceptBidi.1 <;> exact hb
      · intro i s hs
        let id := s.1.inboundBidi[i]!
        cases s.1.conn.streamReset id
        · by_cases h0 : ((AnemoWire.parseRequest (s.1.conn.streamContiguous id) AnemoWire.suiMaxRequestFrame).state == 0) = true
          · simp only [id, h0, ↓reduceIte]; exact hs
          · simp only [id, h0]
            by_cases h2 : ((AnemoWire.parseRequest (s.1.conn.streamContiguous id) AnemoWire.suiMaxRequestFrame).state == 2) = true
            · simp only [id, h2, ↓reduceIte]; exact hs
            · simp only [id, h2]; exact hs
        · exact hs
    · intro i s hs
      cases s.1.conn.streamSendDrained _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hs
  change P (Anemo.serviceInbound c)
  unfold Anemo.serviceInbound
  cases hhd : c.helloDone
  · simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hhd, Bool.false_eq_true, ↓reduceIte]
    exact htail c hP0
  · simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hhd, ↓reduceIte]
    apply htail
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    refine hforIn _ c P _ hP0 ?_
    intro _ b hb; cases b.conn.acceptUni.1 <;> exact hb

end Proofs.Net.Anemo
