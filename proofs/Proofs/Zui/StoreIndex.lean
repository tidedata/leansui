import Proofs.Prelude
import Sui.StoreChunk
import Sui.LsmIndex
import Sui.HistoryIndex
import Sui.SnapshotWrite
import Sui.StoreDst

/-!
# Formal Verification of Zui Storage, Indexing, Snapshot Writer & Crash-Testing Engine

Kernel-checked Lean 4.36.0 proofs covering ALL 5 new production modules:
1. `Sui.StoreChunk` — Chunk magic/version/codec/range/length/CRC-32C framing round-trip and
   strict corruption rejection; `--age-out` pin-safe retention watermark, segment conservation,
   and proof that unsealed, pinned, or `seq >= watermark` segments are NEVER pruned.
2. `Sui.LsmIndex` — Strict byte-lexicographic total ordering (`bytesCmp`/`bytesLt`), compact
   Bloom filter zero false-negatives (`(bf.insert k).mayContain k = true`) and monotonicity,
   sorted key preservation under `mergeSorted` compaction, tombstone dominance,
   bottom-level tombstone elimination, newest-version lookup dominance, and monotonic watermark.
3. `Sui.HistoryIndex` — Posting list strict monotonicity and deduplication under
   `insertSortedUnique`, `unionPostings`, and `intersectPostings`, intersection soundness,
   and strict pagination limit & cursor bounds for `paginatePostings`, `queryTxs`, `queryEvents`.
4. `Sui.SnapshotWrite` — Mysten `.obj`/`.ref` partition magic & 72-byte reference framing,
   SHA3-256 metadata binding, `expectRoot` ECMH refusal soundness, canonical `MANIFEST` magic
   and trailing SHA3-256 binding, and direct round-trip theorems against `Sui.Snapshot.checkPartition`
   and `Sui.Snapshot.parseManifestResult`.
5. `Sui.StoreDst` — WAL CRC-32C framing round-trip and strict corruption rejection, crash-recovery
   prefix-atomicity and zero-corrupt-record soundness (`recoverWalPrefix`), `SimDisk` durability
   under `fsync` / `lostWrite` / `crashAfterFsync`, and durable-prefix preservation under
   `writeAtOverlay`.

Purity guarantee: ZERO `sorry`, ZERO custom `axiom`, ZERO `admit`, ZERO `native_decide`,
ZERO `bv_decide`, ZERO `unsafe`, ZERO `implemented_by`, 0 warnings.
-/

namespace Proofs.Zui.StoreIndex

-- ============================================================================
-- Shared Kernel Proof Toolkit
-- ============================================================================

private theorem size_emptyWithCapacity (n : Nat) : (ByteArray.emptyWithCapacity n).size = 0 := rfl

private theorem push16_size (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16
  rw [ByteArray.size_push, ByteArray.size_push]

private theorem push32_size (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32
  rw [push16_size, push16_size]

private theorem push64_size (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64
  rw [push32_size, push32_size]

private theorem pushBe32_size (b : ByteArray) (v : UInt32) :
    (Sui.Snapshot.pushBe32 b v).size = b.size + 4 := by
  unfold Sui.Snapshot.pushBe32
  simp only [ByteArray.size_push]

private theorem pushBe64_size (b : ByteArray) (v : UInt64) :
    (Sui.Snapshot.pushBe64 b v).size = b.size + 8 := by
  unfold Sui.Snapshot.pushBe64
  simp only [ByteArray.size_push]

private theorem byteArray_getElem_push_lt (a : ByteArray) (x : UInt8) (i : Nat) (h : i < a.size) :
    (a.push x)[i]'(by rw [ByteArray.size_push]; omega) = a[i]'h := by
  change (a.data.push x)[i]'(by rw [Array.size_push]; exact Nat.lt_trans h (Nat.lt_succ_self _)) = a.data[i]'h
  exact Array.getElem_push_lt h

private theorem byteArray_getElem_push_eq (a : ByteArray) (x : UInt8) :
    (a.push x)[a.size]'(by rw [ByteArray.size_push]; omega) = x := by
  change (a.data.push x)[a.data.size]'(by rw [Array.size_push]; omega) = x
  exact Array.getElem_push_eq

private theorem get_push16_lt (a : ByteArray) (v : UInt64) (k : Nat) (hk : k < a.size) :
    (Fast.push16 a v)[k]'(by rw [push16_size]; omega) = a[k]'hk := by
  unfold Fast.push16
  rw [byteArray_getElem_push_lt _ _ k (by rw [ByteArray.size_push]; omega),
      byteArray_getElem_push_lt _ _ k hk]

private theorem get_push32_lt (a : ByteArray) (v : UInt64) (k : Nat) (hk : k < a.size) :
    (Fast.push32 a v)[k]'(by rw [push32_size]; omega) = a[k]'hk := by
  unfold Fast.push32
  rw [get_push16_lt _ _ k (by rw [push16_size]; omega), get_push16_lt _ _ k hk]

private theorem get_push64_lt (a : ByteArray) (v : UInt64) (k : Nat) (hk : k < a.size) :
    (Fast.push64 a v)[k]'(by rw [push64_size]; omega) = a[k]'hk := by
  unfold Fast.push64
  rw [get_push32_lt _ _ k (by rw [push32_size]; omega), get_push32_lt _ _ k hk]

private theorem byteArray_append_data (a b : ByteArray) :
    (a ++ b).data = a.data ++ b.data := by
  change (ByteArray.append a b).data = a.data ++ b.data
  simp [ByteArray.append]

private theorem byteArray_getElem_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b)[i]'(by rw [ByteArray.size_append]; omega) = a[i]'h := by
  have ha : i < a.data.size := h
  change (a ++ b).data[i]'(by rw [byteArray_append_data, Array.size_append]; omega) = a.data[i]'ha
  simp only [byteArray_append_data, Array.getElem_append_left ha]

private theorem byteArray_getElem_append_right (a b : ByteArray) (i : Nat) (h : i < b.size) :
    (a ++ b)[a.size + i]'(by rw [ByteArray.size_append]; omega) = b[i]'h := by
  have hb : i < b.data.size := h
  change (a ++ b).data[a.data.size + i]'(by rw [byteArray_append_data, Array.size_append]; omega) = b.data[i]'hb
  have hge : a.data.size ≤ a.data.size + i := Nat.le_add_right _ _
  simp only [byteArray_append_data, Array.getElem_append_right hge, Nat.add_sub_cancel_left]

private theorem byteArray_getElem_extract (b : ByteArray) (s e i : Nat)
    (h : i < (b.extract s e).size) :
    (b.extract s e)[i]'h = b[s + i]'(by
      rw [ByteArray.size_extract] at h; omega) :=
  ByteArray.getElem_extract h

private theorem byteArray_size_setBang (b : ByteArray) (i : Nat) (v : UInt8) :
    (b.set! i v).size = b.size := by
  change (b.data.setIfInBounds i v).size = b.data.size
  exact Array.size_setIfInBounds

private theorem byteArray_getElem_setBang_eq (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set! i v)[i]'(by rw [byteArray_size_setBang]; exact h) = v := by
  have hi : i < (b.data.setIfInBounds i v).size := by rw [Array.size_setIfInBounds]; exact h
  change (b.data.setIfInBounds i v)[i]'hi = v
  exact Array.getElem_setIfInBounds_self hi

private theorem byteArray_getElem_setBang_ne (b : ByteArray) (i j : Nat) (v : UInt8)
    (hj : j < b.size) (hne : i ≠ j) :
    (b.set! i v)[j]'(by rw [byteArray_size_setBang]; exact hj) = b[j]'hj := by
  have hj1 : j < b.data.size := hj
  have hj2 : j < (b.data.setIfInBounds i v).size := by rw [Array.size_setIfInBounds]; exact hj
  change (b.data.setIfInBounds i v)[j]'hj2 = b.data[j]'hj1
  exact Array.getElem_setIfInBounds_ne (xs := b.data) (i := i) (a := v) (j := j) hj1 hne

private theorem byteArray_ext_getElem {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i (hi : i < a.size), a[i]'hi = b[i]'(hsz ▸ hi)) : a = b := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    exact hget i hi1

private theorem byteArray_extract_full (b : ByteArray) : b.extract 0 b.size = b := by
  apply byteArray_ext_getElem (by rw [ByteArray.size_extract]; omega)
  intro i hi
  rw [byteArray_getElem_extract]
  simp

private theorem byteArray_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply byteArray_ext_getElem (by rw [ByteArray.size_extract, ByteArray.size_append]; omega)
  intro i hi
  have hlt : i < a.size := by rw [ByteArray.size_extract, ByteArray.size_append] at hi; omega
  rw [byteArray_getElem_extract]
  simpa using byteArray_getElem_append_left a b i hlt

private theorem byteArray_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  apply byteArray_ext_getElem (by rw [ByteArray.size_extract, ByteArray.size_append]; omega)
  intro i hi
  have hlt : i < b.size := by rw [ByteArray.size_extract, ByteArray.size_append] at hi; omega
  rw [byteArray_getElem_extract]
  exact byteArray_getElem_append_right a b i hlt

private theorem byteArray_push_eq_append (b : ByteArray) (x : UInt8) :
    b.push x = b ++ ByteArray.mk #[x] := by
  apply byteArray_ext_getElem (by rw [ByteArray.size_push, ByteArray.size_append]; rfl)
  intro i hi
  rw [ByteArray.size_push] at hi
  by_cases hlt : i < b.size
  · rw [byteArray_getElem_push_lt b x i hlt, byteArray_getElem_append_left b (ByteArray.mk #[x]) i hlt]
  · have heq : i = b.size := by omega
    subst heq
    rw [byteArray_getElem_push_eq]
    have h0 : 0 < (ByteArray.mk #[x]).size := by simp [ByteArray.size]
    have hr := byteArray_getElem_append_right b (ByteArray.mk #[x]) 0 h0
    have hx : (ByteArray.mk #[x])[0]'h0 = x := rfl
    rw [hx] at hr
    simpa using hr.symm

private theorem fast_byte_eq_of_eq {a b : ByteArray} {o p : Nat}
    (ha : o < a.size) (hb : p < b.size) (h : a[o]'ha = b[p]'hb) :
    Fast.byte a o = Fast.byte b p := by
  unfold Fast.byte
  rw [getElem!_pos a o ha, getElem!_pos b p hb]
  simp [ha, hb, h]

private theorem fast_byte_append_left (a b : ByteArray) (o : Nat) (h : o < a.size) :
    Fast.byte (a ++ b) o = Fast.byte a o :=
  fast_byte_eq_of_eq (by rw [ByteArray.size_append]; omega) h (byteArray_getElem_append_left a b o h)

private theorem fast_byte_push_lt (a : ByteArray) (x : UInt8) (o : Nat) (h : o < a.size) :
    Fast.byte (a.push x) o = Fast.byte a o :=
  fast_byte_eq_of_eq (by rw [ByteArray.size_push]; omega) h (byteArray_getElem_push_lt a x o h)

private theorem fast_byte_push_eq (a : ByteArray) (x : UInt8) :
    Fast.byte (a.push x) a.size = x.toUInt64 := by
  unfold Fast.byte
  have h : a.size < (a.push x).size := by rw [ByteArray.size_push]; omega
  simp only [h, ↓reduceIte]
  rw [getElem!_pos (a.push x) a.size h, byteArray_getElem_push_eq]

private theorem fast_le32_append_left (a b : ByteArray) (o : Nat) (h : o + 4 ≤ a.size) :
    Fast.le32 (a ++ b) o = Fast.le32 a o := by
  unfold Fast.le32
  rw [fast_byte_append_left a b o (by omega),
      fast_byte_append_left a b (o + 1) (by omega),
      fast_byte_append_left a b (o + 2) (by omega),
      fast_byte_append_left a b (o + 3) (by omega)]

private theorem fast_le32_push_lt (a : ByteArray) (x : UInt8) (o : Nat) (h : o + 4 ≤ a.size) :
    Fast.le32 (a.push x) o = Fast.le32 a o := by
  unfold Fast.le32
  rw [fast_byte_push_lt a x o (by omega),
      fast_byte_push_lt a x (o + 1) (by omega),
      fast_byte_push_lt a x (o + 2) (by omega),
      fast_byte_push_lt a x (o + 3) (by omega)]

private theorem fast_le32_push16_lt (a : ByteArray) (v : UInt64) (o : Nat) (h : o + 4 ≤ a.size) :
    Fast.le32 (Fast.push16 a v) o = Fast.le32 a o := by
  unfold Fast.push16
  rw [fast_le32_push_lt _ _ o (by rw [ByteArray.size_push]; omega),
      fast_le32_push_lt _ _ o h]

private theorem fast_le32_push32_lt (a : ByteArray) (v : UInt64) (o : Nat) (h : o + 4 ≤ a.size) :
    Fast.le32 (Fast.push32 a v) o = Fast.le32 a o := by
  unfold Fast.push32
  rw [fast_le32_push16_lt _ _ o (by rw [push16_size]; omega),
      fast_le32_push16_lt _ _ o h]

private theorem fast_le32_push64_lt (a : ByteArray) (v : UInt64) (o : Nat) (h : o + 4 ≤ a.size) :
    Fast.le32 (Fast.push64 a v) o = Fast.le32 a o := by
  unfold Fast.push64
  rw [fast_le32_push32_lt _ _ o (by rw [push32_size]; omega),
      fast_le32_push32_lt _ _ o h]

private theorem u32_reconstruct_le (v : UInt32) :
    v.toUInt64.toUInt8.toUInt64 |||
    ((v.toUInt64 >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((v.toUInt64 >>> 16).toUInt8.toUInt64 <<< 16) |||
    (((v.toUInt64 >>> 16) >>> 8).toUInt8.toUInt64 <<< 24) = v.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  have hv64 : v.toUInt64.toNat = v.toNat := UInt32.toNat_toUInt64 v
  have hb0 : v.toUInt64.toUInt8.toUInt64.toNat = v.toNat % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, hv64]
  have hb1 : (v.toUInt64 >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 8) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hv64,
      show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow]
  have hb2 : (v.toUInt64 >>> 16).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 16) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hv64,
      show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftRight_eq_div_pow]
  have hb3 : ((v.toUInt64 >>> 16) >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 24) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
      hv64, show (16 : UInt64).toNat % 64 = 16 from rfl, show (8 : UInt64).toNat % 64 = 8 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hm1 : (v.toNat / 2 ^ 8 % 256) * 2 ^ 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  have hm2 : (v.toNat / 2 ^ 16 % 256) * 2 ^ 16 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  have hm3 : (v.toNat / 2 ^ 24 % 256) * 2 ^ 24 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  change (v.toUInt64.toUInt8.toUInt64 ||| ((v.toUInt64 >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((v.toUInt64 >>> 16).toUInt8.toUInt64 <<< 16) |||
    (((v.toUInt64 >>> 16) >>> 8).toUInt8.toUInt64 <<< 24)).toNat = v.toUInt64.toNat
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or,
      UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft,
      hb0, hb1, hb2, hb3, hv64,
      show (8 : UInt64).toNat % 64 = 8 from rfl,
      show (16 : UInt64).toNat % 64 = 16 from rfl,
      show (24 : UInt64).toNat % 64 = 24 from rfl,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_mul_two_pow,
    show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h8 : k < 8
  · simp [h8, show ¬ 8 ≤ k by omega, show ¬ 16 ≤ k by omega, show ¬ 24 ≤ k by omega]
  · by_cases h16 : k < 16
    · have h8ge : 8 ≤ k := by omega
      simp [h8, h8ge, show ¬ 16 ≤ k by omega, show ¬ 24 ≤ k by omega,
            show k - 8 < 8 by omega, Nat.sub_add_cancel h8ge]
    · by_cases h24 : k < 24
      · have h16ge : 16 ≤ k := by omega
        simp [h8, h16ge, show 8 ≤ k by omega, show ¬ 24 ≤ k by omega,
              show ¬ k - 8 < 8 by omega, show k - 16 < 8 by omega, Nat.sub_add_cancel h16ge]
      · by_cases h32 : k < 32
        · have h24ge : 24 ≤ k := by omega
          simp [h8, h24ge, show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega,
                show k - 24 < 8 by omega, Nat.sub_add_cancel h24ge]
        · have hlt : v.toNat < 2 ^ k :=
            Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
          simp [h8, show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega,
                show ¬ k - 24 < 8 by omega, Nat.testBit_lt_two_pow hlt]

private theorem fast_le32_push32_self (b : ByteArray) (v : UInt32) :
    Fast.le32 (Fast.push32 b v.toUInt64) b.size = v.toUInt64 := by
  let b1 := b.push v.toUInt64.toUInt8
  let b2 := b1.push (v.toUInt64 >>> 8).toUInt8
  let b3 := b2.push (v.toUInt64 >>> 16).toUInt8
  let b4 := b3.push ((v.toUInt64 >>> 16) >>> 8).toUInt8
  have h1 : b1.size = b.size + 1 := ByteArray.size_push ..
  have h2 : b2.size = b.size + 2 := by rw [ByteArray.size_push, h1]
  have h3 : b3.size = b.size + 3 := by rw [ByteArray.size_push, h2]
  have g0 : Fast.byte b4 b.size = v.toUInt64.toUInt8.toUInt64 := by
    dsimp only [b4, b3, b2, b1]
    rw [fast_byte_push_lt _ _ _ (by rw [h3]; omega),
        fast_byte_push_lt _ _ _ (by rw [h2]; omega),
        fast_byte_push_lt _ _ _ (by rw [h1]; omega),
        fast_byte_push_eq]
  have g1 : Fast.byte b4 (b.size + 1) = (v.toUInt64 >>> 8).toUInt8.toUInt64 := by
    dsimp only [b4, b3, b2]
    rw [fast_byte_push_lt _ _ _ (by rw [h3]; omega),
        fast_byte_push_lt _ _ _ (by rw [h2]; omega),
        ← h1, fast_byte_push_eq]
  have g2 : Fast.byte b4 (b.size + 2) = (v.toUInt64 >>> 16).toUInt8.toUInt64 := by
    dsimp only [b4, b3]
    rw [fast_byte_push_lt _ _ _ (by rw [h3]; omega),
        ← h2, fast_byte_push_eq]
  have g3 : Fast.byte b4 (b.size + 3) = ((v.toUInt64 >>> 16) >>> 8).toUInt8.toUInt64 := by
    dsimp only [b4]
    rw [← h3, fast_byte_push_eq]
  change Fast.byte b4 b.size ||| (Fast.byte b4 (b.size + 1) <<< 8) |||
    (Fast.byte b4 (b.size + 2) <<< 16) ||| (Fast.byte b4 (b.size + 3) <<< 24) = v.toUInt64
  rw [g0, g1, g2, g3]
  exact u32_reconstruct_le v

private theorem be32_pushBe32_self (v : UInt32) (rest : ByteArray) :
    Sui.Snapshot.be32 (Sui.Snapshot.pushBe32 ByteArray.empty v ++ rest) 0 = v := by
  let b1 := ByteArray.empty.push (v >>> 24).toUInt8
  let b2 := b1.push (v >>> 16).toUInt8
  let b3 := b2.push (v >>> 8).toUInt8
  let b4 := b3.push v.toUInt8
  have h1 : b1.size = 1 := by simp [b1, ByteArray.size_push]
  have h2 : b2.size = 2 := by simp [b2, ByteArray.size_push, h1]
  have h3 : b3.size = 3 := by simp [b3, ByteArray.size_push, h2]
  have h4 : b4.size = 4 := by simp [b4, ByteArray.size_push, h3]
  have g0 : (b4 ++ rest)[0]! = (v >>> 24).toUInt8 := by
    rw [getElem!_pos _ 0 (by rw [ByteArray.size_append, h4]; omega),
        byteArray_getElem_append_left _ _ 0 (by rw [h4]; omega)]
    dsimp only [b4, b3, b2, b1]
    rw [byteArray_getElem_push_lt _ _ 0 (by rw [h3]; omega),
        byteArray_getElem_push_lt _ _ 0 (by rw [h2]; omega),
        byteArray_getElem_push_lt _ _ 0 (by rw [h1]; omega)]
    exact byteArray_getElem_push_eq ByteArray.empty _
  have g1 : (b4 ++ rest)[1]! = (v >>> 16).toUInt8 := by
    rw [getElem!_pos _ 1 (by rw [ByteArray.size_append, h4]; omega),
        byteArray_getElem_append_left _ _ 1 (by rw [h4]; omega)]
    dsimp only [b4, b3, b2]
    rw [byteArray_getElem_push_lt _ _ 1 (by rw [h3]; omega),
        byteArray_getElem_push_lt _ _ 1 (by rw [h2]; omega)]
    exact byteArray_getElem_push_eq b1 _
  have g2 : (b4 ++ rest)[2]! = (v >>> 8).toUInt8 := by
    rw [getElem!_pos _ 2 (by rw [ByteArray.size_append, h4]; omega),
        byteArray_getElem_append_left _ _ 2 (by rw [h4]; omega)]
    dsimp only [b4, b3]
    rw [byteArray_getElem_push_lt _ _ 2 (by rw [h3]; omega)]
    exact byteArray_getElem_push_eq b2 _
  have g3 : (b4 ++ rest)[3]! = v.toUInt8 := by
    rw [getElem!_pos _ 3 (by rw [ByteArray.size_append, h4]; omega),
        byteArray_getElem_append_left _ _ 3 (by rw [h4]; omega)]
    exact byteArray_getElem_push_eq b3 _
  change ((b4 ++ rest)[0]!.toUInt32 <<< 24) ||| ((b4 ++ rest)[0 + 1]!.toUInt32 <<< 16) |||
    ((b4 ++ rest)[0 + 2]!.toUInt32 <<< 8) ||| (b4 ++ rest)[0 + 3]!.toUInt32 = v
  simp only [Nat.zero_add, g0, g1, g2, g3]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  have hb0 : (v >>> 24).toUInt8.toUInt32.toNat = (v.toNat / 2 ^ 24) % 256 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
      show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.shiftRight_eq_div_pow]
  have hb1 : (v >>> 16).toUInt8.toUInt32.toNat = (v.toNat / 2 ^ 16) % 256 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
      show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftRight_eq_div_pow]
  have hb2 : (v >>> 8).toUInt8.toUInt32.toNat = (v.toNat / 2 ^ 8) % 256 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
      show (8 : UInt32).toNat % 32 = 8 from rfl, Nat.shiftRight_eq_div_pow]
  have hb3 : v.toUInt8.toUInt32.toNat = v.toNat % 256 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8]
  have hm0 : (v.toNat / 2 ^ 24 % 256) * 2 ^ 24 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  have hm1 : (v.toNat / 2 ^ 16 % 256) * 2 ^ 16 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  have hm2 : (v.toNat / 2 ^ 8 % 256) * 2 ^ 8 < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  change ((v >>> 24).toUInt8.toUInt32 <<< 24 ||| (v >>> 16).toUInt8.toUInt32 <<< 16 |||
    (v >>> 8).toUInt8.toUInt32 <<< 8 ||| v.toUInt8.toUInt32).toNat = v.toNat
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
      UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft,
      hb0, hb1, hb2, hb3,
      show (24 : UInt32).toNat % 32 = 24 from rfl,
      show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (8 : UInt32).toNat % 32 = 8 from rfl,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hm0, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_mul_two_pow,
    show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h8 : k < 8
  · simp [h8, show ¬ 8 ≤ k by omega, show ¬ 16 ≤ k by omega, show ¬ 24 ≤ k by omega]
  · by_cases h16 : k < 16
    · have h8ge : 8 ≤ k := by omega
      simp [h8, h8ge, show ¬ 16 ≤ k by omega, show ¬ 24 ≤ k by omega,
            show k - 8 < 8 by omega, Nat.sub_add_cancel h8ge]
    · by_cases h24 : k < 24
      · have h16ge : 16 ≤ k := by omega
        simp [h8, h16ge, show 8 ≤ k by omega, show ¬ 24 ≤ k by omega,
              show ¬ k - 8 < 8 by omega, show k - 16 < 8 by omega, Nat.sub_add_cancel h16ge]
      · by_cases h32 : k < 32
        · have h24ge : 24 ≤ k := by omega
          simp [h8, h24ge, show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega,
                show k - 24 < 8 by omega, Nat.sub_add_cancel h24ge]
        · have hlt : v.toNat < 2 ^ k :=
            Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
          simp [h8, show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega,
                show ¬ k - 24 < 8 by omega, Nat.testBit_lt_two_pow hlt]

private theorem list_forIn_inv {α β : Type} (l : List α) (s0 : β)
    (f : α → β → Id (ForInStep β))
    (P : List α → β → Prop) (Q : β → Prop)
    (hinit : P l s0)
    (hstep : ∀ x xs s, P (x :: xs) s →
      match (f x s : ForInStep β) with
      | .yield s' => P xs s'
      | .done s' => Q s')
    (hdone : ∀ s, P [] s → Q s) :
    Q (forIn (m := Id) l s0 f) := by
  induction l generalizing s0 with
  | nil => exact hdone s0 hinit
  | cons x xs ih =>
    have h := hstep x xs s0 hinit
    rw [List.forIn_cons]
    change Q (match (f x s0 : ForInStep β) with | .done s' => s' | .yield s' => forIn (m := Id) xs s' f)
    cases hf : (f x s0 : ForInStep β) with
    | done s' => rw [hf] at h; exact h
    | yield s' => rw [hf] at h; exact ih s' h

private theorem range_forIn_eq_list_forIn {β : Type} (n : Nat) (s0 : β)
    (f : Nat → β → Id (ForInStep β)) :
    forIn (m := Id) ([0:n] : Std.Legacy.Range) s0 f = forIn (m := Id) (List.range' 0 n) s0 f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

private theorem range_forIn_inv {β : Type} (n : Nat) (s0 : β)
    (f : Nat → β → Id (ForInStep β))
    (P : Nat → β → Prop) (Q : β → Prop)
    (hinit : P 0 s0)
    (hstep : ∀ i s, i < n → P i s →
      match (f i s : ForInStep β) with
      | .yield s' => P (i + 1) s'
      | .done s' => Q s')
    (hdone : ∀ s, P n s → Q s) :
    Q (forIn (m := Id) ([0:n] : Std.Legacy.Range) s0 f) := by
  rw [range_forIn_eq_list_forIn]
  apply list_forIn_inv (List.range' 0 n) s0 f
    (fun rem s => ∃ k, k ≤ n ∧ rem = List.range' k (n - k) ∧ P k s) Q
  · exact ⟨0, Nat.zero_le n, by simp, hinit⟩
  · intro x xs s ⟨k, hk, hrem, hp⟩
    have hpos : n - k > 0 := by
      cases hnk : n - k with
      | zero => rw [hnk] at hrem; simp [List.range'] at hrem
      | succ m => omega
    have hlt : k < n := by omega
    have hcons : List.range' k (n - k) = k :: List.range' (k + 1) (n - (k + 1)) := by
      have : n - k = (n - (k + 1)) + 1 := by omega
      rw [this, List.range'_succ]
    rw [hcons] at hrem
    injection hrem with hx hxs
    subst hx; subst hxs
    have hs := hstep x s hlt hp
    cases hf : (f x s : ForInStep β) with
    | done s' => rw [hf] at hs; exact hs
    | yield s' =>
      rw [hf] at hs
      exact ⟨x + 1, by omega, rfl, hs⟩
  · intro s ⟨k, hk, hrem, hp⟩
    have hkn : k = n := by
      cases hnk : n - k with
      | zero => omega
      | succ m => rw [hnk] at hrem; simp [List.range'_succ] at hrem
    subst hkn
    exact hdone s hp

private theorem range_forIn_yield_inv {β : Type} (n : Nat) (s0 : β)
    (step : Nat → β → β)
    (P : Nat → β → Prop)
    (hinit : P 0 s0)
    (hstep : ∀ i s, i < n → P i s → P (i + 1) (step i s)) :
    P n (forIn (m := Id) ([0:n] : Std.Legacy.Range) s0 (fun i s => pure (ForInStep.yield (step i s)))) := by
  exact range_forIn_inv n s0 (fun i s => pure (ForInStep.yield (step i s))) P (P n)
    hinit (fun i s hi hp => hstep i s hi hp) (fun _ h => h)

private theorem fast_le64_expand (arr : ByteArray) (off : Nat) :
    Fast.le64 arr off =
      Fast.byte arr off |||
      (Fast.byte arr (off + 1) <<< 8) |||
      (Fast.byte arr (off + 2) <<< 16) |||
      (Fast.byte arr (off + 3) <<< 24) |||
      (Fast.byte arr (off + 4) <<< 32) |||
      (Fast.byte arr (off + 5) <<< 40) |||
      (Fast.byte arr (off + 6) <<< 48) |||
      (Fast.byte arr (off + 7) <<< 56) := by
  unfold Fast.le64
  simp only [Id.run, pure, bind]
  rw [range_forIn_eq_list_forIn]
  change (forIn (m := Id) [0, 1, 2, 3, 4, 5, 6, 7] (0 : UInt64)
    (fun i v => pure (ForInStep.yield (v ||| (Fast.byte arr (off + i) <<< (8 * i).toUInt64))))) = _
  simp only [List.forIn_cons, List.forIn_nil, pure, Pure.pure, bind, Bind.bind]
  have h0 : (0 : UInt64) ||| (Fast.byte arr (off + 0) <<< (8 * 0).toUInt64) = Fast.byte arr off := by
    simp [UInt64.zero_or]
  rw [h0]
  rfl

private theorem fast_le64_push64_self (b : ByteArray) (v : UInt64) :
    Fast.le64 (Fast.push64 b v) b.size = v := by
  rw [fast_le64_expand]
  let b1 := b.push v.toUInt8
  let b2 := b1.push (v >>> 8).toUInt8
  let b3 := b2.push (v >>> 16).toUInt8
  let b4 := b3.push ((v >>> 16) >>> 8).toUInt8
  let b5 := b4.push (v >>> 32).toUInt8
  let b6 := b5.push ((v >>> 32) >>> 8).toUInt8
  let b7 := b6.push ((v >>> 32) >>> 16).toUInt8
  let b8 := b7.push (((v >>> 32) >>> 16) >>> 8).toUInt8
  have h1 : b1.size = b.size + 1 := ByteArray.size_push ..
  have h2 : b2.size = b.size + 2 := by rw [ByteArray.size_push, h1]
  have h3 : b3.size = b.size + 3 := by rw [ByteArray.size_push, h2]
  have h4 : b4.size = b.size + 4 := by rw [ByteArray.size_push, h3]
  have h5 : b5.size = b.size + 5 := by rw [ByteArray.size_push, h4]
  have h6 : b6.size = b.size + 6 := by rw [ByteArray.size_push, h5]
  have h7 : b7.size = b.size + 7 := by rw [ByteArray.size_push, h6]
  have hb8 : Fast.push64 b v = b8 := rfl
  rw [hb8]
  have g0 : Fast.byte b8 b.size = v.toUInt8.toUInt64 := by
    dsimp only [b8, b7, b6, b5, b4, b3, b2, b1]
    rw [fast_byte_push_lt _ _ _ (by rw [h7]; omega),
        fast_byte_push_lt _ _ _ (by rw [h6]; omega),
        fast_byte_push_lt _ _ _ (by rw [h5]; omega),
        fast_byte_push_lt _ _ _ (by rw [h4]; omega),
        fast_byte_push_lt _ _ _ (by rw [h3]; omega),
        fast_byte_push_lt _ _ _ (by rw [h2]; omega),
        fast_byte_push_lt _ _ _ (by rw [h1]; omega),
        fast_byte_push_eq]
  have g1 : Fast.byte b8 (b.size + 1) = (v >>> 8).toUInt8.toUInt64 := by
    dsimp only [b8, b7, b6, b5, b4, b3, b2]
    rw [fast_byte_push_lt _ _ _ (by rw [h7]; omega),
        fast_byte_push_lt _ _ _ (by rw [h6]; omega),
        fast_byte_push_lt _ _ _ (by rw [h5]; omega),
        fast_byte_push_lt _ _ _ (by rw [h4]; omega),
        fast_byte_push_lt _ _ _ (by rw [h3]; omega),
        fast_byte_push_lt _ _ _ (by rw [h2]; omega),
        ← h1, fast_byte_push_eq]
  have g2 : Fast.byte b8 (b.size + 2) = (v >>> 16).toUInt8.toUInt64 := by
    dsimp only [b8, b7, b6, b5, b4, b3]
    rw [fast_byte_push_lt _ _ _ (by rw [h7]; omega),
        fast_byte_push_lt _ _ _ (by rw [h6]; omega),
        fast_byte_push_lt _ _ _ (by rw [h5]; omega),
        fast_byte_push_lt _ _ _ (by rw [h4]; omega),
        fast_byte_push_lt _ _ _ (by rw [h3]; omega),
        ← h2, fast_byte_push_eq]
  have g3 : Fast.byte b8 (b.size + 3) = ((v >>> 16) >>> 8).toUInt8.toUInt64 := by
    dsimp only [b8, b7, b6, b5, b4]
    rw [fast_byte_push_lt _ _ _ (by rw [h7]; omega),
        fast_byte_push_lt _ _ _ (by rw [h6]; omega),
        fast_byte_push_lt _ _ _ (by rw [h5]; omega),
        fast_byte_push_lt _ _ _ (by rw [h4]; omega),
        ← h3, fast_byte_push_eq]
  have g4 : Fast.byte b8 (b.size + 4) = (v >>> 32).toUInt8.toUInt64 := by
    dsimp only [b8, b7, b6, b5]
    rw [fast_byte_push_lt _ _ _ (by rw [h7]; omega),
        fast_byte_push_lt _ _ _ (by rw [h6]; omega),
        fast_byte_push_lt _ _ _ (by rw [h5]; omega),
        ← h4, fast_byte_push_eq]
  have g5 : Fast.byte b8 (b.size + 5) = ((v >>> 32) >>> 8).toUInt8.toUInt64 := by
    dsimp only [b8, b7, b6]
    rw [fast_byte_push_lt _ _ _ (by rw [h7]; omega),
        fast_byte_push_lt _ _ _ (by rw [h6]; omega),
        ← h5, fast_byte_push_eq]
  have g6 : Fast.byte b8 (b.size + 6) = ((v >>> 32) >>> 16).toUInt8.toUInt64 := by
    dsimp only [b8, b7]
    rw [fast_byte_push_lt _ _ _ (by rw [h7]; omega),
        ← h6, fast_byte_push_eq]
  have g7 : Fast.byte b8 (b.size + 7) = (((v >>> 32) >>> 16) >>> 8).toUInt8.toUInt64 := by
    dsimp only [b8]
    rw [← h7, fast_byte_push_eq]
  rw [g0, g1, g2, g3, g4, g5, g6, g7]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have hs1 : (v >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 8) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
        show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow]
  have hs2 : (v >>> 16).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 16) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
        show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftRight_eq_div_pow]
  have hs3 : ((v >>> 16) >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 24) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
        show (16 : UInt64).toNat % 64 = 16 from rfl, show (8 : UInt64).toNat % 64 = 8 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hs4 : (v >>> 32).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 32) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
        show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hs5 : ((v >>> 32) >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 40) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
        show (32 : UInt64).toNat % 64 = 32 from rfl, show (8 : UInt64).toNat % 64 = 8 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hs6 : ((v >>> 32) >>> 16).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 48) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
        show (32 : UInt64).toNat % 64 = 32 from rfl, show (16 : UInt64).toNat % 64 = 16 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hs7 : (((v >>> 32) >>> 16) >>> 8).toUInt8.toUInt64.toNat = (v.toNat / 2 ^ 56) % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
        UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl,
        show (16 : UInt64).toNat % 64 = 16 from rfl, show (8 : UInt64).toNat % 64 = 8 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hmod : ∀ (s : Nat), s ≤ 56 → (v.toNat / 2 ^ s % 256) * 2 ^ s < 2 ^ 64 := by
    intro s hs
    have h1 : (v.toNat / 2 ^ s % 256) < 2 ^ 8 := Nat.mod_lt _ (by decide)
    have h2 : (v.toNat / 2 ^ s % 256) * 2 ^ s < 2 ^ 8 * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
    have h3 : 2 ^ 8 * 2 ^ s = 2 ^ (8 + s) := (Nat.pow_add 2 8 s).symm
    exact Nat.lt_of_lt_of_le (h3 ▸ h2) (Nat.pow_le_pow_right (by decide) (by omega))
  change (v.toUInt8.toUInt64 ||| ((v >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((v >>> 16).toUInt8.toUInt64 <<< 16) ||| (((v >>> 16) >>> 8).toUInt8.toUInt64 <<< 24) |||
    ((v >>> 32).toUInt8.toUInt64 <<< 32) ||| (((v >>> 32) >>> 8).toUInt8.toUInt64 <<< 40) |||
    (((v >>> 32) >>> 16).toUInt8.toUInt64 <<< 48) |||
    ((((v >>> 32) >>> 16) >>> 8).toUInt8.toUInt64 <<< 56)).toNat = v.toNat
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or,
      UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or,
      UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft,
      UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft,
      UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
      hs1, hs2, hs3, hs4, hs5, hs6, hs7,
      show (8 : UInt64).toNat % 64 = 8 from rfl, show (16 : UInt64).toNat % 64 = 16 from rfl,
      show (24 : UInt64).toNat % 64 = 24 from rfl, show (32 : UInt64).toNat % 64 = 32 from rfl,
      show (40 : UInt64).toNat % 64 = 40 from rfl, show (48 : UInt64).toNat % 64 = 48 from rfl,
      show (56 : UInt64).toNat % 64 = 56 from rfl,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (hmod 8 (by decide)), Nat.mod_eq_of_lt (hmod 16 (by decide)),
      Nat.mod_eq_of_lt (hmod 24 (by decide)), Nat.mod_eq_of_lt (hmod 32 (by decide)),
      Nat.mod_eq_of_lt (hmod 40 (by decide)), Nat.mod_eq_of_lt (hmod 48 (by decide)),
      Nat.mod_eq_of_lt (hmod 56 (by decide))]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_mul_two_pow,
    show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h8 : k < 8
  · simp [h8, show ¬ 8 ≤ k by omega, show ¬ 16 ≤ k by omega, show ¬ 24 ≤ k by omega,
          show ¬ 32 ≤ k by omega, show ¬ 40 ≤ k by omega, show ¬ 48 ≤ k by omega, show ¬ 56 ≤ k by omega]
  · by_cases h16 : k < 16
    · have hge : 8 ≤ k := by omega
      simp [h8, hge, show k - 8 < 8 by omega, Nat.sub_add_cancel hge,
            show ¬ 16 ≤ k by omega, show ¬ 24 ≤ k by omega, show ¬ 32 ≤ k by omega,
            show ¬ 40 ≤ k by omega, show ¬ 48 ≤ k by omega, show ¬ 56 ≤ k by omega]
    · by_cases h24 : k < 24
      · have hge : 16 ≤ k := by omega
        simp [h8, hge, show ¬ k - 8 < 8 by omega, show k - 16 < 8 by omega, Nat.sub_add_cancel hge,
              show ¬ 24 ≤ k by omega, show ¬ 32 ≤ k by omega,
              show ¬ 40 ≤ k by omega, show ¬ 48 ≤ k by omega, show ¬ 56 ≤ k by omega]
      · by_cases h32 : k < 32
        · have hge : 24 ≤ k := by omega
          simp [h8, hge, show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega, show k - 24 < 8 by omega,
                Nat.sub_add_cancel hge, show ¬ 32 ≤ k by omega, show ¬ 40 ≤ k by omega,
                show ¬ 48 ≤ k by omega, show ¬ 56 ≤ k by omega]
        · by_cases h40 : k < 40
          · have hge : 32 ≤ k := by omega
            simp [h8, hge, show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega, show ¬ k - 24 < 8 by omega,
                  show k - 32 < 8 by omega, Nat.sub_add_cancel hge, show ¬ 40 ≤ k by omega,
                  show ¬ 48 ≤ k by omega, show ¬ 56 ≤ k by omega]
          · by_cases h48 : k < 48
            · have hge : 40 ≤ k := by omega
              simp [h8, hge, show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega, show ¬ k - 24 < 8 by omega,
                    show ¬ k - 32 < 8 by omega, show k - 40 < 8 by omega, Nat.sub_add_cancel hge,
                    show ¬ 48 ≤ k by omega, show ¬ 56 ≤ k by omega]
            · by_cases h56 : k < 56
              · have hge : 48 ≤ k := by omega
                simp [h8, hge, show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega, show ¬ k - 24 < 8 by omega,
                      show ¬ k - 32 < 8 by omega, show ¬ k - 40 < 8 by omega, show k - 48 < 8 by omega,
                      Nat.sub_add_cancel hge, show ¬ 56 ≤ k by omega]
              · by_cases h64 : k < 64
                · have hge : 56 ≤ k := by omega
                  simp [h8, hge, show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega, show ¬ k - 24 < 8 by omega,
                        show ¬ k - 32 < 8 by omega, show ¬ k - 40 < 8 by omega, show ¬ k - 48 < 8 by omega,
                        show k - 56 < 8 by omega, Nat.sub_add_cancel hge]
                · have hlt : v.toNat < 2 ^ k :=
                    Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
                  simp [h8, show ¬ k - 8 < 8 by omega, show ¬ k - 16 < 8 by omega, show ¬ k - 24 < 8 by omega,
                        show ¬ k - 32 < 8 by omega, show ¬ k - 40 < 8 by omega, show ¬ k - 48 < 8 by omega,
                        show ¬ k - 56 < 8 by omega, Nat.testBit_lt_two_pow hlt]

private theorem fast_le64_append_left (a b : ByteArray) (o : Nat) (h : o + 8 ≤ a.size) :
    Fast.le64 (a ++ b) o = Fast.le64 a o := by
  rw [fast_le64_expand, fast_le64_expand]
  rw [fast_byte_append_left a b o (by omega),
      fast_byte_append_left a b (o + 1) (by omega),
      fast_byte_append_left a b (o + 2) (by omega),
      fast_byte_append_left a b (o + 3) (by omega),
      fast_byte_append_left a b (o + 4) (by omega),
      fast_byte_append_left a b (o + 5) (by omega),
      fast_byte_append_left a b (o + 6) (by omega),
      fast_byte_append_left a b (o + 7) (by omega)]

private theorem fast_le64_push_lt (a : ByteArray) (x : UInt8) (o : Nat) (h : o + 8 ≤ a.size) :
    Fast.le64 (a.push x) o = Fast.le64 a o := by
  rw [byteArray_push_eq_append]
  exact fast_le64_append_left a (ByteArray.mk #[x]) o h

private theorem fast_le64_push16_lt (a : ByteArray) (v : UInt64) (o : Nat) (h : o + 8 ≤ a.size) :
    Fast.le64 (Fast.push16 a v) o = Fast.le64 a o := by
  unfold Fast.push16
  rw [fast_le64_push_lt _ _ o (by rw [ByteArray.size_push]; omega), fast_le64_push_lt _ _ o h]

private theorem fast_le64_push32_lt (a : ByteArray) (v : UInt64) (o : Nat) (h : o + 8 ≤ a.size) :
    Fast.le64 (Fast.push32 a v) o = Fast.le64 a o := by
  unfold Fast.push32
  rw [fast_le64_push16_lt _ _ o (by rw [push16_size]; omega), fast_le64_push16_lt _ _ o h]

private theorem fast_le64_push64_lt (a : ByteArray) (v : UInt64) (o : Nat) (h : o + 8 ≤ a.size) :
    Fast.le64 (Fast.push64 a v) o = Fast.le64 a o := by
  unfold Fast.push64
  rw [fast_le64_push32_lt _ _ o (by rw [push32_size]; omega), fast_le64_push32_lt _ _ o h]

/-- `Crc32c.hashSlice` depends only on the bytes in `[0, len)`. -/
private theorem crc32c_hashSlice_eq_of_bytes_eq (a b : ByteArray) (len : Nat)
    (ha : len ≤ a.size) (hb : len ≤ b.size)
    (hbytes : ∀ i (h : i < len), a[i]'(Nat.lt_of_lt_of_le h ha) = b[i]'(Nat.lt_of_lt_of_le h hb)) :
    Crc32c.hashSlice a 0 len = Crc32c.hashSlice b 0 len := by
  unfold Crc32c.hashSlice Crc32c.updateSlice Fast.a64
  simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  unfold Crc32c.updateSliceSoft
  simp only [Nat.zero_add, ha, hb, ↓reduceIte, Id.run, pure, bind]
  congr 1
  have hfn :
      (fun (_ : Unit) (r : UInt32 × Nat) =>
        if r.2 < len then
          let idx := ((r.1 ^^^ a[r.2]!.toUInt32) &&& 255).toNat
          (pure (ForInStep.yield (Crc32c.table0[idx]! ^^^ (r.1 >>> 8), r.2 + 1)) : Id _)
        else pure (ForInStep.done r)) =
      (fun (_ : Unit) (r : UInt32 × Nat) =>
        if r.2 < len then
          let idx := ((r.1 ^^^ b[r.2]!.toUInt32) &&& 255).toNat
          (pure (ForInStep.yield (Crc32c.table0[idx]! ^^^ (r.1 >>> 8), r.2 + 1)) : Id _)
        else pure (ForInStep.done r)) := by
    funext _ r
    by_cases hr : r.2 < len
    · have h1 := getElem!_pos a r.2 (Nat.lt_of_lt_of_le hr ha)
      have h2 := getElem!_pos b r.2 (Nat.lt_of_lt_of_le hr hb)
      have heq : a[r.2]! = b[r.2]! := by rw [h1, h2]; exact hbytes r.2 hr
      simp [hr, heq]
    · simp [hr]
  exact congrArg (fun f => (forIn (m := Id) Lean.Loop.mk (0xFFFFFFFF, 0) f).1) hfn

private theorem crc32c_hashSlice_push32 (body : ByteArray) (v : UInt64) :
    Crc32c.hashSlice (Fast.push32 body v) 0 body.size = Crc32c.hash body := by
  unfold Crc32c.hash
  apply crc32c_hashSlice_eq_of_bytes_eq (Fast.push32 body v) body body.size
    (by rw [push32_size]; omega) (Nat.le_refl _)
  intro i hi
  exact get_push32_lt body v i hi

-- ============================================================================
-- Section 1: Sui.StoreChunk — Chunk Framing, Corruption Rejection & `--age-out`
-- ============================================================================

section StoreChunkProofs
open Sui.StoreChunk

theorem encodeChunkHeader_size (h : ChunkHeader) :
    (encodeChunkHeader h).size = chunkHeaderLen := by
  unfold encodeChunkHeader chunkHeaderLen
  simp only [push32_size, push64_size, push16_size, ByteArray.size_push, size_emptyWithCapacity]

/-- Field-by-field decoding of `encodeChunkHeader` (fast O(1) projection lemmas). -/
private theorem encodeChunkHeader_fields (h : ChunkHeader) :
    let hb := encodeChunkHeader h
    Fast.le32 hb 0 = chunkMagic.toUInt64 ∧
    hb[4]! = h.version ∧
    hb[5]! = h.codec ∧
    Fast.le64 hb 8 = h.firstSeq ∧
    Fast.le64 hb 16 = h.lastSeq ∧
    Fast.le32 hb 24 = h.logicalLen.toUInt64 ∧
    Fast.le32 hb 28 = h.bodyLen.toUInt64 ∧
    Fast.le32 hb 32 = h.payloadCrc.toUInt64 ∧
    Fast.le32 hb 36 = h.segmentId.toUInt64 := by
  let b0 := ByteArray.emptyWithCapacity chunkHeaderLen
  let b1 := Fast.push32 b0 chunkMagic.toUInt64
  let b2 := b1.push h.version
  let b3 := b2.push h.codec
  let b4 := Fast.push16 b3 h.flags.toUInt64
  let b5 := Fast.push64 b4 h.firstSeq
  let b6 := Fast.push64 b5 h.lastSeq
  let b7 := Fast.push32 b6 h.logicalLen.toUInt64
  let b8 := Fast.push32 b7 h.bodyLen.toUInt64
  let b9 := Fast.push32 b8 h.payloadCrc.toUInt64
  let b10 := Fast.push32 b9 h.segmentId.toUInt64
  have s0 : b0.size = 0 := rfl
  have s1 : b1.size = 4 := by simp [b1, push32_size, s0]
  have s2 : b2.size = 5 := by simp [b2, ByteArray.size_push, s1]
  have s3 : b3.size = 6 := by simp [b3, ByteArray.size_push, s2]
  have s4 : b4.size = 8 := by simp [b4, push16_size, s3]
  have s5 : b5.size = 16 := by simp [b5, push64_size, s4]
  have s6 : b6.size = 24 := by simp [b6, push64_size, s5]
  have s7 : b7.size = 28 := by simp [b7, push32_size, s6]
  have s8 : b8.size = 32 := by simp [b8, push32_size, s7]
  have s9 : b9.size = 36 := by simp [b9, push32_size, s8]
  have s10 : b10.size = 40 := by simp [b10, push32_size, s9]
  have heq : encodeChunkHeader h = b10 := rfl
  dsimp only
  rw [heq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [b10, b9, b8, b7, b6, b5, b4, b3, b2]
    rw [fast_le32_push32_lt _ _ 0 (by rw [s9]; decide),
        fast_le32_push32_lt _ _ 0 (by rw [s8]; decide),
        fast_le32_push32_lt _ _ 0 (by rw [s7]; decide),
        fast_le32_push32_lt _ _ 0 (by rw [s6]; decide),
        fast_le32_push64_lt _ _ 0 (by rw [s5]; decide),
        fast_le32_push64_lt _ _ 0 (by rw [s4]; decide),
        fast_le32_push16_lt _ _ 0 (by rw [s3]; decide),
        fast_le32_push_lt _ _ 0 (by rw [s2]; decide),
        fast_le32_push_lt _ _ 0 (by rw [s1]; decide)]
    exact fast_le32_push32_self b0 chunkMagic
  · rw [getElem!_pos b10 4 (by rw [s10]; decide)]
    dsimp only [b10, b9, b8, b7, b6, b5, b4, b3]
    rw [get_push32_lt _ _ 4 (by rw [s9]; decide),
        get_push32_lt _ _ 4 (by rw [s8]; decide),
        get_push32_lt _ _ 4 (by rw [s7]; decide),
        get_push32_lt _ _ 4 (by rw [s6]; decide),
        get_push64_lt _ _ 4 (by rw [s5]; decide),
        get_push64_lt _ _ 4 (by rw [s4]; decide),
        get_push16_lt _ _ 4 (by rw [s3]; decide),
        byteArray_getElem_push_lt _ _ 4 (by rw [s2]; decide)]
    simpa [s1] using byteArray_getElem_push_eq b1 h.version
  · rw [getElem!_pos b10 5 (by rw [s10]; decide)]
    dsimp only [b10, b9, b8, b7, b6, b5, b4]
    rw [get_push32_lt _ _ 5 (by rw [s9]; decide),
        get_push32_lt _ _ 5 (by rw [s8]; decide),
        get_push32_lt _ _ 5 (by rw [s7]; decide),
        get_push32_lt _ _ 5 (by rw [s6]; decide),
        get_push64_lt _ _ 5 (by rw [s5]; decide),
        get_push64_lt _ _ 5 (by rw [s4]; decide),
        get_push16_lt _ _ 5 (by rw [s3]; decide)]
    simpa [s2] using byteArray_getElem_push_eq b2 h.codec
  · dsimp only [b10, b9, b8, b7, b6]
    rw [fast_le64_push32_lt _ _ 8 (by rw [s9]; decide),
        fast_le64_push32_lt _ _ 8 (by rw [s8]; decide),
        fast_le64_push32_lt _ _ 8 (by rw [s7]; decide),
        fast_le64_push32_lt _ _ 8 (by rw [s6]; decide),
        fast_le64_push64_lt _ _ 8 (by rw [s5]; decide)]
    rw [← s4]; exact fast_le64_push64_self b4 h.firstSeq
  · dsimp only [b10, b9, b8, b7]
    rw [fast_le64_push32_lt _ _ 16 (by rw [s9]; decide),
        fast_le64_push32_lt _ _ 16 (by rw [s8]; decide),
        fast_le64_push32_lt _ _ 16 (by rw [s7]; decide),
        fast_le64_push32_lt _ _ 16 (by rw [s6]; decide)]
    rw [← s5]; exact fast_le64_push64_self b5 h.lastSeq
  · dsimp only [b10, b9, b8]
    rw [fast_le32_push32_lt _ _ 24 (by rw [s9]; decide),
        fast_le32_push32_lt _ _ 24 (by rw [s8]; decide),
        fast_le32_push32_lt _ _ 24 (by rw [s7]; decide)]
    rw [← s6]; exact fast_le32_push32_self b6 h.logicalLen
  · dsimp only [b10, b9]
    rw [fast_le32_push32_lt _ _ 28 (by rw [s9]; decide),
        fast_le32_push32_lt _ _ 28 (by rw [s8]; decide)]
    rw [← s7]; exact fast_le32_push32_self b7 h.bodyLen
  · dsimp only [b10]
    rw [fast_le32_push32_lt _ _ 32 (by rw [s9]; decide)]
    rw [← s8]; exact fast_le32_push32_self b8 h.payloadCrc
  · dsimp only [b10]
    rw [← s9]; exact fast_le32_push32_self b9 h.segmentId

theorem encodeChunk_raw_size (segId : UInt32) (firstSeq lastSeq : UInt64) (payload : ByteArray) :
    (encodeChunk segId firstSeq lastSeq codecRaw payload).size = chunkMinLen + payload.size := by
  unfold encodeChunk compressBody chunkMinLen chunkFooterLen
  simp only [beq_self_eq_true, ↓reduceIte, push32_size, ByteArray.size_append, encodeChunkHeader_size]
  omega

theorem encodeChunk_raw_magic (segId : UInt32) (firstSeq lastSeq : UInt64) (payload : ByteArray) :
    Fast.le32 (encodeChunk segId firstSeq lastSeq codecRaw payload) 0 = chunkMagic.toUInt64 := by
  unfold encodeChunk compressBody
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [fast_le32_push32_lt _ _ 0 (by rw [ByteArray.size_append, encodeChunkHeader_size]; unfold chunkHeaderLen; omega)]
  rw [fast_le32_append_left _ _ 0 (by rw [encodeChunkHeader_size]; decide)]
  exact (encodeChunkHeader_fields _).1

/-- Truncated chunk frames (< 44 bytes) are always rejected. -/
theorem decodeChunk_rejects_short (frame : ByteArray) (h : frame.size < chunkMinLen) :
    (decodeChunk frame).ok = false := by
  unfold decodeChunk
  simp [h, ChunkDecodeResult.fail]

/-- Chunk frames with invalid magic are always rejected. -/
theorem decodeChunk_rejects_bad_magic (frame : ByteArray)
    (h : Fast.le32 frame 0 ≠ chunkMagic.toUInt64) :
    (decodeChunk frame).ok = false := by
  unfold decodeChunk
  by_cases hsz : frame.size < chunkMinLen
  · simp [hsz, ChunkDecodeResult.fail]
  · simp [hsz, h, ChunkDecodeResult.fail]

/-- Chunk frames with unsupported version are always rejected. -/
theorem decodeChunk_rejects_bad_version (frame : ByteArray)
    (h : frame[4]! ≠ chunkVersion) :
    (decodeChunk frame).ok = false := by
  unfold decodeChunk
  by_cases hsz : frame.size < chunkMinLen
  · simp [hsz, ChunkDecodeResult.fail]
  · by_cases hm : Fast.le32 frame 0 != chunkMagic.toUInt64
    · simp [hsz, hm, ChunkDecodeResult.fail]
    · simp [hsz, hm, h, ChunkDecodeResult.fail]

/-- Chunk frames with unsupported codec (> 2) are always rejected. -/
theorem decodeChunk_rejects_bad_codec (frame : ByteArray)
    (h : frame[5]! > codecZstd) :
    (decodeChunk frame).ok = false := by
  unfold decodeChunk
  by_cases hsz : frame.size < chunkMinLen
  · simp [hsz, ChunkDecodeResult.fail]
  · by_cases hm : Fast.le32 frame 0 != chunkMagic.toUInt64
    · simp [hsz, hm, ChunkDecodeResult.fail]
    · by_cases hv : frame[4]! != chunkVersion
      · simp [hsz, hm, hv, ChunkDecodeResult.fail]
      · simp [hsz, hm, hv, h, ChunkDecodeResult.fail]

/-- Chunk frames with inverted checkpoint range (`firstSeq > lastSeq`) are always rejected. -/
theorem decodeChunk_rejects_bad_range (frame : ByteArray)
    (h : Fast.le64 frame 8 > Fast.le64 frame 16) :
    (decodeChunk frame).ok = false := by
  unfold decodeChunk
  by_cases hsz : frame.size < chunkMinLen
  · simp [hsz, ChunkDecodeResult.fail]
  · by_cases hm : Fast.le32 frame 0 != chunkMagic.toUInt64
    · simp [hsz, hm, ChunkDecodeResult.fail]
    · by_cases hv : frame[4]! != chunkVersion
      · simp [hsz, hm, hv, ChunkDecodeResult.fail]
      · by_cases hc : frame[5]! > codecZstd
        · simp [hsz, hm, hv, hc, ChunkDecodeResult.fail]
        · simp [hsz, hm, hv, hc, h, ChunkDecodeResult.fail]

/-- Chunk frames whose CRC-32C footer fails verification are always rejected before decompression. -/
theorem decodeChunk_rejects_bad_crc (frame : ByteArray)
    (hcrc : Fast.le32 frame (chunkHeaderLen + (Fast.le32 frame 28).toUInt32.toNat) ≠
            (Crc32c.hashSlice frame 0 (chunkHeaderLen + (Fast.le32 frame 28).toUInt32.toNat)).toUInt64) :
    (decodeChunk frame).ok = false := by
  unfold decodeChunk
  by_cases hsz : frame.size < chunkMinLen
  · simp only [hsz, ↓reduceIte]; rfl
  · simp only [hsz, ↓reduceIte]
    cases hm : (Fast.le32 frame 0 != chunkMagic.toUInt64)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hv : (frame[4]! != chunkVersion)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hc : frame[5]! > codecZstd
        · simp only [hc, ↓reduceIte]; rfl
        · simp only [hc, ↓reduceIte]
          by_cases hrng : Fast.le64 frame 8 > Fast.le64 frame 16
          · simp only [hrng, ↓reduceIte]; rfl
          · simp only [hrng, ↓reduceIte]
            cases hlen : (chunkHeaderLen + (Fast.le32 frame 28).toUInt32.toNat + chunkFooterLen != frame.size)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hne : (Fast.le32 frame (chunkHeaderLen + (Fast.le32 frame 28).toUInt32.toNat) !=
                    (Crc32c.hashSlice frame 0 (chunkHeaderLen + (Fast.le32 frame 28).toUInt32.toNat)).toUInt64) = true :=
                bne_iff_ne.mpr hcrc
              simp only [hne, ↓reduceIte]; rfl
            · simp only [↓reduceIte]; rfl
      · simp only [↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl

/-- Soundness of `decodeChunk`: every accepted chunk frame satisfies magic, version, codec,
checkpoint range ordering, exact length framing, frame CRC-32C verification, AND logical payload
CRC-32C verification. -/
theorem decodeChunk_ok_sound (frame : ByteArray) (h : (decodeChunk frame).ok = true) :
    frame.size ≥ chunkMinLen ∧
    Fast.le32 frame 0 = chunkMagic.toUInt64 ∧
    frame[4]! = chunkVersion ∧
    (decodeChunk frame).header.codec ≤ codecZstd ∧
    (decodeChunk frame).header.firstSeq ≤ (decodeChunk frame).header.lastSeq ∧
    chunkHeaderLen + (decodeChunk frame).header.bodyLen.toNat + chunkFooterLen = frame.size ∧
    Fast.le32 frame (chunkHeaderLen + (decodeChunk frame).header.bodyLen.toNat) =
      (Crc32c.hashSlice frame 0 (chunkHeaderLen + (decodeChunk frame).header.bodyLen.toNat)).toUInt64 ∧
    Crc32c.hash (decodeChunk frame).payload = (decodeChunk frame).header.payloadCrc := by
  unfold decodeChunk at h ⊢
  by_cases hsz : frame.size < chunkMinLen
  · simp only [hsz, ↓reduceIte] at h; cases h
  · simp only [hsz, ↓reduceIte] at h ⊢
    cases hm : (Fast.le32 frame 0 != chunkMagic.toUInt64)
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hv : (frame[4]! != chunkVersion)
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hc : frame[5]! > codecZstd
        · simp only [hc, ↓reduceIte] at h; cases h
        · simp only [hc, ↓reduceIte] at h ⊢
          by_cases hrng : Fast.le64 frame 8 > Fast.le64 frame 16
          · simp only [hrng, ↓reduceIte] at h; cases h
          · simp only [hrng, ↓reduceIte] at h ⊢
            cases hlen : (chunkHeaderLen + (Fast.le32 frame 28).toUInt32.toNat + chunkFooterLen != frame.size)
            · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hcrc : (Fast.le32 frame (chunkHeaderLen + (Fast.le32 frame 28).toUInt32.toNat) !=
                    (Crc32c.hashSlice frame 0 (chunkHeaderLen + (Fast.le32 frame 28).toUInt32.toNat)).toUInt64)
              · simp only [hcrc, Bool.false_eq_true, ↓reduceIte] at h ⊢
                generalize hdb : decompressBody frame[5]! frame chunkHeaderLen
                  (Fast.le32 frame 28).toUInt32.toNat (Fast.le32 frame 24).toUInt32.toNat = decRes at h ⊢
                rcases decRes with ⟨okDec, errDec, payload⟩
                cases okDec
                · simp only [Bool.not_false, ↓reduceIte] at h; cases h
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hpcrc : (Crc32c.hash payload != (Fast.le32 frame 32).toUInt32)
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ⟨by omega,
                      by simpa using hm,
                      by simpa using hv,
                      Nat.not_lt.mp hc,
                      Nat.not_lt.mp hrng,
                      by simpa using hlen,
                      by simpa using hcrc,
                      by simpa using hpcrc⟩
                  · simp only [hpcrc, ↓reduceIte] at h; cases h
              · simp only [hcrc, ↓reduceIte] at h; cases h
            · simp only [hlen, ↓reduceIte] at h; cases h
      · simp only [hv, ↓reduceIte] at h; cases h
    · simp only [hm, ↓reduceIte] at h; cases h

/-- Full universal round-trip theorem for raw chunk framing: for ANY `segmentId`, ANY valid
checkpoint range `firstSeq ≤ lastSeq`, and ANY payload up to `maxLogicalChunkBytes`,
`decodeChunk (encodeChunk ... codecRaw payload)` succeeds and recovers `payload` and all metadata. -/
theorem encodeChunk_decodeChunk_raw_roundtrip (segId : UInt32) (firstSeq lastSeq : UInt64)
    (payload : ByteArray) (hrng : firstSeq ≤ lastSeq) (hsz : payload.size ≤ maxLogicalChunkBytes) :
    let res := decodeChunk (encodeChunk segId firstSeq lastSeq codecRaw payload)
    res.ok = true ∧
    res.payload = payload ∧
    res.header.segmentId = segId ∧
    res.header.firstSeq = firstSeq ∧
    res.header.lastSeq = lastSeq ∧
    res.header.codec = codecRaw := by
  have hlt32 : payload.size < 2 ^ 32 := by
    unfold maxLogicalChunkBytes at hsz; omega
  have hsz32 : payload.size.toUInt32.toNat = payload.size := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
  generalize hpc : Crc32c.hash payload = payCrc
  let hdr : ChunkHeader :=
    ⟨chunkVersion, codecRaw, 0, firstSeq, lastSeq,
      payload.size.toUInt32, payload.size.toUInt32, payCrc, segId⟩
  have hhdr_sz0 : (encodeChunkHeader hdr).size = 40 := encodeChunkHeader_size hdr
  have hfields0 := encodeChunkHeader_fields hdr
  generalize hhdrEq : encodeChunkHeader hdr = hdrBytes at hhdr_sz0 hfields0
  have hpref_sz : (hdrBytes ++ payload).size = 40 + payload.size := by
    rw [ByteArray.size_append, hhdr_sz0]
  generalize hfc : Crc32c.hash (hdrBytes ++ payload) = frameCrc
  have hframe_eq : encodeChunk segId firstSeq lastSeq codecRaw payload =
      Fast.push32 (hdrBytes ++ payload) frameCrc.toUInt64 := by
    unfold encodeChunk compressBody
    simp only [beq_self_eq_true, ↓reduceIte, hpc, hdr, hhdrEq, hfc]
  rw [hframe_eq]
  generalize hfr : Fast.push32 (hdrBytes ++ payload) frameCrc.toUInt64 = frame
  have hf_sz : frame.size = 44 + payload.size := by
    rw [← hfr, push32_size, hpref_sz]; omega
  have hget_frame : ∀ (k : Nat) (hk : k < frame.size),
      frame[k]'hk = (Fast.push32 (hdrBytes ++ payload) frameCrc.toUInt64)[k]'(hfr ▸ hk) := by
    intro k hk; cases hfr; rfl
  have hget_hdr : ∀ (k : Nat) (hk : k < 40), frame[k]! = hdrBytes[k]! := by
    intro k hk
    have h1 : k < (hdrBytes ++ payload).size := by omega
    have h2 : k < frame.size := by omega
    have hk' : k < hdrBytes.size := by omega
    rw [getElem!_pos frame k h2, getElem!_pos hdrBytes k hk', hget_frame k h2,
        get_push32_lt (hdrBytes ++ payload) _ k h1,
        byteArray_getElem_append_left hdrBytes payload k hk']
  have hf_le64_hdr : ∀ o, o + 8 ≤ 40 → Fast.le64 frame o = Fast.le64 hdrBytes o := by
    intro o ho
    rw [← hfr, fast_le64_push32_lt _ _ o (by omega),
        fast_le64_append_left _ _ o (by omega)]
  have hf_le32_hdr : ∀ o, o + 4 ≤ 40 → Fast.le32 frame o = Fast.le32 hdrBytes o := by
    intro o ho
    rw [← hfr, fast_le32_push32_lt _ _ o (by omega),
        fast_le32_append_left _ _ o (by omega)]
  have hf_magic : Fast.le32 frame 0 = chunkMagic.toUInt64 := by
    rw [hf_le32_hdr 0 (by decide)]; exact hfields0.1
  have hf_ver : frame[4]! = chunkVersion := by
    rw [hget_hdr 4 (by decide)]; exact hfields0.2.1
  have hf_codec : frame[5]! = codecRaw := by
    rw [hget_hdr 5 (by decide)]; exact hfields0.2.2.1
  have hf_first : Fast.le64 frame 8 = firstSeq := by
    rw [hf_le64_hdr 8 (by decide)]; exact hfields0.2.2.2.1
  have hf_last : Fast.le64 frame 16 = lastSeq := by
    rw [hf_le64_hdr 16 (by decide)]; exact hfields0.2.2.2.2.1
  have hf_log : Fast.le32 frame 24 = payload.size.toUInt32.toUInt64 := by
    rw [hf_le32_hdr 24 (by decide)]; exact hfields0.2.2.2.2.2.1
  have hf_body : Fast.le32 frame 28 = payload.size.toUInt32.toUInt64 := by
    rw [hf_le32_hdr 28 (by decide)]; exact hfields0.2.2.2.2.2.2.1
  have hf_pcrc : Fast.le32 frame 32 = payCrc.toUInt64 := by
    rw [hf_le32_hdr 32 (by decide)]; exact hfields0.2.2.2.2.2.2.2.1
  have hf_seg : Fast.le32 frame 36 = segId.toUInt64 := by
    rw [hf_le32_hdr 36 (by decide)]; exact hfields0.2.2.2.2.2.2.2.2
  have hf_fcrc : Fast.le32 frame (40 + payload.size) = (Crc32c.hashSlice frame 0 (40 + payload.size)).toUInt64 := by
    rw [← hpref_sz, ← hfr, fast_le32_push32_self _ frameCrc, crc32c_hashSlice_push32 _ _, hfc]
  have hf_extract : frame.extract 40 (40 + payload.size) = payload := by
    apply byteArray_ext_getElem (by rw [ByteArray.size_extract, hf_sz]; omega)
    intro i hi
    have hlt : i < payload.size := by rw [ByteArray.size_extract, hf_sz] at hi; omega
    have hfi : 40 + i < frame.size := by omega
    rw [byteArray_getElem_extract, hget_frame (40 + i) hfi,
        get_push32_lt _ _ (40 + i) (by rw [hpref_sz]; omega)]
    have h40 : 40 = hdrBytes.size := hhdr_sz0.symm
    simpa [h40] using byteArray_getElem_append_right hdrBytes payload i hlt
  dsimp only
  unfold decodeChunk
  have hmin : ¬ (44 + payload.size < chunkMinLen) := by unfold chunkMinLen chunkHeaderLen chunkFooterLen; omega
  have hnrng : ¬ firstSeq > lastSeq := Nat.not_lt.mpr hrng
  have hu32 : ∀ x : UInt32, x.toUInt64.toUInt32 = x := fun x => by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    change x.toUInt64.toNat % 2 ^ 32 = x.toNat
    rw [UInt32.toNat_toUInt64, Nat.mod_eq_of_lt hx]
  have hnotover : ¬ payload.size > maxLogicalChunkBytes := Nat.not_lt.mpr hsz
  simp only [hf_sz, hmin, ↓reduceIte, hf_magic, bne_self_eq_false, Bool.false_eq_true,
    hf_ver, hf_codec, show ¬ codecRaw > codecZstd by decide, hf_first, hf_last, hnrng,
    hf_log, hf_body, hf_pcrc, hf_seg, hu32, hsz32,
    chunkHeaderLen, chunkFooterLen,
    show 40 + payload.size + 4 = 44 + payload.size by omega,
    hf_fcrc, decompressBody, hnotover, beq_self_eq_true, hf_extract, hpc, Bool.not_true]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- The effective retention watermark never exceeds `headSeq`. -/
theorem effectiveWatermark_le_head (pol : RetentionPolicy) (headSeq : UInt64) :
    effectiveWatermark pol headSeq ≤ headSeq := by
  unfold effectiveWatermark
  generalize ha : (if headSeq > pol.retainCheckpoints then headSeq - pol.retainCheckpoints else 0) = ageFloor
  have hage : ageFloor ≤ headSeq := by
    rw [← ha]
    by_cases h : headSeq > pol.retainCheckpoints
    · simp only [h, ↓reduceIte]
      have hgt : pol.retainCheckpoints.toNat < headSeq.toNat := h
      change (headSeq - pol.retainCheckpoints).toNat ≤ headSeq.toNat
      rw [UInt64.toNat_sub_of_le headSeq pol.retainCheckpoints (Nat.le_of_lt hgt)]
      omega
    · simp only [h, ↓reduceIte]
      exact Nat.zero_le _
  cases pol.pinnedMinSeq with
  | none => exact hage
  | some pin =>
    dsimp only
    by_cases hlt : pin < ageFloor
    · simp only [hlt, ↓reduceIte]
      exact Nat.le_trans (Nat.le_of_lt hlt) hage
    · simp only [hlt, ↓reduceIte]
      exact hage

/-- Pin safety: whenever a reader pins `pinnedMinSeq = some pin`, the effective pruning watermark
is strictly bounded by `pin` (`effectiveWatermark ≤ pin`), so no checkpoint `≥ pin` is prunable. -/
theorem effectiveWatermark_le_pinned (pol : RetentionPolicy) (headSeq pin : UInt64)
    (hpin : pol.pinnedMinSeq = some pin) :
    effectiveWatermark pol headSeq ≤ pin := by
  unfold effectiveWatermark
  rw [hpin]
  generalize (if headSeq > pol.retainCheckpoints then headSeq - pol.retainCheckpoints else 0) = ageFloor
  dsimp only
  by_cases hlt : pin < ageFloor
  · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
  · simp only [hlt, ↓reduceIte]; exact Nat.not_lt.mp hlt

/-- Every prunable segment is sealed, unpinned, and ends strictly below `watermark`. -/
theorem segCanPrune_implies_safe (wm : UInt64) (seg : SegmentMeta)
    (h : segCanPrune wm seg = true) :
    seg.sealed = true ∧ seg.pinned = false ∧ seg.lastSeq < wm := by
  unfold segCanPrune at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Segment conservation and safety of `--age-out` planning:
1. `prunable.size + retained.size = segs.size` (no segment is ever dropped),
2. EVERY segment in `plan.prunable` is sealed, unpinned, and has `lastSeq < plan.watermark`,
3. EVERY protected segment in `segs` (unsealed, pinned, or `lastSeq ≥ plan.watermark`) is
   GUARANTEED present in `plan.retained`! -/
theorem planAgeOut_safety_and_conservation (pol : RetentionPolicy) (headSeq : UInt64)
    (segs : Array SegmentMeta) :
    let plan := planAgeOut pol headSeq segs
    plan.watermark = effectiveWatermark pol headSeq ∧
    plan.prunable.size + plan.retained.size = segs.size ∧
    (∀ j (hj : j < plan.prunable.size),
      (plan.prunable[j]'hj).sealed = true ∧
      (plan.prunable[j]'hj).pinned = false ∧
      (plan.prunable[j]'hj).lastSeq < plan.watermark) ∧
    (∀ i (hi : i < segs.size),
      ((segs[i]'hi).sealed = false ∨ (segs[i]'hi).pinned = true ∨ (segs[i]'hi).lastSeq ≥ plan.watermark) →
      ∃ (j : Nat) (hj : j < plan.retained.size), plan.retained[j]'hj = segs[i]'hi) := by
  dsimp only
  unfold planAgeOut
  simp only [Id.run, pure, bind]
  generalize hwm : effectiveWatermark pol headSeq = wm
  refine ⟨trivial, ?_⟩
  let P : Nat → (Array SegmentMeta × Array SegmentMeta × Array HoleRange × UInt64) → Prop :=
    fun k st =>
      let (pr, rt, _, _) := st
      pr.size + rt.size = k ∧
      (∀ j (hj : j < pr.size),
        (pr[j]'hj).sealed = true ∧ (pr[j]'hj).pinned = false ∧ (pr[j]'hj).lastSeq < wm) ∧
      (∀ i (hi : i < k) (his : i < segs.size),
        ((segs[i]'his).sealed = false ∨ (segs[i]'his).pinned = true ∨ (segs[i]'his).lastSeq ≥ wm) →
        ∃ (j : Nat) (hj : j < rt.size), rt[j]'hj = segs[i]'his)
  have hinv : P segs.size (forIn (m := Id) [:segs.size] (#[], #[], #[], (0 : UInt64)) fun i __s =>
      if ((pol.maxPrunePerPass == 0 || decide (__s.1.size < pol.maxPrunePerPass)) && segCanPrune wm segs[i]!) = true then
        ForInStep.yield (__s.1.push segs[i]!, __s.2.1,
          __s.2.2.1.push { segmentId := segs[i]!.segmentId, firstSeq := segs[i]!.firstSeq,
                           lastSeq := segs[i]!.lastSeq, reclaimBytes := segs[i]!.sizeBytes },
          __s.2.2.2 + segs[i]!.sizeBytes)
      else
        ForInStep.yield (__s.1, __s.2.1.push segs[i]!, __s.2.2.1, __s.2.2.2)) := by
    apply range_forIn_inv segs.size (#[], #[], #[], (0 : UInt64)) _ P (P segs.size)
      ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      (by
        intro i st hi ⟨hsz, hpr, hrt⟩
        rcases st with ⟨pr, rt, hl, rb⟩
        dsimp only at hsz hpr hrt ⊢
        have hiseg : segs[i]! = segs[i]'hi := getElem!_pos segs i hi
        cases hcond : ((pol.maxPrunePerPass == 0 || decide (pr.size < pol.maxPrunePerPass)) && segCanPrune wm segs[i]!)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨by rw [Array.size_push]; omega, hpr, ?_⟩
          intro idx hidx hidxs hprot
          by_cases hlt : idx < i
          · obtain ⟨j, hj, heq⟩ := hrt idx hlt hidxs hprot
            exact ⟨j, by rw [Array.size_push]; omega, by rw [Array.getElem_push_lt hj]; exact heq⟩
          · have heq : idx = i := by omega
            subst heq
            exact ⟨rt.size, by rw [Array.size_push]; omega, by rw [Array.getElem_push_eq, hiseg]⟩
        · simp only [↓reduceIte]
          have hcan : segCanPrune wm (segs[i]'hi) = true := by
            rw [← hiseg]; exact (Bool.and_eq_true _ _ |>.mp hcond).2
          have hsafe := segCanPrune_implies_safe wm (segs[i]'hi) hcan
          refine ⟨by rw [Array.size_push]; omega, ?_, ?_⟩
          · intro j hj
            rw [Array.size_push] at hj
            by_cases hlt : j < pr.size
            · rw [Array.getElem_push_lt hlt]; exact hpr j hlt
            · have hjeq : j = pr.size := by omega
              subst hjeq
              rw [Array.getElem_push_eq, hiseg]
              exact hsafe
          · intro idx hidx hidxs hprot
            by_cases hlt : idx < i
            · exact hrt idx hlt hidxs hprot
            · have heq : idx = i := by omega
              subst heq
              rcases hprot with h1 | h2 | h3
              · rw [hsafe.1] at h1; cases h1
              · rw [hsafe.2.1] at h2; cases h2
              · exact absurd hsafe.2.2 (Nat.not_lt.mpr h3))
      (fun _ h => h)
  exact ⟨hinv.1, hinv.2.1, fun i hi hp => hinv.2.2 i hi hi hp⟩

/-- Corollary: when `pol.pinnedMinSeq = some pin`, NO segment in `(planAgeOut ...).prunable`
contains any checkpoint `≥ pin` (`seg.lastSeq < pin`). -/
theorem planAgeOut_respects_pin (pol : RetentionPolicy) (headSeq pin : UInt64)
    (segs : Array SegmentMeta) (hpin : pol.pinnedMinSeq = some pin) :
    ∀ j (hj : j < (planAgeOut pol headSeq segs).prunable.size),
      ((planAgeOut pol headSeq segs).prunable[j]'hj).lastSeq < pin := by
  have hs := planAgeOut_safety_and_conservation pol headSeq segs
  have hle := effectiveWatermark_le_pinned pol headSeq pin hpin
  intro j hj
  have hlt := (hs.2.2.1 j hj).2.2
  rw [hs.1] at hlt
  exact Nat.lt_of_lt_of_le hlt hle

/-- `applyAgeOut` preserves the exact watermark and retained segment array computed by `planAgeOut`. -/
theorem applyAgeOut_preserves_retained (pol : RetentionPolicy) (headSeq : UInt64)
    (segs : Array SegmentMeta) (cache : ChunkCache) :
    (applyAgeOut pol headSeq segs cache).watermark = effectiveWatermark pol headSeq ∧
    (applyAgeOut pol headSeq segs cache).retained = (planAgeOut pol headSeq segs).retained := by
  unfold applyAgeOut
  simp only [Id.run, pure, bind]
  exact ⟨(planAgeOut_safety_and_conservation pol headSeq segs).1, trivial⟩

-- ------------------------------------------------------------------
-- Live Segment Reclaim Hardening Proofs (Deepwave v0.3.0 / `6c90edc8`)
-- ------------------------------------------------------------------

/-- **Universal Round-Trip of `encodeRelocSlot` / `decodeRelocSlot`:**
for EVERY `(seed, epoch, off : UInt64)`, encoding a 32-byte `index/<e>.rlc` slot and decoding
it with the matching `(seed, epoch)` recovers exact `some off` (and produces an exact 32-byte slot). -/
theorem decodeRelocSlot_encodeRelocSlot_roundtrip (seed epoch off : UInt64) :
    (encodeRelocSlot seed epoch off).size = 32 ∧
    decodeRelocSlot seed epoch (encodeRelocSlot seed epoch off) = some off := by
  let sum := relocMarkChecksum seed epoch off
  let b0 := ByteArray.emptyWithCapacity relocSlotSize
  let b1 := Fast.push64 b0 relocMagic
  let b2 := Fast.push64 b1 epoch
  let b3 := Fast.push64 b2 off
  let b4 := Fast.push64 b3 sum
  have s0 : b0.size = 0 := rfl
  have s1 : b1.size = 8 := by simp [b1, push64_size, s0]
  have s2 : b2.size = 16 := by simp [b2, push64_size, s1]
  have s3 : b3.size = 24 := by simp [b3, push64_size, s2]
  have s4 : b4.size = 32 := by simp [b4, push64_size, s3]
  have hEnc : encodeRelocSlot seed epoch off = b4 := rfl
  have hMagic : Fast.le64 b4 0 = relocMagic := by
    rw [fast_le64_push64_lt b3 sum 0 (by omega),
        fast_le64_push64_lt b2 off 0 (by omega),
        fast_le64_push64_lt b1 epoch 0 (by omega), ← s0]
    exact fast_le64_push64_self b0 relocMagic
  have hEpoch : Fast.le64 b4 8 = epoch := by
    rw [fast_le64_push64_lt b3 sum 8 (by omega),
        fast_le64_push64_lt b2 off 8 (by omega), ← s1]
    exact fast_le64_push64_self b1 epoch
  have hOff : Fast.le64 b4 16 = off := by
    rw [fast_le64_push64_lt b3 sum 16 (by omega), ← s2]
    exact fast_le64_push64_self b2 off
  have hSum : Fast.le64 b4 24 = sum := by
    rw [← s3]
    exact fast_le64_push64_self b3 sum
  refine ⟨by rw [hEnc, s4], ?_⟩
  rw [hEnc]
  unfold decodeRelocSlot
  have hnotlt : ¬ (b4.size < relocSlotSize) := by rw [s4]; decide
  simp [hnotlt, hMagic, hEpoch, hOff, hSum, sum]

/-- Writing a ping-pong mark to slot `f.nextSlot % 2` leaves the opposite slot bit-for-bit
untouched and alternates `nextSlot` (`0 → 1`, `1 → 0`). -/
theorem writePingPong_preserves_opposite_slot (f : RelocMarkFile) (seed epoch off : UInt64) :
    (f.nextSlot % 2 = 0 →
      (f.writePingPong seed epoch off).slot1 = f.slot1 ∧
      (f.writePingPong seed epoch off).nextSlot = 1 ∧
      decodeRelocSlot seed epoch (f.writePingPong seed epoch off).slot0 = some off) ∧
    (f.nextSlot % 2 = 1 →
      (f.writePingPong seed epoch off).slot0 = f.slot0 ∧
      (f.writePingPong seed epoch off).nextSlot = 0 ∧
      decodeRelocSlot seed epoch (f.writePingPong seed epoch off).slot1 = some off) := by
  have hrt := (decodeRelocSlot_encodeRelocSlot_roundtrip seed epoch off).2
  constructor
  · intro h0
    unfold RelocMarkFile.writePingPong
    simp [h0, hrt]
  · intro h1
    unfold RelocMarkFile.writePingPong
    simp [h1, hrt]

/-- **Double-Buffered Ping-Pong `.rlc` Crash Safety (`zui` `6c90edc8`):**
If a valid reclaim mark `offPrev` is already committed in the inactive slot, then crashing
mid-write into the active slot with ANY arbitrary torn/corrupted bytes `tornBytes : ByteArray`
NEVER loses the reclaim mark (`readHighestMark` is ALWAYS `some`), and whenever `tornBytes`
fails slot validation, `readHighestMark` recovers the EXACT prior offset `offPrev` with
`nextSlot` pointing back to the torn slot! -/
theorem relocMark_crash_safety (f : RelocMarkFile) (seed epoch offPrev : UInt64)
    (tornBytes : ByteArray) :
    (decodeRelocSlot seed epoch f.slot1 = some offPrev →
      ((f.corruptSlot 0 tornBytes).readHighestMark seed epoch).isSome = true ∧
      (decodeRelocSlot seed epoch tornBytes = none →
        (f.corruptSlot 0 tornBytes).readHighestMark seed epoch = some ⟨offPrev, 0⟩)) ∧
    (decodeRelocSlot seed epoch f.slot0 = some offPrev →
      ((f.corruptSlot 1 tornBytes).readHighestMark seed epoch).isSome = true ∧
      (decodeRelocSlot seed epoch tornBytes = none →
        (f.corruptSlot 1 tornBytes).readHighestMark seed epoch = some ⟨offPrev, 1⟩)) := by
  constructor
  · intro h1
    unfold RelocMarkFile.corruptSlot RelocMarkFile.readHighestMark
    simp only [Nat.zero_mod, beq_self_eq_true, ↓reduceIte, h1]
    constructor
    · cases h0 : decodeRelocSlot seed epoch tornBytes with
      | none => rfl
      | some o0 => by_cases hge : offPrev ≥ o0 <;> simp [hge]
    · intro hbad; simp [hbad]
  · intro h0
    unfold RelocMarkFile.corruptSlot RelocMarkFile.readHighestMark
    simp only [show (1 % 2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, h0]
    constructor
    · cases h1 : decodeRelocSlot seed epoch tornBytes with
      | none => rfl
      | some o1 => by_cases hge : o1 ≥ offPrev <;> simp [hge]
    · intro hbad; simp [hbad]

/-- When both slots hold intact marks `off0` and `off1`, `readHighestMark` picks the maximum
offset and sets `nextSlot` to the opposite (stale) slot so the next write never overwrites
the highest committed mark! -/
theorem relocMark_readHighestMark_picks_max (f : RelocMarkFile) (seed epoch off0 off1 : UInt64)
    (h0 : decodeRelocSlot seed epoch f.slot0 = some off0)
    (h1 : decodeRelocSlot seed epoch f.slot1 = some off1) :
    (off1 ≥ off0 → f.readHighestMark seed epoch = some ⟨off1, 0⟩) ∧
    (¬ (off1 ≥ off0) → f.readHighestMark seed epoch = some ⟨off0, 1⟩) := by
  unfold RelocMarkFile.readHighestMark
  rw [h0, h1]
  constructor
  · intro hge; simp [hge]
  · intro hlt; simp [hlt]

/-- **Sparse Segment Cleaning `resume_e` Safety (`zui` `6c90edc8`):**
`countStepSelect` NEVER selects a segment owned by active reclaim (`rl.activeEpoch`) OR
waiting to resume after restart (`rl.resumeEpoch` when `cfg.reclaim = true`), preventing
normal sparse cleaning from stealing partially reclaimed segments while object-window links
still reference them! -/
theorem countStepSelect_never_picks_active_or_resume (cfg : RelocConfig) (rl : RelocState)
    (aged : Array AgedSegInfo) (idx : Nat)
    (h : countStepSelect cfg rl aged = some idx) :
    ∃ (hi : idx < aged.size),
      rl.activeEpoch ≠ some (aged[idx]'hi).epoch ∧
      (cfg.reclaim = true → rl.resumeEpoch ≠ some (aged[idx]'hi).epoch) := by
  unfold countStepSelect at h
  simp only [Id.run, pure, bind] at h
  let P : Nat → (Option Nat × UInt64) → Prop := fun k st =>
    ∀ j, st.1 = some j → ∃ (hj : j < aged.size),
      segProtectedByReclaim cfg rl (aged[j]'hj).epoch = false
  have hinv : P aged.size (forIn (m := Id) [0:aged.size] ((none : Option Nat), (0xFFFFFFFFFFFFFFFF : UInt64))
      fun i (__s : Option Nat × UInt64) =>
        let seg := aged[i]!
        if segProtectedByReclaim cfg rl seg.epoch = true then
          ForInStep.yield __s
        else
          let sz := if seg.sizeBytes > 0 then seg.sizeBytes else 1
          let liveB := seg.liveCount * cfg.cleanRecordBytes
          let ppm := (liveB * 1000000) / sz
          if ppm <= cfg.cleanMaxLivePpm && ppm < __s.2 then
            ForInStep.yield (some i, ppm)
          else
            ForInStep.yield __s) := by
    apply range_forIn_inv aged.size ((none : Option Nat), (0xFFFFFFFFFFFFFFFF : UInt64)) _ P (P aged.size)
      (fun _ hnone => by cases hnone)
      (by
        intro i st hi hP
        by_cases hprot : segProtectedByReclaim cfg rl aged[i]!.epoch = true
        · simp only [hprot, ↓reduceIte]
          exact hP
        · simp only [hprot]
          by_cases hpick : (((aged[i]!.liveCount * cfg.cleanRecordBytes) * 1000000) /
              (if aged[i]!.sizeBytes > 0 then aged[i]!.sizeBytes else 1) ≤ cfg.cleanMaxLivePpm &&
              ((aged[i]!.liveCount * cfg.cleanRecordBytes) * 1000000) /
              (if aged[i]!.sizeBytes > 0 then aged[i]!.sizeBytes else 1) < st.2) = true
          · simp only [hpick, ↓reduceIte]
            intro j hj
            injection hj with hji
            subst hji
            refine ⟨hi, ?_⟩
            have hget : aged[i]! = aged[i]'hi := getElem!_pos aged i hi
            rw [← hget]
            exact Bool.eq_false_iff.mpr hprot
          · simp only [hpick, Bool.false_eq_true, ↓reduceIte]
            exact hP)
      (fun _ hp => hp)
  obtain ⟨hi, hnotProt⟩ := hinv idx h
  refine ⟨hi, ?_, ?_⟩
  · intro heq
    unfold segProtectedByReclaim optU64Is at hnotProt
    rw [heq] at hnotProt
    simp at hnotProt
  · intro hrec heq
    unfold segProtectedByReclaim optU64Is at hnotProt
    rw [hrec, heq] at hnotProt
    simp at hnotProt

/-- **`relocPunchStep` Durability & Immediate RCU Poll (`zui` `6c90edc8`):**
1. Never punches an un-flushed stretch (`flushedLiveSeq < stretchFlushSeq → did = false`).
2. Whenever a punch succeeds (`did = true`), it advances `off := stretchEnd`, writes an intact
   ping-pong `.rlc` mark for `stretchEnd`, flips `markSlot`, clears `rcuPendingFrames = 0`,
   and increments `rcuPolls = rl.rcuPolls + 1` immediately! -/
theorem relocPunchStep_durability_and_rcu_poll (rl : RelocState) (mf : RelocMarkFile)
    (seed stretchEnd flushedLiveSeq stretchFlushSeq : UInt64) :
    (flushedLiveSeq < stretchFlushSeq →
      (relocPunchStep rl mf seed stretchEnd flushedLiveSeq stretchFlushSeq).1 = false) ∧
    (∀ e, rl.activeEpoch = some e → stretchEnd > rl.off → flushedLiveSeq ≥ stretchFlushSeq →
      let (did, rl', mf') := relocPunchStep rl mf seed stretchEnd flushedLiveSeq stretchFlushSeq
      did = true ∧
      rl'.off = stretchEnd ∧
      rl'.rcuPendingFrames = 0 ∧
      rl'.rcuPolls = rl.rcuPolls + 1 ∧
      rl'.markSlot = mf'.nextSlot ∧
      (mf'.readHighestMark seed e).isSome = true) := by
  constructor
  · intro hlt
    unfold relocPunchStep
    cases rl.activeEpoch with
    | none => rfl
    | some e =>
      have hcond : (decide (stretchEnd ≤ rl.off) || decide (flushedLiveSeq < stretchFlushSeq)) = true := by
        simp [hlt]
      simp [hcond]
  · intro e hact hgt hfl
    unfold relocPunchStep RelocState.rcuPoll
    rw [hact]
    have hnotle : ¬ (stretchEnd ≤ rl.off) := fun h =>
      Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp h) (UInt64.lt_iff_toNat_lt.mp hgt)
    have hnotlt : ¬ (flushedLiveSeq < stretchFlushSeq) := fun h =>
      Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp hfl) (UInt64.lt_iff_toNat_lt.mp h)
    simp only [hnotle, hnotlt, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_⟩
    have hrt := (decodeRelocSlot_encodeRelocSlot_roundtrip seed e stretchEnd).2
    unfold RelocMarkFile.writePingPong RelocMarkFile.readHighestMark
    by_cases hmod : (rl.markSlot % 2) % 2 = 0
    · simp only [hmod, beq_self_eq_true, ↓reduceIte, hrt]
      cases decodeRelocSlot seed e mf.slot1 with
      | none => rfl
      | some o1 => by_cases hge : o1 ≥ stretchEnd <;> simp [hge]
    · simp only [show ((rl.markSlot % 2) % 2 == 0) = false by exact beq_false_of_ne hmod,
        Bool.false_eq_true, ↓reduceIte, hrt]
      cases decodeRelocSlot seed e mf.slot0 with
      | none => rfl
      | some o0 => by_cases hge : stretchEnd ≥ o0 <;> simp [hge]

/-- **Segment Deletion Gate Safety:** `relocCanDelete` NEVER authorizes deleting an aged segment
while object-window links still point into it (`objWindowLinked = true`) or before the sweep
has finished (`doneEpoch = none`). -/
theorem relocCanDelete_safety (rl : RelocState) (seg : AgedSegInfo)
    (h : relocCanDelete rl seg = true) :
    rl.activeEpoch = some seg.epoch ∧
    rl.doneEpoch.isSome = true ∧
    seg.objWindowLinked = false := by
  unfold relocCanDelete at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨?_, h.1.2, h.2⟩
  cases ha : rl.activeEpoch with
  | none => rw [ha] at h; exact Bool.noConfusion h.1.1
  | some e =>
    rw [ha] at h
    have heq : e = seg.epoch := beq_iff_eq.mp h.1.1
    rw [heq]

end StoreChunkProofs

-- ============================================================================
-- Section 2: Sui.LsmIndex — Byte Order, Bloom Filter, Merge, Tombstone & Lookup
-- ============================================================================

section LsmIndexProofs
open Sui.LsmIndex

private theorem bytesCmp_range_cases (a b : ByteArray) :
    let n := if a.size < b.size then a.size else b.size
    (∃ (k : Nat) (hka : k < a.size) (hkb : k < b.size),
      (∀ j (hja : j < a.size) (hjb : j < b.size), j < k → a[j]'hja = b[j]'hjb) ∧
      ((a[k]'hka < b[k]'hkb ∧ bytesCmp a b = 0) ∨ (b[k]'hkb < a[k]'hka ∧ bytesCmp a b = 2))) ∨
    ((∀ j (hja : j < a.size) (hjb : j < b.size), j < n → a[j]'hja = b[j]'hjb) ∧
      ((a.size < b.size ∧ bytesCmp a b = 0) ∨
       (a.size > b.size ∧ bytesCmp a b = 2) ∨
       (a.size = b.size ∧ bytesCmp a b = 1))) := by
  dsimp only
  generalize hn : (if a.size < b.size then a.size else b.size) = n
  have hna : n ≤ a.size := by rw [← hn]; split <;> omega
  have hnb : n ≤ b.size := by rw [← hn]; split <;> omega
  unfold bytesCmp
  simp only [Id.run, pure, bind, hn]
  let Q : (Option UInt8 × Unit) → Prop := fun r =>
    (∃ (k : Nat) (hka : k < a.size) (hkb : k < b.size),
      (∀ j (hja : j < a.size) (hjb : j < b.size), j < k → a[j]'hja = b[j]'hjb) ∧
      ((a[k]'hka < b[k]'hkb ∧ r.1 = some 0) ∨ (b[k]'hkb < a[k]'hka ∧ r.1 = some 2))) ∨
    (r.1 = none ∧ ∀ j (hja : j < a.size) (hjb : j < b.size), j < n → a[j]'hja = b[j]'hjb)
  have hinv : Q (forIn (m := Id) [:n] ((none : Option UInt8), ()) fun i (__s : Option UInt8 × Unit) =>
      if a[i]! < b[i]! then ForInStep.done (some 0, ())
      else if a[i]! > b[i]! then ForInStep.done (some 2, ())
      else ForInStep.yield (none, ())) := by
    apply range_forIn_inv n ((none : Option UInt8), ()) _
      (fun k r => r.1 = none ∧ ∀ j (hja : j < a.size) (hjb : j < b.size), j < k → a[j]'hja = b[j]'hjb)
      Q
      ⟨rfl, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (by
        intro i r hi ⟨_, heq⟩
        have hia : i < a.size := Nat.lt_of_lt_of_le hi hna
        have hib : i < b.size := Nat.lt_of_lt_of_le hi hnb
        rw [getElem!_pos a i hia, getElem!_pos b i hib]
        by_cases hlt : a[i]'hia < b[i]'hib
        · simp only [hlt, ↓reduceIte]
          exact Or.inl ⟨i, hia, hib, heq, Or.inl ⟨hlt, rfl⟩⟩
        · by_cases hgt : a[i]'hia > b[i]'hib
          · simp only [hlt, hgt, ↓reduceIte]
            exact Or.inl ⟨i, hia, hib, heq, Or.inr ⟨hgt, rfl⟩⟩
          · simp only [hlt, hgt, ↓reduceIte]
            refine ⟨trivial, fun j hja hjb hj => ?_⟩
            by_cases hji : j < i
            · exact heq j hja hjb hji
            · have hjEq : j = i := by omega
              subst hjEq
              apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              have h1 : ¬ (a[j]'hja).toBitVec.toNat < (b[j]'hjb).toBitVec.toNat := hlt
              have h2 : ¬ (b[j]'hjb).toBitVec.toNat < (a[j]'hja).toBitVec.toNat := hgt
              omega)
      (fun r ⟨hr, heq⟩ => Or.inr ⟨hr, heq⟩)
  rcases hinv with ⟨k, hka, hkb, heq, ⟨hlt, h1⟩ | ⟨hgt, h2⟩⟩ | ⟨hnone, heq⟩
  · exact Or.inl ⟨k, hka, hkb, heq, Or.inl ⟨hlt, by rw [h1]⟩⟩
  · exact Or.inl ⟨k, hka, hkb, heq, Or.inr ⟨hgt, by rw [h2]⟩⟩
  · right
    refine ⟨heq, ?_⟩
    rw [hnone]
    by_cases hlt : a.size < b.size
    · exact Or.inl ⟨hlt, by simp [hlt]⟩
    · by_cases hgt : a.size > b.size
      · exact Or.inr (Or.inl ⟨hgt, by simp [hlt, hgt]⟩)
      · exact Or.inr (Or.inr ⟨by omega, by simp [hlt, hgt]⟩)

theorem bytesCmp_eq_one_iff (a b : ByteArray) : bytesCmp a b = 1 ↔ a = b := by
  constructor
  · intro h
    rcases bytesCmp_range_cases a b with ⟨_, _, _, _, ⟨_, h0⟩ | ⟨_, h2⟩⟩ | ⟨heq, ⟨_, h0⟩ | ⟨_, h2⟩ | ⟨hsz, _⟩⟩
    · rw [h0] at h; cases h
    · rw [h2] at h; cases h
    · rw [h0] at h; cases h
    · rw [h2] at h; cases h
    · apply byteArray_ext_getElem hsz
      intro i hi
      have hib : i < b.size := hsz ▸ hi
      exact heq i hi hib (by simp [hsz]; exact hib)
  · intro h; subst h
    rcases bytesCmp_range_cases a a with ⟨k, hka, _, _, ⟨hlt, _⟩ | ⟨hgt, _⟩⟩ | ⟨_, ⟨hlt, _⟩ | ⟨hgt, _⟩ | ⟨_, h1⟩⟩
    · exact absurd hlt (Nat.lt_irrefl _)
    · exact absurd hgt (Nat.lt_irrefl _)
    · exact absurd hlt (Nat.lt_irrefl _)
    · exact absurd hgt (Nat.lt_irrefl _)
    · exact h1

theorem bytesCmp_trichotomy (a b : ByteArray) :
    bytesCmp a b = 0 ∨ bytesCmp a b = 1 ∨ bytesCmp a b = 2 := by
  rcases bytesCmp_range_cases a b with ⟨_, _, _, _, ⟨_, h0⟩ | ⟨_, h2⟩⟩ | ⟨_, ⟨_, h0⟩ | ⟨_, h2⟩ | ⟨_, h1⟩⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inr h2)
  · exact Or.inl h0
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h1)

theorem bytesCmp_antisym (a b : ByteArray) : bytesCmp a b = 0 ↔ bytesCmp b a = 2 := by
  have fwd : ∀ x y, bytesCmp x y = 0 → bytesCmp y x = 2 := by
    intro x y hxy
    rcases bytesCmp_range_cases x y with ⟨k, hkx, hky, heq, ⟨hlt, _⟩ | ⟨_, h2⟩⟩ | ⟨heq, ⟨hsz, _⟩ | ⟨_, h2⟩ | ⟨_, h1⟩⟩
    · rcases bytesCmp_range_cases y x with ⟨m, hmy, hmx, heq2, ⟨hlt2, _⟩ | ⟨_, hr2⟩⟩ | ⟨heq2, ⟨hsz2, _⟩ | ⟨_, hr2⟩ | ⟨hsz2, _⟩⟩
      · by_cases hkm : k < m
        · have := heq2 k hky hkx hkm; rw [this] at hlt; exact absurd hlt (Nat.lt_irrefl _)
        · by_cases hmk : m < k
          · have := heq m hmx hmy hmk; rw [this] at hlt2; exact absurd hlt2 (Nat.lt_irrefl _)
          · have : m = k := by omega
            subst this; exact absurd (Nat.lt_trans hlt hlt2) (Nat.lt_irrefl _)
      · exact hr2
      · have : y[k]'hky = x[k]'hkx := heq2 k hky hkx (by split <;> omega)
        rw [this] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · exact hr2
      · have : y[k]'hky = x[k]'hkx := heq2 k hky hkx (by split <;> omega)
        rw [this] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    · rw [h2] at hxy; cases hxy
    · rcases bytesCmp_range_cases y x with ⟨m, hmy, hmx, _, ⟨hlt2, _⟩ | ⟨_, hr2⟩⟩ | ⟨_, ⟨hsz2, _⟩ | ⟨_, hr2⟩ | ⟨hsz2, _⟩⟩
      · have : x[m]'hmx = y[m]'hmy := heq m hmx hmy (by simp [hsz]; exact hmx)
        rw [this] at hlt2; exact absurd hlt2 (Nat.lt_irrefl _)
      · exact hr2
      · omega
      · exact hr2
      · omega
    · rw [h2] at hxy; cases hxy
    · rw [h1] at hxy; cases hxy
  have bwd : ∀ x y, bytesCmp x y = 2 → bytesCmp y x = 0 := by
    intro x y hxy
    rcases bytesCmp_trichotomy y x with h0 | h1 | h2
    · exact h0
    · have := (bytesCmp_eq_one_iff y x).mp h1; subst this
      have := (bytesCmp_eq_one_iff y y).mpr rfl; rw [this] at hxy; cases hxy
    · rcases bytesCmp_range_cases x y with ⟨k, hkx, hky, heq, ⟨_, h0⟩ | ⟨hgt, _⟩⟩ | ⟨heq, ⟨_, h0⟩ | ⟨hsz, _⟩ | ⟨_, h1⟩⟩
      · rw [h0] at hxy; cases hxy
      · rcases bytesCmp_range_cases y x with ⟨m, hmy, hmx, heq2, ⟨_, h0'⟩ | ⟨hgt2, _⟩⟩ | ⟨heq2, ⟨_, h0'⟩ | ⟨hsz2, _⟩ | ⟨_, h1'⟩⟩
        · rw [h0'] at h2; cases h2
        · by_cases hkm : k < m
          · have := heq2 k hky hkx hkm; rw [this] at hgt; exact absurd hgt (Nat.lt_irrefl _)
          · by_cases hmk : m < k
            · have := heq m hmx hmy hmk; rw [this] at hgt2; exact absurd hgt2 (Nat.lt_irrefl _)
            · have : m = k := by omega
              subst this; exact absurd (Nat.lt_trans hgt hgt2) (Nat.lt_irrefl _)
        · rw [h0'] at h2; cases h2
        · have := heq2 k hky hkx (by split <;> omega); rw [this] at hgt; exact absurd hgt (Nat.lt_irrefl _)
        · rw [h1'] at h2; cases h2
      · rw [h0] at hxy; cases hxy
      · rcases bytesCmp_range_cases y x with ⟨m, hmy, hmx, _, ⟨_, h0'⟩ | ⟨hgt2, _⟩⟩ | ⟨_, ⟨_, h0'⟩ | ⟨hsz2, _⟩ | ⟨_, h1'⟩⟩
        · rw [h0'] at h2; cases h2
        · have := heq m hmx hmy (by split <;> omega); rw [this] at hgt2; exact absurd hgt2 (Nat.lt_irrefl _)
        · rw [h0'] at h2; cases h2
        · omega
        · rw [h1'] at h2; cases h2
      · rw [h1] at hxy; cases hxy
  exact ⟨fwd a b, bwd b a⟩

theorem bytesLt_irrefl (a : ByteArray) : bytesLt a a = false := by
  unfold bytesLt
  rw [(bytesCmp_eq_one_iff a a).mpr rfl]
  rfl

theorem bytesLt_trans {a b c : ByteArray} (hab : bytesLt a b = true) (hbc : bytesLt b c = true) :
    bytesLt a c = true := by
  unfold bytesLt at hab hbc ⊢
  simp only [beq_iff_eq] at hab hbc ⊢
  have char_lt : ∀ x y, bytesCmp x y = 0 →
      (∃ (k : Nat) (hkx : k < x.size) (hky : k < y.size),
        (∀ j (hjx : j < x.size) (hjy : j < y.size), j < k → x[j]'hjx = y[j]'hjy) ∧
        x[k]'hkx < y[k]'hky) ∨
      (x.size < y.size ∧ ∀ j (hjx : j < x.size) (hjy : j < y.size), x[j]'hjx = y[j]'hjy) := by
    intro x y h
    rcases bytesCmp_range_cases x y with ⟨k, hkx, hky, heq, ⟨hlt, _⟩ | ⟨_, h2⟩⟩ | ⟨heq, ⟨hsz, _⟩ | ⟨_, h2⟩ | ⟨_, h1⟩⟩
    · exact Or.inl ⟨k, hkx, hky, heq, hlt⟩
    · rw [h2] at h; cases h
    · exact Or.inr ⟨hsz, fun j hjx hjy => heq j hjx hjy (by simp [hsz]; exact hjx)⟩
    · rw [h2] at h; cases h
    · rw [h1] at h; cases h
  have mk_lt : ∀ x y,
      ((∃ (k : Nat) (hkx : k < x.size) (hky : k < y.size),
        (∀ j (hjx : j < x.size) (hjy : j < y.size), j < k → x[j]'hjx = y[j]'hjy) ∧
        x[k]'hkx < y[k]'hky) ∨
       (x.size < y.size ∧ ∀ j (hjx : j < x.size) (hjy : j < y.size), x[j]'hjx = y[j]'hjy)) →
      bytesCmp x y = 0 := by
    intro x y h
    rcases bytesCmp_range_cases x y with ⟨m, hmx, hmy, heq2, ⟨_, h0⟩ | ⟨hgt2, _⟩⟩ | ⟨heq2, ⟨_, h0⟩ | ⟨hsz2, _⟩ | ⟨hsz2, _⟩⟩
    · exact h0
    · rcases h with ⟨k, hkx, hky, heq, hlt⟩ | ⟨hsz, heq⟩
      · by_cases hkm : k < m
        · have := heq2 k hkx hky hkm; rw [this] at hlt; exact absurd hlt (Nat.lt_irrefl _)
        · by_cases hmk : m < k
          · have := heq m hmx hmy hmk; rw [this] at hgt2; exact absurd hgt2 (Nat.lt_irrefl _)
          · have hmkEq : m = k := by omega
            subst hmkEq
            exact absurd (Nat.lt_trans hlt hgt2) (Nat.lt_irrefl _)
      · have := heq m hmx hmy; rw [this] at hgt2; exact absurd hgt2 (Nat.lt_irrefl _)
    · exact h0
    · rcases h with ⟨k, hkx, hky, _, hlt⟩ | ⟨hsz, _⟩
      · have := heq2 k hkx hky (by split <;> omega); rw [this] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · omega
    · rcases h with ⟨k, hkx, hky, _, hlt⟩ | ⟨hsz, _⟩
      · have := heq2 k hkx hky (by split <;> omega); rw [this] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · omega
  apply mk_lt a c
  rcases char_lt a b hab with ⟨k1, hka, hkb, heq1, hlt1⟩ | ⟨hsz1, heq1⟩
  · rcases char_lt b c hbc with ⟨k2, hkb2, hkc, heq2, hlt2⟩ | ⟨hsz2, heq2⟩
    · by_cases h12 : k1 < k2
      · left
        have hkc1 : k1 < c.size := Nat.lt_trans h12 hkc
        refine ⟨k1, hka, hkc1, ?_, ?_⟩
        · intro j hja hjc hj
          have hjb : j < b.size := Nat.lt_trans hj hkb
          rw [heq1 j hja hjb hj, heq2 j hjb hjc (Nat.lt_trans hj h12)]
        · rw [← heq2 k1 hkb hkc1 h12]; exact hlt1
      · by_cases h21 : k2 < k1
        · left
          have hka2 : k2 < a.size := Nat.lt_trans h21 hka
          refine ⟨k2, hka2, hkc, ?_, ?_⟩
          · intro j hja hjc hj
            have hjb : j < b.size := Nat.lt_trans hj hkb2
            rw [heq1 j hja hjb (Nat.lt_trans hj h21), heq2 j hjb hjc hj]
          · rw [heq1 k2 hka2 hkb2 h21]; exact hlt2
        · have heqk : k1 = k2 := by omega
          subst heqk
          left
          refine ⟨k1, hka, hkc, ?_, Nat.lt_trans hlt1 hlt2⟩
          intro j hja hjc hj
          have hjb : j < b.size := Nat.lt_trans hj hkb
          rw [heq1 j hja hjb hj, heq2 j hjb hjc hj]
    · left
      have hkc1 : k1 < c.size := Nat.lt_trans hkb hsz2
      refine ⟨k1, hka, hkc1, ?_, ?_⟩
      · intro j hja hjc hj
        have hjb : j < b.size := Nat.lt_trans hj hkb
        rw [heq1 j hja hjb hj, heq2 j hjb hjc]
      · rw [← heq2 k1 hkb hkc1]; exact hlt1
  · rcases char_lt b c hbc with ⟨k2, hkb2, hkc, heq2, hlt2⟩ | ⟨hsz2, heq2⟩
    · by_cases hka : k2 < a.size
      · left
        refine ⟨k2, hka, hkc, ?_, ?_⟩
        · intro j hja hjc hj
          have hjb : j < b.size := Nat.lt_trans hja hsz1
          rw [heq1 j hja hjb, heq2 j hjb hjc hj]
        · rw [heq1 k2 hka hkb2]; exact hlt2
      · right
        refine ⟨Nat.lt_of_le_of_lt (Nat.not_lt.mp hka) hkc, ?_⟩
        intro j hja hjc
        have hjb : j < b.size := Nat.lt_trans hja hsz1
        rw [heq1 j hja hjb, heq2 j hjb hjc (Nat.lt_of_lt_of_le hja (Nat.not_lt.mp hka))]
    · right
      refine ⟨Nat.lt_trans hsz1 hsz2, ?_⟩
      intro j hja hjc
      have hjb : j < b.size := Nat.lt_trans hja hsz1
      rw [heq1 j hja hjb, heq2 j hjb hjc]

-- ---- Bloom Filter Zero False-Negatives & Monotonicity ----

theorem setBitAt_size (bits : ByteArray) (pos : Nat) :
    (setBitAt bits pos).size = bits.size := by
  unfold setBitAt
  by_cases h : pos / 8 < bits.size
  · simp [h]
  · simp [h]

private theorem u8_or_and_self (x : UInt8) (m : UInt8) (hm : m ≠ 0) :
    ((x ||| m) &&& m) ≠ 0 := by
  intro heq
  apply hm
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have h1 : ((x ||| m) &&& m).toNat = 0 := congrArg UInt8.toNat heq
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun n => Nat.testBit n k) h1
  simp only [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or,
    Nat.zero_testBit] at hk ⊢
  change m.toNat.testBit k = (0 : Nat).testBit k
  rw [Nat.zero_testBit]
  cases hmk : m.toNat.testBit k with
  | false => rfl
  | true => simp [hmk] at hk

private theorem u8_or_and_mono (x m1 m2 : UInt8) (h : (x &&& m2) ≠ 0) :
    ((x ||| m1) &&& m2) ≠ 0 := by
  intro heq
  apply h
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have h1 : ((x ||| m1) &&& m2).toNat = 0 := congrArg UInt8.toNat heq
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun n => Nat.testBit n k) h1
  simp only [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or,
    Nat.zero_testBit] at hk ⊢
  cases hxk : x.toNat.testBit k <;> cases hm2 : m2.toNat.testBit k <;> simp_all

private theorem shift_one_u8_ne_zero (r : Nat) (hr : r < 8) :
    ((1 : UInt8) <<< r.toUInt8) ≠ 0 := by
  have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem testBitAt_setBitAt_self (bits : ByteArray) (pos : Nat) (h : pos < bits.size * 8) :
    testBitAt (setBitAt bits pos) pos = true := by
  have hbi : pos / 8 < bits.size := by omega
  unfold testBitAt setBitAt
  simp only [hbi, ↓reduceIte, byteArray_size_setBang]
  rw [getElem!_pos _ (pos / 8) (by rw [byteArray_size_setBang]; exact hbi),
      byteArray_getElem_setBang_eq bits (pos / 8) _ hbi]
  exact bne_iff_ne.mpr (u8_or_and_self _ _ (shift_one_u8_ne_zero (pos % 8) (Nat.mod_lt _ (by decide))))

theorem testBitAt_setBitAt_mono (bits : ByteArray) (p q : Nat)
    (hq : testBitAt bits q = true) :
    testBitAt (setBitAt bits p) q = true := by
  unfold testBitAt at hq ⊢
  by_cases hqi : q / 8 < bits.size
  · simp only [hqi, ↓reduceIte] at hq
    have hqi2 : q / 8 < (setBitAt bits p).size := by rw [setBitAt_size]; exact hqi
    simp only [hqi2, ↓reduceIte]
    unfold setBitAt
    by_cases hpi : p / 8 < bits.size
    · simp only [hpi, ↓reduceIte]
      rw [getElem!_pos _ (q / 8) (by rw [byteArray_size_setBang]; exact hqi)]
      by_cases heq : p / 8 = q / 8
      · rw [heq, byteArray_getElem_setBang_eq bits (q / 8) _ hqi]
        exact bne_iff_ne.mpr (u8_or_and_mono _ _ _ (bne_iff_ne.mp hq))
      · rw [byteArray_getElem_setBang_ne bits (p / 8) (q / 8) _ hqi heq,
            ← getElem!_pos bits (q / 8) hqi]
        exact hq
    · simp only [hpi, ↓reduceIte]; exact hq
  · simp [hqi] at hq

/-- Inserting any key preserves the Bloom filter's byte length and hash count. -/
theorem bloom_insert_meta (bf : BloomFilter) (key : ByteArray) :
    (bf.insert key).bits.size = bf.bits.size ∧ (bf.insert key).numHashes = bf.numHashes := by
  unfold BloomFilter.insert
  simp only [Id.run, pure, bind]
  by_cases h0 : (bf.bits.size == 0) = true
  · simp [h0]
  · simp only [h0]
    refine ⟨?_, rfl⟩
    exact range_forIn_yield_inv bf.numHashes bf.bits
      (fun p bits => setBitAt bits (bloomBitPos (bf.bits.size * 8) key p))
      (fun _ bits => bits.size = bf.bits.size)
      rfl (fun _ bits _ ih => by rw [setBitAt_size, ih])

private theorem range_forIn_all_true_none (n : Nat) (pred : Nat → Bool)
    (hall : ∀ p, p < n → pred p = true) :
    (forIn (m := Id) [0:n] ((none : Option Bool), ()) fun p _ =>
      if (!pred p) = true then ForInStep.done (some false, ())
      else ForInStep.yield (none, ())).1 = none := by
  apply range_forIn_inv n ((none : Option Bool), ()) _
    (fun _ s => s.1 = none) (fun s => s.1 = none) rfl
    (by
      intro p _ hp _
      simp only [hall p hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
    (fun _ hs => hs)

private theorem range_forIn_exists_false_some (n : Nat) (pred : Nat → Bool)
    (p : Nat) (hp : p < n) (hf : pred p = false) :
    (forIn (m := Id) [0:n] ((none : Option Bool), ()) fun q _ =>
      if (!pred q) = true then ForInStep.done (some false, ())
      else ForInStep.yield (none, ())).1 = some false := by
  apply range_forIn_inv n ((none : Option Bool), ()) _
    (fun idx s => s.1 = none ∧ idx ≤ p) (fun s => s.1 = some false)
    ⟨rfl, Nat.zero_le p⟩
    (by
      intro q _ hq ⟨_, hle⟩
      by_cases hqp : q = p
      · subst hqp; simp only [hf, Bool.not_false, ↓reduceIte]
      · cases htq : pred q
        · simp only [Bool.not_false, ↓reduceIte]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, by omega⟩)
    (fun _ ⟨_, hle⟩ => by omega)

/-- Bloom filter `mayContain` helper: characterizes `mayContain` via universal probe test. -/
private theorem bloom_mayContain_of_all_probes (bf : BloomFilter) (key : ByteArray)
    (hpos : bf.bits.size ≠ 0)
    (hall : ∀ p, p < bf.numHashes → testBitAt bf.bits (bloomBitPos (bf.bits.size * 8) key p) = true) :
    bf.mayContain key = true := by
  have h0f : (bf.bits.size == 0) = false := beq_false_of_ne hpos
  unfold BloomFilter.mayContain
  simp only [Id.run, pure, bind, h0f, Bool.false_eq_true, ↓reduceIte]
  rw [range_forIn_all_true_none bf.numHashes
    (fun p => testBitAt bf.bits (bloomBitPos (bf.bits.size * 8) key p)) hall]

private theorem bloom_all_probes_of_mayContain (bf : BloomFilter) (key : ByteArray)
    (h : bf.mayContain key = true) :
    bf.bits.size ≠ 0 ∧ ∀ p, p < bf.numHashes → testBitAt bf.bits (bloomBitPos (bf.bits.size * 8) key p) = true := by
  have hpos : bf.bits.size ≠ 0 := by
    intro hz; unfold BloomFilter.mayContain at h; simp [hz] at h
  refine ⟨hpos, ?_⟩
  have h0f : (bf.bits.size == 0) = false := beq_false_of_ne hpos
  unfold BloomFilter.mayContain at h
  simp only [Id.run, pure, bind, h0f, Bool.false_eq_true, ↓reduceIte] at h
  intro p hp
  cases htb : testBitAt bf.bits (bloomBitPos (bf.bits.size * 8) key p) with
  | true => rfl
  | false =>
    exfalso
    rw [range_forIn_exists_false_some bf.numHashes
      (fun q => testBitAt bf.bits (bloomBitPos (bf.bits.size * 8) key q)) p hp htb] at h
    cases h

/-- Bloom filter monotonicity: inserting any additional key `k2` never clears any bit of `bf`,
so every previously matching key `k1` still satisfies `mayContain k1 = true`. -/
theorem bloom_insert_mayContain_mono (bf : BloomFilter) (k1 k2 : ByteArray)
    (h : bf.mayContain k1 = true) :
    (bf.insert k2).mayContain k1 = true := by
  obtain ⟨hbits_pos, hbits_all⟩ := bloom_all_probes_of_mayContain bf k1 h
  have h0f : (bf.bits.size == 0) = false := beq_false_of_ne hbits_pos
  have hmono_bits : ∀ pos, testBitAt bf.bits pos = true → testBitAt (bf.insert k2).bits pos = true := by
    intro pos hpos
    unfold BloomFilter.insert
    simp only [Id.run, pure, bind, h0f, Bool.false_eq_true, ↓reduceIte]
    exact range_forIn_yield_inv bf.numHashes bf.bits
      (fun p bits => setBitAt bits (bloomBitPos (bf.bits.size * 8) k2 p))
      (fun _ bits => testBitAt bits pos = true)
      hpos (fun _ bits _ ih => testBitAt_setBitAt_mono bits _ pos ih)
  have hmeta := bloom_insert_meta bf k2
  apply bloom_mayContain_of_all_probes (bf.insert k2) k1 (by rw [hmeta.1]; exact hbits_pos)
  intro p hp
  rw [hmeta.1]
  rw [hmeta.2] at hp
  exact hmono_bits _ (hbits_all p hp)

/-- **Bloom Filter Zero False-Negatives**: for ANY non-empty Bloom filter (`bf.bits.size > 0`),
ANY `numHashes`, and ANY `key`, inserting `key` guarantees `(bf.insert key).mayContain key = true`. -/
theorem bloom_insert_mayContain_self (bf : BloomFilter) (key : ByteArray)
    (hpos : bf.bits.size > 0) :
    (bf.insert key).mayContain key = true := by
  have hne : bf.bits.size ≠ 0 := Nat.ne_of_gt hpos
  have h0f : (bf.bits.size == 0) = false := beq_false_of_ne hne
  have hnumBits_pos : bf.bits.size * 8 > 0 := by omega
  have hmeta := bloom_insert_meta bf key
  apply bloom_mayContain_of_all_probes (bf.insert key) key (by rw [hmeta.1]; exact hne)
  intro p hp
  rw [hmeta.1]
  rw [hmeta.2] at hp
  unfold BloomFilter.insert
  simp only [Id.run, pure, bind, h0f, Bool.false_eq_true, ↓reduceIte]
  have hinv := range_forIn_yield_inv bf.numHashes bf.bits
    (fun q bits => setBitAt bits (bloomBitPos (bf.bits.size * 8) key q))
    (fun idx bits => bits.size = bf.bits.size ∧
      (p < idx → testBitAt bits (bloomBitPos (bf.bits.size * 8) key p) = true))
    ⟨rfl, fun hlt => absurd hlt (Nat.not_lt_zero _)⟩
    (by
      intro q bits _ ⟨hsz, hprev⟩
      refine ⟨by rw [setBitAt_size, hsz], ?_⟩
      intro hlt
      by_cases hqp : p < q
      · exact testBitAt_setBitAt_mono bits _ _ (hprev hqp)
      · have heq : q = p := by omega
        subst heq
        apply testBitAt_setBitAt_self
        rw [hsz]
        exact Nat.mod_lt _ hnumBits_pos)
  exact hinv.2 hp

-- ---- Sorted LSM Key Ordering, Compaction, Tombstone Dominance & Lookup ----

/-- Strict key-sorted invariant for LSM memtables and SSTables. -/
def KeysStrictlySorted (arr : Array LsmEntry) : Prop :=
  ∀ i j (hi : i < arr.size) (hj : j < arr.size), i < j →
    bytesLt (arr[i]'hi).key (arr[j]'hj).key = true

private theorem keysStrictlySorted_push {arr : Array LsmEntry} {e : LsmEntry}
    (hs : KeysStrictlySorted arr)
    (hlast : ∀ (h : arr.size > 0), bytesLt (arr[arr.size - 1]'(by omega)).key e.key = true) :
    KeysStrictlySorted (arr.push e) := by
  intro i j hi hj hij
  rw [Array.size_push] at hi hj
  by_cases hjlt : j < arr.size
  · have hilt : i < arr.size := Nat.lt_trans hij hjlt
    rw [Array.getElem_push_lt hilt, Array.getElem_push_lt hjlt]
    exact hs i j hilt hjlt hij
  · have hjeq : j = arr.size := by omega
    subst hjeq
    have hilt : i < arr.size := by omega
    rw [Array.getElem_push_lt hilt, Array.getElem_push_eq]
    have hpos : arr.size > 0 := by omega
    by_cases hlasti : i = arr.size - 1
    · subst hlasti; exact hlast hpos
    · exact bytesLt_trans (hs i (arr.size - 1) hilt (by omega) (by omega)) (hlast hpos)

/-- `pickWinner` always keeps the entry with the highest sequence number (and `newer` on ties). -/
theorem pickWinner_newest_seq (a b : LsmEntry) :
    (pickWinner a b).seq ≥ a.seq ∧ (pickWinner a b).seq ≥ b.seq ∧
    (a.seq ≥ b.seq → pickWinner a b = a) := by
  unfold pickWinner
  by_cases h : a.seq ≥ b.seq
  · simp [h]
  · have hlt : a.seq < b.seq := Nat.lt_of_not_ge h
    have hle : a.seq ≤ b.seq := Nat.le_of_lt hlt
    simp [h, hle]

/-- Tombstone dominance in `pickWinner`: a newer tombstone always beats an older live entry. -/
theorem pickWinner_tombstone_dominates (newer older : LsmEntry)
    (hdel : newer.deleted = true) (hseq : newer.seq ≥ older.seq) :
    (pickWinner newer older).deleted = true := by
  unfold pickWinner
  simp [hseq, hdel]

/-- Bottom-level compaction (`dropTombstones = true`) eliminates EVERY tombstone from the output. -/
theorem mergeSorted_dropTombstones_all_live (newer older : Array LsmEntry) :
    ∀ k (hk : k < (mergeSorted newer older true).size),
      ((mergeSorted newer older true)[k]'hk).deleted = false := by
  unfold mergeSorted
  simp only [Id.run, pure, bind]
  let AllLive : Array LsmEntry → Prop :=
    fun arr => ∀ k (hk : k < arr.size), (arr[k]'hk).deleted = false
  have hpush_live : ∀ (out : Array LsmEntry) (e : LsmEntry),
      AllLive out → e.deleted = false → AllLive (out.push e) := by
    intro out e hall hd k hk
    have hk' : k < out.size + 1 := by simpa [Array.size_push] using hk
    by_cases hlt : k < out.size
    · rw [Array.getElem_push_lt hlt]; exact hall k hlt
    · have hkeq : k = out.size := by omega
      subst hkeq; rw [Array.getElem_push_eq]; exact hd
  refine range_forIn_inv (newer.size + older.size)
    (Array.emptyWithCapacity (newer.size + older.size), 0, 0) _
    (fun _ (st : Array LsmEntry × Nat × Nat) => AllLive st.1)
    (fun (st : Array LsmEntry × Nat × Nat) => AllLive st.1)
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) ?_ (fun _ h => h)
  intro _ st _ hall
  rcases st with ⟨out, i, j⟩
  dsimp only
  cases hboth : (decide (i ≥ newer.size) && decide (j ≥ older.size))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi1 : i ≥ newer.size
    · simp only [hi1, ↓reduceIte]
      cases hd : older[j]!.deleted
      · simp only [Bool.and_false, Bool.not_false, ↓reduceIte]; exact hpush_live out older[j]! hall hd
      · simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hall
    · simp only [hi1, ↓reduceIte]
      by_cases hj1 : j ≥ older.size
      · simp only [hj1, ↓reduceIte]
        cases hd : newer[i]!.deleted
        · simp only [Bool.and_false, Bool.not_false, ↓reduceIte]; exact hpush_live out newer[i]! hall hd
        · simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hall
      · simp only [hj1, ↓reduceIte]
        cases hc0 : (bytesCmp newer[i]!.key older[j]!.key == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hc2 : (bytesCmp newer[i]!.key older[j]!.key == 2)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hd : (pickWinner newer[i]! older[j]!).deleted
            · simp only [Bool.and_false, Bool.not_false, ↓reduceIte]
              exact hpush_live out (pickWinner newer[i]! older[j]!) hall hd
            · simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hall
          · simp only [↓reduceIte]
            cases hd : older[j]!.deleted
            · simp only [Bool.and_false, Bool.not_false, ↓reduceIte]; exact hpush_live out older[j]! hall hd
            · simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hall
        · simp only [↓reduceIte]
          cases hd : newer[i]!.deleted
          · simp only [Bool.and_false, Bool.not_false, ↓reduceIte]; exact hpush_live out newer[i]! hall hd
          · simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hall
  · simp only [↓reduceIte]; exact hall

/-- **Sorted Merge Key-Ordering Theorem**: merging ANY two strictly key-sorted arrays `newer` and
`older` (with or without tombstone dropping) ALWAYS produces a strictly key-sorted array! -/
theorem mergeSorted_preserves_sorted (newer older : Array LsmEntry) (dropTombstones : Bool)
    (hn : KeysStrictlySorted newer) (ho : KeysStrictlySorted older) :
    KeysStrictlySorted (mergeSorted newer older dropTombstones) := by
  unfold mergeSorted
  simp only [Id.run, pure, bind]
  let Inv : (Array LsmEntry × Nat × Nat) → Prop := fun st =>
    let (out, i, j) := st
    KeysStrictlySorted out ∧
    (∀ (hpos : out.size > 0) (hi : i < newer.size),
      bytesLt (out[out.size - 1]'(by omega)).key (newer[i]'hi).key = true) ∧
    (∀ (hpos : out.size > 0) (hj : j < older.size),
      bytesLt (out[out.size - 1]'(by omega)).key (older[j]'hj).key = true)
  have hstep_take : ∀ (out : Array LsmEntry) (e : LsmEntry) (i' j' : Nat),
      KeysStrictlySorted out →
      (∀ (hpos : out.size > 0), bytesLt (out[out.size - 1]'(by omega)).key e.key = true) →
      (∀ (hi' : i' < newer.size), bytesLt e.key (newer[i']'hi').key = true) →
      (∀ (hj' : j' < older.size), bytesLt e.key (older[j']'hj').key = true) →
      Inv (out.push e, i', j') := by
    intro out e i' j' hso hlast hi' hj'
    refine ⟨keysStrictlySorted_push hso hlast, ?_, ?_⟩
    · intro hpos hi
      have heq : (out.push e).size - 1 = out.size := by rw [Array.size_push]; omega
      simp only [heq, Array.getElem_push_eq]; exact hi' hi
    · intro hpos hj
      have heq : (out.push e).size - 1 = out.size := by rw [Array.size_push]; omega
      simp only [heq, Array.getElem_push_eq]; exact hj' hj
  have hstep_skip : ∀ (out : Array LsmEntry) (e : LsmEntry) (i' j' : Nat),
      KeysStrictlySorted out →
      (∀ (hpos : out.size > 0), bytesLt (out[out.size - 1]'(by omega)).key e.key = true) →
      (∀ (hi' : i' < newer.size), bytesLt e.key (newer[i']'hi').key = true) →
      (∀ (hj' : j' < older.size), bytesLt e.key (older[j']'hj').key = true) →
      Inv (out, i', j') := by
    intro out e i' j' hso hlast hi' hj'
    exact ⟨hso,
      fun hpos hi => bytesLt_trans (hlast hpos) (hi' hi),
      fun hpos hj => bytesLt_trans (hlast hpos) (hj' hj)⟩
  refine range_forIn_inv (newer.size + older.size)
    (Array.emptyWithCapacity (newer.size + older.size), 0, 0) _
    (fun _ st => Inv st)
    (fun st => KeysStrictlySorted st.1)
    ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _),
     fun hpos => absurd hpos (Nat.not_lt_zero _),
     fun hpos => absurd hpos (Nat.not_lt_zero _)⟩ ?_ (fun _ h => h.1)
  intro _ st _ ⟨hso, hli, hlj⟩
  rcases st with ⟨out, i, j⟩
  dsimp only
  cases hboth : (decide (i ≥ newer.size) && decide (j ≥ older.size))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi1 : i ≥ newer.size
    · have hjlt : j < older.size := by
        simp only [hi1, decide_true, Bool.true_and, decide_eq_false_iff_not] at hboth; omega
      simp only [hi1, ↓reduceIte, getElem!_pos older j hjlt]
      cases hkeep : (!(dropTombstones && (older[j]'hjlt).deleted))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hstep_skip out (older[j]'hjlt) i (j + 1) hso (fun hpos => hlj hpos hjlt)
          (fun hi' => absurd hi' (by omega)) (fun hj' => ho j (j + 1) hjlt hj' (Nat.lt_succ_self j))
      · simp only [↓reduceIte]
        exact hstep_take out (older[j]'hjlt) i (j + 1) hso (fun hpos => hlj hpos hjlt)
          (fun hi' => absurd hi' (by omega)) (fun hj' => ho j (j + 1) hjlt hj' (Nat.lt_succ_self j))
    · have hilt : i < newer.size := Nat.lt_of_not_ge hi1
      simp only [hi1, ↓reduceIte]
      by_cases hj1 : j ≥ older.size
      · simp only [hj1, ↓reduceIte, getElem!_pos newer i hilt]
        cases hkeep : (!(dropTombstones && (newer[i]'hilt).deleted))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hstep_skip out (newer[i]'hilt) (i + 1) j hso (fun hpos => hli hpos hilt)
            (fun hi' => hn i (i + 1) hilt hi' (Nat.lt_succ_self i)) (fun hj' => absurd hj' (by omega))
        · simp only [↓reduceIte]
          exact hstep_take out (newer[i]'hilt) (i + 1) j hso (fun hpos => hli hpos hilt)
            (fun hi' => hn i (i + 1) hilt hi' (Nat.lt_succ_self i)) (fun hj' => absurd hj' (by omega))
      · have hjlt : j < older.size := Nat.lt_of_not_ge hj1
        simp only [hj1, ↓reduceIte, getElem!_pos newer i hilt, getElem!_pos older j hjlt]
        cases hc0 : (bytesCmp (newer[i]'hilt).key (older[j]'hjlt).key == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hc2 : (bytesCmp (newer[i]'hilt).key (older[j]'hjlt).key == 2)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hc1 : bytesCmp (newer[i]'hilt).key (older[j]'hjlt).key = 1 := by
              rcases bytesCmp_trichotomy (newer[i]'hilt).key (older[j]'hjlt).key with h | h | h
              · simp [h] at hc0
              · exact h
              · simp [h] at hc2
            have hkeq : (newer[i]'hilt).key = (older[j]'hjlt).key := (bytesCmp_eq_one_iff _ _).mp hc1
            have hwkey : (pickWinner (newer[i]'hilt) (older[j]'hjlt)).key = (newer[i]'hilt).key := by
              unfold pickWinner
              by_cases hseq : (newer[i]'hilt).seq ≥ (older[j]'hjlt).seq
              · simp [hseq]
              · simp [hseq, hkeq]
            cases hkeep : (!(dropTombstones && (pickWinner (newer[i]'hilt) (older[j]'hjlt)).deleted))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hstep_skip out (pickWinner (newer[i]'hilt) (older[j]'hjlt)) (i + 1) (j + 1) hso
                (fun hpos => by rw [hwkey]; exact hli hpos hilt)
                (fun hi' => by rw [hwkey]; exact hn i (i + 1) hilt hi' (Nat.lt_succ_self i))
                (fun hj' => by rw [hwkey, hkeq]; exact ho j (j + 1) hjlt hj' (Nat.lt_succ_self j))
            · simp only [↓reduceIte]
              exact hstep_take out (pickWinner (newer[i]'hilt) (older[j]'hjlt)) (i + 1) (j + 1) hso
                (fun hpos => by rw [hwkey]; exact hli hpos hilt)
                (fun hi' => by rw [hwkey]; exact hn i (i + 1) hilt hi' (Nat.lt_succ_self i))
                (fun hj' => by rw [hwkey, hkeq]; exact ho j (j + 1) hjlt hj' (Nat.lt_succ_self j))
          · simp only [↓reduceIte]
            have hltba : bytesLt (older[j]'hjlt).key (newer[i]'hilt).key = true := by
              unfold bytesLt; rw [beq_iff_eq]
              exact (bytesCmp_antisym _ _).mpr (beq_iff_eq.mp hc2)
            cases hkeep : (!(dropTombstones && (older[j]'hjlt).deleted))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hstep_skip out (older[j]'hjlt) i (j + 1) hso (fun hpos => hlj hpos hjlt)
                (fun _ => hltba) (fun hj' => ho j (j + 1) hjlt hj' (Nat.lt_succ_self j))
            · simp only [↓reduceIte]
              exact hstep_take out (older[j]'hjlt) i (j + 1) hso (fun hpos => hlj hpos hjlt)
                (fun _ => hltba) (fun hj' => ho j (j + 1) hjlt hj' (Nat.lt_succ_self j))
        · simp only [↓reduceIte]
          have hltab : bytesLt (newer[i]'hilt).key (older[j]'hjlt).key = true := hc0
          cases hkeep : (!(dropTombstones && (newer[i]'hilt).deleted))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hstep_skip out (newer[i]'hilt) (i + 1) j hso (fun hpos => hli hpos hilt)
              (fun hi' => hn i (i + 1) hilt hi' (Nat.lt_succ_self i)) (fun _ => hltab)
          · simp only [↓reduceIte]
            exact hstep_take out (newer[i]'hilt) (i + 1) j hso (fun hpos => hli hpos hilt)
              (fun hi' => hn i (i + 1) hilt hi' (Nat.lt_succ_self i)) (fun _ => hltab)
  · simp only [↓reduceIte]; exact hso

/-- Newest-version memtable dominance: if a key exists in `st.mem`, `st.getEntry` returns that
exact memtable entry without falling through to older L0/L1 SSTables. -/
theorem lsm_getEntry_mem_dominates (st : LsmState) (key : ByteArray) (e : LsmEntry)
    (h : st.mem.find key = some e) :
    st.getEntry key = some e := by
  unfold LsmState.getEntry
  simp [h]

/-- Tombstone lookup soundness: if the newest entry for `key` is a tombstone, `st.get key = none`. -/
theorem lsm_get_tombstone_returns_none (st : LsmState) (key : ByteArray) (e : LsmEntry)
    (he : st.getEntry key = some e) (hdel : e.deleted = true) :
    st.get key = none := by
  unfold LsmState.get
  simp [he, hdel]

private theorem lsm_flushMem_wm (s : LsmState) :
    s.flushMem.hasWatermark = s.hasWatermark ∧ s.flushMem.watermark = s.watermark := by
  unfold LsmState.flushMem
  by_cases h : (s.mem.entries.size == 0) = true <;> simp [h]

private theorem lsm_compact_wm (s : LsmState) :
    s.compact.hasWatermark = s.hasWatermark ∧ s.compact.watermark = s.watermark := by
  unfold LsmState.compact
  simp only [Id.run, pure, bind]
  by_cases h : (s.l0.size == 0) = true <;> simp [h]

/-- Atomic checkpoint watermark monotonicity: `commitCheckpoint` never regresses `watermark`. -/
theorem lsm_commitCheckpoint_monotonic (st : LsmState) (cpSeq : UInt64)
    (h : st.hasWatermark = true) :
    (st.commitCheckpoint cpSeq).hasWatermark = true ∧
    (st.commitCheckpoint cpSeq).watermark ≥ st.watermark := by
  unfold LsmState.commitCheckpoint
  let newWm := if !st.hasWatermark || cpSeq > st.watermark then cpSeq else st.watermark
  let st1 : LsmState := { st with hasWatermark := true, watermark := newWm }
  let st2 : LsmState := if st1.mem.entries.size >= st1.memLimit then st1.flushMem else st1
  have h1 : st1.hasWatermark = true := rfl
  have h1w : st1.watermark ≥ st.watermark := by
    change (if !st.hasWatermark || cpSeq > st.watermark then cpSeq else st.watermark) ≥ st.watermark
    simp only [h, Bool.not_true, Bool.false_or]
    by_cases hgt : cpSeq > st.watermark
    · simp only [hgt, decide_true, ↓reduceIte]; exact Nat.le_of_lt hgt
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
  have h2 : st2.hasWatermark = st1.hasWatermark ∧ st2.watermark = st1.watermark := by
    dsimp only [st2]
    by_cases hf : st1.mem.entries.size ≥ st1.memLimit
    · simp only [hf, ↓reduceIte]; exact lsm_flushMem_wm st1
    · simp only [hf, ↓reduceIte]; exact ⟨trivial, trivial⟩
  change (if st2.l0.size >= st2.l0Limit then st2.compact else st2).hasWatermark = true ∧
         (if st2.l0.size >= st2.l0Limit then st2.compact else st2).watermark ≥ st.watermark
  by_cases hc : st2.l0.size ≥ st2.l0Limit
  · simp only [hc, ↓reduceIte, (lsm_compact_wm st2).1, (lsm_compact_wm st2).2, h2.1, h2.2]
    exact ⟨h1, h1w⟩
  · simp only [hc, ↓reduceIte, h2.1, h2.2]
    exact ⟨h1, h1w⟩

end LsmIndexProofs

-- ============================================================================
-- Section 3: Sui.HistoryIndex — Deduplication, Monotonicity & Pagination Bounds
-- ============================================================================

section HistoryIndexProofs
open Sui.HistoryIndex

/-- Predicate: posting IDs in `arr` are strictly increasing (hence deduplicated and monotonic). -/
def PostingsStrictlySorted (arr : Array UInt64) : Prop :=
  ∀ i j (hi : i < arr.size) (hj : j < arr.size), i < j → arr[i]'hi < arr[j]'hj

/-- Strict monotonicity implies zero duplicate entries in a posting list. -/
theorem postingsStrictlySorted_no_dups (arr : Array UInt64) (hs : PostingsStrictlySorted arr)
    (i j : Nat) (hi : i < arr.size) (hj : j < arr.size) (hne : i ≠ j) :
    arr[i]'hi ≠ arr[j]'hj := by
  intro heq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h := hs i j hi hj hlt
    rw [heq] at h
    exact Nat.lt_irrefl _ h
  · have h := hs j i hj hi hgt
    rw [heq] at h
    exact Nat.lt_irrefl _ h

private theorem postingsStrictlySorted_push (arr : Array UInt64) (x : UInt64)
    (hs : PostingsStrictlySorted arr)
    (hlast : ∀ (h : arr.size > 0), arr[arr.size - 1]'(by omega) < x) :
    PostingsStrictlySorted (arr.push x) := by
  intro i j hi hj hij
  rw [Array.size_push] at hi hj
  by_cases hjlt : j < arr.size
  · have hilt : i < arr.size := Nat.lt_trans hij hjlt
    rw [Array.getElem_push_lt hilt, Array.getElem_push_lt hjlt]
    exact hs i j hilt hjlt hij
  · have hjeq : j = arr.size := by omega
    subst hjeq
    have hilt : i < arr.size := by omega
    rw [Array.getElem_push_lt hilt, Array.getElem_push_eq]
    have hpos : arr.size > 0 := by omega
    by_cases hlasti : i = arr.size - 1
    · subst hlasti; exact hlast hpos
    · exact Nat.lt_trans (hs i (arr.size - 1) hilt (by omega) (by omega)) (hlast hpos)

/-- Exact invertibility of packed `(txSeq, eventIdx)` event IDs for `txSeq < 2^48` and `eventIdx < 2^16`. -/
theorem packEventId_roundtrip (txSeq : UInt64) (eventIdx : UInt32)
    (htx : txSeq.toNat < 2 ^ 48) (hev : eventIdx.toNat < 2 ^ 16) :
    eventTxSeq (packEventId txSeq eventIdx) = txSeq ∧
    eventIdxOf (packEventId txSeq eventIdx) = eventIdx := by
  have hshl_lt : txSeq.toNat * 2 ^ 16 < 2 ^ 64 := by
    have h1 : txSeq.toNat * 2 ^ 16 < 2 ^ 48 * 2 ^ 16 :=
      Nat.mul_lt_mul_of_pos_right htx (by decide)
    exact h1
  have hev_mask : eventIdx.toNat &&& 0xFFFF = eventIdx.toNat := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 16
    · have hbit : (0xFFFF : Nat).testBit k = true := by
        have h16 : (0xFFFF : Nat) = 2 ^ 16 - 1 := rfl
        rw [h16, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
      simp [hbit]
    · have hlt : eventIdx.toNat < 2 ^ k :=
        Nat.lt_of_lt_of_le hev (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hlt]
  have hpack_nat : (packEventId txSeq eventIdx).toNat = (txSeq.toNat * 2 ^ 16) ||| eventIdx.toNat := by
    unfold packEventId
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt32.toNat_toUInt64,
        show (16 : UInt64).toNat % 64 = 16 from rfl,
        show (0xFFFF : UInt64).toNat = 0xFFFF from rfl,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hshl_lt, hev_mask]
  constructor
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (eventTxSeq (packEventId txSeq eventIdx)).toNat = txSeq.toNat
    unfold eventTxSeq
    rw [UInt64.toNat_shiftRight, show (16 : UInt64).toNat % 64 = 16 from rfl,
        Nat.shiftRight_eq_div_pow, hpack_nat]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_mul_two_pow]
    have hge : 16 ≤ k + 16 := by omega
    have hsub : k + 16 - 16 = k := by omega
    have hev0 : eventIdx.toNat.testBit (k + 16) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hev (Nat.pow_le_pow_right (by decide) hge))
    simp [hge, hsub, hev0]
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (eventIdxOf (packEventId txSeq eventIdx)).toNat = eventIdx.toNat
    unfold eventIdxOf
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 0xFFFF from rfl, hpack_nat]
    have hlt32 : (((txSeq.toNat * 2 ^ 16) ||| eventIdx.toNat) &&& 0xFFFF) < 2 ^ 32 := by
      have hle : (((txSeq.toNat * 2 ^ 16) ||| eventIdx.toNat) &&& 0xFFFF) ≤ 0xFFFF := Nat.and_le_right
      omega
    rw [Nat.mod_eq_of_lt hlt32]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_mul_two_pow]
    by_cases hk : k < 16
    · have hbit : (0xFFFF : Nat).testBit k = true := by
        have h16 : (0xFFFF : Nat) = 2 ^ 16 - 1 := rfl
        rw [h16, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
      have hnot : ¬ 16 ≤ k := by omega
      simp [hnot, hbit]
    · have hbit : (0xFFFF : Nat).testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show (0xFFFF : Nat) < 2 ^ 16 by decide)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have hev0 : eventIdx.toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hev (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hbit, hev0]

/-- `insertSortedUnique` preserves strict monotonicity (and hence deduplication) for ANY `x`. -/
theorem insertSortedUnique_preserves_sorted (arr : Array UInt64) (x : UInt64)
    (hs : PostingsStrictlySorted arr) :
    PostingsStrictlySorted (insertSortedUnique arr x) := by
  unfold insertSortedUnique
  simp only [Id.run, pure, bind]
  let Inv : Nat → (Array UInt64 × Bool) → Prop := fun k st =>
    let (out, placed) := st
    PostingsStrictlySorted out ∧
    (∀ (hpos : out.size > 0) (hk : k < arr.size), out[out.size - 1]'(by omega) < arr[k]'hk) ∧
    (placed = false → ∀ (hpos : out.size > 0), out[out.size - 1]'(by omega) < x)
  have hinv : Inv arr.size (forIn (m := Id) [0:arr.size] (Array.emptyWithCapacity (arr.size + 1), false) fun i __s =>
      if __s.2 = true then ForInStep.yield (__s.1.push arr[i]!, __s.2)
      else if x < arr[i]! then ForInStep.yield ((__s.1.push x).push arr[i]!, true)
      else if (x == arr[i]!) = true then ForInStep.yield (__s.1.push arr[i]!, true)
      else ForInStep.yield (__s.1.push arr[i]!, __s.2)) := by
    apply range_forIn_inv arr.size (Array.emptyWithCapacity (arr.size + 1), false) _
      Inv (Inv arr.size)
      ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _),
       fun hpos => absurd hpos (Nat.not_lt_zero _),
       fun _ hpos => absurd hpos (Nat.not_lt_zero _)⟩
      (by
        intro i st hi ⟨hso, hnext, hltX⟩
        rcases st with ⟨out, placed⟩
        dsimp only at hso hnext hltX ⊢
        rw [getElem!_pos arr i hi]
        cases placed
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hxv : x < arr[i]'hi
          · simp only [hxv, ↓reduceIte]
            have hs1 : PostingsStrictlySorted (out.push x) :=
              postingsStrictlySorted_push out x hso (hltX rfl)
            have hs2 : PostingsStrictlySorted ((out.push x).push (arr[i]'hi)) := by
              apply postingsStrictlySorted_push (out.push x) (arr[i]'hi) hs1
              intro _
              have heq : (out.push x).size - 1 = out.size := by rw [Array.size_push]; omega
              simp only [heq, Array.getElem_push_eq]; exact hxv
            refine ⟨hs2, ?_, fun h => by cases h⟩
            intro _ hk
            have heq : ((out.push x).push (arr[i]'hi)).size - 1 = (out.push x).size := by
              rw [Array.size_push]; omega
            simp only [heq, Array.getElem_push_eq]
            exact hs i (i + 1) hi hk (Nat.lt_succ_self i)
          · simp only [hxv, ↓reduceIte]
            cases heqv : (x == arr[i]'hi)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hne : x ≠ arr[i]'hi := by intro he; simp [he] at heqv
              have hvx : arr[i]'hi < x := by
                have h1 : ¬ x.toBitVec.toNat < (arr[i]'hi).toBitVec.toNat := hxv
                have h2 : x.toBitVec.toNat ≠ (arr[i]'hi).toBitVec.toNat := fun he =>
                  hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq he))
                show (arr[i]'hi).toBitVec.toNat < x.toBitVec.toNat
                omega
              refine ⟨postingsStrictlySorted_push out (arr[i]'hi) hso (fun hpos => hnext hpos hi), ?_, ?_⟩
              · intro _ hk
                have heq : (out.push (arr[i]'hi)).size - 1 = out.size := by rw [Array.size_push]; omega
                simp only [heq, Array.getElem_push_eq]
                exact hs i (i + 1) hi hk (Nat.lt_succ_self i)
              · intro _ _
                have heq : (out.push (arr[i]'hi)).size - 1 = out.size := by rw [Array.size_push]; omega
                simp only [heq, Array.getElem_push_eq]; exact hvx
            · simp only [↓reduceIte]
              refine ⟨postingsStrictlySorted_push out (arr[i]'hi) hso (fun hpos => hnext hpos hi), ?_, fun h => by cases h⟩
              intro _ hk
              have heq : (out.push (arr[i]'hi)).size - 1 = out.size := by rw [Array.size_push]; omega
              simp only [heq, Array.getElem_push_eq]
              exact hs i (i + 1) hi hk (Nat.lt_succ_self i)
        · simp only [↓reduceIte]
          refine ⟨postingsStrictlySorted_push out (arr[i]'hi) hso (fun hpos => hnext hpos hi), ?_, fun h => by cases h⟩
          intro _ hk
          have heq : (out.push (arr[i]'hi)).size - 1 = out.size := by rw [Array.size_push]; omega
          simp only [heq, Array.getElem_push_eq]
          exact hs i (i + 1) hi hk (Nat.lt_succ_self i))
      (fun _ h => h)
  rcases hinv with ⟨hso, _, hltX⟩
  cases hp : (forIn (m := Id) [0:arr.size] (Array.emptyWithCapacity (arr.size + 1), false) fun i __s =>
      if __s.2 = true then ForInStep.yield (__s.1.push arr[i]!, __s.2)
      else if x < arr[i]! then ForInStep.yield ((__s.1.push x).push arr[i]!, true)
      else if (x == arr[i]!) = true then ForInStep.yield (__s.1.push arr[i]!, true)
      else ForInStep.yield (__s.1.push arr[i]!, __s.2)).2
  · simp only [Bool.not_false, ↓reduceIte]
    exact postingsStrictlySorted_push _ x hso (hltX hp)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hso

/-- Completeness of `insertSortedUnique`: `x` is guaranteed present in `insertSortedUnique arr x`. -/
theorem insertSortedUnique_contains (arr : Array UInt64) (x : UInt64) :
    ∃ (j : Nat) (hj : j < (insertSortedUnique arr x).size),
      (insertSortedUnique arr x)[j]'hj = x := by
  unfold insertSortedUnique
  simp only [Id.run, pure, bind]
  let Inv : Nat → (Array UInt64 × Bool) → Prop := fun _ st =>
    st.2 = true → ∃ (j : Nat) (hj : j < st.1.size), st.1[j]'hj = x
  have hinv : Inv arr.size (forIn (m := Id) [0:arr.size] (Array.emptyWithCapacity (arr.size + 1), false) fun i __s =>
      if __s.2 = true then ForInStep.yield (__s.1.push arr[i]!, __s.2)
      else if x < arr[i]! then ForInStep.yield ((__s.1.push x).push arr[i]!, true)
      else if (x == arr[i]!) = true then ForInStep.yield (__s.1.push arr[i]!, true)
      else ForInStep.yield (__s.1.push arr[i]!, __s.2)) := by
    apply range_forIn_inv arr.size (Array.emptyWithCapacity (arr.size + 1), false) _
      Inv (Inv arr.size) (fun h => by cases h)
      (by
        intro i st _ ih
        rcases st with ⟨out, placed⟩
        dsimp only at ih ⊢
        cases placed
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hxv : x < arr[i]!
          · simp only [hxv, ↓reduceIte]
            intro _
            refine ⟨out.size, by rw [Array.size_push, Array.size_push]; omega, ?_⟩
            rw [Array.getElem_push_lt (by rw [Array.size_push]; omega), Array.getElem_push_eq]
          · simp only [hxv, ↓reduceIte]
            cases heqv : (x == arr[i]!)
            · simp only [Bool.false_eq_true, ↓reduceIte]; intro h; cases h
            · simp only [↓reduceIte]
              intro _
              refine ⟨out.size, by rw [Array.size_push]; omega, ?_⟩
              rw [Array.getElem_push_eq]; exact (beq_iff_eq.mp heqv).symm
        · simp only [↓reduceIte]
          intro _
          obtain ⟨j, hj, heq⟩ := ih rfl
          dsimp only at hj heq
          exact ⟨j, by rw [Array.size_push]; omega, by rw [Array.getElem_push_lt hj]; exact heq⟩)
      (fun _ h => h)
  rcases Bool.eq_false_or_eq_true (forIn (m := Id) [0:arr.size] (Array.emptyWithCapacity (arr.size + 1), false) fun i __s =>
      if __s.2 = true then ForInStep.yield (__s.1.push arr[i]!, __s.2)
      else if x < arr[i]! then ForInStep.yield ((__s.1.push x).push arr[i]!, true)
      else if (x == arr[i]!) = true then ForInStep.yield (__s.1.push arr[i]!, true)
      else ForInStep.yield (__s.1.push arr[i]!, __s.2)).2 with hp | hp
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hinv hp
  · simp only [hp, Bool.not_false, ↓reduceIte]
    exact ⟨_, by rw [Array.size_push]; omega, Array.getElem_push_eq⟩

/-- `unionPostings` merges any two strictly ascending posting lists into a strictly ascending
(deduplicated) posting list. -/
theorem unionPostings_preserves_sorted (a b : Array UInt64)
    (ha : PostingsStrictlySorted a) (hb : PostingsStrictlySorted b) :
    PostingsStrictlySorted (unionPostings a b) := by
  unfold unionPostings
  simp only [Id.run, pure, bind]
  let Inv : (Array UInt64 × Nat × Nat) → Prop := fun st =>
    let (out, i, j) := st
    PostingsStrictlySorted out ∧
    (∀ (hpos : out.size > 0) (hi : i < a.size), out[out.size - 1]'(by omega) < a[i]'hi) ∧
    (∀ (hpos : out.size > 0) (hj : j < b.size), out[out.size - 1]'(by omega) < b[j]'hj)
  have hstep : ∀ (out : Array UInt64) (v : UInt64) (i' j' : Nat),
      PostingsStrictlySorted out →
      (∀ (hpos : out.size > 0), out[out.size - 1]'(by omega) < v) →
      (∀ (hi' : i' < a.size), v < a[i']'hi') →
      (∀ (hj' : j' < b.size), v < b[j']'hj') →
      Inv (out.push v, i', j') := by
    intro out v i' j' hso hlast hi' hj'
    refine ⟨postingsStrictlySorted_push out v hso hlast, ?_, ?_⟩
    · intro _ hi
      have heq : (out.push v).size - 1 = out.size := by rw [Array.size_push]; omega
      simp only [heq, Array.getElem_push_eq]; exact hi' hi
    · intro _ hj
      have heq : (out.push v).size - 1 = out.size := by rw [Array.size_push]; omega
      simp only [heq, Array.getElem_push_eq]; exact hj' hj
  refine range_forIn_inv (a.size + b.size) (Array.emptyWithCapacity (a.size + b.size), 0, 0) _
    (fun _ st => Inv st) (fun st => PostingsStrictlySorted st.1)
    ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _),
     fun hpos => absurd hpos (Nat.not_lt_zero _),
     fun hpos => absurd hpos (Nat.not_lt_zero _)⟩ ?_ (fun _ h => h.1)
  intro _ st _ ⟨hso, hli, hlj⟩
  rcases st with ⟨out, i, j⟩
  dsimp only
  cases hboth : (decide (i ≥ a.size) && decide (j ≥ b.size))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi1 : i ≥ a.size
    · have hjlt : j < b.size := by
        simp only [hi1, decide_true, Bool.true_and, decide_eq_false_iff_not] at hboth; omega
      simp only [hi1, ↓reduceIte, getElem!_pos b j hjlt]
      exact hstep out (b[j]'hjlt) i (j + 1) hso (fun hp => hlj hp hjlt)
        (fun hi' => absurd hi' (by omega)) (fun hj' => hb j (j + 1) hjlt hj' (Nat.lt_succ_self j))
    · have hilt : i < a.size := Nat.lt_of_not_ge hi1
      simp only [hi1, ↓reduceIte]
      by_cases hj1 : j ≥ b.size
      · simp only [hj1, ↓reduceIte, getElem!_pos a i hilt]
        exact hstep out (a[i]'hilt) (i + 1) j hso (fun hp => hli hp hilt)
          (fun hi' => ha i (i + 1) hilt hi' (Nat.lt_succ_self i)) (fun hj' => absurd hj' (by omega))
      · have hjlt : j < b.size := Nat.lt_of_not_ge hj1
        simp only [hj1, ↓reduceIte, getElem!_pos a i hilt, getElem!_pos b j hjlt]
        by_cases hlt : a[i]'hilt < b[j]'hjlt
        · simp only [hlt, ↓reduceIte]
          exact hstep out (a[i]'hilt) (i + 1) j hso (fun hp => hli hp hilt)
            (fun hi' => ha i (i + 1) hilt hi' (Nat.lt_succ_self i)) (fun _ => hlt)
        · simp only [hlt, ↓reduceIte]
          by_cases hgt : b[j]'hjlt < a[i]'hilt
          · simp only [hgt, ↓reduceIte]
            exact hstep out (b[j]'hjlt) i (j + 1) hso (fun hp => hlj hp hjlt)
              (fun _ => hgt) (fun hj' => hb j (j + 1) hjlt hj' (Nat.lt_succ_self j))
          · simp only [hgt, ↓reduceIte]
            have heq : a[i]'hilt = b[j]'hjlt := by
              apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              have h1 : ¬ (a[i]'hilt).toBitVec.toNat < (b[j]'hjlt).toBitVec.toNat := hlt
              have h2 : ¬ (b[j]'hjlt).toBitVec.toNat < (a[i]'hilt).toBitVec.toNat := hgt
              omega
            exact hstep out (a[i]'hilt) (i + 1) (j + 1) hso (fun hp => hli hp hilt)
              (fun hi' => ha i (i + 1) hilt hi' (Nat.lt_succ_self i))
              (fun hj' => by rw [heq]; exact hb j (j + 1) hjlt hj' (Nat.lt_succ_self j))
  · simp only [↓reduceIte]; exact hso

/-- `intersectPostings` preserves strict monotonicity (zero duplicates) AND soundness (every
emitted posting belongs to BOTH `a` and `b`). -/
theorem intersectPostings_sorted_and_sound (a b : Array UInt64)
    (ha : PostingsStrictlySorted a) (hb : PostingsStrictlySorted b) :
    PostingsStrictlySorted (intersectPostings a b) ∧
    (∀ k (hk : k < (intersectPostings a b).size),
      (∃ (ia : Nat) (hia : ia < a.size), a[ia]'hia = (intersectPostings a b)[k]'hk) ∧
      (∃ (ib : Nat) (hib : ib < b.size), b[ib]'hib = (intersectPostings a b)[k]'hk)) := by
  unfold intersectPostings
  simp only [Id.run, pure, bind]
  let Sound : Array UInt64 → Prop := fun out =>
    ∀ k (hk : k < out.size),
      (∃ (ia : Nat) (hia : ia < a.size), a[ia]'hia = out[k]'hk) ∧
      (∃ (ib : Nat) (hib : ib < b.size), b[ib]'hib = out[k]'hk)
  let Inv : (Array UInt64 × Nat × Nat) → Prop := fun st =>
    let (out, i, j) := st
    PostingsStrictlySorted out ∧
    Sound out ∧
    (∀ (hpos : out.size > 0) (hi : i < a.size), out[out.size - 1]'(by omega) < a[i]'hi) ∧
    (∀ (hpos : out.size > 0) (hj : j < b.size), out[out.size - 1]'(by omega) < b[j]'hj)
  refine range_forIn_inv (a.size + b.size)
    (Array.emptyWithCapacity (if a.size < b.size then a.size else b.size), 0, 0) _
    (fun _ st => Inv st) (fun st => PostingsStrictlySorted st.1 ∧ Sound st.1)
    ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _),
     fun _ hk => absurd hk (Nat.not_lt_zero _),
     fun hpos => absurd hpos (Nat.not_lt_zero _),
     fun hpos => absurd hpos (Nat.not_lt_zero _)⟩ ?_ (fun _ h => ⟨h.1, h.2.1⟩)
  intro _ st _ ⟨hso, hsnd, hli, hlj⟩
  rcases st with ⟨out, i, j⟩
  dsimp only
  cases hdone : (decide (i ≥ a.size) || decide (j ≥ b.size))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hilt : i < a.size := by
      have h1 := (Bool.or_eq_false_iff.mp hdone).1
      rw [decide_eq_false_iff_not] at h1; omega
    have hjlt : j < b.size := by
      have h2 := (Bool.or_eq_false_iff.mp hdone).2
      rw [decide_eq_false_iff_not] at h2; omega
    rw [getElem!_pos a i hilt, getElem!_pos b j hjlt]
    by_cases hlt : a[i]'hilt < b[j]'hjlt
    · simp only [hlt, ↓reduceIte]
      exact ⟨hso, hsnd,
        fun hpos hi' => Nat.lt_trans (hli hpos hilt) (ha i (i + 1) hilt hi' (Nat.lt_succ_self i)),
        hlj⟩
    · simp only [hlt, ↓reduceIte]
      by_cases hgt : b[j]'hjlt < a[i]'hilt
      · simp only [hgt, ↓reduceIte]
        exact ⟨hso, hsnd, hli,
          fun hpos hj' => Nat.lt_trans (hlj hpos hjlt) (hb j (j + 1) hjlt hj' (Nat.lt_succ_self j))⟩
      · simp only [hgt, ↓reduceIte]
        have heq : a[i]'hilt = b[j]'hjlt := by
          apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          have h1 : ¬ (a[i]'hilt).toBitVec.toNat < (b[j]'hjlt).toBitVec.toNat := hlt
          have h2 : ¬ (b[j]'hjlt).toBitVec.toNat < (a[i]'hilt).toBitVec.toNat := hgt
          omega
        refine ⟨postingsStrictlySorted_push out (a[i]'hilt) hso (fun hp => hli hp hilt), ?_, ?_, ?_⟩
        · intro k hk
          rw [Array.size_push] at hk
          by_cases hklt : k < out.size
          · rw [Array.getElem_push_lt hklt]; exact hsnd k hklt
          · have hkeq : k = out.size := by omega
            subst hkeq; rw [Array.getElem_push_eq]
            exact ⟨⟨i, hilt, rfl⟩, ⟨j, hjlt, heq.symm⟩⟩
        · intro _ hi'
          have hlast : (out.push (a[i]'hilt)).size - 1 = out.size := by rw [Array.size_push]; omega
          simp only [hlast, Array.getElem_push_eq]
          exact ha i (i + 1) hilt hi' (Nat.lt_succ_self i)
        · intro _ hj'
          have hlast : (out.push (a[i]'hilt)).size - 1 = out.size := by rw [Array.size_push]; omega
          simp only [hlast, Array.getElem_push_eq]
          rw [heq]
          exact hb j (j + 1) hjlt hj' (Nat.lt_succ_self j)
  · simp only [↓reduceIte]; exact ⟨hso, hsnd⟩

/-- Pagination hard cap, cursor monotonicity, and `nextCursor` soundness:
1. `(paginatePostings ...).items.size ≤ limit` (never over-returns),
2. Ascending with `cursor = some c`: every returned item satisfies `c < item`,
3. Descending with `cursor = some c`: every returned item satisfies `item < c`,
4. `nextCursor = some nc` implies `hasNext = true ∧ items.size > 0 ∧ nc = items[items.size - 1]`. -/
theorem paginatePostings_bounds (sortedAsc : Array UInt64) (cursor : Option UInt64)
    (descending : Bool) (limit : Nat) :
    let pg := paginatePostings sortedAsc cursor descending limit
    pg.items.size ≤ limit ∧
    (descending = false → ∀ c, cursor = some c → ∀ j (hj : j < pg.items.size), c < pg.items[j]'hj) ∧
    (descending = true → ∀ c, cursor = some c → ∀ j (hj : j < pg.items.size), pg.items[j]'hj < c) ∧
    (∀ nc, pg.nextCursor = some nc → pg.hasNext = true ∧ ∃ (hpos : pg.items.size > 0), nc = pg.items[pg.items.size - 1]'(by omega)) := by
  dsimp only
  unfold paginatePostings
  simp only [Id.run, pure, bind]
  rcases Bool.eq_false_or_eq_true (limit == 0 || sortedAsc.size == 0) with hzero | hzero
  · simp only [hzero, ↓reduceIte]
    exact ⟨Nat.zero_le _, fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _),
           fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ h => by cases h⟩
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    have hnext_sound : ∀ (items : Array UInt64) (hasNext : Bool) (nc : UInt64),
        (if (hasNext && decide (items.size > 0)) = true then some items[items.size - 1]! else none) = some nc →
        hasNext = true ∧ ∃ (hpos : items.size > 0), nc = items[items.size - 1]'(by omega) := by
      intro items hasNext nc hnc
      cases hc : (hasNext && decide (items.size > 0))
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hnc; cases hnc
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hnc
        have hh : hasNext = true := (Bool.and_eq_true _ _ |>.mp hc).1
        have hp : items.size > 0 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hc).2
        rw [getElem!_pos items (items.size - 1) (by omega)] at hnc
        exact ⟨hh, hp, hnc.symm⟩
    cases descending
    · simp only [Bool.not_false, ↓reduceIte]
      let Inv : (Array UInt64 × Bool) → Prop := fun st =>
        st.1.size ≤ limit ∧
        (∀ c, cursor = some c → ∀ j (hj : j < st.1.size), c < st.1[j]'hj)
      have hinv : Inv (forIn (m := Id) [0:sortedAsc.size]
          (Array.emptyWithCapacity (if limit < sortedAsc.size then limit else sortedAsc.size), false) fun i __s =>
          if (match cursor with | none => true | some c => decide (c < sortedAsc[i]!)) = true then
            if __s.1.size < limit then ForInStep.yield (__s.1.push sortedAsc[i]!, __s.2)
            else ForInStep.done (__s.1, true)
          else ForInStep.yield (__s.1, __s.2)) := by
        apply range_forIn_inv sortedAsc.size
          (Array.emptyWithCapacity (if limit < sortedAsc.size then limit else sortedAsc.size), false) _
          (fun _ st => Inv st) Inv
          ⟨Nat.zero_le _, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
          (by
            intro i st _ ⟨hsz, hcur⟩
            rcases st with ⟨items, hn⟩
            dsimp only
            cases hcur0 : (match cursor with | none => true | some c => decide (c < sortedAsc[i]!))
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hsz, hcur⟩
            · simp only [↓reduceIte]
              by_cases hlt : items.size < limit
              · simp only [hlt, ↓reduceIte]
                refine ⟨by rw [Array.size_push]; omega, ?_⟩
                intro c hceq j hj
                rw [Array.size_push] at hj
                by_cases hjlt : j < items.size
                · rw [Array.getElem_push_lt hjlt]; exact hcur c hceq j hjlt
                · have hjeq : j = items.size := by omega
                  subst hjeq; rw [Array.getElem_push_eq]
                  rw [hceq] at hcur0; exact decide_eq_true_eq.mp hcur0
              · simp only [hlt, ↓reduceIte]; exact ⟨hsz, hcur⟩)
          (fun _ h => h)
      exact ⟨hinv.1, fun _ => hinv.2, (fun h => by cases h), fun nc hnc => hnext_sound _ _ nc hnc⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases cursor with
      | none =>
        have hinv : (forIn (m := Id) [0:sortedAsc.size]
            (Array.emptyWithCapacity (if limit < sortedAsc.size then limit else sortedAsc.size), false) fun k __s =>
            if true = true then
              if __s.1.size < limit then ForInStep.yield (__s.1.push sortedAsc[sortedAsc.size - 1 - k]!, __s.2)
              else ForInStep.done (__s.1, true)
            else ForInStep.yield (__s.1, __s.2)).1.size ≤ limit := by
          apply range_forIn_inv sortedAsc.size
            (Array.emptyWithCapacity (if limit < sortedAsc.size then limit else sortedAsc.size), false) _
            (fun _ st => st.1.size ≤ limit) (fun st => st.1.size ≤ limit) (Nat.zero_le _)
            (by
              intro k st _ hsz
              rcases st with ⟨items, hn⟩
              dsimp only
              simp only [↓reduceIte]
              by_cases hlt : items.size < limit
              · simp only [hlt, ↓reduceIte]; rw [Array.size_push]; omega
              · simp only [hlt, ↓reduceIte]; exact hsz)
            (fun _ h => h)
        exact ⟨hinv, (fun h => by cases h), (fun _ _ h => by cases h), fun nc hnc => hnext_sound _ _ nc hnc⟩
      | some c0 =>
        let Inv : (Array UInt64 × Bool) → Prop := fun st =>
          st.1.size ≤ limit ∧ ∀ j (hj : j < st.1.size), st.1[j]'hj < c0
        have hinv : Inv (forIn (m := Id) [0:sortedAsc.size]
            (Array.emptyWithCapacity (if limit < sortedAsc.size then limit else sortedAsc.size), false) fun k __s =>
            if decide (sortedAsc[sortedAsc.size - 1 - k]! < c0) = true then
              if __s.1.size < limit then ForInStep.yield (__s.1.push sortedAsc[sortedAsc.size - 1 - k]!, __s.2)
              else ForInStep.done (__s.1, true)
            else ForInStep.yield (__s.1, __s.2)) := by
          apply range_forIn_inv sortedAsc.size
            (Array.emptyWithCapacity (if limit < sortedAsc.size then limit else sortedAsc.size), false) _
            (fun _ st => Inv st) Inv
            ⟨Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
            (by
              intro k st _ ⟨hsz, hcur⟩
              rcases st with ⟨items, hn⟩
              dsimp only
              by_cases hltc : sortedAsc[sortedAsc.size - 1 - k]! < c0
              · simp only [hltc, decide_true, ↓reduceIte]
                by_cases hlt : items.size < limit
                · simp only [hlt, ↓reduceIte]
                  refine ⟨by rw [Array.size_push]; omega, ?_⟩
                  intro j hj
                  rw [Array.size_push] at hj
                  by_cases hjlt : j < items.size
                  · rw [Array.getElem_push_lt hjlt]; exact hcur j hjlt
                  · have hjeq : j = items.size := by omega
                    subst hjeq; rw [Array.getElem_push_eq]; exact hltc
                · simp only [hlt, ↓reduceIte]; exact ⟨hsz, hcur⟩
              · simp only [hltc, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨hsz, hcur⟩)
            (fun _ h => h)
        exact ⟨hinv.1, (fun h => by cases h),
          fun _ c hc => by cases hc; exact hinv.2,
          fun nc hnc => hnext_sound _ _ nc hnc⟩

/-- Compound transaction query limit bound: `queryTxs` NEVER returns more than `limit` txSeqs or metas. -/
theorem queryTxs_limit_bound (idx : HistIndex) (f : TxFilter) (cursor : Option UInt64)
    (descending : Bool) (limit : Nat) :
    (queryTxs idx f cursor descending limit).txSeqs.size ≤ limit ∧
    (queryTxs idx f cursor descending limit).metas.size ≤ limit := by
  unfold queryTxs
  simp only [Id.run, pure, bind]
  have hpg := (paginatePostings_bounds (idx.matchTxPostings f) cursor descending limit).1
  generalize paginatePostings (idx.matchTxPostings f) cursor descending limit = pg at hpg ⊢
  refine ⟨hpg, ?_⟩
  have hm : (forIn (m := Id) [0:pg.items.size] (Array.emptyWithCapacity pg.items.size) fun i (metas : Array TxMeta) =>
      match idx.lookupTxMeta pg.items[i]! with
      | some m => ForInStep.yield (metas.push m)
      | none => ForInStep.yield metas).size ≤ pg.items.size := by
    apply range_forIn_inv pg.items.size (Array.emptyWithCapacity pg.items.size) _
      (fun k (ms : Array TxMeta) => ms.size ≤ k) (fun ms => ms.size ≤ pg.items.size)
      (Nat.zero_le _)
      (by
        intro i ms _ hle
        cases idx.lookupTxMeta pg.items[i]! with
        | none => exact Nat.le_trans hle (Nat.le_succ i)
        | some m => dsimp only; rw [Array.size_push]; omega)
      (fun _ h => h)
  exact Nat.le_trans hm hpg

/-- Compound event query limit bound: `queryEvents` NEVER returns more than `limit` eventIds or metas. -/
theorem queryEvents_limit_bound (idx : HistIndex) (f : EventFilter) (cursor : Option UInt64)
    (descending : Bool) (limit : Nat) :
    (queryEvents idx f cursor descending limit).eventIds.size ≤ limit ∧
    (queryEvents idx f cursor descending limit).metas.size ≤ limit := by
  unfold queryEvents
  simp only [Id.run, pure, bind]
  have hpg := (paginatePostings_bounds (idx.matchEventPostings f) cursor descending limit).1
  generalize paginatePostings (idx.matchEventPostings f) cursor descending limit = pg at hpg ⊢
  refine ⟨hpg, ?_⟩
  have hm : (forIn (m := Id) [0:pg.items.size] (Array.emptyWithCapacity pg.items.size) fun i (metas : Array EventMeta) =>
      match idx.lookupEventMeta pg.items[i]! with
      | some m => ForInStep.yield (metas.push m)
      | none => ForInStep.yield metas).size ≤ pg.items.size := by
    apply range_forIn_inv pg.items.size (Array.emptyWithCapacity pg.items.size) _
      (fun k (ms : Array EventMeta) => ms.size ≤ k) (fun ms => ms.size ≤ pg.items.size)
      (Nat.zero_le _)
      (by
        intro i ms _ hle
        cases idx.lookupEventMeta pg.items[i]! with
        | none => exact Nat.le_trans hle (Nat.le_succ i)
        | some m => dsimp only; rw [Array.size_push]; omega)
      (fun _ h => h)
  exact Nat.le_trans hm hpg

end HistoryIndexProofs

-- ============================================================================
-- Section 4: Sui.SnapshotWrite — Mysten Formal Snapshot Format & Integrity
-- ============================================================================

section SnapshotWriteProofs
open Sui.Snapshot
open Sui.SnapshotWrite

private theorem pushZeros_size (b : ByteArray) (n : Nat) :
    (Fast.pushZeros b n).size = b.size + n := by
  unfold Fast.pushZeros
  simp only [Id.run, pure, bind]
  exact range_forIn_yield_inv n b (fun _ out => out.push 0)
    (fun k out => out.size = b.size + k) (by omega)
    (fun k out _ ih => by rw [ByteArray.size_push, ih]; omega)

private theorem zero32_size : Sui.Store.zero32.size = 32 := by
  unfold Sui.Store.zero32 Fast.zeroed
  rw [pushZeros_size, size_emptyWithCapacity]

private theorem be32_append_left (a b : ByteArray) (o : Nat) (h : o + 4 ≤ a.size) :
    be32 (a ++ b) o = be32 a o := by
  unfold be32
  have h0 : (a ++ b)[o]! = a[o]! := by
    rw [getElem!_pos (a ++ b) o (by rw [ByteArray.size_append]; omega),
        getElem!_pos a o (by omega), byteArray_getElem_append_left a b o (by omega)]
  have h1 : (a ++ b)[o + 1]! = a[o + 1]! := by
    rw [getElem!_pos (a ++ b) (o + 1) (by rw [ByteArray.size_append]; omega),
        getElem!_pos a (o + 1) (by omega), byteArray_getElem_append_left a b (o + 1) (by omega)]
  have h2 : (a ++ b)[o + 2]! = a[o + 2]! := by
    rw [getElem!_pos (a ++ b) (o + 2) (by rw [ByteArray.size_append]; omega),
        getElem!_pos a (o + 2) (by omega), byteArray_getElem_append_left a b (o + 2) (by omega)]
  have h3 : (a ++ b)[o + 3]! = a[o + 3]! := by
    rw [getElem!_pos (a ++ b) (o + 3) (by rw [ByteArray.size_append]; omega),
        getElem!_pos a (o + 3) (by omega), byteArray_getElem_append_left a b (o + 3) (by omega)]
  rw [h0, h1, h2, h3]

private theorem be32_push_lt (a : ByteArray) (x : UInt8) (o : Nat) (h : o + 4 ≤ a.size) :
    be32 (a.push x) o = be32 a o := by
  rw [byteArray_push_eq_append]
  exact be32_append_left a (ByteArray.mk #[x]) o h

private theorem be32_pushBe64_lt (a : ByteArray) (v : UInt64) (o : Nat) (h : o + 4 ≤ a.size) :
    be32 (pushBe64 a v) o = be32 a o := by
  unfold pushBe64
  rw [be32_push_lt _ _ o (by simp [ByteArray.size_push]; omega),
      be32_push_lt _ _ o (by simp [ByteArray.size_push]; omega),
      be32_push_lt _ _ o (by simp [ByteArray.size_push]; omega),
      be32_push_lt _ _ o (by simp [ByteArray.size_push]; omega),
      be32_push_lt _ _ o (by simp [ByteArray.size_push]; omega),
      be32_push_lt _ _ o (by simp [ByteArray.size_push]; omega),
      be32_push_lt _ _ o (by simp [ByteArray.size_push]; omega),
      be32_push_lt _ _ o h]

/-- `Keccak.sha3_256` ALWAYS emits a 32-byte digest for ANY input `ByteArray`. -/
theorem sha3_256_size (data : ByteArray) : (Keccak.sha3_256 data).size = 32 := by
  unfold Keccak.sha3_256 Keccak.hashWith
  simp only [Id.run, pure, bind]
  refine range_forIn_inv 4 (ByteArray.emptyWithCapacity 32) _
    (fun k (out : ByteArray) => out.size = 8 * k)
    (fun out => out.size = 32)
    (by rw [size_emptyWithCapacity]) ?_ (fun _ h => h)
  intro i out _ ih
  dsimp only
  exact range_forIn_inv 8 out _
    (fun m (out2 : ByteArray) => out2.size = out.size + m)
    (fun out2 => out2.size = 8 * (i + 1))
    (by omega)
    (fun m out2 _ ihm => by dsimp only; rw [ByteArray.size_push, ihm]; omega)
    (fun _ h => by omega)

private theorem byteArray_extract_append_prefix (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply byteArray_ext_getElem (by rw [ByteArray.size_extract, ByteArray.size_append]; omega)
  intro i hi
  have hlt : i < a.size := by rw [ByteArray.size_extract, ByteArray.size_append] at hi; omega
  rw [byteArray_getElem_extract]
  simpa using byteArray_getElem_append_left a b i hlt

private theorem byteArray_extract_append_suffix (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  apply byteArray_ext_getElem (by rw [ByteArray.size_extract, ByteArray.size_append]; omega)
  intro i hi
  have hlt : i < b.size := by rw [ByteArray.size_extract, ByteArray.size_append] at hi; omega
  rw [byteArray_getElem_extract]
  exact byteArray_getElem_append_right a b i hlt

private theorem emptyWithCapacity_eq_empty (n : Nat) :
    ByteArray.emptyWithCapacity n = ByteArray.empty :=
  byteArray_ext_getElem (size_emptyWithCapacity n)
    (fun _ h => absurd (size_emptyWithCapacity n ▸ h) (Nat.not_lt_zero _))

private theorem be32_pushBe32_empty (n : Nat) (v : UInt32) :
    be32 (pushBe32 (ByteArray.emptyWithCapacity n) v) 0 = v := by
  rw [emptyWithCapacity_eq_empty n]
  have heq : pushBe32 ByteArray.empty v ++ ByteArray.empty = pushBe32 ByteArray.empty v := by
    apply byteArray_ext_getElem (by rw [ByteArray.size_append]; simp)
    intro i hi
    have hlt : i < (pushBe32 ByteArray.empty v).size := by rw [ByteArray.size_append] at hi; simpa using hi
    exact byteArray_getElem_append_left _ _ i hlt
  rw [← heq]
  exact be32_pushBe32_self v ByteArray.empty

/-- Empty `.obj` partition carries the exact 4-byte Mysten `objectMagic` header (`0x00B7EC75`). -/
theorem encodeObjPartition_empty :
    (encodeObjPartition #[]).size = 4 ∧
    be32 (encodeObjPartition #[]) 0 = objectMagic := by
  unfold encodeObjPartition
  simp only [Id.run, pure, bind, Array.size_empty]
  have h0loop : ∀ (init : ByteArray) (f : Nat → ByteArray → Id (ForInStep ByteArray)),
      forIn (m := Id) [0:0] init f = init := by
    intro init f
    rw [range_forIn_eq_list_forIn]
    rfl
  rw [h0loop]
  exact ⟨by rw [pushBe32_size, size_emptyWithCapacity], be32_pushBe32_empty 4 objectMagic⟩

/-- **Universal `.ref` Partition Framing Theorem**: for ANY array of snapshot items,
`encodeRefPartition items` ALWAYS has exact size `4 + items.size * 72`, 72-byte-aligned body
(`(size - 4) % refLen = 0`), and leading big-endian `referenceMagic` (`0xDEADBEEF`)! -/
theorem encodeRefPartition_size_and_magic (items : Array SnapshotItem) :
    (encodeRefPartition items).size = 4 + items.size * refLen ∧
    ((encodeRefPartition items).size - 4) % refLen = 0 ∧
    be32 (encodeRefPartition items) 0 = referenceMagic := by
  have hmain : (encodeRefPartition items).size = 4 + items.size * refLen ∧
      be32 (encodeRefPartition items) 0 = referenceMagic := by
    unfold encodeRefPartition
    simp only [Id.run, pure, bind]
    have hinit_sz : (pushBe32 (ByteArray.emptyWithCapacity (4 + items.size * refLen)) referenceMagic).size = 4 := by
      rw [pushBe32_size, size_emptyWithCapacity]
    have hinit_mag : be32 (pushBe32 (ByteArray.emptyWithCapacity (4 + items.size * refLen)) referenceMagic) 0 = referenceMagic :=
      be32_pushBe32_empty (4 + items.size * refLen) referenceMagic
    refine range_forIn_inv items.size
      (pushBe32 (ByteArray.emptyWithCapacity (4 + items.size * refLen)) referenceMagic) _
      (fun k (rb : ByteArray) => rb.size = 4 + k * refLen ∧ be32 rb 0 = referenceMagic)
      (fun rb => rb.size = 4 + items.size * refLen ∧ be32 rb 0 = referenceMagic)
      ⟨hinit_sz, hinit_mag⟩ ?_ (fun _ h => h)
    intro i rb _ ⟨hsz, hmag⟩
    dsimp only
    have hid32 : (if (items[i]!.id.size == 32) = true then items[i]!.id else Sui.Store.zero32).size = 32 := by
      cases hc : (items[i]!.id.size == 32)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact zero32_size
      · simp only [↓reduceIte]; exact beq_iff_eq.mp hc
    have hdig32 : (if ((if items[i]!.isWrapped = true then Sui.Store.wrappedDigest else items[i]!.digest).size == 32) = true
        then (if items[i]!.isWrapped = true then Sui.Store.wrappedDigest else items[i]!.digest)
        else Sui.Store.zero32).size = 32 := by
      cases hc : ((if items[i]!.isWrapped = true then Sui.Store.wrappedDigest else items[i]!.digest).size == 32)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact zero32_size
      · simp only [↓reduceIte]; exact beq_iff_eq.mp hc
    refine ⟨?_, ?_⟩
    · rw [ByteArray.size_append, pushBe64_size, ByteArray.size_append, hsz, hid32, hdig32]
      unfold refLen; omega
    · rw [be32_append_left _ _ 0 (by rw [pushBe64_size, ByteArray.size_append, hsz]; omega),
          be32_pushBe64_lt _ _ 0 (by rw [ByteArray.size_append, hsz]; omega),
          be32_append_left _ _ 0 (by omega), hmag]
  refine ⟨hmain.1, ?_, hmain.2⟩
  rw [hmain.1]
  have hsub : 4 + items.size * refLen - 4 = items.size * refLen := by omega
  rw [hsub, Nat.mul_mod_left]

/-- `buildPartition` soundness: produces exact SHA3-256 checksums for both `.obj` and `.ref`,
correct bucket/part/kind tags, exact item count conservation (`objCount + wrappedCount = items.size`),
and exact ECMH accumulator `accumulateEcmh items`. -/
theorem buildPartition_sound (bucket part : UInt32) (useZstd : Bool) (items : Array SnapshotItem) :
    let wp := buildPartition bucket part useZstd items
    wp.objMeta.kind = fileTypeObject ∧
    wp.refMeta.kind = fileTypeReference ∧
    wp.objMeta.bucket = bucket ∧ wp.objMeta.part = part ∧
    wp.refMeta.bucket = bucket ∧ wp.refMeta.part = part ∧
    wp.objMeta.sha3 = Keccak.sha3_256 wp.objBytes ∧
    wp.refMeta.sha3 = Keccak.sha3_256 wp.refBytes ∧
    wp.objCount + wp.wrappedCount = items.size ∧
    wp.acc = accumulateEcmh items := by
  dsimp only
  unfold buildPartition
  simp only [Id.run, pure, bind]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_, trivial⟩
  have hcnt :
      let r := forIn (m := Id) [0:items.size] ((0 : Nat), (0 : Nat)) fun i (__s : Nat × Nat) =>
        if items[i]!.isWrapped = true then ForInStep.yield (__s.1, __s.2 + 1)
        else ForInStep.yield (__s.1 + 1, __s.2)
      r.1 + r.2 = items.size := by
    apply range_forIn_inv items.size ((0 : Nat), (0 : Nat)) _
      (fun k (st : Nat × Nat) => st.1 + st.2 = k) (fun st => st.1 + st.2 = items.size)
      rfl
      (by
        intro i st _ ih
        rcases st with ⟨no, nw⟩
        dsimp only at ih ⊢
        cases items[i]!.isWrapped
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]; omega)
      (fun _ h => h)
  exact hcnt

/-- Any wrapped snapshot item constructed by `SnapshotItem.wrapped` passes `validateItem`. -/
theorem validateItem_wrapped_of_some (id : ByteArray) (ver : UInt64) (it : SnapshotItem)
    (h : SnapshotItem.wrapped id ver = some it) :
    validateItem it = true := by
  unfold SnapshotItem.wrapped at h
  cases hsz : (id.size != 32)
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hid32 : id.size = 32 := by simpa using hsz
    unfold validateItem
    simp [hid32]
  · simp only [hsz, ↓reduceIte] at h; cases h

/-- `Sui.Snapshot.encodeManifest` ALWAYS appends the exact 32-byte `SHA3-256` digest of its
preceding body bytes (`raw.size ≥ 32` and trailing 32 bytes equal `Keccak.sha3_256` of prefix). -/
theorem encodeManifest_trailing_sha3 (m : Manifest) :
    let raw := encodeManifest m
    raw.size ≥ 32 ∧
    raw.extract (raw.size - 32) raw.size = Keccak.sha3_256 (raw.extract 0 (raw.size - 32)) := by
  dsimp only
  unfold encodeManifest
  simp only [Id.run, pure, bind]
  generalize hpre :
    Fast.push64
      (forIn (m := Id) [0:m.files.size]
        (pushUleb (Fast.push64 (((pushBe32 (ByteArray.emptyWithCapacity (64 + m.files.size * 44)) manifestMagic).push 0).push m.snapshotVersion) m.addressLength) m.files.size)
        fun i (out : ByteArray) =>
          ForInStep.yield
            (((Fast.push32 (Fast.push32 (out.push m.files[i]!.kind) m.files[i]!.bucket.toUInt64) m.files[i]!.part.toUInt64).push m.files[i]!.compression) ++ m.files[i]!.sha3))
      m.epoch = body
  have hsh : (Keccak.sha3_256 body).size = 32 := sha3_256_size body
  have hsz : (body ++ Keccak.sha3_256 body).size = body.size + 32 := by
    rw [ByteArray.size_append, hsh]
  have hsub : (body ++ Keccak.sha3_256 body).size - 32 = body.size := by omega
  refine ⟨by omega, ?_⟩
  rw [hsub, hsz, byteArray_extract_append_prefix body (Keccak.sha3_256 body),
      ← hsh, byteArray_extract_append_suffix body (Keccak.sha3_256 body)]

/-- `Sui.Snapshot.parseManifestResult` rejects any buffer shorter than 36 bytes (`4` magic + `32` SHA3). -/
theorem parseManifestResult_rejects_short (raw : ByteArray) (h : raw.size < 36) :
    (parseManifestResult raw).ok = false := by
  unfold parseManifestResult
  simp only [Id.run, pure, bind]
  have hlt : raw.size < 4 + 32 := h
  simp [hlt]

/-- `Sui.Snapshot.parseManifestResult` rejects any buffer with invalid `manifestMagic`. -/
theorem parseManifestResult_rejects_bad_magic (raw : ByteArray) (h : be32 raw 0 ≠ manifestMagic) :
    (parseManifestResult raw).ok = false := by
  unfold parseManifestResult
  simp only [Id.run, pure, bind]
  by_cases hsz : raw.size < 4 + 32
  · simp [hsz]
  · have hne : (be32 raw 0 != manifestMagic) = true := bne_iff_ne.mpr h
    simp [hsz, hne]

/-- `Sui.Snapshot.parseManifestResult` rejects any buffer whose trailing SHA3-256 checksum fails. -/
theorem parseManifestResult_rejects_bad_sha3 (raw : ByteArray)
    (h : Keccak.sha3_256 (raw.extract 0 (raw.size - 32)) ≠ raw.extract (raw.size - 32) raw.size) :
    (parseManifestResult raw).ok = false := by
  unfold parseManifestResult
  simp only [Id.run, pure, bind]
  by_cases hsz : raw.size < 4 + 32
  · simp [hsz]
  · cases hm : (be32 raw 0 != manifestMagic)
    · have hne : (Keccak.sha3_256 (raw.extract 0 (raw.size - 32)) != raw.extract (raw.size - 32) raw.size) = true :=
        bne_iff_ne.mpr h
      simp [hsz, hne]
    · simp [hsz]

/-- `Sui.Snapshot.checkPartition` rejects corrupted `.obj` partition bytes before decompression. -/
theorem checkPartition_rejects_bad_obj_sha3 (p : Partition) (objRaw refRaw : ByteArray)
    (h : Keccak.sha3_256 objRaw ≠ p.obj.sha3) :
    (checkPartition p objRaw refRaw).ok = false := by
  unfold checkPartition
  simp only [Id.run, pure, bind]
  have hne : (Keccak.sha3_256 objRaw != p.obj.sha3) = true := bne_iff_ne.mpr h
  simp [hne]

/-- `Sui.Snapshot.checkPartition` rejects corrupted `.ref` partition bytes before decompression. -/
theorem checkPartition_rejects_bad_ref_sha3 (p : Partition) (objRaw refRaw : ByteArray)
    (h : Keccak.sha3_256 refRaw ≠ p.ref.sha3) :
    (checkPartition p objRaw refRaw).ok = false := by
  unfold checkPartition
  simp only [Id.run, pure, bind]
  cases ho : (Keccak.sha3_256 objRaw != p.obj.sha3)
  · have hne : (Keccak.sha3_256 refRaw != p.ref.sha3) = true := bne_iff_ne.mpr h
    simp [hne]
  · simp

/-- Strict validation guard: if ANY input item fails `validateItem`, `writeSnapshotMemory`
refuses to publish and returns `ok = false` with an empty `MANIFEST`. -/
theorem writeSnapshotMemory_rejects_invalid_item (cfg : SnapshotWriteConfig)
    (items : Array SnapshotItem) (i : Nat) (hi : i < items.size)
    (hbad : validateItem (items[i]'hi) = false) :
    (writeSnapshotMemory cfg items).ok = false ∧
    (writeSnapshotMemory cfg items).manifest = ByteArray.empty := by
  unfold writeSnapshotMemory
  simp only [Id.run, pure, bind]
  have hfail :
      (forIn (m := Id) [0:items.size] ((none : Option SnapshotWriteResult), ()) fun k _ =>
        if (!validateItem items[k]!) = true then
          ForInStep.done (some (SnapshotWriteResult.fail cfg.epoch cfg.checkpoint "invalid snapshot item (BCS or digest mismatch)"), ())
        else ForInStep.yield (none, ())).1 =
      some (SnapshotWriteResult.fail cfg.epoch cfg.checkpoint "invalid snapshot item (BCS or digest mismatch)") := by
    apply range_forIn_inv items.size ((none : Option SnapshotWriteResult), ()) _
      (fun idx st => st.1 = none ∧ idx ≤ i)
      (fun st => st.1 = some (SnapshotWriteResult.fail cfg.epoch cfg.checkpoint "invalid snapshot item (BCS or digest mismatch)"))
      ⟨rfl, Nat.zero_le i⟩
      (by
        intro k _ hk ⟨_, hle⟩
        by_cases hki : k = i
        · subst hki
          rw [getElem!_pos items k hi, hbad]
          simp only [Bool.not_false, ↓reduceIte]
        · cases hv : validateItem items[k]!
          · simp only [Bool.not_false, ↓reduceIte]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨trivial, by omega⟩)
      (fun _ ⟨_, hle⟩ => by omega)
  rw [hfail]
  exact ⟨rfl, rfl⟩

/-- **ECMH Commitment Guard & Manifest SHA3 Soundness**: whenever `writeSnapshotMemory` succeeds
(`ok = true`):
1. If `cfg.expectRoot = some want`, the computed `ecmhDigest` is GUARANTEED to equal `want`
   (refuses to publish `MANIFEST` on any ECMH root disagreement!),
2. The published `manifest` ALWAYS satisfies the SHA3-256 integrity invariant expected by
   `Sui.Snapshot.parseManifestResult`! -/
theorem writeSnapshotMemory_expectRoot_and_manifest_sound (cfg : SnapshotWriteConfig)
    (items : Array SnapshotItem) (hok : (writeSnapshotMemory cfg items).ok = true) :
    (∀ want, cfg.expectRoot = some want → (writeSnapshotMemory cfg items).ecmhDigest = want) ∧
    (let raw := (writeSnapshotMemory cfg items).manifest
     raw.size ≥ 32 ∧
     raw.extract (raw.size - 32) raw.size = Keccak.sha3_256 (raw.extract 0 (raw.size - 32))) := by
  unfold writeSnapshotMemory at hok ⊢
  simp only [Id.run, pure, bind] at hok ⊢
  have hval_false : ∀ (r : SnapshotWriteResult),
      (forIn (m := Id) [0:items.size] ((none : Option SnapshotWriteResult), ()) fun k _ =>
        if (!validateItem items[k]!) = true then
          ForInStep.done (some (SnapshotWriteResult.fail cfg.epoch cfg.checkpoint "invalid snapshot item (BCS or digest mismatch)"), ())
        else ForInStep.yield (none, ())).1 = some r →
      r.ok = false := by
    apply range_forIn_inv items.size ((none : Option SnapshotWriteResult), ()) _
      (fun _ st => st.1 = none) (fun st => ∀ x, st.1 = some x → x.ok = false)
      rfl
      (by
        intro k _ _ _
        cases validateItem items[k]!
        · simp only [Bool.not_false, ↓reduceIte]; intro x hx; cases hx; rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte])
      (fun _ hnone x hx => by rw [hnone] at hx; cases hx)
  generalize hv :
    (forIn (m := Id) [0:items.size] ((none : Option SnapshotWriteResult), ()) fun k _ =>
      if (!validateItem items[k]!) = true then
        ForInStep.done (some (SnapshotWriteResult.fail cfg.epoch cfg.checkpoint "invalid snapshot item (BCS or digest mismatch)"), ())
      else ForInStep.yield (none, ())).1 = valRes at hok hval_false ⊢
  cases valRes with
  | some r =>
    dsimp only at hok
    rw [hval_false r rfl] at hok; cases hok
  | none =>
    dsimp only at hok ⊢
    rcases Bool.eq_false_or_eq_true (items.size == 0) with hempty | hempty
    · simp only [hempty, ↓reduceIte] at hok ⊢
      cases hroot : cfg.expectRoot with
      | none =>
        simp only [hroot] at hok ⊢
        exact ⟨(fun _ h => by cases h), encodeManifest_trailing_sha3 _⟩
      | some want =>
        simp only [hroot] at hok ⊢
        revert hok
        split
        · intro hok; cases hok
        · rename_i hne
          intro _
          exact ⟨fun w hw => by cases hw; exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne),
                 encodeManifest_trailing_sha3 _⟩
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      rcases Bool.eq_false_or_eq_true (cfg.numBuckets == 0) with hnb | hnb
      · simp only [hnb, ↓reduceIte] at hok ⊢
        cases hroot : cfg.expectRoot with
        | none =>
          simp only [hroot] at hok ⊢
          exact ⟨(fun _ h => by cases h), encodeManifest_trailing_sha3 _⟩
        | some want =>
          simp only [hroot] at hok ⊢
          revert hok
          split
          · intro hok; cases hok
          · rename_i hne
            intro _
            exact ⟨fun w hw => by cases hw; exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne),
                   encodeManifest_trailing_sha3 _⟩
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        cases hroot : cfg.expectRoot with
        | none =>
          simp only [hroot] at hok ⊢
          exact ⟨(fun _ h => by cases h), encodeManifest_trailing_sha3 _⟩
        | some want =>
          simp only [hroot] at hok ⊢
          revert hok
          split
          · intro hok; cases hok
          · rename_i hne
            intro _
            exact ⟨fun w hw => by cases hw; exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hne),
                   encodeManifest_trailing_sha3 _⟩

end SnapshotWriteProofs

-- ============================================================================
-- Section 5: Sui.StoreDst — WAL Framing, Crash Prefix-Atomicity & Fault Safety
-- ============================================================================

section StoreDstProofs
open Sui.StoreDst

/-- Exact byte length of one CRC-32C-framed `"WAL1"` record (`28 + payload.size`). -/
theorem encodeWalRecord_size (seq epoch : UInt64) (payload : ByteArray) :
    (encodeWalRecord seq epoch payload).size = walMinLen + payload.size := by
  unfold encodeWalRecord walMinLen walHdrLen walFooterLen
  simp only [push32_size, push64_size, ByteArray.size_append, size_emptyWithCapacity]
  omega

/-- Truncated WAL slices (`off + 28 > buf.size`) are always rejected. -/
theorem decodeWalRecordAt_rejects_short (buf : ByteArray) (off : Nat)
    (h : off + walMinLen > buf.size) :
    decodeWalRecordAt buf off = none := by
  unfold decodeWalRecordAt
  simp only [h, ↓reduceIte]

/-- WAL records with invalid `"WAL1"` magic are always rejected. -/
theorem decodeWalRecordAt_rejects_bad_magic (buf : ByteArray) (off : Nat)
    (h : Fast.le32 buf off ≠ walMagic.toUInt64) :
    decodeWalRecordAt buf off = none := by
  unfold decodeWalRecordAt
  by_cases hsz : off + walMinLen > buf.size
  · simp only [hsz, ↓reduceIte]
  · have hne : (Fast.le32 buf off != walMagic.toUInt64) = true := bne_iff_ne.mpr h
    simp only [hsz, hne, ↓reduceIte]

/-- WAL records whose payload extends past EOF (torn writes) are always rejected. -/
theorem decodeWalRecordAt_rejects_truncated_payload (buf : ByteArray) (off : Nat)
    (h : off + (walHdrLen + (Fast.le32 buf (off + 20)).toNat + walFooterLen) > buf.size) :
    decodeWalRecordAt buf off = none := by
  unfold decodeWalRecordAt
  by_cases hsz : off + walMinLen > buf.size
  · simp only [hsz, ↓reduceIte]
  · simp only [hsz, ↓reduceIte]
    cases hm : (Fast.le32 buf off != walMagic.toUInt64)
    · simp only [Bool.false_eq_true, ↓reduceIte, h]
    · simp only [↓reduceIte]

/-- WAL records whose CRC-32C footer mismatches (bit-flips / torn bodies) are always rejected. -/
theorem decodeWalRecordAt_rejects_bad_crc (buf : ByteArray) (off : Nat)
    (hcrc : Fast.le32 buf (off + (walHdrLen + (Fast.le32 buf (off + 20)).toNat)) ≠
            (Crc32c.hashSlice buf off (walHdrLen + (Fast.le32 buf (off + 20)).toNat)).toUInt64) :
    decodeWalRecordAt buf off = none := by
  unfold decodeWalRecordAt
  by_cases hsz : off + walMinLen > buf.size
  · simp only [hsz, ↓reduceIte]
  · simp only [hsz, ↓reduceIte]
    cases hm : (Fast.le32 buf off != walMagic.toUInt64)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases htr : off + (walHdrLen + (Fast.le32 buf (off + 20)).toNat + walFooterLen) > buf.size
      · simp only [htr, ↓reduceIte]
      · have hne : (Fast.le32 buf (off + (walHdrLen + (Fast.le32 buf (off + 20)).toNat)) !=
            (Crc32c.hashSlice buf off (walHdrLen + (Fast.le32 buf (off + 20)).toNat)).toUInt64) = true :=
          bne_iff_ne.mpr hcrc
        simp only [htr, hne, ↓reduceIte]
    · simp only [↓reduceIte]

/-- Soundness of `decodeWalRecordAt`: every accepted WAL record strictly advances offset within
`buf.size`, has magic `"WAL1"`, exact payload slice extraction, and verified CRC-32C checksum! -/
theorem decodeWalRecordAt_some_sound (buf : ByteArray) (off : Nat) (rec : WalRecord) (nextOff : Nat)
    (h : decodeWalRecordAt buf off = some (rec, nextOff)) :
    off < nextOff ∧
    nextOff ≤ buf.size ∧
    Fast.le32 buf off = walMagic.toUInt64 ∧
    nextOff = off + walHdrLen + rec.payload.size + walFooterLen ∧
    Fast.le32 buf (off + walHdrLen + rec.payload.size) =
      (Crc32c.hashSlice buf off (walHdrLen + rec.payload.size)).toUInt64 ∧
    rec.payload = buf.extract (off + walHdrLen) (off + walHdrLen + rec.payload.size) := by
  unfold decodeWalRecordAt at h
  by_cases hsz : off + walMinLen > buf.size
  · simp only [hsz, ↓reduceIte] at h; cases h
  · simp only [hsz, ↓reduceIte] at h
    cases hm : (Fast.le32 buf off != walMagic.toUInt64)
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      by_cases htr : off + (walHdrLen + (Fast.le32 buf (off + 20)).toNat + walFooterLen) > buf.size
      · simp only [htr, ↓reduceIte] at h; cases h
      · simp only [htr, ↓reduceIte] at h
        cases hcrc : (Fast.le32 buf (off + (walHdrLen + (Fast.le32 buf (off + 20)).toNat)) !=
            (Crc32c.hashSlice buf off (walHdrLen + (Fast.le32 buf (off + 20)).toNat)).toUInt64)
        · simp only [hcrc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hrec, hnext⟩
          have hplen : rec.payload.size = (Fast.le32 buf (off + 20)).toNat := by
            rw [← hrec, ByteArray.size_extract]
            unfold walHdrLen walFooterLen at htr
            unfold walHdrLen; omega
          have hmEq : Fast.le32 buf off = walMagic.toUInt64 := by simpa using hm
          have hcrcEq : Fast.le32 buf (off + (walHdrLen + (Fast.le32 buf (off + 20)).toNat)) =
              (Crc32c.hashSlice buf off (walHdrLen + (Fast.le32 buf (off + 20)).toNat)).toUInt64 := by
            simpa using hcrc
          have hrec_pay : rec.payload = buf.extract (off + walHdrLen) (off + (walHdrLen + (Fast.le32 buf (off + 20)).toNat)) := by
            rw [← hrec]
          have hpay : rec.payload = buf.extract (off + walHdrLen) (off + walHdrLen + rec.payload.size) := by
            rw [hplen, Nat.add_assoc]; exact hrec_pay
          refine ⟨?_, ?_, hmEq, ?_, ?_, hpay⟩
          · rw [← hnext]; unfold walHdrLen walFooterLen; omega
          · rw [← hnext]; omega
          · rw [← hnext, hplen]; omega
          · rw [hplen, Nat.add_assoc]; exact hcrcEq
        · simp only [hcrc, ↓reduceIte] at h; cases h
    · simp only [hm, ↓reduceIte] at h; cases h

/-- Full universal WAL framing round-trip: for ANY `seq`, `epoch`, and `payload` with
`payload.size < 2^32`, `decodeWalRecordAt (encodeWalRecord seq epoch payload) 0` succeeds and
recovers the exact `(seq, epoch, payload)` and `nextOff = walMinLen + payload.size`! -/
theorem encodeWalRecord_decodeWalRecordAt_roundtrip (seq epoch : UInt64) (payload : ByteArray)
    (hlt32 : payload.size < 2 ^ 32) :
    decodeWalRecordAt (encodeWalRecord seq epoch payload) 0 =
      some (⟨seq, epoch, payload⟩, walMinLen + payload.size) := by
  let b0 := ByteArray.emptyWithCapacity (walMinLen + payload.size)
  let b1 := Fast.push32 b0 walMagic.toUInt64
  let b2 := Fast.push64 b1 seq
  let b3 := Fast.push64 b2 epoch
  let b4 := Fast.push32 b3 payload.size.toUInt64
  have s0 : b0.size = 0 := size_emptyWithCapacity _
  have s1 : b1.size = 4 := by simp [b1, push32_size, s0]
  have s2 : b2.size = 12 := by simp [b2, push64_size, s1]
  have s3 : b3.size = 20 := by simp [b3, push64_size, s2]
  have s4 : b4.size = 24 := by simp [b4, push32_size, s3]
  have hmagic_hdr : Fast.le32 b4 0 = walMagic.toUInt64 := by
    dsimp only [b4, b3, b2]
    rw [fast_le32_push32_lt _ _ 0 (by rw [s3]; decide),
        fast_le32_push64_lt _ _ 0 (by rw [s2]; decide),
        fast_le32_push64_lt _ _ 0 (by rw [s1]; decide)]
    exact fast_le32_push32_self b0 walMagic
  have hseq_hdr : Fast.le64 b4 4 = seq := by
    dsimp only [b4, b3]
    rw [fast_le64_push32_lt _ _ 4 (by rw [s3]; decide),
        fast_le64_push64_lt _ _ 4 (by rw [s2]; decide), ← s1]
    exact fast_le64_push64_self b1 seq
  have hepoch_hdr : Fast.le64 b4 12 = epoch := by
    dsimp only [b4]
    rw [fast_le64_push32_lt _ _ 12 (by rw [s3]; decide), ← s2]
    exact fast_le64_push64_self b2 epoch
  have hplen_hdr : Fast.le32 b4 20 = payload.size.toUInt32.toUInt64 := by
    have hlo : payload.size.toUInt64 = payload.size.toUInt32.toUInt64 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change payload.size % 2 ^ 64 = payload.size % 2 ^ 32
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt32]
    dsimp only [b4]; rw [hlo, ← s3]
    exact fast_le32_push32_self b3 payload.size.toUInt32
  generalize hhdrEq : b4 = hdrBytes at s4 hmagic_hdr hseq_hdr hepoch_hdr hplen_hdr
  have hbody_sz : (hdrBytes ++ payload).size = 24 + payload.size := by
    rw [ByteArray.size_append, s4]
  generalize hcrc : Crc32c.hash (hdrBytes ++ payload) = recCrc
  have henc_eq : encodeWalRecord seq epoch payload = Fast.push32 (hdrBytes ++ payload) recCrc.toUInt64 := by
    unfold encodeWalRecord
    dsimp only
    simp only [b0, b1, b2, b3, b4] at hhdrEq
    rw [hhdrEq, hcrc]
  rw [henc_eq]
  generalize hfr : Fast.push32 (hdrBytes ++ payload) recCrc.toUInt64 = frame
  have hf_sz : frame.size = 28 + payload.size := by
    rw [← hfr, push32_size, hbody_sz]; omega
  have hf_le32_hdr : ∀ o, o + 4 ≤ 24 → Fast.le32 frame o = Fast.le32 hdrBytes o := by
    intro o ho
    rw [← hfr, fast_le32_push32_lt _ _ o (by omega), fast_le32_append_left _ _ o (by omega)]
  have hf_le64_hdr : ∀ o, o + 8 ≤ 24 → Fast.le64 frame o = Fast.le64 hdrBytes o := by
    intro o ho
    rw [← hfr, fast_le64_push32_lt _ _ o (by omega), fast_le64_append_left _ _ o (by omega)]
  have hf_magic : Fast.le32 frame 0 = walMagic.toUInt64 := by
    rw [hf_le32_hdr 0 (by decide)]; exact hmagic_hdr
  have hf_seq : Fast.le64 frame 4 = seq := by
    rw [hf_le64_hdr 4 (by decide)]; exact hseq_hdr
  have hf_epoch : Fast.le64 frame 12 = epoch := by
    rw [hf_le64_hdr 12 (by decide)]; exact hepoch_hdr
  have hf_plen : (Fast.le32 frame 20).toNat = payload.size := by
    rw [hf_le32_hdr 20 (by decide), hplen_hdr, UInt32.toNat_toUInt64]
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
  have hf_crc : Fast.le32 frame (24 + payload.size) = (Crc32c.hashSlice frame 0 (24 + payload.size)).toUInt64 := by
    rw [← hbody_sz, ← hfr, fast_le32_push32_self _ recCrc, crc32c_hashSlice_push32 _ _, hcrc]
  have hget_frame : ∀ (k : Nat) (hk : k < frame.size),
      frame[k]'hk = (Fast.push32 (hdrBytes ++ payload) recCrc.toUInt64)[k]'(hfr ▸ hk) := by
    intro k hk; cases hfr; rfl
  have hf_extract : frame.extract 24 (24 + payload.size) = payload := by
    apply byteArray_ext_getElem (by rw [ByteArray.size_extract, hf_sz]; omega)
    intro i hi
    have hlt : i < payload.size := by rw [ByteArray.size_extract, hf_sz] at hi; omega
    have hfi : 24 + i < frame.size := by omega
    rw [byteArray_getElem_extract, hget_frame (24 + i) hfi,
        get_push32_lt _ _ (24 + i) (by rw [hbody_sz]; omega)]
    have h24 : 24 = hdrBytes.size := s4.symm
    simpa [h24] using byteArray_getElem_append_right hdrBytes payload i hlt
  unfold decodeWalRecordAt
  have hnotshort : ¬ (24 + 4 > frame.size) := by omega
  have hnottr : ¬ (24 + 4 + payload.size > frame.size) := by omega
  simp only [Nat.zero_add, walMinLen, walHdrLen, walFooterLen, hnotshort, ↓reduceIte,
    hf_magic, bne_self_eq_false, Bool.false_eq_true, hf_seq, hf_epoch, hf_plen,
    show 24 + payload.size + 4 = 24 + 4 + payload.size by omega, hnottr, hf_crc, hf_extract]

/-- **Crash-Recovery Prefix-Atomicity & Zero-Corrupt-Commits Theorem**:
For ANY raw platter image `buf : ByteArray`, `recoverWalPrefix buf` guarantees:
1. `validBytes ≤ buf.size` and `truncatedTail = decide (validBytes < buf.size)`,
2. **Strict sequence monotonicity**: recovered checkpoint sequences strictly increase,
3. **Watermark head consistency**: if non-empty, `hasHead = true` and `headSeq` equals the last
   recovered record's `seq`; if empty, `hasHead = false`,
4. **Zero corrupted recovered records**: EVERY recovered record passed `"WAL1"` magic, bounds, and
   CRC-32C verification via `decodeWalRecordAt`! -/
theorem recoverWalPrefix_sound (buf : ByteArray) :
    let rr := recoverWalPrefix buf
    rr.validBytes ≤ buf.size ∧
    rr.truncatedTail = decide (rr.validBytes < buf.size) ∧
    (∀ i j (hi : i < rr.records.size) (hj : j < rr.records.size),
      i < j → (rr.records[i]'hi).seq < (rr.records[j]'hj).seq) ∧
    (rr.records.size = 0 → rr.hasHead = false) ∧
    (∀ (hpos : rr.records.size > 0),
      rr.hasHead = true ∧ rr.headSeq = (rr.records[rr.records.size - 1]'(by omega)).seq) ∧
    (∀ k (hk : k < rr.records.size),
      ∃ (off nextOff : Nat), off < nextOff ∧ nextOff ≤ buf.size ∧
        decodeWalRecordAt buf off = some (rr.records[k]'hk, nextOff)) := by
  dsimp only
  unfold recoverWalPrefix
  simp only [Id.run, pure, bind]
  let Inv : (Array WalRecord × Nat × Bool × UInt64) → Prop := fun st =>
    let (recs, off, hasHead, headSeq) := st
    off ≤ buf.size ∧
    (∀ i j (hi : i < recs.size) (hj : j < recs.size),
      i < j → (recs[i]'hi).seq < (recs[j]'hj).seq) ∧
    (recs.size = 0 → hasHead = false) ∧
    (∀ (hpos : recs.size > 0),
      hasHead = true ∧ headSeq = (recs[recs.size - 1]'(by omega)).seq) ∧
    (∀ k (hk : k < recs.size),
      ∃ (o no : Nat), o < no ∧ no ≤ buf.size ∧ decodeWalRecordAt buf o = some (recs[k]'hk, no))
  have hinv : Inv (forIn (m := Id) [0:buf.size] (#[], 0, false, (0 : UInt64)) fun _ __s =>
      if __s.2.1 ≥ buf.size then ForInStep.done __s
      else match decodeWalRecordAt buf __s.2.1 with
        | none => ForInStep.done __s
        | some (rec, nextOff) =>
          if (__s.2.2.1 && decide (rec.seq ≤ __s.2.2.2)) = true then ForInStep.done __s
          else ForInStep.yield (__s.1.push rec, nextOff, true, rec.seq)) := by
    apply range_forIn_inv buf.size (#[], 0, false, (0 : UInt64)) _
      (fun _ st => Inv st) Inv
      ⟨Nat.zero_le _,
       fun _ _ hi => absurd hi (Nat.not_lt_zero _),
       fun _ => rfl,
       fun hpos => absurd hpos (Nat.not_lt_zero _),
       fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      (by
        intro _ st _ ⟨hoff, hmono, hempty, hhead, hcrc⟩
        rcases st with ⟨recs, off, hasHead, headSeq⟩
        dsimp only at hoff hmono hempty hhead hcrc ⊢
        by_cases hge : off ≥ buf.size
        · simp only [hge, ↓reduceIte]
          exact ⟨hoff, hmono, hempty, hhead, hcrc⟩
        · simp only [hge, ↓reduceIte]
          cases hdec : decodeWalRecordAt buf off with
          | none =>
            dsimp only; exact ⟨hoff, hmono, hempty, hhead, hcrc⟩
          | some val =>
            rcases val with ⟨rec, nextOff⟩
            dsimp only
            cases hord : (hasHead && decide (rec.seq ≤ headSeq))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hsnd := decodeWalRecordAt_some_sound buf off rec nextOff hdec
              refine ⟨hsnd.2.1, ?_, fun h => by rw [Array.size_push] at h; omega, ?_, ?_⟩
              · intro i j hi hj hij
                rw [Array.size_push] at hi hj
                by_cases hjlt : j < recs.size
                · have hilt : i < recs.size := Nat.lt_trans hij hjlt
                  rw [Array.getElem_push_lt hilt, Array.getElem_push_lt hjlt]
                  exact hmono i j hilt hjlt hij
                · have hjeq : j = recs.size := by omega
                  subst hjeq
                  have hilt : i < recs.size := by omega
                  rw [Array.getElem_push_lt hilt, Array.getElem_push_eq]
                  have hpos : recs.size > 0 := by omega
                  obtain ⟨hh_true, hseq_eq⟩ := hhead hpos
                  rw [hh_true, Bool.true_and, decide_eq_false_iff_not] at hord
                  have hlt_last : (recs[recs.size - 1]'(by omega)).seq < rec.seq := by
                    rw [← hseq_eq]; exact Nat.lt_of_not_le hord
                  by_cases hlast : i = recs.size - 1
                  · subst hlast; exact hlt_last
                  · exact Nat.lt_trans (hmono i (recs.size - 1) hilt (by omega) (by omega)) hlt_last
              · intro _
                have hlast : (recs.push rec).size - 1 = recs.size := by rw [Array.size_push]; omega
                simp only [hlast, Array.getElem_push_eq]; exact ⟨trivial, trivial⟩
              · intro k hk
                rw [Array.size_push] at hk
                by_cases hklt : k < recs.size
                · rw [Array.getElem_push_lt hklt]; exact hcrc k hklt
                · have hkeq : k = recs.size := by omega
                  subst hkeq; rw [Array.getElem_push_eq]
                  exact ⟨off, nextOff, hsnd.1, hsnd.2.1, hdec⟩
            · simp only [↓reduceIte]
              exact ⟨hoff, hmono, hempty, hhead, hcrc⟩)
      (fun _ h => h)
  exact ⟨hinv.1, trivial, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩

private theorem pushZeros_preserves_prefix (b : ByteArray) (n : Nat) :
    (Fast.pushZeros b n).size = b.size + n ∧
    ∀ i (hi : i < b.size), (Fast.pushZeros b n)[i]'(by rw [pushZeros_size]; omega) = b[i]'hi := by
  refine ⟨pushZeros_size b n, ?_⟩
  intro i hi
  unfold Fast.pushZeros
  simp only [Id.run, pure, bind]
  have hinv := range_forIn_yield_inv n b (fun _ out => out.push 0)
    (fun k out => out.size = b.size + k ∧ ∀ (h : i < out.size), out[i]'h = b[i]'hi)
    ⟨by omega, fun _ => rfl⟩
    (fun k out _ ⟨hsz, hget⟩ =>
      ⟨by rw [ByteArray.size_push, hsz]; omega,
       fun h => by
         have hilt : i < out.size := by omega
         rw [byteArray_getElem_push_lt out 0 i hilt]; exact hget hilt⟩)
  exact hinv.2 (by omega)

/-- `writeAtOverlay img off data` NEVER shrinks `img` and NEVER modifies any byte strictly before
`off` (`i < off ∧ i < img.size → (writeAtOverlay img off data)[i]! = img[i]!`). -/
theorem writeAtOverlay_preserves_prefix (img : ByteArray) (off : Nat) (data : ByteArray) :
    (writeAtOverlay img off data).size ≥ img.size ∧
    ∀ i, i < off → i < img.size → (writeAtOverlay img off data)[i]! = img[i]! := by
  have hloop : ∀ (base : ByteArray),
      base.size ≥ img.size →
      (∀ i, i < img.size → base[i]! = img[i]!) →
      let out : ByteArray := forIn (m := Id) [0:data.size] base fun k out => ForInStep.yield (out.set! (off + k) data[k]!)
      out.size ≥ img.size ∧ ∀ i, i < off → i < img.size → out[i]! = img[i]! := by
    intro base hbase_sz hbase_get
    exact range_forIn_yield_inv data.size base
      (fun k out => out.set! (off + k) data[k]!)
      (fun _ out => out.size ≥ img.size ∧ ∀ i, i < off → i < img.size → out[i]! = img[i]!)
      ⟨hbase_sz, fun i _ hi => hbase_get i hi⟩
      (by
        intro k out _ ⟨hsz, hget⟩
        refine ⟨by rw [byteArray_size_setBang]; exact hsz, ?_⟩
        intro i hioff hiimg
        have hiout : i < out.size := Nat.lt_of_lt_of_le hiimg hsz
        rw [getElem!_pos (out.set! (off + k) data[k]!) i (by rw [byteArray_size_setBang]; exact hiout),
            byteArray_getElem_setBang_ne out (off + k) i data[k]! hiout (by omega),
            ← getElem!_pos out i hiout]
        exact hget i hioff hiimg)
  unfold writeAtOverlay
  simp only [Id.run, pure, bind]
  by_cases hgt : (if off + data.size > img.size then off + data.size else img.size) > img.size
  · simp only [hgt, ↓reduceIte]
    apply hloop
    · rw [pushZeros_size]; omega
    · intro i hi
      have hlt : i < (Fast.pushZeros img ((if off + data.size > img.size then off + data.size else img.size) - img.size)).size := by
        rw [pushZeros_size]; omega
      rw [getElem!_pos _ i hlt, getElem!_pos img i hi]
      exact (pushZeros_preserves_prefix img _).2 i hi
  · simp only [hgt, ↓reduceIte]
    exact hloop img (Nat.le_refl _) (fun _ _ => rfl)

/-- `SimDisk.fsync` makes all volatile `cache` bytes durable, updates `syncedBytes`, and clears `pending`. -/
theorem simDisk_fsync_durable (d : SimDisk) :
    d.fsync.disk = d.cache ∧
    d.fsync.syncedBytes = d.cache.size ∧
    d.fsync.pending = #[] :=
  ⟨rfl, rfl, rfl⟩

/-- `FaultKind.lostWrite` leaves the durable platter completely intact and resets volatile cache to platter. -/
theorem simDisk_lostWrite_preserves_disk (d : SimDisk) (rng : DstRng) :
    let d' := (d.injectFault .lostWrite rng).1
    d'.disk = d.disk ∧ d'.cache = d.disk ∧ d'.pending = #[] :=
  ⟨rfl, rfl, rfl⟩

/-- `FaultKind.crashAfterFsync` commits the entire volatile cache durably before power loss. -/
theorem simDisk_crashAfterFsync_preserves_cache (d : SimDisk) (rng : DstRng) :
    let d' := (d.injectFault .crashAfterFsync rng).1
    d'.disk = d.cache ∧ d'.cache = d.cache ∧ d'.syncedBytes = d.cache.size ∧ d'.pending = #[] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `SimDisk.truncateAndSync` leaves cache and platter identical, bounded by `validBytes`, with empty pending queue. -/
theorem simDisk_truncateAndSync_clean (d : SimDisk) (validBytes : Nat) :
    let d' := d.truncateAndSync validBytes
    d'.cache = d'.disk ∧
    d'.syncedBytes = d'.disk.size ∧
    d'.syncedBytes ≤ validBytes ∧
    d'.pending = #[] := by
  dsimp only
  unfold SimDisk.truncateAndSync
  dsimp only
  refine ⟨rfl, rfl, ?_, rfl⟩
  rw [ByteArray.size_extract]
  by_cases h : validBytes ≤ d.disk.size <;> simp [h] <;> omega

/-- `SimDisk.appendWrite` preserves the durable prefix invariant (`syncedBytes ≤ disk.size`, cache
extends durable prefix, and every unsynced pending write targets offset `≥ syncedBytes`). -/
theorem simDisk_appendWrite_preserves_invariants (d : SimDisk) (data : ByteArray)
    (hsync : d.syncedBytes ≤ d.disk.size)
    (hcsz : d.syncedBytes ≤ d.cache.size)
    (hcext : ∀ i, i < d.syncedBytes → d.cache[i]! = d.disk[i]!)
    (hpend : ∀ p (hp : p < d.pending.size), (d.pending[p]'hp).off ≥ d.syncedBytes) :
    let d' := d.appendWrite data
    d'.syncedBytes ≤ d'.disk.size ∧
    d'.syncedBytes ≤ d'.cache.size ∧
    (∀ i, i < d'.syncedBytes → d'.cache[i]! = d'.disk[i]!) ∧
    (∀ p (hp : p < d'.pending.size), (d'.pending[p]'hp).off ≥ d'.syncedBytes) := by
  dsimp only
  unfold SimDisk.appendWrite
  dsimp only
  refine ⟨hsync, by rw [ByteArray.size_append]; omega, ?_, ?_⟩
  · intro i hi
    have hic : i < d.cache.size := Nat.lt_of_lt_of_le hi hcsz
    rw [getElem!_pos (d.cache ++ data) i (by rw [ByteArray.size_append]; omega),
        byteArray_getElem_append_left d.cache data i hic,
        ← getElem!_pos d.cache i hic]
    exact hcext i hi
  · intro p hp
    rw [Array.size_push] at hp
    by_cases hlt : p < d.pending.size
    · rw [Array.getElem_push_lt hlt]; exact hpend p hlt
    · have hpeq : p = d.pending.size := by omega
      subst hpeq; rw [Array.getElem_push_eq]; exact hcsz

private theorem crashBeforeFsync_loop_inv (pending : Array PendingWrite) (disk : ByteArray)
    (syncedBytes : Nat) (rng : DstRng) (nextR : DstRng → Nat → Nat × DstRng)
    (hsync : syncedBytes ≤ disk.size)
    (hpend : ∀ p (hp : p < pending.size), (pending[p]'hp).off ≥ syncedBytes) :
    let st : DstRng × ByteArray := forIn (m := Id) [0:pending.size] (rng, disk) fun i __s =>
      if ((nextR __s.1 3).1 == 0) = true then ForInStep.yield ((nextR __s.1 3).2, __s.2)
      else
        if ((nextR __s.1 3).1 == 1 && decide (pending[i]!.data.size > 1)) = true then
          ForInStep.yield
            ((nextR (nextR __s.1 3).2 (pending[i]!.data.size - 1)).2,
              writeAtOverlay __s.2 pending[i]!.off
                (pending[i]!.data.extract 0 ((nextR (nextR __s.1 3).2 (pending[i]!.data.size - 1)).1 + 1)))
        else
          ForInStep.yield ((nextR __s.1 3).2, writeAtOverlay __s.2 pending[i]!.off pending[i]!.data)
    st.2.size ≥ syncedBytes ∧ ∀ i, i < syncedBytes → st.2[i]! = disk[i]! := by
  let Inv : (DstRng × ByteArray) → Prop := fun st =>
    st.2.size ≥ syncedBytes ∧ ∀ i, i < syncedBytes → st.2[i]! = disk[i]!
  apply range_forIn_inv pending.size (rng, disk) _
    (fun _ st => Inv st) Inv ⟨hsync, fun _ _ => rfl⟩ _ (fun _ h => h)
  intro i st hi ⟨hsz, hpre⟩
  rcases st with ⟨r0, pl⟩
  dsimp only at hsz hpre ⊢
  have hoff : pending[i]!.off ≥ syncedBytes := by
    rw [getElem!_pos pending i hi]; exact hpend i hi
  cases hc0 : ((nextR r0 3).1 == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hc1 : ((nextR r0 3).1 == 1 && decide (pending[i]!.data.size > 1))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ho := writeAtOverlay_preserves_prefix pl pending[i]!.off pending[i]!.data
      exact ⟨Nat.le_trans hsz ho.1, fun k hk => by
        rw [ho.2 k (Nat.lt_of_lt_of_le hk hoff) (Nat.lt_of_lt_of_le hk hsz)]; exact hpre k hk⟩
    · simp only [↓reduceIte]
      dsimp only [Inv]
      refine ⟨Nat.le_trans hsz (writeAtOverlay_preserves_prefix pl pending[i]!.off _).1, ?_⟩
      intro k hk
      rw [(writeAtOverlay_preserves_prefix pl pending[i]!.off _).2 k
        (Nat.lt_of_lt_of_le hk hoff) (Nat.lt_of_lt_of_le hk hsz)]
      exact hpre k hk
  · simp only [↓reduceIte]; exact ⟨hsz, hpre⟩

/-- **Universal Crash Prefix-Durability Theorem across ALL 6 `FaultKind` modes**:
Whenever `d` satisfies the durable prefix invariant (`syncedBytes ≤ disk.size`, cache extends
`disk[0 .. syncedBytes)`, and every unsynced pending write targets offset `≥ syncedBytes`),
injecting ANY power-loss fault (`tornWrite`, `lostWrite`, `reorderedWrite`, `bitFlip`,
`crashBeforeFsync`, `crashAfterFsync`) ALWAYS preserves EVERY SINGLE BYTE of the already-fsynced
durable prefix `[0 .. d.syncedBytes)` untouched, clears `pending`, and resets `cache = disk`! -/
theorem simDisk_injectFault_preserves_durable_prefix (d : SimDisk) (kind : FaultKind) (rng : DstRng)
    (hsync : d.syncedBytes ≤ d.disk.size)
    (hcsz : d.syncedBytes ≤ d.cache.size)
    (hcext : ∀ i, i < d.syncedBytes → d.cache[i]! = d.disk[i]!)
    (hpend : ∀ p (hp : p < d.pending.size), (d.pending[p]'hp).off ≥ d.syncedBytes) :
    let d' := (d.injectFault kind rng).1
    d'.disk.size ≥ d.syncedBytes ∧
    d'.cache = d'.disk ∧
    d'.pending = #[] ∧
    ∀ i, i < d.syncedBytes → d'.disk[i]! = d.disk[i]! := by
  dsimp only
  cases kind with
  | lostWrite =>
    exact ⟨hsync, rfl, rfl, fun _ _ => rfl⟩
  | crashAfterFsync =>
    exact ⟨hcsz, rfl, rfl, hcext⟩
  | tornWrite =>
    unfold SimDisk.injectFault
    by_cases hpos : d.pending.size > 0
    · have hoff : d.pending[0]!.off ≥ d.syncedBytes := by
        rw [getElem!_pos d.pending 0 hpos]; exact hpend 0 hpos
      by_cases hgt1 : d.pending[0]!.data.size > 1
      · simp only [Id.run, pure, hpos, hgt1, ↓reduceIte]
        have ho := writeAtOverlay_preserves_prefix d.disk d.pending[0]!.off
          (d.pending[0]!.data.extract 0 ((rng.nextRange (d.pending[0]!.data.size - 1)).1 + 1))
        refine ⟨Nat.le_trans hsync ho.1, trivial, trivial, ?_⟩
        intro i hi
        exact ho.2 i (Nat.lt_of_lt_of_le hi hoff) (Nat.lt_of_lt_of_le hi hsync)
      · simp only [Id.run, pure, hpos, hgt1, ↓reduceIte]
        exact ⟨hsync, trivial, trivial, fun _ _ => trivial⟩
    · simp only [Id.run, pure, hpos, ↓reduceIte]
      exact ⟨hsync, trivial, trivial, fun _ _ => trivial⟩
  | reorderedWrite =>
    unfold SimDisk.injectFault
    by_cases hge2 : d.pending.size ≥ 2
    · simp only [Id.run, pure, hge2, ↓reduceIte]
      have hlast_lt : d.pending.size - 1 < d.pending.size := by omega
      have hoff : d.pending[d.pending.size - 1]!.off ≥ d.syncedBytes := by
        rw [getElem!_pos d.pending (d.pending.size - 1) hlast_lt]; exact hpend _ hlast_lt
      have ho := writeAtOverlay_preserves_prefix d.disk
        d.pending[d.pending.size - 1]!.off d.pending[d.pending.size - 1]!.data
      refine ⟨Nat.le_trans hsync ho.1, trivial, trivial, ?_⟩
      intro i hi
      exact ho.2 i (Nat.lt_of_lt_of_le hi hoff) (Nat.lt_of_lt_of_le hi hsync)
    · cases h1 : (d.pending.size == 1)
      · simp only [Id.run, pure, hge2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hsync, trivial, trivial, fun _ _ => trivial⟩
      · have hpos : 0 < d.pending.size := by have := beq_iff_eq.mp h1; omega
        have hoff : d.pending[0]!.off ≥ d.syncedBytes := by
          rw [getElem!_pos d.pending 0 hpos]; exact hpend 0 hpos
        by_cases hgt2 : d.pending[0]!.data.size > 2
        · simp only [Id.run, pure, hge2, hgt2, ↓reduceIte]
          have ho := writeAtOverlay_preserves_prefix d.disk
            (d.pending[0]!.off + d.pending[0]!.data.size / 2)
            (d.pending[0]!.data.extract (d.pending[0]!.data.size / 2) d.pending[0]!.data.size)
          refine ⟨Nat.le_trans hsync ho.1, trivial, trivial, ?_⟩
          intro i hi
          exact ho.2 i (by omega) (Nat.lt_of_lt_of_le hi hsync)
        · simp only [Id.run, pure, hge2, hgt2, ↓reduceIte]
          exact ⟨hsync, trivial, trivial, fun _ _ => trivial⟩
  | bitFlip =>
    unfold SimDisk.injectFault
    by_cases hpos : d.pending.size > 0
    · have hoff : d.pending[0]!.off ≥ d.syncedBytes := by
        rw [getElem!_pos d.pending 0 hpos]; exact hpend 0 hpos
      by_cases hgt0 : d.pending[0]!.data.size > 0
      · simp only [Id.run, pure, hpos, hgt0, ↓reduceIte]
        have ho := writeAtOverlay_preserves_prefix d.disk d.pending[0]!.off
          (flipByteAt d.pending[0]!.data (rng.nextRange d.pending[0]!.data.size).1
            ((1 : UInt8) <<< ((rng.nextRange d.pending[0]!.data.size).2.nextRange 8).1.toUInt8))
        refine ⟨Nat.le_trans hsync ho.1, trivial, trivial, ?_⟩
        intro i hi
        exact ho.2 i (Nat.lt_of_lt_of_le hi hoff) (Nat.lt_of_lt_of_le hi hsync)
      · simp only [Id.run, pure, hpos, hgt0, ↓reduceIte]
        exact ⟨hsync, trivial, trivial, fun _ _ => trivial⟩
    · simp only [Id.run, pure, hpos, ↓reduceIte]
      exact ⟨hsync, trivial, trivial, fun _ _ => trivial⟩
  | crashBeforeFsync =>
    unfold SimDisk.injectFault
    simp only [Id.run, pure, bind]
    have h := crashBeforeFsync_loop_inv d.pending d.disk d.syncedBytes rng DstRng.nextRange hsync hpend
    exact ⟨h.1, trivial, trivial, h.2⟩

end StoreDstProofs

end Proofs.Zui.StoreIndex
