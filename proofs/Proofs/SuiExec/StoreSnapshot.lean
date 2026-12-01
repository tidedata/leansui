import Proofs.Prelude
import Sui.Store
import Sui.Snapshot

/-!
# Formal Verification of Persistent Store & Formal Snapshots (`Sui.Store`, `Sui.Snapshot`)

Zero-`sorry`, zero-custom-axiom, kernel-checked Lean 4 proofs directly over the production
definitions in `Sui.Store` and `Sui.Snapshot`.

## Major Theorems Proved
### 1. Binary Framing & Endianness Codecs
- Universal byte-exact round-trips `Fast.le32` / `Fast.push32`, `Fast.le64` / `Fast.push64`,
  `Sui.Snapshot.be32` / `Sui.Snapshot.pushBe32`, and `Sui.Snapshot.be64` / `Sui.Snapshot.pushBe64`
  even when embedded inside arbitrary larger buffers.

### 2. Persistent Crash-Safe Store (`Sui.Store`)
- Pairwise distinctness of all 4 binary framing magics (`LSUI`, `OBJ1`, `CPK1`, `LIDX`) and all 3
  record kinds (`Put`, `Delete`, `Wrap`).
- `wrappedDigest` (32 bytes of `88`, distinct from `zero32`), `wrappedObjectBytes` (exact length
  `id.size + 41` and exact embedded fields), and `objectDigestBytes` (32-byte BLAKE2b-256 digest).
- `appendObjRecordTo`, `encodeObjRecord`, and `encodeCpRecord`: exact framed record sizes,
  embedded magic/kind/id/version/digest/length/payload slices, and trailing CRC-32C checksum!
- `encodeManifest`: exact 85-byte layout, magic, version, `hasHead`, `headSeq`, `epoch`,
  `liveCount`, 32-byte `ecmhBytes`, `objLogSize`, `cpLogSize`, and trailing CRC-32C checksum.
- `decodeManifest`: rejects wrong length, wrong magic, wrong format version, any CRC-32C mismatch,
  and any invalid Ristretto255 ECMH point; full soundness theorem recovering all fields on `some m`.
- `encodeIndex` / `decodeIndex`: exact size formula `40 + 86*|live| + 84*|vers| + 28*|cps|`;
  `decodeIndex` rejects truncated `< 40`, wrong magic/version, CRC-32C mismatch, log-size mismatch,
  and length mismatch.
- `applyObjIndex`: version monotonicity guard (stale writes/deletes with `version < old.version`
  never overwrite `live` or `ecmh`); non-ECMH mode (`trackEcmh = false`) preserves `ecmh` identically;
  `openMemory` initial state invariants; `objectKeySlice` / `objectKeyValidated` rejection bounds;
  `arrayContainsId` exact existential characterization.

### 3. Mysten Formal Snapshots (`Sui.Snapshot`)
- Distinctness of `manifestMagic`, `objectMagic`, `referenceMagic`, file types, and compression tags;
  `FileMeta.fileName` `.obj`/`.ref` suffix guarantees; `decompressFile` identity & rejection guards.
- `allWrappedBytes`: exact universal characterization `∀ i < 32, b[off + i]! = 88`, verified on
  `wrappedDigest` (`true`) and `zero32` (`false`).
- `parseManifestResult` / `parseManifest`: rejects `< 36` bytes, bad magic, SHA3-256 checksum
  mismatch, bad enum variant; full soundness theorem proving `ok = true` implies `raw.size ≥ 36`,
  exact `manifestMagic`, exact SHA3-256 checksum match, `snapshotVersion = 1`, `addressLength = 32`,
  and `parseManifest raw = some r.manifest`.
- `partitionLess`: strict total order (irreflexive, asymmetric, transitive, trichotomous) on `(bucket, part)`.
- `partitionsOf`: empty manifest produces `#[]`; singleton manifest rejected as unpaired;
  duplicate obj/ref pair rejected; valid paired `(obj, ref)` produces exact single partition.
- `checkPartition`: rejects object/reference SHA3-256 mismatch, decompression errors, bad magics,
  and non-multiple-of-72 reference files.
- `framePartitionEntries`: exact framed byte size conservation formula across all entries.
- `encodeWorkerReport` / `decodeWorkerReport`: rejects `< 53` bytes, exact size `53 + err.toUTF8.size`,
  and full lossless round-trip recovering `ok`, `objCount`, `wrappedCount`, and `ecmhBytes`!
- `zstdWrapRaw` RFC 8878 empty frame header verification (`0xFD2FB528`, 13 bytes);
  `commitmentOfSummary` non-end-of-epoch guard.
-/

namespace Proofs.SuiExec.StoreSnapshot

-- ============================================================================
-- SECTION 0: Shared ByteArray, Little-Endian & Big-Endian Codec Lemmas
-- ============================================================================

private theorem byteArray_getElem_push (b : ByteArray) (x : UInt8) (i : Nat) (h : i < (b.push x).size) :
    (b.push x)[i] = if hi : i < b.size then b[i] else x := by
  cases b with
  | mk d =>
    change (d.push x)[i] = if hi : i < d.size then d[i] else x
    rw [Array.getElem_push]

private theorem byteArray_get!_push (b : ByteArray) (x : UInt8) (i : Nat) :
    (b.push x)[i]! = if i < b.size then b[i]! else if i = b.size then x else 0 := by
  by_cases h1 : i < b.size
  · have h2 : i < (b.push x).size := by rw [ByteArray.size_push]; omega
    simp only [h1, ↓reduceIte]
    rw [getElem!_pos _ i h2, getElem!_pos _ i h1, byteArray_getElem_push b x i h2]
    simp [h1]
  · by_cases h2 : i = b.size
    · subst h2
      have hlt : b.size < (b.push x).size := by rw [ByteArray.size_push]; omega
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [getElem!_pos _ b.size hlt, byteArray_getElem_push b x b.size hlt]
      simp
    · have hnot : ¬ (i < (b.push x).size) := by rw [ByteArray.size_push]; omega
      simp only [h1, h2, ↓reduceIte]
      rw [getElem!_neg _ i hnot]; rfl

private theorem byteArray_get!_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos _ i h1, getElem!_pos _ i h, ByteArray.getElem_append_left h]

private theorem byteArray_get!_append_right (a b : ByteArray) (i : Nat) (h1 : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b)[i]! = b[i - a.size]! := by
  have hlt : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have hlt2 : i - a.size < b.size := by omega
  rw [getElem!_pos _ i hlt, getElem!_pos _ (i - a.size) hlt2, ByteArray.getElem_append_right h1]

private theorem byteArray_extract_append_left (a b : ByteArray) (s e : Nat) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · change ((a ++ b).extract s e).size = (a.extract s e).size
    rw [ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_append]
    omega
  · intro i h1 h2
    have hi1 : i < ((a ++ b).extract s e).size := h1
    have hi2 : i < (a.extract s e).size := h2
    change ((a ++ b).extract s e)[i]'hi1 = (a.extract s e)[i]'hi2
    rw [ByteArray.getElem_extract hi1, ByteArray.getElem_extract hi2]
    have hs : s + i < a.size := by
      rw [ByteArray.size_extract] at hi2; omega
    exact ByteArray.getElem_append_left hs

private theorem byteArray_extract_self (a : ByteArray) : a.extract 0 a.size = a := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · change (a.extract 0 a.size).size = a.size
    rw [ByteArray.size_extract]; omega
  · intro i h1 h2
    have hi1 : i < (a.extract 0 a.size).size := h1
    change (a.extract 0 a.size)[i]'hi1 = a[i]'h2
    rw [ByteArray.getElem_extract hi1]; simp

private theorem byteArray_extract_append_end (pre mid : ByteArray) :
    (pre ++ mid).extract pre.size (pre.size + mid.size) = mid := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · change ((pre ++ mid).extract pre.size (pre.size + mid.size)).size = mid.size
    rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i h1 h2
    have hi1 : i < ((pre ++ mid).extract pre.size (pre.size + mid.size)).size := h1
    change ((pre ++ mid).extract pre.size (pre.size + mid.size))[i]'hi1 = mid[i]'h2
    rw [ByteArray.getElem_extract hi1, ByteArray.getElem_append_right (by omega)]
    simp [show pre.size + i - pre.size = i by omega]

private theorem byteArray_extract_middle (pre mid suf : ByteArray) :
    (pre ++ mid ++ suf).extract pre.size (pre.size + mid.size) = mid := by
  rw [byteArray_extract_append_left (pre ++ mid) suf pre.size (pre.size + mid.size)
        (by rw [ByteArray.size_append]; omega)]
  apply Proofs.byteArray_ext
  apply Array.ext
  · change ((pre ++ mid).extract pre.size (pre.size + mid.size)).size = mid.size
    rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i h1 h2
    have hi1 : i < ((pre ++ mid).extract pre.size (pre.size + mid.size)).size := h1
    change ((pre ++ mid).extract pre.size (pre.size + mid.size))[i]'hi1 = mid[i]'h2
    rw [ByteArray.getElem_extract hi1]
    rw [ByteArray.getElem_append_right (by omega)]
    have hsub : pre.size + i - pre.size = i := by omega
    simp [hsub]

private theorem byteArray_extract_push_left (a : ByteArray) (x : UInt8) (s e : Nat) (he : e ≤ a.size) :
    (a.push x).extract s e = a.extract s e := by
  apply Proofs.byteArray_ext
  apply Array.ext
  · change ((a.push x).extract s e).size = (a.extract s e).size
    rw [ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_push]; omega
  · intro i h1 h2
    have hi1 : i < ((a.push x).extract s e).size := h1
    have hi2 : i < (a.extract s e).size := h2
    change ((a.push x).extract s e)[i]'hi1 = (a.extract s e)[i]'hi2
    rw [ByteArray.getElem_extract hi1, ByteArray.getElem_extract hi2]
    have hs : s + i < a.size := by rw [ByteArray.size_extract] at hi2; omega
    have hsp : s + i < (a.push x).size := by rw [ByteArray.size_push]; omega
    rw [byteArray_getElem_push a x (s + i) hsp]
    simp [hs]

private theorem byte_push_eq (b : ByteArray) (x : UInt8) (i : Nat) :
    Fast.byte (b.push x) i =
      if i < b.size then Fast.byte b i else if i = b.size then x.toUInt64 else 0 := by
  unfold Fast.byte
  by_cases h1 : i < b.size
  · have h2 : i < (b.push x).size := by rw [ByteArray.size_push]; omega
    simp only [h1, h2, ↓reduceIte]
    rw [byteArray_get!_push]; simp [h1]
  · by_cases h2 : i = b.size
    · subst h2
      have hlt : b.size < (b.push x).size := by rw [ByteArray.size_push]; omega
      simp only [Nat.lt_irrefl, hlt, ↓reduceIte]
      rw [byteArray_get!_push]; simp
    · have hnot : ¬ (i < b.size + 1) := by omega
      simp [h1, h2, ByteArray.size_push, hnot]

private theorem byte_push_lt (b : ByteArray) (x : UInt8) (i : Nat) (h : i < b.size) :
    Fast.byte (b.push x) i = Fast.byte b i := by
  rw [byte_push_eq]; simp [h]

private theorem byte_push_end (b : ByteArray) (x : UInt8) :
    Fast.byte (b.push x) b.size = x.toUInt64 := by
  rw [byte_push_eq]; simp

private theorem get!_push_lt (b : ByteArray) (x : UInt8) (i : Nat) (h : i < b.size) :
    (b.push x)[i]! = b[i]! := by
  rw [byteArray_get!_push]; simp [h]

private theorem get!_push_end (b : ByteArray) (x : UInt8) :
    (b.push x)[b.size]! = x := by
  rw [byteArray_get!_push]; simp

private theorem byte_push4 (b : ByteArray) (a0 a1 a2 a3 : UInt8) :
    let c := (((b.push a0).push a1).push a2).push a3
    Fast.byte c b.size = a0.toUInt64 ∧
    Fast.byte c (b.size + 1) = a1.toUInt64 ∧
    Fast.byte c (b.size + 2) = a2.toUInt64 ∧
    Fast.byte c (b.size + 3) = a3.toUInt64 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega), byte_push_end]
  · rw [byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        show b.size + 1 = (b.push a0).size from (ByteArray.size_push ..).symm, byte_push_end]
  · rw [byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        show b.size + 2 = ((b.push a0).push a1).size by simp [ByteArray.size_push], byte_push_end]
  · rw [show b.size + 3 = (((b.push a0).push a1).push a2).size by simp [ByteArray.size_push], byte_push_end]

private theorem get!_push4 (b : ByteArray) (a0 a1 a2 a3 : UInt8) :
    let c := (((b.push a0).push a1).push a2).push a3
    c[b.size]! = a0 ∧ c[b.size + 1]! = a1 ∧ c[b.size + 2]! = a2 ∧ c[b.size + 3]! = a3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega), get!_push_end]
  · rw [get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        show b.size + 1 = (b.push a0).size from (ByteArray.size_push ..).symm, get!_push_end]
  · rw [get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        show b.size + 2 = ((b.push a0).push a1).size by simp [ByteArray.size_push], get!_push_end]
  · rw [show b.size + 3 = (((b.push a0).push a1).push a2).size by simp [ByteArray.size_push], get!_push_end]

private theorem byte_push8 (b : ByteArray) (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    let c := (((((((b.push a0).push a1).push a2).push a3).push a4).push a5).push a6).push a7
    Fast.byte c (b.size + 0) = a0.toUInt64 ∧
    Fast.byte c (b.size + 1) = a1.toUInt64 ∧
    Fast.byte c (b.size + 2) = a2.toUInt64 ∧
    Fast.byte c (b.size + 3) = a3.toUInt64 ∧
    Fast.byte c (b.size + 4) = a4.toUInt64 ∧
    Fast.byte c (b.size + 5) = a5.toUInt64 ∧
    Fast.byte c (b.size + 6) = a6.toUInt64 ∧
    Fast.byte c (b.size + 7) = a7.toUInt64 := by
  have h1 := byte_push4 b a0 a1 a2 a3
  have h2 := byte_push4 ((((b.push a0).push a1).push a2).push a3) a4 a5 a6 a7
  have hs4 : ((((b.push a0).push a1).push a2).push a3).size = b.size + 4 := by simp [ByteArray.size_push]
  rw [hs4] at h2
  refine ⟨?_, ?_, ?_, ?_, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  · rw [Nat.add_zero, byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega)]; exact h1.1
  · rw [byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega)]; exact h1.2.1
  · rw [byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega)]; exact h1.2.2.1
  · rw [byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        byte_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega)]; exact h1.2.2.2

private theorem get!_push8 (b : ByteArray) (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    let c := (((((((b.push a0).push a1).push a2).push a3).push a4).push a5).push a6).push a7
    c[b.size + 0]! = a0 ∧ c[b.size + 1]! = a1 ∧ c[b.size + 2]! = a2 ∧ c[b.size + 3]! = a3 ∧
    c[b.size + 4]! = a4 ∧ c[b.size + 5]! = a5 ∧ c[b.size + 6]! = a6 ∧ c[b.size + 7]! = a7 := by
  have h1 := get!_push4 b a0 a1 a2 a3
  have h2 := get!_push4 ((((b.push a0).push a1).push a2).push a3) a4 a5 a6 a7
  have hs4 : ((((b.push a0).push a1).push a2).push a3).size = b.size + 4 := by simp [ByteArray.size_push]
  rw [hs4] at h2
  refine ⟨?_, ?_, ?_, ?_, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  · rw [Nat.add_zero, get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega)]; exact h1.1
  · rw [get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega)]; exact h1.2.1
  · rw [get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega)]; exact h1.2.2.1
  · rw [get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega),
        get!_push_lt _ _ _ (by simp only [ByteArray.size_push]; omega)]; exact h1.2.2.2

private theorem byte_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    Fast.byte (a ++ b) i = Fast.byte a i := by
  unfold Fast.byte
  have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [h1, h, ↓reduceIte, byteArray_get!_append_left a b i h]

private theorem le32_append_left (a b : ByteArray) (off : Nat) (h : off + 4 ≤ a.size) :
    Fast.le32 (a ++ b) off = Fast.le32 a off := by
  unfold Fast.le32
  rw [byte_append_left a b off (by omega),
      byte_append_left a b (off + 1) (by omega),
      byte_append_left a b (off + 2) (by omega),
      byte_append_left a b (off + 3) (by omega)]

private theorem le32_push_left (a : ByteArray) (x : UInt8) (off : Nat) (h : off + 4 ≤ a.size) :
    Fast.le32 (a.push x) off = Fast.le32 a off := by
  unfold Fast.le32
  simp only [byte_push_eq]
  have h0 : off < a.size := by omega
  have h1 : off + 1 < a.size := by omega
  have h2 : off + 2 < a.size := by omega
  have h3 : off + 3 < a.size := by omega
  simp [h0, h1, h2, h3]

private theorem le32_push16_left (a : ByteArray) (v : UInt64) (off : Nat) (h : off + 4 ≤ a.size) :
    Fast.le32 (Fast.push16 a v) off = Fast.le32 a off := by
  unfold Fast.push16
  rw [le32_push_left _ _ off (by rw [ByteArray.size_push]; omega), le32_push_left a _ off h]

private theorem le32_push32_left (a : ByteArray) (v : UInt64) (off : Nat) (h : off + 4 ≤ a.size) :
    Fast.le32 (Fast.push32 a v) off = Fast.le32 a off := by
  unfold Fast.push32
  rw [le32_push16_left _ _ off (by simp [Fast.push16, ByteArray.size_push]; omega),
      le32_push16_left a _ off h]

private theorem le32_push64_left (a : ByteArray) (v : UInt64) (off : Nat) (h : off + 4 ≤ a.size) :
    Fast.le32 (Fast.push64 a v) off = Fast.le32 a off := by
  unfold Fast.push64
  rw [le32_push32_left _ _ off (by simp [Fast.push32, Fast.push16, ByteArray.size_push]; omega),
      le32_push32_left a _ off h]

private theorem le64_congr (a b : ByteArray) (off : Nat)
    (h : ∀ k < 8, Fast.byte a (off + k) = Fast.byte b (off + k)) :
    Fast.le64 a off = Fast.le64 b off := by
  unfold Fast.le64
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have h0 : Fast.byte a (off + 0) = Fast.byte b (off + 0) := h 0 (by omega)
  have h1 : Fast.byte a (off + 1) = Fast.byte b (off + 1) := h 1 (by omega)
  have h2 : Fast.byte a (off + 2) = Fast.byte b (off + 2) := h 2 (by omega)
  have h3 : Fast.byte a (off + 3) = Fast.byte b (off + 3) := h 3 (by omega)
  have h4 : Fast.byte a (off + 4) = Fast.byte b (off + 4) := h 4 (by omega)
  have h5 : Fast.byte a (off + 5) = Fast.byte b (off + 5) := h 5 (by omega)
  have h6 : Fast.byte a (off + 6) = Fast.byte b (off + 6) := h 6 (by omega)
  have h7 : Fast.byte a (off + 7) = Fast.byte b (off + 7) := h 7 (by omega)
  have hr : List.range' 0 ((8 - 0 + 1 - 1) / 1) 1 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]
  simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem le64_append_left (a b : ByteArray) (off : Nat) (h : off + 8 ≤ a.size) :
    Fast.le64 (a ++ b) off = Fast.le64 a off :=
  le64_congr _ _ off fun k hk => byte_append_left a b (off + k) (by omega)

private theorem le64_push_left (a : ByteArray) (x : UInt8) (off : Nat) (h : off + 8 ≤ a.size) :
    Fast.le64 (a.push x) off = Fast.le64 a off :=
  le64_congr _ _ off fun k hk => by rw [byte_push_eq]; simp [show off + k < a.size by omega]

private theorem le64_push16_left (a : ByteArray) (v : UInt64) (off : Nat) (h : off + 8 ≤ a.size) :
    Fast.le64 (Fast.push16 a v) off = Fast.le64 a off := by
  unfold Fast.push16
  rw [le64_push_left _ _ off (by rw [ByteArray.size_push]; omega), le64_push_left a _ off h]

private theorem le64_push32_left (a : ByteArray) (v : UInt64) (off : Nat) (h : off + 8 ≤ a.size) :
    Fast.le64 (Fast.push32 a v) off = Fast.le64 a off := by
  unfold Fast.push32
  rw [le64_push16_left _ _ off (by simp [Fast.push16, ByteArray.size_push]; omega),
      le64_push16_left a _ off h]

private theorem le64_push64_left (a : ByteArray) (v : UInt64) (off : Nat) (h : off + 8 ≤ a.size) :
    Fast.le64 (Fast.push64 a v) off = Fast.le64 a off := by
  unfold Fast.push64
  rw [le64_push32_left _ _ off (by simp [Fast.push32, Fast.push16, ByteArray.size_push]; omega),
      le64_push32_left a _ off h]

private theorem size_push16 (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  simp [Fast.push16, ByteArray.size_push]

private theorem size_push32 (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  simp [Fast.push32, Fast.push16, ByteArray.size_push]

private theorem size_push64 (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  simp [Fast.push64, Fast.push32, Fast.push16, ByteArray.size_push]

private theorem nat_or_mul_pow2 (x z k : Nat) (hx : x < 2 ^ k) :
    (x ||| (z * 2 ^ k)) = x + z * 2 ^ k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ k ih =>
    have hdiv := Nat.div_add_mod (x ||| (z * 2 ^ (k + 1))) 2
    have hpow : z * 2 ^ (k + 1) = (z * 2 ^ k) * 2 := by rw [Nat.pow_succ, ← Nat.mul_assoc]
    have hdiv2 : (x ||| (z * 2 ^ (k + 1))) / 2 = x / 2 ||| (z * 2 ^ k) := by
      have : ∀ n, n / 2 = n >>> 1 := fun n => by rw [Nat.shiftRight_eq_div_pow]
      rw [this, Nat.shiftRight_or_distrib, ← this, ← this, hpow, Nat.mul_div_cancel _ (by decide)]
    have hmod2 : (x ||| (z * 2 ^ (k + 1))) % 2 = x % 2 := by
      have : ∀ n, n % 2 = n &&& 1 := fun n => (Nat.and_one_is_mod n).symm
      rw [this, Nat.and_or_distrib_right, ← this, ← this, hpow, Nat.mul_mod_left, Nat.or_zero]
    have hih := ih (x / 2) (by rw [Nat.pow_succ] at hx; omega)
    rw [hdiv2, hih, hmod2] at hdiv
    omega

private theorem u64_byte_shr (v : UInt64) (a c : UInt64) (ha : a.toNat < 64) (hc : c.toNat < 64)
    (hac : a.toNat + c.toNat < 64) :
    (v >>> a) >>> c = v >>> (a + c) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
      UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : a.toNat + c.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hac,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem u64_byte_toNat (v : UInt64) (k : Nat) (hk : k < 8) :
    ((v >>> (8 * k).toUInt64).toUInt8.toUInt64).toNat = (v.toNat / 2 ^ (8 * k)) % 256 := by
  have h8k : ((8 * k).toUInt64).toNat = 8 * k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h8k,
      Nat.mod_eq_of_lt (by omega : 8 * k < 64), Nat.shiftRight_eq_div_pow]

private theorem u64_byte_toNat_shift (v s : UInt64) (hs : s.toNat < 64) :
    ((v >>> s).toUInt8.toUInt64).toNat = (v.toNat / 2 ^ s.toNat) % 256 := by
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]

private theorem u64_byte_reconstruct (n : Nat) (hn : n < 2 ^ 64) :
    n % 256 + (n / 2 ^ 8 % 256) * 2 ^ 8 + (n / 2 ^ 16 % 256) * 2 ^ 16 +
      (n / 2 ^ 24 % 256) * 2 ^ 24 + (n / 2 ^ 32 % 256) * 2 ^ 32 +
      (n / 2 ^ 40 % 256) * 2 ^ 40 + (n / 2 ^ 48 % 256) * 2 ^ 48 +
      (n / 2 ^ 56 % 256) * 2 ^ 56 = n := by
  have hstep : ∀ x : Nat, x % 256 + (x / 256) * 256 = x := fun x => by omega
  have hd : ∀ (k : Nat), (n / 2 ^ k) / 256 = n / 2 ^ (k + 8) := fun k => by
    rw [Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
  have h7 : n / 2 ^ 56 % 256 = n / 2 ^ 56 := Nat.mod_eq_of_lt (by omega)
  rw [h7]
  have s6 : n / 2 ^ 48 % 256 + n / 2 ^ 56 * 256 = n / 2 ^ 48 := by rw [← hd 48]; exact hstep _
  have s5 : n / 2 ^ 40 % 256 + n / 2 ^ 48 * 256 = n / 2 ^ 40 := by rw [← hd 40]; exact hstep _
  have s4 : n / 2 ^ 32 % 256 + n / 2 ^ 40 * 256 = n / 2 ^ 32 := by rw [← hd 32]; exact hstep _
  have s3 : n / 2 ^ 24 % 256 + n / 2 ^ 32 * 256 = n / 2 ^ 24 := by rw [← hd 24]; exact hstep _
  have s2 : n / 2 ^ 16 % 256 + n / 2 ^ 24 * 256 = n / 2 ^ 16 := by rw [← hd 16]; exact hstep _
  have s1 : n / 2 ^ 8 % 256 + n / 2 ^ 16 * 256 = n / 2 ^ 8 := by rw [← hd 8]; exact hstep _
  have s0 : n % 256 + n / 2 ^ 8 * 256 = n := hstep n
  omega

/-- Exact round-trip: `Fast.le32 (Fast.push32 b v.toUInt64) b.size = v.toUInt64` for EVERY `v : UInt32`. -/
theorem fast_le32_push32 (b : ByteArray) (v : UInt32) :
    Fast.le32 (Fast.push32 b v.toUInt64) b.size = v.toUInt64 := by
  have hb4 := byte_push4 b v.toUInt64.toUInt8 (v.toUInt64 >>> 8).toUInt8
    (v.toUInt64 >>> 16).toUInt8 ((v.toUInt64 >>> 16) >>> 8).toUInt8
  have h16_8 : (v.toUInt64 >>> 16) >>> 8 = v.toUInt64 >>> 24 :=
    u64_byte_shr v.toUInt64 16 8 (by decide) (by decide) (by decide)
  unfold Fast.le32 Fast.push32 Fast.push16
  rw [hb4.1, hb4.2.1, hb4.2.2.1, hb4.2.2.2, h16_8]
  have hshl : ∀ (x : UInt64) (s : UInt64), x.toNat < 256 → s.toNat ≤ 56 →
      (x <<< s).toNat = x.toNat * 2 ^ s.toNat := by
    intro x s hx hs
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : s.toNat < 64), Nat.shiftLeft_eq]
    have hp : 2 ^ s.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hs
    have hlt1 : x.toNat * 2 ^ s.toNat < 256 * 2 ^ 56 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left 256 hp)
    exact Nat.mod_eq_of_lt (by omega)
  apply UInt64.toNat_inj.mp
  repeat rw [UInt64.toNat_or]
  have hn0 : (v.toUInt64.toUInt8.toUInt64).toNat = v.toUInt64.toNat % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  have hn1 : ((v.toUInt64 >>> 8).toUInt8.toUInt64).toNat = (v.toUInt64.toNat / 2 ^ 8) % 256 :=
    u64_byte_toNat_shift v.toUInt64 8 (by decide)
  have hn2 : ((v.toUInt64 >>> 16).toUInt8.toUInt64).toNat = (v.toUInt64.toNat / 2 ^ 16) % 256 :=
    u64_byte_toNat_shift v.toUInt64 16 (by decide)
  have hn3 : ((v.toUInt64 >>> 24).toUInt8.toUInt64).toNat = (v.toUInt64.toNat / 2 ^ 24) % 256 :=
    u64_byte_toNat_shift v.toUInt64 24 (by decide)
  rw [hshl _ 8 (by omega) (by decide), hshl _ 16 (by omega) (by decide), hshl _ 24 (by omega) (by decide)]
  simp only [show (8 : UInt64).toNat = 8 from rfl, show (16 : UInt64).toNat = 16 from rfl,
             show (24 : UInt64).toNat = 24 from rfl]
  rw [hn0, hn1, hn2, hn3]
  rw [nat_or_mul_pow2 _ _ 8 (by omega),
      nat_or_mul_pow2 _ _ 16 (by omega),
      nat_or_mul_pow2 _ _ 24 (by omega)]
  have hvlt : v.toUInt64.toNat < 2 ^ 32 := by
    rw [UInt32.toNat_toUInt64]; exact v.toNat_lt
  omega

/-- Exact round-trip: `Fast.le64 (Fast.push64 b v) b.size = v` for EVERY `v : UInt64`. -/
theorem fast_le64_push64 (b : ByteArray) (v : UInt64) :
    Fast.le64 (Fast.push64 b v) b.size = v := by
  have hb8 := byte_push8 b v.toUInt8 (v >>> 8).toUInt8 (v >>> 16).toUInt8 ((v >>> 16) >>> 8).toUInt8
    (v >>> 32).toUInt8 ((v >>> 32) >>> 8).toUInt8 ((v >>> 32) >>> 16).toUInt8 (((v >>> 32) >>> 16) >>> 8).toUInt8
  have h16_8 : (v >>> 16) >>> 8 = v >>> 24 := u64_byte_shr v 16 8 (by decide) (by decide) (by decide)
  have h32_8 : (v >>> 32) >>> 8 = v >>> 40 := u64_byte_shr v 32 8 (by decide) (by decide) (by decide)
  have h32_16 : (v >>> 32) >>> 16 = v >>> 48 := u64_byte_shr v 32 16 (by decide) (by decide) (by decide)
  have h48_8 : (v >>> 48) >>> 8 = v >>> 56 := u64_byte_shr v 48 8 (by decide) (by decide) (by decide)
  unfold Fast.le64 Fast.push64 Fast.push32 Fast.push16
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hr : List.range' 0 ((8 - 0 + 1 - 1) / 1) 1 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]
  simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure]
  rw [hb8.1, hb8.2.1, hb8.2.2.1, hb8.2.2.2.1, hb8.2.2.2.2.1, hb8.2.2.2.2.2.1,
      hb8.2.2.2.2.2.2.1, hb8.2.2.2.2.2.2.2, h16_8, h32_8, h32_16, h48_8]
  have hshl : ∀ (x : UInt64) (s : UInt64), x.toNat < 256 → s.toNat ≤ 56 →
      (x <<< s).toNat = x.toNat * 2 ^ s.toNat := by
    intro x s hx hs
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : s.toNat < 64), Nat.shiftLeft_eq]
    have hp : 2 ^ s.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hs
    have hlt1 : x.toNat * 2 ^ s.toNat < 256 * 2 ^ 56 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left 256 hp)
    exact Nat.mod_eq_of_lt (by omega)
  apply UInt64.toNat_inj.mp
  repeat rw [UInt64.toNat_or]
  have hn0 : (v.toUInt8.toUInt64).toNat = v.toNat % 256 := by
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  have hn1 : ((v >>> 8).toUInt8.toUInt64).toNat = (v.toNat / 2 ^ 8) % 256 := u64_byte_toNat_shift v 8 (by decide)
  have hn2 : ((v >>> 16).toUInt8.toUInt64).toNat = (v.toNat / 2 ^ 16) % 256 := u64_byte_toNat_shift v 16 (by decide)
  have hn3 : ((v >>> 24).toUInt8.toUInt64).toNat = (v.toNat / 2 ^ 24) % 256 := u64_byte_toNat_shift v 24 (by decide)
  have hn4 : ((v >>> 32).toUInt8.toUInt64).toNat = (v.toNat / 2 ^ 32) % 256 := u64_byte_toNat_shift v 32 (by decide)
  have hn5 : ((v >>> 40).toUInt8.toUInt64).toNat = (v.toNat / 2 ^ 40) % 256 := u64_byte_toNat_shift v 40 (by decide)
  have hn6 : ((v >>> 48).toUInt8.toUInt64).toNat = (v.toNat / 2 ^ 48) % 256 := u64_byte_toNat_shift v 48 (by decide)
  have hn7 : ((v >>> 56).toUInt8.toUInt64).toNat = (v.toNat / 2 ^ 56) % 256 := u64_byte_toNat_shift v 56 (by decide)
  rw [hshl _ (8 * 0 : Nat).toUInt64 (by omega) (by decide),
      hshl _ (8 * 1 : Nat).toUInt64 (by omega) (by decide),
      hshl _ (8 * 2 : Nat).toUInt64 (by omega) (by decide),
      hshl _ (8 * 3 : Nat).toUInt64 (by omega) (by decide),
      hshl _ (8 * 4 : Nat).toUInt64 (by omega) (by decide),
      hshl _ (8 * 5 : Nat).toUInt64 (by omega) (by decide),
      hshl _ (8 * 6 : Nat).toUInt64 (by omega) (by decide),
      hshl _ (8 * 7 : Nat).toUInt64 (by omega) (by decide)]
  simp only [show ((8 * 0 : Nat).toUInt64).toNat = 0 from rfl,
             show ((8 * 1 : Nat).toUInt64).toNat = 8 from rfl,
             show ((8 * 2 : Nat).toUInt64).toNat = 16 from rfl,
             show ((8 * 3 : Nat).toUInt64).toNat = 24 from rfl,
             show ((8 * 4 : Nat).toUInt64).toNat = 32 from rfl,
             show ((8 * 5 : Nat).toUInt64).toNat = 40 from rfl,
             show ((8 * 6 : Nat).toUInt64).toNat = 48 from rfl,
             show ((8 * 7 : Nat).toUInt64).toNat = 56 from rfl,
             show (0 : UInt64).toNat = 0 from rfl, Nat.zero_or]
  rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
  rw [Nat.pow_zero, Nat.mul_one,
      nat_or_mul_pow2 _ _ 8 (by omega),
      nat_or_mul_pow2 _ _ 16 (by omega),
      nat_or_mul_pow2 _ _ 24 (by omega),
      nat_or_mul_pow2 _ _ 32 (by omega),
      nat_or_mul_pow2 _ _ 40 (by omega),
      nat_or_mul_pow2 _ _ 48 (by omega),
      nat_or_mul_pow2 _ _ 56 (by omega)]
  exact u64_byte_reconstruct v.toNat v.toNat_lt

-- ============================================================================
-- SECTION 1: `Sui.Store` — Persistent WAL Framing, CRC-32C & Index Invariants
-- ============================================================================

open Sui.Store

/-- All four binary format magics (`manifestMagic`, `objRecMagic`, `cpRecMagic`, `idxMagic`) are
pairwise distinct, and all three record kinds (`recKindPut`, `recKindDelete`, `recKindWrap`) are
pairwise distinct. -/
theorem store_magics_and_kinds_distinct :
    manifestMagic ≠ objRecMagic ∧ manifestMagic ≠ cpRecMagic ∧ manifestMagic ≠ idxMagic ∧
    objRecMagic ≠ cpRecMagic ∧ objRecMagic ≠ idxMagic ∧ cpRecMagic ≠ idxMagic ∧
    recKindPut ≠ recKindDelete ∧ recKindPut ≠ recKindWrap ∧ recKindDelete ≠ recKindWrap := by
  decide

/-- `wrappedDigest` has exact length 32, every byte equals `88`, and it differs from `zero32`. -/
theorem wrappedDigest_spec :
    wrappedDigest.size = 32 ∧
    (∀ i < 32, wrappedDigest[i]! = 88) ∧
    wrappedDigest ≠ zero32 := by
  have h1 : wrappedDigest.size = 32 := by
    unfold wrappedDigest
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    have hr : List.range' 0 ((32 - 0 + 1 - 1) / 1) 1 = List.range' 0 32 1 := rfl
    rw [hr]
    have hloop : ∀ (l : List Nat) (b : ByteArray),
        ((forIn (m := Id) l b (fun _ out => ForInStep.yield (out.push 88))).run).size = b.size + l.length := by
      intro l; induction l with
      | nil => intro b; simp [List.forIn_nil, Pure.pure, Id.run]
      | cons _ xs ih =>
        intro b; simp only [List.forIn_cons, Bind.bind, List.length_cons]
        have h := ih (b.push 88); rw [ByteArray.size_push] at h; simp only [Id.run] at h ⊢; omega
    have hres := hloop (List.range' 0 32 1) (ByteArray.emptyWithCapacity 32)
    have h0 : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
    rw [h0, List.length_range'] at hres
    simpa [Id.run] using hres
  have h2 : ∀ i < 32, wrappedDigest[i]! = 88 := by
    unfold wrappedDigest
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    have hloop : ∀ (l : List Nat) (b : ByteArray),
        ∀ i < b.size + l.length,
          ((forIn (m := Id) l b (fun _ out => ForInStep.yield (out.push 88))).run)[i]! =
            if i < b.size then b[i]! else 88 := by
      intro l; induction l with
      | nil =>
        intro b i hi
        simp only [List.length_nil, Nat.add_zero] at hi
        simp [List.forIn_nil, Pure.pure, Id.run, hi]
      | cons _ xs ih =>
        intro b i hi
        simp only [List.forIn_cons, Bind.bind, List.length_cons] at hi ⊢
        have h := ih (b.push 88) i (by rw [ByteArray.size_push]; omega)
        simp only [Id.run] at h ⊢
        rw [h, ByteArray.size_push, byteArray_get!_push]
        by_cases hlt : i < b.size
        · have hlt' : i < b.size + 1 := by omega
          simp [hlt, hlt']
        · by_cases heq : i = b.size
          · subst heq
            have hlt1 : b.size < b.size + 1 := by omega
            simp [hlt1, Nat.lt_irrefl]
          · have hnot : ¬ (i < b.size + 1) := by omega
            simp [hlt, hnot]
    intro i hi
    have hres := hloop (List.range' 0 ((32 - 0 + 1 - 1) / 1) 1) (ByteArray.emptyWithCapacity 32) i (by
      have h0 : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
      have hlen : (List.range' 0 ((32 - 0 + 1 - 1) / 1) 1).length = 32 := by decide
      omega)
    have h0 : (ByteArray.emptyWithCapacity 32).size = 0 := rfl
    rw [h0] at hres
    simpa [Id.run] using hres
  refine ⟨h1, h2, ?_⟩
  intro heq
  have hw0 : wrappedDigest[0]! = 88 := h2 0 (by omega)
  have hz0 : zero32[0]! = 0 := by
    unfold zero32 Fast.zeroed Fast.pushZeros
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    have hloop : ∀ (l : List Nat) (b : ByteArray),
        ∀ i < b.size + l.length,
          ((forIn (m := Id) l b (fun _ out => ForInStep.yield (out.push 0))).run)[i]! =
            if i < b.size then b[i]! else 0 := by
      intro l; induction l with
      | nil =>
        intro b i hi
        simp only [List.length_nil, Nat.add_zero] at hi
        simp [List.forIn_nil, Pure.pure, Id.run, hi]
      | cons _ xs ih =>
        intro b i hi
        simp only [List.forIn_cons, Bind.bind, List.length_cons] at hi ⊢
        have h := ih (b.push 0) i (by rw [ByteArray.size_push]; omega)
        simp only [Id.run] at h ⊢
        rw [h, ByteArray.size_push, byteArray_get!_push]
        by_cases hlt : i < b.size
        · have hlt' : i < b.size + 1 := by omega
          simp [hlt, hlt']
        · by_cases heq' : i = b.size
          · subst heq'
            have hlt1 : b.size < b.size + 1 := by omega
            simp [hlt1, Nat.lt_irrefl]
          · have hnot : ¬ (i < b.size + 1) := by omega
            simp [hlt, hnot]
    have hres := hloop (List.range' 0 ((32 - 0 + 1 - 1) / 1) 1)
      (ByteArray.emptyWithCapacity (if 32 > 32 then 32 else 32)) 0 (by
        have h0 : (ByteArray.emptyWithCapacity (if 32 > 32 then 32 else 32)).size = 0 := rfl
        have hlen : (List.range' 0 ((32 - 0 + 1 - 1) / 1) 1).length = 32 := by decide
        omega)
    have h0 : (ByteArray.emptyWithCapacity (if 32 > 32 then 32 else 32)).size = 0 := rfl
    rw [h0] at hres
    simpa [Id.run] using hres
  rw [heq] at hw0
  rw [hz0] at hw0
  exact absurd hw0 (by decide)

/-- `wrappedObjectBytes id version` has exact size `id.size + 41` (73 bytes for any 32-byte ID). -/
theorem wrappedObjectBytes_size (id : ByteArray) (version : UInt64) :
    (wrappedObjectBytes id version).size = id.size + 41 := by
  unfold wrappedObjectBytes
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hloop : ∀ (l : List Nat) (b : ByteArray),
      ((forIn (m := Id) l b (fun _ out => ForInStep.yield (out.push 88))).run).size = b.size + l.length := by
    intro l; induction l with
    | nil => intro b; simp [List.forIn_nil, Pure.pure, Id.run]
    | cons _ xs ih =>
      intro b; simp only [List.forIn_cons, Bind.bind, List.length_cons]
      have h := ih (b.push 88); rw [ByteArray.size_push] at h; simp only [Id.run] at h ⊢; omega
  have hres := hloop (List.range' 0 ((32 - 0 + 1 - 1) / 1) 1)
    ((Fast.push64 (ByteArray.emptyWithCapacity 73 ++ id) version).push 32)
  have hlen : (List.range' 0 ((32 - 0 + 1 - 1) / 1) 1).length = 32 := by decide
  have h0 : (ByteArray.emptyWithCapacity 73).size = 0 := rfl
  rw [hlen, ByteArray.size_push, size_push64, ByteArray.size_append, h0] at hres
  simp only [Id.run] at hres ⊢
  omega

/-- `objectDigestBytes raw` ALWAYS produces an exact 32-byte BLAKE2b-256 digest. -/
theorem objectDigestBytes_size (raw : ByteArray) :
    (objectDigestBytes raw).size = 32 := by
  unfold objectDigestBytes Blake2b.hash256 Blake2b.hash
  simp [Fast.a64, Blake2b.output, Fast.push64, Fast.push32, Fast.push16,
    ByteArray.size_extract, ByteArray.size_push]

/-- `objectKeySlice` rejects empty/inverted/out-of-bounds slices, and `objectKeyValidated` rejects
any raw buffer failing full `Sui.object` BCS validation. -/
theorem objectKey_guards (b : ByteArray) (off stop : Nat) :
    (off ≥ stop ∨ stop > b.size → (objectKeySlice b off stop).ok = false) ∧
    ((Bcs.finish b (Sui.object b (Bcs.start 0))).err ≠ 0 → (objectKeyValidated b).ok = false) := by
  constructor
  · intro h
    unfold objectKeySlice
    have hb : (decide (off ≥ stop) || decide (stop > b.size)) = true := by
      rcases h with h1 | h2
      · simp [h1]
      · simp [h2]
    simp [Id.run, Pure.pure, hb]
  · intro herr
    unfold objectKeyValidated
    have hb : ((Bcs.finish b (Sui.object b (Bcs.start 0))).err != 0) = true := bne_iff_ne.mpr herr
    simp [hb]

/-- Exact framing invariants of `appendObjRecordTo`:
for any 32-byte `id` and `digest`, appending an object record increases buffer size by
`objHdrLen + payload.size + 4` (`88 + payload.size`), embeds `objRecMagic`, `kind`, `id`,
`version`, `digest`, `payload.size` (mod `2^32`), `payload`, and the exact trailing CRC-32C! -/
theorem appendObjRecordTo_spec (b0 : ByteArray) (kind : UInt8) (id : ByteArray) (version : UInt64)
    (digest payload : ByteArray) (hid : id.size = 32) (hdig : digest.size = 32)
    (hplen : payload.size < 2 ^ 32) :
    let out := appendObjRecordTo b0 kind id version digest payload
    let off := b0.size
    out.size = off + objHdrLen + payload.size + 4 ∧
    Fast.le32 out off = objRecMagic.toUInt64 ∧
    out[off + 4]! = kind ∧
    out.extract (off + 8) (off + 40) = id ∧
    Fast.le64 out (off + 40) = version ∧
    out.extract (off + 48) (off + 80) = digest ∧
    Fast.le32 out (off + 80) = payload.size.toUInt64 ∧
    out.extract (off + objHdrLen) (off + objHdrLen + payload.size) = payload ∧
    Fast.le32 out (off + objHdrLen + payload.size) =
      (Crc32c.hashSlice (out.extract 0 (off + objHdrLen + payload.size)) off (objHdrLen + payload.size)).toUInt64 := by
  let b1 := Fast.push32 b0 objRecMagic.toUInt64
  let b2 := (((b1.push kind).push 0).push 0).push 0
  let b3 := b2 ++ id
  let b4 := Fast.push64 b3 version
  let b5 := b4 ++ digest
  let b6 := Fast.push32 b5 payload.size.toUInt64
  let b7 := b6 ++ payload
  have hs1 : b1.size = b0.size + 4 := size_push32 ..
  have hs2 : b2.size = b0.size + 8 := by simp only [b2, ByteArray.size_push, hs1]
  have hs3 : b3.size = b0.size + 40 := by simp only [b3, ByteArray.size_append, hs2, hid]
  have hs4 : b4.size = b0.size + 48 := by simp only [b4, size_push64, hs3]
  have hs5 : b5.size = b0.size + 80 := by simp only [b5, ByteArray.size_append, hs4, hdig]
  have hs6 : b6.size = b0.size + 84 := by simp only [b6, size_push32, hs5]
  have hs7 : b7.size = b0.size + objHdrLen + payload.size := by
    simp only [b7, ByteArray.size_append, hs6, objHdrLen]
  have hmain : ∀ (crc : UInt32),
      crc = Crc32c.hashSlice b7 b0.size (objHdrLen + payload.size) →
      let out := Fast.push32 b7 crc.toUInt64
      out.size = b0.size + objHdrLen + payload.size + 4 ∧
      Fast.le32 out b0.size = objRecMagic.toUInt64 ∧
      out[b0.size + 4]! = kind ∧
      out.extract (b0.size + 8) (b0.size + 40) = id ∧
      Fast.le64 out (b0.size + 40) = version ∧
      out.extract (b0.size + 48) (b0.size + 80) = digest ∧
      Fast.le32 out (b0.size + 80) = payload.size.toUInt64 ∧
      out.extract (b0.size + objHdrLen) (b0.size + objHdrLen + payload.size) = payload ∧
      Fast.le32 out (b0.size + objHdrLen + payload.size) =
        (Crc32c.hashSlice (out.extract 0 (b0.size + objHdrLen + payload.size)) b0.size (objHdrLen + payload.size)).toUInt64 := by
    intro crc hcrc
    have hpush32_lt : ∀ (a : ByteArray) (v : UInt64) (i : Nat), i < a.size → (Fast.push32 a v)[i]! = a[i]! := by
      intro a v i hi; unfold Fast.push32 Fast.push16
      rw [get!_push_lt _ _ i (by simp [ByteArray.size_push]; omega),
          get!_push_lt _ _ i (by simp [ByteArray.size_push]; omega),
          get!_push_lt _ _ i (by simp [ByteArray.size_push]; omega),
          get!_push_lt a _ i hi]
    have hpush64_lt : ∀ (a : ByteArray) (v : UInt64) (i : Nat), i < a.size → (Fast.push64 a v)[i]! = a[i]! := by
      intro a v i hi; unfold Fast.push64
      rw [hpush32_lt _ _ i (by rw [size_push32]; omega), hpush32_lt a _ i hi]
    have hextract_push32 : ∀ (a : ByteArray) (v : UInt64) (s e : Nat), e ≤ a.size →
        (Fast.push32 a v).extract s e = a.extract s e := by
      intro a v s e he; unfold Fast.push32 Fast.push16
      rw [byteArray_extract_push_left _ _ s e (by simp [ByteArray.size_push]; omega),
          byteArray_extract_push_left _ _ s e (by simp [ByteArray.size_push]; omega),
          byteArray_extract_push_left _ _ s e (by simp [ByteArray.size_push]; omega),
          byteArray_extract_push_left a _ s e he]
    have hextract_push64 : ∀ (a : ByteArray) (v : UInt64) (s e : Nat), e ≤ a.size →
        (Fast.push64 a v).extract s e = a.extract s e := by
      intro a v s e he; unfold Fast.push64
      rw [hextract_push32 _ _ s e (by rw [size_push32]; omega), hextract_push32 a _ s e he]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [size_push32, hs7]
    · rw [le32_push32_left _ _ _ (by rw [hs7]; unfold objHdrLen; omega),
          le32_append_left _ _ _ (by rw [hs6]; omega),
          le32_push32_left _ _ _ (by rw [hs5]; omega),
          le32_append_left _ _ _ (by rw [hs4]; omega),
          le32_push64_left _ _ _ (by rw [hs3]; omega),
          le32_append_left _ _ _ (by rw [hs2]; omega)]
      simp only [b2]
      rw [le32_push_left _ _ _ (by simp [ByteArray.size_push, hs1]),
          le32_push_left _ _ _ (by simp [ByteArray.size_push, hs1]),
          le32_push_left _ _ _ (by simp [ByteArray.size_push, hs1]),
          le32_push_left _ _ _ (by omega)]
      exact fast_le32_push32 b0 objRecMagic
    · rw [hpush32_lt _ _ _ (by rw [hs7]; unfold objHdrLen; omega),
          byteArray_get!_append_left _ _ _ (by rw [hs6]; omega),
          hpush32_lt _ _ _ (by rw [hs5]; omega),
          byteArray_get!_append_left _ _ _ (by rw [hs4]; omega),
          hpush64_lt _ _ _ (by rw [hs3]; omega),
          byteArray_get!_append_left _ _ _ (by rw [hs2]; omega)]
      simp only [b2]
      have h4 := (get!_push4 b1 kind 0 0 0).1
      rw [hs1] at h4; exact h4
    · rw [hextract_push32 _ _ _ _ (by rw [hs7]; unfold objHdrLen; omega),
          byteArray_extract_append_left _ _ _ _ (by rw [hs6]; omega),
          hextract_push32 _ _ _ _ (by rw [hs5]; omega),
          byteArray_extract_append_left _ _ _ _ (by rw [hs4]; omega),
          hextract_push64 _ _ _ _ (by rw [hs3]; omega)]
      rw [show b0.size + 8 = b2.size by omega, show b0.size + 40 = b2.size + id.size by omega]
      exact byteArray_extract_append_end b2 id
    · rw [le64_push32_left _ _ _ (by rw [hs7]; unfold objHdrLen; omega),
          le64_append_left _ _ _ (by rw [hs6]; omega),
          le64_push32_left _ _ _ (by rw [hs5]; omega),
          le64_append_left _ _ _ (by rw [hs4]; omega), ← hs3]
      exact fast_le64_push64 b3 version
    · rw [hextract_push32 _ _ _ _ (by rw [hs7]; unfold objHdrLen; omega),
          byteArray_extract_append_left _ _ _ _ (by rw [hs6]; omega),
          hextract_push32 _ _ _ _ (by rw [hs5]; omega)]
      rw [show b0.size + 48 = b4.size by omega, show b0.size + 80 = b4.size + digest.size by omega]
      exact byteArray_extract_append_end b4 digest
    · rw [le32_push32_left _ _ _ (by rw [hs7]; unfold objHdrLen; omega),
          le32_append_left _ _ _ (by rw [hs6]; omega), ← hs5]
      change Fast.le32 (Fast.push32 b5 payload.size.toUInt64) b5.size = payload.size.toUInt64
      have hpeq : payload.size.toUInt64 = payload.size.toUInt32.toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofNat', UInt32.toNat_toUInt64, UInt32.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hplen]
      rw [hpeq]
      exact fast_le32_push32 b5 payload.size.toUInt32
    · rw [hextract_push32 _ _ _ _ (by rw [hs7]; omega)]
      rw [show b0.size + objHdrLen = b6.size by unfold objHdrLen; omega]
      exact byteArray_extract_append_end b6 payload
    · have hpre : (Fast.push32 b7 crc.toUInt64).extract 0 (b0.size + objHdrLen + payload.size) = b7 := by
        rw [hextract_push32 _ _ _ _ (by rw [hs7]; omega), ← hs7, byteArray_extract_self]
      rw [hpre, ← hs7, fast_le32_push32 b7 crc, hcrc]
  have hdef : appendObjRecordTo b0 kind id version digest payload =
      Fast.push32 b7 (Crc32c.hashSlice b7 b0.size (objHdrLen + payload.size)).toUInt64 := rfl
  rw [hdef]
  exact hmain (Crc32c.hashSlice b7 b0.size (objHdrLen + payload.size)) rfl

/-- Exact framing invariants of `encodeObjRecord` (standalone object record). -/
theorem encodeObjRecord_size (kind : UInt8) (id : ByteArray) (version : UInt64)
    (digest payload : ByteArray) (hid : id.size = 32) (hdig : digest.size = 32)
    (hplen : payload.size < 2 ^ 32) :
    let out := encodeObjRecord kind id version digest payload
    out.size = objHdrLen + payload.size + 4 ∧
    Fast.le32 out 0 = objRecMagic.toUInt64 ∧
    out.extract 8 40 = id ∧
    Fast.le64 out 40 = version ∧
    out.extract 48 80 = digest ∧
    out.extract objHdrLen (objHdrLen + payload.size) = payload := by
  unfold encodeObjRecord
  have h := appendObjRecordTo_spec (ByteArray.emptyWithCapacity (objHdrLen + payload.size + 4))
    kind id version digest payload hid hdig hplen
  have h0 : (ByteArray.emptyWithCapacity (objHdrLen + payload.size + 4)).size = 0 := rfl
  rw [h0] at h
  simp only [Nat.zero_add] at h
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Exact framing invariants of `encodeCpRecord`:
size `cpHdrLen + blob.size + 4`, leading `cpRecMagic`, `seq`, `epoch`, `blobLen`,
exact embedded `blob`, and trailing CRC-32C checksum! -/
theorem encodeCpRecord_spec (seq epoch : UInt64) (blob : ByteArray) (hblen : blob.size < 2 ^ 32) :
    let out := encodeCpRecord seq epoch blob
    out.size = cpHdrLen + blob.size + 4 ∧
    Fast.le32 out 0 = cpRecMagic.toUInt64 ∧
    Fast.le64 out 4 = seq ∧
    Fast.le64 out 12 = epoch ∧
    Fast.le32 out 20 = blob.size.toUInt64 ∧
    out.extract cpHdrLen (cpHdrLen + blob.size) = blob ∧
    Fast.le32 out (cpHdrLen + blob.size) =
      (Crc32c.hash (out.extract 0 (cpHdrLen + blob.size))).toUInt64 := by
  unfold encodeCpRecord
  simp only [Id.run, Pure.pure]
  let b0 := ByteArray.emptyWithCapacity (cpHdrLen + blob.size + 4)
  let b1 := Fast.push32 b0 cpRecMagic.toUInt64
  let b2 := Fast.push64 b1 seq
  let b3 := Fast.push64 b2 epoch
  let b4 := Fast.push32 b3 blob.size.toUInt64
  let b5 := b4 ++ blob
  have hs0 : b0.size = 0 := rfl
  have hs1 : b1.size = 4 := by simp [b1, size_push32, hs0]
  have hs2 : b2.size = 12 := by simp [b2, size_push64, hs1]
  have hs3 : b3.size = 20 := by simp [b3, size_push64, hs2]
  have hs4 : b4.size = 24 := by simp [b4, size_push32, hs3]
  have hs5 : b5.size = cpHdrLen + blob.size := by simp [b5, ByteArray.size_append, hs4, cpHdrLen]
  have hmain : ∀ (crc : UInt32), crc = Crc32c.hash b5 →
      let out := Fast.push32 b5 crc.toUInt64
      out.size = cpHdrLen + blob.size + 4 ∧
      Fast.le32 out 0 = cpRecMagic.toUInt64 ∧
      Fast.le64 out 4 = seq ∧
      Fast.le64 out 12 = epoch ∧
      Fast.le32 out 20 = blob.size.toUInt64 ∧
      out.extract cpHdrLen (cpHdrLen + blob.size) = blob ∧
      Fast.le32 out (cpHdrLen + blob.size) =
        (Crc32c.hash (out.extract 0 (cpHdrLen + blob.size))).toUInt64 := by
    intro crc hcrc
    have hextract_push32 : ∀ (a : ByteArray) (v : UInt64) (s e : Nat), e ≤ a.size →
        (Fast.push32 a v).extract s e = a.extract s e := by
      intro a v s e he; unfold Fast.push32 Fast.push16
      rw [byteArray_extract_push_left _ _ s e (by simp [ByteArray.size_push]; omega),
          byteArray_extract_push_left _ _ s e (by simp [ByteArray.size_push]; omega),
          byteArray_extract_push_left _ _ s e (by simp [ByteArray.size_push]; omega),
          byteArray_extract_push_left a _ s e he]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [size_push32, hs5]
    · rw [le32_push32_left _ _ _ (by rw [hs5]; unfold cpHdrLen; omega),
          le32_append_left _ _ _ (by rw [hs4]; omega),
          le32_push32_left _ _ _ (by rw [hs3]; omega),
          le32_push64_left _ _ _ (by rw [hs2]; omega),
          le32_push64_left _ _ _ (by rw [hs1]; omega), ← hs0]
      exact fast_le32_push32 b0 cpRecMagic
    · rw [le64_push32_left _ _ _ (by rw [hs5]; unfold cpHdrLen; omega),
          le64_append_left _ _ _ (by rw [hs4]; omega),
          le64_push32_left _ _ _ (by rw [hs3]; omega),
          le64_push64_left _ _ _ (by rw [hs2]; omega), ← hs1]
      exact fast_le64_push64 b1 seq
    · rw [le64_push32_left _ _ _ (by rw [hs5]; unfold cpHdrLen; omega),
          le64_append_left _ _ _ (by rw [hs4]; omega),
          le64_push32_left _ _ _ (by rw [hs3]; omega), ← hs2]
      exact fast_le64_push64 b2 epoch
    · rw [le32_push32_left _ _ _ (by rw [hs5]; unfold cpHdrLen; omega),
          le32_append_left _ _ _ (by rw [hs4]; omega), ← hs3]
      change Fast.le32 (Fast.push32 b3 blob.size.toUInt64) b3.size = blob.size.toUInt64
      have hbeq : blob.size.toUInt64 = blob.size.toUInt32.toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofNat', UInt32.toNat_toUInt64, UInt32.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hblen]
      rw [hbeq]
      exact fast_le32_push32 b3 blob.size.toUInt32
    · rw [hextract_push32 _ _ _ _ (by rw [hs5]; omega)]
      rw [show cpHdrLen = b4.size by unfold cpHdrLen; omega]
      exact byteArray_extract_append_end b4 blob
    · have hpre : (Fast.push32 b5 crc.toUInt64).extract 0 (cpHdrLen + blob.size) = b5 := by
        rw [hextract_push32 _ _ _ _ (by rw [hs5]; omega), ← hs5, byteArray_extract_self]
      rw [hpre, ← hs5, fast_le32_push32 b5 crc, hcrc]
  exact hmain (Crc32c.hash b5) rfl

/-- Complete binary layout theorem for `encodeManifest`:
every manifest with 32-byte `ecmhBytes` encodes to an exact 85-byte frame carrying magic `LSUI`,
version `1`, all 7 fields at their exact offsets, and trailing CRC-32C over bytes `[0, 81)`. -/
theorem encodeManifest_spec (m : Sui.Store.Manifest) (hecmh : m.ecmhBytes.size = 32) :
    let out := Sui.Store.encodeManifest m
    out.size = manifestLen ∧
    Fast.le32 out 0 = manifestMagic.toUInt64 ∧
    Fast.le32 out 4 = formatVersion.toUInt64 ∧
    (out[8]! != 0) = m.hasHead ∧
    Fast.le64 out 9 = m.headSeq ∧
    Fast.le64 out 17 = m.epoch ∧
    Fast.le64 out 25 = m.liveCount ∧
    out.extract 33 65 = m.ecmhBytes ∧
    Fast.le64 out 65 = m.objLogSize ∧
    Fast.le64 out 73 = m.cpLogSize ∧
    Fast.le32 out 81 = (Crc32c.hash (out.extract 0 81)).toUInt64 := by
  let b0 := ByteArray.emptyWithCapacity manifestLen
  let b1 := Fast.push32 b0 manifestMagic.toUInt64
  let b2 := Fast.push32 b1 formatVersion.toUInt64
  let b3 := b2.push (if m.hasHead then 1 else 0)
  let b4 := Fast.push64 b3 m.headSeq
  let b5 := Fast.push64 b4 m.epoch
  let b6 := Fast.push64 b5 m.liveCount
  let b7 := b6 ++ m.ecmhBytes
  let b8 := Fast.push64 b7 m.objLogSize
  let b9 := Fast.push64 b8 m.cpLogSize
  have hs0 : b0.size = 0 := rfl
  have hs1 : b1.size = 4 := by simp [b1, size_push32, hs0]
  have hs2 : b2.size = 8 := by simp [b2, size_push32, hs1]
  have hs3 : b3.size = 9 := by simp [b3, ByteArray.size_push, hs2]
  have hs4 : b4.size = 17 := by simp [b4, size_push64, hs3]
  have hs5 : b5.size = 25 := by simp [b5, size_push64, hs4]
  have hs6 : b6.size = 33 := by simp [b6, size_push64, hs5]
  have hs7 : b7.size = 65 := by simp [b7, ByteArray.size_append, hs6, hecmh]
  have hs8 : b8.size = 73 := by simp [b8, size_push64, hs7]
  have hs9 : b9.size = 81 := by simp [b9, size_push64, hs8]
  have hmain : ∀ (crc : UInt32), crc = Crc32c.hash b9 →
      let out := Fast.push32 b9 crc.toUInt64
      out.size = manifestLen ∧
      Fast.le32 out 0 = manifestMagic.toUInt64 ∧
      Fast.le32 out 4 = formatVersion.toUInt64 ∧
      (out[8]! != 0) = m.hasHead ∧
      Fast.le64 out 9 = m.headSeq ∧
      Fast.le64 out 17 = m.epoch ∧
      Fast.le64 out 25 = m.liveCount ∧
      out.extract 33 65 = m.ecmhBytes ∧
      Fast.le64 out 65 = m.objLogSize ∧
      Fast.le64 out 73 = m.cpLogSize ∧
      Fast.le32 out 81 = (Crc32c.hash (out.extract 0 81)).toUInt64 := by
    intro crc hcrc
    have hpush32_lt : ∀ (a : ByteArray) (v : UInt64) (i : Nat), i < a.size → (Fast.push32 a v)[i]! = a[i]! := by
      intro a v i hi; unfold Fast.push32 Fast.push16
      rw [get!_push_lt _ _ i (by simp [ByteArray.size_push]; omega),
          get!_push_lt _ _ i (by simp [ByteArray.size_push]; omega),
          get!_push_lt _ _ i (by simp [ByteArray.size_push]; omega),
          get!_push_lt a _ i hi]
    have hpush64_lt : ∀ (a : ByteArray) (v : UInt64) (i : Nat), i < a.size → (Fast.push64 a v)[i]! = a[i]! := by
      intro a v i hi; unfold Fast.push64
      rw [hpush32_lt _ _ i (by rw [size_push32]; omega), hpush32_lt a _ i hi]
    have hextract_push32 : ∀ (a : ByteArray) (v : UInt64) (s e : Nat), e ≤ a.size →
        (Fast.push32 a v).extract s e = a.extract s e := by
      intro a v s e he; unfold Fast.push32 Fast.push16
      rw [byteArray_extract_push_left _ _ s e (by simp [ByteArray.size_push]; omega),
          byteArray_extract_push_left _ _ s e (by simp [ByteArray.size_push]; omega),
          byteArray_extract_push_left _ _ s e (by simp [ByteArray.size_push]; omega),
          byteArray_extract_push_left a _ s e he]
    have hextract_push64 : ∀ (a : ByteArray) (v : UInt64) (s e : Nat), e ≤ a.size →
        (Fast.push64 a v).extract s e = a.extract s e := by
      intro a v s e he; unfold Fast.push64
      rw [hextract_push32 _ _ s e (by rw [size_push32]; omega), hextract_push32 a _ s e he]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [size_push32, hs9]; rfl
    · rw [le32_push32_left _ _ _ (by omega), le32_push64_left _ _ _ (by omega),
          le32_push64_left _ _ _ (by omega), le32_append_left _ _ _ (by omega),
          le32_push64_left _ _ _ (by omega), le32_push64_left _ _ _ (by omega),
          le32_push64_left _ _ _ (by omega), le32_push_left _ _ _ (by omega),
          le32_push32_left _ _ _ (by omega), ← hs0]
      exact fast_le32_push32 b0 manifestMagic
    · rw [le32_push32_left _ _ _ (by omega), le32_push64_left _ _ _ (by omega),
          le32_push64_left _ _ _ (by omega), le32_append_left _ _ _ (by omega),
          le32_push64_left _ _ _ (by omega), le32_push64_left _ _ _ (by omega),
          le32_push64_left _ _ _ (by omega), le32_push_left _ _ _ (by omega), ← hs1]
      exact fast_le32_push32 b1 formatVersion
    · rw [hpush32_lt _ _ 8 (by omega), hpush64_lt _ _ 8 (by omega),
          hpush64_lt _ _ 8 (by omega), byteArray_get!_append_left _ _ 8 (by omega),
          hpush64_lt _ _ 8 (by omega), hpush64_lt _ _ 8 (by omega),
          hpush64_lt _ _ 8 (by omega), ← hs2, get!_push_end]
      cases m.hasHead <;> decide
    · rw [le64_push32_left _ _ _ (by omega), le64_push64_left _ _ _ (by omega),
          le64_push64_left _ _ _ (by omega), le64_append_left _ _ _ (by omega),
          le64_push64_left _ _ _ (by omega), le64_push64_left _ _ _ (by omega), ← hs3]
      exact fast_le64_push64 b3 m.headSeq
    · rw [le64_push32_left _ _ _ (by omega), le64_push64_left _ _ _ (by omega),
          le64_push64_left _ _ _ (by omega), le64_append_left _ _ _ (by omega),
          le64_push64_left _ _ _ (by omega), ← hs4]
      exact fast_le64_push64 b4 m.epoch
    · rw [le64_push32_left _ _ _ (by omega), le64_push64_left _ _ _ (by omega),
          le64_push64_left _ _ _ (by omega), le64_append_left _ _ _ (by omega), ← hs5]
      exact fast_le64_push64 b5 m.liveCount
    · rw [hextract_push32 _ _ _ _ (by omega), hextract_push64 _ _ _ _ (by omega),
          hextract_push64 _ _ _ _ (by omega)]
      rw [show (33 : Nat) = b6.size by omega, show (65 : Nat) = b6.size + m.ecmhBytes.size by omega]
      exact byteArray_extract_append_end b6 m.ecmhBytes
    · rw [le64_push32_left _ _ _ (by omega), le64_push64_left _ _ _ (by omega), ← hs7]
      exact fast_le64_push64 b7 m.objLogSize
    · rw [le64_push32_left _ _ _ (by omega), ← hs8]
      exact fast_le64_push64 b8 m.cpLogSize
    · have hpre : (Fast.push32 b9 crc.toUInt64).extract 0 81 = b9 := by
        rw [hextract_push32 _ _ _ _ (by omega), ← hs9, byteArray_extract_self]
      rw [hpre, ← hs9, fast_le32_push32 b9 crc, hcrc]
  have hdef : Sui.Store.encodeManifest m = Fast.push32 b9 (Crc32c.hash b9).toUInt64 := rfl
  rw [hdef]
  exact hmain (Crc32c.hash b9) rfl

/-- **CRC-32C Integrity & Soundness of `decodeManifest`**:
1. Rejects wrong length, bad magic, bad version, ANY CRC-32C mismatch, and invalid ECMH bytes.
2. Whenever `decodeManifest raw = some m`, the raw buffer is guaranteed to have length 85,
   valid magic `LSUI`, valid version `1`, verified CRC-32C checksum over `[0, 81)`, valid
   canonical Ristretto255 ECMH point `m.ecmhBytes` of length 32, and all decoded fields exact! -/
theorem decodeManifest_rejects_corrupt (raw : ByteArray) :
    (raw.size ≠ manifestLen → decodeManifest raw = none) ∧
    (Fast.le32 raw 0 ≠ manifestMagic.toUInt64 → decodeManifest raw = none) ∧
    (Fast.le32 raw 4 ≠ formatVersion.toUInt64 → decodeManifest raw = none) ∧
    (Fast.le32 raw (manifestLen - 4) ≠ (Crc32c.hashSlice raw 0 (manifestLen - 4)).toUInt64 →
      decodeManifest raw = none) ∧
    (Ecmh.fromBytes (raw.extract 33 65) = none → decodeManifest raw = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold decodeManifest; simp [bne_iff_ne.mpr h]
  · intro h; unfold decodeManifest; by_cases hs : raw.size = manifestLen <;> simp [hs, bne_iff_ne.mpr h]
  · intro h; unfold decodeManifest
    by_cases hs : raw.size = manifestLen <;> by_cases hm : Fast.le32 raw 0 = manifestMagic.toUInt64 <;>
      simp [hs, hm, bne_iff_ne.mpr h]
  · intro h; unfold decodeManifest
    by_cases hs : raw.size = manifestLen <;>
      by_cases hm : Fast.le32 raw 0 = manifestMagic.toUInt64 <;>
      by_cases hv : Fast.le32 raw 4 = formatVersion.toUInt64 <;>
      simp [hs, hm, hv, bne_iff_ne.mpr h]
  · intro h; unfold decodeManifest
    by_cases hs : raw.size = manifestLen <;>
      by_cases hm : Fast.le32 raw 0 = manifestMagic.toUInt64 <;>
      by_cases hv : Fast.le32 raw 4 = formatVersion.toUInt64 <;>
      by_cases hc : Fast.le32 raw (manifestLen - 4) = (Crc32c.hashSlice raw 0 (manifestLen - 4)).toUInt64 <;>
      simp [hs, hm, hv, hc, h]

theorem decodeManifest_sound (raw : ByteArray) (m : Sui.Store.Manifest)
    (hok : decodeManifest raw = some m) :
    raw.size = manifestLen ∧
    Fast.le32 raw 0 = manifestMagic.toUInt64 ∧
    Fast.le32 raw 4 = formatVersion.toUInt64 ∧
    Fast.le32 raw (manifestLen - 4) = (Crc32c.hashSlice raw 0 (manifestLen - 4)).toUInt64 ∧
    m.ecmhBytes.size = 32 ∧
    (Ecmh.fromBytes m.ecmhBytes).isSome = true ∧
    m.hasHead = (raw[8]! != 0) ∧
    m.headSeq = Fast.le64 raw 9 ∧
    m.epoch = Fast.le64 raw 17 ∧
    m.liveCount = Fast.le64 raw 25 ∧
    m.objLogSize = Fast.le64 raw 65 ∧
    m.cpLogSize = Fast.le64 raw 73 := by
  have hrej := decodeManifest_rejects_corrupt raw
  have hs : raw.size = manifestLen := Classical.byContradiction fun h => by rw [hrej.1 h] at hok; cases hok
  have hm : Fast.le32 raw 0 = manifestMagic.toUInt64 :=
    Classical.byContradiction fun h => by rw [hrej.2.1 h] at hok; cases hok
  have hv : Fast.le32 raw 4 = formatVersion.toUInt64 :=
    Classical.byContradiction fun h => by rw [hrej.2.2.1 h] at hok; cases hok
  have hc : Fast.le32 raw (manifestLen - 4) = (Crc32c.hashSlice raw 0 (manifestLen - 4)).toUInt64 :=
    Classical.byContradiction fun h => by rw [hrej.2.2.2.1 h] at hok; cases hok
  unfold decodeManifest at hok
  simp only [hs, hm, hv, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
  cases he : Ecmh.fromBytes (raw.extract 33 65) with
  | none => simp [he] at hok
  | some acc =>
    simp only [he, Option.some.injEq] at hok
    subst hok
    have hsz : (raw.extract 33 65).size = 32 := by
      rw [ByteArray.size_extract, hs]; decide
    exact ⟨hs, hm, hv, hc, hsz, by simp [he], rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact size formula for `encodeIndex`:
whenever all live/version entries carry 32-byte IDs and 32-byte digests,
`(encodeIndex objSz cpSz live vers cps).size = 40 + live.entries.size * 86 + vers.entries.size * 84 + cps.entries.size * 28`. -/
theorem encodeIndex_size (objLogSize cpLogSize : UInt64) (live : LiveTable)
    (vers : VersionTable) (cps : CpTable)
    (hlive : ∀ i < live.entries.size, live.entries[i]!.id.size = 32 ∧ live.entries[i]!.digest.size = 32)
    (hvers : ∀ i < vers.entries.size, vers.entries[i]!.id.size = 32 ∧ vers.entries[i]!.digest.size = 32) :
    (encodeIndex objLogSize cpLogSize live vers cps).size =
      40 + live.entries.size * 86 + vers.entries.size * 84 + cps.entries.size * 28 := by
  unfold encodeIndex
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsl : ([:live.entries.size] : Std.Legacy.Range).size = live.entries.size := by simp [Std.Legacy.Range.size]
  have hsv : ([:vers.entries.size] : Std.Legacy.Range).size = vers.entries.size := by simp [Std.Legacy.Range.size]
  have hsc : ([:cps.entries.size] : Std.Legacy.Range).size = cps.entries.size := by simp [Std.Legacy.Range.size]
  rw [hsl, hsv, hsc, size_push32]
  have hloopC : ∀ (l : List Nat) (b : ByteArray),
      ((forIn (m := Id) l b (fun i out =>
        let e := cps.entries[i]!
        ForInStep.yield (Fast.push32 (Fast.push64 (Fast.push64 (Fast.push64 out e.seq) e.epoch) e.logOff) e.blobLen.toUInt64))).run).size =
        b.size + l.length * 28 := by
    intro l; induction l with
    | nil => intro b; simp [List.forIn_nil, Pure.pure, Id.run]
    | cons x xs ih =>
      intro b; simp only [List.forIn_cons, Bind.bind, List.length_cons]
      have h := ih (Fast.push32 (Fast.push64 (Fast.push64 (Fast.push64 b cps.entries[x]!.seq)
        cps.entries[x]!.epoch) cps.entries[x]!.logOff) cps.entries[x]!.blobLen.toUInt64)
      rw [size_push32, size_push64, size_push64, size_push64] at h
      simp only [Id.run] at h ⊢; omega
  have hloopV : ∀ (l : List Nat) (b : ByteArray), (∀ i ∈ l, i < vers.entries.size) →
      ((forIn (m := Id) l b (fun i out =>
        let e := vers.entries[i]!
        ForInStep.yield (Fast.push32 (Fast.push64 (Fast.push64 (out ++ e.id) e.version ++ e.digest) e.logOff) e.payloadLen.toUInt64))).run).size =
        b.size + l.length * 84 := by
    intro l; induction l with
    | nil => intro b _; simp [List.forIn_nil, Pure.pure, Id.run]
    | cons x xs ih =>
      intro b hmem; simp only [List.forIn_cons, Bind.bind, List.length_cons]
      have hx := hvers x (hmem x (List.mem_cons_self ..))
      have h := ih (Fast.push32 (Fast.push64 (Fast.push64 (b ++ vers.entries[x]!.id) vers.entries[x]!.version ++
        vers.entries[x]!.digest) vers.entries[x]!.logOff) vers.entries[x]!.payloadLen.toUInt64)
        (fun i hi => hmem i (List.mem_cons_of_mem x hi))
      rw [size_push32, size_push64, ByteArray.size_append, size_push64, ByteArray.size_append, hx.1, hx.2] at h
      simp only [Id.run] at h ⊢; omega
  have hloopL : ∀ (l : List Nat) (b : ByteArray), (∀ i ∈ l, i < live.entries.size) →
      ((forIn (m := Id) l b (fun i out =>
        let e := live.entries[i]!
        ForInStep.yield (((Fast.push32 (Fast.push64 (Fast.push64 (out ++ e.id) e.version ++ e.digest) e.logOff) e.payloadLen.toUInt64).push
          (if e.alive then 1 else 0)).push (if e.wrapped then 1 else 0)))).run).size =
        b.size + l.length * 86 := by
    intro l; induction l with
    | nil => intro b _; simp [List.forIn_nil, Pure.pure, Id.run]
    | cons x xs ih =>
      intro b hmem; simp only [List.forIn_cons, Bind.bind, List.length_cons]
      have hx := hlive x (hmem x (List.mem_cons_self ..))
      have h := ih (((Fast.push32 (Fast.push64 (Fast.push64 (b ++ live.entries[x]!.id) live.entries[x]!.version ++
        live.entries[x]!.digest) live.entries[x]!.logOff) live.entries[x]!.payloadLen.toUInt64).push
        (if live.entries[x]!.alive then 1 else 0)).push (if live.entries[x]!.wrapped then 1 else 0))
        (fun i hi => hmem i (List.mem_cons_of_mem x hi))
      rw [ByteArray.size_push, ByteArray.size_push, size_push32, size_push64, ByteArray.size_append,
          size_push64, ByteArray.size_append, hx.1, hx.2] at h
      simp only [Id.run] at h ⊢; omega
  have hmemR : ∀ n i, i ∈ List.range' 0 n 1 → i < n := by
    intro n i h; obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp h; omega
  let bHdr := Fast.push32 (Fast.push32 (Fast.push32 (Fast.push64 (Fast.push64
      (Fast.push32 (Fast.push32 (ByteArray.emptyWithCapacity
        (36 + live.entries.size * 86 + vers.entries.size * 84 + cps.entries.size * 28 + 4))
        idxMagic.toUInt64) formatVersion.toUInt64) objLogSize) cpLogSize)
      live.entries.size.toUInt64) vers.entries.size.toUInt64) cps.entries.size.toUInt64
  let bLive := (forIn (m := Id) (List.range' 0 live.entries.size 1) bHdr (fun i out =>
    let e := live.entries[i]!
    ForInStep.yield (((Fast.push32 (Fast.push64 (Fast.push64 (out ++ e.id) e.version ++ e.digest) e.logOff) e.payloadLen.toUInt64).push
      (if e.alive then 1 else 0)).push (if e.wrapped then 1 else 0)))).run
  let bVers := (forIn (m := Id) (List.range' 0 vers.entries.size 1) bLive (fun i out =>
    let e := vers.entries[i]!
    ForInStep.yield (Fast.push32 (Fast.push64 (Fast.push64 (out ++ e.id) e.version ++ e.digest) e.logOff) e.payloadLen.toUInt64))).run
  have hC := hloopC (List.range' 0 cps.entries.size 1) bVers
  have hV := hloopV (List.range' 0 vers.entries.size 1) bLive (hmemR vers.entries.size)
  have hL := hloopL (List.range' 0 live.entries.size 1) bHdr (hmemR live.entries.size)
  simp only [List.length_range'] at hC hV hL
  have hhdr : bHdr.size = 36 := by
    have h0 : (ByteArray.emptyWithCapacity
      (36 + live.entries.size * 86 + vers.entries.size * 84 + cps.entries.size * 28 + 4)).size = 0 := rfl
    simp [bHdr, size_push32, size_push64, h0]
  change (forIn (m := Id) (List.range' 0 cps.entries.size 1) bVers (fun i out =>
    let e := cps.entries[i]!
    ForInStep.yield (Fast.push32 (Fast.push64 (Fast.push64 (Fast.push64 out e.seq) e.epoch) e.logOff) e.blobLen.toUInt64))).run.size + 4 = _
  rw [hC, hV, hL, hhdr]; omega

/-- **Integrity Guards of `decodeIndex`**:
rejects truncated `< 40` buffers, bad magic `LIDX`, wrong version, CRC-32C mismatch,
log-size mismatch, and length mismatch! -/
theorem decodeIndex_rejects_corrupt (raw : ByteArray) (expectObjSize expectCpSize : UInt64) :
    (raw.size < 40 → decodeIndex raw expectObjSize expectCpSize = none) ∧
    (Fast.le32 raw 0 ≠ idxMagic.toUInt64 → decodeIndex raw expectObjSize expectCpSize = none) ∧
    (Fast.le32 raw 4 ≠ formatVersion.toUInt64 → decodeIndex raw expectObjSize expectCpSize = none) ∧
    (Fast.le32 raw (raw.size - 4) ≠ (Crc32c.hashSlice raw 0 (raw.size - 4)).toUInt64 →
      decodeIndex raw expectObjSize expectCpSize = none) ∧
    ((Fast.le64 raw 8 ≠ expectObjSize ∨ Fast.le64 raw 16 ≠ expectCpSize) →
      decodeIndex raw expectObjSize expectCpSize = none) ∧
    (raw.size ≠ 36 + (Fast.le32 raw 24).toNat * 86 + (Fast.le32 raw 28).toNat * 84 +
        (Fast.le32 raw 32).toNat * 28 + 4 →
      decodeIndex raw expectObjSize expectCpSize = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold decodeIndex; simp [Id.run, Pure.pure, h]
  · intro h; unfold decodeIndex
    by_cases hs : raw.size < 40 <;> simp [Id.run, Pure.pure, hs, bne_iff_ne.mpr h]
  · intro h; unfold decodeIndex
    by_cases hs : raw.size < 40 <;> by_cases hm : Fast.le32 raw 0 = idxMagic.toUInt64 <;>
      simp [Id.run, Pure.pure, hs, hm, bne_iff_ne.mpr h]
  · intro h; unfold decodeIndex
    by_cases hs : raw.size < 40 <;>
      by_cases hm : Fast.le32 raw 0 = idxMagic.toUInt64 <;>
      by_cases hv : Fast.le32 raw 4 = formatVersion.toUInt64 <;>
      simp [Id.run, Pure.pure, hs, hm, hv, bne_iff_ne.mpr h]
  · intro h; unfold decodeIndex
    have hdisj : (Fast.le64 raw 8 != expectObjSize || Fast.le64 raw 16 != expectCpSize) = true := by
      rcases h with h1 | h2
      · simp [bne_iff_ne.mpr h1]
      · simp [bne_iff_ne.mpr h2]
    by_cases hs : raw.size < 40 <;>
      by_cases hm : Fast.le32 raw 0 = idxMagic.toUInt64 <;>
      by_cases hv : Fast.le32 raw 4 = formatVersion.toUInt64 <;>
      by_cases hc : Fast.le32 raw (raw.size - 4) = (Crc32c.hashSlice raw 0 (raw.size - 4)).toUInt64 <;>
      simp [Id.run, Pure.pure, hs, hm, hv, hc, hdisj]
  · intro h; unfold decodeIndex
    by_cases hs : raw.size < 40 <;>
      by_cases hm : Fast.le32 raw 0 = idxMagic.toUInt64 <;>
      by_cases hv : Fast.le32 raw 4 = formatVersion.toUInt64 <;>
      by_cases hc : Fast.le32 raw (raw.size - 4) = (Crc32c.hashSlice raw 0 (raw.size - 4)).toUInt64 <;>
      by_cases ho : Fast.le64 raw 8 = expectObjSize <;>
      by_cases hp : Fast.le64 raw 16 = expectCpSize <;>
      simp [Id.run, Pure.pure, hs, hm, hv, hc, ho, hp, bne_iff_ne.mpr h]

/-- Initial state invariants of `openMemory`:
empty logs, no head checkpoint, zero live objects, identity ECMH accumulator, and `onDisk = false`. -/
theorem openMemory_invariants (trackEcmh : Bool) (initCap : Nat) :
    let s := openMemory trackEcmh initCap
    s.onDisk = false ∧
    Sui.Store.head s = none ∧
    Sui.Store.liveCount s = 0 ∧
    s.objLogSize = 0 ∧
    s.cpLogSize = 0 ∧
    s.ecmh = Ecmh.empty ∧
    s.trackEcmh = trackEcmh ∧
    (manifestOf s).hasHead = false ∧
    (manifestOf s).liveCount = 0 ∧
    (manifestOf s).objLogSize = 0 ∧
    (manifestOf s).cpLogSize = 0 := by
  simp [openMemory, Sui.Store.head, Sui.Store.liveCount, manifestOf, LiveTable.create]

/-- **Version Monotonicity & ECMH Isolation of `applyObjIndex`**:
1. A stale event (`version < old.version`) for an existing object NEVER modifies `s.live` or `s.ecmh`.
2. When `s.trackEcmh = false`, `applyObjIndex` NEVER modifies `s.ecmh` regardless of record kind!
3. `applyObjIndex` NEVER mutates checkpoint state (`hasHead`, `headSeq`, `epoch`, `cps`, `objLogSize`, `cpLogSize`). -/
theorem applyObjIndex_stale_and_ecmh_invariants (s : Sui.Store.Store) (kind : UInt8)
    (id : ByteArray) (version : UInt64) (digest : ByteArray) (logOff : UInt64) (payloadLen : UInt32) :
    let s' := applyObjIndex s kind id version digest logOff payloadLen
    (s'.hasHead = s.hasHead ∧ s'.headSeq = s.headSeq ∧ s'.epoch = s.epoch ∧
      s'.objLogSize = s.objLogSize ∧ s'.cpLogSize = s.cpLogSize ∧ s'.trackEcmh = s.trackEcmh) ∧
    (s.trackEcmh = false → s'.ecmh = s.ecmh) ∧
    (∀ idx, s.live.findIdx id = some idx → version < s.live.entries[idx]!.version →
      s'.live = s.live ∧ s'.ecmh = s.ecmh) := by
  cases s with
  | mk dir onDisk oRd oWr cRd cWr oSz cSz mA mL cmA cmL hIo io mO mC hH hS ep ecmh0 trk live0 vers0 cps0 =>
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · unfold applyObjIndex
      simp only [Id.run, Pure.pure]
      by_cases hk : (kind == recKindPut) = true
      · simp only [hk, ↓reduceIte]
        cases live0.findIdx id with
        | none => cases trk <;> simp
        | some idx =>
          by_cases hge : version ≥ live0.entries[idx]!.version
          · cases trk <;> cases hal : live0.entries[idx]!.alive <;> simp [hge, hal]
          · simp [hge]
      · have hkF : (kind == recKindPut) = false := Bool.eq_false_iff.mpr hk
        simp only [hkF, Bool.false_eq_true, ↓reduceIte]
        cases live0.findIdx id with
        | none => simp
        | some idx =>
          by_cases hge : version ≥ live0.entries[idx]!.version
          · cases trk <;> cases hal : live0.entries[idx]!.alive <;> simp [hge, hal]
          · simp [hge]
    · intro htrk
      subst htrk
      unfold applyObjIndex
      simp only [Id.run, Pure.pure]
      by_cases hk : (kind == recKindPut) = true
      · simp only [hk, ↓reduceIte]
        cases live0.findIdx id with
        | none => simp
        | some idx =>
          by_cases hge : version ≥ live0.entries[idx]!.version <;> simp [hge]
      · have hkF : (kind == recKindPut) = false := Bool.eq_false_iff.mpr hk
        simp only [hkF, Bool.false_eq_true, ↓reduceIte]
        cases live0.findIdx id with
        | none => simp
        | some idx =>
          by_cases hge : version ≥ live0.entries[idx]!.version <;> simp [hge]
    · intro idx hfind hlt
      have hnotge : ¬ (version ≥ live0.entries[idx]!.version) := by
        intro hge
        have h1 : version.toNat < live0.entries[idx]!.version.toNat := UInt64.lt_iff_toNat_lt.mp hlt
        have h2 : live0.entries[idx]!.version.toNat ≤ version.toNat := UInt64.le_iff_toNat_le.mp hge
        omega
      unfold applyObjIndex
      simp only [Id.run, Pure.pure]
      by_cases hk : (kind == recKindPut) = true
      · simp [hk, hfind, hnotge]
      · have hkF : (kind == recKindPut) = false := Bool.eq_false_iff.mpr hk
        simp [hkF, hfind, hnotge]

/-- `arrayContainsId arr id = true ↔ ∃ i < arr.size, Fast.sameAt arr[i]! 0 id 0 32 = true`. -/
theorem arrayContainsId_iff (arr : Array ByteArray) (id : ByteArray) :
    arrayContainsId arr id = true ↔ ∃ i < arr.size, Fast.sameAt arr[i]! 0 id 0 32 = true := by
  unfold arrayContainsId
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([:arr.size] : Std.Legacy.Range).size = arr.size := by simp [Std.Legacy.Range.size]
  rw [hsz]
  have hloop : ∀ l : List Nat,
      (Break.runK.match_1 (motive := fun _ => Id Bool)
        (forIn (m := Id) l ((none : Option Bool), ()) (fun i _ =>
          if Fast.sameAt arr[i]! 0 id 0 32 = true then ForInStep.done (some true, ())
          else ForInStep.yield (none, ()))).1
        (fun r => r) (fun _ => false)) = true ↔
      ∃ i ∈ l, Fast.sameAt arr[i]! 0 id 0 32 = true := by
    intro l; induction l with
    | nil => simp [List.forIn_nil, Pure.pure]
    | cons x xs ih =>
      simp only [List.forIn_cons, Bind.bind]
      by_cases hx : Fast.sameAt arr[x]! 0 id 0 32 = true
      · simp only [hx, ↓reduceIte, Pure.pure]
        exact ⟨fun _ => ⟨x, List.mem_cons_self .., hx⟩, fun _ => trivial⟩
      · have hxF : Fast.sameAt arr[x]! 0 id 0 32 = false := Bool.eq_false_iff.mpr hx
        simp only [hxF, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        constructor
        · rintro ⟨i, hi, hp⟩; exact ⟨i, List.mem_cons_of_mem x hi, hp⟩
        · rintro ⟨i, hi, hp⟩
          rcases List.mem_cons.mp hi with rfl | hmem
          · exact absurd hp hx
          · exact ⟨i, hmem, hp⟩
  rw [hloop (List.range' 0 arr.size 1)]
  constructor
  · rintro ⟨i, hi, hp⟩; obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi; exact ⟨k, by omega, by simpa using hp⟩
  · rintro ⟨i, hi, hp⟩; exact ⟨i, List.mem_range'.mpr ⟨i, hi, by omega⟩, hp⟩

/-- `parseEffectsRemovals` returns `#[]` whenever the outer `TransactionEffects` enum tag fails. -/
theorem parseEffectsRemovals_bad_tag (b : ByteArray) (sp : Bcs.Span)
    (herr : (Bcs.tag b (Bcs.enter (Bcs.start sp.off)) 2).cur.err ≠ 0) :
    parseEffectsRemovals b sp = #[] := by
  unfold parseEffectsRemovals
  have hb : ((Bcs.tag b (Bcs.enter (Bcs.start sp.off)) 2).cur.err != 0) = true := bne_iff_ne.mpr herr
  simp [Id.run, Pure.pure, hb]

-- ============================================================================
-- SECTION 2: `Sui.Snapshot` — Formal Snapshots, Manifests, Partitions & Reports
-- ============================================================================

open Sui.Snapshot

/-- Pairwise distinctness of snapshot magics, file types, and compression tags. -/
theorem snapshot_constants_distinct :
    Sui.Snapshot.manifestMagic ≠ objectMagic ∧
    Sui.Snapshot.manifestMagic ≠ referenceMagic ∧
    objectMagic ≠ referenceMagic ∧
    fileTypeObject ≠ fileTypeReference ∧
    compNone ≠ compZstd := by
  decide

/-- Exact big-endian 32-bit framing round-trip:
`(pushBe32 b v).size = b.size + 4` and `be32 (pushBe32 b v ++ tail) b.size = v` for ALL `v : UInt32`. -/
theorem be32_pushBe32_append (b tail : ByteArray) (v : UInt32) :
    (pushBe32 b v).size = b.size + 4 ∧
    be32 (pushBe32 b v ++ tail) b.size = v := by
  have hsz : (pushBe32 b v).size = b.size + 4 := by
    simp [pushBe32, ByteArray.size_push]
  refine ⟨hsz, ?_⟩
  have hget : ∀ k < 4, (pushBe32 b v ++ tail)[b.size + k]! = (pushBe32 b v)[b.size + k]! := fun k hk =>
    byteArray_get!_append_left (pushBe32 b v) tail (b.size + k) (by omega)
  unfold be32
  rw [show b.size = b.size + 0 from rfl, hget 0 (by omega), hget 1 (by omega),
      hget 2 (by omega), hget 3 (by omega)]
  unfold pushBe32
  have hb4 := get!_push4 b (v >>> 24).toUInt8 (v >>> 16).toUInt8 (v >>> 8).toUInt8 v.toUInt8
  rw [Nat.add_zero, hb4.1, hb4.2.1, hb4.2.2.1, hb4.2.2.2]
  apply UInt32.toNat_inj.mp
  have hshl32 : ∀ (x : UInt32) (s : UInt32), x.toNat < 256 → s.toNat ≤ 24 →
      (x <<< s).toNat = x.toNat * 2 ^ s.toNat := by
    intro x s hx hs
    rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : s.toNat < 32), Nat.shiftLeft_eq]
    have hp : 2 ^ s.toNat ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hs
    have hlt1 : x.toNat * 2 ^ s.toNat < 256 * 2 ^ 24 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left 256 hp)
    exact Nat.mod_eq_of_lt (by omega)
  have hbyte32 : ∀ (s : UInt32), s.toNat < 32 →
      ((v >>> s).toUInt8.toUInt32).toNat = (v.toNat / 2 ^ s.toNat) % 256 := by
    intro s hs
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
        Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
  repeat rw [UInt32.toNat_or]
  have h0 := hbyte32 24 (by decide)
  have h1 := hbyte32 16 (by decide)
  have h2 := hbyte32 8 (by decide)
  have h3 : (v.toUInt8.toUInt32).toNat = v.toNat % 256 := by rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8]
  rw [hshl32 _ 24 (by omega) (by decide), hshl32 _ 16 (by omega) (by decide),
      hshl32 _ 8 (by omega) (by decide)]
  rw [h0, h1, h2, h3]
  simp only [show (24 : UInt32).toNat = 24 from rfl, show (16 : UInt32).toNat = 16 from rfl,
             show (8 : UInt32).toNat = 8 from rfl]
  have hor_comm : ∀ a c : Nat, (a ||| c) = (c ||| a) := Nat.or_comm
  rw [hor_comm (_ * 2 ^ 24) (_ * 2 ^ 16),
      nat_or_mul_pow2 _ _ 24 (by omega),
      hor_comm (_ + _) (_ * 2 ^ 8),
      show ((v.toNat / 2 ^ 16) % 256 * 2 ^ 16 + (v.toNat / 2 ^ 24) % 256 * 2 ^ 24) =
           (((v.toNat / 2 ^ 16) % 256 + (v.toNat / 2 ^ 24) % 256 * 2 ^ 8) * 2 ^ 16) by omega,
      nat_or_mul_pow2 _ _ 16 (by omega),
      hor_comm (_ + _) (v.toNat % 256),
      show ((v.toNat / 2 ^ 8) % 256 * 2 ^ 8 +
            ((v.toNat / 2 ^ 16) % 256 + (v.toNat / 2 ^ 24) % 256 * 2 ^ 8) * 2 ^ 16) =
           (((v.toNat / 2 ^ 8) % 256 +
            ((v.toNat / 2 ^ 16) % 256 + (v.toNat / 2 ^ 24) % 256 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) by omega,
      nat_or_mul_pow2 _ _ 8 (by omega)]
  have hvlt := v.toNat_lt
  omega

/-- Exact big-endian 64-bit framing round-trip:
`(pushBe64 b v).size = b.size + 8` and `be64 (pushBe64 b v ++ tail) b.size = v` for ALL `v : UInt64`. -/
theorem be64_pushBe64_append (b tail : ByteArray) (v : UInt64) :
    (pushBe64 b v).size = b.size + 8 ∧
    be64 (pushBe64 b v ++ tail) b.size = v := by
  have hsz : (pushBe64 b v).size = b.size + 8 := by
    simp [pushBe64, ByteArray.size_push]
  refine ⟨hsz, ?_⟩
  have hget : ∀ k < 8, (pushBe64 b v ++ tail)[b.size + k]! = (pushBe64 b v)[b.size + k]! := fun k hk =>
    byteArray_get!_append_left (pushBe64 b v) tail (b.size + k) (by omega)
  unfold be64
  rw [show b.size = b.size + 0 from rfl,
      hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
      hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
  have hbytes :
      (pushBe64 b v)[b.size + 0]! = (v >>> 56).toUInt8 ∧
      (pushBe64 b v)[b.size + 1]! = (v >>> 48).toUInt8 ∧
      (pushBe64 b v)[b.size + 2]! = (v >>> 40).toUInt8 ∧
      (pushBe64 b v)[b.size + 3]! = (v >>> 32).toUInt8 ∧
      (pushBe64 b v)[b.size + 4]! = (v >>> 24).toUInt8 ∧
      (pushBe64 b v)[b.size + 5]! = (v >>> 16).toUInt8 ∧
      (pushBe64 b v)[b.size + 6]! = (v >>> 8).toUInt8 ∧
      (pushBe64 b v)[b.size + 7]! = v.toUInt8 := by
    unfold pushBe64
    exact get!_push8 b (v >>> 56).toUInt8 (v >>> 48).toUInt8 (v >>> 40).toUInt8 (v >>> 32).toUInt8
      (v >>> 24).toUInt8 (v >>> 16).toUInt8 (v >>> 8).toUInt8 v.toUInt8
  rw [hbytes.1, hbytes.2.1, hbytes.2.2.1, hbytes.2.2.2.1,
      hbytes.2.2.2.2.1, hbytes.2.2.2.2.2.1, hbytes.2.2.2.2.2.2.1, hbytes.2.2.2.2.2.2.2]
  apply UInt64.toNat_inj.mp
  have hshl64 : ∀ (x : UInt64) (s : UInt64), x.toNat < 256 → s.toNat ≤ 56 →
      (x <<< s).toNat = x.toNat * 2 ^ s.toNat := by
    intro x s hx hs
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : s.toNat < 64), Nat.shiftLeft_eq]
    have hp : 2 ^ s.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hs
    have hlt1 : x.toNat * 2 ^ s.toNat < 256 * 2 ^ 56 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left 256 hp)
    exact Nat.mod_eq_of_lt (by omega)
  have hbyte64 : ∀ (s : UInt64), s.toNat < 64 →
      ((v >>> s).toUInt8.toUInt64).toNat = (v.toNat / 2 ^ s.toNat) % 256 := by
    intro s hs
    rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
        Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
  repeat rw [UInt64.toNat_or]
  have h0 := hbyte64 56 (by decide)
  have h1 := hbyte64 48 (by decide)
  have h2 := hbyte64 40 (by decide)
  have h3 := hbyte64 32 (by decide)
  have h4 := hbyte64 24 (by decide)
  have h5 := hbyte64 16 (by decide)
  have h6 := hbyte64 8 (by decide)
  have h7 : (v.toUInt8.toUInt64).toNat = v.toNat % 256 := by rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  rw [hshl64 _ 56 (by omega) (by decide), hshl64 _ 48 (by omega) (by decide),
      hshl64 _ 40 (by omega) (by decide), hshl64 _ 32 (by omega) (by decide),
      hshl64 _ 24 (by omega) (by decide), hshl64 _ 16 (by omega) (by decide),
      hshl64 _ 8 (by omega) (by decide)]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [show (56 : UInt64).toNat = 56 from rfl, show (48 : UInt64).toNat = 48 from rfl,
             show (40 : UInt64).toNat = 40 from rfl, show (32 : UInt64).toNat = 32 from rfl,
             show (24 : UInt64).toNat = 24 from rfl, show (16 : UInt64).toNat = 16 from rfl,
             show (8 : UInt64).toNat = 8 from rfl]
  let d7 := (v.toNat / 2 ^ 56) % 256
  let d6 := (v.toNat / 2 ^ 48) % 256
  let d5 := (v.toNat / 2 ^ 40) % 256
  let d4 := (v.toNat / 2 ^ 32) % 256
  let d3 := (v.toNat / 2 ^ 24) % 256
  let d2 := (v.toNat / 2 ^ 16) % 256
  let d1 := (v.toNat / 2 ^ 8) % 256
  let d0 := v.toNat % 256
  have hstep1 : d7 * 2 ^ 56 ||| d6 * 2 ^ 48 = (d6 + d7 * 2 ^ 8) * 2 ^ 48 := by
    rw [Nat.or_comm, nat_or_mul_pow2 _ _ 56 (by omega)]; omega
  have hstep2 : (d6 + d7 * 2 ^ 8) * 2 ^ 48 ||| d5 * 2 ^ 40 = (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 40 := by
    rw [Nat.or_comm, nat_or_mul_pow2 _ _ 48 (by omega)]; omega
  have hstep3 : (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 40 ||| d4 * 2 ^ 32 =
      (d4 + (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 32 := by
    rw [Nat.or_comm, nat_or_mul_pow2 _ _ 40 (by omega)]; omega
  have hstep4 : (d4 + (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 32 ||| d3 * 2 ^ 24 =
      (d3 + (d4 + (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 24 := by
    rw [Nat.or_comm, nat_or_mul_pow2 _ _ 32 (by omega)]; omega
  have hstep5 : (d3 + (d4 + (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 24 ||| d2 * 2 ^ 16 =
      (d2 + (d3 + (d4 + (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 16 := by
    rw [Nat.or_comm, nat_or_mul_pow2 _ _ 24 (by omega)]; omega
  have hstep6 : (d2 + (d3 + (d4 + (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 16 ||| d1 * 2 ^ 8 =
      (d1 + (d2 + (d3 + (d4 + (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8 := by
    rw [Nat.or_comm, nat_or_mul_pow2 _ _ 16 (by omega)]; omega
  have hstep7 : (d1 + (d2 + (d3 + (d4 + (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8 ||| d0 =
      d0 + (d1 + (d2 + (d3 + (d4 + (d5 + (d6 + d7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8 := by
    rw [Nat.or_comm, nat_or_mul_pow2 _ _ 8 (by omega)]
  rw [hstep1, hstep2, hstep3, hstep4, hstep5, hstep6, hstep7]
  have hrec := u64_byte_reconstruct v.toNat v.toNat_lt
  have hpoly : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Nat,
      a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + a7 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8 =
      a0 + a1 * 2 ^ 8 + a2 * 2 ^ 16 + a3 * 2 ^ 24 + a4 * 2 ^ 32 + a5 * 2 ^ 40 + a6 * 2 ^ 48 + a7 * 2 ^ 56 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [hpoly]
  exact hrec

/-- `FileMeta.fileName` appends `".obj"` for object files and `".ref"` for reference files. -/
theorem fileMeta_fileName_suffix (f : FileMeta) :
    (f.kind = fileTypeObject → f.fileName = toString f.bucket ++ "_" ++ toString f.part ++ ".obj") ∧
    (f.kind ≠ fileTypeObject → f.fileName = toString f.bucket ++ "_" ++ toString f.part ++ ".ref") := by
  constructor
  · intro h; unfold FileMeta.fileName; simp [h]
  · intro h; unfold FileMeta.fileName; simp [beq_false_of_ne h]

/-- `decompressFile` is the exact identity under `compNone` and rejects any unknown compression tag. -/
theorem decompressFile_spec (raw : ByteArray) (comp : UInt8) :
    decompressFile raw compNone = (raw, "") ∧
    (comp ≠ compNone → comp ≠ compZstd → decompressFile raw comp = (ByteArray.empty, "unsupported compression")) := by
  constructor
  · unfold decompressFile; simp
  · intro h0 h1; unfold decompressFile; simp [beq_false_of_ne h0, beq_false_of_ne h1]

/-- Exact characterization of `allWrappedBytes`:
`allWrappedBytes b off = true ↔ ∀ i < 32, b[off + i]! = 88`. -/
theorem allWrappedBytes_iff (b : ByteArray) (off : Nat) :
    allWrappedBytes b off = true ↔ ∀ i < 32, b[off + i]! = 88 := by
  unfold allWrappedBytes
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([:32] : Std.Legacy.Range).size = 32 := by simp [Std.Legacy.Range.size]
  rw [hsz]
  have hloop : ∀ l : List Nat,
      (Break.runK.match_1 (motive := fun _ => Id Bool)
        (forIn (m := Id) l ((none : Option Bool), ()) (fun i _ =>
          if (b[off + i]! != wrappedByte) = true then ForInStep.done (some false, ())
          else ForInStep.yield (none, ()))).1
        (fun r => r) (fun _ => true)) = true ↔
      ∀ i ∈ l, b[off + i]! = 88 := by
    intro l; induction l with
    | nil => simp [List.forIn_nil, Pure.pure]
    | cons x xs ih =>
      simp only [List.forIn_cons, Bind.bind]
      by_cases hx : (b[off + x]! != wrappedByte) = true
      · simp only [hx, ↓reduceIte, Pure.pure]
        constructor
        · intro h; exact Bool.noConfusion h
        · intro hall
          have := hall x (List.mem_cons_self ..)
          have hne : b[off + x]! ≠ 88 := bne_iff_ne.mp hx
          exact absurd this hne
      · have hxF : (b[off + x]! != wrappedByte) = false := Bool.eq_false_iff.mpr hx
        have hxEq : b[off + x]! = 88 := Classical.byContradiction fun hne => hx (bne_iff_ne.mpr hne)
        simp only [hxF, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        constructor
        · intro hall i hi
          rcases List.mem_cons.mp hi with rfl | hmem
          · exact hxEq
          · exact hall i hmem
        · intro hall i hi
          exact hall i (List.mem_cons_of_mem x hi)
  rw [hloop (List.range' 0 32 1)]
  constructor
  · intro hall i hi; exact hall i (List.mem_range'.mpr ⟨i, hi, by omega⟩)
  · intro hall i hi; obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi; simpa using hall k hk

theorem allWrappedBytes_wrappedDigest :
    allWrappedBytes Sui.Store.wrappedDigest 0 = true := by
  rw [allWrappedBytes_iff]
  intro i hi
  simpa using wrappedDigest_spec.2.1 i hi

/-- **Cryptographic Integrity & Rejection Guards of `parseManifestResult`**:
rejects `< 36` bytes, bad magic (`≠ 0x00C0FFEE`), SHA3-256 checksum mismatch, and bad enum variant. -/
theorem parseManifestResult_rejects_invalid (raw : ByteArray) :
    (raw.size < 36 → (parseManifestResult raw).ok = false) ∧
    (be32 raw 0 ≠ Sui.Snapshot.manifestMagic → (parseManifestResult raw).ok = false) ∧
    (Keccak.sha3_256 (raw.extract 0 (raw.size - 32)) ≠ raw.extract (raw.size - 32) raw.size →
      (parseManifestResult raw).ok = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; unfold parseManifestResult; simp [Id.run, Pure.pure, h]
  · intro h; unfold parseManifestResult
    by_cases hs : raw.size < 36 <;> simp [Id.run, Pure.pure, hs, bne_iff_ne.mpr h]
  · intro h; unfold parseManifestResult
    by_cases hs : raw.size < 36 <;> by_cases hm : be32 raw 0 = Sui.Snapshot.manifestMagic <;>
      simp [Id.run, Pure.pure, hs, hm, bne_iff_ne.mpr h]

/-- **Full Soundness of `parseManifestResult` & `parseManifest`**:
whenever `(parseManifestResult raw).ok = true`:
1. `raw.size ≥ 36` and `be32 raw 0 = 0x00C0FFEE`.
2. Exact SHA3-256 checksum match: `Keccak.sha3_256 (raw.extract 0 (raw.size - 32)) = raw.extract (raw.size - 32) raw.size`.
3. `snapshotVersion = 1` and `addressLength = 32`.
4. `parseManifest raw = some (parseManifestResult raw).manifest`. -/
theorem parseManifestResult_sound (raw : ByteArray)
    (hok : (parseManifestResult raw).ok = true) :
    raw.size ≥ 36 ∧
    be32 raw 0 = Sui.Snapshot.manifestMagic ∧
    Keccak.sha3_256 (raw.extract 0 (raw.size - 32)) = raw.extract (raw.size - 32) raw.size ∧
    (parseManifestResult raw).manifest.snapshotVersion = 1 ∧
    (parseManifestResult raw).manifest.addressLength = 32 ∧
    parseManifest raw = some (parseManifestResult raw).manifest := by
  have hrej := parseManifestResult_rejects_invalid raw
  have hsz : raw.size ≥ 36 := Classical.byContradiction fun h => by
    have := hrej.1 (by omega); rw [this] at hok; cases hok
  have hmag : be32 raw 0 = Sui.Snapshot.manifestMagic := Classical.byContradiction fun h => by
    have := hrej.2.1 h; rw [this] at hok; cases hok
  have hsha : Keccak.sha3_256 (raw.extract 0 (raw.size - 32)) = raw.extract (raw.size - 32) raw.size :=
    Classical.byContradiction fun h => by
      have := hrej.2.2 h; rw [this] at hok; cases hok
  have hpm : parseManifest raw = some (parseManifestResult raw).manifest := by
    unfold parseManifest; simp [hok]
  -- Extract ver = 1 and addrLen = 32 from the final guard in `parseManifestResult`
  have hverAddr : (parseManifestResult raw).manifest.snapshotVersion = 1 ∧
      (parseManifestResult raw).manifest.addressLength = 32 := by
    unfold parseManifestResult at hok ⊢
    simp only [Id.run, Pure.pure, Bind.bind] at hok ⊢
    have hnotlt : ¬ (raw.size < 4 + 32) := by omega
    simp only [hnotlt, hmag, hsha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases htag : ((Bcs.uleb32 raw (Bcs.start 4)).cur.err != 0 || (Bcs.uleb32 raw (Bcs.start 4)).val != 0) = true
    · simp [htag] at hok
    · have htagF : ((Bcs.uleb32 raw (Bcs.start 4)).cur.err != 0 || (Bcs.uleb32 raw (Bcs.start 4)).val != 0) = false :=
        Bool.eq_false_iff.mpr htag
      simp only [htagF, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hhdr : (Bcs.uleb32 raw (Bcs.start 4)).cur.pos + 9 > raw.size - 32
      · simp [hhdr] at hok
      · simp only [hhdr, ↓reduceIte] at hok ⊢
        let c0 := Bcs.take raw (Bcs.uleb32 raw (Bcs.start 4)).cur 9
        let nFiles := Bcs.length raw c0
        by_cases hnf : (nFiles.cur.err != 0) = true
        · simp [c0, nFiles, hnf] at hok
        · have hnfF : (nFiles.cur.err != 0) = false := Bool.eq_false_iff.mpr hnf
          simp only [c0, nFiles] at hnfF ⊢
          simp only [hnfF, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          by_cases hcnt : nFiles.val * 42 > raw.size - 32 - nFiles.cur.pos
          · simp [c0, nFiles, hcnt] at hok
          · simp only [c0, nFiles] at hcnt
            simp only [hcnt, ↓reduceIte] at hok ⊢
            let fileStep : Nat → Option ManifestResult × Bcs.Cur × Array FileMeta →
                Id (ForInStep (Option ManifestResult × Bcs.Cur × Array FileMeta)) :=
              fun _ __s =>
                let c := __s.2.1
                let files := __s.2.2
                let ft := Bcs.uleb32 raw c
                let c := ft.cur
                if (c.err != 0 || decide (ft.val > 1)) = true then
                  ForInStep.done (some ⟨false, "invalid file type tag", emptyManifest⟩, c, files)
                else if c.pos + 8 > raw.size - 32 then
                  ForInStep.done (some ⟨false, "truncated file metadata", emptyManifest⟩, c, files)
                else
                  let bucket := (Fast.le32 raw c.pos).toUInt32
                  let part := (Fast.le32 raw (c.pos + 4)).toUInt32
                  let c := Bcs.take raw c 8
                  let comp := Bcs.uleb32 raw c
                  let c := comp.cur
                  if (c.err != 0 || decide (comp.val > 1)) = true then
                    ForInStep.done (some ⟨false, "invalid compression tag", emptyManifest⟩, c, files)
                  else if c.pos + 32 > raw.size - 32 then
                    ForInStep.done (some ⟨false, "truncated file sha3", emptyManifest⟩, c, files)
                  else
                    let digest := raw.extract c.pos (c.pos + 32)
                    let c := Bcs.take raw c 32
                    let files := files.push ⟨ft.val.toUInt8, bucket, part, comp.val.toUInt8, digest⟩
                    ForInStep.yield (none, c, files)
            have hne : ∀ (l : List Nat) (s : Bcs.Cur × Array FileMeta) (r : ManifestResult),
                (forIn (m := Id) l ((none : Option ManifestResult), s) fileStep).1 = some r →
                r.ok = false := by
              intro l
              induction l with
              | nil => intro s r h; simp [List.forIn_nil, Pure.pure] at h
              | cons _ xs ih =>
                intro s r h
                simp only [List.forIn_cons, Bind.bind, fileStep] at h
                by_cases hc1 : ((Bcs.uleb32 raw s.1).cur.err != 0 || decide ((Bcs.uleb32 raw s.1).val > 1)) = true
                · simp only [hc1, ↓reduceIte, Pure.pure, Option.some.injEq] at h; subst h; rfl
                · have hc1F := Bool.eq_false_iff.mpr hc1
                  simp only [hc1F, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hc2 : (Bcs.uleb32 raw s.1).cur.pos + 8 > raw.size - 32
                  · simp only [hc2, ↓reduceIte, Pure.pure, Option.some.injEq] at h; subst h; rfl
                  · simp only [hc2, ↓reduceIte] at h
                    let c1 := Bcs.take raw (Bcs.uleb32 raw s.1).cur 8
                    by_cases hc3 : ((Bcs.uleb32 raw c1).cur.err != 0 || decide ((Bcs.uleb32 raw c1).val > 1)) = true
                    · simp only [c1] at hc3
                      simp only [hc3, ↓reduceIte, Pure.pure, Option.some.injEq] at h; subst h; rfl
                    · have hc3F := Bool.eq_false_iff.mpr hc3
                      simp only [c1] at hc3F
                      simp only [hc3F, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases hc4 : (Bcs.uleb32 raw c1).cur.pos + 32 > raw.size - 32
                      · simp only [c1] at hc4
                        simp only [hc4, ↓reduceIte, Pure.pure, Option.some.injEq] at h; subst h; rfl
                      · simp only [c1] at hc4
                        simp only [hc4, ↓reduceIte] at h
                        exact ih _ r h
            let forRes := forIn (m := Id) [: nFiles.val] ((none : Option ManifestResult), nFiles.cur, Array.emptyWithCapacity nFiles.val) fileStep
            have hstep_ok :
                (match forRes.1 with
                  | some r => r
                  | none =>
                    if (forRes.2.1.pos + 8 != raw.size - 32) = true then
                      ⟨false, "trailing bytes or truncated epoch in manifest", emptyManifest⟩
                    else if (raw[(Bcs.uleb32 raw (Bcs.start 4)).cur.pos]! != 1 ||
                        Fast.le64 raw ((Bcs.uleb32 raw (Bcs.start 4)).cur.pos + 1) != 32) = true then
                      ⟨false, "unsupported snapshot version or address length", emptyManifest⟩
                    else
                      ⟨true, "", ⟨raw[(Bcs.uleb32 raw (Bcs.start 4)).cur.pos]!,
                        Fast.le64 raw ((Bcs.uleb32 raw (Bcs.start 4)).cur.pos + 1),
                        forRes.2.2, Fast.le64 raw forRes.2.1.pos⟩⟩) =
                (Break.runK.match_1 (motive := fun _ => Id ManifestResult) forRes.1 (fun r => r) (fun _ =>
                    if (forRes.2.1.pos + 8 != raw.size - 32) = true then
                      ⟨false, "trailing bytes or truncated epoch in manifest", emptyManifest⟩
                    else if (raw[(Bcs.uleb32 raw (Bcs.start 4)).cur.pos]! != 1 ||
                        Fast.le64 raw ((Bcs.uleb32 raw (Bcs.start 4)).cur.pos + 1) != 32) = true then
                      ⟨false, "unsupported snapshot version or address length", emptyManifest⟩
                    else
                      ⟨true, "", ⟨raw[(Bcs.uleb32 raw (Bcs.start 4)).cur.pos]!,
                        Fast.le64 raw ((Bcs.uleb32 raw (Bcs.start 4)).cur.pos + 1),
                        forRes.2.2, Fast.le64 raw forRes.2.1.pos⟩⟩)) := by
              cases forRes.1 <;> rfl
            rw [← hstep_ok] at hok ⊢
            cases hfor : forRes.1 with
            | some r =>
              have hfor' := hfor
              simp only [forRes, Std.Legacy.Range.forIn_eq_forIn_range'] at hfor'
              have hrF := hne _ _ r hfor'
              rw [hfor] at hok
              dsimp only at hok
              rw [hrF] at hok; cases hok
            | none =>
              rw [hfor] at hok
              dsimp only at hok ⊢
              by_cases htrail : (forRes.2.1.pos + 8 != raw.size - 32) = true
              · simp [htrail] at hok
              · have htrailF := Bool.eq_false_iff.mpr htrail
                simp only [htrailF, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                by_cases hva : (raw[(Bcs.uleb32 raw (Bcs.start 4)).cur.pos]! != 1 ||
                    Fast.le64 raw ((Bcs.uleb32 raw (Bcs.start 4)).cur.pos + 1) != 32) = true
                · simp [hva] at hok
                · have hvaF := Bool.eq_false_iff.mpr hva
                  simp only [hvaF, Bool.false_eq_true, ↓reduceIte]
                  have hboth := Bool.or_eq_false_iff.mp hvaF
                  exact ⟨Classical.byContradiction fun hc => by rw [bne_iff_ne.mpr hc] at hboth; exact Bool.noConfusion hboth.1,
                         Classical.byContradiction fun hc => by rw [bne_iff_ne.mpr hc] at hboth; exact Bool.noConfusion hboth.2⟩
  exact ⟨hsz, hmag, hsha, hverAddr.1, hverAddr.2, hpm⟩

/-- **Strict Total Order Properties of `partitionLess`**:
irreflexive, asymmetric, transitive, and trichotomous on `(bucket, part)`! -/
theorem partitionLess_strict_order (a b c : Partition) :
    partitionLess a a = false ∧
    (partitionLess a b = true → partitionLess b a = false) ∧
    (partitionLess a b = true → partitionLess b c = true → partitionLess a c = true) ∧
    (partitionLess a b = false → partitionLess b a = false → a.bucket = b.bucket ∧ a.part = b.part) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold partitionLess; simp
  · intro hab
    unfold partitionLess at hab ⊢
    by_cases h1 : a.bucket = b.bucket
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hab ⊢
      have hlt : a.part.toNat < b.part.toNat := UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true hab)
      exact decide_eq_false (fun hba => by have := UInt32.lt_iff_toNat_lt.mp hba; omega)
    · have hne1 : (a.bucket != b.bucket) = true := bne_iff_ne.mpr h1
      have hne2 : (b.bucket != a.bucket) = true := bne_iff_ne.mpr (Ne.symm h1)
      simp only [hne1, ↓reduceIte] at hab
      simp only [hne2, ↓reduceIte]
      have hlt : a.bucket.toNat < b.bucket.toNat := UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true hab)
      exact decide_eq_false (fun hba => by have := UInt32.lt_iff_toNat_lt.mp hba; omega)
  · intro hab hbc
    unfold partitionLess at hab hbc ⊢
    have hab' : a.bucket.toNat < b.bucket.toNat ∨ (a.bucket = b.bucket ∧ a.part.toNat < b.part.toNat) := by
      by_cases h1 : a.bucket = b.bucket
      · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hab
        exact Or.inr ⟨h1, UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true hab)⟩
      · simp only [bne_iff_ne.mpr h1, ↓reduceIte] at hab
        exact Or.inl (UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true hab))
    have hbc' : b.bucket.toNat < c.bucket.toNat ∨ (b.bucket = c.bucket ∧ b.part.toNat < c.part.toNat) := by
      by_cases h2 : b.bucket = c.bucket
      · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbc
        exact Or.inr ⟨h2, UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true hbc)⟩
      · simp only [bne_iff_ne.mpr h2, ↓reduceIte] at hbc
        exact Or.inl (UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true hbc))
    rcases hab' with h1 | ⟨h1e, h1p⟩ <;> rcases hbc' with h2 | ⟨h2e, h2p⟩
    · have hlt : a.bucket.toNat < c.bucket.toNat := by omega
      have hne : a.bucket ≠ c.bucket := fun he => by rw [he] at hlt; omega
      simp [bne_iff_ne.mpr hne, UInt32.lt_iff_toNat_lt.mpr hlt]
    · rw [← h2e]
      have hne : a.bucket ≠ b.bucket := fun he => by rw [he] at h1; omega
      simp [bne_iff_ne.mpr hne, UInt32.lt_iff_toNat_lt.mpr h1]
    · rw [h1e]
      have hne : b.bucket ≠ c.bucket := fun he => by rw [he] at h2; omega
      simp [bne_iff_ne.mpr hne, UInt32.lt_iff_toNat_lt.mpr h2]
    · rw [h1e, h2e]
      simp [UInt32.lt_iff_toNat_lt.mpr (by omega : a.part.toNat < c.part.toNat)]
  · intro h1 h2
    unfold partitionLess at h1 h2
    by_cases hbk : a.bucket = b.bucket
    · simp only [hbk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hn1 : ¬ (a.part < b.part) := of_decide_eq_false h1
      have hn2 : ¬ (b.part < a.part) := of_decide_eq_false h2
      have hpe : a.part.toNat = b.part.toNat := by
        have hlt1 : ¬ (a.part.toNat < b.part.toNat) := fun h => hn1 (UInt32.lt_iff_toNat_lt.mpr h)
        have hlt2 : ¬ (b.part.toNat < a.part.toNat) := fun h => hn2 (UInt32.lt_iff_toNat_lt.mpr h)
        omega
      exact ⟨hbk, UInt32.toNat_inj.mp hpe⟩
    · simp only [bne_iff_ne.mpr hbk, ↓reduceIte] at h1
      simp only [bne_iff_ne.mpr (Ne.symm hbk), ↓reduceIte] at h2
      have hn1 : ¬ (a.bucket < b.bucket) := of_decide_eq_false h1
      have hn2 : ¬ (b.bucket < a.bucket) := of_decide_eq_false h2
      have hbe : a.bucket.toNat = b.bucket.toNat := by
        have hlt1 : ¬ (a.bucket.toNat < b.bucket.toNat) := fun h => hn1 (UInt32.lt_iff_toNat_lt.mpr h)
        have hlt2 : ¬ (b.bucket.toNat < a.bucket.toNat) := fun h => hn2 (UInt32.lt_iff_toNat_lt.mpr h)
        omega
      exact absurd (UInt32.toNat_inj.mp hbe) hbk

/-- `partitionsOf` invariants:
1. Empty manifest produces `(# [], "")`.
2. Any singleton manifest (1 file) is rejected as unpaired (`"unpaired object/reference partition in manifest"`).
3. Duplicate object files for the same `(bucket, part)` are rejected with `"duplicate object file in manifest"`.
4. A valid `(obj, ref)` pair for `(bucket, part)` succeeds and produces the exact single partition. -/
theorem partitionsOf_empty (ver : UInt8) (addrLen ep : UInt64) :
    partitionsOf ⟨ver, addrLen, #[], ep⟩ = (#[], "") := by
  unfold partitionsOf
  simp [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]

theorem partitionsOf_rejects_singleton (ver : UInt8) (addrLen ep : UInt64) (f : FileMeta) :
    partitionsOf ⟨ver, addrLen, #[f], ep⟩ = (#[], "unpaired object/reference partition in manifest") := by
  unfold partitionsOf
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Array.size_singleton]
  have hr1 : List.range' 0 ((1 - 0 + 1 - 1) / 1) 1 = [0] := by decide
  rw [hr1]
  by_cases hkind : f.kind = fileTypeObject
  · simp [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure, hkind]
  · simp [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure, hkind]

theorem partitionsOf_rejects_duplicate_obj (ver : UInt8) (addrLen ep : UInt64)
    (f1 f2 : FileMeta) (hb : f1.bucket = f2.bucket) (hp : f1.part = f2.part)
    (hk1 : f1.kind = fileTypeObject) (hk2 : f2.kind = fileTypeObject) :
    partitionsOf ⟨ver, addrLen, #[f1, f2], ep⟩ = (#[], "duplicate object file in manifest") := by
  unfold partitionsOf
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size]
  have hsz2 : (#[f1, f2] : Array FileMeta).size = 2 := rfl
  rw [hsz2]
  have hr2 : List.range' 0 ((2 - 0 + 1 - 1) / 1) 1 = [0, 1] := by decide
  rw [hr2]
  simp [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure, hb, hp, hk1, hk2]

theorem partitionsOf_valid_pair (ver : UInt8) (addrLen ep : UInt64)
    (fObj fRef : FileMeta) (hb : fObj.bucket = fRef.bucket) (hp : fObj.part = fRef.part)
    (hk1 : fObj.kind = fileTypeObject) (hk2 : fRef.kind = fileTypeReference) :
    partitionsOf ⟨ver, addrLen, #[fObj, fRef], ep⟩ =
      (#[⟨fObj.bucket, fObj.part, fObj, fRef⟩], "") := by
  unfold partitionsOf
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size]
  have hsz2 : (#[fObj, fRef] : Array FileMeta).size = 2 := rfl
  rw [hsz2]
  have hr2 : List.range' 0 ((2 - 0 + 1 - 1) / 1) 1 = [0, 1] := by decide
  rw [hr2]
  have hkne : fRef.kind ≠ fileTypeObject := by rw [hk2]; decide
  simp [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure, hb, hp, hk1, hkne]

private theorem id_run_eq {α : Type} (x : Id α) : Id.run x = x := rfl
private theorem if_pos_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]
private theorem if_neg_eq {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- **Integrity Guards of `checkPartition`**:
rejects object file SHA3-256 mismatch, reference file SHA3-256 mismatch, decompression errors,
bad `.obj` magic (`≠ 0x00B7EC75`), bad `.ref` magic (`≠ 0xDEADBEEF`), and any `.ref` file whose
body length `(rb.size - 4)` is not an exact multiple of 72 bytes! -/
theorem checkPartition_integrity_guards (p : Partition) (objRaw refRaw : ByteArray) :
    (Keccak.sha3_256 objRaw ≠ p.obj.sha3 → (checkPartition p objRaw refRaw).ok = false) ∧
    (Keccak.sha3_256 objRaw = p.obj.sha3 → Keccak.sha3_256 refRaw ≠ p.ref.sha3 →
      (checkPartition p objRaw refRaw).ok = false) ∧
    (Keccak.sha3_256 objRaw = p.obj.sha3 → Keccak.sha3_256 refRaw = p.ref.sha3 →
      (decompressFile objRaw p.obj.compression).2 = "" →
      (decompressFile refRaw p.ref.compression).2 = "" →
      let ob := (decompressFile objRaw p.obj.compression).1
      let rb := (decompressFile refRaw p.ref.compression).1
      (ob.size < 4 ∨ be32 ob 0 ≠ objectMagic → (checkPartition p objRaw refRaw).ok = false) ∧
      (ob.size ≥ 4 → be32 ob 0 = objectMagic →
        (rb.size < 4 ∨ be32 rb 0 ≠ referenceMagic) → (checkPartition p objRaw refRaw).ok = false) ∧
      (ob.size ≥ 4 → be32 ob 0 = objectMagic → rb.size ≥ 4 → be32 rb 0 = referenceMagic →
        (rb.size - 4) % refLen ≠ 0 → (checkPartition p objRaw refRaw).ok = false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold checkPartition; rw [id_run_eq]
    have hb : (Keccak.sha3_256 objRaw != p.obj.sha3) = true := bne_iff_ne.mpr h
    rw [if_pos_eq hb]; rfl
  · intro h1 h2
    unfold checkPartition; rw [id_run_eq]
    have hb1 : ¬ ((Keccak.sha3_256 objRaw != p.obj.sha3) = true) := by simp [h1]
    have hb2 : (Keccak.sha3_256 refRaw != p.ref.sha3) = true := bne_iff_ne.mpr h2
    rw [if_neg_eq hb1, if_pos_eq hb2]; rfl
  · intro h1 h2 hoErr hrErr
    have hpre : ∀ (ob rb : ByteArray),
        decompressFile objRaw p.obj.compression = (ob, "") →
        decompressFile refRaw p.ref.compression = (rb, "") →
        ((ob.size < 4 ∨ be32 ob 0 ≠ objectMagic → (checkPartition p objRaw refRaw).ok = false) ∧
         (ob.size ≥ 4 → be32 ob 0 = objectMagic →
           (rb.size < 4 ∨ be32 rb 0 ≠ referenceMagic) → (checkPartition p objRaw refRaw).ok = false) ∧
         (ob.size ≥ 4 → be32 ob 0 = objectMagic → rb.size ≥ 4 → be32 rb 0 = referenceMagic →
           (rb.size - 4) % refLen ≠ 0 → (checkPartition p objRaw refRaw).ok = false)) := by
      intro ob rb hob hrb
      have hb1 : ¬ ((Keccak.sha3_256 objRaw != p.obj.sha3) = true) := by simp [h1]
      have hb2 : ¬ ((Keccak.sha3_256 refRaw != p.ref.sha3) = true) := by simp [h2]
      have he1 : ¬ (("" != "") = true) := by decide
      refine ⟨?_, ?_, ?_⟩
      · intro hbad
        unfold checkPartition; rw [id_run_eq]
        rw [if_neg_eq hb1, if_neg_eq hb2, hob, hrb]
        dsimp only
        rw [if_neg_eq he1, if_neg_eq he1]
        have hcond : (decide (ob.size < 4) || be32 ob 0 != objectMagic) = true := by
          rcases hbad with ha | hb
          · simp [ha]
          · simp [bne_iff_ne.mpr hb]
        rw [if_pos_eq hcond]; rfl
      · intro hos hom hbad
        unfold checkPartition; rw [id_run_eq]
        rw [if_neg_eq hb1, if_neg_eq hb2, hob, hrb]
        dsimp only
        rw [if_neg_eq he1, if_neg_eq he1]
        have hokO : ¬ ((decide (ob.size < 4) || be32 ob 0 != objectMagic) = true) := by
          have hnot : ¬ (ob.size < 4) := by omega
          simp [hnot, hom]
        rw [if_neg_eq hokO]
        have hcond : (decide (rb.size < 4) || be32 rb 0 != referenceMagic) = true := by
          rcases hbad with ha | hb
          · simp [ha]
          · simp [bne_iff_ne.mpr hb]
        rw [if_pos_eq hcond]; rfl
      · intro hos hom hrs hrm hmod
        unfold checkPartition; rw [id_run_eq]
        rw [if_neg_eq hb1, if_neg_eq hb2, hob, hrb]
        dsimp only
        rw [if_neg_eq he1, if_neg_eq he1]
        have hokO : ¬ ((decide (ob.size < 4) || be32 ob 0 != objectMagic) = true) := by
          have hnot : ¬ (ob.size < 4) := by omega
          simp [hnot, hom]
        have hokR : ¬ ((decide (rb.size < 4) || be32 rb 0 != referenceMagic) = true) := by
          have hnot : ¬ (rb.size < 4) := by omega
          simp [hnot, hrm]
        rw [if_neg_eq hokO, if_neg_eq hokR]
        have hcond : ((rb.size - 4) % refLen != 0) = true := bne_iff_ne.mpr hmod
        rw [if_pos_eq hcond]; rfl
    cases hob : decompressFile objRaw p.obj.compression with
    | mk ob oe =>
      rw [hob] at hoErr; dsimp only at hoErr; subst hoErr
      cases hrb : decompressFile refRaw p.ref.compression with
      | mk rb re =>
        rw [hrb] at hrErr; dsimp only at hrErr; subst hrErr
        exact hpre ob rb hob hrb

/-- Exact framed byte-size conservation for `framePartitionEntries`:
every entry contributes `objHdrLen + (if isWrapped then 0 else bytes.size) + 4` bytes. -/
def expectedFramedSize (entries : Array SnapshotEntry) : List Nat → Nat
  | [] => 0
  | j :: js =>
    let e := entries[j]!
    (objHdrLen + (if e.isWrapped then 0 else e.bytes.size) + 4) + expectedFramedSize entries js

theorem framePartitionEntries_size (entries : Array SnapshotEntry)
    (hvalid : ∀ i < entries.size,
      entries[i]!.id.size = 32 ∧
      (entries[i]!.isWrapped = false → entries[i]!.digest.size = 32 ∧ entries[i]!.bytes.size < 2 ^ 32)) :
    (framePartitionEntries entries).size =
      expectedFramedSize entries (List.range' 0 entries.size 1) := by
  unfold framePartitionEntries
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([:entries.size] : Std.Legacy.Range).size = entries.size := by simp [Std.Legacy.Range.size]
  rw [hsz]
  have hloop : ∀ (l : List Nat) (b : ByteArray), (∀ j ∈ l, j < entries.size) →
      ((forIn (m := Id) l b (fun j batch =>
        let e := entries[j]!
        if e.isWrapped = true then
          ForInStep.yield (Sui.Store.appendObjRecordTo batch recKindWrap e.id e.version wrappedDigest ByteArray.empty)
        else
          ForInStep.yield (Sui.Store.appendObjRecordTo batch recKindPut e.id e.version e.digest e.bytes))).run).size =
        b.size + expectedFramedSize entries l := by
    intro l; induction l with
    | nil => intro b _; simp [List.forIn_nil, Pure.pure, Id.run, expectedFramedSize]
    | cons x xs ih =>
      intro b hmem
      simp only [List.forIn_cons, Bind.bind, expectedFramedSize]
      have hx := hvalid x (hmem x (List.mem_cons_self ..))
      by_cases hw : entries[x]!.isWrapped = true
      · simp only [hw, ↓reduceIte]
        have hrec := ih (Sui.Store.appendObjRecordTo b recKindWrap entries[x]!.id entries[x]!.version wrappedDigest ByteArray.empty)
          (fun j hj => hmem j (List.mem_cons_of_mem x hj))
        have happ := (appendObjRecordTo_spec b recKindWrap entries[x]!.id entries[x]!.version
          wrappedDigest ByteArray.empty hx.1 wrappedDigest_spec.1 (by decide)).1
        have he0 : ByteArray.empty.size = 0 := rfl
        rw [happ, he0] at hrec
        simp only [Id.run] at hrec ⊢; omega
      · have hwF : entries[x]!.isWrapped = false := Bool.eq_false_iff.mpr hw
        simp only [hwF, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih (Sui.Store.appendObjRecordTo b recKindPut entries[x]!.id entries[x]!.version entries[x]!.digest entries[x]!.bytes)
          (fun j hj => hmem j (List.mem_cons_of_mem x hj))
        have hnd := hx.2 hwF
        have happ := (appendObjRecordTo_spec b recKindPut entries[x]!.id entries[x]!.version
          entries[x]!.digest entries[x]!.bytes hx.1 hnd.1 hnd.2).1
        rw [happ] at hrec
        simp only [Id.run] at hrec ⊢; omega
  have hmemR : ∀ j ∈ List.range' 0 entries.size 1, j < entries.size := by
    intro j hj; obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj; omega
  have hres := hloop (List.range' 0 entries.size 1)
    (ByteArray.emptyWithCapacity (forIn (m := Id) (List.range' 0 entries.size 1) 0 (fun j est =>
      ForInStep.yield (est + objHdrLen + entries[j]!.bytes.size + 4)))) hmemR
  have h0 : (ByteArray.emptyWithCapacity (forIn (m := Id) (List.range' 0 entries.size 1) 0 (fun j est =>
      ForInStep.yield (est + objHdrLen + entries[j]!.bytes.size + 4)))).size = 0 := rfl
  rw [h0, Nat.zero_add] at hres
  exact hres

/-- `decodeWorkerReport` rejects any truncated report `< 53` bytes (`ok = false`). -/
theorem decodeWorkerReport_rejects_short (b : ByteArray) (h : b.size < 53) :
    (decodeWorkerReport b).ok = false ∧
    (decodeWorkerReport b).objCount = 0 ∧
    (decodeWorkerReport b).wrappedCount = 0 := by
  unfold decodeWorkerReport; simp [h]

/-- Exact framing size & lossless round-trip of `encodeWorkerReport` / `decodeWorkerReport`:
for any valid `WorkerReport r` (`objCount < 2^64`, `wrappedCount < 2^64`, `ecmhBytes.size = 32`),
encoding yields exactly `53 + r.err.toUTF8.size` bytes and decoding recovers exact `ok`, `objCount`,
`wrappedCount`, and `ecmhBytes` (plus `err = ""` when `r.err = ""`)! -/
theorem workerReport_encode_decode_roundtrip (r : WorkerReport)
    (hecmh : r.ecmhBytes.size = 32)
    (ho : r.objCount < 2 ^ 64) (hw : r.wrappedCount < 2 ^ 64) :
    let enc := encodeWorkerReport r
    let dec := decodeWorkerReport enc
    enc.size = 53 + r.err.toUTF8.size ∧
    dec.ok = r.ok ∧
    dec.objCount = r.objCount ∧
    dec.wrappedCount = r.wrappedCount ∧
    dec.ecmhBytes = r.ecmhBytes ∧
    (r.err = "" → dec.err = "") := by
  unfold encodeWorkerReport
  simp only [Id.run, Pure.pure]
  let eb := r.err.toUTF8
  let b0 := ByteArray.emptyWithCapacity (53 + eb.size)
  let b1 := b0.push (if r.ok then 1 else 0)
  let b2 := Fast.push64 b1 r.objCount.toUInt64
  let b3 := Fast.push64 b2 r.wrappedCount.toUInt64
  let b4 := b3 ++ (if r.ecmhBytes.size == 32 then r.ecmhBytes else Sui.Store.zero32)
  let b5 := Fast.push32 b4 eb.size.toUInt64
  let b6 := b5 ++ eb
  have hecmhB : (r.ecmhBytes.size == 32) = true := beq_iff_eq.mpr hecmh
  have hb4eq : b4 = b3 ++ r.ecmhBytes := by simp [b4, hecmhB]
  have hs0 : b0.size = 0 := rfl
  have hs1 : b1.size = 1 := by simp [b1, ByteArray.size_push, hs0]
  have hs2 : b2.size = 9 := by simp [b2, size_push64, hs1]
  have hs3 : b3.size = 17 := by simp [b3, size_push64, hs2]
  have hs4 : b4.size = 49 := by rw [hb4eq, ByteArray.size_append, hs3, hecmh]
  have hs5 : b5.size = 53 := by simp [b5, size_push32, hs4]
  have hs6 : b6.size = 53 + eb.size := by simp [b6, ByteArray.size_append, hs5]
  have hnotlt : ¬ (b6.size < 53) := by omega
  have hpush32_lt : ∀ (a : ByteArray) (v : UInt64) (i : Nat), i < a.size → (Fast.push32 a v)[i]! = a[i]! := by
    intro a v i hi; unfold Fast.push32 Fast.push16; repeat rw [byteArray_get!_push]
    simp [ByteArray.size_push, show i < a.size + 1 by omega, show i < a.size + 2 by omega,
          show i < a.size + 3 by omega, hi]
  have hpush64_lt : ∀ (a : ByteArray) (v : UInt64) (i : Nat), i < a.size → (Fast.push64 a v)[i]! = a[i]! := by
    intro a v i hi; unfold Fast.push64
    rw [hpush32_lt _ _ i (by rw [size_push32]; omega), hpush32_lt a _ i hi]
  have hextract_push32 : ∀ (a : ByteArray) (v : UInt64) (s e : Nat), e ≤ a.size →
      (Fast.push32 a v).extract s e = a.extract s e := by
    intro a v s e he; unfold Fast.push32 Fast.push16
    repeat rw [byteArray_extract_push_left _ _ _ _ (by simp [ByteArray.size_push]; omega)]
    exact byteArray_extract_push_left a _ s e he
  have hokEq : (b6[0]! != 0) = r.ok := by
    rw [show b6 = b5 ++ eb from rfl, byteArray_get!_append_left _ _ 0 (by omega),
        show b5 = Fast.push32 b4 eb.size.toUInt64 from rfl, hpush32_lt _ _ 0 (by omega),
        hb4eq, byteArray_get!_append_left _ _ 0 (by omega),
        show b3 = Fast.push64 b2 r.wrappedCount.toUInt64 from rfl, hpush64_lt _ _ 0 (by omega),
        show b2 = Fast.push64 b1 r.objCount.toUInt64 from rfl, hpush64_lt _ _ 0 (by omega)]
    simp only [b1, byteArray_get!_push, hs0, Nat.lt_irrefl, ↓reduceIte]
    cases r.ok <;> decide
  have hobjEq : (Fast.le64 b6 1).toNat = r.objCount := by
    rw [show b6 = b5 ++ eb from rfl, le64_append_left _ _ 1 (by omega),
        show b5 = Fast.push32 b4 eb.size.toUInt64 from rfl, le64_push32_left _ _ 1 (by omega),
        hb4eq, le64_append_left _ _ 1 (by omega),
        show b3 = Fast.push64 b2 r.wrappedCount.toUInt64 from rfl, le64_push64_left _ _ 1 (by omega),
        ← hs1, fast_le64_push64 b1 r.objCount.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt ho]
  have hwrapEq : (Fast.le64 b6 9).toNat = r.wrappedCount := by
    rw [show b6 = b5 ++ eb from rfl, le64_append_left _ _ 9 (by omega),
        show b5 = Fast.push32 b4 eb.size.toUInt64 from rfl, le64_push32_left _ _ 9 (by omega),
        hb4eq, le64_append_left _ _ 9 (by omega), ← hs2,
        fast_le64_push64 b2 r.wrappedCount.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hw]
  have hecmhEq : b6.extract 17 49 = r.ecmhBytes := by
    rw [show b6 = b5 ++ eb from rfl, byteArray_extract_append_left _ _ 17 49 (by omega),
        show b5 = Fast.push32 b4 eb.size.toUInt64 from rfl, hextract_push32 _ _ 17 49 (by omega), hb4eq]
    rw [show (17 : Nat) = b3.size by omega, show (49 : Nat) = b3.size + r.ecmhBytes.size by omega]
    exact byteArray_extract_append_end b3 r.ecmhBytes
  have herrEq : r.err = "" → (decodeWorkerReport b6).err = "" := by
    intro herr
    have heb0 : eb.size = 0 := by simp [eb, herr]
    have helen : (Fast.le32 b6 49).toNat = 0 := by
      rw [show b6 = b5 ++ eb from rfl, le32_append_left _ _ 49 (by omega), ← hs4,
          show b5 = Fast.push32 b4 (0 : UInt32).toUInt64 by simp [b5, heb0],
          fast_le32_push32 b4 0]
      rfl
    unfold decodeWorkerReport
    simp [hnotlt, helen]
  have hdec : (decodeWorkerReport b6).ok = r.ok ∧
      (decodeWorkerReport b6).objCount = r.objCount ∧
      (decodeWorkerReport b6).wrappedCount = r.wrappedCount ∧
      (decodeWorkerReport b6).ecmhBytes = r.ecmhBytes := by
    unfold decodeWorkerReport
    simp only [hnotlt, ↓reduceIte]
    exact ⟨hokEq, hobjEq, hwrapEq, hecmhEq⟩
  exact ⟨hs6, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2, herrEq⟩

/-- `zstdWrapRaw ByteArray.empty` produces the exact 13-byte RFC 8878 Zstandard empty frame
with magic `0xFD2FB528`, content size `0`, and final raw block header `[1, 0, 0]`. -/
theorem zstdWrapRaw_empty_rfc8878 :
    let z := zstdWrapRaw ByteArray.empty
    z.size = 13 ∧
    Fast.le32 z 0 = 0xFD2FB528 ∧
    Fast.le32 z 6 = 0 ∧
    z[10]! = 1 ∧ z[11]! = 0 ∧ z[12]! = 0 := by
  have heq : zstdWrapRaw ByteArray.empty =
      (((Fast.push32 (((Fast.push32 (ByteArray.emptyWithCapacity 64) 0xFD2FB528).push 0x80).push 0x38) 0).push 1).push 0).push 0 := by
    unfold zstdWrapRaw
    rw [id_run_eq]
    have h0 : (ByteArray.empty.size == 0) = true := rfl
    change (if (ByteArray.empty.size == 0) = true then _ else _) = _
    rw [if_pos_eq h0]
    rfl
  rw [heq]
  decide

/-- `commitmentOfSummary` returns `none` whenever summary parsing fails or the checkpoint is
not an end-of-epoch summary. -/
theorem commitmentOfSummary_non_eoe (blob : ByteArray) (sp : Bcs.Span)
    (h : (Sui.Summary.parse blob sp).ok = false ∨ (Sui.Summary.parse blob sp).endOfEpoch = false) :
    commitmentOfSummary blob sp = none := by
  unfold commitmentOfSummary
  have hb : (!(Sui.Summary.parse blob sp).ok || !(Sui.Summary.parse blob sp).endOfEpoch) = true := by
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]
  simp [Id.run, Pure.pure, hb]

end Proofs.SuiExec.StoreSnapshot
