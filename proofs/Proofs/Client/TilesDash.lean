import Proofs.Prelude
import Tiles
import FetchTile
import VerifyTile
import P2pTile
import HttpTile
import Dash

/-!
# Formal Verification of the Tile Pipeline, IPC Protocol, P2P/HTTP Tiles, and Dashboard

Kernel-checked proofs covering all 6 tile & dashboard modules in `client/`:
- `Tiles`: `packAddr`/`addrIp`/`addrPort` bijection, `dataTag`/`tagSeq`/`tagFlags` round-trip
  and injectivity, IPC tag disjointness, shared `FM.*` metrics memory map non-overlap, ring slot
  bounds, and `joinSources` preservation
- `FetchTile`: round-robin verify-tile load-balancing bijection, SPSC ring matrix injectivity,
  inline vs file-fallback tag framing, `requestBytes` wire round-trip, `Notice` framing, and
  `deliver` inline path specification
- `VerifyTile`: atomic staging/quarantine filename disjointness, parked-checkpoint soundness
  (`vNoCommittee ≠ vOk`), verifier-tile gating (failed checkpoints never saved or forwarded to
  the zero-copy blob ring), `Committees.add` size bound (`≤ 2`), `keepParked` filter soundness,
  and `nextData` boundary behavior
- `P2pTile`: `parsePeerTarget` host:port validation soundness, `defaultTargets` non-emptiness,
  `emptyPeer`/`tagTip` invariants, and 8-byte tip-notice wire round-trip
- `HttpTile`: `requestIn` buffer-cap termination, `\r\n\r\n`/`\n\n` detection, append
  monotonicity, endpoint route disjointness, `answer` dispatch equations, and `sendNow` boundary
- `Dash`: `FDash.perSec` and `FDash.avgMs` division-by-zero safety and monotonicity, Prometheus
  `FDash.metric` formatting injectivity, and tip-lag percentile rank bounds & clamping

Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

namespace Proofs.Client.TilesDash

-- ============================================================================
-- Pure Kernel Loop & Little-Endian Codec Helpers
-- ============================================================================

private theorem list_forIn_invariant {α β : Type} (I : β → Prop)
    (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (hinit : I init)
    (hstep : ∀ a ∈ l, ∀ b, I b → match (f a b).run with
      | ForInStep.done b' => I b'
      | ForInStep.yield b' => I b') :
    I (forIn l init f : Id β).run := by
  induction l generalizing init with
  | nil =>
    rw [List.forIn_nil]
    exact hinit
  | cons x xs ih =>
    rw [List.forIn_cons]
    have hx := hstep x List.mem_cons_self init hinit
    dsimp only [Id.run, bind, pure] at hx ⊢
    cases hfx : f x init with
    | done b' =>
      rw [hfx] at hx
      exact hx
    | yield b' =>
      rw [hfx] at hx
      exact ih b' hx (fun a ha => hstep a (List.mem_cons_of_mem x ha))

private theorem push16_size (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  simp [Fast.push16, ByteArray.size_push]

private theorem push32_size (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  simp [Fast.push32, push16_size]

private theorem push64_size (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  simp [Fast.push64, push32_size]

private theorem byteArray_get_push_lt (b : ByteArray) (x : UInt8) (i : Nat) (h : i < b.size) :
    (b.push x)[i]! = b[i]! := by
  have h1 : i < (b.push x).size := by rw [ByteArray.size_push]; omega
  rw [getElem!_pos (b.push x) i h1, getElem!_pos b i h]
  change (b.data.push x)[i] = b.data[i]
  exact Array.getElem_push_lt h

private theorem byteArray_get_push_eq (b : ByteArray) (x : UInt8) :
    (b.push x)[b.size]! = x := by
  have h1 : b.size < (b.push x).size := by rw [ByteArray.size_push]; omega
  rw [getElem!_pos (b.push x) b.size h1]
  change (b.data.push x)[b.data.size] = x
  exact Array.getElem_push_eq

private theorem push16_get_lt (b : ByteArray) (v : UInt64) (i : Nat) (h : i < b.size) :
    (Fast.push16 b v)[i]! = b[i]! := by
  unfold Fast.push16
  rw [byteArray_get_push_lt _ _ _ (by rw [ByteArray.size_push]; omega), byteArray_get_push_lt _ _ _ h]

private theorem push16_get_0 (b : ByteArray) (v : UInt64) :
    (Fast.push16 b v)[b.size]! = v.toUInt8 := by
  unfold Fast.push16
  rw [byteArray_get_push_lt _ _ _ (by rw [ByteArray.size_push]; omega), byteArray_get_push_eq]

private theorem push16_get_1 (b : ByteArray) (v : UInt64) :
    (Fast.push16 b v)[b.size + 1]! = (v >>> 8).toUInt8 := by
  unfold Fast.push16
  have hs : (b.push v.toUInt8).size = b.size + 1 := ByteArray.size_push
  rw [← hs, byteArray_get_push_eq]

private theorem push32_get_lt (b : ByteArray) (v : UInt64) (i : Nat) (h : i < b.size) :
    (Fast.push32 b v)[i]! = b[i]! := by
  unfold Fast.push32
  rw [push16_get_lt _ _ _ (by rw [push16_size]; omega), push16_get_lt _ _ _ h]

private theorem push64_get_lt (b : ByteArray) (v : UInt64) (i : Nat) (h : i < b.size) :
    (Fast.push64 b v)[i]! = b[i]! := by
  unfold Fast.push64
  rw [push32_get_lt _ _ _ (by rw [push32_size]; omega), push32_get_lt _ _ _ h]

private theorem shiftRight_add (v : UInt64) (a b : UInt64)
    (ha : a.toNat < 64) (hb : b.toNat < 64) (hab : a.toNat + b.toNat < 64) :
    (v >>> a) >>> b = v >>> (a + b) := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_shiftRight, UInt64.toNat_add, Nat.testBit_shiftRight]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hab]
  congr 1
  omega

private theorem push32_get_bytes (b : ByteArray) (v : UInt64) :
    (Fast.push32 b v)[b.size]! = v.toUInt8 ∧
    (Fast.push32 b v)[b.size + 1]! = (v >>> 8).toUInt8 ∧
    (Fast.push32 b v)[b.size + 2]! = (v >>> 16).toUInt8 ∧
    (Fast.push32 b v)[b.size + 3]! = (v >>> 24).toUInt8 := by
  unfold Fast.push32
  have hs := push16_size b v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [push16_get_lt _ _ _ (by omega), push16_get_0]
  · rw [push16_get_lt _ _ _ (by omega), push16_get_1]
  · rw [← hs, push16_get_0]
  · have h3 : b.size + 3 = (Fast.push16 b v).size + 1 := by omega
    rw [h3, push16_get_1, shiftRight_add v 16 8 (by decide) (by decide) (by decide)]
    rfl

private theorem push64_get_bytes (b : ByteArray) (v : UInt64) :
    (Fast.push64 b v)[b.size]! = v.toUInt8 ∧
    (Fast.push64 b v)[b.size + 1]! = (v >>> 8).toUInt8 ∧
    (Fast.push64 b v)[b.size + 2]! = (v >>> 16).toUInt8 ∧
    (Fast.push64 b v)[b.size + 3]! = (v >>> 24).toUInt8 ∧
    (Fast.push64 b v)[b.size + 4]! = (v >>> 32).toUInt8 ∧
    (Fast.push64 b v)[b.size + 5]! = (v >>> 40).toUInt8 ∧
    (Fast.push64 b v)[b.size + 6]! = (v >>> 48).toUInt8 ∧
    (Fast.push64 b v)[b.size + 7]! = (v >>> 56).toUInt8 := by
  unfold Fast.push64
  have hs := push32_size b v
  have ⟨a0, a1, a2, a3⟩ := push32_get_bytes b v
  have ⟨c0, c1, c2, c3⟩ := push32_get_bytes (Fast.push32 b v) (v >>> 32)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [push32_get_lt _ _ _ (by omega), a0]
  · rw [push32_get_lt _ _ _ (by omega), a1]
  · rw [push32_get_lt _ _ _ (by omega), a2]
  · rw [push32_get_lt _ _ _ (by omega), a3]
  · rw [← hs, c0]
  · rw [show b.size + 5 = (Fast.push32 b v).size + 1 by omega, c1,
        shiftRight_add v 32 8 (by decide) (by decide) (by decide)]; rfl
  · rw [show b.size + 6 = (Fast.push32 b v).size + 2 by omega, c2,
        shiftRight_add v 32 16 (by decide) (by decide) (by decide)]; rfl
  · rw [show b.size + 7 = (Fast.push32 b v).size + 3 by omega, c3,
        shiftRight_add v 32 24 (by decide) (by decide) (by decide)]; rfl

private theorem byte_shift_testBit (v : UInt64) (k i : Nat) (hk : k < 8) (hi : i < 64) :
    (((v >>> (8 * k).toUInt64).toUInt8.toUInt64 <<< (8 * k).toUInt64).toNat).testBit i =
      (decide (8 * k ≤ i) && decide (i < 8 * k + 8) && v.toNat.testBit i) := by
  have hk_mod : (8 * k).toUInt64.toNat % 64 = 8 * k := by
    have : (8 * k).toUInt64.toNat = 8 * k := by
      change (8 * k) % 2 ^ 64 = 8 * k
      exact Nat.mod_eq_of_lt (by omega)
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
    UInt64.toNat_shiftRight, hk_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, hi, decide_true, Bool.true_and]
  by_cases hge : 8 * k ≤ i
  · by_cases hlt : i < 8 * k + 8
    · have hsub : i - 8 * k < 8 := by omega
      have hadd : 8 * k + (i - 8 * k) = i := by omega
      simp [hge, hlt, hsub, hadd]
    · have hsub : ¬(i - 8 * k < 8) := by omega
      simp [hge, hlt, hsub]
  · simp [hge]

/-- Little-endian 64-bit write-then-read round-trip at offset `b.size`. -/
private theorem fast_le64_push64 (b : ByteArray) (v : UInt64) :
    Fast.le64 (Fast.push64 b v) b.size = v := by
  have hsz : (Fast.push64 b v).size = b.size + 8 := push64_size b v
  have ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := push64_get_bytes b v
  unfold Fast.le64
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrange : List.range' 0 ([0:8] : Std.Legacy.Range).size 1 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hrange]
  simp only [List.forIn_cons, List.forIn_nil, bind, pure, Fast.byte, hsz, Nat.add_zero,
    show b.size < b.size + 8 by omega, show b.size + 1 < b.size + 8 by omega,
    show b.size + 2 < b.size + 8 by omega, show b.size + 3 < b.size + 8 by omega,
    show b.size + 4 < b.size + 8 by omega, show b.size + 5 < b.size + 8 by omega,
    show b.size + 6 < b.size + 8 by omega, show b.size + 7 < b.size + 8 by omega,
    ↓reduceIte, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  by_cases hi : i < 64
  · simp only [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_zero, Nat.zero_testBit, Bool.false_or]
    have h0 := byte_shift_testBit v 0 i (by omega) hi
    have h1 := byte_shift_testBit v 1 i (by omega) hi
    have h2 := byte_shift_testBit v 2 i (by omega) hi
    have h3 := byte_shift_testBit v 3 i (by omega) hi
    have h4 := byte_shift_testBit v 4 i (by omega) hi
    have h5 := byte_shift_testBit v 5 i (by omega) hi
    have h6 := byte_shift_testBit v 6 i (by omega) hi
    have h7 := byte_shift_testBit v 7 i (by omega) hi
    have hs0 : v >>> (8 * 0 : Nat).toUInt64 = v := by
      apply UInt64.toNat_inj.mp; simp
    have hs1 : (8 * 1 : Nat).toUInt64 = (8 : UInt64) := rfl
    have hs2 : (8 * 2 : Nat).toUInt64 = (16 : UInt64) := rfl
    have hs3 : (8 * 3 : Nat).toUInt64 = (24 : UInt64) := rfl
    have hs4 : (8 * 4 : Nat).toUInt64 = (32 : UInt64) := rfl
    have hs5 : (8 * 5 : Nat).toUInt64 = (40 : UInt64) := rfl
    have hs6 : (8 * 6 : Nat).toUInt64 = (48 : UInt64) := rfl
    have hs7 : (8 * 7 : Nat).toUInt64 = (56 : UInt64) := rfl
    rw [hs0] at h0
    rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3; rw [hs4] at h4
    rw [hs5] at h5; rw [hs6] at h6; rw [hs7] at h7
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    cases hb : v.toNat.testBit i <;> simp only [Bool.and_false, Bool.and_true, Bool.or_self]
    have hband : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
        (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
    rcases hband with h | h | h | h | h | h | h | h <;> simp [h, show 0 ≤ i by omega]
  · have hlt : v.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega))
    have hge : 64 ≤ i := by omega
    have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
    have hlhs : ((0 : UInt64) |||
        v.toUInt8.toUInt64 <<< (8 * 0 : Nat).toUInt64 |||
        (v >>> 8).toUInt8.toUInt64 <<< (8 * 1 : Nat).toUInt64 |||
        (v >>> 16).toUInt8.toUInt64 <<< (8 * 2 : Nat).toUInt64 |||
        (v >>> 24).toUInt8.toUInt64 <<< (8 * 3 : Nat).toUInt64 |||
        (v >>> 32).toUInt8.toUInt64 <<< (8 * 4 : Nat).toUInt64 |||
        (v >>> 40).toUInt8.toUInt64 <<< (8 * 5 : Nat).toUInt64 |||
        (v >>> 48).toUInt8.toUInt64 <<< (8 * 6 : Nat).toUInt64 |||
        (v >>> 56).toUInt8.toUInt64 <<< (8 * 7 : Nat).toUInt64).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt64.toBitVec _).isLt hpow
    rw [Nat.testBit_lt_two_pow hlt, Nat.testBit_lt_two_pow hlhs]

private theorem fast_le64_congr (a b : ByteArray) (off : Nat)
    (h : ∀ k < 8, Fast.byte a (off + k) = Fast.byte b (off + k)) :
    Fast.le64 a off = Fast.le64 b off := by
  unfold Fast.le64
  dsimp only [Id.run, bind, pure]
  have hrange : List.range' 0 ([0:8] : Std.Legacy.Range).size 1 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', hrange, List.forIn_cons, List.forIn_nil, bind, pure]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem fast_le64_push64_prefix (b : ByteArray) (v w : UInt64) :
    Fast.le64 (Fast.push64 (Fast.push64 b v) w) b.size = v := by
  rw [fast_le64_congr (Fast.push64 (Fast.push64 b v) w) (Fast.push64 b v) b.size]
  · exact fast_le64_push64 b v
  · intro k hk
    have hsz1 : (Fast.push64 b v).size = b.size + 8 := push64_size b v
    have hsz2 : (Fast.push64 (Fast.push64 b v) w).size = b.size + 16 := by
      rw [push64_size, hsz1]
    have hget : (Fast.push64 (Fast.push64 b v) w)[b.size + k]! = (Fast.push64 b v)[b.size + k]! :=
      push64_get_lt (Fast.push64 b v) w (b.size + k) (by omega)
    simp only [Fast.byte, hsz1, hsz2, show b.size + k < b.size + 16 by omega,
      show b.size + k < b.size + 8 by omega, ↓reduceIte, hget]

-- ============================================================================
-- Section 1: `Tiles` — IPC Address/Tag Bijections, Metrics Map & Sources
-- ============================================================================

section TilesProofs

theorem tiles_addrIp_packAddr (ip : UInt32) (port : UInt16) :
    addrIp (packAddr ip port) = ip := by
  unfold addrIp packAddr
  have hip : ip.toNat < 2 ^ 32 := ip.toBitVec.isLt
  have hpo : port.toNat < 2 ^ 16 := port.toBitVec.isLt
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt16.toNat_toUInt64,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
  rw [h16]
  by_cases hi : i < 32
  · have hlt : port.toNat < 2 ^ (16 + i) :=
      Nat.lt_of_lt_of_le hpo (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hlt, show 16 + i < 64 by omega]
  · have hlt : ip.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hip (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hlt]

theorem tiles_addrPort_packAddr (ip : UInt32) (port : UInt16) :
    addrPort (packAddr ip port) = port := by
  unfold addrPort packAddr
  have hpo : port.toNat < 2 ^ 16 := port.toBitVec.isLt
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_toUInt16, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt32.toNat_toUInt64, UInt16.toNat_toUInt64,
    Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
  rw [h16]
  by_cases hi : i < 16
  · simp [hi, show ¬(16 ≤ i) by omega]
  · have hlt : port.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hpo (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hi, Nat.testBit_lt_two_pow hlt]

theorem tiles_packAddr_inj {ip₁ ip₂ : UInt32} {p₁ p₂ : UInt16}
    (h : packAddr ip₁ p₁ = packAddr ip₂ p₂) :
    ip₁ = ip₂ ∧ p₁ = p₂ := by
  constructor
  · have := congrArg addrIp h
    simpa [tiles_addrIp_packAddr] using this
  · have := congrArg addrPort h
    simpa [tiles_addrPort_packAddr] using this

theorem tiles_packAddr_zero_iff (ip : UInt32) (port : UInt16) :
    packAddr ip port = 0 ↔ ip = 0 ∧ port = 0 := by
  constructor
  · intro h
    have hz : packAddr 0 0 = 0 := by decide
    exact tiles_packAddr_inj (h.trans hz.symm)
  · rintro ⟨rfl, rfl⟩
    decide

theorem tiles_packAddr_roundtrip (addr : UInt64) (h : addr.toNat < 2 ^ 48) :
    packAddr (addrIp addr) (addrPort addr) = addr := by
  unfold packAddr addrIp addrPort
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt16.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_toUInt16,
    UInt64.toNat_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
  rw [h16]
  by_cases hi16 : i < 16
  · simp [hi16, show ¬(16 ≤ i) by omega]
  · by_cases hi48 : i < 48
    · simp [hi16, show 16 ≤ i by omega, show i - 16 < 32 by omega, show i < 64 by omega,
        Nat.add_sub_cancel' (by omega : 16 ≤ i)]
    · have hlt : addr.toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
      simp [hi16, Nat.testBit_lt_two_pow hlt, show ¬(i - 16 < 32) by omega]

/-- `Follow.dataTag` round-trip for the 56-bit checkpoint sequence number. -/
theorem tiles_tagSeq_dataTag (seq flags : UInt64) (hseq : seq.toNat < 2 ^ 56) :
    Follow.tagSeq (Follow.dataTag seq flags) = seq := by
  unfold Follow.tagSeq Follow.dataTag
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  have h56 : (56 : UInt64).toNat % 64 = 56 := rfl
  have hmask : (0xFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 56 - 1 := by decide
  rw [h56, hmask]
  by_cases hi : i < 56
  · have hmt : (2 ^ 56 - 1).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
    simp [hmt, show ¬(56 ≤ i) by omega]
  · have hmf : (2 ^ 56 - 1).testBit i = false := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hi
    have hlt : seq.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hseq (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hmf, Nat.testBit_lt_two_pow hlt]

/-- `Follow.dataTag` round-trip for the 8-bit flags byte. -/
theorem tiles_tagFlags_dataTag (seq flags : UInt64) (hf : flags.toNat < 2 ^ 8) :
    Follow.tagFlags (Follow.dataTag seq flags) = flags := by
  unfold Follow.tagFlags Follow.dataTag
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and,
    Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_and]
  have h56 : (56 : UInt64).toNat % 64 = 56 := rfl
  have hmask : (0xFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 56 - 1 := by decide
  rw [h56, hmask]
  by_cases hi : i < 8
  · have hmf : (2 ^ 56 - 1).testBit (56 + i) = false := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
    simp [hmf, show 56 + i < 64 by omega]
  · have hmf : (2 ^ 56 - 1).testBit (56 + i) = false := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
    have hlt : flags.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hmf, Nat.testBit_lt_two_pow hlt]

/-- Injectivity of IPC `dataTag` on valid 56-bit sequence numbers and 8-bit flag masks. -/
theorem tiles_dataTag_inj {s₁ s₂ f₁ f₂ : UInt64}
    (hs₁ : s₁.toNat < 2 ^ 56) (hs₂ : s₂.toNat < 2 ^ 56)
    (hf₁ : f₁.toNat < 2 ^ 8) (hf₂ : f₂.toNat < 2 ^ 8)
    (h : Follow.dataTag s₁ f₁ = Follow.dataTag s₂ f₂) :
    s₁ = s₂ ∧ f₁ = f₂ := by
  constructor
  · have := congrArg Follow.tagSeq h
    simpa [tiles_tagSeq_dataTag _ _ hs₁, tiles_tagSeq_dataTag _ _ hs₂] using this
  · have := congrArg Follow.tagFlags h
    simpa [tiles_tagFlags_dataTag _ _ hf₁, tiles_tagFlags_dataTag _ _ hf₂] using this

theorem tiles_ipc_tags_disjoint :
    (Follow.tagProto &&& Follow.tagInFile) = 0 ∧
    Follow.tagProto.toNat < 256 ∧
    Follow.tagInFile.toNat < 256 ∧
    (Follow.tagProto ||| Follow.tagInFile).toNat < 256 ∧
    ([Follow.tagCommittee, Follow.tagWalkJob, Follow.tagJwks, Follow.tagAliases] : List UInt64).Nodup ∧
    Follow.tagChecked ≠ Follow.tagWalk := by
  decide

/-- Non-overlapping memory map of the shared `FM.*` metrics page: all scalar counters, the 4-word
digest, per-tile 64-word arrays, 8-word scheme histogram, P2P/blob counters, and 4096-bucket lag
histogram occupy pairwise disjoint word ranges. -/
theorem tiles_fm_metrics_layout_disjoint :
    FM.digest + 4 ≤ FM.inFlight ∧
    FM.atTip < FM.verified ∧
    FM.committees < FM.fetchReq ∧
    FM.hedged < FM.verifyBusy ∧
    FM.verifyBusy + 64 ≤ FM.verifyCount ∧
    FM.verifyCount + 64 ≤ FM.fetchBusy ∧
    FM.fetchBusy + 64 ≤ FM.fetchCount ∧
    FM.fetchCount + 64 ≤ FM.sigFlags ∧
    FM.sigFlags + 8 ≤ FM.aliasUnverified ∧
    FM.blobFileFallbacks < FM.lagHist ∧
    ([FM.startMs, FM.heartbeat, FM.committedSeq, FM.committedEpoch, FM.committedTs, FM.committed,
      FM.txs, FM.refused, FM.tipSeq, FM.hasTip, FM.walkState, FM.walkChecked, FM.walkMs,
      FM.startSeq, FM.epochChanges, FM.hasCommitted, FM.digest, FM.inFlight, FM.waiting,
      FM.baseSeq, FM.networkTxs, FM.walkParts, FM.walkPairings, FM.startEpoch, FM.wallStartMs,
      FM.lastCommitMs, FM.lagCount, FM.lagMax, FM.atTip, FM.verified, FM.verifyFailed, FM.zstdUs,
      FM.convertUs, FM.indexUs, FM.blsUs, FM.digestsUs, FM.userSigUs, FM.rawBytes, FM.blobBytes,
      FM.parked, FM.userSigs, FM.userSigsBad, FM.committees, FM.fetchReq, FM.fetchHit, FM.fetchMiss,
      FM.fetchErr, FM.fetchBytes, FM.fetchHitUs, FM.inFile, FM.fetchMissUs, FM.connects,
      FM.connRetries, FM.reverified, FM.userSigFail, FM.jwkGen, FM.jwkKeys, FM.jwkUpdates,
      FM.hedged, FM.aliasUnverified, FM.aliasKnown, FM.ringWaits, FM.p2pPeers, FM.p2pTipSeq,
      FM.p2pSummaries, FM.blobRingHits, FM.blobFileFallbacks] : List Nat).Nodup := by
  decide

theorem tiles_ring_slot_bounds :
    dataSlot = 0x400000 ∧ ctlSlot = 0x100000 ∧
    (16 : UInt64) < ctlSlot ∧ ctlSlot < dataSlot ∧ Sys.isErr noFd = true := by
  decide

theorem tiles_joinSources_size (a b : Array Src.Source) :
    (joinSources a b).size = a.size + b.size := by
  unfold joinSources
  dsimp only [Id.run, bind, pure]
  have hsz : ∀ (l : List Src.Source) (init : Array Src.Source),
      (forIn (m := Id) l init (fun x out => pure (ForInStep.yield (out.push x)))).run.size =
      init.size + l.length := by
    intro l
    induction l with
    | nil => intro init; rw [List.forIn_nil]; simp [Id.run, pure]
    | cons x xs ih =>
      intro init
      rw [List.forIn_cons]
      dsimp only [Id.run, bind, pure] at ih ⊢
      rw [ih (init.push x), Array.size_push]
      simp
      omega
  have h1 := hsz b.toList a
  dsimp only [Id.run, pure] at h1
  rw [← Array.forIn_toList, h1]
  simp

theorem tiles_joinSources_empty_right (a : Array Src.Source) :
    joinSources a #[] = a := by
  unfold joinSources
  dsimp only [Id.run, bind, pure]
  rw [← Array.forIn_toList]
  rfl

end TilesProofs

-- ============================================================================
-- Section 2: `FetchTile` — Queue Load-Balancing, Ring Matrix & Wire Framing
-- ============================================================================

section FetchTileProofs

/-- Round-robin verify-tile inspection in `FetchTile.deliver` stays strictly within `[0, nv)` and
visits every verify tile without duplicates. -/
theorem fetchTile_rr_bijective (seq : UInt64) (nv : Nat) (hnv : 0 < nv)
    (k₁ k₂ : Nat) (hk₁ : k₁ < nv) (hk₂ : k₂ < nv) :
    (seq.toNat + k₁) % nv < nv ∧
    ((seq.toNat + k₁) % nv = (seq.toNat + k₂) % nv → k₁ = k₂) := by
  refine ⟨Nat.mod_lt _ hnv, ?_⟩
  intro hmod
  have hdiv : nv * (seq.toNat / nv) + seq.toNat % nv = seq.toNat := Nat.div_add_mod seq.toNat nv
  have h1 : (seq.toNat % nv + k₁) % nv = (seq.toNat % nv + k₂) % nv := by
    have he1 : seq.toNat + k₁ = nv * (seq.toNat / nv) + (seq.toNat % nv + k₁) := by omega
    have he2 : seq.toNat + k₂ = nv * (seq.toNat / nv) + (seq.toNat % nv + k₂) := by omega
    rw [he1, Nat.mul_add_mod] at hmod
    rw [he2, Nat.mul_add_mod] at hmod
    exact hmod
  have hs : seq.toNat % nv < nv := Nat.mod_lt _ hnv
  by_cases hc1 : seq.toNat % nv + k₁ < nv <;> by_cases hc2 : seq.toNat % nv + k₂ < nv
  · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h1; omega
  · rw [Nat.mod_eq_of_lt hc1] at h1
    have hsub : (seq.toNat % nv + k₂) % nv = seq.toNat % nv + k₂ - nv := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h1; omega
  · rw [Nat.mod_eq_of_lt hc2] at h1
    have hsub : (seq.toNat % nv + k₁) % nv = seq.toNat % nv + k₁ - nv := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h1; omega
  · have hsub1 : (seq.toNat % nv + k₁) % nv = seq.toNat % nv + k₁ - nv := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsub2 : (seq.toNat % nv + k₂) % nv = seq.toNat % nv + k₂ - nv := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub1, hsub2] at h1; omega

/-- The fetch-to-verify SPSC ring matrix index `t * nv + v` is strictly in bounds and injective. -/
theorem fetchTile_ring_matrix_inj {nf nv t₁ t₂ v₁ v₂ : Nat}
    (ht₁ : t₁ < nf) (hv₁ : v₁ < nv) (hv₂ : v₂ < nv) :
    t₁ * nv + v₁ < nf * nv ∧
    (t₁ * nv + v₁ = t₂ * nv + v₂ → t₁ = t₂ ∧ v₁ = v₂) := by
  constructor
  · have hle : (t₁ + 1) * nv ≤ nf * nv := Nat.mul_le_mul_right nv (Nat.succ_le_of_lt ht₁)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  · intro heq
    have hnv : 0 < nv := Nat.lt_of_le_of_lt (Nat.zero_le v₁) hv₁
    have hd1 : (t₁ * nv + v₁) / nv = t₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div hnv, Nat.div_eq_of_lt hv₁, Nat.add_zero]
    have hd2 : (t₂ * nv + v₂) / nv = t₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div hnv, Nat.div_eq_of_lt hv₂, Nat.add_zero]
    have ht : t₁ = t₂ := by rw [← hd1, heq, hd2]
    subst ht
    exact ⟨rfl, by omega⟩

/-- Inline delivery path tag invariant in `FetchTile.deliver`: sequence preserved, `tagInFile` clear,
and `tagProto` bit equals `g.proto`. -/
theorem fetchTile_deliver_inline_tag (seq : UInt64) (g : Src.Got) (hseq : seq.toNat < 2 ^ 56) :
    let proto := if g.proto then Follow.tagProto else 0
    let tag := Follow.dataTag seq proto
    Follow.tagSeq tag = seq ∧
    (Follow.tagFlags tag &&& Follow.tagInFile) = 0 ∧
    ((Follow.tagFlags tag &&& Follow.tagProto) != 0) = g.proto := by
  cases hp : g.proto
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hfl : Follow.tagFlags (Follow.dataTag seq 0) = 0 := tiles_tagFlags_dataTag seq 0 (by decide)
    refine ⟨tiles_tagSeq_dataTag seq 0 hseq, ?_, ?_⟩ <;> rw [hfl] <;> decide
  · simp only [↓reduceIte]
    have hfl : Follow.tagFlags (Follow.dataTag seq Follow.tagProto) = Follow.tagProto :=
      tiles_tagFlags_dataTag seq Follow.tagProto (by decide)
    refine ⟨tiles_tagSeq_dataTag seq Follow.tagProto hseq, ?_, ?_⟩ <;> rw [hfl] <;> decide

/-- File-fallback delivery path tag invariant in `FetchTile.deliver`: sequence preserved,
`tagInFile` set, and `tagProto` bit equals `g.proto`. -/
theorem fetchTile_deliver_file_tag (seq : UInt64) (g : Src.Got) (hseq : seq.toNat < 2 ^ 56) :
    let proto := if g.proto then Follow.tagProto else 0
    let tag := Follow.dataTag seq (proto ||| Follow.tagInFile)
    Follow.tagSeq tag = seq ∧
    (Follow.tagFlags tag &&& Follow.tagInFile) ≠ 0 ∧
    ((Follow.tagFlags tag &&& Follow.tagProto) != 0) = g.proto := by
  cases hp : g.proto
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hfl : Follow.tagFlags (Follow.dataTag seq (0 ||| Follow.tagInFile)) = (0 ||| Follow.tagInFile) :=
      tiles_tagFlags_dataTag seq _ (by decide)
    refine ⟨tiles_tagSeq_dataTag seq _ hseq, ?_, ?_⟩ <;> rw [hfl] <;> decide
  · simp only [↓reduceIte]
    have hfl : Follow.tagFlags (Follow.dataTag seq (Follow.tagProto ||| Follow.tagInFile)) =
        (Follow.tagProto ||| Follow.tagInFile) :=
      tiles_tagFlags_dataTag seq _ (by decide)
    refine ⟨tiles_tagSeq_dataTag seq _ hseq, ?_, ?_⟩ <;> rw [hfl] <;> decide

/-- Exact wire round-trip for supervisor-to-fetch-tile `requestBytes` messages read in
`FetchTile.fetchTile`. -/
theorem fetchTile_requestBytes_roundtrip (seq : UInt64) (attempt : Nat) :
    (Follow.requestBytes seq attempt).size = 16 ∧
    Fast.le64 (Follow.requestBytes seq attempt) 0 = seq ∧
    Fast.le64 (Follow.requestBytes seq attempt) 8 = attempt.toUInt64 := by
  unfold Follow.requestBytes
  have h0 : (ByteArray.emptyWithCapacity 16).size = 0 := rfl
  have h1 : (Fast.push64 (ByteArray.emptyWithCapacity 16) seq).size = 8 := by
    rw [push64_size, h0]
  refine ⟨by rw [push64_size, h1], ?_, ?_⟩
  · simpa [h0] using fast_le64_push64_prefix (ByteArray.emptyWithCapacity 16) seq attempt.toUInt64
  · simpa [h1] using fast_le64_push64 (Fast.push64 (ByteArray.emptyWithCapacity 16) seq) attempt.toUInt64

theorem fetchTile_notice_kinds_distinct :
    ([Follow.noticeHit, Follow.noticeMiss, Follow.noticeError] : List Nat).Nodup := by
  decide

/-- When a checkpoint fits inline in the selected ring slot (`g.data.size + 16 ≤ slotSize`),
`deliver` pushes `g.data` directly with the inline `dataTag` (no temp file created). -/
theorem fetchTile_deliver_zero_ctl_inline (sh : FShared) (t : Nat) (seq : UInt64) (g : Src.Got)
    (hctl : sh.ctl.size = 0)
    (hfit : g.data.size.toUInt64 + (16 : UInt64) ≤ (sh.data[0]!).slotSize) :
    deliver sh t seq g =
      pushWait sh.metrics sh.data[0]! (Follow.dataTag seq (if g.proto then Follow.tagProto else 0)) g.data := by
  unfold deliver
  simp only [hctl]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' 0 ([0:0] : Std.Legacy.Range).size 1 = [] := rfl
  rw [hr, List.forIn_nil]
  have hpb : ∀ {α β : Type} (x : α) (f : α → IO β), (pure x >>= f) = f x := fun _ _ => rfl
  have hstep :
      (pure (0, (18446744073709551615 : UInt64)) >>= fun __s : Nat × UInt64 =>
        if g.data.size.toUInt64 + (16 : UInt64) ≤ sh.data[t * 0 + __s.fst]!.slotSize then
          pushWait sh.metrics sh.data[t * 0 + __s.fst]!
            (Follow.dataTag seq (if g.proto = true then Follow.tagProto else 0)) g.data
        else
          Sys.getpid >>= fun pid =>
            Sys.writeFileAtomic s!"/tmp/leansui-{pid}-{seq}" g.data >>= fun ok =>
              if !ok then pure false
              else
                sh.metrics.add FM.inFile 1 >>= fun _ =>
                  pushWait sh.metrics sh.data[t * 0 + __s.fst]!
                    (Follow.dataTag seq ((if g.proto = true then Follow.tagProto else 0) ||| Follow.tagInFile))
                    (s!"/tmp/leansui-{pid}-{seq}").toUTF8) =
      (if g.data.size.toUInt64 + (16 : UInt64) ≤ sh.data[0]!.slotSize then
        pushWait sh.metrics sh.data[0]!
          (Follow.dataTag seq (if g.proto = true then Follow.tagProto else 0)) g.data
      else
        Sys.getpid >>= fun pid =>
          Sys.writeFileAtomic s!"/tmp/leansui-{pid}-{seq}" g.data >>= fun ok =>
            if !ok then pure false
            else
              sh.metrics.add FM.inFile 1 >>= fun _ =>
                pushWait sh.metrics sh.data[0]!
                  (Follow.dataTag seq ((if g.proto = true then Follow.tagProto else 0) ||| Follow.tagInFile))
                  (s!"/tmp/leansui-{pid}-{seq}").toUTF8) := by
    rw [hpb]
    simp only [Nat.mul_zero, Nat.add_zero]
  change (pure (0, (18446744073709551615 : UInt64)) >>= _) = _
  rw [hstep]
  simp only [hfit, ↓reduceIte]

end FetchTileProofs

-- ============================================================================
-- Section 3: `VerifyTile` — Staging Paths, Verifier Soundness & Committee Cap
-- ============================================================================

section VerifyTileProofs

/-- All 4 checkpoint file paths in a directory (`saveName`, `partName`, `pendingName`,
`storePartName`) are pairwise distinct for every `dir`, `seq`, and `proto` — staged/quarantined
files can never overwrite or collide with committed checkpoint files. -/
theorem verifyTile_staging_names_disjoint (dir : String) (seq : UInt64) (proto : Bool) :
    saveName dir seq proto ≠ partName dir seq proto ∧
    saveName dir seq proto ≠ pendingName dir seq proto ∧
    saveName dir seq proto ≠ storePartName dir seq proto ∧
    partName dir seq proto ≠ pendingName dir seq proto ∧
    partName dir seq proto ≠ storePartName dir seq proto ∧
    pendingName dir seq proto ≠ storePartName dir seq proto := by
  unfold saveName partName pendingName storePartName
  have hs : ∀ (ext : String),
      (s!"{dir}/{seq}.{ext}" : String).utf8ByteSize = dir.utf8ByteSize + (toString seq).utf8ByteSize + ext.utf8ByteSize + 2 ∧
      (s!"{dir}/.{seq}.{ext}.part" : String).utf8ByteSize = dir.utf8ByteSize + (toString seq).utf8ByteSize + ext.utf8ByteSize + 8 ∧
      (s!"{dir}/.{seq}.{ext}.pending" : String).utf8ByteSize = dir.utf8ByteSize + (toString seq).utf8ByteSize + ext.utf8ByteSize + 11 ∧
      (s!"{dir}/.{seq}.{ext}.storepart" : String).utf8ByteSize = dir.utf8ByteSize + (toString seq).utf8ByteSize + ext.utf8ByteSize + 13 := by
    intro ext
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [String.utf8ByteSize_append, toString]
      have : ("/" : String).utf8ByteSize = 1 := rfl
      have : ("/." : String).utf8ByteSize = 2 := rfl
      have : ("." : String).utf8ByteSize = 1 := rfl
      have : (".part" : String).utf8ByteSize = 5 := rfl
      have : (".pending" : String).utf8ByteSize = 8 := rfl
      have : (".storepart" : String).utf8ByteSize = 10 := rfl
      have : ("" : String).utf8ByteSize = 0 := rfl
      omega
  have ⟨h1, h2, h3, h4⟩ := hs (if proto then "binpb.zst" else "chk")
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h; have := congrArg String.utf8ByteSize h; omega

theorem verifyTile_proto_names_distinct (dir : String) (seq : UInt64) :
    saveName dir seq true ≠ saveName dir seq false ∧
    partName dir seq true ≠ partName dir seq false ∧
    pendingName dir seq true ≠ pendingName dir seq false ∧
    storePartName dir seq true ≠ storePartName dir seq false := by
  unfold saveName partName pendingName storePartName
  simp only [↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro h
    have hs := congrArg String.utf8ByteSize h
    simp only [String.utf8ByteSize_append, toString] at hs
    have : ("binpb.zst" : String).utf8ByteSize = 9 := rfl
    have : ("chk" : String).utf8ByteSize = 3 := rfl
    omega

/-- Verifier-tile parking soundness: a checkpoint parked for a future committee (`vNoCommittee`)
NEVER has `c.ok = true`, so parked checkpoints can never be mistaken for verified checkpoints. -/
theorem verifyTile_parked_never_ok (c : Follow.Checked) (h : c.verdict = Follow.vNoCommittee) :
    c.ok = false := by
  unfold Follow.Checked.ok
  rw [h]
  decide

/-- Verifier-tile gating soundness in `VerifyTile.report`: a failed checkpoint (`c.ok = false`)
NEVER writes to `--save`, NEVER forwards to the zero-copy blob ring, and ALWAYS increments
`FM.verifyFailed` rather than `FM.verified`. -/
theorem verifyTile_report_soundness_guards (cfg : FConfig) (sh : FShared) (v : Nat)
    (c : Follow.Checked) (hfail : c.ok = false) :
    (cfg.save != "" && c.ok) = false ∧
    (cfg.needBlobs && c.ok && decide (v < sh.blobs.size)) = false ∧
    (if c.ok then FM.verified else FM.verifyFailed) = FM.verifyFailed := by
  simp [hfail]

/-- `Committees.add` (used by `verifyTile` on `tagCommittee`) strictly bounds the verify tile's
in-memory committee cache to at most 2 committees (current and next epoch). -/
theorem verifyTile_committees_add_size_le_two (cs : Follow.Committees) (p : Sui.PreparedCommittee)
    (hcs : cs.list.size ≤ 2) :
    (cs.add p).list.size ≤ 2 := by
  unfold Follow.Committees.add
  dsimp only [Id.run, bind, pure]
  by_cases hfound : (cs.find p.committee.epoch).isSome = true
  · simp only [hfound, ↓reduceIte]
    exact hcs
  · simp only [hfound, Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : 0 < cs.list.size
    · simp only [hpos, ↓reduceIte, Array.size_push]
      change 1 + 1 ≤ 2
      omega
    · simp only [hpos, ↓reduceIte]
      change 1 ≤ 2
      omega

theorem verifyTile_committees_single_finds (p : Sui.PreparedCommittee) :
    (Follow.Committees.single p).find p.committee.epoch = some p := by
  unfold Follow.Committees.single Follow.Committees.find
  rw [← Array.forIn_toList]
  simp [List.forIn_cons, Id.run, bind, pure]

/-- `keepParked` filter predicate soundness: every retained parked checkpoint is neither the
replaced sequence number `seq` nor already committed (`≤ committed`). -/
theorem verifyTile_keepParked_predicate_sound (p : Parked) (has : Bool) (committed seq : UInt64)
    (hkeep : (p.seq != seq && !(has && decide (p.seq ≤ committed))) = true) :
    p.seq ≠ seq ∧ (has = true → committed < p.seq) := by
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at hkeep
  refine ⟨hkeep.1, ?_⟩
  intro hhas
  rcases hkeep.2 with hf | hnotle
  · rw [hhas] at hf; cases hf
  · exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le (fun hle => hnotle (UInt64.le_iff_toNat_le.mpr hle)))

/-- With zero fetch tiles (`sh.req.size = 0`), `VerifyTile.nextData` immediately returns `(none, rr)`
without touching any data rings. -/
theorem verifyTile_nextData_empty_fetchers (sh : FShared) (v rr : Nat) (h : sh.req.size = 0) :
    nextData sh v rr = pure (none, rr) := by
  unfold nextData
  simp only [h]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' 0 ([0:0] : Std.Legacy.Range).size 1 = [] := rfl
  rw [hr, List.forIn_nil]
  rfl

end VerifyTileProofs

-- ============================================================================
-- Section 4: `P2pTile` — Multi-Peer QUIC/Anemo Target Parsing & Tip Framing
-- ============================================================================

section P2pTileProofs

theorem p2pTile_tagTip_nonzero : P2pTile.tagTip = 1 ∧ P2pTile.tagTip ≠ 0 := by
  decide

theorem p2pTile_emptyPeer_spec :
    P2pTile.emptyPeer.alive = false ∧ P2pTile.emptyPeer.lastTip = 0 ∧ P2pTile.emptyPeer.label = "" :=
  ⟨rfl, rfl, rfl⟩

theorem p2pTile_parsePeerTarget_empty : (P2pTile.parsePeerTarget "").isNone = true := by
  decide +kernel

theorem p2pTile_parsePeerTarget_valid :
    (P2pTile.parsePeerTarget "1.2.3.4:8084").map (fun pt => (pt.host, pt.port, pt.peerIdHex)) =
      some ("1.2.3.4", 8084, "") := by
  decide +kernel

theorem p2pTile_parsePeerTarget_port_zero :
    (P2pTile.parsePeerTarget "peer.sui.io:0").isNone = true := by
  decide +kernel

theorem p2pTile_parsePeerTarget_port_overflow :
    (P2pTile.parsePeerTarget "peer.sui.io:65536").isNone = true := by
  decide +kernel

theorem p2pTile_parsePeerTarget_leading_colon :
    (P2pTile.parsePeerTarget ":8084").isNone = true := by
  decide +kernel

theorem p2pTile_parsePeerTarget_no_colon :
    (P2pTile.parsePeerTarget "peer.sui.io").isNone = true := by
  decide +kernel

private theorem p2p_range_early_none {α β : Type} (r : Std.Legacy.Range) (init : β)
    (cond : Nat → Bool) (step : Nat → β → β) :
    let res : Option (Option α) × β :=
      (forIn (m := Id) r (none, init) (fun i s =>
        if cond i = true then pure (ForInStep.done (some none, s.2))
        else pure (ForInStep.yield (none, step i s.2)))).run
    res.1 = none ∨ res.1 = some none := by
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_forIn_invariant
    (I := fun s : Option (Option α) × β => s.1 = none ∨ s.1 = some none)
    (List.range' r.start r.size r.step) (none, init) _ (Or.inl rfl)
    (fun i _ s _ => by
      by_cases hc : cond i = true
      · simp [hc, pure, Id.run]
      · simp [hc, pure, Id.run])

/-- Universal soundness of `P2pTile.parsePeerTarget`: every accepted peer endpoint has a valid
non-zero UDP port in `[1, 65535]` and empty `peerIdHex`. -/
theorem p2pTile_parsePeerTarget_sound (s : String) (pt : P2pTile.PeerTarget)
    (h : P2pTile.parsePeerTarget s = some pt) :
    1 ≤ pt.port.toNat ∧ pt.port.toNat ≤ 65535 ∧ pt.peerIdHex = "" := by
  unfold P2pTile.parsePeerTarget at h
  dsimp only [Id.run, bind, pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hcolon_ok hport_ok
      let colon : Nat := (forIn (m := Id) [0:s.toUTF8.size] s.toUTF8.size fun i r =>
        if (s.toUTF8[i]! == 58) = true then ForInStep.yield i else ForInStep.yield r).run
      let portStr := String.fromUTF8! (s.toUTF8.extract (colon + 1) s.toUTF8.size)
      have hr := p2p_range_early_none (α := P2pTile.PeerTarget) [0:portStr.toUTF8.size] 0
        (fun i => decide (portStr.toUTF8[i]! < 48) || decide (portStr.toUTF8[i]! > 57))
        (fun i p => p * 10 + (portStr.toUTF8[i]! - 48).toNat)
      dsimp only [portStr, colon, Id.run, pure] at hr
      rcases hr with h1 | h1
      · rw [h1] at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hbad2
          have hport_bounds : ∀ (n : Nat), ¬((n == 0 || decide (n > 65535)) = true) →
              1 ≤ n.toUInt16.toNat ∧ n.toUInt16.toNat ≤ 65535 := by
            intro n hn
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt, not_or] at hn
            change 1 ≤ n % 2 ^ 16 ∧ n % 2 ^ 16 ≤ 65535
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have ⟨hpos, hle⟩ := hport_bounds _ hbad2
          injection h with hpt
          rw [← hpt]
          exact ⟨hpos, hle, rfl⟩
      · rw [h1] at h; cases h

theorem p2pTile_defaultTargets_nonempty :
    P2pTile.defaultTargets.size = Anemo.mainnetSeeds.size ∧ P2pTile.defaultTargets.size > 0 := by
  have hsz : P2pTile.defaultTargets.size = Anemo.mainnetSeeds.size := by
    unfold P2pTile.defaultTargets
    dsimp only [Id.run, bind, pure]
    have hloop : ∀ (l : List Anemo.SeedPeer) (init : Array P2pTile.PeerTarget),
        (forIn (m := Id) l init (fun s out => pure (ForInStep.yield (out.push ⟨s.host, s.port, s.peerIdHex⟩)))).run.size =
        init.size + l.length := by
      intro l
      induction l with
      | nil => intro init; rw [List.forIn_nil]; simp [Id.run, pure]
      | cons s ss ih =>
        intro init
        rw [List.forIn_cons]
        dsimp only [Id.run, bind, pure] at ih ⊢
        rw [ih (init.push _), Array.size_push]
        simp
        omega
    have h1 := hloop Anemo.mainnetSeeds.toList #[]
    dsimp only [Id.run, pure] at h1
    rw [← Array.forIn_toList, h1]
    simp
  have hpos : Anemo.mainnetSeeds.size > 0 := by
    unfold Anemo.mainnetSeeds
    simp
  exact ⟨hsz, by omega⟩

/-- 8-byte tip notice wire round-trip between `P2pTile.pollOnePeer` and `Follower.followMain`. -/
theorem p2pTile_tip_payload_roundtrip (tip : UInt64) :
    (Fast.push64 (ByteArray.emptyWithCapacity 8) tip).size = 8 ∧
    Fast.le64 (Fast.push64 (ByteArray.emptyWithCapacity 8) tip) 0 = tip := by
  have h0 : (ByteArray.emptyWithCapacity 8).size = 0 := rfl
  exact ⟨by rw [push64_size, h0], by simpa [h0] using fast_le64_push64 (ByteArray.emptyWithCapacity 8) tip⟩

end P2pTileProofs

-- ============================================================================
-- Section 5: `HttpTile` — Bounded Request Framing & Route Dispatch
-- ============================================================================

section HttpTileProofs

theorem httpTile_limits_valid :
    maxConns = 32 ∧ maxRequest = 4096 ∧ requestMs = 2000 ∧ responseMs = 5000 ∧
    0 < maxConns ∧ 0 < maxRequest ∧ requestMs < responseMs := by
  decide

theorem httpTile_requestIn_empty : requestIn ByteArray.empty = false := by
  decide +kernel

/-- Bounded memory protection: once a request buffer reaches `maxRequest` (4096 bytes),
`requestIn` unconditionally returns `true` so slowloris peers cannot grow the buffer further. -/
theorem httpTile_requestIn_full (req : ByteArray) (h : req.size ≥ maxRequest) :
    requestIn req = true := by
  unfold requestIn
  simp [h]

private theorem list_forIn_any_true (l : List Nat) (P : Nat → Bool) :
    let res : Option Bool × Unit :=
      (forIn (m := Id) l (none, ()) fun i _ =>
        if P i = true then pure (ForInStep.done (some true, ()))
        else pure (ForInStep.yield (none, ()))).run
    (res.1 = none ∨ res.1 = some true) ∧
    (res.1 = some true ↔ ∃ i ∈ l, P i = true) := by
  induction l with
  | nil =>
    dsimp only
    rw [List.forIn_nil]
    refine ⟨Or.inl rfl, ⟨fun h => (by cases h), fun ⟨_, hi, _⟩ => (by cases hi)⟩⟩
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [List.forIn_cons]
    dsimp only [Id.run, bind, pure] at ih ⊢
    cases hpx : P x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      constructor
      · rintro ⟨i, hi, hpi⟩
        exact ⟨i, List.mem_cons_of_mem x hi, hpi⟩
      · rintro ⟨i, hi, hpi⟩
        rcases List.mem_cons.mp hi with rfl | hxs
        · rw [hpx] at hpi; cases hpi
        · exact ⟨i, hxs, hpi⟩
    · simp only [↓reduceIte]
      exact ⟨Or.inr trivial, ⟨fun _ => ⟨x, List.mem_cons_self, hpx⟩, fun _ => trivial⟩⟩

private theorem requestIn_iff (req : ByteArray) :
    requestIn req = true ↔
      req.size ≥ maxRequest ∨
      ∃ i, i < req.size ∧
        ((i + 3 < req.size ∧ req[i]! = 13 ∧ req[i + 1]! = 10 ∧ req[i + 2]! = 13 ∧ req[i + 3]! = 10) ∨
         (i + 1 < req.size ∧ req[i]! = 10 ∧ req[i + 1]! = 10)) := by
  unfold requestIn
  dsimp only [Id.run, bind, pure]
  by_cases hfull : req.size ≥ maxRequest
  · simp only [hfull, ↓reduceIte, true_or]
  · simp only [hfull, ↓reduceIte, false_or]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    let P1 : Nat → Bool := fun i =>
      decide (i + 3 < req.size) && req[i]! == 13 && req[i + 1]! == 10 && req[i + 2]! == 13 && req[i + 3]! == 10
    let P2 : Nat → Bool := fun i =>
      decide (i + 1 < req.size) && req[i]! == 10 && req[i + 1]! == 10
    have hstep_eq :
        (fun (i : Nat) (_ : Option Bool × Unit) =>
          if P1 i = true then (ForInStep.done (some true, ()) : Id (ForInStep (Option Bool × Unit)))
          else if P2 i = true then ForInStep.done (some true, ())
          else ForInStep.yield (none, ())) =
        (fun (i : Nat) (_ : Option Bool × Unit) =>
          if (P1 i || P2 i) = true then (ForInStep.done (some true, ()) : Id (ForInStep (Option Bool × Unit)))
          else ForInStep.yield (none, ())) := by
      funext i _
      cases h1 : P1 i <;> cases h2 : P2 i <;> rfl
    have ⟨hcases, hiff⟩ := list_forIn_any_true (List.range' 0 ([0:req.size] : Std.Legacy.Range).size 1) (fun i => P1 i || P2 i)
    dsimp only [Id.run, pure] at hcases hiff
    have hfn_match :
        (forIn (m := Id) (List.range' 0 ([0:req.size] : Std.Legacy.Range).size 1) ((none : Option Bool), ()) fun i _ =>
          if P1 i = true then ForInStep.done (some true, ())
          else if P2 i = true then ForInStep.done (some true, ())
          else ForInStep.yield (none, ())) =
        (forIn (m := Id) (List.range' 0 ([0:req.size] : Std.Legacy.Range).size 1) ((none : Option Bool), ()) fun i _ =>
          if (P1 i || P2 i) = true then ForInStep.done (some true, ())
          else ForInStep.yield (none, ())) := by
      rw [hstep_eq]
    dsimp only [P1, P2] at hfn_match
    rw [hfn_match]
    have hmem_iff : ∀ i, i ∈ List.range' 0 ([0:req.size] : Std.Legacy.Range).size 1 ↔ i < req.size := by
      intro i
      have hsz : ([0:req.size] : Std.Legacy.Range).size = req.size := by
        simp [Std.Legacy.Range.size]
      rw [hsz, List.mem_range']
      constructor
      · rintro ⟨_, hj, rfl⟩; omega
      · intro hi; exact ⟨i, hi, by omega⟩
    rcases hcases with hnone | htrue
    · rw [hnone]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨i, hi, hcond⟩
      have hor : (P1 i || P2 i) = true := by
        simp only [P1, P2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rcases hcond with ⟨a, b, c, d, e⟩ | ⟨a, b, c⟩
        · left; exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
        · right; exact ⟨⟨a, b⟩, c⟩
      have hs := hiff.mpr ⟨i, (hmem_iff i).mpr hi, hor⟩
      rw [hnone] at hs; cases hs
    · rw [htrue]
      simp only [true_iff]
      obtain ⟨i, hmem, hor⟩ := hiff.mp htrue
      refine ⟨i, (hmem_iff i).mp hmem, ?_⟩
      simp only [P1, P2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hor
      rcases hor with ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ | ⟨⟨a, b⟩, c⟩
      · left; exact ⟨a, b, c, d, e⟩
      · right; exact ⟨a, b, c⟩

/-- Detection of standard HTTP `\r\n\r\n` header terminator. -/
theorem httpTile_requestIn_crlfcrlf (req : ByteArray) (i : Nat) (hi : i + 3 < req.size)
    (h0 : req[i]! = 13) (h1 : req[i + 1]! = 10) (h2 : req[i + 2]! = 13) (h3 : req[i + 3]! = 10) :
    requestIn req = true :=
  (requestIn_iff req).mpr (Or.inr ⟨i, by omega, Or.inl ⟨hi, h0, h1, h2, h3⟩⟩)

/-- Detection of `\n\n` header terminator. -/
theorem httpTile_requestIn_lflf (req : ByteArray) (i : Nat) (hi : i + 1 < req.size)
    (h0 : req[i]! = 10) (h1 : req[i + 1]! = 10) :
    requestIn req = true :=
  (requestIn_iff req).mpr (Or.inr ⟨i, by omega, Or.inr ⟨hi, h0, h1⟩⟩)

/-- Append monotonicity: once `requestIn` marks headers complete, reading additional bytes from
the socket can never revert completion. -/
theorem httpTile_requestIn_monotone_append (a b : ByteArray) (h : requestIn a = true) :
    requestIn (a ++ b) = true := by
  have hget : ∀ k, k < a.size → (a ++ b)[k]! = a[k]! := by
    intro k hk
    have hk' : k < (a ++ b).size := by rw [ByteArray.size_append]; omega
    rw [getElem!_pos (a ++ b) k hk', getElem!_pos a k hk]
    exact ByteArray.getElem_append_left hk
  rw [requestIn_iff] at h ⊢
  rcases h with hfull | ⟨i, hi, hcond⟩
  · left
    rw [ByteArray.size_append]
    omega
  · right
    refine ⟨i, by rw [ByteArray.size_append]; omega, ?_⟩
    rcases hcond with ⟨h3, b0, b1, b2, b3⟩ | ⟨h1, b0, b1⟩
    · left
      refine ⟨by rw [ByteArray.size_append]; omega, ?_, ?_, ?_, ?_⟩
      · rw [hget i (by omega)]; exact b0
      · rw [hget (i + 1) (by omega)]; exact b1
      · rw [hget (i + 2) (by omega)]; exact b2
      · rw [hget (i + 3) (by omega)]; exact b3
    · right
      refine ⟨by rw [ByteArray.size_append]; omega, ?_, ?_⟩
      · rw [hget i (by omega)]; exact b0
      · rw [hget (i + 1) (by omega)]; exact b1

theorem httpTile_requestIn_get_metrics :
    requestIn "GET /metrics HTTP/1.1\r\n\r\n".toUTF8 = true := by
  decide +kernel

theorem httpTile_requestIn_get_incomplete :
    requestIn "GET /metrics HTTP/1.1\r\n".toUTF8 = false := by
  decide +kernel

theorem httpTile_routes_disjoint :
    Http.isPath "/summary.json".toUTF8 "/metrics" = false ∧
    Http.isPath "/summary.json".toUTF8 "/" = false ∧
    Http.isPath "/metrics".toUTF8 "/" = false := by
  decide +kernel

theorem httpTile_answer_root (sh : FShared) (cfg : FConfig) (req : ByteArray)
    (h : Http.requestPath req = "/".toUTF8) :
    answer sh cfg req =
      pure (Http.response "200 OK" "text/plain; charset=utf-8" 60 followIndex.toUTF8) := by
  unfold answer
  rw [h]
  dsimp only
  have h1 : Http.isPath "/".toUTF8 "/summary.json" = false := by decide +kernel
  have h2 : Http.isPath "/".toUTF8 "/metrics" = false := by decide +kernel
  have h3 : Http.isPath "/".toUTF8 "/" = true := by decide +kernel
  rw [h1, h2, h3]
  rfl

theorem httpTile_answer_bad_request (sh : FShared) (cfg : FConfig) (req : ByteArray)
    (h : Http.requestPath req = ByteArray.empty) :
    answer sh cfg req =
      pure (Http.response "400 Bad Request" "text/plain; charset=utf-8" 0 "only GET is supported\n".toUTF8) := by
  unfold answer
  rw [h]
  dsimp only
  have h1 : Http.isPath ByteArray.empty "/summary.json" = false := by decide +kernel
  have h2 : Http.isPath ByteArray.empty "/metrics" = false := by decide +kernel
  have h3 : Http.isPath ByteArray.empty "/" = false := by decide +kernel
  have hsz : ByteArray.empty.size = 0 := rfl
  rw [h1, h2, h3, hsz]
  rfl

theorem httpTile_sendNow_done (fd : UInt64) (out : ByteArray) (off : Nat) (h : off ≥ out.size) :
    sendNow fd out off = pure (true, 0) := by
  unfold sendNow
  simp [h]

end HttpTileProofs

-- ============================================================================
-- Section 6: `Dash` — Rate Math, Division-by-Zero Safety & Percentiles
-- ============================================================================

section DashProofs

/-- Division-by-zero safety for rate calculation: zero elapsed time returns `0`. -/
theorem fdash_perSec_zero_ms (delta : UInt64) : FDash.perSec delta 0 = 0 := by
  unfold FDash.perSec
  rfl

theorem fdash_perSec_zero_delta (ms : Nat) : FDash.perSec 0 ms = 0 := by
  unfold FDash.perSec
  by_cases h : ms = 0
  · simp [h]
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]
    have hmul : (0 : UInt64) * 1000 = 0 := rfl
    rw [hmul]
    apply UInt64.toNat_inj.mp
    simp

theorem fdash_perSec_one_sec (delta : UInt64) (h : delta.toNat * 1000 < 2 ^ 64) :
    FDash.perSec delta 1000 = delta := by
  unfold FDash.perSec
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_div, UInt64.toNat_mul]
  have h1000 : (1000 : UInt64).toNat = 1000 := rfl
  have h1000n : (1000 : Nat).toUInt64.toNat = 1000 := rfl
  rw [h1000, h1000n, Nat.mod_eq_of_lt h, Nat.mul_div_cancel _ (by omega)]

/-- Monotonicity of `FDash.perSec` in `delta` when no 64-bit overflow occurs. -/
theorem fdash_perSec_monotone (d₁ d₂ : UInt64) (ms : Nat)
    (hle : d₁ ≤ d₂) (hov : d₂.toNat * 1000 < 2 ^ 64) (hms0 : 0 < ms) (hms64 : ms < 2 ^ 64) :
    FDash.perSec d₁ ms ≤ FDash.perSec d₂ ms := by
  unfold FDash.perSec
  have hne : (ms == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [UInt64.le_iff_toNat_le] at hle ⊢
  simp only [UInt64.toNat_div, UInt64.toNat_mul]
  have h1000 : (1000 : UInt64).toNat = 1000 := rfl
  have hms_u64 : ms.toUInt64.toNat = ms := by
    change ms % 2 ^ 64 = ms
    exact Nat.mod_eq_of_lt hms64
  have hov1 : d₁.toNat * 1000 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 1000 hle) hov
  rw [h1000, hms_u64, Nat.mod_eq_of_lt hov1, Nat.mod_eq_of_lt hov]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right 1000 hle)

/-- Division-by-zero safety for average stage latency: zero samples renders as `"-"`. -/
theorem fdash_avgMs_zero (totalUs : UInt64) : FDash.avgMs totalUs 0 = "-" := by
  unfold FDash.avgMs
  rfl

theorem fdash_avgMs_nonzero_zero_total (n : UInt64) (hn : n ≠ 0) :
    FDash.avgMs 0 n = "0.0" := by
  unfold FDash.avgMs
  have hne : (n == 0) = false := beq_false_of_ne hn
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hdiv : (0 : UInt64) / n = 0 := by
    apply UInt64.toNat_inj.mp; simp
  rw [hdiv]
  decide

/-- Non-zero sample averages always contain a decimal point `'.'` and therefore never collide
with the zero-sample sentinel `"-"`. -/
theorem fdash_avgMs_nonzero_ne_dash (totalUs n : UInt64) (hn : n ≠ 0) :
    FDash.avgMs totalUs n ≠ "-" := by
  unfold FDash.avgMs Fmt.tenths
  have hne : (n == 0) = false := beq_false_of_ne hn
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  intro h
  have hmem : '.' ∈ (s!"{totalUs / n / 100 / 10}.{totalUs / n / 100 % 10}").toList := by
    simp only [String.toList_append, List.mem_append, toString]
    have hdot : '.' ∈ ("." : String).toList := by decide
    exact Or.inl (Or.inr hdot)
  have hnot : '.' ∉ ("-" : String).toList := by decide
  rw [h] at hmem
  exact hnot hmem

/-- Prometheus `FDash.metric` formatting is non-empty and injective in the rendered metric value. -/
theorem fdash_metric_nonempty (name kind help : String) (v : UInt64) :
    FDash.metric name kind help v ≠ "" := by
  unfold FDash.metric
  intro h
  have hs := congrArg String.utf8ByteSize h
  simp only [String.utf8ByteSize_append, toString] at hs
  have hp : ("# HELP " : String).utf8ByteSize = 7 := rfl
  have hz : ("" : String).utf8ByteSize = 0 := rfl
  omega

theorem fdash_metric_val_inj (name kind help : String) (v₁ v₂ : UInt64)
    (h : FDash.metric name kind help v₁ = FDash.metric name kind help v₂) :
    toString v₁ = toString v₂ := by
  unfold FDash.metric at h
  have hl : ∀ (p s₁ s₂ q : String), p ++ s₁ ++ q = p ++ s₂ ++ q → s₁ = s₂ := by
    intro p s₁ s₂ q heq
    have hlist := congrArg String.toList heq
    simp only [String.toList_append] at hlist
    have h1 := List.append_cancel_right hlist
    have h2 := List.append_cancel_left h1
    exact String.ext h2
  have hstr :
      (s!"# HELP {name} {help}\n# TYPE {name} {kind}\n{name} ") ++ toString v₁ ++ "\n" =
      (s!"# HELP {name} {help}\n# TYPE {name} {kind}\n{name} ") ++ toString v₂ ++ "\n" := by
    simpa [String.append_assoc] using h
  exact hl _ _ _ _ hstr

/-- Percentile rank math in `FDash.lagPercentiles`: for `n > 0` samples (without `UInt64` overflow),
the ranks for `p50`, `p90`, and `p99` lie in `[1, n]` and satisfy `rank(500) ≤ rank(900) ≤ rank(990)`. -/
theorem fdash_percentile_rank_bounds (n : UInt64) (hn : 0 < n.toNat)
    (hov : n.toNat * 1000 + 999 < 2 ^ 64) :
    let rank (q : Nat) : UInt64 := (n * q.toUInt64 + 999) / 1000
    1 ≤ (rank 500).toNat ∧
    (rank 500).toNat ≤ (rank 900).toNat ∧
    (rank 900).toNat ≤ (rank 990).toNat ∧
    (rank 990).toNat ≤ n.toNat := by
  dsimp only
  have hrank : ∀ q : Nat, q ≤ 1000 →
      ((n * q.toUInt64 + 999) / 1000).toNat = (n.toNat * q + 999) / 1000 := by
    intro q hq
    have hq_u64 : q.toUInt64.toNat = q := by
      change q % 2 ^ 64 = q
      exact Nat.mod_eq_of_lt (by omega)
    have h999 : (999 : UInt64).toNat = 999 := rfl
    have h1000 : (1000 : UInt64).toNat = 1000 := rfl
    simp only [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, hq_u64, h999, h1000]
    have hmul : n.toNat * q ≤ n.toNat * 1000 := Nat.mul_le_mul_left n.toNat hq
    rw [Nat.mod_eq_of_lt (by omega : n.toNat * q < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : n.toNat * q + 999 < 2 ^ 64)]
  rw [hrank 500 (by omega), hrank 900 (by omega), hrank 990 (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · exact Nat.div_le_div_right (by omega)
  · exact Nat.div_le_div_right (by omega)
  · omega

theorem fdash_percentile_clamp_le_max (x mx : UInt64) :
    (if x > mx then mx else x) ≤ mx := by
  by_cases h : x > mx
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [UInt64.le_iff_toNat_le]
    exact Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt))

end DashProofs

end Proofs.Client.TilesDash
