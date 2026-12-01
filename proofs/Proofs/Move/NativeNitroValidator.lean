import Proofs.Prelude
import Fast
import Encoding.Bcs
import Crypto.Sha512
import Crypto.Bls12381
import Move.NativeNitro
import Move.NativeValidator

/-!
# Formal Verification of `Move.NativeNitro` & `Move.NativeValidator`

Kernel-checked Lean 4.36.0 proofs over the real production definitions in
`Move.NativeNitro` and `Move.NativeValidator`:
1. **`Move.NativeNitro`**:
   - Universal 48-byte SHA-384 output invariant (`∀ data, (sha384 data).size = 48`).
   - Universal CBOR header & COSE_Sign1 rejection laws on `nitroParse`: empty input,
     reserved additional-info tags (`28`/`29`/`30`), truncated 1/2/4/8-byte arguments,
     and invalid indefinite-length major types (`0x1f`, `0x3f`, `0xdf`) for all trailing bytes.
   - Universal `nitroVerifyAndBuild` PCR index bounds & ordering:
     - Legacy mode (`upgraded = false`): returns status `2`, status `3`, or status `0` with
       exact 6 PCRs at indices `#[0, 1, 2, 3, 4, 8]` (all `< 16`).
     - Upgraded mode (`upgraded = true`): returns status `2` or status `0` with strictly
       increasing PCR indices (`Pairwise (· < ·)`), `pcrs.size ≤ 256`, every index `< 256`,
       and never status `3`.
     - End-to-end rejection (`status = 2`) on default/failed-parse `NitroParseRes`.
2. **`Move.NativeValidator`**:
   - Exact values & distinctness of `E_METADATA_*` (`0..7`), `99` (`MALFORMED`), `100` (`OK`),
     and `MKind.*` (`0..5`).
   - Universal `multiaddrCheck` leading-slash precondition (`s.size > 0 ∧ s[0]! ≠ '/' → false`)
     proved via an inductive `splitSlash` loop invariant, plus concrete protocol-prefix corollaries.
   - Universal `validateMetadataBcs` minimum-length precondition (`bytes.size < 32 → 99`) and
     complete return-code domain invariant (`∀ bytes v2, rc ≤ 7 ∨ rc = 99 ∨ rc = 100`).
-/

open _root_.Move.NativeNitro
open _root_.Move.NativeValidator

namespace Proofs.Move.NativeNitroValidator

-- ============================================================================
-- Section 0: Core Helpers
-- ============================================================================

private theorem bool_rec_true_val {P : Prop} {α : Type _}
    (f0 : false.Reflects P → α) (y : α) (b : Bool) (hr : b.Reflects P) (hb : b = true) :
    Bool.rec (motive := fun x => x.Reflects P → α) f0 (fun _ => y) b hr = y := by
  subst hb; rfl

private theorem bool_rec_false_val {P : Prop} {α : Type _}
    (y : α) (f1 : true.Reflects P → α) (b : Bool) (hr : b.Reflects P) (hb : b = false) :
    Bool.rec (motive := fun x => x.Reflects P → α) (fun _ => y) f1 b hr = y := by
  subst hb; rfl

private theorem byteArray_emptyWithCapacity_size (c : Nat) :
    (ByteArray.emptyWithCapacity c).size = 0 := rfl

private theorem forIn_id_push_size {α : Type} (xs : List α)
    (init : ByteArray) (g : α → UInt8) :
    (forIn (m := Id) xs init (fun x acc => ForInStep.yield (acc.push (g x)))).size =
      init.size + xs.length := by
  induction xs generalizing init with
  | nil => simp [List.forIn_nil, pure, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind, List.length_cons]
    rw [ih (init.push (g x)), ByteArray.size_push]
    omega

private theorem forIn_id_push8_size {α : Type} (xs : List α)
    (init : ByteArray) (g : α → Nat → UInt8) :
    (forIn (m := Id) xs init (fun x acc =>
      ForInStep.yield (forIn (m := Id) (List.range' 0 8) acc (fun k b => ForInStep.yield (b.push (g x k)))))).size =
      init.size + 8 * xs.length := by
  induction xs generalizing init with
  | nil => simp [List.forIn_nil, pure, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind, List.length_cons]
    rw [ih, forIn_id_push_size, List.length_range']
    omega

-- ============================================================================
-- Section 1: `Move.NativeNitro` — SHA-384 Output-Length Invariant
-- ============================================================================

theorem sha384Init_size : sha384Init.size = 8 := rfl

/-- `NativeNitro.sha384` always produces a 48-byte digest for every input `data`. -/
theorem sha384_size (data : ByteArray) : (sha384 data).size = 48 := by
  unfold sha384
  dsimp only [Id.run, Bind.bind, pure, Pure.pure]
  generalize hh :
      (forIn (m := Id) [0:(Sha512.tail data).size / 128]
        (forIn (m := Id) [0:data.size / 128] sha384Init _) _) = h
  clear hh
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hr6 : List.range' 0 ((6 - 0 + 1 - 1) / 1) = List.range' 0 6 := rfl
  have hr8 : List.range' 0 ((8 - 0 + 1 - 1) / 1) = List.range' 0 8 := rfl
  rw [hr6, hr8, forIn_id_push8_size, List.length_range', byteArray_emptyWithCapacity_size]

-- ============================================================================
-- Section 2: `Move.NativeNitro` — Universal CBOR Header & `nitroParse` Guards
-- ============================================================================

/-- Any empty byte buffer is rejected by `nitroParse` under all flag combinations,
returning `ok = false` and `cabundleLen = 0`. -/
theorem nitroParse_empty_bytes (bytes : ByteArray) (u a r : Bool) (h : bytes.size = 0) :
    (nitroParse bytes u a r).ok = false ∧ (nitroParse bytes u a r).cabundleLen = 0 := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = true := decide_eq_true (by omega)
  have hparse : nitroParse bytes u a r = default := by
    unfold nitroParse
    dsimp only []
    conv => lhs; arg 2; whnf
    conv => lhs; arg 2; arg 2; whnf
    conv => lhs; arg 2; arg 2; arg 2; whnf
    rw [bool_rec_true_val (hb := hge0)]
    rfl
  rw [hparse]; exact ⟨rfl, rfl⟩

theorem nitroParse_empty_concrete (u a r : Bool) :
    (nitroParse ByteArray.empty u a r).ok = false :=
  (nitroParse_empty_bytes ByteArray.empty u a r rfl).1

/-- Universal CBOR additional-info guard: any buffer whose first byte has reserved
additional info `28`, `29`, or `30` (under any major type `0..7` and any trailing bytes)
is rejected by `nitroParse`. -/
theorem nitroParse_reserved_ai (bytes : ByteArray) (u a r : Bool)
    (hsz : bytes.size > 0)
    (hai : (bytes[0]! &&& 0x1f) = 28 ∨ (bytes[0]! &&& 0x1f) = 29 ∨ (bytes[0]! &&& 0x1f) = 30) :
    (nitroParse bytes u a r).ok = false := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = false := decide_eq_false (by omega)
  have hminor :
      ¬((bytes[0]! &&& 0x1f) ≤ 23) ∧
      ((bytes[0]! &&& 0x1f) == 24) = false ∧
      ((bytes[0]! &&& 0x1f) == 25) = false ∧
      ((bytes[0]! &&& 0x1f) == 26) = false ∧
      ((bytes[0]! &&& 0x1f) == 27) = false ∧
      ((bytes[0]! &&& 0x1f) == 31) = false := by
    rcases hai with h | h | h <;> rw [h] <;> decide
  unfold nitroParse
  dsimp only []
  conv => lhs; arg 1; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; arg 2; whnf
  rw [bool_rec_false_val (hb := hge0)]
  simp only [hminor.1, hminor.2.1, hminor.2.2.1, hminor.2.2.2.1,
             hminor.2.2.2.2.1, hminor.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte,
             pure, Pure.pure]

/-- Universal CBOR 1-byte argument truncation guard (`minor = 24`, `size = 1`). -/
theorem nitroParse_truncated_ai24 (bytes : ByteArray) (u a r : Bool)
    (hsz : bytes.size = 1) (hai : (bytes[0]! &&& 0x1f) = 24) :
    (nitroParse bytes u a r).ok = false := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = false := decide_eq_false (by omega)
  have hge1 : (0 + 1 : Nat) ≥ bytes.size := by omega
  have hle23 : ¬((bytes[0]! &&& 0x1f) ≤ 23) := by rw [hai]; decide
  have heq24 : ((bytes[0]! &&& 0x1f) == 24) = true := by rw [hai]; decide
  unfold nitroParse
  dsimp only []
  conv => lhs; arg 1; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; arg 2; whnf
  rw [bool_rec_false_val (hb := hge0)]
  simp only [hle23, heq24, hge1, ↓reduceIte, pure, Pure.pure]

/-- Universal CBOR 2-byte argument truncation guard (`minor = 25`, `1 ≤ size < 3`). -/
theorem nitroParse_truncated_ai25 (bytes : ByteArray) (u a r : Bool)
    (hsz : bytes.size > 0 ∧ bytes.size < 3) (hai : (bytes[0]! &&& 0x1f) = 25) :
    (nitroParse bytes u a r).ok = false := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = false := decide_eq_false (by omega)
  have hgt : (0 + 1 + 2 : Nat) > bytes.size := by omega
  have hle23 : ¬((bytes[0]! &&& 0x1f) ≤ 23) := by rw [hai]; decide
  have hne24 : ((bytes[0]! &&& 0x1f) == 24) = false := by rw [hai]; decide
  have heq25 : ((bytes[0]! &&& 0x1f) == 25) = true := by rw [hai]; decide
  unfold nitroParse
  dsimp only []
  conv => lhs; arg 1; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; arg 2; whnf
  rw [bool_rec_false_val (hb := hge0)]
  simp only [hle23, hne24, heq25, hgt, Bool.false_eq_true, ↓reduceIte, pure, Pure.pure]

/-- Universal CBOR 4-byte argument truncation guard (`minor = 26`, `1 ≤ size < 5`). -/
theorem nitroParse_truncated_ai26 (bytes : ByteArray) (u a r : Bool)
    (hsz : bytes.size > 0 ∧ bytes.size < 5) (hai : (bytes[0]! &&& 0x1f) = 26) :
    (nitroParse bytes u a r).ok = false := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = false := decide_eq_false (by omega)
  have hgt : (0 + 1 + 4 : Nat) > bytes.size := by omega
  have hle23 : ¬((bytes[0]! &&& 0x1f) ≤ 23) := by rw [hai]; decide
  have hne24 : ((bytes[0]! &&& 0x1f) == 24) = false := by rw [hai]; decide
  have hne25 : ((bytes[0]! &&& 0x1f) == 25) = false := by rw [hai]; decide
  have heq26 : ((bytes[0]! &&& 0x1f) == 26) = true := by rw [hai]; decide
  unfold nitroParse
  dsimp only []
  conv => lhs; arg 1; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; arg 2; whnf
  rw [bool_rec_false_val (hb := hge0)]
  simp only [hle23, hne24, hne25, heq26, hgt, Bool.false_eq_true, ↓reduceIte, pure, Pure.pure]

/-- Universal CBOR 8-byte argument truncation guard (`minor = 27`, `1 ≤ size < 9`). -/
theorem nitroParse_truncated_ai27 (bytes : ByteArray) (u a r : Bool)
    (hsz : bytes.size > 0 ∧ bytes.size < 9) (hai : (bytes[0]! &&& 0x1f) = 27) :
    (nitroParse bytes u a r).ok = false := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = false := decide_eq_false (by omega)
  have hgt : (0 + 1 + 8 : Nat) > bytes.size := by omega
  have hle23 : ¬((bytes[0]! &&& 0x1f) ≤ 23) := by rw [hai]; decide
  have hne24 : ((bytes[0]! &&& 0x1f) == 24) = false := by rw [hai]; decide
  have hne25 : ((bytes[0]! &&& 0x1f) == 25) = false := by rw [hai]; decide
  have hne26 : ((bytes[0]! &&& 0x1f) == 26) = false := by rw [hai]; decide
  have heq27 : ((bytes[0]! &&& 0x1f) == 27) = true := by rw [hai]; decide
  unfold nitroParse
  dsimp only []
  conv => lhs; arg 1; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; arg 2; whnf
  rw [bool_rec_false_val (hb := hge0)]
  simp only [hle23, hne24, hne25, hne26, heq27, hgt, Bool.false_eq_true, ↓reduceIte, pure, Pure.pure]

/-- Universal indefinite-length positive-integer rejection (`0x1f`, major 0, minor 31). -/
theorem nitroParse_indef_uint_rejected (bytes : ByteArray) (u a r : Bool)
    (hsz : bytes.size > 0) (hb : bytes[0]! = 0x1f) :
    (nitroParse bytes u a r).ok = false := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = false := decide_eq_false (by omega)
  have hle23 : ¬((0x1f : UInt8) &&& 0x1f ≤ 23) := by decide
  have hne24 : ((0x1f : UInt8) &&& 0x1f == 24) = false := by decide
  have hne25 : ((0x1f : UInt8) &&& 0x1f == 25) = false := by decide
  have hne26 : ((0x1f : UInt8) &&& 0x1f == 26) = false := by decide
  have hne27 : ((0x1f : UInt8) &&& 0x1f == 27) = false := by decide
  have heq31 : ((0x1f : UInt8) &&& 0x1f == 31) = true := by decide
  have hmaj0 : ((0x1f : UInt8) >>> 5 == 0) = true := by decide
  unfold nitroParse
  dsimp only []
  conv => lhs; arg 1; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; arg 2; whnf
  rw [bool_rec_false_val (hb := hge0)]
  simp only [hb, hle23, hne24, hne25, hne26, hne27, heq31, hmaj0,
             Bool.false_eq_true, ↓reduceIte, pure, Pure.pure]

/-- Universal indefinite-length negative-integer rejection (`0x3f`, major 1, minor 31). -/
theorem nitroParse_indef_negint_rejected (bytes : ByteArray) (u a r : Bool)
    (hsz : bytes.size > 0) (hb : bytes[0]! = 0x3f) :
    (nitroParse bytes u a r).ok = false := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = false := decide_eq_false (by omega)
  have hle23 : ¬((0x3f : UInt8) &&& 0x1f ≤ 23) := by decide
  have hne24 : ((0x3f : UInt8) &&& 0x1f == 24) = false := by decide
  have hne25 : ((0x3f : UInt8) &&& 0x1f == 25) = false := by decide
  have hne26 : ((0x3f : UInt8) &&& 0x1f == 26) = false := by decide
  have hne27 : ((0x3f : UInt8) &&& 0x1f == 27) = false := by decide
  have heq31 : ((0x3f : UInt8) &&& 0x1f == 31) = true := by decide
  have hmaj0 : ((0x3f : UInt8) >>> 5 == 0) = false := by decide
  have hmaj1 : ((0x3f : UInt8) >>> 5 == 1) = true := by decide
  unfold nitroParse
  dsimp only []
  conv => lhs; arg 1; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; arg 2; whnf
  rw [bool_rec_false_val (hb := hge0)]
  simp only [hb, hle23, hne24, hne25, hne26, hne27, heq31, hmaj0, hmaj1,
             Bool.false_eq_true, ↓reduceIte, pure, Pure.pure]

/-- Universal indefinite-length CBOR tag rejection (`0xdf`, major 6, minor 31). -/
theorem nitroParse_indef_tag_rejected (bytes : ByteArray) (u a r : Bool)
    (hsz : bytes.size > 0) (hb : bytes[0]! = 0xdf) :
    (nitroParse bytes u a r).ok = false := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = false := decide_eq_false (by omega)
  have hle23 : ¬((0xdf : UInt8) &&& 0x1f ≤ 23) := by decide
  have hne24 : ((0xdf : UInt8) &&& 0x1f == 24) = false := by decide
  have hne25 : ((0xdf : UInt8) &&& 0x1f == 25) = false := by decide
  have hne26 : ((0xdf : UInt8) &&& 0x1f == 26) = false := by decide
  have hne27 : ((0xdf : UInt8) &&& 0x1f == 27) = false := by decide
  have heq31 : ((0xdf : UInt8) &&& 0x1f == 31) = true := by decide
  have hmaj0 : ((0xdf : UInt8) >>> 5 == 0) = false := by decide
  have hmaj1 : ((0xdf : UInt8) >>> 5 == 1) = false := by decide
  have hmaj2 : ((0xdf : UInt8) >>> 5 == 2) = false := by decide
  have hmaj3 : ((0xdf : UInt8) >>> 5 == 3) = false := by decide
  have hmaj4 : ((0xdf : UInt8) >>> 5 == 4) = false := by decide
  have hmaj5 : ((0xdf : UInt8) >>> 5 == 5) = false := by decide
  have hmaj6 : ((0xdf : UInt8) >>> 5 == 6) = true := by decide
  unfold nitroParse
  dsimp only []
  conv => lhs; arg 1; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; whnf
  conv => lhs; arg 1; arg 2; arg 2; arg 2; whnf
  rw [bool_rec_false_val (hb := hge0)]
  simp only [hb, hle23, hne24, hne25, hne26, hne27, heq31,
             hmaj0, hmaj1, hmaj2, hmaj3, hmaj4, hmaj5, hmaj6,
             Bool.false_eq_true, ↓reduceIte, pure, Pure.pure]

-- ============================================================================
-- Section 3: `Move.NativeNitro` — `nitroVerifyAndBuild` PCR Index Bounds
-- ============================================================================

/-- Helper: collecting `pcrMap` entries over strictly increasing `xs ⊆ [0..255]`
preserves strict monotonicity of PCR indices, bounds every index `< 256`, and caps
`res.size ≤ acc.size + xs.length`. -/
private theorem collect_pcrs_indices_in_list (pcrMap : Array (Option ByteArray)) (xs : List Nat)
    (acc : Array NitroPcr)
    (hxs_lt : ∀ n ∈ xs, n < 256)
    (hxs_sorted : xs.Pairwise (· < ·))
    (hacc_lt : ∀ p ∈ acc.toList, ∀ n ∈ xs, p.index.toNat < n)
    (hacc_sorted : (acc.toList.map (fun p => p.index.toNat)).Pairwise (· < ·)) :
    let res := forIn (m := Id) xs acc fun i pcrs =>
      match pcrMap[i]! with
      | some v => pure (ForInStep.yield (pcrs.push ⟨i.toUInt8, v⟩))
      | none => pure (ForInStep.yield pcrs)
    (res.toList.map (fun p => p.index.toNat)).Pairwise (· < ·) ∧
    (∀ p ∈ res.toList, p ∈ acc.toList ∨ ∃ n ∈ xs, p.index.toNat = n) ∧
    res.size ≤ acc.size + xs.length := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.forIn_nil, pure, Pure.pure, List.length_nil, Nat.add_zero]
    exact ⟨hacc_sorted, fun p hp => Or.inl hp, Nat.le_refl _⟩
  | cons x xs ih =>
    have hx_lt : x < 256 := hxs_lt x (List.Mem.head xs)
    have hxs_lt' : ∀ n ∈ xs, n < 256 := fun n hn => hxs_lt n (List.Mem.tail x hn)
    have ⟨hx_lt_xs, hxs_sorted'⟩ := List.pairwise_cons.mp hxs_sorted
    simp only [List.forIn_cons, Bind.bind, pure, Pure.pure]
    cases hmap : pcrMap[x]! with
    | none =>
      have hacc_lt' : ∀ p ∈ acc.toList, ∀ n ∈ xs, p.index.toNat < n :=
        fun p hp n hn => hacc_lt p hp n (List.Mem.tail x hn)
      have ⟨hs, hmem, hsz⟩ := ih acc hxs_lt' hxs_sorted' hacc_lt' hacc_sorted
      refine ⟨hs, ?_, ?_⟩
      · intro p hp
        rcases hmem p hp with h1 | ⟨n, hn, hidx⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.Mem.tail x hn, hidx⟩
      · simp only [List.length_cons]
        exact Nat.le_trans hsz (Nat.add_le_add_left (Nat.le_succ _) _)
    | some v =>
      have hx_u8 : x.toUInt8.toNat = x := by
        simp [Nat.toUInt8, Nat.mod_eq_of_lt hx_lt]
      have hpush_toList : (acc.push ⟨x.toUInt8, v⟩).toList = acc.toList ++ [⟨x.toUInt8, v⟩] := by
        simp
      have hacc_lt' : ∀ p ∈ (acc.push ⟨x.toUInt8, v⟩).toList, ∀ n ∈ xs, p.index.toNat < n := by
        rw [hpush_toList]; intro p hp n hn
        rcases List.mem_append.mp hp with h1 | h2
        · exact hacc_lt p h1 n (List.Mem.tail x hn)
        · simp only [List.mem_singleton] at h2; subst h2; rw [hx_u8]; exact hx_lt_xs n hn
      have hacc_sorted' : ((acc.push ⟨x.toUInt8, v⟩).toList.map (fun p => p.index.toNat)).Pairwise (· < ·) := by
        rw [hpush_toList, List.map_append, List.map_singleton, List.pairwise_append]
        refine ⟨hacc_sorted, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb; subst hb
        rw [hx_u8]
        rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
        exact hacc_lt p hp x (List.Mem.head xs)
      have ⟨hs, hmem, hsz⟩ := ih (acc.push ⟨x.toUInt8, v⟩) hxs_lt' hxs_sorted' hacc_lt' hacc_sorted'
      refine ⟨hs, ?_, ?_⟩
      · intro p hp
        rcases hmem p hp with h1 | ⟨n, hn, hidx⟩
        · rw [hpush_toList] at h1
          rcases List.mem_append.mp h1 with h1a | h1b
          · exact Or.inl h1a
          · simp only [List.mem_singleton] at h1b; subst h1b
            exact Or.inr ⟨x, List.Mem.head xs, hx_u8⟩
        · exact Or.inr ⟨n, List.Mem.tail x hn, hidx⟩
      · have hsz' : (forIn (m := Id) xs (acc.push ⟨x.toUInt8, v⟩) fun i pcrs =>
            match pcrMap[i]! with
            | some v => pure (ForInStep.yield (pcrs.push ⟨i.toUInt8, v⟩))
            | none => pure (ForInStep.yield pcrs)).size ≤ (acc.push ⟨x.toUInt8, v⟩).size + xs.length := hsz
        rw [Array.size_push] at hsz'
        simp only [List.length_cons]
        exact Nat.le_trans hsz' (by omega)

/-- **Legacy PCR index bound (`0..15`) on `nitroVerifyAndBuild`**:
For ANY `NitroParseRes` and ANY `nowMs`, `nitroVerifyAndBuild pr nowMs false` returns:
- `(2, emptyDoc)` on signature/certificate-chain failure, OR
- `(3, emptyDoc)` on wrong required-PCR count (`≠ 6`), OR
- `(0, doc)` with `doc.pcrs.size = 6`, exact indices `#[0, 1, 2, 3, 4, 8]`, and every PCR index `< 16`. -/
theorem nitroVerifyAndBuild_legacy_pcr_bounds (pr : NitroParseRes) (nowMs : UInt64) :
    let res := nitroVerifyAndBuild pr nowMs false
    (res.1 = 2 ∧ res.2.pcrs = #[]) ∨
    (res.1 = 3 ∧ res.2.pcrs = #[]) ∨
    (res.1 = 0 ∧ res.2.pcrs.size = 6 ∧
      res.2.pcrs.map (·.index) = #[0, 1, 2, 3, 4, 8] ∧
      ∀ p ∈ res.2.pcrs.toList, p.index.toNat < 16) := by
  unfold nitroVerifyAndBuild
  dsimp only [Id.run, Bind.bind, pure, Pure.pure]
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · right; right
      simp only [Std.Legacy.Range.forIn_eq_forIn_range']
      have hr6 : List.range' ([0:6] : Std.Legacy.Range).start ([0:6] : Std.Legacy.Range).size
          ([0:6] : Std.Legacy.Range).step = [0, 1, 2, 3, 4, 5] := rfl
      rw [hr6]
      simp only [List.forIn_cons, List.forIn_nil, Bind.bind, pure, Pure.pure]
      refine ⟨trivial, rfl, ?_, ?_⟩
      · simp only [Array.map_push, Array.map_empty]
        rfl
      · intro p hp
        simp only [Array.toList_push, List.nil_append, List.cons_append,
                   List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · show ((#[0, 1, 2, 3, 4, 8] : Array UInt8)[0]!).toNat < 16; decide
        · show ((#[0, 1, 2, 3, 4, 8] : Array UInt8)[1]!).toNat < 16; decide
        · show ((#[0, 1, 2, 3, 4, 8] : Array UInt8)[2]!).toNat < 16; decide
        · show ((#[0, 1, 2, 3, 4, 8] : Array UInt8)[3]!).toNat < 16; decide
        · show ((#[0, 1, 2, 3, 4, 8] : Array UInt8)[4]!).toNat < 16; decide
        · show ((#[0, 1, 2, 3, 4, 8] : Array UInt8)[5]!).toNat < 16; decide

private theorem collect_pcrs_256 (pcrMap : Array (Option ByteArray)) :
    let pcrs := forIn (m := Id) (List.range' 0 256 1) (#[] : Array NitroPcr) fun i pcrs =>
      match pcrMap[i]! with
      | some v => pure (ForInStep.yield (pcrs.push ⟨i.toUInt8, v⟩))
      | none => pure (ForInStep.yield pcrs)
    (pcrs.toList.map (fun p => p.index.toNat)).Pairwise (· < ·) ∧
    pcrs.size ≤ 256 ∧
    ∀ p ∈ pcrs.toList, p.index.toNat < 256 := by
  have hlt : ∀ n ∈ List.range' 0 256 1, n < 256 := by
    intro n hn; rw [List.mem_range'] at hn; omega
  have hsorted : (List.range' 0 256 1).Pairwise (· < ·) :=
    List.pairwise_lt_range' (s := 0) (n := 256) 1
  have hcol := collect_pcrs_indices_in_list pcrMap (List.range' 0 256 1) #[]
    hlt hsorted (by simp) (by simp)
  refine ⟨hcol.1, ?_, ?_⟩
  · have hlen : (List.range' 0 256 1).length = 256 := List.length_range'
    have hsz := hcol.2.2; simp only [Array.size_empty, Nat.zero_add, hlen] at hsz; exact hsz
  · intro p hp
    rcases hcol.2.1 p hp with h1 | ⟨n, hn, hidx⟩
    · simp at h1
    · rw [hidx]; exact hlt n hn

/-- **Upgraded PCR ordering & index bound on `nitroVerifyAndBuild`**:
For ANY `NitroParseRes` and ANY `nowMs`, `nitroVerifyAndBuild pr nowMs true` returns either
`(2, emptyDoc)` on chain-verification failure or `(0, doc)` with strictly increasing PCR
indices (`≤ 256` entries), where every emitted PCR index is `< 256`. -/
theorem nitroVerifyAndBuild_upgraded_pcr_sorted (pr : NitroParseRes) (nowMs : UInt64) :
    let res := nitroVerifyAndBuild pr nowMs true
    (res.1 = 2 ∧ res.2.pcrs = #[]) ∨
    (res.1 = 0 ∧
      (res.2.pcrs.toList.map (fun p => p.index.toNat)).Pairwise (· < ·) ∧
      res.2.pcrs.size ≤ 256 ∧
      ∀ p ∈ res.2.pcrs.toList, p.index.toNat < 256) := by
  unfold nitroVerifyAndBuild
  dsimp only [Id.run, Bind.bind, pure, Pure.pure]
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · right
    simp only [↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range']
    have hr : List.range' ([0:256] : Std.Legacy.Range).start ([0:256] : Std.Legacy.Range).size
        ([0:256] : Std.Legacy.Range).step = List.range' 0 256 1 := rfl
    rw [hr]
    exact ⟨trivial, collect_pcrs_256 _⟩

theorem nitroVerifyAndBuild_upgraded_never_invalid_pcrs (pr : NitroParseRes) (nowMs : UInt64) :
    (nitroVerifyAndBuild pr nowMs true).1 ≠ 3 := by
  rcases nitroVerifyAndBuild_upgraded_pcr_sorted pr nowMs with ⟨h2, _⟩ | ⟨h0, _⟩ <;> omega

theorem nitroVerifyAndBuild_status_domain (pr : NitroParseRes) (nowMs : UInt64) (upgraded : Bool) :
    (nitroVerifyAndBuild pr nowMs upgraded).1 = 0 ∨
    (nitroVerifyAndBuild pr nowMs upgraded).1 = 2 ∨
    (nitroVerifyAndBuild pr nowMs upgraded).1 = 3 := by
  cases upgraded
  · rcases nitroVerifyAndBuild_legacy_pcr_bounds pr nowMs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rcases nitroVerifyAndBuild_upgraded_pcr_sorted pr nowMs with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

/-- Default (empty-certificate) `NitroParseRes` always fails chain verification (`status = 2`)
for every timestamp `nowMs` and both `upgraded` modes. -/
theorem nitroVerifyAndBuild_default_verify_error (nowMs : UInt64) (upgraded : Bool) :
    (nitroVerifyAndBuild default nowMs upgraded).1 = 2 ∧
    (nitroVerifyAndBuild default nowMs upgraded).2.pcrs = #[] := by
  have hres : nitroVerifyAndBuild default nowMs upgraded =
      (2, ⟨ByteArray.empty, 0, ByteArray.empty, #[], none, none, none⟩) := by
    unfold nitroVerifyAndBuild
    dsimp only [Id.run]
    conv => lhs; arg 1; arg 1; whnf
    simp only [↓reduceIte, pure, Pure.pure]
  rw [hres]; exact ⟨rfl, rfl⟩

/-- End-to-end composition: feeding an empty byte buffer through `nitroParse` and into
`nitroVerifyAndBuild` always returns `status = 2` (`VERIFY_ERROR`) with empty PCRs. -/
theorem nitroVerifyAndBuild_after_empty_parse (bytes : ByteArray) (u a r upgraded : Bool)
    (nowMs : UInt64) (h : bytes.size = 0) :
    (nitroVerifyAndBuild (nitroParse bytes u a r) nowMs upgraded).1 = 2 := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = true := decide_eq_true (by omega)
  have hparse : nitroParse bytes u a r = default := by
    unfold nitroParse; dsimp only []
    conv => lhs; arg 2; whnf
    conv => lhs; arg 2; arg 2; whnf
    conv => lhs; arg 2; arg 2; arg 2; whnf
    rw [bool_rec_true_val (hb := hge0)]; rfl
  rw [hparse]
  exact (nitroVerifyAndBuild_default_verify_error nowMs upgraded).1

/-- Protocol 143 (`simplify_nitro_header_validation`): ANY empty byte buffer is rejected by
`cborStrictValid` and `cborStrictHeaderOk`. -/
theorem cborStrictValid_empty_false (bytes : ByteArray) (h : bytes.size = 0) :
    cborStrictHeaderOk bytes = false ∧ cborStrictValid bytes = false := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = true := decide_eq_true (by omega)
  constructor
  · unfold cborStrictHeaderOk
    conv => lhs; arg 2; whnf
    rw [bool_rec_true_val (hb := hge0)]; rfl
  · unfold cborStrictValid
    conv => lhs; arg 1; whnf
    conv => lhs; arg 1; arg 2; whnf
    rw [bool_rec_true_val (hb := hge0)]; rfl

/-- Protocol 143 (`simplify_nitro_header_validation`): ANY byte array beginning with `0x5f`
(indefinite-length byte string) is universally rejected by BOTH `cborStrictValid` and
`nitroParseWith ... true`, regardless of its length or contents! -/
theorem cborStrictValid_rejects_indef_bytes (bytes : ByteArray) (u a r : Bool)
    (hsz : bytes.size ≥ 1) (hb : bytes[0]! = 0x5f) :
    cborStrictHeaderOk bytes = false ∧
    cborStrictValid bytes = false ∧
    (nitroParseWith bytes u a r true).ok = false := by
  have hnotge0 : decide ((0 : Nat) ≥ bytes.size) = false := decide_eq_false (by omega)
  have hho : cborStrictHeaderOk bytes = false := by
    unfold cborStrictHeaderOk
    conv => lhs; arg 2; whnf
    rw [bool_rec_false_val (hb := hnotge0)]
    simp only [hb]; rfl
  have hsv : cborStrictValid bytes = false := by
    unfold cborStrictValid
    conv => lhs; arg 1; whnf
    conv => lhs; arg 1; arg 2; whnf
    rw [bool_rec_false_val (hb := hnotge0)]
    simp only [hb]; rfl
  have hnp : (nitroParseWith bytes u a r true).ok = false := by
    unfold nitroParseWith; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    conv => lhs; arg 1; arg 2; whnf
    conv => lhs; arg 1; arg 2; arg 2; whnf
    conv => lhs; arg 1; arg 2; arg 2; arg 2; whnf
    rw [bool_rec_false_val (hb := hnotge0)]
    simp only [hb]; rfl
  exact ⟨hho, hsv, hnp⟩

/-- Protocol 143 (`simplify_nitro_header_validation`): ANY empty byte buffer is rejected by
`nitroParseWith` for all `(u, a, r, simplify)` flag combinations. -/
theorem nitroParseWith_empty_bytes (bytes : ByteArray) (u a r simplify : Bool) (h : bytes.size = 0) :
    (nitroParseWith bytes u a r simplify).ok = false ∧
    (nitroParseWith bytes u a r simplify).cabundleLen = 0 := by
  have hge0 : decide ((0 : Nat) ≥ bytes.size) = true := decide_eq_true (by omega)
  cases simplify
  · unfold nitroParseWith
    simp only [Bool.not_false, ↓reduceIte]
    exact nitroParse_empty_bytes bytes u a r h
  · have hparse : nitroParseWith bytes u a r true = default := by
      unfold nitroParseWith; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      conv => lhs; arg 2; whnf
      conv => lhs; arg 2; arg 2; whnf
      conv => lhs; arg 2; arg 2; arg 2; whnf
      rw [bool_rec_true_val (hb := hge0)]; rfl
    rw [hparse]; exact ⟨rfl, rfl⟩

-- ============================================================================
-- Section 4: `Move.NativeValidator` — Error Codes, `MKind` & `multiaddrCheck`
-- ============================================================================

theorem validator_error_codes_values :
    E_METADATA_INVALID_POP = 0 ∧
    E_METADATA_INVALID_PUBKEY = 1 ∧
    E_METADATA_INVALID_NET_PUBKEY = 2 ∧
    E_METADATA_INVALID_WORKER_PUBKEY = 3 ∧
    E_METADATA_INVALID_NET_ADDR = 4 ∧
    E_METADATA_INVALID_P2P_ADDR = 5 ∧
    E_METADATA_INVALID_PRIMARY_ADDR = 6 ∧
    E_METADATA_INVALID_WORKER_ADDR = 7 := by
  decide

theorem validator_error_codes_lt_malformed :
    E_METADATA_INVALID_POP.toNat < 99 ∧
    E_METADATA_INVALID_PUBKEY.toNat < 99 ∧
    E_METADATA_INVALID_NET_PUBKEY.toNat < 99 ∧
    E_METADATA_INVALID_WORKER_PUBKEY.toNat < 99 ∧
    E_METADATA_INVALID_NET_ADDR.toNat < 99 ∧
    E_METADATA_INVALID_P2P_ADDR.toNat < 99 ∧
    E_METADATA_INVALID_PRIMARY_ADDR.toNat < 99 ∧
    E_METADATA_INVALID_WORKER_ADDR.toNat < 99 := by
  decide

theorem mkind_codes_values :
    MKind.none = 0 ∧ MKind.ip4 = 1 ∧ MKind.ip6 = 2 ∧
    MKind.dns = 3 ∧ MKind.udp = 4 ∧ MKind.other = 5 := by
  decide

/-- Helper: running the `splitSlash` loop over indices `xs` (all `> 0` and `< s.size`)
from `(parts, start)` maintains that either `parts[0]!` already has positive length or
`parts` is empty and `start = 0`. -/
private theorem splitSlash_loop_inv (s : ByteArray) (xs : List Nat)
    (hpos : ∀ i ∈ xs, 0 < i) (hle : ∀ i ∈ xs, i < s.size)
    (parts : Array ByteArray) (start : Nat)
    (hinv : (parts.size > 0 ∧ parts[0]!.size > 0) ∨ (parts.size = 0 ∧ start = 0)) :
    let res := forIn (m := Id) xs (parts, start) fun i st =>
      if (s[i]! == 47) = true then
        ForInStep.yield (st.1.push (s.extract st.2 i), i + 1)
      else
        ForInStep.yield st
    (res.1.size > 0 ∧ res.1[0]!.size > 0) ∨ (res.1.size = 0 ∧ res.2 = 0) := by
  induction xs generalizing parts start with
  | nil => simpa [List.forIn_nil, pure, Pure.pure] using hinv
  | cons x xs ih =>
    have hxpos : 0 < x := hpos x (List.Mem.head xs)
    have hxlt : x < s.size := hle x (List.Mem.head xs)
    have hpos' : ∀ i ∈ xs, 0 < i := fun i hi => hpos i (List.Mem.tail x hi)
    have hle' : ∀ i ∈ xs, i < s.size := fun i hi => hle i (List.Mem.tail x hi)
    simp only [List.forIn_cons, Bind.bind]
    by_cases h47 : (s[x]! == 47) = true
    · simp only [h47, ↓reduceIte]
      apply ih hpos' hle' (parts.push (s.extract start x)) (x + 1)
      left
      rcases hinv with ⟨hsz, hp0⟩ | ⟨hsz0, hst0⟩
      · refine ⟨by simp, ?_⟩
        have hlt1 : 0 < (parts.push (s.extract start x)).size := by simp
        rw [getElem!_pos (parts.push (s.extract start x)) 0 hlt1]
        rw [Array.getElem_push_lt hsz]
        rw [← getElem!_pos parts 0 hsz]
        exact hp0
      · have hpe : parts = #[] := Array.eq_empty_of_size_eq_zero hsz0
        subst hpe; subst hst0
        refine ⟨by simp, ?_⟩
        show (s.extract 0 x).size > 0
        rw [ByteArray.size_extract]; omega
    · simp only [h47]
      exact ih hpos' hle' parts start hinv

private theorem ite_eq_true_val {b : Bool} {α : Type _} {a c : α} (hb : b = true) :
    (if b = true then a else c) = a := by
  rw [hb]; rfl

/-- **Universal leading-slash precondition on `multiaddrCheck`**:
ANY non-empty `ByteArray` whose first byte is not `'/'` (`47`) is rejected by `multiaddrCheck`
regardless of `requireAnemo`. -/
theorem multiaddrCheck_no_leading_slash (s : ByteArray) (requireAnemo : Bool)
    (hsz : s.size > 0) (hne : s[0]! ≠ 47) :
    multiaddrCheck s requireAnemo = false := by
  have hsplit :
      let parts :=
        (forIn (m := Id) ([0:s.size] : Std.Legacy.Range) ((#[] : Array ByteArray), (0 : Nat)) fun i st =>
          if (s[i]! == 47) = true then ForInStep.yield (st.1.push (s.extract st.2 i), i + 1)
          else ForInStep.yield st) |> (fun st => st.1.push (s.extract st.2 s.size))
      parts.size > 0 ∧ parts[0]!.size > 0 := by
    dsimp only []
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hlen : ([0:s.size] : Std.Legacy.Range).size = s.size := by simp [Std.Legacy.Range.size]
    have hst : ([0:s.size] : Std.Legacy.Range).start = 0 := rfl
    have hstep : ([0:s.size] : Std.Legacy.Range).step = 1 := rfl
    rw [hst, hlen, hstep]
    obtain ⟨m, hm⟩ : ∃ m, s.size = m + 1 := ⟨s.size - 1, by omega⟩
    rw [hm, List.range'_succ]
    simp only [List.forIn_cons, Bind.bind]
    have hneq47 : (s[0]! == 47) = false := beq_false_of_ne hne
    simp only [hneq47, Bool.false_eq_true, ↓reduceIte]
    have hpos : ∀ i ∈ List.range' (0 + 1) m 1, 0 < i := by
      intro i hi; rw [List.mem_range'] at hi; omega
    have hle : ∀ i ∈ List.range' (0 + 1) m 1, i < s.size := by
      intro i hi; rw [List.mem_range'] at hi; omega
    have hinv := splitSlash_loop_inv s (List.range' (0 + 1) m 1) hpos hle #[] 0 (Or.inr ⟨rfl, rfl⟩)
    let res := forIn (m := Id) (List.range' (0 + 1) m 1) ((#[] : Array ByteArray), (0 : Nat)) fun i st =>
      if (s[i]! == 47) = true then ForInStep.yield (st.1.push (s.extract st.2 i), i + 1)
      else ForInStep.yield st
    change (res.1.push (s.extract res.2 (m + 1))).size > 0 ∧
           (res.1.push (s.extract res.2 (m + 1)))[0]!.size > 0
    refine ⟨by simp, ?_⟩
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt1 : 0 < (res.1.push (s.extract res.2 (m + 1))).size := by simp
      rw [getElem!_pos (res.1.push (s.extract res.2 (m + 1))) 0 hlt1]
      rw [Array.getElem_push_lt h1]
      rw [← getElem!_pos res.1 0 h1]
      exact h2
    · have hpe : res.1 = #[] := Array.eq_empty_of_size_eq_zero h1
      rw [hpe, h2]
      show (s.extract 0 (m + 1)).size > 0
      rw [← hm, ByteArray.size_extract]; omega
  have hcond :
      let parts :=
        (forIn (m := Id) ([0:s.size] : Std.Legacy.Range) ((#[] : Array ByteArray), (0 : Nat)) fun i st =>
          if (s[i]! == 47) = true then ForInStep.yield (st.1.push (s.extract st.2 i), i + 1)
          else ForInStep.yield st) |> (fun st => st.1.push (s.extract st.2 s.size))
      (parts.size == 0 || parts[0]!.size != 0) = true := by
    have h2 := hsplit.2
    dsimp only [] at h2 ⊢
    simp only [Bool.or_eq_true, bne_iff_ne]
    right; exact Nat.ne_of_gt h2
  unfold multiaddrCheck
  dsimp only [Id.run]
  exact ite_eq_true_val (hb := hcond)

theorem multiaddrCheck_bare_ip4_rejected (requireAnemo : Bool) :
    multiaddrCheck "ip4/127.0.0.1/udp/8080".toUTF8 requireAnemo = false :=
  multiaddrCheck_no_leading_slash _ requireAnemo (by decide) (by decide)

theorem multiaddrCheck_bare_dns_rejected (requireAnemo : Bool) :
    multiaddrCheck "dns/validator.sui.io/udp/8080".toUTF8 requireAnemo = false :=
  multiaddrCheck_no_leading_slash _ requireAnemo (by decide) (by decide)

theorem multiaddrCheck_leading_space_rejected (requireAnemo : Bool) :
    multiaddrCheck " /ip4/127.0.0.1/udp/8080".toUTF8 requireAnemo = false :=
  multiaddrCheck_no_leading_slash _ requireAnemo (by decide) (by decide)

theorem multiaddrCheck_nul_prefix_rejected (rest : ByteArray) (requireAnemo : Bool) :
    multiaddrCheck (ByteArray.mk #[0] ++ rest) requireAnemo = false := by
  apply multiaddrCheck_no_leading_slash
  · rw [ByteArray.size_append]; show 1 + rest.size > 0; omega
  · have hlt : 0 < (ByteArray.mk #[0] ++ rest).size := by
      rw [ByteArray.size_append]; show 0 < 1 + rest.size; omega
    rw [getElem!_pos _ 0 hlt, ByteArray.getElem_append_left (by show 0 < 1; omega)]
    show (0 : UInt8) ≠ 47
    decide

-- ============================================================================
-- Section 5: `Move.NativeValidator` — `validateMetadataBcs` Preconditions
-- ============================================================================

/-- **Universal minimum-length BCS precondition on `validateMetadataBcs`**:
Any `bytes` shorter than 32 bytes (a Sui address) is immediately rejected as `99` (`MALFORMED`). -/
theorem validateMetadataBcs_short_bytes (bytes : ByteArray) (metadataV2 : Bool)
    (h : bytes.size < 32) :
    validateMetadataBcs bytes metadataV2 = 99 := by
  have hlt : decide (bytes.size < 32) = true := decide_eq_true h
  unfold validateMetadataBcs
  dsimp only [Id.run]
  conv => lhs; arg 2; whnf
  rw [bool_rec_true_val (hb := hlt)]
  rfl

theorem validateMetadataBcs_empty (metadataV2 : Bool) :
    validateMetadataBcs ByteArray.empty metadataV2 = 99 :=
  validateMetadataBcs_short_bytes ByteArray.empty metadataV2 (by decide)

theorem validateMetadataBcs_31_bytes_malformed (bytes : ByteArray) (metadataV2 : Bool)
    (h : bytes.size = 31) :
    validateMetadataBcs bytes metadataV2 = 99 :=
  validateMetadataBcs_short_bytes bytes metadataV2 (by omega)

theorem validateMetadataBcs_short_version_independent (bytes : ByteArray) (h : bytes.size < 32) :
    validateMetadataBcs bytes false = validateMetadataBcs bytes true := by
  rw [validateMetadataBcs_short_bytes bytes false h,
      validateMetadataBcs_short_bytes bytes true h]

private def ValidValRc (rc : Nat) : Prop := rc ≤ 7 ∨ rc = 99 ∨ rc = 100

private theorem valid_rc_ite {c : Prop} [Decidable c] {a b : Id Nat}
    (ha : ValidValRc a) (hb : ValidValRc b) :
    ValidValRc (if c then a else b) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ha
  · exact hb

/-- **Complete return-code domain invariant of `validateMetadataBcs`**:
For ALL inputs `(bytes, metadataV2)`, `validateMetadataBcs` only ever returns an abort code
in `0..7` (`E_METADATA_*`), `99` (`MALFORMED`), or `100` (`OK`). -/
theorem validateMetadataBcs_return_code_domain (bytes : ByteArray) (metadataV2 : Bool) :
    let rc := validateMetadataBcs bytes metadataV2
    rc ≤ 7 ∨ rc = 99 ∨ rc = 100 := by
  change ValidValRc (validateMetadataBcs bytes metadataV2)
  unfold validateMetadataBcs
  change ValidValRc (Id.run _)
  rw [show ∀ x : Id Nat, ValidValRc (Id.run x) ↔ ValidValRc x from fun _ => Iff.rfl]
  extract_lets _ _ jp_end jp1
  have h_end : ∀ r, ValidValRc (jp_end r) := fun _ => Or.inr (Or.inr rfl)
  clear_value jp_end
  have hjp1 : ∀ r m, ValidValRc (jp1 r m) := by
    intro _ m
    dsimp (config := { zeta := false, zetaHave := false }) only [jp1]
    extract_lets nextPkOpt nextPopOpt jp10 jp9 jp8 jp7 jp6 jp5 jp4 jp2
    clear_value nextPkOpt nextPopOpt
    have hjp10 : ∀ r, ValidValRc (jp10 r) := by
      intro _; dsimp (config := { zeta := false, zetaHave := false }) only [jp10]
      split
      · exact valid_rc_ite (Or.inl (by decide)) (h_end ())
      · exact h_end ()
    clear_value jp10
    have hjp9 : ∀ r, ValidValRc (jp9 r) := by
      intro _; dsimp (config := { zeta := false, zetaHave := false }) only [jp9]
      split
      · exact valid_rc_ite (Or.inl (by decide)) (hjp10 ())
      · exact hjp10 ()
    clear_value jp9
    have hjp8 : ∀ r, ValidValRc (jp8 r) := by
      intro _; dsimp (config := { zeta := false, zetaHave := false }) only [jp8]
      split
      · exact valid_rc_ite (Or.inl (by decide)) (hjp9 ())
      · exact hjp9 ()
    clear_value jp8
    have hjp7 : ∀ r, ValidValRc (jp7 r) := by
      intro _; dsimp (config := { zeta := false, zetaHave := false }) only [jp7]
      split
      · exact valid_rc_ite (Or.inl (by decide)) (hjp8 ())
      · exact hjp8 ()
    clear_value jp7
    have hjp6 : ∀ r, ValidValRc (jp6 r) := by
      intro _; dsimp (config := { zeta := false, zetaHave := false }) only [jp6]
      apply valid_rc_ite
      · split
        · exact valid_rc_ite (Or.inl (by decide)) (hjp7 ())
        · exact hjp7 ()
      · split
        · exact valid_rc_ite (Or.inl (by decide)) (hjp7 ())
        · exact valid_rc_ite (Or.inl (by decide)) (hjp7 ())
        · exact valid_rc_ite (Or.inl (by decide)) (hjp7 ())
        · exact hjp7 ()
    clear_value jp6
    have hjp5 : ∀ r, ValidValRc (jp5 r) := by
      intro _; dsimp (config := { zeta := false, zetaHave := false }) only [jp5]
      split
      · exact valid_rc_ite (Or.inl (by decide)) (hjp6 ())
      · exact hjp6 ()
    clear_value jp5
    have hjp4 : ∀ r, ValidValRc (jp4 r) := by
      intro _; dsimp (config := { zeta := false, zetaHave := false }) only [jp4]
      split
      · exact valid_rc_ite (Or.inl (by decide)) (hjp5 ())
      · exact hjp5 ()
    clear_value jp4
    have hjp2 : ∀ r pk, ValidValRc (jp2 r pk) := by
      intro _ pk
      dsimp (config := { zeta := false, zetaHave := false }) only [jp2]
      extract_lets jp3
      have hjp3 : ∀ r pop, ValidValRc (jp3 r pop) := by
        intro _ pop
        dsimp (config := { zeta := false, zetaHave := false }) only [jp3]
        repeat (apply valid_rc_ite; · exact Or.inl (by decide))
        cases nextPkOpt with
        | none => exact hjp4 ()
        | some npk =>
          cases nextPopOpt with
          | none => dsimp only []; exact Or.inl (by decide)
          | some np => dsimp only []; exact valid_rc_ite (Or.inl (by decide)) (hjp4 ())
      clear_value jp3
      split
      · exact Or.inl (by decide)
      · exact hjp3 () _
    clear_value jp2
    split
    · exact Or.inl (by decide)
    · exact hjp2 () _
  clear_value jp1
  split
  · exact Or.inr (Or.inl rfl)
  · exact hjp1 () _

theorem validateMetadataBcs_upper_bound (bytes : ByteArray) (metadataV2 : Bool) :
    validateMetadataBcs bytes metadataV2 ≤ 100 := by
  rcases validateMetadataBcs_return_code_domain bytes metadataV2 with h | h | h <;> omega

theorem validateMetadataBcs_no_gap_codes (bytes : ByteArray) (metadataV2 : Bool) :
    ¬(8 ≤ validateMetadataBcs bytes metadataV2 ∧ validateMetadataBcs bytes metadataV2 ≤ 98) := by
  rcases validateMetadataBcs_return_code_domain bytes metadataV2 with h | h | h <;> omega

end Proofs.Move.NativeNitroValidator
