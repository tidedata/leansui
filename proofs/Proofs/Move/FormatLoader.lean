import Proofs.Prelude
import Move.Format
import Move.Loader

/-!
# Formal Verification of `Move.Format` and `Move.Loader`

Pure Lean 4 kernel-checked proofs (zero `sorry`, zero custom `axiom`, zero `native_decide`)
covering:
1. `Move.Format`:
   - Binary magic header enforcement (`0xA11CEB0B` publishable / `0xDEADC0DE` unpublishable),
     short-buffer & bad-magic rejection, version range and `SUI_FLAVOR` enforcement,
     `encodeVersion` bit-packing round-trip, and `serialize` version bounds.
   - `TableType.isValid` and `Opcode` classification invariants (validity, branch disjointness,
     offset-to-branch implication, deprecated-global classification).
   - `AbilitySet` Boolean lattice & partial-order laws, 4-bit semantic characterization,
     `requiredBy` ability propagation (`Key` requires `Store`), and Move preset invariants.
   - `TokenNode.beq` / `tokenEql` exact equality decision, token predicate disjointness,
     `checkBounds` enforcement (`NO_MODULE_HANDLES`), `deserialize` decomposition, error-trail
     capacity bounds (`≤ 8`), and identifier validation rejections.
2. `Move.Loader`:
   - `Fast.sameAt` and `bytesEq` exact soundness & completeness (`bytesEq a b = true ↔ a = b`).
   - `tokenPrimRTTag` injectivity, `rtVecKind` specialization table, `rtStripRef` / `rtElemType`.
   - `instantiateToken` & `instantiateAll` (primitives, type-param OOB rejection, exact
     substitution, datatype resolution, array-length preservation).
   - `expectNoVerificationErrors` exact status remapping & idempotence, `Loader.init` invariants,
     `findValidPackageId` soundness, `resolveDatatypeHandle` / `resolveCall` cached fast paths,
     `resolveFunction` linkage check, `addPackage` idempotence, `checkLinkage` on empty linkage,
     `jitTypesOk` on empty module, `encodeTypeTagBcs` primitive injectivity, and
     `loadPackagesBin` header/magic enforcement.
-/

namespace Proofs.Move.FormatLoader

open Move.Format
open Move.Loader
open Move.Value

-- ============================================================================
-- Section 0: Generic `forIn` Loop Induction Helpers (over `List` & `Range`)
-- ============================================================================

private theorem range_size_zero (n : Nat) : ([0:n] : Std.Legacy.Range).size = n := by
  simp [Std.Legacy.Range.size]

private theorem range_start_zero (n : Nat) : ([0:n] : Std.Legacy.Range).start = 0 := rfl

private theorem range_step_zero (n : Nat) : ([0:n] : Std.Legacy.Range).step = 1 := rfl

private theorem list_forIn_early_false {α : Type} (xs : List α) (P : α → Bool) :
    (forIn (m := Id) xs ((none : Option Bool), ()) fun a _ =>
      if P a = true then ForInStep.done (some false, ()) else ForInStep.yield (none, ())) = (none, ()) ↔
    ∀ a ∈ xs, P a = false := by
  induction xs with
  | nil => simp [pure]
  | cons x tl ih =>
    simp only [List.forIn_cons, bind]
    by_cases h : P x = true
    · simp only [h, ↓reduceIte, pure]
      constructor
      · intro heq; cases heq
      · intro hall
        have := hall x List.mem_cons_self
        rw [h] at this; cases this
    · have hfalse : P x = false := Bool.eq_false_iff.mpr h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun htl => ⟨trivial, ih.mp htl⟩, fun ⟨_, htl⟩ => ih.mpr htl⟩

private theorem list_forIn_early_false_only_false {α : Type} (xs : List α) (P : α → Bool) (v : Bool)
    (h : (forIn (m := Id) xs ((none : Option Bool), ()) fun a _ =>
      if P a = true then ForInStep.done (some false, ()) else ForInStep.yield (none, ())) = (some v, ())) :
    v = false := by
  induction xs with
  | nil => simp only [List.forIn_nil, pure] at h; cases h
  | cons x tl ih =>
    simp only [List.forIn_cons, bind] at h
    by_cases hx : P x = true
    · simp only [hx, ↓reduceIte, pure] at h
      cases h; rfl
    · simp only [hx] at h
      exact ih h

private theorem list_forIn_push_array {α β : Type} (xs : List α) (acc : Array β) (f : α → β) :
    (forIn (m := Id) xs acc fun a s => ForInStep.yield (s.push (f a))) =
    acc ++ (xs.map f).toArray := by
  induction xs generalizing acc with
  | nil => simp [pure]
  | cons x tl ih =>
    simp only [List.forIn_cons, bind, List.map_cons]
    rw [ih (acc.push (f x))]
    apply Array.ext'
    simp [Array.toList_append]

private theorem list_forIn_opt_size {α β : Type} (xs : List α) (acc : Array β) (f : α → Option β)
    (res : Array β)
    (h : (forIn (m := Id) xs ((none : Option (Option (Array β))), acc) fun a st =>
      match f a with
      | some b => ForInStep.yield (none, st.2.push b)
      | none => ForInStep.done (some none, st.2)) = (none, res)) :
    res.size = acc.size + xs.length := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.forIn_nil, pure] at h
    cases h; simp
  | cons x tl ih =>
    simp only [List.forIn_cons, bind] at h
    cases hx : f x with
    | none => simp only [hx, pure] at h; cases h
    | some b =>
      simp only [hx] at h
      have hlen := ih (acc.push b) h
      rw [Array.size_push] at hlen
      simp only [List.length_cons]
      omega

private theorem list_forIn_opt_only_none {α β : Type} (xs : List α) (acc : Array β) (f : α → Option β)
    (opt : Option (Array β)) (snd : Array β)
    (h : (forIn (m := Id) xs ((none : Option (Option (Array β))), acc) fun a st =>
      match f a with
      | some b => ForInStep.yield (none, st.2.push b)
      | none => ForInStep.done (some none, st.2)) = (some opt, snd)) :
    opt = none := by
  induction xs generalizing acc with
  | nil => simp only [List.forIn_nil, pure] at h; cases h
  | cons x tl ih =>
    simp only [List.forIn_cons, bind] at h
    cases hx : f x with
    | none => simp only [hx, pure] at h; cases h; rfl
    | some b => simp only [hx] at h; exact ih (acc.push b) h

-- ============================================================================
-- Section 1: `Move.Format` — Magic Header, Version & Flavor Enforcement
-- ============================================================================

/-- Versions `≤ 6` are encoded without a Sui flavor prefix. -/
theorem encodeVersion_le_v6 (v : Nat) (h : v ≤ VERSION_6) :
    encodeVersion v = v := by
  unfold encodeVersion
  simp [h]

/-- Versions `≥ 7` (and `< 2^24`) embed `SUI_FLAVOR` in bits `24..31` and round-trip
both version and flavor exactly as decoded by `deserializeNoCheckBounds`. -/
theorem encodeVersion_ge_v7_roundtrip (v : Nat) (hge : VERSION_7 ≤ v) (hlt : v < 2 ^ 24) :
    encodeVersion v > VERSION_6 ∧
    (encodeVersion v &&& 0x00FFFFFF) = v ∧
    (encodeVersion v >>> 24) = SUI_FLAVOR := by
  unfold encodeVersion VERSION_6 VERSION_7 SUI_FLAVOR at *
  have hnot : ¬ v ≤ 6 := by omega
  simp only [hnot, ↓reduceIte]
  have hsh : 5 <<< 24 = 5 * 2 ^ 24 := Nat.shiftLeft_eq 5 24
  have hor_eq : (5 <<< 24) ||| v = 5 * 2 ^ 24 + v := by
    rw [hsh, Nat.or_comm]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases hi : i < 24
    · have h0 : (5 * 2 ^ 24).testBit i = false := by
        rw [Nat.testBit_mul_two_pow]; simp [Nat.not_le.mpr hi]
      rw [h0, Bool.or_false]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ 24 = 2 ^ i * 2 ^ (24 - i) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
      have hmul : 5 * 2 ^ 24 = (5 * 2 ^ (24 - i)) * 2 ^ i := by
        rw [hpow, Nat.mul_assoc, Nat.mul_comm (2 ^ i), ← Nat.mul_assoc]
      rw [Nat.add_comm, hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      have h2 : 2 ^ (24 - i) = 2 * 2 ^ (24 - i - 1) := by
        have hsub : 24 - i = (24 - i - 1) + 1 := by omega
        conv => lhs; rw [hsub, Nat.pow_succ, Nat.mul_comm]
      have heven : (5 * 2 ^ (24 - i)) % 2 = 0 := by
        rw [h2, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_mod_right]
      have hmod : (v / 2 ^ i + 5 * 2 ^ (24 - i)) % 2 = (v / 2 ^ i) % 2 := by
        rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
      have h1 : ∀ x : Nat, (1 &&& x) = x % 2 := fun x => by rw [Nat.and_comm, Nat.and_one_is_mod]
      rw [h1, h1, hmod]
    · have hle : 24 ≤ i := Nat.le_of_not_lt hi
      have h0 : v.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hle))
      rw [h0, Bool.false_or]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ i = 2 ^ 24 * 2 ^ (i - 24) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hle]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_comm]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos 24), Nat.div_eq_of_lt hlt, Nat.zero_add]
  refine ⟨by rw [hor_eq]; omega, ?_, ?_⟩
  · rw [hor_eq]
    have hmask : 0x00FFFFFF = 2 ^ 24 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [hor_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm 5 (2 ^ 24),
        Nat.mul_add_div (Nat.two_pow_pos 24), Nat.div_eq_of_lt hlt, Nat.add_zero]

/-- Any binary shorter than 4 bytes is rejected with `BAD_MAGIC`. -/
theorem deserializeNoCheckBounds_short_bad_magic (bin : ByteArray) (cfg : BinaryConfig)
    (h : bin.size < 4) :
    deserializeNoCheckBounds bin cfg = .err (PartialVmError.mkMajor StatusCode.BAD_MAGIC) := by
  unfold deserializeNoCheckBounds
  simp only [Id.run, pure, h, ↓reduceIte]

/-- Any binary whose 4-byte magic matches neither `0xA11CEB0B` nor `0xDEADC0DE` is rejected with `BAD_MAGIC`. -/
theorem deserializeNoCheckBounds_bad_magic (bin : ByteArray) (cfg : BinaryConfig)
    (hsz : ¬ bin.size < 4)
    (hnot_pub : ¬ (bin[0]!.toNat = 0xA1 ∧ bin[1]!.toNat = 0x1C ∧ bin[2]!.toNat = 0xEB ∧ bin[3]!.toNat = 0x0B))
    (hnot_unpub : ¬ (bin[0]!.toNat = 0xDE ∧ bin[1]!.toNat = 0xAD ∧ bin[2]!.toNat = 0xC0 ∧ bin[3]!.toNat = 0xDE)) :
    deserializeNoCheckBounds bin cfg = .err (PartialVmError.mkMajor StatusCode.BAD_MAGIC) := by
  unfold deserializeNoCheckBounds
  have hp : (bin[0]!.toNat == 0xA1 && bin[1]!.toNat == 0x1C && bin[2]!.toNat == 0xEB && bin[3]!.toNat == 0x0B) = false := by
    cases h : (bin[0]!.toNat == 0xA1 && bin[1]!.toNat == 0x1C && bin[2]!.toNat == 0xEB && bin[3]!.toNat == 0x0B)
    · rfl
    · exfalso; apply hnot_pub
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hu : (bin[0]!.toNat == 0xDE && bin[1]!.toNat == 0xAD && bin[2]!.toNat == 0xC0 && bin[3]!.toNat == 0xDE) = false := by
    cases h : (bin[0]!.toNat == 0xDE && bin[1]!.toNat == 0xAD && bin[2]!.toNat == 0xC0 && bin[3]!.toNat == 0xDE)
    · rfl
    · exfalso; apply hnot_unpub
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  simp only [Id.run, pure, hsz, hp, hu, Bool.false_eq_true, ↓reduceIte]

/-- Unpublishable magic (`0xDEADC0DE`) is rejected with `BAD_MAGIC` when `cfg.allowUnpublishable = false`. -/
theorem deserializeNoCheckBounds_unpublishable_rejected (bin : ByteArray) (cfg : BinaryConfig)
    (hsz : ¬ bin.size < 4)
    (h0 : bin[0]!.toNat = 0xDE) (h1 : bin[1]!.toNat = 0xAD)
    (h2 : bin[2]!.toNat = 0xC0) (h3 : bin[3]!.toNat = 0xDE)
    (hdis : cfg.allowUnpublishable = false) :
    deserializeNoCheckBounds bin cfg = .err (PartialVmError.mkMajor StatusCode.BAD_MAGIC) := by
  unfold deserializeNoCheckBounds
  simp only [Id.run, pure, hsz, h0, h1, h2, h3, hdis,
             show ((0xDE : Nat) == 0xA1) = false by decide,
             beq_self_eq_true, Bool.false_and, Bool.and_true, Bool.not_false,
             Bool.false_eq_true, ↓reduceIte]

/-- Valid Move magic followed by fewer than 4 version bytes (`4 ≤ size < 8`) is rejected with `MALFORMED`. -/
theorem deserializeNoCheckBounds_truncated_version (bin : ByteArray) (cfg : BinaryConfig)
    (h4 : ¬ bin.size < 4) (h8 : bin.size < 8)
    (h0 : bin[0]!.toNat = 0xA1) (h1 : bin[1]!.toNat = 0x1C)
    (h2 : bin[2]!.toNat = 0xEB) (h3 : bin[3]!.toNat = 0x0B) :
    deserializeNoCheckBounds bin cfg = .err (PartialVmError.mkMajor StatusCode.MALFORMED) := by
  unfold deserializeNoCheckBounds
  simp only [Id.run, pure, h4, h8, h0, h1, h2, h3, beq_self_eq_true, Bool.and_true, ↓reduceIte]

/-- Little-endian 32-bit version word at byte offset 4 of a Move binary header. -/
def headerVersionWord (bin : ByteArray) : Nat :=
  (bin[4]!.toUInt64 ||| (bin[5]!.toUInt64 <<< 8) |||
   (bin[6]!.toUInt64 <<< 16) ||| (bin[7]!.toUInt64 <<< 24)).toNat

/-- For any binary with `≥ 8` bytes, `headerVersionWord` equals `(Fast.le32 bin 4).toNat`. -/
theorem headerVersionWord_eq_le32 (bin : ByteArray) (h8 : 8 ≤ bin.size) :
    headerVersionWord bin = (Fast.le32 bin 4).toNat := by
  unfold headerVersionWord Fast.le32 Fast.byte
  have h4 : 4 < bin.size := by omega
  have h5 : 4 + 1 < bin.size := by omega
  have h6 : 4 + 2 < bin.size := by omega
  have h7 : 4 + 3 < bin.size := by omega
  simp only [h4, h5, h6, h7, ↓reduceIte]

/-- Out-of-range binary version is rejected with `UNKNOWN_VERSION`. -/
theorem deserializeNoCheckBounds_version_oob (bin : ByteArray) (cfg : BinaryConfig)
    (h8 : ¬ bin.size < 8)
    (h0 : bin[0]!.toNat = 0xA1) (h1 : bin[1]!.toNat = 0x1C)
    (h2 : bin[2]!.toNat = 0xEB) (h3 : bin[3]!.toNat = 0x0B)
    (hoob :
      let flavored := headerVersionWord bin
      let version := if flavored <= VERSION_6 then flavored else flavored &&& 0x00FFFFFF
      let maxAllowed := if cfg.maxBinaryFormatVersion < VERSION_MAX then cfg.maxBinaryFormatVersion else VERSION_MAX
      version < cfg.minBinaryFormatVersion ∨ version > maxAllowed) :
    deserializeNoCheckBounds bin cfg = .err (PartialVmError.mkMajor StatusCode.UNKNOWN_VERSION) := by
  have h4 : ¬ bin.size < 4 := by omega
  unfold deserializeNoCheckBounds
  simp only [Id.run, pure, h4, h8, h0, h1, h2, h3, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  have hcond :
      (let flavored := headerVersionWord bin
       let version := if flavored <= VERSION_6 then flavored else flavored &&& 0x00FFFFFF
       let maxAllowed := if cfg.maxBinaryFormatVersion < VERSION_MAX then cfg.maxBinaryFormatVersion else VERSION_MAX
       decide (version < cfg.minBinaryFormatVersion) || decide (version > maxAllowed)) = true := by
    dsimp only [] at hoob ⊢
    rcases hoob with h | h
    · rw [decide_eq_true h, Bool.true_or]
    · rw [decide_eq_true h, Bool.or_true]
  dsimp only [headerVersionWord] at hcond
  change (if (let flavored := (bin[4]!.toUInt64 ||| (bin[5]!.toUInt64 <<< 8) |||
                (bin[6]!.toUInt64 <<< 16) ||| (bin[7]!.toUInt64 <<< 24)).toNat
              let version := if flavored <= VERSION_6 then flavored else flavored &&& 0x00FFFFFF
              let maxAllowed := if cfg.maxBinaryFormatVersion < VERSION_MAX then cfg.maxBinaryFormatVersion else VERSION_MAX
              decide (version < cfg.minBinaryFormatVersion) || decide (version > maxAllowed)) = true
          then _ else _) = _
  simp only [hcond, ↓reduceIte]

/-- Version ≥ 7 without `SUI_FLAVOR` in bits `24..31` is rejected with `UNKNOWN_VERSION`. -/
theorem deserializeNoCheckBounds_v7_bad_flavor (bin : ByteArray) (cfg : BinaryConfig)
    (h8 : ¬ bin.size < 8)
    (h0 : bin[0]!.toNat = 0xA1) (h1 : bin[1]!.toNat = 0x1C)
    (h2 : bin[2]!.toNat = 0xEB) (h3 : bin[3]!.toNat = 0x0B)
    (hv7 :
      let flavored := headerVersionWord bin
      let version := if flavored <= VERSION_6 then flavored else flavored &&& 0x00FFFFFF
      version ≥ VERSION_7 ∧ (flavored ≤ VERSION_6 ∨ flavored >>> 24 ≠ SUI_FLAVOR)) :
    deserializeNoCheckBounds bin cfg = .err (PartialVmError.mkMajor StatusCode.UNKNOWN_VERSION) := by
  have h4 : ¬ bin.size < 4 := by omega
  unfold deserializeNoCheckBounds
  simp only [Id.run, pure, h4, h8, h0, h1, h2, h3, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  let flavored := headerVersionWord bin
  let version := if flavored <= VERSION_6 then flavored else flavored &&& 0x00FFFFFF
  let maxAllowed := if cfg.maxBinaryFormatVersion < VERSION_MAX then cfg.maxBinaryFormatVersion else VERSION_MAX
  by_cases hoob : (decide (version < cfg.minBinaryFormatVersion) || decide (version > maxAllowed)) = true
  · change (if (decide (version < cfg.minBinaryFormatVersion) || decide (version > maxAllowed)) = true then _ else _) = _
    simp only [hoob, ↓reduceIte]
  · change (if (decide (version < cfg.minBinaryFormatVersion) || decide (version > maxAllowed)) = true
      then _
      else if (decide (version ≥ VERSION_7) && (!decide (flavored > VERSION_6) || (flavored >>> 24 != SUI_FLAVOR))) = true
      then _ else _) = _
    simp only [hoob, Bool.false_eq_true, ↓reduceIte]
    have hcond : (decide (version ≥ VERSION_7) && (!decide (flavored > VERSION_6) || (flavored >>> 24 != SUI_FLAVOR))) = true := by
      dsimp only [flavored, version] at hv7 ⊢
      rw [decide_eq_true hv7.1, Bool.true_and]
      rcases hv7.2 with hle | hne
      · have : decide (headerVersionWord bin > VERSION_6) = false := decide_eq_false (by omega)
        rw [this]; rfl
      · have : (headerVersionWord bin >>> 24 != SUI_FLAVOR) = true := bne_iff_ne.mpr hne
        rw [this, Bool.or_true]
    simp only [hcond, ↓reduceIte]

/-- Exact characterization of `deserialize` success: both decoding and full bounds checking succeed. -/
theorem deserialize_ok_iff (bytes : ByteArray) (cfg : BinaryConfig) (m : CompiledModule) :
    deserialize bytes cfg = .ok m ↔
    deserializeNoCheckBounds bytes cfg = .ok m ∧ checkBounds m cfg.deprecateGlobalStorageOps = none := by
  unfold deserialize
  cases h1 : deserializeNoCheckBounds bytes cfg with
  | err e => simp
  | ok m' =>
    dsimp only []
    cases h2 : checkBounds m' cfg.deprecateGlobalStorageOps with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hok hnone
      cases hok
      rw [h2] at hnone; cases hnone
    | none =>
      simp only [DeserializeResult.ok.injEq]
      constructor
      · intro heq; subst heq; exact ⟨rfl, h2⟩
      · rintro ⟨heq, _⟩; exact heq

/-- Full `deserialize` rejects any input shorter than 4 bytes with `BAD_MAGIC`. -/
theorem deserialize_short_bad_magic (bytes : ByteArray) (cfg : BinaryConfig) (h : bytes.size < 4) :
    deserialize bytes cfg = .err (PartialVmError.mkMajor StatusCode.BAD_MAGIC) := by
  unfold deserialize
  rw [deserializeNoCheckBounds_short_bad_magic bytes cfg h]

/-- `serialize` rejects every version outside `[VERSION_MIN, VERSION_MAX]`. -/
theorem serialize_rejects_invalid_version (m : CompiledModule) (version : Nat)
    (h : version < VERSION_MIN ∨ version > VERSION_MAX) :
    serialize m version = .err := by
  unfold serialize
  have hcond : (decide (version < VERSION_MIN) || decide (version > VERSION_MAX)) = true := by
    rcases h with h1 | h2
    · rw [decide_eq_true h1, Bool.true_or]
    · rw [decide_eq_true h2, Bool.or_true]
  simp only [Id.run, pure, hcond, ↓reduceIte]

-- ============================================================================
-- Section 2: `Move.Format` — Table Types, Opcodes, Abilities, Tokens & Bounds
-- ============================================================================

/-- Exact valid table-type range: `1..8` and `10..20` (excluding `0`, `9`, and `≥ 21`). -/
theorem TableType.isValid_spec (t : TableType) :
    TableType.isValid t = true ↔ (1 ≤ t ∧ t ≤ 8) ∨ (10 ≤ t ∧ t ≤ 20) := by
  unfold TableType.isValid
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- Exact valid opcode range: `0x01..0x56`. -/
theorem Opcode.isValid_spec (op : Opcode) :
    Opcode.isValid op = true ↔ 1 ≤ op ∧ op ≤ 0x56 := by
  unfold Opcode.isValid
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Conditional and unconditional branch opcodes are strictly disjoint. -/
theorem Opcode.branch_disjoint (op : Opcode) :
    ¬ (Opcode.isConditionalBranch op = true ∧ Opcode.isUnconditionalBranch op = true) := by
  unfold Opcode.isConditionalBranch Opcode.isUnconditionalBranch
         Opcode.brTrue Opcode.brFalse Opcode.ret Opcode.abort Opcode.branch Opcode.variantSwitch
  simp only [Bool.or_eq_true, beq_iff_eq]
  have h : ∀ n : Nat, ¬ ((n = 3 ∨ n = 4) ∧ (((n = 2 ∨ n = 39) ∨ n = 5) ∨ n = 86)) := by intro n; omega
  exact h op

/-- Every bytecode opcode carrying a jump offset is a branch opcode. -/
theorem Opcode.hasOffset_implies_isBranch (op : Opcode) (h : Opcode.hasOffset op = true) :
    Opcode.isBranch op = true := by
  unfold Opcode.hasOffset Opcode.isBranch Opcode.isConditionalBranch Opcode.isUnconditionalBranch
         Opcode.brTrue Opcode.brFalse Opcode.ret Opcode.abort Opcode.branch Opcode.variantSwitch at *
  simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
  have hn : ∀ n : Nat, ((n = 3 ∨ n = 4) ∨ n = 5) →
      (n = 3 ∨ n = 4) ∨ (((n = 2 ∨ n = 39) ∨ n = 5) ∨ n = 86) := by intro n; omega
  exact hn op h

/-- Every branch opcode is a valid Move bytecode opcode. -/
theorem Opcode.isBranch_implies_isValid (op : Opcode) (h : Opcode.isBranch op = true) :
    Opcode.isValid op = true := by
  unfold Opcode.isBranch Opcode.isConditionalBranch Opcode.isUnconditionalBranch Opcode.isValid
         Opcode.brTrue Opcode.brFalse Opcode.ret Opcode.abort Opcode.branch Opcode.variantSwitch at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  have hn : ∀ n : Nat, ((n = 3 ∨ n = 4) ∨ (((n = 2 ∨ n = 39) ∨ n = 5) ∨ n = 86)) →
      n ≥ 1 ∧ n ≤ 86 := by intro n; omega
  exact hn op h

/-- Every deprecated global-storage opcode is a valid non-branch opcode. -/
theorem Opcode.deprecatedGlobal_valid_and_not_branch (op : Opcode)
    (h : Opcode.isDeprecatedGlobal op = true) :
    Opcode.isValid op = true ∧ Opcode.isBranch op = false := by
  unfold Opcode.isDeprecatedGlobal Opcode.isValid Opcode.isBranch
         Opcode.isConditionalBranch Opcode.isUnconditionalBranch
         Opcode.brTrue Opcode.brFalse Opcode.ret Opcode.abort Opcode.branch Opcode.variantSwitch at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : ∀ n : Nat, ((n ≥ 41 ∧ n ≤ 45) ∨ (n ≥ 59 ∧ n ≤ 63)) → n ≥ 1 ∧ n ≤ 86 := by intro n; omega
  have h2 : ∀ n : Nat, ((n ≥ 41 ∧ n ≤ 45) ∨ (n ≥ 59 ∧ n ≤ 63)) →
      ¬ ((n = 3 ∨ n = 4) ∨ (((n = 2 ∨ n = 39) ∨ n = 5) ∨ n = 86)) := by intro n; omega
  refine ⟨by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h1 op h, ?_⟩
  cases hb : ((op == 3 || op == 4) || (op == 2 || op == 39 || op == 5 || op == 86))
  · rfl
  · simp only [Bool.or_eq_true, beq_iff_eq] at hb
    exact absurd hb (h2 op h)

/-- `AbilitySet` union and intersection satisfy Boolean lattice commutativity, associativity, and idempotence. -/
theorem AbilitySet.lattice_laws (a b c : AbilitySet) :
    AbilitySet.unite a b = AbilitySet.unite b a ∧
    AbilitySet.unite (AbilitySet.unite a b) c = AbilitySet.unite a (AbilitySet.unite b c) ∧
    AbilitySet.unite a a = a ∧
    AbilitySet.unite a AbilitySet.empty = a ∧
    AbilitySet.intersect a b = AbilitySet.intersect b a ∧
    AbilitySet.intersect (AbilitySet.intersect a b) c = AbilitySet.intersect a (AbilitySet.intersect b c) ∧
    AbilitySet.intersect a a = a ∧
    AbilitySet.intersect a AbilitySet.empty = AbilitySet.empty := by
  unfold AbilitySet.unite AbilitySet.intersect AbilitySet.empty
  refine ⟨Nat.or_comm a b, Nat.or_assoc a b c, Nat.or_self a, Nat.or_zero a,
          Nat.and_comm a b, Nat.and_assoc a b c, Nat.and_self a, Nat.and_zero a⟩

/-- `AbilitySet.isSubset` is a partial order (reflexive, antisymmetric, transitive). -/
theorem AbilitySet.isSubset_partial_order (a b c : AbilitySet) :
    AbilitySet.isSubset a a = true ∧
    (AbilitySet.isSubset a b = true → AbilitySet.isSubset b a = true → a = b) ∧
    (AbilitySet.isSubset a b = true → AbilitySet.isSubset b c = true → AbilitySet.isSubset a c = true) := by
  unfold AbilitySet.isSubset
  simp only [beq_iff_eq]
  refine ⟨Nat.and_self a, ?_, ?_⟩
  · intro hab hba
    rw [← hab, Nat.and_comm, hba]
  · intro hab hbc
    calc a &&& c = (a &&& b) &&& c := by rw [hab]
      _ = a &&& (b &&& c) := Nat.and_assoc a b c
      _ = a &&& b := by rw [hbc]
      _ = a := hab

/-- Union is an upper bound and intersection is a lower bound under `AbilitySet.isSubset`. -/
theorem AbilitySet.isSubset_bounds (a b : AbilitySet) :
    AbilitySet.isSubset a (AbilitySet.unite a b) = true ∧
    AbilitySet.isSubset b (AbilitySet.unite a b) = true ∧
    AbilitySet.isSubset (AbilitySet.intersect a b) a = true ∧
    AbilitySet.isSubset (AbilitySet.intersect a b) b = true := by
  unfold AbilitySet.isSubset AbilitySet.unite AbilitySet.intersect
  simp only [beq_iff_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> simp
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_or]; cases b.testBit i <;> simp
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> simp
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> simp

/-- For every 4-bit Move ability set (`< 16`), `isSubset a b` holds iff every one of the
four Move abilities (`Copy`, `Drop`, `Store`, `Key`) present in `a` is also present in `b`. -/
theorem AbilitySet.isSubset_iff_abilities (a b : AbilitySet) (ha : a < 16) (hb : b < 16) :
    AbilitySet.isSubset a b = true ↔
    (AbilitySet.hasCopy a = true → AbilitySet.hasCopy b = true) ∧
    (AbilitySet.hasDrop a = true → AbilitySet.hasDrop b = true) ∧
    (AbilitySet.hasStore a = true → AbilitySet.hasStore b = true) ∧
    (AbilitySet.hasKey a = true → AbilitySet.hasKey b = true) := by
  have checkBit : ∀ (s : Nat) (k : Nat), ((s &&& (2 ^ k)) != 0) = s.testBit k := by
    intro s k
    have hpow : (2 ^ k).testBit k = true := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.two_pow_pos k)]
    cases ht : s.testBit k
    · have hz : s &&& (2 ^ k) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hj : j = k
        · subst hj; rw [ht]; rfl
        · rw [Nat.testBit_two_pow]; simp [Ne.symm hj]
      rw [hz]; rfl
    · have hne : s &&& (2 ^ k) ≠ 0 := by
        intro hz
        have := congrArg (fun n => n.testBit k) hz
        rw [Nat.testBit_and, ht, hpow, Nat.zero_testBit] at this
        cases this
      exact bne_iff_ne.mpr hne
  have hcA : AbilitySet.hasCopy a = a.testBit 0 := checkBit a 0
  have hdA : AbilitySet.hasDrop a = a.testBit 1 := checkBit a 1
  have hsA : AbilitySet.hasStore a = a.testBit 2 := checkBit a 2
  have hkA : AbilitySet.hasKey a = a.testBit 3 := checkBit a 3
  have hcB : AbilitySet.hasCopy b = b.testBit 0 := checkBit b 0
  have hdB : AbilitySet.hasDrop b = b.testBit 1 := checkBit b 1
  have hsB : AbilitySet.hasStore b = b.testBit 2 := checkBit b 2
  have hkB : AbilitySet.hasKey b = b.testBit 3 := checkBit b 3
  unfold AbilitySet.isSubset
  rw [beq_iff_eq, hcA, hdA, hsA, hkA, hcB, hdB, hsB, hkB]
  constructor
  · intro heq
    have hbit : ∀ i, a.testBit i = true → b.testBit i = true := by
      intro i hi
      have := congrArg (fun n => n.testBit i) heq
      rw [Nat.testBit_and, hi] at this
      simpa using this
    exact ⟨hbit 0, hbit 1, hbit 2, hbit 3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 4
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · cases ha0 : a.testBit 0
        · rfl
        · rw [h0 ha0]; rfl
      · cases ha1 : a.testBit 1
        · rfl
        · rw [h1 ha1]; rfl
      · cases ha2 : a.testBit 2
        · rfl
        · rw [h2 ha2]; rfl
      · cases ha3 : a.testBit 3
        · rfl
        · rw [h3 ha3]; rfl
    · have hle : 4 ≤ i := Nat.le_of_not_lt hi
      have hpow : 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) hle
      have ha0 : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow)
      have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)
      rw [ha0, hb0]; rfl

/-- Move ability requirement laws (`requiredBy`): `Store` is required by both `Store` and `Key`. -/
theorem AbilitySet.requiredBy_and_presets :
    AbilitySet.requiredBy AbilitySet.copyBit = AbilitySet.copyBit ∧
    AbilitySet.requiredBy AbilitySet.dropBit = AbilitySet.dropBit ∧
    AbilitySet.hasStore (AbilitySet.requiredBy AbilitySet.storeBit) = true ∧
    AbilitySet.hasKey (AbilitySet.requiredBy AbilitySet.storeBit) = true ∧
    AbilitySet.requiredBy AbilitySet.keyBit = AbilitySet.empty ∧
    AbilitySet.hasCopy AbilitySet.primitives = true ∧
    AbilitySet.hasDrop AbilitySet.primitives = true ∧
    AbilitySet.hasStore AbilitySet.primitives = true ∧
    AbilitySet.hasKey AbilitySet.primitives = false ∧
    AbilitySet.isSubset AbilitySet.primitives AbilitySet.all = true ∧
    AbilitySet.isSubset AbilitySet.references AbilitySet.primitives = true ∧
    AbilitySet.isSubset AbilitySet.signer AbilitySet.references = true := by
  decide

/-- `TokenNode.beq` decides structural equality on `TokenNode`. -/
theorem TokenNode.beq_iff (a b : TokenNode) :
    TokenNode.beq a b = true ↔ a = b := by
  cases a; cases b
  unfold TokenNode.beq
  simp only [Bool.and_eq_true, beq_iff_eq, TokenNode.mk.injEq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- `tokenEql` decides exact structural equality on `SignatureToken`. -/
theorem tokenEql_iff (a b : SignatureToken) :
    tokenEql a b = true ↔ a = b := by
  unfold tokenEql
  dsimp only [Id.run, pure, bind]
  by_cases hsz : a.size = b.size
  · have hne : (a.size != b.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, range_start_zero, range_step_zero]
    have hloop :
        (forIn (m := Id) (List.range' 0 a.size) ((none : Option Bool), ()) fun i _ =>
          if (!TokenNode.beq a[i]! b[i]!) = true then ForInStep.done (some false, ())
          else ForInStep.yield (none, ())) = (none, ()) ↔
        ∀ i, i < a.size → a[i]! = b[i]! := by
      rw [list_forIn_early_false]
      constructor
      · intro hall i hi
        have hmem : i ∈ List.range' 0 a.size := by
          rw [List.mem_range']; exact ⟨by omega, by omega, by simp⟩
        have hfb := hall i hmem
        have htb : TokenNode.beq a[i]! b[i]! = true := by
          cases h : TokenNode.beq a[i]! b[i]! <;> simp_all
        exact (TokenNode.beq_iff _ _).mp htb
      · intro hall i hmem
        rw [List.mem_range'] at hmem
        have heq := hall i (by omega)
        have htb := (TokenNode.beq_iff _ _).mpr heq
        simp [htb]
    constructor
    · intro hres
      have hnone :
          (forIn (m := Id) (List.range' 0 a.size) ((none : Option Bool), ()) fun i _ =>
            if (!TokenNode.beq a[i]! b[i]!) = true then ForInStep.done (some false, ())
            else ForInStep.yield (none, ())) = (none, ()) := by
        cases hf : (forIn (m := Id) (List.range' 0 a.size) ((none : Option Bool), ()) fun i _ =>
            if (!TokenNode.beq a[i]! b[i]!) = true then ForInStep.done (some false, ())
            else ForInStep.yield (none, ())) with
        | mk fst snd =>
          cases snd
          cases fst with
          | none => rfl
          | some v =>
            have hv := list_forIn_early_false_only_false (List.range' 0 a.size)
              (fun i => !TokenNode.beq a[i]! b[i]!) v hf
            subst hv; rw [hf] at hres; cases hres
      have hall := hloop.mp hnone
      exact Array.ext hsz fun i hi1 hi2 => by
        have hbang := hall i hi1
        rw [getElem!_pos a i hi1, getElem!_pos b i hi2] at hbang
        exact hbang
    · intro heq; subst heq
      have hnone := hloop.mpr (fun _ _ => rfl)
      rw [hnone]
  · have hne : (a.size != b.size) = true := bne_iff_ne.mpr hsz
    simp only [hne, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro heq; subst heq; exact hsz rfl

/-- Mutable references are always references; integer tokens are disjoint from references and signer. -/
theorem token_predicates_sound (t : SignatureToken) :
    (tokenIsMutableReference t = true → tokenIsReference t = true) ∧
    (tokenIsInteger t = true → tokenIsReference t = false ∧ tokenIsSigner t = false) := by
  unfold tokenIsMutableReference tokenIsReference tokenIsInteger tokenIsSigner
         TokenTag.reference TokenTag.mutableReference TokenTag.signer
         TokenTag.u8 TokenTag.u16 TokenTag.u32 TokenTag.u64 TokenTag.u128 TokenTag.u256
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨h.1, Or.inr h.2⟩
  · intro h
    by_cases hz : t.size = 0
    · simp [hz] at h
    · simp only [beq_iff_eq, hz, ↓reduceIte, Bool.or_eq_true] at h
      have htag : t[0]!.tag = 2 ∨ t[0]!.tag = 13 ∨ t[0]!.tag = 14 ∨
                  t[0]!.tag = 3 ∨ t[0]!.tag = 4 ∨ t[0]!.tag = 15 := by
        rcases h with ((((h | h) | h) | h) | h) | h <;> simp [h]
      have hne1 : t[0]!.tag ≠ 6 := by change t[0]!.tag ≠ 6; rcases htag with h | h | h | h | h | h <;> rw [h] <;> decide
      have hne2 : t[0]!.tag ≠ 7 := by change t[0]!.tag ≠ 7; rcases htag with h | h | h | h | h | h <;> rw [h] <;> decide
      have hne3 : t[0]!.tag ≠ 12 := by change t[0]!.tag ≠ 12; rcases htag with h | h | h | h | h | h <;> rw [h] <;> decide
      simp [hne1, hne2, hne3]

/-- `checkBounds` rejects any module with zero `moduleHandles` with `NO_MODULE_HANDLES`. -/
theorem checkBounds_empty_moduleHandles (m : CompiledModule) (dep : Bool)
    (h : m.moduleHandles.size = 0) :
    checkBounds m dep = some (verificationError StatusCode.NO_MODULE_HANDLES IndexKind.moduleHandle 0) := by
  unfold checkBounds
  simp only [Id.run, pure, h, beq_self_eq_true, ↓reduceIte]

/-- `PartialVmError.atIndex` and `atCodeOffset` preserve `major` and cap trail lengths at 8. -/
theorem PartialVmError.trail_bounds (e : PartialVmError) (kind idx fdef off : Nat) :
    (e.atIndex kind idx).major = e.major ∧
    (e.indices.size ≤ 8 → (e.atIndex kind idx).indices.size ≤ 8) ∧
    (e.atCodeOffset fdef off).major = e.major ∧
    (e.offsets.size ≤ 8 → (e.atCodeOffset fdef off).offsets.size ≤ 8) := by
  unfold PartialVmError.atIndex PartialVmError.atCodeOffset
  refine ⟨?_, ?_, ?_, ?_⟩
  · split <;> rfl
  · intro h; by_cases hlt : e.indices.size < 8
    · simp only [hlt, ↓reduceIte, Array.size_push]; omega
    · simp only [hlt, ↓reduceIte]; exact h
  · split <;> rfl
  · intro h; by_cases hlt : e.offsets.size < 8
    · simp only [hlt, ↓reduceIte, Array.size_push]; omega
    · simp only [hlt, ↓reduceIte]; exact h

/-- `isValidIdentifier` rejects empty identifiers and a lone underscore `"_"`. -/
theorem isValidIdentifier_rejections (b : ByteArray) (off : Nat) :
    isValidIdentifier b off 0 = false ∧
    (b[off]! = 95 → isValidIdentifier b off 1 = false) := by
  constructor
  · unfold isValidIdentifier; simp [Id.run, pure]
  · intro hu
    unfold isValidIdentifier
    have hnotAlpha : ¬ (((95 : UInt8) ≥ 65 && (95 : UInt8) ≤ 90) || ((95 : UInt8) ≥ 97 && (95 : UInt8) ≤ 122)) = true := by
      decide
    change (Id.run do
      if (1 : Nat) == 0 then return false
      let first := b[off]!
      if (((first ≥ 65 && first ≤ 90) || (first ≥ 97 && first ≤ 122)) = true) then ()
      else if first == 95 && 1 > 1 then ()
      else return false
      for i in [1:1] do
        let ch := b[off + i]!
        if !(ch == 95 || ((ch ≥ 65 && ch ≤ 90) || (ch ≥ 97 && ch ≤ 122) || (ch ≥ 48 && ch ≤ 57))) then
          return false
      return true) = false
    rw [hu]
    simp [Id.run, pure]

-- ============================================================================
-- Section 3: `Move.Loader` — Byte Equality, RuntimeTypes & Instantiation
-- ============================================================================

/-- `Fast.sameAt` returns `false` whenever either slice exceeds its array bounds. -/
theorem Fast.sameAt_oob (b c : ByteArray) (o p n : Nat)
    (h : o + n > b.size ∨ p + n > c.size) :
    Fast.sameAt b o c p n = false := by
  unfold Fast.sameAt
  have hcond : (decide (o + n > b.size) || decide (p + n > c.size)) = true := by
    rcases h with h1 | h2
    · rw [decide_eq_true h1, Bool.true_or]
    · rw [decide_eq_true h2, Bool.or_true]
  simp only [Id.run, pure, hcond, ↓reduceIte]

/-- Exact characterization of `Fast.sameAt`: returns `true` iff both slices are in-bounds
and every byte matches. -/
theorem Fast.sameAt_iff (b c : ByteArray) (o p n : Nat) :
    Fast.sameAt b o c p n = true ↔
    o + n ≤ b.size ∧ p + n ≤ c.size ∧ ∀ i, i < n → b[o + i]! = c[p + i]! := by
  unfold Fast.sameAt
  dsimp only [Id.run, pure, bind]
  by_cases hoob : (decide (o + n > b.size) || decide (p + n > c.size)) = true
  · simp only [hoob, ↓reduceIte, Bool.false_eq_true, false_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hoob
    omega
  · simp only [hoob, Bool.false_eq_true, ↓reduceIte]
    have hin : o + n ≤ b.size ∧ p + n ≤ c.size := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoob
      omega
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, range_start_zero, range_step_zero]
    have hloop :
        (forIn (m := Id) (List.range' 0 n) ((none : Option Bool), ()) fun i _ =>
          if (b[o + i]! != c[p + i]!) = true then ForInStep.done (some false, ())
          else ForInStep.yield (none, ())) = (none, ()) ↔
        ∀ i, i < n → b[o + i]! = c[p + i]! := by
      rw [list_forIn_early_false]
      constructor
      · intro hall i hi
        have hmem : i ∈ List.range' 0 n := by rw [List.mem_range']; exact ⟨by omega, by omega, by simp⟩
        have hfb := hall i hmem
        by_cases heq : b[o + i]! = c[p + i]!
        · exact heq
        · have : (b[o + i]! != c[p + i]!) = true := bne_iff_ne.mpr heq
          rw [this] at hfb; cases hfb
      · intro hall i hmem
        rw [List.mem_range'] at hmem
        rw [hall i (by omega)]; exact bne_self_eq_false _
    constructor
    · intro hres
      have hnone :
          (forIn (m := Id) (List.range' 0 n) ((none : Option Bool), ()) fun i _ =>
            if (b[o + i]! != c[p + i]!) = true then ForInStep.done (some false, ())
            else ForInStep.yield (none, ())) = (none, ()) := by
        cases hf : (forIn (m := Id) (List.range' 0 n) ((none : Option Bool), ()) fun i _ =>
            if (b[o + i]! != c[p + i]!) = true then ForInStep.done (some false, ())
            else ForInStep.yield (none, ())) with
        | mk fst snd =>
          cases snd
          cases fst with
          | none => rfl
          | some v =>
            have hv := list_forIn_early_false_only_false (List.range' 0 n)
              (fun i => b[o + i]! != c[p + i]!) v hf
            subst hv; rw [hf] at hres; cases hres
      exact ⟨hin.1, hin.2, hloop.mp hnone⟩
    · rintro ⟨_, _, hall⟩
      rw [hloop.mpr hall]

/-- `Move.Loader.bytesEq` decides exact structural equality on `ByteArray`. -/
theorem bytesEq_iff (a b : ByteArray) :
    bytesEq a b = true ↔ a = b := by
  unfold bytesEq
  rw [Bool.and_eq_true, beq_iff_eq, Fast.sameAt_iff]
  constructor
  · rintro ⟨hsz, _, _, hall⟩
    cases a with | mk da =>
    cases b with | mk db =>
    have hdsz : da.size = db.size := hsz
    congr 1
    exact Array.ext hdsz fun i hi1 hi2 => by
      have hb := hall i hi1
      simp only [Nat.zero_add] at hb
      rw [getElem!_pos (ByteArray.mk da) i hi1, getElem!_pos (ByteArray.mk db) i hi2,
          ByteArray.getElem_eq_getElem_data, ByteArray.getElem_eq_getElem_data] at hb
      exact hb
  · intro heq; subst heq
    exact ⟨rfl, by simp, by simp, fun _ _ => rfl⟩

theorem bytesEq_refl (a : ByteArray) : bytesEq a a = true :=
  (bytesEq_iff a a).mpr rfl

/-- `tokenPrimRTTag` is injective on all 9 Move primitive types. -/
theorem tokenPrimRTTag_inj (t1 t2 : TokenTag) (r : UInt8)
    (h1 : tokenPrimRTTag t1 = some r) (h2 : tokenPrimRTTag t2 = some r) :
    t1 = t2 := by
  have inv : ∀ t x, tokenPrimRTTag t = some x →
      (t = TokenTag.bool ∧ x = RTTag.bool) ∨ (t = TokenTag.u8 ∧ x = RTTag.u8) ∨
      (t = TokenTag.u16 ∧ x = RTTag.u16) ∨ (t = TokenTag.u32 ∧ x = RTTag.u32) ∨
      (t = TokenTag.u64 ∧ x = RTTag.u64) ∨ (t = TokenTag.u128 ∧ x = RTTag.u128) ∨
      (t = TokenTag.u256 ∧ x = RTTag.u256) ∨ (t = TokenTag.address ∧ x = RTTag.address) ∨
      (t = TokenTag.signer ∧ x = RTTag.signer) := by
    intro t x hx
    unfold tokenPrimRTTag at hx
    split at hx
    · rename_i he; cases hx; left; exact ⟨beq_iff_eq.mp he, rfl⟩
    · split at hx
      · rename_i he; cases hx; right; left; exact ⟨beq_iff_eq.mp he, rfl⟩
      · split at hx
        · rename_i he; cases hx; right; right; left; exact ⟨beq_iff_eq.mp he, rfl⟩
        · split at hx
          · rename_i he; cases hx; right; right; right; left; exact ⟨beq_iff_eq.mp he, rfl⟩
          · split at hx
            · rename_i he; cases hx; right; right; right; right; left; exact ⟨beq_iff_eq.mp he, rfl⟩
            · split at hx
              · rename_i he; cases hx; right; right; right; right; right; left; exact ⟨beq_iff_eq.mp he, rfl⟩
              · split at hx
                · rename_i he; cases hx; right; right; right; right; right; right; left; exact ⟨beq_iff_eq.mp he, rfl⟩
                · split at hx
                  · rename_i he; cases hx; right; right; right; right; right; right; right; left; exact ⟨beq_iff_eq.mp he, rfl⟩
                  · split at hx
                    · rename_i he; cases hx; right; right; right; right; right; right; right; right; exact ⟨beq_iff_eq.mp he, rfl⟩
                    · cases hx
  rcases inv t1 r h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                           ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases inv t2 _ h2 with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ |
                           ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;>
  first | rfl | cases hr

/-- Exact vector specialization table for `rtVecKind`, and universal `isVector` invariant. -/
theorem rtVecKind_spec :
    rtVecKind rtU8 = ContainerKind.vecU8 ∧
    rtVecKind rtU16 = ContainerKind.vecU16 ∧
    rtVecKind rtU32 = ContainerKind.vecU32 ∧
    rtVecKind rtU64 = ContainerKind.vecU64 ∧
    rtVecKind rtU128 = ContainerKind.vecU128 ∧
    rtVecKind rtU256 = ContainerKind.vecU256 ∧
    rtVecKind rtBool = ContainerKind.vecBool ∧
    rtVecKind rtAddress = ContainerKind.vecAddress ∧
    rtVecKind rtSigner = ContainerKind.vec ∧
    rtVecKind #[] = ContainerKind.vec := by
  decide

theorem rtVecKind_always_isVector (t : RuntimeType) :
    ContainerKind.isVector (rtVecKind t) = true := by
  unfold rtVecKind
  by_cases hz : (t.size == 0) = true
  · simp only [hz, ↓reduceIte]; decide
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    repeat (first | decide | split)

/-- Every mutable `RuntimeType` reference is a reference; `rtStripRef` is the identity on non-references. -/
theorem rtRef_laws (t : RuntimeType) :
    (rtIsMutRef t = true → rtIsRef t = true) ∧
    (rtIsRef t = false → rtStripRef t = t) := by
  constructor
  · intro h
    unfold rtIsMutRef rtIsRef at *
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨h.1, Or.inr h.2⟩
  · intro h
    unfold rtStripRef; simp [h]

/-- `rtElemType` returns `#[]` on non-vector or malformed single-node types. -/
theorem rtElemType_non_vec (t : RuntimeType) (h : t.size ≤ 1 ∨ t[0]!.tag ≠ RTTag.vector) :
    rtElemType t = #[] := by
  unfold rtElemType
  have hcond : (decide (t.size > 1) && (t[0]!.tag == RTTag.vector)) = false := by
    rcases h with h1 | h2
    · rw [decide_eq_false (by omega), Bool.false_and]
    · rw [beq_eq_false_iff_ne.mpr h2, Bool.and_false]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- `instantiateToken` maps every primitive token tag directly to its corresponding `rtPrim`. -/
theorem instantiateToken_prim (l : Loader) (modId : Nat) (n : TokenNode) (tyArgs : Array RuntimeType)
    (pt : UInt8) (h : tokenPrimRTTag n.tag = some pt) :
    instantiateToken l modId #[n] tyArgs = some (rtPrim pt) := by
  unfold instantiateToken rtPrim
  simp [Id.run, pure, bind, List.range'_succ, h]

/-- `instantiateToken` rejects out-of-bounds `typeParameter` indices with `none`. -/
theorem instantiateToken_typeParam_oob (l : Loader) (modId idx : Nat) (tyArgs : Array RuntimeType)
    (hoob : idx ≥ tyArgs.size) :
    instantiateToken l modId #[⟨TokenTag.typeParameter, 0, idx⟩] tyArgs = none := by
  unfold instantiateToken
  have hprim : tokenPrimRTTag TokenTag.typeParameter = none := rfl
  simp [Id.run, pure, bind, List.range'_succ, hprim, hoob]

/-- `instantiateToken` substitutes an in-bounds `typeParameter` with the exact `tyArgs[idx]!`. -/
theorem instantiateToken_typeParam_inbounds (l : Loader) (modId idx : Nat) (tyArgs : Array RuntimeType)
    (hin : idx < tyArgs.size) :
    instantiateToken l modId #[⟨TokenTag.typeParameter, 0, idx⟩] tyArgs = some tyArgs[idx]! := by
  unfold instantiateToken
  have hprim : tokenPrimRTTag TokenTag.typeParameter = none := rfl
  have hnot : ¬ idx ≥ tyArgs.size := by omega
  have hget0 : (#[⟨TokenTag.typeParameter, 0, idx⟩] : SignatureToken)[0]! = ⟨TokenTag.typeParameter, 0, idx⟩ := rfl
  dsimp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, range_start_zero, range_step_zero]
  simp only [Array.size_singleton, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
             bind, hget0, beq_self_eq_true, ↓reduceIte, hprim, hnot]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, range_start_zero, range_step_zero,
      list_forIn_push_array]
  simp only [pure, Option.some.injEq]
  apply Array.ext'
  simp only [Array.toList_append]
  have hemp : (Array.emptyWithCapacity 1 : Array RTNode).toList = [] := rfl
  rw [hemp, List.nil_append]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
    have hi : i < tyArgs[idx]!.size := by simpa using hi2
    rw [getElem!_pos tyArgs[idx]! i hi]
    rfl

/-- `instantiateToken` on a non-generic `datatype` token resolves through `resolveDatatypeHandle`. -/
theorem instantiateToken_datatype_spec (l : Loader) (modId dhIdx : Nat) (tyArgs : Array RuntimeType) :
    instantiateToken l modId #[⟨TokenTag.datatype, 0, dhIdx⟩] tyArgs =
    (l.resolveDatatypeHandle modId dhIdx).map (fun did => #[⟨RTTag.datatype, did, 0⟩]) := by
  unfold instantiateToken
  have hprim : tokenPrimRTTag TokenTag.datatype = none := rfl
  have hf1 : (TokenTag.datatype == TokenTag.typeParameter) = false := rfl
  have hf2 : (TokenTag.datatype == TokenTag.vector) = false := rfl
  have hf3 : (TokenTag.datatype == TokenTag.reference) = false := rfl
  have hf4 : (TokenTag.datatype == TokenTag.mutableReference) = false := rfl
  have hget0 : (#[⟨TokenTag.datatype, 0, dhIdx⟩] : SignatureToken)[0]! = ⟨TokenTag.datatype, 0, dhIdx⟩ := rfl
  dsimp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, range_start_zero, range_step_zero]
  simp only [Array.size_singleton, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
             bind, hget0, beq_self_eq_true, ↓reduceIte, hprim, hf1, hf2, hf3, hf4, Bool.false_eq_true]
  cases hr : l.resolveDatatypeHandle modId dhIdx <;> simp [pure]

/-- `instantiateAll` preserves the exact number of signature tokens whenever it succeeds. -/
theorem instantiateAll_size (l : Loader) (modId : Nat) (toks : Array SignatureToken)
    (tyArgs : Array RuntimeType) (res : Array RuntimeType)
    (h : instantiateAll l modId toks tyArgs = some res) :
    res.size = toks.size := by
  unfold instantiateAll at h
  dsimp only [Id.run, pure, bind] at h
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, range_start_zero, range_step_zero] at h
  suffices hgoal : res.size = (Array.emptyWithCapacity toks.size : Array RuntimeType).size + (List.range' 0 toks.size).length by
    simpa using hgoal
  generalize (Array.emptyWithCapacity toks.size : Array RuntimeType) = acc at h ⊢
  generalize List.range' 0 toks.size = xs at h ⊢
  induction xs generalizing acc with
  | nil =>
    simp only [List.forIn_nil, pure, Option.some.injEq, List.length_nil, Nat.add_zero] at h ⊢
    rw [← h]
  | cons x tl ih =>
    simp only [List.forIn_cons, bind] at h
    cases hx : instantiateToken l modId toks[x]! tyArgs with
    | none =>
      simp only [hx, pure] at h
      cases h
    | some rt =>
      simp only [hx] at h
      have hlen := ih (acc.push rt) h
      rw [Array.size_push] at hlen
      simp only [List.length_cons]
      omega

-- ============================================================================
-- Section 4: `Move.Loader` — Error Normalization, Lookups, Linkage & Binary Load
-- ============================================================================

/-- Exact status remapping and idempotence of `expectNoVerificationErrors`. -/
theorem expectNoVerificationErrors_spec (f : LoadFail) :
    (3000 ≤ f.major ∧ f.major < 4000 →
      (expectNoVerificationErrors f).major = Move.Gas.Status.UNEXPECTED_DESERIALIZATION_ERROR ∧
      (expectNoVerificationErrors f).hasSub = false) ∧
    (1000 ≤ f.major ∧ f.major < 2000 →
      (expectNoVerificationErrors f).major = Move.Gas.Status.UNEXPECTED_VERIFIER_ERROR ∧
      (expectNoVerificationErrors f).hasSub = false) ∧
    (¬ (3000 ≤ f.major ∧ f.major < 4000) → ¬ (1000 ≤ f.major ∧ f.major < 2000) →
      expectNoVerificationErrors f = f) ∧
    expectNoVerificationErrors (expectNoVerificationErrors f) = expectNoVerificationErrors f := by
  unfold expectNoVerificationErrors
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    have hc : (decide (f.major ≥ 3000) && decide (f.major < 4000)) = true := by
      rw [decide_eq_true h1, decide_eq_true h2]; rfl
    simp [hc]
  · intro ⟨h1, h2⟩
    have hc1 : (decide (f.major ≥ 3000) && decide (f.major < 4000)) = false := by
      rw [decide_eq_false (by omega), Bool.false_and]
    have hc2 : (decide (f.major ≥ 1000) && decide (f.major < 2000)) = true := by
      rw [decide_eq_true h1, decide_eq_true h2]; rfl
    simp [hc1, hc2]
  · intro hn1 hn2
    have hc1 : (decide (f.major ≥ 3000) && decide (f.major < 4000)) = false := by
      cases h : (decide (f.major ≥ 3000) && decide (f.major < 4000))
      · rfl
      · exfalso; apply hn1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    have hc2 : (decide (f.major ≥ 1000) && decide (f.major < 2000)) = false := by
      cases h : (decide (f.major ≥ 1000) && decide (f.major < 2000))
      · rfl
      · exfalso; apply hn2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    simp [hc1, hc2]
  · by_cases h1 : (decide (f.major ≥ 3000) && decide (f.major < 4000)) = true
    · simp only [h1, ↓reduceIte]
      have ha : (decide (Move.Gas.Status.UNEXPECTED_DESERIALIZATION_ERROR ≥ 3000) &&
                 decide (Move.Gas.Status.UNEXPECTED_DESERIALIZATION_ERROR < 4000)) = false := by decide
      have hb : (decide (Move.Gas.Status.UNEXPECTED_DESERIALIZATION_ERROR ≥ 1000) &&
                 decide (Move.Gas.Status.UNEXPECTED_DESERIALIZATION_ERROR < 2000)) = false := by decide
      simp [ha, hb]
    · have h1f : (decide (f.major ≥ 3000) && decide (f.major < 4000)) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (decide (f.major ≥ 1000) && decide (f.major < 2000)) = true
      · simp only [h2, ↓reduceIte]
        have ha : (decide (Move.Gas.Status.UNEXPECTED_VERIFIER_ERROR ≥ 3000) &&
                   decide (Move.Gas.Status.UNEXPECTED_VERIFIER_ERROR < 4000)) = false := by decide
        have hb : (decide (Move.Gas.Status.UNEXPECTED_VERIFIER_ERROR ≥ 1000) &&
                   decide (Move.Gas.Status.UNEXPECTED_VERIFIER_ERROR < 2000)) = false := by decide
        simp [ha, hb]
      · have h2f : (decide (f.major ≥ 1000) && decide (f.major < 2000)) = false := Bool.eq_false_iff.mpr h2
        simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]

/-- A freshly initialized `Loader` has empty tables and returns `none` for every package lookup. -/
theorem Loader.init_empty (cfg : BinaryConfig) (val jit : Bool) (vid : ByteArray) :
    (Loader.init cfg val jit).packages.size = 0 ∧
    (Loader.init cfg val jit).modules.size = 0 ∧
    (Loader.init cfg val jit).datatypes.size = 0 ∧
    (Loader.init cfg val jit).functions.size = 0 ∧
    (Loader.init cfg val jit).findPackageId vid = none ∧
    (Loader.init cfg val jit).findValidPackageId vid = none := by
  unfold Loader.init Loader.findValidPackageId Loader.findPackageId
  simp [Id.run, pure, bind]

/-- `findValidPackageId` returns `some pid` iff `findPackageId` finds `pid` with no refusal. -/
theorem Loader.findValidPackageId_iff (l : Loader) (vid : ByteArray) (pid : Nat) :
    l.findValidPackageId vid = some pid ↔
    l.findPackageId vid = some pid ∧ l.packages[pid]!.refusalStage = RefusalStage.none := by
  unfold Loader.findValidPackageId
  cases h : l.findPackageId vid with
  | none => simp
  | some p =>
    by_cases hr : (l.packages[p]!.refusalStage == RefusalStage.none) = true
    · have hreq : l.packages[p]!.refusalStage = RefusalStage.none := beq_iff_eq.mp hr
      simp only [hr, ↓reduceIte, Option.some.injEq]
      exact ⟨fun heq => ⟨heq, heq ▸ hreq⟩, fun ⟨heq, _⟩ => heq⟩
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨heq, hreq⟩
      cases heq
      exact hr (beq_iff_eq.mpr hreq)

/-- Cached datatype handles resolve in O(1) without scanning packages. -/
theorem Loader.resolveDatatypeHandle_cached (l : Loader) (modId dhIdx : Nat)
    (h : l.modules[modId]!.dtHandleTargets[dhIdx]! ≠ NO_TARGET) :
    l.resolveDatatypeHandle modId dhIdx = some l.modules[modId]!.dtHandleTargets[dhIdx]! := by
  unfold Loader.resolveDatatypeHandle
  have hne : (l.modules[modId]!.dtHandleTargets[dhIdx]! != NO_TARGET) = true := bne_iff_ne.mpr h
  simp only [hne, ↓reduceIte]

/-- Cached same-package function calls resolve in O(1) independent of `rootPkgId`. -/
theorem Loader.resolveCall_local_cached (l : Loader) (rootPkgId modId fhIdx : Nat)
    (h : l.modules[modId]!.localCallTargets[fhIdx]! ≠ NO_TARGET) :
    l.resolveCall rootPkgId modId fhIdx = some l.modules[modId]!.localCallTargets[fhIdx]! := by
  unfold Loader.resolveCall
  have hne : (l.modules[modId]!.localCallTargets[fhIdx]! != NO_TARGET) = true := bne_iff_ne.mpr h
  simp only [hne, ↓reduceIte]

/-- Unlinked runtime addresses always fail `resolveFunction` with `none`. -/
theorem Loader.resolveFunction_unlinked (l : Loader) (rootPkgId : Nat) (addr : ByteArray)
    (modName fnName : String) (h : l.packages[rootPkgId]!.linked addr = none) :
    l.resolveFunction rootPkgId addr modName fnName = none := by
  unfold Loader.resolveFunction
  rw [h]

/-- `addPackage` is idempotent: re-adding an already loaded `versionId` leaves `Loader` unchanged. -/
theorem Loader.addPackage_idempotent (l : Loader) (inp : PackageInput) (pid : Nat)
    (h : l.findPackageId inp.versionId = some pid) :
    l.addPackage inp = l := by
  unfold Loader.addPackage
  simp [Id.run, pure, h]

/-- Checking an empty linkage table always succeeds (`none`). -/
theorem Loader.checkLinkage_empty (l : Loader) :
    l.checkLinkage #[] = none := by
  unfold Loader.checkLinkage
  simp [Id.run, pure, bind]

/-- An empty `CompiledModule` always satisfies the JIT type-instantiation size limit. -/
theorem jitTypesOk_empty (ver : Nat) (pub : Bool) (selfIdx : Nat) :
    jitTypesOk (CompiledModule.empty ver pub selfIdx) = true := by
  unfold jitTypesOk CompiledModule.empty
  simp [Id.run, pure, bind]

/-- Exact 1-byte BCS `TypeTag` encoding of all 9 primitive `RuntimeType`s (mutually distinct). -/
theorem encodeTypeTagBcs_primitives (l : Loader) (orig : Bool) :
    encodeTypeTagBcs l rtBool orig = ByteArray.mk #[0] ∧
    encodeTypeTagBcs l rtU8 orig = ByteArray.mk #[1] ∧
    encodeTypeTagBcs l rtU64 orig = ByteArray.mk #[2] ∧
    encodeTypeTagBcs l rtU128 orig = ByteArray.mk #[3] ∧
    encodeTypeTagBcs l rtAddress orig = ByteArray.mk #[4] ∧
    encodeTypeTagBcs l rtSigner orig = ByteArray.mk #[5] ∧
    encodeTypeTagBcs l rtU16 orig = ByteArray.mk #[8] ∧
    encodeTypeTagBcs l rtU32 orig = ByteArray.mk #[9] ∧
    encodeTypeTagBcs l rtU256 orig = ByteArray.mk #[10] := by
  have pushEmpty : ∀ b : UInt8, ByteArray.empty.push b = ByteArray.mk #[b] := fun _ => rfl
  unfold encodeTypeTagBcs rtBool rtU8 rtU16 rtU32 rtU64 rtU128 rtU256 rtAddress rtSigner rtPrim
         RTTag.bool RTTag.u8 RTTag.u16 RTTag.u32 RTTag.u64 RTTag.u128 RTTag.u256 RTTag.address RTTag.signer
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Id.run, pure, bind, Array.size_singleton, Std.Legacy.Range.forIn_eq_forIn_range',
                range_size_zero, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil, pushEmpty];
     rfl)

/-- `loadPackagesBin` rejects buffers shorter than 12 bytes and buffers with bad `ZUIMVPK1` magic. -/
theorem loadPackagesBin_header_guards (l0 : Loader) (bytes : ByteArray) :
    (bytes.size < 12 → loadPackagesBin l0 bytes = none) ∧
    (Fast.sameAt bytes 0 "ZUIMVPK1".toUTF8 0 8 = false → loadPackagesBin l0 bytes = none) := by
  constructor
  · intro h
    unfold loadPackagesBin
    simp only [Id.run, pure, h, ↓reduceIte]
  · intro hbad
    unfold loadPackagesBin
    by_cases hsz : bytes.size < 12
    · simp only [Id.run, pure, hsz, ↓reduceIte]
    · simp only [Id.run, pure, hsz, hbad, Bool.not_false, ↓reduceIte]

end Proofs.Move.FormatLoader
