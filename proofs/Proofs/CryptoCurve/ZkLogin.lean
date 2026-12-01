import Proofs.Prelude
import Crypto.ZkLogin
import Crypto.ZkLoginFail

/-!
# Formal Verification of zkLogin & ZkLoginFail (`Crypto.ZkLogin`, `Crypto.ZkLoginFail`)

Verifies `Crypto.ZkLoginFail` (`ZkFail`) and `Crypto.ZkLogin` (`ZkLogin`):
- **Error algebra (`ZkFail`)**: exact `isNone` characterization, pairwise distinct tags `0..7`,
  constructor parameter injectivity, `jwkNotFound` non-none/kind-7 invariant, `hexDigit` ASCII
  hex range, exact `Fail.debug` formatting for every error kind, and **`Fail.debug` tag injectivity**
  across all 8 error kinds (`0..7`).
- **Poseidon & Field Packing (`ZkLogin`)**: `partialRounds.size = 16`, `poseidonZk` `1 ≤ size ≤ 64`
  enforcement, `poseidonMerkle` empty rejection, `packAndHash` empty/oversized rejection,
  `bitLen` bounds (`bitLen empty = 0`, `bitLen be ≤ 8 * be.size`), `hashModulus` bit-length cap,
  `splitToTwoFrs` exact `32 ≤ pk.size ≤ 46` bounds, `sigTotal`/`sigPk` scheme length table.
- **Claims, Parsing, Address, Epoch, Issuer & JWK Map**:
  - `extendedClaim` empty/delimiter rejection; `parse` BCS/header/RS256/iss-claim preconditions;
  - `address` exact 32-byte Blake2b-256 output (padded and unpadded);
  - **`checkEpoch` exact `epoch ≤ maxEpoch ∧ (hasDelta → maxEpoch ≤ epoch + delta)`** specification;
  - `normalizeIss` Microsoft tenant normalization and strict idempotence;
  - **`Jwks.lookup` / `Jwks.insert`**: empty map lookup, first-key-wins preservation on duplicate
    `(iss, kid)` (rotation immutability), insertion/lookup soundness for new `(iss, kid)`, and
    non-interference on distinct keys.
- **Proof Points, Inputs Hash, Verification & Move Helpers**:
  - `affine1`/`affine2` point-at-infinity laws;
  - `proofPoints` exact vector-shape + BN254 G1/G2 on-curve + G2 subgroup membership enforcement;
  - `allInputsHash` header-length, ephemeral key length, `big = false`, and RSA modulus bit-cap checks;
  - **`ZkLogin.verify` complete soundness preconditions**: JWK lookup under normalized issuer,
    base64url modulus decoding, `big = false`, valid on-curve + subgroup proof points, ephemeral
    key bounds, and Groth16 verification in a mode-permitted circuit version (`v1`/`v2`);
  - `nonce`, `genAddressSeed`, and `checkIss` specifications.
-/

namespace Proofs.CryptoCurve.ZkLogin

-- ============================================================================
-- Local Helpers (Zero-OOM `Id` & Pure Combinators)
-- ============================================================================

private theorem ite_true_pure {α : Type} (c : Bool) (t e : α) (hc : c = true) :
    (if c = true then t else e) = t := by rw [hc]; rfl

private theorem ite_false_pure {α : Type} (c : Bool) (t e : α) (hc : c = false) :
    (if c = true then t else e) = e := by rw [hc]; rfl

private theorem id_ite_true {α : Type} (c : Bool) (t e : Id α) (hc : c = true) :
    (if c = true then t else e).run = t.run := by rw [hc]; rfl

private theorem id_ite_false {α : Type} (c : Bool) (t e : Id α) (hc : c = false) :
    (if c = true then t else e).run = e.run := by rw [hc]; rfl

private theorem id_dite_true {α : Type} (p : Prop) [Decidable p] (t e : Id α) (hp : p) :
    (if p then t else e).run = t.run := by simp [hp]

private theorem id_dite_false {α : Type} (p : Prop) [Decidable p] (t e : Id α) (hp : ¬ p) :
    (if p then t else e).run = e.run := by simp [hp]

private theorem id_fail_ok_of_if {α : Type} {c : Bool} {t k : Id (ZkFail.Fail × α)}
    (ht : t.run.1.isNone = false) (h : (if c = true then t else k).run.1.isNone = true) :
    c = false ∧ k.run.1.isNone = true := by
  cases c with
  | true => simp only [↓reduceIte] at h; rw [ht] at h; cases h
  | false => exact ⟨rfl, h⟩

private theorem id_fail_ok_of_dite {α : Type} {p : Prop} [Decidable p] {t k : Id (ZkFail.Fail × α)}
    (ht : t.run.1.isNone = false) (h : (if p then t else k).run.1.isNone = true) :
    ¬ p ∧ k.run.1.isNone = true := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; rw [ht] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

private theorem fast_push64_size (b : ByteArray) (v : UInt64) :
    (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64 Fast.push32 Fast.push16
  simp only [ByteArray.size_push]

private theorem blake2b_hash256_size (data : ByteArray) : (Blake2b.hash256 data).size = 32 := by
  rw [Blake2b.hash256, Blake2b.hash]
  have ha64 : Fast.a64 = false := rfl
  rw [ite_false_pure _ _ _ ha64]
  have hout : ∀ s : Blake2b.State, (Blake2b.output s 32).size = 32 := by
    intro s
    unfold Blake2b.output; dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [ByteArray.size_extract, fast_push64_size, fast_push64_size, fast_push64_size, fast_push64_size,
        fast_push64_size, fast_push64_size, fast_push64_size, fast_push64_size]
    have h0 : (ByteArray.emptyWithCapacity 64).size = 0 := rfl
    rw [h0]; omega
  exact hout _

-- ============================================================================
-- Section 1: `ZkFail` (`Crypto.ZkLoginFail`) Error-Tag Injectivity & Formatting
-- ============================================================================

/-- `Fail.isNone` holds iff `kind = 0`. -/
theorem fail_isNone_iff (f : ZkFail.Fail) : f.isNone = true ↔ f.kind = 0 := by
  unfold ZkFail.Fail.isNone; exact beq_iff_eq

/-- Exact discriminant tags `0..7` for every `ZkFail` constructor. -/
theorem fail_constructors_kind (n : Nat) (s : String) (b : ByteArray) :
    ZkFail.success.kind = 0 ∧
    ZkFail.invalidInput.kind = 1 ∧
    ZkFail.invalidProof.kind = 2 ∧
    ZkFail.invalidSignature.kind = 3 ∧
    (ZkFail.lengthWrong n).kind = 4 ∧
    (ZkFail.tooShort n).kind = 5 ∧
    (ZkFail.tooLong n).kind = 6 ∧
    (ZkFail.general s).kind = 7 ∧
    (ZkFail.generalBytes b).kind = 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `success` is none (`isNone = true`), and every error constructor is non-none (`isNone = false`). -/
theorem fail_constructors_isNone (n : Nat) (s : String) (b : ByteArray) :
    ZkFail.success.isNone = true ∧
    ZkFail.invalidInput.isNone = false ∧
    ZkFail.invalidProof.isNone = false ∧
    ZkFail.invalidSignature.isNone = false ∧
    (ZkFail.lengthWrong n).isNone = false ∧
    (ZkFail.tooShort n).isNone = false ∧
    (ZkFail.tooLong n).isNone = false ∧
    (ZkFail.general s).isNone = false ∧
    (ZkFail.generalBytes b).isNone = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ZkFail.jwkNotFound` is a `GeneralError` (`kind = 7`, non-none). -/
theorem jwkNotFound_spec (iss kid : ByteArray) :
    (ZkFail.jwkNotFound iss kid).kind = 7 ∧ (ZkFail.jwkNotFound iss kid).isNone = false :=
  ⟨rfl, rfl⟩

/-- Parameterized `ZkFail` constructors are strictly injective on their payloads. -/
theorem fail_constructors_injective :
    (∀ m n, ZkFail.lengthWrong m = ZkFail.lengthWrong n → m = n) ∧
    (∀ m n, ZkFail.tooShort m = ZkFail.tooShort n → m = n) ∧
    (∀ m n, ZkFail.tooLong m = ZkFail.tooLong n → m = n) ∧
    (∀ a b, ZkFail.generalBytes a = ZkFail.generalBytes b → a = b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n h; exact congrArg ZkFail.Fail.n h
  · intro m n h; exact congrArg ZkFail.Fail.n h
  · intro m n h; exact congrArg ZkFail.Fail.n h
  · intro a b h; exact congrArg ZkFail.Fail.msg h

/-- `ZkFail.hexDigit` maps nibbles `0..9` to ASCII `'0'..'9'` and `10..15` to ASCII `'a'..'f'`. -/
theorem hexDigit_ascii_hex (n : UInt8) (h : n.toNat < 16) :
    (n.toNat < 10 → 48 ≤ (ZkFail.hexDigit n).toNat ∧ (ZkFail.hexDigit n).toNat ≤ 57) ∧
    (10 ≤ n.toNat → 97 ≤ (ZkFail.hexDigit n).toNat ∧ (ZkFail.hexDigit n).toNat ≤ 102) := by
  revert n h; decide

/-- Exact `Fail.debug` output for every `ZkFail` constructor. -/
theorem fail_debug_constructors (n : Nat) (b : ByteArray) :
    ZkFail.success.debug = "None" ∧
    ZkFail.invalidInput.debug = "InvalidInput" ∧
    ZkFail.invalidProof.debug = "InvalidProof" ∧
    ZkFail.invalidSignature.debug = "InvalidSignature" ∧
    (ZkFail.lengthWrong n).debug = "InputLengthWrong(" ++ toString n ++ ")" ∧
    (ZkFail.tooShort n).debug = "InputTooShort(" ++ toString n ++ ")" ∧
    (ZkFail.tooLong n).debug = "InputTooLong(" ++ toString n ++ ")" ∧
    (ZkFail.generalBytes b).debug = "GeneralError(\"" ++ String.fromUTF8! (ZkFail.escapeDebug b) ++ "\")" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem string_take9_append (pre suf : String) (hlen : 9 ≤ pre.toList.length) :
    (pre ++ suf).toList.take 9 = pre.toList.take 9 := by
  rw [String.toList_append, List.take_append_of_le_length hlen]

private theorem fail_debug_prefix9 (f : ZkFail.Fail) :
    (f.kind = 0 → f.debug.toList.take 9 = "None".toList) ∧
    (f.kind = 1 → f.debug.toList.take 9 = "InvalidIn".toList) ∧
    (f.kind = 2 → f.debug.toList.take 9 = "InvalidPr".toList) ∧
    (f.kind = 3 → f.debug.toList.take 9 = "InvalidSi".toList) ∧
    (f.kind = 4 → f.debug.toList.take 9 = "InputLeng".toList) ∧
    (f.kind = 5 → f.debug.toList.take 9 = "InputTooS".toList) ∧
    (f.kind = 6 → f.debug.toList.take 9 = "InputTooL".toList) ∧
    (f.kind ≥ 7 → f.debug.toList.take 9 = "GeneralEr".toList) := by
  unfold ZkFail.Fail.debug
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hk; rw [hk]; simp only [show (0 == 0) = true from rfl, ↓reduceIte]; rfl
  · intro hk; rw [hk]; simp only [show (1 == 0) = false from rfl, show (1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte]; rfl
  · intro hk; rw [hk]; simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, show (2 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte]; rfl
  · intro hk; rw [hk]; simp only [show (3 == 0) = false from rfl, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, show (3 == 3) = true from rfl, Bool.false_eq_true, ↓reduceIte]; rfl
  · intro hk; rw [hk]
    simp only [show (4 == 0) = false from rfl, show (4 == 1) = false from rfl, show (4 == 2) = false from rfl, show (4 == 3) = false from rfl, show (4 == 4) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [String.append_assoc, string_take9_append _ _ (by decide)]; rfl
  · intro hk; rw [hk]
    simp only [show (5 == 0) = false from rfl, show (5 == 1) = false from rfl, show (5 == 2) = false from rfl, show (5 == 3) = false from rfl, show (5 == 4) = false from rfl, show (5 == 5) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [String.append_assoc, string_take9_append _ _ (by decide)]; rfl
  · intro hk; rw [hk]
    simp only [show (6 == 0) = false from rfl, show (6 == 1) = false from rfl, show (6 == 2) = false from rfl, show (6 == 3) = false from rfl, show (6 == 4) = false from rfl, show (6 == 5) = false from rfl, show (6 == 6) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [String.append_assoc, string_take9_append _ _ (by decide)]; rfl
  · intro hk
    have h0 : (f.kind == 0) = false := by cases h : f.kind == 0 with | false => rfl | true => rw [beq_iff_eq] at h; omega
    have h1 : (f.kind == 1) = false := by cases h : f.kind == 1 with | false => rfl | true => rw [beq_iff_eq] at h; omega
    have h2 : (f.kind == 2) = false := by cases h : f.kind == 2 with | false => rfl | true => rw [beq_iff_eq] at h; omega
    have h3 : (f.kind == 3) = false := by cases h : f.kind == 3 with | false => rfl | true => rw [beq_iff_eq] at h; omega
    have h4 : (f.kind == 4) = false := by cases h : f.kind == 4 with | false => rfl | true => rw [beq_iff_eq] at h; omega
    have h5 : (f.kind == 5) = false := by cases h : f.kind == 5 with | false => rfl | true => rw [beq_iff_eq] at h; omega
    have h6 : (f.kind == 6) = false := by cases h : f.kind == 6 with | false => rfl | true => rw [beq_iff_eq] at h; omega
    simp only [h0, h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]
    rw [String.append_assoc, string_take9_append _ _ (by decide)]; rfl

/-- **`ZkFail.Fail.debug` Error-Tag Injectivity & Completeness**:
No two distinct error kinds in `0..7` can ever format to the same `Fail.debug` string. -/
theorem fail_debug_kind_injective {f1 f2 : ZkFail.Fail}
    (h1 : f1.kind ≤ 7) (h2 : f2.kind ≤ 7) (hdbg : f1.debug = f2.debug) :
    f1.kind = f2.kind := by
  have hpre : f1.debug.toList.take 9 = f2.debug.toList.take 9 := by rw [hdbg]
  have p1 := fail_debug_prefix9 f1
  have p2 := fail_debug_prefix9 f2
  have hcls : ∀ f : ZkFail.Fail, f.kind ≤ 7 →
      f.debug.toList.take 9 =
        match f.kind with
        | 0 => "None".toList | 1 => "InvalidIn".toList | 2 => "InvalidPr".toList
        | 3 => "InvalidSi".toList | 4 => "InputLeng".toList | 5 => "InputTooS".toList
        | 6 => "InputTooL".toList | _ => "GeneralEr".toList := by
    intro f hle
    have pf := fail_debug_prefix9 f
    match hk : f.kind with
    | 0 => exact pf.1 hk
    | 1 => exact pf.2.1 hk
    | 2 => exact pf.2.2.1 hk
    | 3 => exact pf.2.2.2.1 hk
    | 4 => exact pf.2.2.2.2.1 hk
    | 5 => exact pf.2.2.2.2.2.1 hk
    | 6 => exact pf.2.2.2.2.2.2.1 hk
    | k + 7 => exact pf.2.2.2.2.2.2.2 (by omega)
  rw [hcls f1 h1, hcls f2 h2] at hpre
  match hk1 : f1.kind, h1, hk2 : f2.kind, h2 with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _
  | 4, _, 4, _ | 5, _, 5, _ | 6, _, 6, _ | 7, _, 7, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _ | 4, _, 6, _ | 4, _, 7, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 6, _ | 5, _, 7, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 7, _
  | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ | 7, _, 3, _ | 7, _, 4, _ | 7, _, 5, _ | 7, _, 6, _ =>
    rw [hk1, hk2] at hpre; simp at hpre

-- ============================================================================
-- Section 2: Poseidon Guards, `bitLen`, `hashModulus`, `splitToTwoFrs`, Scheme Lengths
-- ============================================================================

/-- `ZkLogin.partialRounds` covers all 16 circomlib Poseidon state widths (`2..17`). -/
theorem partialRounds_size : ZkLogin.partialRounds.size = 16 := rfl

/-- `ZkLogin.poseidonZk` enforces exact input arity `1 ≤ inputs.size ≤ 64` (else `lengthWrong`). -/
theorem poseidonZk_range_iff (inputs : Array Mont.Num) :
    (ZkLogin.poseidonZk inputs).1.isNone = true ↔ 1 ≤ inputs.size ∧ inputs.size ≤ 64 := by
  rw [ZkLogin.poseidonZk]
  by_cases hbad : inputs.size = 0 ∨ inputs.size > 64
  · have hc : (inputs.size == 0 || decide (inputs.size > 64)) = true := by
      rcases hbad with h0 | h64
      · rw [h0]; rfl
      · simp [h64]
    rw [ite_true_pure _ _ _ hc]
    constructor
    · intro h; cases h
    · intro ⟨h1, h2⟩; omega
  · have hc : (inputs.size == 0 || decide (inputs.size > 64)) = false := by
      have b1 : (inputs.size == 0) = false := by
        cases h : inputs.size == 0 with | false => rfl | true => rw [beq_iff_eq] at h; exact absurd (Or.inl h) hbad
      have b2 : decide (inputs.size > 64) = false := by
        have hle : ¬ (inputs.size > 64) := fun c => hbad (Or.inr c)
        simp [hle]
      rw [b1, b2]; rfl
    rw [ite_false_pure _ _ _ hc]
    constructor
    · intro _; omega
    · intro _; rfl

/-- `ZkLogin.poseidonMerkle` rejects empty input arrays with `lengthWrong 0`. -/
theorem poseidonMerkle_rejects_empty {inputs : Array ByteArray} (h : inputs.size = 0) :
    ZkLogin.poseidonMerkle inputs = (ZkFail.lengthWrong 0, ByteArray.empty) := by
  rw [ZkLogin.poseidonMerkle]
  have hc : (inputs.size == 0) = true := by rw [h]; rfl
  exact id_ite_true _ _ _ hc

/-- `ZkLogin.packAndHash` rejects empty inputs or inputs needing `> 64` 31-byte chunks (`> 1984` bytes). -/
theorem packAndHash_rejects_bad_len {bytes : ByteArray}
    (h : bytes.size = 0 ∨ bytes.size > 64 * 31) :
    (ZkLogin.packAndHash bytes).1 = ZkFail.lengthWrong ((bytes.size + 30) / 31) := by
  rw [ZkLogin.packAndHash]
  have hc : (((bytes.size + 30) / 31) == 0 || decide (((bytes.size + 30) / 31) > 64)) = true := by
    rcases h with h0 | hbig
    · rw [h0]; rfl
    · have hgt : (bytes.size + 30) / 31 > 64 := by omega
      simp [hgt]
  exact congrArg Prod.fst (id_ite_true _ _ _ hc)

/-- `ZkLogin.bitLen` is `0` on empty arrays and always bounded above by `8 * be.size`. -/
theorem bitLen_bounds (be : ByteArray) :
    ZkLogin.bitLen ByteArray.empty = 0 ∧ ZkLogin.bitLen be ≤ 8 * be.size := by
  refine ⟨rfl, ?_⟩
  unfold ZkLogin.bitLen
  by_cases h0 : be.size = 0
  · simp [h0]
  · have hb0 : (be.size == 0) = false := by
      cases h : be.size == 0 with | false => rfl | true => rw [beq_iff_eq] at h; contradiction
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega

/-- `ZkLogin.hashModulus` rejects any RSA modulus exceeding `maxBits` with `InvalidInput`. -/
theorem hashModulus_rejects_oversized {modulus : ByteArray} {maxBits : Nat}
    (h : ZkLogin.bitLen modulus > maxBits) :
    ZkLogin.hashModulus modulus maxBits = (ZkFail.invalidInput, Mont.zero) := by
  rw [ZkLogin.hashModulus]
  exact id_dite_true _ _ _ h

/-- **`ZkLogin.splitToTwoFrs` Ephemeral Public Key Length Specification**:
Accepts iff `32 ≤ pk.size ≤ 46` (i.e. `33 ≤ 1 + pk.size ≤ 47`), rejecting shorter keys with
`InputTooShort(33)` and longer keys with `InputTooLong(47)`. -/
theorem splitToTwoFrs_spec (ephFlag : UInt8) (pk : ByteArray) :
    (pk.size < 32 → (ZkLogin.splitToTwoFrs ephFlag pk).1 = ZkFail.tooShort 33) ∧
    (pk.size > 46 → (ZkLogin.splitToTwoFrs ephFlag pk).1 = ZkFail.tooLong 47) ∧
    ((ZkLogin.splitToTwoFrs ephFlag pk).1.isNone = true ↔ 32 ≤ pk.size ∧ pk.size ≤ 46) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt; rw [ZkLogin.splitToTwoFrs]; dsimp only
    have h1 : 1 + pk.size < 33 := by omega
    simp [h1]
  · intro hgt; rw [ZkLogin.splitToTwoFrs]; dsimp only
    have h1 : ¬ (1 + pk.size < 33) := by omega
    have h2 : 1 + pk.size > 47 := by omega
    simp [h1, h2]
  · rw [ZkLogin.splitToTwoFrs]; dsimp only
    by_cases h1 : 1 + pk.size < 33
    · simp only [h1, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro ⟨hlo, _⟩; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 1 + pk.size > 47
      · simp only [h2, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro ⟨_, hhi⟩; omega
      · simp only [h2, ↓reduceIte]
        constructor
        · intro _; omega
        · intro _; rfl

/-- Exact ephemeral signature & public-key byte lengths by Sui scheme flag, with `sigPk ≤ sigTotal`. -/
theorem sigTotal_sigPk_spec :
    ZkLogin.sigTotal 0 = 97 ∧ ZkLogin.sigPk 0 = 32 ∧
    ZkLogin.sigTotal 1 = 98 ∧ ZkLogin.sigPk 1 = 33 ∧
    ZkLogin.sigTotal 2 = 98 ∧ ZkLogin.sigPk 2 = 33 ∧
    ZkLogin.sigTotal 7 = 5262 ∧ ZkLogin.sigPk 7 = 1952 ∧
    ∀ flag : UInt8, ZkLogin.sigPk flag ≤ ZkLogin.sigTotal flag ∧
      (flag ≠ 0 → flag ≠ 1 → flag ≠ 2 → flag ≠ 7 → ZkLogin.sigTotal flag = 0 ∧ ZkLogin.sigPk flag = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun flag => ?_⟩
  revert flag; decide

-- ============================================================================
-- Section 3: Claims, `parse`, `address`, `checkEpoch`, `normalizeIss`, `Jwks`
-- ============================================================================

/-- `ZkLogin.extendedClaim` rejects empty claims or claims not ending in `'}'` (`125`) or `','` (`44`). -/
theorem extendedClaim_rejects_bad_delim {claim : ByteArray} (key : String)
    (h : claim.size = 0 ∨ (claim[claim.size - 1]! ≠ 125 ∧ claim[claim.size - 1]! ≠ 44)) :
    ZkLogin.extendedClaim claim key = (ZkFail.general "Invalid extended claim", ByteArray.empty) := by
  rw [ZkLogin.extendedClaim]
  have hc : (claim.size == 0 || (claim[claim.size - 1]! != 125 && claim[claim.size - 1]! != 44)) = true := by
    rcases h with h0 | ⟨h1, h2⟩
    · rw [h0]; rfl
    · rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2]; simp
  exact ite_true_pure _ _ _ hc

/-- `ZkLogin.parse` returns `InvalidSignature` on any BCS decoding failure. -/
theorem parse_rejects_bad_bcs {b : ByteArray} {o n : Nat} (h : ZkLogin.parseBcs b o n = none) :
    ZkLogin.parse b o n = (ZkFail.invalidSignature, default) := by
  rw [ZkLogin.parse, h]

/-- **`ZkLogin.parse` JWT Header & `RS256` Preconditions**:
Whenever `(ZkLogin.parse b o n).1.isNone = true`:
1. BCS decoding succeeds (`parseBcs b o n = some a0`).
2. `a0.headerBase64` decodes via strict base64url to `hdr`, whose JSON header parses with **`alg = "RS256"`**.
3. The bit-level base64 `iss` claim and `"iss"` extended-claim JSON extraction both succeed. -/
theorem parse_ok_preconditions {b : ByteArray} {o n : Nat}
    (h : (ZkLogin.parse b o n).1.isNone = true) :
    ∃ a0 hdr,
      ZkLogin.parseBcs b o n = some a0 ∧
      JwtBase64.decodeAll a0.headerBase64 true = some hdr ∧
      (JwtJson.header hdr).1 = true ∧
      (JwtJson.header hdr).2.1 = "RS256".toUTF8 ∧
      (JwtBase64.decodeBits a0.issValue a0.indexMod4).1.isNone = true ∧
      (ZkLogin.extendedClaim (JwtBase64.decodeBits a0.issValue a0.indexMod4).2 "iss").1.isNone = true ∧
      (ZkLogin.parse b o n).2.kid = (JwtJson.header hdr).2.2 := by
  have horig := h
  rw [ZkLogin.parse] at h
  cases hbcs : ZkLogin.parseBcs b o n with
  | none => rw [hbcs] at h; cases h
  | some a0 =>
    rw [hbcs] at h; dsimp only at h
    cases hhdr : JwtBase64.decodeAll a0.headerBase64 true with
    | none => rw [hhdr] at h; cases h
    | some hdr =>
      rw [hhdr] at h; dsimp only at h
      generalize hjson : JwtJson.header hdr = jh at h
      rcases jh with ⟨ok, alg, kid⟩; dsimp only at h
      cases hok : ok with
      | false => rw [hok] at h; cases h
      | true =>
        rw [hok] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases halg : alg = "RS256".toUTF8
        · have hbne : (alg != "RS256".toUTF8) = false := by rw [halg]; exact bne_self_eq_false _
          rw [ite_false_pure _ _ _ hbne] at h
          generalize hbits : JwtBase64.decodeBits a0.issValue a0.indexMod4 = db at h
          rcases db with ⟨f1, ext⟩; dsimp only at h
          cases hf1 : f1.isNone with
          | false => rw [hf1] at h; simp only [Bool.not_false, ↓reduceIte] at h; rw [hf1] at h; cases h
          | true =>
            simp only [hf1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            generalize hclm : ZkLogin.extendedClaim ext "iss" = ec at h
            rcases ec with ⟨f2, iss⟩; dsimp only at h
            cases hf2 : f2.isNone with
            | false => rw [hf2] at h; simp only [Bool.not_false, ↓reduceIte] at h; rw [hf2] at h; cases h
            | true =>
              refine ⟨a0, hdr, rfl, hhdr, by rw [hjson]; exact hok, by rw [hjson]; exact halg,
                      by rw [hbits]; exact hf1, by rw [hbits, hclm]; exact hf2, ?_⟩
              rw [ZkLogin.parse, hbcs]; dsimp only; rw [hhdr]; dsimp only
              rw [hjson, hok]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [ite_false_pure _ _ _ hbne, hbits]; dsimp only
              simp only [hf1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hclm]; dsimp only; simp [hf2]
        · rw [ite_true_pure _ _ _ (bne_iff_ne.mpr halg)] at h; cases h

/-- `ZkLogin.address` ALWAYS derives a 32-byte Sui address (both padded and unpadded modes). -/
theorem address_size (iss seed : ByteArray) (padded : Bool) :
    (ZkLogin.address iss seed padded).size = 32 := by
  rw [ZkLogin.address]
  cases padded with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Id.run, Bind.bind, Pure.pure]
    exact blake2b_hash256_size _
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    dsimp only [Id.run, Bind.bind, Pure.pure]
    exact blake2b_hash256_size _

/-- **`ZkLogin.checkEpoch` Exact Epoch-Expiration & Delta-Bound Specification**:
`checkEpoch maxEpoch epoch hasDelta delta = true` iff the current `epoch` has not passed `maxEpoch`
(`epoch ≤ maxEpoch`) AND, when `hasDelta = true`, `maxEpoch` does not exceed `epoch + delta`. -/
theorem checkEpoch_iff (maxEpoch epoch : UInt64) (hasDelta : Bool) (delta : UInt64) :
    ZkLogin.checkEpoch maxEpoch epoch hasDelta delta = true ↔
      epoch ≤ maxEpoch ∧ (hasDelta = true → maxEpoch ≤ epoch + delta) := by
  unfold ZkLogin.checkEpoch
  cases hasDelta with
  | false => simp
  | true =>
    simp only [Bool.true_and, true_implies]
    by_cases hgt : maxEpoch > epoch + delta
    · have hnotle : ¬ (maxEpoch ≤ epoch + delta) := by
        change ¬ (maxEpoch.toNat ≤ (epoch + delta).toNat)
        change (epoch + delta).toNat < maxEpoch.toNat at hgt
        omega
      simp [hgt, hnotle]
    · have hle : maxEpoch ≤ epoch + delta := by
        change maxEpoch.toNat ≤ (epoch + delta).toNat
        change ¬ ((epoch + delta).toNat < maxEpoch.toNat) at hgt
        omega
      simp [hgt, hle]

/-- `ZkLogin.checkEpoch` strictly rejects expired authenticators (`maxEpoch < epoch`). -/
theorem checkEpoch_rejects_expired {maxEpoch epoch : UInt64} (hasDelta : Bool) (delta : UInt64)
    (hexp : maxEpoch < epoch) :
    ZkLogin.checkEpoch maxEpoch epoch hasDelta delta = false := by
  cases hc : ZkLogin.checkEpoch maxEpoch epoch hasDelta delta with
  | false => rfl
  | true =>
    have hle := ((checkEpoch_iff maxEpoch epoch hasDelta delta).mp hc).1
    change epoch.toNat ≤ maxEpoch.toNat at hle
    change maxEpoch.toNat < epoch.toNat at hexp
    omega

/-- `ZkLogin.checkEpoch` strictly rejects authenticators whose `maxEpoch > epoch + delta` when `hasDelta = true`. -/
theorem checkEpoch_rejects_too_far_ahead {maxEpoch epoch delta : UInt64}
    (hfar : maxEpoch > epoch + delta) :
    ZkLogin.checkEpoch maxEpoch epoch true delta = false := by
  unfold ZkLogin.checkEpoch; simp [hfar]

/-- `ZkLogin.normalizeIss` maps the canonical Microsoft common issuer to itself. -/
theorem normalizeIss_microsoft_common :
    ZkLogin.normalizeIss "https://login.microsoftonline.com/v2.0".toUTF8 =
      "https://login.microsoftonline.com/v2.0".toUTF8 := by
  decide

/-- **`ZkLogin.normalizeIss` Idempotence**: applying `normalizeIss` twice yields the same issuer. -/
theorem normalizeIss_idempotent (iss : ByteArray) :
    ZkLogin.normalizeIss (ZkLogin.normalizeIss iss) = ZkLogin.normalizeIss iss := by
  let pre := "https://login.microsoftonline.com/".toUTF8
  let suf := "/v2.0".toUTF8
  by_cases hc : (decide (iss.size ≥ pre.size + suf.size) &&
      iss.extract 0 pre.size == pre &&
      iss.extract (iss.size - suf.size) iss.size == suf) = true
  · have heq : ZkLogin.normalizeIss iss = "https://login.microsoftonline.com/v2.0".toUTF8 := by
      rw [ZkLogin.normalizeIss]; exact ite_true_pure _ _ _ hc
    rw [heq]; exact normalizeIss_microsoft_common
  · have hcf : (decide (iss.size ≥ pre.size + suf.size) &&
        iss.extract 0 pre.size == pre &&
        iss.extract (iss.size - suf.size) iss.size == suf) = false := by
      cases h : decide (iss.size ≥ pre.size + suf.size) &&
          iss.extract 0 pre.size == pre &&
          iss.extract (iss.size - suf.size) iss.size == suf with
      | false => rfl | true => contradiction
    have heq : ZkLogin.normalizeIss iss = iss := by
      rw [ZkLogin.normalizeIss]; exact ite_false_pure _ _ _ hcf
    rw [heq, heq]

private theorem list_forIn_lookup (l : List Nat) (j : ZkLogin.Jwks) (iss kid : ByteArray) :
    (forIn (m := Id) l (none, ()) fun k _ =>
      if (j.iss[k]! == iss && j.kid[k]! == kid) = true then .done (some (some j.n[k]!), ())
      else .yield (none, ())).1 =
    match l.find? (fun k => j.iss[k]! == iss && j.kid[k]! == kid) with
    | some k => some (some j.n[k]!)
    | none => none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.find?_cons]
    cases hc : (j.iss[x]! == iss && j.kid[x]! == kid) with
    | true => dsimp only [Bind.bind, Pure.pure]; simp only [↓reduceIte]
    | false => dsimp only [Bind.bind, Pure.pure]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem jwks_lookup_eq_find (j : ZkLogin.Jwks) (iss kid : ByteArray) :
    j.lookup iss kid =
      match (List.range' 0 j.iss.size 1).find? (fun k => j.iss[k]! == iss && j.kid[k]! == kid) with
      | some k => some j.n[k]!
      | none => none := by
  unfold ZkLogin.Jwks.lookup; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' [0:j.iss.size].start [0:j.iss.size].size [0:j.iss.size].step =
      List.range' 0 j.iss.size 1 := by simp [Std.Legacy.Range.size]
  rw [hr, list_forIn_lookup]
  cases (List.range' 0 j.iss.size 1).find? (fun k => j.iss[k]! == iss && j.kid[k]! == kid) <;> rfl

/-- Looking up any `(iss, kid)` in `Jwks.empty` returns `none`. -/
theorem jwks_lookup_empty (iss kid : ByteArray) :
    ZkLogin.Jwks.empty.lookup iss kid = none := by
  rw [jwks_lookup_eq_find]; rfl

private theorem list_forIn_insert (l : List Nat) (j : ZkLogin.Jwks) (iss kid : ByteArray) :
    (forIn (m := Id) l (none, ()) fun k _ =>
      if (j.iss[k]! == iss && j.kid[k]! == kid) = true then .done (some j, ())
      else .yield (none, ())).1 =
    match l.find? (fun k => j.iss[k]! == iss && j.kid[k]! == kid) with
    | some _ => some j
    | none => none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.find?_cons]
    cases hc : (j.iss[x]! == iss && j.kid[x]! == kid) with
    | true => dsimp only [Bind.bind, Pure.pure]; simp only [↓reduceIte]
    | false => dsimp only [Bind.bind, Pure.pure]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem jwks_insert_eq_find (j : ZkLogin.Jwks) (iss kid n : ByteArray) :
    j.insert iss kid n =
      match (List.range' 0 j.iss.size 1).find? (fun k => j.iss[k]! == iss && j.kid[k]! == kid) with
      | some _ => j
      | none => ⟨j.iss.push iss, j.kid.push kid, j.n.push n⟩ := by
  unfold ZkLogin.Jwks.insert; dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' [0:j.iss.size].start [0:j.iss.size].size [0:j.iss.size].step =
      List.range' 0 j.iss.size 1 := by simp [Std.Legacy.Range.size]
  rw [hr, list_forIn_insert]
  cases (List.range' 0 j.iss.size 1).find? (fun k => j.iss[k]! == iss && j.kid[k]! == kid) <;> rfl

/-- **JWK First-Key-Wins (Rotation Immutability) Invariant**:
If `(iss, kid)` is already present in `j`, `Jwks.insert j iss kid n` leaves the JWK map completely unchanged. -/
theorem jwks_insert_preserves_existing {j : ZkLogin.Jwks} {iss kid n existing : ByteArray}
    (h : j.lookup iss kid = some existing) :
    j.insert iss kid n = j := by
  rw [jwks_lookup_eq_find] at h
  rw [jwks_insert_eq_find]
  cases hf : (List.range' 0 j.iss.size 1).find? (fun k => j.iss[k]! == iss && j.kid[k]! == kid) with
  | none => rw [hf] at h; cases h
  | some k => rfl

/-- **JWK Insert-Then-Lookup Soundness**:
Inserting a new `(iss, kid, n)` into a well-formed `Jwks` map (where `(iss, kid)` is absent) causes
`lookup iss kid` to return `some n`, and leaves all distinct `(iss', kid')` lookups unchanged. -/
theorem jwks_lookup_insert_new {j : ZkLogin.Jwks} {iss kid n : ByteArray}
    (hkid : j.kid.size = j.iss.size) (hn : j.n.size = j.iss.size)
    (hmiss : j.lookup iss kid = none) :
    (j.insert iss kid n).lookup iss kid = some n ∧
    ∀ iss' kid', (iss' ≠ iss ∨ kid' ≠ kid) → (j.insert iss kid n).lookup iss' kid' = j.lookup iss' kid' := by
  have hfind_none : (List.range' 0 j.iss.size 1).find? (fun k => j.iss[k]! == iss && j.kid[k]! == kid) = none := by
    rw [jwks_lookup_eq_find] at hmiss
    cases hf : (List.range' 0 j.iss.size 1).find? (fun k => j.iss[k]! == iss && j.kid[k]! == kid) with
    | none => rfl
    | some k => rw [hf] at hmiss; cases hmiss
  have hins : j.insert iss kid n = ⟨j.iss.push iss, j.kid.push kid, j.n.push n⟩ := by
    rw [jwks_insert_eq_find, hfind_none]
  have hpush_lt : ∀ {α : Type} [Inhabited α] (a : Array α) (v : α) (k : Nat),
      k < a.size → (a.push v)[k]! = a[k]! := by
    intro α _ a v k hk
    rw [getElem!_pos (a.push v) k (by rw [Array.size_push]; omega),
        getElem!_pos a k hk, Array.getElem_push_lt hk]
  have hpush_eq : ∀ {α : Type} [Inhabited α] (a : Array α) (v : α),
      (a.push v)[a.size]! = v := by
    intro α _ a v
    rw [getElem!_pos (a.push v) a.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]
  have hrange_succ : ∀ m : Nat, List.range' 0 (m + 1) 1 = List.range' 0 m 1 ++ [m] := by
    intro m; rw [List.range'_concat]; simp
  have hfind_congr : ∀ (l : List Nat) (p q : Nat → Bool),
      (∀ k, k ∈ l → p k = q k) → l.find? p = l.find? q := by
    intro l p q hpq; induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.find?_cons, List.find?_cons, hpq x (by simp)]
      cases q x with
      | true => rfl
      | false => exact ih (fun k hk => hpq k (by simp [hk]))
  have hfind_app : ∀ (l1 l2 : List Nat) (p : Nat → Bool),
      (l1 ++ l2).find? p = match l1.find? p with | some k => some k | none => l2.find? p := by
    intro l1 l2 p; induction l1 with
    | nil => rfl
    | cons x xs ih =>
      rw [List.cons_append, List.find?_cons, List.find?_cons]
      cases p x with | true => rfl | false => exact ih
  constructor
  · rw [hins, jwks_lookup_eq_find]; dsimp only
    rw [Array.size_push, hrange_succ, hfind_app]
    have hpre : (List.range' 0 j.iss.size 1).find?
        (fun k => (j.iss.push iss)[k]! == iss && (j.kid.push kid)[k]! == kid) = none := by
      rw [hfind_congr _ _ (fun k => j.iss[k]! == iss && j.kid[k]! == kid)]
      · exact hfind_none
      · intro k hk; rw [List.mem_range'] at hk; rcases hk with ⟨m, hm, rfl⟩
        rw [hpush_lt j.iss iss _ (by omega), hpush_lt j.kid kid _ (by omega)]
    rw [hpre]; dsimp only [List.find?]
    have hlast : ((j.iss.push iss)[j.iss.size]! == iss && (j.kid.push kid)[j.iss.size]! == kid) = true := by
      rw [hpush_eq j.iss iss, ← hkid, hpush_eq j.kid kid, beq_self_eq_true, beq_self_eq_true]; rfl
    rw [hlast]; dsimp only
    rw [← hn, hpush_eq j.n n]
  · intro iss' kid' hne
    rw [hins, jwks_lookup_eq_find, jwks_lookup_eq_find]; dsimp only
    rw [Array.size_push, hrange_succ, hfind_app]
    have hpre : (List.range' 0 j.iss.size 1).find?
        (fun k => (j.iss.push iss)[k]! == iss' && (j.kid.push kid)[k]! == kid') =
        (List.range' 0 j.iss.size 1).find? (fun k => j.iss[k]! == iss' && j.kid[k]! == kid') := by
      apply hfind_congr; intro k hk
      rw [List.mem_range'] at hk; rcases hk with ⟨m, hm, rfl⟩
      rw [hpush_lt j.iss iss _ (by omega), hpush_lt j.kid kid _ (by omega)]
    rw [hpre]
    cases hf : (List.range' 0 j.iss.size 1).find? (fun k => j.iss[k]! == iss' && j.kid[k]! == kid') with
    | some k =>
      have hmem : k ∈ List.range' 0 j.iss.size 1 := List.mem_of_find?_eq_some hf
      rw [List.mem_range'] at hmem; rcases hmem with ⟨m, hm, rfl⟩
      dsimp only
      rw [hpush_lt j.n n _ (by omega)]
    | none =>
      dsimp only [List.find?]
      have hlast : ((j.iss.push iss)[j.iss.size]! == iss' && (j.kid.push kid)[j.iss.size]! == kid') = false := by
        rw [hpush_eq j.iss iss, ← hkid, hpush_eq j.kid kid]
        rcases hne with hi | hk
        · have b : (iss == iss') = false := by
            cases h : iss == iss' with | false => rfl | true => rw [beq_iff_eq] at h; exact absurd h.symm hi
          rw [b]; rfl
        · have b : (kid == kid') = false := by
            cases h : kid == kid' with | false => rfl | true => rw [beq_iff_eq] at h; exact absurd h.symm hk
          rw [b, Bool.and_false]
      rw [hlast]

-- ============================================================================
-- Section 4: `proofPoints`, `allInputsHash`, `verify` & Helper Soundness
-- ============================================================================

/-- `ZkLogin.affine1` maps any Jacobian point with `z = 0` to `Groth16.p1Inf`. -/
theorem affine1_z_zero (x y z : Mont.Num) (hz : Mont.isZero z = true) :
    ZkLogin.affine1 x y z = Groth16.p1Inf := by
  rw [ZkLogin.affine1]; exact ite_true_pure _ _ _ hz

/-- `ZkLogin.affine2` maps any Jacobian G2 point with `z = 0` to `Bn254.g2Infinity`. -/
theorem affine2_z_zero (x y z : Bn254.Fq2) (hz : z.isZero = true) :
    ZkLogin.affine2 x y z = Bn254.g2Infinity := by
  rw [ZkLogin.affine2]; exact ite_true_pure _ _ _ hz

/-- `ZkLogin.proofPoints` rejects any authenticator with malformed proof-point vector shapes. -/
theorem proofPoints_rejects_bad_shape {a : ZkLogin.Authenticator}
    (h : a.a.size ≠ 3 ∨ a.bShapeOk = false ∨ a.c.size ≠ 3) :
    ZkLogin.proofPoints a = none := by
  rw [ZkLogin.proofPoints]
  have hc : (a.a.size != 3 || !a.bShapeOk || a.c.size != 3) = true := by
    rcases h with ha | hb | hc'
    · rw [bne_iff_ne.mpr ha]; rfl
    · rw [hb]; simp
    · rw [bne_iff_ne.mpr hc', Bool.or_true]
  exact ite_true_pure _ _ _ hc

/-- **`ZkLogin.proofPoints` Curve & Subgroup Membership Guarantee**:
Whenever `ZkLogin.proofPoints a = some p`:
1. Proof vector shapes are exact: `a.a.size = 3`, `a.bShapeOk = true`, `a.c.size = 3`.
2. `p.a` and `p.c` lie on BN254 `G1`, `p.b` lies on the twist curve `G2`, AND **`p.b` lies in the
   prime-order `G2` subgroup (`Bn254.g2InSubgroup p.b = true`)**. -/
theorem proofPoints_some_invariants {a : ZkLogin.Authenticator} {p : ZkLogin.Proof}
    (h : ZkLogin.proofPoints a = some p) :
    a.a.size = 3 ∧ a.bShapeOk = true ∧ a.c.size = 3 ∧
    Groth16.p1OnCurve p.a = true ∧ Groth16.p1OnCurve p.c = true ∧
    Groth16.p2OnCurve p.b = true ∧ Bn254.g2InSubgroup p.b = true := by
  have hif : ∀ {c : Bool} {k : Option ZkLogin.Proof},
      (if c = true then none else k) = some p → c = false ∧ k = some p := by
    intro c k hk; cases c with | true => cases hk | false => exact ⟨rfl, hk⟩
  rw [ZkLogin.proofPoints] at h
  have ⟨hshape, h⟩ := hif h
  generalize ZkLogin.affine1 a.a[0]! a.a[1]! a.a[2]! = pa at h
  generalize ZkLogin.affine2 ⟨a.b[0]!, a.b[1]!⟩ ⟨a.b[2]!, a.b[3]!⟩ ⟨a.b[4]!, a.b[5]!⟩ = pb at h
  generalize ZkLogin.affine1 a.c[0]! a.c[1]! a.c[2]! = pc at h
  have ⟨honc, h⟩ := hif h
  have ⟨hsub, h⟩ := hif h
  injection h with hp; subst hp
  have ha3 : a.a.size = 3 := by
    by_cases he : a.a.size = 3; exact he
    rw [bne_iff_ne.mpr he] at hshape; cases hshape
  have hbsh : a.bShapeOk = true := by
    cases hb : a.bShapeOk with | true => rfl | false => rw [hb] at hshape; simp at hshape
  have hc3 : a.c.size = 3 := by
    by_cases he : a.c.size = 3; exact he
    rw [bne_iff_ne.mpr he, Bool.or_true] at hshape; cases hshape
  have hpa : Groth16.p1OnCurve pa = true := by
    cases hc : Groth16.p1OnCurve pa with | true => rfl | false => rw [hc] at honc; cases honc
  have hpc : Groth16.p1OnCurve pc = true := by
    cases hc : Groth16.p1OnCurve pc with | true => rfl | false => rw [hc] at honc; simp at honc
  have hpb : Groth16.p2OnCurve pb = true := by
    cases hc : Groth16.p2OnCurve pb with | true => rfl | false => rw [hc] at honc; simp at honc
  have hsg : Bn254.g2InSubgroup pb = true := by
    cases hc : Bn254.g2InSubgroup pb with | true => rfl | false => rw [hc] at hsub; cases hsub
  exact ⟨ha3, hbsh, hc3, hpa, hpc, hpb, hsg⟩

/-- `ZkLogin.allInputsHash` rejects JWT headers longer than `279` (v2) or `248` (v1) bytes. -/
theorem allInputsHash_rejects_long_header (a : ZkLogin.Authenticator) (modulus : ByteArray)
    (big v2 : Bool) (h : a.headerBase64.size > (if v2 then 279 else 248)) :
    ZkLogin.allInputsHash a modulus big v2 = (ZkFail.general "Header too long", Mont.zero) := by
  rw [ZkLogin.allInputsHash]
  exact id_dite_true _ _ _ h

private theorem id_fail_ok_of_if_not_isNone {α : Type} {f : ZkFail.Fail} {x : α}
    {k : Id (ZkFail.Fail × α)}
    (h : (if (!f.isNone) = true then pure (f, x) else k).run.1.isNone = true) :
    f.isNone = true ∧ k.run.1.isNone = true := by
  cases hf : f.isNone with
  | false => simp [hf] at h
  | true => simp [hf] at h; exact ⟨rfl, h⟩

/-- **`ZkLogin.allInputsHash` Complete Soundness Preconditions**:
Whenever `(ZkLogin.allInputsHash a modulus big v2).1.isNone = true`:
1. `a.headerBase64.size ≤ (if v2 then 279 else 248)`.
2. Ephemeral public key length satisfies `32 ≤ a.ephPk.size ≤ 46`.
3. `big = false` (modulus is not oversized).
4. RSA modulus bit length satisfies `ZkLogin.bitLen modulus ≤ (if v2 then 8192 else 2048)`. -/
theorem allInputsHash_ok_preconditions {a : ZkLogin.Authenticator} {modulus : ByteArray} {big v2 : Bool}
    (h : (ZkLogin.allInputsHash a modulus big v2).1.isNone = true) :
    a.headerBase64.size ≤ (if v2 then 279 else 248) ∧
    32 ≤ a.ephPk.size ∧ a.ephPk.size ≤ 46 ∧
    big = false ∧
    ZkLogin.bitLen modulus ≤ (if v2 then 8192 else 2048) := by
  rw [ZkLogin.allInputsHash] at h
  generalize hmh : (if v2 = true then 279 else 248) = maxHeader at h
  generalize (if v2 = true then 186 else 224) = maxIss at h
  generalize hmb : (if v2 = true then 8192 else 2048) = maxBits at h
  have ⟨hhdr_not_gt, h⟩ := id_fail_ok_of_dite rfl h
  generalize ZkLogin.frOfBe a.seed = seed at h
  generalize hsp : ZkLogin.splitToTwoFrs a.ephFlag a.ephPk = sp at h
  rcases sp with ⟨f1, two0, two1⟩
  have ⟨hf1_ok, h⟩ := id_fail_ok_of_if_not_isNone h
  have heph : 32 ≤ a.ephPk.size ∧ a.ephPk.size ≤ 46 := by
    apply (splitToTwoFrs_spec a.ephFlag a.ephPk).2.2.mp
    rw [hsp]; exact hf1_ok
  generalize ZkLogin.frOfNat a.maxEpoch = maxEpoch at h
  generalize ZkLogin.hashAscii a.headerBase64 maxHeader = ha_res at h
  rcases ha_res with ⟨f2, headerF⟩
  have ⟨_, h⟩ := id_fail_ok_of_if_not_isNone h
  have ⟨hbig_f, h⟩ := id_fail_ok_of_if rfl h
  generalize hmod_eq : ZkLogin.hashModulus modulus maxBits = hm_res at h
  rcases hm_res with ⟨f3, modulusF⟩
  have ⟨hf3_ok, _⟩ := id_fail_ok_of_if_not_isNone h
  have hbits : ZkLogin.bitLen modulus ≤ maxBits := by
    by_cases hgt : ZkLogin.bitLen modulus > maxBits
    · have hm := hashModulus_rejects_oversized hgt
      rw [hmod_eq] at hm; injection hm with hf3_inv _; rw [hf3_inv] at hf3_ok; cases hf3_ok
    · omega
  exact ⟨by omega, heph.1, heph.2, hbig_f, hbits⟩

/-- `ZkLogin.verify` returns `jwkNotFound` whenever `(normalizeIss a.iss, a.kid)` is missing from `env.jwks`. -/
theorem verify_rejects_missing_jwk {env : ZkLogin.Env} {a : ZkLogin.Authenticator}
    (h : env.jwks.lookup (ZkLogin.normalizeIss a.iss) a.kid = none) :
    ZkLogin.verify env a = ZkFail.jwkNotFound a.iss a.kid := by
  rw [ZkLogin.verify, h]

/-- `ZkLogin.verify` rejects invalid base64url JWK moduli with `"Invalid Base64 encoded jwk modulus"`. -/
theorem verify_rejects_bad_modulus {env : ZkLogin.Env} {a : ZkLogin.Authenticator} {n : ByteArray}
    (hjwk : env.jwks.lookup (ZkLogin.normalizeIss a.iss) a.kid = some n)
    (hmod : ZkLogin.decodeModulus n = none) :
    ZkLogin.verify env a = ZkFail.general "Invalid Base64 encoded jwk modulus" := by
  rw [ZkLogin.verify, hjwk]; dsimp only; rw [hmod]

/-- `ZkLogin.verify` rejects invalid proof points with `InvalidInput`. -/
theorem verify_rejects_invalid_proof_points {env : ZkLogin.Env} {a : ZkLogin.Authenticator}
    {n modulus : ByteArray} {big : Bool}
    (hjwk : env.jwks.lookup (ZkLogin.normalizeIss a.iss) a.kid = some n)
    (hmod : ZkLogin.decodeModulus n = some (modulus, big))
    (hpt : ZkLogin.proofPoints a = none) :
    ZkLogin.verify env a = ZkFail.invalidInput := by
  rw [ZkLogin.verify, hjwk]; dsimp only; rw [hmod]; dsimp only; rw [hpt]

private theorem verifyVersion_ok_iff (env : ZkLogin.Env) (a : ZkLogin.Authenticator)
    (modulus : ByteArray) (big : Bool) (p : ZkLogin.Proof) (v2 : Bool) :
    (ZkLogin.verifyVersion env a modulus big p v2).isNone = true ↔
      (ZkLogin.allInputsHash a modulus big v2).1.isNone = true ∧
      Groth16.verify (if env.prod then Groth16.prodKey else if v2 then Groth16.testKeyV2 else Groth16.testKeyV1)
        (ZkLogin.fr.leave (ZkLogin.allInputsHash a modulus big v2).2) p.a p.b p.c = true := by
  rw [ZkLogin.verifyVersion]
  generalize ZkLogin.allInputsHash a modulus big v2 = res
  rcases res with ⟨f, h⟩; dsimp only
  cases hf : f.isNone with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, hf, Bool.false_eq_true, false_and]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hv : Groth16.verify (if env.prod then Groth16.prodKey else if v2 then Groth16.testKeyV2 else Groth16.testKeyV1)
        (ZkLogin.fr.leave h) p.a p.b p.c with
    | true => simp [ZkFail.success, ZkFail.Fail.isNone]
    | false => simp [ZkFail.general, ZkFail.Fail.isNone]

/-- **`ZkLogin.verify` Complete Cryptographic & Protocol Soundness Preconditions**:
Whenever `(ZkLogin.verify env a).isNone = true`:
1. JWK lookup under `(normalizeIss a.iss, a.kid)` succeeds (`some n`).
2. `decodeModulus n = some (modulus, false)` (`big = false`, RSA modulus within circuit limits).
3. `proofPoints a = some p`, guaranteeing `p.a, p.c ∈ G1`, `p.b ∈ G2`, AND **`Bn254.g2InSubgroup p.b = true`**.
4. Ephemeral public key size lies in `[32, 46]`.
5. There exists a circuit version `v2` allowed by `env.mode` (`mode = 0 → v2 = false`,
   `mode = 2 → v2 = true`) for which `allInputsHash` succeeds AND `Groth16.verify` accepts. -/
theorem verify_ok_preconditions {env : ZkLogin.Env} {a : ZkLogin.Authenticator}
    (h : (ZkLogin.verify env a).isNone = true) :
    ∃ n modulus p v2,
      env.jwks.lookup (ZkLogin.normalizeIss a.iss) a.kid = some n ∧
      ZkLogin.decodeModulus n = some (modulus, false) ∧
      ZkLogin.proofPoints a = some p ∧
      Groth16.p1OnCurve p.a = true ∧
      Groth16.p1OnCurve p.c = true ∧
      Groth16.p2OnCurve p.b = true ∧
      Bn254.g2InSubgroup p.b = true ∧
      32 ≤ a.ephPk.size ∧ a.ephPk.size ≤ 46 ∧
      (env.mode = 0 → v2 = false) ∧
      (env.mode = 2 → v2 = true) ∧
      (ZkLogin.allInputsHash a modulus false v2).1.isNone = true ∧
      Groth16.verify (if env.prod then Groth16.prodKey else if v2 then Groth16.testKeyV2 else Groth16.testKeyV1)
        (ZkLogin.fr.leave (ZkLogin.allInputsHash a modulus false v2).2) p.a p.b p.c = true := by
  rw [ZkLogin.verify] at h
  cases hjwk : env.jwks.lookup (ZkLogin.normalizeIss a.iss) a.kid with
  | none => rw [hjwk] at h; cases h
  | some n =>
    rw [hjwk] at h; dsimp only at h
    cases hmod : ZkLogin.decodeModulus n with
    | none => rw [hmod] at h; cases h
    | some mb =>
      rcases mb with ⟨modulus, big⟩
      rw [hmod] at h; dsimp only at h
      cases hpt : ZkLogin.proofPoints a with
      | none => rw [hpt] at h; cases h
      | some p =>
        rw [hpt] at h; dsimp only at h
        have ⟨_, _, _, hpa, hpc, hpb, hsg⟩ := proofPoints_some_invariants hpt
        have hfinish : ∀ (v2 : Bool),
            (env.mode = 0 → v2 = false) → (env.mode = 2 → v2 = true) →
            (ZkLogin.verifyVersion env a modulus big p v2).isNone = true →
            ∃ n' modulus' p' v2',
              some n = some n' ∧
              ZkLogin.decodeModulus n' = some (modulus', false) ∧
              some p = some p' ∧
              Groth16.p1OnCurve p'.a = true ∧ Groth16.p1OnCurve p'.c = true ∧
              Groth16.p2OnCurve p'.b = true ∧ Bn254.g2InSubgroup p'.b = true ∧
              32 ≤ a.ephPk.size ∧ a.ephPk.size ≤ 46 ∧
              (env.mode = 0 → v2' = false) ∧ (env.mode = 2 → v2' = true) ∧
              (ZkLogin.allInputsHash a modulus' false v2').1.isNone = true ∧
              Groth16.verify (if env.prod then Groth16.prodKey else if v2' then Groth16.testKeyV2 else Groth16.testKeyV1)
                (ZkLogin.fr.leave (ZkLogin.allInputsHash a modulus' false v2').2) p'.a p'.b p'.c = true := by
          intro v2 hm0 hm2 hvv
          have ⟨hai, hgv⟩ := (verifyVersion_ok_iff env a modulus big p v2).mp hvv
          have ⟨_, he1, he2, hbig, _⟩ := allInputsHash_ok_preconditions hai
          subst hbig
          exact ⟨n, modulus, p, v2, rfl, hmod, rfl, hpa, hpc, hpb, hsg, he1, he2, hm0, hm2, hai, hgv⟩
        by_cases hm0 : env.mode = 0
        · have c0 : (env.mode == 0) = true := by rw [hm0]; rfl
          rw [ite_true_pure _ _ _ c0] at h
          exact hfinish false (fun _ => rfl) (fun h2 => by omega) h
        · have c0 : (env.mode == 0) = false := by
            cases hc : env.mode == 0 with | false => rfl | true => rw [beq_iff_eq] at hc; contradiction
          rw [ite_false_pure _ _ _ c0] at h
          by_cases hm2 : env.mode = 2
          · have c2 : (env.mode == 2) = true := by rw [hm2]; rfl
            rw [ite_true_pure _ _ _ c2] at h
            exact hfinish true (fun h0 => by omega) (fun _ => rfl) h
          · have c2 : (env.mode == 2) = false := by
              cases hc : env.mode == 2 with | false => rfl | true => rw [beq_iff_eq] at hc; contradiction
            rw [ite_false_pure _ _ _ c2] at h
            cases hv2 : (ZkLogin.verifyVersion env a modulus big p true).isNone with
            | true => exact hfinish true (fun h0 => absurd h0 hm0) (fun h2 => absurd h2 hm2) hv2
            | false =>
              rw [ite_false_pure _ _ _ hv2] at h
              exact hfinish false (fun h0 => absurd h0 hm0) (fun h2 => absurd h2 hm2) h

/-- `ZkLogin.nonce` rejects empty ephemeral public-key byte arrays with `InputTooShort(33)`. -/
theorem nonce_rejects_empty {ephPkBytes : ByteArray} (maxEpoch : UInt64) (randomness : ByteArray)
    (h : ephPkBytes.size = 0) :
    ZkLogin.nonce ephPkBytes maxEpoch randomness = (ZkFail.tooShort 33, ByteArray.empty) := by
  rw [ZkLogin.nonce]
  have hc : (ephPkBytes.size == 0) = true := by rw [h]; rfl
  exact ite_true_pure _ _ _ hc

/-- `ZkLogin.genAddressSeed` rejects non-canonical or malformed decimal `salt` strings with `InvalidInput`. -/
theorem genAddressSeed_rejects_bad_salt {salt : ByteArray} (name value aud : ByteArray)
    (h : Groth16.fromDecimal ZkLogin.fr salt = none) :
    ZkLogin.genAddressSeed salt name value aud = (ZkFail.invalidInput, Mont.zero) := by
  rw [ZkLogin.genAddressSeed, h]

/-- Exact characterization of `ZkLogin.checkIss`: succeeds (`isNone = true`) iff `seedDec` decodes
as a canonical `Fr` scalar and `ZkLogin.address iss (frBe seed) true = addr`. -/
theorem checkIss_ok_iff (addr seedDec iss : ByteArray) :
    (ZkLogin.checkIss addr seedDec iss).isNone = true ↔
      ∃ seed, Groth16.fromDecimal ZkLogin.fr seedDec = some seed ∧
              ZkLogin.address iss (ZkLogin.frBe seed) true = addr := by
  rw [ZkLogin.checkIss]
  cases hdec : Groth16.fromDecimal ZkLogin.fr seedDec with
  | none => simp [ZkFail.invalidInput, ZkFail.Fail.isNone]
  | some seed =>
    dsimp only
    by_cases heq : ZkLogin.address iss (ZkLogin.frBe seed) true = addr
    · have hb : (ZkLogin.address iss (ZkLogin.frBe seed) true == addr) = true := beq_iff_eq.mpr heq
      rw [ite_true_pure _ _ _ hb]; simp [heq, ZkFail.success, ZkFail.Fail.isNone]
    · have hb : (ZkLogin.address iss (ZkLogin.frBe seed) true == addr) = false := by
        cases h : ZkLogin.address iss (ZkLogin.frBe seed) true == addr with
        | false => rfl | true => rw [beq_iff_eq] at h; contradiction
      rw [ite_false_pure _ _ _ hb]; simp [heq, ZkFail.invalidProof, ZkFail.Fail.isNone]

end Proofs.CryptoCurve.ZkLogin
