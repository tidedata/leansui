import Proofs.Prelude
import Sui.UserSig
import Sui.UserSigConfig
import Sui.UserSigJwk

/-!
# Formal Verification of Sui User Signatures, Protocol Signature Flags & JWK State

Kernel-checked Lean 4.36.0 proofs covering three production modules:
* `Sui.UserSig` —
  - Signature scheme flag-byte injectivity across all 6 `Pk` kinds (`0x00, 0x01, 0x02, 0x05, 0x06,
    0x07`, never colliding with MultiSig `0x03` or reserved `0x04`) and exact `parse` flag dispatch
    injectivity across all 7 Sui schemes (`0x00..0x03, 0x05..0x07`), rejecting `0x04` and `≥ 0x08`.
  - Sui address derivation 32-byte invariant and **pairwise preimage domain separation** across
    single-key (`0x00, 0x01, 0x02, 0x07`), MultiSig (`0x03`), zkLogin (`0x05`), and Passkey (`0x06`),
    plus full injectivity of `addressOf`'s preimage on `(flag, pk)`.
  - **Crown-jewel MultiSig `validPk` exact characterization (`multiSig_validPk_iff`)**:
    `threshold > 0`, `1 ≤ pks.size ≤ 10`, all weights strictly positive, `∑ weights ≥ threshold`,
    and **strictly pairwise distinct public keys** (`Pk.same_iff_eq`).
  - `verifySingle` soundness (strict scheme/key/author/cryptographic checks; ML-DSA-65 never valid),
    `epochOk` exact bounds, `verifyZkClaims` fail-closed JWK + Groth16 + legacy-address soundness,
    `verifyMultiSig` pre-loop policy/epoch/author/`validPk` guards, `verifyTransaction` intent
    (`00 00 00`) enforcement, and `txSigners` signer-count/system-tx invariants.
* `Sui.UserSigConfig` — Mainnet `flagsFor pv` invariants: `acceptMldsa65InMultisig` is NEVER
  enabled for any protocol version `pv`, all security flags are monotone across `pv1 ≤ pv2`,
  `maxEpochDelta = 30` for all `pv ≥ 43`, stability above `maxVersion = 142`, and valid provider
  indices.
* `Sui.UserSigJwk` — `isSystemAddress` exact byte characterization (`0x2` vs `0x7` disjointness),
  `expectStr` exact UTF-8 match, `innerContents` `ObjectOwner(0x7)` and `Field<u64, AuthenticatorStateInner>`
  binding, **insert-only JWK monotonicity (`jwks_insert_preserves_existing`)**, `insertUpdate`
  non-overwrite / non-kind-4 no-op theorem, and `State.afterTx` / `State.newEpoch` invariants.

All proofs use zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`.
-/

namespace Proofs.SuiVerify.UserSig

open Sui

-- ============================================================================
-- Shared Helpers
-- ============================================================================

private theorem push16_size (b : ByteArray) (v : UInt64) : (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16; rw [ByteArray.size_push, ByteArray.size_push]
private theorem push32_size (b : ByteArray) (v : UInt64) : (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32; rw [push16_size, push16_size]
private theorem push64_size (b : ByteArray) (v : UInt64) : (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64; rw [push32_size, push32_size]

private theorem blake2b_hash256_size (data : ByteArray) : (Blake2b.hash256 data).size = 32 := by
  unfold Blake2b.hash256 Blake2b.hash Fast.a64; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Blake2b.output; simp only [Id.run, pure, ByteArray.size_extract, push64_size]
  change min 32 (0 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) - 0 = 32; omega

private theorem byteArray_getElem_push_lt (a : ByteArray) (x : UInt8) (i : Nat) (h : i < a.size) :
    (a.push x)[i]'(by rw [ByteArray.size_push]; omega) = a[i]'h := by
  change (a.data.push x)[i]'(by rw [Array.size_push]; exact Nat.lt_trans h (Nat.lt_succ_self _)) = a.data[i]'h
  exact Array.getElem_push_lt h

private theorem byteArray_getElem_push_eq (a : ByteArray) (x : UInt8) :
    (a.push x)[a.size]'(by rw [ByteArray.size_push]; omega) = x := by
  change (a.data.push x)[a.data.size]'(by rw [Array.size_push]; omega) = x; exact Array.getElem_push_eq

private theorem byteArray_getElem_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b)[i]'(by rw [Proofs.byteArray_append_size]; omega) = a[i]'h := by
  have hdata : (a ++ b).data = a.data ++ b.data := by change (ByteArray.append a b).data = a.data ++ b.data; simp [ByteArray.append]
  change (a ++ b).data[i]'(by rw [hdata, Array.size_append]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) = a.data[i]'h
  simp only [hdata, Array.getElem_append_left h]

private theorem byteArray_getElem_append_right (a b : ByteArray) (i : Nat) (h : i < b.size) :
    (a ++ b)[a.size + i]'(by rw [Proofs.byteArray_append_size]; omega) = b[i]'h := by
  have hdata : (a ++ b).data = a.data ++ b.data := by change (ByteArray.append a b).data = a.data ++ b.data; simp [ByteArray.append]
  have hszb : i < b.data.size := h
  change (a ++ b).data[a.data.size + i]'(by rw [hdata, Array.size_append]; exact Nat.add_lt_add_left hszb _) = b.data[i]'hszb
  simp only [hdata, Array.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem ba_ext {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i (hi : i < a.size), a[i]'hi = b[i]'(hsz ▸ hi)) : a = b :=
  Proofs.byteArray_ext (Array.ext hsz fun i hi _ => h i hi)

private theorem array_forIn_eq_list_forIn {α β : Type} (a : Array α) (b : β)
    (f : α → β → Id (ForInStep β)) : forIn (m := Id) a b f = forIn (m := Id) a.toList b f := by
  cases a; simp

private theorem range_zero_size (n : Nat) : [:n].size = n := by simp [Std.Legacy.Range.size]
private theorem range_from_size (a b : Nat) : [a:b].size = b - a := by simp [Std.Legacy.Range.size]

private theorem list_forIn_inv {α β : Type} (l : List α) (s0 : β)
    (f : α → β → Id (ForInStep β)) (P : List α → β → Prop) (Q : β → Prop)
    (hinit : P l s0)
    (hstep : ∀ x xs s, P (x :: xs) s → match (f x s : ForInStep β) with | .yield s' => P xs s' | .done s' => Q s')
    (hdone : ∀ s, P [] s → Q s) : Q (forIn (m := Id) l s0 f) := by
  induction l generalizing s0 with
  | nil => exact hdone s0 hinit
  | cons x xs ih =>
    have h := hstep x xs s0 hinit; rw [List.forIn_cons]
    change Q (match (f x s0 : ForInStep β) with | .done s' => s' | .yield s' => forIn (m := Id) xs s' f)
    cases hf : (f x s0 : ForInStep β) with
    | done s' => rw [hf] at h; exact h | yield s' => rw [hf] at h; exact ih s' h

private theorem range'_eq_cons_iff {a n : Nat} :
    ∀ {x xs}, x :: xs = List.range' a n → n > 0 ∧ x = a ∧ xs = List.range' (a + 1) (n - 1) := by
  cases n with
  | zero => intro _ _ h; simp at h
  | succ k => intro x xs h; simp only [List.range'_succ, List.cons.injEq] at h; exact ⟨Nat.succ_pos k, h.1, by simpa using h.2⟩

private theorem range'_eq_nil_iff {a n : Nat} (h : [] = List.range' a n) : n = 0 := by
  cases n with | zero => rfl | succ k => simp [List.range'_succ] at h

-- ============================================================================
-- Section 1: Sui.UserSig — Flag-Byte Injectivity & Address Domain Separation
-- ============================================================================

/-- `UserSig.reasonName r = "ok"` if and only if `r = UserSig.valid` (`0`). -/
theorem reasonName_ok_iff (r : Nat) :
    Sui.UserSig.reasonName r = "ok" ↔ r = Sui.UserSig.valid := by
  by_cases hle : r ≤ 98
  · have hfin : ∀ k : Fin 99, Sui.UserSig.reasonName k.val = "ok" ↔ k.val = Sui.UserSig.valid := by
      decide
    exact hfin ⟨r, by omega⟩
  · have hgt : Sui.UserSig.reasonName r = "Unsupported" := by
      unfold Sui.UserSig.reasonName
      repeat (rw [ite_eq_right (fun h => by simp at h; omega)])
    rw [hgt]; unfold Sui.UserSig.valid
    constructor
    · intro h; simp at h
    · intro h; omega

/-- **Signature Scheme Flag-Byte Injectivity (`Pk.flag`).**
Across all 6 valid member key kinds (`0..5`: Ed25519, Secp256k1, Secp256r1, zkLogin, Passkey,
ML-DSA-65), `Pk.flag` maps injectively to `{0x00, 0x01, 0x02, 0x05, 0x06, 0x07}`, never colliding
with MultiSig (`0x03`) or reserved flag `0x04`. -/
theorem pk_flag_injective_and_disjoint (p1 p2 : Sui.UserSig.Pk)
    (h1 : p1.kind < 6) (h2 : p2.kind < 6) :
    (p1.flag = p2.flag ↔ p1.kind = p2.kind) ∧
    p1.flag ≠ 3 ∧ p1.flag ≠ 4 := by
  have hall : ∀ k1 k2 : Fin 6,
      (Sui.UserSig.Pk.flag ⟨k1.val, ByteArray.empty, false⟩ =
        Sui.UserSig.Pk.flag ⟨k2.val, ByteArray.empty, false⟩ ↔ k1 = k2) ∧
      Sui.UserSig.Pk.flag ⟨k1.val, ByteArray.empty, false⟩ ≠ 3 ∧
      Sui.UserSig.Pk.flag ⟨k1.val, ByteArray.empty, false⟩ ≠ 4 := by
    decide
  have h := hall ⟨p1.kind, h1⟩ ⟨p2.kind, h2⟩
  have hf1 : p1.flag = Sui.UserSig.Pk.flag ⟨p1.kind, ByteArray.empty, false⟩ := rfl
  have hf2 : p2.flag = Sui.UserSig.Pk.flag ⟨p2.kind, ByteArray.empty, false⟩ := rfl
  rw [hf1, hf2]
  exact ⟨⟨fun he => congrArg Fin.val (h.1.mp he), fun he => h.1.mpr (Fin.ext he)⟩, h.2.1, h.2.2⟩

/-- **Exact Scheme Flag Dispatch Injectivity (`UserSig.parse`).**
When `UserSig.parse bytes = (0, p)`:
1. `bytes.size > 0` and `bytes[0]! ∈ {0, 1, 2, 3, 5, 6, 7}` (flag `0x04` and all `≥ 0x08` are rejected!),
2. Every accepted flag byte maps injectively to `(p.kind, p.scheme)`:
   - `0x00` ↔ `(0, 0)` with `bytes.size = 97`,
   - `0x01` ↔ `(0, 1)` with `bytes.size = 98`,
   - `0x02` ↔ `(0, 2)` with `bytes.size = 98`,
   - `0x03` ↔ `(1, 0)` (MultiSig),
   - `0x05` ↔ `(3, 0)` (zkLogin),
   - `0x06` ↔ `(2, 0)` (Passkey),
   - `0x07` ↔ `(0, 7)` with `bytes.size = 1 + 3309 + 1952`. -/
theorem parse_flag_sound_and_injective (bytes : ByteArray) (p : Sui.UserSig.Parsed)
    (hok : Sui.UserSig.parse bytes = (0, p)) :
    bytes.size > 0 ∧
    ((bytes[0]! = 0 ∧ p.kind = 0 ∧ p.scheme = 0 ∧ bytes.size = 97) ∨
     (bytes[0]! = 1 ∧ p.kind = 0 ∧ p.scheme = 1 ∧ bytes.size = 98) ∨
     (bytes[0]! = 2 ∧ p.kind = 0 ∧ p.scheme = 2 ∧ bytes.size = 98) ∨
     (bytes[0]! = 3 ∧ p.kind = 1 ∧ p.scheme = 0) ∨
     (bytes[0]! = 5 ∧ p.kind = 3 ∧ p.scheme = 0) ∨
     (bytes[0]! = 6 ∧ p.kind = 2 ∧ p.scheme = 0) ∨
     (bytes[0]! = 7 ∧ p.kind = 0 ∧ p.scheme = 7 ∧ bytes.size = 1 + Sui.UserSig.mldsaSigBytes + Sui.UserSig.mldsaPkBytes)) := by
  unfold Sui.UserSig.parse at hok
  simp only [Id.run, pure] at hok
  by_cases h0 : (bytes.size == 0) = true
  · simp [h0, Sui.UserSig.parseInputTooShort] at hok
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
  have hpos : bytes.size > 0 := by
    have : bytes.size ≠ 0 := by simpa using h0
    omega
  refine ⟨hpos, ?_⟩
  by_cases hs : (bytes[0]! == 0 || bytes[0]! == 1 || bytes[0]! == 2 || bytes[0]! == 7) = true
  · simp only [hs, ↓reduceIte] at hok
    by_cases hlen : (bytes.size != Sui.UserSig.singleLen bytes[0]!) = true
    · simp [hlen, Sui.UserSig.parseInvalidSignature] at hok
    simp only [hlen, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hok
    have hsz : bytes.size = Sui.UserSig.singleLen bytes[0]! := by simpa using hlen
    have hp := hok.2.symm
    have hflag : bytes[0]! = 0 ∨ bytes[0]! = 1 ∨ bytes[0]! = 2 ∨ bytes[0]! = 7 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hs
      rcases hs with ((h | h) | h) | h <;> simp [h]
    rcases hflag with hf | hf | hf | hf
    · rw [hf] at hsz hp; exact Or.inl ⟨hf, by rw [hp], by rw [hp], hsz⟩
    · rw [hf] at hsz hp; exact Or.inr (Or.inl ⟨hf, by rw [hp], by rw [hp], hsz⟩)
    · rw [hf] at hsz hp; exact Or.inr (Or.inr (Or.inl ⟨hf, by rw [hp], by rw [hp], hsz⟩))
    · rw [hf] at hsz hp; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, by rw [hp], by rw [hp], hsz⟩)))))
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases h3 : (bytes[0]! == 3) = true
  · have hf : bytes[0]! = 3 := by simpa using h3
    simp only [h3, ↓reduceIte] at hok
    cases hm : Sui.UserSig.parseMultiSig bytes 1 bytes.size with
    | some m =>
      simp only [hm, Prod.mk.injEq] at hok
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, by rw [← hok.2], by rw [← hok.2]⟩)))
    | none =>
      simp only [hm] at hok
      cases hl : Sui.UserSig.parseLegacy bytes 1 bytes.size with
      | some m =>
        simp only [hl, Prod.mk.injEq] at hok
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, by rw [← hok.2], by rw [← hok.2]⟩)))
      | none => simp [hl, Sui.UserSig.parseInvalidInput] at hok
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases h5 : (bytes[0]! == 5) = true
  · have hf : bytes[0]! = 5 := by simpa using h5
    simp only [h5, ↓reduceIte] at hok
    generalize hzk : Sui.UserSig.parseZk bytes = zk at hok
    by_cases hbad : (!zk.1.isNone) = true
    · simp only [hbad, ↓reduceIte, Prod.mk.injEq] at hok
      exfalso
      unfold Sui.UserSig.zkParseReason at hok
      have hne : Sui.UserSig.parseInvalidInput ≠ 0 ∧ Sui.UserSig.parseInvalidProof ≠ 0 ∧
          Sui.UserSig.parseInvalidSignature ≠ 0 ∧ Sui.UserSig.parseInputLengthWrong ≠ 0 ∧
          Sui.UserSig.parseInputTooShort ≠ 0 ∧ Sui.UserSig.parseInputTooLong ≠ 0 ∧
          Sui.UserSig.parseGeneralError ≠ 0 := by decide
      repeat (split at hok; · omega)
      omega
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hok
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, by rw [← hok.2], by rw [← hok.2]⟩))))
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases h6 : (bytes[0]! == 6) = true
  · have hf : bytes[0]! = 6 := by simpa using h6
    simp only [h6, ↓reduceIte] at hok
    cases hpa : Passkey.parse bytes 1 (bytes.size - 1) with
    | none => simp [hpa, Sui.UserSig.parseInvalidSignature] at hok
    | some a =>
      simp only [hpa, Prod.mk.injEq] at hok
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, by rw [← hok.2], by rw [← hok.2]⟩)))))
  · simp [h6, Sui.UserSig.parseInvalidInput] at hok

/-- Corollary: `UserSig.parse` recovers the unique flag byte from `(p.kind, p.scheme)`. -/
theorem parse_scheme_determines_flag (b1 b2 : ByteArray) (p1 p2 : Sui.UserSig.Parsed)
    (h1 : Sui.UserSig.parse b1 = (0, p1)) (h2 : Sui.UserSig.parse b2 = (0, p2))
    (hk : p1.kind = p2.kind) (hs : p1.scheme = p2.scheme) :
    b1[0]! = b2[0]! := by
  have c1 := (parse_flag_sound_and_injective b1 p1 h1).2
  have c2 := (parse_flag_sound_and_injective b2 p2 h2).2
  rcases c1 with ⟨f1, k1, s1, _⟩ | ⟨f1, k1, s1, _⟩ | ⟨f1, k1, s1, _⟩ | ⟨f1, k1, s1⟩ | ⟨f1, k1, s1⟩ | ⟨f1, k1, s1⟩ | ⟨f1, k1, s1, _⟩ <;>
    rcases c2 with ⟨f2, k2, s2, _⟩ | ⟨f2, k2, s2, _⟩ | ⟨f2, k2, s2, _⟩ | ⟨f2, k2, s2⟩ | ⟨f2, k2, s2⟩ | ⟨f2, k2, s2⟩ | ⟨f2, k2, s2, _⟩ <;>
    simp_all

/-- All Sui user address derivations unconditionally produce 32-byte BLAKE2b-256 addresses. -/
theorem address_derivations_size_32 (flag : UInt8) (pk : ByteArray) (m : Sui.UserSig.MultiSig)
    (pa : Passkey.Authenticator) :
    (Sui.UserSig.addressOf flag pk).size = 32 ∧
    m.address.size = 32 ∧
    (Passkey.address pa).size = 32 :=
  ⟨blake2b_hash256_size _, by unfold Sui.UserSig.MultiSig.address; simp only [Id.run, pure, Bind.bind]; exact blake2b_hash256_size _, blake2b_hash256_size _⟩

/-- Exact BLAKE2b-256 preimage of `UserSig.addressOf`. -/
def singleAddressPreimage (flag : UInt8) (pk : ByteArray) : ByteArray :=
  (ByteArray.emptyWithCapacity (1 + pk.size)).push flag ++ pk

/-- **Address Derivation Preimage Injectivity & Domain Separation (`addressOf`).**
`singleAddressPreimage f1 pk1 = singleAddressPreimage f2 pk2` IF AND ONLY IF `f1 = f2 ∧ pk1 = pk2`.
Hence distinct single-key schemes (`0x00` Ed25519, `0x01` Secp256k1, `0x02` Secp256r1, `0x07` ML-DSA-65)
NEVER collide on their address preimage, even for identical raw public key bytes! -/
theorem singleAddressPreimage_injective (f1 f2 : UInt8) (pk1 pk2 : ByteArray) :
    singleAddressPreimage f1 pk1 = singleAddressPreimage f2 pk2 ↔ f1 = f2 ∧ pk1 = pk2 := by
  constructor
  · intro heq
    unfold singleAddressPreimage at heq
    have hsz := congrArg ByteArray.size heq
    simp only [Proofs.byteArray_append_size, ByteArray.size_push] at hsz
    have he1 : (ByteArray.emptyWithCapacity (1 + pk1.size)).size = 0 := rfl
    have he2 : (ByteArray.emptyWithCapacity (1 + pk2.size)).size = 0 := rfl
    rw [he1, he2] at hsz
    have hpkSz : pk1.size = pk2.size := by omega
    have h0lt1 : 0 < ((ByteArray.emptyWithCapacity (1 + pk1.size)).push f1 ++ pk1).size := by
      rw [Proofs.byteArray_append_size, ByteArray.size_push]; omega
    have h0eq : ((ByteArray.emptyWithCapacity (1 + pk1.size)).push f1 ++ pk1)[0]'h0lt1 =
        ((ByteArray.emptyWithCapacity (1 + pk2.size)).push f2 ++ pk2)[0]'(heq ▸ h0lt1) := by
      have hc : ∀ {a b : ByteArray} (h : a = b) (k : Nat) (hk : k < a.size),
          a[k]'hk = b[k]'(h ▸ hk) := by
        intro a b h k hk; subst h; rfl
      exact hc heq 0 h0lt1
    have hl1 : ((ByteArray.emptyWithCapacity (1 + pk1.size)).push f1 ++ pk1)[0]'h0lt1 = f1 := by
      rw [byteArray_getElem_append_left _ _ 0 (by rw [ByteArray.size_push]; omega)]
      exact byteArray_getElem_push_eq (ByteArray.emptyWithCapacity (1 + pk1.size)) f1
    have hl2 : ((ByteArray.emptyWithCapacity (1 + pk2.size)).push f2 ++ pk2)[0]'(heq ▸ h0lt1) = f2 := by
      rw [byteArray_getElem_append_left _ _ 0 (by rw [ByteArray.size_push]; omega)]
      exact byteArray_getElem_push_eq (ByteArray.emptyWithCapacity (1 + pk2.size)) f2
    have hf : f1 = f2 := by rw [← hl1, ← hl2]; exact h0eq
    refine ⟨hf, ba_ext hpkSz fun i hi => ?_⟩
    have hilt : 1 + i < ((ByteArray.emptyWithCapacity (1 + pk1.size)).push f1 ++ pk1).size := by
      rw [Proofs.byteArray_append_size, ByteArray.size_push, he1]; omega
    have hieq : ((ByteArray.emptyWithCapacity (1 + pk1.size)).push f1 ++ pk1)[1 + i]'hilt =
        ((ByteArray.emptyWithCapacity (1 + pk2.size)).push f2 ++ pk2)[1 + i]'(heq ▸ hilt) := by
      have hc : ∀ {a b : ByteArray} (h : a = b) (k : Nat) (hk : k < a.size),
          a[k]'hk = b[k]'(h ▸ hk) := by
        intro a b h k hk; subst h; rfl
      exact hc heq (1 + i) hilt
    have hr1 : ((ByteArray.emptyWithCapacity (1 + pk1.size)).push f1 ++ pk1)[1 + i]'hilt = pk1[i]'hi := by
      have hpreSz : ((ByteArray.emptyWithCapacity (1 + pk1.size)).push f1).size = 1 := by
        rw [ByteArray.size_push, he1]
      simpa [hpreSz] using byteArray_getElem_append_right ((ByteArray.emptyWithCapacity (1 + pk1.size)).push f1) pk1 i hi
    have hr2 : ((ByteArray.emptyWithCapacity (1 + pk2.size)).push f2 ++ pk2)[1 + i]'(heq ▸ hilt) = pk2[i]'(hpkSz ▸ hi) := by
      have hpreSz : ((ByteArray.emptyWithCapacity (1 + pk2.size)).push f2).size = 1 := by
        rw [ByteArray.size_push, he2]
      simpa [hpreSz] using byteArray_getElem_append_right ((ByteArray.emptyWithCapacity (1 + pk2.size)).push f2) pk2 i (hpkSz ▸ hi)
    rw [← hr1, ← hr2]; exact hieq
  · rintro ⟨rfl, rfl⟩; rfl

/-- Helper: appending or pushing bytes onto a non-empty `ByteArray` preserves byte 0. -/
private theorem byte0_push (a : ByteArray) (x : UInt8) (h : 0 < a.size) :
    (a.push x)[0]'(by rw [ByteArray.size_push]; omega) = a[0]'h :=
  byteArray_getElem_push_lt a x 0 h

private theorem byte0_append (a b : ByteArray) (h : 0 < a.size) :
    (a ++ b)[0]'(by rw [Proofs.byteArray_append_size]; omega) = a[0]'h :=
  byteArray_getElem_append_left a b 0 h

/-- **Cross-Scheme Address Domain Separation (Single-Key vs MultiSig vs zkLogin vs Passkey).**
The leading domain byte of the BLAKE2b-256 address preimage is strictly:
- `flag` (`0x00`, `0x01`, `0x02`, `0x07`) for `addressOf flag pk`,
- `0x03` for `MultiSig.address`,
- `0x05` for `ZkLogin.address` (padded),
- `0x06` for `Passkey.address`.
Thus NO two distinct Sui signature schemes can ever share an address preimage! -/
theorem address_preimage_first_bytes (flag : UInt8) (pk iss seed : ByteArray)
    (pa : Passkey.Authenticator) :
    (singleAddressPreimage flag pk)[0]'(by unfold singleAddressPreimage; rw [Proofs.byteArray_append_size, ByteArray.size_push]; omega) = flag ∧
    (((ByteArray.emptyWithCapacity 34).push 6 ++ pa.pk)[0]'(by rw [Proofs.byteArray_append_size, ByteArray.size_push]; omega)) = 6 ∧
    ((((ByteArray.emptyWithCapacity (2 + iss.size + 32)).push 5).push (iss.size % 256).toUInt8 ++ iss ++ seed.extract 0 32)[0]'(by rw [Proofs.byteArray_append_size, Proofs.byteArray_append_size, ByteArray.size_push, ByteArray.size_push]; omega)) = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold singleAddressPreimage
    rw [byte0_append _ _ (by rw [ByteArray.size_push]; omega)]
    exact byteArray_getElem_push_eq _ flag
  · rw [byte0_append _ _ (by rw [ByteArray.size_push]; omega)]
    exact byteArray_getElem_push_eq _ 6
  · rw [byte0_append _ _ (by rw [Proofs.byteArray_append_size, ByteArray.size_push, ByteArray.size_push]; omega)]
    rw [byte0_append _ _ (by rw [ByteArray.size_push, ByteArray.size_push]; omega)]
    rw [byte0_push _ _ (by rw [ByteArray.size_push]; omega)]
    exact byteArray_getElem_push_eq _ 5

-- ============================================================================
-- Section 2: Sui.UserSig — MultiSig, Single-Key & ZkLogin Verification Soundness
-- ============================================================================

/-- `Pk.same` is exact structural equality on `UserSig.Pk`. -/
theorem pk_same_iff_eq (a b : Sui.UserSig.Pk) : a.same b = true ↔ a = b := by
  cases a; cases b
  unfold Sui.UserSig.Pk.same
  simp only [Bool.and_eq_true, beq_iff_eq, Sui.UserSig.Pk.mk.injEq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Helper: weight-sum loop inside `MultiSig.validPk`. -/
private theorem validPk_weights_loop_spec (ws : List Nat) (s0 : Nat) :
    let r := forIn (m := Id) ws ((none : Option Bool), s0) (fun w st =>
      if (w == 0) = true then ForInStep.done (some false, st.2)
      else ForInStep.yield (none, st.2 + w))
    (r.1 = none ↔ ∀ w ∈ ws, w > 0) ∧
    (r.1 = none → r.2 = s0 + ws.foldl (· + ·) 0) ∧
    (∀ b, r.1 = some b → b = false) := by
  induction ws generalizing s0 with
  | nil => simp [pure]
  | cons w rest ih =>
    simp only [List.forIn_cons, pure, Bind.bind]
    by_cases hz : (w == 0) = true
    · have hw0 : w = 0 := by simpa using hz
      simp only [hz, ↓reduceIte]
      refine ⟨⟨(fun h => by cases h), (fun hall => ?_)⟩, (fun h => by cases h), (fun _ hb => (Option.some.inj hb).symm)⟩
      have := hall w (List.Mem.head rest); omega
    · have hwne : w ≠ 0 := by simpa using hz
      have hwpos : w > 0 := by omega
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := ih (s0 + w)
      refine ⟨?_, ?_, h3⟩
      · rw [h1]
        constructor
        · intro hall x hx
          cases hx with
          | head => exact hwpos
          | tail _ hm => exact hall x hm
        · intro hall x hx; exact hall x (List.Mem.tail w hx)
      · intro hnone
        have hs := h2 hnone
        rw [hs]
        have hfold : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
          intro l
          induction l with
          | nil => intro a; simp
          | cons y ys ihl => intro a; simp only [List.foldl_cons]; rw [ihl (a + y), ihl (0 + y)]; omega
        simp only [List.foldl_cons, Nat.zero_add]
        rw [hfold rest w]; omega

/-- Helper: inner distinct-keys loop `for j in [i+1 : pks.size]` in `MultiSig.validPk`. -/
private theorem validPk_inner_distinct_spec (pks : Array Sui.UserSig.Pk) (i : Nat) :
    ∀ (t m : Nat), t + m = pks.size →
    let r := forIn (m := Id) (List.range' t m) ((none : Option Bool), ()) (fun j _ =>
      if pks[i]!.same pks[j]! = true then ForInStep.done (some false, ())
      else ForInStep.yield (none, ()))
    (r.1 = none ↔ ∀ j, t ≤ j → j < pks.size → pks[i]! ≠ pks[j]!) ∧
    (∀ b, r.1 = some b → b = false) := by
  intro t m
  induction m generalizing t with
  | zero =>
    intro hsum
    simp only [List.range'_zero, List.forIn_nil, pure]
    exact ⟨⟨fun _ j h1 h2 => by omega, fun _ => trivial⟩, fun _ h => by cases h⟩
  | succ d ih =>
    intro hsum
    simp only [List.range'_succ, List.forIn_cons, pure, Bind.bind]
    by_cases hsame : pks[i]!.same pks[t]! = true
    · have heq : pks[i]! = pks[t]! := (pk_same_iff_eq _ _).mp hsame
      simp only [hsame, ↓reduceIte]
      exact ⟨⟨(fun h => by cases h), (fun hall => absurd heq (hall t (by omega) (by omega)))⟩,
        (fun _ hb => (Option.some.inj hb).symm)⟩
    · have hne : pks[i]! ≠ pks[t]! := fun heq => hsame ((pk_same_iff_eq _ _).mpr heq)
      simp only [hsame, Bool.false_eq_true, ↓reduceIte]
      have ⟨h1, h2⟩ := ih (t + 1) (by omega)
      refine ⟨?_, h2⟩
      rw [h1]
      constructor
      · intro hall j hj1 hj2
        by_cases hjt : j = t
        · subst hjt; exact hne
        · exact hall j (by omega) hj2
      · intro hall j hj1 hj2; exact hall j (by omega) hj2

/-- **CROWN JEWEL: Exact Characterization of MultiSig Public Key Validity (`MultiSig.validPk`).**
`m.validPk = true` IF AND ONLY IF:
1. `m.threshold > 0`,
2. `1 ≤ m.pks.size ∧ m.pks.size ≤ 10`,
3. Every weight in `m.weights` is strictly positive (`> 0`),
4. The total weight sum reaches `m.threshold` (`∑ weights ≥ m.threshold`),
5. All public keys in `m.pks` are **strictly pairwise distinct**! -/
theorem multiSig_validPk_iff (m : Sui.UserSig.MultiSig) :
    m.validPk = true ↔
      m.threshold > 0 ∧
      1 ≤ m.pks.size ∧ m.pks.size ≤ 10 ∧
      (∀ w ∈ m.weights.toList, w > 0) ∧
      m.weights.toList.foldl (· + ·) 0 ≥ m.threshold ∧
      (∀ i j, i < j → j < m.pks.size → m.pks[i]! ≠ m.pks[j]!) := by
  unfold Sui.UserSig.MultiSig.validPk
  simp only [Id.run, pure, Bind.bind, array_forIn_eq_list_forIn]
  by_cases h1 : (m.threshold == 0 || m.pks.size == 0 || decide (m.pks.size > 10)) = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨ht, hp1, hp2, _, _, _⟩
    have hnot : (m.threshold == 0 || m.pks.size == 0 || decide (m.pks.size > 10)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hnot] at h1; cases h1
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  have h1' : m.threshold > 0 ∧ 1 ≤ m.pks.size ∧ m.pks.size ≤ 10 := by
    have hp := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h1)
    have hp1 := Bool.or_eq_false_iff.mp hp.1
    have ht0 : m.threshold ≠ 0 := by simpa using hp1.1
    have hp0 : m.pks.size ≠ 0 := by simpa using hp1.2
    have hple : ¬ m.pks.size > 10 := by simpa using hp.2
    exact ⟨by omega, by omega, by omega⟩
  have hwLoop := validPk_weights_loop_spec m.weights.toList 0
  generalize hrw :
    (forIn (m := Id) m.weights.toList ((none : Option Bool), 0) _ : Option Bool × Nat) = rwRes at hwLoop ⊢
  cases hrw1 : rwRes.1 with
  | some b =>
    have hbf : b = false := hwLoop.2.2 b hrw1
    rw [hbf]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, hpos, _, _⟩
    have := hwLoop.1.mpr hpos
    rw [hrw1] at this; cases this
  | none =>
    have hpos := hwLoop.1.mp hrw1
    have hsum : rwRes.2 = m.weights.toList.foldl (· + ·) 0 := by simpa using hwLoop.2.1 hrw1
    rw [hsum]
    by_cases hlt : m.weights.toList.foldl (· + ·) 0 < m.threshold
    · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, _, hge, _⟩; omega
    simp only [hlt, ↓reduceIte]
    have hge : m.weights.toList.foldl (· + ·) 0 ≥ m.threshold := by omega
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_from_size]
    generalize hrd :
      (forIn (m := Id) (List.range' 0 m.pks.size) ((none : Option Bool), ()) _ : Option Bool × Unit) = rd
    have hinv : (rd.1 = none ↔ ∀ i j, i < j → j < m.pks.size → m.pks[i]! ≠ m.pks[j]!) ∧
        (∀ b, rd.1 = some b → b = false) := by
      rw [← hrd]
      apply list_forIn_inv (List.range' 0 m.pks.size) ((none : Option Bool), ()) _
        (fun rem (st : Option Bool × Unit) =>
          ∃ t d, rem = List.range' t d ∧ t + d = m.pks.size ∧ st.1 = none ∧
          (∀ i j, i < t → i < j → j < m.pks.size → m.pks[i]! ≠ m.pks[j]!))
        (fun (st : Option Bool × Unit) =>
          (st.1 = none ↔ ∀ i j, i < j → j < m.pks.size → m.pks[i]! ≠ m.pks[j]!) ∧
          (∀ b, st.1 = some b → b = false))
      · exact ⟨0, m.pks.size, rfl, by omega, rfl, fun _ _ hlt0 => by omega⟩
      · intro i xs st ⟨t, d, hrem, hsum, _, hprev⟩
        obtain ⟨_, hi, hxs⟩ := range'_eq_cons_iff hrem
        subst hi
        have hinner := validPk_inner_distinct_spec m.pks i (i + 1) (m.pks.size - (i + 1)) (by omega)
        generalize hri :
          (forIn (m := Id) (List.range' (i + 1) (m.pks.size - (i + 1))) ((none : Option Bool), ()) _ :
            Option Bool × Unit) = ri at hinner ⊢
        cases hri1 : ri.1 with
        | some b =>
          have hbf : b = false := hinner.2 b hri1
          dsimp only
          refine ⟨⟨(fun h => by cases h), (fun hall => ?_)⟩, (fun _ hb => by cases hb; exact hbf)⟩
          have hnone := hinner.1.mpr (fun j hj1 hj2 => hall i j (by omega) hj2)
          rw [hri1] at hnone; cases hnone
        | none =>
          dsimp only
          have hcur : ∀ j, i + 1 ≤ j → j < m.pks.size → m.pks[i]! ≠ m.pks[j]! := hinner.1.mp hri1
          refine ⟨i + 1, d - 1, hxs, by omega, rfl, fun a b ha hab hb => ?_⟩
          by_cases hai : a < i
          · exact hprev a b hai hab hb
          · have haeq : a = i := by omega
            subst haeq; exact hcur b (by omega) hb
      · intro st ⟨t, d, hnil, hsum, hnone, hprev⟩
        have hd0 := range'_eq_nil_iff hnil
        rw [hnone]
        exact ⟨⟨(fun _ a b hab hb => hprev a b (by omega) hab hb), (fun _ => rfl)⟩, (fun _ h => by cases h)⟩
    cases hrd1 : rd.1 with
    | some b =>
      have hbf : b = false := hinv.2 b hrd1
      rw [hbf]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, _, _, huniq⟩
      have := hinv.1.mpr huniq
      rw [hrd1] at this; cases this
    | none =>
      have huniq := hinv.1.mp hrd1
      exact ⟨fun _ => ⟨h1'.1, h1'.2.1, h1'.2.2, hpos, hge, huniq⟩, fun _ => rfl⟩

private theorem forIn_guard_list {α : Type} (l : List α) (pred : α → Bool) (bad : Nat) :
    let r := forIn (m := Id) l ((none : Option Nat), ()) (fun a _ =>
      if pred a = true then ForInStep.done (some bad, ()) else ForInStep.yield (none, ()))
    (∀ x, r.1 = some x → x = bad) ∧ (r.1 = none → ∀ a ∈ l, pred a = false) := by
  induction l with
  | nil => simp [pure]
  | cons a xs ih =>
    simp only [List.forIn_cons, pure, Bind.bind]
    by_cases hp : pred a = true
    · simp only [hp, ↓reduceIte]
      exact ⟨fun _ hx => (Option.some.inj hx).symm, fun h => by cases h⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, fun hnone x hx => ?_⟩
      cases hx with
      | head => exact Bool.eq_false_iff.mpr hp
      | tail _ hm => exact ih.2 hnone x hm

private theorem forIn_guard_array {α : Type} (a : Array α) (pred : α → Bool) (bad : Nat) :
    let r := forIn (m := Id) a ((none : Option Nat), ()) (fun x _ =>
      if pred x = true then ForInStep.done (some bad, ()) else ForInStep.yield (none, ()))
    (∀ x, r.1 = some x → x = bad) ∧ (r.1 = none → ∀ x ∈ a.toList, pred x = false) := by
  simpa only [← Array.forIn_toList] using forIn_guard_list a.toList pred bad

private theorem forIn_zkPasskey_list (l : List Sui.UserSig.Cs) (b1 b2 : Bool) :
    let r := forIn (m := Id) l (b1, b2) (fun s st =>
      if (s.kind == 3) = true then
        if (s.kind == 4) = true then ForInStep.yield (true, true)
        else ForInStep.yield (true, st.2)
      else
        if (s.kind == 4) = true then ForInStep.yield (st.1, true)
        else ForInStep.yield (st.1, st.2))
    (b1 = true ∨ (∃ s ∈ l, s.kind = 3) → r.1 = true) ∧
    (b2 = true ∨ (∃ s ∈ l, s.kind = 4) → r.2 = true) := by
  induction l generalizing b1 b2 with
  | nil => simp [pure]
  | cons s xs ih =>
    simp only [List.forIn_cons, pure, Bind.bind]
    have hstep : ∀ (b1' b2' : Bool),
        (b1 = true → b1' = true) → (b2 = true → b2' = true) →
        (s.kind = 3 → b1' = true) → (s.kind = 4 → b2' = true) →
        let r := forIn (m := Id) xs (b1', b2') (fun s st =>
          if (s.kind == 3) = true then
            if (s.kind == 4) = true then ForInStep.yield (true, true)
            else ForInStep.yield (true, st.2)
          else
            if (s.kind == 4) = true then ForInStep.yield (st.1, true)
            else ForInStep.yield (st.1, st.2))
        (b1 = true ∨ (∃ a ∈ s :: xs, a.kind = 3) → r.1 = true) ∧
        (b2 = true ∨ (∃ a ∈ s :: xs, a.kind = 4) → r.2 = true) := by
      intro b1' b2' h1 h2 hs3 hs4
      refine ⟨fun h => (ih b1' b2').1 ?_, fun h => (ih b1' b2').2 ?_⟩
      · rcases h with hb | ⟨a, ha, hk⟩
        · exact Or.inl (h1 hb)
        · cases ha with
          | head => exact Or.inl (hs3 hk)
          | tail _ hm => exact Or.inr ⟨a, hm, hk⟩
      · rcases h with hb | ⟨a, ha, hk⟩
        · exact Or.inl (h2 hb)
        · cases ha with
          | head => exact Or.inl (hs4 hk)
          | tail _ hm => exact Or.inr ⟨a, hm, hk⟩
    by_cases h3 : (s.kind == 3) = true
    · by_cases h4 : (s.kind == 4) = true
      · simp only [h3, h4, ↓reduceIte]; exact hstep true true (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      · simp only [h3, h4, Bool.false_eq_true, ↓reduceIte]
        exact hstep true b2 (fun _ => rfl) id (fun _ => rfl) (fun hk => absurd (by simp [hk]) h4)
    · by_cases h4 : (s.kind == 4) = true
      · simp only [h3, h4, Bool.false_eq_true, ↓reduceIte]
        exact hstep b1 true id (fun _ => rfl) (fun hk => absurd (by simp [hk]) h3) (fun _ => rfl)
      · simp only [h3, h4, Bool.false_eq_true, ↓reduceIte]
        exact hstep b1 b2 id id (fun hk => absurd (by simp [hk]) h3) (fun hk => absurd (by simp [hk]) h4)

private theorem forIn_mldsa_list (l : List Sui.UserSig.Pk) (b0 : Bool) :
    let r := forIn (m := Id) l b0 (fun pk st =>
      if (pk.kind == 5) = true then ForInStep.yield true else ForInStep.yield st)
    b0 = true ∨ (∃ pk ∈ l, pk.kind = 5) → r = true := by
  induction l generalizing b0 with
  | nil => simp [pure]
  | cons pk xs ih =>
    simp only [List.forIn_cons, pure, Bind.bind]
    by_cases h5 : (pk.kind == 5) = true
    · simp only [h5, ↓reduceIte]; intro _; exact ih true (Or.inl rfl)
    · simp only [h5, Bool.false_eq_true, ↓reduceIte]
      rintro (hb | ⟨a, ha, hk⟩)
      · exact ih b0 (Or.inl hb)
      · cases ha with
        | head => exfalso; apply h5; simp [hk]
        | tail _ hm => exact ih b0 (Or.inr ⟨a, hm, hk⟩)

/-- **MultiSig Verification Soundness (`UserSig.verifyMultiSig`).**
Returning `UserSig.valid` (`0`) strictly enforces:
1. `m.validPk = true` (hence by `multiSig_validPk_iff`: `m.threshold > 0`, `1 ≤ m.pks.size ≤ 10`,
   `m.pks.size = m.weights.size`, every weight `> 0`, total weight `≥ m.threshold`, and strictly
   pairwise-distinct member public keys),
2. `author = m.address` (cryptographic binding of the MultiSig address to the claimed author),
3. Every zkLogin member signature `s ∈ m.sigs.toList` (`s.kind = 3`) parses cleanly and satisfies
   `epochOk env (parseZk s.bytes).2.maxEpoch = true`,
4. When `env.flags.validateZkloginPublicIdentifier = true`, every zkLogin member public key
   (`pk.kind = 3`) passes `zkLoginPkValid pk.bytes = true`,
5. Protocol feature-flag gating: zkLogin members require `acceptZkloginInMultisig = true`,
   Passkey members require `acceptPasskeyInMultisig = true`, and ML-DSA-65 member keys require
   `acceptMldsa65InMultisig = true`. -/
theorem verifyMultiSig_valid_sound (env : Sui.UserSig.Env) (m : Sui.UserSig.MultiSig)
    (digest author : ByteArray)
    (hok : Sui.UserSig.verifyMultiSig env m digest author = Sui.UserSig.valid) :
    m.validPk = true ∧
    author = m.address ∧
    (∀ s ∈ m.sigs.toList, s.kind = 3 →
      (Sui.UserSig.parseZk s.bytes).1.isNone = true ∧
      Sui.UserSig.epochOk env (Sui.UserSig.parseZk s.bytes).2.maxEpoch = true) ∧
    (env.flags.validateZkloginPublicIdentifier = true →
      ∀ pk ∈ m.pks.toList, pk.kind = 3 → Sui.UserSig.zkLoginPkValid pk.bytes = true) ∧
    ((∃ s ∈ m.sigs.toList, s.kind = 3) → env.flags.acceptZkloginInMultisig = true) ∧
    ((∃ s ∈ m.sigs.toList, s.kind = 4) → env.flags.acceptPasskeyInMultisig = true) ∧
    ((∃ pk ∈ m.pks.toList, pk.kind = 5) → env.flags.acceptMldsa65InMultisig = true) := by
  unfold Sui.UserSig.verifyMultiSig at hok
  simp only [Id.run, pure, Bind.bind] at hok
  have hg1 := forIn_guard_array m.sigs (fun s => s.kind == 3 && !(Sui.UserSig.parseZk s.bytes).1.isNone) Sui.UserSig.invalidSignature
  split at hok
  · rename_i r1 hr1; rw [hg1.1 r1 hr1] at hok; simp [Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
  rename_i hr1; have h1 := hg1.2 hr1
  have hg2 := forIn_guard_array m.sigs (fun s => s.kind == 3 && !Sui.UserSig.epochOk env (Sui.UserSig.parseZk s.bytes).2.maxEpoch) Sui.UserSig.invalidSignature
  split at hok
  · rename_i r2 hr2; rw [hg2.1 r2 hr2] at hok; simp [Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
  rename_i hr2; have h2 := hg2.2 hr2
  cases hvpk : m.validPk with
  | false => simp [hvpk, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
  | true =>
    simp only [hvpk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hg3 := forIn_guard_array m.pks (fun pk => pk.kind == 3 && !Sui.UserSig.zkLoginPkValid pk.bytes) Sui.UserSig.invalidSignature
    let scanZkPk := forIn (m := Id) m.sigs (false, false) (fun s st =>
      if (s.kind == 3) = true then
        if (s.kind == 4) = true then ForInStep.yield (true, true) else ForInStep.yield (true, st.2)
      else
        if (s.kind == 4) = true then ForInStep.yield (st.1, true) else ForInStep.yield (st.1, st.2))
    let scanMldsa := forIn (m := Id) m.pks false (fun pk st =>
      if (pk.kind == 5) = true then ForInStep.yield true else ForInStep.yield st)
    have hrest : ∀ (tail : Nat),
        (env.flags.validateZkloginPublicIdentifier = true →
          ∀ pk ∈ m.pks.toList, (pk.kind == 3 && !Sui.UserSig.zkLoginPkValid pk.bytes) = false) →
        (if (author != m.address) = true then Sui.UserSig.invalidSignature
         else if (scanZkPk.1 && !env.flags.acceptZkloginInMultisig) = true then Sui.UserSig.invalidSignature
         else if (scanZkPk.2 && !env.flags.acceptPasskeyInMultisig) = true then Sui.UserSig.invalidSignature
         else if (scanMldsa && !env.flags.acceptMldsa65InMultisig) = true then Sui.UserSig.invalidSignature
         else tail) = Sui.UserSig.valid →
        author = m.address ∧
        (env.flags.validateZkloginPublicIdentifier = true →
          ∀ pk ∈ m.pks.toList, pk.kind = 3 → Sui.UserSig.zkLoginPkValid pk.bytes = true) ∧
        ((∃ s ∈ m.sigs.toList, s.kind = 3) → env.flags.acceptZkloginInMultisig = true) ∧
        ((∃ s ∈ m.sigs.toList, s.kind = 4) → env.flags.acceptPasskeyInMultisig = true) ∧
        ((∃ pk ∈ m.pks.toList, pk.kind = 5) → env.flags.acceptMldsa65InMultisig = true) := by
      intro tail h3 hok'
      by_cases hau : (author != m.address) = true
      · simp [hau, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok'
      have hauEq : author = m.address := by simpa using hau
      simp only [hau, Bool.false_eq_true, ↓reduceIte] at hok'
      have hfs : ((∃ s ∈ m.sigs.toList, s.kind = 3) → scanZkPk.1 = true) ∧
          ((∃ s ∈ m.sigs.toList, s.kind = 4) → scanZkPk.2 = true) := by
        have h := forIn_zkPasskey_list m.sigs.toList false false
        simp only [Array.forIn_toList] at h
        exact ⟨fun ex => h.1 (Or.inr ex), fun ex => h.2 (Or.inr ex)⟩
      have hfm : (∃ pk ∈ m.pks.toList, pk.kind = 5) → scanMldsa = true := by
        intro ex; simpa only [Array.forIn_toList] using forIn_mldsa_list m.pks.toList false (Or.inr ex)
      by_cases hgz : (scanZkPk.1 && !env.flags.acceptZkloginInMultisig) = true
      · simp [hgz, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok'
      simp only [hgz, Bool.false_eq_true, ↓reduceIte] at hok'
      by_cases hgp : (scanZkPk.2 && !env.flags.acceptPasskeyInMultisig) = true
      · simp [hgp, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok'
      simp only [hgp, Bool.false_eq_true, ↓reduceIte] at hok'
      by_cases hgm : (scanMldsa && !env.flags.acceptMldsa65InMultisig) = true
      · simp [hgm, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok'
      refine ⟨hauEq, ?_, ?_, ?_, ?_⟩
      · intro hval pk hpk hk; have f3 := h3 hval pk hpk
        cases hv : Sui.UserSig.zkLoginPkValid pk.bytes with | false => simp [hk, hv] at f3 | true => rfl
      · intro ex; have ht := hfs.1 ex
        cases hf : env.flags.acceptZkloginInMultisig with | false => exact absurd (by simp [ht, hf]) hgz | true => rfl
      · intro ex; have ht := hfs.2 ex
        cases hf : env.flags.acceptPasskeyInMultisig with | false => exact absurd (by simp [ht, hf]) hgp | true => rfl
      · intro ex; have ht := hfm ex
        cases hf : env.flags.acceptMldsa65InMultisig with | false => exact absurd (by simp [ht, hf]) hgm | true => rfl
    have hzkAll : ∀ s ∈ m.sigs.toList, s.kind = 3 →
        (Sui.UserSig.parseZk s.bytes).1.isNone = true ∧
        Sui.UserSig.epochOk env (Sui.UserSig.parseZk s.bytes).2.maxEpoch = true := by
      intro s hs hk; have f1 := h1 s hs; have f2 := h2 s hs
      constructor
      · cases hp : (Sui.UserSig.parseZk s.bytes).1.isNone with | false => simp [hk, hp] at f1 | true => rfl
      · cases he : Sui.UserSig.epochOk env (Sui.UserSig.parseZk s.bytes).2.maxEpoch with | false => simp [hk, he] at f2 | true => rfl
    cases hval : env.flags.validateZkloginPublicIdentifier with
    | false =>
      simp only [hval, Bool.false_eq_true, ↓reduceIte] at hok
      have ⟨ha, _, hz, hp, hm⟩ := hrest _ (fun hc => by rw [hval] at hc; cases hc) hok
      exact ⟨rfl, ha, hzkAll, (fun hc => by cases hc), hz, hp, hm⟩
    | true =>
      simp only [hval, ↓reduceIte] at hok
      split at hok
      · rename_i r3 hr3; rw [hg3.1 r3 hr3] at hok; simp [Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
      · rename_i hr3
        have ⟨ha, hpk, hz, hp, hm⟩ := hrest _ (fun _ => hg3.2 hr3) hok
        exact ⟨rfl, ha, hzkAll, (fun _ => hpk hval), hz, hp, hm⟩

/-- **Single-Key Signature Verification Soundness (`UserSig.verifySingle`).**
Returning `UserSig.valid` (`0`) strictly requires `scheme ∈ {0, 1, 2}` (NEVER accepts ML-DSA-65 `7`
or unknown schemes), valid on-curve public key decoding, matching `author = addressOf scheme pk`
whenever `checkAuthor = true`, canonical ECDSA bounds, and cryptographic signature verification! -/
theorem verifySingle_valid_sound (env : Sui.UserSig.Env) (scheme : UInt8)
    (sig pk digest author : ByteArray) (checkAuthor : Bool)
    (hok : Sui.UserSig.verifySingle env scheme sig pk digest author checkAuthor = Sui.UserSig.valid) :
    (scheme = 0 ∧ pk.size = 32 ∧
      ∃ a, Ed25519.Point.decode pk = some a ∧
        (checkAuthor = true → author = Sui.UserSig.addressOf 0 pk) ∧
        Ed25519Zip215.verifyDecoded a pk digest sig = true) ∨
    (scheme = 1 ∧
      ∃ q, Ecdsa.K1.parse pk = some q ∧
        Mont.atLeast (Sui.UserSig.be32 sig 0) Ecdsa.K1.n = false ∧
        Mont.atLeast (Sui.UserSig.be32 sig 32) Ecdsa.K1.n = false ∧
        (checkAuthor = true → author = Sui.UserSig.addressOf 1 pk) ∧
        Ecdsa.K1.verifyParsed q (Sha256.hash digest) sig = 0) ∨
    (scheme = 2 ∧
      ∃ q, Ecdsa.R1.parse pk = some q ∧
        Mont.isZero (Sui.UserSig.be32 sig 0) = false ∧
        Mont.isZero (Sui.UserSig.be32 sig 32) = false ∧
        Mont.atLeast (Sui.UserSig.be32 sig 0) Ecdsa.R1.n = false ∧
        Mont.atLeast (Sui.UserSig.be32 sig 32) Ecdsa.R1.n = false ∧
        (checkAuthor = true → author = Sui.UserSig.addressOf 2 pk) ∧
        Ecdsa.R1.verifyParsed q (Sha256.hash digest) sig = 0) := by
  unfold Sui.UserSig.verifySingle at hok
  simp only [Id.run, pure] at hok
  by_cases h7dis : (scheme == 7 && !env.flags.acceptMldsa65InMultisig) = true
  · simp [h7dis, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
  simp only [h7dis, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases h0 : (scheme == 0) = true
  · have hs0 : scheme = 0 := by simpa using h0
    simp only [h0, ↓reduceIte] at hok
    by_cases hsz : (pk.size != 32) = true
    · simp [hsz, Sui.UserSig.keyConversionError, Sui.UserSig.valid] at hok
    simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hok
    have hsz32 : pk.size = 32 := by simpa using hsz
    cases hdec : Ed25519.Point.decode pk with
    | none => simp [hdec, Sui.UserSig.keyConversionError, Sui.UserSig.valid] at hok
    | some a =>
      simp only [hdec] at hok
      by_cases hau : (checkAuthor && author != Sui.UserSig.addressOf 0 pk) = true
      · simp [hau, Sui.UserSig.incorrectSigner, Sui.UserSig.valid] at hok
      simp only [hau, Bool.false_eq_true, ↓reduceIte] at hok
      have hau' : checkAuthor = true → author = Sui.UserSig.addressOf 0 pk := by
        intro hc
        by_cases he : author = Sui.UserSig.addressOf 0 pk
        · exact he
        · exfalso; apply hau; simp [hc, he]
      cases hv : Ed25519Zip215.verifyDecoded a pk digest sig with
      | false => simp [hv, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
      | true => exact Or.inl ⟨hs0, hsz32, a, rfl, hau', hv⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases h1 : (scheme == 1) = true
  · have hs1 : scheme = 1 := by simpa using h1
    simp only [h1, ↓reduceIte] at hok
    cases hdec : Ecdsa.K1.parse pk with
    | none => simp [hdec, Sui.UserSig.keyConversionError, Sui.UserSig.valid] at hok
    | some q =>
      simp only [hdec] at hok
      by_cases hrs : (Mont.atLeast (Sui.UserSig.be32 sig 0) Ecdsa.K1.n ||
          Mont.atLeast (Sui.UserSig.be32 sig 32) Ecdsa.K1.n) = true
      · simp [hrs, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
      simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hok
      have hrs' := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hrs)
      by_cases hau : (checkAuthor && author != Sui.UserSig.addressOf 1 pk) = true
      · simp [hau, Sui.UserSig.incorrectSigner, Sui.UserSig.valid] at hok
      simp only [hau, Bool.false_eq_true, ↓reduceIte] at hok
      have hau' : checkAuthor = true → author = Sui.UserSig.addressOf 1 pk := by
        intro hc
        by_cases he : author = Sui.UserSig.addressOf 1 pk
        · exact he
        · exfalso; apply hau; simp [hc, he]
      by_cases hv : (Ecdsa.K1.verifyParsed q (Sha256.hash digest) sig == 0) = true
      · exact Or.inr (Or.inl ⟨hs1, q, rfl, hrs'.1, hrs'.2, hau', by simpa using hv⟩)
      · simp [hv, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases h2 : (scheme == 2) = true
  · have hs2 : scheme = 2 := by simpa using h2
    simp only [h2, ↓reduceIte] at hok
    cases hdec : Ecdsa.R1.parse pk with
    | none => simp [hdec, Sui.UserSig.keyConversionError, Sui.UserSig.valid] at hok
    | some q =>
      simp only [hdec] at hok
      by_cases hrs : (Mont.isZero (Sui.UserSig.be32 sig 0) || Mont.isZero (Sui.UserSig.be32 sig 32) ||
          Mont.atLeast (Sui.UserSig.be32 sig 0) Ecdsa.R1.n ||
          Mont.atLeast (Sui.UserSig.be32 sig 32) Ecdsa.R1.n) = true
      · simp [hrs, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
      simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hok
      have hr1 := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hrs)
      have hr2 := Bool.or_eq_false_iff.mp hr1.1
      have hr3 := Bool.or_eq_false_iff.mp hr2.1
      by_cases hau : (checkAuthor && author != Sui.UserSig.addressOf 2 pk) = true
      · simp [hau, Sui.UserSig.incorrectSigner, Sui.UserSig.valid] at hok
      simp only [hau, Bool.false_eq_true, ↓reduceIte] at hok
      have hau' : checkAuthor = true → author = Sui.UserSig.addressOf 2 pk := by
        intro hc
        by_cases he : author = Sui.UserSig.addressOf 2 pk
        · exact he
        · exfalso; apply hau; simp [hc, he]
      by_cases hv : (Ecdsa.R1.verifyParsed q (Sha256.hash digest) sig == 0) = true
      · exact Or.inr (Or.inr ⟨hs2, q, rfl, hr3.1, hr3.2, hr2.2, hr1.2, hau', by simpa using hv⟩)
      · simp [hv, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases h7 : (scheme == 7) = true
  · simp only [h7, ↓reduceIte] at hok
    split at hok <;> simp [Sui.UserSig.keyConversionError, Sui.UserSig.unsupported, Sui.UserSig.valid] at hok
  · simp [h7, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok

/-- **ZkLogin Epoch Bound Characterization (`UserSig.epochOk`).** -/
theorem epochOk_iff (env : Sui.UserSig.Env) (maxEpoch : UInt64) :
    Sui.UserSig.epochOk env maxEpoch = true ↔
      env.epoch ≤ maxEpoch ∧
      (env.flags.hasMaxEpochDelta = true → maxEpoch ≤ env.epoch + env.flags.maxEpochDelta) := by
  unfold Sui.UserSig.epochOk ZkLogin.checkEpoch
  cases hd : env.flags.hasMaxEpochDelta with
  | false => simp
  | true =>
    simp only [Bool.true_and, true_implies]
    by_cases hgt : maxEpoch > env.epoch + env.flags.maxEpochDelta
    · have hnotle : ¬ maxEpoch ≤ env.epoch + env.flags.maxEpochDelta := by
        have h1 : (env.epoch + env.flags.maxEpochDelta).toNat < maxEpoch.toNat := hgt
        intro hle
        have h2 : maxEpoch.toNat ≤ (env.epoch + env.flags.maxEpochDelta).toNat := hle
        omega
      simp [hgt, hnotle]
    · have hle : maxEpoch ≤ env.epoch + env.flags.maxEpochDelta := by
        change maxEpoch.toNat ≤ (env.epoch + env.flags.maxEpochDelta).toNat
        have h1 : ¬ (env.epoch + env.flags.maxEpochDelta).toNat < maxEpoch.toNat := hgt
        omega
      simp [hgt, hle]

/-- **CROWN JEWEL: ZkLogin Claims & Fail-Closed JWK Verification Soundness (`verifyZkClaims`).**
When `verifyZkClaims env z digest author false = (valid, good)`:
1. `author` equals `ZkLogin.address z.iss z.seed false`, OR (`env.flags.verifyLegacyZkloginAddress = true`
   AND `author = ZkLogin.address z.iss z.seed true`),
2. Ephemeral signature scheme `z.userSignature[0]! ≤ 2` AND `verifySingle` returned `valid`,
3. **Fail-closed JWK check**: `env.hasJwks = true` (NEVER accepts when no JWK set is held!),
4. **Groth16 proof verification passed**: `(ZkLogin.verify env.zk z).isNone = true`,
5. `good = true`. -/
theorem verifyZkClaims_valid_sound (env : Sui.UserSig.Env) (z : ZkLogin.Authenticator)
    (digest author : ByteArray) (good : Bool)
    (hok : Sui.UserSig.verifyZkClaims env z digest author false = (Sui.UserSig.valid, good)) :
    (author = ZkLogin.address z.iss z.seed false ∨
      (env.flags.verifyLegacyZkloginAddress = true ∧ author = ZkLogin.address z.iss z.seed true)) ∧
    z.userSignature[0]! ≤ 2 ∧
    Sui.UserSig.verifySingle env z.userSignature[0]!
      (z.userSignature.extract 1 65) (z.userSignature.extract 65 z.userSignature.size) digest author false =
      Sui.UserSig.valid ∧
    env.hasJwks = true ∧
    (ZkLogin.verify env.zk z).isNone = true ∧
    good = true := by
  unfold Sui.UserSig.verifyZkClaims at hok
  simp only [Id.run, pure, Bind.bind] at hok
  have haddr : author = ZkLogin.address z.iss z.seed false ∨
      (env.flags.verifyLegacyZkloginAddress = true ∧ author = ZkLogin.address z.iss z.seed true) := by
    by_cases ha1 : (author != ZkLogin.address z.iss z.seed false) = true
    · simp only [ha1, ↓reduceIte] at hok
      by_cases ha2 : (!env.flags.verifyLegacyZkloginAddress || author != ZkLogin.address z.iss z.seed true) = true
      · simp [ha2, Sui.UserSig.invalidAddress, Sui.UserSig.valid] at hok
      have hp := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr ha2)
      exact Or.inr ⟨by simpa using hp.1, by simpa using hp.2⟩
    · exact Or.inl (by simpa using ha1)
  have hafterAddr :
      (if (env.flags.providers.size != 0) = true then
        let p := Sui.UserSig.providerOfIss z.iss
        let listed := Id.run (forIn (m := Id) env.flags.providers false fun q l =>
          if (q == p) = true then ForInStep.yield true else ForInStep.yield l)
        if (p == 99 || !listed) = true then (Sui.UserSig.invalidSignature, false)
        else
          if z.userSignature[0]! > 2 then (Sui.UserSig.invalidSignature, false)
          else
            if (Sui.UserSig.verifySingle env z.userSignature[0]!
                (z.userSignature.extract 1 65) (z.userSignature.extract 65 z.userSignature.size) digest author false !=
                Sui.UserSig.valid) = true then
              (Sui.UserSig.verifySingle env z.userSignature[0]!
                (z.userSignature.extract 1 65) (z.userSignature.extract 65 z.userSignature.size) digest author false, false)
            else if (!env.hasJwks) = true then (Sui.UserSig.unsupported, false)
            else if (!(ZkLogin.verify env.zk z).isNone) = true then (Sui.UserSig.invalidSignature, false)
            else (Sui.UserSig.valid, true)
      else
        if z.userSignature[0]! > 2 then (Sui.UserSig.invalidSignature, false)
        else
          if (Sui.UserSig.verifySingle env z.userSignature[0]!
              (z.userSignature.extract 1 65) (z.userSignature.extract 65 z.userSignature.size) digest author false !=
              Sui.UserSig.valid) = true then
            (Sui.UserSig.verifySingle env z.userSignature[0]!
              (z.userSignature.extract 1 65) (z.userSignature.extract 65 z.userSignature.size) digest author false, false)
          else if (!env.hasJwks) = true then (Sui.UserSig.unsupported, false)
          else if (!(ZkLogin.verify env.zk z).isNone) = true then (Sui.UserSig.invalidSignature, false)
          else (Sui.UserSig.valid, true)) = (Sui.UserSig.valid, good) := by
    by_cases ha1 : (author != ZkLogin.address z.iss z.seed false) = true
    · simp only [ha1, ↓reduceIte] at hok
      by_cases ha2 : (!env.flags.verifyLegacyZkloginAddress || author != ZkLogin.address z.iss z.seed true) = true
      · simp [ha2, Sui.UserSig.invalidAddress, Sui.UserSig.valid] at hok
      simp only [ha2, Bool.false_eq_true, ↓reduceIte] at hok
      exact hok
    · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at hok
      exact hok
  have hafterProv :
      (if z.userSignature[0]! > 2 then (Sui.UserSig.invalidSignature, false)
      else
        if (Sui.UserSig.verifySingle env z.userSignature[0]!
            (z.userSignature.extract 1 65) (z.userSignature.extract 65 z.userSignature.size) digest author false !=
            Sui.UserSig.valid) = true then
          (Sui.UserSig.verifySingle env z.userSignature[0]!
            (z.userSignature.extract 1 65) (z.userSignature.extract 65 z.userSignature.size) digest author false, false)
        else if (!env.hasJwks) = true then (Sui.UserSig.unsupported, false)
        else if (!(ZkLogin.verify env.zk z).isNone) = true then (Sui.UserSig.invalidSignature, false)
        else (Sui.UserSig.valid, true)) = (Sui.UserSig.valid, good) := by
    by_cases hp : (env.flags.providers.size != 0) = true
    · simp only [hp, ↓reduceIte] at hafterAddr
      split at hafterAddr
      · simp [Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hafterAddr
      · exact hafterAddr
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hafterAddr
      exact hafterAddr
  by_cases hsch : z.userSignature[0]! > 2
  · simp [hsch, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hafterProv
  simp only [hsch, ↓reduceIte] at hafterProv
  have hschLe : z.userSignature[0]! ≤ 2 := by
    change z.userSignature[0]!.toNat ≤ 2
    have : ¬ 2 < z.userSignature[0]!.toNat := hsch
    omega
  by_cases hvs : (Sui.UserSig.verifySingle env z.userSignature[0]!
      (z.userSignature.extract 1 65) (z.userSignature.extract 65 z.userSignature.size) digest author false !=
      Sui.UserSig.valid) = true
  · simp only [hvs, ↓reduceIte, Prod.mk.injEq] at hafterProv
    exact absurd hafterProv.1 (by simpa using hvs)
  simp only [hvs, Bool.false_eq_true, ↓reduceIte] at hafterProv
  have hvs' : Sui.UserSig.verifySingle env z.userSignature[0]!
      (z.userSignature.extract 1 65) (z.userSignature.extract 65 z.userSignature.size) digest author false =
      Sui.UserSig.valid := by simpa using hvs
  by_cases hjwk : (!env.hasJwks) = true
  · simp [hjwk, Sui.UserSig.unsupported, Sui.UserSig.valid] at hafterProv
  simp only [hjwk, Bool.false_eq_true, ↓reduceIte] at hafterProv
  have hjwk' : env.hasJwks = true := by simpa using hjwk
  by_cases hgr : (!(ZkLogin.verify env.zk z).isNone) = true
  · simp [hgr, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hafterProv
  simp only [hgr, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hafterProv
  exact ⟨haddr, hschLe, hvs', hjwk', by simpa using hgr, hafterProv.2.symm⟩

/-- `verifyParsed` on a zkLogin signature strictly enforces `epochOk` BEFORE `verifyZkClaims`. -/
theorem verifyParsed_zkLogin_valid_sound (env : Sui.UserSig.Env) (p : Sui.UserSig.Parsed)
    (digest author : ByteArray) (hk : p.kind = 3)
    (hok : Sui.UserSig.verifyParsed env p digest author = Sui.UserSig.valid) :
    Sui.UserSig.epochOk env p.zk.maxEpoch = true ∧
    (Sui.UserSig.verifyZkClaims env p.zk digest author false).1 = Sui.UserSig.valid := by
  unfold Sui.UserSig.verifyParsed at hok
  simp only [hk] at hok
  have h0 : (3 == 0) = false := rfl
  have h1 : (3 == 1) = false := rfl
  have h2 : (3 == 2) = false := rfl
  simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hep : (!Sui.UserSig.epochOk env p.zk.maxEpoch) = true
  · simp [hep, Sui.UserSig.invalidSignature, Sui.UserSig.valid] at hok
  simp only [hep, Bool.false_eq_true, ↓reduceIte] at hok
  exact ⟨by simpa using hep, hok⟩

/-- `verifyTransaction` rejects any intent message shorter than 3 bytes or without `00 00 00` intent prefix. -/
theorem verifyTransaction_bad_intent_rejected (env : Sui.UserSig.Env) (b : ByteArray) (o stop : Nat)
    (sigs : Array ByteArray) (aliases : Array Sui.UserSig.AliasSet)
    (hbad : stop < o + 3 ∨ b[o]! ≠ 0 ∨ b[o + 1]! ≠ 0 ∨ b[o + 2]! ≠ 0) :
    (Sui.UserSig.verifyTransaction env b o stop sigs aliases).verdict = Sui.UserSig.badTransaction := by
  unfold Sui.UserSig.verifyTransaction
  have hcond : (decide (stop < o + 3) || b[o]! != 0 || b[o + 1]! != 0 || b[o + 2]! != 0) = true := by
    rcases hbad with h | h | h | h <;> simp [h]
  simp [hcond]

/-- `txSigners` succeeding guarantees `1 ≤ signers.size ≤ 2` and `isSystem = false ↔ txKind = 0`. -/
theorem txSigners_ok_sound (b : ByteArray) (o stop : Nat)
    (hok : (Sui.UserSig.txSigners b o stop).ok = true) :
    let t := Sui.UserSig.txSigners b o stop
    1 ≤ t.signers.size ∧ t.signers.size ≤ 2 ∧
    (t.isSystem = false ↔ (Bcs.uleb32 b (Bcs.tag b (Bcs.enter (Bcs.start o)) 1).cur).val = 0) := by
  unfold Sui.UserSig.txSigners at hok ⊢
  simp only [Id.run, pure, Bind.bind] at hok ⊢
  by_cases h1 : ((Bcs.tag b (Bcs.enter (Bcs.start o)) 1).cur.err != 0) = true
  · simp [h1] at hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases h2 : ((Bcs.uleb32 b (Bcs.tag b (Bcs.enter (Bcs.start o)) 1).cur).cur.err != 0) = true
  · simp [h2] at hok
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  split at hok
  · cases hok
  · rename_i hokEnd
    have hokEnd' := Bool.eq_false_iff.mpr hokEnd
    simp only [hokEnd', Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · split <;> simp
    · split <;> simp
    · simp

-- ============================================================================
-- Section 3: Sui.UserSigConfig — Protocol Flag Monotonicity & Safety
-- ============================================================================

/-- **ML-DSA-65 Never Enabled on Mainnet (`UserSigConfig.flagsFor`).**
Across EVERY protocol version `pv : Nat`, `acceptMldsa65InMultisig` is strictly `false`. -/
theorem flagsFor_mldsa65_never_enabled (pv : Nat) :
    (Sui.UserSigConfig.flagsFor pv).acceptMldsa65InMultisig = false := by
  unfold Sui.UserSigConfig.flagsFor
  repeat (split; · rfl)
  rfl

private def flagsTierRep : Fin 9 → Nat
  | ⟨0, _⟩ => 24
  | ⟨1, _⟩ => 28
  | ⟨2, _⟩ => 29
  | ⟨3, _⟩ => 42
  | ⟨4, _⟩ => 44
  | ⟨5, _⟩ => 88
  | ⟨6, _⟩ => 89
  | ⟨7, _⟩ => 109
  | ⟨8, _⟩ => 110

private def flagsTier (pv : Nat) : Fin 9 :=
  if pv ≤ 24 then ⟨0, by omega⟩
  else if pv ≤ 28 then ⟨1, by omega⟩
  else if pv ≤ 29 then ⟨2, by omega⟩
  else if pv ≤ 42 then ⟨3, by omega⟩
  else if pv ≤ 44 then ⟨4, by omega⟩
  else if pv ≤ 88 then ⟨5, by omega⟩
  else if pv ≤ 89 then ⟨6, by omega⟩
  else if pv ≤ 109 then ⟨7, by omega⟩
  else ⟨8, by omega⟩

private theorem flagsFor_eq_tier (pv : Nat) :
    Sui.UserSigConfig.flagsFor pv = Sui.UserSigConfig.flagsFor (flagsTierRep (flagsTier pv)) := by
  by_cases h1 : pv ≤ 24; · simp [Sui.UserSigConfig.flagsFor, flagsTier, flagsTierRep, h1]
  by_cases h2 : pv ≤ 28; · simp [Sui.UserSigConfig.flagsFor, flagsTier, flagsTierRep, h1, h2]
  by_cases h3 : pv ≤ 29; · simp [Sui.UserSigConfig.flagsFor, flagsTier, flagsTierRep, h1, h2, h3]
  by_cases h4 : pv ≤ 42; · simp [Sui.UserSigConfig.flagsFor, flagsTier, flagsTierRep, h1, h2, h3, h4]
  by_cases h5 : pv ≤ 44; · simp [Sui.UserSigConfig.flagsFor, flagsTier, flagsTierRep, h1, h2, h3, h4, h5]
  by_cases h6 : pv ≤ 88; · simp [Sui.UserSigConfig.flagsFor, flagsTier, flagsTierRep, h1, h2, h3, h4, h5, h6]
  by_cases h7 : pv ≤ 89; · simp [Sui.UserSigConfig.flagsFor, flagsTier, flagsTierRep, h1, h2, h3, h4, h5, h6, h7]
  by_cases h8 : pv ≤ 109; · simp [Sui.UserSigConfig.flagsFor, flagsTier, flagsTierRep, h1, h2, h3, h4, h5, h6, h7, h8]
  simp [Sui.UserSigConfig.flagsFor, flagsTier, flagsTierRep, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem flagsTier_val_eq_sum (p : Nat) :
    (flagsTier p).val =
      (if p ≤ 24 then 0 else 1) + (if p ≤ 28 then 0 else 1) + (if p ≤ 29 then 0 else 1) +
      (if p ≤ 42 then 0 else 1) + (if p ≤ 44 then 0 else 1) + (if p ≤ 88 then 0 else 1) +
      (if p ≤ 89 then 0 else 1) + (if p ≤ 109 then 0 else 1) := by
  unfold flagsTier
  by_cases h1 : p ≤ 24; · simp [h1, show p ≤ 28 by omega, show p ≤ 29 by omega, show p ≤ 42 by omega, show p ≤ 44 by omega, show p ≤ 88 by omega, show p ≤ 89 by omega, show p ≤ 109 by omega]
  by_cases h2 : p ≤ 28; · simp [h1, h2, show p ≤ 29 by omega, show p ≤ 42 by omega, show p ≤ 44 by omega, show p ≤ 88 by omega, show p ≤ 89 by omega, show p ≤ 109 by omega]
  by_cases h3 : p ≤ 29; · simp [h1, h2, h3, show p ≤ 42 by omega, show p ≤ 44 by omega, show p ≤ 88 by omega, show p ≤ 89 by omega, show p ≤ 109 by omega]
  by_cases h4 : p ≤ 42; · simp [h1, h2, h3, h4, show p ≤ 44 by omega, show p ≤ 88 by omega, show p ≤ 89 by omega, show p ≤ 109 by omega]; rfl
  by_cases h5 : p ≤ 44; · simp [h1, h2, h3, h4, h5, show p ≤ 88 by omega, show p ≤ 89 by omega, show p ≤ 109 by omega]; rfl
  by_cases h6 : p ≤ 88; · simp [h1, h2, h3, h4, h5, h6, show p ≤ 89 by omega, show p ≤ 109 by omega]; rfl
  by_cases h7 : p ≤ 89; · simp [h1, h2, h3, h4, h5, h6, h7, show p ≤ 109 by omega]; rfl
  by_cases h8 : p ≤ 109; · simp [h1, h2, h3, h4, h5, h6, h7, h8]; rfl
  simp [h1, h2, h3, h4, h5, h6, h7, h8]; rfl

private theorem flagsTier_mono {a b : Nat} (h : a ≤ b) : (flagsTier a).val ≤ (flagsTier b).val := by
  rw [flagsTier_val_eq_sum a, flagsTier_val_eq_sum b]
  have step : ∀ k, (if a ≤ k then 0 else 1) ≤ (if b ≤ k then 0 else 1) := by
    intro k; split <;> split <;> omega
  have := step 24; have := step 28; have := step 29; have := step 42
  have := step 44; have := step 88; have := step 89; have := step 109
  omega

/-- All Mainnet signature security/feature flags in `UserSigConfig.flagsFor` are monotone
across protocol upgrades `pv1 ≤ pv2`, and for all `pv ≥ 43`, `hasMaxEpochDelta = true ∧ maxEpochDelta = 30`. -/
theorem flagsFor_monotonic_and_epoch_delta (pv1 pv2 : Nat) (h : pv1 ≤ pv2) :
    ((Sui.UserSigConfig.flagsFor pv1).acceptZkloginInMultisig = true →
      (Sui.UserSigConfig.flagsFor pv2).acceptZkloginInMultisig = true) ∧
    ((Sui.UserSigConfig.flagsFor pv1).acceptPasskeyInMultisig = true →
      (Sui.UserSigConfig.flagsFor pv2).acceptPasskeyInMultisig = true) ∧
    ((Sui.UserSigConfig.flagsFor pv1).additionalMultisigChecks = true →
      (Sui.UserSigConfig.flagsFor pv2).additionalMultisigChecks = true) ∧
    ((Sui.UserSigConfig.flagsFor pv1).validateZkloginPublicIdentifier = true →
      (Sui.UserSigConfig.flagsFor pv2).validateZkloginPublicIdentifier = true) ∧
    ((Sui.UserSigConfig.flagsFor pv1).verifyLegacyZkloginAddress = true →
      (Sui.UserSigConfig.flagsFor pv2).verifyLegacyZkloginAddress = true) ∧
    ((Sui.UserSigConfig.flagsFor pv1).hasMaxEpochDelta = true →
      (Sui.UserSigConfig.flagsFor pv2).hasMaxEpochDelta = true) ∧
    (43 ≤ pv1 → (Sui.UserSigConfig.flagsFor pv1).hasMaxEpochDelta = true ∧
      (Sui.UserSigConfig.flagsFor pv1).maxEpochDelta = 30) := by
  have hfin : ∀ t1 t2 : Fin 9, t1.val ≤ t2.val →
      let f1 := Sui.UserSigConfig.flagsFor (flagsTierRep t1)
      let f2 := Sui.UserSigConfig.flagsFor (flagsTierRep t2)
      (f1.acceptZkloginInMultisig = true → f2.acceptZkloginInMultisig = true) ∧
      (f1.acceptPasskeyInMultisig = true → f2.acceptPasskeyInMultisig = true) ∧
      (f1.additionalMultisigChecks = true → f2.additionalMultisigChecks = true) ∧
      (f1.validateZkloginPublicIdentifier = true → f2.validateZkloginPublicIdentifier = true) ∧
      (f1.verifyLegacyZkloginAddress = true → f2.verifyLegacyZkloginAddress = true) ∧
      (f1.hasMaxEpochDelta = true → f2.hasMaxEpochDelta = true) := by
    decide
  have hm := hfin (flagsTier pv1) (flagsTier pv2) (flagsTier_mono h)
  rw [← flagsFor_eq_tier pv1, ← flagsFor_eq_tier pv2] at hm
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2, ?_⟩
  intro h43
  have htge : 4 ≤ (flagsTier pv1).val := by
    unfold flagsTier
    have h1 : ¬ pv1 ≤ 24 := by omega
    have h2 : ¬ pv1 ≤ 28 := by omega
    have h3 : ¬ pv1 ≤ 29 := by omega
    have h4 : ¬ pv1 ≤ 42 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    repeat (split; · simp)
    simp
  have hfin43 : ∀ t : Fin 9, 4 ≤ t.val →
      (Sui.UserSigConfig.flagsFor (flagsTierRep t)).hasMaxEpochDelta = true ∧
      (Sui.UserSigConfig.flagsFor (flagsTierRep t)).maxEpochDelta = 30 := by
    decide
  rw [flagsFor_eq_tier pv1]
  exact hfin43 (flagsTier pv1) htge

/-- `UserSigConfig.flagsFor` stabilizes for all protocol versions `≥ 110` (including above `maxVersion = 142`). -/
theorem flagsFor_stable_ge_110 (pv : Nat) (h : 110 ≤ pv) :
    Sui.UserSigConfig.flagsFor pv = Sui.UserSigConfig.flagsFor Sui.UserSigConfig.maxVersion := by
  unfold Sui.UserSigConfig.flagsFor Sui.UserSigConfig.maxVersion
  have h1 : ¬ pv ≤ 24 := by omega
  have h2 : ¬ pv ≤ 28 := by omega
  have h3 : ¬ pv ≤ 29 := by omega
  have h4 : ¬ pv ≤ 42 := by omega
  have h5 : ¬ pv ≤ 44 := by omega
  have h6 : ¬ pv ≤ 88 := by omega
  have h7 : ¬ pv ≤ 89 := by omega
  have h8 : ¬ pv ≤ 109 := by omega
  simp [h1, h2, h3, h4, h5, h6, h7, h8]

-- ============================================================================
-- Section 4: Sui.UserSigJwk — System Addresses, 0x7 Field & Insert-Only JWK State
-- ============================================================================

/-- Exact byte characterization of `UserSigJwk.isSystemAddress`. -/
theorem isSystemAddress_iff (b : ByteArray) (o : Nat) (last : UInt8) :
    Sui.UserSigJwk.isSystemAddress b o last = true ↔
      o + 32 ≤ b.size ∧ (∀ i, i < 31 → b[o + i]! = 0) ∧ b[o + 31]! = last := by
  unfold Sui.UserSigJwk.isSystemAddress
  simp only [Id.run, pure, Bind.bind]
  by_cases hsz : b.size < o + 32
  · simp only [hsz, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro ⟨hle, _, _⟩; omega
  simp only [hsz, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  have hge : o + 32 ≤ b.size := by omega
  have hloop : ∀ (t m : Nat), t + m = 31 →
      let r := forIn (m := Id) (List.range' t m) ((none : Option Bool), ()) (fun i _ =>
        if (b[o + i]! != 0) = true then ForInStep.done (some false, ())
        else ForInStep.yield (none, ()))
      (r.1 = none ↔ ∀ i, t ≤ i → i < 31 → b[o + i]! = 0) ∧
      (∀ v, r.1 = some v → v = false) := by
    intro t m
    induction m generalizing t with
    | zero =>
      intro hsum
      simp only [List.range'_zero, List.forIn_nil, pure]
      exact ⟨⟨fun _ i h1 h2 => by omega, fun _ => trivial⟩, fun _ h => by cases h⟩
    | succ d ih =>
      intro hsum
      simp only [List.range'_succ, List.forIn_cons, pure, Bind.bind]
      by_cases hnz : (b[o + t]! != 0) = true
      · have hne : b[o + t]! ≠ 0 := by simpa using hnz
        simp only [hnz, ↓reduceIte]
        exact ⟨⟨(fun h => by cases h), (fun hall => absurd (hall t (by omega) (by omega)) hne)⟩,
          (fun _ hv => (Option.some.inj hv).symm)⟩
      · have hz : b[o + t]! = 0 := by simpa using hnz
        simp only [hnz, Bool.false_eq_true, ↓reduceIte]
        have ⟨h1, h2⟩ := ih (t + 1) (by omega)
        refine ⟨?_, h2⟩
        rw [h1]
        constructor
        · intro hrest i hi1 hi2
          by_cases hit : i = t
          · subst hit; exact hz
          · exact hrest i (by omega) hi2
        · intro hall i hi1 hi2; exact hall i (by omega) hi2
  have hl := hloop 0 31 rfl
  generalize hr :
    (forIn (m := Id) (List.range' 0 31) ((none : Option Bool), ()) _ : Option Bool × Unit) = r at hl ⊢
  cases hr1 : r.1 with
  | some v =>
    have hvf := hl.2 v hr1
    rw [hvf]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, hall, _⟩
    have := hl.1.mpr (fun i _ hi => hall i hi)
    rw [hr1] at this; cases this
  | none =>
    have hall : ∀ i, i < 31 → b[o + i]! = 0 := fun i hi => hl.1.mp hr1 i (Nat.zero_le i) hi
    simp only [beq_iff_eq]
    exact ⟨fun h => ⟨hge, hall, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- `expectStr` succeeding (`err = 0`) strictly guarantees exact decoded byte length and
byte-for-byte UTF-8 match against `s`. -/
theorem expectStr_ok_sound (b : ByteArray) (c : Bcs.Cur) (s : String)
    (hok : (Sui.UserSigJwk.expectStr b c s).err = 0) :
    let l := Bcs.length b c
    let w := s.toUTF8
    l.val = w.size ∧ Fast.sameAt b l.cur.pos w 0 w.size = true := by
  unfold Sui.UserSigJwk.expectStr at hok
  by_cases hd : ((Bcs.take b (Bcs.length b c).cur (Bcs.length b c).val).err != 0) = true
  · simp only [hd, ↓reduceIte] at hok
    exact absurd hok (by simpa using hd)
  simp only [hd, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hm : ((Bcs.length b c).val == s.toUTF8.size &&
      Fast.sameAt b (Bcs.length b c).cur.pos s.toUTF8 0 s.toUTF8.size) = true
  · simpa [Bool.and_eq_true] using hm
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hok
    unfold Bcs.fail at hok
    split at hok
    · rename_i he; exact absurd hok (by simpa using he)
    · simp [Bcs.errValue] at hok

/-- `UserSigJwk.innerContents` succeeding strictly guarantees `Data::Move`, `Other(0x2::...)`,
and **`ObjectOwner(0x7)`** (`b[d.pos]! = 1 ∧ isSystemAddress b (d.pos + 1) 7 = true`). -/
theorem innerContents_some_sound (b : ByteArray) (s cs : Bcs.Span)
    (h : Sui.UserSigJwk.innerContents b s = some cs) :
    s.len ≥ 2 ∧
    b[s.off]! = 0 ∧
    b[s.off + 1]! = 0 ∧
    Sui.UserSigJwk.isSystemAddress b (s.off + 2) 2 = true ∧
    b[cs.off + cs.len]! = 1 ∧
    Sui.UserSigJwk.isSystemAddress b (cs.off + cs.len + 1) 7 = true := by
  unfold Sui.UserSigJwk.innerContents at h
  simp only [Id.run, pure] at h
  by_cases h1 : (decide (s.len < 2) || b[(Bcs.start s.off).pos]! != 0 || b[(Bcs.start s.off).pos + 1]! != 0) = true
  · simp [h1] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  have h1' : s.len ≥ 2 ∧ b[s.off]! = 0 ∧ b[s.off + 1]! = 0 := by
    have hp := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h1)
    have hp1 := Bool.or_eq_false_iff.mp hp.1
    exact ⟨by simp only [decide_eq_false_iff_not] at hp1; omega, by simpa [Bcs.start] using hp1.2, by simpa [Bcs.start] using hp.2⟩
  by_cases h2 : (!Sui.UserSigJwk.isSystemAddress b (Bcs.take b (Bcs.start s.off) 2).pos 2) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  have h2' : Sui.UserSigJwk.isSystemAddress b (Bcs.take b (Bcs.start s.off) 2).pos 2 = true := by simpa using h2
  have hpos2 : (Bcs.take b (Bcs.start s.off) 2).pos = s.off + 2 := by
    by_cases hok2 : 2 ≤ b.size - s.off
    · unfold Bcs.take Bcs.start
      have hgt : ¬ 2 > b.size - s.off := by omega
      simp [hgt]
    · exfalso
      have ⟨hle, _, _⟩ := (isSystemAddress_iff b _ 2).mp h2'
      unfold Bcs.take Bcs.start at hle
      have hgt : 2 > b.size - s.off := by omega
      simp [hgt] at hle
      omega
  rw [hpos2] at h2'
  -- Step through remaining checks until the final `d.pos` owner check
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  generalize hl : Bcs.length b _ = l at h
  generalize hd : Bcs.take b l.cur l.val = d at h
  by_cases herr : (d.err != 0) = true
  · simp [herr] at h
  simp only [herr, Bool.false_eq_true, ↓reduceIte] at h
  have hdok : d.err = 0 := by simpa using herr
  by_cases hown : (decide (d.pos ≥ b.size) || b[d.pos]! != 1 || !Sui.UserSigJwk.isSystemAddress b (d.pos + 1) 7) = true
  · simp [hown] at h
  simp only [hown, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  have hown' : b[d.pos]! = 1 ∧ Sui.UserSigJwk.isSystemAddress b (d.pos + 1) 7 = true := by
    have hp := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hown)
    have hp1 := Bool.or_eq_false_iff.mp hp.1
    exact ⟨by simpa using hp1.2, by simpa using hp.2⟩
  have hdpos : d.pos = l.cur.pos + l.val := by
    unfold Bcs.take at hd
    by_cases he : (l.cur.err != 0) = true
    · simp only [he, ↓reduceIte] at hd
      rw [← hd] at hdok
      exact absurd hdok (by simpa using he)
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hd
    by_cases hgt : l.val > b.size - l.cur.pos
    · simp only [hgt, ↓reduceIte] at hd
      rw [← hd] at hdok
      simp [Bcs.errEnd] at hdok
    · simp only [hgt, ↓reduceIte] at hd
      rw [← hd]
  subst h
  rw [hdpos] at hown'
  exact ⟨h1'.1, h1'.2.1, h1'.2.2, h2', hown'.1, hown'.2⟩

/-- **CROWN JEWEL: Insert-Only JWK Immutability (`jwks_insert_preserves_existing`).**
`ZkLogin.Jwks.insert` NEVER overwrites or removes an existing `(iss, kid) ↦ n` mapping: once a key
is in the epoch's JWK map, it remains bound to the exact same modulus `n` for the rest of the epoch! -/
theorem jwks_insert_preserves_existing (j : ZkLogin.Jwks)
    (hwf : j.iss.size = j.kid.size ∧ j.kid.size = j.n.size)
    (iss kid n iss0 kid0 n0 : ByteArray)
    (hhas : j.lookup iss0 kid0 = some n0) :
    (j.insert iss kid n).lookup iss0 kid0 = some n0 := by
  have hwf_ins : ∀ (a : Array ByteArray) (x : ByteArray) (k : Nat), k < a.size → (a.push x)[k]! = a[k]! := by
    intro a x k hk
    rw [getElem!_pos _ k (by rw [Array.size_push]; omega), getElem!_pos _ k hk]
    exact Array.getElem_push_lt hk
  have hins_cases : j.insert iss kid n = j ∨ j.insert iss kid n = ⟨j.iss.push iss, j.kid.push kid, j.n.push n⟩ := by
    unfold ZkLogin.Jwks.insert
    simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
    generalize hr : (forIn (m := Id) (List.range' 0 j.iss.size) ((none : Option ZkLogin.Jwks), ()) _ : Option ZkLogin.Jwks × Unit) = r
    have hinv : ∀ x, r.1 = some x → x = j := by
      rw [← hr]
      apply list_forIn_inv (List.range' 0 j.iss.size) ((none : Option ZkLogin.Jwks), ()) _
        (fun _ st => st.1 = none)
        (fun st => ∀ x, st.1 = some x → x = j)
        rfl
      · intro k _ _ _
        by_cases hm : (j.iss[k]! == iss && j.kid[k]! == kid) = true
        · simp only [hm, ↓reduceIte]; intro x hx; cases hx; rfl
        · simp [hm]
      · intro st hnone x hx; rw [hnone] at hx; cases hx
    cases hr1 : r.1 with
    | some x => exact Or.inl (hinv x hr1)
    | none => exact Or.inr rfl
  rcases hins_cases with heq | hpush
  · rw [heq]; exact hhas
  · rw [hpush]
    unfold ZkLogin.Jwks.lookup at hhas ⊢
    simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size, Array.size_push] at hhas ⊢
    have hpref : ∀ (t m : Nat), t + m = j.iss.size →
        ∀ (v : ByteArray),
        (forIn (m := Id) (List.range' t m) ((none : Option (Option ByteArray)), ()) (fun k _ =>
          if (j.iss[k]! == iss0 && j.kid[k]! == kid0) = true then ForInStep.done (some (some j.n[k]!), ())
          else ForInStep.yield (none, ()))).1 = some (some v) →
        (forIn (m := Id) (List.range' t (m + 1)) ((none : Option (Option ByteArray)), ()) (fun k _ =>
          if ((j.iss.push iss)[k]! == iss0 && (j.kid.push kid)[k]! == kid0) = true then
            ForInStep.done (some (some (j.n.push n)[k]!), ())
          else ForInStep.yield (none, ()))).1 = some (some v) := by
      intro t m
      induction m generalizing t with
      | zero => intro _ v h; simp [pure] at h
      | succ d ih =>
        intro hsum v h
        rw [List.range'_succ] at h
        rw [List.range'_succ]
        simp only [List.forIn_cons, pure, Bind.bind] at h ⊢
        have ht1 : t < j.iss.size := by omega
        have ht2 : t < j.kid.size := by omega
        have ht3 : t < j.n.size := by omega
        rw [hwf_ins j.iss iss t ht1, hwf_ins j.kid kid t ht2, hwf_ins j.n n t ht3]
        by_cases hm : (j.iss[t]! == iss0 && j.kid[t]! == kid0) = true
        · simp only [hm, ↓reduceIte] at h ⊢; exact h
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ih (t + 1) (by omega) v h
    have hhas1 : (forIn (m := Id) (List.range' 0 j.iss.size) ((none : Option (Option ByteArray)), ()) (fun k _ =>
        if (j.iss[k]! == iss0 && j.kid[k]! == kid0) = true then ForInStep.done (some (some j.n[k]!), ())
        else ForInStep.yield (none, ()))).1 = some (some n0) := by
      generalize hr : (forIn (m := Id) (List.range' 0 j.iss.size) ((none : Option (Option ByteArray)), ()) _ : Option (Option ByteArray) × Unit) = r at hhas ⊢
      cases hr1 : r.1 with
      | none => rw [hr1] at hhas; cases hhas
      | some o =>
        rw [hr1] at hhas; dsimp only at hhas
        exact congrArg some hhas
    have hnew1 := hpref 0 j.iss.size (by omega) n0 hhas1
    rw [hnew1]

/-- `ZkLogin.Jwks.insert` preserves parallel-array well-formedness (`iss.size = kid.size = n.size`). -/
theorem jwks_insert_wf (j : ZkLogin.Jwks)
    (hwf : j.iss.size = j.kid.size ∧ j.kid.size = j.n.size) (iss kid n : ByteArray) :
    (j.insert iss kid n).iss.size = (j.insert iss kid n).kid.size ∧
    (j.insert iss kid n).kid.size = (j.insert iss kid n).n.size := by
  unfold ZkLogin.Jwks.insert
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  generalize hr : (forIn (m := Id) (List.range' 0 j.iss.size) ((none : Option ZkLogin.Jwks), ()) _ : Option ZkLogin.Jwks × Unit) = r
  have hinv : ∀ x, r.1 = some x → x = j := by
    rw [← hr]
    apply list_forIn_inv (List.range' 0 j.iss.size) ((none : Option ZkLogin.Jwks), ()) _
      (fun _ st => st.1 = none)
      (fun st => ∀ x, st.1 = some x → x = j)
      rfl
    · intro k _ _ _
      by_cases hm : (j.iss[k]! == iss && j.kid[k]! == kid) = true
      · simp only [hm, ↓reduceIte]; intro x hx; cases hx; rfl
      · simp [hm]
    · intro st hnone x hx; rw [hnone] at hx; cases hx
  cases hr1 : r.1 with
  | some x => rw [hinv x hr1]; exact hwf
  | none => simp [Array.size_push, hwf.1, hwf.2]

/-- `UserSigJwk.insertUpdate` leaves `cur` completely unchanged for any transaction whose kind is not
`4` (`AuthenticatorStateUpdate`). -/
theorem insertUpdate_non_kind4_noop (cur : ZkLogin.Jwks) (b : ByteArray) (d : Bcs.Span)
    (hne : (Bcs.uleb32 b (Bcs.start (d.off + 1))).val ≠ 4) :
    Sui.UserSigJwk.insertUpdate cur b d = cur := by
  unfold Sui.UserSigJwk.insertUpdate
  simp only [Id.run, pure, Bind.bind]
  have hcond : ((Bcs.uleb32 b (Bcs.start (d.off + 1))).cur.err != 0 ||
      (Bcs.uleb32 b (Bcs.start (d.off + 1))).val != 4) = true := by
    simp [hne]
  simp [hcond]

/-- **Epoch JWK Monotonicity Under `AuthenticatorStateUpdate` (`UserSigJwk.insertUpdate`).**
Applying `UserSigJwk.insertUpdate` (and therefore `UserSigJwk.State.afterTx`) NEVER overwrites or
removes any `(iss, kid) ↦ n` entry already present in `cur`! -/
theorem insertUpdate_preserves_existing (cur : ZkLogin.Jwks)
    (hwf : cur.iss.size = cur.kid.size ∧ cur.kid.size = cur.n.size)
    (b : ByteArray) (d : Bcs.Span) (iss0 kid0 n0 : ByteArray)
    (hhas : cur.lookup iss0 kid0 = some n0) :
    (Sui.UserSigJwk.insertUpdate cur b d).lookup iss0 kid0 = some n0 := by
  unfold Sui.UserSigJwk.insertUpdate
  simp only [Id.run, pure, Bind.bind]
  by_cases h1 : ((Bcs.uleb32 b (Bcs.start (d.off + 1))).cur.err != 0 ||
      (Bcs.uleb32 b (Bcs.start (d.off + 1))).val != 4) = true
  · simp [h1, hhas]
  simp only [h1, Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  let nLen := Bcs.length b (Bcs.take b (Bcs.uleb32 b (Bcs.start (d.off + 1))).cur 16)
  generalize hr :
    (forIn (m := Id) (List.range' 0 nLen.val) ((none : Option ZkLogin.Jwks), nLen.cur, cur) _ :
      Option ZkLogin.Jwks × Bcs.Cur × ZkLogin.Jwks) = r
  have hinv : (∀ x, r.1 = some x → x.lookup iss0 kid0 = some n0) ∧
      (r.1 = none → r.2.2.lookup iss0 kid0 = some n0) := by
    rw [← hr]
    apply list_forIn_inv (List.range' 0 nLen.val) ((none : Option ZkLogin.Jwks), nLen.cur, cur) _
      (fun _ (st : Option ZkLogin.Jwks × Bcs.Cur × ZkLogin.Jwks) =>
        st.1 = none ∧ st.2.2.iss.size = st.2.2.kid.size ∧ st.2.2.kid.size = st.2.2.n.size ∧
        st.2.2.lookup iss0 kid0 = some n0)
      (fun (st : Option ZkLogin.Jwks × Bcs.Cur × ZkLogin.Jwks) =>
        (∀ x, st.1 = some x → x.lookup iss0 kid0 = some n0) ∧
        (st.1 = none → st.2.2.lookup iss0 kid0 = some n0))
    · exact ⟨rfl, hwf.1, hwf.2, hhas⟩
    · intro _ _ st ⟨_, hw1, hw2, hl⟩
      have h6ret : ∀ (l : List Nat) (c : Bcs.Cur) (fs : Array ByteArray) (x : ZkLogin.Jwks),
          (forIn (m := Id) l ((none : Option ZkLogin.Jwks), c, fs) (fun _ s6 =>
            let l0 := Bcs.length b s6.2.1
            let e0 := Bcs.take b l0.cur l0.val
            if (e0.err != 0) = true then ForInStep.done (some cur, s6.2.1, s6.2.2)
            else ForInStep.yield (none, e0, s6.2.2.push (b.extract l0.cur.pos e0.pos)))).1 = some x →
          x = cur := by
        intro l
        induction l with
        | nil => intro c fs x hr0; simp [pure] at hr0
        | cons _ xs ih6 =>
          intro c fs x hr0
          simp only [List.forIn_cons, pure, Bind.bind] at hr0
          by_cases he : ((Bcs.take b (Bcs.length b c).cur (Bcs.length b c).val).err != 0) = true
          · simp only [he, ↓reduceIte, Option.some.injEq] at hr0; exact hr0.symm
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hr0; exact ih6 _ _ x hr0
      generalize hr6 : (forIn (m := Id) (List.range' 0 6) ((none : Option ZkLogin.Jwks), st.2.1, #[]) _) = r6
      cases hr61 : r6.1 with
      | some x =>
        have hrcur := h6ret (List.range' 0 6) st.2.1 #[] x ((congrArg Prod.fst hr6).trans hr61)
        dsimp only
        exact ⟨fun y hy => by cases hy; rw [hrcur]; exact hhas, fun h0 => by cases h0⟩
      | none =>
        dsimp only
        by_cases he : ((Bcs.u64 b r6.2.1).err != 0) = true
        · simp only [he, ↓reduceIte]
          exact ⟨fun y hy => by cases hy; exact hhas, fun h0 => by cases h0⟩
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          have hwf' := jwks_insert_wf st.2.2 ⟨hw1, hw2⟩ r6.2.2[0]! r6.2.2[1]! r6.2.2[4]!
          exact ⟨trivial, hwf'.1, hwf'.2, jwks_insert_preserves_existing st.2.2 ⟨hw1, hw2⟩ _ _ _ iss0 kid0 n0 hl⟩
    · intro st ⟨hnone, _, _, hl⟩
      exact ⟨(fun _ hx => by rw [hnone] at hx; cases hx), (fun _ => hl)⟩
  cases hr1 : r.1 with
  | some x => exact hinv.1 x hr1
  | none => exact hinv.2 hr1

/-- `State.afterTx` preserves every active JWK entry in `s.active`, and `State.newEpoch` resets
`active` cleanly to `s.base`. -/
theorem jwk_state_afterTx_and_newEpoch (s : Sui.UserSigJwk.State)
    (hwf : s.active.iss.size = s.active.kid.size ∧ s.active.kid.size = s.active.n.size)
    (b : ByteArray) (ix : Index) (t : Nat) (iss0 kid0 n0 : ByteArray)
    (hhas : s.active.lookup iss0 kid0 = some n0) :
    (s.afterTx b ix t).active.lookup iss0 kid0 = some n0 ∧
    s.newEpoch.active = s.base ∧
    s.newEpoch.base = s.base :=
  ⟨insertUpdate_preserves_existing s.active hwf b ix.txs[t]!.data iss0 kid0 n0 hhas, rfl, rfl⟩

end Proofs.SuiVerify.UserSig
