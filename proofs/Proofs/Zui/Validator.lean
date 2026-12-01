import Proofs.Prelude
import Proofs.CryptoSym.Aead
import Proofs.CryptoSym.Hashes
import Sui.ValidatorKeys
import Sui.ValidatorRandomness
import Sui.ValidatorAuthority
import Sui.ValidatorNode

/-!
# Formal Verification of the Pure-Lean 4 Sui Validator Node Engine

100% Lean 4.36.0 kernel-checked proofs covering ALL 4 validator modules:
`Sui.ValidatorKeys`, `Sui.ValidatorRandomness`, `Sui.ValidatorAuthority`, `Sui.ValidatorNode`.

Zero `sorry`, zero custom `axiom`, zero `admit`, zero `native_decide`, zero `bv_decide`,
zero `unsafe`, zero `implemented_by`, and zero warnings.

## Verified Security & Protocol Guarantees
1. **Intent Domain Separation & Signing Watermarks (`Sui.ValidatorKeys`)**:
   - Strict injectivity of `IntentScope.toByte` across all 11 Sui intent scopes (`0..10`).
   - Byte-0 domain separation for `Intent.toBytes`, `intentMessage`, and `authoritySigningMessage`
     across arbitrary payloads and epochs (no cross-domain signature replay between
     `CheckpointSummary`, `TransactionEffects`, `ConsensusBlock`, `RandomnessDkg`, `ProofOfPossession`, etc.).
   - `SigningWatermarks` strict round monotonicity and checkpoint equivocation-freedom.
2. **Threshold Randomness DKG, ECIES & Beacon Soundness (`Sui.ValidatorRandomness`)**:
   - Full ECIES (`X25519 + HKDF-SHA256 + ChaCha20-Poly1305`) encrypt/decrypt round-trip and
     tag bitflip tamper rejection (lifted directly from `Proofs.CryptoSym.Aead`).
   - DKG threshold bounds and output commitment sizing.
   - Randomness round message `(epoch, round)` injectivity, duplicate/epoch/round partial
     rejection, threshold requirement, and exact 32-byte beacon output size.
3. **Object-Lock Equivocation-Freedom, Certificate Quorum & Checkpoint Chain Continuity (`Sui.ValidatorAuthority`)**:
   - Single-lock and atomic batch `ObjectLockTable` idempotence, existing-lock preservation,
     all-or-nothing rollback on conflict, and **equivocation impossibility**: two distinct
     `txDigest` values can NEVER both acquire the same `(ObjectID, SequenceNumber)` lock!
   - `AuthorityGate` epoch and reference gas price enforcement.
   - Full inductive invariant for `TxCertAggregator`: duplicate-free (`Nodup`) in-bounds signer
     indices, exact non-double-counted stake accounting, strict duplicate rejection, and
     `certified = true ↔ stake ≥ 6667`.
   - `CheckpointBuilder` chain-continuity theorem: `sequenceNumber = prev + 1`,
     `previousDigest = some prevDigest`, unconditionally non-decreasing intra-epoch gas summary,
     and `epoch` advances iff `endOfEpochData` was present!
   - `JwkObservationAggregator` duplicate-freedom, size/vote caps, and `≥ 6667` quorum emission.
4. **Validator Node Lifecycle & Epoch Reconfiguration Soundness (`Sui.ValidatorNode`)**:
   - `ValidatorSeat.activate` soundness and inactive-validator voting refusal.
   - `ValidatorNode.reconfigure` soundness: increments epoch by 1, installs new committee,
     recomputes seat, clears ALL stale old-epoch object locks (`∀ k, lookup k = none`),
     clears DKG state, and preserves anti-equivocation watermarks and checkpoint chain state!
-/

namespace Proofs.Zui.Validator

open Sui
open Sui.ValidatorKeys
open Sui.ValidatorRandomness
open Sui.ValidatorAuthority
open Sui.ValidatorNode
open Proofs.CryptoSym.Aead
open Proofs.CryptoSym.Hashes

-- ============================================================================
-- Shared Loop & ByteArray Helpers
-- ============================================================================

private theorem array_forIn_eq_toList {α β : Type} (arr : Array α) (s0 : β)
    (f : α → β → Id (ForInStep β)) :
    (forIn (m := Id) arr s0 f : β) = (forIn (m := Id) arr.toList s0 f : β) := by
  simp [Array.forIn_toList]

private theorem range_zero_size (n : Nat) : [:n].size = n := by
  simp [Std.Legacy.Range.size]

private theorem byteArray_getElem!_eq_getElem (b : ByteArray) (i : Nat) (hi : i < b.size) :
    b[i]! = b[i]'hi := by
  simp only [getElem!_pos, hi]

private theorem byteArray_getElem_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b)[i]'(by rw [ByteArray.size_append]; omega) = a[i]'hi := by
  have h1 : (a ++ b)[i]'(by rw [ByteArray.size_append]; omega) =
      (a ++ b).data[i]'(by rw [← ByteArray.size, ByteArray.size_append]; omega) := rfl
  have h2 : a[i]'hi = a.data[i]'hi := rfl
  rw [h1, h2]
  simp only [ByteArray.data_append]
  exact Array.getElem_append_left hi

private theorem byteArray_getElem_push_lt (b : ByteArray) (x : UInt8) (i : Nat) (hi : i < b.size) :
    (b.push x)[i]'(by rw [ByteArray.size_push]; omega) = b[i]'hi := by
  change (b.data.push x)[i]'(by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi) = b.data[i]'hi
  exact Array.getElem_push_lt hi

private theorem byteArray_getElem_push_eq (b : ByteArray) (x : UInt8) :
    (b.push x)[b.size]'(by rw [ByteArray.size_push]; omega) = x := by
  change (b.data.push x)[b.data.size]'(by rw [Array.size_push]; exact Nat.lt_succ_self _) = x
  exact Array.getElem_push_eq

private theorem fast_push16_size (b : ByteArray) (v : UInt64) :
    (Fast.push16 b v).size = b.size + 2 := by
  unfold Fast.push16
  rw [ByteArray.size_push, ByteArray.size_push]

private theorem fast_push32_size (b : ByteArray) (v : UInt64) :
    (Fast.push32 b v).size = b.size + 4 := by
  unfold Fast.push32
  rw [fast_push16_size, fast_push16_size]

private theorem fast_push64_size (b : ByteArray) (v : UInt64) :
    (Fast.push64 b v).size = b.size + 8 := by
  unfold Fast.push64
  rw [fast_push32_size, fast_push32_size]

private theorem fast_push16_get_lt (b : ByteArray) (v : UInt64) (i : Nat) (hi : i < b.size) :
    (Fast.push16 b v)[i]'(by rw [fast_push16_size]; omega) = b[i]'hi := by
  unfold Fast.push16
  rw [byteArray_getElem_push_lt _ _ i (by rw [ByteArray.size_push]; omega)]
  exact byteArray_getElem_push_lt b _ i hi

private theorem fast_push32_get_lt (b : ByteArray) (v : UInt64) (i : Nat) (hi : i < b.size) :
    (Fast.push32 b v)[i]'(by rw [fast_push32_size]; omega) = b[i]'hi := by
  unfold Fast.push32
  rw [fast_push16_get_lt _ _ i (by rw [fast_push16_size]; omega)]
  exact fast_push16_get_lt b _ i hi

private theorem fast_push64_get_lt (b : ByteArray) (v : UInt64) (i : Nat) (hi : i < b.size) :
    (Fast.push64 b v)[i]'(by rw [fast_push64_size]; omega) = b[i]'hi := by
  unfold Fast.push64
  rw [fast_push32_get_lt _ _ i (by rw [fast_push32_size]; omega)]
  exact fast_push32_get_lt b _ i hi

private theorem fast_push16_bytes (b : ByteArray) (v : UInt64) :
    (Fast.push16 b v)[b.size]'(by rw [fast_push16_size]; omega) = v.toUInt8 ∧
    (Fast.push16 b v)[b.size + 1]'(by rw [fast_push16_size]; omega) = (v >>> 8).toUInt8 := by
  unfold Fast.push16
  constructor
  · rw [byteArray_getElem_push_lt _ _ b.size (by rw [ByteArray.size_push]; omega)]
    exact byteArray_getElem_push_eq b v.toUInt8
  · have hsz : (b.push v.toUInt8).size = b.size + 1 := ByteArray.size_push
    have h := byteArray_getElem_push_eq (b.push v.toUInt8) (v >>> 8).toUInt8
    simpa [hsz] using h

private theorem fast_push32_bytes (b : ByteArray) (v : UInt64) :
    (Fast.push32 b v)[b.size]'(by rw [fast_push32_size]; omega) = v.toUInt8 ∧
    (Fast.push32 b v)[b.size + 1]'(by rw [fast_push32_size]; omega) = (v >>> 8).toUInt8 ∧
    (Fast.push32 b v)[b.size + 2]'(by rw [fast_push32_size]; omega) = (v >>> 16).toUInt8 ∧
    (Fast.push32 b v)[b.size + 3]'(by rw [fast_push32_size]; omega) = ((v >>> 16) >>> 8).toUInt8 := by
  unfold Fast.push32
  have h1 := fast_push16_bytes b v
  have h2 := fast_push16_bytes (Fast.push16 b v) (v >>> 16)
  have hsz : (Fast.push16 b v).size = b.size + 2 := fast_push16_size b v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fast_push16_get_lt _ _ b.size (by rw [hsz]; omega)]; exact h1.1
  · rw [fast_push16_get_lt _ _ (b.size + 1) (by rw [hsz]; omega)]; exact h1.2
  · simpa [hsz] using h2.1
  · simpa [hsz, Nat.add_assoc] using h2.2

private theorem fast_push64_bytes (b : ByteArray) (v : UInt64) :
    (Fast.push64 b v)[b.size]'(by rw [fast_push64_size]; omega) = v.toUInt8 ∧
    (Fast.push64 b v)[b.size + 1]'(by rw [fast_push64_size]; omega) = (v >>> 8).toUInt8 ∧
    (Fast.push64 b v)[b.size + 2]'(by rw [fast_push64_size]; omega) = (v >>> 16).toUInt8 ∧
    (Fast.push64 b v)[b.size + 3]'(by rw [fast_push64_size]; omega) = ((v >>> 16) >>> 8).toUInt8 ∧
    (Fast.push64 b v)[b.size + 4]'(by rw [fast_push64_size]; omega) = (v >>> 32).toUInt8 ∧
    (Fast.push64 b v)[b.size + 5]'(by rw [fast_push64_size]; omega) = ((v >>> 32) >>> 8).toUInt8 ∧
    (Fast.push64 b v)[b.size + 6]'(by rw [fast_push64_size]; omega) = ((v >>> 32) >>> 16).toUInt8 ∧
    (Fast.push64 b v)[b.size + 7]'(by rw [fast_push64_size]; omega) = (((v >>> 32) >>> 16) >>> 8).toUInt8 := by
  unfold Fast.push64
  have h1 := fast_push32_bytes b v
  have h2 := fast_push32_bytes (Fast.push32 b v) (v >>> 32)
  have hsz : (Fast.push32 b v).size = b.size + 4 := fast_push32_size b v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fast_push32_get_lt _ _ b.size (by rw [hsz]; omega)]; exact h1.1
  · rw [fast_push32_get_lt _ _ (b.size + 1) (by rw [hsz]; omega)]; exact h1.2.1
  · rw [fast_push32_get_lt _ _ (b.size + 2) (by rw [hsz]; omega)]; exact h1.2.2.1
  · rw [fast_push32_get_lt _ _ (b.size + 3) (by rw [hsz]; omega)]; exact h1.2.2.2
  · simpa [hsz] using h2.1
  · simpa [hsz, Nat.add_assoc] using h2.2.1
  · simpa [hsz, Nat.add_assoc] using h2.2.2.1
  · simpa [hsz, Nat.add_assoc] using h2.2.2.2

private theorem uint64_shift8_toNat (v : UInt64) : (v >>> 8).toNat = v.toNat / 256 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
  rw [h8]

private theorem uint64_shift16_toNat (v : UInt64) : (v >>> 16).toNat = v.toNat / 65536 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h16 : (16 : UInt64).toNat % 64 = 16 := rfl
  rw [h16]

private theorem uint64_shift32_toNat (v : UInt64) : (v >>> 32).toNat = v.toNat / 4294967296 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [h32]

private theorem nat_eq_of_div_mod (a b d : Nat) (hm : a % d = b % d) (hq : a / d = b / d) :
    a = b := by
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.div_add_mod b d
  rw [← h1, ← h2, hq, hm]

private theorem div_lt_256_of_lt_pow64 (n : Nat) (h : n < 2 ^ 64) :
    n / 4294967296 / 65536 / 256 < 256 := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hmul : 4294967296 * 65536 * 256 * 256 = 2 ^ 64 := by decide
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul]; exact h)

private theorem uint64_eq_of_8_bytes (v1 v2 : UInt64)
    (h0 : v1.toUInt8 = v2.toUInt8)
    (h1 : (v1 >>> 8).toUInt8 = (v2 >>> 8).toUInt8)
    (h2 : (v1 >>> 16).toUInt8 = (v2 >>> 16).toUInt8)
    (h3 : ((v1 >>> 16) >>> 8).toUInt8 = ((v2 >>> 16) >>> 8).toUInt8)
    (h4 : (v1 >>> 32).toUInt8 = (v2 >>> 32).toUInt8)
    (h5 : ((v1 >>> 32) >>> 8).toUInt8 = ((v2 >>> 32) >>> 8).toUInt8)
    (h6 : ((v1 >>> 32) >>> 16).toUInt8 = ((v2 >>> 32) >>> 16).toUInt8)
    (h7 : (((v1 >>> 32) >>> 16) >>> 8).toUInt8 = (((v2 >>> 32) >>> 16) >>> 8).toUInt8) :
    v1 = v2 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change v1.toNat = v2.toNat
  have b0 := congrArg UInt8.toNat h0
  have b1 := congrArg UInt8.toNat h1
  have b2 := congrArg UInt8.toNat h2
  have b3 := congrArg UInt8.toNat h3
  have b4 := congrArg UInt8.toNat h4
  have b5 := congrArg UInt8.toNat h5
  have b6 := congrArg UInt8.toNat h6
  have b7 := congrArg UInt8.toNat h7
  simp only [UInt64.toNat_toUInt8, uint64_shift8_toNat, uint64_shift16_toNat, uint64_shift32_toNat] at b0 b1 b2 b3 b4 b5 b6 b7
  have hhi1 : v1.toNat / 4294967296 / 65536 / 256 < 256 := div_lt_256_of_lt_pow64 v1.toNat v1.toBitVec.isLt
  have hhi2 : v2.toNat / 4294967296 / 65536 / 256 < 256 := div_lt_256_of_lt_pow64 v2.toNat v2.toBitVec.isLt
  have eq7 : v1.toNat / 4294967296 / 65536 / 256 = v2.toNat / 4294967296 / 65536 / 256 := by
    rw [← Nat.mod_eq_of_lt hhi1, ← Nat.mod_eq_of_lt hhi2]; exact b7
  have eq6 : v1.toNat / 4294967296 / 65536 = v2.toNat / 4294967296 / 65536 :=
    nat_eq_of_div_mod _ _ 256 b6 eq7
  have eq5 : v1.toNat / 4294967296 / 256 = v2.toNat / 4294967296 / 256 := by
    refine nat_eq_of_div_mod _ _ 256 b5 ?_
    simpa [Nat.div_div_eq_div_mul] using eq6
  have eq4 : v1.toNat / 4294967296 = v2.toNat / 4294967296 :=
    nat_eq_of_div_mod _ _ 256 b4 eq5
  have eq3 : v1.toNat / 65536 / 256 = v2.toNat / 65536 / 256 := by
    refine nat_eq_of_div_mod _ _ 256 b3 ?_
    simpa [Nat.div_div_eq_div_mul] using eq4
  have eq2 : v1.toNat / 65536 = v2.toNat / 65536 :=
    nat_eq_of_div_mod _ _ 256 b2 eq3
  have eq1 : v1.toNat / 256 = v2.toNat / 256 := by
    refine nat_eq_of_div_mod _ _ 256 b1 ?_
    simpa [Nat.div_div_eq_div_mul] using eq2
  exact nat_eq_of_div_mod _ _ 256 b0 eq1

private theorem fast_push64_eq_val {b1 b2 : ByteArray} {v1 v2 : UInt64}
    (hsz : b1.size = b2.size) (heq : Fast.push64 b1 v1 = Fast.push64 b2 v2) :
    v1 = v2 := by
  have hb1 := fast_push64_bytes b1 v1
  have hb2 := fast_push64_bytes b2 v2
  have atIdx : ∀ k (hk : k < 8),
      (Fast.push64 b1 v1)[b1.size + k]'(by rw [fast_push64_size]; omega) =
      (Fast.push64 b2 v2)[b2.size + k]'(by rw [fast_push64_size]; omega) := by
    intro k hk
    have h := congrArg (fun x => x[b1.size + k]!) heq
    rw [byteArray_getElem!_eq_getElem _ (b1.size + k) (by rw [fast_push64_size]; omega)] at h
    rw [byteArray_getElem!_eq_getElem _ (b1.size + k) (by rw [fast_push64_size, ← hsz]; omega)] at h
    simpa [hsz] using h
  refine uint64_eq_of_8_bytes v1 v2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h := atIdx 0 (by omega); simp only [Nat.add_zero] at h; rw [hb1.1, hb2.1] at h; exact h
  · have h := atIdx 1 (by omega); rw [hb1.2.1, hb2.2.1] at h; exact h
  · have h := atIdx 2 (by omega); rw [hb1.2.2.1, hb2.2.2.1] at h; exact h
  · have h := atIdx 3 (by omega); rw [hb1.2.2.2.1, hb2.2.2.2.1] at h; exact h
  · have h := atIdx 4 (by omega); rw [hb1.2.2.2.2.1, hb2.2.2.2.2.1] at h; exact h
  · have h := atIdx 5 (by omega); rw [hb1.2.2.2.2.2.1, hb2.2.2.2.2.2.1] at h; exact h
  · have h := atIdx 6 (by omega); rw [hb1.2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.1] at h; exact h
  · have h := atIdx 7 (by omega); rw [hb1.2.2.2.2.2.2.2, hb2.2.2.2.2.2.2.2] at h; exact h

-- ============================================================================
-- Section 1: ValidatorKeys — Intent Domain Separation, PoP & Watermarks
-- ============================================================================

/-- Every `IntentScope` maps to a strictly distinct canonical discriminant byte (`0..10`). -/
theorem intentScope_toByte_injective (s1 s2 : IntentScope)
    (h : s1.toByte = s2.toByte) : s1 = s2 := by
  cases s1 <;> cases s2 <;> simp [IntentScope.toByte] at h ⊢

theorem intentScope_eq_iff (s1 s2 : IntentScope) : s1.eq s2 = true ↔ s1 = s2 := by
  unfold IntentScope.eq
  constructor
  · intro h; exact intentScope_toByte_injective s1 s2 (beq_iff_eq.mp h)
  · intro h; subst h; simp

private theorem emptyWithCapacity_size (c : Nat) : (ByteArray.emptyWithCapacity c).size = 0 := by
  rfl

/-- Every serialized `Intent` is exactly 3 bytes long. -/
theorem intent_toBytes_size (i : Intent) : i.toBytes.size = 3 := by
  unfold Intent.toBytes
  rw [ByteArray.size_push, ByteArray.size_push, ByteArray.size_push, emptyWithCapacity_size]

/-- Byte 0 of `Intent.toBytes` is always `i.scope.toByte`. -/
theorem intent_toBytes_get0 (i : Intent) :
    i.toBytes[0]'(by rw [intent_toBytes_size]; omega) = i.scope.toByte := by
  unfold Intent.toBytes
  rw [byteArray_getElem_push_lt _ _ 0 (by rw [ByteArray.size_push, ByteArray.size_push, emptyWithCapacity_size]; omega)]
  rw [byteArray_getElem_push_lt _ _ 0 (by rw [ByteArray.size_push, emptyWithCapacity_size]; omega)]
  have h := byteArray_getElem_push_eq (ByteArray.emptyWithCapacity 3) i.scope.toByte
  simpa only [emptyWithCapacity_size] using h

/-- **Intent Prefix Domain Separation**: distinct `IntentScope`s yield distinct 3-byte prefixes. -/
theorem intent_suiApp_domain_separation (s1 s2 : IntentScope) (hne : s1 ≠ s2) :
    (Intent.suiApp s1).toBytes ≠ (Intent.suiApp s2).toBytes := by
  intro heq
  have h0 := congrArg (fun b => b[0]!) heq
  rw [byteArray_getElem!_eq_getElem _ 0 (by rw [intent_toBytes_size]; omega),
      byteArray_getElem!_eq_getElem _ 0 (by rw [intent_toBytes_size]; omega),
      intent_toBytes_get0, intent_toBytes_get0] at h0
  exact hne (intentScope_toByte_injective s1 s2 h0)

/-- Byte 0 of `intentMessage i payload` is always `i.scope.toByte`. -/
theorem intentMessage_get0 (i : Intent) (payload : ByteArray) :
    (intentMessage i payload)[0]'(by
      unfold intentMessage; rw [ByteArray.size_append, intent_toBytes_size]; omega) =
      i.scope.toByte := by
  unfold intentMessage
  rw [byteArray_getElem_append_left i.toBytes payload 0 (by rw [intent_toBytes_size]; omega)]
  exact intent_toBytes_get0 i

/-- **IntentMessage Domain Separation**: distinct `IntentScope`s NEVER collide under
`intentMessage`, even across arbitrary different payloads `p1, p2`. -/
theorem intentMessage_domain_separation (s1 s2 : IntentScope) (p1 p2 : ByteArray) (hne : s1 ≠ s2) :
    intentMessage (Intent.suiApp s1) p1 ≠ intentMessage (Intent.suiApp s2) p2 := by
  intro heq
  have h0 := congrArg (fun b => b[0]!) heq
  have hlt1 : 0 < (intentMessage (Intent.suiApp s1) p1).size := by
    unfold intentMessage; rw [ByteArray.size_append, intent_toBytes_size]; omega
  have hlt2 : 0 < (intentMessage (Intent.suiApp s2) p2).size := by
    unfold intentMessage; rw [ByteArray.size_append, intent_toBytes_size]; omega
  rw [byteArray_getElem!_eq_getElem _ 0 hlt1, byteArray_getElem!_eq_getElem _ 0 hlt2,
      intentMessage_get0, intentMessage_get0] at h0
  exact hne (intentScope_toByte_injective s1 s2 h0)

/-- Exact length of an authority signing message: `3 + bcsPayload.size + 8`. -/
theorem authoritySigningMessage_size (scope : IntentScope) (payload : ByteArray) (epoch : UInt64) :
    (authoritySigningMessage scope payload epoch).size = 3 + payload.size + 8 := by
  unfold authoritySigningMessage intentMessage
  rw [fast_push64_size, ByteArray.size_append, intent_toBytes_size]

/-- Byte 0 of `authoritySigningMessage` is always `scope.toByte`. -/
theorem authoritySigningMessage_get0 (scope : IntentScope) (payload : ByteArray) (epoch : UInt64) :
    (authoritySigningMessage scope payload epoch)[0]'(by rw [authoritySigningMessage_size]; omega) =
      scope.toByte := by
  unfold authoritySigningMessage
  have hlt : 0 < (intentMessage (Intent.suiApp scope) payload).size := by
    unfold intentMessage; rw [ByteArray.size_append, intent_toBytes_size]; omega
  rw [fast_push64_get_lt _ epoch 0 hlt]
  exact intentMessage_get0 (Intent.suiApp scope) payload

/-- **Authority Cross-Domain Replay Impossibility**: signatures under two distinct `IntentScope`s
(e.g. `CheckpointSummary`, `TransactionEffects`, `ConsensusBlock`, `RandomnessDkg`,
`ProofOfPossession`) sign strictly disjoint byte messages for ALL payloads and ALL epochs. -/
theorem authoritySigningMessage_domain_separation
    (s1 s2 : IntentScope) (p1 p2 : ByteArray) (e1 e2 : UInt64) (hne : s1 ≠ s2) :
    authoritySigningMessage s1 p1 e1 ≠ authoritySigningMessage s2 p2 e2 := by
  intro heq
  have h0 := congrArg (fun b => b[0]!) heq
  rw [byteArray_getElem!_eq_getElem _ 0 (by rw [authoritySigningMessage_size]; omega),
      byteArray_getElem!_eq_getElem _ 0 (by rw [authoritySigningMessage_size]; omega),
      authoritySigningMessage_get0, authoritySigningMessage_get0] at h0
  exact hne (intentScope_toByte_injective s1 s2 h0)

/-- Proof-of-Possession signing messages are strictly disjoint from every non-PoP authority message. -/
theorem popMessage_disjoint_from_other_intents (pk addr payload : ByteArray)
    (scope : IntentScope) (epoch : UInt64) (hne : scope ≠ .proofOfPossession) :
    popMessage pk addr ≠ authoritySigningMessage scope payload epoch := by
  unfold popMessage
  exact authoritySigningMessage_domain_separation .proofOfPossession scope _ payload 0 epoch
    (fun h => hne h.symm)

/-- `verifyPoP` rejects malformed key, address, or signature lengths. -/
theorem verifyPoP_rejects_bad_lengths (pk addr sig : ByteArray)
    (hbad : pk.size ≠ 96 ∨ addr.size ≠ 32 ∨ sig.size ≠ 48) :
    verifyPoP pk addr sig = false := by
  unfold verifyPoP
  have hcond : (pk.size != 96 || addr.size != 32 || sig.size != 48) = true := by
    rcases hbad with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  simp [hcond]

/-- Derived Sui Ed25519 account addresses are always exactly 32 bytes. -/
theorem suiAddressOfEd25519_size (pk : ByteArray) : (suiAddressOfEd25519 pk).size = 32 := by
  unfold suiAddressOfEd25519
  exact blake2b_hash256_size _

/-- Empty signing watermarks accept any first block and checkpoint. -/
theorem signingWatermarks_empty_allows (e seq : UInt64) (r : UInt32) (d : ByteArray) :
    SigningWatermarks.empty.allowBlock e r = true ∧
    SigningWatermarks.empty.allowCheckpoint e seq d = true := by
  simp [SigningWatermarks.empty, SigningWatermarks.allowBlock, SigningWatermarks.allowCheckpoint]

/-- **Block Watermark Anti-Equivocation**: after recording `(epoch, round)`, signing in the same
epoch requires a strictly higher round (`round' > round`). -/
theorem signingWatermarks_block_no_equivocation (w : SigningWatermarks)
    (e : UInt64) (r r' : UInt32)
    (hallow : (w.recordBlock e r).allowBlock e r' = true) : r' > r := by
  unfold SigningWatermarks.recordBlock SigningWatermarks.allowBlock at hallow
  simp at hallow
  exact hallow

/-- **Block Watermark Epoch Monotonicity**: after recording `(epoch, round)`, an older epoch
is never permitted. -/
theorem signingWatermarks_block_no_epoch_regression (w : SigningWatermarks)
    (e e' : UInt64) (r r' : UInt32)
    (hallow : (w.recordBlock e r).allowBlock e' r' = true) : e' ≥ e := by
  unfold SigningWatermarks.recordBlock SigningWatermarks.allowBlock at hallow
  dsimp only at hallow
  by_cases he : e' = e
  · subst he; exact UInt64.le_refl e'
  · have hne : (e' != e) = true := by simp [he]
    rw [hne] at hallow
    simp only [↓reduceIte, decide_eq_true_eq] at hallow
    exact UInt64.le_of_lt hallow

/-- **Checkpoint Watermark Equivocation-Freedom**: after recording `(epoch, seq, d1)`,
allowing `(epoch, seq, d2)` strictly forces `d2 = d1` (impossible to sign two conflicting summaries). -/
theorem signingWatermarks_checkpoint_no_equivocation (w : SigningWatermarks)
    (e seq : UInt64) (d1 d2 : ByteArray)
    (hallow : (w.recordCheckpoint e seq d1).allowCheckpoint e seq d2 = true) : d2 = d1 := by
  unfold SigningWatermarks.recordCheckpoint SigningWatermarks.allowCheckpoint at hallow
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hallow
  exact hallow

/-- Re-signing the exact same checkpoint `(epoch, seq, d)` is idempotently permitted. -/
theorem signingWatermarks_checkpoint_idempotent (w : SigningWatermarks)
    (e seq : UInt64) (d : ByteArray) :
    (w.recordCheckpoint e seq d).allowCheckpoint e seq d = true := by
  unfold SigningWatermarks.recordCheckpoint SigningWatermarks.allowCheckpoint
  simp

-- ============================================================================
-- Section 2: ValidatorRandomness — ECIES Round-Trip, Tamper Rejection, DKG & Beacon
-- ============================================================================

/-- `eciesEncrypt` rejects secret keys not of length 32. -/
theorem eciesEncrypt_rejects_bad_sk_len (ephSk recPk pt aad : ByteArray) (h : ephSk.size ≠ 32) :
    eciesEncrypt ephSk recPk pt aad = none := by
  unfold eciesEncrypt
  simp [h]

/-- `eciesEncrypt` rejects recipient public keys not of length 32. -/
theorem eciesEncrypt_rejects_bad_pk_len (ephSk recPk pt aad : ByteArray) (h : recPk.size ≠ 32) :
    eciesEncrypt ephSk recPk pt aad = none := by
  unfold eciesEncrypt
  simp [h]

/-- `eciesDecrypt` rejects ciphertexts shorter than the 16-byte Poly1305 tag. -/
theorem eciesDecrypt_rejects_short_ciphertext (recSk : ByteArray) (ct : EciesCiphertext)
    (aad : ByteArray) (h : ct.ciphertext.size < 16) :
    eciesDecrypt recSk ct aad = none := by
  unfold eciesDecrypt
  have hlt : decide (ct.ciphertext.size < 16) = true := decide_eq_true h
  simp [hlt]

/-- Exact output sizes produced by `eciesSealWithShared`. -/
theorem eciesSealWithShared_sizes (sh eph pt aad : ByteArray) (ct : EciesCiphertext)
    (h : eciesSealWithShared sh eph pt aad = some ct) :
    ct.ephemeralPub = eph ∧ ct.ephemeralPub.size = 32 ∧
    ct.nonce.size = 12 ∧ ct.ciphertext.size = pt.size + 16 := by
  unfold eciesSealWithShared at h
  by_cases h1 : (eph.size != 32 || sh.size != 32 || X25519.isZero sh) = true
  · simp [h1] at h
  · have hf1 : (eph.size != 32 || sh.size != 32 || X25519.isZero sh) = false := Bool.eq_false_iff.mpr h1
    simp only [hf1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : ((eciesDeriveKey sh eph).size != 32 || (eciesDeriveNonce sh eph).size != 12) = true
    · simp [h2] at h
    · have hf2 : ((eciesDeriveKey sh eph).size != 32 || (eciesDeriveNonce sh eph).size != 12) = false :=
        Bool.eq_false_iff.mpr h2
      simp only [hf2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h1 h2
      refine ⟨rfl, h1.1.1, h2.2, chachapoly_encrypt_size _ _ aad pt⟩

/-- **ECIES Symmetric Seal/Open Round-Trip**: opening any ciphertext sealed with `eciesSealWithShared`
under the same shared secret and AAD recovers the exact original plaintext `some pt`. -/
theorem eciesOpenWithShared_eciesSealWithShared_roundtrip
    (sh eph pt aad : ByteArray) (ct : EciesCiphertext)
    (hseal : eciesSealWithShared sh eph pt aad = some ct) :
    eciesOpenWithShared sh ct aad = some pt := by
  unfold eciesSealWithShared at hseal
  by_cases h1 : (eph.size != 32 || sh.size != 32 || X25519.isZero sh) = true
  · simp [h1] at hseal
  · have hf1 : (eph.size != 32 || sh.size != 32 || X25519.isZero sh) = false := Bool.eq_false_iff.mpr h1
    simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hseal
    by_cases h2 : ((eciesDeriveKey sh eph).size != 32 || (eciesDeriveNonce sh eph).size != 12) = true
    · simp [h2] at hseal
    · have hf2 : ((eciesDeriveKey sh eph).size != 32 || (eciesDeriveNonce sh eph).size != 12) = false :=
        Bool.eq_false_iff.mpr h2
      simp only [hf2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hseal
      subst hseal
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h1 h2
      unfold eciesOpenWithShared
      have hsz : (ChaChaPoly.encrypt (eciesDeriveKey sh eph) (eciesDeriveNonce sh eph) aad pt).size = pt.size + 16 :=
        chachapoly_encrypt_size _ _ aad pt
      have hnotlt : ¬ ((ChaChaPoly.encrypt (eciesDeriveKey sh eph) (eciesDeriveNonce sh eph) aad pt).size < 16) := by
        omega
      simp only [h1.1.1, h1.1.2, h1.2, h2.1, h2.2, hnotlt, bne_self_eq_false, Bool.or_self,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      exact chachapoly_decrypt_encrypt (eciesDeriveKey sh eph) (eciesDeriveNonce sh eph) aad pt

/-- **Full ECIES Encrypt/Decrypt Round-Trip**: given X25519 Diffie-Hellman agreement
`x25519 recSk (publicKey ephSk) = x25519 ephSk recPk` and valid 32-byte recipient secret key,
`eciesDecrypt` recovers the exact plaintext encrypted by `eciesEncrypt`. -/
theorem eciesEncrypt_eciesDecrypt_roundtrip
    (ephSk recSk recPk pt aad : ByteArray) (ct : EciesCiphertext)
    (hrecSk : recSk.size = 32)
    (hdh : X25519.x25519 recSk (X25519.publicKey ephSk) = X25519.x25519 ephSk recPk)
    (henc : eciesEncrypt ephSk recPk pt aad = some ct) :
    eciesDecrypt recSk ct aad = some pt := by
  unfold eciesEncrypt at henc
  by_cases h1 : (ephSk.size != 32 || recPk.size != 32) = true
  · simp [h1] at henc
  · have hf1 : (ephSk.size != 32 || recPk.size != 32) = false := Bool.eq_false_iff.mpr h1
    simp only [hf1, Bool.false_eq_true, ↓reduceIte] at henc
    have hsizes := eciesSealWithShared_sizes _ _ _ _ ct henc
    unfold eciesDecrypt
    have hnotlt : ¬ (ct.ciphertext.size < 16) := by omega
    simp only [hrecSk, hsizes.2.1, hsizes.2.2.1, hnotlt, bne_self_eq_false, Bool.or_self,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hsizes.1, hdh]
    exact eciesOpenWithShared_eciesSealWithShared_roundtrip _ _ pt aad ct henc

/-- **ECIES Poly1305 Tag Tamper Rejection**: flipping ANY nonzero bit mask `delta ≠ 0` in ANY byte
`j < 16` of the 16-byte authentication tag strictly forces `eciesOpenWithShared` to return `none`. -/
theorem eciesOpenWithShared_rejects_tag_bitflip
    (sh eph pt aad : ByteArray) (ct : EciesCiphertext)
    (j : Nat) (hj : j < 16) (delta : UInt8) (hdelta : delta ≠ 0)
    (hseal : eciesSealWithShared sh eph pt aad = some ct) :
    let ct' : EciesCiphertext :=
      { ct with ciphertext := ct.ciphertext.set! (pt.size + j) (ct.ciphertext[pt.size + j]! ^^^ delta) }
    eciesOpenWithShared sh ct' aad = none := by
  dsimp only
  unfold eciesSealWithShared at hseal
  by_cases h1 : (eph.size != 32 || sh.size != 32 || X25519.isZero sh) = true
  · simp [h1] at hseal
  · have hf1 : (eph.size != 32 || sh.size != 32 || X25519.isZero sh) = false := Bool.eq_false_iff.mpr h1
    simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hseal
    by_cases h2 : ((eciesDeriveKey sh eph).size != 32 || (eciesDeriveNonce sh eph).size != 12) = true
    · simp [h2] at hseal
    · have hf2 : ((eciesDeriveKey sh eph).size != 32 || (eciesDeriveNonce sh eph).size != 12) = false :=
        Bool.eq_false_iff.mpr h2
      simp only [hf2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hseal
      subst hseal
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h1 h2
      unfold eciesOpenWithShared
      have hsz : (ChaChaPoly.encrypt (eciesDeriveKey sh eph) (eciesDeriveNonce sh eph) aad pt).size = pt.size + 16 :=
        chachapoly_encrypt_size _ _ aad pt
      have hsz' : ((ChaChaPoly.encrypt (eciesDeriveKey sh eph) (eciesDeriveNonce sh eph) aad pt).set!
          (pt.size + j) ((ChaChaPoly.encrypt (eciesDeriveKey sh eph) (eciesDeriveNonce sh eph) aad pt)[pt.size + j]! ^^^ delta)).size =
          pt.size + 16 := by
        rw [ByteArray.size_set!, hsz]
      have hnotlt : ¬ (((ChaChaPoly.encrypt (eciesDeriveKey sh eph) (eciesDeriveNonce sh eph) aad pt).set!
          (pt.size + j) ((ChaChaPoly.encrypt (eciesDeriveKey sh eph) (eciesDeriveNonce sh eph) aad pt)[pt.size + j]! ^^^ delta)).size < 16) := by
        omega
      simp only [h1.1.1, h1.1.2, h1.2, h2.1, h2.2, hnotlt, bne_self_eq_false, Bool.or_self,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      exact chachapoly_decrypt_tag_bitflip_none (eciesDeriveKey sh eph) (eciesDeriveNonce sh eph) aad pt
        j hj delta hdelta

/-- **ECIES Decrypt Tag Tamper Rejection** lifted directly to `eciesDecrypt`. -/
theorem eciesDecrypt_rejects_tag_bitflip
    (ephSk recSk recPk pt aad : ByteArray) (ct : EciesCiphertext)
    (j : Nat) (hj : j < 16) (delta : UInt8) (hdelta : delta ≠ 0)
    (hrecSk : recSk.size = 32)
    (hdh : X25519.x25519 recSk (X25519.publicKey ephSk) = X25519.x25519 ephSk recPk)
    (henc : eciesEncrypt ephSk recPk pt aad = some ct) :
    let ct' : EciesCiphertext :=
      { ct with ciphertext := ct.ciphertext.set! (pt.size + j) (ct.ciphertext[pt.size + j]! ^^^ delta) }
    eciesDecrypt recSk ct' aad = none := by
  dsimp only
  unfold eciesEncrypt at henc
  by_cases h1 : (ephSk.size != 32 || recPk.size != 32) = true
  · simp [h1] at henc
  · have hf1 : (ephSk.size != 32 || recPk.size != 32) = false := Bool.eq_false_iff.mpr h1
    simp only [hf1, Bool.false_eq_true, ↓reduceIte] at henc
    have hsizes := eciesSealWithShared_sizes _ _ _ _ ct henc
    unfold eciesDecrypt
    have hsz' : (ct.ciphertext.set! (pt.size + j) (ct.ciphertext[pt.size + j]! ^^^ delta)).size = pt.size + 16 := by
      rw [ByteArray.size_set!, hsizes.2.2.2]
    have hnotlt : ¬ ((ct.ciphertext.set! (pt.size + j) (ct.ciphertext[pt.size + j]! ^^^ delta)).size < 16) := by
      omega
    simp only [hrecSk, hsizes.2.1, hsizes.2.2.1, hnotlt, bne_self_eq_false, Bool.or_self,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    have hopen := eciesOpenWithShared_rejects_tag_bitflip
      (X25519.x25519 ephSk recPk) (X25519.publicKey ephSk) pt aad ct j hj delta hdelta henc
    rw [hsizes.1, hdh]
    simpa only [hsizes.1] using hopen

/-- Feldman VSS share verification strictly rejects share index `0` and empty commitment lists. -/
theorem verifyVssShare_rejects_invalid (commitments : Array Bls.G2A) (idx : UInt64) (val : Fr)
    (h : idx = 0 ∨ commitments.size = 0) :
    verifyVssShare commitments idx val = false := by
  unfold verifyVssShare
  rcases h with rfl | h0
  · simp
  · simp [h0]

/-- **DKG Threshold Soundness**: `DkgState.finalize` succeeds ONLY when `threshold > 0`,
at least `threshold` valid deals have been accepted, and deals/shares remain 1-to-1 aligned. -/
theorem dkg_finalize_requires_threshold (st : DkgState) (out : DkgOutput)
    (h : st.finalize = some out) :
    st.threshold > 0 ∧ st.acceptedDeals.size ≥ st.threshold ∧
    st.acceptedDeals.size = st.decryptedShares.size := by
  unfold DkgState.finalize at h
  by_cases hbad : st.threshold = 0 ∨ st.acceptedDeals.size < st.threshold ∨ st.acceptedDeals.size ≠ st.decryptedShares.size
  · have hcond : (st.threshold == 0 || decide (st.acceptedDeals.size < st.threshold) ||
        st.acceptedDeals.size != st.decryptedShares.size) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp [Id.run, hcond] at h
  · have h1 : st.threshold ≠ 0 := fun x => hbad (Or.inl x)
    have h2 : ¬ (st.acceptedDeals.size < st.threshold) := fun x => hbad (Or.inr (Or.inl x))
    have h3 : st.acceptedDeals.size = st.decryptedShares.size :=
      Decidable.byContradiction fun x => hbad (Or.inr (Or.inr x))
    omega

/-- **Randomness Round Message Size**: `roundMessage epoch round` is always exactly 32 bytes. -/
theorem roundMessage_size (epoch round : UInt64) : (roundMessage epoch round).size = 32 := by
  unfold roundMessage
  rw [fast_push64_size, fast_push64_size]
  have hpre : ("random_beacon_v1".toUTF8).size = 16 := by decide
  omega

/-- **Randomness Round Message Injectivity**: distinct `(epoch, round)` pairs produce distinct
beacon signing messages (preventing cross-epoch and cross-round randomness replay). -/
theorem roundMessage_injective (e1 r1 e2 r2 : UInt64)
    (heq : roundMessage e1 r1 = roundMessage e2 r2) : e1 = e2 ∧ r1 = r2 := by
  unfold roundMessage at heq
  have hsz1 : (Fast.push64 "random_beacon_v1".toUTF8 e1).size =
              (Fast.push64 "random_beacon_v1".toUTF8 e2).size := by
    rw [fast_push64_size, fast_push64_size]
  have hr : r1 = r2 := fast_push64_eq_val hsz1 heq
  have hpre1 : Fast.push64 "random_beacon_v1".toUTF8 e1 = Fast.push64 "random_beacon_v1".toUTF8 e2 := by
    apply Proofs.byteArray_ext
    apply Array.ext
    · change (Fast.push64 "random_beacon_v1".toUTF8 e1).size = (Fast.push64 "random_beacon_v1".toUTF8 e2).size
      exact hsz1
    · intro i hi1 hi2
      have hszlt : i < (Fast.push64 "random_beacon_v1".toUTF8 e1).size := hi1
      have h1 := fast_push64_get_lt (Fast.push64 "random_beacon_v1".toUTF8 e1) r1 i hszlt
      have h2 := fast_push64_get_lt (Fast.push64 "random_beacon_v1".toUTF8 e2) r2 i (by rw [← hsz1]; exact hszlt)
      have h3 := congrArg (fun b => b[i]!) heq
      rw [byteArray_getElem!_eq_getElem _ i (by rw [fast_push64_size]; omega),
          byteArray_getElem!_eq_getElem _ i (by rw [fast_push64_size, ← hsz1]; omega),
          h1, h2] at h3
      exact h3
  have he : e1 = e2 := fast_push64_eq_val rfl hpre1
  exact ⟨he, hr⟩

/-- `RandomnessRound.addPartial` strictly ignores partials from a wrong epoch. -/
theorem randomnessRound_addPartial_rejects_wrong_epoch (rr : RandomnessRound) (ps : PartialSig)
    (h : ps.epoch ≠ rr.epoch) : rr.addPartial ps = rr := by
  unfold RandomnessRound.addPartial
  simp [h]

/-- `RandomnessRound.addPartial` strictly ignores partials from a wrong round. -/
theorem randomnessRound_addPartial_rejects_wrong_round (rr : RandomnessRound) (ps : PartialSig)
    (h : ps.round ≠ rr.round) : rr.addPartial ps = rr := by
  unfold RandomnessRound.addPartial
  simp [h]

/-- `RandomnessRound.addPartial` strictly rejects duplicate share indices. -/
theorem randomnessRound_addPartial_rejects_duplicate (rr : RandomnessRound) (ps : PartialSig)
    (h : rr.hasShareIndex ps.shareIndex = true) : rr.addPartial ps = rr := by
  unfold RandomnessRound.addPartial
  by_cases h1 : ps.epoch != rr.epoch || ps.round != rr.round
  · simp [h1]
  · simp [h1, h]

/-- **Randomness Beacon Threshold Requirement**: `combine` succeeds only with `threshold > 0`,
at least `threshold` partials, and non-empty VSS commitments. -/
theorem randomnessRound_combine_requires_threshold (rr : RandomnessRound) (b : RandomnessBeacon)
    (h : rr.combine = some b) :
    rr.threshold > 0 ∧ rr.partials.size ≥ rr.threshold ∧ rr.vssCommitments.size > 0 := by
  unfold RandomnessRound.combine at h
  by_cases hbad : rr.threshold = 0 ∨ rr.partials.size < rr.threshold ∨ rr.vssCommitments.size = 0
  · have hcond : (rr.threshold == 0 || decide (rr.partials.size < rr.threshold) ||
        rr.vssCommitments.size == 0) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp [Id.run, hcond] at h
  · have h1 : rr.threshold ≠ 0 := fun x => hbad (Or.inl x)
    have h2 : ¬ (rr.partials.size < rr.threshold) := fun x => hbad (Or.inr (Or.inl x))
    have h3 : rr.vssCommitments.size ≠ 0 := fun x => hbad (Or.inr (Or.inr x))
    omega

private theorem forIn_early_none_only {α σ : Type} {ρ : Type}
    (l : List α) (st : Option (Option ρ) × σ)
    (f : α → Option (Option ρ) × σ → Id (ForInStep (Option (Option ρ) × σ)))
    (hstep : ∀ x s, s.1 = none →
      match (f x s : ForInStep (Option (Option ρ) × σ)) with
      | .done s' => s'.1 = some none
      | .yield s' => s'.1 = none)
    (hst : st.1 = none) (b : ρ) :
    (forIn (m := Id) l st f : Option (Option ρ) × σ).1 ≠ some (some b) := by
  induction l generalizing st with
  | nil =>
    rw [List.forIn_nil]
    change st.1 ≠ some (some b)
    rw [hst]; intro hc; cases hc
  | cons x xs ih =>
    rw [List.forIn_cons]
    simp only [pure, Bind.bind]
    have hx := hstep x st hst
    cases hf : (f x st : ForInStep (Option (Option ρ) × σ)) with
    | done s' =>
      rw [hf] at hx; rw [hx]; intro hc; cases hc
    | yield s' =>
      rw [hf] at hx; exact ih s' hx

/-- **Randomness Beacon 32-Byte Output Soundness**: every combined `RandomnessBeacon` has an
exact 32-byte `BLAKE2b-256` output matching the round's `(epoch, round)`. -/
theorem randomnessBeacon_output_size_32 (rr : RandomnessRound) (b : RandomnessBeacon)
    (h : rr.combine = some b) :
    b.output.size = 32 ∧ b.epoch = rr.epoch ∧ b.round = rr.round := by
  unfold RandomnessRound.combine at h
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at h
  by_cases h0 : (rr.threshold == 0 || decide (rr.partials.size < rr.threshold) || rr.vssCommitments.size == 0) = true
  · simp [h0] at h
  · have hf0 : (rr.threshold == 0 || decide (rr.partials.size < rr.threshold) || rr.vssCommitments.size == 0) = false :=
      Bool.eq_false_iff.mpr h0
    simp only [hf0, Bool.false_eq_true, ↓reduceIte] at h
    let step : Nat → Option (Option RandomnessBeacon) × Array UInt64 × Array Bls.G1 →
        Id (ForInStep (Option (Option RandomnessBeacon) × Array UInt64 × Array Bls.G1)) :=
      fun i __s =>
        if (rr.partials[i]!.signature.size != 48) = true then ForInStep.done (some none, __s.2.1, __s.2.2)
        else
          match Bls.signatureOfBytes rr.partials[i]!.signature with
          | none => ForInStep.done (some none, __s.2.1, __s.2.2)
          | some g1a =>
            ForInStep.yield (none, __s.2.1.push rr.partials[i]!.shareIndex, __s.2.2.push (Bls.G1.ofAffine g1a))
    have hnot : (forIn (m := Id) (List.range' 0 rr.threshold)
        ((none : Option (Option RandomnessBeacon)),
          Array.emptyWithCapacity rr.threshold, Array.emptyWithCapacity rr.threshold) step :
          Option (Option RandomnessBeacon) × Array UInt64 × Array Bls.G1).1 ≠ some (some b) := by
      refine forIn_early_none_only _ _ step ?_ rfl b
      intro i s _
      dsimp only [step]
      by_cases hsz : (rr.partials[i]!.signature.size != 48) = true
      · simp [hsz]
      · have hfsz : (rr.partials[i]!.signature.size != 48) = false := Bool.eq_false_iff.mpr hsz
        simp only [hfsz, Bool.false_eq_true, ↓reduceIte]
        cases Bls.signatureOfBytes rr.partials[i]!.signature <;> rfl
    dsimp only [step] at hnot
    generalize hres : (forIn (m := Id) (List.range' 0 rr.threshold)
        ((none : Option (Option RandomnessBeacon)),
          Array.emptyWithCapacity rr.threshold, Array.emptyWithCapacity rr.threshold)
        (fun i __s =>
          if (rr.partials[i]!.signature.size != 48) = true then ForInStep.done (some none, __s.2.1, __s.2.2)
          else
            match Bls.signatureOfBytes rr.partials[i]!.signature with
            | none => ForInStep.done (some none, __s.2.1, __s.2.2)
            | some g1a =>
              ForInStep.yield (none, __s.2.1.push rr.partials[i]!.shareIndex, __s.2.2.push (Bls.G1.ofAffine g1a))) :
          Option (Option RandomnessBeacon) × Array UInt64 × Array Bls.G1) = res at h hnot
    cases hr1 : res.1 with
    | some r =>
      rw [hr1] at h hnot
      exact absurd (congrArg some h) hnot
    | none =>
      rw [hr1] at h
      dsimp only at h
      cases hlag : lagrangeCoeffsAtZero res.2.1 with
      | none => simp [hlag] at h
      | some coeffs =>
        simp only [hlag] at h
        split at h
        · cases h
        · split at h
          · cases h
          · injection h with hb
            subst hb
            exact ⟨blake2b_hash256_size _, rfl, rfl⟩

-- ============================================================================
-- Section 3: ValidatorAuthority — Object-Lock Equivocation-Freedom,
--            TxCertAggregator Quorum & CheckpointBuilder Continuity
-- ============================================================================

private theorem objectLockKey_eq_iff (a b : ObjectLockKey) : a.eq b = true ↔ a = b := by
  unfold ObjectLockKey.eq
  cases a with | mk id1 v1 =>
  cases b with | mk id2 v2 =>
  simp

private def lookupEntriesList (entries : List ObjectLockEntry) (key : ObjectLockKey) : Option ByteArray :=
  match entries with
  | [] => none
  | e :: rest => if e.key.eq key then some e.txDigest else lookupEntriesList rest key

private theorem lookup_eq_lookupEntriesList (t : ObjectLockTable) (key : ObjectLockKey) :
    t.lookup key = lookupEntriesList t.entries.toList key := by
  unfold ObjectLockTable.lookup
  simp only [Id.run, pure, Bind.bind]
  rw [array_forIn_eq_toList]
  induction t.entries.toList with
  | nil => rfl
  | cons e rest ih =>
    rw [List.forIn_cons]
    simp only [pure, Bind.bind]
    unfold lookupEntriesList
    by_cases h : e.key.eq key = true
    · simp [h]
    · have hf : e.key.eq key = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem lookupEntriesList_append_some (l1 l2 : List ObjectLockEntry) (key : ObjectLockKey)
    (tx : ByteArray) (h : lookupEntriesList l1 key = some tx) :
    lookupEntriesList (l1 ++ l2) key = some tx := by
  induction l1 with
  | nil => simp [lookupEntriesList] at h
  | cons e rest ih =>
    simp only [List.cons_append, lookupEntriesList] at h ⊢
    split at h
    · rename_i heq; simp [heq, h]
    · rename_i hne; simp [hne]; exact ih h

private theorem lookupEntriesList_append_none (l1 l2 : List ObjectLockEntry) (key : ObjectLockKey)
    (h : lookupEntriesList l1 key = none) :
    lookupEntriesList (l1 ++ l2) key = lookupEntriesList l2 key := by
  induction l1 with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, lookupEntriesList] at h ⊢
    split at h
    · cases h
    · rename_i hne; simp [hne]; exact ih h

/-- An empty lock table holds no locks. -/
theorem lock_lookup_empty (epoch : UInt64) (key : ObjectLockKey) :
    (ObjectLockTable.empty epoch).lookup key = none := by
  rw [lookup_eq_lookupEntriesList]; rfl

/-- Pushing a lock for an unlocked key makes `lookup` return that exact `txDigest`. -/
theorem lock_lookup_push_new (t : ObjectLockTable) (key : ObjectLockKey) (tx : ByteArray)
    (hnone : t.lookup key = none) :
    ({ t with entries := t.entries.push ⟨key, tx⟩ } : ObjectLockTable).lookup key = some tx := by
  rw [lookup_eq_lookupEntriesList] at hnone ⊢
  simp only [Array.toList_push]
  rw [lookupEntriesList_append_none _ _ key hnone]
  simp [lookupEntriesList, objectLockKey_eq_iff]

/-- Pushing ANY new entry never alters or removes an already-held lock. -/
theorem lock_lookup_push_preserves (t : ObjectLockTable) (e : ObjectLockEntry)
    (k : ObjectLockKey) (tx : ByteArray) (hsome : t.lookup k = some tx) :
    ({ t with entries := t.entries.push e } : ObjectLockTable).lookup k = some tx := by
  rw [lookup_eq_lookupEntriesList] at hsome ⊢
  simp only [Array.toList_push]
  exact lookupEntriesList_append_some _ [e] k tx hsome

/-- **Object-Lock Idempotence**: re-acquiring a key already locked by the SAME `txDigest`
returns `.alreadyOurs` and leaves the table identical. -/
theorem lock_acquire_idempotent (t : ObjectLockTable) (key : ObjectLockKey) (tx : ByteArray)
    (h : t.lookup key = some tx) :
    t.acquire key tx = ⟨.alreadyOurs, t⟩ := by
  unfold ObjectLockTable.acquire
  simp [h]

/-- **Object-Lock Equivocation-Freedom (`lock_equivocation_impossible`)**:
if `key` is already locked by `tx1` and `tx1 ≠ tx2`, `acquire key tx2` STRICTLY returns
`.lockConflict tx1` and leaves the lock table completely unchanged! -/
theorem lock_equivocation_impossible (t : ObjectLockTable) (key : ObjectLockKey)
    (tx1 tx2 : ByteArray) (h : t.lookup key = some tx1) (hne : tx1 ≠ tx2) :
    t.acquire key tx2 = ⟨.lockConflict tx1, t⟩ := by
  unfold ObjectLockTable.acquire
  simp [h, hne]

/-- Any non-conflicting `acquire` leaves `key` locked by `tx`. -/
theorem lock_acquire_succeeds_locks_key (t : ObjectLockTable) (key : ObjectLockKey) (tx : ByteArray)
    (hok : (t.acquire key tx).status.isConflict = false) :
    (t.acquire key tx).table.lookup key = some tx := by
  unfold ObjectLockTable.acquire at hok ⊢
  cases h : t.lookup key with
  | none =>
    exact lock_lookup_push_new t key tx h
  | some existing =>
    by_cases heq : existing = tx
    · subst heq; simp [h]
    · simp [h, heq, LockAcquireStatus.isConflict] at hok

/-- **Two-Transaction Equivocation Impossibility**: starting from ANY table `t`, once
`tx1` successfully acquires `key`, ANY subsequent attempt by a distinct `tx2 ≠ tx1` to
acquire the same `key` MUST fail with `.lockConflict tx1`! -/
theorem lock_two_distinct_txs_cannot_both_acquire (t : ObjectLockTable) (key : ObjectLockKey)
    (tx1 tx2 : ByteArray) (hne : tx1 ≠ tx2)
    (h1 : (t.acquire key tx1).status.isConflict = false) :
    (t.acquire key tx1).table.acquire key tx2 = ⟨.lockConflict tx1, (t.acquire key tx1).table⟩ := by
  have hheld := lock_acquire_succeeds_locks_key t key tx1 h1
  exact lock_equivocation_impossible _ key tx1 tx2 hheld hne

/-- Acquiring any lock preserves every pre-existing lock in the table. -/
theorem lock_acquire_preserves_existing (t : ObjectLockTable) (k1 k2 : ObjectLockKey)
    (tx1 tx2 : ByteArray) (h : t.lookup k1 = some tx1) :
    (t.acquire k2 tx2).table.lookup k1 = some tx1 := by
  unfold ObjectLockTable.acquire
  cases h2 : t.lookup k2 with
  | none => exact lock_lookup_push_preserves t ⟨k2, tx2⟩ k1 tx1 h
  | some ex =>
    by_cases heq : ex = tx2
    · simp [heq, h]
    · simp [heq, h]

private def findConflictList (t : ObjectLockTable) (keys : List ObjectLockKey) (tx : ByteArray) :
    Option (ObjectLockKey × ByteArray) :=
  match keys with
  | [] => none
  | k :: rest =>
    match t.lookup k with
    | some ex => if ex != tx then some (k, ex) else findConflictList t rest tx
    | none => findConflictList t rest tx

private theorem findConflict_eq_list (t : ObjectLockTable) (keys : Array ObjectLockKey) (tx : ByteArray) :
    t.findConflict keys tx = findConflictList t keys.toList tx := by
  unfold ObjectLockTable.findConflict
  simp only [Id.run, pure, Bind.bind]
  rw [array_forIn_eq_toList]
  induction keys.toList with
  | nil => rfl
  | cons k rest ih =>
    rw [List.forIn_cons]
    simp only [pure, Bind.bind]
    unfold findConflictList
    cases hl : t.lookup k with
    | none => exact ih
    | some ex =>
      by_cases hne : (ex != tx) = true
      · simp [hne]
      · have hf : (ex != tx) = false := Bool.eq_false_iff.mpr hne
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem findConflictList_none_implies_no_conflict (t : ObjectLockTable)
    (keys : List ObjectLockKey) (tx : ByteArray)
    (hnone : findConflictList t keys tx = none) :
    ∀ k ∈ keys, ∀ ex, t.lookup k = some ex → ex = tx := by
  induction keys with
  | nil => intro k hk; cases hk
  | cons k0 rest ih =>
    unfold findConflictList at hnone
    intro k hk ex hl
    cases h0 : t.lookup k0 with
    | none =>
      simp only [h0] at hnone
      rcases List.mem_cons.mp hk with rfl | hmem
      · rw [h0] at hl; cases hl
      · exact ih hnone k hmem ex hl
    | some ex0 =>
      simp only [h0] at hnone
      by_cases hne : ex0 = tx
      · have hf : (ex0 != tx) = false := by simp [hne]
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hnone
        rcases List.mem_cons.mp hk with rfl | hmem
        · rw [h0] at hl; injection hl with hEq; subst hEq; exact hne
        · exact ih hnone k hmem ex hl
      · have ht : (ex0 != tx) = true := by simp [hne]
        simp [ht] at hnone

private theorem findConflictList_mem_conflict_isSome (t : ObjectLockTable)
    (keys : List ObjectLockKey) (tx : ByteArray)
    (k : ObjectLockKey) (hk : k ∈ keys) (ex : ByteArray)
    (hl : t.lookup k = some ex) (hne : ex ≠ tx) :
    ∃ k' ex', findConflictList t keys tx = some (k', ex') := by
  cases hf : findConflictList t keys tx with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    have heq := findConflictList_none_implies_no_conflict t keys tx hf k hk ex hl
    exact absurd heq hne

/-- **Atomic All-or-Nothing Batch Lock Rollback**: if ANY key in `keys` conflicts with an existing
lock, `acquireBatch` returns `.lockConflict` and leaves the ENTIRE table untouched. -/
theorem lock_acquireBatch_atomic_on_conflict (t : ObjectLockTable)
    (keys : Array ObjectLockKey) (tx : ByteArray) (k : ObjectLockKey) (ex : ByteArray)
    (hconf : t.findConflict keys tx = some (k, ex)) :
    t.acquireBatch keys tx = ⟨.lockConflict ex, t⟩ := by
  unfold ObjectLockTable.acquireBatch
  simp [Id.run, pure, hconf]

/-- If any input key in `keys` is locked by a distinct transaction, `acquireBatch` strictly
refuses and leaves `t` untouched. -/
theorem lock_acquireBatch_rejects_any_conflicting_key (t : ObjectLockTable)
    (keys : Array ObjectLockKey) (tx : ByteArray) (k : ObjectLockKey)
    (hk : k ∈ keys.toList) (ex : ByteArray) (hl : t.lookup k = some ex) (hne : ex ≠ tx) :
    ∃ ex', t.acquireBatch keys tx = ⟨.lockConflict ex', t⟩ := by
  have ⟨k', ex', hf⟩ := findConflictList_mem_conflict_isSome t keys.toList tx k hk ex hl hne
  rw [← findConflict_eq_list] at hf
  exact ⟨ex', lock_acquireBatch_atomic_on_conflict t keys tx k' ex' hf⟩

private def acquireBatchStep (tx : ByteArray) (k : ObjectLockKey)
    (st : ObjectLockTable × Bool) : Id (ForInStep (ObjectLockTable × Bool)) :=
  let r := st.1.acquire k tx
  match r.status with
  | .alreadyOurs => pure (ForInStep.yield (r.table, st.2))
  | _ => pure (ForInStep.yield (r.table, false))

private theorem acquireBatchStep_preserves (tx : ByteArray)
    (ls : List ObjectLockKey) (tb : ObjectLockTable) (b : Bool)
    (k1 : ObjectLockKey) (tx1 : ByteArray) (h : tb.lookup k1 = some tx1) :
    (forIn (m := Id) ls (tb, b) (acquireBatchStep tx)).1.lookup k1 = some tx1 := by
  induction ls generalizing tb b with
  | nil => exact h
  | cons x xs ih =>
    rw [List.forIn_cons]
    unfold acquireBatchStep
    dsimp only [pure, Bind.bind]
    have hpres := lock_acquire_preserves_existing tb k1 x tx1 tx h
    cases (tb.acquire x tx).status <;> exact ih (tb.acquire x tx).table _ hpres

private theorem acquireBatchStep_locks_all (tx : ByteArray)
    (ls : List ObjectLockKey) (cur : ObjectLockTable) (ao : Bool)
    (hsafe : ∀ k ∈ ls, ∀ ex, cur.lookup k = some ex → ex = tx) :
    ∀ k ∈ ls, (forIn (m := Id) ls (cur, ao) (acquireBatchStep tx)).1.lookup k = some tx := by
  induction ls generalizing cur ao with
  | nil => intro _ hk; cases hk
  | cons k0 rest ih =>
    intro k hk
    rw [List.forIn_cons]
    have hk0_ok : (cur.acquire k0 tx).status.isConflict = false := by
      unfold ObjectLockTable.acquire
      cases hl : cur.lookup k0 with
      | none => rfl
      | some ex =>
        have heq := hsafe k0 (List.mem_cons_self ..) ex hl
        simp [heq, LockAcquireStatus.isConflict]
    have hk0_locked : (cur.acquire k0 tx).table.lookup k0 = some tx :=
      lock_acquire_succeeds_locks_key cur k0 tx hk0_ok
    have hsafe_rest : ∀ k' ∈ rest, ∀ ex, (cur.acquire k0 tx).table.lookup k' = some ex → ex = tx := by
      intro k' hk' ex hl'
      unfold ObjectLockTable.acquire at hl'
      cases h0 : cur.lookup k0 with
      | none =>
        rw [h0] at hl'; dsimp only at hl'
        rw [lookup_eq_lookupEntriesList] at hl'
        simp only [Array.toList_push] at hl'
        cases hcur' : cur.lookup k' with
        | some ex' =>
          have hpres := lock_lookup_push_preserves cur ⟨k0, tx⟩ k' ex' hcur'
          rw [lookup_eq_lookupEntriesList] at hpres
          simp only [Array.toList_push] at hpres
          rw [hpres] at hl'; injection hl' with hEq; subst hEq
          exact hsafe k' (List.mem_cons_of_mem k0 hk') ex' hcur'
        | none =>
          rw [lookup_eq_lookupEntriesList] at hcur'
          rw [lookupEntriesList_append_none _ _ k' hcur'] at hl'
          simp only [lookupEntriesList] at hl'
          split at hl'
          · injection hl' with hEq; exact hEq.symm
          · cases hl'
      | some ex0 =>
        rw [h0] at hl'
        by_cases he : ex0 = tx
        · simp [he] at hl'; exact hsafe k' (List.mem_cons_of_mem k0 hk') ex hl'
        · simp [he] at hl'; exact hsafe k' (List.mem_cons_of_mem k0 hk') ex hl'
    unfold acquireBatchStep
    dsimp only [pure, Bind.bind]
    rcases List.mem_cons.mp hk with hkEq | hmem
    · subst hkEq
      cases (cur.acquire k tx).status <;>
        exact acquireBatchStep_preserves tx rest (cur.acquire k tx).table _ k tx hk0_locked
    · cases (cur.acquire k0 tx).status <;>
        exact ih (cur.acquire k0 tx).table _ hsafe_rest k hmem

/-- When `findConflict = none`, `acquireBatch` succeeds and locks EVERY key in `keys` for `tx`. -/
theorem lock_acquireBatch_locks_all (t : ObjectLockTable)
    (keys : Array ObjectLockKey) (tx : ByteArray)
    (hnone : t.findConflict keys tx = none) :
    (t.acquireBatch keys tx).status.isConflict = false ∧
    ∀ k ∈ keys.toList, (t.acquireBatch keys tx).table.lookup k = some tx := by
  have hno := findConflictList_none_implies_no_conflict t keys.toList tx (by rw [← findConflict_eq_list]; exact hnone)
  have hbody : t.acquireBatch keys tx =
      let res := forIn (m := Id) keys.toList (t, keys.size != 0) (acquireBatchStep tx)
      ⟨if res.2 then .alreadyOurs else .acquired, res.1⟩ := by
    unfold ObjectLockTable.acquireBatch
    simp only [Id.run, pure, Bind.bind, hnone, Array.forIn_toList]
    rfl
  rw [hbody]
  dsimp only
  constructor
  · cases (forIn (m := Id) keys.toList (t, keys.size != 0) (acquireBatchStep tx)).2 <;> rfl
  · exact acquireBatchStep_locks_all tx keys.toList t (keys.size != 0) hno

/-- **Batch Object-Lock Equivocation Impossibility**: if transaction `tx1` acquires batch `keys1`
containing `k`, then NO distinct transaction `tx2 ≠ tx1` whose inputs also include `k` can
acquire `keys2` — `acquireBatch` strictly returns `.lockConflict` and leaves the table unchanged! -/
theorem lock_acquireBatch_equivocation_impossible (t : ObjectLockTable)
    (keys1 keys2 : Array ObjectLockKey) (tx1 tx2 : ByteArray) (k : ObjectLockKey)
    (hk1 : k ∈ keys1.toList) (hk2 : k ∈ keys2.toList) (hne : tx1 ≠ tx2)
    (h1 : (t.acquireBatch keys1 tx1).status.isConflict = false) :
    ∃ ex, (t.acquireBatch keys1 tx1).table.acquireBatch keys2 tx2 =
          ⟨.lockConflict ex, (t.acquireBatch keys1 tx1).table⟩ := by
  have hnone1 : t.findConflict keys1 tx1 = none := by
    cases hf : t.findConflict keys1 tx1 with
    | none => rfl
    | some p =>
      have hc := lock_acquireBatch_atomic_on_conflict t keys1 tx1 p.1 p.2 hf
      rw [hc] at h1; simp [LockAcquireStatus.isConflict] at h1
  have hlocked := (lock_acquireBatch_locks_all t keys1 tx1 hnone1).2 k hk1
  exact lock_acquireBatch_rejects_any_conflicting_key (t.acquireBatch keys1 tx1).table
    keys2 tx2 k hk2 tx1 hlocked hne

/-- `AuthorityGate.submitTx` strictly rejects submissions from a wrong epoch without mutating state. -/
theorem authorityGate_rejects_wrong_epoch (g : AuthorityGate) (sub : TxSubmission)
    (h : sub.epoch ≠ g.epoch) :
    g.submitTx sub = .rejected (.epochMismatch g.epoch sub.epoch) g := by
  unfold AuthorityGate.submitTx
  simp [h]

/-- `AuthorityGate.submitTx` strictly rejects submissions below the reference gas price. -/
theorem authorityGate_rejects_low_gas_price (g : AuthorityGate) (sub : TxSubmission)
    (he : sub.epoch = g.epoch) (hg : sub.gasPrice < g.referenceGasPrice) :
    g.submitTx sub = .rejected (.gasPriceTooLow g.referenceGasPrice sub.gasPrice) g := by
  unfold AuthorityGate.submitTx
  simp [he, hg]

/-- `txDataDigest` always returns a 32-byte digest. -/
theorem txDataDigest_size (txDataBcs : ByteArray) : (txDataDigest txDataBcs).size = 32 := by
  unfold txDataDigest
  exact blake2b_hash256_size _

-- ------------------------------------------------------------------ Saturating UInt64 & TxCertAggregator Invariant

private theorem nat_add_le_of_not_gt_sub {x y m : Nat} (hy : y ≤ m) (h : ¬ (x > m - y)) :
    x + y ≤ m := by omega

private theorem uint64_toNat_le_max (x : UInt64) :
    x.toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat := by
  have hlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  rw [hmax]
  exact Nat.le_sub_one_of_lt hlt

private theorem uint64_sub_from_max_toNat (b : UInt64) :
    (0xFFFFFFFFFFFFFFFF - b).toNat = (0xFFFFFFFFFFFFFFFF : UInt64).toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (uint64_toNat_le_max b))

/-- `satAdd64` is unconditionally non-decreasing in its left argument. -/
theorem satAdd64_ge_left (a b : UInt64) : a ≤ satAdd64 a b := by
  unfold satAdd64
  by_cases h : a > 0xFFFFFFFFFFFFFFFF - b
  · simp only [h, ↓reduceIte]
    exact UInt64.le_iff_toNat_le.mpr (uint64_toNat_le_max a)
  · simp only [h, ↓reduceIte]
    rw [UInt64.le_iff_toNat_le]
    have hnotgt : ¬ (a.toNat > (0xFFFFFFFFFFFFFFFF - b).toNat) :=
      fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)
    rw [uint64_sub_from_max_toNat] at hnotgt
    have hleM : a.toNat + b.toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat :=
      nat_add_le_of_not_gt_sub (uint64_toNat_le_max b) hnotgt
    have hsum : a.toNat + b.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hleM (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.isLt
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum]
    exact Nat.le_add_right a.toNat b.toNat

/-- `satAdd64` is unconditionally non-decreasing in its right argument. -/
theorem satAdd64_ge_right (a b : UInt64) : b ≤ satAdd64 a b := by
  unfold satAdd64
  by_cases h : a > 0xFFFFFFFFFFFFFFFF - b
  · simp only [h, ↓reduceIte]
    exact UInt64.le_iff_toNat_le.mpr (uint64_toNat_le_max b)
  · simp only [h, ↓reduceIte]
    rw [UInt64.le_iff_toNat_le]
    have hnotgt : ¬ (a.toNat > (0xFFFFFFFFFFFFFFFF - b).toNat) :=
      fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)
    rw [uint64_sub_from_max_toNat] at hnotgt
    have hleM : a.toNat + b.toNat ≤ (0xFFFFFFFFFFFFFFFF : UInt64).toNat :=
      nat_add_le_of_not_gt_sub (uint64_toNat_le_max b) hnotgt
    have hsum : a.toNat + b.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hleM (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.isLt
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum]
    exact Nat.le_add_left b.toNat a.toNat

/-- Exact non-double-counted stake sum over a list of signer indices. -/
def sumStakeSat (stakes : Array UInt64) (signers : List Nat) : UInt64 :=
  signers.foldl (fun acc i => satAdd64 acc stakes[i]!) 0

/-- Inductive invariant for `TxCertAggregator`:
1. `seen.size = committee.stakes.size`;
2. every recorded signer index is strictly in bounds (`< committee.stakes.size`);
3. `signers` is strictly duplicate-free (`Nodup`);
4. `seen[i] = true ↔ i ∈ signers`;
5. `stake` equals the exact sum of distinct signers' stakes (no double-counting);
6. `certified = true ↔ stake ≥ quorumThreshold` (`6667`). -/
structure TxCertAggInv (agg : TxCertAggregator) : Prop where
  seenSize : agg.seen.size = agg.committee.stakes.size
  signersInBounds : ∀ i ∈ agg.signers.toList, i < agg.committee.stakes.size
  signersNodup : agg.signers.toList.Nodup
  seenIffMem : ∀ i (hi : i < agg.seen.size), agg.seen[i] = true ↔ i ∈ agg.signers.toList
  stakeExact : agg.stake = sumStakeSat agg.committee.stakes agg.signers.toList
  certifiedIff : agg.certified = decide (agg.stake ≥ quorumThreshold)

/-- `TxCertAggregator.init` satisfies the full certificate aggregator invariant. -/
theorem txCertAggregator_init_inv (c : Committee) (d : ByteArray) :
    TxCertAggInv (TxCertAggregator.init c d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [TxCertAggregator.init]
  · intro i hi; simp [TxCertAggregator.init] at hi
  · simp [TxCertAggregator.init]
  · intro i hi
    simp only [TxCertAggregator.init, Array.getElem_replicate, Bool.false_eq_true,
      Array.toList_empty, List.not_mem_nil]
  · simp [TxCertAggregator.init, sumStakeSat]
  · rfl

/-- **Certificate Quorum & Duplicate-Freedom Inductive Theorem**:
EVERY call to `TxCertAggregator.addVote` preserves `TxCertAggInv` (distinct in-bounds signers,
exact non-double-counted stake sum, and `certified ↔ stake ≥ 6667`). -/
theorem txCertAggregator_addVote_preserves_inv (agg : TxCertAggregator)
    (v : TxVote) (verifySig : Bool) (txBcs : ByteArray)
    (hinv : TxCertAggInv agg) :
    TxCertAggInv (agg.addVote v verifySig txBcs).2 := by
  unfold TxCertAggregator.addVote
  split
  · exact hinv
  · split
    · exact hinv
    · split
      · exact hinv
      · rename_i _ _ hnotOob
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hnotOob
        have hltSt : v.validatorIndex < agg.committee.stakes.size := hnotOob.1
        have hltSeen : v.validatorIndex < agg.seen.size := hnotOob.2
        split
        · exact hinv
        · rename_i hnotSeen
          have hseenFalse : agg.seen[v.validatorIndex]'hltSeen = false := by
            have h1 : agg.seen[v.validatorIndex]! = agg.seen[v.validatorIndex]'hltSeen := by
              simp [getElem!_pos, hltSeen]
            rw [h1] at hnotSeen
            exact Bool.eq_false_iff.mpr hnotSeen
          have hnotMem : v.validatorIndex ∉ agg.signers.toList := by
            intro hmem
            have ht := (hinv.seenIffMem v.validatorIndex hltSeen).mpr hmem
            rw [hseenFalse] at ht; cases ht
          by_cases hst0 : (agg.committee.stakes[v.validatorIndex]! == 0) = true
          · simp [hst0]; exact hinv
          · have hfst0 : (agg.committee.stakes[v.validatorIndex]! == 0) = false := Bool.eq_false_iff.mpr hst0
            simp only [hfst0, Bool.false_eq_true, ↓reduceIte]
            by_cases hsig : (verifySig && !verifyTxVote agg.committee txBcs v) = true
            · simp [hsig]; exact hinv
            · have hfsig : (verifySig && !verifyTxVote agg.committee txBcs v) = false := Bool.eq_false_iff.mpr hsig
              simp only [hfsig, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [Array.size_set!, hinv.seenSize]
              · intro i hi
                simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hi
                rcases hi with hOld | rfl
                · exact hinv.signersInBounds i hOld
                · exact hltSt
              · rw [Array.toList_push]
                exact List.nodup_append.mpr ⟨hinv.signersNodup, by simp, by
                  intro a ha b hb hab
                  simp only [List.mem_singleton] at hb
                  subst hb; subst hab
                  exact hnotMem ha⟩
              · intro i hi
                have hiOld : i < agg.seen.size := by rw [Array.size_set!] at hi; exact hi
                simp only [Array.toList_push, List.mem_append, List.mem_singleton]
                by_cases heq : i = v.validatorIndex
                · subst heq
                  have hset : (agg.seen.set! v.validatorIndex true)[v.validatorIndex]'hi = true := by
                    simp [Array.set!, Array.setIfInBounds, hltSeen]
                  rw [hset]; simp
                · have hset : (agg.seen.set! v.validatorIndex true)[i]'hi = agg.seen[i]'hiOld := by
                    simp only [Array.set!, Array.setIfInBounds, hltSeen, ↓reduceDIte]
                    exact Array.getElem_set_ne hltSeen hiOld (Ne.symm heq)
                  rw [hset]
                  constructor
                  · intro ht; exact Or.inl ((hinv.seenIffMem i hiOld).mp ht)
                  · rintro (hOld | rfl)
                    · exact (hinv.seenIffMem i hiOld).mpr hOld
                    · exact absurd rfl heq
              · dsimp only
                rw [hinv.stakeExact]
                unfold sumStakeSat
                rw [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
              · rfl

/-- **Strict Duplicate Signer Rejection**: under `TxCertAggInv`, any validator already in
`agg.signers` is strictly refused with `.duplicateSigner` and `agg` is completely unchanged. -/
theorem txCertAggregator_rejects_duplicate (agg : TxCertAggregator)
    (v : TxVote) (verifySig : Bool) (txBcs : ByteArray)
    (hinv : TxCertAggInv agg)
    (he : v.epoch = agg.epoch) (hd : v.txDigest = agg.txDigest)
    (hmem : v.validatorIndex ∈ agg.signers.toList) :
    agg.addVote v verifySig txBcs = (.duplicateSigner, agg) := by
  have hltSt : v.validatorIndex < agg.committee.stakes.size := hinv.signersInBounds v.validatorIndex hmem
  have hltSeen : v.validatorIndex < agg.seen.size := by rw [hinv.seenSize]; exact hltSt
  have hseenTrue : agg.seen[v.validatorIndex]'hltSeen = true :=
    (hinv.seenIffMem v.validatorIndex hltSeen).mpr hmem
  have hseenBang : agg.seen[v.validatorIndex]! = true := by
    rw [show agg.seen[v.validatorIndex]! = agg.seen[v.validatorIndex]'hltSeen by simp [getElem!_pos, hltSeen]]
    exact hseenTrue
  unfold TxCertAggregator.addVote
  have hnotGe1 : ¬ (v.validatorIndex ≥ agg.committee.stakes.size) := by omega
  have hnotGe2 : ¬ (v.validatorIndex ≥ agg.seen.size) := by omega
  simp [he, hd, hnotGe1, hnotGe2, hseenBang]

/-- **Certificate Quorum Characterization**: under `TxCertAggInv`, `agg.certified = true`
iff `agg.stake ≥ 6667`, with all signers in-bounds, duplicate-free, and exact stake accounting. -/
theorem txCertAggregator_certified_iff_quorum (agg : TxCertAggregator) (hinv : TxCertAggInv agg) :
    agg.certified = true ↔ agg.stake ≥ quorumThreshold := by
  rw [hinv.certifiedIff]
  simp

/-- Any finalized `TxCertificate` from `toCertificate` carries `≥ 6667` total stake. -/
theorem txCertAggregator_toCertificate_quorum (agg : TxCertAggregator) (cert : TxCertificate)
    (h : agg.toCertificate = some cert) :
    cert.totalStake ≥ quorumThreshold ∧ cert.epoch = agg.epoch ∧ cert.txDigest = agg.txDigest := by
  unfold TxCertAggregator.toCertificate at h
  split at h
  · cases h
  · rename_i hnotBad
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, not_or] at hnotBad
    cases hagg : blsAggregateSigs agg.sigs with
    | none => simp [hagg] at h
    | some sig =>
      simp only [hagg] at h
      injection h with hcert
      subst hcert
      have hge : agg.stake ≥ quorumThreshold := UInt64.not_lt.mp hnotBad.1.2
      exact ⟨hge, rfl, rfl⟩

-- ------------------------------------------------------------------ Gas & Checkpoint Builder Continuity

/-- `GasCostSummary.add` is unconditionally non-decreasing in all 4 gas components. -/
theorem gasCostSummary_add_ge_left (a b : GasCostSummary) :
    a.computationCost ≤ (a.add b).computationCost ∧
    a.storageCost ≤ (a.add b).storageCost ∧
    a.storageRebate ≤ (a.add b).storageRebate ∧
    a.nonRefundableStorageFee ≤ (a.add b).nonRefundableStorageFee :=
  ⟨satAdd64_ge_left _ _, satAdd64_ge_left _ _, satAdd64_ge_left _ _, satAdd64_ge_left _ _⟩

/-- Genesis checkpoint specification: sequence 0, no previous digest, 32-byte digests. -/
theorem checkpointBuilder_buildGenesis_spec (epoch ts : UInt64)
    (txs : Array ExecutedTxEntry) (eoe : Option EndOfEpochInfo) :
    let (cp, b') := CheckpointBuilder.buildGenesis epoch ts txs eoe
    cp.summary.epoch = epoch ∧
    cp.summary.sequenceNumber = 0 ∧
    cp.summary.previousDigest = none ∧
    cp.summaryDigest.size = 32 ∧
    cp.contentsDigest.size = 32 ∧
    b'.lastSummary = some cp.summary ∧
    b'.lastDigest = some cp.summaryDigest ∧
    b'.lastEndOfEpoch = eoe.isSome := by
  unfold CheckpointBuilder.buildGenesis
  exact ⟨rfl, rfl, rfl, blake2b_hash256_size _, blake2b_hash256_size _, rfl, rfl, rfl⟩

/-- **Checkpoint Builder Chain-Continuity Theorem**:
Every checkpoint built by `CheckpointBuilder.buildNext` from `prev` satisfies:
1. `sequenceNumber = prev.sequenceNumber + 1` (strictly chained without overflow);
2. `previousDigest = some prevDig` (cryptographic hash chain);
3. `epoch = if b.lastEndOfEpoch then prev.epoch + 1 else prev.epoch`;
4. Within an epoch (`lastEndOfEpoch = false`), all 4 `epochRollingGasCostSummary` fields are
   monotonically non-decreasing;
5. `networkTotalTransactions` is non-decreasing;
6. Both `summaryDigest` and `contentsDigest` are exactly 32 bytes;
7. The updated builder records `some cp.summary`, `some cp.summaryDigest`, and `eoe.isSome`. -/
theorem checkpointBuilder_chain_continuity (b : CheckpointBuilder)
    (prev : CheckpointSummaryModel) (prevDig : ByteArray)
    (ts : UInt64) (txs : Array ExecutedTxEntry) (eoe : Option EndOfEpochInfo)
    (cp : BuiltCheckpoint) (b' : CheckpointBuilder)
    (hprev : b.lastSummary = some prev) (hdig : b.lastDigest = some prevDig)
    (hbuild : b.buildNext ts txs eoe = some (cp, b')) :
    prev.sequenceNumber ≠ 0xFFFFFFFFFFFFFFFF ∧
    cp.summary.sequenceNumber = prev.sequenceNumber + 1 ∧
    cp.summary.previousDigest = some prevDig ∧
    cp.summary.epoch = (if b.lastEndOfEpoch then prev.epoch + 1 else prev.epoch) ∧
    (b.lastEndOfEpoch = false →
      cp.summary.epoch = prev.epoch ∧
      prev.epochRollingGasCostSummary.computationCost ≤ cp.summary.epochRollingGasCostSummary.computationCost ∧
      prev.epochRollingGasCostSummary.storageCost ≤ cp.summary.epochRollingGasCostSummary.storageCost ∧
      prev.epochRollingGasCostSummary.storageRebate ≤ cp.summary.epochRollingGasCostSummary.storageRebate ∧
      prev.epochRollingGasCostSummary.nonRefundableStorageFee ≤ cp.summary.epochRollingGasCostSummary.nonRefundableStorageFee) ∧
    prev.networkTotalTransactions ≤ cp.summary.networkTotalTransactions ∧
    cp.summaryDigest.size = 32 ∧
    cp.contentsDigest.size = 32 ∧
    b'.lastSummary = some cp.summary ∧
    b'.lastDigest = some cp.summaryDigest ∧
    b'.lastEndOfEpoch = eoe.isSome := by
  unfold CheckpointBuilder.buildNext at hbuild
  rw [hprev, hdig] at hbuild
  dsimp only at hbuild
  by_cases hmax : prev.sequenceNumber = 0xFFFFFFFFFFFFFFFF
  · simp [hmax] at hbuild
  · have hne : (prev.sequenceNumber == 0xFFFFFFFFFFFFFFFF) = false := beq_false_of_ne hmax
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbuild
    rcases hbuild with ⟨rfl, rfl⟩
    refine ⟨hmax, rfl, rfl, rfl, ?_, satAdd64_ge_left _ _, blake2b_hash256_size _,
      blake2b_hash256_size _, rfl, rfl, rfl⟩
    intro hnotEoe
    simp only [hnotEoe, Bool.false_eq_true, ↓reduceIte, true_and]
    have hgas := gasCostSummary_add_ge_left prev.epochRollingGasCostSummary (sumBatchGas (sortExecutedTxs txs))
    exact ⟨hgas.1, hgas.2.1, hgas.2.2.1, hgas.2.2.2⟩

/-- **Epoch Advancement Biconditional**: `cp.summary.epoch` advances to `prev.epoch + 1`
IFF the previous checkpoint carried `EndOfEpochData` (`b.lastEndOfEpoch = true`). -/
theorem checkpointBuilder_epoch_advances_iff (b : CheckpointBuilder)
    (prev : CheckpointSummaryModel) (prevDig : ByteArray)
    (ts : UInt64) (txs : Array ExecutedTxEntry) (eoe : Option EndOfEpochInfo)
    (cp : BuiltCheckpoint) (b' : CheckpointBuilder)
    (hprev : b.lastSummary = some prev) (hdig : b.lastDigest = some prevDig)
    (hbuild : b.buildNext ts txs eoe = some (cp, b')) :
    cp.summary.epoch = prev.epoch + 1 ↔ b.lastEndOfEpoch = true := by
  have hc := checkpointBuilder_chain_continuity b prev prevDig ts txs eoe cp b' hprev hdig hbuild
  have he := hc.2.2.2.1
  rw [he]
  cases hflag : b.lastEndOfEpoch
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
    intro heq
    have h1 := congrArg UInt64.toNat heq
    rw [UInt64.toNat_add] at h1
    have h1n : (1 : UInt64).toNat = 1 := rfl
    rw [h1n] at h1
    let N := 2 ^ 64
    have hp : prev.epoch.toNat < N := prev.epoch.toBitVec.isLt
    have hN : N > 1 := by
      change 2 ^ 64 > 1
      exact Nat.one_lt_two_pow (by decide)
    by_cases htop : prev.epoch.toNat + 1 < N
    · have hmod := Nat.mod_eq_of_lt htop
      rw [hmod] at h1; omega
    · have hwrap : prev.epoch.toNat + 1 = N := by omega
      rw [hwrap, Nat.mod_self] at h1; omega
  · simp

-- ------------------------------------------------------------------ JWK Observation Aggregator

/-- Oversize JWKs (`> 4096` bytes) are strictly rejected without mutating aggregator state. -/
theorem jwkAggregator_rejects_oversize (agg : JwkObservationAggregator)
    (v : Nat) (id : JwkId) (jwk : JwkRecord) (round : UInt64)
    (hv1 : v < agg.committee.stakes.size) (hv2 : v < agg.votesPerValidator.size)
    (hbig : checkTotalJwkSize id jwk = false) :
    agg.recordVote v id jwk round = (.ignoredTooLarge, none, agg) := by
  unfold JwkObservationAggregator.recordVote
  have h1 : ¬ (v ≥ agg.committee.stakes.size) := by omega
  have h2 : ¬ (v ≥ agg.votesPerValidator.size) := by omega
  simp [h1, h2, hbig]

/-- Validators at or above their epoch JWK vote budget are strictly refused. -/
theorem jwkAggregator_rejects_vote_limit (agg : JwkObservationAggregator)
    (v : Nat) (id : JwkId) (jwk : JwkRecord) (round : UInt64)
    (hv1 : v < agg.committee.stakes.size) (hv2 : v < agg.votesPerValidator.size)
    (hsize : checkTotalJwkSize id jwk = true)
    (hlim : agg.votesPerValidator[v]! ≥ agg.maxVotesPerValidator) :
    agg.recordVote v id jwk round = (.ignoredVoteLimit, none, agg) := by
  unfold JwkObservationAggregator.recordVote
  have h1 : ¬ (v ≥ agg.committee.stakes.size) := by omega
  have h2 : ¬ (v ≥ agg.votesPerValidator.size) := by omega
  simp [h1, h2, hsize, hlim]

/-- **JWK Quorum Emission Soundness**: `JwkObservationAggregator.recordVote` emits an
`AuthenticatorStateUpdate` ONLY when the vote outcome is `.becameActive`, producing a
single active JWK for `agg.epoch` at `round` whose tally reached `≥ quorumThreshold` (`6667`). -/
theorem jwkAggregator_update_implies_quorum (agg : JwkObservationAggregator)
    (v : Nat) (id : JwkId) (jwk : JwkRecord) (round : UInt64)
    (outcome : JwkVoteOutcome) (upd : AuthenticatorStateUpdate) (agg' : JwkObservationAggregator)
    (h : agg.recordVote v id jwk round = (outcome, some upd, agg')) :
    outcome = .becameActive ∧ upd.epoch = agg.epoch ∧ upd.round = round ∧
    upd.newActiveJwks.size = 1 ∧
    ∃ t ∈ agg'.tallies.toList, t.totalStake ≥ quorumThreshold ∧ t.active = true := by
  unfold JwkObservationAggregator.recordVote at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · by_cases hst0 : (agg.committee.stakes[v]! == 0) = true
        · simp [hst0] at h
        · have hfst0 : (agg.committee.stakes[v]! == 0) = false := Bool.eq_false_iff.mpr hst0
          simp only [hfst0, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · -- existing tally
            rename_i _ _ _ idx hfind
            by_cases hdup : (decide (v ≥ agg.tallies[idx]!.voters.size) || agg.tallies[idx]!.voters[v]!) = true
            · simp [hdup] at h
            · have hfdup : (decide (v ≥ agg.tallies[idx]!.voters.size) || agg.tallies[idx]!.voters[v]!) = false :=
                Bool.eq_false_iff.mpr hdup
              simp only [hfdup, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hnew : (!agg.tallies[idx]!.active &&
                  decide (satAdd64 agg.tallies[idx]!.totalStake agg.committee.stakes[v]! ≥ quorumThreshold)) = true
              · simp only [hnew, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hnew
                refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                have hidx_lt : idx < agg.tallies.size := by
                  unfold findJwkTally at hfind
                  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
                    range_zero_size] at hfind
                  have hgen : ∀ (a n : Nat),
                      (forIn (m := Id) (List.range' a n) (none, ())
                        (fun i (_ : Option (Option Nat) × Unit) =>
                          if (agg.tallies[i]!.jwkId.eq id && agg.tallies[i]!.jwk.eq jwk) = true then
                            ForInStep.done (some (some i), ())
                          else ForInStep.yield (none, ()))).1 = some (some idx) →
                      a ≤ idx ∧ idx < a + n := by
                    intro a n
                    induction n generalizing a with
                    | zero => simp [List.range']
                    | succ m ih =>
                      rw [List.range'_succ, List.forIn_cons]
                      simp only [pure, Bind.bind]
                      by_cases hm : (agg.tallies[a]!.jwkId.eq id && agg.tallies[a]!.jwk.eq jwk) = true
                      · simp [hm]; intro heq; omega
                      · have hf : (agg.tallies[a]!.jwkId.eq id && agg.tallies[a]!.jwk.eq jwk) = false :=
                          Bool.eq_false_iff.mpr hm
                        simp only [hf, Bool.false_eq_true, ↓reduceIte]
                        intro heq
                        have hr := ih (a + 1) heq
                        omega
                  cases hres : (forIn (m := Id) (List.range' 0 agg.tallies.size) (none, ())
                      (fun i (_ : Option (Option Nat) × Unit) =>
                        if (agg.tallies[i]!.jwkId.eq id && agg.tallies[i]!.jwk.eq jwk) = true then
                          ForInStep.done (some (some i), ())
                        else ForInStep.yield (none, ()))).1 with
                  | none => rw [hres] at hfind; cases hfind
                  | some r =>
                    rw [hres] at hfind
                    change r = some idx at hfind
                    subst hfind
                    have hlt0 := (hgen 0 agg.tallies.size hres).2
                    omega
                let t' : JwkTally :=
                  { jwkId := agg.tallies[idx]!.jwkId,
                    jwk := agg.tallies[idx]!.jwk,
                    voters := agg.tallies[idx]!.voters.set! v true,
                    totalStake := satAdd64 agg.tallies[idx]!.totalStake agg.committee.stakes[v]!,
                    active := agg.tallies[idx]!.active || true }
                have hlt' : idx < (agg.tallies.set! idx t').size := by
                  rw [Array.size_set!]; exact hidx_lt
                have hmem : t' ∈ (agg.tallies.set! idx t').toList := by
                  have hm := Array.getElem_mem_toList hlt'
                  have hg : (agg.tallies.set! idx t')[idx]'hlt' = t' := by
                    simp [Array.set!, Array.setIfInBounds, hidx_lt]
                  rw [hg] at hm
                  exact hm
                refine ⟨t', hmem, hnew.2, Bool.or_true _⟩
              · have hfnew : (!agg.tallies[idx]!.active &&
                    decide (satAdd64 agg.tallies[idx]!.totalStake agg.committee.stakes[v]! ≥ quorumThreshold)) = false :=
                  Bool.eq_false_iff.mpr hnew
                simp [hfnew] at h
          · -- newly created tally
            by_cases hge : (agg.committee.stakes[v]! ≥ quorumThreshold)
            · simp only [hge, ↓reduceIte] at h
              injection h with h1 h2
              injection h2 with h3 h4
              injection h3 with hupd
              subst h1; subst hupd; subst h4
              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
              let t0 : JwkTally :=
                ⟨id, jwk, (Array.replicate agg.committee.stakes.size false).set! v true,
                  agg.committee.stakes[v]!, true⟩
              refine ⟨t0, ?_, hge, rfl⟩
              simp [t0, Array.toList_push]
            · simp [hge] at h

-- ============================================================================
-- Section 4: ValidatorNode — Seat Activation & Atomic Epoch Reconfiguration
-- ============================================================================

/-- **Inactive Validator Voting Refusal**: a validator whose seat is not `.active`
strictly refuses to vote on any transaction submission and leaves node state untouched. -/
theorem validatorNode_inactive_refuses_tx (node : ValidatorNode) (sub : TxSubmission)
    (hinact : node.seat.isActive = false) :
    node.handleTxSubmission sub = (.rejected .inactiveValidator node.gate, node) := by
  unfold ValidatorNode.handleTxSubmission
  simp [hinact]

/-- `ValidatorNode.reconfigure` strictly rejects any committee whose epoch is not `node.epoch + 1`. -/
theorem validatorNode_reconfigure_rejects_wrong_epoch (node : ValidatorNode)
    (nextComm : Committee) (newRgp : UInt64) (hne : nextComm.epoch ≠ node.epoch + 1) :
    node.reconfigure nextComm newRgp = none := by
  unfold ValidatorNode.reconfigure
  simp [hne]

/-- `ValidatorNode.reconfigure` strictly rejects empty or misaligned committees. -/
theorem validatorNode_reconfigure_rejects_malformed_committee (node : ValidatorNode)
    (nextComm : Committee) (newRgp : UInt64)
    (hbad : nextComm.keys.size = 0 ∨ nextComm.keys.size ≠ nextComm.stakes.size) :
    node.reconfigure nextComm newRgp = none := by
  unfold ValidatorNode.reconfigure
  by_cases he : nextComm.epoch ≠ node.epoch + 1
  · simp [he]
  · have hcond : (nextComm.keys.size == 0 || nextComm.keys.size != nextComm.stakes.size) = true := by
      rcases hbad with h1 | h2
      · simp [h1]
      · simp [h2]
    simp [he, hcond]

/-- **Epoch Reconfiguration Soundness Theorem (`validatorNode_reconfigure_sound`)**:
When `ValidatorNode.reconfigure` succeeds with `some node'`:
1. `nextComm.epoch = node.epoch + 1` and `node'.epoch = node.epoch + 1`;
2. `node'.committee = nextComm` and `node'.seat = ValidatorSeat.activate nextComm node.keys.authorityName`;
3. `node'.gate.epoch = node.epoch + 1` and `node'.gate.locks.epoch = node.epoch + 1`;
4. **All stale old-epoch object locks are cleanly cleared**: `node'.gate.locks.entries = #[]`
   and `∀ k, node'.gate.locks.lookup k = none`;
5. Old-epoch issued votes, DKG state, and queued executed transactions are cleanly cleared;
6. Anti-equivocation `watermarks` and `checkpointBuilder` chain continuity are **strictly preserved**! -/
theorem validatorNode_reconfigure_sound (node : ValidatorNode)
    (nextComm : Committee) (newRgp : UInt64) (node' : ValidatorNode)
    (h : node.reconfigure nextComm newRgp = some node') :
    nextComm.epoch = node.epoch + 1 ∧
    node'.epoch = node.epoch + 1 ∧
    node'.committee = nextComm ∧
    node'.seat = ValidatorSeat.activate nextComm node.keys.authorityName ∧
    node'.gate.epoch = node.epoch + 1 ∧
    node'.gate.locks.epoch = node.epoch + 1 ∧
    node'.gate.locks.entries = #[] ∧
    (∀ k : ObjectLockKey, node'.gate.locks.lookup k = none) ∧
    node'.gate.issuedVotes = #[] ∧
    node'.dkgOutput = none ∧
    node'.executedTxs = #[] ∧
    node'.watermarks = node.watermarks ∧
    node'.checkpointBuilder = node.checkpointBuilder := by
  unfold ValidatorNode.reconfigure at h
  by_cases he : nextComm.epoch = node.epoch + 1
  · simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · injection h with hn
      subst hn
      refine ⟨he, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
      intro k
      exact lock_lookup_empty (node.epoch + 1) k
  · simp [he] at h

private theorem forIn_range_seat_active (c : Committee) (name : AuthorityName)
    (idx : Nat) (st : UInt64) (a m : Nat)
    (h : (forIn (m := Id) (List.range' a m) (none, ())
      (fun i (_ : Option ValidatorSeat × Unit) =>
        if (c.keys[i]! == name) = true then
          if (c.stakes[i]! != 0) = true then ForInStep.done (some (ValidatorSeat.active i c.stakes[i]!), ())
          else ForInStep.done (some ValidatorSeat.inactive, ())
        else ForInStep.yield (none, ())) : Option ValidatorSeat × Unit).1 = some (.active idx st)) :
    a ≤ idx ∧ idx < a + m ∧ c.keys[idx]! = name ∧ c.stakes[idx]! = st ∧ st ≠ 0 := by
  induction m generalizing a with
  | zero => simp [List.range'] at h
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons] at h
    simp only [pure, Bind.bind] at h
    by_cases hk : (c.keys[a]! == name) = true
    · simp only [hk, ↓reduceIte] at h
      by_cases hnz : (c.stakes[a]! != 0) = true
      · simp only [hnz, ↓reduceIte, Option.some.injEq, ValidatorSeat.active.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨Nat.le_refl _, by omega, beq_iff_eq.mp hk, rfl, bne_iff_ne.mp hnz⟩
      · have hf : (c.stakes[a]! != 0) = false := Bool.eq_false_iff.mpr hnz
        simp [hf] at h
    · have hf : (c.keys[a]! == name) = false := Bool.eq_false_iff.mpr hk
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      have hr := ih (a + 1) h
      exact ⟨by omega, by omega, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩

/-- `ValidatorSeat.activate` only activates keys actually present in `committee` with nonzero stake. -/
theorem validatorSeat_activate_active_implies_member (c : Committee) (name : AuthorityName)
    (idx : Nat) (st : UInt64)
    (h : ValidatorSeat.activate c name = .active idx st) :
    idx < c.keys.size ∧ idx < c.stakes.size ∧ c.keys[idx]! = name ∧ c.stakes[idx]! = st ∧ st ≠ 0 := by
  unfold ValidatorSeat.activate at h
  simp only [Id.run, pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size] at h
  cases hres0 : (forIn (m := Id) (List.range' 0 (if c.keys.size < c.stakes.size then c.keys.size else c.stakes.size))
      (none, ())
      (fun i (_ : Option ValidatorSeat × Unit) =>
        if (c.keys[i]! == name) = true then
          if (c.stakes[i]! != 0) = true then ForInStep.done (some (ValidatorSeat.active i c.stakes[i]!), ())
          else ForInStep.done (some ValidatorSeat.inactive, ())
        else ForInStep.yield (none, ())) : Option ValidatorSeat × Unit).1 with
  | none => rw [hres0] at h; cases h
  | some r =>
    rw [hres0] at h
    change r = ValidatorSeat.active idx st at h
    subst h
    have hres := forIn_range_seat_active c name idx st 0
      (if c.keys.size < c.stakes.size then c.keys.size else c.stakes.size) hres0
    have hn1 : (if c.keys.size < c.stakes.size then c.keys.size else c.stakes.size) ≤ c.keys.size := by
      split <;> omega
    have hn2 : (if c.keys.size < c.stakes.size then c.keys.size else c.stakes.size) ≤ c.stakes.size := by
      split <;> omega
    exact ⟨by omega, by omega, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

end Proofs.Zui.Validator
