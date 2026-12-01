import Proofs.Prelude
import Fast
import Crypto.Keccak
import Crypto.Mont
import Crypto.Ecdsa
import Crypto.Ed25519
import Crypto.Ecmh
import Crypto.Bls12381
import Move.NativeCrypto

/-!
# Formal Verification of `Move.NativeCrypto`

Kernel-checked Lean 4.36.0 proofs over the real cryptographic native primitives in
`Move.NativeCrypto`:
1. **HMAC-SHA3-256 (`hmacSha3_256`)**: exact 32-byte digest length invariant for all inputs.
2. **ECDSA secp256k1 & secp256r1 (`k1DecompressPubkey`, `k1Recover`, `r1Recover`)**:
   input length & recovery-ID bounds (`sig.size ≠ 65`, `rid > 3`, zero/out-of-range `r`/`s`)
   rejected before elliptic-curve scalar multiplication; uncompressed pubkey output invariant
   (`65` bytes starting with `0x04`).
3. **BLS12-381 Scalar Field & Encodings (`blsFr*`, `blsG1Serialize`, `blsG2Compress`,
   `blsFp12FromBytes`, `blsGtPow`)**: strict/reduced scalar length guards (`≠ 32B`), modulus
   rejection, zero-inverse iff `Mont.isZero`, exact serialized byte lengths (`32B`, `96B`,
   infinity flags `0x40`/`0xC0`), `Fp12` length guard (`≠ 576B`), and `blsGtPow x 0 = 1`.
4. **BLS12-381 `group_ops` (`blsGroupValidate/Add/Sub/Mul/Div/HashTo/Msm/Pairing/Convert/Sum`)**:
   group-ID domain bounds, byte-length guards (`32/48/96/576B`), empty-message & zero-divisor
   rejection, MSM alignment/count checks, uncompressed G1 flag & group checks.
5. **Groth16 over BLS12-381 (`groth16BlsPrepare`, `groth16BlsVerify`)**: VK prefix/alignment
   guards, `> 8` public-input limit (`abort 2` / `false`), proof length (`≠ 192B`) rejection.
6. **Ristretto255 `group_ops` & ECVRF (`edScalar*`, `ristrettoValidate`, `ristrettoOp`,
   `ecvrfVerifyNative`)**: group-ID bounds, 32-byte scalar/point guards, zero-divisor rejection,
   and exact ECVRF error codes (`2` bad hash len, `3` bad pubkey len).
-/

open _root_.Move.NativeCrypto

namespace Proofs.Move.NativeCrypto

-- ============================================================================
-- Section 1: Output-Length Helpers & `hmacSha3_256`
-- ============================================================================

private theorem ite_true' {c : Prop} [Decidable c] {α : Type _} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_false' {c : Prop} [Decidable c] {α : Type _} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

private theorem byteArray_size_set! (a : ByteArray) (i : Nat) (v : UInt8) :
    (a.set! i v).size = a.size := by
  cases a with | mk d =>
  simp [ByteArray.set!, ByteArray.size]

private theorem byteArray_get0_set! (a : ByteArray) (v : UInt8) (h : 0 < a.size) :
    (a.set! 0 v)[0]! = v := by
  cases a with | mk d =>
  have hd : 0 < d.size := h
  unfold ByteArray.set!
  have hlt : 0 < ({ data := d.setIfInBounds 0 v } : ByteArray).size := by
    simp [ByteArray.size, hd]
  rw [getElem!_pos _ 0 hlt]
  show (d.setIfInBounds 0 v)[0]'(by simpa using hd) = v
  simp [Array.setIfInBounds, hd]

private theorem byteArray_emptyWithCapacity_size (c : Nat) :
    (ByteArray.emptyWithCapacity c).size = 0 := rfl

private theorem forIn_id_push_size {α : Type} (xs : List α) (init : ByteArray) (g : α → UInt8) :
    (forIn (m := Id) xs init (fun x acc => ForInStep.yield (acc.push (g x)))).size =
      init.size + xs.length := by
  induction xs generalizing init with
  | nil => simp [List.forIn_nil, pure, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind, List.length_cons]
    rw [ih (init.push (g x)), ByteArray.size_push]
    omega

private theorem forIn_id_push8_size {α : Type} (xs : List α) (init : ByteArray) (g : α → Nat → UInt8) :
    (forIn (m := Id) xs init (fun x acc =>
      ForInStep.yield (forIn (m := Id) (List.range' 0 8) acc (fun j b => ForInStep.yield (b.push (g x j)))))).size =
      init.size + 8 * xs.length := by
  induction xs generalizing init with
  | nil => simp [List.forIn_nil, pure, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind, List.length_cons]
    rw [ih, forIn_id_push_size, List.length_range']
    omega

private theorem fast_zeroed_size (n cap : Nat) : (Fast.zeroed n cap).size = n := by
  unfold Fast.zeroed Fast.pushZeros
  dsimp only [Id.run, Bind.bind, pure, Pure.pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hst : ([0:n] : Std.Legacy.Range).start = 0 := rfl
  have hsz : ([0:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  have hstep : ([0:n] : Std.Legacy.Range).step = 1 := rfl
  rw [hst, hsz, hstep, forIn_id_push_size, List.length_range', byteArray_emptyWithCapacity_size]
  omega

private theorem keccak_squeeze_size (st : Array UInt64) :
    (Id.run do
      let mut out := ByteArray.emptyWithCapacity 32
      for i in [0:4] do
        for j in [0:8] do
          out := out.push (st[i]! >>> (8 * j).toUInt64).toUInt8
      return out).size = 32 := by
  dsimp only [Id.run, Bind.bind, pure, Pure.pure]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hr4 : List.range' 0 ((4 - 0 + 1 - 1) / 1) = List.range' 0 4 := rfl
  have hr8 : List.range' 0 ((8 - 0 + 1 - 1) / 1) = List.range' 0 8 := rfl
  rw [hr4, hr8, forIn_id_push8_size, List.length_range', byteArray_emptyWithCapacity_size]

private theorem keccak_hashWith_size (data : ByteArray) (padByte : UInt8) :
    (Keccak.hashWith data padByte).size = 32 := by
  unfold Keccak.hashWith
  exact keccak_squeeze_size _

private theorem mont_toBytes_size (x : Mont.Num) (be : Bool) :
    (Mont.toBytes x be).size = 32 := by
  unfold Mont.toBytes
  dsimp only [Id.run, Bind.bind, pure, Pure.pure]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hr32 : List.range' 0 ((32 - 0 + 1 - 1) / 1) = List.range' 0 32 := rfl
  rw [hr32, forIn_id_push_size, List.length_range', byteArray_emptyWithCapacity_size]

private theorem bls_fp_toBytes_size (a : Bls.Fp) :
    (Bls.Fp.toBytes a).size = 48 := by
  unfold Bls.Fp.toBytes
  dsimp only [Id.run, Bind.bind, pure, Pure.pure]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hr6 : List.range' 0 ((6 - 0 + 1 - 1) / 1) = List.range' 0 6 := rfl
  have hr8 : List.range' 0 ((8 - 0 + 1 - 1) / 1) = List.range' 0 8 := rfl
  rw [hr6, hr8, forIn_id_push8_size, List.length_range', byteArray_emptyWithCapacity_size]

/-- `hmacSha3_256` always returns a 32-byte digest for every `(key, msg)`. -/
theorem hmacSha3_256_size (key msg : ByteArray) :
    (hmacSha3_256 key msg).size = 32 := by
  unfold hmacSha3_256 Keccak.sha3_256
  dsimp only [Id.run, Bind.bind, pure, Pure.pure]
  exact keccak_hashWith_size _ 0x06

-- ============================================================================
-- Section 2: ECDSA secp256k1 & secp256r1 Preconditions & Output Invariants
-- ============================================================================

theorem k1DecompressPubkey_bad_len (pk : ByteArray) (h33 : pk.size ≠ 33) (h65 : pk.size ≠ 65) :
    k1DecompressPubkey pk = none := by
  unfold k1DecompressPubkey Ecdsa.K1.parse
  rw [ite_false' (by simp [h33]), ite_false' (by simp [h65])]

private theorem byteArray_get0_append_singleton (b0 : UInt8) (rest : ByteArray) :
    (((ByteArray.emptyWithCapacity 65).push b0) ++ rest)[0]! = b0 := by
  have h1 : (ByteArray.emptyWithCapacity 65).push b0 = ByteArray.mk #[b0] := rfl
  rw [h1]
  have hlt : 0 < (ByteArray.mk #[b0] ++ rest).size := by
    rw [ByteArray.size_append]; show 0 < 1 + rest.size; omega
  rw [getElem!_pos (ByteArray.mk #[b0] ++ rest) 0 hlt]
  rw [ByteArray.getElem_append_left (by show 0 < 1; omega)]
  rfl

theorem k1DecompressPubkey_output_format (pk out : ByteArray)
    (h : k1DecompressPubkey pk = some out) :
    out.size = 65 ∧ out[0]! = 0x04 := by
  unfold k1DecompressPubkey at h
  cases hp : Ecdsa.K1.parse pk with
  | none => rw [hp] at h; cases h
  | some pt =>
    rw [hp] at h
    injection h with hout
    subst hout
    constructor
    · rw [ByteArray.size_append, ByteArray.size_append, mont_toBytes_size, mont_toBytes_size,
          ByteArray.size_push, byteArray_emptyWithCapacity_size]
    · rw [ByteArray.append_assoc]
      exact byteArray_get0_append_singleton 0x04 _

theorem k1Recover_bad_sig_len (sig msg : ByteArray) (keccak : Bool) (h : sig.size ≠ 65) :
    k1Recover sig msg keccak = (1, ByteArray.empty) := by
  have hr : Ecdsa.K1.recover msg sig keccak = (Ecdsa.sigInputLengthWrong, ByteArray.empty) := by
    unfold Ecdsa.K1.recover
    have hc : (sig.size != 65) = true := by simp [h]
    simp only [Id.run, hc, ↓reduceIte, pure, Pure.pure]
  unfold k1Recover
  rw [hr]
  decide

theorem k1Recover_bad_rid (sig msg : ByteArray) (keccak : Bool)
    (hsz : sig.size = 65) (hrid : sig[64]!.toNat > 3) :
    k1Recover sig msg keccak = (1, ByteArray.empty) := by
  have hr : Ecdsa.K1.recover msg sig keccak = (Ecdsa.sigInvalidInput, ByteArray.empty) := by
    unfold Ecdsa.K1.recover
    have hc1 : (sig.size != 65) = false := by simp [hsz]
    simp only [Id.run, hc1, Bool.false_eq_true, ↓reduceIte, hrid, pure, Pure.pure]
  unfold k1Recover
  rw [hr]
  decide

theorem r1Recover_bad_sig_len (sig msg : ByteArray) (keccak strict : Bool) (h : sig.size ≠ 65) :
    r1Recover sig msg keccak strict = (1, ByteArray.empty) := by
  unfold r1Recover
  have hc : (sig.size != 65) = true := by simp [h]
  simp only [Id.run, hc, ↓reduceIte, pure, Pure.pure]

theorem r1Recover_bad_rid (sig msg : ByteArray) (keccak strict : Bool)
    (hsz : sig.size = 65) (hrid : sig[64]!.toNat > 3) :
    r1Recover sig msg keccak strict = (1, ByteArray.empty) := by
  unfold r1Recover
  have hc1 : (sig.size != 65) = false := by simp [hsz]
  simp only [Id.run, hc1, Bool.false_eq_true, ↓reduceIte, hrid, pure, Pure.pure]

theorem r1Recover_zero_r (sig msg : ByteArray) (keccak strict : Bool)
    (hsz : sig.size = 65) (hrid : sig[64]!.toNat ≤ 3)
    (hz : Mont.isZero (Ecdsa.be sig 0) = true) :
    r1Recover sig msg keccak strict = (1, ByteArray.empty) := by
  unfold r1Recover
  have hc1 : (sig.size != 65) = false := by simp [hsz]
  have hc2 : ¬(sig[64]!.toNat > 3) := by omega
  have hc3 : (Mont.isZero (Ecdsa.be sig 0) || Mont.isZero (Ecdsa.be sig 32) ||
      Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.R1.n) = true := by
    simp [hz]
  simp only [Id.run, hc1, Bool.false_eq_true, hc2, hc3, ↓reduceIte, pure, Pure.pure]

theorem r1Recover_zero_s (sig msg : ByteArray) (keccak strict : Bool)
    (hsz : sig.size = 65) (hrid : sig[64]!.toNat ≤ 3)
    (hz : Mont.isZero (Ecdsa.be sig 32) = true) :
    r1Recover sig msg keccak strict = (1, ByteArray.empty) := by
  unfold r1Recover
  have hc1 : (sig.size != 65) = false := by simp [hsz]
  have hc2 : ¬(sig[64]!.toNat > 3) := by omega
  have hc3 : (Mont.isZero (Ecdsa.be sig 0) || Mont.isZero (Ecdsa.be sig 32) ||
      Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.R1.n) = true := by
    simp [hz]
  simp only [Id.run, hc1, Bool.false_eq_true, hc2, hc3, ↓reduceIte, pure, Pure.pure]

theorem r1Recover_r_ge_n (sig msg : ByteArray) (keccak strict : Bool)
    (hsz : sig.size = 65) (hrid : sig[64]!.toNat ≤ 3)
    (hge : Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n = true) :
    r1Recover sig msg keccak strict = (1, ByteArray.empty) := by
  unfold r1Recover
  have hc1 : (sig.size != 65) = false := by simp [hsz]
  have hc2 : ¬(sig[64]!.toNat > 3) := by omega
  have hc3 : (Mont.isZero (Ecdsa.be sig 0) || Mont.isZero (Ecdsa.be sig 32) ||
      Mont.atLeast (Ecdsa.be sig 0) Ecdsa.R1.n || Mont.atLeast (Ecdsa.be sig 32) Ecdsa.R1.n) = true := by
    simp [hge]
  simp only [Id.run, hc1, Bool.false_eq_true, hc2, hc3, ↓reduceIte, pure, Pure.pure]

-- ============================================================================
-- Section 3: BLS12-381 Scalar Field `Fr`, Encodings & `Fp12` Invariants
-- ============================================================================

theorem blsFrMod_size : blsFrMod.size = 8 := rfl

theorem blsFrFromBeStrict_bad_len (b : ByteArray) (h : b.size ≠ 32) :
    blsFrFromBeStrict b = none := by
  unfold blsFrFromBeStrict
  have hc : (b.size != 32) = true := by simp [h]
  simp only [hc, ↓reduceIte]

theorem blsFrFromBeStrict_ge_mod (b : ByteArray) (hsz : b.size = 32)
    (hge : Mont.atLeast (Mont.ofBytes b 0 true) blsFrMod = true) :
    blsFrFromBeStrict b = none := by
  unfold blsFrFromBeStrict
  have hc : (b.size != 32) = false := by simp [hsz]
  simp only [hc, Bool.false_eq_true, hge, ↓reduceIte]

theorem blsFrFromBeReduce_bad_len (b : ByteArray) (h : b.size ≠ 32) :
    blsFrFromBeReduce b = none := by
  unfold blsFrFromBeReduce
  have hc : (b.size != 32) = true := by simp [h]
  simp only [Id.run, hc, ↓reduceIte, pure, Pure.pure]

theorem blsFrInv_isNone_iff (a : Mont.Num) :
    (blsFrInv a).isNone = Mont.isZero a := by
  unfold blsFrInv; cases Mont.isZero a <;> rfl

theorem blsFrInv_zero : blsFrInv Mont.zero = none := by
  unfold blsFrInv
  have hz : Mont.isZero Mont.zero = true := by decide
  simp only [hz, ↓reduceIte]

theorem blsFrToBe_size (x : Mont.Num) : (blsFrToBe x).size = 32 :=
  mont_toBytes_size x true

theorem numToWords4_size (x : Mont.Num) : (numToWords4 x).size = 4 := rfl

theorem blsG1Serialize_size (a : Bls.G1A) : (blsG1Serialize a).size = 96 := by
  unfold blsG1Serialize
  split
  · rw [byteArray_size_set!, fast_zeroed_size]
  · rw [ByteArray.size_append, bls_fp_toBytes_size, bls_fp_toBytes_size]

theorem blsG1Serialize_inf_flag :
    (blsG1Serialize Bls.G1A.infinity).size = 96 ∧
    (blsG1Serialize Bls.G1A.infinity)[0]! = 0x40 := by
  refine ⟨blsG1Serialize_size _, ?_⟩
  unfold blsG1Serialize
  have hinf : Bls.G1A.isInf Bls.G1A.infinity = true := by
    unfold Bls.G1A.isInf Bls.G1A.infinity; rfl
  simp only [hinf, ↓reduceIte]
  exact byteArray_get0_set! _ 0x40 (by rw [fast_zeroed_size]; omega)

theorem blsG2Compress_size (a : Bls.G2A) : (blsG2Compress a).size = 96 := by
  unfold blsG2Compress
  split
  · rw [byteArray_size_set!, fast_zeroed_size]
  · rw [byteArray_size_set!, ByteArray.size_append, bls_fp_toBytes_size, bls_fp_toBytes_size]

theorem blsG2Compress_inf_flag :
    (blsG2Compress Bls.G2A.infinity).size = 96 ∧
    (blsG2Compress Bls.G2A.infinity)[0]! = 0xC0 := by
  refine ⟨blsG2Compress_size _, ?_⟩
  unfold blsG2Compress
  have hinf : Bls.G2A.isInf Bls.G2A.infinity = true := by
    unfold Bls.G2A.isInf Bls.G2A.infinity; rfl
  simp only [hinf, ↓reduceIte]
  exact byteArray_get0_set! _ 0xC0 (by rw [fast_zeroed_size]; omega)

theorem blsFp12FromBytes_bad_len (b : ByteArray) (h : b.size ≠ 576) :
    blsFp12FromBytes b = none := by
  unfold blsFp12FromBytes
  have hc : (b.size != 576) = true := by simp [h]
  simp only [Id.run, hc, ↓reduceIte, pure, Pure.pure]

theorem blsGtPow_zero (x : Bls.Fp12) : blsGtPow x Mont.zero = Bls.Fp12.one := by
  unfold blsGtPow
  have hz : Mont.isZero Mont.zero = true := by decide
  simp only [Id.run, hz, ↓reduceIte, pure, Pure.pure]

-- ============================================================================
-- Section 4: BLS12-381 `group_ops` Domain & Precondition Guards
-- ============================================================================

theorem blsGroupValidate_invalid_group (g : UInt8) (b : ByteArray)
    (h0 : g ≠ 0) (h1 : g ≠ 1) (h2 : g ≠ 2) :
    blsGroupValidate g b = false := by
  unfold blsGroupValidate
  rw [ite_false' (by simp [h0]), ite_false' (by simp [h1]), ite_false' (by simp [h2])]

theorem blsGroupValidate_g0_bad_len (b : ByteArray) (h : b.size ≠ 32) :
    blsGroupValidate 0 b = false := by
  unfold blsGroupValidate
  rw [ite_true' (by decide), blsFrFromBeStrict_bad_len b h]; rfl

theorem blsGroupValidate_g1_bad_len (b : ByteArray) (h : b.size ≠ 48) :
    blsGroupValidate 1 b = false := by
  unfold blsGroupValidate
  rw [ite_false' (by decide), ite_true' (by decide)]
  have hne : (b.size != 48) = true := by simp [h]
  show (match (if (b.size != 48) = true then none else match Bls.g1Uncompress b 0 with
      | some a => some (Bls.G1.ofAffine a) | none => none) with
    | some p => Bls.G1.inGroup p | none => false) = false
  simp only [hne, ↓reduceIte]

theorem blsGroupValidate_g2_bad_len (b : ByteArray) (h : b.size ≠ 96) :
    blsGroupValidate 2 b = false := by
  unfold blsGroupValidate
  rw [ite_false' (by decide), ite_false' (by decide), ite_true' (by decide)]
  have hne : (b.size != 96) = true := by simp [h]
  show (match (if (b.size != 96) = true then none else match Bls.g2Uncompress b 0 with
      | some a => some (Bls.G2.ofAffine a) | none => none) with
    | some p => Bls.G2.inGroup p | none => false) = false
  simp only [hne, ↓reduceIte]

theorem blsGroupAdd_invalid_group (g : UInt8) (a b : ByteArray)
    (h0 : g ≠ 0) (h1 : g ≠ 1) (h2 : g ≠ 2) (h3 : g ≠ 3) :
    blsGroupAdd g a b = none := by
  unfold blsGroupAdd
  rw [ite_false' (by simp [h0]), ite_false' (by simp [h1]),
      ite_false' (by simp [h2]), ite_false' (by simp [h3])]

theorem blsGroupSub_invalid_group (g : UInt8) (a b : ByteArray)
    (h0 : g ≠ 0) (h1 : g ≠ 1) (h2 : g ≠ 2) (h3 : g ≠ 3) :
    blsGroupSub g a b = none := by
  unfold blsGroupSub
  rw [ite_false' (by simp [h0]), ite_false' (by simp [h1]),
      ite_false' (by simp [h2]), ite_false' (by simp [h3])]

theorem blsGroupMul_invalid_group (g : UInt8) (a b : ByteArray)
    (h0 : g ≠ 0) (h1 : g ≠ 1) (h2 : g ≠ 2) (h3 : g ≠ 3) :
    blsGroupMul g a b = none := by
  unfold blsGroupMul
  rw [ite_false' (by simp [h0]), ite_false' (by simp [h1]),
      ite_false' (by simp [h2]), ite_false' (by simp [h3])]

theorem blsGroupDiv_invalid_group (g : UInt8) (a b : ByteArray)
    (h0 : g ≠ 0) (h1 : g ≠ 1) (h2 : g ≠ 2) (h3 : g ≠ 3) :
    blsGroupDiv g a b = none := by
  unfold blsGroupDiv
  rw [ite_false' (by simp [h0]), ite_false' (by simp [h1]),
      ite_false' (by simp [h2]), ite_false' (by simp [h3])]

theorem blsGroupAdd_g0_bad_len (a b : ByteArray) (h : a.size ≠ 32) :
    blsGroupAdd 0 a b = none := by
  unfold blsGroupAdd; rw [ite_true' (by decide), blsFrFromBeReduce_bad_len a h]

theorem blsGroupAdd_g3_bad_len (a b : ByteArray) (h : a.size ≠ 576) :
    blsGroupAdd 3 a b = none := by
  unfold blsGroupAdd
  rw [ite_false' (by decide), ite_false' (by decide), ite_false' (by decide),
      ite_true' (by decide), blsFp12FromBytes_bad_len a h]

theorem blsGroupDiv_g0_bad_len (a b : ByteArray) (h : a.size ≠ 32) :
    blsGroupDiv 0 a b = none := by
  unfold blsGroupDiv; rw [ite_true' (by decide), blsFrFromBeReduce_bad_len a h]

theorem blsGroupHashTo_empty_msg (g : UInt8) (msg : ByteArray) (h : msg.size = 0) :
    blsGroupHashTo g msg = none := by
  unfold blsGroupHashTo; rw [ite_true' (by simp [h])]

theorem blsGroupHashTo_invalid_group (g : UInt8) (msg : ByteArray) (h1 : g ≠ 1) (h2 : g ≠ 2) :
    blsGroupHashTo g msg = none := by
  unfold blsGroupHashTo
  by_cases hm : msg.size = 0
  · rw [ite_true' (by simp [hm])]
  · rw [ite_false' (by simp [hm]), ite_false' (by simp [h1]), ite_false' (by simp [h2])]

theorem blsGroupMsmDecode_invalid_group (g : UInt8) (scalars points : ByteArray)
    (h1 : g ≠ 1) (h2 : g ≠ 2) :
    blsGroupMsmDecode g scalars points = none := by
  unfold blsGroupMsmDecode
  have hg1 : (g == 1) = false := by simp [h1]
  have hg2 : (g == 2) = false := by simp [h2]
  simp only [Id.run, hg1, hg2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
             Bool.true_or, pure, Pure.pure]

theorem blsGroupMsmDecode_empty_inputs (g : UInt8) (scalars points : ByteArray)
    (h : points.size = 0 ∨ scalars.size = 0) :
    blsGroupMsmDecode g scalars points = none := by
  unfold blsGroupMsmDecode
  rcases h with hp | hs
  · have hpe : (points.size == 0) = true := by simp [hp]
    simp only [Id.run, hpe, Bool.or_true, Bool.true_or, ↓reduceIte, pure, Pure.pure]
  · have hse : (scalars.size == 0) = true := by simp [hs]
    simp only [Id.run, hse, Bool.or_true, Bool.true_or, ↓reduceIte, pure, Pure.pure]

theorem blsGroupMsmDecode_misaligned_scalars (g : UInt8) (scalars points : ByteArray)
    (h : scalars.size % 32 ≠ 0) :
    blsGroupMsmDecode g scalars points = none := by
  unfold blsGroupMsmDecode
  have hm : (scalars.size % 32 != 0) = true := by simp [h]
  simp only [Id.run, hm, Bool.or_true, Bool.true_or, ↓reduceIte, pure, Pure.pure]

theorem blsGroupMsmDecode_count_mismatch_g1 (scalars points : ByteArray)
    (h : points.size / 48 ≠ scalars.size / 32) :
    blsGroupMsmDecode 1 scalars points = none := by
  unfold blsGroupMsmDecode
  have hg1 : ((1 : UInt8) == 1) = true := by decide
  have hc : (points.size / 48 != scalars.size / 32) = true := by simp [h]
  simp only [Id.run, hg1, ↓reduceIte, hc, Bool.or_true, pure, Pure.pure]

theorem blsGroupMsm_invalid_group (g : UInt8) (scalars points : ByteArray)
    (h1 : g ≠ 1) (h2 : g ≠ 2) :
    blsGroupMsm g scalars points = none := by
  unfold blsGroupMsm; rw [blsGroupMsmDecode_invalid_group g scalars points h1 h2]

theorem blsGroupPairing_invalid_group (g : UInt8) (a b : ByteArray) (h : g ≠ 1) :
    blsGroupPairing g a b = none := by
  unfold blsGroupPairing; rw [ite_true' (by simp [h])]

theorem blsGroupConvert_invalid_pair (fromG toG : UInt8) (e : ByteArray)
    (h41 : ¬(fromG = 4 ∧ toG = 1)) (h14 : ¬(fromG = 1 ∧ toG = 4)) :
    blsGroupConvert fromG toG e = none := by
  unfold blsGroupConvert
  have c1 : ¬((fromG == 4 && toG == 1) = true) := by
    intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h41 h
  have c2 : ¬((fromG == 1 && toG == 4) = true) := by
    intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h14 h
  rw [ite_false' c1, ite_false' c2]

theorem blsGroupConvert_g4_to_g1_bad_len (e : ByteArray) (h : e.size ≠ 96) :
    blsGroupConvert 4 1 e = none := by
  unfold blsGroupConvert
  rw [ite_true' (by decide), ite_true' (by simp [h])]

theorem blsGroupConvert_g4_to_g1_bad_flags (e : ByteArray) (hsz : e.size = 96)
    (hflag : (e[0]! &&& 0x20) ≠ 0 ∨ (e[0]! &&& 0x80) ≠ 0) :
    blsGroupConvert 4 1 e = none := by
  unfold blsGroupConvert
  rw [ite_true' (by decide), ite_false' (by simp [hsz])]
  rcases hflag with hf | hf
  · rw [ite_true' (by simp [hf])]
  · rw [ite_true' (by simp [hf])]

theorem blsGroupSum_invalid_group (g : UInt8) (terms : Array ByteArray) (h : g ≠ 4) :
    blsGroupSum g terms = none := by
  unfold blsGroupSum
  have hc : (g != 4) = true := by simp [h]
  simp only [Id.run, hc, ↓reduceIte, pure, Pure.pure]

theorem blsGroupSum_empty :
    blsGroupSum 4 #[] = some (blsG1Serialize (Bls.G1.toAffine Bls.G1.infinity)) := by
  unfold blsGroupSum
  have hc : ((4 : UInt8) != 4) = false := by decide
  simp only [Id.run, hc, Bool.false_eq_true, ↓reduceIte,
             Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
             Array.size_empty, Nat.sub_zero, Nat.add_sub_cancel, Nat.zero_div,
             List.range'_zero, List.forIn_nil, Bind.bind, pure, Pure.pure]

-- ============================================================================
-- Section 5: Groth16 over BLS12-381 Preconditions (`prepare` & `verify`)
-- ============================================================================

theorem groth16BlsPrepare_short_vk_unlim (vk : ByteArray) (h : vk.size < 344) :
    groth16BlsPrepare vk false = (0, #[]) := by
  unfold groth16BlsPrepare
  have hc : (vk.size < 344 || (vk.size - 344) % 48 != 0) = true := by simp [h]
  simp only [Id.run, Bool.false_eq_true, ↓reduceIte, hc, pure, Pure.pure]

theorem groth16BlsPrepare_short_vk_lim (vk : ByteArray) (h : vk.size < 392) :
    groth16BlsPrepare vk true = (0, #[]) := by
  unfold groth16BlsPrepare
  have hc : (vk.size < 392 || (vk.size - 392) % 48 != 0) = true := by simp [h]
  simp only [Id.run, ↓reduceIte, hc, pure, Pure.pure]

theorem groth16BlsPrepare_unaligned_vk_lim (vk : ByteArray)
    (hmod : (vk.size - 392) % 48 ≠ 0) :
    groth16BlsPrepare vk true = (0, #[]) := by
  unfold groth16BlsPrepare
  have hc : (vk.size < 392 || (vk.size - 392) % 48 != 0) = true := by simp [hmod]
  simp only [Id.run, ↓reduceIte, hc, pure, Pure.pure]

theorem groth16BlsPrepare_too_many_inputs (vk : ByteArray)
    (hge : vk.size ≥ 392) (hmod : (vk.size - 392) % 48 = 0)
    (hgt : (vk.size - 392) / 48 > 8) :
    groth16BlsPrepare vk true = (2, #[]) := by
  have hnotlt : ¬(vk.size < 392) := by omega
  have hc : (vk.size < 392 || (vk.size - 392) % 48 != 0) = false := by simp [hnotlt, hmod]
  unfold groth16BlsPrepare
  simp only [Id.run, ↓reduceIte, hc, Bool.false_eq_true, hgt, pure, Pure.pure]

theorem groth16BlsVerify_bad_inputs_mod32 (gammaAbc alphaBeta gammaNeg deltaNeg inputs proof : ByteArray)
    (h : inputs.size % 32 ≠ 0) :
    groth16BlsVerify gammaAbc alphaBeta gammaNeg deltaNeg inputs proof = false := by
  unfold groth16BlsVerify
  have hc : (inputs.size % 32 != 0) = true := by simp [h]
  simp only [Id.run, hc, ↓reduceIte, pure, Pure.pure]

theorem groth16BlsVerify_too_many_inputs (gammaAbc alphaBeta gammaNeg deltaNeg inputs proof : ByteArray)
    (h : inputs.size / 32 > 8) :
    groth16BlsVerify gammaAbc alphaBeta gammaNeg deltaNeg inputs proof = false := by
  unfold groth16BlsVerify
  by_cases hm : inputs.size % 32 = 0
  · have hc : (inputs.size % 32 != 0) = false := by simp [hm]
    simp only [Id.run, hc, Bool.false_eq_true, ↓reduceIte, h, pure, Pure.pure]
  · have hc : (inputs.size % 32 != 0) = true := by simp [hm]
    simp only [Id.run, hc, ↓reduceIte, pure, Pure.pure]

theorem groth16BlsVerify_empty_inputs_bad_proof_len
    (gammaAbc alphaBeta gammaNeg deltaNeg proof : ByteArray) (h : proof.size ≠ 192) :
    groth16BlsVerify gammaAbc alphaBeta gammaNeg deltaNeg ByteArray.empty proof = false := by
  unfold groth16BlsVerify
  have hc1 : (ByteArray.empty.size % 32 != 0) = false := by decide
  have hc2 : ¬(ByteArray.empty.size / 32 > 8) := by decide
  have hc3 : (proof.size != 192) = true := by simp [h]
  have hr0 : List.range' 0 ((ByteArray.empty.size / 32 - 0 + 1 - 1) / 1) = [] := rfl
  simp only [Id.run, hc1, Bool.false_eq_true, hc2, ↓reduceIte,
             Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
             hr0, List.forIn_nil, Bind.bind, pure, Pure.pure, hc3]

-- ============================================================================
-- Section 6: Ristretto255 `group_ops` & ECVRF Preconditions
-- ============================================================================

theorem edLMod_size : edLMod.size = 8 := rfl

theorem edScalarTrusted_bad_len (b : ByteArray) (h : b.size ≠ 32) :
    edScalarTrusted b = none := by
  unfold edScalarTrusted; rw [ite_true' (by simp [h])]

theorem edScalarInv_isNone_iff (a : Mont.Num) :
    (edScalarInv a).isNone = Mont.isZero a := by
  unfold edScalarInv; cases Mont.isZero a <;> rfl

theorem edScalarInv_zero : edScalarInv Mont.zero = none := by
  unfold edScalarInv
  have hz : Mont.isZero Mont.zero = true := by decide
  simp only [hz, ↓reduceIte]

theorem edScalarToLe_size (x : Mont.Num) : (edScalarToLe x).size = 32 :=
  mont_toBytes_size x false

theorem ristrettoValidate_bad_len (g : UInt8) (b : ByteArray) (h : b.size ≠ 32) :
    ristrettoValidate g b = false := by
  unfold ristrettoValidate; rw [ite_true' (by simp [h])]

theorem ristrettoValidate_invalid_group (g : UInt8) (b : ByteArray) (h5 : g ≠ 5) (h6 : g ≠ 6) :
    ristrettoValidate g b = false := by
  unfold ristrettoValidate
  by_cases hsz : b.size = 32
  · rw [ite_false' (by simp [hsz]), ite_false' (by simp [h5]), ite_false' (by simp [h6])]
  · rw [ite_true' (by simp [hsz])]

theorem ristrettoOp_invalid_group (g op : UInt8) (a b : ByteArray) (h5 : g ≠ 5) (h6 : g ≠ 6) :
    ristrettoOp g op a b = none := by
  unfold ristrettoOp; rw [ite_false' (by simp [h5]), ite_false' (by simp [h6])]

theorem ristrettoOp_g5_bad_len_left (op : UInt8) (a b : ByteArray) (h : a.size ≠ 32) :
    ristrettoOp 5 op a b = none := by
  unfold ristrettoOp; rw [ite_true' (by decide), edScalarTrusted_bad_len a h]

theorem ristrettoOp_g5_bad_len_right (op : UInt8) (a b : ByteArray) (h : b.size ≠ 32) :
    ristrettoOp 5 op a b = none := by
  unfold ristrettoOp; rw [ite_true' (by decide), edScalarTrusted_bad_len b h]
  cases edScalarTrusted a <;> rfl

theorem ristrettoOp_g6_mul_bad_scalar_len (a b : ByteArray) (h : a.size ≠ 32) :
    ristrettoOp 6 2 a b = none := by
  unfold ristrettoOp
  rw [ite_false' (by decide), ite_true' (by decide), ite_false' (by decide),
      ite_false' (by decide), ite_true' (by decide), edScalarTrusted_bad_len a h]

theorem ristrettoOp_g6_div_bad_scalar_len (a b : ByteArray) (h : a.size ≠ 32) :
    ristrettoOp 6 3 a b = none := by
  unfold ristrettoOp
  rw [ite_false' (by decide), ite_true' (by decide), ite_false' (by decide),
      ite_false' (by decide), ite_false' (by decide), edScalarTrusted_bad_len a h]

theorem ecvrfVerifyNative_bad_hash_len (hashBytes alpha pk proof : ByteArray)
    (h : hashBytes.size ≠ 64) :
    ecvrfVerifyNative hashBytes alpha pk proof = 2 := by
  unfold ecvrfVerifyNative
  have hc : (hashBytes.size != 64) = true := by simp [h]
  simp only [Id.run, hc, ↓reduceIte, pure, Pure.pure]

theorem ecvrfVerifyNative_bad_pk_len (hashBytes alpha pk proof : ByteArray)
    (hh : hashBytes.size = 64) (hpk : pk.size ≠ 32) :
    ecvrfVerifyNative hashBytes alpha pk proof = 3 := by
  unfold ecvrfVerifyNative
  have hc1 : (hashBytes.size != 64) = false := by simp [hh]
  have hc2 : (pk.size != 32) = true := by simp [hpk]
  simp only [Id.run, hc1, Bool.false_eq_true, hc2, ↓reduceIte, pure, Pure.pure]

end Proofs.Move.NativeCrypto
