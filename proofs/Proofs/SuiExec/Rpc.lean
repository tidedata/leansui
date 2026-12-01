import Proofs.Prelude
import Sui.RpcProto
import Sui.RpcServer

/-!
# Formal Verification of `Sui.RpcProto` and `Sui.RpcServer`

Kernel-checked proofs covering:
1. **Protobuf wire-tag injectivity & Sui gRPC v2 field uniqueness (`Sui.RpcProto`):**
   - Exact tag encode/decode recovery and injectivity for valid field numbers `< 2^29` and wire
     types `< 8`, matching `Protobuf.next`.
   - Pairwise wire-tag uniqueness across all major `sui.rpc.v2` message schemas (`Object`,
     `CheckpointSummary`, `Checkpoint`, `ExecutedTransaction`, `TransactionEffects`, `Balance`,
     `Owner`, `GetServiceInfoResponse`).
   - Proto3 zero-scalar omission and conservation invariants (`pbBool`, `pbTimestamp` with
     `< 10^9` nanosecond bound, `pbRpcStatus`, `pbFieldMask`, `encodeOwnerProto` across all 6
     `Owner` variants, `encodeBalanceProto` total balance conservation).
2. **`google.protobuf.FieldMask` algebra & mask-gating soundness (`Sui.RpcProto.Mask`):**
   - `Mask.isEmpty`, `Mask.ofOrDefault`, wildcard `Mask.all`, empty mask `⟨#[]⟩`, full membership
     characterization (`mask_wants_iff`), projection soundness (`m.wants f = false → (m.sub f).isEmpty = true`),
     wildcard projection (`sub` = `Mask.all` on exact/wildcard match), and nested path projection.
   - Empty-mask gating across all gRPC v2 message encoders (`encodeObjectBody` always preserving
     mandatory `object_id` + `version`, all other encoders emitting empty bodies).
3. **Address/digest parsing, JSON span readers, BCS views, balance deltas & RFC 3339 (`Sui.RpcProto`):**
   - `parseAddress` and `parseDigest32` rejection guards, universal 32-byte output soundness, and
     canonical `0x2` address round-trip with `formatAddr`.
   - `formatObjectType`, `canonicalSuiType` vs `shortSuiType`, `typeMatchesFilter`.
   - `jsonKind`, `jsonIsNull`, `jsonAsString`, `jsonAsBool`, `jsonAsU64`, `jsonObjField`,
     `jsonArrayElems`, `jsonParseRoot` guard invariants.
   - `parseEffects` / `parseEvents` guards, `BalanceDelta.amountString` never producing `"-0"`,
     `deriveBalanceChanges` nonzero-delta filtering, `extractTxSigs` / `extractTxObjects` exact
     counts, and `formatTimestampUtc` RFC 3339 landmark verification (including 400-year leap day
     and sub-second zero padding).
4. **Secondary indexes, response headers & server safety (`Sui.RpcServer`):**
   - `DigestSeqTable`, `TxLocTable`, `OwnedTable` creation, bad-size rejection, empty-table lookup,
     and `markDead` slot/size preservation.
   - `suiHeaders` exact 3-header / 9-header layout, `defaultObjectOptions`, `pollExternalDiskUpdates`
     in-memory no-op, `ingestCheckpoint` corrupt-blob rejection, `simulateTxData` malformed-BCS
     rejection, `renderSubscribeCheckpoint` missing-checkpoint guard.
5. **Sui gRPC v2 & JSON-RPC 2.0 protocol routing (`Sui.RpcServer`):**
   - Pairwise distinctness of all 8 gRPC status codes and all 13 `sui.rpc.v2.*` gRPC paths,
     `isKnownGrpcService` acceptance/rejection, exact `handleGrpc` behavior on `GetServiceInfo`
     and unimplemented paths.
   - Pairwise distinctness of all 15 JSON-RPC 2.0 methods, exact `-32700` / `-32600` / `-32601` /
     `-32602` / `-32000` error framing, request `id` preservation, exact `result` payloads for all
     5 pure metadata/discovery methods (including OpenRPC 1.2.6 listing all 15 methods), missing-
     param `-32602` across all 9 parameterized methods, empty pagination on `sui_getCheckpoints`,
     and single-element JSON-RPC batch framing.
-/

namespace Proofs.SuiExec.Rpc

open Sui.RpcProto
open Sui.RpcServer
open Net.Http2

-- ============================================================================
-- Shared Helpers
-- ============================================================================

private theorem io_pure_bind {α β : Type} (a : α) (f : α → IO β) :
    (pure a >>= f) = f a := rfl

private theorem break_match_eq {α β : Type} (x : Option α) (f : α → β) (g : β) :
    Break.runK.match_1 (motive := fun _ => β) x f (fun _ => g) = Option.elim x g f := by
  cases x <;> rfl

private theorem byteArray_emptyWithCapacity_eq (n : Nat) :
    ByteArray.emptyWithCapacity n = ByteArray.empty := rfl

private theorem range_size_zero_step (n : Nat) :
    ([0:n] : Std.Legacy.Range).size = n := by
  simp [Std.Legacy.Range.size]

-- ============================================================================
-- Section 1: Protobuf Wire-Tag Injectivity & Sui gRPC v2 Encoders (Sui.RpcProto)
-- ============================================================================

/-- Protobuf key wire-tag formula used by `pbVarint` (`wt = 0`) and `pbBytes` (`wt = 2`). -/
def pbWireTag (fieldNo : Nat) (wt : Nat) : UInt64 :=
  (fieldNo.toUInt64 <<< 3) ||| wt.toUInt64

theorem pbWireTag_recover (fieldNo wt : Nat) (hf : fieldNo < 2 ^ 29) (hw : wt < 8) :
    ((pbWireTag fieldNo wt) >>> 3).toNat = fieldNo ∧
    ((pbWireTag fieldNo wt) &&& 7).toNat = wt := by
  unfold pbWireTag
  have htagNat : ((fieldNo.toUInt64 <<< 3) ||| wt.toUInt64).toNat = fieldNo * 8 + wt := by
    have hfn : fieldNo.toUInt64.toNat = fieldNo := by
      change fieldNo % 2 ^ 64 = fieldNo
      exact Nat.mod_eq_of_lt (by omega)
    have hshift : (fieldNo.toUInt64 <<< 3).toNat = fieldNo * 8 := by
      rw [UInt64.toNat_shiftLeft, hfn]
      have h3 : (3 : UInt64).toNat % 64 = 3 := rfl
      rw [h3, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hwt : wt.toUInt64.toNat = wt := by
      change wt % 2 ^ 64 = wt
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_or, hshift, hwt]
    have hdisj : fieldNo * 8 = fieldNo <<< 3 := by rw [Nat.shiftLeft_eq]
    rw [hdisj]
    exact (Nat.shiftLeft_add_eq_or_of_lt (a := fieldNo) (show wt < 2 ^ 3 by omega)).symm
  constructor
  · rw [UInt64.toNat_shiftRight, htagNat]
    have h3 : (3 : UInt64).toNat % 64 = 3 := rfl
    rw [h3, Nat.shiftRight_eq_div_pow]
    omega
  · rw [UInt64.toNat_and, htagNat]
    have h7 : (7 : UInt64).toNat = 7 := rfl
    rw [h7]
    have hmod : (fieldNo * 8 + wt) &&& 7 = (fieldNo * 8 + wt) % 8 := by
      have h8 : (7 : Nat) = 2 ^ 3 - 1 := rfl
      rw [h8, Nat.and_two_pow_sub_one_eq_mod]
    rw [hmod]
    omega

theorem pbWireTag_injective {f1 f2 w1 w2 : Nat}
    (hf1 : f1 < 2 ^ 29) (hf2 : f2 < 2 ^ 29) (hw1 : w1 < 8) (hw2 : w2 < 8) :
    pbWireTag f1 w1 = pbWireTag f2 w2 ↔ f1 = f2 ∧ w1 = w2 := by
  constructor
  · intro h
    have r1 := pbWireTag_recover f1 w1 hf1 hw1
    have r2 := pbWireTag_recover f2 w2 hf2 hw2
    rw [h] at r1
    exact ⟨r1.1.symm.trans r2.1, r1.2.symm.trans r2.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem suiGrpcV2_message_field_tags_unique :
    List.Pairwise (· ≠ ·)
      [pbWireTag 1 2, pbWireTag 2 2, pbWireTag 3 0, pbWireTag 4 2, pbWireTag 5 2,
       pbWireTag 6 2, pbWireTag 7 0, pbWireTag 8 2, pbWireTag 9 2, pbWireTag 10 2,
       pbWireTag 11 0, pbWireTag 101 0] ∧
    List.Pairwise (· ≠ ·)
      [pbWireTag 1 2, pbWireTag 2 2, pbWireTag 3 0, pbWireTag 4 0, pbWireTag 5 0,
       pbWireTag 6 2, pbWireTag 7 2, pbWireTag 8 2, pbWireTag 9 2, pbWireTag 10 2,
       pbWireTag 11 2, pbWireTag 12 2] ∧
    List.Pairwise (· ≠ ·)
      [pbWireTag 1 0, pbWireTag 2 2, pbWireTag 3 2, pbWireTag 4 2, pbWireTag 5 2,
       pbWireTag 6 2, pbWireTag 7 2] ∧
    List.Pairwise (· ≠ ·)
      [pbWireTag 1 2, pbWireTag 2 2, pbWireTag 3 2, pbWireTag 4 2, pbWireTag 5 2,
       pbWireTag 6 0, pbWireTag 7 2, pbWireTag 8 2, pbWireTag 9 2] ∧
    List.Pairwise (· ≠ ·)
      [pbWireTag 1 2, pbWireTag 2 2, pbWireTag 3 0, pbWireTag 4 2, pbWireTag 5 0,
       pbWireTag 6 2, pbWireTag 7 2, pbWireTag 8 2, pbWireTag 9 2, pbWireTag 10 2,
       pbWireTag 11 0, pbWireTag 12 2] ∧
    List.Pairwise (· ≠ ·) [pbWireTag 1 2, pbWireTag 3 0, pbWireTag 4 0, pbWireTag 5 0] ∧
    List.Pairwise (· ≠ ·) [pbWireTag 1 0, pbWireTag 2 2, pbWireTag 3 0] ∧
    List.Pairwise (· ≠ ·)
      [pbWireTag 1 2, pbWireTag 2 2, pbWireTag 3 0, pbWireTag 4 0,
       pbWireTag 5 2, pbWireTag 6 0, pbWireTag 7 0, pbWireTag 8 2] := by
  decide

theorem pbBool_spec (f : Nat) :
    pbBool f true = pbVarint f 1 ∧ pbBool f false = pbVarint f 0 :=
  ⟨rfl, rfl⟩

theorem pbTimestamp_nanos_bound (ms : UInt64) :
    ((ms % 1000) * 1000000).toNat < 1000000000 ∧
    (ms / 1000).toNat * 1000 + ((ms % 1000) * 1000000).toNat / 1000000 = ms.toNat := by
  have hmod : (ms % 1000).toNat = ms.toNat % 1000 := rfl
  have hdiv : (ms / 1000).toNat = ms.toNat / 1000 := rfl
  have hlt : ms.toNat % 1000 < 1000 := Nat.mod_lt _ (by decide)
  have hmul : ((ms % 1000) * 1000000).toNat = (ms.toNat % 1000) * 1000000 := by
    rw [UInt64.toNat_mul, hmod]
    have h1 : (1000000 : UInt64).toNat = 1000000 := rfl
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmul, hdiv]
  constructor
  · omega
  · omega

theorem pbTimestamp_proto3_omission (f : Nat) (ms : UInt64) :
    (ms = 0 → pbTimestamp f ms = pbMsg f ByteArray.empty) ∧
    (0 < ms.toNat → ms.toNat < 1000 →
      pbTimestamp f ms = pbMsg f (pbVarint 2 ((ms % 1000) * 1000000))) ∧
    (1000 ≤ ms.toNat → ms.toNat % 1000 = 0 →
      pbTimestamp f ms = pbMsg f (pbVarint 1 (ms / 1000))) ∧
    (1000 ≤ ms.toNat → ms.toNat % 1000 ≠ 0 →
      pbTimestamp f ms = pbMsg f (pbVarint 1 (ms / 1000) ++ pbVarint 2 ((ms % 1000) * 1000000))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; subst h0; unfold pbTimestamp; simp
  · intro hpos hlt
    unfold pbTimestamp
    have hs : ms / 1000 = 0 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ms.toNat / 1000 = 0; omega
    have hn : (ms % 1000) * 1000000 ≠ 0 := by
      intro heq
      have h1 : ((ms % 1000) * 1000000).toNat = 0 := congrArg UInt64.toNat heq
      have h2 := pbTimestamp_nanos_bound ms
      have h3 : (ms / 1000).toNat = 0 := by change ms.toNat / 1000 = 0; omega
      omega
    simp [hs, hn]
  · intro hge hmod0
    unfold pbTimestamp
    have hs : ms / 1000 ≠ 0 := by
      intro heq
      have : ms.toNat / 1000 = 0 := congrArg UInt64.toNat heq
      omega
    have hn : (ms % 1000) * 1000000 = 0 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((ms % 1000) * 1000000).toNat = 0
      rw [UInt64.toNat_mul]
      have h1 : (ms % 1000).toNat = 0 := hmod0
      rw [h1]; rfl
    simp [hs, hn]
  · intro hge hmodne
    unfold pbTimestamp
    have hs : ms / 1000 ≠ 0 := by
      intro heq
      have : ms.toNat / 1000 = 0 := congrArg UInt64.toNat heq
      omega
    have hn : (ms % 1000) * 1000000 ≠ 0 := by
      intro heq
      have h1 : ((ms % 1000) * 1000000).toNat = 0 := congrArg UInt64.toNat heq
      have h2 : (ms % 1000).toNat = ms.toNat % 1000 := rfl
      have hlt : ms.toNat % 1000 < 1000 := Nat.mod_lt _ (by decide)
      have h3 : ((ms % 1000) * 1000000).toNat = (ms.toNat % 1000) * 1000000 := by
        rw [UInt64.toNat_mul, h2]
        have : (1000000 : UInt64).toNat = 1000000 := rfl
        rw [this]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    simp [hs, hn]

theorem pbRpcStatus_proto3_omission (f code : Nat) (msg : String) :
    (msg = "" → pbRpcStatus f code msg = pbMsg f (pbVarint 1 code.toUInt64)) ∧
    (msg ≠ "" → pbRpcStatus f code msg = pbMsg f (pbVarint 1 code.toUInt64 ++ pbString 2 msg)) := by
  constructor
  · intro h; subst h; unfold pbRpcStatus; simp
  · intro h; unfold pbRpcStatus; simp [h]

theorem pbFieldMask_small (p1 p2 : String) :
    pbFieldMask #[] = ByteArray.empty ∧
    pbFieldMask #[p1] = pbString 1 p1 ∧
    pbFieldMask #[p1, p2] = pbString 1 p1 ++ pbString 1 p2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pbFieldMask
    simp [Std.Legacy.Range.forIn_eq_forIn_range', byteArray_emptyWithCapacity_eq]
  · unfold pbFieldMask
    simp [Std.Legacy.Range.forIn_eq_forIn_range', byteArray_emptyWithCapacity_eq]
  · unfold pbFieldMask
    simp [Std.Legacy.Range.forIn_eq_forIn_range', byteArray_emptyWithCapacity_eq, List.range']

theorem encodeOwnerProto_all_variants (f : Nat) (a : ByteArray) (v start : UInt64) :
    encodeOwnerProto f (.address a) = pbMsg f (pbVarint 1 1 ++ pbString 2 (formatAddr a)) ∧
    encodeOwnerProto f (.object a) = pbMsg f (pbVarint 1 2 ++ pbString 2 (formatAddr a)) ∧
    encodeOwnerProto f (.shared v) = pbMsg f (pbVarint 1 3 ++ pbVarint 3 v) ∧
    encodeOwnerProto f .immutable = pbMsg f (pbVarint 1 4) ∧
    encodeOwnerProto f (.consensus start a) =
      pbMsg f (pbVarint 1 5 ++ pbString 2 (formatAddr a) ++ pbVarint 3 start) ∧
    encodeOwnerProto f (.party a) = pbMsg f (pbVarint 1 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem encodeBalanceProto_conservation_and_omission (f : Nat) (ct : String) (coinBal addrBal : UInt64) :
    (coinBal = 0 → addrBal = 0 →
      encodeBalanceProto f ct coinBal addrBal = pbMsg f (pbString 1 ct ++ pbVarint 3 0)) ∧
    (coinBal ≠ 0 → addrBal = 0 →
      encodeBalanceProto f ct coinBal addrBal =
        pbMsg f (pbString 1 ct ++ pbVarint 3 coinBal ++ pbVarint 5 coinBal)) ∧
    (coinBal = 0 → addrBal ≠ 0 →
      encodeBalanceProto f ct coinBal addrBal =
        pbMsg f (pbString 1 ct ++ pbVarint 3 addrBal ++ pbVarint 4 addrBal)) ∧
    (coinBal ≠ 0 → addrBal ≠ 0 →
      encodeBalanceProto f ct coinBal addrBal =
        pbMsg f (pbString 1 ct ++ pbVarint 3 (coinBal + addrBal) ++ pbVarint 4 addrBal ++ pbVarint 5 coinBal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc ha; subst hc; subst ha; unfold encodeBalanceProto; simp
  · intro hc ha; subst ha; unfold encodeBalanceProto; simp [hc]
  · intro hc ha; subst hc; unfold encodeBalanceProto; simp [ha]
  · intro hc ha; unfold encodeBalanceProto; simp [hc, ha]

-- ============================================================================
-- Section 2: FieldMask Algebra & Mask-Gating Soundness (Sui.RpcProto.Mask)
-- ============================================================================

theorem mask_isEmpty_iff (m : Mask) :
    m.isEmpty = true ↔ m.paths.size = 0 := by
  unfold Mask.isEmpty
  simp

theorem mask_ofOrDefault_spec (paths defPaths : Array String) :
    (paths.size = 0 → Mask.ofOrDefault paths defPaths = ⟨defPaths⟩) ∧
    (paths.size > 0 → Mask.ofOrDefault paths defPaths = ⟨paths⟩) := by
  unfold Mask.ofOrDefault
  constructor
  · intro h; simp [h]
  · intro h; have hne : paths.size ≠ 0 := by omega
    simp [hne]

theorem mask_all_wants (field : String) :
    Mask.all.wants field = true := by
  unfold Mask.all Mask.wants
  simp [Std.Legacy.Range.forIn_eq_forIn_range']

theorem mask_all_sub (field : String) :
    Mask.all.sub field = Mask.all := by
  unfold Mask.all Mask.sub
  simp [Std.Legacy.Range.forIn_eq_forIn_range']

theorem mask_empty_wants_and_sub (field : String) :
    (Mask.mk #[]).wants field = false ∧ (Mask.mk #[]).sub field = ⟨#[]⟩ := by
  constructor
  · unfold Mask.wants
    simp [Std.Legacy.Range.forIn_eq_forIn_range']
  · unfold Mask.sub
    simp [Std.Legacy.Range.forIn_eq_forIn_range']

/-- Explicit prefix-dot predicate matching `Sui.RpcProto.hasPrefixDot`. -/
def maskPrefixDot (s pfx : String) : Bool :=
  let a := s.toUTF8
  let b := pfx.toUTF8
  a.size > b.size && Fast.sameAt a 0 b 0 b.size && a[b.size]! == 46

private theorem mask_wants_list_spec (paths : Array String) (field : String) (l : List Nat) :
    let res := (forIn (m := Id) l ((none : Option Bool), ()) (fun i _ =>
      let p := paths[i]!
      if (p == "*" || p == field || maskPrefixDot p field) = true then
        ForInStep.done (some true, ())
      else
        ForInStep.yield (none, ()))).1
    (res = some true ∨ res = none) ∧
    (res = some true ↔ ∃ k ∈ l, (paths[k]! == "*" || paths[k]! == field || maskPrefixDot paths[k]! field) = true) := by
  induction l with
  | nil =>
    simp [List.forIn_nil, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind]
    by_cases hc : (paths[x]! == "*" || paths[x]! == field || maskPrefixDot paths[x]! field) = true
    · simp only [hc, ↓reduceIte, Pure.pure]
      exact ⟨Or.inl trivial, ⟨fun _ => ⟨x, List.mem_cons_self .., hc⟩, fun _ => trivial⟩⟩
    · have hcF : (paths[x]! == "*" || paths[x]! == field || maskPrefixDot paths[x]! field) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      constructor
      · rintro ⟨k, hk, hck⟩
        exact ⟨k, List.mem_cons_of_mem x hk, hck⟩
      · rintro ⟨k, hk, hck⟩
        rcases List.mem_cons.mp hk with rfl | hmem
        · exact absurd hck hc
        · exact ⟨k, hmem, hck⟩

theorem mask_wants_iff (m : Mask) (field : String) :
    m.wants field = true ↔
      ∃ i < m.paths.size,
        m.paths[i]! = "*" ∨ m.paths[i]! = field ∨ maskPrefixDot m.paths[i]! field = true := by
  have hdef : m.wants field =
      Option.elim (forIn (m := Id) (List.range' 0 m.paths.size 1) ((none : Option Bool), ()) (fun i _ =>
        let p := m.paths[i]!
        if (p == "*" || p == field || maskPrefixDot p field) = true then
          ForInStep.done (some true, ())
        else
          ForInStep.yield (none, ()))).1 false id := by
    unfold Mask.wants
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      range_size_zero_step]
    rw [break_match_eq]
    rfl
  rw [hdef]
  have ⟨hvals, hiff⟩ := mask_wants_list_spec m.paths field (List.range' 0 m.paths.size 1)
  have hm :
      ∀ (x : Option Bool), (x = some true ∨ x = none) →
        (Option.elim x false id = true ↔ x = some true) := by
    intro x hx; rcases hx with rfl | rfl <;> simp
  rw [hm _ hvals, hiff]
  constructor
  · rintro ⟨k, hk, hck⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hk
    simp only [Bool.or_eq_true, beq_iff_eq] at hck
    refine ⟨0 + 1 * j, by omega, ?_⟩
    rcases hck with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · rintro ⟨i, hi, hci⟩
    refine ⟨i, List.mem_range'.mpr ⟨i, hi, by omega⟩, ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hci with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3

theorem mask_wants_of_exact_or_wildcard (m : Mask) (field : String) (i : Nat)
    (hi : i < m.paths.size) (h : m.paths[i]! = "*" ∨ m.paths[i]! = field) :
    m.wants field = true := by
  rw [mask_wants_iff]
  rcases h with h1 | h2
  · exact ⟨i, hi, Or.inl h1⟩
  · exact ⟨i, hi, Or.inr (Or.inl h2)⟩

private theorem mask_sub_list_none (paths : Array String) (field : String)
    (l : List Nat) (acc : Array String)
    (hnone : ∀ k ∈ l, paths[k]! ≠ "*" ∧ paths[k]! ≠ field ∧ maskPrefixDot paths[k]! field = false) :
    forIn (m := Id) l ((none : Option Mask), acc) (fun i s =>
      let p := paths[i]!
      if (p == "*" || p == field) = true then
        ForInStep.done (some ⟨#["*"]⟩, s.2)
      else if maskPrefixDot p field = true then
        let pb := p.toUTF8
        ForInStep.yield (none, s.2.push (String.fromUTF8! (pb.extract (field.utf8ByteSize + 1) pb.size)))
      else
        ForInStep.yield (none, s.2)) = (none, acc) := by
  induction l generalizing acc with
  | nil => simp [List.forIn_nil, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind]
    have ⟨hn1, hn2, hn3⟩ := hnone x (List.mem_cons_self ..)
    have h12 : (paths[x]! == "*" || paths[x]! == field) = false := by simp [hn1, hn2]
    simp only [h12, hn3, Bool.false_eq_true, ↓reduceIte]
    exact ih acc (fun k hk => hnone k (List.mem_cons_of_mem x hk))

theorem mask_sub_isEmpty_of_not_wants (m : Mask) (field : String)
    (hw : m.wants field = false) :
    (m.sub field).isEmpty = true := by
  have hnone : ∀ k ∈ List.range' 0 m.paths.size 1,
      m.paths[k]! ≠ "*" ∧ m.paths[k]! ≠ field ∧ maskPrefixDot m.paths[k]! field = false := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hk
    have hlt : 0 + 1 * j < m.paths.size := by omega
    have hnot : ¬ (m.paths[0 + 1 * j]! = "*" ∨ m.paths[0 + 1 * j]! = field ∨
        maskPrefixDot m.paths[0 + 1 * j]! field = true) := by
      intro h
      have ht : m.wants field = true := (mask_wants_iff m field).mpr ⟨0 + 1 * j, hlt, h⟩
      rw [hw] at ht; cases ht
    refine ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr (Or.inl h)), ?_⟩
    cases hm : maskPrefixDot m.paths[0 + 1 * j]! field
    · rfl
    · exact absurd (Or.inr (Or.inr hm)) hnot
  have hdef : m.sub field =
      let r := forIn (m := Id) (List.range' 0 m.paths.size 1) ((none : Option Mask), (#[] : Array String))
        (fun i s =>
          let p := m.paths[i]!
          if (p == "*" || p == field) = true then
            ForInStep.done (some ⟨#["*"]⟩, s.2)
          else if maskPrefixDot p field = true then
            let pb := p.toUTF8
            ForInStep.yield (none, s.2.push (String.fromUTF8! (pb.extract (field.utf8ByteSize + 1) pb.size)))
          else
            ForInStep.yield (none, s.2))
      Option.elim r.1 ⟨r.2⟩ id := by
    unfold Mask.sub
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      range_size_zero_step]
    rw [break_match_eq]
    rfl
  rw [hdef]
  dsimp only
  rw [mask_sub_list_none m.paths field (List.range' 0 m.paths.size 1) #[] hnone]
  rfl

private theorem mask_sub_list_exact (paths : Array String) (field : String)
    (l : List Nat) (acc : Array String)
    (hex : ∃ k ∈ l, paths[k]! = "*" ∨ paths[k]! = field) :
    (forIn (m := Id) l ((none : Option Mask), acc) (fun i s =>
      let p := paths[i]!
      if (p == "*" || p == field) = true then
        ForInStep.done (some ⟨#["*"]⟩, s.2)
      else if maskPrefixDot p field = true then
        let pb := p.toUTF8
        ForInStep.yield (none, s.2.push (String.fromUTF8! (pb.extract (field.utf8ByteSize + 1) pb.size)))
      else
        ForInStep.yield (none, s.2))).1 = some Mask.all := by
  induction l generalizing acc with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind]
    by_cases hc : (paths[x]! == "*" || paths[x]! == field) = true
    · simp only [hc, ↓reduceIte, Pure.pure]; rfl
    · have hcF : (paths[x]! == "*" || paths[x]! == field) = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ k ∈ xs, paths[k]! = "*" ∨ paths[k]! = field := by
        rcases hex with ⟨k, hk, hck⟩
        rcases List.mem_cons.mp hk with rfl | hmem
        · have ht : (paths[k]! == "*" || paths[k]! == field) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq]; exact hck
          exact absurd ht hc
        · exact ⟨k, hmem, hck⟩
      by_cases hp : maskPrefixDot paths[x]! field = true
      · simp only [hp, ↓reduceIte]; exact ih _ hex'
      · have hpF : maskPrefixDot paths[x]! field = false := Bool.eq_false_iff.mpr hp
        simp only [hpF, Bool.false_eq_true, ↓reduceIte]; exact ih acc hex'

theorem mask_sub_wildcard_of_exact (m : Mask) (field : String) (i : Nat)
    (hi : i < m.paths.size) (h : m.paths[i]! = "*" ∨ m.paths[i]! = field) :
    m.sub field = Mask.all := by
  have hdef : m.sub field =
      let r := forIn (m := Id) (List.range' 0 m.paths.size 1) ((none : Option Mask), (#[] : Array String))
        (fun i s =>
          let p := m.paths[i]!
          if (p == "*" || p == field) = true then
            ForInStep.done (some ⟨#["*"]⟩, s.2)
          else if maskPrefixDot p field = true then
            let pb := p.toUTF8
            ForInStep.yield (none, s.2.push (String.fromUTF8! (pb.extract (field.utf8ByteSize + 1) pb.size)))
          else
            ForInStep.yield (none, s.2))
      Option.elim r.1 ⟨r.2⟩ id := by
    unfold Mask.sub
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      range_size_zero_step]
    rw [break_match_eq]
    rfl
  rw [hdef]
  dsimp only
  have hr := mask_sub_list_exact m.paths field (List.range' 0 m.paths.size 1) #[]
    ⟨i, List.mem_range'.mpr ⟨i, hi, by omega⟩, h⟩
  rw [hr]
  rfl

theorem mask_nested_path_projection :
    let m : Mask := ⟨#["summary.epoch", "digest"]⟩
    m.wants "summary" = true ∧
    m.wants "digest" = true ∧
    m.wants "contents" = false ∧
    (m.sub "summary").wants "epoch" = true ∧
    (m.sub "summary").wants "bcs" = false ∧
    (m.sub "digest").paths = #["*"] ∧
    (m.sub "contents").isEmpty = true := by
  have hs1 : (Mask.mk #["summary.epoch", "digest"]).wants "summary" = true := by
    rw [mask_wants_iff]
    refine ⟨0, by decide, Or.inr (Or.inr ?_)⟩
    unfold maskPrefixDot Fast.sameAt
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
    decide
  have hs2 : (Mask.mk #["summary.epoch", "digest"]).wants "digest" = true :=
    mask_wants_of_exact_or_wildcard ⟨#["summary.epoch", "digest"]⟩ "digest" 1 (by decide) (Or.inr rfl)
  have hs3 : (Mask.mk #["summary.epoch", "digest"]).wants "contents" = false := by
    cases h : (Mask.mk #["summary.epoch", "digest"]).wants "contents"
    · rfl
    · exfalso
      rw [mask_wants_iff] at h
      rcases h with ⟨i, hi, hci⟩
      have hcases : i = 0 ∨ i = 1 := by
        have hlt : i < 2 := hi
        omega
      rcases hcases with rfl | rfl
      · rcases hci with h1 | h2 | h3
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · unfold maskPrefixDot Fast.sameAt at h3
          simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range'] at h3
          exact absurd h3 (by decide)
      · rcases hci with h1 | h2 | h3
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · unfold maskPrefixDot Fast.sameAt at h3
          simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range'] at h3
          exact absurd h3 (by decide)
  have hsub_sum : (Mask.mk #["summary.epoch", "digest"]).sub "summary" = ⟨#["epoch"]⟩ := by
    have hdef : (Mask.mk #["summary.epoch", "digest"]).sub "summary" =
        let r := forIn (m := Id) [0, 1] ((none : Option Mask), (#[] : Array String))
          (fun i s =>
            let p := (#["summary.epoch", "digest"])[i]!
            if (p == "*" || p == "summary") = true then
              ForInStep.done (some ⟨#["*"]⟩, s.2)
            else if maskPrefixDot p "summary" = true then
              let pb := p.toUTF8
              ForInStep.yield (none, s.2.push (String.fromUTF8! (pb.extract ("summary".utf8ByteSize + 1) pb.size)))
            else
              ForInStep.yield (none, s.2))
        Option.elim r.1 ⟨r.2⟩ id := by
      unfold Mask.sub
      simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
        range_size_zero_step]
      rw [break_match_eq]
      rfl
    rw [hdef]
    dsimp only
    have hp0 : maskPrefixDot "summary.epoch" "summary" = true := by
      unfold maskPrefixDot Fast.sameAt
      simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
      decide
    have hp1 : maskPrefixDot "digest" "summary" = false := by
      unfold maskPrefixDot Fast.sameAt
      simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
      decide
    simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure]
    have h0 : (#["summary.epoch", "digest"])[0]! = "summary.epoch" := rfl
    have h1 : (#["summary.epoch", "digest"])[1]! = "digest" := rfl
    rw [h0, h1, hp0, hp1]
    have hne0 : (("summary.epoch" == "*" || "summary.epoch" == "summary") = true) = False := by decide
    have hne1 : (("digest" == "*" || "digest" == "summary") = true) = False := by decide
    simp only [hne0, hne1, ↓reduceIte, Bool.false_eq_true]
    have hextr : String.fromUTF8! ("summary.epoch".toUTF8.extract ("summary".utf8ByteSize + 1) "summary.epoch".toUTF8.size) = "epoch" := by decide
    rw [hextr]
    rfl
  have hsub_dig : (Mask.mk #["summary.epoch", "digest"]).sub "digest" = Mask.all :=
    mask_sub_wildcard_of_exact ⟨#["summary.epoch", "digest"]⟩ "digest" 1 (by decide) (Or.inr rfl)
  have hsub_cont : ((Mask.mk #["summary.epoch", "digest"]).sub "contents").isEmpty = true :=
    mask_sub_isEmpty_of_not_wants _ _ hs3
  have hs4 : (Mask.mk #["epoch"]).wants "epoch" = true :=
    mask_wants_of_exact_or_wildcard ⟨#["epoch"]⟩ "epoch" 0 (by decide) (Or.inr rfl)
  have hs5 : (Mask.mk #["epoch"]).wants "bcs" = false := by
    cases h : (Mask.mk #["epoch"]).wants "bcs"
    · rfl
    · exfalso
      rw [mask_wants_iff] at h
      rcases h with ⟨i, hi, hci⟩
      have hlt : i < 1 := hi
      have : i = 0 := by omega
      subst this
      rcases hci with h1 | h2 | h3
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
      · unfold maskPrefixDot Fast.sameAt at h3
        simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range'] at h3
        exact absurd h3 (by decide)
  dsimp only
  refine ⟨hs1, hs2, hs3, ?_, ?_, ?_, hsub_cont⟩
  · rw [hsub_sum]; exact hs4
  · rw [hsub_sum]; exact hs5
  · rw [hsub_dig]; rfl

theorem encodeObjectBody_empty_mask_mandatory_fields (v : Sui.Exec.ObjectView) :
    encodeObjectBody v ⟨#[]⟩ = pbString 2 (formatAddr v.id) ++ pbVarint 3 v.version := by
  unfold encodeObjectBody
  cases v.isPackage <;>
    simp [mask_empty_wants_and_sub, byteArray_emptyWithCapacity_eq]

theorem encode_messages_empty_mask_omission
    (f : Nat) (raws : Array ByteArray) (blob txRaw effRaw txDig : ByteArray)
    (sigs inObjs outObjs : Array ByteArray) (evOpt : Option ByteArray)
    (idx : Sui.Index) (sm : Sui.Summary) (sp : Bcs.Span) (pe : ParsedEffects)
    (hasCp : Bool) (cpSeq tsMs : UInt64) :
    encodeObjectSetProto f raws ⟨#[]⟩ = ByteArray.empty ∧
    encodeCheckpointSummaryBody blob sm ⟨#[]⟩ = ByteArray.empty ∧
    encodeCheckpointContentsBody blob sp idx ⟨#[]⟩ = ByteArray.empty ∧
    encodeTransactionProto f txRaw txDig ⟨#[]⟩ = pbMsg f ByteArray.empty ∧
    encodeEffectsProto f effRaw pe ⟨#[]⟩ = pbMsg f ByteArray.empty ∧
    encodeEventsProto f effRaw ⟨#[]⟩ = pbMsg f ByteArray.empty ∧
    encodeExecutedTxBody txRaw sigs effRaw evOpt inObjs outObjs hasCp cpSeq tsMs ⟨#[]⟩ = ByteArray.empty ∧
    encodeCheckpointBody blob idx sm ⟨#[]⟩ = ByteArray.empty ∧
    encodeSubscribeCheckpointResp blob idx sm ⟨#[]⟩ =
      pbVarint 1 sm.sequenceNumber ++ pbMsg 2 ByteArray.empty := by
  have hew : ∀ s, (Mask.mk #[]).wants s = false := fun s => (mask_empty_wants_and_sub s).1
  have hes : ∀ s, (Mask.mk #[]).sub s = ⟨#[]⟩ := fun s => (mask_empty_wants_and_sub s).2
  have heis : (Mask.mk #[]).isEmpty = true := rfl
  have hcb : encodeCheckpointBody blob idx sm ⟨#[]⟩ = ByteArray.empty := by
    unfold encodeCheckpointBody
    simp [hew, hes, heis, byteArray_emptyWithCapacity_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hcb, ?_⟩
  · unfold encodeObjectSetProto; simp [hes, heis]
  · unfold encodeCheckpointSummaryBody
    cases sm.hasPrevious <;> cases sm.endOfEpoch <;> simp [hew, byteArray_emptyWithCapacity_eq]
  · unfold encodeCheckpointContentsBody; simp [hew, byteArray_emptyWithCapacity_eq]
  · unfold encodeTransactionProto
    cases Sui.Exec.parseTxData txRaw <;> simp [hew, byteArray_emptyWithCapacity_eq]
  · unfold encodeEffectsProto
    cases pe.ok <;> simp [hew, byteArray_emptyWithCapacity_eq]
  · unfold encodeEventsProto; simp [hew, hes, heis, byteArray_emptyWithCapacity_eq]
  · unfold encodeExecutedTxBody; simp [hew, hes, heis, byteArray_emptyWithCapacity_eq]
  · unfold encodeSubscribeCheckpointResp; rw [hcb]

-- ============================================================================
-- Section 3: Address/Digest, JSON Spans, BCS Views, Balance Deltas & RFC 3339
-- ============================================================================

theorem parseAddress_rejects_invalid :
    parseAddress "" = none ∧
    parseAddress "0x" = none ∧
    parseAddress "0X" = none ∧
    parseAddress "0x2g" = none ∧
    parseAddress "zzzz" = none := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · unfold parseAddress
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
    decide
  · unfold parseAddress
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
    decide

theorem parseAddress_rejects_over_66_bytes (s : String) (hlen : s.utf8ByteSize > 66) :
    parseAddress s = none := by
  unfold parseAddress
  dsimp only [Id.run]
  by_cases hp : (decide (s.toUTF8.size ≥ 2) && s.toUTF8[0]! == 48 &&
      (s.toUTF8[1]! == 120 || s.toUTF8[1]! == 88)) = true
  · simp only [hp, ↓reduceIte]
    have hgt : 64 < s.utf8ByteSize - 2 := by omega
    have hcond : s.utf8ByteSize - 2 = 0 ∨ 64 < s.utf8ByteSize - 2 := Or.inr hgt
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rw [show s.toUTF8.size = s.utf8ByteSize from rfl]
    simp [hcond]; rfl
  · have hpF : (decide (s.toUTF8.size ≥ 2) && s.toUTF8[0]! == 48 &&
        (s.toUTF8[1]! == 120 || s.toUTF8[1]! == 88)) = false := Bool.eq_false_iff.mpr hp
    simp only [hpF, Bool.false_eq_true, ↓reduceIte]
    have hgt : 64 < s.utf8ByteSize := by omega
    have hcond : s = "" ∨ 64 < s.utf8ByteSize := Or.inr hgt
    simp [hcond]; rfl

private theorem parseAddr_hexloop_vals (raw : ByteArray) (pred : UInt8 → Bool) (l : List Nat) :
    let r := (forIn (m := Id) l ((none : Option (Option ByteArray)), ()) (fun i _ =>
      if (!pred raw[i]!) = true then ForInStep.done (some none, ())
      else ForInStep.yield (none, ()))).1
    r = some none ∨ r = none := by
  induction l with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind]
    by_cases hc : (!pred raw[x]!) = true
    · simp only [hc, ↓reduceIte, Pure.pure]; exact Or.inl trivial
    · have hcF : (!pred raw[x]!) = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem parseAddress_body_size (raw : ByteArray) (off : Nat) (a : ByteArray)
    (h : (if (raw.size - off == 0 || decide (raw.size - off > 64)) = true then (none : Option ByteArray)
      else
        Option.elim
          (forIn (m := Id) (List.range' off ([off:raw.size] : Std.Legacy.Range).size 1)
            ((none : Option (Option ByteArray)), ()) (fun i _ =>
              if (!((decide (raw[i]! ≥ 48) && decide (raw[i]! ≤ 57)) ||
                    (decide (raw[i]! ≥ 97) && decide (raw[i]! ≤ 102)) ||
                    (decide (raw[i]! ≥ 65) && decide (raw[i]! ≤ 70)))) = true then
                ForInStep.done (some none, ())
              else ForInStep.yield (none, ()))).1
          (let dec := Hex.decode (String.fromUTF8!
              (forIn (m := Id) (List.range' off ([off:raw.size] : Std.Legacy.Range).size 1)
                (forIn (m := Id) (List.range' 0 ([0:64 - (raw.size - off)] : Std.Legacy.Range).size 1)
                  (ByteArray.emptyWithCapacity 64) (fun _ s => ForInStep.yield (s.push 48)))
                (fun i s => ForInStep.yield (s.push raw[i]!))))
           if (dec.size != 32) = true then none else some dec)
          id) = some a) :
    a.size = 32 := by
  split at h
  · cases h
  · have hvals := parseAddr_hexloop_vals raw
      (fun c => (decide (c ≥ 48) && decide (c ≤ 57)) || (decide (c ≥ 97) && decide (c ≤ 102)) ||
        (decide (c ≥ 65) && decide (c ≤ 70)))
      (List.range' off ([off:raw.size] : Std.Legacy.Range).size 1)
    rcases hvals with hsome | hnone
    · rw [hsome] at h; cases h
    · rw [hnone] at h
      dsimp only [Option.elim] at h
      split at h
      · cases h
      · rename_i hsz
        cases h
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsz
        exact hsz

theorem parseAddress_sound_size (text : String) (a : ByteArray)
    (h : parseAddress text = some a) :
    a.size = 32 := by
  unfold parseAddress at h
  simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range'] at h
  by_cases hp : (decide (text.toUTF8.size ≥ 2) && text.toUTF8[0]! == 48 &&
      (text.toUTF8[1]! == 120 || text.toUTF8[1]! == 88)) = true
  · simp only [hp, ↓reduceIte] at h
    rw [break_match_eq] at h
    exact parseAddress_body_size text.toUTF8 2 a h
  · have hpF : (decide (text.toUTF8.size ≥ 2) && text.toUTF8[0]! == 48 &&
        (text.toUTF8[1]! == 120 || text.toUTF8[1]! == 88)) = false := Bool.eq_false_iff.mpr hp
    simp only [hpF, Bool.false_eq_true, ↓reduceIte] at h
    rw [break_match_eq] at h
    exact parseAddress_body_size text.toUTF8 0 a h

theorem parseAddress_formatAddr_canonical_roundtrip :
    let a := (parseAddress "0x2").getD ByteArray.empty
    (parseAddress "0x2").isSome = true ∧
    a.size = 32 ∧
    a[31]! = 2 ∧
    formatAddr a = "0x0000000000000000000000000000000000000000000000000000000000000002" ∧
    parseAddress (formatAddr a) = some a := by
  have ha : parseAddress "0x2" =
      some (ByteArray.mk #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) := by
    unfold parseAddress Hex.decode
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
    decide
  have hfmt : formatAddr (ByteArray.mk #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) =
      "0x0000000000000000000000000000000000000000000000000000000000000002" := by
    unfold formatAddr Hex.encode
    simp only [Id.run, Pure.pure, Bind.bind]
    decide
  have hrt : parseAddress "0x0000000000000000000000000000000000000000000000000000000000000002" =
      some (ByteArray.mk #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2]) := by
    unfold parseAddress Hex.decode
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range']
    decide
  dsimp only
  rw [ha]
  dsimp only [Option.getD]
  rw [hfmt, hrt]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem parseDigest32_spec (text : String) :
    parseDigest32 "" = none ∧
    ∀ d, parseDigest32 text = some d → d.size = 32 := by
  constructor
  · rfl
  · intro d h
    unfold parseDigest32 at h
    by_cases he : (text == "") = true
    · simp only [he, ↓reduceIte] at h; cases h
    · have heF : (text == "") = false := Bool.eq_false_iff.mpr he
      simp only [heF, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hsz : ((Base58.decode text).size == 32) = true
      · simp only [hsz, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
        exact beq_iff_eq.mp hsz
      · have hszF : ((Base58.decode text).size == 32) = false := Bool.eq_false_iff.mpr hsz
        simp only [hszF, Bool.false_eq_true, ↓reduceIte] at h
        cases h

theorem formatObjectType_package_and_sui_types (v : Sui.Exec.ObjectView) (c : Bool) :
    (v.isPackage = true → formatObjectType v c = "package") ∧
    canonicalSuiType ≠ shortSuiType ∧
    canonicalSuiType.utf8ByteSize = 76 ∧
    shortSuiType.utf8ByteSize = 13 := by
  refine ⟨fun h => by unfold formatObjectType; simp [h], by decide, by decide, by decide⟩

theorem typeMatchesFilter_exact (objTypeCanon filterRaw : String)
    (heq : objTypeCanon = normalizeTypeString filterRaw true) :
    typeMatchesFilter objTypeCanon filterRaw = true := by
  unfold typeMatchesFilter
  simp [heq]

theorem typeMatchesFilter_generic_prefix (objTypeCanon filterRaw : String)
    (hsz : objTypeCanon.toUTF8.size > (normalizeTypeString filterRaw true).toUTF8.size)
    (hsame : Fast.sameAt objTypeCanon.toUTF8 0 (normalizeTypeString filterRaw true).toUTF8 0
        (normalizeTypeString filterRaw true).toUTF8.size = true)
    (hlt : objTypeCanon.toUTF8[(normalizeTypeString filterRaw true).toUTF8.size]! = 60) :
    typeMatchesFilter objTypeCanon filterRaw = true := by
  unfold typeMatchesFilter
  by_cases h : (objTypeCanon == normalizeTypeString filterRaw true) = true
  · simp [h]
  · have hF : (objTypeCanon == normalizeTypeString filterRaw true) = false := Bool.eq_false_iff.mpr h
    simp only [hF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hsz, hsame⟩, hlt⟩

theorem json_span_readers_guards (b : ByteArray) (sp : JsonSpan) (key : String) :
    (sp.off ≥ sp.stop → jsonKind b sp = 0) ∧
    (sp.off < sp.stop → jsonKind b sp = b[sp.off]!) ∧
    (jsonIsNull b sp = true ↔ sp.off < sp.stop ∧ b[sp.off]! = 110) ∧
    (sp.off ≥ sp.stop ∨ b[sp.off]! ≠ 34 → jsonAsString b sp = none) ∧
    (jsonAsBool b sp = some true ↔ jsonRaw b sp = "true") ∧
    (jsonAsBool b sp = some false ↔ jsonRaw b sp = "false") ∧
    (sp.off ≥ sp.stop → jsonAsU64 b sp = none) ∧
    (sp.off ≥ sp.stop ∨ b[sp.off]! ≠ 123 → jsonObjField b sp key = none) ∧
    (sp.off ≥ sp.stop ∨ b[sp.off]! ≠ 91 → jsonArrayElems b sp = #[]) ∧
    (JwtJson.ws b 0 ≥ b.size → jsonParseRoot b = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold jsonKind; have hlt : ¬ (sp.off < sp.stop) := by omega
    simp [hlt]
  · intro h; unfold jsonKind; simp [h]
  · unfold jsonIsNull; simp
  · intro h; unfold jsonAsString
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]
  · unfold jsonAsBool
    by_cases h1 : jsonRaw b sp = "true"
    · simp [h1]
    · by_cases h2 : jsonRaw b sp = "false"
      · simp [h2]
      · simp [h1, h2]
  · unfold jsonAsBool
    by_cases h1 : jsonRaw b sp = "true"
    · simp [h1]
    · by_cases h2 : jsonRaw b sp = "false"
      · simp [h2]
      · simp [h2]
  · intro h; unfold jsonAsU64; simp [h]
  · intro h; unfold jsonObjField
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]
  · intro h; unfold jsonArrayElems
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]
  · intro h; unfold jsonParseRoot; simp [h]

theorem parseEffects_rejects_short (raw : ByteArray) (h : raw.size < 2) :
    (parseEffects raw).ok = false := by
  unfold parseEffects
  simp [h]

theorem parseEffects_rejects_bad_tag (raw : ByteArray)
    (herr : (Bcs.tag raw (Bcs.enter (Bcs.start 0)) 2).cur.err ≠ 0) :
    (parseEffects raw).ok = false := by
  unfold parseEffects
  by_cases hlt : raw.size < 2
  · simp [hlt]
  · simp [hlt, herr]

theorem parseEvents_guards (raw : ByteArray) :
    ((Bcs.length raw (Bcs.start 0)).cur.err ≠ 0 → parseEvents raw = #[]) ∧
    ((Bcs.length raw (Bcs.start 0)).cur.err = 0 → (Bcs.length raw (Bcs.start 0)).val = 0 →
      parseEvents raw = #[]) := by
  constructor
  · intro herr; unfold parseEvents; simp [herr]
  · intro hok h0
    unfold parseEvents
    simp [hok, h0, Std.Legacy.Range.forIn_eq_forIn_range']

theorem balanceDelta_amountString_spec (d : BalanceDelta) :
    (d.mag = 0 → d.amountString = "0") ∧
    (d.isNeg = false → d.amountString = toString d.mag) ∧
    (d.isNeg = true → d.mag > 0 → d.amountString = "-" ++ toString d.mag) := by
  unfold BalanceDelta.amountString
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h]; simp; decide
  · intro h; simp [h]
  · intro h1 h2; simp [h1, h2]

private theorem filter_nonzero_list_inv (acc : Array BalanceDelta) (l : List Nat)
    (out : Array BalanceDelta) (hout : ∀ j < out.size, out[j]!.mag ≠ (0 : UInt64)) :
    let res : Array BalanceDelta := (forIn (m := Id) l out (fun idx o =>
      if (acc[idx]!.mag != (0 : UInt64)) = true then ForInStep.yield (o.push acc[idx]!)
      else ForInStep.yield o)).run
    ∀ j < res.size, res[j]!.mag ≠ (0 : UInt64) := by
  induction l generalizing out with
  | nil => exact hout
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind, Id.run]
    by_cases hnz : (acc[x]!.mag != (0 : UInt64)) = true
    · simp only [hnz, ↓reduceIte]
      apply ih (out.push acc[x]!)
      intro j hj
      rw [Array.size_push] at hj
      by_cases hlt : j < out.size
      · have hg1 : (out.push acc[x]!)[j]! = (out.push acc[x]!)[j]'(by rw [Array.size_push]; omega) :=
          getElem!_pos (out.push acc[x]!) j (by rw [Array.size_push]; omega)
        have hg2 : out[j]! = out[j]'hlt := getElem!_pos out j hlt
        rw [hg1, Array.getElem_push_lt hlt, ← hg2]
        exact hout j hlt
      · have heq : j = out.size := by omega
        subst heq
        have hg1 : (out.push acc[x]!)[out.size]! =
            (out.push acc[x]!)[out.size]'(by rw [Array.size_push]; omega) :=
          getElem!_pos (out.push acc[x]!) out.size (by rw [Array.size_push]; omega)
        rw [hg1, Array.getElem_push_eq]
        exact bne_iff_ne.mp hnz
    · have hnzF : (acc[x]!.mag != (0 : UInt64)) = false := Bool.eq_false_iff.mpr hnz
      simp only [hnzF, Bool.false_eq_true, ↓reduceIte]
      exact ih out hout

theorem deriveBalanceChanges_empty_and_nonzero (inObjs outObjs : Array ByteArray) :
    deriveBalanceChanges #[] #[] = #[] ∧
    ∀ j < (deriveBalanceChanges inObjs outObjs).size,
      (deriveBalanceChanges inObjs outObjs)[j]!.mag ≠ 0 := by
  constructor
  · unfold deriveBalanceChanges
    simp [Std.Legacy.Range.forIn_eq_forIn_range']
  · unfold deriveBalanceChanges
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      range_size_zero_step]
    exact filter_nonzero_list_inv _ _ #[] (fun j hj => by cases hj)

private theorem push_list_size {α : Type} (f : Nat → α) (l : List Nat) (out : Array α) :
    (forIn (m := Id) l out (fun idx o => ForInStep.yield (o.push (f idx)))).size =
      out.size + l.length := by
  induction l generalizing out with
  | nil => simp [List.forIn_nil, Pure.pure]
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind, List.length_cons]
    rw [ih (out.push (f x)), Array.size_push]
    omega

theorem extractTxSigs_and_Objects_sizes (blob : ByteArray) (idx : Sui.Index) (ti : Nat) :
    (extractTxSigs blob idx ti).size = idx.txs[ti]!.sigCount ∧
    (extractTxObjects blob idx ti).1.size = idx.txs[ti]!.inCount ∧
    (extractTxObjects blob idx ti).2.size = idx.txs[ti]!.outCount := by
  refine ⟨?_, ?_, ?_⟩
  · unfold extractTxSigs
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      range_size_zero_step]
    rw [push_list_size (f := fun s =>
      let sp := idx.sigs[idx.txs[ti]!.sigFirst + s]!
      let sb := sp.bytes blob
      let sl := Bcs.length sb (Bcs.start 0)
      if (sl.cur.err == 0 && decide (sl.cur.pos + sl.val ≤ sb.size)) = true then
        sb.extract sl.cur.pos (sl.cur.pos + sl.val)
      else sb)]
    simp [List.length_range']
  · unfold extractTxObjects
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      range_size_zero_step]
    rw [push_list_size (f := fun k => (idx.objs[idx.txs[ti]!.inFirst + k]!).bytes blob)]
    simp [List.length_range']
  · unfold extractTxObjects
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      range_size_zero_step]
    rw [push_list_size (f := fun k => (idx.objs[idx.txs[ti]!.outFirst + k]!).bytes blob)]
    simp [List.length_range']

theorem formatTimestampUtc_rfc3339_landmarks :
    formatTimestampUtc 0 = "1970-01-01T00:00:00Z" ∧
    formatTimestampUtc 946684800000 = "2000-01-01T00:00:00Z" ∧
    formatTimestampUtc 951782400000 = "2000-02-29T00:00:00Z" ∧
    formatTimestampUtc 1683115200000 = "2023-05-03T12:00:00Z" ∧
    formatTimestampUtc 1683115200005 = "2023-05-03T12:00:00.005Z" ∧
    formatTimestampUtc 1683115200042 = "2023-05-03T12:00:00.042Z" ∧
    formatTimestampUtc 1683115200999 = "2023-05-03T12:00:00.999Z" := by
  decide

-- ============================================================================
-- Section 4: Secondary Indexes, Headers & Server Safety (Sui.RpcServer)
-- ============================================================================

theorem digestSeqTable_create_invariants (cap : Nat) :
    (DigestSeqTable.create cap).entries = #[] ∧
    (DigestSeqTable.create cap).slots.size = Sui.Store.nextPow2 cap ∧
    ∀ i < (DigestSeqTable.create cap).slots.size, (DigestSeqTable.create cap).slots[i]! = 0 := by
  unfold DigestSeqTable.create
  refine ⟨rfl, Array.size_replicate, ?_⟩
  intro i hi
  rw [Array.size_replicate] at hi
  have hg : (Array.replicate (Sui.Store.nextPow2 cap) 0)[i]! =
      (Array.replicate (Sui.Store.nextPow2 cap) 0)[i]'(by rw [Array.size_replicate]; exact hi) :=
    getElem!_pos _ _ (by rw [Array.size_replicate]; exact hi)
  change (Array.replicate (Sui.Store.nextPow2 cap) 0)[i]! = 0
  rw [hg, Array.getElem_replicate]

theorem digestSeqTable_find_rejects_bad_size (t : DigestSeqTable) (dig : ByteArray)
    (h : dig.size ≠ 32) :
    t.find dig = none := by
  unfold DigestSeqTable.find
  simp [h]

theorem digestSeqTable_find_all_zero_slots (t : DigestSeqTable) (dig : ByteArray)
    (hzero : ∀ s : Nat, t.slots[s]! = 0) :
    t.find dig = none := by
  unfold DigestSeqTable.find
  by_cases hsz : (dig.size != 32) = true
  · simp [hsz]
  · have hszF : (dig.size != 32) = false := Bool.eq_false_iff.mpr hsz
    simp only [Id.run, Pure.pure, Bind.bind, hszF, Bool.false_eq_true, ↓reduceIte,
      Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero_step]
    rw [break_match_eq]
    cases hcap : t.slots.size with
    | zero => simp [List.range', List.forIn_nil]; rfl
    | succ k =>
      simp [List.range', List.forIn_cons, hzero]; rfl

theorem txLocTable_create_invariants (cap : Nat) :
    (TxLocTable.create cap).entries = #[] ∧
    (TxLocTable.create cap).slots.size = Sui.Store.nextPow2 cap ∧
    ∀ i < (TxLocTable.create cap).slots.size, (TxLocTable.create cap).slots[i]! = 0 := by
  unfold TxLocTable.create
  refine ⟨rfl, Array.size_replicate, ?_⟩
  intro i hi
  rw [Array.size_replicate] at hi
  have hg : (Array.replicate (Sui.Store.nextPow2 cap) 0)[i]! =
      (Array.replicate (Sui.Store.nextPow2 cap) 0)[i]'(by rw [Array.size_replicate]; exact hi) :=
    getElem!_pos _ _ (by rw [Array.size_replicate]; exact hi)
  change (Array.replicate (Sui.Store.nextPow2 cap) 0)[i]! = 0
  rw [hg, Array.getElem_replicate]

theorem txLocTable_find_rejects_bad_size (t : TxLocTable) (dig : ByteArray)
    (h : dig.size ≠ 32) :
    t.find dig = none := by
  unfold TxLocTable.find
  simp [h]

theorem txLocTable_find_all_zero_slots (t : TxLocTable) (dig : ByteArray)
    (hzero : ∀ s : Nat, t.slots[s]! = 0) :
    t.find dig = none := by
  unfold TxLocTable.find
  by_cases hsz : (dig.size != 32) = true
  · simp [hsz]
  · have hszF : (dig.size != 32) = false := Bool.eq_false_iff.mpr hsz
    simp only [Id.run, Pure.pure, Bind.bind, hszF, Bool.false_eq_true, ↓reduceIte,
      Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero_step]
    rw [break_match_eq]
    cases hcap : t.slots.size with
    | zero => simp [List.range', List.forIn_nil]; rfl
    | succ k =>
      simp [List.range', List.forIn_cons, hzero]; rfl

theorem ownedTable_create_invariants (cap : Nat) :
    (OwnedTable.create cap).entries = #[] ∧
    (OwnedTable.create cap).slots.size = Sui.Store.nextPow2 cap ∧
    ∀ i < (OwnedTable.create cap).slots.size, (OwnedTable.create cap).slots[i]! = 0 := by
  unfold OwnedTable.create
  refine ⟨rfl, Array.size_replicate, ?_⟩
  intro i hi
  rw [Array.size_replicate] at hi
  have hg : (Array.replicate (Sui.Store.nextPow2 cap) 0)[i]! =
      (Array.replicate (Sui.Store.nextPow2 cap) 0)[i]'(by rw [Array.size_replicate]; exact hi) :=
    getElem!_pos _ _ (by rw [Array.size_replicate]; exact hi)
  change (Array.replicate (Sui.Store.nextPow2 cap) 0)[i]! = 0
  rw [hg, Array.getElem_replicate]

theorem ownedTable_markDead_noop_bad_size (t : OwnedTable) (id : ByteArray)
    (h : id.size ≠ 32) :
    t.markDead id = t := by
  unfold OwnedTable.markDead
  simp [h]

private theorem markDead_list_preserves (t : OwnedTable) (id : ByteArray) (mask : UInt64)
    (l : List Nat) (slot : Nat) :
    let r := (forIn (m := Id) l ((none : Option OwnedTable), slot) (fun _ st =>
      let s := t.slots[st.2]!
      if (s == 0) = true then ForInStep.done (some t, st.2)
      else
        let idx := s - 1
        let cur := t.entries[idx]!
        if Fast.sameAt cur.id 0 id 0 32 = true then
          ForInStep.done (some ⟨t.slots, t.entries.set! idx { cur with alive := false }⟩, st.2)
        else
          ForInStep.yield (none, ((st.2.toUInt64 + 1) &&& mask).toNat))).1
    ∀ res, r = some res → res.slots = t.slots ∧ res.entries.size = t.entries.size := by
  induction l generalizing slot with
  | nil => simp only [List.forIn_nil, Pure.pure]; intro res h; cases h
  | cons x xs ih =>
    simp only [List.forIn_cons, Bind.bind]
    by_cases hs : (t.slots[slot]! == 0) = true
    · simp only [hs, ↓reduceIte, Pure.pure]
      intro res h; cases h; exact ⟨rfl, rfl⟩
    · have hsF : (t.slots[slot]! == 0) = false := Bool.eq_false_iff.mpr hs
      simp only [hsF, Bool.false_eq_true, ↓reduceIte]
      by_cases hsame : Fast.sameAt t.entries[t.slots[slot]! - 1]!.id 0 id 0 32 = true
      · simp only [hsame, ↓reduceIte, Pure.pure]
        intro res h; cases h
        exact ⟨rfl, Array.size_setIfInBounds⟩
      · have hsameF : Fast.sameAt t.entries[t.slots[slot]! - 1]!.id 0 id 0 32 = false :=
          Bool.eq_false_iff.mpr hsame
        simp only [hsameF, Bool.false_eq_true, ↓reduceIte]
        exact ih ((slot.toUInt64 + 1) &&& mask).toNat

theorem ownedTable_markDead_preserves_structure (t : OwnedTable) (id : ByteArray) :
    (t.markDead id).slots = t.slots ∧ (t.markDead id).entries.size = t.entries.size := by
  by_cases hsz : id.size ≠ 32
  · rw [ownedTable_markDead_noop_bad_size t id hsz]; exact ⟨rfl, rfl⟩
  · have h32 : id.size = 32 := Classical.byContradiction hsz
    unfold OwnedTable.markDead
    simp only [Id.run, Pure.pure, Bind.bind, h32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero_step]
    rw [break_match_eq]
    have hinv := markDead_list_preserves t id ((t.slots.size - 1).toUInt64)
      (List.range' 0 t.slots.size 1) ((Sui.Store.hashId id &&& (t.slots.size - 1).toUInt64).toNat)
    generalize hres : (forIn (m := Id) (List.range' 0 t.slots.size 1)
      ((none : Option OwnedTable), (Sui.Store.hashId id &&& (t.slots.size - 1).toUInt64).toNat) _) = r at hinv ⊢
    cases r with
    | mk fst snd =>
      dsimp only at hinv ⊢
      cases fst with
      | none => exact ⟨rfl, rfl⟩
      | some res => exact hinv res rfl

theorem suiHeaders_spec (srv : RpcServer) :
    (srv.hasCheckpoint = false →
      suiHeaders srv = #[
        ⟨"x-sui-chain-id", srv.chainIdB58⟩,
        ⟨"x-sui-chain", srv.chainName⟩,
        ⟨"server", srv.serverName⟩
      ]) ∧
    (srv.hasCheckpoint = true →
      suiHeaders srv = #[
        ⟨"x-sui-chain-id", srv.chainIdB58⟩,
        ⟨"x-sui-chain", srv.chainName⟩,
        ⟨"x-sui-epoch", toString srv.latestEpoch⟩,
        ⟨"x-sui-checkpoint-height", toString srv.latestSeq⟩,
        ⟨"x-sui-timestamp-ms", toString srv.latestTimestampMs⟩,
        ⟨"x-sui-timestamp", formatTimestampUtc srv.latestTimestampMs⟩,
        ⟨"x-sui-lowest-available-checkpoint", toString srv.lowestSeq⟩,
        ⟨"x-sui-lowest-available-checkpoint-objects", toString srv.lowestSeq⟩,
        ⟨"server", srv.serverName⟩
      ]) ∧
    (suiHeaders srv).size = if srv.hasCheckpoint then 9 else 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; unfold suiHeaders; simp [h]
  · intro h; unfold suiHeaders; simp [h]
  · unfold suiHeaders; cases srv.hasCheckpoint <;> rfl

theorem defaultObjectOptions_all_false :
    defaultObjectOptions.showType = false ∧
    defaultObjectOptions.showOwner = false ∧
    defaultObjectOptions.showPrevTx = false ∧
    defaultObjectOptions.showDisplay = false ∧
    defaultObjectOptions.showContent = false ∧
    defaultObjectOptions.showBcs = false ∧
    defaultObjectOptions.showStorageRebate = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pollExternalDiskUpdates_inMemory_noop (srv : RpcServer)
    (hmem : srv.store.onDisk = false) :
    pollExternalDiskUpdates srv = pure (#[], srv) := by
  unfold pollExternalDiskUpdates
  simp [hmem]

theorem ingestCheckpoint_rejects_invalid_blob (srv : RpcServer) (blob : ByteArray) :
    ((Sui.index blob).err ≠ 0 → ingestCheckpoint srv blob = pure (false, 0, srv)) ∧
    ((Sui.index blob).err = 0 →
      (Sui.Summary.parse blob (Sui.index blob).idx.summary).ok = false →
      ingestCheckpoint srv blob = pure (false, 0, srv)) := by
  constructor
  · intro herr; unfold ingestCheckpoint; simp [herr]
  · intro hok hsm; unfold ingestCheckpoint; simp [hok, hsm]

theorem simulateTxData_rejects_invalid_bcs (srv : RpcServer) (txRaw : ByteArray)
    (hbad : Sui.Exec.parseTxData txRaw = none) :
    simulateTxData srv txRaw =
      pure ⟨false, "failed to decode BCS TransactionData", txRaw, ByteArray.empty, none, #[], #[],
        .success, Sui.Exec.GasCostSummary.zero, srv.referenceGasPrice⟩ := by
  unfold simulateTxData
  rw [hbad]
  rfl

theorem renderSubscribeCheckpoint_missing_none (srv : RpcServer) (seq : UInt64) (m : Mask)
    (hnone : Sui.Store.getCheckpoint srv.store seq = pure none) :
    renderSubscribeCheckpoint srv seq m = pure none := by
  unfold renderSubscribeCheckpoint
  rw [hnone]
  rfl

-- ============================================================================
-- Section 5: Sui gRPC v2 Routing & Status Invariants (Sui.RpcServer)
-- ============================================================================

/-- All 13 `sui.rpc.v2.*` gRPC method paths served by `Sui.RpcServer.handleGrpc`. -/
def allGrpcV2Paths : List String := [
  "/sui.rpc.v2.LedgerService/GetServiceInfo",
  "/sui.rpc.v2.LedgerService/GetObject",
  "/sui.rpc.v2.LedgerService/BatchGetObjects",
  "/sui.rpc.v2.LedgerService/GetTransaction",
  "/sui.rpc.v2.LedgerService/BatchGetTransactions",
  "/sui.rpc.v2.LedgerService/GetCheckpoint",
  "/sui.rpc.v2.LedgerService/GetEpoch",
  "/sui.rpc.v2.StateService/ListOwnedObjects",
  "/sui.rpc.v2.StateService/GetBalance",
  "/sui.rpc.v2.StateService/ListBalances",
  "/sui.rpc.v2.StateService/GetCoinInfo",
  "/sui.rpc.v2.TransactionExecutionService/SimulateTransaction",
  "/sui.rpc.v2.SubscriptionService/SubscribeCheckpoints"
]

theorem grpcStatusCodes_distinct :
    grpcStatusOk = 0 ∧
    grpcStatusCancelled = 1 ∧
    grpcStatusUnknown = 2 ∧
    grpcStatusInvalidArgument = 3 ∧
    grpcStatusNotFound = 5 ∧
    grpcStatusUnimplemented = 12 ∧
    grpcStatusInternal = 13 ∧
    grpcStatusUnavailable = 14 ∧
    List.Pairwise (· ≠ ·)
      [grpcStatusOk, grpcStatusCancelled, grpcStatusUnknown, grpcStatusInvalidArgument,
       grpcStatusNotFound, grpcStatusUnimplemented, grpcStatusInternal, grpcStatusUnavailable] := by
  decide

private theorem isKnownGrpcService_true_of (p : String)
    (h :
      (let a := p.toUTF8; let b := "/sui.rpc.v2.LedgerService/".toUTF8
       a.size ≥ b.size ∧ ∀ i ∈ List.range' 0 b.size 1, a[i]! = b[i]!) ∨
      (let a := p.toUTF8; let b := "/sui.rpc.v2.StateService/".toUTF8
       a.size ≥ b.size ∧ ∀ i ∈ List.range' 0 b.size 1, a[i]! = b[i]!) ∨
      (let a := p.toUTF8; let b := "/sui.rpc.v2.TransactionExecutionService/".toUTF8
       a.size ≥ b.size ∧ ∀ i ∈ List.range' 0 b.size 1, a[i]! = b[i]!) ∨
      (let a := p.toUTF8; let b := "/sui.rpc.v2.SubscriptionService/".toUTF8
       a.size ≥ b.size ∧ ∀ i ∈ List.range' 0 b.size 1, a[i]! = b[i]!)) :
    isKnownGrpcService p = true := by
  have hstarts : ∀ s pfx : String,
      s.toUTF8.size ≥ pfx.toUTF8.size →
      (∀ i ∈ List.range' 0 pfx.toUTF8.size 1, s.toUTF8[i]! = pfx.toUTF8[i]!) →
      startsWithStr s pfx = true := by
    intro s pfx hsz hall
    unfold startsWithStr Fast.sameAt
    have hnot : ¬ (0 + pfx.toUTF8.size > s.toUTF8.size || 0 + pfx.toUTF8.size > pfx.toUTF8.size) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have hnotF : (0 + pfx.toUTF8.size > s.toUTF8.size || 0 + pfx.toUTF8.size > pfx.toUTF8.size) = false :=
      Bool.eq_false_iff.mpr hnot
    simp only [Id.run, Pure.pure, Bind.bind, hsz, decide_true, Bool.true_and, hnotF,
      Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero_step]
    have hloop : ∀ l : List Nat, (∀ i ∈ l, s.toUTF8[i]! = pfx.toUTF8[i]!) →
        forIn (m := Id) l ((none : Option Bool), ()) (fun i _ =>
          if (s.toUTF8[0 + i]! != pfx.toUTF8[0 + i]!) = true then ForInStep.done (some false, ())
          else ForInStep.yield (none, ())) = (none, ()) := by
      intro l hl
      induction l with
      | nil => simp [List.forIn_nil, Pure.pure]
      | cons x xs ih =>
        have hx : s.toUTF8[0 + x]! = pfx.toUTF8[0 + x]! := by
          simpa using hl x (List.mem_cons_self ..)
        simp only [List.forIn_cons, Bind.bind]
        have hne : (s.toUTF8[0 + x]! != pfx.toUTF8[0 + x]!) = false := by
          rw [hx]; exact bne_self_eq_false _
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun i hi => hl i (List.mem_cons_of_mem x hi))
    rw [hloop _ hall]
  unfold isKnownGrpcService
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hstarts _ _ h1 h2]; rfl
  · rw [hstarts _ _ h1 h2]; simp
  · rw [hstarts _ _ h1 h2]; simp
  · rw [hstarts _ _ h1 h2]; simp

theorem grpc_all_13_paths_distinct_and_known :
    allGrpcV2Paths.length = 13 ∧
    List.Pairwise (· ≠ ·) allGrpcV2Paths ∧
    (∀ p ∈ allGrpcV2Paths, isKnownGrpcService p = true) ∧
    isKnownGrpcService "" = false ∧
    isKnownGrpcService "/" = false ∧
    isKnownGrpcService "/sui.rpc.v1.LedgerService/GetServiceInfo" = false ∧
    isKnownGrpcService "/unknown/Method" = false := by
  refine ⟨by decide, by decide, ?_, rfl, rfl, ?_, rfl⟩
  · intro p hp
    unfold allGrpcV2Paths at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isKnownGrpcService_true_of _ (Or.inl (by decide))
    · exact isKnownGrpcService_true_of _ (Or.inl (by decide))
    · exact isKnownGrpcService_true_of _ (Or.inl (by decide))
    · exact isKnownGrpcService_true_of _ (Or.inl (by decide))
    · exact isKnownGrpcService_true_of _ (Or.inl (by decide))
    · exact isKnownGrpcService_true_of _ (Or.inl (by decide))
    · exact isKnownGrpcService_true_of _ (Or.inl (by decide))
    · exact isKnownGrpcService_true_of _ (Or.inr (Or.inl (by decide)))
    · exact isKnownGrpcService_true_of _ (Or.inr (Or.inl (by decide)))
    · exact isKnownGrpcService_true_of _ (Or.inr (Or.inl (by decide)))
    · exact isKnownGrpcService_true_of _ (Or.inr (Or.inl (by decide)))
    · exact isKnownGrpcService_true_of _ (Or.inr (Or.inr (Or.inl (by decide))))
    · exact isKnownGrpcService_true_of _ (Or.inr (Or.inr (Or.inr (by decide))))
  · unfold isKnownGrpcService startsWithStr Fast.sameAt
    simp only [Id.run, Pure.pure, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      range_size_zero_step]
    decide

theorem handleGrpc_getServiceInfo_spec (srv : RpcServer) (reqProto : ByteArray) :
    handleGrpc srv "/sui.rpc.v2.LedgerService/GetServiceInfo" reqProto =
      pure ⟨grpcStatusOk, "",
        pbString 1 srv.chainIdB58 ++
        pbString 2 srv.chainName ++
        pbVarint 3 srv.latestEpoch ++
        pbVarint 4 srv.latestSeq ++
        (if srv.hasCheckpoint then pbTimestamp 5 srv.latestTimestampMs else ByteArray.empty) ++
        pbVarint 6 srv.lowestSeq ++
        pbVarint 7 srv.lowestSeq ++
        pbString 8 srv.serverName,
        false, Mask.all⟩ := by
  unfold handleGrpc
  rfl

theorem handleGrpc_unknown_unimplemented (srv : RpcServer) (path : String) (reqProto : ByteArray)
    (hnot : path ∉ allGrpcV2Paths) :
    handleGrpc srv path reqProto =
      pure ⟨grpcStatusUnimplemented, s!"unimplemented method: {path}",
        ByteArray.empty, false, Mask.all⟩ := by
  have hmem : ∀ p ∈ allGrpcV2Paths, path ≠ p := fun p hp heq => hnot (heq ▸ hp)
  have h1  : path ≠ "/sui.rpc.v2.LedgerService/GetServiceInfo" := hmem _ (by decide)
  have h2  : path ≠ "/sui.rpc.v2.LedgerService/GetObject" := hmem _ (by decide)
  have h3  : path ≠ "/sui.rpc.v2.LedgerService/BatchGetObjects" := hmem _ (by decide)
  have h4  : path ≠ "/sui.rpc.v2.LedgerService/GetTransaction" := hmem _ (by decide)
  have h5  : path ≠ "/sui.rpc.v2.LedgerService/BatchGetTransactions" := hmem _ (by decide)
  have h6  : path ≠ "/sui.rpc.v2.LedgerService/GetCheckpoint" := hmem _ (by decide)
  have h7  : path ≠ "/sui.rpc.v2.LedgerService/GetEpoch" := hmem _ (by decide)
  have h8  : path ≠ "/sui.rpc.v2.StateService/ListOwnedObjects" := hmem _ (by decide)
  have h9  : path ≠ "/sui.rpc.v2.StateService/GetBalance" := hmem _ (by decide)
  have h10 : path ≠ "/sui.rpc.v2.StateService/ListBalances" := hmem _ (by decide)
  have h11 : path ≠ "/sui.rpc.v2.StateService/GetCoinInfo" := hmem _ (by decide)
  have h12 : path ≠ "/sui.rpc.v2.TransactionExecutionService/SimulateTransaction" := hmem _ (by decide)
  have h13 : path ≠ "/sui.rpc.v2.SubscriptionService/SubscribeCheckpoints" := hmem _ (by decide)
  unfold handleGrpc
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  rfl

-- ============================================================================
-- Section 6: JSON-RPC 2.0 Framing, ID Preservation & 15-Method Dispatch
-- ============================================================================

/-- All 15 Sui JSON-RPC 2.0 method names supported by `Sui.RpcServer.handleJsonRpc`. -/
def allJsonRpcMethods : List String := [
  "sui_getChainIdentifier",
  "sui_getLatestCheckpointSequenceNumber",
  "sui_getTotalTransactionNumbers",
  "sui_getCheckpoint",
  "sui_getCheckpoints",
  "sui_getObject",
  "sui_multiGetObjects",
  "sui_getTransactionBlock",
  "suix_getReferenceGasPrice",
  "suix_getBalance",
  "suix_getAllBalances",
  "suix_getCoins",
  "suix_getOwnedObjects",
  "sui_dryRunTransactionBlock",
  "rpc.discover"
]

theorem jsonRpc_all_15_methods_distinct :
    allJsonRpcMethods.length = 15 ∧
    List.Pairwise (· ≠ ·) allJsonRpcMethods := by
  decide

theorem handleJsonRpc_parse_error (srv : RpcServer) (body : ByteArray)
    (h : jsonParseRoot body = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32700,\"message\":\"Parse error\"},\"id\":null}").toUTF8 := by
  unfold handleJsonRpc
  rw [h]
  rfl

theorem handleJsonRpc_empty_batch_invalid_request (srv : RpcServer) (body : ByteArray) (root : JsonSpan)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 91)
    (hempty : jsonArrayElems body root = #[]) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32600,\"message\":\"Invalid Request: empty batch\"},\"id\":null}").toUTF8 := by
  unfold handleJsonRpc
  rw [hroot]; dsimp only
  rw [hkind]
  simp only [beq_self_eq_true, ↓reduceIte, hempty]
  rfl

theorem handleJsonRpc_non_object_invalid_request (srv : RpcServer) (body : ByteArray) (root : JsonSpan)
    (hroot : jsonParseRoot body = some root)
    (hneArr : jsonKind body root ≠ 91)
    (hneObj : jsonKind body root ≠ 123) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32600,\"message\":\"Invalid Request\"},\"id\":null}").toUTF8 := by
  unfold handleJsonRpc
  rw [hroot]; dsimp only
  have h1 : (jsonKind body root == 91) = false := beq_false_of_ne hneArr
  rw [h1, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  have h2 : (jsonKind body root != 123) = true := bne_iff_ne.mpr hneObj
  generalize hk : (jsonKind body root != 123) = b at h2 ⊢
  subst h2
  rfl

theorem handleJsonRpc_missing_method_preserves_id (srv : RpcServer) (body : ByteArray)
    (root idSp : JsonSpan)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp)
    (hm : jsonObjField body root "method" = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32600,\"message\":\"Invalid Request: missing method\"},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  unfold handleJsonRpc
  rw [hroot]; dsimp only
  rw [hkind]
  have hne : ((123 : UInt8) == 91) = false := rfl
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]
  simp only [hid, hm]
  rfl

theorem handleJsonRpc_method_not_found_preserves_id (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan) (method : String)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp)
    (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some method)
    (hneEmpty : method ≠ "")
    (hnot : method ∉ allJsonRpcMethods) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32601,\"message\":" ++
        Json.quote s!"Method not found: {method}" ++ "},\"id\":" ++ jsonRaw body idSp ++ "}").toUTF8 := by
  have hmem : ∀ p ∈ allJsonRpcMethods, method ≠ p := fun p hp heq => hnot (heq ▸ hp)
  have h1  : method ≠ "sui_getChainIdentifier" := hmem _ (by decide)
  have h2  : method ≠ "sui_getLatestCheckpointSequenceNumber" := hmem _ (by decide)
  have h3  : method ≠ "sui_getTotalTransactionNumbers" := hmem _ (by decide)
  have h4  : method ≠ "sui_getCheckpoint" := hmem _ (by decide)
  have h5  : method ≠ "sui_getCheckpoints" := hmem _ (by decide)
  have h6  : method ≠ "sui_getObject" := hmem _ (by decide)
  have h7  : method ≠ "sui_multiGetObjects" := hmem _ (by decide)
  have h8  : method ≠ "sui_getTransactionBlock" := hmem _ (by decide)
  have h9  : method ≠ "suix_getReferenceGasPrice" := hmem _ (by decide)
  have h10 : method ≠ "suix_getBalance" := hmem _ (by decide)
  have h11 : method ≠ "suix_getAllBalances" := hmem _ (by decide)
  have h12 : method ≠ "suix_getCoins" := hmem _ (by decide)
  have h13 : method ≠ "suix_getOwnedObjects" := hmem _ (by decide)
  have h14 : method ≠ "sui_dryRunTransactionBlock" := hmem _ (by decide)
  have h15 : method ≠ "rpc.discover" := hmem _ (by decide)
  unfold handleJsonRpc
  rw [hroot]; dsimp only
  rw [hkind]
  have hne : ((123 : UInt8) == 91) = false := rfl
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]
  simp only [hid, hm, hmstr, beq_iff_eq, hneEmpty, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, ↓reduceIte]
  rfl

/-- Canonical OpenRPC 1.2.6 discovery document containing all 15 registered Sui JSON-RPC methods. -/
def expectedOpenRpcDiscover : String :=
  "{\"openrpc\":\"1.2.6\",\"info\":{\"title\":\"Sui JSON-RPC (leansui)\",\"version\":\"0.3.0\"},\"methods\":[" ++
  "{\"name\":\"sui_getChainIdentifier\"}," ++
  "{\"name\":\"sui_getLatestCheckpointSequenceNumber\"}," ++
  "{\"name\":\"sui_getTotalTransactionNumbers\"}," ++
  "{\"name\":\"sui_getCheckpoint\"}," ++
  "{\"name\":\"sui_getCheckpoints\"}," ++
  "{\"name\":\"sui_getObject\"}," ++
  "{\"name\":\"sui_multiGetObjects\"}," ++
  "{\"name\":\"sui_getTransactionBlock\"}," ++
  "{\"name\":\"suix_getReferenceGasPrice\"}," ++
  "{\"name\":\"suix_getBalance\"}," ++
  "{\"name\":\"suix_getAllBalances\"}," ++
  "{\"name\":\"suix_getCoins\"}," ++
  "{\"name\":\"suix_getOwnedObjects\"}," ++
  "{\"name\":\"sui_dryRunTransactionBlock\"}," ++
  "{\"name\":\"rpc.discover\"}]}"

theorem handleJsonRpc_getChainIdentifier (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp)
    (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_getChainIdentifier") :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"result\":" ++ Json.quote srv.chainIdHex ++
        ",\"id\":" ++ jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr]; rfl

theorem handleJsonRpc_getLatestCheckpointSequenceNumber (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp)
    (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_getLatestCheckpointSequenceNumber") :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"result\":" ++ Json.quote (toString srv.latestSeq) ++
        ",\"id\":" ++ jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr]; rfl

theorem handleJsonRpc_getTotalTransactionNumbers (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp)
    (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_getTotalTransactionNumbers") :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"result\":" ++ Json.quote (toString srv.totalNetworkTxs) ++
        ",\"id\":" ++ jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr]; rfl

theorem handleJsonRpc_getReferenceGasPrice (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp)
    (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "suix_getReferenceGasPrice") :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"result\":" ++ Json.quote (toString srv.referenceGasPrice) ++
        ",\"id\":" ++ jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr]; rfl

theorem handleJsonRpc_rpcDiscover (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp)
    (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "rpc.discover") :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"result\":" ++ expectedOpenRpcDiscover ++
        ",\"id\":" ++ jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr]; rfl

theorem handleJsonRpc_getCheckpoint_missing_param (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root) (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp) (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_getCheckpoint") (hp : jsonObjField body root "params" = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32602,\"message\":\"missing checkpoint id parameter\"},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr, hp]; rfl

theorem handleJsonRpc_getObject_missing_param (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root) (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp) (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_getObject") (hp : jsonObjField body root "params" = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32602,\"message\":\"missing objectId parameter\"},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr, hp]; rfl

theorem handleJsonRpc_multiGetObjects_missing_param (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root) (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp) (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_multiGetObjects") (hp : jsonObjField body root "params" = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32602,\"message\":\"expected array of objectIds\"},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr, hp]; rfl

theorem handleJsonRpc_getTransactionBlock_missing_param (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root) (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp) (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_getTransactionBlock") (hp : jsonObjField body root "params" = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32602,\"message\":\"missing transaction digest\"},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr, hp]; rfl

theorem handleJsonRpc_getBalance_missing_param (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root) (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp) (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "suix_getBalance") (hp : jsonObjField body root "params" = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32602,\"message\":\"missing owner address\"},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr, hp]; rfl

theorem handleJsonRpc_getAllBalances_missing_param (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root) (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp) (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "suix_getAllBalances") (hp : jsonObjField body root "params" = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32602,\"message\":\"missing owner address\"},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr, hp]; rfl

theorem handleJsonRpc_getCoins_missing_param (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root) (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp) (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "suix_getCoins") (hp : jsonObjField body root "params" = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32602,\"message\":\"missing owner address\"},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr, hp]; rfl

theorem handleJsonRpc_getOwnedObjects_missing_param (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root) (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp) (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "suix_getOwnedObjects") (hp : jsonObjField body root "params" = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32602,\"message\":\"missing owner address\"},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr, hp]; rfl

theorem handleJsonRpc_dryRun_missing_param (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root) (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp) (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_dryRunTransactionBlock") (hp : jsonObjField body root "params" = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32602,\"message\":\"missing base64 tx_bytes parameter\"},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc; rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]; simp only [hid, hm, hmstr, hp]; rfl

theorem handleJsonRpc_getTransactionBlock_not_found_server_error (srv : RpcServer) (body : ByteArray)
    (root idSp mSp pSp p0 : JsonSpan) (digStr : String) (dig : ByteArray)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp)
    (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_getTransactionBlock")
    (hp : jsonObjField body root "params" = some pSp)
    (hpkind : jsonKind body pSp = 91)
    (hpelems : jsonArrayElems body pSp = #[p0])
    (hdstr : jsonAsString body p0 = some digStr)
    (hdig : parseDigest32 digStr = some dig)
    (hmiss : srv.txLocs.find dig = none) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"error\":{\"code\":-32000,\"message\":" ++
        Json.quote s!"Could not find the referenced transaction [{digStr}]." ++
        "},\"id\":" ++ jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  unfold handleJsonRpc
  rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]
  simp only [hid, hm, hmstr, hp, hpkind, hpelems]
  have hget : (#[p0])[0]! = p0 := rfl
  simp only [beq_self_eq_true, ↓reduceIte, hget, hdstr, hdig, hmiss]
  rfl

theorem handleJsonRpc_getCheckpoints_empty_pagination (srv : RpcServer) (body : ByteArray)
    (root idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 123)
    (hid : jsonObjField body root "id" = some idSp)
    (hm : jsonObjField body root "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_getCheckpoints")
    (hp : jsonObjField body root "params" = none)
    (hempty : srv.cpSeqs = #[]) :
    handleJsonRpc srv body =
      pure ("{\"jsonrpc\":\"2.0\",\"result\":{\"data\":[],\"nextCursor\":null,\"hasNextPage\":false},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
  have hne : ((123 : UInt8) == 91) = false := rfl
  have h0 : (0 - 0 + 1 - 1) / 1 = 0 := rfl
  unfold handleJsonRpc
  rw [hroot]; dsimp only; rw [hkind]
  rw [hne, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  conv => lhs; arg 1; whnf
  rw [hkind]
  simp only [hid, hm, hmstr, hp, hempty,
    Array.size_empty, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    h0, List.range', List.forIn_nil]
  conv => lhs; arg 1; arg 1; dsimp only
  simp only [beq_self_eq_true, show ("sui_getCheckpoints" == "") = false by decide,
    show ("sui_getCheckpoints" == "sui_getChainIdentifier") = false by decide,
    show ("sui_getCheckpoints" == "sui_getLatestCheckpointSequenceNumber") = false by decide,
    show ("sui_getCheckpoints" == "sui_getTotalTransactionNumbers") = false by decide,
    show ("sui_getCheckpoints" == "suix_getReferenceGasPrice") = false by decide,
    show ("sui_getCheckpoints" == "rpc.discover") = false by decide,
    show ("sui_getCheckpoints" == "sui_getCheckpoint") = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  simp only [show (decide (0 ≥ 3)) = false by decide, show (decide (0 ≥ 2)) = false by decide,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    io_pure_bind, Array.size_empty,
    show min (0 : Nat) 50 = 0 by decide, h0, List.range', List.forIn_nil]
  let emptyArrJson : String := Id.run do
    let mut out := "["
    let items : Array String := Array.emptyWithCapacity 0
    for i in [0:items.size] do
      if i > 0 then out := out ++ ","
      out := out ++ items[i]!
    return out ++ "]"
  have hstep :
      (do
        let resp ← (pure ("{\"jsonrpc\":\"2.0\",\"result\":" ++
          ((("{\"data\":" ++ emptyArrJson ++ ",\"nextCursor\":" ++ "null") ++
            ",\"hasNextPage\":" ++ "false") ++ "}") ++
          ",\"id\":" ++ jsonRaw body idSp ++ "}") : IO String)
        pure resp.toUTF8) =
      pure ("{\"jsonrpc\":\"2.0\",\"result\":{\"data\":[],\"nextCursor\":null,\"hasNextPage\":false},\"id\":" ++
        jsonRaw body idSp ++ "}").toUTF8 := by
    rw [io_pure_bind]
    have hemptyJson : emptyArrJson = "[]" := by
      dsimp only [emptyArrJson]
      simp [Std.Legacy.Range.forIn_eq_forIn_range']
    rw [hemptyJson]
    rfl
  exact hstep

theorem handleJsonRpc_single_batch_framing (srv : RpcServer) (body : ByteArray)
    (root reqSp idSp mSp : JsonSpan)
    (hroot : jsonParseRoot body = some root)
    (hkind : jsonKind body root = 91)
    (helems : jsonArrayElems body root = #[reqSp])
    (hreqKind : jsonKind body reqSp = 123)
    (hid : jsonObjField body reqSp "id" = some idSp)
    (hm : jsonObjField body reqSp "method" = some mSp)
    (hmstr : jsonAsString body mSp = some "sui_getChainIdentifier") :
    handleJsonRpc srv body =
      pure ("[" ++ ("{\"jsonrpc\":\"2.0\",\"result\":" ++ Json.quote srv.chainIdHex ++
        ",\"id\":" ++ jsonRaw body idSp ++ "}") ++ "]").toUTF8 := by
  have h1 : (1 - 0 + 1 - 1) / 1 = 1 := rfl
  unfold handleJsonRpc
  rw [hroot]; dsimp only; rw [hkind]
  simp only [beq_self_eq_true, ↓reduceIte, helems, Array.size_singleton,
    show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, h1,
    List.range', List.forIn_cons, List.forIn_nil]
  have hget : (#[reqSp])[0]! = reqSp := rfl
  rw [hget]
  conv => lhs; arg 1; arg 1; arg 1; whnf
  rw [hreqKind]
  simp only [hid, hm, hmstr]
  let respStr := "{\"jsonrpc\":\"2.0\",\"result\":" ++ Json.quote srv.chainIdHex ++
    ",\"id\":" ++ jsonRaw body idSp ++ "}"
  conv => lhs; arg 1; arg 1; arg 1; change (pure respStr : IO String)
  simp only [io_pure_bind]
  let singleArrJson : String := Id.run do
    let mut out := "["
    let items : Array String := (Array.emptyWithCapacity 1).push respStr
    for i in [0:items.size] do
      if i > 0 then out := out ++ ","
      out := out ++ items[i]!
    return out ++ "]"
  change (pure singleArrJson.toUTF8 : IO ByteArray) = pure ("[" ++ respStr ++ "]").toUTF8
  have hsingle : singleArrJson = "[" ++ respStr ++ "]" := by
    dsimp only [singleArrJson]
    simp [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [hsingle]

-- ============================================================================
-- Section 6: Sui 1.85.1 `/health?threshold_seconds=N&max_history_lag_seconds=M`
-- ============================================================================

/-- `evalHealth` returns `false` whenever no checkpoint is committed or the live-object
index is not caught up. -/
theorem evalHealth_requires_checkpoint_and_index (tipTs nowMs : UInt64)
    (liveReady : Bool) (liveTs allTs : Option UInt64) (q : HealthQuery) :
    evalHealth false tipTs nowMs true liveReady liveTs allTs q = false ∧
    evalHealth true tipTs nowMs false liveReady liveTs allTs q = false := by
  constructor
  · unfold evalHealth; rfl
  · unfold evalHealth
    dsimp only
    cases q.thresholdSeconds with
    | none => simp
    | some t =>
      by_cases h : (if nowMs ≥ tipTs then nowMs - tipTs else 0) ≤ t * 1000
      · simp [h]
      · simp [h]

/-- **Protocol 144 / Sui 1.85.1 `max_history_lag_seconds` Soundness:**
whenever `q.maxHistoryLagSeconds = some maxLag` and `evalHealth` returns `true`, the live
index MUST be ready, BOTH live and history watermark timestamps MUST be present and nonzero,
and `liveTs -| allTs ≤ maxLag * 1000`. -/
theorem evalHealth_maxHistoryLag_sound (hasCp : Bool) (tipTs nowMs : UInt64)
    (indexCaughtUp liveReady : Bool) (liveTs allTs : Option UInt64) (q : HealthQuery)
    (maxLag : UInt64) (hq : q.maxHistoryLagSeconds = some maxLag)
    (hok : evalHealth hasCp tipTs nowMs indexCaughtUp liveReady liveTs allTs q = true) :
    hasCp = true ∧
    indexCaughtUp = true ∧
    liveReady = true ∧
    ∃ lt at_, liveTs = some lt ∧ allTs = some at_ ∧ lt ≠ 0 ∧ at_ ≠ 0 ∧
      (if lt ≥ at_ then lt - at_ else 0) ≤ maxLag * 1000 := by
  cases hasCp <;> cases indexCaughtUp <;> cases liveReady <;> cases liveTs <;> cases allTs <;>
    simp [evalHealth, hq] at hok
  exact ⟨rfl, rfl, rfl, _, _, rfl, rfl, hok.2.1.1, hok.2.1.2, hok.2.2⟩

/-- `parseHealthQuery` parses both `threshold_seconds` and `max_history_lag_seconds` accurately. -/
theorem parseHealthQuery_exact :
    let q1 := parseHealthQuery "threshold_seconds=10&max_history_lag_seconds=30"
    let q2 := parseHealthQuery "max_history_lag_seconds=45"
    let q3 := parseHealthQuery ""
    q1.thresholdSeconds = some 10 ∧ q1.maxHistoryLagSeconds = some 30 ∧
    q2.thresholdSeconds = none ∧ q2.maxHistoryLagSeconds = some 45 ∧
    q3.thresholdSeconds = none ∧ q3.maxHistoryLagSeconds = none := by
  decide +kernel

end Proofs.SuiExec.Rpc
