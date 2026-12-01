import Proofs.Prelude
import Proofs.CryptoSym.Aead
import Proofs.CryptoSym.Hashes
import Net.Tls13Server
import Sui.FullnodeConfig
import Sui.RpcDisplay
import Sui.RpcReflection

/-!
# Formal Verification of TLS 1.3 Server, `fullnode.yaml`, Display/SuiNS/VerifySig & gRPC Reflection

100% Lean 4.36.0 kernel-checked proofs covering ALL 4 Workstream D modules:
- `Net.Tls13Server`
- `Sui.FullnodeConfig`
- `Sui.RpcDisplay`
- `Sui.RpcReflection`

Zero `sorry`, zero custom `axiom`, zero `admit`, zero `native_decide`, zero `bv_decide`,
zero `unsafe`, zero `implemented_by`, and zero warnings.

## Verified Security & Protocol Guarantees
1. **Pure-Lean TLS 1.3 Server (`Net.Tls13Server`)**:
   - ALPN negotiation soundness & completeness (`negotiateAlpn s c = some p → p ∈ s ∧ p ∈ c`,
     and `negotiateAlpn s c = none ↔ disjoint`).
   - Cipher suite negotiation soundness (`AES-128-GCM` or `ChaCha20-Poly1305` in both lists).
   - Per-record AEAD nonce sizing (`12` bytes) and strict injectivity
     (`makeNonce iv s1 = makeNonce iv s2 → s1 = s2` for every IV and every 64-bit sequence pair).
   - RFC 8446 §4.4.3 `CertificateVerify` transcript prefix binding
     (`64 × 0x20 || "TLS 1.3, server CertificateVerify\0"`), injectivity, and exact parity with `Net.Tls13`.
   - Full TLS 1.3 encrypted record round-trip (`decryptRecord k (encryptRecord k ct pt).1 = some (ct, pt)`)
     and AEAD tag bit-flip tamper rejection across BOTH `TLS_AES_128_GCM_SHA256` and
     `TLS_CHACHA20_POLY1305_SHA256` (lifted directly from `Proofs.CryptoSym.Aead`).
   - Exact 32-byte key-schedule secret lengths for handshake and application traffic secrets.
2. **Drop-In `fullnode.yaml` Parser & Validator (`Sui.FullnodeConfig`)**:
   - Port validation characterization (`1..65535`) and `parseHostPort` port bounds.
   - Complete `validate` soundness: valid configs guarantee non-empty `dbPath` & `genesisPath`,
     valid ports (`1..65535`) across RPC, metrics, admin, P2P, and HTTPS endpoints,
     no negative retention, and valid `RuntimeSettings`.
   - Unconditional rejection of empty `dbPath`, out-of-range admin ports, negative retention,
     and incomplete TLS cert/key pairs; default preservation and empty-YAML invariance.
3. **Move Display v1/v2, SuiNS & `SignatureVerificationService` (`Sui.RpcDisplay`)**:
   - Parser path-depth and placeholder-count bounds (`parseFieldPath`, `parsePlaceholderExpr`,
     `parseTemplate`).
   - Hard anti-expansion-bomb output length cap for single-template rendering
     (`renderTemplate`) AND aggregate total-output cap across ALL rendered fields (`renderDisplay`).
   - Deterministic 32-byte `deriveDynamicFieldId`, `displayObjectId`, `recordFieldId`, `reverseFieldId`.
   - SuiNS label validation soundness & invalid-label rejection.
   - **Full universal SuiNS normalization idempotence**:
     `∀ s t, normalizeName s = some t → normalizeName t = some t` and
     `(normalizeName s).bind normalizeName = normalizeName s`!
   - Expiration check soundness (`expirationMs ≤ nowMs ↔ isRecordExpired`) and expired non-leaf
     lookup rejection.
   - `verifySignatureRpc` unconditional rejection of invalid intents, empty signatures, and
     invalid scheme flags, plus 32-byte digest sizing and intent domain separation.
4. **gRPC Server Reflection v1/v1alpha (`Sui.RpcReflection`)**:
   - Pairwise distinctness (`Nodup`) of all 7 registered `sui.rpc.v2.*` service names and of all
     services in both `v1` and `v1alpha` reflection registries.
   - `list_services` completeness over all `sui.rpc.v2.*` services and protobuf handler soundness.
   - Universal `file_containing_symbol` lookup soundness, full `sui.rpc.v2.*` resolution,
     unknown-symbol `NOT_FOUND` rejection, and gRPC health service registration invariants.
-/

namespace Proofs.Zui.TlsDisplay

open Tls13Server
open Sui.FullnodeConfig
open Sui.RpcDisplay
open Sui.RpcReflection
open Proofs.CryptoSym.Aead
open Proofs.CryptoSym.Hashes

-- ============================================================================
-- Shared Pure Kernel Helpers
-- ============================================================================

private theorem byteArray_getBang_eq {b : ByteArray} {i : Nat} (h : i < b.size) :
    b[i]! = b[i] := by
  simp [getElem!_pos, h]

private theorem byteArray_ext_getBang (a b : ByteArray)
    (hsz : a.size = b.size) (hget : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact hsz
  · intro i h1 h2
    have h := hget i h1
    rw [byteArray_getBang_eq h1, byteArray_getBang_eq h2] at h
    exact h

private theorem byteArray_getBang_push_lt {b : ByteArray} {x : UInt8} {i : Nat} (h : i < b.size) :
    (b.push x)[i]! = b[i]! := by
  have h1 : i < (b.push x).size := by rw [ByteArray.size_push]; omega
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq h]
  cases b with | mk d =>
  exact Array.getElem_push_lt h

private theorem byteArray_getBang_push_eq {b : ByteArray} {x : UInt8} :
    (b.push x)[b.size]! = x := by
  have h1 : b.size < (b.push x).size := by rw [ByteArray.size_push]; omega
  rw [byteArray_getBang_eq h1]
  cases b with | mk d =>
  change (d.push x)[d.size] = x
  simp

private theorem byteArray_getBang_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq h]
  exact ByteArray.getElem_append_left h

private theorem byteArray_getBang_append_right {a b : ByteArray} {i : Nat} (h : i < b.size) :
    (a ++ b)[a.size + i]! = b[i]! := by
  have h1 : a.size + i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq h]
  rw [ByteArray.getElem_append_right (Nat.le_add_right a.size i)]
  simp

private theorem byteArray_extract_getBang {b : ByteArray} {s e i : Nat}
    (hi : i < e - s) (he : e ≤ b.size) :
    (b.extract s e)[i]! = b[s + i]! := by
  have hsz : i < (b.extract s e).size := by rw [ByteArray.size_extract]; omega
  have hsi : s + i < b.size := by omega
  rw [byteArray_getBang_eq hsz, byteArray_getBang_eq hsi]
  exact ByteArray.getElem_extract (by omega)

private theorem byteArray_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply byteArray_ext_getBang
  · rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i hi
    have hia : i < a.size := by rw [ByteArray.size_extract, ByteArray.size_append] at hi; omega
    rw [byteArray_extract_getBang (by omega) (by rw [ByteArray.size_append]; omega)]
    simp only [Nat.zero_add]
    exact byteArray_getBang_append_left hia

private theorem byteArray_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  apply byteArray_ext_getBang
  · rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i hi
    have hib : i < b.size := by rw [ByteArray.size_extract, ByteArray.size_append] at hi; omega
    rw [byteArray_extract_getBang (by omega) (by rw [ByteArray.size_append]; omega)]
    exact byteArray_getBang_append_right hib

private theorem byteArray_size_setBang (b : ByteArray) (i : Nat) (x : UInt8) :
    (b.set! i x).size = b.size := by
  cases b with | mk d =>
  change (d.setIfInBounds i x).size = d.size
  simp

private theorem byteArray_getBang_setBang_eq {b : ByteArray} {i : Nat} {x : UInt8}
    (hi : i < b.size) : (b.set! i x)[i]! = x := by
  have h1 : i < (b.set! i x).size := by rw [byteArray_size_setBang]; exact hi
  rw [byteArray_getBang_eq h1]
  cases b with | mk d =>
  change i < d.size at hi
  change (d.setIfInBounds i x)[i]'(by simp; exact hi) = x
  simp [Array.setIfInBounds, hi]

private theorem byteArray_getBang_setBang_ne {b : ByteArray} {i j : Nat} {x : UInt8}
    (hj : j < b.size) (hne : i ≠ j) :
    (b.set! i x)[j]! = b[j]! := by
  have h1 : j < (b.set! i x).size := by rw [byteArray_size_setBang]; exact hj
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq hj]
  cases b with | mk d =>
  change j < d.size at hj
  change (d.setIfInBounds i x)[j]'(by simp; exact hj) = d[j]'hj
  by_cases hi : i < d.size
  · simp [Array.setIfInBounds, hi, Array.getElem_set, hne]
  · simp [Array.setIfInBounds, hi]

private theorem byteArray_emptyWithCapacity_eq (n : Nat) :
    ByteArray.emptyWithCapacity n = ByteArray.empty := rfl

private theorem byteArray_size_emptyWithCapacity (n : Nat) :
    (ByteArray.emptyWithCapacity n).size = 0 := rfl

private theorem list_forIn_yield_eq_foldl {α β : Type} (l : List α) (init : β) (step : α → β → β) :
    forIn (m := Id) l init (fun a b => .yield (step a b)) =
      l.foldl (fun b a => step a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simpa [List.forIn_cons, bind, pure] using ih (step x init)

private theorem range_forIn_yield {β : Type} (r : Std.Legacy.Range) (init : β) (step : Nat → β → β) :
    forIn (m := Id) r init (fun i b => .yield (step i b)) =
      (List.range' r.start r.size r.step).foldl (fun b i => step i b) init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_forIn_yield_eq_foldl _ init step

private theorem range_zero_size (n : Nat) : ([0:n] : Std.Legacy.Range).size = n := by
  simp [Std.Legacy.Range.size]

private theorem array_forIn_eq_toList {α β : Type} (arr : Array α) (init : β)
    (f : α → β → Id (ForInStep β)) :
    (forIn (m := Id) arr init f : β) = (forIn (m := Id) arr.toList init f : β) := by
  simp [Array.forIn_toList]

private theorem list_forIn_invariant {α β : Type} (l : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (P : β → Prop)
    (hinit : P init)
    (hstep : ∀ a s, P s → match (f a s : ForInStep β) with | .done s' => P s' | .yield s' => P s') :
    P (forIn (m := Id) l init f : β) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a as ih =>
    rw [List.forIn_cons]
    have hs := hstep a init hinit
    cases hfa : (f a init : ForInStep β) with
    | done s' => rw [hfa] at hs; simpa [hfa, pure, Bind.bind] using hs
    | yield s' => rw [hfa] at hs; simpa [hfa, pure, Bind.bind] using ih s' hs

private theorem range_forIn_invariant {β : Type} (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → Id (ForInStep β)) (P : β → Prop)
    (hinit : P init)
    (hstep : ∀ i s, P s → match (f i s : ForInStep β) with | .done s' => P s' | .yield s' => P s') :
    P (forIn (m := Id) r init f : β) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_forIn_invariant _ init f P hinit hstep

private theorem list_forIn_invariant2 {α β : Type} (l : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (Py Pd : β → Prop)
    (hinit : Py init)
    (hstep : ∀ a s, Py s → match (f a s : ForInStep β) with | .done s' => Pd s' | .yield s' => Py s') :
    Py (forIn (m := Id) l init f : β) ∨ Pd (forIn (m := Id) l init f : β) := by
  have h : ∀ (xs : List α) (st : β), Py st →
      Py (forIn (m := Id) xs st f : β) ∨ Pd (forIn (m := Id) xs st f : β) := by
    intro xs
    induction xs with
    | nil => intro st hst; exact Or.inl hst
    | cons a as ih =>
      intro st hst
      rw [List.forIn_cons]
      have hs := hstep a st hst
      cases hfa : (f a st : ForInStep β) with
      | done s' => rw [hfa] at hs; exact Or.inr (by simpa [hfa, pure, Bind.bind] using hs)
      | yield s' => rw [hfa] at hs; simpa [hfa, pure, Bind.bind] using ih s' hs
  exact h l init hinit

private theorem range_forIn_invariant2 {β : Type} (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → Id (ForInStep β)) (Py Pd : β → Prop)
    (hinit : Py init)
    (hstep : ∀ i s, Py s → match (f i s : ForInStep β) with | .done s' => Pd s' | .yield s' => Py s') :
    Py (forIn (m := Id) r init f : β) ∨ Pd (forIn (m := Id) r init f : β) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_forIn_invariant2 _ init f Py Pd hinit hstep

private theorem isValidUTF8_push_ascii {b : ByteArray} (hb : b.IsValidUTF8) {c : UInt8}
    (hc : c < 0x80) : (b.push c).IsValidUTF8 := by
  have h1 : (Char.ofUInt8 c).utf8Size = 1 := by revert c hc; decide
  have h2 : (Char.ofUInt8 c).toUInt8 = c := by revert c; decide
  rw [← h2]
  exact ByteArray.IsValidUTF8.push hb h1

private theorem isValidUTF8_of_all_ascii (b : ByteArray) (h : ∀ i, i < b.size → b[i]! < 0x80) :
    b.IsValidUTF8 := by
  have hpref : ∀ (k : Nat), k ≤ b.size → (b.extract 0 k).IsValidUTF8 := by
    intro k
    induction k with
    | zero =>
      intro _
      have he : b.extract 0 0 = ByteArray.empty := by
        apply byteArray_ext_getBang <;> simp
      rw [he]; exact ByteArray.isValidUTF8_empty
    | succ k ih =>
      intro hk
      have heq : b.extract 0 (k + 1) = (b.extract 0 k).push b[k]! := by
        apply byteArray_ext_getBang
        · rw [ByteArray.size_push, ByteArray.size_extract, ByteArray.size_extract]; omega
        · intro i hi
          have hi' : i < k + 1 := by rw [ByteArray.size_extract] at hi; omega
          have hszk : (b.extract 0 k).size = k := by rw [ByteArray.size_extract]; omega
          rw [byteArray_extract_getBang (by omega) (by omega)]
          simp only [Nat.zero_add]
          by_cases hilt : i < k
          · rw [byteArray_getBang_push_lt (by omega), byteArray_extract_getBang (by omega) (by omega)]
            simp
          · have : i = k := by omega
            subst this
            have hpe := byteArray_getBang_push_eq (b := b.extract 0 i) (x := b[i]!)
            rw [hszk] at hpe
            exact hpe.symm
      rw [heq]
      exact isValidUTF8_push_ascii (ih (by omega)) (h k (by omega))
  have hall : b.extract 0 b.size = b := by
    apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [byteArray_extract_getBang (by rw [ByteArray.size_extract] at hi; omega) (Nat.le_refl _)]
      simp
  rw [← hall]
  exact hpref b.size (Nat.le_refl _)

private theorem string_toUTF8_fromUTF8_bang {a : ByteArray} (ha : a.IsValidUTF8) :
    (String.fromUTF8! a).toUTF8 = a := by
  simp [String.fromUTF8!, ha, String.toUTF8_eq_toByteArray, String.fromUTF8_eq_ofByteArray]

private theorem loop_unfold {β : Type} (b : β) (f : Unit → β → Id (ForInStep β)) :
    forIn (m := Id) Lean.Loop.mk b f =
      match f () b with
      | .done val => val
      | .yield val => forIn (m := Id) Lean.Loop.mk val f := by
  have h := congrArg Id.run (@Lean.Loop.forIn_eq_of_monadTail Id _ β _ _ Lean.Loop.mk b f)
  change (Lean.Loop.mk.forIn b f).run = _
  rw [h]
  rfl

-- ============================================================================
-- Section 1: `Net.Tls13Server` — ALPN, Cipher Suite, Nonce, CertVerify & AEAD Records
-- ============================================================================

private theorem forIn_exists_bool_eq {α : Type} (l : List α) (p : α → Bool) :
    (forIn (m := Id) l ((none : Option Bool), ()) (fun x _ =>
      if p x = true then .done (some true, ()) else .yield (none, ())) : Option Bool × PUnit).1 =
    if l.any p then some true else none := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.forIn_cons, List.any_cons]
    simp only [pure, Bind.bind]
    by_cases hpa : p a = true
    · simp [hpa]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact ih

/-- Complete characterization of `containsStr`. -/
theorem containsStr_iff (arr : Array String) (target : String) :
    containsStr arr target = true ↔ target ∈ arr.toList := by
  unfold containsStr
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [array_forIn_eq_toList, forIn_exists_bool_eq]
  cases hany : arr.toList.any (fun s => s == target)
  · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
    intro hmem
    have h1 : arr.toList.any (fun s => s == target) = true :=
      List.any_eq_true.mpr ⟨target, hmem, beq_self_eq_true target⟩
    rw [hany] at h1; cases h1
  · simp only [↓reduceIte, true_iff]
    obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp hany
    have : x = target := beq_iff_eq.mp heq
    subst this; exact hx

/-- Complete characterization of `containsNat`. -/
theorem containsNat_iff (arr : Array Nat) (target : Nat) :
    containsNat arr target = true ↔ target ∈ arr.toList := by
  unfold containsNat
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [array_forIn_eq_toList, forIn_exists_bool_eq]
  cases hany : arr.toList.any (fun s => s == target)
  · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
    intro hmem
    have h1 : arr.toList.any (fun s => s == target) = true :=
      List.any_eq_true.mpr ⟨target, hmem, beq_self_eq_true target⟩
    rw [hany] at h1; cases h1
  · simp only [↓reduceIte, true_iff]
    obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp hany
    have : x = target := beq_iff_eq.mp heq
    subst this; exact hx

private theorem forIn_find_option {α : Type} (l : List α) (p : α → Bool) :
    (forIn (m := Id) l ((none : Option (Option α)), ()) (fun x _ =>
        if p x = true then .done (some (some x), ()) else .yield (none, ())) : Option (Option α) × PUnit).1 =
    match l.find? p with
    | some x => some (some x)
    | none => none := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.forIn_cons, List.find?_cons]
    simp only [pure, Bind.bind]
    by_cases hpa : p a = true
    · simp [hpa]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- **ALPN Negotiation Soundness:** Any protocol selected by `negotiateAlpn` is guaranteed to appear
in BOTH the server's offered list AND the client's offered list. -/
theorem negotiateAlpn_sound (serverOffered clientOffered : Array String) (proto : String)
    (h : negotiateAlpn serverOffered clientOffered = some proto) :
    proto ∈ serverOffered.toList ∧ proto ∈ clientOffered.toList := by
  unfold negotiateAlpn at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  rw [array_forIn_eq_toList, forIn_find_option] at h
  cases hf : serverOffered.toList.find? (fun p => containsStr clientOffered p) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.some.injEq] at h
    subst h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    rw [containsStr_iff] at hpred
    exact ⟨hmem, hpred⟩

/-- **ALPN Negotiation Completeness:** `negotiateAlpn` returns `none` if and only if the server's
and client's offered ALPN lists are completely disjoint. -/
theorem negotiateAlpn_none_iff (serverOffered clientOffered : Array String) :
    negotiateAlpn serverOffered clientOffered = none ↔
    ∀ p, p ∈ serverOffered.toList → p ∉ clientOffered.toList := by
  unfold negotiateAlpn
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [array_forIn_eq_toList, forIn_find_option]
  cases hf : serverOffered.toList.find? (fun p => containsStr clientOffered p) with
  | none =>
    simp only [true_iff]
    have hall := List.find?_eq_none.mp hf
    intro p hp hpc
    have h1 := hall p hp
    rw [containsStr_iff] at h1
    exact h1 hpc
  | some p =>
    simp only [reduceCtorEq, false_iff]
    intro hall
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := (containsStr_iff clientOffered p).mp (List.find?_some hf)
    exact hall p hmem hpred

/-- **Cipher Suite Negotiation Soundness:** Any cipher suite negotiated by `negotiateCipherSuite`
is either `TLS_AES_128_GCM_SHA256` or `TLS_CHACHA20_POLY1305_SHA256` and appears in BOTH lists. -/
theorem negotiateCipherSuite_sound (serverPrefs clientSuites : Array Nat) (s : Nat)
    (h : negotiateCipherSuite serverPrefs clientSuites = some s) :
    (s = suiteAes128Gcm ∨ s = suiteChaCha) ∧ s ∈ serverPrefs.toList ∧ s ∈ clientSuites.toList := by
  unfold negotiateCipherSuite at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  rw [array_forIn_eq_toList, forIn_find_option] at h
  cases hf : serverPrefs.toList.find? (fun c => (c == suiteAes128Gcm || c == suiteChaCha) && containsNat clientSuites c) with
  | none => simp [hf] at h
  | some c =>
    simp only [hf, Option.some.injEq] at h
    subst h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, containsNat_iff] at hpred
    exact ⟨hpred.1, hmem, hpred.2⟩

/-- `makeNonce` always produces an exact 12-byte RFC 8446 AEAD nonce. -/
theorem makeNonce_size (iv : ByteArray) (seq : UInt64) :
    (makeNonce iv seq).size = 12 := by
  unfold makeNonce
  simp only [ByteArray.size_push, byteArray_size_emptyWithCapacity]

private theorem u8_xor_cancel_left {a x y : UInt8} (h : (a ^^^ x) = (a ^^^ y)) : x = y := by
  apply UInt8.eq_of_toBitVec_eq
  ext b hb
  have hb' := congrArg (fun v => v.toBitVec[b]) h
  simp only [UInt8.toBitVec_xor, BitVec.getElem_xor] at hb'
  cases ha : a.toBitVec[b] <;> cases hx : x.toBitVec[b] <;> cases hy : y.toBitVec[b] <;> simp_all

private theorem u64_eq_of_bytes (s1 s2 : UInt64)
    (h7 : (s1 >>> 56).toUInt8 = (s2 >>> 56).toUInt8)
    (h6 : (s1 >>> 48).toUInt8 = (s2 >>> 48).toUInt8)
    (h5 : (s1 >>> 40).toUInt8 = (s2 >>> 40).toUInt8)
    (h4 : (s1 >>> 32).toUInt8 = (s2 >>> 32).toUInt8)
    (h3 : (s1 >>> 24).toUInt8 = (s2 >>> 24).toUInt8)
    (h2 : (s1 >>> 16).toUInt8 = (s2 >>> 16).toUInt8)
    (h1 : (s1 >>> 8).toUInt8 = (s2 >>> 8).toUInt8)
    (h0 : s1.toUInt8 = s2.toUInt8) : s1 = s2 := by
  have hb : ∀ (k : Nat) (hk : k < 8),
      (s1 >>> (8 * k).toUInt64).toUInt8 = (s2 >>> (8 * k).toUInt64).toUInt8 →
      ∀ (j : Nat) (hj : j < 8), s1.toBitVec[8 * k + j]'(by omega) = s2.toBitVec[8 * k + j]'(by omega) := by
    intro k hk heq j hj
    have hbit := congrArg (fun v : UInt8 => v.toBitVec[j]'hj) heq
    have hk64 : (8 * k).toUInt64.toNat % 64 = 8 * k := by
      have : 8 * k < 64 := by omega
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64), Nat.mod_eq_of_lt this]
    have h1 : ∀ (s : UInt64), ((s >>> (8 * k).toUInt64).toUInt8).toBitVec[j]'hj =
        s.toBitVec[8 * k + j]'(by omega) := by
      intro s
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
        UInt8.toNat_toBitVec, UInt64.toNat_toBitVec]
      simp only [UInt64.toUInt8, UInt64.toNat_shiftRight, hk64]
      have hmod : (s.toNat >>> (8 * k)).toUInt8.toNat = (s.toNat >>> (8 * k)) % 2 ^ 8 := by
        simp [Nat.toUInt8]
      rw [hmod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp [hj, Nat.add_comm]
    rw [h1 s1, h1 s2] at hbit
    exact hbit
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  have hk : i / 8 < 8 := by omega
  have hj : i % 8 < 8 := by omega
  have hi_eq : 8 * (i / 8) + i % 8 = i := by omega
  have hbyte : (s1 >>> (8 * (i / 8)).toUInt64).toUInt8 = (s2 >>> (8 * (i / 8)).toUInt64).toUInt8 := by
    have hdiv : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
                i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
    rcases hdiv with hd | hd | hd | hd | hd | hd | hd | hd <;> rw [hd]
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
    · simpa using h5
    · simpa using h6
    · simpa using h7
  have hres := hb (i / 8) hk hbyte (i % 8) hj
  simpa [hi_eq] using hres

private theorem makeNonce_bytes4_to_11 (iv : ByteArray) (seq : UInt64) :
    (makeNonce iv seq)[4]! = (if 4 < iv.size then iv[4]! else 0) ^^^ (seq >>> 56).toUInt8 ∧
    (makeNonce iv seq)[5]! = (if 5 < iv.size then iv[5]! else 0) ^^^ (seq >>> 48).toUInt8 ∧
    (makeNonce iv seq)[6]! = (if 6 < iv.size then iv[6]! else 0) ^^^ (seq >>> 40).toUInt8 ∧
    (makeNonce iv seq)[7]! = (if 7 < iv.size then iv[7]! else 0) ^^^ (seq >>> 32).toUInt8 ∧
    (makeNonce iv seq)[8]! = (if 8 < iv.size then iv[8]! else 0) ^^^ (seq >>> 24).toUInt8 ∧
    (makeNonce iv seq)[9]! = (if 9 < iv.size then iv[9]! else 0) ^^^ (seq >>> 16).toUInt8 ∧
    (makeNonce iv seq)[10]! = (if 10 < iv.size then iv[10]! else 0) ^^^ (seq >>> 8).toUInt8 ∧
    (makeNonce iv seq)[11]! = (if 11 < iv.size then iv[11]! else 0) ^^^ seq.toUInt8 := by
  unfold makeNonce
  dsimp only
  have h12 : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : UInt8),
      let b := ((((((((((((ByteArray.emptyWithCapacity 12).push x0).push x1).push x2).push x3).push x4).push x5).push x6).push x7).push x8).push x9).push x10).push x11
      b[4]! = x4 ∧ b[5]! = x5 ∧ b[6]! = x6 ∧ b[7]! = x7 ∧
      b[8]! = x8 ∧ b[9]! = x9 ∧ b[10]! = x10 ∧ b[11]! = x11 := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact h12 _ _ _ _ _ _ _ _ _ _ _ _

/-- **Per-Record AEAD Nonce Injectivity:** Under any IV, two TLS 1.3 records with distinct 64-bit
sequence counters NEVER collide on their 12-byte AEAD nonce. -/
theorem makeNonce_injective (iv : ByteArray) (s1 s2 : UInt64)
    (h : makeNonce iv s1 = makeNonce iv s2) : s1 = s2 := by
  have hb1 := makeNonce_bytes4_to_11 iv s1
  have hb2 := makeNonce_bytes4_to_11 iv s2
  have eq4 : (makeNonce iv s1)[4]! = (makeNonce iv s2)[4]! := congrArg (fun b => b[4]!) h
  have eq5 : (makeNonce iv s1)[5]! = (makeNonce iv s2)[5]! := congrArg (fun b => b[5]!) h
  have eq6 : (makeNonce iv s1)[6]! = (makeNonce iv s2)[6]! := congrArg (fun b => b[6]!) h
  have eq7 : (makeNonce iv s1)[7]! = (makeNonce iv s2)[7]! := congrArg (fun b => b[7]!) h
  have eq8 : (makeNonce iv s1)[8]! = (makeNonce iv s2)[8]! := congrArg (fun b => b[8]!) h
  have eq9 : (makeNonce iv s1)[9]! = (makeNonce iv s2)[9]! := congrArg (fun b => b[9]!) h
  have eq10 : (makeNonce iv s1)[10]! = (makeNonce iv s2)[10]! := congrArg (fun b => b[10]!) h
  have eq11 : (makeNonce iv s1)[11]! = (makeNonce iv s2)[11]! := congrArg (fun b => b[11]!) h
  rw [hb1.1, hb2.1] at eq4
  rw [hb1.2.1, hb2.2.1] at eq5
  rw [hb1.2.2.1, hb2.2.2.1] at eq6
  rw [hb1.2.2.2.1, hb2.2.2.2.1] at eq7
  rw [hb1.2.2.2.2.1, hb2.2.2.2.2.1] at eq8
  rw [hb1.2.2.2.2.2.1, hb2.2.2.2.2.2.1] at eq9
  rw [hb1.2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.1] at eq10
  rw [hb1.2.2.2.2.2.2.2, hb2.2.2.2.2.2.2.2] at eq11
  exact u64_eq_of_bytes s1 s2
    (u8_xor_cancel_left eq4) (u8_xor_cancel_left eq5)
    (u8_xor_cancel_left eq6) (u8_xor_cancel_left eq7)
    (u8_xor_cancel_left eq8) (u8_xor_cancel_left eq9)
    (u8_xor_cancel_left eq10) (u8_xor_cancel_left eq11)

private theorem spaces64_eq :
    (Id.run (forIn (m := Id) [0:64] (ByteArray.emptyWithCapacity 98) fun _ b =>
      ForInStep.yield (b.push (0x20 : UInt8)))) = ByteArray.mk (Array.replicate 64 (0x20 : UInt8)) := by
  dsimp only [Id.run]
  rw [range_forIn_yield, range_zero_size]
  have hgen : ∀ n : Nat,
      (List.range' 0 n 1).foldl (fun b _ => b.push (0x20 : UInt8)) (ByteArray.emptyWithCapacity 98) =
      ByteArray.mk (Array.replicate n (0x20 : UInt8)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hcat : List.range' 0 (n + 1) 1 = List.range' 0 n 1 ++ [n] := by
        simpa using (List.range'_concat (s := 0) (n := n) (step := 1))
      rw [hcat, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      apply ByteArray.ext
      apply Array.ext'
      simp [ByteArray.push, List.replicate_succ']
  exact hgen 64

/-- **RFC 8446 §4.4.3 `CertificateVerify` Prefix Binding:** `certVerifyPrefix` has exact length 98,
starts with 64 bytes of `0x20`, followed by `"TLS 1.3, server CertificateVerify"`, terminated by `0x00`. -/
theorem certVerifyPrefix_spec :
    certVerifyPrefix.size = 98 ∧
    certVerifyPrefix.extract 0 64 = ByteArray.mk (Array.replicate 64 (0x20 : UInt8)) ∧
    certVerifyPrefix.extract 64 97 = "TLS 1.3, server CertificateVerify".toUTF8 ∧
    certVerifyPrefix[97]! = 0x00 := by
  have hcv : certVerifyPrefix =
      (ByteArray.mk (Array.replicate 64 (0x20 : UInt8)) ++
        "TLS 1.3, server CertificateVerify".toUTF8).push 0x00 := by
    unfold certVerifyPrefix
    dsimp only [Id.run, Bind.bind, Pure.pure]
    exact congrArg (fun x => (x ++ "TLS 1.3, server CertificateVerify".toUTF8).push 0x00) spaces64_eq
  have hl : ("TLS 1.3, server CertificateVerify".toUTF8).size = 33 := by decide
  have hs64 : (ByteArray.mk (Array.replicate 64 (0x20 : UInt8))).size = 64 := by
    change (Array.replicate 64 (0x20 : UInt8)).size = 64; simp
  have h97 : (ByteArray.mk (Array.replicate 64 (0x20 : UInt8)) ++
      "TLS 1.3, server CertificateVerify".toUTF8).size = 97 := by
    rw [ByteArray.size_append, hs64, hl]
  rw [hcv]
  refine ⟨by rw [ByteArray.size_push, h97], ?_, ?_, ?_⟩
  · apply byteArray_ext_getBang
    · rw [ByteArray.size_extract, ByteArray.size_push, h97, hs64]; omega
    · intro i hi
      have hi64 : i < 64 := by rw [ByteArray.size_extract, ByteArray.size_push, h97] at hi; omega
      rw [byteArray_extract_getBang (by omega) (by rw [ByteArray.size_push, h97]; omega)]
      simp only [Nat.zero_add]
      rw [byteArray_getBang_push_lt (by omega), byteArray_getBang_append_left (by omega)]
  · apply byteArray_ext_getBang
    · rw [ByteArray.size_extract, ByteArray.size_push, h97, hl]; omega
    · intro i hi
      have hi33 : i < 33 := by rw [ByteArray.size_extract, ByteArray.size_push, h97] at hi; omega
      rw [byteArray_extract_getBang (by omega) (by rw [ByteArray.size_push, h97]; omega)]
      rw [byteArray_getBang_push_lt (by omega)]
      have hidx : 64 + i = (ByteArray.mk (Array.replicate 64 (0x20 : UInt8))).size + i := by rw [hs64]
      rw [hidx, byteArray_getBang_append_right (by omega)]
  · rw [← h97]; exact byteArray_getBang_push_eq

/-- **`CertificateVerify` Signed Input Prefix & Injectivity:** Every `serverCertVerifyContent th`
starts with the exact 98-byte RFC 8446 server context prefix and is injective in `th`. -/
theorem serverCertVerifyContent_prefix_and_injective (th1 th2 : ByteArray) :
    (serverCertVerifyContent th1).extract 0 98 = certVerifyPrefix ∧
    (serverCertVerifyContent th1 = serverCertVerifyContent th2 → th1 = th2) := by
  have hpsz : certVerifyPrefix.size = 98 := certVerifyPrefix_spec.1
  constructor
  · unfold serverCertVerifyContent
    rw [← hpsz]
    exact byteArray_extract_append_left certVerifyPrefix th1
  · intro heq
    unfold serverCertVerifyContent at heq
    have hsz : th1.size = th2.size := by
      have h1 := congrArg ByteArray.size heq
      rw [ByteArray.size_append, ByteArray.size_append] at h1
      omega
    have h1 := congrArg (fun b => b.extract certVerifyPrefix.size (certVerifyPrefix.size + th1.size)) heq
    rw [byteArray_extract_append_right] at h1
    rw [hsz, byteArray_extract_append_right] at h1
    exact h1

/-- **Wire Parity with `Net.Tls13` Client:** `Tls13Server.serverCertVerifyContent` produces the exact
same bytes as `Tls13.certVerifyContent` for every transcript hash. -/
theorem serverCertVerifyContent_eq_tls13 (th : ByteArray) :
    serverCertVerifyContent th = Tls13.certVerifyContent th := by
  unfold serverCertVerifyContent Tls13.certVerifyContent certVerifyPrefix
  have h1 : ByteArray.emptyWithCapacity (64 + 34 + th.size) = ByteArray.emptyWithCapacity 98 := rfl
  simp only [Id.run, Bind.bind, Pure.pure, h1]

private theorem recordHeader_spec (ctype : UInt8) (len : Nat) (hlen : len < 65536) :
    let h := Tls13.recordHeader ctype len
    h.size = 5 ∧ h[0]! = ctype ∧ h[1]! = 3 ∧ h[2]! = 3 ∧ Tls13.u16 h 3 = len := by
  dsimp only
  unfold Tls13.recordHeader Tls13.push16
  have h0 : (ByteArray.emptyWithCapacity 5).size = 0 := rfl
  have h5 : ∀ (x0 x1 x2 x3 x4 : UInt8),
      let b := (((((ByteArray.emptyWithCapacity 5).push x0).push x1).push x2).push x3).push x4
      b.size = 5 ∧ b[0]! = x0 ∧ b[1]! = x1 ∧ b[2]! = x2 ∧ b[3]! = x3 ∧ b[4]! = x4 := by
    intro x0 x1 x2 x3 x4
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hb := h5 ctype (0x0303 >>> 8).toUInt8 (0x0303 : Nat).toUInt8 (len >>> 8).toUInt8 len.toUInt8
  dsimp only at hb
  have hsz := hb.1
  have h3 := hb.2.2.2.2.1
  have h4 := hb.2.2.2.2.2
  refine ⟨hsz, hb.2.1, hb.2.2.1, hb.2.2.2.1, ?_⟩
  unfold Tls13.u16 Tls13.u8
  simp only [hsz, show 3 < 5 by omega, show 4 < 5 by omega, ↓reduceIte, h3, h4]
  have hhi : (len >>> 8).toUInt8.toNat = len / 256 := by
    have : len / 256 < 256 := by omega
    simp [Nat.toUInt8, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt this]
  have hlo : len.toUInt8.toNat = len % 256 := by
    simp [Nat.toUInt8]
  rw [hhi, hlo]
  have hdisj : ((len / 256) <<< 8 ||| len % 256) = (len / 256) * 256 + len % 256 := by
    have hb256 : len % 256 < 256 := Nat.mod_lt _ (by omega)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : i < 8
    · have hzero : decide (8 ≤ i) = false := by simp; omega
      simp only [hzero, Bool.false_and, Bool.false_or]
      have hadd : ((len / 256) * 256 + len % 256) / 2 ^ i % 2 = (len % 256) / 2 ^ i % 2 := by
        have hpow : 256 = 2 ^ i * 2 ^ (8 - i) := by
          have : 256 = 2 ^ 8 := rfl
          rw [this, ← Nat.pow_add]; congr 1; omega
        have hdiv : ((len / 256) * 256 + len % 256) / 2 ^ i =
            (len / 256) * 2 ^ (8 - i) + (len % 256) / 2 ^ i := by
          have hp : 0 < 2 ^ i := Nat.pow_pos (by omega)
          have hrew : ∀ q : Nat, q * 256 = 2 ^ i * (q * 2 ^ (8 - i)) := by
            intro q
            rw [hpow, ← Nat.mul_assoc, Nat.mul_comm q (2 ^ i), Nat.mul_assoc]
          rw [hrew (len / 256), Nat.mul_add_div hp]
        rw [hdiv]
        have heven : ∃ q, 2 ^ (8 - i) = 2 * q := by
          refine ⟨2 ^ (7 - i), ?_⟩
          have : 8 - i = (7 - i) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        obtain ⟨q, hq⟩ := heven
        rw [hq]
        have : (len / 256) * (2 * q) = 2 * ((len / 256) * q) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (len / 256) 2, Nat.mul_assoc]
        rw [this]; omega
      simp [Nat.testBit_eq_decide_div_mod_eq, hadd]
    · have hge : decide (8 ≤ i) = true := by simp; omega
      have hsmall : (len % 256).testBit i = false := by
        apply Nat.testBit_lt_two_pow
        calc len % 256 < 2 ^ 8 := hb256
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [hge, Bool.true_and, hsmall, Bool.or_false]
      have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
        have : 256 = 2 ^ 8 := rfl
        rw [this, ← Nat.pow_add]; congr 1; omega
      have hdiv : ((len / 256) * 256 + len % 256) / 2 ^ i = (len / 256) / 2 ^ (i - 8) := by
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have h1' : ((len / 256) * 256 + len % 256) / 256 = len / 256 := by
          rw [Nat.mul_comm (len / 256) 256, Nat.mul_add_div (by omega : 0 < 256)]
          have : len % 256 / 256 = 0 := Nat.div_eq_of_lt hb256
          omega
        rw [h1']
      simp [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  rw [hdisj]; omega

private theorem contentLength_push_nonzero (pt : ByteArray) (ctype : UInt8) (hct : ctype ≠ 0) :
    Tls13.contentLength (pt.push ctype) = pt.size := by
  unfold Tls13.contentLength
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hsz : (pt.push ctype).size = pt.size + 1 := ByteArray.size_push
  have hlast : (pt.push ctype)[(pt.push ctype).size - 1]! = ctype := by
    have : (pt.push ctype).size - 1 = pt.size := by omega
    rw [this]; exact byteArray_getBang_push_eq
  have hne : ((pt.push ctype)[(pt.push ctype).size - 1]! == 0) = false := by
    rw [hlast]; exact beq_false_of_ne hct
  have hloop : (forIn (m := Id) Lean.Loop.mk (pt.push ctype).size fun _ __s =>
      if (decide (__s > 0) && ((pt.push ctype)[__s - 1]! == 0)) = true then .yield (__s - 1)
      else .done __s) = pt.size + 1 := by
    rw [loop_unfold, hne]
    simp [hsz]
  rw [hloop]
  have hne0 : (pt.size + 1 == 0) = false := by simp
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  omega

/-- **TLS 1.3 `encryptRecord` Sizing:** Produces `pt.size + 22` bytes (5B header + `pt.size + 1`
inner plaintext + 16B AEAD tag) and increments the sequence number by 1. -/
theorem encryptRecord_size (k : RecordKey) (ctype : UInt8) (pt : ByteArray) :
    (encryptRecord k ctype pt).1.size = pt.size + 22 ∧
    (encryptRecord k ctype pt).2.seq = k.seq + 1 := by
  unfold encryptRecord
  have hhdr : (Tls13.recordHeader Tls13.ctAppData ((pt.push ctype).size + 16)).size = 5 := by
    unfold Tls13.recordHeader Tls13.push16
    simp only [ByteArray.size_push, byteArray_size_emptyWithCapacity]
  constructor
  · rw [ByteArray.size_append, hhdr]
    by_cases hs : (k.suite == suiteAes128Gcm) = true
    · simp only [hs, ↓reduceIte]
      rw [aesgcm_encrypt_size, ByteArray.size_push]; omega
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rw [chachapoly_encrypt_size, ByteArray.size_push]; omega
  · rfl

/-- **TLS 1.3 Encrypted Record Round-Trip (Both Cipher Suites):**
For EVERY `RecordKey k` (both `TLS_AES_128_GCM_SHA256` and `TLS_CHACHA20_POLY1305_SHA256`),
EVERY nonzero inner content type `ctype ≠ 0`, and EVERY payload `pt` fitting in a TLS 1.3 record
(`pt.size + 17 < 65536`), `decryptRecord k (encryptRecord k ctype pt).1` recovers `(ctype, pt)`
exactly and advances `seq` by 1. -/
theorem encryptRecord_decryptRecord_roundtrip (k : RecordKey) (ctype : UInt8) (pt : ByteArray)
    (hct : ctype ≠ 0) (hlen : pt.size + 17 < 65536) :
    decryptRecord k (encryptRecord k ctype pt).1 =
      (some (ctype, pt), { k with seq := k.seq + 1 }) := by
  unfold encryptRecord decryptRecord
  let inner := pt.push ctype
  have hinner_sz : inner.size = pt.size + 1 := ByteArray.size_push
  let bodyLen := inner.size + 16
  have hbl : bodyLen < 65536 := by omega
  let hdr := Tls13.recordHeader Tls13.ctAppData bodyLen
  have hhdr := recordHeader_spec Tls13.ctAppData bodyLen hbl
  have hhdr_sz : hdr.size = 5 := hhdr.1
  let nonce := makeNonce k.iv k.seq
  let body :=
    if k.suite == suiteAes128Gcm then AesGcm.encrypt k.aes nonce hdr inner
    else ChaChaPoly.encrypt k.key nonce hdr inner
  have hbody_sz : body.size = bodyLen := by
    by_cases hs : (k.suite == suiteAes128Gcm) = true
    · simp only [body, hs, ↓reduceIte, aesgcm_encrypt_size, bodyLen]
    · simp only [body, hs, Bool.false_eq_true, ↓reduceIte, chachapoly_encrypt_size, bodyLen]
  let recBytes := hdr ++ body
  have hrec_sz : recBytes.size = 5 + bodyLen := by
    rw [ByteArray.size_append, hhdr_sz, hbody_sz]
  have hnotshort : ¬ (recBytes.size < 5 + 17) := by omega
  have hb0 : recBytes[0]! = Tls13.ctAppData := by
    rw [byteArray_getBang_append_left (by omega : 0 < hdr.size)]; exact hhdr.2.1
  have hb1 : recBytes[1]! = 3 := by
    rw [byteArray_getBang_append_left (by omega : 1 < hdr.size)]; exact hhdr.2.2.1
  have hb2 : recBytes[2]! = 3 := by
    rw [byteArray_getBang_append_left (by omega : 2 < hdr.size)]; exact hhdr.2.2.2.1
  have hu16 : Tls13.u16 recBytes 3 = bodyLen := by
    have h3 : recBytes[3]! = hdr[3]! := byteArray_getBang_append_left (by omega : 3 < hdr.size)
    have h4 : recBytes[4]! = hdr[4]! := byteArray_getBang_append_left (by omega : 4 < hdr.size)
    have hu := hhdr.2.2.2.2
    unfold Tls13.u16 Tls13.u8 at hu ⊢
    simp only [hrec_sz, show 3 < 5 + bodyLen by omega, show 4 < 5 + bodyLen by omega, ↓reduceIte] at hu ⊢
    rw [h3, h4]; exact hu
  have hextHdr : recBytes.extract 0 5 = hdr := by
    rw [← hhdr_sz]; exact byteArray_extract_append_left hdr body
  have hextBody : recBytes.extract 5 recBytes.size = body := by
    have h1 : recBytes.size = hdr.size + body.size := @ByteArray.size_append hdr body
    rw [h1, ← hhdr_sz]
    exact byteArray_extract_append_right hdr body
  have hdec : (if k.suite == suiteAes128Gcm then AesGcm.decrypt k.aes nonce (recBytes.extract 0 5) (recBytes.extract 5 recBytes.size)
      else ChaChaPoly.decrypt k.key nonce (recBytes.extract 0 5) (recBytes.extract 5 recBytes.size)) = some inner := by
    rw [hextHdr, hextBody]
    by_cases hs : (k.suite == suiteAes128Gcm) = true
    · simp only [body, hs, ↓reduceIte]
      exact aesgcm_decrypt_encrypt k.aes nonce hdr inner
    · simp only [body, hs, Bool.false_eq_true, ↓reduceIte]
      exact chachapoly_decrypt_encrypt k.key nonce hdr inner
  have hstrip : stripInnerPlaintext inner = some (ctype, pt) := by
    unfold stripInnerPlaintext
    rw [contentLength_push_nonzero pt ctype hct]
    have hlt : pt.size < inner.size := by omega
    simp only [hlt, ↓reduceIte]
    have htype : inner[pt.size]! = ctype := byteArray_getBang_push_eq
    have hex : inner.extract 0 pt.size = pt := by
      apply byteArray_ext_getBang
      · rw [ByteArray.size_extract, hinner_sz]; omega
      · intro i hi
        have hip : i < pt.size := by rw [ByteArray.size_extract, hinner_sz] at hi; omega
        rw [byteArray_extract_getBang (by omega) (by omega)]
        simp only [Nat.zero_add]
        exact byteArray_getBang_push_lt hip
    rw [htype, hex]
  have hlenEq : (Tls13.u16 recBytes 3 != recBytes.size - 5) = false := by
    rw [hu16, hrec_sz]; simp
  change (if recBytes.size < 5 + 17 then (none, { k with seq := k.seq + 1 })
    else if (recBytes[0]! != Tls13.ctAppData || recBytes[1]! != 3 || recBytes[2]! != 3) = true then (none, { k with seq := k.seq + 1 })
    else if (Tls13.u16 recBytes 3 != recBytes.size - 5) = true then (none, { k with seq := k.seq + 1 })
    else
      let ptOpt := if k.suite == suiteAes128Gcm then AesGcm.decrypt k.aes nonce (recBytes.extract 0 5) (recBytes.extract 5 recBytes.size)
        else ChaChaPoly.decrypt k.key nonce (recBytes.extract 0 5) (recBytes.extract 5 recBytes.size)
      match ptOpt with
      | none => (none, { k with seq := k.seq + 1 })
      | some inner' => (stripInnerPlaintext inner', { k with seq := k.seq + 1 })) =
    (some (ctype, pt), { k with seq := k.seq + 1 })
  simp only [hnotshort, ↓reduceIte, hb0, hb1, hb2, bne_self_eq_false, Bool.or_false,
    hlenEq, Bool.false_eq_true]
  rw [hdec]
  dsimp only
  rw [hstrip]

/-- **TLS 1.3 Encrypted Record Tamper Rejection (Both Cipher Suites):**
Flipping ANY nonzero mask `delta ≠ 0` in ANY byte `j < 16` of the 16-byte AEAD authentication tag
of an encrypted TLS 1.3 record STRICTLY causes `decryptRecord` to return `none`! -/
theorem decryptRecord_tag_bitflip_none (k : RecordKey) (ctype : UInt8) (pt : ByteArray)
    (hlen : pt.size + 17 < 65536) (j : Nat) (hj : j < 16) (delta : UInt8) (hdelta : delta ≠ 0) :
    let recBytes := (encryptRecord k ctype pt).1
    let pos := 5 + (pt.size + 1) + j
    let tampered := recBytes.set! pos (recBytes[pos]! ^^^ delta)
    (decryptRecord k tampered).1 = none := by
  dsimp only
  unfold encryptRecord decryptRecord
  let inner := pt.push ctype
  have hinner_sz : inner.size = pt.size + 1 := ByteArray.size_push
  let bodyLen := inner.size + 16
  have hbl : bodyLen < 65536 := by omega
  let hdr := Tls13.recordHeader Tls13.ctAppData bodyLen
  have hhdr := recordHeader_spec Tls13.ctAppData bodyLen hbl
  have hhdr_sz : hdr.size = 5 := hhdr.1
  let nonce := makeNonce k.iv k.seq
  let body :=
    if k.suite == suiteAes128Gcm then AesGcm.encrypt k.aes nonce hdr inner
    else ChaChaPoly.encrypt k.key nonce hdr inner
  have hbody_sz : body.size = bodyLen := by
    by_cases hs : (k.suite == suiteAes128Gcm) = true
    · simp only [body, hs, ↓reduceIte, aesgcm_encrypt_size, bodyLen]
    · simp only [body, hs, Bool.false_eq_true, ↓reduceIte, chachapoly_encrypt_size, bodyLen]
  let recBytes := hdr ++ body
  have hrec_sz : recBytes.size = 5 + bodyLen := by
    rw [ByteArray.size_append, hhdr_sz, hbody_sz]
  let pos := 5 + (pt.size + 1) + j
  let tampered := recBytes.set! pos (recBytes[pos]! ^^^ delta)
  have htamp_sz : tampered.size = 5 + bodyLen := by rw [byteArray_size_setBang, hrec_sz]
  have hextHdr : tampered.extract 0 5 = hdr := by
    apply byteArray_ext_getBang
    · rw [ByteArray.size_extract, htamp_sz, hhdr_sz]; omega
    · intro i hi
      have hi5 : i < 5 := by rw [ByteArray.size_extract, htamp_sz] at hi; omega
      rw [byteArray_extract_getBang (by omega) (by omega)]
      simp only [Nat.zero_add]
      rw [byteArray_getBang_setBang_ne (by omega) (by omega)]
      exact byteArray_getBang_append_left (by omega)
  have hextBody : tampered.extract 5 tampered.size =
      body.set! (inner.size + j) (body[inner.size + j]! ^^^ delta) := by
    apply byteArray_ext_getBang
    · rw [ByteArray.size_extract, htamp_sz, byteArray_size_setBang, hbody_sz]; omega
    · intro i hi
      have hib : i < bodyLen := by rw [ByteArray.size_extract, htamp_sz] at hi; omega
      rw [byteArray_extract_getBang (by omega) (by omega)]
      by_cases hEq : i = inner.size + j
      · subst hEq
        have hposEq : 5 + (inner.size + j) = pos := by omega
        rw [hposEq]
        rw [byteArray_getBang_setBang_eq (by omega)]
        rw [byteArray_getBang_setBang_eq (by omega)]
        have hgetRec : recBytes[pos]! = body[inner.size + j]! := by
          have : pos = hdr.size + (inner.size + j) := by omega
          rw [this]; exact byteArray_getBang_append_right (by omega)
        rw [hgetRec]
      · rw [byteArray_getBang_setBang_ne (by omega) (by omega)]
        rw [byteArray_getBang_setBang_ne (by omega) (by omega)]
        have : 5 + i = hdr.size + i := by omega
        rw [this]; exact byteArray_getBang_append_right (by omega)
  change (if tampered.size < 5 + 17 then (none, { k with seq := k.seq + 1 })
    else if (tampered[0]! != Tls13.ctAppData || tampered[1]! != 3 || tampered[2]! != 3) = true then (none, { k with seq := k.seq + 1 })
    else if (Tls13.u16 tampered 3 != tampered.size - 5) = true then (none, { k with seq := k.seq + 1 })
    else
      let ptOpt := if k.suite == suiteAes128Gcm then AesGcm.decrypt k.aes nonce (tampered.extract 0 5) (tampered.extract 5 tampered.size)
        else ChaChaPoly.decrypt k.key nonce (tampered.extract 0 5) (tampered.extract 5 tampered.size)
      match ptOpt with
      | none => (none, { k with seq := k.seq + 1 })
      | some inner' => (stripInnerPlaintext inner', { k with seq := k.seq + 1 })).1 = none
  by_cases hshort : tampered.size < 5 + 17
  · simp [hshort]
  · by_cases hbadHdr : (tampered[0]! != Tls13.ctAppData || tampered[1]! != 3 || tampered[2]! != 3) = true
    · simp [hshort, hbadHdr]
    · by_cases hbadLen : (Tls13.u16 tampered 3 != tampered.size - 5) = true
      · simp [hshort, hbadHdr, hbadLen]
      · simp only [hshort, hbadHdr, hbadLen, ↓reduceIte]
        have hnone : (if k.suite == suiteAes128Gcm
            then AesGcm.decrypt k.aes nonce (tampered.extract 0 5) (tampered.extract 5 tampered.size)
            else ChaChaPoly.decrypt k.key nonce (tampered.extract 0 5) (tampered.extract 5 tampered.size)) = none := by
          rw [hextHdr, hextBody]
          by_cases hs : (k.suite == suiteAes128Gcm) = true
          · simp only [body, hs, ↓reduceIte]
            exact aesgcm_decrypt_tag_bitflip_none k.aes nonce hdr inner j hj delta hdelta
          · simp only [body, hs, Bool.false_eq_true, ↓reduceIte]
            exact chachapoly_decrypt_tag_bitflip_none k.key nonce hdr inner j hj delta hdelta
        rw [hnone]
        rfl

/-- Any TLS 1.3 record shorter than 22 bytes (5B header + 1B content type + 16B tag) is rejected. -/
theorem decryptRecord_short_none (k : RecordKey) (record : ByteArray) (h : record.size < 22) :
    (decryptRecord k record).1 = none := by
  unfold decryptRecord
  simp [show record.size < 5 + 17 by omega]

/-- Handshake and application traffic secrets derived by the RFC 8446 key schedule are always 32 bytes. -/
theorem deriveSecrets_sizes (shared trCHSH master trSF : ByteArray) :
    let hs := deriveHandshakeSecrets shared trCHSH
    let app := deriveAppSecrets master trSF
    hs.hsSecret.size = 32 ∧ hs.masterSecret.size = 32 ∧
    hs.cHs.size = 32 ∧ hs.sHs.size = 32 ∧
    app.1.size = 32 ∧ app.2.size = 32 := by
  dsimp only
  unfold deriveHandshakeSecrets deriveAppSecrets
  exact ⟨hkdf_extract_size _ _, hkdf_extract_size _ _,
    hkdf_deriveSecret_size _ _ _, hkdf_deriveSecret_size _ _ _,
    hkdf_deriveSecret_size _ _ _, hkdf_deriveSecret_size _ _ _⟩

-- ============================================================================
-- Section 2: `Sui.FullnodeConfig` — Validation Soundness & Default Preservation
-- ============================================================================

/-- Exact characterization of valid TCP/UDP port numbers (`1..65535`). -/
theorem validatePort_iff (port : Nat) :
    validatePort port = true ↔ 1 ≤ port ∧ port ≤ 65535 := by
  unfold validatePort
  simp [Bool.and_eq_true]

/-- Any port returned by `parseHostPort` is guaranteed to lie in `[1, 65535]`. -/
theorem parseHostPort_port_valid (addr : String) (host : String) (port : Nat)
    (h : parseHostPort addr = some (host, port)) :
    1 ≤ port ∧ port ≤ 65535 := by
  unfold parseHostPort at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  generalize trimSpacesBytes addr.toUTF8 = b at h
  by_cases hlt3 : b.size < 3
  · simp [hlt3] at h
  · simp only [hlt3, ↓reduceIte] at h
    by_cases hbr : (b[0]! == 91) = true
    · simp only [hbr, ↓reduceIte] at h
      generalize (forIn (m := Id) [1:b.size] (none : Option Nat) fun i __s =>
        if (b[i]! == 93) = true then .done (some i) else .yield __s) = closeIdx at h
      cases closeIdx with
      | none => cases h
      | some ci =>
        dsimp only at h
        split at h
        · cases h
        · cases hnat : parseNatAscii (String.fromUTF8! (b.extract (ci + 2) b.size)) with
          | none => rw [hnat] at h; cases h
          | some p =>
            rw [hnat] at h
            by_cases hvp : validatePort p = true
            · simp only [hvp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2]; exact (validatePort_iff p).mp hvp
            · simp [hvp] at h
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at h
      generalize (forIn (m := Id) [0:b.size] (none : Option Nat) fun i __s =>
        if (b[i]! == 58) = true then .yield (some i) else .yield __s) = colonIdx at h
      cases colonIdx with
      | none => cases h
      | some ci =>
        dsimp only at h
        split at h
        · cases h
        · cases hnat : parseNatAscii (String.fromUTF8! (b.extract (ci + 1) b.size)) with
          | none => rw [hnat] at h; cases h
          | some p =>
            rw [hnat] at h
            by_cases hvp : validatePort p = true
            · simp only [hvp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2]; exact (validatePort_iff p).mp hvp
            · simp [hvp] at h

private theorem array_push_size_pos {α : Type} (arr : Array α) (x : α) :
    (arr.push x).size > 0 := by
  rw [Array.size_push]; omega

private theorem validate_errs_chain_monotone {α : Type} (a : Array α) (p : Bool) (x : α) :
    a.size ≤ (if p then a.push x else a).size := by
  split <;> simp [Array.size_push]

/-- **Full `validate` Soundness Theorem:**
Whenever `(validate cfg).ok = true`, ALL safety invariants hold simultaneously:
- `cfg.dbPath ≠ ""` and `cfg.genesisFileLocation ≠ ""`
- `1 ≤ cfg.adminInterfacePort ≤ 65535`
- `cfg.pruningConfig.hasNegativeRetention = false`
- `cfg.parseErrors.size = 0`
- `(validate cfg).settings = some s` with `s.dbPath = cfg.dbPath` and EVERY port
  (`rpcPort`, `metricsPort`, `adminPort`, `p2pListenPort`, `httpsPort`) strictly in `[1, 65535]`. -/
theorem validate_sound (cfg : FullnodeConfig) (hok : (validate cfg).ok = true) :
    cfg.dbPath ≠ "" ∧
    cfg.genesisFileLocation ≠ "" ∧
    1 ≤ cfg.adminInterfacePort ∧ cfg.adminInterfacePort ≤ 65535 ∧
    cfg.pruningConfig.hasNegativeRetention = false ∧
    cfg.parseErrors.size = 0 ∧
    ∃ s : RuntimeSettings,
      (validate cfg).settings = some s ∧
      s.dbPath = cfg.dbPath ∧
      1 ≤ s.rpcPort ∧ s.rpcPort ≤ 65535 ∧
      1 ≤ s.metricsPort ∧ s.metricsPort ≤ 65535 ∧
      1 ≤ s.adminPort ∧ s.adminPort ≤ 65535 ∧
      1 ≤ s.p2pListenPort ∧ s.p2pListenPort ≤ 65535 ∧
      1 ≤ s.httpsPort ∧ s.httpsPort ≤ 65535 := by
  let errs0 := cfg.parseErrors
  let errs1 := if cfg.dbPath == "" then errs0.push "db-path must not be empty" else errs0
  let errs2 := if cfg.genesisFileLocation == "" then errs1.push "genesis-file-location must not be empty" else errs1
  let errs3 := if !validatePort cfg.adminInterfacePort then errs2.push "admin-interface-port must be in 1..65535" else errs2
  let errs4 := if cfg.pruningConfig.hasNegativeRetention then errs3.push "retention epochs must not be negative" else errs3
  let rpcHp := parseHostPort (effectiveRpcAddress cfg)
  let errs5 := if rpcHp.isNone then errs4.push "rpc.http-address / json-rpc-address must be valid host:port" else errs4
  let metricsHp := parseHostPort cfg.metricsAddress
  let errs6 := if metricsHp.isNone then errs5.push "metrics-address must be valid host:port" else errs5
  let p2pHp := parseHostPort cfg.p2pConfig.listenAddress
  let errs7 := if p2pHp.isNone then errs6.push "p2p-config.listen-address must be valid host:port" else errs6
  let httpsHp := if cfg.rpc.tls.enabled then parseHostPort cfg.rpc.tls.httpsAddress else some ("0.0.0.0", 9443)
  let tlsCertOk :=
    if !cfg.rpc.tls.enabled then true
    else
      match cfg.rpc.tls.certPath, cfg.rpc.tls.keyPath with
      | some c, some k => c != "" && k != ""
      | _, _ => false
  let errs8 := if !tlsCertOk then errs7.push "rpc.tls requires non-empty cert and key paths" else errs7
  let errs9 := if cfg.rpc.tls.enabled && httpsHp.isNone then errs8.push "rpc.https-address must be valid host:port" else errs8
  have hval : validate cfg =
      (if errs9.size != 0 then ⟨false, errs9, none⟩
       else match rpcHp, metricsHp, p2pHp, httpsHp with
         | some (rHost, rPort), some (mHost, mPort), some (pHost, pPort), some (hHost, hPort) =>
           let archiveUrl :=
             if cfg.stateArchiveReadConfig.size > 0 then some cfg.stateArchiveReadConfig[0]!.ingestionUrl
             else none
           ⟨true, #[], some {
             dbPath := cfg.dbPath,
             genesisPath := cfg.genesisFileLocation,
             rpcHost := rHost,
             rpcPort := rPort,
             metricsHost := mHost,
             metricsPort := mPort,
             adminPort := cfg.adminInterfacePort,
             p2pListenHost := pHost,
             p2pListenPort := pPort,
             seedPeers := cfg.p2pConfig.seedPeers,
             checkpointRetentionEpochs := effectiveCheckpointRetention cfg.pruningConfig,
             objectRetentionEpochs := cfg.pruningConfig.numEpochsToRetain,
             archiveUrl := archiveUrl,
             tlsEnabled := cfg.rpc.tls.enabled,
             httpsHost := hHost,
             httpsPort := hPort,
             tlsCertPath := cfg.rpc.tls.certPath,
             tlsKeyPath := cfg.rpc.tls.keyPath,
             enableRpcIndexing := cfg.rpc.enableIndexing,
             grpcTimeoutMs := cfg.rpc.grpcTimeoutMs,
             enableIndexProcessing := cfg.enableIndexProcessing
           }⟩
         | _, _, _, _ => ⟨false, errs9.push "invalid address", none⟩) := rfl
  rw [hval] at hok ⊢
  have herr9_zero : errs9.size = 0 := by
    by_cases hne : (errs9.size != 0) = true
    · simp [hne] at hok
    · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
      exact hne
  have hm1 : errs0.size ≤ errs1.size := validate_errs_chain_monotone errs0 (cfg.dbPath == "") "db-path must not be empty"
  have hm2 : errs1.size ≤ errs2.size := validate_errs_chain_monotone errs1 (cfg.genesisFileLocation == "") "genesis-file-location must not be empty"
  have hm3 : errs2.size ≤ errs3.size := validate_errs_chain_monotone errs2 (!validatePort cfg.adminInterfacePort) "admin-interface-port must be in 1..65535"
  have hm4 : errs3.size ≤ errs4.size := validate_errs_chain_monotone errs3 cfg.pruningConfig.hasNegativeRetention "retention epochs must not be negative"
  have hm5 : errs4.size ≤ errs5.size := validate_errs_chain_monotone errs4 rpcHp.isNone "rpc.http-address / json-rpc-address must be valid host:port"
  have hm6 : errs5.size ≤ errs6.size := validate_errs_chain_monotone errs5 metricsHp.isNone "metrics-address must be valid host:port"
  have hm7 : errs6.size ≤ errs7.size := validate_errs_chain_monotone errs6 p2pHp.isNone "p2p-config.listen-address must be valid host:port"
  have hm8 : errs7.size ≤ errs8.size := validate_errs_chain_monotone errs7 (!tlsCertOk) "rpc.tls requires non-empty cert and key paths"
  have hm9 : errs8.size ≤ errs9.size := validate_errs_chain_monotone errs8 (cfg.rpc.tls.enabled && httpsHp.isNone) "rpc.https-address must be valid host:port"
  have h0z : errs0.size = 0 := by omega
  have h1z : errs1.size = 0 := by omega
  have h2z : errs2.size = 0 := by omega
  have h3z : errs3.size = 0 := by omega
  have h4z : errs4.size = 0 := by omega
  have h5z : errs5.size = 0 := by omega
  have h6z : errs6.size = 0 := by omega
  have h7z : errs7.size = 0 := by omega
  have h8z : errs8.size = 0 := by omega
  have hdb : cfg.dbPath ≠ "" := by
    intro h; simp [errs1, h, Array.size_push] at h1z
  have hgen : cfg.genesisFileLocation ≠ "" := by
    intro h; simp [errs2, h, Array.size_push] at h2z
  have hadmin : 1 ≤ cfg.adminInterfacePort ∧ cfg.adminInterfacePort ≤ 65535 := by
    have hvp : validatePort cfg.adminInterfacePort = true := by
      cases hv : validatePort cfg.adminInterfacePort
      · simp [errs3, hv, Array.size_push] at h3z
      · rfl
    exact (validatePort_iff _).mp hvp
  have hneg : cfg.pruningConfig.hasNegativeRetention = false := by
    cases hn : cfg.pruningConfig.hasNegativeRetention
    · rfl
    · simp [errs4, hn, Array.size_push] at h4z
  cases hrpc : rpcHp with
  | none => simp [errs5, hrpc, Array.size_push] at h5z
  | some rpair =>
    cases hmet : metricsHp with
    | none => simp [errs6, hmet, Array.size_push] at h6z
    | some mpair =>
      cases hp2p : p2pHp with
      | none => simp [errs7, hp2p, Array.size_push] at h7z
      | some ppair =>
        cases hhttps : httpsHp with
        | none =>
          cases htls : cfg.rpc.tls.enabled
          · simp [httpsHp, htls] at hhttps
          · simp [errs9, htls, hhttps, Array.size_push] at herr9_zero
        | some hpair =>
          have hrp := parseHostPort_port_valid (effectiveRpcAddress cfg) rpair.1 rpair.2 hrpc
          have hmp := parseHostPort_port_valid cfg.metricsAddress mpair.1 mpair.2 hmet
          have hpp := parseHostPort_port_valid cfg.p2pConfig.listenAddress ppair.1 ppair.2 hp2p
          have hhp : 1 ≤ hpair.2 ∧ hpair.2 ≤ 65535 := by
            cases htls : cfg.rpc.tls.enabled
            · simp only [httpsHp, htls, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hhttps
              rw [← hhttps]; omega
            · simp only [httpsHp, htls, ↓reduceIte] at hhttps
              exact parseHostPort_port_valid cfg.rpc.tls.httpsAddress hpair.1 hpair.2 hhttps
          refine ⟨hdb, hgen, hadmin.1, hadmin.2, hneg, h0z, ?_⟩
          have hne0 : (errs9.size != 0) = false := by simp [herr9_zero]
          simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, rfl, hrp.1, hrp.2, hmp.1, hmp.2, hadmin.1, hadmin.2, hpp.1, hpp.2, hhp.1, hhp.2⟩

/-- `validate` rejects any configuration with an empty `dbPath`. -/
theorem validate_rejects_empty_dbPath (cfg : FullnodeConfig) (h : cfg.dbPath = "") :
    (validate cfg).ok = false := by
  cases hok : (validate cfg).ok
  · rfl
  · exact absurd h (validate_sound cfg hok).1

/-- `validate` rejects any configuration whose `adminInterfacePort` is 0 or > 65535. -/
theorem validate_rejects_invalid_admin_port (cfg : FullnodeConfig)
    (h : cfg.adminInterfacePort = 0 ∨ cfg.adminInterfacePort > 65535) :
    (validate cfg).ok = false := by
  cases hok : (validate cfg).ok
  · rfl
  · have hs := validate_sound cfg hok
    omega

/-- `validate` rejects any configuration with negative retention epochs. -/
theorem validate_rejects_negative_retention (cfg : FullnodeConfig)
    (h : cfg.pruningConfig.hasNegativeRetention = true) :
    (validate cfg).ok = false := by
  cases hok : (validate cfg).ok
  · rfl
  · have hs := (validate_sound cfg hok).2.2.2.2.1
    rw [h] at hs; cases hs

/-- `validate` rejects any configuration where `rpc.tls.enabled = true` but cert or key is missing. -/
theorem validate_rejects_incomplete_tls (cfg : FullnodeConfig)
    (hen : cfg.rpc.tls.enabled = true)
    (hmiss : cfg.rpc.tls.certPath = none ∨ cfg.rpc.tls.keyPath = none) :
    (validate cfg).ok = false := by
  let errs0 := cfg.parseErrors
  let errs1 := if cfg.dbPath == "" then errs0.push "db-path must not be empty" else errs0
  let errs2 := if cfg.genesisFileLocation == "" then errs1.push "genesis-file-location must not be empty" else errs1
  let errs3 := if !validatePort cfg.adminInterfacePort then errs2.push "admin-interface-port must be in 1..65535" else errs2
  let errs4 := if cfg.pruningConfig.hasNegativeRetention then errs3.push "retention epochs must not be negative" else errs3
  let rpcHp := parseHostPort (effectiveRpcAddress cfg)
  let errs5 := if rpcHp.isNone then errs4.push "rpc.http-address / json-rpc-address must be valid host:port" else errs4
  let metricsHp := parseHostPort cfg.metricsAddress
  let errs6 := if metricsHp.isNone then errs5.push "metrics-address must be valid host:port" else errs5
  let p2pHp := parseHostPort cfg.p2pConfig.listenAddress
  let errs7 := if p2pHp.isNone then errs6.push "p2p-config.listen-address must be valid host:port" else errs6
  let httpsHp := if cfg.rpc.tls.enabled then parseHostPort cfg.rpc.tls.httpsAddress else some ("0.0.0.0", 9443)
  let tlsCertOk :=
    if !cfg.rpc.tls.enabled then true
    else
      match cfg.rpc.tls.certPath, cfg.rpc.tls.keyPath with
      | some c, some k => c != "" && k != ""
      | _, _ => false
  let errs8 := if !tlsCertOk then errs7.push "rpc.tls requires non-empty cert and key paths" else errs7
  let errs9 := if cfg.rpc.tls.enabled && httpsHp.isNone then errs8.push "rpc.https-address must be valid host:port" else errs8
  have hcertFalse : tlsCertOk = false := by
    simp only [tlsCertOk, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hmiss with hc | hk
    · simp [hc]
    · cases cfg.rpc.tls.certPath <;> simp [hk]
  have h8pos : errs8.size > 0 := by
    simp only [errs8, hcertFalse, Bool.not_false, ↓reduceIte, Array.size_push]
    omega
  have hm9 : errs8.size ≤ errs9.size := validate_errs_chain_monotone errs8 (cfg.rpc.tls.enabled && httpsHp.isNone) "rpc.https-address must be valid host:port"
  have hne : (errs9.size != 0) = true := by
    rw [bne_iff_ne]; omega
  have hval : (validate cfg).ok = (if errs9.size != 0 then false else
      match rpcHp, metricsHp, p2pHp, httpsHp with
      | some (_, _), some (_, _), some (_, _), some (_, _) => true
      | _, _, _, _ => false) := by
    unfold validate
    change (if errs9.size != 0 then (⟨false, errs9, none⟩ : ValidateResult)
       else match rpcHp, metricsHp, p2pHp, httpsHp with
         | some (rHost, rPort), some (mHost, mPort), some (pHost, pPort), some (hHost, hPort) =>
           let archiveUrl :=
             if cfg.stateArchiveReadConfig.size > 0 then some cfg.stateArchiveReadConfig[0]!.ingestionUrl
             else none
           (⟨true, #[], some {
             dbPath := cfg.dbPath,
             genesisPath := cfg.genesisFileLocation,
             rpcHost := rHost,
             rpcPort := rPort,
             metricsHost := mHost,
             metricsPort := mPort,
             adminPort := cfg.adminInterfacePort,
             p2pListenHost := pHost,
             p2pListenPort := pPort,
             seedPeers := cfg.p2pConfig.seedPeers,
             checkpointRetentionEpochs := effectiveCheckpointRetention cfg.pruningConfig,
             objectRetentionEpochs := cfg.pruningConfig.numEpochsToRetain,
             archiveUrl := archiveUrl,
             tlsEnabled := cfg.rpc.tls.enabled,
             httpsHost := hHost,
             httpsPort := hPort,
             tlsCertPath := cfg.rpc.tls.certPath,
             tlsKeyPath := cfg.rpc.tls.keyPath,
             enableRpcIndexing := cfg.rpc.enableIndexing,
             grpcTimeoutMs := cfg.rpc.grpcTimeoutMs,
             enableIndexProcessing := cfg.enableIndexProcessing
           }⟩ : ValidateResult)
         | _, _, _, _ => (⟨false, errs9.push "invalid address", none⟩ : ValidateResult)).ok = _
    by_cases hc : (errs9.size != 0) = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases rpcHp <;> cases metricsHp <;> cases p2pHp <;> cases httpsHp <;> rfl
  rw [hval, hne]; rfl

/-- `FullnodeConfig.defaults` passes validation cleanly. -/
theorem validate_defaults_ok : (validate FullnodeConfig.defaults).ok = true := by
  decide +kernel

/-- Effective checkpoint retention never drops below sui-node's minimum of 2 epochs. -/
theorem effectiveCheckpointRetention_ge_two (p : PruningConfig) :
    2 ≤ (effectiveCheckpointRetention p).toNat := by
  unfold effectiveCheckpointRetention
  cases p.numEpochsToRetainForCheckpoints with
  | none => decide
  | some c =>
    by_cases hlt : c < 2
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hle : (2 : UInt64) ≤ c := UInt64.not_lt.mp hlt
      exact UInt64.le_iff_toNat_le.mp hle

/-- Empty or comment-only YAML parses cleanly and preserves `FullnodeConfig.defaults`. -/
theorem parseFullnodeYaml_empty_preserves_defaults :
    parseFullnodeYaml "" = ⟨true, FullnodeConfig.defaults, ""⟩ ∧
    parseFullnodeYaml "# sui-node comment\n\n" = ⟨true, FullnodeConfig.defaults, ""⟩ ∧
    fromYamlDoc YamlDoc.empty = FullnodeConfig.defaults := by
  have hyEmpty : ∀ (txt : String),
      ((forIn (m := Id) [0:(splitLinesBytes txt.toUTF8).size]
        ((none : Option ParseYamlResult), (#[] : Array YamlLine)) (fun i __s =>
          let lineNo := i + 1
          let raw := (splitLinesBytes txt.toUTF8)[i]!
          if (startsWith3 raw 45 45 45 || startsWith3 raw 46 46 46) = true then
            .yield (none, __s.2)
          else if hasTabIndent raw = true then
            .done (some ⟨false, YamlDoc.empty, lineNo, s!"line {lineNo}: tabs are not allowed in YAML indentation"⟩, __s.2)
          else
            let body := trimEndCharBytes (stripCommentBytes raw) 32
            let ind := indentOfBytes body
            if (ind == body.size) = true then .yield (none, __s.2)
            else .yield (none, __s.2.push ⟨ind, body.extract ind body.size, lineNo⟩))).1).isNone = true →
      (forIn (m := Id) [0:(splitLinesBytes txt.toUTF8).size]
        ((none : Option ParseYamlResult), (#[] : Array YamlLine)) (fun i __s =>
          let lineNo := i + 1
          let raw := (splitLinesBytes txt.toUTF8)[i]!
          if (startsWith3 raw 45 45 45 || startsWith3 raw 46 46 46) = true then
            .yield (none, __s.2)
          else if hasTabIndent raw = true then
            .done (some ⟨false, YamlDoc.empty, lineNo, s!"line {lineNo}: tabs are not allowed in YAML indentation"⟩, __s.2)
          else
            let body := trimEndCharBytes (stripCommentBytes raw) 32
            let ind := indentOfBytes body
            if (ind == body.size) = true then .yield (none, __s.2)
            else .yield (none, __s.2.push ⟨ind, body.extract ind body.size, lineNo⟩))).2.size = 0 →
      parseFullnodeYaml txt = ⟨true, FullnodeConfig.defaults, ""⟩ := by
    intro txt h1 h2
    have h1' := Option.isNone_iff_eq_none.mp h1
    have hy : parseYaml txt = ⟨true, YamlDoc.empty, 0, ""⟩ := by
      unfold parseYaml
      dsimp only [Id.run, Bind.bind, Pure.pure]
      rw [h1']
      dsimp only
      rw [h2]
      rfl
    unfold parseFullnodeYaml
    rw [hy]
    rfl
  refine ⟨hyEmpty "" (by decide +kernel) (by decide +kernel),
          hyEmpty "# sui-node comment\n\n" (by decide +kernel) (by decide +kernel),
          rfl⟩

/-- Duration parsing unit conversions (`30s`, `1m`, `500ms`, `2h`) are exact. -/
theorem parseDurationMs_units :
    parseDurationMs "30s" = some 30000 ∧
    parseDurationMs "1m" = some 60000 ∧
    parseDurationMs "500ms" = some 500 ∧
    parseDurationMs "2h" = some 7200000 := by
  decide +kernel

/-- **Sui 1.85.1 `fullnode.yaml` RPC Precedence:**
`rpc.http-address` takes strict precedence over legacy `json-rpc-address` regardless of what
`json-rpc-address` contains; when `rpc.http-address` is `none`, `json-rpc-address` is used. -/
theorem effectiveRpcAddress_http_precedence (cfg : FullnodeConfig) :
    (∀ addr, cfg.rpc.httpAddress = some addr → effectiveRpcAddress cfg = addr) ∧
    (cfg.rpc.httpAddress = none → effectiveRpcAddress cfg = cfg.jsonRpcAddress) := by
  constructor
  · intro addr h; unfold effectiveRpcAddress; rw [h]
  · intro h; unfold effectiveRpcAddress; rw [h]

-- ============================================================================
-- Section 3: `Sui.RpcDisplay` — Display Bomb Bounds, SuiNS Idempotence & VerifySig
-- ============================================================================

/-- **Display Path Parser Bound:** Every parsed dotted path has `1 ≤ segs.size ≤ maxSegs`. -/
theorem parseFieldPath_bound (raw : ByteArray) (maxSegs : Nat) (segs : Array String)
    (h : parseFieldPath raw maxSegs = some segs) :
    1 ≤ segs.size ∧ segs.size ≤ maxSegs := by
  have hinnerInv : ∀ (seg : ByteArray),
      (forIn (m := Id) [0:seg.size] ((none : Option (Option (Array String))), ()) (fun j _ =>
        if (!isIdentChar seg[j]!) = true then .done (some none, ()) else .yield (none, ())) :
          Option (Option (Array String)) × PUnit).1 = none ∨
      (forIn (m := Id) [0:seg.size] ((none : Option (Option (Array String))), ()) (fun j _ =>
        if (!isIdentChar seg[j]!) = true then .done (some none, ()) else .yield (none, ())) :
          Option (Option (Array String)) × PUnit).1 = some none := by
    intro seg
    exact range_forIn_invariant _ _ _
      (fun (sj : Option (Option (Array String)) × PUnit) => sj.1 = none ∨ sj.1 = some none) (Or.inl rfl) (by
      intro j sj _
      by_cases hid : (!isIdentChar seg[j]!) = true
      · simp only [hid, ↓reduceIte]; exact Or.inr trivial
      · simp only [hid, Bool.false_eq_true, ↓reduceIte]; exact Or.inl trivial)
  unfold parseFieldPath at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  generalize trimAsciiBytes raw = trimmed at h
  by_cases h0 : (trimmed.size == 0 || maxSegs == 0) = true
  · simp [h0] at h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    generalize hlr : (forIn (m := Id) [0:trimmed.size] ((none : Option (Option (Array String))), (#[] : Array String), 0) _ :
      Option (Option (Array String)) × Array String × Nat) = lr at h
    have hlrP : lr.1 = none ∨ lr.1 = some none := by
      rw [← hlr]
      exact range_forIn_invariant _ _ _
        (fun (s : Option (Option (Array String)) × Array String × Nat) => s.1 = none ∨ s.1 = some none) (Or.inl rfl) (by
        intro i s _
        by_cases hdot : (trimmed[i]! == 46) = true
        · simp only [hdot, ↓reduceIte]
          by_cases hem : ((trimmed.extract s.2.2 i).size == 0) = true
          · simp only [hem, ↓reduceIte]; exact Or.inr trivial
          · simp only [hem, Bool.false_eq_true, ↓reduceIte]
            rcases hinnerInv (trimmed.extract s.2.2 i) with h1 | h2
            · simp only [h1]
              by_cases hgt : (s.2.1.push (String.fromUTF8! (trimmed.extract s.2.2 i))).size > maxSegs
              · simp only [hgt, ↓reduceIte]; exact Or.inr trivial
              · simp only [hgt, ↓reduceIte]; exact Or.inl trivial
            · simp only [h2]; exact Or.inr trivial
        · simp only [hdot, Bool.false_eq_true, ↓reduceIte]; exact Or.inl trivial)
    rcases hlrP with h1 | h2
    · rw [h1] at h
      dsimp only at h
      by_cases hem : ((trimmed.extract lr.2.2 trimmed.size).size == 0) = true
      · rw [hem] at h; cases h
      · simp only [hem, Bool.false_eq_true, ↓reduceIte] at h
        rcases hinnerInv (trimmed.extract lr.2.2 trimmed.size) with h1' | h2'
        · rw [h1'] at h
          dsimp only at h
          by_cases hguard : ((lr.2.1.push (String.fromUTF8! (trimmed.extract lr.2.2 trimmed.size))).size == 0 ||
              decide ((lr.2.1.push (String.fromUTF8! (trimmed.extract lr.2.2 trimmed.size))).size > maxSegs)) = true
          · rw [hguard] at h; cases h
          · simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hguard
            omega
        · rw [h2'] at h; cases h
    · rw [h2] at h; cases h

/-- **Display Placeholder Expression Depth Bound:**
Every placeholder parsed by `parsePlaceholderExpr` respects BOTH `limits.maxDepth` AND
`limits.maxPathSegments`. -/
theorem parsePlaceholderExpr_bound (raw : ByteArray) (limits : DisplayLimits) (part : TemplatePart)
    (h : parsePlaceholderExpr raw limits = some part) :
    part.maxSegments ≤ limits.maxDepth ∧ part.maxSegments ≤ limits.maxPathSegments := by
  have hpipeBound : ∀ (exprPart : ByteArray) (tf : String) (maxSegs : Nat),
      maxSegs ≤ limits.maxDepth → maxSegs ≤ limits.maxPathSegments →
      (match (forIn (m := Id) [0:exprPart.size] (none : Option Nat) fun i __s =>
          if (exprPart[i]! == 124) = true then .done (some i) else .yield __s : Option Nat) with
        | none =>
          match parseFieldPath exprPart maxSegs with
          | none => none
          | some path => some (TemplatePart.placeholder path none tf)
        | some pi =>
          match parseFieldPath (exprPart.extract 0 pi) maxSegs,
                parseFieldPath (exprPart.extract (pi + 1) exprPart.size) maxSegs with
          | some p1, some p2 => some (TemplatePart.placeholder p1 (some p2) tf)
          | _, _ => none) = some part →
      part.maxSegments ≤ limits.maxDepth ∧ part.maxSegments ≤ limits.maxPathSegments := by
    intro exprPart tf maxSegs hmax1 hmax2 hp
    generalize (forIn (m := Id) [0:exprPart.size] (none : Option Nat) fun i __s =>
      if (exprPart[i]! == 124) = true then .done (some i) else .yield __s) = pipePos at hp
    cases pipePos with
    | none =>
      dsimp only at hp
      cases hpath : parseFieldPath exprPart maxSegs with
      | none => rw [hpath] at hp; cases hp
      | some path =>
        rw [hpath] at hp
        injection hp with hEq; subst hEq
        have hb := parseFieldPath_bound exprPart maxSegs path hpath
        simp only [TemplatePart.maxSegments]
        omega
    | some pi =>
      dsimp only at hp
      cases hp1 : parseFieldPath (exprPart.extract 0 pi) maxSegs with
      | none => rw [hp1] at hp; cases hp
      | some p1 =>
        cases hp2 : parseFieldPath (exprPart.extract (pi + 1) exprPart.size) maxSegs with
        | none => rw [hp1, hp2] at hp; cases hp
        | some p2 =>
          rw [hp1, hp2] at hp
          injection hp with hEq; subst hEq
          have hb1 := parseFieldPath_bound _ maxSegs p1 hp1
          have hb2 := parseFieldPath_bound _ maxSegs p2 hp2
          simp only [TemplatePart.maxSegments]
          split <;> omega
  unfold parsePlaceholderExpr at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  generalize hms : (if limits.maxDepth < limits.maxPathSegments then limits.maxDepth else limits.maxPathSegments) = maxSegs at h
  have hmax1 : maxSegs ≤ limits.maxDepth := by
    rw [← hms]; split <;> omega
  have hmax2 : maxSegs ≤ limits.maxPathSegments := by
    rw [← hms]; split <;> omega
  generalize trimAsciiBytes raw = b at h
  by_cases h0 : (b.size == 0 || maxSegs == 0) = true
  · simp [h0] at h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    generalize (forIn (m := Id) [0:b.size] (none : Option Nat) fun i __s =>
      if (b[i]! == 58) = true then .yield (some i) else .yield __s) = colonPos at h
    cases colonPos with
    | none => exact hpipeBound b "" maxSegs hmax1 hmax2 h
    | some ci =>
      exact hpipeBound (trimAsciiBytes (b.extract 0 ci))
        (String.fromUTF8! (trimAsciiBytes (b.extract (ci + 1) b.size))) maxSegs hmax1 hmax2 h

/-- **Display Template Parser Bounds:**
Whenever `parseTemplate src limits` succeeds, the placeholder count is `≤ limits.maxPlaceholders`
and EVERY emitted part satisfies `part.maxSegments ≤ limits.maxDepth` and
`part.maxSegments ≤ limits.maxPathSegments`. -/
theorem parseTemplate_bounds (src : String) (limits : DisplayLimits)
    (hok : (parseTemplate src limits).ok = true) :
    (parseTemplate src limits).placeholderCount ≤ limits.maxPlaceholders ∧
    ∀ p ∈ (parseTemplate src limits).parts.toList,
      p.maxSegments ≤ limits.maxDepth ∧ p.maxSegments ≤ limits.maxPathSegments := by
  let P (parts : Array TemplatePart) (ph : Nat) : Prop :=
    ph ≤ limits.maxPlaceholders ∧
    ∀ p ∈ parts.toList, p.maxSegments ≤ limits.maxDepth ∧ p.maxSegments ≤ limits.maxPathSegments
  have hPushLit : ∀ (parts : Array TemplatePart) (ph : Nat) (s : String),
      P parts ph → P (parts.push (.literal s)) ph := by
    intro parts ph s ⟨hph, hall⟩
    refine ⟨hph, fun p hp => ?_⟩
    rw [Array.toList_push, List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hall p h1
    · simp only [List.mem_singleton] at h2
      subst h2; simp [TemplatePart.maxSegments]
  have hPushPart : ∀ (parts : Array TemplatePart) (ph : Nat) (part : TemplatePart),
      P parts ph →
      part.maxSegments ≤ limits.maxDepth →
      part.maxSegments ≤ limits.maxPathSegments →
      ph + 1 ≤ limits.maxPlaceholders →
      P (parts.push part) (ph + 1) := by
    intro parts ph part ⟨_, hall⟩ hd hs hph'
    refine ⟨hph', fun p hp => ?_⟩
    rw [Array.toList_push, List.mem_append] at hp
    rcases hp with h1 | h2
    · exact hall p h1
    · simp only [List.mem_singleton] at h2
      subst h2; exact ⟨hd, hs⟩
  unfold parseTemplate at hok ⊢
  dsimp only [Id.run, Bind.bind, Pure.pure] at hok ⊢
  generalize src.toUTF8 = raw at hok ⊢
  have hinnerInv : ∀ (j0 : Nat),
      match (forIn (m := Id) [0:raw.size] ((none : Option ParseTemplateResult), j0, false) (fun _ stj =>
        if stj.2.1 >= raw.size then .done (none, stj.2.1, stj.2.2)
        else if (raw[stj.2.1]! == 123) = true then .done (some ⟨false, #[], 0, "nested '{' in display template"⟩, stj.2.1, stj.2.2)
        else if (raw[stj.2.1]! == 125) = true then .done (none, stj.2.1, true)
        else .yield (none, stj.2.1 + 1, stj.2.2)) : Option ParseTemplateResult × Nat × Bool).1 with
      | some r => r.ok = false | none => True := by
    intro j0
    have h : (forIn (m := Id) [0:raw.size] ((none : Option ParseTemplateResult), j0, false) (fun _ stj =>
        if stj.2.1 >= raw.size then .done (none, stj.2.1, stj.2.2)
        else if (raw[stj.2.1]! == 123) = true then .done (some ⟨false, #[], 0, "nested '{' in display template"⟩, stj.2.1, stj.2.2)
        else if (raw[stj.2.1]! == 125) = true then .done (none, stj.2.1, true)
        else .yield (none, stj.2.1 + 1, stj.2.2)) : Option ParseTemplateResult × Nat × Bool).1 = none ∨
        (match (forIn (m := Id) [0:raw.size] ((none : Option ParseTemplateResult), j0, false) (fun _ stj =>
          if stj.2.1 >= raw.size then .done (none, stj.2.1, stj.2.2)
          else if (raw[stj.2.1]! == 123) = true then .done (some ⟨false, #[], 0, "nested '{' in display template"⟩, stj.2.1, stj.2.2)
          else if (raw[stj.2.1]! == 125) = true then .done (none, stj.2.1, true)
          else .yield (none, stj.2.1 + 1, stj.2.2)) : Option ParseTemplateResult × Nat × Bool).1 with
        | some r => r.ok = false | none => True) :=
      range_forIn_invariant2 _ _ _
        (fun (sj : Option ParseTemplateResult × Nat × Bool) => sj.1 = none)
        (fun (sj : Option ParseTemplateResult × Nat × Bool) =>
          match sj.1 with | some r => r.ok = false | none => True)
        rfl (by
          intro _ sj _
          by_cases hjge : sj.2.1 >= raw.size
          · simp only [hjge, ↓reduceIte]
          · simp only [hjge, ↓reduceIte]
            by_cases hj1 : (raw[sj.2.1]! == 123) = true
            · simp only [hj1, ↓reduceIte]
            · simp only [hj1, Bool.false_eq_true, ↓reduceIte]
              by_cases hj2 : (raw[sj.2.1]! == 125) = true
              · simp only [hj2, ↓reduceIte]
              · simp only [hj2, Bool.false_eq_true, ↓reduceIte])
    rcases h with h1 | h2
    · rw [h1]; trivial
    · exact h2
  generalize hres : (forIn (m := Id) [0:raw.size + 1]
    ((none : Option ParseTemplateResult), (#[] : Array TemplatePart), ByteArray.emptyWithCapacity 64, 0, 0) _ :
      Option ParseTemplateResult × Array TemplatePart × ByteArray × Nat × Nat) = res at hok ⊢
  have hresInv :
      (res.1 = none ∧ P res.2.1 res.2.2.2.1) ∨
      (match res.1 with | some r => r.ok = false | none => P res.2.1 res.2.2.2.1) := by
    rw [← hres]
    exact range_forIn_invariant2 _ _ _
      (fun (s : Option ParseTemplateResult × Array TemplatePart × ByteArray × Nat × Nat) =>
        s.1 = none ∧ P s.2.1 s.2.2.2.1)
      (fun (s : Option ParseTemplateResult × Array TemplatePart × ByteArray × Nat × Nat) =>
        match s.1 with | some r => r.ok = false | none => P s.2.1 s.2.2.2.1)
      ⟨rfl, Nat.zero_le _, fun _ hm => by cases hm⟩ (by
        intro _ s ⟨_, hps⟩
        by_cases hge : s.2.2.2.2 >= raw.size
        · simp only [hge, ↓reduceIte]; exact hps
        · simp only [hge, ↓reduceIte]
          by_cases hc1 : (raw[s.2.2.2.2]! == 123) = true
          · simp only [hc1, ↓reduceIte]
            by_cases hesc : (decide (s.2.2.2.2 + 1 < raw.size) && (raw[s.2.2.2.2 + 1]! == 123)) = true
            · simp only [hesc, ↓reduceIte]; exact ⟨trivial, hps⟩
            · simp only [hesc, Bool.false_eq_true, ↓reduceIte]
              have hi := hinnerInv (s.2.2.2.2 + 1)
              generalize (forIn (m := Id) [0:raw.size] ((none : Option ParseTemplateResult), s.2.2.2.2 + 1, false) _) = rj at hi ⊢
              by_cases hlit0 : s.2.2.1.size > 0
              · simp only [hlit0, ↓reduceIte]
                have hp1 := hPushLit s.2.1 s.2.2.2.1 (String.fromUTF8! s.2.2.1) hps
                cases hrj1 : rj.1 with
                | some ret => rw [hrj1] at hi; exact hi
                | none =>
                  dsimp only
                  by_cases hfc : (!rj.2.2) = true
                  · simp only [hfc, ↓reduceIte]
                  · simp only [hfc, Bool.false_eq_true, ↓reduceIte]
                    by_cases hph : s.2.2.2.1 >= limits.maxPlaceholders
                    · simp only [hph, ↓reduceIte]
                    · simp only [hph, ↓reduceIte]
                      cases hpe : parsePlaceholderExpr (raw.extract (s.2.2.2.2 + 1) rj.2.1) limits with
                      | none => rfl
                      | some part =>
                        have hpb := parsePlaceholderExpr_bound _ limits part hpe
                        exact ⟨rfl, hPushPart _ s.2.2.2.1 part hp1 hpb.1 hpb.2 (by omega)⟩
              · simp only [hlit0, ↓reduceIte]
                cases hrj1 : rj.1 with
                | some ret => rw [hrj1] at hi; exact hi
                | none =>
                  dsimp only
                  by_cases hfc : (!rj.2.2) = true
                  · simp only [hfc, ↓reduceIte]
                  · simp only [hfc, Bool.false_eq_true, ↓reduceIte]
                    by_cases hph : s.2.2.2.1 >= limits.maxPlaceholders
                    · simp only [hph, ↓reduceIte]
                    · simp only [hph, ↓reduceIte]
                      cases hpe : parsePlaceholderExpr (raw.extract (s.2.2.2.2 + 1) rj.2.1) limits with
                      | none => rfl
                      | some part =>
                        have hpb := parsePlaceholderExpr_bound _ limits part hpe
                        exact ⟨rfl, hPushPart _ s.2.2.2.1 part hps hpb.1 hpb.2 (by omega)⟩
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
            by_cases hc2 : (raw[s.2.2.2.2]! == 125) = true
            · simp only [hc2, ↓reduceIte]
              by_cases hesc2 : (decide (s.2.2.2.2 + 1 < raw.size) && (raw[s.2.2.2.2 + 1]! == 125)) = true
              · simp only [hesc2, ↓reduceIte]; exact ⟨trivial, hps⟩
              · simp only [hesc2, Bool.false_eq_true, ↓reduceIte]
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hps⟩)
  have hpd : match res.1 with | some r => r.ok = false | none => P res.2.1 res.2.2.2.1 := by
    rcases hresInv with ⟨h1, hp⟩ | hd
    · simp [h1, hp]
    · exact hd
  cases hres1 : res.1 with
  | some r =>
    simp only [hres1] at hpd hok
    rw [hpd] at hok; cases hok
  | none =>
    simp only [hres1] at hpd ⊢
    by_cases hlit : res.2.2.1.size > 0
    · simp only [hlit, ↓reduceIte]
      exact hPushLit res.2.1 res.2.2.2.1 _ hpd
    · simp only [hlit, ↓reduceIte]
      exact hpd

/-- **Anti-Expansion-Bomb Bound (`renderTemplateBounded`):**
For ANY template string `src`, ANY field map `fields`, ANY `limits`, and ANY byte budget `maxBytes`,
the rendered string NEVER exceeds `maxBytes` UTF-8 bytes! -/
theorem renderTemplateBounded_size_bound (src : String) (fields : Array (String × String))
    (limits : DisplayLimits) (maxBytes : Nat) :
    (renderTemplateBounded src fields limits maxBytes).value.utf8ByteSize ≤ maxBytes := by
  unfold renderTemplateBounded
  dsimp only [Id.run, Bind.bind, Pure.pure]
  by_cases hnotok : (!(parseTemplate src limits).ok) = true
  · simp [hnotok]
  · simp only [hnotok, Bool.false_eq_true, ↓reduceIte]
    rw [array_forIn_eq_toList]
    generalize hres : (forIn (m := Id) (parseTemplate src limits).parts.toList ((none : Option RenderOneResult), "") _ :
      Option RenderOneResult × String) = res
    have hinv :
        (res.1 = none ∧ res.2.utf8ByteSize ≤ maxBytes) ∨
        (match res.1 with | some r => r.value.utf8ByteSize ≤ maxBytes | none => res.2.utf8ByteSize ≤ maxBytes) := by
      rw [← hres]
      exact list_forIn_invariant2 _ _ _
        (fun (s : Option RenderOneResult × String) => s.1 = none ∧ s.2.utf8ByteSize ≤ maxBytes)
        (fun (s : Option RenderOneResult × String) =>
          match s.1 with | some r => r.value.utf8ByteSize ≤ maxBytes | none => s.2.utf8ByteSize ≤ maxBytes)
        ⟨rfl, by simp⟩ (by
          intro part s ⟨_, hout⟩
          cases part with
          | literal txt =>
            dsimp only
            by_cases hov : s.2.utf8ByteSize + txt.utf8ByteSize > maxBytes
            · simp [hov]
            · simp only [hov, ↓reduceIte]
              refine ⟨trivial, ?_⟩
              rw [String.utf8ByteSize_append]; omega
          | placeholder path fb transform =>
            dsimp only
            cases hres1 : resolveFieldPath fields path with
            | none =>
              dsimp only
              cases fb with
              | none => simp
              | some fbPath =>
                dsimp only
                cases hfb : resolveFieldPath fields fbPath with
                | none => simp
                | some rawVal =>
                  dsimp only
                  cases applyTransform rawVal transform with
                  | none => simp
                  | some tv =>
                    dsimp only
                    by_cases hov : s.2.utf8ByteSize + tv.utf8ByteSize > maxBytes
                    · simp [hov]
                    · simp only [hov, ↓reduceIte]
                      refine ⟨trivial, ?_⟩
                      rw [String.utf8ByteSize_append]; omega
            | some rawVal =>
              dsimp only
              cases applyTransform rawVal transform with
              | none => simp
              | some tv =>
                dsimp only
                by_cases hov : s.2.utf8ByteSize + tv.utf8ByteSize > maxBytes
                · simp [hov]
                · simp only [hov, ↓reduceIte]
                  refine ⟨trivial, ?_⟩
                  rw [String.utf8ByteSize_append]; omega)
    cases hres1 : res.1 with
    | some r =>
      simp only [hres1] at hinv ⊢
      rcases hinv with ⟨hf, _⟩ | hd
      · cases hf
      · exact hd
    | none =>
      simp only [hres1] at hinv ⊢
      rcases hinv with ⟨_, hb⟩ | hd
      · exact hb
      · exact hd

/-- **Anti-Expansion-Bomb Bound (`renderTemplate`):**
Rendered output NEVER exceeds `limits.maxOutputSize` bytes. -/
theorem renderTemplate_output_bound (src : String) (fields : Array (String × String))
    (limits : DisplayLimits) :
    (renderTemplate src fields limits).value.utf8ByteSize ≤ limits.maxOutputSize :=
  renderTemplateBounded_size_bound src fields limits limits.maxOutputSize

/-- **Aggregate Display Output Cap (`renderDisplay`):**
The SUM of UTF-8 byte lengths across ALL rendered fields in `renderDisplay` NEVER exceeds
`limits.maxOutputSize`! -/
theorem renderDisplay_total_output_bound (templates fields : Array (String × String))
    (limits : DisplayLimits) :
    ((renderDisplay templates fields limits).rendered.toList.map (fun p => p.2.utf8ByteSize)).sum ≤
      limits.maxOutputSize := by
  unfold renderDisplay
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [array_forIn_eq_toList]
  generalize hres : (forIn (m := Id) templates.toList ((none : Option DisplayResult), #[], #[], #[], 0) _ :
    Option DisplayResult × Array String × Array (String × String) × Array (String × String) × Nat) = res
  have hinv :
      (res.1 = none ∧
        (res.2.2.1.toList.map (fun p => p.2.utf8ByteSize)).sum = res.2.2.2.2 ∧
        res.2.2.2.2 ≤ limits.maxOutputSize) ∨
      (match res.1 with
        | some d => (d.rendered.toList.map (fun p => p.2.utf8ByteSize)).sum ≤ limits.maxOutputSize
        | none => (res.2.2.1.toList.map (fun p => p.2.utf8ByteSize)).sum ≤ limits.maxOutputSize) := by
    rw [← hres]
    exact list_forIn_invariant2 _ _ _
      (fun (s : Option DisplayResult × Array String × Array (String × String) × Array (String × String) × Nat) =>
        s.1 = none ∧
        (s.2.2.1.toList.map (fun p => p.2.utf8ByteSize)).sum = s.2.2.2.2 ∧
        s.2.2.2.2 ≤ limits.maxOutputSize)
      (fun (s : Option DisplayResult × Array String × Array (String × String) × Array (String × String) × Nat) =>
        match s.1 with
        | some d => (d.rendered.toList.map (fun p => p.2.utf8ByteSize)).sum ≤ limits.maxOutputSize
        | none => (s.2.2.1.toList.map (fun p => p.2.utf8ByteSize)).sum ≤ limits.maxOutputSize)
      ⟨rfl, by simp, Nat.zero_le _⟩ (by
        intro entry s ⟨_, hsum, hle⟩
        by_cases hn : (entry.1 == "") = true
        · simp [hn]
        · simp only [hn, Bool.false_eq_true, ↓reduceIte]
          by_cases hdup : hasNameIn s.2.1 entry.1 = true
          · simp [hdup]
          · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
            generalize renderTemplateBounded entry.2 fields limits (limits.maxOutputSize - s.2.2.2.2) = r
            by_cases hrok : r.ok = true
            · simp only [hrok, ↓reduceIte]
              by_cases hov : s.2.2.2.2 + r.value.utf8ByteSize > limits.maxOutputSize
              · simp [hov]
              · simp only [hov, ↓reduceIte]
                refine ⟨trivial, ?_, by omega⟩
                rw [Array.toList_push, List.map_append, List.sum_append, hsum]; simp
            · simp only [hrok, Bool.false_eq_true, ↓reduceIte]
              by_cases hbig : (r.error == "Display produces too much output") = true
              · simp [hbig]
              · simp only [hbig, Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, hsum, hle⟩)
  cases hres1 : res.1 with
  | some d =>
    simp only [hres1] at hinv ⊢
    rcases hinv with ⟨hf, _⟩ | hd
    · cases hf
    · exact hd
  | none =>
    simp only [hres1] at hinv ⊢
    rcases hinv with ⟨_, hsum, hle⟩ | hd
    · rw [hsum]; exact hle
    · exact hd

/-- Every dynamic field ID, Display object ID, SuiNS record ID, and SuiNS reverse ID is 32 bytes. -/
theorem dynamicFieldId_and_suinsIds_size (parent tag key structTag addr : ByteArray)
    (cfg : SuinsConfig) (labels : Array ByteArray) :
    (deriveDynamicFieldId parent tag key).size = 32 ∧
    (displayObjectId structTag).size = 32 ∧
    (cfg.recordFieldId labels).size = 32 ∧
    (cfg.reverseFieldId addr).size = 32 := by
  refine ⟨blake2b_hash256_size _, ?_, ?_, ?_⟩
  · unfold displayObjectId; exact blake2b_hash256_size _
  · unfold SuinsConfig.recordFieldId; exact blake2b_hash256_size _
  · unfold SuinsConfig.reverseFieldId; exact blake2b_hash256_size _

-- ------------------------------------------------------------------ SuiNS Normalization Idempotence

private theorem isValidLabelByte_props {c : UInt8} (h : isValidLabelByte c = true) :
    c < 0x80 ∧ asciiLowerByte c = c ∧ c ≠ 46 ∧ c ≠ 42 ∧ c ≠ 64 := by
  revert c h; decide

/-- **SuiNS Label Validation Soundness:** Every label accepted by `isValidLabelBytes` has length
`1..63`, no leading/trailing `-`, and every byte in `[a-z0-9-]`. -/
theorem isValidLabelBytes_sound (l : ByteArray) (h : isValidLabelBytes l = true) :
    1 ≤ l.size ∧ l.size ≤ 63 ∧ l[0]! ≠ 45 ∧ l[l.size - 1]! ≠ 45 ∧
    ∀ i, i < l.size → isValidLabelByte l[i]! = true := by
  unfold isValidLabelBytes at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  by_cases hlen : (decide (l.size < minLabelLength) || decide (l.size > maxLabelLength)) = true
  · simp [hlen] at h
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    have hlen' : 1 ≤ l.size ∧ l.size ≤ 63 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlen
      unfold minLabelLength maxLabelLength at hlen
      omega
    by_cases hdash : ((l[0]! == 45) || (l[l.size - 1]! == 45)) = true
    · simp [hdash] at h
    · simp only [hdash, Bool.false_eq_true, ↓reduceIte] at h
      have hdash' : l[0]! ≠ 45 ∧ l[l.size - 1]! ≠ 45 := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdash
        exact hdash
      refine ⟨hlen'.1, hlen'.2, hdash'.1, hdash'.2, ?_⟩
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
      have hlist : ∀ (xs : List Nat),
          (forIn (m := Id) xs ((none : Option Bool), ()) (fun i _ =>
              if (!isValidLabelByte l[i]!) = true then .done (some false, ()) else .yield (none, ())) : Option Bool × PUnit).1 =
            if xs.all (fun i => isValidLabelByte l[i]!) then none else some false := by
        intro xs
        induction xs with
        | nil => rfl
        | cons a as ih =>
          rw [List.forIn_cons, List.all_cons]
          simp only [pure, Bind.bind]
          cases hva : isValidLabelByte l[a]!
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
            exact ih
      rw [hlist] at h
      by_cases hall : ∀ x, x < l.size → isValidLabelByte l[x]! = true
      · exact hall
      · simp [hall] at h

/-- **SuiNS Label Rejection:** Empty labels, >63-byte labels, and leading/trailing hyphen labels
are unconditionally rejected. -/
theorem isValidLabelBytes_rejects_invalid (l : ByteArray) :
    (l.size = 0 ∨ l.size > 63 → isValidLabelBytes l = false) ∧
    (l.size > 0 → (l[0]! = 45 ∨ l[l.size - 1]! = 45) → isValidLabelBytes l = false) := by
  constructor
  · intro h
    cases hv : isValidLabelBytes l
    · rfl
    · have hs := isValidLabelBytes_sound l hv; omega
  · intro hpos hdash
    cases hv : isValidLabelBytes l
    · rfl
    · have hs := isValidLabelBytes_sound l hv
      rcases hdash with h1 | h2
      · exact absurd h1 hs.2.2.1
      · exact absurd h2 hs.2.2.2.1

private theorem lowercaseBytes_id_of_fixed (b : ByteArray)
    (h : ∀ i, i < b.size → asciiLowerByte b[i]! = b[i]!) :
    lowercaseBytes b = b := by
  unfold lowercaseBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [range_forIn_yield, range_zero_size]
  have hfold : ∀ (k : Nat) (hk : k ≤ b.size),
      (List.range' 0 k 1).foldl (fun out i => out.push (asciiLowerByte b[i]!)) (ByteArray.emptyWithCapacity b.size) =
      b.extract 0 k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range'_zero, List.foldl_nil]
      apply byteArray_ext_getBang
      · rw [byteArray_size_emptyWithCapacity, ByteArray.size_extract]; omega
      · intro i hi; rw [byteArray_size_emptyWithCapacity] at hi; omega
    | succ k ih =>
      intro hk
      have hcat : List.range' 0 (k + 1) 1 = List.range' 0 k 1 ++ [k] := by
        simpa using (List.range'_concat (s := 0) (n := k) (step := 1))
      rw [hcat, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), h k (by omega)]
      apply byteArray_ext_getBang
      · rw [ByteArray.size_push, ByteArray.size_extract, ByteArray.size_extract]; omega
      · intro i hi
        have hsz : (b.extract 0 k).size = k := by rw [ByteArray.size_extract]; omega
        have hi' : i < k + 1 := by rw [ByteArray.size_push, hsz] at hi; omega
        rw [byteArray_extract_getBang (by omega) (by omega)]
        simp only [Nat.zero_add]
        by_cases hilt : i < k
        · rw [byteArray_getBang_push_lt (by omega)]
          rw [byteArray_extract_getBang (by omega) (by omega)]
          simp
        · have heq : i = k := by omega
          subst heq
          have hpe := byteArray_getBang_push_eq (b := b.extract 0 i) (x := b[i]!)
          rw [hsz] at hpe
          exact hpe
  rw [hfold b.size (Nat.le_refl _)]
  apply byteArray_ext_getBang
  · rw [ByteArray.size_extract]; omega
  · intro i hi
    have hib : i < b.size := by rw [ByteArray.size_extract] at hi; omega
    rw [byteArray_extract_getBang (by omega) (Nat.le_refl _)]
    simp

private theorem findByte_none_of_forall_ne (b : ByteArray) (t : UInt8)
    (h : ∀ i, i < b.size → b[i]! ≠ t) : findByte b t = none := by
  unfold findByte
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
  have haux : ∀ (xs : List Nat), (∀ i ∈ xs, i < b.size) →
      (forIn (m := Id) xs ((none : Option (Option Nat)), ()) (fun i _ =>
        if (b[i]! == t) = true then .done (some (some i), ()) else .yield (none, ())) : Option (Option Nat) × PUnit).1 = none := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hall
      rw [List.forIn_cons]; simp only [pure, Bind.bind]
      have ha : a < b.size := hall a (List.mem_cons_self ..)
      have hbf : (b[a]! == t) = false := beq_false_of_ne (h a ha)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun i hi => hall i (List.mem_cons_of_mem a hi))
  have h1 := haux (List.range' 0 b.size 1) (fun i hi => by
    obtain ⟨k, hk, heq⟩ := List.mem_range'.mp hi; omega)
  rw [h1]

private def splitStep (sep : UInt8) (st : Array ByteArray × ByteArray) (c : UInt8) :
    Array ByteArray × ByteArray :=
  if c == sep then (st.1.push st.2, ByteArray.empty) else (st.1, st.2.push c)

private theorem splitByte_eq_foldl (b : ByteArray) (sep : UInt8) :
    splitByte b sep =
      let r := b.data.toList.foldl (splitStep sep) (#[], ByteArray.empty)
      r.1.push r.2 := by
  unfold splitByte
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hfun : (fun (i : Nat) (__s : Array ByteArray × ByteArray) =>
      if (b[i]! == sep) = true then (ForInStep.yield (__s.1.push __s.2, ByteArray.empty) : Id (ForInStep (Array ByteArray × ByteArray)))
      else ForInStep.yield (__s.1, __s.2.push b[i]!)) =
      (fun (i : Nat) (__s : Array ByteArray × ByteArray) =>
        (ForInStep.yield (if (b[i]! == sep) = true then (__s.1.push __s.2, ByteArray.empty) else (__s.1, __s.2.push b[i]!)) :
          Id (ForInStep (Array ByteArray × ByteArray)))) := by
    funext i __s; split <;> rfl
  rw [hfun, range_forIn_yield, range_zero_size]
  have hstep_eq : ∀ (k : Nat) (hk : k ≤ b.size) (init : Array ByteArray × ByteArray),
      (List.range' 0 k 1).foldl (fun st i =>
        if (b[i]! == sep) = true then (st.1.push st.2, ByteArray.empty) else (st.1, st.2.push b[i]!)) init =
      (b.data.toList.take k).foldl (splitStep sep) init := by
    intro k
    induction k with
    | zero => intro _ init; simp
    | succ k ih =>
      intro hk init
      have hcat : List.range' 0 (k + 1) 1 = List.range' 0 k 1 ++ [k] := by
        simpa using (List.range'_concat (s := 0) (n := k) (step := 1))
      have htake : b.data.toList.take (k + 1) = b.data.toList.take k ++ [b[k]!] := by
        have hklt : k < b.data.toList.length := by change k < b.size; omega
        rw [List.take_succ_eq_append_getElem hklt, byteArray_getBang_eq (by omega : k < b.size)]
        rfl
      rw [hcat, htake, List.foldl_append, List.foldl_append, ih (by omega) init]
      simp [splitStep]
  have htakeAll : b.data.toList.take b.size = b.data.toList :=
    List.take_of_length_le (Nat.le_refl _)
  have hmain := hstep_eq b.size (Nat.le_refl _) (#[], ByteArray.empty)
  rw [htakeAll] at hmain
  dsimp only
  rw [← hmain]

private theorem foldl_splitStep_no_sep (l : ByteArray) (sep : UInt8)
    (hno : ∀ i, i < l.size → l[i]! ≠ sep) (out : Array ByteArray) (cur : ByteArray) :
    l.data.toList.foldl (splitStep sep) (out, cur) = (out, cur ++ l) := by
  have hgen : ∀ (k : Nat) (hk : k ≤ l.size),
      (l.data.toList.take k).foldl (splitStep sep) (out, cur) = (out, cur ++ l.extract 0 k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hklt : k < l.data.toList.length := by change k < l.size; omega
      have htake : l.data.toList.take (k + 1) = l.data.toList.take k ++ [l[k]!] := by
        rw [List.take_succ_eq_append_getElem hklt, byteArray_getBang_eq (by omega : k < l.size)]
        rfl
      rw [htake, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      unfold splitStep
      have hbf : (l[k]! == sep) = false := beq_false_of_ne (hno k (by omega))
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply byteArray_ext_getBang
      · rw [ByteArray.size_push, ByteArray.size_append, ByteArray.size_append,
            ByteArray.size_extract, ByteArray.size_extract]; omega
      · intro i hi
        have hsz0 : (cur ++ l.extract 0 k).size = cur.size + k := by
          rw [ByteArray.size_append, ByteArray.size_extract]; omega
        by_cases hic : i < cur.size
        · rw [byteArray_getBang_push_lt (by omega), byteArray_getBang_append_left hic,
              byteArray_getBang_append_left hic]
        · by_cases hik : i < cur.size + k
          · rw [byteArray_getBang_push_lt (by omega)]
            have h1 : i = cur.size + (i - cur.size) := by omega
            rw [h1, byteArray_getBang_append_right (by rw [ByteArray.size_extract]; omega),
                byteArray_getBang_append_right (by rw [ByteArray.size_extract]; omega),
                byteArray_extract_getBang (by omega) (by omega),
                byteArray_extract_getBang (by omega) (by omega)]
          · have heq : i = cur.size + k := by rw [ByteArray.size_push, hsz0] at hi; omega
            subst heq
            have hpe := byteArray_getBang_push_eq (b := cur ++ l.extract 0 k) (x := l[k]!)
            rw [hsz0] at hpe
            rw [hpe, byteArray_getBang_append_right (by rw [ByteArray.size_extract]; omega),
                byteArray_extract_getBang (by omega) (by omega)]
            simp only [Nat.zero_add]
  have htakeAll : l.data.toList.take l.size = l.data.toList := List.take_of_length_le (Nat.le_refl _)
  have hextAll : l.extract 0 l.size = l := by
    apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [byteArray_extract_getBang (by rw [ByteArray.size_extract] at hi; omega) (Nat.le_refl _)]
      simp
  have h := hgen l.size (Nat.le_refl _)
  rw [htakeAll, hextAll] at h
  exact h

private theorem joinDotBytes_props (labels : Array ByteArray)
    (hpos : labels.size > 0)
    (hvalid : ∀ l ∈ labels.toList, isValidLabelBytes l = true) :
    let j := joinDotBytes labels
    j.size > 0 ∧
    (∀ i, i < j.size → j[i]! < 0x80 ∧ asciiLowerByte j[i]! = j[i]! ∧ j[i]! ≠ 42 ∧ j[i]! ≠ 64) ∧
    splitByte j 46 = labels := by
  dsimp only
  unfold joinDotBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hfun : (fun (i : Nat) (__s : ByteArray) =>
      if i > 0 then (ForInStep.yield (__s.push 46 ++ labels[i]!) : Id (ForInStep ByteArray))
      else ForInStep.yield (__s ++ labels[i]!)) =
      (fun (i : Nat) (__s : ByteArray) =>
        (ForInStep.yield (if i > 0 then __s.push 46 ++ labels[i]! else __s ++ labels[i]!) : Id (ForInStep ByteArray))) := by
    funext i __s; split <;> rfl
  rw [hfun, range_forIn_yield, range_zero_size]
  have hinv : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ labels.size),
      let b := (List.range' 0 k 1).foldl (fun out i =>
        if i > 0 then out.push 46 ++ labels[i]! else out ++ labels[i]!) (ByteArray.emptyWithCapacity 64)
      b.size > 0 ∧
      (∀ i, i < b.size → b[i]! < 0x80 ∧ asciiLowerByte b[i]! = b[i]! ∧ b[i]! ≠ 42 ∧ b[i]! ≠ 64) ∧
      b.data.toList.foldl (splitStep 46) (#[], ByteArray.empty) =
        (labels.extract 0 (k - 1), labels[k - 1]!) := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro hk1 hk2
      have hcat : List.range' 0 (k + 1) 1 = List.range' 0 k 1 ++ [k] := by
        simpa using (List.range'_concat (s := 0) (n := k) (step := 1))
      have hl_mem : labels[k]! ∈ labels.toList := by
        rw [getElem!_pos labels k (by omega)]
        exact Array.mem_toList_iff.mpr (Array.getElem_mem (by omega : k < labels.size))
      have hl_val := isValidLabelBytes_sound labels[k]! (hvalid _ hl_mem)
      have hl_props : ∀ i, i < labels[k]!.size →
          labels[k]![i]! < 0x80 ∧ asciiLowerByte labels[k]![i]! = labels[k]![i]! ∧
          labels[k]![i]! ≠ 46 ∧ labels[k]![i]! ≠ 42 ∧ labels[k]![i]! ≠ 64 :=
        fun i hi => isValidLabelByte_props (hl_val.2.2.2.2 i hi)
      cases k with
      | zero =>
        simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil,
          gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
        have hemp : ByteArray.emptyWithCapacity 64 ++ labels[0]! = labels[0]! := by
          apply byteArray_ext_getBang
          · rw [ByteArray.size_append, byteArray_size_emptyWithCapacity]; omega
          · intro i hi
            have hi' : i < labels[0]!.size := by
              rw [ByteArray.size_append, byteArray_size_emptyWithCapacity] at hi; omega
            have h0sz : (ByteArray.emptyWithCapacity 64).size = 0 := byteArray_size_emptyWithCapacity 64
            have := byteArray_getBang_append_right (a := ByteArray.emptyWithCapacity 64) (b := labels[0]!) hi'
            simpa [h0sz] using this
        rw [hemp]
        refine ⟨by omega, fun i hi => by
          have hp := hl_props i hi
          exact ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩, ?_⟩
        rw [foldl_splitStep_no_sep labels[0]! 46 (fun i hi => (hl_props i hi).2.2.1)]
        simp
      | succ m =>
        have hprev := ih (by omega) (by omega)
        dsimp only at hprev ⊢
        rw [hcat, List.foldl_append, List.foldl_cons, List.foldl_nil]
        let prev := (List.range' 0 (m + 1) 1).foldl (fun out i =>
          if i > 0 then out.push 46 ++ labels[i]! else out ++ labels[i]!) (ByteArray.emptyWithCapacity 64)
        have hgt : m + 1 > 0 := by omega
        simp only [hgt, ↓reduceIte]
        change ((prev.push 46) ++ labels[m + 1]!).size > 0 ∧
          (∀ i, i < ((prev.push 46) ++ labels[m + 1]!).size →
            ((prev.push 46) ++ labels[m + 1]!)[i]! < 0x80 ∧
            asciiLowerByte ((prev.push 46) ++ labels[m + 1]!)[i]! = ((prev.push 46) ++ labels[m + 1]!)[i]! ∧
            ((prev.push 46) ++ labels[m + 1]!)[i]! ≠ 42 ∧
            ((prev.push 46) ++ labels[m + 1]!)[i]! ≠ 64) ∧
          ((prev.push 46) ++ labels[m + 1]!).data.toList.foldl (splitStep 46) (#[], ByteArray.empty) =
            (labels.extract 0 (m + 1 + 1 - 1), labels[m + 1 + 1 - 1]!)
        refine ⟨?_, ?_, ?_⟩
        · rw [ByteArray.size_append, ByteArray.size_push]; omega
        · intro i hi
          rw [ByteArray.size_append, ByteArray.size_push] at hi
          by_cases hip : i < prev.size
          · rw [byteArray_getBang_append_left (by rw [ByteArray.size_push]; omega),
                byteArray_getBang_push_lt hip]
            exact hprev.2.1 i hip
          · by_cases hdot : i = prev.size
            · subst hdot
              rw [byteArray_getBang_append_left (by rw [ByteArray.size_push]; omega),
                  byteArray_getBang_push_eq]
              decide
            · have hi2 : i - (prev.size + 1) < labels[m + 1]!.size := by omega
              have hidx : i = (prev.push 46).size + (i - (prev.size + 1)) := by
                rw [ByteArray.size_push]; omega
              rw [hidx, byteArray_getBang_append_right hi2]
              have hp := hl_props _ hi2
              exact ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
        · have hlistApp : ((prev.push 46) ++ labels[m + 1]!).data.toList =
              prev.data.toList ++ [46] ++ labels[m + 1]!.data.toList := by
            simp [ByteArray.data_append, ByteArray.push]
          rw [hlistApp, List.foldl_append, List.foldl_append, hprev.2.2]
          simp only [List.foldl_cons, List.foldl_nil, splitStep, beq_self_eq_true, ↓reduceIte]
          rw [foldl_splitStep_no_sep labels[m + 1]! 46 (fun i hi => (hl_props i hi).2.2.1)]
          have hpushExt : (labels.extract 0 m).push labels[m]! = labels.extract 0 (m + 1) := by
            apply Array.ext
            · simp [Array.size_extract]; omega
            · intro i h1 h2
              rw [Array.size_push, Array.size_extract] at h1
              by_cases him : i < m
              · rw [Array.getElem_push_lt (by rw [Array.size_extract]; omega)]
                simp [Array.getElem_extract]
              · have heq : i = m := by omega
                have hsz : (labels.extract 0 m).size = m := by rw [Array.size_extract]; omega
                have hpe : ((labels.extract 0 m).push labels[m]!)[m]'(by rw [Array.size_push, hsz]; omega) = labels[m]! := by
                  have := Array.getElem_push_eq (xs := labels.extract 0 m) (x := labels[m]!)
                  simpa [hsz] using this
                simp only [heq, Array.getElem_extract, Nat.zero_add]
                rw [hpe, getElem!_pos labels m (by omega)]
          have hempApp : ByteArray.empty ++ labels[m + 1]! = labels[m + 1]! := by simp
          simp only [Nat.add_sub_cancel]
          rw [hpushExt, hempApp]
  have hfull := hinv labels.size (by omega) (Nat.le_refl _)
  dsimp only at hfull
  refine ⟨hfull.1, hfull.2.1, ?_⟩
  rw [splitByte_eq_foldl]
  dsimp only
  rw [hfull.2.2]
  apply Array.ext
  · simp [Array.size_push]; omega
  · intro i h1 h2
    by_cases him : i < labels.size - 1
    · rw [Array.getElem_push_lt (by rw [Array.size_extract]; omega)]
      simp
    · have heq : i = labels.size - 1 := by omega
      have hsz : (labels.extract 0 (labels.size - 1)).size = labels.size - 1 := by
        rw [Array.size_extract]; omega
      have hpe : ((labels.extract 0 (labels.size - 1)).push labels[labels.size - 1]!)[labels.size - 1]'(by
          rw [Array.size_push, hsz]; omega) = labels[labels.size - 1]! := by
        have := Array.getElem_push_eq (xs := labels.extract 0 (labels.size - 1)) (x := labels[labels.size - 1]!)
        simpa [hsz] using this
      simp only [heq]
      rw [hpe, getElem!_pos labels (labels.size - 1) (by omega)]

private theorem parseDomainLabelsBytes_spec (raw : ByteArray) (labels : Array ByteArray)
    (h : parseDomainLabelsBytes raw = some labels) :
    2 ≤ labels.size ∧
    (∀ l ∈ labels.toList, isValidLabelBytes l = true) ∧
    (joinDotBytes labels).size ≤ maxDomainLength := by
  have hallEq : ∀ (ls : List ByteArray),
      (forIn (m := Id) ls ((none : Option (Option (Array ByteArray))), ()) (fun l _ =>
        if (!isValidLabelBytes l) = true then .done (some none, ()) else .yield (none, ())) :
          Option (Option (Array ByteArray)) × PUnit).1 =
      if ls.all isValidLabelBytes then none else some none := by
    intro ls
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons, List.all_cons]; simp only [pure, Bind.bind]
      cases hx : isValidLabelBytes x
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        exact ih
  unfold parseDomainLabelsBytes at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  by_cases h0 : ((raw.size == 0) || decide (raw.size > maxDomainLength)) = true
  · simp [h0] at h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    generalize lowercaseBytes raw = lower at h
    generalize containsByte lower 46 = hasDot at h
    generalize containsByte lower 42 = hasStar at h
    by_cases hds : (hasDot && hasStar) = true
    · simp [hds] at h
    · simp only [hds, Bool.false_eq_true, ↓reduceIte] at h
      generalize (if hasStar = true then (42 : UInt8) else 46) = sep at h
      cases hfb : findByte lower 64 with
      | none =>
        rw [hfb] at h
        dsimp only at h
        by_cases hfem : (lower.size == 0) = true
        · rw [hfem] at h; cases h
        · simp only [hfem, Bool.false_eq_true, ↓reduceIte] at h
          generalize splitByte lower sep = labs at h
          by_cases hlt2 : labs.size < 2
          · simp [hlt2] at h
          · simp only [hlt2, ↓reduceIte] at h
            rw [array_forIn_eq_toList, hallEq] at h
            cases hall : labs.toList.all isValidLabelBytes with
            | false => rw [hall] at h; cases h
            | true =>
              simp only [hall, ↓reduceIte] at h
              by_cases hgt : (joinDotBytes labs).size > maxDomainLength
              · simp [hgt] at h
              · simp only [hgt, ↓reduceIte, Option.some.injEq] at h
                subst h
                exact ⟨by omega, List.all_eq_true.mp hall, by omega⟩
      | some atPos =>
        rw [hfb] at h
        dsimp only at h
        by_cases hbad : ((lower.extract (atPos + 1) lower.size).size == 0 ||
              containsByte (lower.extract (atPos + 1) lower.size) 64 ||
              containsByte (lower.extract (atPos + 1) lower.size) sep) = true
        · simp only [hbad, ↓reduceIte] at h; cases h
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hbef : (lower.extract 0 atPos).size > 0
          · simp only [hbef, ↓reduceIte] at h
            by_cases hfem : (((((lower.extract 0 atPos).push sep ++ lower.extract (atPos + 1) lower.size).push sep) ++ "sui".toUTF8).size == 0) = true
            · rw [hfem] at h; cases h
            · simp only [hfem, Bool.false_eq_true, ↓reduceIte] at h
              generalize splitByte ((((lower.extract 0 atPos).push sep ++ lower.extract (atPos + 1) lower.size).push sep) ++ "sui".toUTF8) sep = labs at h
              by_cases hlt2 : labs.size < 2
              · simp [hlt2] at h
              · simp only [hlt2, ↓reduceIte] at h
                rw [array_forIn_eq_toList, hallEq] at h
                cases hall : labs.toList.all isValidLabelBytes with
                | false => rw [hall] at h; cases h
                | true =>
                  simp only [hall, ↓reduceIte] at h
                  by_cases hgt : (joinDotBytes labs).size > maxDomainLength
                  · simp [hgt] at h
                  · simp only [hgt, ↓reduceIte, Option.some.injEq] at h
                    subst h
                    exact ⟨by omega, List.all_eq_true.mp hall, by omega⟩
          · simp only [hbef, ↓reduceIte] at h
            by_cases hfem : ((((ByteArray.empty ++ lower.extract (atPos + 1) lower.size).push sep) ++ "sui".toUTF8).size == 0) = true
            · rw [hfem] at h; cases h
            · simp only [hfem, Bool.false_eq_true, ↓reduceIte] at h
              generalize splitByte (((ByteArray.empty ++ lower.extract (atPos + 1) lower.size).push sep) ++ "sui".toUTF8) sep = labs at h
              by_cases hlt2 : labs.size < 2
              · simp [hlt2] at h
              · simp only [hlt2, ↓reduceIte] at h
                rw [array_forIn_eq_toList, hallEq] at h
                cases hall : labs.toList.all isValidLabelBytes with
                | false => rw [hall] at h; cases h
                | true =>
                  simp only [hall, ↓reduceIte] at h
                  by_cases hgt : (joinDotBytes labs).size > maxDomainLength
                  · simp [hgt] at h
                  · simp only [hgt, ↓reduceIte, Option.some.injEq] at h
                    subst h
                    exact ⟨by omega, List.all_eq_true.mp hall, by omega⟩

private theorem parseDomainLabelsBytes_joinDot_roundtrip (labels : Array ByteArray)
    (h2 : 2 ≤ labels.size)
    (hvalid : ∀ l ∈ labels.toList, isValidLabelBytes l = true)
    (hlen : (joinDotBytes labels).size ≤ maxDomainLength) :
    parseDomainLabelsBytes (joinDotBytes labels) = some labels := by
  have hp := joinDotBytes_props labels (by omega) hvalid
  dsimp only at hp
  let j := joinDotBytes labels
  have hjpos : j.size > 0 := hp.1
  have hjle : j.size ≤ maxDomainLength := hlen
  change parseDomainLabelsBytes j = some labels
  unfold parseDomainLabelsBytes
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have h0 : ((j.size == 0) || decide (j.size > maxDomainLength)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  have hlow : lowercaseBytes j = j :=
    lowercaseBytes_id_of_fixed j (fun i hi => (hp.2.1 i hi).2.1)
  have hnostar : containsByte j 42 = false := by
    unfold containsByte
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_zero_size]
    have haux : ∀ (xs : List Nat), (∀ i ∈ xs, i < j.size) →
        (forIn (m := Id) xs ((none : Option Bool), ()) (fun i _ =>
          if (j[i]! == 42) = true then .done (some true, ()) else .yield (none, ())) : Option Bool × PUnit).1 = none := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hall
        rw [List.forIn_cons]; simp only [pure, Bind.bind]
        have ha := hall a (List.mem_cons_self ..)
        have hbf : (j[a]! == 42) = false := beq_false_of_ne (hp.2.1 a ha).2.2.1
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun i hi => hall i (List.mem_cons_of_mem a hi))
    have h1 := haux (List.range' 0 j.size 1) (fun i hi => by
      obtain ⟨k, hk, heq⟩ := List.mem_range'.mp hi; omega)
    rw [h1]
  have hnoat : findByte j 64 = none :=
    findByte_none_of_forall_ne j 64 (fun i hi => (hp.2.1 i hi).2.2.2)
  rw [hlow, hnostar, hnoat]
  have hjne0 : (j.size == 0) = false := beq_false_of_ne (by omega)
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hjne0]
  rw [hp.2.2]
  have hnotlt2 : ¬ (labels.size < 2) := by omega
  simp only [hnotlt2, ↓reduceIte]
  rw [array_forIn_eq_toList]
  have hallLoop : ∀ (ls : List ByteArray), (∀ l ∈ ls, isValidLabelBytes l = true) →
      (forIn (m := Id) ls ((none : Option (Option (Array ByteArray))), ()) (fun l _ =>
        if (!isValidLabelBytes l) = true then .done (some none, ()) else .yield (none, ())) :
          Option (Option (Array ByteArray)) × PUnit).1 = none := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hv
      rw [List.forIn_cons]; simp only [pure, Bind.bind]
      have hx := hv x (List.mem_cons_self ..)
      simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun l hl => hv l (List.mem_cons_of_mem x hl))
  rw [hallLoop labels.toList hvalid]
  have hnotgt : ¬ (joinDotBytes labels).size > maxDomainLength := by omega
  simp only [hnotgt, ↓reduceIte]

/-- **SuiNS Byte Normalization Idempotence:**
Normalizing an already-normalized SuiNS domain byte array always returns itself. -/
theorem normalizeNameBytes_idempotent (raw norm : ByteArray)
    (h : normalizeNameBytes raw = some norm) :
    normalizeNameBytes norm = some norm := by
  unfold normalizeNameBytes at h ⊢
  cases hp : parseDomainLabelsBytes raw with
  | none => rw [hp] at h; cases h
  | some labels =>
    rw [hp] at h
    injection h with hEq
    subst hEq
    have hsp := parseDomainLabelsBytes_spec raw labels hp
    rw [parseDomainLabelsBytes_joinDot_roundtrip labels hsp.1 hsp.2.1 hsp.2.2]

/-- **SuiNS Normalization Idempotence (`normalizeName`):**
For EVERY input string `s : String`, if `normalizeName s = some t`, then `normalizeName t = some t`. -/
theorem normalizeName_idempotent (s t : String) (h : normalizeName s = some t) :
    normalizeName t = some t := by
  unfold normalizeName at h ⊢
  cases hn : normalizeNameBytes s.toUTF8 with
  | none => rw [hn] at h; cases h
  | some b =>
    rw [hn] at h
    injection h with hEq
    subst hEq
    have hvalidUtf8 : b.IsValidUTF8 := by
      unfold normalizeNameBytes at hn
      cases hp : parseDomainLabelsBytes s.toUTF8 with
      | none => rw [hp] at hn; cases hn
      | some labels =>
        rw [hp] at hn
        injection hn with hEq2
        subst hEq2
        have hsp := parseDomainLabelsBytes_spec s.toUTF8 labels hp
        have hjp := joinDotBytes_props labels (by omega) hsp.2.1
        exact isValidUTF8_of_all_ascii (joinDotBytes labels) (fun i hi => (hjp.2.1 i hi).1)
    rw [string_toUTF8_fromUTF8_bang hvalidUtf8, normalizeNameBytes_idempotent s.toUTF8 b hn]

/-- **Monadic SuiNS Normalization Idempotence:**
`(normalizeName s).bind normalizeName = normalizeName s` for ALL `s : String`. -/
theorem normalizeName_bind_idempotent (s : String) :
    (normalizeName s).bind normalizeName = normalizeName s := by
  cases h : normalizeName s with
  | none => rfl
  | some t => exact normalizeName_idempotent s t h

/-- Empty strings and strings exceeding `maxDomainLength` (200 bytes) are always rejected by `normalizeName`. -/
theorem normalizeName_rejects_empty_and_overlong (s : String)
    (h : s.toUTF8.size = 0 ∨ s.toUTF8.size > maxDomainLength) :
    normalizeName s = none := by
  have hp : parseDomainLabelsBytes s.toUTF8 = none := by
    unfold parseDomainLabelsBytes
    dsimp only [Id.run, Bind.bind, Pure.pure]
    have hcond : ((s.toUTF8.size == 0) || decide (s.toUTF8.size > maxDomainLength)) = true := by
      rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact h
    simp only [hcond, ↓reduceIte]
  unfold normalizeName normalizeNameBytes
  rw [hp]

-- ------------------------------------------------------------------ SuiNS Expiration & VerifySig

/-- **SuiNS Expiration Soundness:** `expirationMs ≤ nowMs ↔ isRecordExpired expirationMs nowMs = true`. -/
theorem isRecordExpired_sound (expirationMs nowMs : UInt64) :
    expirationMs ≤ nowMs ↔ isRecordExpired expirationMs nowMs = true := by
  unfold isRecordExpired
  simp

/-- **SuiNS Forward Lookup Expiration Enforcement:**
Any non-leaf registered record whose `expirationMs ≤ nowMs` MUST return `.expired` from `lookupName`. -/
theorem lookupName_expired_nonleaf (reg : SuinsRegistry) (cfg : SuinsConfig)
    (rawName : String) (nowMs : UInt64) (dotLabels : Array ByteArray) (nr : NameRecord)
    (hparse : parseDomainLabelsBytes rawName.toUTF8 = some dotLabels)
    (hfind : reg.findRecord (cfg.recordFieldId (toStorageLabels dotLabels)) = some nr)
    (hnonleaf : nr.isLeaf = false)
    (hexp : nr.expirationMs ≤ nowMs) :
    lookupName reg cfg rawName nowMs = .expired := by
  unfold lookupName
  rw [hparse]
  dsimp only
  rw [hfind]
  simp only [hnonleaf, Bool.not_false, ↓reduceIte]
  have hre : isRecordExpired nr.expirationMs nowMs = true := (isRecordExpired_sound _ _).mp hexp
  simp [hre]

/-- **`SignatureVerificationService` rejects any unknown message intent (`SignatureIntent.unknown`).** -/
theorem verifySignatureRpc_rejects_unknown_intent (env : Sui.UserSig.Env) (scope : UInt8)
    (msg sig : ByteArray) (addr : Option ByteArray) (chk : Bool) (aliases : Array ByteArray) :
    (verifySignatureRpc env ⟨.unknown scope, msg, sig, addr, chk, aliases⟩).isValid = false := by
  unfold verifySignatureRpc signingDigest intentPrefix
  rfl

/-- **`SignatureVerificationService` rejects empty signature payloads.** -/
theorem verifySignatureRpc_rejects_empty_sig (env : Sui.UserSig.Env) (req : VerifySignatureRequest)
    (h : req.signatureBytes.size = 0) :
    (verifySignatureRpc env req).isValid = false := by
  unfold verifySignatureRpc
  cases signingDigest req.intent req.bcsMessage with
  | none => rfl
  | some _ => simp [h]

/-- **`SignatureVerificationService` rejects any unsupported signature scheme flag.** -/
theorem verifySignatureRpc_rejects_invalid_scheme (env : Sui.UserSig.Env)
    (req : VerifySignatureRequest) (_hpos : req.signatureBytes.size > 0)
    (hbad : isValidSchemeFlag req.signatureBytes[0]! = false) :
    (verifySignatureRpc env req).isValid = false := by
  unfold verifySignatureRpc
  cases signingDigest req.intent req.bcsMessage with
  | none => rfl
  | some _ => simp [hbad]

/-- Valid intents produce exact 32-byte BLAKE2b-256 signing digests, and `TransactionData`
and `PersonalMessage` have distinct intent prefixes (domain separation). -/
theorem signingDigest_size_and_domain_sep (intent : SignatureIntent) (msg d : ByteArray)
    (h : signingDigest intent msg = some d) :
    d.size = 32 ∧ intentPrefix .transactionData ≠ intentPrefix .personalMessage := by
  constructor
  · unfold signingDigest at h
    cases hp : intentPrefix intent with
    | none => simp [hp] at h
    | some pfx =>
      simp only [hp, Option.some.injEq] at h
      subst h
      exact blake2b_hash256_size _
  · decide

-- ============================================================================
-- Section 4: `Sui.RpcReflection` — Distinctness, Completeness & Lookup Soundness
-- ============================================================================

/-- **All 7 `sui.rpc.v2.*` service names are pairwise distinct.** -/
theorem suiV2ServiceNames_nodup : suiV2ServiceNames.toList.Nodup := by
  decide

/-- **All services registered in `buildRegistry .v1` are pairwise distinct.** -/
theorem buildRegistry_v1_services_nodup : (buildRegistry .v1).services.toList.Nodup := by
  decide

/-- **All services registered in `buildRegistry .v1alpha` are pairwise distinct.** -/
theorem buildRegistry_v1alpha_services_nodup : (buildRegistry .v1alpha).services.toList.Nodup := by
  decide

/-- **`list_services` Completeness (`v1` and `v1alpha`):**
Every canonical `sui.rpc.v2.*` service name appears in `(buildRegistry v).listServices`. -/
theorem list_services_complete (v : ReflectionVersion) :
    ∀ svc ∈ suiV2ServiceNames.toList, svc ∈ (buildRegistry v).listServices.toList := by
  cases v <;> decide

/-- **Universal `file_containing_symbol` Lookup Soundness:**
For ANY `ReflectionRegistry reg` and ANY symbol `sym`, whenever `reg.findFileContainingSymbol sym`
returns `some desc`, there exists a valid file index `fi < reg.files.size` such that
`(sym, fi) ∈ reg.symbolToFile.toList` and `reg.files[fi]!.2 = desc`. -/
theorem findFileContainingSymbol_sound (reg : ReflectionRegistry) (sym : String) (desc : ByteArray)
    (h : reg.findFileContainingSymbol sym = some desc) :
    ∃ fi, fi < reg.files.size ∧ (sym, fi) ∈ reg.symbolToFile.toList ∧ reg.files[fi]!.2 = desc := by
  unfold ReflectionRegistry.findFileContainingSymbol at h
  cases hfi : reg.findFileIndexBySymbol sym with
  | none => simp [hfi] at h
  | some fi =>
    simp only [hfi] at h
    by_cases hlt : fi < reg.files.size
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      refine ⟨fi, hlt, ?_, h⟩
      unfold ReflectionRegistry.findFileIndexBySymbol at hfi
      dsimp only [Id.run, Bind.bind, Pure.pure] at hfi
      rw [array_forIn_eq_toList] at hfi
      have hfindEq : ∀ (ls : List (String × Nat)),
          (forIn (m := Id) ls ((none : Option (Option Nat)), ()) (fun entry _ =>
              if (entry.1 == sym) = true then .done (some (some entry.2), ()) else .yield (none, ())) :
                Option (Option Nat) × PUnit).1 =
          match ls.find? (fun entry => entry.1 == sym) with
          | some e => some (some e.2)
          | none => none := by
        intro ls
        induction ls with
        | nil => rfl
        | cons x xs ih =>
          rw [List.forIn_cons, List.find?_cons]; simp only [pure, Bind.bind]
          by_cases hx : (x.1 == sym) = true
          · simp [hx]
          · have hxf : (x.1 == sym) = false := Bool.eq_false_iff.mpr hx
            simp only [hxf, Bool.false_eq_true, ↓reduceIte]
            exact ih
      rw [hfindEq] at hfi
      cases hf : reg.symbolToFile.toList.find? (fun entry => entry.1 == sym) with
      | none => rw [hf] at hfi; cases hfi
      | some e =>
        rw [hf] at hfi
        injection hfi with he2
        have hmem := List.mem_of_find?_eq_some hf
        have hpred0 := List.find?_some hf
        have hpred : e.1 = sym := beq_iff_eq.mp hpred0
        cases e with | mk a b =>
          dsimp only at hpred he2
          subst hpred; subst he2
          exact hmem
    · simp [hlt] at h

/-- **Every `sui.rpc.v2.*` service resolves under `file_containing_symbol` in `buildRegistry .v1`
and `buildRegistry .v1alpha`.** -/
theorem all_suiV2_services_found_by_symbol (v : ReflectionVersion) :
    ∀ svc ∈ suiV2ServiceNames.toList, ((buildRegistry v).findFileContainingSymbol svc).isSome = true := by
  cases v <;> decide

/-- **`handleReflectionRequest` `list_services` and `file_containing_symbol` Handler Soundness:**
A `list_services` request on `buildRegistry .v1` returns `grpcOk` with the full service list,
and querying any `sui.rpc.v2.*` service symbol returns `grpcOk` with a non-empty `FileDescriptorProto`. -/
theorem handleReflectionRequest_v1_list_and_symbols :
    let reg := buildRegistry .v1
    let lr := handleReflectionRequest reg (encodeReflectionRequest ⟨"", .listServices ""⟩)
    lr.grpcStatus = grpcOk ∧
    (match lr.kind with | .listServicesResponse svcs => svcs == reg.services | _ => false) = true ∧
    (∀ svc ∈ suiV2ServiceNames.toList,
      let sr := handleReflectionRequest reg (encodeReflectionRequest ⟨"", .fileContainingSymbol svc⟩)
      sr.grpcStatus = grpcOk ∧
      (match sr.kind with | .fileDescriptorResponse descs => descs.size == 1 | _ => false) = true) := by
  decide +kernel

/-- **`handleReflectionRequest` rejects unknown symbols with `grpcNotFound` (`5`),
extensions with `grpcNotFound`, and empty requests with `grpcInvalidArgument` (`3`).** -/
theorem handleReflectionRequest_error_codes :
    let reg := buildRegistry .v1
    (handleReflectionRequest reg (encodeReflectionRequest ⟨"", .fileContainingSymbol "does.not.Exist"⟩)).grpcStatus = grpcNotFound ∧
    (handleReflectionRequest reg (encodeReflectionRequest ⟨"", .fileContainingExtension ByteArray.empty⟩)).grpcStatus = grpcNotFound ∧
    (handleReflectionRequest reg ByteArray.empty).grpcStatus = grpcInvalidArgument := by
  decide +kernel

/-- **gRPC Health Service Invariant:** `""` is registered, `grpc.health.v1.Health` itself is excluded,
and every `sui.rpc.v2.*` service is registered for health checks. -/
theorem healthRegistered_invariants (v : ReflectionVersion) :
    (buildRegistry v).healthRegistered "" = true ∧
    (buildRegistry v).healthRegistered "grpc.health.v1.Health" = false ∧
    ∀ svc ∈ suiV2ServiceNames.toList, (buildRegistry v).healthRegistered svc = true := by
  cases v <;> decide

end Proofs.Zui.TlsDisplay
