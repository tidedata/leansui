import Proofs.Prelude
import Net.X509
import Net.RootCAs
import Net.QuicX509
import Net.Tls13
import Net.Https

/-!
# Formal Verification of X.509, RootCAs, QuicX509, TLS 1.3, and HTTPS

Kernel-checked Lean 4 proofs over the production implementations in:
- `Net.X509`: DER/ASN.1 TLV bounds safety & strict progress, canonical integer and time
  parsing, `checkCaConstraints` complete characterization (validity window, `BasicConstraints`
  CA flag, `pathLenConstraint`, `keyCertSign`, `EKU`), `verifyChain` rejection invariants,
  RFC 6125 SAN DNS wildcard & exact-match soundness, IPv4/IPv6 SAN matching, and TLS 1.3
  `CertificateVerify` scheme/key binding.
- `Net.RootCAs`: embedded fallback root trust store non-emptiness, standard OS bundle paths,
  PEM marker invariants, valid DER outer SEQUENCE framing, and Base64 slice validation.
- `Net.QuicX509`: DER TLV bounds safety, `derWrap`/`readTlv` exact round-trip bijection,
  Ed25519 SPKI OID/AlgorithmIdentifier DER invariants, and 32-byte Ed25519 PeerId extraction.
- `Net.Tls13`: record framing (`0x0303`, `maxRecord = 16384 + 256`), `Hkdf.label` `"tls13 "`
  prefix & full domain-separation injectivity, **per-record nonce uniqueness**
  (`d1.nonce = d2.nonce → d1.seq = d2.seq`), `CertificateVerify` 64×`0x20` transcript prefix
  & injectivity, constant-time equality correctness, and default `verifyCert = true`.
- `Net.Https`: default `verifyCert = true` & port 443 / body cap invariants, ASCII case-folding
  idempotence, `matchesAt` bounds, and HTTP/1.1 `GET` request line framing.
-/

namespace Proofs.Net.X509Tls

-- ============================================================================
-- Local ByteArray Helpers
-- ============================================================================

private theorem byteArray_getBang_eq {b : ByteArray} {i : Nat} (h : i < b.size) :
    b[i]! = b[i] := by
  simp [getElem!_pos, h]

private theorem byteArray_getBang_push_lt {b : ByteArray} {x : UInt8} {i : Nat} (h : i < b.size) :
    (b.push x)[i]! = b[i]! := by
  have h1 : i < (b.push x).size := by simp [ByteArray.size_push]; omega
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq h]
  cases b with | mk d =>
  simp [ByteArray.push, ByteArray.getElem_eq_getElem_data, Array.getElem_push_lt h]

private theorem byteArray_getBang_push_eq {b : ByteArray} {x : UInt8} :
    (b.push x)[b.size]! = x := by
  have h1 : b.size < (b.push x).size := by simp [ByteArray.size_push]
  rw [byteArray_getBang_eq h1]
  cases b with | mk d =>
  change (d.push x)[d.size] = x
  simp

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
  change (d.setIfInBounds i x)[j]'(by simp; exact hj) = d[j]'hj
  by_cases hi : i < d.size
  · simp [Array.setIfInBounds, hi, Array.getElem_set, hne]
  · simp [Array.setIfInBounds, hi]

private theorem byteArray_getBang_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have h1 : i < (a ++ b).size := by simp [ByteArray.size_append]; omega
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq h]
  exact ByteArray.getElem_append_left h

private theorem byteArray_getBang_append_right {a b : ByteArray} {i : Nat} (h : i < b.size) :
    (a ++ b)[a.size + i]! = b[i]! := by
  have h1 : a.size + i < (a ++ b).size := by simp [ByteArray.size_append]; omega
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

private theorem byteArray_ext_getBang (a b : ByteArray)
    (hsz : a.size = b.size) (hget : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact hsz
  · intro i h1 h2
    have h := hget i h1
    rw [byteArray_getBang_eq h1, byteArray_getBang_eq h2] at h
    exact h

private theorem byteArray_copySlice_append_eq (hdr content : ByteArray) :
    content.copySlice 0 hdr hdr.size content.size = hdr ++ content := by
  unfold ByteArray.copySlice
  apply ByteArray.ext
  apply Array.ext'
  change (hdr.data.extract 0 hdr.data.size ++ content.data.extract 0 (0 + content.data.size) ++
      hdr.data.extract (hdr.data.size + min content.data.size (content.data.size - 0)) hdr.data.size).toList =
      hdr.data.toList ++ content.data.toList
  have h1 : hdr.data.extract 0 hdr.data.size = hdr.data :=
    Array.extract_eq_self_of_le (Nat.le_refl _)
  have h2 : content.data.extract 0 (0 + content.data.size) = content.data := by
    rw [Nat.zero_add]; exact Array.extract_eq_self_of_le (Nat.le_refl _)
  have h3 : hdr.data.extract (hdr.data.size + min content.data.size (content.data.size - 0)) hdr.data.size = #[] :=
    Array.extract_eq_empty_of_le (by omega)
  rw [h1, h2, h3]
  simp

private theorem byteArray_forIn_loop_eq {β : Type} (as : ByteArray)
    (f : UInt8 → β → Id (ForInStep β)) (i : Nat) (hi : i ≤ as.size) (b : β) :
    ByteArray.forIn.loop (m := Id) as f i hi b =
      forIn (m := Id) (as.data.toList.drop (as.size - i)) b f := by
  induction i generalizing b with
  | zero =>
    have hdrop : as.data.toList.drop (as.size - 0) = [] := by
      rw [Nat.sub_zero, List.drop_eq_nil_iff]
      change as.data.size ≤ as.size; exact Nat.le_refl _
    rw [hdrop, List.forIn_nil]
    rfl
  | succ k ih =>
    have hlt : as.size - (k + 1) < as.data.toList.length := by
      change as.size - (k + 1) < as.size; omega
    have hdrop : as.data.toList.drop (as.size - (k + 1)) =
        as.data.toList[as.size - (k + 1)] :: as.data.toList.drop (as.size - k) := by
      rw [List.drop_eq_getElem_cons hlt]
      have hsub : as.size - (k + 1) + 1 = as.size - k := by omega
      rw [hsub]
    rw [hdrop, List.forIn_cons]
    have hstep : ByteArray.forIn.loop (m := Id) as f (k + 1) hi b =
        (match f (as[as.size - 1 - k]'(by omega)) b with
        | ForInStep.done b' => b'
        | ForInStep.yield b' => ByteArray.forIn.loop (m := Id) as f k (by omega) b') := rfl
    rw [hstep]
    have helem : as[as.size - 1 - k]'(by omega) = as.data.toList[as.size - (k + 1)] := by
      have hidx : as.size - 1 - k = as.size - (k + 1) := by omega
      simp [ByteArray.getElem_eq_getElem_data, hidx]
    rw [helem]
    cases hfx : f (as.data.toList[as.size - (k + 1)]) b with
    | done b' => rfl
    | yield b' =>
      change ByteArray.forIn.loop (m := Id) as f k (by omega) b' =
        forIn (m := Id) (as.data.toList.drop (as.size - k)) b' f
      exact ih (by omega) b'

private theorem byteArray_forIn_eq_forIn_toList {β : Type} (as : ByteArray) (b : β)
    (f : UInt8 → β → Id (ForInStep β)) :
    forIn (m := Id) as b f = forIn (m := Id) as.data.toList b f := by
  change ByteArray.forIn.loop (m := Id) as f as.size (Nat.le_refl _) b = _
  rw [byteArray_forIn_loop_eq, Nat.sub_self, List.drop_zero]

-- ============================================================================
-- Section 1: Net.X509 — DER TLV, CA Constraints, Validity, Chain & SAN Matching
-- ============================================================================

/-- **DER TLV Bounds Safety & Strict Progress (`X509.readTlv`):**
Whenever `X509.readTlv buf pos stop` succeeds (`t.ok = true`), the returned TLV
starts at `pos`, its content begins at least 2 bytes past `pos`, its end
`t.nextPos = t.cOff + t.cLen` stays strictly within `(pos, stop]`, and the tag
is never in high-tag-number form (`(tag &&& 0x1F) ≠ 0x1F`). -/
theorem x509_readTlv_bounds (buf : ByteArray) (pos stop : Nat) :
    let t := X509.readTlv buf pos stop
    t.ok = true →
      t.fullOff = pos ∧
      pos + 2 ≤ t.cOff ∧
      t.nextPos = t.cOff + t.cLen ∧
      pos < t.nextPos ∧
      t.nextPos ≤ stop ∧
      (t.tag &&& 0x1F) ≠ 0x1F := by
  intro t hok
  dsimp only [t, X509.readTlv] at hok ⊢
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind] at hok ⊢
  by_cases h1 : stop - pos < 2
  · simp [h1, X509.badTlv] at hok
  · simp only [h1, ↓reduceIte] at hok ⊢
    by_cases h2 : ((buf[pos]! &&& 0x1F) == 0x1F) = true
    · simp [h2, X509.badTlv] at hok
    · simp only [h2] at hok ⊢
      have htagNe : (buf[pos]! &&& 0x1F) ≠ 0x1F := by simpa [beq_iff_eq] using h2
      by_cases h3 : ((buf[pos + 1]!.toNat &&& 0x80) != 0) = true
      · simp only [h3, ↓reduceIte] at hok ⊢
        by_cases h4 : (((buf[pos + 1]!.toNat &&& 0x7F) == 0) ||
            decide ((buf[pos + 1]!.toNat &&& 0x7F) > 4) ||
            decide (stop - (pos + 2) < (buf[pos + 1]!.toNat &&& 0x7F))) = true
        · simp [h4, X509.badTlv] at hok
        · simp only [h4] at hok ⊢
          by_cases h5 : (buf[pos + 2]! == 0) = true
          · simp [h5, X509.badTlv] at hok
          · simp only [h5] at hok ⊢
            let lenVal : Nat := forIn (m := Id) [0:(buf[pos + 1]!.toNat &&& 0x7F)] 0 fun i s =>
              ForInStep.yield ((s <<< 8) ||| buf[pos + 2 + i]!.toNat)
            have hok' : (if lenVal < 128 then X509.badTlv
              else if stop - (pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F)) < lenVal then X509.badTlv
              else ⟨true, buf[pos]!, pos, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F),
                    lenVal, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F) + lenVal⟩).ok = true := hok
            by_cases h6 : lenVal < 128
            · simp [h6, X509.badTlv] at hok'
            · by_cases h7 : stop - (pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F)) < lenVal
              · simp [h6, h7, X509.badTlv] at hok'
              · have hres :
                    (if lenVal < 128 then X509.badTlv
                     else if stop - (pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F)) < lenVal then X509.badTlv
                     else ⟨true, buf[pos]!, pos, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F),
                           lenVal, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F) + lenVal⟩) =
                    ⟨true, buf[pos]!, pos, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F),
                     lenVal, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F) + lenVal⟩ := by
                  simp [h6, h7]
                have hgoal :
                    let r : X509.Tlv := if lenVal < 128 then X509.badTlv
                      else if stop - (pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F)) < lenVal then X509.badTlv
                      else ⟨true, buf[pos]!, pos, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F),
                            lenVal, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F) + lenVal⟩
                    r.fullOff = pos ∧ pos + 2 ≤ r.cOff ∧ r.nextPos = r.cOff + r.cLen ∧
                      pos < r.nextPos ∧ r.nextPos ≤ stop ∧ (r.tag &&& 0x1F) ≠ 0x1F := by
                  dsimp only
                  rw [hres]
                  dsimp only
                  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h4
                  exact ⟨rfl, by omega, rfl, by omega, by omega, htagNe⟩
                exact hgoal
      · simp only [h3] at hok ⊢
        by_cases h4 : stop - (pos + 2) < buf[pos + 1]!.toNat
        · simp [h4, X509.badTlv] at hok
        · have hres :
              (if stop - (pos + 2) < buf[pos + 1]!.toNat then X509.badTlv
               else ⟨true, buf[pos]!, pos, pos + 2, buf[pos + 1]!.toNat, pos + 2 + buf[pos + 1]!.toNat⟩) =
              ⟨true, buf[pos]!, pos, pos + 2, buf[pos + 1]!.toNat, pos + 2 + buf[pos + 1]!.toNat⟩ := by
            simp [h4]
          have hgoal :
              let r : X509.Tlv := if stop - (pos + 2) < buf[pos + 1]!.toNat then X509.badTlv
                else ⟨true, buf[pos]!, pos, pos + 2, buf[pos + 1]!.toNat, pos + 2 + buf[pos + 1]!.toNat⟩
              r.fullOff = pos ∧ pos + 2 ≤ r.cOff ∧ r.nextPos = r.cOff + r.cLen ∧
                pos < r.nextPos ∧ r.nextPos ≤ stop ∧ (r.tag &&& 0x1F) ≠ 0x1F := by
            dsimp only
            rw [hres]
            dsimp only
            exact ⟨rfl, by omega, rfl, by omega, by omega, htagNe⟩
          exact hgoal

/-- `X509.readTlv` rejects any slice shorter than 2 bytes. -/
theorem x509_readTlv_rejects_short (buf : ByteArray) (pos stop : Nat) (h : stop - pos < 2) :
    (X509.readTlv buf pos stop).ok = false := by
  unfold X509.readTlv
  simp [h, X509.badTlv]

/-- `X509.readTlv` rejects indefinite-length BER encoding (`0x80`). -/
theorem x509_readTlv_rejects_indefinite_length (buf : ByteArray) (pos stop : Nat)
    (h1 : buf[pos + 1]! = 0x80) :
    (X509.readTlv buf pos stop).ok = false := by
  unfold X509.readTlv
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind]
  split
  · rfl
  · split
    · rfl
    · simp [h1, X509.badTlv]

/-- `X509.readTlv` rejects high-tag-number form (`(tag &&& 0x1F) = 0x1F`). -/
theorem x509_readTlv_rejects_high_tag (buf : ByteArray) (pos stop : Nat)
    (htag : (buf[pos]! &&& 0x1F) = 0x1F) :
    (X509.readTlv buf pos stop).ok = false := by
  unfold X509.readTlv
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind]
  split
  · rfl
  · simp [htag, X509.badTlv]

/-- `X509.readTlv` rejects non-minimal long-form lengths with a leading zero byte. -/
theorem x509_readTlv_rejects_leading_zero_length (buf : ByteArray) (pos stop : Nat)
    (hlong : (buf[pos + 1]!.toNat &&& 0x80) ≠ 0) (hz : buf[pos + 2]! = 0) :
    (X509.readTlv buf pos stop).ok = false := by
  unfold X509.readTlv
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind]
  split
  · rfl
  · split
    · rfl
    · have hne : ((buf[pos + 1]!.toNat &&& 0x80) != 0) = true := by
        simp [bne_iff_ne, hlong]
      simp only [hne, ↓reduceIte]
      split
      · rfl
      · simp [hz, X509.badTlv]

/-- `X509.expectTag` succeeds iff `X509.readTlv` succeeds and matches the expected tag. -/
theorem x509_expectTag_ok_iff (buf : ByteArray) (pos stop : Nat) (tag : UInt8) :
    (X509.expectTag buf pos stop tag).ok = true ↔
      (X509.readTlv buf pos stop).ok = true ∧ (X509.readTlv buf pos stop).tag = tag := by
  unfold X509.expectTag
  by_cases h : (X509.readTlv buf pos stop).ok = true ∧ (X509.readTlv buf pos stop).tag = tag
  · simp [h.1, h.2]
  · have hb : ((X509.readTlv buf pos stop).ok && ((X509.readTlv buf pos stop).tag == tag)) = false := by
      cases hok : (X509.readTlv buf pos stop).ok <;> simp_all
    simp [hb, X509.badTlv, h]

/-- `X509.parseDerUIntBytes` rejects negative two's-complement DER integers (high bit set). -/
theorem x509_parseDerUIntBytes_rejects_negative (buf : ByteArray) (t : X509.Tlv)
    (hneg : (buf[t.cOff]! &&& 0x80) ≠ 0) :
    X509.parseDerUIntBytes buf t = none := by
  unfold X509.parseDerUIntBytes
  split
  · rfl
  · have h : ((buf[t.cOff]! &&& 0x80) != 0) = true := by simp [bne_iff_ne, hneg]
    simp [h]

/-- `X509.parseDerUIntBytes` rejects non-canonical leading `0x00` padding when the
next byte does not have its sign bit set. -/
theorem x509_parseDerUIntBytes_rejects_noncanonical_zero (buf : ByteArray) (t : X509.Tlv)
    (hlen : t.cLen > 1) (h0 : buf[t.cOff]! = 0x00) (h1 : (buf[t.cOff + 1]! &&& 0x80) = 0) :
    X509.parseDerUIntBytes buf t = none := by
  unfold X509.parseDerUIntBytes
  split
  · rfl
  · split
    · rfl
    · simp [hlen, h0, h1]

/-- Gregorian calendar epoch & leap year invariants for X.509 time validation. -/
theorem x509_calendar_epoch_and_leap_years :
    X509.civilDays 1970 1 1 = X509.unixEpochDays ∧
    X509.isLeapYear 2000 = true ∧
    X509.isLeapYear 1900 = false ∧
    X509.isLeapYear 2024 = true ∧
    X509.daysInMonth 2024 2 = 29 ∧
    X509.daysInMonth 2023 2 = 28 := by
  decide

/-- `X509.parseTime` parses Unix epoch `UTCTime` (`700101000000Z`) to `some 0` and
rejects non-UTC timestamps lacking trailing `'Z'`. -/
theorem x509_parseTime_epoch_and_rejects_non_utc :
    let epochBuf := "700101000000Z".toUTF8
    let badBuf := "700101000000X".toUTF8
    X509.parseTime epochBuf ⟨true, 0x17, 0, 0, 13, 13⟩ = some 0 ∧
    X509.parseTime badBuf ⟨true, 0x17, 0, 0, 13, 13⟩ = none := by
  simp only [X509.parseTime, X509.parseDigits, Std.Legacy.Range.forIn_eq_forIn_range']
  decide

/-- **Complete Characterization of `X509.checkCaConstraints`:**
A CA certificate passes `checkCaConstraints` if and only if:
1. When `nowSec > 0`, `ca.notBefore ≤ nowSec ∧ nowSec ≤ ca.notAfter` (validity window).
2. Intermediate CAs (`isRoot = false`) have no unknown critical extensions, have
   `BasicConstraints` present, and have `isCA = true`.
3. v3 root CAs (`isRoot = true ∧ version ≥ 2`) with `BasicConstraints` have `isCA = true`.
4. If `KeyUsage` is present, the `keyCertSign` bit (`0x0400`) is set.
5. If `pathLenConstraint` is present, `intermCount ≤ ca.pathLen`.
6. If `ExtendedKeyUsage` is present, `serverAuth` is permitted. -/
theorem x509_checkCaConstraints_none_iff (ca : X509.X509Cert) (intermCount : Nat)
    (isRoot : Bool) (nowSec : UInt64) :
    X509.checkCaConstraints ca intermCount isRoot nowSec = none ↔
      (nowSec > 0 → ca.notBefore ≤ nowSec ∧ nowSec ≤ ca.notAfter) ∧
      (isRoot = false → ca.hasUnknownCriticalExt = false ∧ ca.hasBasicConstraints = true ∧ ca.isCA = true) ∧
      (isRoot = true → ca.version ≥ 2 → ca.hasBasicConstraints = true → ca.isCA = true) ∧
      (ca.hasKeyUsage = true → (ca.keyUsage &&& 0x0400) ≠ 0) ∧
      (ca.hasPathLen = true → intermCount ≤ ca.pathLen) ∧
      (ca.hasEku = true → ca.ekuServerAuth = true) := by
  unfold X509.checkCaConstraints
  have hchain : ∀ (c1 c2 c3 c4 c5 c6 c7 c8 : Bool) (s1 s2 s3 s4 s5 s6 s7 s8 : String),
      ((if c1 then some s1
        else if c2 then some s2
        else if c3 then some s3
        else if c4 then some s4
        else if c5 then some s5
        else if c6 then some s6
        else if c7 then some s7
        else if c8 then some s8
        else none) = none) ↔
      (c1 = false ∧ c2 = false ∧ c3 = false ∧ c4 = false ∧
       c5 = false ∧ c6 = false ∧ c7 = false ∧ c8 = false) := by
    intro c1 c2 c3 c4 c5 c6 c7 c8 s1 s2 s3 s4 s5 s6 s7 s8
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;>
      cases c5 <;> cases c6 <;> cases c7 <;> cases c8 <;> simp
  rw [hchain]
  simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not, beq_eq_false_iff_ne,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, gt_iff_lt, ge_iff_le]
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hnow
      have hnb : ¬(nowSec.toNat < ca.notBefore.toNat) := by
        rcases h1 with h | h
        · exact absurd hnow h
        · exact h
      have hna : ¬(ca.notAfter.toNat < nowSec.toNat) := by
        rcases h2 with h | h
        · exact absurd hnow h
        · exact h
      exact ⟨by omega, by omega⟩
    · intro hr
      have hc : ca.hasUnknownCriticalExt = false := by
        rcases h3 with h | h
        · rw [hr] at h; contradiction
        · exact h
      have hbc : ca.hasBasicConstraints = true ∧ ca.isCA = true := by
        rcases h4 with h | h
        · rw [hr] at h; contradiction
        · exact h
      exact ⟨hc, hbc.1, hbc.2⟩
    · intro hr hv hbc
      rcases h5 with ((h | h) | h) | h
      · rw [hr] at h; contradiction
      · exact absurd hv h
      · rw [hbc] at h; contradiction
      · exact h
    · intro hku
      rcases h6 with h | h
      · rw [hku] at h; contradiction
      · exact h
    · intro hpl
      rcases h7 with h | h
      · rw [hpl] at h; contradiction
      · omega
    · intro heku
      rcases h8 with h | h
      · rw [heku] at h; contradiction
      · exact h
  · intro ⟨htime, hinterm, hroot, hku, hpl, heku⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hnow : (0 : UInt64).toNat < nowSec.toNat
      · right; have := (htime hnow).1; omega
      · left; exact hnow
    · by_cases hnow : (0 : UInt64).toNat < nowSec.toNat
      · right; have := (htime hnow).2; omega
      · left; exact hnow
    · cases isRoot
      · right; exact (hinterm rfl).1
      · left; rfl
    · cases isRoot
      · right; exact ⟨(hinterm rfl).2.1, (hinterm rfl).2.2⟩
      · left; rfl
    · cases isRoot
      · left; left; left; rfl
      · by_cases hv : 2 ≤ ca.version
        · cases hbc : ca.hasBasicConstraints
          · left; right; rfl
          · right; exact hroot rfl hv hbc
        · left; left; right; exact hv
    · cases h : ca.hasKeyUsage
      · left; rfl
      · right; exact hku h
    · cases h : ca.hasPathLen
      · left; rfl
      · right; have := hpl h; omega
    · cases h : ca.hasEku
      · left; rfl
      · right; exact heku h

/-- **Non-CA Certificates Cannot Act as Intermediate Signers:**
Any certificate with `isCA = false` (or lacking `BasicConstraints`) is strictly
rejected by `checkCaConstraints` as an intermediate CA. -/
theorem x509_non_ca_rejected_as_intermediate (ca : X509.X509Cert) (intermCount : Nat)
    (nowSec : UInt64) (h : ca.hasBasicConstraints = false ∨ ca.isCA = false) :
    (X509.checkCaConstraints ca intermCount false nowSec).isSome = true := by
  cases hres : X509.checkCaConstraints ca intermCount false nowSec with
  | some _ => rfl
  | none =>
    have hiff := (x509_checkCaConstraints_none_iff ca intermCount false nowSec).mp hres
    have ⟨_, hbc, hca⟩ := hiff.2.1 rfl
    rcases h with h | h <;> simp_all

/-- **`pathLenConstraint` Strictly Enforced:**
If a CA specifies `pathLenConstraint` and `intermCount > ca.pathLen`, `checkCaConstraints`
rejects the chain regardless of whether the CA is a root or intermediate. -/
theorem x509_pathLen_strictly_enforced (ca : X509.X509Cert) (intermCount : Nat)
    (isRoot : Bool) (nowSec : UInt64)
    (hhas : ca.hasPathLen = true) (hexceed : intermCount > ca.pathLen) :
    (X509.checkCaConstraints ca intermCount isRoot nowSec).isSome = true := by
  cases hres : X509.checkCaConstraints ca intermCount isRoot nowSec with
  | some _ => rfl
  | none =>
    have hiff := (x509_checkCaConstraints_none_iff ca intermCount isRoot nowSec).mp hres
    have hle := hiff.2.2.2.2.1 hhas
    omega

/-- **CA Certificate Validity Window Strictly Enforced:**
Whenever `nowSec > 0` falls outside `[ca.notBefore, ca.notAfter]`, `checkCaConstraints` rejects. -/
theorem x509_ca_validity_window_enforced (ca : X509.X509Cert) (intermCount : Nat)
    (isRoot : Bool) (nowSec : UInt64)
    (hnow : nowSec > 0) (hout : nowSec < ca.notBefore ∨ nowSec > ca.notAfter) :
    (X509.checkCaConstraints ca intermCount isRoot nowSec).isSome = true := by
  cases hres : X509.checkCaConstraints ca intermCount isRoot nowSec with
  | some _ => rfl
  | none =>
    have hiff := (x509_checkCaConstraints_none_iff ca intermCount isRoot nowSec).mp hres
    have ⟨hge, hle⟩ := hiff.1 hnow
    rw [UInt64.le_iff_toNat_le] at hge hle
    rw [UInt64.lt_iff_toNat_lt, gt_iff_lt, UInt64.lt_iff_toNat_lt] at hout
    rcases hout with hlt | hgt <;> omega

/-- `X509.verifyChain` always rejects an empty certificate chain. -/
theorem x509_verifyChain_rejects_empty (roots : Array X509.X509Cert) (hostname : String)
    (nowSec : UInt64) :
    X509.verifyChain #[] roots hostname nowSec = .error "empty certificate chain" := by
  unfold X509.verifyChain
  rfl

/-- **Leaf Validity Window Enforcement in `X509.verifyChain`:**
If the parsed leaf certificate is not yet valid (`nowSec < leaf.notBefore`) or expired
(`nowSec > leaf.notAfter`) for `nowSec > 0`, `verifyChain` rejects before trusting any anchor. -/
theorem x509_verifyChain_enforces_leaf_validity (der : ByteArray) (rest : Array ByteArray)
    (roots : Array X509.X509Cert) (hostname : String) (nowSec : UInt64)
    (leaf : X509.X509Cert)
    (hparse : X509.parseCert der = .ok leaf)
    (hcrit : leaf.hasUnknownCriticalExt = false)
    (hnow : nowSec > 0)
    (hout : nowSec < leaf.notBefore ∨ nowSec > leaf.notAfter) :
    ∃ msg, X509.verifyChain (#[der] ++ rest) roots hostname nowSec = .error msg := by
  have hsz : (#[der] ++ rest).size ≠ 0 := by simp
  have h0 : (#[der] ++ rest)[0]! = der := by
    have hlt : 0 < (#[der] ++ rest).size := by simp; omega
    rw [getElem!_pos _ 0 hlt]
    simp
  unfold X509.verifyChain
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hsz, beq_iff_eq, ↓reduceIte, h0, hparse,
    hcrit, Bool.false_eq_true]
  have hnow' : (nowSec > 0) = true := by simpa using hnow
  simp only [hnow', ↓reduceIte]
  rcases hout with hlt | hgt
  · have hlt' : (nowSec < leaf.notBefore) = true := by simpa using hlt
    exact ⟨"certificate is not yet valid", by simp [hlt']⟩
  · by_cases hlt : nowSec < leaf.notBefore
    · exact ⟨"certificate is not yet valid", by simp [hlt]⟩
    · have hgt' : (nowSec > leaf.notAfter) = true := by simpa using hgt
      exact ⟨"certificate has expired", by simp [hlt, hgt']⟩

/-- **Hostname Mismatch Rejection in `X509.verifyChain`:**
If `hostname` is non-empty and `matchesHostname leaf hostname = false`, `verifyChain`
always returns an error (even if the leaf is pinned in `roots`). -/
theorem x509_verifyChain_enforces_hostname (der : ByteArray) (rest : Array ByteArray)
    (roots : Array X509.X509Cert) (hostname : String) (nowSec : UInt64)
    (leaf : X509.X509Cert)
    (hparse : X509.parseCert der = .ok leaf)
    (hcrit : leaf.hasUnknownCriticalExt = false)
    (htime : nowSec = 0 ∨ (leaf.notBefore ≤ nowSec ∧ nowSec ≤ leaf.notAfter))
    (heku : leaf.hasEku = false ∨ leaf.ekuServerAuth = true)
    (hku : leaf.hasKeyUsage = false ∨ (leaf.keyUsage &&& 0x8000) ≠ 0)
    (hhostNe : hostname.length > 0)
    (hmismatch : X509.matchesHostname leaf hostname = false) :
    X509.verifyChain (#[der] ++ rest) roots hostname nowSec =
      .error s!"hostname mismatch: certificate does not match {hostname}" := by
  have hsz : (#[der] ++ rest).size ≠ 0 := by simp
  have h0 : (#[der] ++ rest)[0]! = der := by
    have hlt : 0 < (#[der] ++ rest).size := by simp; omega
    rw [getElem!_pos _ 0 hlt]
    simp
  have heku' : (leaf.hasEku && !leaf.ekuServerAuth) = false := by
    rcases heku with h | h <;> simp [h]
  have hku' : (leaf.hasKeyUsage && ((leaf.keyUsage &&& 0x8000) == 0)) = false := by
    rcases hku with h | h <;> simp [h]
  unfold X509.verifyChain
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hsz, beq_iff_eq, ↓reduceIte, h0, hparse,
    hcrit, Bool.false_eq_true]
  by_cases hpos : nowSec > 0
  · rcases htime with rfl | ⟨hge, hle⟩
    · simp at hpos
    · rw [UInt64.le_iff_toNat_le] at hge hle
      have h1 : ¬(nowSec < leaf.notBefore) := by rw [UInt64.lt_iff_toNat_lt]; omega
      have h2 : ¬(nowSec > leaf.notAfter) := by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; omega
      simp [hpos, h1, h2, heku', hku', hhostNe, hmismatch]
  · simp [hpos, heku', hku', hhostNe, hmismatch]

-- ------------------------------------------------------------------ SAN Hostname Matching Soundness

/-- `X509.asciiLower` is idempotent on all bytes. -/
theorem x509_asciiLower_idempotent (c : UInt8) :
    X509.asciiLower (X509.asciiLower c) = X509.asciiLower c := by
  unfold X509.asciiLower
  by_cases h : (decide (c ≥ 65) && decide (c ≤ 90)) = true
  · simp only [h, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le] at h
    have h65 : (65 : UInt8).toNat = 65 := rfl
    have h90 : (90 : UInt8).toNat = 90 := rfl
    have h32 : (32 : UInt8).toNat = 32 := rfl
    have hadd : (c + 32).toNat = c.toNat + 32 := by rw [UInt8.toNat_add, h32]; omega
    have hgt : ¬((c + 32) ≤ 90) := by rw [UInt8.le_iff_toNat_le, hadd, h90]; omega
    have h2 : (decide (c + 32 ≥ 65) && decide (c + 32 ≤ 90)) = false := by simp [hgt]
    simp [h2]
  · simp [h]

/-- `X509.toLowerAscii` preserves byte length. -/
theorem x509_toLowerAscii_size (s : String) :
    (X509.toLowerAscii s).size = s.toUTF8.size := by
  unfold X509.toLowerAscii
  have hloop : ∀ (l : List UInt8) (acc : ByteArray),
      ((forIn (m := Id) l acc fun c r => ForInStep.yield (r.push (X509.asciiLower c))) : ByteArray).size =
        acc.size + l.length := by
    intro l
    induction l with
    | nil =>
      intro acc
      change acc.size = acc.size + 0; omega
    | cons x xs ih =>
      intro acc
      have hstep : (forIn (m := Id) (x :: xs) acc fun c r => ForInStep.yield (r.push (X509.asciiLower c))) =
          forIn (m := Id) xs (acc.push (X509.asciiLower x)) fun c r => ForInStep.yield (r.push (X509.asciiLower c)) := by
        simp only [List.forIn_cons, bind, Bind.bind]
      rw [hstep]
      have h := ih (acc.push (X509.asciiLower x))
      rw [ByteArray.size_push] at h
      simp only [List.length_cons]
      omega
  have heq := byteArray_forIn_eq_forIn_toList s.toUTF8 (ByteArray.emptyWithCapacity s.toUTF8.size)
    (fun c r => ForInStep.yield (r.push (X509.asciiLower c)))
  change ((forIn (m := Id) s.toUTF8 (ByteArray.emptyWithCapacity s.toUTF8.size)
    fun c r => ForInStep.yield (r.push (X509.asciiLower c))) : ByteArray).size = s.toUTF8.size
  rw [heq, hloop]
  have hempty : (ByteArray.emptyWithCapacity s.toUTF8.size).size = 0 := rfl
  rw [hempty, Nat.zero_add]
  rfl

/-- `X509.matchDnsPattern` always rejects empty patterns and empty hostnames. -/
theorem x509_matchDnsPattern_rejects_empty (s : String) :
    X509.matchDnsPattern "" s = false ∧ X509.matchDnsPattern s "" = false := by
  constructor
  · unfold X509.matchDnsPattern
    have hp : (X509.toLowerAscii "").size = 0 := by rw [x509_toLowerAscii_size]; rfl
    simp [hp]
  · unfold X509.matchDnsPattern
    have hh : (X509.toLowerAscii "").size = 0 := by rw [x509_toLowerAscii_size]; rfl
    simp [hh]

-- Helper loop characterizations for `X509.matchDnsPattern`

private theorem matchDns_pat_loop_ok (l : List UInt8) (init : Bool) (res : Bool) :
    (forIn (m := Id) l ((none : Option Bool), init) (fun c r =>
      if (c == 42) = true then
        if c <= 32 then ForInStep.done (some false, true)
        else ForInStep.yield (none, true)
      else
        if c <= 32 then ForInStep.done (some false, r.2)
        else ForInStep.yield (none, r.2)) : Option Bool × Bool) = (none, res) →
      res = (init || l.any (· == 42)) := by
  induction l generalizing init with
  | nil =>
    intro h
    simp only [List.forIn_nil, pure, Pure.pure] at h
    cases h
    simp
  | cons x xs ih =>
    intro h
    rw [List.forIn_cons] at h
    simp only [pure, Pure.pure, bind, Bind.bind] at h
    by_cases h42 : (x == 42) = true
    · simp only [h42, ↓reduceIte] at h
      by_cases hle : x <= 32
      · simp only [hle, ↓reduceIte] at h; cases h
      · simp only [hle, ↓reduceIte] at h
        have hres := ih true h
        simp [hres, h42]
    · simp only [h42] at h
      by_cases hle : x <= 32
      · simp only [hle, ↓reduceIte] at h; cases h
      · simp only [hle, ↓reduceIte] at h
        have hres := ih init h
        have h42f : (x == 42) = false := by cases h' : (x == 42) <;> simp_all
        simp [hres, h42f]

private theorem matchDns_suffix_loop_inv (l : List UInt8) (dots labelLen d' l' : Nat) :
    (forIn (m := Id) l ((none : Option Bool), dots, labelLen) (fun c r =>
      if (c == 42) = true then ForInStep.done (some false, r.2.1, r.2.2)
      else if (c == 46) = true then
        if (r.2.2 == 0) = true then ForInStep.done (some false, r.2.1, r.2.2)
        else ForInStep.yield (none, r.2.1 + 1, 0)
      else ForInStep.yield (none, r.2.1, r.2.2 + 1)) : Option Bool × Nat × Nat) = (none, d', l') →
      (∀ c ∈ l, c ≠ 42) ∧ d' = dots + l.count 46 := by
  induction l generalizing dots labelLen with
  | nil =>
    intro h
    simp only [List.forIn_nil, pure, Pure.pure] at h
    cases h
    exact ⟨(fun _ hc => nomatch hc), by simp⟩
  | cons x xs ih =>
    intro h
    rw [List.forIn_cons] at h
    simp only [pure, Pure.pure, bind, Bind.bind] at h
    by_cases hstar : (x == 42) = true
    · simp only [hstar, ↓reduceIte] at h
      cases h
    · simp only [hstar] at h
      have hxne : x ≠ 42 := by simpa [beq_iff_eq] using hstar
      by_cases hdot : (x == 46) = true
      · simp only [hdot, ↓reduceIte] at h
        by_cases hll : (labelLen == 0) = true
        · simp only [hll, ↓reduceIte] at h
          cases h
        · simp only [hll] at h
          have ⟨hno, hcnt⟩ := ih (dots + 1) 0 h
          have hx46 : x = 46 := by simpa [beq_iff_eq] using hdot
          subst hx46
          refine ⟨fun c hc => ?_, ?_⟩
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact hxne
            · exact hno c hc
          · simp; omega
      · simp only [hdot] at h
        have ⟨hno, hcnt⟩ := ih dots (labelLen + 1) h
        have hxne46 : x ≠ 46 := by simpa [beq_iff_eq] using hdot
        refine ⟨fun c hc => ?_, ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact hxne
          · exact hno c hc
        · simp [hxne46]; omega

private theorem matchDns_firstDot_loop_spec (host : ByteArray) (start n : Nat) (init : Nat)
    (hinit : init ≥ host.size) (hbound : start + n ≤ host.size) :
    let res : Nat := forIn (m := Id) (List.range' start n) init fun i cur =>
      if (host[i]! == 46) = true then ForInStep.done i
      else ForInStep.yield cur
    (res < host.size →
      start ≤ res ∧ res < start + n ∧ host[res]! = 46 ∧
      ∀ j, start ≤ j → j < res → host[j]! ≠ 46) ∧
    (res ≥ host.size → res = init ∧ ∀ j, start ≤ j → j < start + n → host[j]! ≠ 46) := by
  induction n generalizing start with
  | zero =>
    simp only [List.range'_zero, List.forIn_nil, pure, Pure.pure]
    exact ⟨fun h => by omega, fun _ => ⟨trivial, fun j h1 h2 => by omega⟩⟩
  | succ k ih =>
    have hstep : (forIn (m := Id) (List.range' start (k + 1)) init fun i cur =>
        if (host[i]! == 46) = true then ForInStep.done i else ForInStep.yield cur) =
      (if (host[start]! == 46) = true then start
       else forIn (m := Id) (List.range' (start + 1) k) init fun i cur =>
         if (host[i]! == 46) = true then ForInStep.done i else ForInStep.yield cur) := by
      rw [List.range'_succ, List.forIn_cons]
      simp only [pure, Pure.pure, bind, Bind.bind]
      by_cases h : (host[start]! == 46) = true <;> simp [h]
    dsimp only
    rw [hstep]
    cases hdot : (host[start]! == 46)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : host[start]! ≠ 46 := by simpa [beq_eq_false_iff_ne] using hdot
      have ⟨h1, h2⟩ := ih (start + 1) (by omega)
      constructor
      · intro hlt
        have ⟨hs, he, hd, hall⟩ := h1 hlt
        refine ⟨by omega, by omega, hd, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = start
        · subst hj; exact hne
        · exact hall j (by omega) hj2
      · intro hge
        have ⟨heq, hall⟩ := h2 hge
        refine ⟨heq, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = start
        · subst hj; exact hne
        · exact hall j (by omega) (by omega)
    · simp only [↓reduceIte]
      have hdot' : host[start]! = 46 := by simpa [beq_iff_eq] using hdot
      constructor
      · intro _
        exact ⟨Nat.le_refl _, by omega, hdot', fun j h1 h2 => by omega⟩
      · intro hge; omega

/-- **Universal RFC 6125 Wildcard Hostname Matching Soundness (`X509.matchDnsPattern`):**
For ALL strings `pattern` and `hostname`: whenever `pattern` contains `'*'` (wildcard
matching) and `X509.matchDnsPattern pattern hostname = true`, letting `pat := toLowerAscii pattern`
and `host` be `toLowerAscii hostname` with any single trailing `'.'` stripped:
1. The wildcard MUST be the entire leftmost label (`pat.size ≥ 4 ∧ pat[0]! = 42 ∧ pat[1]! = 46`).
2. The suffix `suf := pat.extract 2 pat.size` contains NO `'*'` and has at least one `'.'`
   (at least two non-empty labels — **wildcard on a TLD like `*.com` is impossible!**).
3. There exists a unique leftmost dot index `d` in `host` with `0 < d < host.size` such that:
   - `host[d]! = 46` and `∀ j < d, host[j]! ≠ 46` (**strictly one leftmost non-empty label**),
   - the leftmost label does not start with `"xn--"` (no punycode A-label wildcard match),
   - `host.extract (d + 1) host.size = suf` (**exact suffix match**),
   - consequently `host ≠ suf` (**bare domain `example.com` can NEVER match `*.example.com`!**). -/
theorem x509_matchDnsPattern_wildcard_sound (pattern hostname : String)
    (hmatch : X509.matchDnsPattern pattern hostname = true)
    (hstar : (X509.toLowerAscii pattern).data.toList.any (· == 42) = true) :
    let pat := X509.toLowerAscii pattern
    let rawHost := X509.toLowerAscii hostname
    let host := if rawHost.size > 0 && rawHost[rawHost.size - 1]! == 46
                then rawHost.extract 0 (rawHost.size - 1) else rawHost
    let suf := pat.extract 2 pat.size
    pat.size ≥ 4 ∧ pat[0]! = 42 ∧ pat[1]! = 46 ∧
    (∀ c ∈ suf.data.toList, c ≠ 42) ∧
    suf.data.toList.count 46 ≥ 1 ∧
    ∃ d, 0 < d ∧ d < host.size ∧ host[d]! = 46 ∧
      (∀ j < d, host[j]! ≠ 46) ∧
      ¬(d ≥ 4 ∧ host[0]! = 120 ∧ host[1]! = 110 ∧ host[2]! = 45 ∧ host[3]! = 45) ∧
      host.extract (d + 1) host.size = suf ∧
      host ≠ suf := by
  dsimp only
  unfold X509.matchDnsPattern at hmatch
  generalize X509.toLowerAscii pattern = pat at hstar hmatch ⊢
  generalize X509.toLowerAscii hostname = rawHost at hmatch ⊢
  have hbody : ∀ (host : ByteArray),
      (Id.run do
        if pat.size == 0 || host.size == 0 then
          return false
        for c in host do
          if c == 42 || c <= 32 then
            return false
        let mut hasStar := false
        for c in pat do
          if c == 42 then hasStar := true
          if c <= 32 then return false
        if !hasStar then
          return pat == host
        if pat.size < 4 || pat[0]! != 42 || pat[1]! != 46 then
          return false
        let suffix := pat.extract 2 pat.size
        let mut dots : Nat := 0
        let mut labelLen : Nat := 0
        for c in suffix do
          if c == 42 then
            return false
          if c == 46 then
            if labelLen == 0 then
              return false
            dots := dots + 1
            labelLen := 0
          else
            labelLen := labelLen + 1
        if dots == 0 || labelLen == 0 then
          return false
        let mut firstDot := host.size
        for i in [0:host.size] do
          if host[i]! == 46 then
            firstDot := i
            break
        if firstDot == 0 || firstDot >= host.size then
          return false
        if firstDot >= 4 && host[0]! == 120 && host[1]! == 110 && host[2]! == 45 && host[3]! == 45 then
          return false
        let hostRest := host.extract (firstDot + 1) host.size
        return hostRest == suffix) = true →
      let suf := pat.extract 2 pat.size
      pat.size ≥ 4 ∧ pat[0]! = 42 ∧ pat[1]! = 46 ∧
      (∀ c ∈ suf.data.toList, c ≠ 42) ∧
      suf.data.toList.count 46 ≥ 1 ∧
      ∃ d, 0 < d ∧ d < host.size ∧ host[d]! = 46 ∧
        (∀ j < d, host[j]! ≠ 46) ∧
        ¬(d ≥ 4 ∧ host[0]! = 120 ∧ host[1]! = 110 ∧ host[2]! = 45 ∧ host[3]! = 45) ∧
        host.extract (d + 1) host.size = suf ∧
        host ≠ suf := by
    intro host hm suf
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind,
      byteArray_forIn_eq_forIn_toList, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one] at hm
    split at hm
    · exact False.elim (Bool.false_ne_true hm)
    · split at hm
      · rename_i b hhostLoop
        have hbfalse : ∀ (l : List UInt8) (b' : Bool),
            (forIn (m := Id) l ((none : Option Bool), ()) (fun c _ =>
              if (c == 42 || decide (c <= 32)) = true then ForInStep.done (some false, ())
              else ForInStep.yield (none, ())) : Option Bool × Unit).1 = some b' → b' = false := by
          intro l
          induction l with
          | nil => intro b' h; simp only [List.forIn_nil, pure, Pure.pure] at h; cases h
          | cons x xs ih =>
            intro b' h
            rw [List.forIn_cons] at h
            simp only [pure, Pure.pure, bind, Bind.bind] at h
            by_cases hc : (x == 42 || decide (x <= 32)) = true
            · simp only [hc, ↓reduceIte] at h
              injection h with h1; exact h1.symm
            · simp only [hc] at h
              exact ih b' h
        have := hbfalse host.data.toList b hhostLoop
        subst this; exact False.elim (Bool.false_ne_true hm)
      · split at hm
        · rename_i b hpatOpt
          have hbfalse : ∀ (l : List UInt8) (init : Bool) (b' : Bool),
              (forIn (m := Id) l ((none : Option Bool), init) (fun c r =>
                if (c == 42) = true then
                  if c <= 32 then ForInStep.done (some false, true)
                  else ForInStep.yield (none, true)
                else
                  if c <= 32 then ForInStep.done (some false, r.2)
                  else ForInStep.yield (none, r.2)) : Option Bool × Bool).1 = some b' → b' = false := by
            intro l
            induction l with
            | nil => intro _ _ h; simp only [List.forIn_nil, pure, Pure.pure] at h; cases h
            | cons x xs ih =>
              intro init b' h
              rw [List.forIn_cons] at h
              simp only [pure, Pure.pure, bind, Bind.bind] at h
              by_cases h42 : (x == 42) = true
              · simp only [h42, ↓reduceIte] at h
                by_cases hle : x <= 32
                · simp only [hle, ↓reduceIte] at h; injection h with h1; exact h1.symm
                · simp only [hle, ↓reduceIte] at h; exact ih true b' h
              · simp only [h42] at h
                by_cases hle : x <= 32
                · simp only [hle, ↓reduceIte] at h; injection h with h1; exact h1.symm
                · simp only [hle, ↓reduceIte] at h; exact ih init b' h
          have := hbfalse pat.data.toList false b hpatOpt
          subst this; exact False.elim (Bool.false_ne_true hm)
        · rename_i hpatOpt
          let patRes : Option Bool × Bool := forIn (m := Id) pat.data.toList ((none : Option Bool), false) (fun c r =>
            if (c == 42) = true then
              if c <= 32 then ForInStep.done (some false, true)
              else ForInStep.yield (none, true)
            else
              if c <= 32 then ForInStep.done (some false, r.2)
              else ForInStep.yield (none, r.2))
          have hpatEq : patRes = (none, patRes.2) := Prod.ext hpatOpt rfl
          have hhs := matchDns_pat_loop_ok pat.data.toList false patRes.2 hpatEq
          have hhsTrue : patRes.2 = true := by rw [hhs, Bool.false_or]; exact hstar
          have hnotHs : (!patRes.2) = false := by simp [hhsTrue]
          change (if (!patRes.2) = true then pat == host else _) = true at hm
          simp only [hnotHs, Bool.false_eq_true, ↓reduceIte] at hm
          split at hm
          · exact False.elim (Bool.false_ne_true hm)
          · rename_i hpatPrefix
            have hsz4 : pat.size ≥ 4 := by
              by_cases h : pat.size ≥ 4
              · exact h
              · exfalso; apply hpatPrefix; simp [Nat.not_le.mp h]
            have hp0 : pat[0]! = 42 := by
              by_cases h : pat[0]! = 42
              · exact h
              · exfalso; apply hpatPrefix; simp [h]
            have hp1 : pat[1]! = 46 := by
              by_cases h : pat[1]! = 46
              · exact h
              · exfalso; apply hpatPrefix; simp [h]
            split at hm
            · rename_i b hsufOpt
              have hbfalse : ∀ (l : List UInt8) (d ll : Nat) (b' : Bool),
                  (forIn (m := Id) l ((none : Option Bool), d, ll) (fun c r =>
                    if (c == 42) = true then ForInStep.done (some false, r.2.1, r.2.2)
                    else if (c == 46) = true then
                      if (r.2.2 == 0) = true then ForInStep.done (some false, r.2.1, r.2.2)
                      else ForInStep.yield (none, r.2.1 + 1, 0)
                    else ForInStep.yield (none, r.2.1, r.2.2 + 1)) : Option Bool × Nat × Nat).1 = some b' →
                    b' = false := by
                intro l
                induction l with
                | nil => intro _ _ _ h; simp only [List.forIn_nil, pure, Pure.pure] at h; cases h
                | cons x xs ih =>
                  intro d ll b' h
                  rw [List.forIn_cons] at h
                  simp only [pure, Pure.pure, bind, Bind.bind] at h
                  by_cases h42 : (x == 42) = true
                  · simp only [h42, ↓reduceIte] at h; injection h with h1; exact h1.symm
                  · simp only [h42] at h
                    by_cases h46 : (x == 46) = true
                    · simp only [h46, ↓reduceIte] at h
                      by_cases hll : (ll == 0) = true
                      · simp only [hll, ↓reduceIte] at h; injection h with h1; exact h1.symm
                      · simp only [hll] at h; exact ih (d + 1) 0 b' h
                    · simp only [h46] at h; exact ih d (ll + 1) b' h
              have := hbfalse suf.data.toList 0 0 b hsufOpt
              subst this; exact False.elim (Bool.false_ne_true hm)
            · rename_i hsufOpt
              let sufRes : Option Bool × Nat × Nat :=
                forIn (m := Id) suf.data.toList ((none : Option Bool), (0 : Nat), (0 : Nat)) (fun c r =>
                  if (c == 42) = true then ForInStep.done (some false, r.2.1, r.2.2)
                  else if (c == 46) = true then
                    if (r.2.2 == 0) = true then ForInStep.done (some false, r.2.1, r.2.2)
                    else ForInStep.yield (none, r.2.1 + 1, 0)
                  else ForInStep.yield (none, r.2.1, r.2.2 + 1))
              have hsufEq : sufRes = (none, sufRes.2.1, sufRes.2.2) := Prod.ext hsufOpt rfl
              have ⟨hsufNoStar, hdotsEq⟩ := matchDns_suffix_loop_inv suf.data.toList 0 0 sufRes.2.1 sufRes.2.2 hsufEq
              split at hm
              · exact False.elim (Bool.false_ne_true hm)
              · rename_i hdotsOk
                have hdotsNe0 : sufRes.2.1 ≠ 0 := by
                  intro h0; apply hdotsOk; change (sufRes.2.1 == 0 || sufRes.2.2 == 0) = true; simp [h0]
                have hcntPos : suf.data.toList.count 46 ≥ 1 := by omega
                let d : Nat := forIn (m := Id) (List.range' 0 host.size) host.size (fun i cur =>
                  if (host[i]! == 46) = true then ForInStep.done i
                  else ForInStep.yield cur)
                change (if (d == 0 || decide (d >= host.size)) = true then false
                  else if (decide (d >= 4) && host[0]! == 120 && host[1]! == 110 && host[2]! == 45 && host[3]! == 45) = true then false
                  else host.extract (d + 1) host.size == suf) = true at hm
                split at hm
                · exact False.elim (Bool.false_ne_true hm)
                · rename_i hdRange
                  have hdNe0 : d ≠ 0 := by intro h0; apply hdRange; simp [h0]
                  have hdLt : d < host.size := by
                    by_cases h : d < host.size
                    · exact h
                    · exfalso; apply hdRange; simp [Nat.not_lt.mp h]
                  split at hm
                  · exact False.elim (Bool.false_ne_true hm)
                  · rename_i hnoPuny
                    have hrestEq : host.extract (d + 1) host.size = suf := by
                      simpa [beq_iff_eq] using hm
                    have hfdSpec := (matchDns_firstDot_loop_spec host 0 host.size host.size (Nat.le_refl _) (by omega)).1 hdLt
                    rcases hfdSpec with ⟨_, _, hdotAt, hnoDotBefore⟩
                    have hnoPuny' : ¬(d ≥ 4 ∧ host[0]! = 120 ∧ host[1]! = 110 ∧ host[2]! = 45 ∧ host[3]! = 45) := by
                      intro ⟨h1, h2, h3, h4, h5⟩
                      apply hnoPuny
                      simp [h1, h2, h3, h4, h5]
                    have hhostNeSuf : host ≠ suf := by
                      intro heq
                      have hsz1 : (host.extract (d + 1) host.size).size = host.size - (d + 1) := by
                        rw [ByteArray.size_extract]; omega
                      have hsz2 : suf.size = host.size := congrArg ByteArray.size heq.symm
                      have hsz3 : (host.extract (d + 1) host.size).size = suf.size := congrArg ByteArray.size hrestEq
                      omega
                    exact ⟨hsz4, hp0, hp1, hsufNoStar, hcntPos,
                      ⟨d, by omega, hdLt, hdotAt, fun j hj => hnoDotBefore j (Nat.zero_le j) hj,
                       hnoPuny', hrestEq, hhostNeSuf⟩⟩
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind] at hmatch hbody
  cases htr : (decide (rawHost.size > 0) && rawHost[rawHost.size - 1]! == 46)
  · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hmatch ⊢
    exact hbody rawHost hmatch
  · simp only [htr, ↓reduceIte] at hmatch ⊢
    exact hbody (rawHost.extract 0 (rawHost.size - 1)) hmatch

/-- **Concrete RFC 6125 Wildcard & Exact DNS Matching Security Matrix:**
Verifies case-insensitive exact match, trailing-dot normalization, valid single-label
wildcard match, and rejection of bare domain, multi-label subdomain, empty label,
TLD wildcard (`*.com`), partial-label wildcard (`f*.example.com`), double wildcard
(`*.*.example.com`), and punycode A-label (`xn--foo.example.com`). -/
theorem x509_matchDnsPattern_rfc6125_cases :
    X509.matchDnsPattern "api.sui.io" "API.SUI.IO." = true ∧
    X509.matchDnsPattern "*.example.com" "api.example.com" = true ∧
    X509.matchDnsPattern "*.example.com" "example.com" = false ∧
    X509.matchDnsPattern "*.example.com" "a.b.example.com" = false ∧
    X509.matchDnsPattern "*.example.com" ".example.com" = false ∧
    X509.matchDnsPattern "*.com" "example.com" = false ∧
    X509.matchDnsPattern "f*.example.com" "foo.example.com" = false ∧
    X509.matchDnsPattern "*.*.example.com" "a.b.example.com" = false ∧
    X509.matchDnsPattern "*.example.com" "xn--foo.example.com" = false := by
  simp only [X509.matchDnsPattern, X509.toLowerAscii, Std.Legacy.Range.forIn_eq_forIn_range']
  decide

/-- `X509.matchesHostname` rejects empty hostnames. -/
theorem x509_matchesHostname_empty (cert : X509.X509Cert) :
    X509.matchesHostname cert "" = false := by
  unfold X509.matchesHostname
  rfl

private theorem forIn_array_any_bool {α : Type} (arr : Array α) (p : α → Bool) :
    (Id.run do
      for x in arr do
        if p x then return true
      return false) = arr.any p := by
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, ← Array.forIn_toList, ← Array.any_toList]
  induction arr.toList with
  | nil => simp [List.forIn_nil, pure, Pure.pure]
  | cons x xs ih =>
    rw [List.forIn_cons]
    simp only [pure, Pure.pure, bind, Bind.bind, List.any_cons]
    cases hx : p x <;> simp [ih]

/-- **Universal IPv4 SAN Exact Match Soundness:**
Whenever `hostname` is non-empty and parses as an IPv4 address `ip4`, `X509.matchesHostname`
checks ONLY `cert.sanIps` for exact equality with `ip4` (never falling back to `sanDns` or `commonName`). -/
theorem x509_matchesHostname_ipv4_san_exact (cert : X509.X509Cert) (hostname : String)
    (ip4 : ByteArray) (hne : hostname.length > 0) (hip : X509.parseIpv4 hostname = some ip4) :
    X509.matchesHostname cert hostname = cert.sanIps.any (· == ip4) := by
  unfold X509.matchesHostname
  have hlen : (hostname.length == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hlen, Bool.false_eq_true, ↓reduceIte, hip]
  exact forIn_array_any_bool cert.sanIps (· == ip4)

/-- **Universal IPv6 SAN Exact Match Soundness:**
Whenever `hostname` is non-empty, is not IPv4, and parses as an IPv6 address `ip6`,
`X509.matchesHostname` checks ONLY `cert.sanIps` for exact equality with `ip6`. -/
theorem x509_matchesHostname_ipv6_san_exact (cert : X509.X509Cert) (hostname : String)
    (ip6 : ByteArray) (hne : hostname.length > 0)
    (h4 : X509.parseIpv4 hostname = none) (h6 : X509.parseIpv6 hostname = some ip6) :
    X509.matchesHostname cert hostname = cert.sanIps.any (· == ip6) := by
  unfold X509.matchesHostname
  have hlen : (hostname.length == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hlen, Bool.false_eq_true, ↓reduceIte, h4, h6]
  exact forIn_array_any_bool cert.sanIps (· == ip6)

/-- **RFC 6125 SAN Supersedes CommonName:**
When a certificate carries any SAN entry (`sanDns` or `sanIps`) and `hostname` is a DNS name
(not an IP literal), `X509.matchesHostname` matches exclusively against `cert.sanDns` and
never falls back to `cert.commonName`. -/
theorem x509_matchesHostname_san_blocks_cn_fallback (cert : X509.X509Cert) (hostname : String)
    (hne : hostname.length > 0)
    (h4 : X509.parseIpv4 hostname = none) (h6 : X509.parseIpv6 hostname = none)
    (hsan : cert.sanDns.size > 0 ∨ cert.sanIps.size > 0) :
    X509.matchesHostname cert hostname = cert.sanDns.any (fun dns => X509.matchDnsPattern dns hostname) := by
  unfold X509.matchesHostname
  have hlen : (hostname.length == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have hsan' : (decide (cert.sanDns.size > 0) || decide (cert.sanIps.size > 0)) = true := by
    rcases hsan with h | h <;> simp [h]
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hlen, Bool.false_eq_true, ↓reduceIte,
    h4, h6, hsan']
  exact forIn_array_any_bool cert.sanDns (fun dns => X509.matchDnsPattern dns hostname)

/-- **TLS 1.3 `CertificateVerify` Signature-Scheme / Key-Type Binding (RFC 8446 §4.4.3):**
- `.unsupported` keys always fail.
- ECDSA P-256 keys reject any scheme other than `ecdsa_secp256r1_sha256` (`0x0403`).
- ECDSA P-384 keys reject any scheme other than `ecdsa_secp384r1_sha384` (`0x0503`).
- Ed25519 keys reject any scheme other than `0x0807` or any signature whose length ≠ 64.
- RSA keys strictly forbid PKCS#1 v1.5 schemes (`0x0401`, `0x0501`, `0x0601`) in TLS 1.3. -/
theorem x509_verifyTls13CertVerify_scheme_binding :
    (∀ s c sig, X509.verifyTls13CertVerify .unsupported s c sig = false) ∧
    (∀ pt s c sig, s ≠ 0x0403 → X509.verifyTls13CertVerify (.ecP256 pt) s c sig = false) ∧
    (∀ pt s c sig, s ≠ 0x0503 → X509.verifyTls13CertVerify (.ecP384 pt) s c sig = false) ∧
    (∀ pk s c sig, (s ≠ 0x0807 ∨ sig.size ≠ 64) → X509.verifyTls13CertVerify (.ed25519 pk) s c sig = false) ∧
    (∀ n e c sig,
      X509.verifyTls13CertVerify (.rsa n e) 0x0401 c sig = false ∧
      X509.verifyTls13CertVerify (.rsa n e) 0x0501 c sig = false ∧
      X509.verifyTls13CertVerify (.rsa n e) 0x0601 c sig = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s c sig; rfl
  · intro pt s c sig h; unfold X509.verifyTls13CertVerify; simp [h]
  · intro pt s c sig h; unfold X509.verifyTls13CertVerify; simp [h]
  · intro pk s c sig h
    unfold X509.verifyTls13CertVerify
    rcases h with hs | hsz
    · simp [hs]
    · by_cases hs : s == 0x0807 <;> simp [hs, hsz]
  · intro n e c sig
    exact ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- Section 2: Net.RootCAs — Embedded Trust Store & PEM Framing Invariants
-- ============================================================================

/-- The embedded fallback WebPKI trust store is non-empty (13 well-known root CAs),
system bundle search paths contain all 4 standard OS locations under `/etc/`,
`maxBundleBytes` is 16 MiB, and PEM BEGIN/END markers are distinct with exact RFC 7468 byte lengths. -/
theorem rootCAs_store_and_marker_invariants :
    RootCAs.embeddedRootB64.size = 13 ∧
    RootCAs.embeddedRootB64.size > 0 ∧
    RootCAs.systemPaths.size = 4 ∧
    (∀ i (hi : i < RootCAs.systemPaths.size),
      RootCAs.systemPaths[i].toUTF8.extract 0 5 = "/etc/".toUTF8) ∧
    RootCAs.maxBundleBytes = 16 * 1024 * 1024 ∧
    RootCAs.beginMarker ≠ RootCAs.endMarker ∧
    RootCAs.beginMarker.size = 27 ∧
    RootCAs.endMarker.size = 25 := by
  refine ⟨rfl, by decide, rfl, ?_, rfl, by decide, rfl, rfl⟩
  intro i hi
  have hi4 : i < 4 := hi
  match i, hi4 with
  | 0, _ => exact (by decide : (RootCAs.systemPaths[0]'(by decide)).toUTF8.extract 0 5 = "/etc/".toUTF8)
  | 1, _ => exact (by decide : (RootCAs.systemPaths[1]'(by decide)).toUTF8.extract 0 5 = "/etc/".toUTF8)
  | 2, _ => exact (by decide : (RootCAs.systemPaths[2]'(by decide)).toUTF8.extract 0 5 = "/etc/".toUTF8)
  | 3, _ => exact (by decide : (RootCAs.systemPaths[3]'(by decide)).toUTF8.extract 0 5 = "/etc/".toUTF8)

/-- `RootCAs.findMarker` returns `buf.size` (not found) when the pattern is empty or
exceeds the remaining slice `buf[fromPos .. buf.size)`. -/
theorem rootCAs_findMarker_empty_or_oob (buf pat : ByteArray) (fromPos : Nat)
    (h : pat.size = 0 ∨ fromPos + pat.size > buf.size) :
    RootCAs.findMarker buf pat fromPos = buf.size := by
  unfold RootCAs.findMarker
  rcases h with h0 | hoob
  · simp [h0]
  · have : (pat.size == 0 || decide (fromPos + pat.size > buf.size)) = true := by simp [hoob]
    simp [this]

/-- `RootCAs.decodeBase64Slice` on an empty slice returns `ByteArray.empty`. -/
theorem rootCAs_decodeBase64Slice_empty (buf : ByteArray) (start stop : Nat) (h : stop ≤ start) :
    RootCAs.decodeBase64Slice buf start stop = ByteArray.empty := by
  unfold RootCAs.decodeBase64Slice
  have hsz : stop - start = 0 := by omega
  simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, hsz,
    ByteArray.emptyWithCapacity, ByteArray.empty]

/-- **DER Outer SEQUENCE Decoding & Malformed Base64 Rejection (`RootCAs.decodeBase64Slice`):**
1. All embedded X.509 PEM certificate prefixes (`"MIIF"`, `"MIIC"`, `"MIID"`) decode via
   `RootCAs.decodeBase64Slice` to DER tag `0x30` (CONSTRUCTED SEQUENCE) + `0x82` (2-byte length).
2. Whitespace (`\n`, `\r`, `' '`, `'\t'`) inside Base64 PEM lines is transparently ignored.
3. Any non-Base64 character (e.g. `'!'`) causes `decodeBase64Slice` to fail closed with `ByteArray.empty`. -/
theorem rootCAs_decodeBase64Slice_der_sequence_and_rejects_invalid :
    (∀ pfx ∈ ["MIIF", "MIIC", "MIID"],
      let hdr := RootCAs.decodeBase64Slice pfx.toUTF8 0 4
      hdr.size = 3 ∧ hdr[0]! = 0x30 ∧ hdr[1]! = 0x82) ∧
    (let ws := "MI\r\nIF".toUTF8
     RootCAs.decodeBase64Slice ws 0 ws.size = RootCAs.decodeBase64Slice "MIIF".toUTF8 0 4) ∧
    (let bad := "MI!F".toUTF8
     RootCAs.decodeBase64Slice bad 0 bad.size = ByteArray.empty) := by
  refine ⟨?_, ?_, ?_⟩
  · intro pfx hpfx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpfx
    rcases hpfx with rfl | rfl | rfl <;> (
      simp only [RootCAs.decodeBase64Slice, Std.Legacy.Range.forIn_eq_forIn_range']
      decide)
  · simp only [RootCAs.decodeBase64Slice, Std.Legacy.Range.forIn_eq_forIn_range']
    decide
  · simp only [RootCAs.decodeBase64Slice, Std.Legacy.Range.forIn_eq_forIn_range']
    decide

-- ============================================================================
-- Section 3: Net.QuicX509 — DER Wrap/Read Bijection & Ed25519 Peer-ID Invariants
-- ============================================================================

/-- **DER TLV Bounds Safety & Strict Progress (`QuicX509.readTlv`):**
Whenever `QuicX509.readTlv buf pos stop` succeeds, the TLV bounds satisfy
`t.fullOff = pos`, `pos + 2 ≤ t.cOff`, `t.nextPos = t.cOff + t.cLen`,
`pos < t.nextPos ≤ stop`, and `(t.tag &&& 0x1F) ≠ 0x1F`. -/
theorem quicX509_readTlv_bounds (buf : ByteArray) (pos stop : Nat) :
    let t := QuicX509.readTlv buf pos stop
    t.ok = true →
      t.fullOff = pos ∧
      pos + 2 ≤ t.cOff ∧
      t.nextPos = t.cOff + t.cLen ∧
      pos < t.nextPos ∧
      t.nextPos ≤ stop ∧
      (t.tag &&& 0x1F) ≠ 0x1F := by
  intro t hok
  dsimp only [t, QuicX509.readTlv] at hok ⊢
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind] at hok ⊢
  by_cases h1 : stop - pos < 2
  · simp [h1, QuicX509.badTlv] at hok
  · simp only [h1, ↓reduceIte] at hok ⊢
    by_cases h2 : ((buf[pos]! &&& 0x1F) == 0x1F) = true
    · simp [h2, QuicX509.badTlv] at hok
    · simp only [h2] at hok ⊢
      have htagNe : (buf[pos]! &&& 0x1F) ≠ 0x1F := by simpa [beq_iff_eq] using h2
      by_cases h3 : ((buf[pos + 1]!.toNat &&& 0x80) != 0) = true
      · simp only [h3, ↓reduceIte] at hok ⊢
        by_cases h4 : (((buf[pos + 1]!.toNat &&& 0x7F) == 0) ||
            decide ((buf[pos + 1]!.toNat &&& 0x7F) > 3) ||
            decide (stop - (pos + 2) < (buf[pos + 1]!.toNat &&& 0x7F))) = true
        · simp [h4, QuicX509.badTlv] at hok
        · simp only [h4] at hok ⊢
          by_cases h5 : (buf[pos + 2]! == 0) = true
          · simp [h5, QuicX509.badTlv] at hok
          · simp only [h5] at hok ⊢
            let lenVal : Nat := forIn (m := Id) [0:(buf[pos + 1]!.toNat &&& 0x7F)] 0 fun i s =>
              ForInStep.yield ((s <<< 8) ||| buf[pos + 2 + i]!.toNat)
            have hok' : (if lenVal < 128 then QuicX509.badTlv
              else if stop - (pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F)) < lenVal then QuicX509.badTlv
              else ⟨true, buf[pos]!, pos, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F),
                    lenVal, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F) + lenVal⟩).ok = true := hok
            by_cases h6 : lenVal < 128
            · simp [h6, QuicX509.badTlv] at hok'
            · by_cases h7 : stop - (pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F)) < lenVal
              · simp [h6, h7, QuicX509.badTlv] at hok'
              · have hres :
                    (if lenVal < 128 then QuicX509.badTlv
                     else if stop - (pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F)) < lenVal then QuicX509.badTlv
                     else ⟨true, buf[pos]!, pos, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F),
                           lenVal, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F) + lenVal⟩) =
                    ⟨true, buf[pos]!, pos, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F),
                     lenVal, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F) + lenVal⟩ := by
                  simp [h6, h7]
                have hgoal :
                    let r : QuicX509.Tlv := if lenVal < 128 then QuicX509.badTlv
                      else if stop - (pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F)) < lenVal then QuicX509.badTlv
                      else ⟨true, buf[pos]!, pos, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F),
                            lenVal, pos + 2 + (buf[pos + 1]!.toNat &&& 0x7F) + lenVal⟩
                    r.fullOff = pos ∧ pos + 2 ≤ r.cOff ∧ r.nextPos = r.cOff + r.cLen ∧
                      pos < r.nextPos ∧ r.nextPos ≤ stop ∧ (r.tag &&& 0x1F) ≠ 0x1F := by
                  dsimp only
                  rw [hres]
                  dsimp only
                  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h4
                  exact ⟨rfl, by omega, rfl, by omega, by omega, htagNe⟩
                exact hgoal
      · simp only [h3] at hok ⊢
        by_cases h4 : stop - (pos + 2) < buf[pos + 1]!.toNat
        · simp [h4, QuicX509.badTlv] at hok
        · have hres :
              (if stop - (pos + 2) < buf[pos + 1]!.toNat then QuicX509.badTlv
               else ⟨true, buf[pos]!, pos, pos + 2, buf[pos + 1]!.toNat, pos + 2 + buf[pos + 1]!.toNat⟩) =
              ⟨true, buf[pos]!, pos, pos + 2, buf[pos + 1]!.toNat, pos + 2 + buf[pos + 1]!.toNat⟩ := by
            simp [h4]
          have hgoal :
              let r : QuicX509.Tlv := if stop - (pos + 2) < buf[pos + 1]!.toNat then QuicX509.badTlv
                else ⟨true, buf[pos]!, pos, pos + 2, buf[pos + 1]!.toNat, pos + 2 + buf[pos + 1]!.toNat⟩
              r.fullOff = pos ∧ pos + 2 ≤ r.cOff ∧ r.nextPos = r.cOff + r.cLen ∧
                pos < r.nextPos ∧ r.nextPos ≤ stop ∧ (r.tag &&& 0x1F) ≠ 0x1F := by
            dsimp only
            rw [hres]
            dsimp only
            exact ⟨rfl, by omega, rfl, by omega, by omega, htagNe⟩
          exact hgoal

/-- Exact output size of `QuicX509.derWrap` across short (`< 128`), 1-byte long (`128..255`),
and 2-byte long (`≥ 256`) DER length encodings. -/
theorem quicX509_derWrap_size (tag : UInt8) (content : ByteArray) :
    (QuicX509.derWrap tag content).size =
      content.size + (if content.size < 128 then 2 else if content.size < 256 then 3 else 4) := by
  have hesz (k : Nat) : (ByteArray.emptyWithCapacity k).size = 0 := rfl
  unfold QuicX509.derWrap
  simp only [Id.run, pure, Pure.pure]
  split
  · rw [byteArray_copySlice_append_eq, ByteArray.size_append]
    simp only [ByteArray.size_push, hesz]
    omega
  · split
    · rw [byteArray_copySlice_append_eq, ByteArray.size_append]
      simp only [ByteArray.size_push, hesz]
      omega
    · rw [byteArray_copySlice_append_eq, ByteArray.size_append]
      simp only [ByteArray.size_push, hesz]
      omega

/-- **DER TLV Round-Trip Bijection (`QuicX509.readTlv` ∘ `QuicX509.derWrap`):**
For any valid single-byte ASN.1 tag (`(tag &&& 0x1F) ≠ 0x1F`) and any payload with
`content.size < 128`, `QuicX509.readTlv` decodes `QuicX509.derWrap tag content`
back to the exact tag, exact length, full consumption (`nextPos = wrapped.size`),
and identical content bytes. -/
theorem quicX509_readTlv_derWrap_short_roundtrip (tag : UInt8) (content : ByteArray)
    (htag : (tag &&& 0x1F) ≠ 0x1F) (hsz : content.size < 128) :
    let wrapped := QuicX509.derWrap tag content
    let t := QuicX509.readTlv wrapped 0 wrapped.size
    t.ok = true ∧
    t.tag = tag ∧
    t.cOff = 2 ∧
    t.cLen = content.size ∧
    t.nextPos = wrapped.size ∧
    wrapped.extract t.cOff (t.cOff + t.cLen) = content := by
  intro wrapped t
  let hdr := ByteArray.mk #[tag, content.size.toUInt8]
  have hhdr_sz : hdr.size = 2 := rfl
  have hwrap_eq : wrapped = hdr ++ content := by
    unfold wrapped QuicX509.derWrap
    simp only [Id.run, pure, Pure.pure, hsz, ↓reduceIte]
    have hhdr : ((ByteArray.emptyWithCapacity (4 + content.size)).push tag).push content.size.toUInt8 = hdr := by
      apply ByteArray.ext; apply Array.ext'
      simp [hdr, ByteArray.emptyWithCapacity, ByteArray.push]; rfl
    rw [hhdr, byteArray_copySlice_append_eq]
  have hwsz : wrapped.size = 2 + content.size := by
    rw [hwrap_eq, ByteArray.size_append, hhdr_sz]
  have hw0 : wrapped[0]! = tag := by
    rw [hwrap_eq, byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
  have hw1 : wrapped[1]! = content.size.toUInt8 := by
    rw [hwrap_eq, byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
  have hlenNat : content.size.toUInt8.toNat = content.size := by
    simp [Nat.toUInt8]; omega
  have hshortBit : (content.size &&& 0x80) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k = 7
    · subst hk
      have h7 : Nat.testBit content.size 7 = false := Nat.testBit_lt_two_pow (by omega)
      simp [h7]
    · have h0x80 : Nat.testBit 0x80 k = false := by
        have : (0x80 : Nat) = 2 ^ 7 := rfl
        rw [this, Nat.testBit_two_pow]
        simp [Ne.symm hk]
      simp [h0x80]
  have ht : t = ⟨true, tag, 0, 2, content.size, 2 + content.size⟩ := by
    unfold t QuicX509.readTlv
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind, Nat.zero_add, Nat.sub_zero,
      hwsz, hw0, hw1, hlenNat, hshortBit]
    have hge2 : ¬(2 + content.size < 2) := by omega
    have htagb : ((tag &&& 0x1F) == 0x1F) = false := by simp [htag]
    simp [hge2, htagb]
  rw [ht]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, by omega, ?_⟩
  apply byteArray_ext_getBang
  · rw [ByteArray.size_extract]; omega
  · intro i hi
    have hi' : i < content.size := by rw [ByteArray.size_extract] at hi; omega
    rw [byteArray_extract_getBang (by omega) (by omega), hwrap_eq]
    have := @byteArray_getBang_append_right hdr content i hi'
    simpa [hhdr_sz] using this

/-- `QuicX509.algEd25519Seq` is a valid 7-byte DER SEQUENCE wrapping `QuicX509.oidEd25519`
(OID 1.3.101.112, RFC 8410, no parameters), and `oidEkuServer` / `oidEkuClient` are distinct 8-byte OIDs. -/
theorem quicX509_ed25519_oid_and_eku_invariants :
    let t := QuicX509.expectTag QuicX509.algEd25519Seq 0 QuicX509.algEd25519Seq.size 0x30
    t.ok = true ∧
    t.nextPos = QuicX509.algEd25519Seq.size ∧
    QuicX509.algEd25519Seq.extract t.cOff (t.cOff + t.cLen) = QuicX509.oidEd25519 ∧
    QuicX509.oidEd25519.size = 5 ∧
    QuicX509.oidEkuServer ≠ QuicX509.oidEkuClient ∧
    QuicX509.oidEkuServer.size = 8 ∧
    QuicX509.oidEkuClient.size = 8 := by
  simp only [QuicX509.expectTag, QuicX509.readTlv, Std.Legacy.Range.forIn_eq_forIn_range']
  decide

/-- `QuicX509.eqlAsciiIgnoreCase` is reflexive on any slice matching the full buffer. -/
theorem quicX509_eqlAsciiIgnoreCase_refl (b : ByteArray) :
    QuicX509.eqlAsciiIgnoreCase b 0 b.size b = true := by
  unfold QuicX509.eqlAsciiIgnoreCase
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  have hloop : ∀ (l : List Nat),
      ((forIn (m := Id) l ((none : Option Bool), ()) (fun i _ =>
        if (QuicX509.asciiLower b[0 + i]! != QuicX509.asciiLower b[i]!) = true
        then ForInStep.done (some false, ())
        else ForInStep.yield (none, ()))) : Option Bool × Unit).1 = none := by
    intro l
    induction l with
    | nil => simp only [List.forIn_nil, pure, Pure.pure]
    | cons x xs ih =>
      rw [List.forIn_cons]
      simp only [bind, Bind.bind]
      have hcond : (QuicX509.asciiLower b[0 + x]! != QuicX509.asciiLower b[x]!) = false := by
        simp [Nat.zero_add]
      rw [hcond]
      exact ih
  rw [hloop]

/-- **Ed25519 SPKI 32-Byte Peer-ID Extraction Invariant (`QuicX509`):**
Whenever the SPKI `BIT STRING` (`0x03`) TLV succeeds inside `der[..sStop)` (`sStop ≤ der.size`)
with `spkiKey.cLen = 33` (1 unused-bits byte `0x00` + 32-byte Ed25519 public key),
the extracted PeerId `der.extract (spkiKey.cOff + 1) (spkiKey.cOff + 33)` has exact length **32**. -/
theorem quicX509_spki_extracted_peerId_size (der : ByteArray) (pos sStop : Nat)
    (hsStop : sStop ≤ der.size)
    (hok : (QuicX509.expectTag der pos sStop 0x03).ok = true)
    (hlen : (QuicX509.expectTag der pos sStop 0x03).cLen = 33) :
    let spkiKey := QuicX509.expectTag der pos sStop 0x03
    (der.extract (spkiKey.cOff + 1) (spkiKey.cOff + 33)).size = 32 := by
  intro spkiKey
  have hexp : QuicX509.expectTag der pos sStop 0x03 = QuicX509.readTlv der pos sStop ∧
      (QuicX509.readTlv der pos sStop).ok = true := by
    unfold QuicX509.expectTag at hok ⊢
    dsimp only at hok ⊢
    by_cases hc : ((QuicX509.readTlv der pos sStop).ok && ((QuicX509.readTlv der pos sStop).tag == 0x03)) = true
    · exact ⟨by simp [hc], (Bool.and_eq_true _ _ |>.mp hc).1⟩
    · simp [hc, QuicX509.badTlv] at hok
  have hb := quicX509_readTlv_bounds der pos sStop hexp.2
  have hspki : spkiKey = QuicX509.readTlv der pos sStop := hexp.1
  rw [← hspki] at hb
  rcases hb with ⟨_, _, hnext, _, hleStop, _⟩
  change spkiKey.cLen = 33 at hlen
  rw [ByteArray.size_extract]
  omega

/-- `QuicX509.verifyPeerCert` rejects empty or truncated DER inputs. -/
theorem quicX509_verifyPeerCert_rejects_short (der : ByteArray) (serverName : String)
    (isServer : Bool) (nowUnix : UInt64) (hshort : der.size < 2) :
    QuicX509.verifyPeerCert der serverName isServer nowUnix = QuicX509.CertResult.fail "bad der" := by
  unfold QuicX509.verifyPeerCert QuicX509.expectTag QuicX509.readTlv
  simp [Id.run, pure, Pure.pure, hshort, QuicX509.badTlv]

-- ============================================================================
-- Section 4: Net.Tls13 — Record Framing, HKDF Label, Nonce Uniqueness & CertVerify
-- ============================================================================

/-- TLS 1.3 maximum encrypted record length (RFC 8446 §5.2: `2^14 + 256`). -/
theorem tls13_maxRecord_rfc8446 : Tls13.maxRecord = 16384 + 256 := rfl

/-- `Tls13.u16` is the exact inverse of `Tls13.push16` for all 16-bit values. -/
theorem tls13_push16_u16_roundtrip (b : ByteArray) (v : Nat) (hv : v < 65536) :
    (Tls13.push16 b v).size = b.size + 2 ∧
    Tls13.u16 (Tls13.push16 b v) b.size = v := by
  unfold Tls13.push16 Tls13.u16 Tls13.u8
  have hsz1 : (b.push (v >>> 8).toUInt8).size = b.size + 1 := ByteArray.size_push
  have hsz2 : ((b.push (v >>> 8).toUInt8).push v.toUInt8).size = b.size + 2 := by
    rw [ByteArray.size_push, hsz1]
  have hg0 : ((b.push (v >>> 8).toUInt8).push v.toUInt8)[b.size]! = (v >>> 8).toUInt8 := by
    rw [byteArray_getBang_push_lt (by omega), byteArray_getBang_push_eq]
  have hg1 : ((b.push (v >>> 8).toUInt8).push v.toUInt8)[b.size + 1]! = v.toUInt8 := by
    have := @byteArray_getBang_push_eq (b.push (v >>> 8).toUInt8) v.toUInt8
    rwa [hsz1] at this
  refine ⟨hsz2, ?_⟩
  simp only [hsz2, show b.size < b.size + 2 by omega, show b.size + 1 < b.size + 2 by omega,
    ↓reduceIte, hg0, hg1]
  apply Nat.eq_of_testBit_eq
  intro k
  have htoNat (n : Nat) : n.toUInt8.toNat = n % 2 ^ 8 := by simp [Nat.toUInt8]
  simp only [htoNat, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < 8
  · have hge : ¬(8 ≤ k) := by omega
    simp [hk, hge]
  · by_cases hk16 : k < 16
    · have hge : 8 ≤ k := by omega
      have hsub : k - 8 < 8 := by omega
      have hadd : 8 + (k - 8) = k := by omega
      simp [hk, hge, hsub, hadd]
    · have hge : 8 ≤ k := by omega
      have hsub : ¬(k - 8 < 8) := by omega
      have hv0 : Nat.testBit v k = false := by
        apply Nat.testBit_lt_two_pow
        have hpow : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [hk, hge, hsub, hv0]

/-- `Tls13.u24` is the exact inverse of `Tls13.push24` for all 24-bit values. -/
theorem tls13_push24_u24_roundtrip (b : ByteArray) (v : Nat) (hv : v < 16777216) :
    (Tls13.push24 b v).size = b.size + 3 ∧
    Tls13.u24 (Tls13.push24 b v) b.size = v := by
  unfold Tls13.push24 Tls13.push16 Tls13.u24 Tls13.u8
  let b1 := b.push (v >>> 16).toUInt8
  let b2 := b1.push (v >>> 8).toUInt8
  let b3 := b2.push v.toUInt8
  have hs1 : b1.size = b.size + 1 := ByteArray.size_push
  have hs2 : b2.size = b.size + 2 := by dsimp only [b2]; rw [ByteArray.size_push, hs1]
  have hs3 : b3.size = b.size + 3 := by dsimp only [b3]; rw [ByteArray.size_push, hs2]
  have hg0 : b3[b.size]! = (v >>> 16).toUInt8 := by
    dsimp only [b3, b2, b1]
    rw [byteArray_getBang_push_lt (by rw [ByteArray.size_push, ByteArray.size_push]; omega),
        byteArray_getBang_push_lt (by rw [ByteArray.size_push]; omega),
        byteArray_getBang_push_eq]
  have hg1 : b3[b.size + 1]! = (v >>> 8).toUInt8 := by
    dsimp only [b3, b2]
    rw [byteArray_getBang_push_lt (by rw [ByteArray.size_push, hs1]; omega)]
    have := @byteArray_getBang_push_eq b1 (v >>> 8).toUInt8
    rwa [hs1] at this
  have hg2 : b3[b.size + 2]! = v.toUInt8 := by
    dsimp only [b3]
    have := @byteArray_getBang_push_eq b2 v.toUInt8
    rwa [hs2] at this
  change b3.size = b.size + 3 ∧
    (((if b.size < b3.size then b3[b.size]!.toNat else 0) <<< 16) |||
     ((if b.size + 1 < b3.size then b3[b.size + 1]!.toNat else 0) <<< 8) |||
     (if b.size + 2 < b3.size then b3[b.size + 2]!.toNat else 0)) = v
  refine ⟨hs3, ?_⟩
  simp only [hs3, show b.size < b.size + 3 by omega,
    show b.size + 1 < b.size + 3 by omega,
    show b.size + 2 < b.size + 3 by omega,
    ↓reduceIte, hg0, hg1, hg2]
  apply Nat.eq_of_testBit_eq
  intro k
  have htoNat (n : Nat) : n.toUInt8.toNat = n % 2 ^ 8 := by simp [Nat.toUInt8]
  simp only [htoNat, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h8 : k < 8
  · have h1 : ¬(16 ≤ k) := by omega
    have h2 : ¬(8 ≤ k) := by omega
    simp [h8, h1, h2]
  · by_cases h16 : k < 16
    · have h1 : ¬(16 ≤ k) := by omega
      have h2 : 8 ≤ k := by omega
      have h3 : k - 8 < 8 := by omega
      have h4 : 8 + (k - 8) = k := by omega
      simp [h8, h1, h2, h3, h4]
    · by_cases h24 : k < 24
      · have h1 : 16 ≤ k := by omega
        have h2 : k - 16 < 8 := by omega
        have h3 : ¬(k - 8 < 8) := by omega
        have h4 : 16 + (k - 16) = k := by omega
        simp [h8, h1, h2, h3, h4]
      · have h1 : ¬(k - 16 < 8) := by omega
        have h2 : ¬(k - 8 < 8) := by omega
        have hv0 : Nat.testBit v k = false := by
          apply Nat.testBit_lt_two_pow
          have hpow : 2 ^ 24 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [h8, h1, h2, hv0]

/-- **TLS 1.3 Record Framing (`Tls13.recordHeader`):**
Every encrypted record header has length 5, content type `ctype`, legacy record version
`0x0303` (RFC 8446 §5.1), and big-endian 16-bit record length `len` (for `len < 65536`). -/
theorem tls13_recordHeader_framing (ctype : UInt8) (len : Nat) (hlen : len < 65536) :
    let h := Tls13.recordHeader ctype len
    h.size = 5 ∧
    h[0]! = ctype ∧
    Tls13.u16 h 1 = 0x0303 ∧
    Tls13.u16 h 3 = len := by
  intro h
  have hh : h = ByteArray.mk #[ctype, 0x03, 0x03, (len >>> 8).toUInt8, len.toUInt8] := by
    unfold h Tls13.recordHeader Tls13.push16
    apply ByteArray.ext; apply Array.ext'
    simp [ByteArray.emptyWithCapacity, ByteArray.push]; rfl
  rw [hh]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have hsz5 : (ByteArray.mk #[ctype, 0x03, 0x03, (len >>> 8).toUInt8, len.toUInt8]).size = 5 := rfl
    have hg1 : (ByteArray.mk #[ctype, 0x03, 0x03, (len >>> 8).toUInt8, len.toUInt8])[1]! = 0x03 := by
      rw [byteArray_getBang_eq (by rw [hsz5]; omega)]; rfl
    have hg2 : (ByteArray.mk #[ctype, 0x03, 0x03, (len >>> 8).toUInt8, len.toUInt8])[2]! = 0x03 := by
      rw [byteArray_getBang_eq (by rw [hsz5]; omega)]; rfl
    unfold Tls13.u16 Tls13.u8
    rw [hsz5]
    simp only [show 1 < 5 by omega, show 2 < 5 by omega, ↓reduceIte, hg1, hg2]
    rfl
  · have hpush := (tls13_push16_u16_roundtrip (ByteArray.mk #[ctype, 0x03, 0x03]) len hlen).2
    have heq : Tls13.push16 (ByteArray.mk #[ctype, 0x03, 0x03]) len =
        ByteArray.mk #[ctype, 0x03, 0x03, (len >>> 8).toUInt8, len.toUInt8] := by
      unfold Tls13.push16
      apply ByteArray.ext; apply Array.ext'
      simp [ByteArray.push]
    rw [heq] at hpush
    exact hpush

/-- **`Hkdf.label` RFC 8446 §7.1 Construction Invariant:**
`Hkdf.label lbl ctx len` encodes the 2-byte big-endian length `len`, the 1-byte label length
`6 + lbl.toUTF8.size`, the mandatory `"tls13 "` prefix, the label UTF-8 bytes, the 1-byte
context length, and the context bytes. -/
theorem tls13_hkdf_label_spec (lbl : String) (ctx : ByteArray) (len : Nat)
    (hlen : len < 65536) (hlbl : lbl.toUTF8.size < 250) (hctx : ctx.size < 256) :
    let info := Hkdf.label lbl ctx len
    info.size = 10 + lbl.toUTF8.size + ctx.size ∧
    Tls13.u16 info 0 = len ∧
    info[2]! = (6 + lbl.toUTF8.size).toUInt8 ∧
    info.extract 3 9 = "tls13 ".toUTF8 ∧
    info.extract 9 (9 + lbl.toUTF8.size) = lbl.toUTF8 ∧
    info[9 + lbl.toUTF8.size]! = ctx.size.toUInt8 ∧
    info.extract (10 + lbl.toUTF8.size) (10 + lbl.toUTF8.size + ctx.size) = ctx := by
  intro info
  have hpfx_sz : ("tls13 ".toUTF8).size = 6 := rfl
  let hdr := ByteArray.mk #[(len >>> 8).toUInt8, len.toUInt8, (6 + lbl.toUTF8.size).toUInt8]
  let ctxLenB := ByteArray.mk #[ctx.size.toUInt8]
  have hhdr_sz : hdr.size = 3 := rfl
  have hcl_sz : ctxLenB.size = 1 := rfl
  have hinfo_eq : info = hdr ++ "tls13 ".toUTF8 ++ lbl.toUTF8 ++ ctxLenB ++ ctx := by
    unfold info Hkdf.label
    simp only [Id.run, pure, Pure.pure]
    have hfull_sz : ("tls13 ".toUTF8 ++ lbl.toUTF8).size = 6 + lbl.toUTF8.size := by
      rw [ByteArray.size_append, hpfx_sz]
    have hhdr : (((ByteArray.emptyWithCapacity (4 + ("tls13 ".toUTF8 ++ lbl.toUTF8).size + ctx.size)).push
        (len >>> 8).toUInt8).push len.toUInt8).push ("tls13 ".toUTF8 ++ lbl.toUTF8).size.toUInt8 = hdr := by
      rw [hfull_sz]
      apply ByteArray.ext; apply Array.ext'
      simp [hdr, ByteArray.emptyWithCapacity, ByteArray.push]; rfl
    rw [hhdr]
    have hpush_app (a : ByteArray) (x : UInt8) : a.push x = a ++ ByteArray.mk #[x] := by
      apply byteArray_ext_getBang
      · simp [ByteArray.size_push, ByteArray.size_append]; rfl
      · intro i hi
        rw [ByteArray.size_push] at hi
        by_cases hlt : i < a.size
        · rw [byteArray_getBang_push_lt hlt, byteArray_getBang_append_left hlt]
        · have heq : i = a.size := by omega
          subst heq
          rw [byteArray_getBang_push_eq]
          have h1 : (ByteArray.mk #[x]).size = 1 := rfl
          have h0 : (ByteArray.mk #[x])[0]! = x := rfl
          have := @byteArray_getBang_append_right a (ByteArray.mk #[x]) 0 (by rw [h1]; omega)
          rw [h0, Nat.add_zero] at this
          exact this.symm
    rw [hpush_app]
    have hassoc (x y z : ByteArray) : x ++ (y ++ z) = (x ++ y) ++ z := by
      apply ByteArray.ext
      apply Array.ext'
      simp [Array.toList_append]
    rw [hassoc]
  have hsz9 : (hdr ++ "tls13 ".toUTF8).size = 9 := by rw [ByteArray.size_append, hhdr_sz, hpfx_sz]
  have hszL : (hdr ++ "tls13 ".toUTF8 ++ lbl.toUTF8).size = 9 + lbl.toUTF8.size := by
    rw [ByteArray.size_append, hsz9]
  have hsz10 : (hdr ++ "tls13 ".toUTF8 ++ lbl.toUTF8 ++ ctxLenB).size = 10 + lbl.toUTF8.size := by
    rw [ByteArray.size_append, hszL, hcl_sz]; omega
  have hsz : info.size = 10 + lbl.toUTF8.size + ctx.size := by
    rw [hinfo_eq, ByteArray.size_append, hsz10]
  refine ⟨hsz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- u16 info 0 = len
    have h0 : info[0]! = (len >>> 8).toUInt8 := by
      rw [hinfo_eq,
          byteArray_getBang_append_left (by rw [hsz10]; omega),
          byteArray_getBang_append_left (by rw [hszL]; omega),
          byteArray_getBang_append_left (by rw [hsz9]; omega),
          byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]
      rfl
    have h1 : info[1]! = len.toUInt8 := by
      rw [hinfo_eq,
          byteArray_getBang_append_left (by rw [hsz10]; omega),
          byteArray_getBang_append_left (by rw [hszL]; omega),
          byteArray_getBang_append_left (by rw [hsz9]; omega),
          byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]
      rfl
    have hrt := (tls13_push16_u16_roundtrip ByteArray.empty len hlen).2
    have hpush_sz : (Tls13.push16 ByteArray.empty len).size = 2 :=
      (tls13_push16_u16_roundtrip ByteArray.empty len hlen).1
    have hp0 : (Tls13.push16 ByteArray.empty len)[0]! = (len >>> 8).toUInt8 := by
      unfold Tls13.push16
      have h1sz : (ByteArray.empty.push (len >>> 8).toUInt8).size = 1 := by
        rw [ByteArray.size_push]; rfl
      rw [byteArray_getBang_push_lt (by rw [h1sz]; omega)]
      exact @byteArray_getBang_push_eq ByteArray.empty _
    have hp1 : (Tls13.push16 ByteArray.empty len)[1]! = len.toUInt8 := by
      unfold Tls13.push16
      have h1sz : (ByteArray.empty.push (len >>> 8).toUInt8).size = 1 := by
        rw [ByteArray.size_push]; rfl
      have := @byteArray_getBang_push_eq (ByteArray.empty.push (len >>> 8).toUInt8) len.toUInt8
      rwa [h1sz] at this
    unfold Tls13.u16 Tls13.u8 at hrt ⊢
    have hempty0 : ByteArray.empty.size = 0 := rfl
    rw [hempty0, Nat.zero_add] at hrt
    simp only [hpush_sz, show 0 < 2 by omega, show 1 < 2 by omega, ↓reduceIte, hp0, hp1] at hrt
    simp only [hsz, show 0 < 10 + lbl.toUTF8.size + ctx.size by omega,
      show 1 < 10 + lbl.toUTF8.size + ctx.size by omega, ↓reduceIte, h0, h1]
    exact hrt
  · -- info[2]!
    rw [hinfo_eq,
        byteArray_getBang_append_left (by rw [hsz10]; omega),
        byteArray_getBang_append_left (by rw [hszL]; omega),
        byteArray_getBang_append_left (by rw [hsz9]; omega),
        byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]
    rfl
  · -- extract 3 9 = "tls13 ".toUTF8
    apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      have hi' : i < 6 := by omega
      rw [byteArray_extract_getBang (by omega) (by omega), hinfo_eq,
          byteArray_getBang_append_left (by rw [hsz10]; omega),
          byteArray_getBang_append_left (by rw [hszL]; omega),
          byteArray_getBang_append_left (by rw [hsz9]; omega)]
      have hri := @byteArray_getBang_append_right hdr "tls13 ".toUTF8 i (by rw [hpfx_sz]; omega)
      rw [hhdr_sz] at hri
      exact hri
  · -- extract 9 (9 + lbl.toUTF8.size) = lbl.toUTF8
    apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      have hi' : i < lbl.toUTF8.size := by omega
      rw [byteArray_extract_getBang (by omega) (by omega), hinfo_eq,
          byteArray_getBang_append_left (by rw [hsz10]; omega),
          byteArray_getBang_append_left (by rw [hszL]; omega)]
      have hri := @byteArray_getBang_append_right (hdr ++ "tls13 ".toUTF8) lbl.toUTF8 i hi'
      rw [hsz9] at hri
      exact hri
  · -- info[9 + lbl.toUTF8.size]!
    rw [hinfo_eq, byteArray_getBang_append_left (by rw [hsz10]; omega)]
    have hri := @byteArray_getBang_append_right (hdr ++ "tls13 ".toUTF8 ++ lbl.toUTF8) ctxLenB 0 (by rw [hcl_sz]; omega)
    rw [hszL, Nat.add_zero] at hri
    exact hri
  · -- extract (10 + lbl.toUTF8.size) ... = ctx
    apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      have hi' : i < ctx.size := by omega
      rw [byteArray_extract_getBang (by omega) (by omega), hinfo_eq]
      have hri := @byteArray_getBang_append_right
        (hdr ++ "tls13 ".toUTF8 ++ lbl.toUTF8 ++ ctxLenB) ctx i hi'
      rw [hsz10] at hri
      exact hri

/-- **TLS 1.3 Key-Schedule Domain Separation (`Hkdf.label` Injectivity):**
Distinct `(lbl, ctx, len)` tuples within RFC 8446 length limits ALWAYS produce distinct
`HkdfLabel` byte strings, guaranteeing domain separation across all TLS 1.3 traffic keys,
IVs, Finished MAC keys, and KeyUpdate derivations. -/
theorem tls13_hkdf_label_injective (lbl1 lbl2 : String) (ctx1 ctx2 : ByteArray) (len1 len2 : Nat)
    (hl1 : lbl1.toUTF8.size < 250) (hl2 : lbl2.toUTF8.size < 250)
    (hc1 : ctx1.size < 256) (hc2 : ctx2.size < 256)
    (hn1 : len1 < 65536) (hn2 : len2 < 65536)
    (heq : Hkdf.label lbl1 ctx1 len1 = Hkdf.label lbl2 ctx2 len2) :
    lbl1.toUTF8 = lbl2.toUTF8 ∧ ctx1 = ctx2 ∧ len1 = len2 := by
  have s1 := tls13_hkdf_label_spec lbl1 ctx1 len1 hn1 hl1 hc1
  have s2 := tls13_hkdf_label_spec lbl2 ctx2 len2 hn2 hl2 hc2
  rcases s1 with ⟨hsz1, hu1, h2_1, _, hlbl1, _, hctx1⟩
  rcases s2 with ⟨hsz2, hu2, h2_2, _, hlbl2, _, hctx2⟩
  have hlen : len1 = len2 := by rw [← hu1, ← hu2, heq]
  have hlblSz : lbl1.toUTF8.size = lbl2.toUTF8.size := by
    have hbyte : (6 + lbl1.toUTF8.size).toUInt8 = (6 + lbl2.toUTF8.size).toUInt8 := by
      rw [← h2_1, ← h2_2, heq]
    have hnat := congrArg UInt8.toNat hbyte
    simp only [Nat.toUInt8, UInt8.toNat_ofNat'] at hnat
    omega
  have hlblEq : lbl1.toUTF8 = lbl2.toUTF8 := by
    rw [← hlbl1, ← hlbl2, heq, hlblSz]
  have hctxSz : ctx1.size = ctx2.size := by
    have hszEq := congrArg ByteArray.size heq
    rw [hsz1, hsz2] at hszEq
    omega
  have hctxEq : ctx1 = ctx2 := by
    rw [← hctx1, ← hctx2, heq, hlblSz, hctxSz]
  exact ⟨hlblEq, hctxEq, hlen⟩

-- ------------------------------------------------------------------ Per-Record Nonce Uniqueness

/-- Exact 12-byte specification of `Tls13.Dir.nonce`:
preserves length 12, leaves IV bytes `0..3` intact, and XORs the big-endian 64-bit
sequence number into bytes `4..11`. -/
theorem tls13_dir_nonce_spec (d : Tls13.Dir) (hiv : d.iv.size = 12) :
    d.nonce.size = 12 ∧
    (∀ i < 4, d.nonce[i]! = d.iv[i]!) ∧
    (∀ k < 8, d.nonce[4 + k]! = d.iv[4 + k]! ^^^ (d.seq >>> (8 * (7 - k)).toUInt64).toUInt8) := by
  have hgen : ∀ (m n : Nat) (acc : ByteArray),
      n + m = 8 →
      acc.size = 12 →
      (∀ i < 4, acc[i]! = d.iv[i]!) →
      (∀ k < n, acc[4 + k]! = d.iv[4 + k]! ^^^ (d.seq >>> (8 * (7 - k)).toUInt64).toUInt8) →
      (∀ k, n ≤ k → k < 8 → acc[4 + k]! = d.iv[4 + k]!) →
      let out : ByteArray := forIn (m := Id) (List.range' n m) acc fun i cur =>
        ForInStep.yield (cur.set! (4 + i) (cur[4 + i]! ^^^ (d.seq >>> (8 * (7 - i)).toUInt64).toUInt8))
      out.size = 12 ∧
      (∀ i < 4, out[i]! = d.iv[i]!) ∧
      (∀ k < 8, out[4 + k]! = d.iv[4 + k]! ^^^ (d.seq >>> (8 * (7 - k)).toUInt64).toUInt8) := by
    intro m
    induction m with
    | zero =>
      intro n acc hnm hsz hpfx hdone _
      exact ⟨hsz, hpfx, fun k hk => hdone k (by omega)⟩
    | succ m' ih =>
      intro n acc hnm hsz hpfx hdone hrem
      let acc' := acc.set! (4 + n) (acc[4 + n]! ^^^ (d.seq >>> (8 * (7 - n)).toUInt64).toUInt8)
      have hstep : (forIn (m := Id) (List.range' n (m' + 1)) acc fun i cur =>
          ForInStep.yield (cur.set! (4 + i) (cur[4 + i]! ^^^ (d.seq >>> (8 * (7 - i)).toUInt64).toUInt8))) =
        forIn (m := Id) (List.range' (n + 1) m') acc' fun i cur =>
          ForInStep.yield (cur.set! (4 + i) (cur[4 + i]! ^^^ (d.seq >>> (8 * (7 - i)).toUInt64).toUInt8)) := by
        rw [List.range'_succ, List.forIn_cons]; rfl
      dsimp only
      rw [hstep]
      apply ih (n + 1) acc' (by omega)
      · rw [byteArray_size_setBang]; exact hsz
      · intro i hi
        rw [byteArray_getBang_setBang_ne (by omega) (by omega)]
        exact hpfx i hi
      · intro k hk
        by_cases hkn : k = n
        · subst hkn
          rw [byteArray_getBang_setBang_eq (by omega), hrem k (Nat.le_refl _) (by omega)]
        · rw [byteArray_getBang_setBang_ne (by omega) (by omega)]
          exact hdone k (by omega)
      · intro k hk1 hk2
        rw [byteArray_getBang_setBang_ne (by omega) (by omega)]
        exact hrem k (by omega) hk2
  unfold Tls13.Dir.nonce
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  exact hgen 8 0 d.iv (by omega) hiv (fun _ _ => rfl) (fun _ hk => by omega) (fun _ _ _ => rfl)

/-- **Per-Record Nonce Uniqueness (`Tls13.Dir.nonce` Injectivity):**
For any two TLS 1.3 record directions sharing the same 12-byte traffic IV, equal
per-record nonces imply identical 64-bit sequence numbers (`d1.seq = d2.seq`).
Combined with monotonic sequence increment (`Dir.seal`), this guarantees AEAD
nonces are NEVER reused within a traffic key generation! -/
theorem tls13_dir_nonce_injective (d1 d2 : Tls13.Dir)
    (hiv : d1.iv = d2.iv) (hsz : d1.iv.size = 12)
    (hnonce : d1.nonce = d2.nonce) : d1.seq = d2.seq := by
  have s1 := tls13_dir_nonce_spec d1 hsz
  have s2 := tls13_dir_nonce_spec d2 (hiv ▸ hsz)
  have hbyte : ∀ k < 8,
      (d1.seq >>> (8 * (7 - k)).toUInt64).toUInt8 = (d2.seq >>> (8 * (7 - k)).toUInt64).toUInt8 := by
    intro k hk
    have heq := congrArg (fun b : ByteArray => b[4 + k]!) hnonce
    rw [s1.2.2 k hk, s2.2.2 k hk, ← hiv] at heq
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro b
    have hbit := congrArg (fun x : UInt8 => Nat.testBit x.toNat b) heq
    simp only [UInt8.toNat_xor, Nat.testBit_xor] at hbit
    revert hbit
    generalize Nat.testBit d1.iv[4 + k]!.toNat b = a
    generalize Nat.testBit (d1.seq >>> (8 * (7 - k)).toUInt64).toUInt8.toNat b = x
    generalize Nat.testBit (d2.seq >>> (8 * (7 - k)).toUInt64).toUInt8.toNat b = y
    cases a <;> cases x <;> cases y <;> decide
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 64
  · let k := 7 - b / 8
    have hk : k < 8 := by omega
    have hrem : b % 8 < 8 := Nat.mod_lt b (by omega)
    have hbit := congrArg (fun x : UInt8 => Nat.testBit x.toNat (b % 8)) (hbyte k hk)
    have hmod64 : ((8 * (7 - k)).toUInt64).toNat % 64 = 8 * (b / 8) := by
      have : ((8 * (7 - k)).toUInt64).toNat = 8 * (7 - k) := by
        simp [Nat.toUInt64]; omega
      rw [this]; omega
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, hrem, decide_true, Bool.true_and, hmod64] at hbit
    have hrecomb : 8 * (b / 8) + b % 8 = b := by omega
    simpa [hrecomb] using hbit
  · have h1 : Nat.testBit d1.seq.toNat b = false := by
      apply Nat.testBit_lt_two_pow
      have hpow : 2 ^ 64 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : d1.seq.toNat < 2 ^ 64 := d1.seq.toBitVec.isLt
      omega
    have h2 : Nat.testBit d2.seq.toNat b = false := by
      apply Nat.testBit_lt_two_pow
      have hpow : 2 ^ 64 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : d2.seq.toNat < 2 ^ 64 := d2.seq.toBitVec.isLt
      omega
    rw [h1, h2]

/-- Both `Dir.seal` and `Dir.unseal` strictly advance the sequence counter by 1,
while preserving the traffic IV and key. -/
theorem tls13_dir_seal_unseal_advance_seq (d : Tls13.Dir) (ctype : UInt8) (data hdr body : ByteArray) :
    (d.seal ctype data).2.seq = d.seq + 1 ∧
    (d.seal ctype data).2.iv = d.iv ∧
    (d.unseal hdr body).2.seq = d.seq + 1 ∧
    (d.unseal hdr body).2.iv = d.iv := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **RFC 8446 §4.4.3 `CertificateVerify` Signed-Input Prefix & Injectivity:**
`Tls13.certVerifyContent h` is exactly 64 space bytes (`0x20`), followed by
`"TLS 1.3, server CertificateVerify"`, followed by a `0x00` separator, followed by `h`. -/
theorem tls13_certVerifyContent_spec (h : ByteArray) :
    let out := Tls13.certVerifyContent h
    out.size = 98 + h.size ∧
    (∀ i < 64, out[i]! = 0x20) ∧
    out.extract 64 97 = "TLS 1.3, server CertificateVerify".toUTF8 ∧
    out[97]! = 0x00 ∧
    out.extract 98 (98 + h.size) = h := by
  intro out
  have hloop : ∀ (n start : Nat) (acc : ByteArray),
      let r : ByteArray := forIn (m := Id) (List.range' start n) acc (fun _ b => ForInStep.yield (b.push 0x20))
      r.size = acc.size + n ∧
      (∀ i < acc.size, r[i]! = acc[i]!) ∧
      (∀ i, acc.size ≤ i → i < acc.size + n → r[i]! = 0x20) := by
    intro n
    induction n with
    | zero =>
      intro start acc
      simp only [List.range'_zero, List.forIn_nil, pure, Pure.pure]
      exact ⟨by omega, fun _ _ => trivial, fun _ h1 h2 => by omega⟩
    | succ k ih =>
      intro start acc
      have hstep : (forIn (m := Id) (List.range' start (k + 1)) acc (fun _ b => ForInStep.yield (b.push 0x20))) =
          forIn (m := Id) (List.range' (start + 1) k) (acc.push 0x20) (fun _ b => ForInStep.yield (b.push 0x20)) := by
        rw [List.range'_succ, List.forIn_cons]; rfl
      dsimp only
      rw [hstep]
      have ⟨hsz, hpre, hsp⟩ := ih (start + 1) (acc.push 0x20)
      rw [ByteArray.size_push] at hsz hpre hsp
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi
        rw [hpre i (by omega), byteArray_getBang_push_lt hi]
      · intro i hi1 hi2
        by_cases heq : i = acc.size
        · subst heq
          rw [hpre acc.size (by omega), byteArray_getBang_push_eq]
        · exact hsp i (by omega) (by omega)
  let b64 : ByteArray := forIn (m := Id) (List.range' 0 64)
    (ByteArray.emptyWithCapacity (64 + 34 + h.size)) (fun _ b => ForInStep.yield (b.push 0x20))
  have hb64_spec := hloop 64 0 (ByteArray.emptyWithCapacity (64 + 34 + h.size))
  have hempty_sz : (ByteArray.emptyWithCapacity (64 + 34 + h.size)).size = 0 := rfl
  have hb64_sz : b64.size = 64 := by
    have := hb64_spec.1; rw [hempty_sz] at this; exact this
  have hb64_get : ∀ i < 64, b64[i]! = 0x20 := by
    intro i hi
    have := hb64_spec.2.2 i
    rw [hempty_sz] at this
    exact this (Nat.zero_le i) (by omega)
  let pfx := (b64 ++ "TLS 1.3, server CertificateVerify".toUTF8).push 0x00
  have hout : out = pfx ++ h := by
    unfold out Tls13.certVerifyContent
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
    rfl
  have hstr_sz : ("TLS 1.3, server CertificateVerify".toUTF8).size = 33 := rfl
  have h97_sz : (b64 ++ "TLS 1.3, server CertificateVerify".toUTF8).size = 97 := by
    rw [ByteArray.size_append, hb64_sz, hstr_sz]
  have hpfx_sz : pfx.size = 98 := by
    dsimp only [pfx]; rw [ByteArray.size_push, h97_sz]
  have hsz : out.size = 98 + h.size := by rw [hout, ByteArray.size_append, hpfx_sz]
  refine ⟨hsz, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hout, byteArray_getBang_append_left (by rw [hpfx_sz]; omega)]
    dsimp only [pfx]
    rw [byteArray_getBang_push_lt (by rw [h97_sz]; omega),
        byteArray_getBang_append_left (by rw [hb64_sz]; omega)]
    exact hb64_get i hi
  · apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      have hi' : i < 33 := by omega
      rw [byteArray_extract_getBang (by omega) (by omega), hout,
          byteArray_getBang_append_left (by rw [hpfx_sz]; omega)]
      dsimp only [pfx]
      rw [byteArray_getBang_push_lt (by rw [h97_sz]; omega)]
      have hri := @byteArray_getBang_append_right b64 "TLS 1.3, server CertificateVerify".toUTF8 i (by rw [hstr_sz]; omega)
      rw [hb64_sz] at hri
      exact hri
  · rw [hout, byteArray_getBang_append_left (by rw [hpfx_sz]; omega)]
    dsimp only [pfx]
    have hlast := @byteArray_getBang_push_eq (b64 ++ "TLS 1.3, server CertificateVerify".toUTF8) 0x00
    rwa [h97_sz] at hlast
  · apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      have hi' : i < h.size := by omega
      rw [byteArray_extract_getBang (by omega) (by omega), hout]
      have hri := @byteArray_getBang_append_right pfx h i hi'
      rw [hpfx_sz] at hri
      exact hri

theorem tls13_certVerifyContent_injective (h1 h2 : ByteArray)
    (heq : Tls13.certVerifyContent h1 = Tls13.certVerifyContent h2) : h1 = h2 := by
  have s1 := tls13_certVerifyContent_spec h1
  have s2 := tls13_certVerifyContent_spec h2
  have hsz : h1.size = h2.size := by
    have := congrArg ByteArray.size heq
    rw [s1.1, s2.1] at this; omega
  rw [← s1.2.2.2.2, ← s2.2.2.2.2, heq, hsz]

/-- **Constant-Time Equality Soundness & Completeness (`Tls13.ctEq`):**
`Tls13.ctEq a b = true` if and only if `a = b`. -/
theorem tls13_ctEq_iff (a b : ByteArray) :
    Tls13.ctEq a b = true ↔ a = b := by
  unfold Tls13.ctEq
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  by_cases hsz : a.size = b.size
  · have hne : (a.size != b.size) = false := by simp [hsz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    have hloop : ∀ (m start : Nat) (acc : UInt8),
        (forIn (m := Id) (List.range' start m) acc
          (fun i cur => ForInStep.yield (cur ||| (a[i]! ^^^ b[i]!))) : UInt8) = 0 ↔
        acc = 0 ∧ ∀ i, start ≤ i → i < start + m → a[i]! = b[i]! := by
      intro m
      induction m with
      | zero =>
        intro start acc
        exact ⟨fun h => ⟨h, fun _ h1 h2 => by omega⟩, fun h => h.1⟩
      | succ m' ih =>
        intro start acc
        have hstep : (forIn (m := Id) (List.range' start (m' + 1)) acc
            (fun i cur => ForInStep.yield (cur ||| (a[i]! ^^^ b[i]!))) : UInt8) =
          forIn (m := Id) (List.range' (start + 1) m') (acc ||| (a[start]! ^^^ b[start]!))
            (fun i cur => ForInStep.yield (cur ||| (a[i]! ^^^ b[i]!))) := by
          rw [List.range'_succ, List.forIn_cons]; rfl
        rw [hstep, ih (start + 1)]
        have hor0 : (acc ||| (a[start]! ^^^ b[start]!)) = 0 ↔ acc = 0 ∧ a[start]! = b[start]! := by
          constructor
          · intro h
            have h1 : acc = 0 := by
              apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
              have hk := congrArg (fun x : UInt8 => Nat.testBit x.toNat k) h
              simp only [UInt8.toNat_or, Nat.testBit_or, UInt8.toNat_zero, Nat.zero_testBit] at hk ⊢
              revert hk
              generalize Nat.testBit acc.toNat k = x
              generalize Nat.testBit (a[start]! ^^^ b[start]!).toNat k = y
              cases x <;> cases y <;> decide
            have h2 : a[start]! = b[start]! := by
              apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
              have hk := congrArg (fun x : UInt8 => Nat.testBit x.toNat k) h
              simp only [UInt8.toNat_or, UInt8.toNat_xor, Nat.testBit_or, Nat.testBit_xor,
                UInt8.toNat_zero, Nat.zero_testBit] at hk
              revert hk
              generalize Nat.testBit acc.toNat k = z
              generalize Nat.testBit a[start]!.toNat k = x
              generalize Nat.testBit b[start]!.toNat k = y
              cases z <;> cases x <;> cases y <;> decide
            exact ⟨h1, h2⟩
          · intro ⟨h1, h2⟩; subst h1; rw [h2]; simp
        rw [hor0]
        constructor
        · intro ⟨⟨ha, hcur⟩, hrest⟩
          refine ⟨ha, fun i hi1 hi2 => ?_⟩
          by_cases hi : i = start
          · subst hi; exact hcur
          · exact hrest i (by omega) (by omega)
        · intro ⟨ha, hall⟩
          exact ⟨⟨ha, hall start (Nat.le_refl _) (by omega)⟩, fun i hi1 hi2 => hall i (by omega) (by omega)⟩
    change (forIn (m := Id) (List.range' 0 a.size) 0 _ : UInt8) = 0 ↔ a = b
    rw [hloop a.size 0 0]
    constructor
    · intro ⟨_, hall⟩
      exact byteArray_ext_getBang a b hsz (fun i hi => hall i (Nat.zero_le i) (by omega))
    · intro heq; subst heq; exact ⟨rfl, fun _ _ _ => rfl⟩
  · have hne : (a.size != b.size) = true := by simp [bne_iff_ne, hsz]
    simp only [hne, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro heq; subst heq; exact hsz rfl

/-- Default TLS 1.3 client constructors enable full X.509 & `CertificateVerify` verification. -/
theorem tls13_default_verifyCert_true (host : String) (random sid priv : ByteArray)
    (roots : Array X509.X509Cert) (nowSec : UInt64) :
    (Tls13.start host random sid priv).verifyCert = true ∧
    (Tls13.startVerified host random sid priv roots nowSec).verifyCert = true ∧
    Tls13.idle.verifyCert = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- When `verifyCert = true`, `Tls13.onCertificateVerify` strictly rejects any message
if no verified leaf certificate is recorded (`serverCert = none`). -/
theorem tls13_onCertificateVerify_requires_verified_leaf (c : Tls13.Conn) (msg : ByteArray)
    (hv : c.verifyCert = true) (hnone : c.serverCert = none) :
    (Tls13.onCertificateVerify c msg).state = Tls13.stFailed := by
  unfold Tls13.onCertificateVerify
  split
  · rfl
  · simp [hv, hnone, Tls13.fail]

/-- After encryption keys are installed (`c.rd.suite ≠ 0`), `Tls13.onRecord` strictly rejects
any unprotected non-ChangeCipherSpec record whose outer content type is not `ctAppData`. -/
theorem tls13_onRecord_rejects_unprotected_after_keys_change (c : Tls13.Conn)
    (ctype : UInt8) (hdr body : ByteArray)
    (hsuite : c.rd.suite ≠ 0)
    (hccs : ctype ≠ Tls13.ctChangeCipherSpec)
    (happ : ctype ≠ Tls13.ctAppData) :
    (Tls13.onRecord c ctype hdr body).state = Tls13.stFailed := by
  unfold Tls13.onRecord
  simp [hccs, hsuite, happ, Tls13.fail]

-- ============================================================================
-- Section 5: Net.Https — Default Certificate Verification & Request Framing
-- ============================================================================

/-- **HTTPS Client Default Security Invariant (`Https.Client.create`):**
Every freshly created `Https.Client` enables X.509 & `CertificateVerify` validation by default
(`verifyCert = true`), targets standard HTTPS port 443, caps response bodies at
`maxBodyDefault` (1 GiB), and initializes its embedded TLS state with `verifyCert = true`. -/
theorem https_client_create_security_defaults (host : String) :
    let c := Https.Client.create host
    c.verifyCert = true ∧
    c.port = 443 ∧
    c.maxBody = Https.maxBodyDefault ∧
    c.maxBody = 1073741824 ∧
    c.tls.verifyCert = true ∧
    c.connected = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Https.lower` is idempotent on all bytes. -/
theorem https_lower_idempotent (c : UInt8) :
    Https.lower (Https.lower c) = Https.lower c := by
  unfold Https.lower
  by_cases h : (decide (c ≥ 65) && decide (c ≤ 90)) = true
  · simp only [h, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le] at h
    have h65 : (65 : UInt8).toNat = 65 := rfl
    have h90 : (90 : UInt8).toNat = 90 := rfl
    have h32 : (32 : UInt8).toNat = 32 := rfl
    have hadd : (c + 32).toNat = c.toNat + 32 := by rw [UInt8.toNat_add, h32]; omega
    have hgt : ¬((c + 32) ≤ 90) := by rw [UInt8.le_iff_toNat_le, hadd, h90]; omega
    have h2 : (decide (c + 32 ≥ 65) && decide (c + 32 ≤ 90)) = false := by simp [hgt]
    simp [h2]
  · simp [h]

/-- `Https.matchesAt` returns `false` whenever the match range overflows the buffer,
and `true` on an empty needle within bounds. -/
theorem https_matchesAt_bounds (b name : ByteArray) (o : Nat) :
    (o + name.size > b.size → Https.matchesAt b o name = false) ∧
    (o ≤ b.size → Https.matchesAt b o ByteArray.empty = true) := by
  constructor
  · intro hoob
    unfold Https.matchesAt
    simp [hoob]
  · intro hle
    unfold Https.matchesAt
    have hsz0 : ByteArray.empty.size = 0 := rfl
    have hnotlt : ¬(b.size < o) := by omega
    simp [hsz0, hnotlt, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]

/-- Every `Https.request host path` begins with the HTTP/1.1 `"GET "` method token
(case-insensitively matched by `Https.matchesAt` at offset 0). -/
theorem https_request_starts_with_get (host path : String) :
    Https.matchesAt (Https.request host path) 0 "get ".toUTF8 = true := by
  have hmain : ∀ (rest : ByteArray),
      Https.matchesAt ("GET ".toUTF8 ++ rest) 0 "get ".toUTF8 = true := by
    intro rest
    have hget4 : ("GET ".toUTF8).size = 4 := rfl
    have hlow4 : ("get ".toUTF8).size = 4 := rfl
    have hsz : ("GET ".toUTF8 ++ rest).size = 4 + rest.size := by rw [ByteArray.size_append, hget4]
    have hb0 : ("GET ".toUTF8 ++ rest)[0]! = 71 := by
      rw [byteArray_getBang_append_left (by rw [hget4]; omega)]; rfl
    have hb1 : ("GET ".toUTF8 ++ rest)[1]! = 69 := by
      rw [byteArray_getBang_append_left (by rw [hget4]; omega)]; rfl
    have hb2 : ("GET ".toUTF8 ++ rest)[2]! = 84 := by
      rw [byteArray_getBang_append_left (by rw [hget4]; omega)]; rfl
    have hb3 : ("GET ".toUTF8 ++ rest)[3]! = 32 := by
      rw [byteArray_getBang_append_left (by rw [hget4]; omega)]; rfl
    unfold Https.matchesAt
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hlow4, hsz,
      show ¬(0 + 4 > 4 + rest.size) by omega, ↓reduceIte,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one,
      show List.range' 0 4 = [0, 1, 2, 3] from rfl,
      List.forIn_cons, List.forIn_nil, Nat.zero_add, hb0, hb1, hb2, hb3]
    decide
  let restStr := s!"{path} HTTP/1.1\r\nHost: {host}\r\nUser-Agent: lean-sui-client\r\nAccept: */*\r\n" ++
    "Accept-Encoding: identity\r\nConnection: keep-alive\r\n\r\n"
  have hreq : Https.request host path = "GET ".toUTF8 ++ restStr.toUTF8 := by
    unfold Https.request
    have hstr : s!"GET {path} HTTP/1.1\r\nHost: {host}\r\nUser-Agent: lean-sui-client\r\nAccept: */*\r\n" ++
        "Accept-Encoding: identity\r\nConnection: keep-alive\r\n\r\n" = "GET " ++ restStr := by
      dsimp only [restStr]
      simp [String.append_assoc]
      rfl
    rw [hstr]
    exact String.toByteArray_append
  rw [hreq]
  exact hmain restStr.toUTF8

/-- Failure constructors (`Https.failed`, `Https.malformed`, `Https.tooLarge`) always mark
the response `ok = false`, `status = 0`, `keepAlive = false`, and `result = 2`. -/
theorem https_error_constructors_invariants (why : String) (maxBody : Nat) :
    (Https.failed why).ok = false ∧
    (Https.failed why).status = 0 ∧
    (Https.failed why).keepAlive = false ∧
    (Https.malformed why).result = 2 ∧
    (Https.malformed why).resp.ok = false ∧
    (Https.tooLarge maxBody).result = 2 ∧
    (Https.tooLarge maxBody).resp.ok = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Proofs.Net.X509Tls
