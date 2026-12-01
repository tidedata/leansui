import Proofs.Prelude
import Net.Http
import Net.Http2
import Net.GrpcWeb

/-!
# Formal Verification of `Net.Http`, `Net.Http2`, and `Net.GrpcWeb`

Kernel-checked Lean 4 proofs over the production implementations in:
- `Net.Http`: HTTP/1.1 `GET` request-line validation (`requestPath` rejects short and non-`GET`
  requests), `isPath` characterization, and HTTP/1.1 response header/body framing.
- `Net.Http2`: big-endian 16/24/32-bit bijections, **exact 9-byte HTTP/2 frame header
  encode/decode bijection** (composable with arbitrary prefix/suffix buffers and 31-bit
  stream-ID masking), control-frame round-trips (`SETTINGS ACK`, `WINDOW_UPDATE`,
  `RST_STREAM`, `GOAWAY`), **HPACK static table bounds (`1..61`) & dynamic table lookup**,
  **HPACK prefix integer encode/decode round-trip**, RFC 7541 Appendix B/C canonical
  Huffman decoding & invalid-EOS rejection, and **5-byte gRPC & gRPC-Web framing bijection**.
- `Net.GrpcWeb`: 5-byte gRPC-Web frame framing & injectivity, **cross-module byte-for-byte
  wire equivalence** with `Net.Http2.grpcEncodeMessage` / `grpcDecodeMessage`, HTTPS-only
  URL validation, and **`GrpcWeb.Client.create` always enforcing `verifyCert = true`**.
-/

namespace Proofs.Net.Http2Grpc

-- ============================================================================
-- Local ByteArray & Bitwise Helpers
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

-- ============================================================================
-- Section 1: Net.Http — HTTP/1.1 Request Line & Response Framing
-- ============================================================================

/-- `Http.requestPath` rejects any request shorter than 5 bytes. -/
theorem http_requestPath_rejects_short (req : ByteArray) (h : req.size < 5) :
    Http.requestPath req = ByteArray.empty := by
  unfold Http.requestPath
  simp [h]

/-- `Http.requestPath` strictly rejects non-`GET ` request methods (`POST`, `PUT`, etc.). -/
theorem http_requestPath_rejects_non_get (req : ByteArray)
    (h : req[0]! ≠ 71 ∨ req[1]! ≠ 69 ∨ req[2]! ≠ 84 ∨ req[3]! ≠ 32) :
    Http.requestPath req = ByteArray.empty := by
  unfold Http.requestPath
  rcases h with h | h | h | h <;> simp [h]

/-- `Http.isPath` reflects exact UTF-8 byte equality. -/
theorem http_isPath_iff (path : ByteArray) (want : String) :
    Http.isPath path want = true ↔ path = want.toUTF8 := by
  unfold Http.isPath
  simp [beq_iff_eq]

/-- **HTTP/1.1 Response Framing (`Http.response`):**
Every response begins with `"HTTP/1.1 "` (9 bytes) and ends with the exact `body` payload. -/
theorem http_response_framing (status contentType : String) (maxAge : Nat) (body : ByteArray) :
    let head := (s!"HTTP/1.1 {status}\r\nContent-Type: {contentType}\r\nContent-Length: {body.size}\r\n" ++
      s!"Cache-Control: public, max-age={maxAge}, s-maxage={maxAge}\r\n" ++
      "Access-Control-Allow-Origin: *\r\nConnection: close\r\n\r\n").toUTF8
    let resp := Http.response status contentType maxAge body
    resp.size = head.size + body.size ∧
    resp.extract 0 9 = "HTTP/1.1 ".toUTF8 ∧
    resp.extract head.size resp.size = body := by
  intro head resp
  have hresp : resp = head ++ body := rfl
  have hsz : resp.size = head.size + body.size := by rw [hresp, ByteArray.size_append]
  have hhead_pfx : ∃ rest : ByteArray, head = "HTTP/1.1 ".toUTF8 ++ rest := by
    let restStr := s!"{status}\r\nContent-Type: {contentType}\r\nContent-Length: {body.size}\r\n" ++
      s!"Cache-Control: public, max-age={maxAge}, s-maxage={maxAge}\r\n" ++
      "Access-Control-Allow-Origin: *\r\nConnection: close\r\n\r\n"
    refine ⟨restStr.toUTF8, ?_⟩
    dsimp only [head]
    have hstr : s!"HTTP/1.1 {status}\r\nContent-Type: {contentType}\r\nContent-Length: {body.size}\r\n" ++
        s!"Cache-Control: public, max-age={maxAge}, s-maxage={maxAge}\r\n" ++
        "Access-Control-Allow-Origin: *\r\nConnection: close\r\n\r\n" = "HTTP/1.1 " ++ restStr := by
      dsimp only [restStr]
      simp [String.append_assoc]
      rfl
    rw [hstr]
    exact String.toByteArray_append
  refine ⟨hsz, ?_, ?_⟩
  · rcases hhead_pfx with ⟨rest, hhead⟩
    have h9 : ("HTTP/1.1 ".toUTF8).size = 9 := rfl
    have hge9 : 9 ≤ head.size := by rw [hhead, ByteArray.size_append, h9]; omega
    apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      have hi9 : i < 9 := by omega
      rw [byteArray_extract_getBang (by omega) (by omega), Nat.zero_add, hresp,
          byteArray_getBang_append_left (by omega), hhead,
          byteArray_getBang_append_left (by rw [h9]; omega)]
  · apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      have hi' : i < body.size := by omega
      rw [byteArray_extract_getBang (by omega) (Nat.le_refl _), hresp]
      exact byteArray_getBang_append_right hi'

-- ============================================================================
-- Section 2: Net.Http2 — Big-Endian Codecs, 9-Byte Frame Bijection, HPACK & gRPC
-- ============================================================================

/-- `Net.Http2.readU16BE` is the exact inverse of `Net.Http2.pushU16BE`. -/
theorem http2_readU16BE_pushU16BE_roundtrip (b : ByteArray) (v : UInt16) :
    (Net.Http2.pushU16BE b v).size = b.size + 2 ∧
    Net.Http2.readU16BE (Net.Http2.pushU16BE b v) b.size = v := by
  unfold Net.Http2.pushU16BE Net.Http2.readU16BE
  have hs1 : (b.push ((v >>> 8) &&& 0xff).toUInt8).size = b.size + 1 := ByteArray.size_push
  have hs2 : ((b.push ((v >>> 8) &&& 0xff).toUInt8).push (v &&& 0xff).toUInt8).size = b.size + 2 := by
    rw [ByteArray.size_push, hs1]
  have hg0 : ((b.push ((v >>> 8) &&& 0xff).toUInt8).push (v &&& 0xff).toUInt8)[b.size]! =
      ((v >>> 8) &&& 0xff).toUInt8 := by
    rw [byteArray_getBang_push_lt (by omega), byteArray_getBang_push_eq]
  have hg1 : ((b.push ((v >>> 8) &&& 0xff).toUInt8).push (v &&& 0xff).toUInt8)[b.size + 1]! =
      (v &&& 0xff).toUInt8 := by
    have := @byteArray_getBang_push_eq (b.push ((v >>> 8) &&& 0xff).toUInt8) (v &&& 0xff).toUInt8
    rwa [hs1] at this
  refine ⟨hs2, ?_⟩
  rw [hg0, hg1]
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt16.toNat_shiftRight, UInt16.toNat_and,
    UInt16.toNat_toUInt8, UInt8.toNat_toUInt16,
    show (0xff : UInt16).toNat = 2 ^ 8 - 1 from rfl,
    show (8 : UInt16).toNat = 8 from rfl,
    Nat.reduceMod, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  have hlt : v.toNat < 2 ^ 16 := v.toBitVec.isLt
  by_cases h8 : k < 8
  · have hge : ¬(8 ≤ k) := by omega
    simp [h8, hge]
  · by_cases h16 : k < 16
    · have hge : 8 ≤ k := by omega
      have hsub : k - 8 < 8 := by omega
      have hadd : 8 + (k - 8) = k := by omega
      simp [h8, h16, hge, hsub, hadd]
    · have h0 : v.toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h8, h16, h0]

/-- `Net.Http2.readU24BE` is the exact inverse of `Net.Http2.pushU24BE` for all 24-bit values. -/
theorem http2_readU24BE_pushU24BE_roundtrip (b : ByteArray) (v : Nat) (hv : v < 16777216) :
    (Net.Http2.pushU24BE b v).size = b.size + 3 ∧
    Net.Http2.readU24BE (Net.Http2.pushU24BE b v) b.size = v := by
  unfold Net.Http2.pushU24BE Net.Http2.readU24BE
  let b1 := b.push ((v >>> 16) &&& 0xff).toUInt8
  let b2 := b1.push ((v >>> 8) &&& 0xff).toUInt8
  let b3 := b2.push (v &&& 0xff).toUInt8
  have hs1 : b1.size = b.size + 1 := ByteArray.size_push
  have hs2 : b2.size = b.size + 2 := by dsimp only [b2]; rw [ByteArray.size_push, hs1]
  have hs3 : b3.size = b.size + 3 := by dsimp only [b3]; rw [ByteArray.size_push, hs2]
  have hg0 : b3[b.size]! = ((v >>> 16) &&& 0xff).toUInt8 := by
    dsimp only [b3, b2, b1]
    rw [byteArray_getBang_push_lt (by rw [ByteArray.size_push, ByteArray.size_push]; omega),
        byteArray_getBang_push_lt (by rw [ByteArray.size_push]; omega),
        byteArray_getBang_push_eq]
  have hg1 : b3[b.size + 1]! = ((v >>> 8) &&& 0xff).toUInt8 := by
    dsimp only [b3, b2]
    rw [byteArray_getBang_push_lt (by rw [ByteArray.size_push, hs1]; omega)]
    have := @byteArray_getBang_push_eq b1 ((v >>> 8) &&& 0xff).toUInt8
    rwa [hs1] at this
  have hg2 : b3[b.size + 2]! = (v &&& 0xff).toUInt8 := by
    dsimp only [b3]
    have := @byteArray_getBang_push_eq b2 (v &&& 0xff).toUInt8
    rwa [hs2] at this
  change b3.size = b.size + 3 ∧ (b3[b.size]!.toNat <<< 16 ||| b3[b.size + 1]!.toNat <<< 8 ||| b3[b.size + 2]!.toNat) = v
  refine ⟨hs3, ?_⟩
  rw [hg0, hg1, hg2]
  apply Nat.eq_of_testBit_eq
  intro k
  have htoNat (n : Nat) : n.toUInt8.toNat = n % 2 ^ 8 := by simp [Nat.toUInt8]
  have hff : (0xff : Nat) = 2 ^ 8 - 1 := rfl
  simp only [htoNat, hff, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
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
        have hv0 : v.testBit k = false := by
          apply Nat.testBit_lt_two_pow
          have hv' : v < 2 ^ 24 := hv
          have hpow : 2 ^ 24 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [h8, h1, h2, hv0]

/-- `Net.Http2.readU32BE` is the exact inverse of `Net.Http2.pushU32BE`. -/
theorem http2_readU32BE_pushU32BE_roundtrip (b : ByteArray) (v : UInt32) :
    (Net.Http2.pushU32BE b v).size = b.size + 4 ∧
    Net.Http2.readU32BE (Net.Http2.pushU32BE b v) b.size = v := by
  unfold Net.Http2.pushU32BE Net.Http2.readU32BE
  let b1 := b.push ((v >>> 24) &&& 0xff).toUInt8
  let b2 := b1.push ((v >>> 16) &&& 0xff).toUInt8
  let b3 := b2.push ((v >>> 8) &&& 0xff).toUInt8
  let b4 := b3.push (v &&& 0xff).toUInt8
  have hs1 : b1.size = b.size + 1 := ByteArray.size_push
  have hs2 : b2.size = b.size + 2 := by dsimp only [b2]; rw [ByteArray.size_push, hs1]
  have hs3 : b3.size = b.size + 3 := by dsimp only [b3]; rw [ByteArray.size_push, hs2]
  have hs4 : b4.size = b.size + 4 := by dsimp only [b4]; rw [ByteArray.size_push, hs3]
  have hg0 : b4[b.size]! = ((v >>> 24) &&& 0xff).toUInt8 := by
    dsimp only [b4, b3, b2, b1]
    rw [byteArray_getBang_push_lt (by rw [ByteArray.size_push, ByteArray.size_push, ByteArray.size_push]; omega),
        byteArray_getBang_push_lt (by rw [ByteArray.size_push, ByteArray.size_push]; omega),
        byteArray_getBang_push_lt (by rw [ByteArray.size_push]; omega),
        byteArray_getBang_push_eq]
  have hg1 : b4[b.size + 1]! = ((v >>> 16) &&& 0xff).toUInt8 := by
    dsimp only [b4, b3, b2]
    rw [byteArray_getBang_push_lt (by rw [ByteArray.size_push, ByteArray.size_push, hs1]; omega),
        byteArray_getBang_push_lt (by rw [ByteArray.size_push, hs1]; omega)]
    have := @byteArray_getBang_push_eq b1 ((v >>> 16) &&& 0xff).toUInt8
    rwa [hs1] at this
  have hg2 : b4[b.size + 2]! = ((v >>> 8) &&& 0xff).toUInt8 := by
    dsimp only [b4, b3]
    rw [byteArray_getBang_push_lt (by rw [ByteArray.size_push, hs2]; omega)]
    have := @byteArray_getBang_push_eq b2 ((v >>> 8) &&& 0xff).toUInt8
    rwa [hs2] at this
  have hg3 : b4[b.size + 3]! = (v &&& 0xff).toUInt8 := by
    dsimp only [b4]
    have := @byteArray_getBang_push_eq b3 (v &&& 0xff).toUInt8
    rwa [hs3] at this
  change b4.size = b.size + 4 ∧
    (b4[b.size]!.toUInt32 <<< 24 ||| b4[b.size + 1]!.toUInt32 <<< 16 |||
     b4[b.size + 2]!.toUInt32 <<< 8 ||| b4[b.size + 3]!.toUInt32) = v
  refine ⟨hs4, ?_⟩
  rw [hg0, hg1, hg2, hg3]
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, UInt32.toNat_and,
    UInt32.toNat_toUInt8, UInt8.toNat_toUInt32,
    show (0xff : UInt32).toNat = 2 ^ 8 - 1 from rfl,
    show (24 : UInt32).toNat = 24 from rfl,
    show (16 : UInt32).toNat = 16 from rfl,
    show (8 : UInt32).toNat = 8 from rfl,
    Nat.reduceMod, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  have hlt : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  by_cases h8 : k < 8
  · have h1 : ¬(24 ≤ k) := by omega
    have h2 : ¬(16 ≤ k) := by omega
    have h3 : ¬(8 ≤ k) := by omega
    simp [h8, h1, h2, h3]
  · by_cases h16 : k < 16
    · have h1 : ¬(24 ≤ k) := by omega
      have h2 : ¬(16 ≤ k) := by omega
      have h3 : 8 ≤ k := by omega
      have h4 : k - 8 < 8 := by omega
      have h5 : 8 + (k - 8) = k := by omega
      have h32 : k < 32 := by omega
      simp [h8, h1, h2, h3, h4, h5, h32]
    · by_cases h24 : k < 24
      · have h1 : ¬(24 ≤ k) := by omega
        have h2 : 16 ≤ k := by omega
        have h3 : k - 16 < 8 := by omega
        have h4 : ¬(k - 8 < 8) := by omega
        have h5 : 16 + (k - 16) = k := by omega
        have h32 : k < 32 := by omega
        simp [h8, h1, h2, h3, h4, h5, h32]
      · by_cases h32 : k < 32
        · have h1 : 24 ≤ k := by omega
          have h2 : k - 24 < 8 := by omega
          have h3 : ¬(k - 16 < 8) := by omega
          have h4 : ¬(k - 8 < 8) := by omega
          have h5 : 24 + (k - 24) = k := by omega
          simp [h8, h32, h1, h2, h3, h4, h5]
        · have h0 : v.toNat.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [h8, h32, h0]

private theorem u32_mask31_idem (s : UInt32) :
    (s &&& 0x7fffffff) &&& 0x7fffffff = s &&& 0x7fffffff := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [UInt32.toNat_and, Nat.testBit_and]
  cases Nat.testBit s.toNat k <;> cases Nat.testBit (0x7fffffff : UInt32).toNat k <;> rfl

private theorem u32_mask31_eq_self (s : UInt32) (hs : s.toNat < 0x80000000) :
    s &&& 0x7fffffff = s := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [UInt32.toNat_and, Nat.testBit_and,
    show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 31
  · simp [hk]
  · have h0 : s.toNat.testBit k = false := by
      apply Nat.testBit_lt_two_pow
      have hs' : s.toNat < 2 ^ 31 := hs
      have hpow : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [hk, h0]

private theorem encodeFrame_eq_hdr_append (f : Net.Http2.Frame) :
    let sid := f.streamId &&& 0x7fffffff
    let hdr := ByteArray.mk #[
      ((f.payload.size >>> 16) &&& 0xff).toUInt8,
      ((f.payload.size >>> 8) &&& 0xff).toUInt8,
      (f.payload.size &&& 0xff).toUInt8,
      f.ftype,
      f.flags,
      ((sid >>> 24) &&& 0xff).toUInt8,
      ((sid >>> 16) &&& 0xff).toUInt8,
      ((sid >>> 8) &&& 0xff).toUInt8,
      (sid &&& 0xff).toUInt8
    ]
    Net.Http2.encodeFrame f = hdr ++ f.payload := by
  intro sid hdr
  unfold Net.Http2.encodeFrame Net.Http2.pushU24BE Net.Http2.pushU32BE
  have hhdr :
      (((((((((ByteArray.emptyWithCapacity (9 + f.payload.size)).push
        ((f.payload.size >>> 16) &&& 0xff).toUInt8).push
        ((f.payload.size >>> 8) &&& 0xff).toUInt8).push
        (f.payload.size &&& 0xff).toUInt8).push
        f.ftype).push
        f.flags).push
        ((sid >>> 24) &&& 0xff).toUInt8).push
        ((sid >>> 16) &&& 0xff).toUInt8).push
        ((sid >>> 8) &&& 0xff).toUInt8).push
        (sid &&& 0xff).toUInt8 = hdr := by
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, ByteArray.emptyWithCapacity, ByteArray.push]; rfl
  exact congrArg (· ++ f.payload) hhdr

/-- `Net.Http2.encodeFrame` always emits a 9-byte header followed by `f.payload`. -/
theorem http2_encodeFrame_size (f : Net.Http2.Frame) :
    (Net.Http2.encodeFrame f).size = 9 + f.payload.size := by
  rw [encodeFrame_eq_hdr_append, ByteArray.size_append]
  rfl

/-- `Net.Http2.decodeFrame` returns `none` whenever fewer than 9 bytes remain at `off`. -/
theorem http2_decodeFrame_short_none (buf : ByteArray) (off : Nat) (h : off + 9 > buf.size) :
    Net.Http2.decodeFrame buf off = none := by
  unfold Net.Http2.decodeFrame
  simp [h]

/-- **Composable 9-Byte HTTP/2 Frame Header Bijection (RFC 7540 §4.1):**
For ANY HTTP/2 frame `f` with 24-bit payload length (`f.payload.size < 2^24`) embedded
between arbitrary prefix `pre` and suffix `suf` buffers, `Net.Http2.decodeFrame` at offset
`pre.size` recovers the exact `ftype`, `flags`, 31-bit masked `streamId`, and `payload`,
advancing the offset by exactly `9 + f.payload.size`. -/
theorem http2_decodeFrame_encodeFrame_composable (pre suf : ByteArray) (f : Net.Http2.Frame)
    (hlen : f.payload.size < 16777216) :
    Net.Http2.decodeFrame (pre ++ Net.Http2.encodeFrame f ++ suf) pre.size =
      some (⟨f.ftype, f.flags, f.streamId &&& 0x7fffffff, f.payload⟩, pre.size + 9 + f.payload.size) := by
  let sid := f.streamId &&& 0x7fffffff
  let hdr := ByteArray.mk #[
    ((f.payload.size >>> 16) &&& 0xff).toUInt8,
    ((f.payload.size >>> 8) &&& 0xff).toUInt8,
    (f.payload.size &&& 0xff).toUInt8,
    f.ftype,
    f.flags,
    ((sid >>> 24) &&& 0xff).toUInt8,
    ((sid >>> 16) &&& 0xff).toUInt8,
    ((sid >>> 8) &&& 0xff).toUInt8,
    (sid &&& 0xff).toUInt8
  ]
  have hhdr_sz : hdr.size = 9 := rfl
  have henc : Net.Http2.encodeFrame f = hdr ++ f.payload := encodeFrame_eq_hdr_append f
  let buf := pre ++ Net.Http2.encodeFrame f ++ suf
  have hbuf_sz : buf.size = pre.size + (9 + f.payload.size) + suf.size := by
    dsimp only [buf]
    rw [ByteArray.size_append, ByteArray.size_append, http2_encodeFrame_size]
  have hget_hdr : ∀ k < 9, buf[pre.size + k]! = hdr[k]! := by
    intro k hk
    dsimp only [buf]
    rw [byteArray_getBang_append_left (by rw [ByteArray.size_append, http2_encodeFrame_size]; omega),
        byteArray_getBang_append_right (by rw [http2_encodeFrame_size]; omega),
        henc, byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]
  have hb0 : buf[pre.size]! = ((f.payload.size >>> 16) &&& 0xff).toUInt8 := by
    have h := hget_hdr 0 (by omega)
    rw [Nat.add_zero] at h
    exact h
  have hb1 : buf[pre.size + 1]! = ((f.payload.size >>> 8) &&& 0xff).toUInt8 := hget_hdr 1 (by omega)
  have hb2 : buf[pre.size + 2]! = (f.payload.size &&& 0xff).toUInt8 := hget_hdr 2 (by omega)
  have hb3 : buf[pre.size + 3]! = f.ftype := hget_hdr 3 (by omega)
  have hb4 : buf[pre.size + 4]! = f.flags := hget_hdr 4 (by omega)
  have hb5 : buf[pre.size + 5]! = ((sid >>> 24) &&& 0xff).toUInt8 := hget_hdr 5 (by omega)
  have hb6 : buf[pre.size + 6]! = ((sid >>> 16) &&& 0xff).toUInt8 := hget_hdr 6 (by omega)
  have hb7 : buf[pre.size + 7]! = ((sid >>> 8) &&& 0xff).toUInt8 := hget_hdr 7 (by omega)
  have hb8 : buf[pre.size + 8]! = (sid &&& 0xff).toUInt8 := hget_hdr 8 (by omega)
  have hlenDec : Net.Http2.readU24BE buf pre.size = f.payload.size := by
    have hrt := (http2_readU24BE_pushU24BE_roundtrip ByteArray.empty f.payload.size hlen).2
    have hE : ByteArray.empty.data = #[] := rfl
    have hp : Net.Http2.pushU24BE ByteArray.empty f.payload.size =
        ByteArray.mk #[((f.payload.size >>> 16) &&& 0xff).toUInt8,
          ((f.payload.size >>> 8) &&& 0xff).toUInt8, (f.payload.size &&& 0xff).toUInt8] := by
      unfold Net.Http2.pushU24BE
      apply ByteArray.ext; apply Array.ext'
      simp only [ByteArray.push, hE, Array.toList_push]
      rfl
    rw [hp] at hrt
    have hszE : ByteArray.empty.size = 0 := rfl
    rw [hszE] at hrt
    unfold Net.Http2.readU24BE at hrt ⊢
    rw [hb0, hb1, hb2]
    exact hrt
  have hsidDec : Net.Http2.readU32BE buf (pre.size + 5) = sid := by
    have hrt := (http2_readU32BE_pushU32BE_roundtrip ByteArray.empty sid).2
    have hE : ByteArray.empty.data = #[] := rfl
    have hp : Net.Http2.pushU32BE ByteArray.empty sid =
        ByteArray.mk #[((sid >>> 24) &&& 0xff).toUInt8, ((sid >>> 16) &&& 0xff).toUInt8,
          ((sid >>> 8) &&& 0xff).toUInt8, (sid &&& 0xff).toUInt8] := by
      unfold Net.Http2.pushU32BE
      apply ByteArray.ext; apply Array.ext'
      simp only [ByteArray.push, hE, Array.toList_push]
      rfl
    rw [hp] at hrt
    have hszE : ByteArray.empty.size = 0 := rfl
    rw [hszE] at hrt
    unfold Net.Http2.readU32BE at hrt ⊢
    have h6 : pre.size + 5 + 1 = pre.size + 6 := by omega
    have h7 : pre.size + 5 + 2 = pre.size + 7 := by omega
    have h8 : pre.size + 5 + 3 = pre.size + 8 := by omega
    rw [h6, h7, h8, hb5, hb6, hb7, hb8]
    exact hrt
  have hpayDec : buf.extract (pre.size + 9) (pre.size + 9 + f.payload.size) = f.payload := by
    apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      have hi' : i < f.payload.size := by omega
      rw [byteArray_extract_getBang (by omega) (by omega)]
      dsimp only [buf]
      have hidx1 : pre.size + 9 + i < (pre ++ Net.Http2.encodeFrame f).size := by
        rw [ByteArray.size_append, http2_encodeFrame_size]; omega
      rw [byteArray_getBang_append_left hidx1]
      have hidx2 : pre.size + 9 + i = pre.size + (9 + i) := by omega
      rw [hidx2, byteArray_getBang_append_right (by rw [http2_encodeFrame_size]; omega), henc]
      have hri := @byteArray_getBang_append_right hdr f.payload i hi'
      rwa [hhdr_sz] at hri
  unfold Net.Http2.decodeFrame
  have hno1 : ¬(pre.size + 9 > buf.size) := by omega
  have hno2 : ¬(pre.size + 9 + f.payload.size > buf.size) := by omega
  dsimp only [buf] at hno1 hno2 hlenDec hb3 hb4 hsidDec hpayDec
  simp only [hno1, ↓reduceIte, hlenDec, hno2, hb3, hb4, hsidDec, hpayDec]
  dsimp only [sid]
  rw [u32_mask31_idem]

/-- **Exact 9-Byte HTTP/2 Frame Bijection for Valid 31-Bit Stream IDs:**
For every HTTP/2 frame `f` with `f.streamId.toNat < 2^31` and `f.payload.size < 2^24`,
`decodeFrame (encodeFrame f) 0 = some (f, 9 + f.payload.size)`. -/
theorem http2_decodeFrame_encodeFrame_exact (f : Net.Http2.Frame)
    (hlen : f.payload.size < 16777216) (hsid : f.streamId.toNat < 0x80000000) :
    Net.Http2.decodeFrame (Net.Http2.encodeFrame f) 0 = some (f, 9 + f.payload.size) := by
  have h := http2_decodeFrame_encodeFrame_composable ByteArray.empty ByteArray.empty f hlen
  have hszE : ByteArray.empty.size = 0 := rfl
  have hnorm : ByteArray.empty ++ Net.Http2.encodeFrame f ++ ByteArray.empty = Net.Http2.encodeFrame f := by
    apply byteArray_ext_getBang
    · rw [ByteArray.size_append, ByteArray.size_append, hszE]; omega
    · intro i hi
      rw [ByteArray.size_append, ByteArray.size_append, hszE] at hi
      rw [byteArray_getBang_append_left (by rw [ByteArray.size_append, hszE]; omega)]
      have hri := @byteArray_getBang_append_right ByteArray.empty (Net.Http2.encodeFrame f) i (by omega)
      rwa [hszE, Nat.zero_add] at hri
  rw [hnorm, hszE, Nat.zero_add, u32_mask31_eq_self f.streamId hsid] at h
  exact h

/-- Standard HTTP/2 control-frame encoders (`SETTINGS ACK`, `WINDOW_UPDATE`, `RST_STREAM`, `GOAWAY`)
all decode back cleanly via `decodeFrame` with their RFC 7540 frame types, flags, stream IDs, and payloads. -/
theorem http2_control_frames_roundtrip (sid inc errCode : UInt32) :
    Net.Http2.decodeFrame Net.Http2.encodeSettingsAck 0 =
      some (⟨Net.Http2.frameSettings, Net.Http2.flagAck, 0, ByteArray.empty⟩, 9) ∧
    (∃ f nextOff,
      Net.Http2.decodeFrame (Net.Http2.encodeWindowUpdate sid inc) 0 = some (f, nextOff) ∧
      f.ftype = Net.Http2.frameWindowUpdate ∧ f.flags = 0 ∧
      f.streamId = (sid &&& 0x7fffffff) ∧ f.payload.size = 4 ∧
      Net.Http2.readU32BE f.payload 0 = (inc &&& 0x7fffffff) ∧ nextOff = 13) ∧
    (∃ f nextOff,
      Net.Http2.decodeFrame (Net.Http2.encodeRstStream sid errCode) 0 = some (f, nextOff) ∧
      f.ftype = Net.Http2.frameRstStream ∧ f.flags = 0 ∧
      f.streamId = (sid &&& 0x7fffffff) ∧ f.payload.size = 4 ∧
      Net.Http2.readU32BE f.payload 0 = errCode ∧ nextOff = 13) ∧
    (∃ f nextOff,
      Net.Http2.decodeFrame (Net.Http2.encodeGoaway sid errCode) 0 = some (f, nextOff) ∧
      f.ftype = Net.Http2.frameGoaway ∧ f.flags = 0 ∧ f.streamId = 0 ∧ f.payload.size = 8 ∧
      Net.Http2.readU32BE f.payload 0 = (sid &&& 0x7fffffff) ∧
      Net.Http2.readU32BE f.payload 4 = errCode ∧ nextOff = 17) := by
  have hszE : ByteArray.empty.size = 0 := rfl
  have hempty_app (b : ByteArray) : ByteArray.empty ++ b ++ ByteArray.empty = b := by
    apply byteArray_ext_getBang
    · rw [ByteArray.size_append, ByteArray.size_append, hszE]; omega
    · intro i hi
      rw [ByteArray.size_append, ByteArray.size_append, hszE] at hi
      rw [byteArray_getBang_append_left (by rw [ByteArray.size_append, hszE]; omega)]
      have hri := @byteArray_getBang_append_right ByteArray.empty b i (by omega)
      rwa [hszE, Nat.zero_add] at hri
  have hdec (f : Net.Http2.Frame) (hl : f.payload.size < 16777216) :
      Net.Http2.decodeFrame (Net.Http2.encodeFrame f) 0 =
        some (⟨f.ftype, f.flags, f.streamId &&& 0x7fffffff, f.payload⟩, 9 + f.payload.size) := by
    have h := http2_decodeFrame_encodeFrame_composable ByteArray.empty ByteArray.empty f hl
    rw [hempty_app, hszE, Nat.zero_add] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Net.Http2.encodeSettingsAck
    have h := hdec ⟨Net.Http2.frameSettings, Net.Http2.flagAck, 0, ByteArray.empty⟩ (by rw [hszE]; omega)
    rw [hszE] at h
    exact h
  · unfold Net.Http2.encodeWindowUpdate
    have hrt := http2_readU32BE_pushU32BE_roundtrip (ByteArray.emptyWithCapacity 4) (inc &&& 0x7fffffff)
    have h0 : (ByteArray.emptyWithCapacity 4).size = 0 := rfl
    rw [h0, Nat.zero_add] at hrt
    have h := hdec ⟨Net.Http2.frameWindowUpdate, 0, sid, Net.Http2.pushU32BE (ByteArray.emptyWithCapacity 4) (inc &&& 0x7fffffff)⟩ (by rw [hrt.1]; omega)
    rw [hrt.1] at h
    exact ⟨_, 13, h, rfl, rfl, rfl, hrt.1, hrt.2, rfl⟩
  · unfold Net.Http2.encodeRstStream
    have hrt := http2_readU32BE_pushU32BE_roundtrip (ByteArray.emptyWithCapacity 4) errCode
    have h0 : (ByteArray.emptyWithCapacity 4).size = 0 := rfl
    rw [h0, Nat.zero_add] at hrt
    have h := hdec ⟨Net.Http2.frameRstStream, 0, sid, Net.Http2.pushU32BE (ByteArray.emptyWithCapacity 4) errCode⟩ (by rw [hrt.1]; omega)
    rw [hrt.1] at h
    exact ⟨_, 13, h, rfl, rfl, rfl, hrt.1, hrt.2, rfl⟩
  · unfold Net.Http2.encodeGoaway
    let p1 := Net.Http2.pushU32BE (ByteArray.emptyWithCapacity 8) (sid &&& 0x7fffffff)
    let p2 := Net.Http2.pushU32BE p1 errCode
    have hrt1 := http2_readU32BE_pushU32BE_roundtrip (ByteArray.emptyWithCapacity 8) (sid &&& 0x7fffffff)
    have h0 : (ByteArray.emptyWithCapacity 8).size = 0 := rfl
    rw [h0, Nat.zero_add] at hrt1
    have hrt2 := http2_readU32BE_pushU32BE_roundtrip p1 errCode
    rw [hrt1.1] at hrt2
    have hread0 : Net.Http2.readU32BE p2 0 = sid &&& 0x7fffffff := by
      have hpfx : ∀ k < 4, p2[k]! = p1[k]! := by
        intro k hk
        dsimp only [p2, Net.Http2.pushU32BE]
        rw [byteArray_getBang_push_lt (by rw [ByteArray.size_push, ByteArray.size_push, ByteArray.size_push, hrt1.1]; omega),
            byteArray_getBang_push_lt (by rw [ByteArray.size_push, ByteArray.size_push, hrt1.1]; omega),
            byteArray_getBang_push_lt (by rw [ByteArray.size_push, hrt1.1]; omega),
            byteArray_getBang_push_lt (by rw [hrt1.1]; omega)]
      unfold Net.Http2.readU32BE
      rw [hpfx 0 (by omega), hpfx 1 (by omega), hpfx 2 (by omega), hpfx 3 (by omega)]
      exact hrt1.2
    have h := hdec ⟨Net.Http2.frameGoaway, 0, 0, p2⟩ (by rw [hrt2.1]; omega)
    rw [hrt2.1] at h
    exact ⟨_, 17, h, rfl, rfl, (show (0 : UInt32) &&& 0x7fffffff = 0 by decide), hrt2.1, hread0, hrt2.2, rfl⟩

/-- HTTP/2 client connection preface has exact RFC 7540 length 24 and matches itself
(while empty buffers are rejected as preface prefixes). -/
theorem http2_clientPreface_invariants :
    Net.Http2.clientPreface.size = 24 ∧
    Net.Http2.isPrefacePrefix ByteArray.empty = false ∧
    Net.Http2.isPrefacePrefix Net.Http2.clientPreface = true := by
  unfold Net.Http2.isPrefacePrefix
  simp only [Fast.sameAt, Std.Legacy.Range.forIn_eq_forIn_range']
  decide

-- ------------------------------------------------------------------ HPACK Static Table, Prefix Int & Huffman

/-- **HPACK Static Table & Lookup Bounds (RFC 7541 Appendix A):**
- The static table has exactly 61 entries (`1..61`).
- Index `0` is always invalid (`none`).
- Every index `1 ≤ idx ≤ 61` resolves in the static table regardless of dynamic table state.
- Every index `62 ≤ idx ≤ 61 + d.dyn.size` resolves in the dynamic table at `idx - 62`.
- Every index `idx > 61 + d.dyn.size` returns `none`.
- Every HPACK entry incurs the RFC 7541 §4.1 32-byte overhead (`entrySize h ≥ 32`). -/
theorem http2_hpack_table_bounds (d : Net.Http2.HpackDecoder) (idx : Nat) (h : Net.Http2.Header) :
    Net.Http2.staticTable.size = 61 ∧
    d.lookup 0 = none ∧
    (1 ≤ idx → idx ≤ 61 → d.lookup idx = some Net.Http2.staticTable[idx - 1]!) ∧
    (61 < idx → idx ≤ 61 + d.dyn.size → d.lookup idx = some d.dyn[idx - 62]!) ∧
    (idx > 61 + d.dyn.size → d.lookup idx = none) ∧
    Net.Http2.HpackDecoder.entrySize h ≥ 32 := by
  have h61 : Net.Http2.staticTable.size = 61 := rfl
  refine ⟨h61, rfl, ?_, ?_, ?_, ?_⟩
  · intro h1 h2
    unfold Net.Http2.HpackDecoder.lookup
    have hne : (idx == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    simp [hne, h61, h2]
  · intro h1 h2
    unfold Net.Http2.HpackDecoder.lookup
    have hne : (idx == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    have hgt : ¬(idx ≤ 61) := by omega
    have hsub : idx - 61 - 1 = idx - 62 := by omega
    have hlt : idx - 62 < d.dyn.size := by omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte, h61, hgt, hsub, hlt]
  · intro hgt
    unfold Net.Http2.HpackDecoder.lookup
    have hne : (idx == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    have hgt61 : ¬(idx ≤ 61) := by omega
    have hoob : ¬(idx - 61 - 1 < d.dyn.size) := by omega
    simp [hne, h61, hgt61, hoob]
  · unfold Net.Http2.HpackDecoder.entrySize; omega

/-- **HPACK Prefix Integer Encode/Decode Round-Trip (RFC 7541 §5.1):**
For ANY prefix width `1 ≤ prefixBits ≤ 8`, ANY value `val < 2^prefixBits - 1` (single-byte
prefix representation), ANY disjoint upper flag mask `firstMask` (`firstMask &&& mask = 0`),
and ANY preceding output buffer `out0`, `hpackReadInt` decodes `hpackWriteInt` back to the
exact value `val` and advances position by 1 byte. -/
theorem http2_hpack_prefix_int_roundtrip (out0 : ByteArray) (firstMask : UInt8)
    (prefixBits val : Nat)
    (_hp1 : 1 ≤ prefixBits) (hp8 : prefixBits ≤ 8)
    (hval : val < (1 <<< prefixBits) - 1)
    (hdisj : (firstMask &&& (((1 : Nat) <<< prefixBits) - 1).toUInt8) = 0) :
    let enc := Net.Http2.hpackWriteInt out0 firstMask prefixBits val
    enc.size = out0.size + 1 ∧
    Net.Http2.hpackReadInt enc out0.size prefixBits = some (val.toUInt64, out0.size + 1) := by
  intro enc
  have hpow : (1 : Nat) <<< prefixBits = 2 ^ prefixBits := by
    rw [Nat.shiftLeft_eq]; omega
  have hmax_lt256 : (1 <<< prefixBits) - 1 < 256 := by
    rw [hpow]
    have hle : 2 ^ prefixBits ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hp8
    omega
  have henc : enc = out0.push (firstMask ||| val.toUInt8) := by
    unfold enc Net.Http2.hpackWriteInt
    simp only [Id.run, pure, Pure.pure, hval, ↓reduceIte]
  have hsz : enc.size = out0.size + 1 := by rw [henc, ByteArray.size_push]
  have hbyte : enc[out0.size]! = (firstMask ||| val.toUInt8) := by
    rw [henc, byteArray_getBang_push_eq]
  let mask : UInt8 := (((1 : Nat) <<< prefixBits) - 1).toUInt8
  have hmask_nat : mask.toNat = 2 ^ prefixBits - 1 := by
    dsimp only [mask]
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    rw [hpow, Nat.mod_eq_of_lt (by rw [← hpow]; exact hmax_lt256)]
  have hval_lt256 : val < 256 := by omega
  have hand_eq : (firstMask ||| val.toUInt8) &&& mask = val.toUInt8 := by
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro k
    have hdisj_k := congrArg (fun x : UInt8 => x.toNat.testBit k) hdisj
    simp only [UInt8.toNat_and, UInt8.toNat_zero, Nat.zero_testBit, Nat.testBit_and] at hdisj_k
    have hdm : (firstMask.toNat.testBit k && mask.toNat.testBit k) = false := hdisj_k
    have hv_nat : val.toUInt8.toNat = val := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
    have hvk : (val.toUInt8.toNat.testBit k && mask.toNat.testBit k) = val.toUInt8.toNat.testBit k := by
      rw [hmask_nat, Nat.testBit_two_pow_sub_one, hv_nat]
      by_cases hk : k < prefixBits
      · simp [hk]
      · have hv0 : val.testBit k = false := by
          apply Nat.testBit_lt_two_pow
          have hle : 2 ^ prefixBits ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hk, hv0]
    simp only [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or]
    cases h1 : firstMask.toNat.testBit k <;> cases h2 : val.toUInt8.toNat.testBit k <;>
      cases h3 : mask.toNat.testBit k
    all_goals (try simp_all); try omega
  have hv_lt_mask : val.toUInt8.toUInt64 < mask.toUInt64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, hmask_nat]
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt hval_lt256]
    omega
  have hv_u64 : val.toUInt8.toUInt64 = val.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64]
    simp only [Nat.toUInt8, Nat.toUInt64, UInt8.toNat_ofNat', UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt hval_lt256, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hsz, ?_⟩
  unfold Net.Http2.hpackReadInt
  have hge : ¬(out0.size ≥ enc.size) := by omega
  simp only [Id.run, pure, Pure.pure, bind, Bind.bind, hge, ↓reduceIte, hbyte]
  change (if ((firstMask ||| val.toUInt8) &&& mask).toUInt64 < mask.toUInt64 then
      some (((firstMask ||| val.toUInt8) &&& mask).toUInt64, out0.size + 1)
    else _) = some (val.toUInt64, out0.size + 1)
  rw [hand_eq, hv_u64]
  rw [hv_u64] at hv_lt_mask
  simp only [hv_lt_mask, ↓reduceIte]

/-- `Net.Http2.hpackReadInt` returns `none` when `pos ≥ buf.size`. -/
theorem http2_hpackReadInt_oob_none (buf : ByteArray) (pos prefixBits : Nat) (h : pos ≥ buf.size) :
    Net.Http2.hpackReadInt buf pos prefixBits = none := by
  unfold Net.Http2.hpackReadInt
  simp [h]

/-- **RFC 7541 Appendix B Canonical Huffman Decoder Safety & Invalid-Padding Rejection:**
Verifies empty input decodes to empty output, an 8-bit all-1s EOS sequence (`0xff`) is
strictly rejected (`nbits > 7`, RFC 7541 §5.2 forbids padding > 7 bits), and a 32-bit
all-1s sequence (`0xffffffff`) is rejected (`nbits > 30`). -/
theorem http2_huffmanDecode_eos_and_bounds :
    Net.Http2.huffmanDecode ByteArray.empty = some ByteArray.empty ∧
    Net.Http2.huffmanDecode (ByteArray.mk #[0xff]) = none ∧
    Net.Http2.huffmanDecode (ByteArray.mk #[0xff, 0xff, 0xff, 0xff]) = none := by
  simp only [Net.Http2.huffmanDecode, Std.Legacy.Range.forIn_eq_forIn_range']
  decide

/-- `Net.Http2` decimal/hex/query/percent-encoding helpers satisfy exact framing semantics. -/
theorem http2_header_and_uri_helpers :
    Net.Http2.parseDecimal "16384".toUTF8 = some 16384 ∧
    Net.Http2.parseDecimal "".toUTF8 = none ∧
    Net.Http2.parseHexNat "1a2B".toUTF8 = some 0x1a2b ∧
    Net.Http2.parseHexNat "xyz".toUTF8 = none ∧
    Net.Http2.splitPathQuery "/sui.rpc.v2/GetObject?id=1" = ("/sui.rpc.v2/GetObject", "id=1") ∧
    Net.Http2.splitPathQuery "/health" = ("/health", "") ∧
    Net.Http2.percentEncode "not found" = "not%20found" := by
  simp only [Net.Http2.parseDecimal, Net.Http2.parseHexNat, Net.Http2.splitPathQuery,
    Net.Http2.percentEncode, Std.Legacy.Range.forIn_eq_forIn_range']
  decide

-- ------------------------------------------------------------------ 5-Byte gRPC & gRPC-Web Framing

/-- Exact header layout of `Net.Http2.grpcEncodeMessage`: `0x00 ++ u32be(len) ++ payload`. -/
private theorem http2_grpcEncodeMessage_eq (payload : ByteArray) :
    let n := payload.size.toUInt32
    let hdr := ByteArray.mk #[
      0,
      ((n >>> 24) &&& 0xff).toUInt8,
      ((n >>> 16) &&& 0xff).toUInt8,
      ((n >>> 8) &&& 0xff).toUInt8,
      (n &&& 0xff).toUInt8
    ]
    Net.Http2.grpcEncodeMessage payload = hdr ++ payload := by
  intro n hdr
  unfold Net.Http2.grpcEncodeMessage Net.Http2.pushU32BE
  have hhdr :
      (((((ByteArray.emptyWithCapacity (5 + payload.size)).push 0).push
        ((n >>> 24) &&& 0xff).toUInt8).push
        ((n >>> 16) &&& 0xff).toUInt8).push
        ((n >>> 8) &&& 0xff).toUInt8).push
        (n &&& 0xff).toUInt8 = hdr := by
    apply ByteArray.ext; apply Array.ext'
    simp [hdr, ByteArray.emptyWithCapacity, ByteArray.push]; rfl
  exact congrArg (· ++ payload) hhdr

/-- `Net.Http2.grpcEncodeMessage` adds an exact 5-byte gRPC frame header. -/
theorem http2_grpcEncodeMessage_size (payload : ByteArray) :
    (Net.Http2.grpcEncodeMessage payload).size = 5 + payload.size := by
  rw [http2_grpcEncodeMessage_eq, ByteArray.size_append]; rfl

/-- **Exact 5-Byte gRPC Frame Bijection (`Net.Http2.grpcDecodeMessage` ∘ `grpcEncodeMessage`):**
For EVERY payload of length `< 2^32`, `grpcDecodeMessage (grpcEncodeMessage payload)`
succeeds with empty error string and recovers the exact `payload`. -/
theorem http2_grpc_frame_bijection (payload : ByteArray) (hlen : payload.size < 2 ^ 32) :
    Net.Http2.grpcDecodeMessage (Net.Http2.grpcEncodeMessage payload) = ⟨true, "", payload⟩ := by
  let n := payload.size.toUInt32
  let hdr := ByteArray.mk #[
    0,
    ((n >>> 24) &&& 0xff).toUInt8,
    ((n >>> 16) &&& 0xff).toUInt8,
    ((n >>> 8) &&& 0xff).toUInt8,
    (n &&& 0xff).toUInt8
  ]
  have hhdr_sz : hdr.size = 5 := rfl
  have henc : Net.Http2.grpcEncodeMessage payload = hdr ++ payload := http2_grpcEncodeMessage_eq payload
  have hsz : (hdr ++ payload).size = 5 + payload.size := by rw [ByteArray.size_append, hhdr_sz]
  have hb0 : (hdr ++ payload)[0]! = 0 := by
    rw [byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
  have hb1 : (hdr ++ payload)[1]! = ((n >>> 24) &&& 0xff).toUInt8 := by
    rw [byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
  have hb2 : (hdr ++ payload)[2]! = ((n >>> 16) &&& 0xff).toUInt8 := by
    rw [byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
  have hb3 : (hdr ++ payload)[3]! = ((n >>> 8) &&& 0xff).toUInt8 := by
    rw [byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
  have hb4 : (hdr ++ payload)[4]! = (n &&& 0xff).toUInt8 := by
    rw [byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
  have hlenDec : Net.Http2.readU32BE (hdr ++ payload) 1 = n := by
    have hrt := (http2_readU32BE_pushU32BE_roundtrip ByteArray.empty n).2
    have hE : ByteArray.empty.data = #[] := rfl
    have hp : Net.Http2.pushU32BE ByteArray.empty n =
        ByteArray.mk #[((n >>> 24) &&& 0xff).toUInt8, ((n >>> 16) &&& 0xff).toUInt8,
          ((n >>> 8) &&& 0xff).toUInt8, (n &&& 0xff).toUInt8] := by
      unfold Net.Http2.pushU32BE
      apply ByteArray.ext; apply Array.ext'
      simp only [ByteArray.push, hE, Array.toList_push]
      rfl
    rw [hp] at hrt
    have hszE : ByteArray.empty.size = 0 := rfl
    rw [hszE] at hrt
    unfold Net.Http2.readU32BE at hrt ⊢
    rw [hb1, hb2, hb3, hb4]
    exact hrt
  have hn_nat : n.toNat = payload.size := by
    dsimp only [n]
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hlen
  have hext : (hdr ++ payload).extract 5 (5 + payload.size) = payload := by
    apply byteArray_ext_getBang
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      have hi' : i < payload.size := by omega
      rw [byteArray_extract_getBang (by omega) (by omega)]
      have hri := @byteArray_getBang_append_right hdr payload i hi'
      rwa [hhdr_sz] at hri
  rw [henc]
  unfold Net.Http2.grpcDecodeMessage
  have hne0 : ((5 + payload.size) == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have hge5 : ¬(5 + payload.size < 5) := by omega
  have hfit : ¬(5 + payload.size > 5 + payload.size) := by omega
  simp [hsz, hne0, hge5, hb0, hlenDec, hn_nat, hfit, hext]

/-- `Net.Http2.grpcDecodeMessage` rejects truncated headers (`0 < size < 5`) and
non-zero compression flags (`flag ≠ 0`). -/
theorem http2_grpcDecodeMessage_rejects_malformed (raw : ByteArray) :
    (0 < raw.size → raw.size < 5 → (Net.Http2.grpcDecodeMessage raw).ok = false) ∧
    (raw.size ≥ 5 → raw[0]! ≠ 0 → (Net.Http2.grpcDecodeMessage raw).ok = false) := by
  constructor
  · intro hpos hlt
    unfold Net.Http2.grpcDecodeMessage
    have hne0 : (raw.size == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    simp [hne0, hlt]
  · intro hge hflag
    unfold Net.Http2.grpcDecodeMessage
    have hne0 : (raw.size == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    have hnotlt : ¬(raw.size < 5) := by omega
    have hfl : (raw[0]! != 0) = true := by simp [bne_iff_ne, hflag]
    simp [hne0, hnotlt, hfl]

/-- `Net.Http2.grpcWebEncodeTrailers` always sets the RFC gRPC-Web trailer flag byte `0x80`
and encodes the exact 32-bit big-endian byte length of the trailer block. -/
theorem http2_grpcWebEncodeTrailers_flag_and_len (status : Nat) (message : String)
    (hlen : (s!"grpc-status:{status}\r\n" ++
      (if message != "" then s!"grpc-message:{Net.Http2.percentEncode message}\r\n" else "")).toUTF8.size < 2 ^ 32) :
    let tb := (s!"grpc-status:{status}\r\n" ++
      (if message != "" then s!"grpc-message:{Net.Http2.percentEncode message}\r\n" else "")).toUTF8
    let frame := Net.Http2.grpcWebEncodeTrailers status message
    frame.size = 5 + tb.size ∧
    frame[0]! = 0x80 ∧
    (Net.Http2.readU32BE frame 1).toNat = tb.size ∧
    frame.extract 5 frame.size = tb := by
  intro tb frame
  let n := tb.size.toUInt32
  let hdr := ByteArray.mk #[
    0x80,
    ((n >>> 24) &&& 0xff).toUInt8,
    ((n >>> 16) &&& 0xff).toUInt8,
    ((n >>> 8) &&& 0xff).toUInt8,
    (n &&& 0xff).toUInt8
  ]
  have hhdr_sz : hdr.size = 5 := rfl
  have hframe : frame = hdr ++ tb := by
    unfold frame Net.Http2.grpcWebEncodeTrailers Net.Http2.pushU32BE
    have hhdr :
        (((((ByteArray.emptyWithCapacity (5 + tb.size)).push 0x80).push
          ((n >>> 24) &&& 0xff).toUInt8).push
          ((n >>> 16) &&& 0xff).toUInt8).push
          ((n >>> 8) &&& 0xff).toUInt8).push
          (n &&& 0xff).toUInt8 = hdr := by
      apply ByteArray.ext; apply Array.ext'
      simp [hdr, ByteArray.emptyWithCapacity, ByteArray.push]; rfl
    exact congrArg (· ++ tb) hhdr
  have hsz : frame.size = 5 + tb.size := by rw [hframe, ByteArray.size_append, hhdr_sz]
  have hb0 : frame[0]! = 0x80 := by
    rw [hframe, byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
  have hlenDec : Net.Http2.readU32BE frame 1 = n := by
    have hrt := (http2_readU32BE_pushU32BE_roundtrip ByteArray.empty n).2
    have hE : ByteArray.empty.data = #[] := rfl
    have hp : Net.Http2.pushU32BE ByteArray.empty n =
        ByteArray.mk #[((n >>> 24) &&& 0xff).toUInt8, ((n >>> 16) &&& 0xff).toUInt8,
          ((n >>> 8) &&& 0xff).toUInt8, (n &&& 0xff).toUInt8] := by
      unfold Net.Http2.pushU32BE
      apply ByteArray.ext; apply Array.ext'
      simp only [ByteArray.push, hE, Array.toList_push]
      rfl
    rw [hp] at hrt
    have hszE : ByteArray.empty.size = 0 := rfl
    rw [hszE] at hrt
    have h1 : frame[1]! = ((n >>> 24) &&& 0xff).toUInt8 := by
      rw [hframe, byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
    have h2 : frame[2]! = ((n >>> 16) &&& 0xff).toUInt8 := by
      rw [hframe, byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
    have h3 : frame[3]! = ((n >>> 8) &&& 0xff).toUInt8 := by
      rw [hframe, byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
    have h4 : frame[4]! = (n &&& 0xff).toUInt8 := by
      rw [hframe, byteArray_getBang_append_left (by rw [hhdr_sz]; omega)]; rfl
    unfold Net.Http2.readU32BE at hrt ⊢
    rw [h1, h2, h3, h4]
    exact hrt
  have hn_nat : n.toNat = tb.size := by
    dsimp only [n]
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt hlen
  refine ⟨hsz, hb0, by rw [hlenDec, hn_nat], ?_⟩
  apply byteArray_ext_getBang
  · rw [ByteArray.size_extract]; omega
  · intro i hi
    rw [ByteArray.size_extract] at hi
    have hi' : i < tb.size := by omega
    rw [byteArray_extract_getBang (by omega) (Nat.le_refl _), hframe]
    have hri := @byteArray_getBang_append_right hdr tb i hi'
    rwa [hhdr_sz] at hri

/-- `Net.Http2.grpcWebEncodeOneFrame` is the identity on binary frames (`asText = false`),
and `H2Conn.takeOutput` returns and clears `outBuf`. -/
theorem http2_streaming_and_conn_invariants (frame : ByteArray) (c : Net.Http2.H2Conn) :
    Net.Http2.grpcWebEncodeOneFrame frame false = frame ∧
    (c.takeOutput).1 = c.outBuf ∧
    (c.takeOutput).2.outBuf = ByteArray.empty ∧
    Net.Http2.H2Conn.init.prefaceDone = false ∧
    Net.Http2.H2Conn.init.closed = false ∧
    Net.Http2.H2Conn.init.hpack.limit = 4096 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 3: Net.GrpcWeb — 5-Byte Framing Interop, URL Validation & TLS Defaults
-- ============================================================================

private theorem u64_u32_byte_lane_eq (sz : Nat) (hsz : sz < 2 ^ 32) (shift : Nat)
    (hs : shift ∈ [0, 8, 16, 24]) :
    ((sz.toUInt64 >>> shift.toUInt64) &&& 0xff).toUInt8 =
    ((sz.toUInt32 >>> shift.toUInt32) &&& 0xff).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have hlt64 : sz < 2 ^ 64 := by omega
  have hsh32 : shift < 32 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> omega
  simp only [UInt64.toNat_toUInt8, UInt32.toNat_toUInt8,
    UInt64.toNat_and, UInt32.toNat_and,
    UInt64.toNat_shiftRight, UInt32.toNat_shiftRight,
    Nat.toUInt64, Nat.toUInt32, UInt64.toNat_ofNat', UInt32.toNat_ofNat',
    show (0xff : UInt64).toNat = 0xff from rfl,
    show (0xff : UInt32).toNat = 0xff from rfl]
  rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hsz,
      Nat.mod_eq_of_lt (by omega : shift < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : shift < 64),
      Nat.mod_eq_of_lt (by omega : shift < 2 ^ 32),
      Nat.mod_eq_of_lt hsh32]

/-- **Cross-Module Wire Equivalence (`GrpcWeb.encodeFrame` = `Net.Http2.grpcEncodeMessage`):**
For EVERY payload of length `< 2^32`, the gRPC-Web client frame encoder produces the exact
same byte sequence as the HTTP/2 gRPC server frame encoder (`0x00 ++ u32be(len) ++ payload`). -/
theorem grpcWeb_encodeFrame_eq_http2_grpcEncodeMessage (payload : ByteArray)
    (hlen : payload.size < 2 ^ 32) :
    GrpcWeb.encodeFrame payload = Net.Http2.grpcEncodeMessage payload := by
  rw [http2_grpcEncodeMessage_eq]
  unfold GrpcWeb.encodeFrame
  have h24 : ((payload.size.toUInt64 >>> 24) &&& 0xff).toUInt8 =
      ((payload.size.toUInt32 >>> 24) &&& 0xff).toUInt8 :=
    u64_u32_byte_lane_eq payload.size hlen 24 (by decide)
  have h16 : ((payload.size.toUInt64 >>> 16) &&& 0xff).toUInt8 =
      ((payload.size.toUInt32 >>> 16) &&& 0xff).toUInt8 :=
    u64_u32_byte_lane_eq payload.size hlen 16 (by decide)
  have h8 : ((payload.size.toUInt64 >>> 8) &&& 0xff).toUInt8 =
      ((payload.size.toUInt32 >>> 8) &&& 0xff).toUInt8 :=
    u64_u32_byte_lane_eq payload.size hlen 8 (by decide)
  have h0 : (payload.size.toUInt64 &&& 0xff).toUInt8 = (payload.size.toUInt32 &&& 0xff).toUInt8 := by
    have h := u64_u32_byte_lane_eq payload.size hlen 0 (by decide)
    simpa only [show (0 : Nat).toUInt64 = 0 from rfl, show (0 : Nat).toUInt32 = 0 from rfl,
      UInt64.shiftRight_zero, UInt32.shiftRight_zero] using h
  have hhdr :
      (((((ByteArray.emptyWithCapacity (5 + payload.size)).push 0).push
        ((payload.size.toUInt64 >>> 24) &&& 0xff).toUInt8).push
        ((payload.size.toUInt64 >>> 16) &&& 0xff).toUInt8).push
        ((payload.size.toUInt64 >>> 8) &&& 0xff).toUInt8).push
        (payload.size.toUInt64 &&& 0xff).toUInt8 =
      ByteArray.mk #[
        0,
        ((payload.size.toUInt32 >>> 24) &&& 0xff).toUInt8,
        ((payload.size.toUInt32 >>> 16) &&& 0xff).toUInt8,
        ((payload.size.toUInt32 >>> 8) &&& 0xff).toUInt8,
        (payload.size.toUInt32 &&& 0xff).toUInt8
      ] := by
    rw [h24, h16, h8, h0]
    apply ByteArray.ext; apply Array.ext'
    simp [ByteArray.emptyWithCapacity, ByteArray.push]; rfl
  exact congrArg (· ++ payload) hhdr

/-- `GrpcWeb.encodeFrame` always produces a `5 + payload.size` byte frame starting with `0x00`. -/
theorem grpcWeb_encodeFrame_size_and_flag (payload : ByteArray) :
    (GrpcWeb.encodeFrame payload).size = 5 + payload.size ∧
    (GrpcWeb.encodeFrame payload)[0]! = 0 := by
  let n := payload.size.toUInt64
  let hdr := ByteArray.mk #[
    0,
    ((n >>> 24) &&& 0xff).toUInt8,
    ((n >>> 16) &&& 0xff).toUInt8,
    ((n >>> 8) &&& 0xff).toUInt8,
    (n &&& 0xff).toUInt8
  ]
  have heq : GrpcWeb.encodeFrame payload = hdr ++ payload := by
    unfold GrpcWeb.encodeFrame
    have hhdr :
        (((((ByteArray.emptyWithCapacity (5 + payload.size)).push 0).push
          ((n >>> 24) &&& 0xff).toUInt8).push
          ((n >>> 16) &&& 0xff).toUInt8).push
          ((n >>> 8) &&& 0xff).toUInt8).push
          (n &&& 0xff).toUInt8 = hdr := by
      apply ByteArray.ext; apply Array.ext'
      simp [hdr, ByteArray.emptyWithCapacity, ByteArray.push]; rfl
    exact congrArg (· ++ payload) hhdr
  have h5 : hdr.size = 5 := rfl
  rw [heq]
  exact ⟨by rw [ByteArray.size_append, h5],
         by rw [byteArray_getBang_append_left (by rw [h5]; omega)]; rfl⟩

/-- **Exact 5-Byte gRPC-Web Frame Decode Bijection & Injectivity:**
Every gRPC-Web frame emitted by `GrpcWeb.encodeFrame` (with `payload.size < 2^32`)
round-trips identically through `Net.Http2.grpcDecodeMessage`, and `GrpcWeb.encodeFrame`
is injective on payloads. -/
theorem grpcWeb_encodeFrame_roundtrip_and_injective :
    (∀ payload : ByteArray, payload.size < 2 ^ 32 →
      Net.Http2.grpcDecodeMessage (GrpcWeb.encodeFrame payload) = ⟨true, "", payload⟩) ∧
    (∀ p1 p2 : ByteArray, p1.size < 2 ^ 32 → p2.size < 2 ^ 32 →
      GrpcWeb.encodeFrame p1 = GrpcWeb.encodeFrame p2 → p1 = p2) := by
  constructor
  · intro payload hlen
    rw [grpcWeb_encodeFrame_eq_http2_grpcEncodeMessage payload hlen]
    exact http2_grpc_frame_bijection payload hlen
  · intro p1 p2 h1 h2 heq
    have hd := congrArg (fun b => (Net.Http2.grpcDecodeMessage b).payload) heq
    rw [grpcWeb_encodeFrame_eq_http2_grpcEncodeMessage p1 h1,
        grpcWeb_encodeFrame_eq_http2_grpcEncodeMessage p2 h2,
        http2_grpc_frame_bijection p1 h1,
        http2_grpc_frame_bijection p2 h2] at hd
    exact hd

/-- `GrpcWeb.parseUrl` strictly rejects non-HTTPS URLs (`http://`, empty, bare scheme)
and URLs with an empty hostname (`https:///...`, `https://:443`). -/
theorem grpcWeb_parseUrl_rejects_insecure_or_empty_host :
    (GrpcWeb.parseUrl "").ok = false ∧
    (GrpcWeb.parseUrl "https://").ok = false ∧
    (GrpcWeb.parseUrl "http://fullnode.mainnet.sui.io").ok = false ∧
    (GrpcWeb.parseUrl "https:///sui.rpc.v2.LedgerService").ok = false ∧
    (GrpcWeb.parseUrl "https://:443").ok = false := by
  simp only [GrpcWeb.parseUrl, Https.matchesAt, Std.Legacy.Range.forIn_eq_forIn_range']
  decide

/-- **`GrpcWeb.Client.create` Always Enforces TLS Certificate Verification:**
Every `GrpcWeb.Client` returned by `GrpcWeb.Client.create url` unconditionally has
`c.https.verifyCert = true`, `c.https.tls.verifyCert = true`, and caps response bodies at 64 MiB. -/
theorem grpcWeb_client_create_enforces_tls_verify (url : String) (c : GrpcWeb.Client)
    (h : GrpcWeb.Client.create url = some c) :
    c.https.verifyCert = true ∧
    c.https.tls.verifyCert = true ∧
    c.https.maxBody = 64 * 1024 * 1024 ∧
    c.url = url := by
  unfold GrpcWeb.Client.create at h
  dsimp only at h
  by_cases hok : (!(GrpcWeb.parseUrl url).ok) = true
  · simp [hok] at h
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩

end Proofs.Net.Http2Grpc
