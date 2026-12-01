import Proofs.Prelude
import Net.Ip
import Net.Dns
import Net.Packet

/-!
# Formal Verification of `Net.Ip`, `Net.Dns`, and `Net.Packet`

Pure Lean 4 kernel-checked proofs covering:
- `Net.Ip`: Octet packing/unpacking bijection, RFC 1918 / loopback / link-local / CGNAT /
  multicast filtering soundness, full `isPublic` characterization, and IPv4 parser checks.
- `Net.Dns`: RFC 1035 label/compression-pointer disjointness, backward-pointer loop-freedom,
  `Dns.skipName` bounds safety & strict offset progress for ALL inputs, `Dns.firstA`
  anti-spoofing transaction-ID enforcement & A-record IPv4 extraction, and `Dns.query`
  header framing invariants.
- `Net.Packet`: MAC address equality & 6-byte serialization bijection, big-endian 16/32-bit
  bijections, RFC 768 non-zero UDP checksum invariant, RFC 1071 ones'-complement fold
  involution & word-swap symmetry, full Ethernet II + IPv4 + UDP serialize/deserialize
  round-trip (`parseUdpFrame (buildUdpFrame ...) false`), fragmented/non-IPv4/non-UDP
  rejection, and Ethernet II ARP frame round-trip.
-/

namespace Proofs.Net.IpDnsPacket

-- ============================================================================
-- Helper lemmas for ByteArray & Bitwise Arithmetic
-- ============================================================================

private theorem byteArray_getBang_eq {b : ByteArray} {i : Nat} (h : i < b.size) :
    b[i]! = b[i] := by
  simp [getElem!_pos, h]

private theorem byteArray_getElem_push_lt {b : ByteArray} {x : UInt8} {i : Nat} (h : i < b.size) :
    (b.push x)[i]'(by simp [ByteArray.size_push]; omega) = b[i] := by
  cases b with | mk d =>
  simp [ByteArray.push, ByteArray.getElem_eq_getElem_data, Array.getElem_push_lt h]

private theorem byteArray_getElem_push_eq {b : ByteArray} {x : UInt8} :
    (b.push x)[b.size]'(by simp [ByteArray.size_push]) = x := by
  cases b with | mk d =>
  change (d.push x)[d.size] = x
  simp

private theorem byteArray_getBang_push_lt {b : ByteArray} {x : UInt8} {i : Nat} (h : i < b.size) :
    (b.push x)[i]! = b[i]! := by
  have h1 : i < (b.push x).size := by simp [ByteArray.size_push]; omega
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq h]
  exact byteArray_getElem_push_lt h

private theorem byteArray_getBang_push_eq {b : ByteArray} {x : UInt8} :
    (b.push x)[b.size]! = x := by
  have h1 : b.size < (b.push x).size := by simp [ByteArray.size_push]
  rw [byteArray_getBang_eq h1]
  exact byteArray_getElem_push_eq

private theorem byteArray_size_setBang (b : ByteArray) (i : Nat) (x : UInt8) :
    (b.set! i x).size = b.size := by
  cases b with | mk d =>
  change (d.setIfInBounds i x).size = d.size
  simp

private theorem byteArray_getBang_setBang_ne {b : ByteArray} {i j : Nat} {x : UInt8}
    (hj : j < b.size) (hne : j ≠ i) :
    (b.set! i x)[j]! = b[j]! := by
  have h1 : j < (b.set! i x).size := by rw [byteArray_size_setBang]; exact hj
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq hj]
  cases b with | mk d =>
  change (d.setIfInBounds i x)[j]'(by simp; exact hj) = d[j]'hj
  by_cases hi : i < d.size
  · simp [Array.setIfInBounds, hi, Array.getElem_set, Ne.symm hne]
  · simp [Array.setIfInBounds, hi]

private theorem byteArray_getBang_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  have h1 : i < (a ++ b).size := by simp [ByteArray.size_append]; omega
  rw [byteArray_getBang_eq h1, byteArray_getBang_eq h]
  exact ByteArray.getElem_append_left h

private theorem byteArray_extract_append_exact (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract a.size (a.size + b.size)).size = b.size
    simp [ByteArray.size_extract, ByteArray.size_append]
  · intro i h1 h2
    have hb : i < b.size := h2
    have h1' : i < ((a ++ b).extract a.size (a.size + b.size)).size := h1
    change ((a ++ b).extract a.size (a.size + b.size))[i]'h1' = b[i]'hb
    rw [ByteArray.getElem_extract]
    rw [ByteArray.getElem_append_right (Nat.le_add_right a.size i)]
    simp

private theorem u16_be_roundtrip (v : UInt16) :
    (((v >>> 8).toUInt8.toUInt16 <<< 8) ||| v.toUInt8.toUInt16) = v := by
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt16.toNat_shiftRight,
             UInt16.toNat_toUInt8, UInt8.toNat_toUInt16,
             UInt16.reduceToNat, Nat.reduceMod,
             Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
             Nat.testBit_shiftRight]
  have hlt : v.toNat < 2 ^ 16 := v.toBitVec.isLt
  by_cases hi : i < 16
  · by_cases h1 : i < 8
    · simp [h1, show ¬(8 ≤ i) by omega]
    · simp [hi, h1, show 8 ≤ i by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · have hv : v.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hv, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega]

private theorem u32_be_roundtrip (v : UInt32) :
    (((v >>> 24).toUInt8.toUInt32 <<< 24) ||| ((v >>> 16).toUInt8.toUInt32 <<< 16) |||
     ((v >>> 8).toUInt8.toUInt32 <<< 8) ||| v.toUInt8.toUInt32) = v := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight,
             UInt32.toNat_toUInt8, UInt8.toNat_toUInt32,
             UInt32.reduceToNat, Nat.reduceMod,
             Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
             Nat.testBit_shiftRight]
  have hlt : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  by_cases hi : i < 32
  · have : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases this with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · simp [hi, show ¬(i < 8) by omega, h1, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
            show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · simp [hi, show ¬(i < 8) by omega, show 8 ≤ i by omega, h1, show ¬(24 ≤ i) by omega,
            show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
    · simp [hi, show ¬(i < 8) by omega, show 8 ≤ i by omega, show 16 ≤ i by omega, h1,
            show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
            show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
  · have hv : v.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hv, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
          show ¬(i - 16 < 8) by omega, show ¬(i - 24 < 8) by omega]

-- ============================================================================
-- Section 1: Net.Ip — IPv4 Address Filtering, Packing & Parsing
-- ============================================================================

/-- Octet packing/unpacking bijection: packing 4 bytes into a host-order `UInt32`
recovers each octet exactly via bit-shifts and 8-bit masking. -/
theorem ip_pack_unpack_octets (a b c d : UInt8) :
    let ip : UInt32 := (a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32
    (ip >>> 24) = a.toUInt32 ∧
    ((ip >>> 16) &&& 255) = b.toUInt32 ∧
    ((ip >>> 8) &&& 255) = c.toUInt32 ∧
    (ip &&& 255) = d.toUInt32 := by
  intro ip
  have hlt8 (x : UInt8) (k : Nat) (hk : 8 ≤ k) : x.toNat.testBit k = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by omega) hk))
  have h255 : ∀ k, (255 : Nat).testBit k = decide (k < 8) := by
    intro k
    have : (255 : Nat) = 2 ^ 8 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    simp only [ip, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight,
               UInt8.toNat_toUInt32, UInt32.reduceToNat, Nat.reduceMod,
               Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h : i < 8
    · simp [show 24 + i < 32 by omega, show 16 ≤ 24 + i by omega, show 8 ≤ 24 + i by omega,
            hlt8 b (24 + i - 16) (by omega), hlt8 c (24 + i - 8) (by omega), hlt8 d (24 + i) (by omega)]
    · simp [show ¬(24 + i < 32) by omega, hlt8 a i (by omega), hlt8 d (24 + i) (by omega)]
  · apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    simp only [ip, UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight,
               UInt8.toNat_toUInt32, UInt32.reduceToNat, Nat.reduceMod,
               Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
               Nat.testBit_shiftRight, h255]
    by_cases h : i < 8
    · simp [h, show 16 + i < 32 by omega, show ¬(24 ≤ 16 + i) by omega, show 8 ≤ 16 + i by omega,
            hlt8 c (16 + i - 8) (by omega), hlt8 d (16 + i) (by omega)]
    · simp [h, hlt8 b i (by omega)]
  · apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    simp only [ip, UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight,
               UInt8.toNat_toUInt32, UInt32.reduceToNat, Nat.reduceMod,
               Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
               Nat.testBit_shiftRight, h255]
    by_cases h : i < 8
    · simp [h, show 8 + i < 32 by omega, show ¬(24 ≤ 8 + i) by omega, show ¬(16 ≤ 8 + i) by omega,
            hlt8 d (8 + i) (by omega)]
    · simp [h, hlt8 c i (by omega)]
  · apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    simp only [ip, UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft,
               UInt8.toNat_toUInt32, UInt32.reduceToNat, Nat.reduceMod,
               Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h255]
    by_cases h : i < 8
    · simp [h, show ¬(24 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(8 ≤ i) by omega]
    · simp [h, hlt8 d i (by omega)]

/-- `Ip.isPublic` rejects `0.0.0.0/8` ("this network", RFC 1122). -/
theorem ip_isPublic_rejects_zero_net (ip : UInt32) (h : ip >>> 24 = 0) :
    Ip.isPublic ip = false := by
  simp [Ip.isPublic, h]

/-- `Ip.isPublic` rejects `10.0.0.0/8` (RFC 1918 private space). -/
theorem ip_isPublic_rejects_rfc1918_10 (ip : UInt32) (h : ip >>> 24 = 10) :
    Ip.isPublic ip = false := by
  simp [Ip.isPublic, h]

/-- `Ip.isPublic` rejects `127.0.0.0/8` (loopback, RFC 1122). -/
theorem ip_isPublic_rejects_loopback (ip : UInt32) (h : ip >>> 24 = 127) :
    Ip.isPublic ip = false := by
  simp [Ip.isPublic, h]

/-- `Ip.isPublic` rejects `224.0.0.0/4` and `240.0.0.0/4` (multicast & reserved). -/
theorem ip_isPublic_rejects_multicast_reserved (ip : UInt32) (h : ip >>> 24 ≥ 224) :
    Ip.isPublic ip = false := by
  simp [Ip.isPublic, h]

/-- `Ip.isPublic` rejects `172.16.0.0/12` (RFC 1918 private space). -/
theorem ip_isPublic_rejects_rfc1918_172 (ip : UInt32)
    (ha : ip >>> 24 = 172)
    (hb1 : (16 : UInt32) ≤ (ip >>> 16) &&& (255 : UInt32))
    (hb2 : ((ip >>> 16) &&& (255 : UInt32)) ≤ (31 : UInt32)) :
    Ip.isPublic ip = false := by
  simp [Ip.isPublic, ha, hb1, hb2]

/-- `Ip.isPublic` rejects `192.168.0.0/16` (RFC 1918 private space). -/
theorem ip_isPublic_rejects_rfc1918_192 (ip : UInt32)
    (ha : ip >>> 24 = 192) (hb : ((ip >>> 16) &&& (255 : UInt32)) = 168) :
    Ip.isPublic ip = false := by
  simp [Ip.isPublic, ha, hb]

/-- `Ip.isPublic` rejects `169.254.0.0/16` (link-local / cloud metadata, RFC 3927). -/
theorem ip_isPublic_rejects_link_local (ip : UInt32)
    (ha : ip >>> 24 = 169) (hb : ((ip >>> 16) &&& (255 : UInt32)) = 254) :
    Ip.isPublic ip = false := by
  simp [Ip.isPublic, ha, hb]

/-- `Ip.isPublic` rejects `100.64.0.0/10` (shared CGNAT space, RFC 6598). -/
theorem ip_isPublic_rejects_cgnat (ip : UInt32)
    (ha : ip >>> 24 = 100)
    (hb1 : (64 : UInt32) ≤ (ip >>> 16) &&& (255 : UInt32))
    (hb2 : ((ip >>> 16) &&& (255 : UInt32)) ≤ (127 : UInt32)) :
    Ip.isPublic ip = false := by
  simp [Ip.isPublic, ha, hb1, hb2]

/-- Complete characterization of `Ip.isPublic ip = true` in terms of the top two octets. -/
theorem ip_isPublic_iff (ip : UInt32) :
    Ip.isPublic ip = true ↔
      let a := ip >>> 24
      let b := (ip >>> 16) &&& (255 : UInt32)
      a ≠ 0 ∧ a ≠ 10 ∧ a ≠ 127 ∧ a < 224 ∧
      ¬(a = 172 ∧ 16 ≤ b ∧ b ≤ 31) ∧
      ¬(a = 192 ∧ b = 168) ∧
      ¬(a = 169 ∧ b = 254) ∧
      ¬(a = 100 ∧ 64 ≤ b ∧ b ≤ 127) := by
  simp [Ip.isPublic, UInt32.not_le]
  grind

/-- `Ip.parseAt` returns `0` on any empty slice `[start .. start)`. -/
theorem ip_parseAt_empty (b : ByteArray) (start : Nat) :
    Ip.parseAt b start start = 0 := by
  simp [Ip.parseAt]

/-- `Ip.parse` correctly parses standard addresses and rejects malformed/out-of-range inputs. -/
theorem ip_parse_canonical_and_rejects_malformed :
    Ip.parse "1.1.1.1" = 0x01010101 ∧
    Ip.parse "127.0.0.1" = 0x7F000001 ∧
    Ip.parse "255.255.255.255" = 0xFFFFFFFF ∧
    Ip.parse (Ip.toString 0x08080404) = 0x08080404 ∧
    Ip.parse "" = 0 ∧
    Ip.parse "256.0.0.1" = 0 ∧
    Ip.parse "1.2.3" = 0 ∧
    Ip.parse "1.2.3.4.5" = 0 ∧
    Ip.parse "1.2..4" = 0 := by
  simp [Ip.parse, Ip.parseAt, Ip.toString]
  decide

-- ============================================================================
-- Section 2: Net.Dns — Header Framing, Anti-Spoofing & Compression Loop-Freedom
-- ============================================================================

/-- RFC 1035 label vs. compression pointer disjointness: any valid DNS label length
(`≤ 63`) has its top two bits cleared (`00`), completely disjoint from compression pointers (`11`). -/
theorem dns_label_disjoint_from_compression_ptr (len : UInt8) (h : len ≤ 63) :
    (len &&& 0xC0) = 0 ∧ (len &&& 0xC0) ≠ 0xC0 := by
  have hlt : len.toNat < 2 ^ 6 := by
    have : len.toNat ≤ 63 := h
    omega
  have hand0 : (len &&& 0xC0) = 0 := by
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [UInt8.toNat_and, UInt8.reduceToNat, Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 6
    · have : (192 : Nat).testBit i = false := by
        revert i hi; decide
      simp [this]
    · have hge : 6 ≤ i := by omega
      have : len.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hge))
      simp [this]
  exact ⟨hand0, by rw [hand0]; decide⟩

private def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterNat f k (f x)

/-- Any compression-pointer chain enforcing strict backward jumps (`ptr < pos`)
cannot contain a cycle (well-foundedness on `Nat`). -/
theorem dns_strict_backward_pointer_no_cycle (f : Nat → Nat)
    (hback : ∀ p, f p < p) (k : Nat) (hk : k > 0) (start : Nat) :
    iterNat f k start < start := by
  induction k generalizing start with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simpa [iterNat] using hback start
    | succ m' =>
      have h1 : iterNat f (m' + 1) (f start) < f start := ih (by omega) (f start)
      have h2 : f start < start := hback start
      exact Nat.lt_trans h1 h2

private theorem skipName_eq_list_forIn (b : ByteArray) (o : Nat) :
    Dns.skipName b o =
      match (forIn (List.range' 0 128) (none, o) fun (_ : Nat) (__s : Option Nat × Nat) =>
        if b.size ≤ __s.snd then pure (ForInStep.done (some Wire.bad, __s.snd))
        else if b[__s.snd]! = 0 then pure (ForInStep.done (some (__s.snd + 1), __s.snd))
        else if b[__s.snd]! &&& 192 = 192 then pure (ForInStep.done (some (Wire.adv b __s.snd 2), __s.snd))
        else pure (ForInStep.yield (none, __s.snd + 1 + b[__s.snd]!.toNat)) : Id _).run.fst with
      | some r => r
      | none => Wire.bad := by
  unfold Dns.skipName
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
             Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, beq_iff_eq, ge_iff_le]
  dsimp only [Id.run, pure, bind]
  cases (forIn (List.range' 0 128) (none, o) fun (_ : Nat) (__s : Option Nat × Nat) =>
      if b.size ≤ __s.snd then pure (ForInStep.done (some Wire.bad, __s.snd))
      else if b[__s.snd]! = 0 then pure (ForInStep.done (some (__s.snd + 1), __s.snd))
      else if b[__s.snd]! &&& 192 = 192 then pure (ForInStep.done (some (Wire.adv b __s.snd 2), __s.snd))
      else pure (ForInStep.yield (none, __s.snd + 1 + b[__s.snd]!.toNat)) : Id _).fst <;> rfl

/-- `Dns.skipName` returns `Wire.bad` immediately if `o ≥ b.size`. -/
theorem dns_skipName_oob (b : ByteArray) (o : Nat) (h : o ≥ b.size) :
    Dns.skipName b o = Wire.bad := by
  rw [skipName_eq_list_forIn]
  have hrange : List.range' 0 128 = 0 :: List.range' 1 127 := rfl
  rw [hrange, List.forIn_cons]
  have hle : b.size ≤ o := h
  simp [hle]

/-- `Dns.skipName` advances by exactly 1 on the root terminator label (`0x00`). -/
theorem dns_skipName_root_label (b : ByteArray) (o : Nat) (h : o < b.size) (hz : b[o]! = 0) :
    Dns.skipName b o = o + 1 := by
  rw [skipName_eq_list_forIn]
  have hrange : List.range' 0 128 = 0 :: List.range' 1 127 := rfl
  rw [hrange, List.forIn_cons]
  have hle : ¬(b.size ≤ o) := by omega
  simp [hle, hz]

/-- `Dns.skipName` terminates in 1 step on a compression pointer (`len &&& 0xC0 == 0xC0`),
never chasing the pointer backward or looping, and returns `Wire.adv b o 2`. -/
theorem dns_skipName_compression_pointer (b : ByteArray) (o : Nat)
    (h : o < b.size) (hp : (b[o]! &&& 0xC0) = 0xC0) :
    Dns.skipName b o = Wire.adv b o 2 := by
  rw [skipName_eq_list_forIn]
  have hrange : List.range' 0 128 = 0 :: List.range' 1 127 := rfl
  rw [hrange, List.forIn_cons]
  have hle : ¬(b.size ≤ o) := by omega
  have hnz : b[o]! ≠ 0 := by
    intro hz
    rw [hz] at hp
    exact absurd hp (by decide)
  simp [hle, hnz, hp]

/-- On an in-bounds compression pointer (`o + 2 ≤ b.size`, `o < Wire.bad`), `Dns.skipName`
strictly advances by 2 bytes. -/
theorem dns_skipName_compression_advances (b : ByteArray) (o : Nat)
    (ho : o < Wire.bad) (h2 : o + 2 ≤ b.size) (hp : (b[o]! &&& 0xC0) = 0xC0) :
    Dns.skipName b o = o + 2 := by
  have h1 : o < b.size := by omega
  rw [dns_skipName_compression_pointer b o h1 hp]
  unfold Wire.adv
  have hnbad : ¬(o ≥ Wire.bad) := by omega
  have hn2 : ¬(2 > b.size) := by omega
  simp [hnbad, hn2, h2]

private theorem skipName_list_bounds (b : ByteArray) (xs : List Nat) (p : Nat) :
    let res := (forIn xs (none, p) fun (_ : Nat) (__s : Option Nat × Nat) =>
      if b.size ≤ __s.snd then pure (ForInStep.done (some Wire.bad, __s.snd))
      else if b[__s.snd]! = 0 then pure (ForInStep.done (some (__s.snd + 1), __s.snd))
      else if b[__s.snd]! &&& 192 = 192 then pure (ForInStep.done (some (Wire.adv b __s.snd 2), __s.snd))
      else pure (ForInStep.yield (none, __s.snd + 1 + b[__s.snd]!.toNat)) : Id _).run
    match res.fst with
    | some r => Wire.ok r = true → p < r ∧ r ≤ b.size
    | none => True := by
  induction xs generalizing p with
  | nil => simp
  | cons _ tl ih =>
    dsimp only
    rw [List.forIn_cons]
    by_cases h1 : b.size ≤ p
    · simp [h1, Wire.ok]
    · by_cases h2 : b[p]! = 0
      · simp only [h1, h2, ↓reduceIte, Id.run, pure, bind]
        intro _
        omega
      · by_cases h3 : b[p]! &&& 192 = 192
        · simp only [h1, h2, h3, ↓reduceIte, Id.run, pure, bind]
          intro hok
          by_cases ha : p ≥ Wire.bad ∨ 2 > b.size
          · have hba : (decide (p ≥ Wire.bad) || decide (2 > b.size)) = true := by
              rcases ha with h | h <;> simp [h]
            simp [Wire.adv, hba, Wire.ok] at hok
          · have hba : (decide (p ≥ Wire.bad) || decide (2 > b.size)) = false := by
              simp [show ¬(p ≥ Wire.bad) by omega, show ¬(2 > b.size) by omega]
            by_cases hle2 : p + 2 ≤ b.size
            · have hadv : Wire.adv b p 2 = p + 2 := by
                unfold Wire.adv
                simp [show ¬(p ≥ Wire.bad) by omega, show ¬(2 > b.size) by omega, hle2]
              rw [hadv]
              omega
            · simp [Wire.adv, hba, hle2, Wire.ok] at hok
        · simp only [h1, h2, h3, ↓reduceIte, Id.run, pure, bind]
          have hrec := ih (p + 1 + b[p]!.toNat)
          dsimp only [Id.run] at hrec ⊢
          cases hres : (forIn tl (none, p + 1 + b[p]!.toNat) fun (_ : Nat) (__s : Option Nat × Nat) =>
            if b.size ≤ __s.snd then pure (ForInStep.done (some Wire.bad, __s.snd))
            else if b[__s.snd]! = 0 then pure (ForInStep.done (some (__s.snd + 1), __s.snd))
            else if b[__s.snd]! &&& 192 = 192 then pure (ForInStep.done (some (Wire.adv b __s.snd 2), __s.snd))
            else pure (ForInStep.yield (none, __s.snd + 1 + b[__s.snd]!.toNat)) : Id _).fst with
          | none => trivial
          | some r =>
            rw [hres] at hrec
            intro hok
            have ⟨hgt, hle⟩ := hrec hok
            omega

/-- `Dns.skipName` is strictly advancing and bounds-safe for ALL buffers `b` and offsets `o`:
whenever `Wire.ok (Dns.skipName b o) = true`, we have `o < Dns.skipName b o ≤ b.size`
(proving compression-pointer loop-freedom and zero out-of-bounds overreads). -/
theorem dns_skipName_ok_bounds (b : ByteArray) (o : Nat)
    (hok : Wire.ok (Dns.skipName b o) = true) :
    o < Dns.skipName b o ∧ Dns.skipName b o ≤ b.size := by
  have haux := skipName_list_bounds b (List.range' 0 128) o
  rw [skipName_eq_list_forIn] at hok ⊢
  dsimp only at haux
  cases hres : (forIn (List.range' 0 128) (none, o) fun (_ : Nat) (__s : Option Nat × Nat) =>
      if b.size ≤ __s.snd then pure (ForInStep.done (some Wire.bad, __s.snd))
      else if b[__s.snd]! = 0 then pure (ForInStep.done (some (__s.snd + 1), __s.snd))
      else if b[__s.snd]! &&& 192 = 192 then pure (ForInStep.done (some (Wire.adv b __s.snd 2), __s.snd))
      else pure (ForInStep.yield (none, __s.snd + 1 + b[__s.snd]!.toNat)) : Id _).run.fst with
  | none =>
    rw [hres] at hok
    simp [Wire.ok] at hok
  | some r =>
    rw [hres] at haux hok
    exact haux hok

/-- `Dns.firstA` rejects packets shorter than the 12-byte DNS header. -/
theorem dns_firstA_short_zero (b : ByteArray) (id : UInt16) (h : b.size < 12) :
    Dns.firstA b id = 0 := by
  simp [Dns.firstA, h]

/-- `Dns.firstA` rejects responses whose 16-bit transaction ID does not match `id`
(preventing blind response spoofing). -/
theorem dns_firstA_id_mismatch_zero (b : ByteArray) (id : UInt16)
    (h : b[0]! ≠ (id >>> 8).toUInt8 ∨ b[1]! ≠ id.toUInt8) :
    Dns.firstA b id = 0 := by
  unfold Dns.firstA
  dsimp only [Id.run, pure, bind]
  rcases h with h0 | h1
  · have hb : (b[0]! != (id >>> 8).toUInt8) = true := by simp [h0]
    simp [hb]
  · have hb : (b[1]! != id.toUInt8) = true := by simp [h1]
    simp [hb]

/-- `Dns.firstA` extracts the exact 32-bit big-endian IPv4 address from a well-formed
A-record response (with a compressed name pointer `0xC0 0x0C`) for arbitrary ID and octets. -/
theorem dns_firstA_extracts_ipv4 (id : UInt16) (a b c d : UInt8) :
    let pkt : ByteArray := ByteArray.mk #[
      (id >>> 8).toUInt8, id.toUInt8,   -- Transaction ID
      0x81, 0x80,                        -- Response flags
      0, 0,                              -- QDCOUNT = 0
      0, 1,                              -- ANCOUNT = 1
      0, 0, 0, 0,                        -- NSCOUNT = 0, ARCOUNT = 0
      0xC0, 0x0C,                        -- Compressed name pointer
      0, 1,                              -- TYPE = A (1)
      0, 1,                              -- CLASS = IN (1)
      0, 0, 0, 60,                       -- TTL = 60
      0, 4,                              -- RDLENGTH = 4
      a, b, c, d                         -- RDATA = IPv4
    ]
    Dns.firstA pkt id =
      (a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32 := by
  intro pkt
  have hsz : pkt.size = 28 := rfl
  have h12 : pkt[12]! = 0xC0 := rfl
  have h12m : pkt[12]! &&& 0xC0 = 0xC0 := by rw [h12]; decide
  have hskip : Dns.skipName pkt 12 = 14 :=
    dns_skipName_compression_advances pkt 12 (by decide) (by rw [hsz]; omega) h12m
  have h0 : pkt[0]! = (id >>> 8).toUInt8 := rfl
  have h1 : pkt[1]! = id.toUInt8 := rfl
  have h4 : pkt[4]! = 0 := rfl
  have h5 : pkt[5]! = 0 := rfl
  have h6 : pkt[6]! = 0 := rfl
  have h7 : pkt[7]! = 1 := rfl
  have h14 : pkt[14]! = 0 := rfl
  have h15 : pkt[15]! = 1 := rfl
  have h22 : pkt[22]! = 0 := rfl
  have h23 : pkt[23]! = 4 := rfl
  have h24 : pkt[24]! = a := rfl
  have h25 : pkt[25]! = b := rfl
  have h26 : pkt[26]! = c := rfl
  have h27 : pkt[27]! = d := rfl
  unfold Dns.firstA
  have hqd0 : ((0 : UInt8).toNat <<< 8 ||| (0 : UInt8).toNat) = 0 := rfl
  have han1 : ((0 : UInt8).toNat <<< 8 ||| (1 : UInt8).toNat) = 1 := rfl
  have hadv1 : Wire.adv pkt 14 10 = 24 := by
    unfold Wire.adv; rw [hsz]; decide
  have hadv2 : Wire.adv pkt 24 4 = 28 := by
    unfold Wire.adv; rw [hsz]; decide
  have hok1 : Wire.ok 24 = true := by decide
  have hok2 : Wire.ok 28 = true := by decide
  simp only [hsz, h0, h1, h4, h5, h6, h7, hqd0, han1,
             Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
             Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  simp only [show List.range' 0 0 = [] from rfl, show List.range' 0 1 = [0] from rfl,
             List.forIn_nil, List.forIn_cons]
  simp [hskip, hadv1, hok1, h14, h15, h22, h23, hadv2, hok2, h24, h25, h26, h27]

/-- `Dns.query` encodes the exact 16-bit big-endian transaction ID, RD=1 flag,
QDCOUNT=1, length-prefixed labels, root terminator, and QTYPE=A / QCLASS=IN. -/
theorem dns_query_example_header (id : UInt16) :
    let q := Dns.query "sui.io" id
    q.size = 24 ∧
    q[0]! = (id >>> 8).toUInt8 ∧
    q[1]! = id.toUInt8 ∧
    q[2]! = 1 ∧ q[3]! = 0 ∧
    q[4]! = 0 ∧ q[5]! = 1 ∧
    q[12]! = 3 ∧ q[16]! = 2 ∧
    q[19]! = 0 ∧ q[20]! = 0 ∧ q[21]! = 1 ∧ q[22]! = 0 ∧ q[23]! = 1 := by
  intro q
  have hq : q =
      (((((((((((((((((((((((((ByteArray.emptyWithCapacity 64).push (id >>> 8).toUInt8).push id.toUInt8).push
        1).push 0).push 0).push 1).push 0).push 0).push 0).push 0).push 0).push 0).push
        3).push 115).push 117).push 105).push 2).push 105).push 111).push 0).push
        0).push 1).push 0).push 1) := by
    have hs : "sui.io".toUTF8 = ByteArray.mk #[115, 117, 105, 46, 105, 111] := by decide
    have hsz : (ByteArray.mk #[115, 117, 105, 46, 105, 111]).size = 6 := rfl
    unfold q Dns.query
    rw [hs]
    simp only [hsz, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
               Array.forIn_pure_yield_eq_foldl, List.foldl_toArray', List.foldl_cons, List.foldl_nil,
               Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one,
               show List.range' 0 7 = [0, 1, 2, 3, 4, 5, 6] from rfl,
               List.forIn_cons, List.forIn_nil]
    simp only [show (ByteArray.mk #[115, 117, 105, 46, 105, 111])[0]! = 115 from rfl,
               show (ByteArray.mk #[115, 117, 105, 46, 105, 111])[1]! = 117 from rfl,
               show (ByteArray.mk #[115, 117, 105, 46, 105, 111])[2]! = 105 from rfl,
               show (ByteArray.mk #[115, 117, 105, 46, 105, 111])[3]! = 46 from rfl,
               show (ByteArray.mk #[115, 117, 105, 46, 105, 111])[4]! = 105 from rfl,
               show (ByteArray.mk #[115, 117, 105, 46, 105, 111])[5]! = 111 from rfl]
    rfl
  rw [hq]
  have hpush_arr (a b : UInt8) :
      (((((((((((((((((((((((((ByteArray.emptyWithCapacity 64).push a).push b).push
        1).push 0).push 0).push 1).push 0).push 0).push 0).push 0).push 0).push 0).push
        3).push 115).push 117).push 105).push 2).push 105).push 111).push 0).push
        0).push 1).push 0).push 1) =
      ByteArray.mk #[a, b, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 115, 117, 105, 2, 105, 111, 0, 0, 1, 0, 1] := by
    apply ByteArray.ext
    apply Array.ext'
    simp [ByteArray.emptyWithCapacity, ByteArray.push]
    rfl
  rw [hpush_arr]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 3: Net.Packet — MAC, Endianness, Checksum, ARP & UDP Framing
-- ============================================================================

/-- `MacAddr.eq` reflects exact structural equality of 6-byte MAC addresses. -/
theorem macAddr_eq_iff (a b : Net.Packet.MacAddr) :
    Net.Packet.MacAddr.eq a b = true ↔ a = b := by
  cases a; cases b
  simp [Net.Packet.MacAddr.eq, and_assoc]

/-- `MacAddr.isZero` holds iff the MAC address is `MacAddr.zero`. -/
theorem macAddr_isZero_iff (m : Net.Packet.MacAddr) :
    Net.Packet.MacAddr.isZero m = true ↔ m = Net.Packet.MacAddr.zero := by
  cases m
  simp [Net.Packet.MacAddr.isZero, Net.Packet.MacAddr.zero, and_assoc]

/-- `MacAddr.pushTo` appends exactly 6 bytes. -/
theorem macAddr_pushTo_size (out : ByteArray) (m : Net.Packet.MacAddr) :
    (Net.Packet.MacAddr.pushTo out m).size = out.size + 6 := by
  simp [Net.Packet.MacAddr.pushTo, ByteArray.size_push]

/-- Exact 6-byte MAC serialization/deserialization bijection. -/
theorem macAddr_ofBytes_pushTo_roundtrip (out : ByteArray) (m : Net.Packet.MacAddr) :
    Net.Packet.MacAddr.ofBytes (Net.Packet.MacAddr.pushTo out m) out.size = m := by
  cases m with | mk b0 b1 b2 b3 b4 b5 =>
  unfold Net.Packet.MacAddr.ofBytes Net.Packet.MacAddr.pushTo
  have hsz : ((((((out.push b0).push b1).push b2).push b3).push b4).push b5).size = out.size + 6 := by
    simp [ByteArray.size_push]
  rw [hsz]
  simp only [Nat.le_refl, ↓reduceIte]
  have g0 : ((((((out.push b0).push b1).push b2).push b3).push b4).push b5)[out.size]! = b0 := by
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    exact byteArray_getBang_push_eq
  have g1 : ((((((out.push b0).push b1).push b2).push b3).push b4).push b5)[out.size + 1]! = b1 := by
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    have : out.size + 1 = (out.push b0).size := by simp [ByteArray.size_push]
    rw [this]; exact byteArray_getBang_push_eq
  have g2 : ((((((out.push b0).push b1).push b2).push b3).push b4).push b5)[out.size + 2]! = b2 := by
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    have : out.size + 2 = ((out.push b0).push b1).size := by simp [ByteArray.size_push]
    rw [this]; exact byteArray_getBang_push_eq
  have g3 : ((((((out.push b0).push b1).push b2).push b3).push b4).push b5)[out.size + 3]! = b3 := by
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    have : out.size + 3 = (((out.push b0).push b1).push b2).size := by simp [ByteArray.size_push]
    rw [this]; exact byteArray_getBang_push_eq
  have g4 : ((((((out.push b0).push b1).push b2).push b3).push b4).push b5)[out.size + 4]! = b4 := by
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    have : out.size + 4 = ((((out.push b0).push b1).push b2).push b3).size := by simp [ByteArray.size_push]
    rw [this]; exact byteArray_getBang_push_eq
  have g5 : ((((((out.push b0).push b1).push b2).push b3).push b4).push b5)[out.size + 5]! = b5 := by
    have : out.size + 5 = (((((out.push b0).push b1).push b2).push b3).push b4).size := by
      simp [ByteArray.size_push]
    rw [this]; exact byteArray_getBang_push_eq
  rw [g0, g1, g2, g3, g4, g5]

/-- `MacAddr.parse` round-trips with `MacAddr.toString` and rejects wrong-length strings. -/
theorem macAddr_parse_examples :
    Net.Packet.MacAddr.parse (Net.Packet.MacAddr.toString ⟨0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x23⟩) =
      some ⟨0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x23⟩ ∧
    Net.Packet.MacAddr.parse "aa-bb-cc-dd-ee-ff" = some ⟨0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF⟩ ∧
    Net.Packet.MacAddr.parse "aa:bb:cc" = none := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [Net.Packet.MacAddr.parse, Net.Packet.MacAddr.toString, List.range']
    rfl

/-- `pushBe16` / `be16` exact 16-bit big-endian bijection. -/
theorem packet_be16_pushBe16_roundtrip (out : ByteArray) (v : UInt16) :
    Net.Packet.be16 (Net.Packet.pushBe16 out v) out.size = v := by
  unfold Net.Packet.be16 Net.Packet.pushBe16
  rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
  rw [byteArray_getBang_push_eq]
  have : out.size + 1 = (out.push (v >>> 8).toUInt8).size := by simp [ByteArray.size_push]
  rw [this, byteArray_getBang_push_eq]
  exact u16_be_roundtrip v

/-- `pushBe32` / `be32` exact 32-bit big-endian bijection. -/
theorem packet_be32_pushBe32_roundtrip (out : ByteArray) (v : UInt32) :
    Net.Packet.be32 (Net.Packet.pushBe32 out v) out.size = v := by
  unfold Net.Packet.be32 Net.Packet.pushBe32
  have g0 : ((((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8)[out.size]! = (v >>> 24).toUInt8 := by
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    exact byteArray_getBang_push_eq
  have g1 : ((((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8)[out.size + 1]! = (v >>> 16).toUInt8 := by
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    have : out.size + 1 = (out.push (v >>> 24).toUInt8).size := by simp [ByteArray.size_push]
    rw [this]; exact byteArray_getBang_push_eq
  have g2 : ((((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8)[out.size + 2]! = (v >>> 8).toUInt8 := by
    rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push])]
    have : out.size + 2 = ((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).size := by
      simp [ByteArray.size_push]
    rw [this]; exact byteArray_getBang_push_eq
  have g3 : ((((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8)[out.size + 3]! = v.toUInt8 := by
    have : out.size + 3 = (((out.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).size := by
      simp [ByteArray.size_push]
    rw [this]; exact byteArray_getBang_push_eq
  rw [g0, g1, g2, g3]
  exact u32_be_roundtrip v

/-- RFC 1071 ones'-complement fold step (matching `Net.Packet.checksumFinish`'s carry-fold loop):
two carry-fold steps reduce any 32-bit accumulator into `[0, 0xFFFF]`. -/
def rfc1071Fold (s : UInt32) : UInt32 :=
  let s1 : UInt32 := (s &&& (0xFFFF : UInt32)) + (s >>> 16)
  (s1 &&& (0xFFFF : UInt32)) + (s1 >>> 16)

/-- RFC 1071 ones'-complement checksum verification involution:
for ANY 32-bit word sum `s`, folding `s` plus its ones'-complement checksum `c = (fold s) ^^^ 0xFFFF`
reduces to `0xFFFF`, whose ones'-complement is `0`. -/
theorem rfc1071_fold_verify_zero (s : UInt32) :
    let f := rfc1071Fold s
    let c := (f ^^^ (0xFFFF : UInt32)) &&& (0xFFFF : UInt32)
    f < (0x10000 : UInt32) ∧
    ((rfc1071Fold (f + c) ^^^ (0xFFFF : UInt32)) &&& (0xFFFF : UInt32)) = 0 := by
  have hs : s.toNat < 2 ^ 32 := s.toBitVec.isLt
  have hlo : (s &&& (0xFFFF : UInt32)).toNat = s.toNat % 65536 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod s.toNat 16
  have hhi : (s >>> 16).toNat = s.toNat / 65536 := by
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  let s1 : UInt32 := (s &&& (0xFFFF : UInt32)) + (s >>> 16)
  have hs1_nat : s1.toNat = s.toNat % 65536 + s.toNat / 65536 := by
    show ((s &&& (0xFFFF : UInt32)) + (s >>> 16)).toNat = _
    rw [UInt32.toNat_add, hlo, hhi]
    have : s.toNat % 65536 + s.toNat / 65536 < 2 ^ 32 := by omega
    exact Nat.mod_eq_of_lt this
  have hlo1 : (s1 &&& (0xFFFF : UInt32)).toNat = s1.toNat % 65536 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod s1.toNat 16
  have hhi1 : (s1 >>> 16).toNat = s1.toNat / 65536 := by
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hf_nat : (rfc1071Fold s).toNat = s1.toNat % 65536 + s1.toNat / 65536 := by
    show ((s1 &&& (0xFFFF : UInt32)) + (s1 >>> 16)).toNat = _
    rw [UInt32.toNat_add, hlo1, hhi1]
    have : s1.toNat % 65536 + s1.toNat / 65536 < 2 ^ 32 := by omega
    exact Nat.mod_eq_of_lt this
  have hf_lt : (rfc1071Fold s).toNat < 65536 := by omega
  dsimp only
  constructor
  · exact hf_lt
  · let f := rfc1071Fold s
    have hf_lt' : f.toNat < 65536 := hf_lt
    have hc_eq : ((f ^^^ (0xFFFF : UInt32)) &&& (0xFFFF : UInt32)).toNat = 65535 - f.toNat := by
      have h16 : ∀ x : BitVec 16, (x ^^^ 0xFFFF#16).toNat = 65535 - x.toNat := by
        intro x
        have hnot : x ^^^ 0xFFFF#16 = ~~~x := by
          simpa using (BitVec.xor_allOnes (x := x))
        rw [hnot, BitVec.toNat_not]
      have hcast : ((f ^^^ (0xFFFF : UInt32)) &&& (0xFFFF : UInt32)).toNat =
          (f.toUInt16.toBitVec ^^^ 0xFFFF#16).toNat := by
        have hlo_f : ((f ^^^ (0xFFFF : UInt32)) &&& (0xFFFF : UInt32)).toNat =
            (f ^^^ (0xFFFF : UInt32)).toNat % 2 ^ 16 := by
          rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
        rw [hlo_f]
        apply Nat.eq_of_testBit_eq
        intro i
        have hm16 : ∀ k, (65535 : Nat).testBit k = decide (k < 16) := by
          intro k
          have : (65535 : Nat) = 2 ^ 16 - 1 := rfl
          rw [this, Nat.testBit_two_pow_sub_one]
        rw [Nat.testBit_mod_two_pow, UInt32.toNat_xor, Nat.testBit_xor,
            BitVec.toNat_xor, Nat.testBit_xor, UInt16.toNat_toBitVec, UInt32.toNat_toUInt16]
        have hfmod : f.toNat % 65536 = f.toNat := Nat.mod_eq_of_lt hf_lt'
        rw [hfmod]
        have hfv : (65535#16 : BitVec 16).toNat = 65535 := rfl
        have hfu : (0xFFFF : UInt32).toNat = 65535 := rfl
        rw [hfv, hfu, hm16]
        by_cases hi : i < 16
        · simp [hi]
        · have hge16 : 16 ≤ i := by omega
          have hf0 : f.toNat.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show f.toNat < 2 ^ 16 from hf_lt') (Nat.pow_le_pow_right (by omega) hge16))
          simp [hi, hf0]
      rw [hcast, h16]
      have : f.toUInt16.toBitVec.toNat = f.toNat := by
        simp only [UInt16.toNat_toBitVec, UInt32.toNat_toUInt16]
        exact Nat.mod_eq_of_lt hf_lt'
      rw [this]
    have hfc : f + ((f ^^^ (0xFFFF : UInt32)) &&& (0xFFFF : UInt32)) = (0xFFFF : UInt32) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, hc_eq]
      have : f.toNat + (65535 - f.toNat) = 65535 := by omega
      rw [this]; rfl
    change ((rfc1071Fold (f + ((f ^^^ (0xFFFF : UInt32)) &&& (0xFFFF : UInt32))) ^^^ (0xFFFF : UInt32)) &&& (0xFFFF : UInt32)) = 0
    rw [hfc]
    decide

/-- RFC 1071 ones'-complement checksum symmetry: reordering 16-bit words preserves the
folded checksum (`UInt32` addition is commutative and associative). -/
theorem rfc1071_fold_word_swap_symmetric (acc w1 w2 : UInt32) :
    rfc1071Fold (acc + w1 + w2) = rfc1071Fold (acc + w2 + w1) := by
  have h : acc + w1 + w2 = acc + w2 + w1 := by
    apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_add]
    omega
  rw [h]

/-- RFC 768 UDP checksum non-zero invariant: `Packet.udpChecksum` NEVER returns `0`,
because `0` on the wire denotes "no checksum computed" (RFC 768 maps `0` to `0xFFFF`). -/
theorem packet_udpChecksum_nonzero (srcIp dstIp : UInt32) (srcPort dstPort : UInt16)
    (payload : ByteArray) :
    Net.Packet.udpChecksum srcIp dstIp srcPort dstPort payload ≠ 0 := by
  unfold Net.Packet.udpChecksum
  dsimp only [Id.run, pure, bind]
  split
  · decide
  · rename_i hne
    simpa [beq_iff_eq] using hne

/-- `Packet.buildUdpFrame` produces an exact `42 + payload.size` byte Ethernet II + IPv4 + UDP frame. -/
theorem packet_buildUdpFrame_size (srcMac dstMac : Net.Packet.MacAddr)
    (srcIp dstIp : UInt32) (srcPort dstPort ipId : UInt16) (payload : ByteArray) :
    (Net.Packet.buildUdpFrame srcMac dstMac srcIp dstIp srcPort dstPort ipId payload).size =
      42 + payload.size := by
  unfold Net.Packet.buildUdpFrame
  dsimp only [Id.run, pure, bind]
  have hempty : ∀ n, (ByteArray.emptyWithCapacity n).size = 0 := fun _ => rfl
  simp only [ByteArray.size_append, Net.Packet.pushBe16, Net.Packet.pushBe32,
             Net.Packet.MacAddr.pushTo, byteArray_size_setBang, ByteArray.size_push, hempty]

-- Helper: reading a byte from a chain of `pushBe16`/`pushBe32`/`MacAddr.pushTo`
private theorem pushBe16_size (b : ByteArray) (v : UInt16) :
    (Net.Packet.pushBe16 b v).size = b.size + 2 := by
  simp [Net.Packet.pushBe16, ByteArray.size_push]

private theorem pushBe32_size (b : ByteArray) (v : UInt32) :
    (Net.Packet.pushBe32 b v).size = b.size + 4 := by
  simp [Net.Packet.pushBe32, ByteArray.size_push]

private theorem getBang_pushBe16_lt {b : ByteArray} {v : UInt16} {i : Nat} (h : i < b.size) :
    (Net.Packet.pushBe16 b v)[i]! = b[i]! := by
  unfold Net.Packet.pushBe16
  rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
  exact byteArray_getBang_push_lt h

private theorem getBang_pushBe32_lt {b : ByteArray} {v : UInt32} {i : Nat} (h : i < b.size) :
    (Net.Packet.pushBe32 b v)[i]! = b[i]! := by
  unfold Net.Packet.pushBe32
  rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
  rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
  rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
  exact byteArray_getBang_push_lt h

private theorem getBang_macPushTo_lt {b : ByteArray} {m : Net.Packet.MacAddr} {i : Nat} (h : i < b.size) :
    (Net.Packet.MacAddr.pushTo b m)[i]! = b[i]! := by
  unfold Net.Packet.MacAddr.pushTo
  rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
  rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
  rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
  rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
  rw [byteArray_getBang_push_lt (by simp [ByteArray.size_push]; omega)]
  exact byteArray_getBang_push_lt h

private theorem be16_prefix_eq {a b : ByteArray} {off : Nat}
    (h0 : a[off]! = b[off]!) (h1 : a[off + 1]! = b[off + 1]!) :
    Net.Packet.be16 a off = Net.Packet.be16 b off := by
  simp [Net.Packet.be16, h0, h1]

private theorem be32_prefix_eq {a b : ByteArray} {off : Nat}
    (h0 : a[off]! = b[off]!) (h1 : a[off + 1]! = b[off + 1]!)
    (h2 : a[off + 2]! = b[off + 2]!) (h3 : a[off + 3]! = b[off + 3]!) :
    Net.Packet.be32 a off = Net.Packet.be32 b off := by
  simp [Net.Packet.be32, h0, h1, h2, h3]

private theorem macOfBytes_prefix_eq {a b : ByteArray} {off : Nat}
    (ha : off + 6 ≤ a.size) (hb : off + 6 ≤ b.size)
    (h0 : a[off]! = b[off]!) (h1 : a[off + 1]! = b[off + 1]!)
    (h2 : a[off + 2]! = b[off + 2]!) (h3 : a[off + 3]! = b[off + 3]!)
    (h4 : a[off + 4]! = b[off + 4]!) (h5 : a[off + 5]! = b[off + 5]!) :
    Net.Packet.MacAddr.ofBytes a off = Net.Packet.MacAddr.ofBytes b off := by
  simp [Net.Packet.MacAddr.ofBytes, ha, hb, h0, h1, h2, h3, h4, h5]

/-- Exact full Ethernet II + IPv4 + UDP serialize/deserialize round-trip:
for ALL MAC addresses, IPv4 addresses, UDP ports, IP IDs, and arbitrary payloads fitting
in a single IPv4 packet (`28 + payload.size < 65536`), `parseUdpFrame (buildUdpFrame ...) false`
recovers every header field and the exact payload byte-for-byte. -/
theorem packet_parseUdpFrame_buildUdpFrame_roundtrip
    (srcMac dstMac : Net.Packet.MacAddr) (srcIp dstIp : UInt32)
    (srcPort dstPort ipId : UInt16) (payload : ByteArray)
    (hfit : 28 + payload.size < 65536) :
    Net.Packet.parseUdpFrame
      (Net.Packet.buildUdpFrame srcMac dstMac srcIp dstIp srcPort dstPort ipId payload) false =
      some ⟨srcMac, dstMac, srcIp, dstIp, srcPort, dstPort, payload⟩ := by
  let totalIpLen : UInt16 := (Net.Packet.ipv4HeaderLen + Net.Packet.udpHeaderLen + payload.size).toUInt16
  let udpLen : UInt16 := (Net.Packet.udpHeaderLen + payload.size).toUInt16
  have hmain : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 fr : ByteArray)
      (ipCsum uCsum : UInt16),
      b0.size = 0 →
      b1 = Net.Packet.MacAddr.pushTo b0 dstMac →
      b2 = Net.Packet.MacAddr.pushTo b1 srcMac →
      b3 = Net.Packet.pushBe16 b2 Net.Packet.etherTypeIpv4 →
      b4 = b3.push 0x45 →
      b5 = b4.push 0x00 →
      b6 = Net.Packet.pushBe16 b5 totalIpLen →
      b7 = Net.Packet.pushBe16 b6 ipId →
      b8 = Net.Packet.pushBe16 b7 0x4000 →
      b9 = b8.push 64 →
      b10 = b9.push Net.Packet.ipProtoUdp →
      b11 = Net.Packet.pushBe16 b10 0 →
      b12 = Net.Packet.pushBe32 b11 srcIp →
      b13 = Net.Packet.pushBe32 b12 dstIp →
      b14 = b13.set! (b3.size + 10) (ipCsum >>> 8).toUInt8 →
      b15 = b14.set! (b3.size + 11) ipCsum.toUInt8 →
      b16 = Net.Packet.pushBe16 b15 srcPort →
      b17 = Net.Packet.pushBe16 b16 dstPort →
      b18 = Net.Packet.pushBe16 b17 udpLen →
      b19 = Net.Packet.pushBe16 b18 uCsum →
      fr = b19 ++ payload →
      Net.Packet.parseUdpFrame fr false =
        some ⟨srcMac, dstMac, srcIp, dstIp, srcPort, dstPort, payload⟩ := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 fr ipCsum uCsum
      s0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb19 hfr
    have s1 : b1.size = 6 := by rw [hb1, macAddr_pushTo_size, s0]
    have s2 : b2.size = 12 := by rw [hb2, macAddr_pushTo_size, s1]
    have s3 : b3.size = 14 := by rw [hb3, pushBe16_size, s2]
    have s4 : b4.size = 15 := by rw [hb4, ByteArray.size_push, s3]
    have s5 : b5.size = 16 := by rw [hb5, ByteArray.size_push, s4]
    have s6 : b6.size = 18 := by rw [hb6, pushBe16_size, s5]
    have s7 : b7.size = 20 := by rw [hb7, pushBe16_size, s6]
    have s8 : b8.size = 22 := by rw [hb8, pushBe16_size, s7]
    have s9 : b9.size = 23 := by rw [hb9, ByteArray.size_push, s8]
    have s10 : b10.size = 24 := by rw [hb10, ByteArray.size_push, s9]
    have s11 : b11.size = 26 := by rw [hb11, pushBe16_size, s10]
    have s12 : b12.size = 30 := by rw [hb12, pushBe32_size, s11]
    have s13 : b13.size = 34 := by rw [hb13, pushBe32_size, s12]
    have s14 : b14.size = 34 := by rw [hb14, byteArray_size_setBang, s13]
    have s15 : b15.size = 34 := by rw [hb15, byteArray_size_setBang, s14]
    have s16 : b16.size = 36 := by rw [hb16, pushBe16_size, s15]
    have s17 : b17.size = 38 := by rw [hb17, pushBe16_size, s16]
    have s18 : b18.size = 40 := by rw [hb18, pushBe16_size, s17]
    have s19 : b19.size = 42 := by rw [hb19, pushBe16_size, s18]
    have sfr : fr.size = 42 + payload.size := by rw [hfr, ByteArray.size_append, s19]
    have g_fr_19 {i : Nat} (hi : i < 42) : fr[i]! = b19[i]! := by
      rw [hfr]; exact byteArray_getBang_append_left (by omega)
    have g_19_18 {i : Nat} (hi : i < 40) : b19[i]! = b18[i]! := by
      rw [hb19]; exact getBang_pushBe16_lt (by omega)
    have g_18_17 {i : Nat} (hi : i < 38) : b18[i]! = b17[i]! := by
      rw [hb18]; exact getBang_pushBe16_lt (by omega)
    have g_17_16 {i : Nat} (hi : i < 36) : b17[i]! = b16[i]! := by
      rw [hb17]; exact getBang_pushBe16_lt (by omega)
    have g_16_15 {i : Nat} (hi : i < 34) : b16[i]! = b15[i]! := by
      rw [hb16]; exact getBang_pushBe16_lt (by omega)
    have g_15_13 {i : Nat} (hi : i < 34) (h24 : i ≠ 24) (h25 : i ≠ 25) : b15[i]! = b13[i]! := by
      have h15 : b15[i]! = b14[i]! := by rw [hb15]; exact byteArray_getBang_setBang_ne (by omega) (by omega)
      have h14 : b14[i]! = b13[i]! := by rw [hb14]; exact byteArray_getBang_setBang_ne (by omega) (by omega)
      rw [h15, h14]
    have g_fr_13 {i : Nat} (hi : i < 34) (h24 : i ≠ 24) (h25 : i ≠ 25) : fr[i]! = b13[i]! := by
      rw [g_fr_19 (by omega), g_19_18 (by omega), g_18_17 (by omega), g_17_16 (by omega),
          g_16_15 hi, g_15_13 hi h24 h25]
    have g_13_12 {i : Nat} (hi : i < 30) : b13[i]! = b12[i]! := by
      rw [hb13]; exact getBang_pushBe32_lt (by omega)
    have g_12_10 {i : Nat} (hi : i < 24) : b12[i]! = b10[i]! := by
      rw [hb12, getBang_pushBe32_lt (by omega), hb11, getBang_pushBe16_lt (by omega)]
    have g_10_8 {i : Nat} (hi : i < 22) : b10[i]! = b8[i]! := by
      rw [hb10, byteArray_getBang_push_lt (by omega), hb9, byteArray_getBang_push_lt (by omega)]
    have g_8_6 {i : Nat} (hi : i < 18) : b8[i]! = b6[i]! := by
      rw [hb8, getBang_pushBe16_lt (by omega), hb7, getBang_pushBe16_lt (by omega)]
    have g_6_4 {i : Nat} (hi : i < 15) : b6[i]! = b4[i]! := by
      rw [hb6, getBang_pushBe16_lt (by omega), hb5, byteArray_getBang_push_lt (by omega)]
    have g_4_3 {i : Nat} (hi : i < 14) : b4[i]! = b3[i]! := by
      rw [hb4]; exact byteArray_getBang_push_lt (by omega)
    have g_3_2 {i : Nat} (hi : i < 12) : b3[i]! = b2[i]! := by
      rw [hb3]; exact getBang_pushBe16_lt (by omega)
    have g_2_1 {i : Nat} (hi : i < 6) : b2[i]! = b1[i]! := by
      rw [hb2]; exact getBang_macPushTo_lt (by omega)
    have g_fr_3 {i : Nat} (hi : i < 14) : fr[i]! = b3[i]! := by
      rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega), g_12_10 (by omega),
          g_10_8 (by omega), g_8_6 (by omega), g_6_4 (by omega), g_4_3 hi]
    have hbe_eth : Net.Packet.be16 fr 12 = Net.Packet.etherTypeIpv4 := by
      rw [be16_prefix_eq (g_fr_3 (by omega)) (g_fr_3 (by omega)), hb3]
      simpa [s2] using packet_be16_pushBe16_roundtrip b2 Net.Packet.etherTypeIpv4
    have hvihl : fr[14]! = 0x45 := by
      rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega), g_12_10 (by omega),
          g_10_8 (by omega), g_8_6 (by omega), g_6_4 (by omega), hb4]
      simpa [s3] using byteArray_getBang_push_eq (b := b3) (x := 0x45)
    have hbe_tot : Net.Packet.be16 fr 16 = totalIpLen := by
      have h0 : fr[16]! = b6[16]! := by
        rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega), g_12_10 (by omega),
            g_10_8 (by omega), g_8_6 (by omega)]
      have h1 : fr[17]! = b6[17]! := by
        rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega), g_12_10 (by omega),
            g_10_8 (by omega), g_8_6 (by omega)]
      rw [be16_prefix_eq h0 h1, hb6]
      simpa [s5] using packet_be16_pushBe16_roundtrip b5 totalIpLen
    have hbe_frag : Net.Packet.be16 fr 20 = 0x4000 := by
      have h0 : fr[20]! = b8[20]! := by
        rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega), g_12_10 (by omega),
            g_10_8 (by omega)]
      have h1 : fr[21]! = b8[21]! := by
        rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega), g_12_10 (by omega),
            g_10_8 (by omega)]
      rw [be16_prefix_eq h0 h1, hb8]
      simpa [s7] using packet_be16_pushBe16_roundtrip b7 0x4000
    have hproto : fr[23]! = Net.Packet.ipProtoUdp := by
      rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega), g_12_10 (by omega), hb10]
      simpa [s9] using byteArray_getBang_push_eq (b := b9) (x := Net.Packet.ipProtoUdp)
    have hbe_srcIp : Net.Packet.be32 fr 26 = srcIp := by
      have h0 : fr[26]! = b12[26]! := by rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega)]
      have h1 : fr[27]! = b12[27]! := by rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega)]
      have h2 : fr[28]! = b12[28]! := by rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega)]
      have h3 : fr[29]! = b12[29]! := by rw [g_fr_13 (by omega) (by omega) (by omega), g_13_12 (by omega)]
      rw [be32_prefix_eq h0 h1 h2 h3, hb12]
      simpa [s11] using packet_be32_pushBe32_roundtrip b11 srcIp
    have hbe_dstIp : Net.Packet.be32 fr 30 = dstIp := by
      rw [be32_prefix_eq (g_fr_13 (by omega) (by omega) (by omega))
                         (g_fr_13 (by omega) (by omega) (by omega))
                         (g_fr_13 (by omega) (by omega) (by omega))
                         (g_fr_13 (by omega) (by omega) (by omega)), hb13]
      simpa [s12] using packet_be32_pushBe32_roundtrip b12 dstIp
    have hbe_srcPort : Net.Packet.be16 fr 34 = srcPort := by
      have h0 : fr[34]! = b16[34]! := by
        rw [g_fr_19 (by omega), g_19_18 (by omega), g_18_17 (by omega), g_17_16 (by omega)]
      have h1 : fr[35]! = b16[35]! := by
        rw [g_fr_19 (by omega), g_19_18 (by omega), g_18_17 (by omega), g_17_16 (by omega)]
      rw [be16_prefix_eq h0 h1, hb16]
      simpa [s15] using packet_be16_pushBe16_roundtrip b15 srcPort
    have hbe_dstPort : Net.Packet.be16 fr 36 = dstPort := by
      have h0 : fr[36]! = b17[36]! := by
        rw [g_fr_19 (by omega), g_19_18 (by omega), g_18_17 (by omega)]
      have h1 : fr[37]! = b17[37]! := by
        rw [g_fr_19 (by omega), g_19_18 (by omega), g_18_17 (by omega)]
      rw [be16_prefix_eq h0 h1, hb17]
      simpa [s16] using packet_be16_pushBe16_roundtrip b16 dstPort
    have hbe_udpLen : Net.Packet.be16 fr 38 = udpLen := by
      have h0 : fr[38]! = b18[38]! := by rw [g_fr_19 (by omega), g_19_18 (by omega)]
      have h1 : fr[39]! = b18[39]! := by rw [g_fr_19 (by omega), g_19_18 (by omega)]
      rw [be16_prefix_eq h0 h1, hb18]
      simpa [s17] using packet_be16_pushBe16_roundtrip b17 udpLen
    have hmac_dst : Net.Packet.MacAddr.ofBytes fr 0 = dstMac := by
      have gp (k : Nat) (hk : k < 6) : fr[k]! = b1[k]! := by
        rw [g_fr_3 (by omega), g_3_2 (by omega), g_2_1 hk]
      rw [macOfBytes_prefix_eq (by omega) (by omega)
            (gp 0 (by omega)) (gp 1 (by omega)) (gp 2 (by omega))
            (gp 3 (by omega)) (gp 4 (by omega)) (gp 5 (by omega)), hb1]
      simpa [s0] using macAddr_ofBytes_pushTo_roundtrip b0 dstMac
    have hmac_src : Net.Packet.MacAddr.ofBytes fr 6 = srcMac := by
      have gp (k : Nat) (hk : k < 12) : fr[k]! = b2[k]! := by
        rw [g_fr_3 (by omega), g_3_2 hk]
      rw [macOfBytes_prefix_eq (by omega) (by omega)
            (gp 6 (by omega)) (gp 7 (by omega)) (gp 8 (by omega))
            (gp 9 (by omega)) (gp 10 (by omega)) (gp 11 (by omega)), hb2]
      simpa [s1] using macAddr_ofBytes_pushTo_roundtrip b1 srcMac
    have htot_nat : totalIpLen.toNat = 28 + payload.size := by
      simp only [totalIpLen, Net.Packet.ipv4HeaderLen, Net.Packet.udpHeaderLen, Nat.toUInt16]
      exact Nat.mod_eq_of_lt (by omega)
    have hudp_nat : udpLen.toNat = 8 + payload.size := by
      simp only [udpLen, Net.Packet.udpHeaderLen, Nat.toUInt16]
      exact Nat.mod_eq_of_lt (by omega)
    have hextract : fr.extract 42 (42 + payload.size) = payload := by
      rw [hfr]; simpa [s19] using byteArray_extract_append_exact b19 payload
    have hv4 : ((0x45 : UInt8) >>> 4) = 4 := by decide
    have hihl : ((0x45 : UInt8) &&& 0x0F).toNat * 4 = 20 := by decide
    have hfrag0 : ((0x4000 : UInt16) &&& 0x3FFF) = 0 := by decide
    unfold Net.Packet.parseUdpFrame
    dsimp only [Id.run, pure, bind]
    simp only [sfr, Net.Packet.minUdpFrameLen, Net.Packet.ethHeaderLen, Net.Packet.ipv4HeaderLen,
               Net.Packet.udpHeaderLen, hbe_eth, hvihl, hv4, hihl, hbe_tot, htot_nat, hbe_frag,
               hfrag0, hproto, hbe_srcIp, hbe_dstIp, hmac_dst, hmac_src]
    have h14_20 : 14 + 20 = 34 := rfl
    have h34_2 : 34 + 2 = 36 := rfl
    have h34_4 : 34 + 4 = 38 := rfl
    have h34_8 : 34 + 8 = 42 := rfl
    simp only [h14_20, h34_2, h34_4, h34_8, hbe_srcPort, hbe_dstPort, hbe_udpLen, hudp_nat]
    have h34_end : 34 + (8 + payload.size) = 42 + payload.size := by omega
    rw [h34_end, hextract]
    have h42 : ¬(42 + payload.size < 42) := by omega
    have h28 : ¬(28 + payload.size < 28) := by omega
    have h42_gt : ¬(14 + (28 + payload.size) > 42 + payload.size) := by omega
    have h8 : ¬(8 + payload.size < 8) := by omega
    have h_gt2 : ¬(42 + payload.size > 14 + (28 + payload.size)) := by omega
    simp [h42, h28, h42_gt, h8, h_gt2]
  exact hmain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `Packet.parseUdpFrame` rejects frames shorter than `minUdpFrameLen` (42 bytes). -/
theorem packet_parseUdpFrame_short_none (frame : ByteArray) (v : Bool)
    (h : frame.size < Net.Packet.minUdpFrameLen) :
    Net.Packet.parseUdpFrame frame v = none := by
  unfold Net.Packet.parseUdpFrame
  dsimp only [Id.run, pure, bind]
  simp only [h, ↓reduceIte]

/-- `Packet.parseUdpFrame` rejects frames whose EtherType is not IPv4 (`0x0800`). -/
theorem packet_parseUdpFrame_rejects_non_ipv4 (frame : ByteArray) (v : Bool)
    (h : Net.Packet.be16 frame 12 ≠ Net.Packet.etherTypeIpv4) :
    Net.Packet.parseUdpFrame frame v = none := by
  unfold Net.Packet.parseUdpFrame
  dsimp only [Id.run, pure, bind]
  by_cases hsz : frame.size < Net.Packet.minUdpFrameLen
  · simp only [hsz, ↓reduceIte]
  · have hb : (Net.Packet.be16 frame 12 != Net.Packet.etherTypeIpv4) = true := by simp [h]
    simp only [hsz, ↓reduceIte, hb]

/-- `Packet.parseUdpFrame` rejects fragmented IPv4 packets (MF bit or non-zero fragment offset). -/
theorem packet_parseUdpFrame_rejects_fragmented (frame : ByteArray) (v : Bool)
    (h : (Net.Packet.be16 frame 20 &&& 0x3FFF) ≠ 0) :
    Net.Packet.parseUdpFrame frame v = none := by
  unfold Net.Packet.parseUdpFrame
  dsimp only [Id.run, pure, bind]
  have hb : ((Net.Packet.be16 frame 20 &&& 0x3FFF) != 0) = true := by simp [h]
  by_cases h1 : frame.size < Net.Packet.minUdpFrameLen
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (Net.Packet.be16 frame 12 != Net.Packet.etherTypeIpv4) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2]
      by_cases h3 : ((frame[14]! >>> 4) != 4) = true
      · simp only [h3, ↓reduceIte]; rfl
      · simp only [h3]
        by_cases h4 : (((frame[14]! &&& 0x0F).toNat * 4 < Net.Packet.ipv4HeaderLen) ||
            (Net.Packet.ethHeaderLen + (frame[14]! &&& 0x0F).toNat * 4 + Net.Packet.udpHeaderLen > frame.size)) = true
        · simp only [h4, ↓reduceIte]; rfl
        · simp only [h4]
          by_cases h5 : (((Net.Packet.be16 frame 16).toNat < (frame[14]! &&& 0x0F).toNat * 4 + Net.Packet.udpHeaderLen) ||
              (Net.Packet.ethHeaderLen + (Net.Packet.be16 frame 16).toNat > frame.size)) = true
          · simp only [h5, ↓reduceIte]; rfl
          · simp only [h5, hb, ↓reduceIte]; rfl

/-- `Packet.parseArpFrame` rejects frames shorter than `minArpFrameLen` (42 bytes). -/
theorem packet_parseArpFrame_short_none (frame : ByteArray)
    (h : frame.size < Net.Packet.minArpFrameLen) :
    Net.Packet.parseArpFrame frame = none := by
  unfold Net.Packet.parseArpFrame
  dsimp only [Id.run, pure, bind]
  simp only [h, ↓reduceIte]

/-- Exact Ethernet II + ARP serialize/deserialize round-trip for ALL sender/target MACs and IPs
and any ARP opcode `oper` (`1` = request, `2` = reply). -/
theorem packet_parseArpFrame_roundtrip (oper : UInt16)
    (senderMac targetMac : Net.Packet.MacAddr) (senderIp targetIp : UInt32) :
    let b0 := ByteArray.empty
    let b1 := Net.Packet.MacAddr.pushTo b0 targetMac
    let b2 := Net.Packet.MacAddr.pushTo b1 senderMac
    let b3 := Net.Packet.pushBe16 b2 Net.Packet.etherTypeArp
    let b4 := Net.Packet.pushBe16 b3 1
    let b5 := Net.Packet.pushBe16 b4 Net.Packet.etherTypeIpv4
    let b6 := (b5.push 6).push 4
    let b7 := Net.Packet.pushBe16 b6 oper
    let b8 := Net.Packet.MacAddr.pushTo b7 senderMac
    let b9 := Net.Packet.pushBe32 b8 senderIp
    let b10 := Net.Packet.MacAddr.pushTo b9 targetMac
    let frame := Net.Packet.pushBe32 b10 targetIp
    Net.Packet.parseArpFrame frame = some ⟨oper, senderMac, senderIp, targetMac, targetIp⟩ := by
  have hmain : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 frame : ByteArray),
      b0.size = 0 →
      b1 = Net.Packet.MacAddr.pushTo b0 targetMac →
      b2 = Net.Packet.MacAddr.pushTo b1 senderMac →
      b3 = Net.Packet.pushBe16 b2 Net.Packet.etherTypeArp →
      b4 = Net.Packet.pushBe16 b3 1 →
      b5 = Net.Packet.pushBe16 b4 Net.Packet.etherTypeIpv4 →
      b6 = (b5.push 6).push 4 →
      b7 = Net.Packet.pushBe16 b6 oper →
      b8 = Net.Packet.MacAddr.pushTo b7 senderMac →
      b9 = Net.Packet.pushBe32 b8 senderIp →
      b10 = Net.Packet.MacAddr.pushTo b9 targetMac →
      frame = Net.Packet.pushBe32 b10 targetIp →
      Net.Packet.parseArpFrame frame = some ⟨oper, senderMac, senderIp, targetMac, targetIp⟩ := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 frame
      s0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hfr
    have s1 : b1.size = 6 := by rw [hb1, macAddr_pushTo_size, s0]
    have s2 : b2.size = 12 := by rw [hb2, macAddr_pushTo_size, s1]
    have s3 : b3.size = 14 := by rw [hb3, pushBe16_size, s2]
    have s4 : b4.size = 16 := by rw [hb4, pushBe16_size, s3]
    have s5 : b5.size = 18 := by rw [hb5, pushBe16_size, s4]
    have s6 : b6.size = 20 := by rw [hb6, ByteArray.size_push, ByteArray.size_push, s5]
    have s7 : b7.size = 22 := by rw [hb7, pushBe16_size, s6]
    have s8 : b8.size = 28 := by rw [hb8, macAddr_pushTo_size, s7]
    have s9 : b9.size = 32 := by rw [hb9, pushBe32_size, s8]
    have s10 : b10.size = 38 := by rw [hb10, macAddr_pushTo_size, s9]
    have sfr : frame.size = 42 := by rw [hfr, pushBe32_size, s10]
    have g_f_10 {i : Nat} (hi : i < 38) : frame[i]! = b10[i]! := by
      rw [hfr]; exact getBang_pushBe32_lt (by omega)
    have g_10_9 {i : Nat} (hi : i < 32) : b10[i]! = b9[i]! := by
      rw [hb10]; exact getBang_macPushTo_lt (by omega)
    have g_9_8 {i : Nat} (hi : i < 28) : b9[i]! = b8[i]! := by
      rw [hb9]; exact getBang_pushBe32_lt (by omega)
    have g_8_7 {i : Nat} (hi : i < 22) : b8[i]! = b7[i]! := by
      rw [hb8]; exact getBang_macPushTo_lt (by omega)
    have g_7_6 {i : Nat} (hi : i < 20) : b7[i]! = b6[i]! := by
      rw [hb7]; exact getBang_pushBe16_lt (by omega)
    have g_6_5 {i : Nat} (hi : i < 18) : b6[i]! = b5[i]! := by
      rw [hb6, byteArray_getBang_push_lt (by rw [ByteArray.size_push]; omega),
          byteArray_getBang_push_lt (by omega)]
    have g_5_4 {i : Nat} (hi : i < 16) : b5[i]! = b4[i]! := by
      rw [hb5]; exact getBang_pushBe16_lt (by omega)
    have g_4_3 {i : Nat} (hi : i < 14) : b4[i]! = b3[i]! := by
      rw [hb4]; exact getBang_pushBe16_lt (by omega)
    have g_f_7 {i : Nat} (hi : i < 22) : frame[i]! = b7[i]! := by
      rw [g_f_10 (by omega), g_10_9 (by omega), g_9_8 (by omega), g_8_7 hi]
    have g_f_5 {i : Nat} (hi : i < 18) : frame[i]! = b5[i]! := by
      rw [g_f_7 (by omega), g_7_6 (by omega), g_6_5 hi]
    have hbe_arp : Net.Packet.be16 frame 12 = Net.Packet.etherTypeArp := by
      have p (k : Nat) (hk : k < 14) : frame[k]! = b3[k]! := by
        rw [g_f_5 (by omega), g_5_4 (by omega), g_4_3 hk]
      rw [be16_prefix_eq (p 12 (by omega)) (p 13 (by omega)), hb3]
      simpa [s2] using packet_be16_pushBe16_roundtrip b2 Net.Packet.etherTypeArp
    have hbe_htype : Net.Packet.be16 frame 14 = 1 := by
      have p (k : Nat) (hk : k < 16) : frame[k]! = b4[k]! := by rw [g_f_5 (by omega), g_5_4 hk]
      rw [be16_prefix_eq (p 14 (by omega)) (p 15 (by omega)), hb4]
      simpa [s3] using packet_be16_pushBe16_roundtrip b3 1
    have hbe_ptype : Net.Packet.be16 frame 16 = Net.Packet.etherTypeIpv4 := by
      rw [be16_prefix_eq (g_f_5 (by omega)) (g_f_5 (by omega)), hb5]
      simpa [s4] using packet_be16_pushBe16_roundtrip b4 Net.Packet.etherTypeIpv4
    have h18 : frame[18]! = 6 := by
      rw [g_f_7 (by omega), g_7_6 (by omega), hb6]
      rw [byteArray_getBang_push_lt (by rw [ByteArray.size_push]; omega)]
      simpa [s5] using byteArray_getBang_push_eq (b := b5) (x := 6)
    have h19 : frame[19]! = 4 := by
      rw [g_f_7 (by omega), g_7_6 (by omega), hb6]
      have : (b5.push 6).size = 19 := by rw [ByteArray.size_push, s5]
      simpa [this] using byteArray_getBang_push_eq (b := b5.push 6) (x := 4)
    have hbe_oper : Net.Packet.be16 frame 20 = oper := by
      rw [be16_prefix_eq (g_f_7 (by omega)) (g_f_7 (by omega)), hb7]
      simpa [s6] using packet_be16_pushBe16_roundtrip b6 oper
    have hmac_s : Net.Packet.MacAddr.ofBytes frame 22 = senderMac := by
      have p (k : Nat) (hk : k < 28) : frame[k]! = b8[k]! := by
        rw [g_f_10 (by omega), g_10_9 (by omega), g_9_8 hk]
      rw [macOfBytes_prefix_eq (by omega) (by omega)
            (p 22 (by omega)) (p 23 (by omega)) (p 24 (by omega))
            (p 25 (by omega)) (p 26 (by omega)) (p 27 (by omega)), hb8]
      simpa [s7] using macAddr_ofBytes_pushTo_roundtrip b7 senderMac
    have hbe_sip : Net.Packet.be32 frame 28 = senderIp := by
      have p (k : Nat) (hk : k < 32) : frame[k]! = b9[k]! := by rw [g_f_10 (by omega), g_10_9 hk]
      rw [be32_prefix_eq (p 28 (by omega)) (p 29 (by omega)) (p 30 (by omega)) (p 31 (by omega)), hb9]
      simpa [s8] using packet_be32_pushBe32_roundtrip b8 senderIp
    have hmac_t : Net.Packet.MacAddr.ofBytes frame 32 = targetMac := by
      rw [macOfBytes_prefix_eq (by omega) (by omega)
            (g_f_10 (by omega)) (g_f_10 (by omega)) (g_f_10 (by omega))
            (g_f_10 (by omega)) (g_f_10 (by omega)) (g_f_10 (by omega)), hb10]
      simpa [s9] using macAddr_ofBytes_pushTo_roundtrip b9 targetMac
    have hbe_tip : Net.Packet.be32 frame 38 = targetIp := by
      rw [hfr]; simpa [s10] using packet_be32_pushBe32_roundtrip b10 targetIp
    unfold Net.Packet.parseArpFrame
    dsimp only [Id.run, pure, bind]
    simp only [sfr, Net.Packet.minArpFrameLen, hbe_arp, hbe_htype, hbe_ptype, h18, h19,
               hbe_oper, hmac_s, hbe_sip, hmac_t, hbe_tip]
    simp
  exact hmain _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Proofs.Net.IpDnsPacket
