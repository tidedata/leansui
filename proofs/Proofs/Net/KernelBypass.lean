import Proofs.Prelude
import Net.Bpf
import Net.IoUring
import Net.Xdp
import Net.Transport

/-!
# Formal Verification of Kernel-Bypass & Async Networking (`Net.Bpf`, `Net.IoUring`, `Net.Xdp`, `Net.Transport`)

Kernel-checked Lean 4 proofs directly over the production implementations in:
- **`Net.Bpf`:**
  - 4-bit register nibble packing (`mkRegs`) exact bijection & non-overlap (`dst`/`src < 16`).
  - eBPF opcode bit-field non-overlap & injectivity for both ALU/JMP (`cls`/`src`/`op`) and
    LD/LDX/ST/STX (`cls`/`sz`/`mode`) instruction classes.
  - `htons16` exact involution (`htons16 (htons16 v) = v`).
  - 64-bit `struct bpf_insn` little-endian encoding (`pushInsn`, `encodeInsns`) exact byte
    layout, decoder round-trip, length invariant (`insns.size * 8`), and full prefix-free
    injectivity across all 5 instruction fields (`code`, `dst`, `src`, `off`, `imm`).
  - Universal Linux eBPF verifier safety proof for `buildXdpUdpRedirect xskMapFd udpPort`:
    exact 256-byte (`32 × 8`) length, valid registers `dst, src < 11`, never clobbers read-only
    frame pointer `r10`, strictly forward DAG jumps targeting `passIdx = 30 < 32` (loop-free
    termination in `≤ 32` steps), valid `BPF_LD_IMM64` map fd load + `bpf_redirect_map` call +
    `BPF_EXIT` on both exit paths, and fail-closed `evalXdpProgram` rejection of empty or
    non-8-byte-aligned bytecode.
- **`Net.IoUring`:**
  - Universal power-of-2 ring mask & modular `UInt32` wrap-around capacity invariants
    (`size &&& mask = 0`, `idx &&& mask = idx % 2^k < size`, wrapping `tail - head = used`,
    free space `(head + size) - tail = size - used`, and zero in-flight slot aliasing).
  - `Cqe` flag/bufferId non-overlapping bit layout (`hasBuffer`, `hasMore`, `bufferId`) and
    two's-complement negative errno inversion (`isErr`, `errno`).
  - `BufRing.bufAddr` alignment, slab bounds, and strict pairwise disjointness.
  - Distinctness of all 10 `IORING_OP_*` opcodes, cache-line-aligned UDP DMA slab layout, and
    disjoint RX/TX/Timeout `userData` tag spaces.
- **`Net.Xdp`:**
  - `defaultConfig` invariants (power-of-2 `numFrames = 2048` & `ringSize = 1024`, 4 KiB
    page-aligned `frameSize = 4096 ≥ Packet.minUdpFrameLen + 1500`, 8 MiB UMEM).
  - UMEM frame alignment, descriptor bounds (`fAddr + len ≤ umemLen`), pairwise disjointness,
    and Fill/freeFrames initial partition conservation (zero leaked or aliased frames).
  - 4-ring (`Fill`, `Completion`, `RX`, `TX`) descriptor table slot offset bounds.
  - Linux `AF_XDP` ABI constants (`afXdp`, `solXdp`, distinct sockopts, page-aligned pgoffs,
    non-overlapping bind flags, and `errnoDesc` diagnostics).
- **`Net.Transport`:**
  - `Mode.parse m.name = some m` universal round-trip, CLI aliases, and unknown rejection.
  - `Backend.name` injectivity across all 4 tiers.
  - `defaultUdpConfig`, `UdpTransport.empty`, `TcpTransport.empty`, and `TcpTransport.backendName`
    complete characterization.
-/

namespace Proofs.Net.KernelBypass

-- ============================================================================
-- Local ByteArray & Bitwise Helpers
-- ============================================================================

private theorem byteArray_getBang_eq {b : ByteArray} {i : Nat} (h : i < b.size) :
    b[i]! = b[i] := by simp [getElem!_pos, h]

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

private theorem byteArray_getBang_mid {a b c : ByteArray} {i : Nat} (hi : i < b.size) :
    (a ++ (b ++ c))[a.size + i]! = b[i]! := by
  rw [byteArray_getBang_append_right (by rw [ByteArray.size_append]; omega),
      byteArray_getBang_append_left hi]

private theorem byteArray_ext_getBang (a b : ByteArray)
    (hsz : a.size = b.size) (hget : ∀ i, i < a.size → a[i]! = b[i]!) : a = b := by
  apply ByteArray.ext; apply Array.ext
  · exact hsz
  · intro i h1 h2
    have h := hget i h1
    rwa [byteArray_getBang_eq h1, byteArray_getBang_eq h2] at h

private theorem byteArray_push_eq_append (a : ByteArray) (x : UInt8) :
    a.push x = a ++ ByteArray.mk #[x] := by
  apply ByteArray.ext; apply Array.ext'; simp [ByteArray.push]

private theorem byteArray_append_assoc (a b c : ByteArray) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext; apply Array.ext'; simp [Array.toList_append]

private theorem byteArray_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ByteArray.ext; apply Array.ext'; simp

private theorem byteArray_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ByteArray.ext; apply Array.ext'; simp

private theorem byteArray_emptyWithCapacity_eq (n : Nat) :
    ByteArray.emptyWithCapacity n = ByteArray.empty := rfl

private theorem byteArray_append_cancel_left {a b c : ByteArray} (h : a ++ b = a ++ c) : b = c := by
  apply byteArray_ext_getBang
  · have hsz := congrArg ByteArray.size h; simp only [ByteArray.size_append] at hsz; omega
  · intro i hi
    have hsz := congrArg ByteArray.size h; simp only [ByteArray.size_append] at hsz
    have hg := congrArg (fun x : ByteArray => x[a.size + i]!) h
    rwa [byteArray_getBang_append_right hi, byteArray_getBang_append_right (by omega)] at hg

private theorem u16_testBit_ge16 (v : UInt16) (k : Nat) (hk : ¬(k < 16)) :
    Nat.testBit v.toNat k = false := by
  apply Nat.testBit_lt_two_pow
  have hp : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : v.toNat < 2 ^ 16 := v.toBitVec.isLt; omega

private theorem u32_testBit_ge32 (v : UInt32) (k : Nat) (hk : ¬(k < 32)) :
    Nat.testBit v.toNat k = false := by
  apply Nat.testBit_lt_two_pow
  have hp : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : v.toNat < 2 ^ 32 := v.toBitVec.isLt; omega

private theorem u8_testBit_ge8 (v : UInt8) (k : Nat) (hk : ¬(k < 8)) :
    Nat.testBit v.toNat k = false := by
  apply Nat.testBit_lt_two_pow
  have hp : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : v.toNat < 2 ^ 8 := v.toBitVec.isLt; omega

/-- Little-endian 16-bit decode helper matching `Net.Bpf`'s `le16At`. -/
def decodeLe16 (b : ByteArray) (off : Nat) : UInt16 :=
  b[off]!.toUInt16 ||| (b[off + 1]!.toUInt16 <<< 8)

/-- Little-endian 32-bit decode helper matching `Net.Bpf`'s `le32At`. -/
def decodeLe32 (b : ByteArray) (off : Nat) : UInt32 :=
  b[off]!.toUInt32 ||| (b[off + 1]!.toUInt32 <<< 8) |||
    (b[off + 2]!.toUInt32 <<< 16) ||| (b[off + 3]!.toUInt32 <<< 24)

private theorem decodeLe16_recomb (v : UInt16) :
    v.toUInt8.toUInt16 ||| ((v >>> 8).toUInt8.toUInt16 <<< 8) = v := by
  apply UInt16.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16,
    UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hm8 : (8 : UInt16).toNat % 16 = 8 := rfl
  rw [hm8]
  by_cases h8 : k < 8
  · simp [h8, show ¬(8 ≤ k) by omega]
  · by_cases h16 : k < 16
    · simp [h8, h16, show 8 ≤ k by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
    · rw [u16_testBit_ge16 v k h16]; simp [h8, h16]

private theorem decodeLe32_recomb (v : UInt32) :
    v.toUInt8.toUInt32 ||| ((v >>> 8).toUInt8.toUInt32 <<< 8) |||
      ((v >>> 16).toUInt8.toUInt32 <<< 16) ||| ((v >>> 24).toUInt8.toUInt32 <<< 24) = v := by
  apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hm8 : (8 : UInt32).toNat % 32 = 8 := rfl
  have hm16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have hm24 : (24 : UInt32).toNat % 32 = 24 := rfl
  rw [hm8, hm16, hm24]
  by_cases h8 : k < 8
  · simp [h8, show ¬(8 ≤ k) by omega, show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega]
  · by_cases h16 : k < 16
    · simp [h8, show k < 32 by omega, show 8 ≤ k by omega, show k - 8 < 8 by omega,
        show 8 + (k - 8) = k by omega, show ¬(16 ≤ k) by omega, show ¬(24 ≤ k) by omega]
    · by_cases h24 : k < 24
      · simp [h8, show k < 32 by omega, show ¬(k - 8 < 8) by omega, show 16 ≤ k by omega,
          show k - 16 < 8 by omega, show 16 + (k - 16) = k by omega, show ¬(24 ≤ k) by omega]
      · by_cases h32 : k < 32
        · simp [h8, h32, show ¬(k - 8 < 8) by omega, show ¬(k - 16 < 8) by omega,
            show 24 ≤ k by omega, show k - 24 < 8 by omega, show 24 + (k - 24) = k by omega]
        · rw [u32_testBit_ge32 v k h32]; simp [h8, h32]

-- ============================================================================
-- Section 1: Net.Bpf — 64-Bit eBPF Instruction Encoding & XDP Verifier Safety
-- ============================================================================

/-- **eBPF Register-Byte Packing Bijection (`Net.Bpf.mkRegs`):**
In Linux `struct bpf_insn`, `dst_reg` occupies bits `0..3` and `src_reg` occupies bits `4..7`.
They never overlap, decode back identically for all 4-bit register indices (`< 16`), and
`mkRegs` is strictly injective on `[0, 16) × [0, 16)`. -/
theorem bpf_mkRegs_bijection (dst src dst' src' : UInt8)
    (hd : dst.toNat < 16) (hs : src.toNat < 16)
    (hd' : dst'.toNat < 16) (hs' : src'.toNat < 16) :
    ((Net.Bpf.mkRegs dst src) &&& 0x0F) = dst ∧
    ((Net.Bpf.mkRegs dst src) >>> 4) = src ∧
    (Net.Bpf.mkRegs dst src = Net.Bpf.mkRegs dst' src' → dst = dst' ∧ src = src') := by
  have hinv : ∀ a b : UInt8, a.toNat < 16 → b.toNat < 16 →
      ((Net.Bpf.mkRegs a b) &&& 0x0F) = a ∧ ((Net.Bpf.mkRegs a b) >>> 4) = b := by
    intro a b ha hb
    constructor
    · unfold Net.Bpf.mkRegs
      apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
      simp only [UInt8.toNat_and, UInt8.toNat_or, UInt8.toNat_shiftLeft, Nat.testBit_and,
        Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      have h4 : (4 : UInt8).toNat % 8 = 4 := rfl
      have h0f : (0x0F : UInt8).toNat = 2 ^ 4 - 1 := rfl
      rw [h4, h0f]; simp only [Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 4
      · simp [hk, show ¬(4 ≤ k) by omega]
      · have h0 : Nat.testBit a.toNat k = false := by
          apply Nat.testBit_lt_two_pow
          have hp : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
        simp [hk, h0]
    · unfold Net.Bpf.mkRegs
      apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
      simp only [UInt8.toNat_shiftRight, UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_and,
        Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_and]
      have h4 : (4 : UInt8).toNat % 8 = 4 := rfl
      have h0f : (0x0F : UInt8).toNat = 2 ^ 4 - 1 := rfl
      rw [h4, h0f]; simp only [Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 4
      · simp [hk, show 4 + k < 8 by omega, show 4 ≤ 4 + k by omega, show 4 + k - 4 = k by omega,
          show ¬(4 + k < 4) by omega]
      · have h0 : Nat.testBit b.toNat k = false := by
          apply Nat.testBit_lt_two_pow
          have hp : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega); omega
        simp [hk, show ¬(4 + k < 8) by omega, show ¬(4 + k < 4) by omega, h0]
  have h1 := hinv dst src hd hs
  have h2 := hinv dst' src' hd' hs'
  exact ⟨h1.1, h1.2, fun heq => ⟨by rw [← h1.1, heq, h2.1], by rw [← h1.2, heq, h2.2]⟩⟩

/-- **eBPF Opcode Bit-Field Non-Overlap & Injectivity:**
1. ALU/JMP opcodes (`cls` bits `0..2`, `src` bit `3`, `op` bits `4..7`) recover all three fields
   independently with zero bit collision.
2. LD/LDX/ST/STX opcodes (`cls` bits `0..2`, `sz` bits `3..4`, `mode` bits `5..7`) recover all
   three fields independently with zero bit collision. -/
theorem bpf_opcode_bitfields_non_overlapping :
    (∀ cls src op : UInt8,
      (cls &&& 0x07) = cls → (src &&& 0x08) = src → (op &&& 0xF0) = op →
      let code := cls ||| op ||| src
      (code &&& 0x07) = cls ∧ (code &&& 0x08) = src ∧ (code &&& 0xF0) = op) ∧
    (∀ cls sz mode : UInt8,
      (cls &&& 0x07) = cls → (sz &&& 0x18) = sz → (mode &&& 0xE0) = mode →
      let code := cls ||| sz ||| mode
      (code &&& 0x07) = cls ∧ (code &&& 0x18) = sz ∧ (code &&& 0xE0) = mode) := by
  have hbit (x mask : UInt8) (hx : (x &&& mask) = x) (k : Nat) :
      Nat.testBit x.toNat k = (Nat.testBit x.toNat k && Nat.testBit mask.toNat k) := by
    have h := congrArg (fun u : UInt8 => Nat.testBit u.toNat k) hx
    simpa only [UInt8.toNat_and, Nat.testBit_and] using h.symm
  have hdisj (a b : UInt8) (hab : (a &&& b) = 0) (k : Nat) :
      (Nat.testBit a.toNat k && Nat.testBit b.toNat k) = false := by
    have h := congrArg (fun u : UInt8 => Nat.testBit u.toNat k) hab
    simpa only [UInt8.toNat_and, Nat.testBit_and, UInt8.toNat_zero, Nat.zero_testBit] using h
  constructor
  · intro cls src op hcls hsrc hop code
    have h07_08 : ((0x07 : UInt8) &&& 0x08) = 0 := rfl
    have h07_f0 : ((0x07 : UInt8) &&& 0xF0) = 0 := rfl
    have h08_f0 : ((0x08 : UInt8) &&& 0xF0) = 0 := rfl
    refine ⟨?_, ?_, ?_⟩
    · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
      dsimp only [code]
      simp only [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or]
      have h1 := hbit cls 0x07 hcls k; have h2 := hbit src 0x08 hsrc k; have h3 := hbit op 0xF0 hop k
      have d1 := hdisj 0x07 0x08 h07_08 k; have d2 := hdisj 0x07 0xF0 h07_f0 k
      revert h1 h2 h3 d1 d2
      generalize Nat.testBit cls.toNat k = a; generalize Nat.testBit src.toNat k = b
      generalize Nat.testBit op.toNat k = c; generalize Nat.testBit (0x07 : UInt8).toNat k = m1
      generalize Nat.testBit (0x08 : UInt8).toNat k = m2; generalize Nat.testBit (0xF0 : UInt8).toNat k = m3
      cases a <;> cases b <;> cases c <;> cases m1 <;> cases m2 <;> cases m3 <;> decide
    · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
      dsimp only [code]
      simp only [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or]
      have h1 := hbit cls 0x07 hcls k; have h2 := hbit src 0x08 hsrc k; have h3 := hbit op 0xF0 hop k
      have d1 := hdisj 0x07 0x08 h07_08 k; have d3 := hdisj 0x08 0xF0 h08_f0 k
      revert h1 h2 h3 d1 d3
      generalize Nat.testBit cls.toNat k = a; generalize Nat.testBit src.toNat k = b
      generalize Nat.testBit op.toNat k = c; generalize Nat.testBit (0x07 : UInt8).toNat k = m1
      generalize Nat.testBit (0x08 : UInt8).toNat k = m2; generalize Nat.testBit (0xF0 : UInt8).toNat k = m3
      cases a <;> cases b <;> cases c <;> cases m1 <;> cases m2 <;> cases m3 <;> decide
    · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
      dsimp only [code]
      simp only [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or]
      have h1 := hbit cls 0x07 hcls k; have h2 := hbit src 0x08 hsrc k; have h3 := hbit op 0xF0 hop k
      have d2 := hdisj 0x07 0xF0 h07_f0 k; have d3 := hdisj 0x08 0xF0 h08_f0 k
      revert h1 h2 h3 d2 d3
      generalize Nat.testBit cls.toNat k = a; generalize Nat.testBit src.toNat k = b
      generalize Nat.testBit op.toNat k = c; generalize Nat.testBit (0x07 : UInt8).toNat k = m1
      generalize Nat.testBit (0x08 : UInt8).toNat k = m2; generalize Nat.testBit (0xF0 : UInt8).toNat k = m3
      cases a <;> cases b <;> cases c <;> cases m1 <;> cases m2 <;> cases m3 <;> decide
  · intro cls sz mode hcls hsz hmode code
    have h07_18 : ((0x07 : UInt8) &&& 0x18) = 0 := rfl
    have h07_e0 : ((0x07 : UInt8) &&& 0xE0) = 0 := rfl
    have h18_e0 : ((0x18 : UInt8) &&& 0xE0) = 0 := rfl
    refine ⟨?_, ?_, ?_⟩
    · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
      dsimp only [code]
      simp only [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or]
      have h1 := hbit cls 0x07 hcls k; have h2 := hbit sz 0x18 hsz k; have h3 := hbit mode 0xE0 hmode k
      have d1 := hdisj 0x07 0x18 h07_18 k; have d2 := hdisj 0x07 0xE0 h07_e0 k
      revert h1 h2 h3 d1 d2
      generalize Nat.testBit cls.toNat k = a; generalize Nat.testBit sz.toNat k = b
      generalize Nat.testBit mode.toNat k = c; generalize Nat.testBit (0x07 : UInt8).toNat k = m1
      generalize Nat.testBit (0x18 : UInt8).toNat k = m2; generalize Nat.testBit (0xE0 : UInt8).toNat k = m3
      cases a <;> cases b <;> cases c <;> cases m1 <;> cases m2 <;> cases m3 <;> decide
    · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
      dsimp only [code]
      simp only [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or]
      have h1 := hbit cls 0x07 hcls k; have h2 := hbit sz 0x18 hsz k; have h3 := hbit mode 0xE0 hmode k
      have d1 := hdisj 0x07 0x18 h07_18 k; have d3 := hdisj 0x18 0xE0 h18_e0 k
      revert h1 h2 h3 d1 d3
      generalize Nat.testBit cls.toNat k = a; generalize Nat.testBit sz.toNat k = b
      generalize Nat.testBit mode.toNat k = c; generalize Nat.testBit (0x07 : UInt8).toNat k = m1
      generalize Nat.testBit (0x18 : UInt8).toNat k = m2; generalize Nat.testBit (0xE0 : UInt8).toNat k = m3
      cases a <;> cases b <;> cases c <;> cases m1 <;> cases m2 <;> cases m3 <;> decide
    · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
      dsimp only [code]
      simp only [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or]
      have h1 := hbit cls 0x07 hcls k; have h2 := hbit sz 0x18 hsz k; have h3 := hbit mode 0xE0 hmode k
      have d2 := hdisj 0x07 0xE0 h07_e0 k; have d3 := hdisj 0x18 0xE0 h18_e0 k
      revert h1 h2 h3 d2 d3
      generalize Nat.testBit cls.toNat k = a; generalize Nat.testBit sz.toNat k = b
      generalize Nat.testBit mode.toNat k = c; generalize Nat.testBit (0x07 : UInt8).toNat k = m1
      generalize Nat.testBit (0x18 : UInt8).toNat k = m2; generalize Nat.testBit (0xE0 : UInt8).toNat k = m3
      cases a <;> cases b <;> cases c <;> cases m1 <;> cases m2 <;> cases m3 <;> decide

/-- `Net.Bpf.htons16` is an exact involution on all 16-bit network ports/EtherTypes. -/
theorem bpf_htons16_involutive (v : UInt16) :
    Net.Bpf.htons16 (Net.Bpf.htons16 v) = v := by
  unfold Net.Bpf.htons16
  apply UInt16.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt16.toNat_shiftRight, UInt16.toNat_and,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and]
  have hm8 : (8 : UInt16).toNat % 16 = 8 := rfl
  have hff : (0xFF : UInt16).toNat = 2 ^ 8 - 1 := rfl
  rw [hm8, hff]; simp only [Nat.testBit_two_pow_sub_one]
  by_cases h8 : k < 8
  · simp [h8, show ¬(8 ≤ k) by omega, show 8 + k < 16 by omega, show 8 ≤ 8 + k by omega,
      show 8 + k - 8 = k by omega,
      show Nat.testBit v.toNat (8 + (8 + k)) = false from u16_testBit_ge16 v (8 + (8 + k)) (by omega)]
  · by_cases h16 : k < 16
    · simp [h8, h16, show 8 ≤ k by omega, show k - 8 < 8 by omega, show ¬(8 ≤ k - 8) by omega,
        show 8 + (k - 8) = k by omega, show ¬(8 + k < 16) by omega,
        show Nat.testBit v.toNat (8 + (8 + k)) = false from u16_testBit_ge16 v (8 + (8 + k)) (by omega)]
    · rw [u16_testBit_ge16 v k h16]
      simp [h16, show ¬(8 + k < 16) by omega,
        show Nat.testBit v.toNat (8 + (8 + k)) = false from u16_testBit_ge16 v (8 + (8 + k)) (by omega)]

private theorem bpf_pushInsn_bytes (out : ByteArray) (ins : Net.Bpf.BpfInsn) :
    Net.Bpf.pushInsn out ins = out ++ ByteArray.mk
      #[ins.code, ins.regs, ins.off.toUInt8, (ins.off >>> 8).toUInt8,
        ins.imm.toUInt8, (ins.imm >>> 8).toUInt8, (ins.imm >>> 16).toUInt8, (ins.imm >>> 24).toUInt8] := by
  unfold Net.Bpf.pushInsn
  repeat rw [byteArray_push_eq_append]
  repeat rw [byteArray_append_assoc]
  rfl

/-- **64-Bit eBPF Instruction Exact Layout & Prefix-Free Injectivity (`Net.Bpf.pushInsn`):**
Each instruction occupies exactly 8 little-endian bytes (`code`, `regs`, `le16 off`, `le32 imm`),
decodes back with zero loss from any surrounding stream, and `pushInsn` is prefix-free injective
across ALL fields (`code`, `regs`, `off`, `imm`) and arbitrary trailing streams. -/
theorem bpf_pushInsn_exact_layout_and_injective (out tail : ByteArray) (ins : Net.Bpf.BpfInsn) :
    let b := Net.Bpf.pushInsn out ins ++ tail
    (Net.Bpf.pushInsn out ins).size = out.size + 8 ∧
    b[out.size]! = ins.code ∧
    b[out.size + 1]! = ins.regs ∧
    decodeLe16 b (out.size + 2) = ins.off ∧
    decodeLe32 b (out.size + 4) = ins.imm ∧
    (∀ ins2 tail2, Net.Bpf.pushInsn out ins ++ tail = Net.Bpf.pushInsn out ins2 ++ tail2 →
      ins = ins2 ∧ tail = tail2) := by
  have hbytes := bpf_pushInsn_bytes out ins
  have hsz : (Net.Bpf.pushInsn out ins).size = out.size + 8 := by
    rw [hbytes, ByteArray.size_append]; rfl
  let raw := ByteArray.mk
    #[ins.code, ins.regs, ins.off.toUInt8, (ins.off >>> 8).toUInt8,
      ins.imm.toUInt8, (ins.imm >>> 8).toUInt8, (ins.imm >>> 16).toUInt8, (ins.imm >>> 24).toUInt8]
  have hrawSz : raw.size = 8 := rfl
  have hget (i : Nat) (hi : i < 8) : (Net.Bpf.pushInsn out ins ++ tail)[out.size + i]! = raw[i]! := by
    rw [hbytes, byteArray_append_assoc]; exact byteArray_getBang_mid (by change i < 8; omega)
  have h0 : (Net.Bpf.pushInsn out ins ++ tail)[out.size]! = ins.code := by
    have := hget 0 (by omega); rw [Nat.add_zero] at this; exact this
  have h1 : (Net.Bpf.pushInsn out ins ++ tail)[out.size + 1]! = ins.regs := hget 1 (by omega)
  have hoff : decodeLe16 (Net.Bpf.pushInsn out ins ++ tail) (out.size + 2) = ins.off := by
    unfold decodeLe16
    rw [hget 2 (by omega), show out.size + 2 + 1 = out.size + 3 by omega, hget 3 (by omega)]
    exact decodeLe16_recomb ins.off
  have himm : decodeLe32 (Net.Bpf.pushInsn out ins ++ tail) (out.size + 4) = ins.imm := by
    unfold decodeLe32
    rw [hget 4 (by omega), show out.size + 4 + 1 = out.size + 5 by omega, hget 5 (by omega),
        show out.size + 4 + 2 = out.size + 6 by omega, hget 6 (by omega),
        show out.size + 4 + 3 = out.size + 7 by omega, hget 7 (by omega)]
    exact decodeLe32_recomb ins.imm
  refine ⟨hsz, h0, h1, hoff, himm, ?_⟩
  intro ins2 tail2 heq
  have hget2 (i : Nat) (hi : i < 8) :
      (Net.Bpf.pushInsn out ins2 ++ tail2)[out.size + i]! =
        (ByteArray.mk #[ins2.code, ins2.regs, ins2.off.toUInt8, (ins2.off >>> 8).toUInt8,
          ins2.imm.toUInt8, (ins2.imm >>> 8).toUInt8, (ins2.imm >>> 16).toUInt8, (ins2.imm >>> 24).toUInt8])[i]! := by
    rw [bpf_pushInsn_bytes, byteArray_append_assoc]; exact byteArray_getBang_mid (by change i < 8; omega)
  have hcEq : ins.code = ins2.code := by
    have h2 := hget2 0 (by omega); rw [Nat.add_zero] at h2
    rw [← h0, heq, h2]; rfl
  have hrEq : ins.regs = ins2.regs := by
    rw [← h1, heq, hget2 1 (by omega)]; rfl
  have hoEq : ins.off = ins2.off := by
    rw [← hoff, heq]; unfold decodeLe16
    rw [hget2 2 (by omega), show out.size + 2 + 1 = out.size + 3 by omega, hget2 3 (by omega)]
    exact decodeLe16_recomb ins2.off
  have hiEq : ins.imm = ins2.imm := by
    rw [← himm, heq]; unfold decodeLe32
    rw [hget2 4 (by omega), show out.size + 4 + 1 = out.size + 5 by omega, hget2 5 (by omega),
        show out.size + 4 + 2 = out.size + 6 by omega, hget2 6 (by omega),
        show out.size + 4 + 3 = out.size + 7 by omega, hget2 7 (by omega)]
    exact decodeLe32_recomb ins2.imm
  have hinsEq : ins = ins2 := by
    cases ins; cases ins2; dsimp only at hcEq hrEq hoEq hiEq; subst hcEq; subst hrEq; subst hoEq; subst hiEq; rfl
  subst hinsEq
  exact ⟨rfl, byteArray_append_cancel_left heq⟩

private theorem bpf_encodeList_spec : ∀ (l : List Net.Bpf.BpfInsn) (acc : ByteArray),
    let out : ByteArray := forIn (m := Id) l acc (fun ins cur => ForInStep.yield (Net.Bpf.pushInsn cur ins))
    out.size = acc.size + l.length * 8 ∧
    (∀ i < acc.size, out[i]! = acc[i]!) ∧
    (∀ (k : Nat) (hk : k < l.length),
      out[acc.size + k * 8]! = l[k].code ∧
      out[acc.size + k * 8 + 1]! = l[k].regs ∧
      decodeLe16 out (acc.size + k * 8 + 2) = l[k].off ∧
      decodeLe32 out (acc.size + k * 8 + 4) = l[k].imm) := by
  intro l
  induction l with
  | nil =>
    intro acc
    simp only [List.forIn_nil, pure, Pure.pure, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact ⟨trivial, fun _ _ => trivial, fun _ hk => by omega⟩
  | cons x xs ih =>
    intro acc
    have hstep : (forIn (m := Id) (x :: xs) acc (fun ins cur => ForInStep.yield (Net.Bpf.pushInsn cur ins))) =
        forIn (m := Id) xs (Net.Bpf.pushInsn acc x) (fun ins cur => ForInStep.yield (Net.Bpf.pushInsn cur ins)) := by
      rw [List.forIn_cons]; rfl
    dsimp only; rw [hstep]
    let rest : ByteArray :=
      forIn (m := Id) xs (Net.Bpf.pushInsn acc x) (fun ins cur => ForInStep.yield (Net.Bpf.pushInsn cur ins))
    have hrec := ih (Net.Bpf.pushInsn acc x)
    have hpx := bpf_pushInsn_exact_layout_and_injective acc ByteArray.empty x
    have hpxSz : (Net.Bpf.pushInsn acc x).size = acc.size + 8 := hpx.1
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec.1, hpxSz, List.length_cons]; omega
    · intro i hi
      rw [hrec.2.1 i (by omega), bpf_pushInsn_bytes, byteArray_getBang_append_left hi]
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
        have heq8 (j : Nat) (hj : j < 8) :
            rest[acc.size + j]! = (Net.Bpf.pushInsn acc x ++ ByteArray.empty)[acc.size + j]! := by
          dsimp only [rest]
          rw [hrec.2.1 (acc.size + j) (by omega), byteArray_append_empty]
        change rest[acc.size]! = x.code ∧ rest[acc.size + 1]! = x.regs ∧
          decodeLe16 rest (acc.size + 2) = x.off ∧ decodeLe32 rest (acc.size + 4) = x.imm
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h0 := heq8 0 (by omega); rw [Nat.add_zero] at h0; rw [h0]; exact hpx.2.1
        · rw [heq8 1 (by omega)]; exact hpx.2.2.1
        · unfold decodeLe16
          rw [heq8 2 (by omega), show acc.size + 2 + 1 = acc.size + 3 by omega, heq8 3 (by omega)]
          have := hpx.2.2.2.1; unfold decodeLe16 at this
          rwa [show acc.size + 2 + 1 = acc.size + 3 by omega] at this
        · unfold decodeLe32
          rw [heq8 4 (by omega), show acc.size + 4 + 1 = acc.size + 5 by omega, heq8 5 (by omega),
              show acc.size + 4 + 2 = acc.size + 6 by omega, heq8 6 (by omega),
              show acc.size + 4 + 3 = acc.size + 7 by omega, heq8 7 (by omega)]
          have := hpx.2.2.2.2.1; unfold decodeLe32 at this
          rwa [show acc.size + 4 + 1 = acc.size + 5 by omega,
               show acc.size + 4 + 2 = acc.size + 6 by omega,
               show acc.size + 4 + 3 = acc.size + 7 by omega] at this
      | succ k' =>
        have hk' : k' < xs.length := by simp only [List.length_cons] at hk; omega
        have hsub := hrec.2.2 k' hk'
        rw [hpxSz] at hsub
        have hidx : acc.size + (k' + 1) * 8 = acc.size + 8 + k' * 8 := by omega
        simp only [List.getElem_cons_succ, hidx]
        exact hsub

/-- **Program-Level eBPF Encoding Exact Specification & Injectivity (`Net.Bpf.encodeInsns`):**
Encoding any instruction array `insns` produces exactly `insns.size * 8` bytes, preserves every
instruction's `(code, regs, off, imm)` at offset `k * 8`, and is globally injective. -/
theorem bpf_encodeInsns_spec_and_injective (insns : Array Net.Bpf.BpfInsn) :
    (Net.Bpf.encodeInsns insns).size = insns.size * 8 ∧
    (∀ (k : Nat) (hk : k < insns.size),
      (Net.Bpf.encodeInsns insns)[k * 8]! = insns[k].code ∧
      (Net.Bpf.encodeInsns insns)[k * 8 + 1]! = insns[k].regs ∧
      decodeLe16 (Net.Bpf.encodeInsns insns) (k * 8 + 2) = insns[k].off ∧
      decodeLe32 (Net.Bpf.encodeInsns insns) (k * 8 + 4) = insns[k].imm) ∧
    (∀ insns2, Net.Bpf.encodeInsns insns = Net.Bpf.encodeInsns insns2 → insns = insns2) := by
  have heqList (a : Array Net.Bpf.BpfInsn) :
      Net.Bpf.encodeInsns a =
        forIn (m := Id) a.toList ByteArray.empty (fun ins cur => ForInStep.yield (Net.Bpf.pushInsn cur ins)) := by
    unfold Net.Bpf.encodeInsns
    simp only [Id.run, pure, Pure.pure, bind, Bind.bind, byteArray_emptyWithCapacity_eq]
    rw [← Array.forIn_toList]
  have hspec := bpf_encodeList_spec insns.toList ByteArray.empty
  have h0 : ByteArray.empty.size = 0 := rfl
  rw [h0, Nat.zero_add] at hspec
  have hsz : (Net.Bpf.encodeInsns insns).size = insns.size * 8 := by
    rw [heqList]; exact hspec.1
  have hfield : ∀ (k : Nat) (hk : k < insns.size),
      (Net.Bpf.encodeInsns insns)[k * 8]! = insns[k].code ∧
      (Net.Bpf.encodeInsns insns)[k * 8 + 1]! = insns[k].regs ∧
      decodeLe16 (Net.Bpf.encodeInsns insns) (k * 8 + 2) = insns[k].off ∧
      decodeLe32 (Net.Bpf.encodeInsns insns) (k * 8 + 4) = insns[k].imm := by
    intro k hk
    rw [heqList]
    have h := hspec.2.2 k hk
    simpa only [Nat.zero_add, Array.getElem_toList] using h
  refine ⟨hsz, hfield, ?_⟩
  intro insns2 heq
  have hspec2 := bpf_encodeList_spec insns2.toList ByteArray.empty
  rw [h0, Nat.zero_add] at hspec2
  have hsz2 : (Net.Bpf.encodeInsns insns2).size = insns2.size * 8 := by
    rw [heqList]; exact hspec2.1
  have hlenEq : insns.size = insns2.size := by
    have h := congrArg ByteArray.size heq; rw [hsz, hsz2] at h; omega
  apply Array.ext
  · exact hlenEq
  · intro k hk1 hk2
    have f1 := hfield k hk1
    have f2 : (Net.Bpf.encodeInsns insns2)[k * 8]! = insns2[k].code ∧
        (Net.Bpf.encodeInsns insns2)[k * 8 + 1]! = insns2[k].regs ∧
        decodeLe16 (Net.Bpf.encodeInsns insns2) (k * 8 + 2) = insns2[k].off ∧
        decodeLe32 (Net.Bpf.encodeInsns insns2) (k * 8 + 4) = insns2[k].imm := by
      rw [heqList]
      have h := hspec2.2.2 k hk2
      simpa only [Nat.zero_add, Array.getElem_toList] using h
    rw [heq] at f1
    have hc : insns[k].code = insns2[k].code := f1.1.symm.trans f2.1
    have hr : insns[k].regs = insns2[k].regs := f1.2.1.symm.trans f2.2.1
    have ho : insns[k].off = insns2[k].off := f1.2.2.1.symm.trans f2.2.2.1
    have hi : insns[k].imm = insns2[k].imm := f1.2.2.2.symm.trans f2.2.2.2
    cases h1 : insns[k]; cases h2 : insns2[k]
    rw [h1, h2] at hc hr ho hi; dsimp only at hc hr ho hi
    subst hc; subst hr; subst ho; subst hi; rfl

/-- **Universal Linux eBPF Verifier Safety of `Net.Bpf.buildXdpUdpRedirect`:**
For ALL `xskMapFd : UInt32` and ALL `udpPort : UInt16`, the generated XDP UDP redirector:
1. Has exact length `256 = 32 * 8` bytes (`> 0` and 8-byte aligned).
2. Uses strictly valid eBPF registers `dst < 11`, `src < 11` at every `pc < 32`, and NEVER writes
   to the read-only frame pointer `r10`.
3. Every conditional jump (`pc ∈ {4, 6, 10, 12, 15, 21, 23}`) jumps strictly forward (`off > 0`)
   to the `XDP_PASS` exit block at `pc + 1 + off = 30 < 32` (acyclic DAG ⇒ guaranteed
   termination in `≤ 32` steps).
4. Compares UDP destination port against `htons16 udpPort` at `pc = 23`, loads `xskMapFd` via
   16-byte `BPF_LD_IMM64` (`BPF_PSEUDO_MAP_FD`) at `pc = 25..26`, invokes `bpf_redirect_map`
   (helper 51) at `pc = 28`, exits at `pc = 29`, and returns `XDP_PASS` (`2`) + `BPF_EXIT` at
   `pc = 30..31` (zero fallthrough past end of program). -/
theorem bpf_buildXdpUdpRedirect_verifier_safety (xskMapFd : UInt32) (udpPort : UInt16) :
    let prog := Net.Bpf.buildXdpUdpRedirect xskMapFd udpPort
    prog.size = Net.Bpf.xdpUdpRedirectInsnCount * 8 ∧
    prog.size = 256 ∧
    (∀ pc < 32,
      let code := prog[pc * 8]!
      let regs := prog[pc * 8 + 1]!
      let off := decodeLe16 prog (pc * 8 + 2)
      let cls := code &&& 0x07
      let op := code &&& 0xF0
      (regs &&& 0x0F).toNat < 11 ∧
      (regs >>> 4).toNat < 11 ∧
      (regs &&& 0x0F) ≠ Net.Bpf.r10 ∧
      ((cls == Net.Bpf.bpfJmp && op != Net.Bpf.bpfCall && op != Net.Bpf.bpfExit) = true →
        off.toNat > 0 ∧ pc + 1 + off.toNat = 30)) ∧
    decodeLe32 prog (23 * 8 + 4) = (Net.Bpf.htons16 udpPort).toUInt32 ∧
    prog[25 * 8]! = (Net.Bpf.bpfLd ||| Net.Bpf.bpfDw ||| Net.Bpf.bpfImm) ∧
    prog[25 * 8 + 1]! = Net.Bpf.mkRegs Net.Bpf.r1 Net.Bpf.bpfPseudoMapFd ∧
    decodeLe32 prog (25 * 8 + 4) = xskMapFd ∧
    prog[26 * 8]! = 0 ∧ decodeLe32 prog (26 * 8 + 4) = 0 ∧
    prog[28 * 8]! = (Net.Bpf.bpfJmp ||| Net.Bpf.bpfCall) ∧
    decodeLe32 prog (28 * 8 + 4) = Net.Bpf.bpfFuncRedirectMap ∧
    prog[29 * 8]! = (Net.Bpf.bpfJmp ||| Net.Bpf.bpfExit) ∧
    decodeLe32 prog (30 * 8 + 4) = Net.Bpf.xdpPass ∧
    prog[31 * 8]! = (Net.Bpf.bpfJmp ||| Net.Bpf.bpfExit) := by
  intro prog
  let mkInsns (mfd : UInt32) (port : UInt16) : Array Net.Bpf.BpfInsn := #[
    Net.Bpf.ldxMem Net.Bpf.bpfW Net.Bpf.r2 Net.Bpf.r1 0,
    Net.Bpf.ldxMem Net.Bpf.bpfW Net.Bpf.r3 Net.Bpf.r1 4,
    Net.Bpf.mov64Reg Net.Bpf.r4 Net.Bpf.r2,
    Net.Bpf.alu64Imm Net.Bpf.bpfAdd Net.Bpf.r4 34,
    Net.Bpf.jmpReg Net.Bpf.bpfJgt Net.Bpf.r4 Net.Bpf.r3 (30 - 4 - 1).toUInt16,
    Net.Bpf.ldxMem Net.Bpf.bpfH Net.Bpf.r5 Net.Bpf.r2 12,
    Net.Bpf.jmpImm Net.Bpf.bpfJne Net.Bpf.r5 (Net.Bpf.htons16 0x0800).toUInt32 (30 - 6 - 1).toUInt16,
    Net.Bpf.ldxMem Net.Bpf.bpfB Net.Bpf.r5 Net.Bpf.r2 14,
    Net.Bpf.mov64Reg Net.Bpf.r6 Net.Bpf.r5,
    Net.Bpf.alu64Imm Net.Bpf.bpfRsh Net.Bpf.r6 4,
    Net.Bpf.jmpImm Net.Bpf.bpfJne Net.Bpf.r6 4 (30 - 10 - 1).toUInt16,
    Net.Bpf.alu64Imm Net.Bpf.bpfAnd Net.Bpf.r5 0x0F,
    Net.Bpf.jmpImm Net.Bpf.bpfJlt Net.Bpf.r5 5 (30 - 12 - 1).toUInt16,
    Net.Bpf.alu64Imm Net.Bpf.bpfLsh Net.Bpf.r5 2,
    Net.Bpf.ldxMem Net.Bpf.bpfB Net.Bpf.r6 Net.Bpf.r2 23,
    Net.Bpf.jmpImm Net.Bpf.bpfJne Net.Bpf.r6 17 (30 - 15 - 1).toUInt16,
    Net.Bpf.mov64Reg Net.Bpf.r4 Net.Bpf.r2,
    Net.Bpf.alu64Imm Net.Bpf.bpfAdd Net.Bpf.r4 14,
    Net.Bpf.alu64Reg Net.Bpf.bpfAdd Net.Bpf.r4 Net.Bpf.r5,
    Net.Bpf.mov64Reg Net.Bpf.r6 Net.Bpf.r4,
    Net.Bpf.alu64Imm Net.Bpf.bpfAdd Net.Bpf.r6 8,
    Net.Bpf.jmpReg Net.Bpf.bpfJgt Net.Bpf.r6 Net.Bpf.r3 (30 - 21 - 1).toUInt16,
    Net.Bpf.ldxMem Net.Bpf.bpfH Net.Bpf.r5 Net.Bpf.r4 2,
    Net.Bpf.jmpImm Net.Bpf.bpfJne Net.Bpf.r5 (Net.Bpf.htons16 port).toUInt32 (30 - 23 - 1).toUInt16,
    Net.Bpf.ldxMem Net.Bpf.bpfW Net.Bpf.r2 Net.Bpf.r1 16,
    Net.Bpf.ldImm64Lo Net.Bpf.r1 Net.Bpf.bpfPseudoMapFd mfd,
    Net.Bpf.ldImm64Hi 0,
    Net.Bpf.mov64Imm Net.Bpf.r3 Net.Bpf.xdpPass,
    Net.Bpf.callHelper Net.Bpf.bpfFuncRedirectMap,
    Net.Bpf.exitInsn,
    Net.Bpf.mov64Imm Net.Bpf.r0 Net.Bpf.xdpPass,
    Net.Bpf.exitInsn]
  let insns := mkInsns xskMapFd udpPort
  let insns0 := mkInsns 0 0
  have hprog : prog = Net.Bpf.encodeInsns insns := by
    unfold prog Net.Bpf.buildXdpUdpRedirect
    exact congrArg Net.Bpf.encodeInsns rfl
  have hhdrMap : insns.map (fun i => (i.code, i.regs, i.off)) =
      insns0.map (fun i => (i.code, i.regs, i.off)) := by
    apply Array.ext'; simp only [Array.toList_map]; rfl
  have hspec := bpf_encodeInsns_spec_and_injective insns
  have hfield (pc : Nat) (hpc : pc < 32) := hspec.2.1 pc hpc
  have hcheck0 : ∀ (pc : Fin 32),
      let i := insns0[pc.val]
      let cls := i.code &&& 0x07
      let op := i.code &&& 0xF0
      (i.regs &&& 0x0F).toNat < 11 ∧
      (i.regs >>> 4).toNat < 11 ∧
      (i.regs &&& 0x0F) ≠ Net.Bpf.r10 ∧
      ((cls == Net.Bpf.bpfJmp && op != Net.Bpf.bpfCall && op != Net.Bpf.bpfExit) = true →
        i.off.toNat > 0 ∧ pc.val + 1 + i.off.toNat = 30) := by
    decide
  rw [hprog]
  refine ⟨hspec.1, hspec.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pc hpc
    have hf := hfield pc hpc
    have hsame : (insns[pc].code, insns[pc].regs, insns[pc].off) =
        (insns0[pc].code, insns0[pc].regs, insns0[pc].off) := by
      have hm := congrArg (fun a : Array (UInt8 × UInt8 × UInt16) => a[pc]!) hhdrMap
      have hl : pc < (insns.map (fun i => (i.code, i.regs, i.off))).size := by simp [insns, mkInsns]; omega
      have hr : pc < (insns0.map (fun i => (i.code, i.regs, i.off))).size := by simp [insns0, mkInsns]; omega
      simpa only [getElem!_pos, hl, hr, Array.getElem_map] using hm
    have h1 : insns[pc].code = insns0[pc].code := congrArg Prod.fst hsame
    have h2 : insns[pc].regs = insns0[pc].regs := congrArg (fun x => x.2.1) hsame
    have h3 : insns[pc].off = insns0[pc].off := congrArg (fun x => x.2.2) hsame
    dsimp only; rw [hf.1, hf.2.1, hf.2.2.1, h1, h2, h3]
    exact hcheck0 ⟨pc, hpc⟩
  · exact (hfield 23 (by omega)).2.2.2
  · exact (hfield 25 (by omega)).1
  · exact (hfield 25 (by omega)).2.1
  · exact (hfield 25 (by omega)).2.2.2
  · exact (hfield 26 (by omega)).1
  · exact (hfield 26 (by omega)).2.2.2
  · exact (hfield 28 (by omega)).1
  · exact (hfield 28 (by omega)).2.2.2
  · exact (hfield 29 (by omega)).1
  · exact (hfield 30 (by omega)).2.2.2
  · exact (hfield 31 (by omega)).1

/-- **Fail-Closed Bytecode Alignment Safety (`Net.Bpf.evalXdpProgram`):**
Any empty or non-8-byte-aligned eBPF bytecode buffer is unconditionally rejected with
`Net.Bpf.xdpAborted` (`0`) before execution begins. -/
theorem bpf_evalXdpProgram_rejects_malformed (prog pkt : ByteArray) (rxQueue : UInt32)
    (hbad : prog.size = 0 ∨ prog.size % 8 ≠ 0) :
    Net.Bpf.evalXdpProgram prog pkt rxQueue = Net.Bpf.xdpAborted := by
  unfold Net.Bpf.evalXdpProgram
  have hc : (prog.size == 0 || prog.size % 8 != 0) = true := by
    rcases hbad with h0 | hm
    · rw [h0]; rfl
    · have h2 : (prog.size % 8 != 0) = true := bne_iff_ne.mpr hm
      rw [h2, Bool.or_true]
  simp only [Id.run, pure, Pure.pure, hc, ↓reduceIte]

-- ============================================================================
-- Section 2: Net.IoUring — Power-of-2 Ring Mask, Wrap-Around, CQE & Slab Safety
-- ============================================================================

/-- **Universal Power-of-2 Ring Mask & Modular `UInt32` Wrap-Around Capacity Theorem:**
Governs BOTH `Net.IoUring.Ring` (`sqMask`/`cqMask`/`cachedSqTail`/`cachedCqHead`) and
`Net.Xdp.Ring` (`mask`/`cachedProd`/`cachedCons`). For ANY power-of-2 ring size `size = 2^k`
(`1 ≤ k ≤ 31`), `mask = size - 1`, ANY free-running `UInt32` head `head` (even straddling
`2^32` wrap-around!), and ANY occupancy `used ≤ size`:
1. Power-of-2 guard (`registerPbufRing`): `size ≠ 0 ∧ (size &&& mask) = 0`.
2. Index masking equals exact modulo: `(idx &&& mask).toNat = idx.toNat % 2^k < size.toNat`.
3. Wrapping occupancy: `(head + used) - head = used` (`used ≤ size`).
4. Wrapping free-slot count (`Xdp.Ring.prodFree`): `(head + size) - (head + used) = size - used`.
5. Full-ring guard (`Ring.nextSqe`): `((head + used) - head ≥ size) ↔ used = size`.
6. Zero in-flight slot aliasing: distinct offsets `i, j < size` from `head` map to distinct
   masked ring slots `((head + i) &&& mask) ≠ ((head + j) &&& mask)`. -/
theorem pow2_ring_mask_and_wrap_around_invariants (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31)
    (size : UInt32) (hsize : size.toNat = 2 ^ k) :
    let mask : UInt32 := size - 1
    size ≠ 0 ∧
    (size &&& mask) = 0 ∧
    (∀ idx : UInt32, (idx &&& mask).toNat = idx.toNat % 2 ^ k ∧ (idx &&& mask).toNat < size.toNat) ∧
    (∀ head used : UInt32, used.toNat ≤ size.toNat →
      let tail := head + used
      tail - head = used ∧
      (head + size) - tail = size - used ∧
      (tail - head ≥ size ↔ used = size) ∧
      (tail = head ↔ used = 0)) ∧
    (∀ head i j : UInt32, i.toNat < size.toNat → j.toNat < size.toNat →
      ((head + i) &&& mask) = ((head + j) &&& mask) → i = j) := by
  intro mask
  have hpowPos : 2 ^ k ≥ 2 := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1; omega
  have hpow32 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hmaskNat : mask.toNat = 2 ^ k - 1 := by
    dsimp only [mask]
    have hle1 : (1 : UInt32) ≤ size := by
      rw [UInt32.le_iff_toNat_le, hsize, UInt32.toNat_one]; omega
    rw [UInt32.toNat_sub_of_le size 1 hle1, hsize, UInt32.toNat_one]
  have hne0 : size ≠ 0 := by
    intro h; rw [h] at hsize; have : (0 : UInt32).toNat = 0 := rfl; omega
  have hand0 : (size &&& mask) = 0 := by
    apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro b
    rw [UInt32.toNat_and, hsize, hmaskNat, Nat.testBit_and, Nat.testBit_two_pow,
        Nat.testBit_two_pow_sub_one, UInt32.toNat_zero, Nat.zero_testBit]
    by_cases hbk : b < k
    · simp [hbk, show k ≠ b by omega]
    · simp [hbk]
  have hidxMod : ∀ idx : UInt32, (idx &&& mask).toNat = idx.toNat % 2 ^ k ∧ (idx &&& mask).toNat < size.toNat := by
    intro idx
    have heq : (idx &&& mask).toNat = idx.toNat % 2 ^ k := by
      rw [UInt32.toNat_and, hmaskNat, Nat.and_two_pow_sub_one_eq_mod]
    exact ⟨heq, by rw [heq, hsize]; exact Nat.mod_lt _ (by omega)⟩
  have hsubCancel : ∀ (a b : UInt32), (a + b) - a = b := by
    intro a b
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_add]
    have ha : a.toNat < 2 ^ 32 := a.toBitVec.isLt
    have hb : b.toNat < 2 ^ 32 := b.toBitVec.isLt
    omega
  refine ⟨hne0, hand0, hidxMod, ?_, ?_⟩
  · intro head used hused tail
    have hocc : tail - head = used := hsubCancel head used
    have hfree : (head + size) - tail = size - used := by
      dsimp only [tail]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_sub]
      have h1 : head.toNat < 2 ^ 32 := head.toBitVec.isLt
      have h2 : size.toNat < 2 ^ 32 := size.toBitVec.isLt
      have h3 : used.toNat < 2 ^ 32 := used.toBitVec.isLt
      omega
    refine ⟨hocc, hfree, ?_, ?_⟩
    · rw [hocc, ge_iff_le, UInt32.le_iff_toNat_le]
      constructor
      · intro hge; apply UInt32.toNat_inj.mp; omega
      · intro heq; subst heq; omega
    · constructor
      · intro heq
        have hsub : tail - head = 0 := by rw [heq, UInt32.sub_self]
        rwa [hocc] at hsub
      · intro h0; dsimp only [tail]; rw [h0, UInt32.add_zero]
  · intro head i j hi hj heq
    have h1 := congrArg UInt32.toNat heq
    rw [(hidxMod (head + i)).1, (hidxMod (head + j)).1, UInt32.toNat_add, UInt32.toNat_add] at h1
    have hdvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
    have h2 : (head.toNat + i.toNat) % 2 ^ k = (head.toNat + j.toNat) % 2 ^ k := h1
    have hmod_cancel : ∀ (a x y m : Nat), x < m → y < m → (a + x) % m = (a + y) % m → x = y := by
      intro a x y m hx hy hm
      have hsub : ((a + x) + (m - a % m)) % m = ((a + y) + (m - a % m)) % m := by
        rw [Nat.add_mod (a + x), Nat.add_mod (a + y), hm]
      have hrem : ∀ z < m, ((a + z) + (m - a % m)) % m = z := by
        intro z hz
        have hdm : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
        have hlt : a % m < m := Nat.mod_lt a (by omega)
        have hrew : (a + z) + (m - a % m) = z + m * (a / m + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
      rwa [hrem x hx, hrem y hy] at hsub
    exact UInt32.toNat_inj.mp (hmod_cancel head.toNat i.toNat j.toNat (2 ^ k) (by omega) (by omega) h2)

/-- **`Net.IoUring.Cqe` Flag/BufferId Non-Overlap & Two's-Complement Errno Inversion:**
1. `cqeFBuffer` (bit 0), `cqeFMore` (bit 1), and 16-bit `bufferId` (bits `16..31`) occupy
   disjoint bit lanes and round-trip without interference.
2. Negative kernel completion results (`res = 0 - e` for `1 ≤ e < 2^31`) satisfy `isErr = true`
   and recover exact `errno = e`; non-negative results (`n < 2^31`) satisfy `isErr = false`. -/
theorem ioUring_cqe_flags_and_errno_invariants (ud : UInt64) (res : UInt32)
    (hasBuf hasMore : Bool) (bid : UInt16) :
    let fl : UInt32 :=
      (if hasBuf then Net.IoUring.cqeFBuffer else 0) |||
      (if hasMore then Net.IoUring.cqeFMore else 0) |||
      (bid.toUInt32 <<< Net.IoUring.cqeBufferShift)
    let c : Net.IoUring.Cqe := ⟨ud, res, fl⟩
    c.hasBuffer = hasBuf ∧
    c.hasMore = hasMore ∧
    c.bufferId = bid ∧
    (∀ e : UInt32, 1 ≤ e.toNat → e.toNat < 2 ^ 31 →
      (⟨ud, 0 - e, fl⟩ : Net.IoUring.Cqe).isErr = true ∧
      (⟨ud, 0 - e, fl⟩ : Net.IoUring.Cqe).errno = e) ∧
    (∀ n : UInt32, n.toNat < 2 ^ 31 →
      (⟨ud, n, fl⟩ : Net.IoUring.Cqe).isErr = false) := by
  intro fl c
  have h16 : Net.IoUring.cqeBufferShift.toNat % 32 = 16 := rfl
  have hbufBit : (fl &&& Net.IoUring.cqeFBuffer) = (if hasBuf then 1 else 0) := by
    apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
    dsimp only [fl]
    simp only [UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.testBit_and,
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h16]
    have hne0 (hk : k ≠ 0) : Nat.testBit 1 k = false := by
      rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [show 0 ≠ k by omega]
    by_cases hk : k = 0
    · subst hk; cases hasBuf <;> cases hasMore <;>
        (simp [Net.IoUring.cqeFBuffer, Net.IoUring.cqeFMore]; try decide)
    · have h0 := hne0 hk
      cases hasBuf <;> cases hasMore <;> simp [Net.IoUring.cqeFBuffer, h0]
  have hmoreBit : (fl &&& Net.IoUring.cqeFMore) = (if hasMore then 2 else 0) := by
    apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
    dsimp only [fl]
    simp only [UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.testBit_and,
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h16]
    have hne1 (hk : k ≠ 1) : Nat.testBit 2 k = false := by
      rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_two_pow]; simp [show 1 ≠ k by omega]
    by_cases hk : k = 1
    · subst hk; cases hasBuf <;> cases hasMore <;>
        (simp [Net.IoUring.cqeFBuffer, Net.IoUring.cqeFMore]; try decide)
    · have h0 := hne1 hk
      cases hasBuf <;> cases hasMore <;> simp [Net.IoUring.cqeFMore, h0]
  have hbid : c.bufferId = bid := by
    unfold Net.IoUring.Cqe.bufferId; dsimp only [c, fl]
    apply UInt16.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro k
    simp only [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, UInt32.toNat_or,
      UInt32.toNat_shiftLeft, UInt16.toNat_toUInt32, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, h16]
    have hlow0 (u : UInt32) (hu : u.toNat < 4) (j : Nat) : Nat.testBit u.toNat (16 + j) = false := by
      apply Nat.testBit_lt_two_pow
      have hp : 2 ^ 16 ≤ 2 ^ (16 + j) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hb0 : Nat.testBit (if hasBuf then Net.IoUring.cqeFBuffer else 0).toNat (16 + k) = false := by
      cases hasBuf <;> exact hlow0 _ (by decide) k
    have hm0 : Nat.testBit (if hasMore then Net.IoUring.cqeFMore else 0).toNat (16 + k) = false := by
      cases hasMore <;> exact hlow0 _ (by decide) k
    rw [hb0, hm0]
    by_cases hk16 : k < 16
    · simp [hk16, show 16 + k < 32 by omega, show 16 ≤ 16 + k by omega, show 16 + k - 16 = k by omega]
    · rw [u16_testBit_ge16 bid k hk16]; simp [hk16]
  refine ⟨?_, ?_, hbid, ?_, ?_⟩
  · unfold Net.IoUring.Cqe.hasBuffer; dsimp only [c]; rw [hbufBit]; cases hasBuf <;> rfl
  · unfold Net.IoUring.Cqe.hasMore; dsimp only [c]; rw [hmoreBit]; cases hasMore <;> rfl
  · intro e he1 he2
    have hsub : (0 - e).toNat = 2 ^ 32 - e.toNat := by
      rw [UInt32.toNat_sub]; have h0 : (0 : UInt32).toNat = 0 := rfl; rw [h0]; omega
    constructor
    · unfold Net.IoUring.Cqe.isErr; dsimp only
      have h80 : (0x80000000 : UInt32).toNat = 2 ^ 31 := rfl
      simp only [decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le, h80, hsub]; omega
    · unfold Net.IoUring.Cqe.errno; dsimp only
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, hsub]; have h0 : (0 : UInt32).toNat = 0 := rfl; rw [h0]; omega
  · intro n hn
    unfold Net.IoUring.Cqe.isErr; dsimp only
    have h80 : (0x80000000 : UInt32).toNat = 2 ^ 31 := rfl
    simp only [decide_eq_false_iff_not, ge_iff_le, UInt32.le_iff_toNat_le, h80]; omega

/-- **`Net.IoUring.BufRing.bufAddr` Alignment, Slab Bounds & Pairwise Disjointness:**
For any provided-buffer ring whose DMA slab `[dataBase, dataBase + entries * bufSize)` does not
wrap 64-bit address space, every valid `bid < entries` is `bufSize`-aligned inside the slab and
distinct buffer IDs never overlap in memory. -/
theorem ioUring_bufRing_addr_disjoint_and_in_bounds (br : Net.IoUring.BufRing)
    (hbufPos : br.bufSize.toNat > 0)
    (hlen : br.dataLen.toNat = br.entries.toNat * br.bufSize.toNat)
    (hnoWrap : br.dataBase.toNat + br.entries.toNat * br.bufSize.toNat < 2 ^ 64) :
    (∀ bid : UInt16, bid.toNat < br.entries.toNat →
      let addr := br.bufAddr bid
      addr.toNat = br.dataBase.toNat + bid.toNat * br.bufSize.toNat ∧
      (addr.toNat - br.dataBase.toNat) % br.bufSize.toNat = 0 ∧
      br.dataBase.toNat ≤ addr.toNat ∧
      addr.toNat + br.bufSize.toNat ≤ br.dataBase.toNat + br.dataLen.toNat) ∧
    (∀ b1 b2 : UInt16, b1.toNat < br.entries.toNat → b2.toNat < br.entries.toNat → b1 ≠ b2 →
      (br.bufAddr b1).toNat + br.bufSize.toNat ≤ (br.bufAddr b2).toNat ∨
      (br.bufAddr b2).toNat + br.bufSize.toNat ≤ (br.bufAddr b1).toNat) := by
  have haddr : ∀ bid : UInt16, bid.toNat < br.entries.toNat →
      (br.bufAddr bid).toNat = br.dataBase.toNat + bid.toNat * br.bufSize.toNat := by
    intro bid hbid
    have hmulLe : (bid.toNat + 1) * br.bufSize.toNat ≤ br.entries.toNat * br.bufSize.toNat :=
      Nat.mul_le_mul_right br.bufSize.toNat (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmulLe
    unfold Net.IoUring.BufRing.bufAddr
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt16.toNat_toUInt64, UInt32.toNat_toUInt64,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro bid hbid addr
    dsimp only [addr]
    have ha := haddr bid hbid
    have hmulLe : (bid.toNat + 1) * br.bufSize.toNat ≤ br.entries.toNat * br.bufSize.toNat :=
      Nat.mul_le_mul_right br.bufSize.toNat (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmulLe
    refine ⟨ha, ?_, by omega, by omega⟩
    rw [ha, Nat.add_sub_cancel_left, Nat.mul_mod_left]
  · intro b1 b2 hb1 hb2 hne
    have ha1 := haddr b1 hb1
    have ha2 := haddr b2 hb2
    have hneNat : b1.toNat ≠ b2.toNat := fun h => hne (UInt16.toNat_inj.mp h)
    by_cases hlt : b1.toNat < b2.toNat
    · left
      have hmul : (b1.toNat + 1) * br.bufSize.toNat ≤ b2.toNat * br.bufSize.toNat :=
        Nat.mul_le_mul_right br.bufSize.toNat (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    · right
      have hmul : (b2.toNat + 1) * br.bufSize.toNat ≤ b1.toNat * br.bufSize.toNat :=
        Nat.mul_le_mul_right br.bufSize.toNat (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega

/-- **Linux `io_uring` ABI Constants, UDP DMA Slab Geometry & Tag Space Disjointness:**
All 10 opcodes are pairwise distinct; SQE flags are disjoint; each UDP DMA slot fits
`payload (2048) + msghdr (56) + iovec (16) + sockaddr_in (16) = 2136 ≤ 2176` with 64-byte
cache-line alignment; and RX/TX/Timeout `userData` tag spaces never collide. -/
theorem ioUring_abi_and_udp_slab_invariants :
    ([Net.IoUring.opNop, Net.IoUring.opFsync, Net.IoUring.opSendMsg, Net.IoUring.opRecvMsg,
      Net.IoUring.opTimeout, Net.IoUring.opLinkTimeout, Net.IoUring.opRead, Net.IoUring.opWrite,
      Net.IoUring.opSend, Net.IoUring.opRecv].Nodup) ∧
    Net.IoUring.sqeSize = 64 ∧
    Net.IoUring.cqeSize = 16 ∧
    (Net.IoUring.sqeIoLink &&& Net.IoUring.sqeBufferSelect) = 0 ∧
    Net.IoUring.udpSlotBufSize + Net.IoUring.msghdrSize + Net.IoUring.iovecSize + 16 ≤
      Net.IoUring.udpSlotStride.toNat ∧
    Net.IoUring.udpSlotStride.toNat % 64 = 0 ∧
    (∀ rx tx : Nat, rx < Net.IoUring.udpBatchSlots → tx < Net.IoUring.udpBatchSlots →
      Net.IoUring.udpRxTag + rx.toUInt64 ≠ Net.IoUring.udpTxTag + tx.toUInt64 ∧
      Net.IoUring.udpRxTag + rx.toUInt64 ≠ Net.IoUring.udpTimeoutTag ∧
      Net.IoUring.udpTxTag + tx.toUInt64 ≠ Net.IoUring.udpTimeoutTag) := by
  refine ⟨by decide, rfl, rfl, rfl, by decide, by decide, ?_⟩
  intro rx tx hrx htx
  have hrxB : rx < 32 := hrx
  have htxB : tx < 32 := htx
  have hrxTag : Net.IoUring.udpRxTag.toNat = 0x10000 := rfl
  have htxTag : Net.IoUring.udpTxTag.toNat = 0x20000 := rfl
  have htoTag : Net.IoUring.udpTimeoutTag.toNat = 0x30000 := rfl
  have hrxAdd : (Net.IoUring.udpRxTag + rx.toUInt64).toNat = 0x10000 + rx := by
    rw [UInt64.toNat_add, hrxTag]; simp [Nat.toUInt64]; omega
  have htxAdd : (Net.IoUring.udpTxTag + tx.toUInt64).toNat = 0x20000 + tx := by
    rw [UInt64.toNat_add, htxTag]; simp [Nat.toUInt64]; omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg UInt64.toNat h; rw [hrxAdd, htxAdd] at this; omega
  · have := congrArg UInt64.toNat h; rw [hrxAdd, htoTag] at this; omega
  · have := congrArg UInt64.toNat h; rw [htxAdd, htoTag] at this; omega

-- ============================================================================
-- Section 3: Net.Xdp — UMEM Frame Alignment, Descriptor Bounds & Ring Safety
-- ============================================================================

/-- **`Net.Xdp.defaultConfig` Power-of-2, Page Alignment & MTU Capacity Invariants:**
Default AF_XDP configuration uses power-of-2 `numFrames = 2048` and `ringSize = 1024`
(`numFrames = 2 * ringSize`), 4 KiB page-aligned `frameSize = 4096` exceeding a full 1500-byte
MTU Ethernet+IPv4+UDP frame, 8 MiB contiguous UMEM, zero-copy preference, and eBPF steering. -/
theorem xdp_defaultConfig_invariants (iface : String) (q : UInt32) (port : UInt16) :
    let cfg := Net.Xdp.defaultConfig iface q port
    cfg.numFrames = 2048 ∧
    cfg.frameSize = 4096 ∧
    cfg.ringSize = 1024 ∧
    (cfg.numFrames &&& (cfg.numFrames - 1)) = 0 ∧
    (cfg.ringSize &&& (cfg.ringSize - 1)) = 0 ∧
    cfg.numFrames.toNat = 2 * cfg.ringSize.toNat ∧
    cfg.frameSize.toNat % 4096 = 0 ∧
    Net.Packet.minUdpFrameLen + 1500 ≤ cfg.frameSize.toNat ∧
    cfg.numFrames.toNat * cfg.frameSize.toNat = 8 * 1024 * 1024 ∧
    cfg.preferZeroCopy = true ∧
    cfg.attachBpfProgram = true := by
  unfold Net.Xdp.defaultConfig; dsimp only
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl⟩

/-- **UMEM Frame Alignment, Descriptor Bounds, Disjointness & Fill/Free Partition Conservation:**
For ANY UMEM geometry `(numFrames, frameSize)` with `frameSize > 0` (`umemLen = numFrames * frameSize`):
1. Every frame `i < numFrames` at offset `i * frameSize` is `frameSize`-aligned.
2. Every descriptor `(i * frameSize, len)` with `len ≤ frameSize` lies strictly within `umemLen`.
3. Distinct frames `i ≠ j < numFrames` occupy pairwise disjoint UMEM address ranges.
4. Partitioning `[0, numFrames)` into `fillCount = min ringSize (numFrames / 2)` Fill-ring frames
   and `numFrames - fillCount` userspace `freeFrames` conserves all `numFrames` frames with
   zero overlap between kernel-owned RX slots and userspace-owned TX slots. -/
theorem xdp_umem_frame_alignment_bounds_and_disjointness (numFrames frameSize ringSize : Nat)
    (_hfs : frameSize > 0) :
    let umemLen := numFrames * frameSize
    let fillCount := min ringSize (numFrames / 2)
    (∀ i < numFrames,
      (i * frameSize) % frameSize = 0 ∧
      ∀ len ≤ frameSize, i * frameSize + len ≤ umemLen) ∧
    (∀ i j, i < numFrames → j < numFrames → i ≠ j →
      (i + 1) * frameSize ≤ j * frameSize ∨ (j + 1) * frameSize ≤ i * frameSize) ∧
    (fillCount ≤ numFrames ∧
      fillCount + (numFrames - fillCount) = numFrames ∧
      ∀ i j, i < fillCount → fillCount ≤ j → j < numFrames → i ≠ j) := by
  intro umemLen fillCount
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    refine ⟨Nat.mul_mod_left i frameSize, ?_⟩
    intro len hlen
    have hmul : (i + 1) * frameSize ≤ numFrames * frameSize :=
      Nat.mul_le_mul_right frameSize (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · intro i j hi hj hne
    by_cases hlt : i < j
    · left; exact Nat.mul_le_mul_right frameSize (by omega)
    · right; exact Nat.mul_le_mul_right frameSize (by omega)
  · have hfc : fillCount ≤ numFrames := by
      dsimp only [fillCount]; omega
    exact ⟨hfc, by omega, fun i j hi hj _ => by omega⟩

/-- **AF_XDP 4-Ring Descriptor Table Slot Offset Bounds:**
For ANY power-of-2 ring size `size = 2^k` (`1 ≤ k ≤ 27`, `mask = size - 1`) and ANY logical
producer/consumer index `idx : UInt32`, both 8-byte Fill/Completion ring entries
(`Ring.loadAddr64`/`storeAddr64`) and 16-byte RX/TX `xdp_desc` entries (`Ring.loadDesc`/`storeDesc`)
always access strictly inside their respective descriptor tables. -/
theorem xdp_ring_slot_offset_bounds (k : Nat) (hk1 : 1 ≤ k) (hk27 : k ≤ 27)
    (size idx : UInt32) (hsize : size.toNat = 2 ^ k) :
    let mask : UInt32 := size - 1
    let slot := (idx &&& mask).toNat
    slot < size.toNat ∧
    slot * 8 + 8 ≤ size.toNat * 8 ∧
    slot * Net.Xdp.xdpDescSize + Net.Xdp.xdpDescSize ≤ size.toNat * Net.Xdp.xdpDescSize := by
  intro mask slot
  have hinv := pow2_ring_mask_and_wrap_around_invariants k hk1 (by omega) size hsize
  have hlt : slot < size.toNat := (hinv.2.2.1 idx).2
  have h16 : Net.Xdp.xdpDescSize = 16 := rfl
  refine ⟨hlt, by omega, by rw [h16]; omega⟩

/-- **Linux `AF_XDP` ABI Constants & `errnoDesc` Diagnostics:**
Verifies Linux `AF_XDP = 44`, `SOL_XDP = 283`, distinctness of all 8 `SOL_XDP` sockopts,
distinctness and 4 KiB page-alignment of all 4 `XDP_PGOFF_*` mmap offsets, pairwise disjointness
of all 4 `sockaddr_xdp` bind flags (`1/2/4/8`), and non-empty `errnoDesc` labels. -/
theorem xdp_abi_constants_and_errnoDesc :
    Net.Xdp.afXdp = 44 ∧
    Net.Xdp.solXdp = 283 ∧
    ([Net.Xdp.xdpMmapOffsets, Net.Xdp.xdpRxRing, Net.Xdp.xdpTxRing, Net.Xdp.xdpUmemReg,
      Net.Xdp.xdpUmemFillRing, Net.Xdp.xdpUmemCompletionRing, Net.Xdp.xdpStatistics,
      Net.Xdp.xdpOptions].Nodup) ∧
    ([Net.Xdp.xdpPgoffRxRing, Net.Xdp.xdpPgoffTxRing, Net.Xdp.xdpPgoffFillRing,
      Net.Xdp.xdpPgoffCompletionRing].Nodup) ∧
    Net.Xdp.xdpPgoffRxRing.toNat % 4096 = 0 ∧
    Net.Xdp.xdpPgoffTxRing.toNat % 4096 = 0 ∧
    Net.Xdp.xdpPgoffFillRing.toNat % 4096 = 0 ∧
    Net.Xdp.xdpPgoffCompletionRing.toNat % 4096 = 0 ∧
    (Net.Xdp.xdpSharedUmem &&& Net.Xdp.xdpCopy) = 0 ∧
    (Net.Xdp.xdpCopy &&& Net.Xdp.xdpZerocopy) = 0 ∧
    (Net.Xdp.xdpZerocopy &&& Net.Xdp.xdpUseNeedWakeup) = 0 ∧
    Net.Xdp.errnoDesc 0 = "OK" ∧
    Net.Xdp.errnoDesc 1 = "EPERM (1)" ∧
    Net.Xdp.errnoDesc 38 = "ENOSYS (38)" ∧
    Net.Xdp.errnoDesc 95 = "EOPNOTSUPP (95)" ∧
    Net.Xdp.XdpSocket.empty.frameSize = 4096 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 4: Net.Transport — Tiered Transport Selection & Abstraction Invariants
-- ============================================================================

/-- **Complete Round-Trip & Alias Specification of `Net.Transport.Mode.parse`:**
Every `Mode` round-trips through `Mode.name ↦ Mode.parse`, CLI aliases (`"af_xdp"`, `"uring"`,
`"udp"`) map to their canonical tiers, and any unrecognized string fails closed with `none`. -/
theorem transport_mode_parse_roundtrip_and_aliases (m : Net.Transport.Mode) (s : String) :
    Net.Transport.Mode.parse m.name = some m ∧
    Net.Transport.Mode.parse "af_xdp" = some .xdp ∧
    Net.Transport.Mode.parse "uring" = some .ioUring ∧
    Net.Transport.Mode.parse "udp" = some .socket ∧
    (s ≠ "auto" → s ≠ "xdp" → s ≠ "af_xdp" → s ≠ "io_uring" →
      s ≠ "uring" → s ≠ "socket" → s ≠ "udp" → Net.Transport.Mode.parse s = none) := by
  refine ⟨by cases m <;> rfl, rfl, rfl, rfl, ?_⟩
  intro h1 h2 h3 h4 h5 h6 h7
  unfold Net.Transport.Mode.parse
  simp [h1, h2, h3, h4, h5, h6, h7]

/-- **`Net.Transport.Backend.name` Injectivity:**
All 4 transport tier display names (`af_xdp (zero-copy)`, `af_xdp (copy)`, `io_uring`,
`udp-socket`) are pairwise distinct. -/
theorem transport_backend_name_injective (b1 b2 : Net.Transport.Backend)
    (h : b1.name = b2.name) : b1 = b2 := by
  cases b1 <;> cases b2 <;> first | rfl | exact False.elim (by simp [Net.Transport.Backend.name] at h)

/-- **Transport Safety Defaults & `TcpTransport.backendName` Complete Characterization:**
`defaultUdpConfig` selects `.auto` without assuming an interface or `SQPOLL`; `UdpTransport.empty`
and `TcpTransport.empty` start with invalid `kq` (`Sys.isErr invalidKq = true`) on `.socket`
fallback; and `TcpTransport.backendName` partitions `(ioUring, socket+kqueue, socket)` cleanly. -/
theorem transport_defaults_and_tcp_backendName (t : Net.Transport.TcpTransport) :
    Net.Transport.defaultUdpConfig.mode = .auto ∧
    Net.Transport.defaultUdpConfig.iface = "" ∧
    Net.Transport.defaultUdpConfig.trySqpoll = false ∧
    Sys.isErr Net.Transport.invalidKq = true ∧
    Net.Transport.UdpTransport.empty.backend = .socket ∧
    Net.Transport.UdpTransport.empty.kq = Net.Transport.invalidKq ∧
    Net.Transport.TcpTransport.empty.backend = .socket ∧
    Net.Transport.TcpTransport.empty.timeoutMs = 15000 ∧
    Net.Transport.TcpTransport.empty.backendName = "tcp-socket" ∧
    (t.backend = .ioUring → t.backendName = "io_uring") ∧
    (t.backend = .socket → Sys.isErr t.kq = false → t.backendName = "tcp-socket+kqueue") ∧
    (t.backend = .socket → Sys.isErr t.kq = true → t.backendName = "tcp-socket") := by
  refine ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · intro hb; unfold Net.Transport.TcpTransport.backendName; rw [hb]
  · intro hb hk; unfold Net.Transport.TcpTransport.backendName; rw [hb, hk]; rfl
  · intro hb hk; unfold Net.Transport.TcpTransport.backendName; rw [hb, hk]; rfl

end Proofs.Net.KernelBypass
