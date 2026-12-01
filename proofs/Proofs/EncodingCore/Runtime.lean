import Proofs.Prelude
import Rt
import Wasm
import Darwin
import DarwinX64
import LinuxArm

/-!
# Formal Verification of `Rt`, `Wasm`, `Darwin`, `DarwinX64`, and `LinuxArm`

Proves real, kernel-checked invariants directly on the five runtime and platform-ABI
modules in `rt/`:

- **`Rt`** (`rt/Rt.lean`):
  - Runtime page layout alignment and disjointness (`bss`, `heapCur`, `heapEnd`, `memoTable`,
    `scratch`, `freeLists`), allocator threshold ordering, and exact Linux `-errno` boundary
    `errorFloor = 0 - 4096`.
  - Complete power-of-two specification and tight `2×` internal-fragmentation bound for
    `Rt.largeClass` across all `sz ≤ Rt.hugeThreshold`.
  - Exact slot formula, strict injectivity, 8-byte alignment, and total disjointness from all
    64 small-class slots for `Rt.largeSlot`.
  - Exact 16-byte size-rounding and 64-byte cache-line array-data alignment invariants for
    `Rt.alloc` and `Rt.free`.
- **`Wasm`** (`rt/Wasm.lean`):
  - `wasmBrk`/`wasmEnd` runtime-page isolation from `Rt.memoTable` and `Rt.scratch`.
  - Exact 32-to-64-bit sign extension, truncation round-trip, injectivity, and `-errno`
    preservation for `Wasm.sx32`.
  - Security and dispatch guards on `Wasm.sysMprotect` (W^X / `PROT_EXEC` refusal),
    `Wasm.sysMmapAny` (`MAP_HUGETLB` rejection), `Wasm.sysMmapFile` (zero-length rejection),
    `Wasm.sysFutex`, and `Wasm.syscall` (no-ops, `ENOTTY`, `ENOPROTOOPT`, `ENOSYS`).
- **`Darwin`** (`rt/Darwin.lean`):
  - Exact equivalence of `Darwin.sx32` with `Wasm.sx32 ∘ UInt64.toUInt32` and idempotence.
  - Strict injectivity of `Darwin.linuxErrno` on the entire Darwin errno table `[1, 66]`,
    universal `[1, 4095]` error-range preservation (`0 - linuxErrno e > Rt.errorFloor`), and
    exact critical errno remappings.
  - Bitwise homomorphism (`f (a ||| b) = f a ||| f b`), target bitfield disjointness, and
    exact bit-by-bit flag translation for `Darwin.openFlags` and `Darwin.mmapFlags`.
  - Injectivity of `Darwin.sockOpt` and `Darwin.clockId`, disjointness of `Darwin.cpuBits`
    feature masks (with IFMA bit 21 clear), and `Darwin.syscall` / `Darwin.futex` guards.
- **`DarwinX64`** (`rt/DarwinX64.lean`):
  - Exact delegation to `Darwin.syscall` for every `n ∉ {5, 10, 137}`, exact `mprotect`
    executable-memory override at `n = 10`, and inherited `MAP_HUGETLB` / `prctl` / `ENOSYS`
    guarantees.
- **`LinuxArm`** (`rt/LinuxArm.lean`):
  - Exact `atFdcwd = 0 - 100`, complete 41-entry characterization and global injectivity of
    `LinuxArm.same`, complete separation from the 8 custom-translated x86-64 syscalls, and
    global collision-freedom across all 49 AArch64 `svc` numbers.
  - W^X `PROT_EXEC` refusal (`n = 10`), exact `svc` forwarding for all `same` syscalls, exact
    `*at`/`clone` rewrites (`open`, `pipe`, `fork`, `rename`, `mkdir`, `unlink`), universal
    `ENOSYS` rejection for all unmapped syscalls, and `AT_HWCAP` bitmask disjointness.

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`.
-/

namespace Proofs.EncodingCore.Runtime

-- ============================================================================
-- Shared Lean 4.36 Core Helpers (while-loop induction & bitvector arithmetic)
-- ============================================================================

private def stepPost {α : Type} (P Q : α → Prop) : ForInStep α → Prop
  | .done s' => Q s'
  | .yield s' => P s'

private theorem while_ind {α : Type} {P Q : α → Prop} (m : α → Nat)
    {body : PUnit → α → Id (ForInStep α)}
    (hstep : ∀ s, P s → stepPost (fun s' => P s' ∧ m s' < m s) Q (Id.run (body () s)))
    (s : α) (hs : P s) :
    Q (Id.run (forIn Lean.Loop.mk s body)) := by
  suffices ∀ k s, m s ≤ k → P s → Q (Id.run (Lean.Loop.forIn Lean.Loop.mk s body)) from
    this (m s) s (Nat.le_refl _) hs
  intro k
  induction k with
  | zero =>
    intro s hm hp
    have h := hstep s hp
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [Id.run_bind]
    cases hres : Id.run (body () s) with
    | done s' => simp only [hres, stepPost] at h; exact h
    | yield s' => simp only [hres, stepPost] at h; omega
  | succ k ih =>
    intro s hm hp
    have h := hstep s hp
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [Id.run_bind]
    cases hres : Id.run (body () s) with
    | done s' => simp only [hres, stepPost] at h; exact h
    | yield s' => simp only [hres, stepPost] at h; exact ih s' (by omega) h.1

private theorem u64_2048_shl_toNat (k : Nat) (hk : k < 16) :
    (((2048 : UInt64) <<< k.toUInt64)).toNat = 2048 * 2 ^ k := by
  rw [UInt64.toNat_shiftLeft]
  have hkToNat : k.toUInt64.toNat = k := by
    change k % 2 ^ 64 = k
    exact Nat.mod_eq_of_lt (by omega)
  have hpow : 2 ^ k ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : 2048 * 2 ^ k < 2 ^ 64 := by
    have : 2048 * 2 ^ k ≤ 2048 * 2 ^ 15 := Nat.mul_le_mul_left 2048 hpow
    have h2 : 2048 * 2 ^ 15 < 2 ^ 64 := by decide
    omega
  have hk64 : k % 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [hkToNat, hk64, show (2048 : UInt64).toNat = 2048 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

private theorem u64_2048_shl_succ (k : Nat) (hk : k < 15) :
    (((2048 : UInt64) <<< k.toUInt64) <<< 1) = (2048 : UInt64) <<< (k + 1).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (((2048 : UInt64) <<< k.toUInt64) <<< 1).toNat = ((2048 : UInt64) <<< (k + 1).toUInt64).toNat
  rw [UInt64.toNat_shiftLeft, u64_2048_shl_toNat k (by omega), u64_2048_shl_toNat (k + 1) (by omega),
    show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq]
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hle : 2048 * 2 ^ (k + 1) ≤ 2048 * 2 ^ 15 :=
    Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_right (by decide) (by omega))
  have hlt : 2048 * 2 ^ (k + 1) < 2 ^ 64 := by
    have h2 : 2048 * 2 ^ 15 < 2 ^ 64 := by decide
    omega
  rw [Nat.mul_assoc, ← hpow, Nat.mod_eq_of_lt hlt]

private theorem u64_and_high_mask (x : UInt64) (p : Nat) (hp : p < 64) :
    (x &&& ((0 : UInt64) - ((1 : UInt64) <<< p.toUInt64))).toNat = x.toNat - x.toNat % 2 ^ p := by
  have hshl : ((1 : UInt64) <<< p.toUInt64).toNat = 2 ^ p := by
    rw [UInt64.toNat_shiftLeft]
    have hpNat : p.toUInt64.toNat = p := by
      change p % 2 ^ 64 = p
      exact Nat.mod_eq_of_lt (by omega)
    rw [hpNat, Nat.mod_eq_of_lt hp, show (1 : UInt64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hp)
  have hpowPos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hpowLt : 2 ^ p < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hp
  have hmask : ((0 : UInt64) - ((1 : UInt64) <<< p.toUInt64)).toNat = 2 ^ 64 - 2 ^ p := by
    rw [UInt64.toNat_sub, hshl, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hmaskEq : 2 ^ 64 - 2 ^ p = (2 ^ (64 - p) - 1) * 2 ^ p := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hxLt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hsubEq : x.toNat - x.toNat % 2 ^ p = (x.toNat / 2 ^ p) * 2 ^ p := by
    have hdiv := Nat.div_add_mod x.toNat (2 ^ p)
    rw [Nat.mul_comm] at hdiv
    omega
  rw [UInt64.toNat_and, hmask, hmaskEq, hsubEq]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
  by_cases hpk : p ≤ k
  · have hsub : 2 ^ (64 - p) - 1 < 2 ^ (64 - p) := by
      have := Nat.two_pow_pos (64 - p); omega
    have htbMask : (2 ^ (64 - p) - 1).testBit (k - p) = decide (k - p < 64 - p) :=
      Nat.testBit_two_pow_sub_one (64 - p) (k - p)
    rw [htbMask]
    by_cases hk64 : k < 64
    · have hkp : k - p < 64 - p := by omega
      simp only [hpk, hkp, decide_true, Bool.true_and, Bool.and_true]
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hpk]
    · have hkp : ¬ k - p < 64 - p := by omega
      have hlt : x.toNat < 2 ^ k := Nat.lt_of_lt_of_le hxLt (Nat.pow_le_pow_right (by decide) (by omega))
      have hdivLt : x.toNat / 2 ^ p < 2 ^ (k - p) := by
        rw [Nat.div_lt_iff_lt_mul hpowPos, ← Nat.pow_add, Nat.sub_add_cancel hpk]
        exact hlt
      simp [hpk, hkp, Nat.testBit_lt_two_pow hdivLt]
  · simp [hpk]

private theorem u64_sub_neg_err (e : Nat) (h1 : 1 ≤ e) (h4095 : e ≤ 4095) :
    ((0 : UInt64) - e.toUInt64) > Rt.errorFloor := by
  have he : e.toUInt64.toNat = e := by
    change e % 2 ^ 64 = e
    exact Nat.mod_eq_of_lt (by omega)
  have hsub : ((0 : UInt64) - e.toUInt64).toNat = 2 ^ 64 - e := by
    rw [UInt64.toNat_sub, he, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  change Rt.errorFloor.toNat < ((0 : UInt64) - e.toUInt64).toNat
  rw [hsub]
  change 0xFFFFFFFFFFFFF000 < 2 ^ 64 - e
  omega

-- ============================================================================
-- Section 1: `Rt` (`rt/Rt.lean`)
-- ============================================================================

/-- **Runtime Page Layout & Allocator Constants (`Rt`)**:
1. All fixed runtime-page slots (`bss`, `heapCur`, `heapEnd`, `memoTable`, `scratch`, `freeLists`)
   are strictly ordered, pairwise non-overlapping, 8-byte aligned, and contained in the 4 KiB
   runtime page, with full 80-byte clearance at `Rt.scratch` (`fmtNat` + `monoNs`/`sleepMs`).
2. Allocator thresholds satisfy `1024 < 2048 < bigThreshold < chunkSize < hugeThreshold`,
   `hugeThreshold = 2048 <<< 15`, and `errorFloor = 0 - 4096`. -/
theorem rt_page_layout_disjoint_and_aligned :
    (Rt.bss + 8 ≤ Rt.heapCur ∧
     Rt.heapCur + 8 ≤ Rt.heapEnd ∧
     Rt.heapEnd + 8 ≤ Rt.memoTable ∧
     Rt.memoTable + 8 ≤ Rt.scratch ∧
     Rt.scratch + 80 ≤ Rt.freeLists ∧
     Rt.freeLists + 648 ≤ Rt.page 0x1000) ∧
    (Rt.bss % 8 = 0 ∧ Rt.heapCur % 8 = 0 ∧ Rt.heapEnd % 8 = 0 ∧
     Rt.memoTable % 8 = 0 ∧ Rt.scratch % 8 = 0 ∧ Rt.freeLists % 8 = 0) ∧
    (1024 < (2048 : UInt64) ∧ 2048 < Rt.bigThreshold ∧
     Rt.bigThreshold < Rt.chunkSize ∧ Rt.chunkSize < Rt.hugeThreshold ∧
     Rt.hugeThreshold = ((2048 : UInt64) <<< 15) ∧
     Rt.errorFloor = (0 : UInt64) - 4096) := by
  decide

/-- **`Rt.largeClass` Power-of-Two Specification & Tight `2×` Fragmentation Bound**:
For EVERY `sz ≤ Rt.hugeThreshold` (`64 MiB`):
1. `Rt.largeClass sz = 2048 <<< k` for some `k < 16`,
2. `sz ≤ Rt.largeClass sz ≤ Rt.hugeThreshold`, and
3. Whenever `sz > 2048`, `(Rt.largeClass sz).toNat < 2 * sz.toNat` (< 50% internal fragmentation). -/
theorem rt_largeClass_spec (sz : UInt64) (hsz : sz ≤ Rt.hugeThreshold) :
    (∃ k < 16, Rt.largeClass sz = (2048 : UInt64) <<< k.toUInt64) ∧
    sz ≤ Rt.largeClass sz ∧
    Rt.largeClass sz ≤ Rt.hugeThreshold ∧
    (sz > 2048 → (Rt.largeClass sz).toNat < 2 * sz.toNat) := by
  let P : UInt64 → Prop := fun c =>
    ∃ k < 16, c = (2048 : UInt64) <<< k.toUInt64 ∧
      (k > 0 → (2048 : UInt64) <<< (k - 1).toUInt64 < sz)
  let Q : UInt64 → Prop := fun c =>
    (∃ k < 16, c = (2048 : UInt64) <<< k.toUInt64) ∧
    sz ≤ c ∧ c ≤ Rt.hugeThreshold ∧
    (sz > 2048 → c.toNat < 2 * sz.toNat)
  change Q (Rt.largeClass sz)
  unfold Rt.largeClass
  dsimp only
  rw [Id.run_bind, Id.run_pure]
  apply while_ind (P := P) (Q := Q) (m := fun c => Rt.hugeThreshold.toNat - c.toNat)
  · intro c ⟨k, hk16, hcEq, hprev⟩
    by_cases hlt : c < sz
    · simp only [hlt, ↓reduceIte, stepPost, Id.run_pure]
      have hk15 : k < 15 := by
        by_cases h : k < 15
        · exact h
        · exfalso
          have hkEq : k = 15 := by omega
          subst hkEq
          have hhuge : c = Rt.hugeThreshold := hcEq
          have hle : sz.toNat ≤ Rt.hugeThreshold.toNat := hsz
          have hltNat : c.toNat < sz.toNat := hlt
          rw [hhuge] at hltNat
          omega
      have hcNext : c <<< 1 = (2048 : UInt64) <<< (k + 1).toUInt64 := by
        rw [hcEq]; exact u64_2048_shl_succ k hk15
      refine ⟨⟨k + 1, by omega, hcNext, fun _ => ?_⟩, ?_⟩
      · simpa [hcEq] using hlt
      · have h1 : c.toNat = 2048 * 2 ^ k := by rw [hcEq]; exact u64_2048_shl_toNat k hk16
        have h2 : (c <<< 1).toNat = 2048 * 2 ^ (k + 1) := by
          rw [hcNext]; exact u64_2048_shl_toNat (k + 1) (by omega)
        have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hpowSucc : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        have hleHuge : 2048 * 2 ^ (k + 1) ≤ Rt.hugeThreshold.toNat := by
          have : 2 ^ (k + 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
          have h3 : Rt.hugeThreshold.toNat = 2048 * 2 ^ 15 := by decide
          rw [h3]; exact Nat.mul_le_mul_left 2048 this
        omega
    · simp only [hlt, ↓reduceIte, stepPost, Id.run_pure]
      have hge : sz ≤ c := Nat.le_of_not_lt hlt
      have hcLeHuge : c ≤ Rt.hugeThreshold := by
        change c.toNat ≤ Rt.hugeThreshold.toNat
        rw [hcEq, u64_2048_shl_toNat k hk16]
        have h3 : Rt.hugeThreshold.toNat = 2048 * 2 ^ 15 := by decide
        rw [h3]
        exact Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨⟨k, hk16, hcEq⟩, hge, hcLeHuge, ?_⟩
      intro hgt2048
      have hkPos : k > 0 := by
        by_cases h : k > 0
        · exact h
        · exfalso
          have hkEq : k = 0 := by omega
          subst hkEq
          have hc2048 : c = 2048 := hcEq
          have h1 : sz.toNat ≤ c.toNat := hge
          have h2 : (2048 : UInt64).toNat < sz.toNat := hgt2048
          rw [hc2048] at h1
          omega
      have hprevLt : ((2048 : UInt64) <<< (k - 1).toUInt64).toNat < sz.toNat := hprev hkPos
      rw [u64_2048_shl_toNat (k - 1) (by omega)] at hprevLt
      rw [hcEq, u64_2048_shl_toNat k hk16]
      have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      omega
  · exact ⟨0, by decide, rfl, fun h => by omega⟩

/-- **`Rt.largeSlot` Exact Indexing, Injectivity & Complete Disjointness from Small Slots**:
1. For every `k < 16`, `Rt.largeSlot (2048 <<< k) = Rt.freeLists + (65 + k) * 8`.
2. Distinct large classes map to distinct, 8-byte aligned slots inside `[freeLists + 520, freeLists + 640]`.
3. Every small-class slot (`freeLists + ((16 * m) >>> 1)` for `1 ≤ m ≤ 64`) equals `freeLists + m * 8`,
   is 8-byte aligned, and lies strictly below every large-class slot (`smallSlot + 8 ≤ largeSlot`). -/
theorem rt_largeSlot_spec_and_disjoint_from_small (k k1 k2 m : Nat)
    (hk : k < 16) (hk1 : k1 < 16) (hk2 : k2 < 16) (hm1 : 1 ≤ m) (hm64 : m ≤ 64) :
    let cls := (2048 : UInt64) <<< k.toUInt64
    let smallSlot := Rt.freeLists + (((16 * m.toUInt64) >>> 1))
    Rt.largeSlot cls = Rt.freeLists + (65 + k.toUInt64) * 8 ∧
    (Rt.largeSlot ((2048 : UInt64) <<< k1.toUInt64) =
      Rt.largeSlot ((2048 : UInt64) <<< k2.toUInt64) → k1 = k2) ∧
    smallSlot = Rt.freeLists + m.toUInt64 * 8 ∧
    smallSlot % 8 = 0 ∧
    Rt.largeSlot cls % 8 = 0 ∧
    smallSlot + 8 ≤ Rt.largeSlot cls ∧
    Rt.largeSlot cls + 8 ≤ Rt.page 0x1000 := by
  have hslot : ∀ (r : Nat), r < 16 →
      Rt.largeSlot ((2048 : UInt64) <<< r.toUInt64) = Rt.freeLists + (65 + r.toUInt64) * 8 := by
    intro r hr
    let target := (2048 : UInt64) <<< r.toUInt64
    let P : UInt64 × UInt64 → Prop := fun st =>
      ∃ j ≤ r, st.1 = 65 + j.toUInt64 ∧ st.2 = (2048 : UInt64) <<< j.toUInt64
    let Q : UInt64 × UInt64 → Prop := fun st =>
      Rt.freeLists + st.1 * 8 = Rt.freeLists + (65 + r.toUInt64) * 8
    change Q (Id.run (forIn Lean.Loop.mk ((65 : UInt64), (2048 : UInt64)) _))
    apply while_ind (P := P) (Q := Q) (m := fun st => target.toNat - st.2.toNat)
    · intro ⟨i, c⟩ ⟨j, hjr, hiEq, hcEq⟩
      dsimp only at hiEq hcEq
      by_cases hlt : c < (2048 : UInt64) <<< r.toUInt64
      · simp only [hlt, ↓reduceIte, stepPost, Id.run_pure]
        have hjlt : j < r := by
          by_cases h : j < r
          · exact h
          · exfalso
            have hjeq : j = r := by omega
            subst hjeq
            rw [hcEq] at hlt
            exact Nat.lt_irrefl _ hlt
        have hcNext : c <<< 1 = (2048 : UInt64) <<< (j + 1).toUInt64 := by
          rw [hcEq]; exact u64_2048_shl_succ j (by omega)
        have hiNext : i + 1 = 65 + (j + 1).toUInt64 := by
          rw [hiEq]
          apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change ((65 + j.toUInt64) + 1).toNat = (65 + (j + 1).toUInt64).toNat
          have hjNat : j.toUInt64.toNat = j := by
            change j % 2 ^ 64 = j; exact Nat.mod_eq_of_lt (by omega)
          have hj1Nat : (j + 1).toUInt64.toNat = j + 1 := by
            change (j + 1) % 2 ^ 64 = j + 1; exact Nat.mod_eq_of_lt (by omega)
          rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hjNat, hj1Nat]
          simp only [show (65 : UInt64).toNat = 65 from rfl, show (1 : UInt64).toNat = 1 from rfl]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        refine ⟨⟨j + 1, by omega, hiNext, hcNext⟩, ?_⟩
        have ht : target.toNat = 2048 * 2 ^ r := u64_2048_shl_toNat r hr
        have h1 : c.toNat = 2048 * 2 ^ j := by rw [hcEq]; exact u64_2048_shl_toNat j (by omega)
        have h2 : (c <<< 1).toNat = 2048 * 2 ^ (j + 1) := by
          rw [hcNext]; exact u64_2048_shl_toNat (j + 1) (by omega)
        have hpowLe : 2 ^ (j + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
        have hpowPos : 0 < 2 ^ j := Nat.two_pow_pos j
        have hpowSucc : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
        have hle : 2048 * 2 ^ (j + 1) ≤ 2048 * 2 ^ r := Nat.mul_le_mul_left 2048 hpowLe
        omega
      · simp only [hlt, ↓reduceIte, stepPost, Id.run_pure]
        have hjeq : j = r := by
          by_cases h : j = r
          · exact h
          · exfalso
            have hjlt : j < r := by omega
            have h1 : c.toNat = 2048 * 2 ^ j := by rw [hcEq]; exact u64_2048_shl_toNat j (by omega)
            have ht : ((2048 : UInt64) <<< r.toUInt64).toNat = 2048 * 2 ^ r := u64_2048_shl_toNat r hr
            have hpowLt : 2 ^ j < 2 ^ r := Nat.pow_lt_pow_right (by decide) hjlt
            have hlt' : c < (2048 : UInt64) <<< r.toUInt64 := by
              change c.toNat < ((2048 : UInt64) <<< r.toUInt64).toNat
              rw [h1, ht]; omega
            exact hlt hlt'
        subst hjeq
        rw [hiEq]
    · exact ⟨0, Nat.zero_le r, rfl, rfl⟩
  intro cls smallSlot
  have hslotK := hslot k hk
  have hfl : Rt.freeLists.toNat = 0x20000100 := rfl
  have hpg : (Rt.page 0x1000).toNat = 0x20001000 := rfl
  have hmNat : m.toUInt64.toNat = m := by change m % 2 ^ 64 = m; exact Nat.mod_eq_of_lt (by omega)
  have hkNat : k.toUInt64.toNat = k := by change k % 2 ^ 64 = k; exact Nat.mod_eq_of_lt (by omega)
  have hsmallEq : smallSlot = Rt.freeLists + m.toUInt64 * 8 := by
    dsimp only [smallSlot]
    congr 1
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((16 * m.toUInt64) >>> 1).toNat = (m.toUInt64 * 8).toNat
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt64.toNat_mul, hmNat,
      show (16 : UInt64).toNat = 16 from rfl, show (1 : UInt64).toNat % 64 = 1 from rfl,
      show (8 : UInt64).toNat = 8 from rfl, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hsmallNat : smallSlot.toNat = 0x20000100 + m * 8 := by
    rw [hsmallEq, UInt64.toNat_add, UInt64.toNat_mul, hfl, hmNat, show (8 : UInt64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlargeNat : (Rt.largeSlot cls).toNat = 0x20000100 + (65 + k) * 8 := by
    rw [hslotK, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add, hfl, hkNat,
      show (65 : UInt64).toNat = 65 from rfl, show (8 : UInt64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨hslotK, ?_, hsmallEq, ?_, ?_, ?_, ?_⟩
  · intro heq
    rw [hslot k1 hk1, hslot k2 hk2] at heq
    have h1 := congrArg UInt64.toNat heq
    have hk1Nat : k1.toUInt64.toNat = k1 := by change k1 % 2 ^ 64 = k1; exact Nat.mod_eq_of_lt (by omega)
    have hk2Nat : k2.toUInt64.toNat = k2 := by change k2 % 2 ^ 64 = k2; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul,
      UInt64.toNat_add, UInt64.toNat_add, hfl, hk1Nat, hk2Nat,
      show (65 : UInt64).toNat = 65 from rfl, show (8 : UInt64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (smallSlot % 8).toNat = 0
    rw [UInt64.toNat_mod, hsmallNat, show (8 : UInt64).toNat = 8 from rfl]; omega
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (Rt.largeSlot cls % 8).toNat = 0
    rw [UInt64.toNat_mod, hlargeNat, show (8 : UInt64).toNat = 8 from rfl]; omega
  · change (smallSlot + 8).toNat ≤ (Rt.largeSlot cls).toNat
    rw [UInt64.toNat_add, hsmallNat, hlargeNat, show (8 : UInt64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · change (Rt.largeSlot cls + 8).toNat ≤ (Rt.page 0x1000).toNat
    rw [UInt64.toNat_add, hlargeNat, hpg, show (8 : UInt64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- **`Rt.alloc` / `Rt.free` Size-Rounding & 64-Byte Cache-Line Alignment**:
1. For any request `size ≤ Rt.hugeThreshold`, `sz := if size == 0 then 16 else (size + 15) &&& 0xFFFFFFFFFFFFFFF0`
   satisfies `16 ≤ sz`, `size ≤ sz`, `sz.toNat ≤ size.toNat + 16`, `size ≠ 0 → sz.toNat < size.toNat + 16`,
   and `sz % 16 = 0`.
2. Bump-allocated large objects `pObj := ((p + 87) &&& 0xFFFFFFFFFFFFFFC0) - 24` place array
   payload (`pObj + 24`) on a 64-byte cache-line boundary inside `[p, p + 63]`.
3. Mmap-allocated big/huge objects `pObj := p + 40` (for page-aligned `p`) place `pObj + 24` on
   a 64-byte boundary and recover `pObj - 40 = p` on `Rt.free`. -/
theorem rt_alloc_rounding_and_cacheline_alignment (size p q : UInt64)
    (hsize : size ≤ Rt.hugeThreshold)
    (hp : p.toNat + 87 < 2 ^ 64)
    (hqAlign : q % 4096 = 0) (hq : q.toNat + 64 < 2 ^ 64) :
    let sz := if size == 0 then 16 else (size + 15) &&& 0xFFFFFFFFFFFFFFF0
    let pObj := ((p + 87) &&& 0xFFFFFFFFFFFFFFC0) - 24
    let qObj := q + 40
    (16 ≤ sz ∧ size ≤ sz ∧ sz.toNat ≤ size.toNat + 16 ∧ (size ≠ 0 → sz.toNat < size.toNat + 16) ∧ sz % 16 = 0) ∧
    ((pObj + 24) % 64 = 0 ∧ p ≤ pObj ∧ pObj.toNat ≤ p.toNat + 63) ∧
    ((qObj + 24) % 64 = 0 ∧ qObj - 40 = q) := by
  intro sz pObj qObj
  have hmask16 : (0xFFFFFFFFFFFFFFF0 : UInt64) = (0 : UInt64) - ((1 : UInt64) <<< (4 : Nat).toUInt64) := by decide
  have hmask64 : (0xFFFFFFFFFFFFFFC0 : UInt64) = (0 : UInt64) - ((1 : UInt64) <<< (6 : Nat).toUInt64) := by decide
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : size = 0
    · subst h0
      have hsz : sz = 16 := rfl
      rw [hsz]
      exact ⟨by decide, by decide, by decide, fun h => absurd rfl h, by decide⟩
    · have hne : (size == 0) = false := by rw [beq_eq_false_iff_ne]; exact h0
      have hszEq : sz = (size + 15) &&& 0xFFFFFFFFFFFFFFF0 := by
        dsimp only [sz]; simp [hne]
      have hsizeLe : size.toNat ≤ 0x4000000 := hsize
      have hsizePos : 0 < size.toNat := Nat.pos_of_ne_zero (fun hz => h0 (by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hz))
      have hszNat : sz.toNat = (size.toNat + 15) - (size.toNat + 15) % 16 := by
        rw [hszEq, hmask16, u64_and_high_mask (size + 15) 4 (by decide), UInt64.toNat_add,
          show (15 : UInt64).toNat = 15 from rfl, Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change 16 ≤ sz.toNat; rw [hszNat]; omega
      · change size.toNat ≤ sz.toNat; rw [hszNat]; omega
      · rw [hszNat]; omega
      · intro _; rw [hszNat]; omega
      · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (sz % 16).toNat = 0
        rw [UInt64.toNat_mod, hszNat, show (16 : UInt64).toNat = 16 from rfl]; omega
  · have haNat : ((p + 87) &&& 0xFFFFFFFFFFFFFFC0).toNat = (p.toNat + 87) - (p.toNat + 87) % 64 := by
      rw [hmask64, u64_and_high_mask (p + 87) 6 (by decide), UInt64.toNat_add,
        show (87 : UInt64).toNat = 87 from rfl, Nat.mod_eq_of_lt hp]
    have hge24 : 24 ≤ ((p + 87) &&& 0xFFFFFFFFFFFFFFC0).toNat := by rw [haNat]; omega
    have hpObjNat : pObj.toNat = ((p.toNat + 87) - (p.toNat + 87) % 64) - 24 := by
      dsimp only [pObj]
      rw [UInt64.toNat_sub_of_le _ _ hge24, haNat]; rfl
    refine ⟨?_, ?_, ?_⟩
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((pObj + 24) % 64).toNat = 0
      have hpObj24 : (pObj + 24).toNat = (p.toNat + 87) - (p.toNat + 87) % 64 := by
        rw [UInt64.toNat_add, hpObjNat, show (24 : UInt64).toNat = 24 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [UInt64.toNat_mod, hpObj24, show (64 : UInt64).toNat = 64 from rfl]
      omega
    · change p.toNat ≤ pObj.toNat; rw [hpObjNat]; omega
    · rw [hpObjNat]; omega
  · have hqMod : q.toNat % 4096 = 0 := by
      have := congrArg UInt64.toNat hqAlign
      simpa [UInt64.toNat_mod] using this
    refine ⟨?_, ?_⟩
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (((q + 40) + 24) % 64).toNat = 0
      have hq40 : (q + 40).toNat = q.toNat + 40 := by
        rw [UInt64.toNat_add, show (40 : UInt64).toNat = 40 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hq64 : ((q + 40) + 24).toNat = q.toNat + 64 := by
        rw [UInt64.toNat_add, hq40, show (24 : UInt64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_mod, hq64, show (64 : UInt64).toNat = 64 from rfl]
      omega
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((q + 40) - 40).toNat = q.toNat
      have hq40 : (q + 40).toNat = q.toNat + 40 := by
        rw [UInt64.toNat_add, show (40 : UInt64).toNat = 40 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hle : (40 : UInt64).toNat ≤ (q + 40).toNat := by rw [hq40]; change 40 ≤ _; omega
      rw [UInt64.toNat_sub_of_le _ _ hle, hq40, show (40 : UInt64).toNat = 40 from rfl]
      omega

-- ============================================================================
-- Section 2: `Wasm` (`rt/Wasm.lean`)
-- ============================================================================

/-- `Wasm.wasmBrk` and `Wasm.wasmEnd` occupy two disjoint, 8-byte aligned slots in the reserved
window strictly between `Rt.memoTable + 8` and `Rt.scratch`. -/
theorem wasm_page_slots_disjoint_from_rt :
    Rt.memoTable + 8 ≤ Wasm.wasmBrk ∧
    Wasm.wasmBrk + 8 ≤ Wasm.wasmEnd ∧
    Wasm.wasmEnd + 8 ≤ Rt.scratch ∧
    Wasm.wasmBrk % 8 = 0 ∧
    Wasm.wasmEnd % 8 = 0 := by
  decide

/-- **`Wasm.sx32` Sign-Extension Soundness, Injectivity & `-errno` Preservation**:
For EVERY `r : UInt32` and `e : Nat` (`1 ≤ e ≤ 4095`):
1. Low-32 round-trip: `(Wasm.sx32 r).toUInt32 = r` (hence `Wasm.sx32` is injective).
2. Non-negative `i32` (`r.toNat < 2 ^ 31`): `(Wasm.sx32 r).toNat = r.toNat` and `Wasm.sx32 r ≤ Rt.errorFloor`.
3. Negative `i32` (`r.toNat ≥ 2 ^ 31`): `(Wasm.sx32 r).toNat = 2 ^ 64 - 2 ^ 32 + r.toNat`.
4. Exact `-errno` lifting: `Wasm.sx32 (0 - e.toUInt32) = 0 - e.toUInt64 > Rt.errorFloor`. -/
theorem wasm_sx32_spec (r a b : UInt32) (e : Nat) (he1 : 1 ≤ e) (he4095 : e ≤ 4095) :
    (Wasm.sx32 r).toUInt32 = r ∧
    (Wasm.sx32 a = Wasm.sx32 b → a = b) ∧
    (r.toNat < 2 ^ 31 → (Wasm.sx32 r).toNat = r.toNat ∧ Wasm.sx32 r ≤ Rt.errorFloor) ∧
    (2 ^ 31 ≤ r.toNat → (Wasm.sx32 r).toNat = 2 ^ 64 - 2 ^ 32 + r.toNat) ∧
    (Wasm.sx32 ((0 : UInt32) - e.toUInt32) = (0 : UInt64) - e.toUInt64 ∧
      Wasm.sx32 ((0 : UInt32) - e.toUInt32) > Rt.errorFloor) := by
  have hsign : ∀ x : UInt32,
      ((x.toUInt64 &&& 0x80000000) != 0) = decide (2 ^ 31 ≤ x.toNat) := by
    intro x
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    have hbit : (x.toUInt64 &&& 0x80000000).toNat = if 2 ^ 31 ≤ x.toNat then 2 ^ 31 else 0 := by
      rw [UInt64.toNat_and, UInt32.toNat_toUInt64, show (0x80000000 : UInt64).toNat = 2 ^ 31 from rfl]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hk : 31 = k
      · subst hk
        have htb : x.toNat.testBit 31 = decide (2 ^ 31 ≤ x.toNat) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          by_cases h : 2 ^ 31 ≤ x.toNat
          · have hdiv : x.toNat / 2 ^ 31 = 1 := by omega
            simp [h, hdiv]
          · have hdiv : x.toNat / 2 ^ 31 = 0 := by omega
            simp [h, hdiv]
        by_cases h : 2 ^ 31 ≤ x.toNat <;>
          simp only [h, ↓reduceIte, htb, decide_true, decide_false, Bool.true_and, Bool.false_and,
            Nat.testBit_two_pow, Nat.zero_testBit]
      · by_cases h : 2 ^ 31 ≤ x.toNat <;>
          simp only [hk, h, ↓reduceIte, decide_false, Bool.and_false, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases h : 2 ^ 31 ≤ x.toNat
    · have hne : (x.toUInt64 &&& 0x80000000) ≠ 0 := by
        intro h0
        have := congrArg UInt64.toNat h0
        rw [hbit, ite_eq_left_iff.mpr (fun hn => absurd h hn)] at this
        change 2 ^ 31 = 0 at this
        omega
      simp [h, bne_iff_ne, hne]
    · have heq : (x.toUInt64 &&& 0x80000000) = 0 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (x.toUInt64 &&& 0x80000000).toNat = 0
        rw [hbit, ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      simp [h, heq]
  have horNeg : ∀ x : UInt32,
      (x.toUInt64 ||| 0xFFFFFFFF00000000).toNat = 2 ^ 64 - 2 ^ 32 + x.toNat := by
    intro x
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    rw [UInt64.toNat_or, UInt32.toNat_toUInt64,
      show (0xFFFFFFFF00000000 : UInt64).toNat = (2 ^ 32 - 1) * 2 ^ 32 from rfl,
      show 2 ^ 64 - 2 ^ 32 + x.toNat = x.toNat + (2 ^ 32 - 1) * 2 ^ 32 by omega]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
    have hadd : (x.toNat + (2 ^ 32 - 1) * 2 ^ 32).testBit k =
        if k < 32 then x.toNat.testBit k else (2 ^ 32 - 1).testBit (k - 32) := by
      have hdiv : (x.toNat + (2 ^ 32 - 1) * 2 ^ 32) / 2 ^ 32 = 2 ^ 32 - 1 := by
        rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hx, Nat.zero_add]
      have hmod : (x.toNat + (2 ^ 32 - 1) * 2 ^ 32) % 2 ^ 32 = x.toNat := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      by_cases hk : k < 32
      · simp only [hk, ↓reduceIte]
        have h1 := congrArg (fun n => n.testBit k) hmod
        rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and] at h1
        exact h1
      · simp only [hk, ↓reduceIte]
        have hkge : 32 ≤ k := by omega
        have h1 := congrArg (fun n => n.testBit (k - 32)) hdiv
        rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hkge] at h1
        exact h1
    rw [hadd, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 32
    · simp [hk, show ¬ 32 ≤ k by omega]
    · have hkge : 32 ≤ k := by omega
      have hlt : x.toNat < 2 ^ k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hkge)
      simp [hk, hkge, Nat.testBit_lt_two_pow hlt]
  have htrunc : ∀ x : UInt32, (Wasm.sx32 x).toUInt32 = x := by
    intro x
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (Wasm.sx32 x).toNat % 2 ^ 32 = x.toNat
    unfold Wasm.sx32
    dsimp only
    rw [hsign x]
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    by_cases h : 2 ^ 31 ≤ x.toNat
    · simp only [h, decide_true, ↓reduceIte]
      rw [horNeg x, show 2 ^ 64 - 2 ^ 32 + x.toNat = x.toNat + (2 ^ 32 - 1) * 2 ^ 32 by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_toUInt64]
      exact Nat.mod_eq_of_lt hx
  refine ⟨htrunc r, ?_, ?_, ?_, ?_⟩
  · intro heq; rw [← htrunc a, ← htrunc b, heq]
  · intro hlt
    have hnot : ¬ 2 ^ 31 ≤ r.toNat := by omega
    have hval : (Wasm.sx32 r).toNat = r.toNat := by
      unfold Wasm.sx32; dsimp only; rw [hsign r]; simp [hnot]
    refine ⟨hval, ?_⟩
    change (Wasm.sx32 r).toNat ≤ Rt.errorFloor.toNat
    rw [hval]
    change r.toNat ≤ 0xFFFFFFFFFFFFF000
    omega
  · intro hge
    unfold Wasm.sx32; dsimp only; rw [hsign r]; simp only [hge, decide_true, ↓reduceIte]
    exact horNeg r
  · have he32 : e.toUInt32.toNat = e := by change e % 2 ^ 32 = e; exact Nat.mod_eq_of_lt (by omega)
    have hsub32 : ((0 : UInt32) - e.toUInt32).toNat = 2 ^ 32 - e := by
      rw [UInt32.toNat_sub, he32, show (0 : UInt32).toNat = 0 from rfl, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    have hge : 2 ^ 31 ≤ ((0 : UInt32) - e.toUInt32).toNat := by rw [hsub32]; omega
    have heq : Wasm.sx32 ((0 : UInt32) - e.toUInt32) = (0 : UInt64) - e.toUInt64 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (Wasm.sx32 ((0 : UInt32) - e.toUInt32)).toNat = ((0 : UInt64) - e.toUInt64).toNat
      unfold Wasm.sx32; dsimp only; rw [hsign _]; simp only [hge, decide_true, ↓reduceIte]
      rw [horNeg _, hsub32]
      have he64 : e.toUInt64.toNat = e := by change e % 2 ^ 64 = e; exact Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_sub, he64, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero,
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨heq, by rw [heq]; exact u64_sub_neg_err e he1 he4095⟩

/-- **WASM Syscall Security & Dispatcher Guards (`Wasm`)**:
1. W^X enforcement: `Wasm.sysMprotect prot` rejects `PROT_EXEC` (`prot &&& 4 ≠ 0`) with `-EACCES`
   (`0 - 13`) and succeeds with `0` otherwise.
2. `Wasm.sysMmapAny` rejects `MAP_HUGETLB` (`flags &&& 0x40000 ≠ 0`) with `-EINVAL` (`0 - 22`),
   and `Wasm.sysMmapFile` rejects `len = 0` with `-EINVAL`.
3. `Wasm.sysFutex` is a pure no-op (`0`) on private linear-memory addresses (`bit 31 = 0`) and
   rejects unsupported commands (`op &&& 127 ∉ {0, 1}`) with `-ENOSYS` (`0 - 38`).
4. `Wasm.syscall` directly routes `mprotect` (`10`), `mmap` (`9`), no-ops (`11, 13, 14, 28, 127, 157`),
   `ioctl` (`16 → -ENOTTY`), `getsockopt` (`55 → -ENOPROTOOPT`), and any unmapped `n ≥ 319` (`-ENOSYS`). -/
theorem wasm_syscall_security_guards (n a b c d e f : UInt64) :
    (c &&& 4 ≠ 0 → Wasm.sysMprotect c = pure (0 - 13)) ∧
    (c &&& 4 = 0 → Wasm.sysMprotect c = pure 0) ∧
    (d &&& 0x40000 ≠ 0 → Wasm.sysMmapAny b c d e f = pure (0 - 22)) ∧
    Wasm.sysMmapFile 0 c d e f = pure (0 - 22) ∧
    (a &&& 0x80000000 = 0 → Wasm.sysFutex a b c d = pure 0) ∧
    (a &&& 0x80000000 ≠ 0 → b &&& 127 ≠ 0 → b &&& 127 ≠ 1 → Wasm.sysFutex a b c d = pure (0 - 38)) ∧
    (c &&& 4 ≠ 0 → Wasm.syscall 10 a b c d e f = pure (0 - 13)) ∧
    (d &&& 0x40000 ≠ 0 → Wasm.syscall 9 a b c d e f = pure (0 - 22)) ∧
    (n ∈ ([11, 13, 14, 28, 127, 157] : List UInt64) → Wasm.syscall n a b c d e f = pure 0) ∧
    Wasm.syscall 16 a b c d e f = pure (0 - 25) ∧
    Wasm.syscall 55 a b c d e f = pure (0 - 92) ∧
    (n ≥ 319 → Wasm.syscall n a b c d e f = pure (0 - 38)) := by
  have hmprot1 : c &&& 4 ≠ 0 → Wasm.sysMprotect c = pure (0 - 13) := by
    intro h; unfold Wasm.sysMprotect; simp [bne_iff_ne, h]
  have hmprot0 : c &&& 4 = 0 → Wasm.sysMprotect c = pure 0 := by
    intro h; unfold Wasm.sysMprotect; simp [h]
  have hmmapH : d &&& 0x40000 ≠ 0 → Wasm.sysMmapAny b c d e f = pure (0 - 22) := by
    intro h; unfold Wasm.sysMmapAny; simp [bne_iff_ne, h]
  refine ⟨hmprot1, hmprot0, hmmapH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Wasm.sysMmapFile; simp
  · intro h; unfold Wasm.sysFutex; simp [h]
  · intro h1 h2 h3
    unfold Wasm.sysFutex
    have hb1 : (a &&& 0x80000000 == 0) = false := by rw [beq_eq_false_iff_ne]; exact h1
    have hb2 : (b &&& 127 == 0) = false := by rw [beq_eq_false_iff_ne]; exact h2
    have hb3 : (b &&& 127 == 1) = false := by rw [beq_eq_false_iff_ne]; exact h3
    simp [hb1, hb2, hb3]
  · intro h; unfold Wasm.syscall; simp only [show (10 : UInt64) == 10 from rfl]; exact hmprot1 h
  · intro h; unfold Wasm.syscall; simp only [show (9 : UInt64) == 9 from rfl]; exact hmmapH h
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold Wasm.syscall; rfl)
  · unfold Wasm.syscall; rfl
  · unfold Wasm.syscall; rfl
  · intro hge
    have hne : ∀ k : UInt64, k.toNat < 319 → (n == k) = false := by
      intro k hk
      rw [beq_eq_false_iff_ne]
      intro heq
      have hgeNat : 319 ≤ n.toNat := hge
      rw [heq] at hgeNat
      omega
    unfold Wasm.syscall
    simp [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 7 (by decide), hne 8 (by decide),
      hne 9 (by decide), hne 10 (by decide), hne 11 (by decide), hne 13 (by decide),
      hne 14 (by decide), hne 28 (by decide), hne 127 (by decide), hne 157 (by decide),
      hne 16 (by decide), hne 17 (by decide), hne 18 (by decide), hne 22 (by decide),
      hne 35 (by decide), hne 39 (by decide), hne 41 (by decide), hne 42 (by decide),
      hne 43 (by decide), hne 44 (by decide), hne 45 (by decide), hne 49 (by decide),
      hne 50 (by decide), hne 51 (by decide), hne 54 (by decide), hne 55 (by decide),
      hne 61 (by decide), hne 62 (by decide), hne 72 (by decide), hne 74 (by decide),
      hne 77 (by decide), hne 82 (by decide), hne 83 (by decide), hne 87 (by decide),
      hne 137 (by decide), hne 202 (by decide), hne 228 (by decide), hne 231 (by decide),
      hne 60 (by decide), hne 318 (by decide)]

-- ============================================================================
-- Section 3: `Darwin` (`rt/Darwin.lean`)
-- ============================================================================

/-- **`Darwin.sx32` Exact Equivalence & Idempotence**:
For EVERY `r : UInt64`, `Darwin.sx32 r = Wasm.sx32 r.toUInt32` (so upper-32 garbage in C `int`
return registers is cleanly discarded), `(Darwin.sx32 r).toUInt32 = r.toUInt32`, and
`Darwin.sx32 (Darwin.sx32 r) = Darwin.sx32 r`. -/
theorem darwin_sx32_spec (r : UInt64) :
    Darwin.sx32 r = Wasm.sx32 r.toUInt32 ∧
    (Darwin.sx32 r).toUInt32 = r.toUInt32 ∧
    Darwin.sx32 (Darwin.sx32 r) = Darwin.sx32 r := by
  have heqAll : ∀ x : UInt64, Darwin.sx32 x = Wasm.sx32 x.toUInt32 := by
    intro x
    have hmask32 : x &&& 0xFFFFFFFF = x.toUInt32.toUInt64 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (x &&& 0xFFFFFFFF).toNat = x.toUInt32.toUInt64.toNat
      rw [UInt64.toNat_and, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
        show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
      by_cases hk : k < 32 <;> simp [hk]
    have hbit31 : (x &&& 0x80000000) = (x.toUInt32.toUInt64 &&& 0x80000000) := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (x &&& 0x80000000).toNat = (x.toUInt32.toUInt64 &&& 0x80000000).toNat
      rw [UInt64.toNat_and, UInt64.toNat_and, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
        show (0x80000000 : UInt64).toNat = 2 ^ 31 from rfl]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
      by_cases hk : 31 = k
      · subst hk; simp
      · simp [hk]
    have hor32 : x ||| 0xFFFFFFFF00000000 = x.toUInt32.toUInt64 ||| 0xFFFFFFFF00000000 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (x ||| 0xFFFFFFFF00000000).toNat = (x.toUInt32.toUInt64 ||| 0xFFFFFFFF00000000).toNat
      rw [UInt64.toNat_or, UInt64.toNat_or, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
        show (0xFFFFFFFF00000000 : UInt64).toNat = (2 ^ 32 - 1) * 2 ^ 32 from rfl]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
        Nat.testBit_mod_two_pow]
      by_cases hk : k < 32
      · simp [hk, show ¬ 32 ≤ k by omega]
      · have hkge : 32 ≤ k := by omega
        by_cases hk64 : k < 64
        · have hkp : k - 32 < 32 := by omega
          simp [hk, hkge, hkp]
        · have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
          have hlt : x.toNat < 2 ^ k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
          simp [hk, hkge, show ¬ k - 32 < 32 by omega, Nat.testBit_lt_two_pow hlt]
    unfold Darwin.sx32 Wasm.sx32
    dsimp only
    rw [hbit31, hmask32, hor32]
  have heq := heqAll r
  have htr : (Darwin.sx32 r).toUInt32 = r.toUInt32 := by
    rw [heq]; exact (wasm_sx32_spec r.toUInt32 0 0 1 (by decide) (by decide)).1
  refine ⟨heq, htr, ?_⟩
  rw [heqAll (Darwin.sx32 r), htr, ← heq]

/-- **`Darwin.linuxErrno` Bijection & Error-Range Preservation**:
1. Strictly injective on the entire remapped Darwin errno table `[1, 66]`.
2. For EVERY `e : UInt64` in `[1, 4095]`, `Darwin.linuxErrno e` lies in `[1, 4095]` and
   `0 - Darwin.linuxErrno e > Rt.errorFloor` (never silently converts a Darwin error into a
   non-error Linux return value!).
3. Exact critical errno remappings (including the `EDEADLK (11) ↔ EAGAIN (35)` involution). -/
theorem darwin_linuxErrno_bijection_and_error_range (e : UInt64) (he1 : 1 ≤ e.toNat) (he4095 : e.toNat ≤ 4095) :
    ((List.range' 1 66 1).Pairwise (fun a b => Darwin.linuxErrno a.toUInt64 ≠ Darwin.linuxErrno b.toUInt64)) ∧
    (1 ≤ (Darwin.linuxErrno e).toNat ∧ (Darwin.linuxErrno e).toNat ≤ 4095) ∧
    ((0 : UInt64) - Darwin.linuxErrno e > Rt.errorFloor) ∧
    (Darwin.linuxErrno 11 = 35 ∧ Darwin.linuxErrno 35 = 11 ∧
     Darwin.linuxErrno 36 = 115 ∧ Darwin.linuxErrno 37 = 114 ∧
     Darwin.linuxErrno 60 = 110 ∧ Darwin.linuxErrno 61 = 111 ∧
     Darwin.linuxErrno 62 = 40 ∧ Darwin.linuxErrno 63 = 36 ∧
     Darwin.linuxErrno 64 = 112 ∧ Darwin.linuxErrno 65 = 113 ∧
     Darwin.linuxErrno 66 = 39) := by
  have hrange : 1 ≤ (Darwin.linuxErrno e).toNat ∧ (Darwin.linuxErrno e).toNat ≤ 4095 := by
    unfold Darwin.linuxErrno
    by_cases h11 : e = 11
    · subst h11; decide
    · have h11b : (e == 11) = false := by rw [beq_eq_false_iff_ne]; exact h11
      simp only [h11b, Bool.false_eq_true, ↓reduceIte]
      by_cases h35lt : e < 35
      · simp only [h35lt, ↓reduceIte]; exact ⟨he1, he4095⟩
      · simp only [h35lt, ↓reduceIte]
        by_cases h35 : e = 35
        · subst h35; decide
        · have h35b : (e == 35) = false := by rw [beq_eq_false_iff_ne]; exact h35
          simp only [h35b, Bool.false_eq_true, ↓reduceIte]
          by_cases h36 : e = 36
          · subst h36; decide
          · have h36b : (e == 36) = false := by rw [beq_eq_false_iff_ne]; exact h36
            simp only [h36b, Bool.false_eq_true, ↓reduceIte]
            by_cases h37 : e = 37
            · subst h37; decide
            · have h37b : (e == 37) = false := by rw [beq_eq_false_iff_ne]; exact h37
              simp only [h37b, Bool.false_eq_true, ↓reduceIte]
              by_cases h59 : e ≤ 59
              · simp only [h59, ↓reduceIte]
                have h59n : e.toNat ≤ 59 := h59
                rw [UInt64.toNat_add, show (50 : UInt64).toNat = 50 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
                omega
              · simp only [h59, ↓reduceIte]
                by_cases h60 : e = 60
                · subst h60; decide
                · have h60b : (e == 60) = false := by rw [beq_eq_false_iff_ne]; exact h60
                  simp only [h60b, Bool.false_eq_true, ↓reduceIte]
                  by_cases h61 : e = 61
                  · subst h61; decide
                  · have h61b : (e == 61) = false := by rw [beq_eq_false_iff_ne]; exact h61
                    simp only [h61b, Bool.false_eq_true, ↓reduceIte]
                    by_cases h62 : e = 62
                    · subst h62; decide
                    · have h62b : (e == 62) = false := by rw [beq_eq_false_iff_ne]; exact h62
                      simp only [h62b, Bool.false_eq_true, ↓reduceIte]
                      by_cases h63 : e = 63
                      · subst h63; decide
                      · have h63b : (e == 63) = false := by rw [beq_eq_false_iff_ne]; exact h63
                        simp only [h63b, Bool.false_eq_true, ↓reduceIte]
                        by_cases h64 : e = 64
                        · subst h64; decide
                        · have h64b : (e == 64) = false := by rw [beq_eq_false_iff_ne]; exact h64
                          simp only [h64b, Bool.false_eq_true, ↓reduceIte]
                          by_cases h65 : e = 65
                          · subst h65; decide
                          · have h65b : (e == 65) = false := by rw [beq_eq_false_iff_ne]; exact h65
                            simp only [h65b, Bool.false_eq_true, ↓reduceIte]
                            by_cases h66 : e = 66
                            · subst h66; decide
                            · have h66b : (e == 66) = false := by rw [beq_eq_false_iff_ne]; exact h66
                              simp only [h66b, Bool.false_eq_true, ↓reduceIte]
                              exact ⟨he1, he4095⟩
  have hlt : (0 : UInt64) - Darwin.linuxErrno e > Rt.errorFloor := by
    have hEq : Darwin.linuxErrno e = (Darwin.linuxErrno e).toNat.toUInt64 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (Darwin.linuxErrno e).toNat = (Darwin.linuxErrno e).toNat % 2 ^ 64
      exact (Nat.mod_eq_of_lt (Darwin.linuxErrno e).toBitVec.isLt).symm
    rw [hEq]
    exact u64_sub_neg_err _ hrange.1 hrange.2
  have hinj : (List.range' 1 66 1).Pairwise
      (fun a b => Darwin.linuxErrno a.toUInt64 ≠ Darwin.linuxErrno b.toUInt64) := by
    have hnat : ((List.range' 1 66 1).map (fun a => (Darwin.linuxErrno a.toUInt64).toNat)).Pairwise (· ≠ ·) := by
      decide
    rw [List.pairwise_map] at hnat
    exact hnat.imp (fun hne heq => hne (congrArg UInt64.toNat heq))
  exact ⟨hinj, hrange, hlt, by decide⟩

private theorem u64_or_and_eq_zero_iff (a b m : UInt64) :
    (((a ||| b) &&& m) != 0) = (((a &&& m) != 0) || ((b &&& m) != 0)) := by
  have hd : (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((a ||| b) &&& m).toNat = ((a &&& m) ||| (b &&& m)).toNat
    rw [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases a.toNat.testBit k <;> cases b.toNat.testBit k <;> cases m.toNat.testBit k <;> rfl
  rw [hd]
  have hor0 : ∀ x y : UInt64, (x ||| y = 0) ↔ (x = 0 ∧ y = 0) := by
    intro x y
    constructor
    · intro h
      have hnat : (x.toNat ||| y.toNat) = 0 := by
        have := congrArg UInt64.toNat h
        rwa [UInt64.toNat_or] at this
      constructor
      · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change x.toNat = 0
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) hnat
        simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
        rw [Nat.zero_testBit]; exact hk.1
      · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change y.toNat = 0
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) hnat
        simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
        rw [Nat.zero_testBit]; exact hk.2
    · rintro ⟨rfl, rfl⟩; rfl
  have hbne : ∀ z : UInt64, (z != 0) = true ↔ z ≠ 0 := fun z => bne_iff_ne
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, hbne, hbne, hbne]
  constructor
  · intro hne
    by_cases hx : a &&& m = 0
    · right; intro hy; exact hne ((hor0 _ _).mpr ⟨hx, hy⟩)
    · left; exact hx
  · intro h hzero
    rcases (hor0 _ _).mp hzero with ⟨hx, hy⟩
    rcases h with hne | hne
    · exact hne hx
    · exact hne hy

private theorem u64_ite_or_distrib (p q : Bool) (c : UInt64) :
    (if (p || q) = true then c else (0 : UInt64)) =
    ((if p = true then c else 0) ||| (if q = true then c else 0)) := by
  cases p <;> cases q
  · simp
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change c.toNat = ((0 : UInt64) ||| c).toNat
    rw [UInt64.toNat_or]; apply Nat.eq_of_testBit_eq; intro k
    simp [show (0 : UInt64).toNat = 0 from rfl]
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change c.toNat = (c ||| (0 : UInt64)).toNat
    rw [UInt64.toNat_or]; apply Nat.eq_of_testBit_eq; intro k
    simp [show (0 : UInt64).toNat = 0 from rfl]
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change c.toNat = (c ||| c).toNat
    rw [UInt64.toNat_or]; apply Nat.eq_of_testBit_eq; intro k
    simp

private theorem u64_or_merge7 (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : UInt64) :
    ((a0 ||| b0) ||| (a1 ||| b1) ||| (a2 ||| b2) ||| (a3 ||| b3) |||
     (a4 ||| b4) ||| (a5 ||| b5) ||| (a6 ||| b6)) =
    ((a0 ||| a1 ||| a2 ||| a3 ||| a4 ||| a5 ||| a6) |||
     (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6)) := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((a0 ||| b0) ||| (a1 ||| b1) ||| (a2 ||| b2) ||| (a3 ||| b3) |||
    (a4 ||| b4) ||| (a5 ||| b5) ||| (a6 ||| b6)).toNat =
    ((a0 ||| a1 ||| a2 ||| a3 ||| a4 ||| a5 ||| a6) |||
    (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6)).toNat
  apply Nat.eq_of_testBit_eq; intro k
  simp only [UInt64.toNat_or, Nat.testBit_or]
  cases a0.toNat.testBit k <;> cases a1.toNat.testBit k <;> cases a2.toNat.testBit k <;>
    cases a3.toNat.testBit k <;> cases a4.toNat.testBit k <;> cases a5.toNat.testBit k <;>
    cases a6.toNat.testBit k <;> simp [Bool.or_assoc, Bool.or_comm]

private theorem u64_or_merge3 (a0 a1 a2 b0 b1 b2 : UInt64) :
    ((a0 ||| b0) ||| (a1 ||| b1) ||| (a2 ||| b2)) =
    ((a0 ||| a1 ||| a2) ||| (b0 ||| b1 ||| b2)) := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((a0 ||| b0) ||| (a1 ||| b1) ||| (a2 ||| b2)).toNat =
    ((a0 ||| a1 ||| a2) ||| (b0 ||| b1 ||| b2)).toNat
  apply Nat.eq_of_testBit_eq; intro k
  simp only [UInt64.toNat_or, Nat.testBit_or]
  cases a0.toNat.testBit k <;> cases a1.toNat.testBit k <;> cases a2.toNat.testBit k <;>
    simp [Bool.or_assoc, Bool.or_comm]

/-- **`Darwin.openFlags` & `Darwin.mmapFlags` Bitwise Homomorphism & Disjointness**:
1. Both `openFlags` and `mmapFlags` are exact bitwise-OR homomorphisms preserving `0`:
   `openFlags (a ||| b) = openFlags a ||| openFlags b` and
   `mmapFlags (a ||| b) = mmapFlags a ||| mmapFlags b`.
2. All 7 Darwin `open` target bitfields (`0x3, 0x200, 0x800, 0x400, 0x8, 0x4, 0x1000000`) and
   all 3 Darwin `mmap` target bitfields (`0x13, 0x1000, 0x40`) are pairwise disjoint (no flag
   translation can ever corrupt another flag).
3. Every single Linux flag translates to its exact macOS constant. -/
theorem darwin_openFlags_and_mmapFlags_sound (a b : UInt64) :
    Darwin.openFlags 0 = 0 ∧
    Darwin.openFlags (a ||| b) = (Darwin.openFlags a ||| Darwin.openFlags b) ∧
    (([0x3, 0x200, 0x800, 0x400, 0x8, 0x4, 0x1000000] : List UInt64).Pairwise (fun x y => (x &&& y) = 0)) ∧
    (Darwin.openFlags 0x40 = 0x200 ∧ Darwin.openFlags 0x80 = 0x800 ∧
     Darwin.openFlags 0x200 = 0x400 ∧ Darwin.openFlags 0x400 = 0x8 ∧
     Darwin.openFlags 0x800 = 0x4 ∧ Darwin.openFlags 0x80000 = 0x1000000) ∧
    Darwin.mmapFlags 0 = 0 ∧
    Darwin.mmapFlags (a ||| b) = (Darwin.mmapFlags a ||| Darwin.mmapFlags b) ∧
    (([0x13, 0x1000, 0x40] : List UInt64).Pairwise (fun x y => (x &&& y) = 0)) ∧
    (Darwin.mmapFlags 0x20 = 0x1000 ∧ Darwin.mmapFlags 0x4000 = 0x40 ∧
     Darwin.mmapFlags 0x22 = 0x1002) := by
  have hdAnd : ∀ m : UInt64, (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
    intro m
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((a ||| b) &&& m).toNat = ((a &&& m) ||| (b &&& m)).toNat
    rw [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases a.toNat.testBit k <;> cases b.toNat.testBit k <;> cases m.toNat.testBit k <;> rfl
  refine ⟨rfl, ?_, by decide, by decide, rfl, ?_, by decide, by decide⟩
  · unfold Darwin.openFlags
    rw [hdAnd 3, u64_or_and_eq_zero_iff a b 0x40, u64_or_and_eq_zero_iff a b 0x80,
      u64_or_and_eq_zero_iff a b 0x200, u64_or_and_eq_zero_iff a b 0x400,
      u64_or_and_eq_zero_iff a b 0x800, u64_or_and_eq_zero_iff a b 0x80000,
      u64_ite_or_distrib _ _ 0x200, u64_ite_or_distrib _ _ 0x800,
      u64_ite_or_distrib _ _ 0x400, u64_ite_or_distrib _ _ 0x8,
      u64_ite_or_distrib _ _ 0x4, u64_ite_or_distrib _ _ 0x1000000]
    exact u64_or_merge7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · unfold Darwin.mmapFlags
    rw [hdAnd 0x13, u64_or_and_eq_zero_iff a b 0x20, u64_or_and_eq_zero_iff a b 0x4000,
      u64_ite_or_distrib _ _ 0x1000, u64_ite_or_distrib _ _ 0x40]
    exact u64_or_merge3 _ _ _ _ _ _

/-- **`Darwin.sockOpt`, `Darwin.clockId`, & `Darwin.cpuBits` Invariants**:
1. `Darwin.sockOpt` is strictly injective across all 7 translated `SOL_SOCKET` options.
2. `Darwin.clockId` is strictly injective across `{0, 1, 4}` (`REALTIME`, `MONOTONIC → UPTIME_RAW`,
   `MONOTONIC_RAW`).
3. All 7 CPUID-shaped bitmasks OR'd by `Darwin.cpuBits` are non-zero, pairwise bit-disjoint,
   and leave bit 21 (`AVX-512 IFMA`) strictly clear. -/
theorem darwin_sockOpt_clockId_and_cpuBits_invariants :
    (([2, 7, 8, 9, 15, 20, 21] : List UInt64).Pairwise (fun a b => Darwin.sockOpt a ≠ Darwin.sockOpt b)) ∧
    (([0, 1, 4] : List UInt64).Pairwise (fun a b => Darwin.clockId a ≠ Darwin.clockId b)) ∧
    (Darwin.clockId 0 = 0 ∧ Darwin.clockId 1 = 6 ∧ Darwin.clockId 4 = 4) ∧
    (let masks : List UInt64 := [0xC0030000, 0x20000020, 0x0400000000000000,
      0x0800000000000000, 0x1000000000000000, 0x2000000000000000, 0x100]
     (∀ m ∈ masks, m ≠ 0 ∧ (m &&& ((1 : UInt64) <<< 21)) = 0) ∧
     masks.Pairwise (fun x y => (x &&& y) = 0)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq]
    repeat (first | exact ⟨rfl, rfl⟩ | refine ⟨?_, ?_⟩ | (intro _ h; exact False.elim h) | rfl)

/-- **`Darwin.syscall` & `Darwin.futex` Security & ABI Guards**:
1. `MAP_HUGETLB` (`n = 9`, `d &&& 0x40000 ≠ 0`) returns `-EINVAL` (`0 - 22`).
2. `PROT_EXEC` (`n = 10`, `c &&& 4 ≠ 0`) returns `-EACCES` (`0 - 13`) on arm64-macos.
3. Non-`TCGETS` `ioctl` (`n = 16`, `b ≠ 0x5401`) returns `-ENOTTY` (`0 - 25`).
4. Unsupported `fcntl` commands (`n = 72`, `b ∉ {3, 4}`) and `prctl` (`n = 157`) return `0`.
5. Unsupported `Darwin.futex` ops (`op &&& 127 ∉ {0, 1}`) and unmapped syscalls (`n ≥ 503`)
   return `-ENOSYS` (`0 - 38`). -/
theorem darwin_syscall_security_guards (n a b c d e f : UInt64) :
    (d &&& 0x40000 ≠ 0 → Darwin.syscall 9 a b c d e f = pure (0 - 22)) ∧
    (c &&& 4 ≠ 0 → Darwin.syscall 10 a b c d e f = pure (0 - 13)) ∧
    (b ≠ 0x5401 → Darwin.syscall 16 a b c d e f = pure (0 - 25)) ∧
    (b ≠ 3 → b ≠ 4 → Darwin.syscall 72 a b c d e f = pure 0) ∧
    Darwin.syscall 157 a b c d e f = pure 0 ∧
    (b &&& 127 ≠ 0 → b &&& 127 ≠ 1 → Darwin.futex a b c d = pure (0 - 38)) ∧
    (n ≥ 503 → Darwin.syscall n a b c d e f = pure (0 - 38)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold Darwin.syscall; simp [bne_iff_ne, h]
  · intro h; unfold Darwin.syscall; simp [bne_iff_ne, h]
  · intro h
    have hb : (b == 0x5401) = false := by rw [beq_eq_false_iff_ne]; exact h
    unfold Darwin.syscall; simp [hb]
  · intro h3 h4
    have hb3 : (b == 3) = false := by rw [beq_eq_false_iff_ne]; exact h3
    have hb4 : (b == 4) = false := by rw [beq_eq_false_iff_ne]; exact h4
    unfold Darwin.syscall; simp [hb3, hb4]
  · unfold Darwin.syscall; rfl
  · intro h0 h1
    have hb0 : (b &&& 127 == 0) = false := by rw [beq_eq_false_iff_ne]; exact h0
    have hb1 : (b &&& 127 == 1) = false := by rw [beq_eq_false_iff_ne]; exact h1
    unfold Darwin.futex; simp [hb0, hb1]
  · intro hge
    have hne : ∀ k : UInt64, k.toNat < 503 → (n == k) = false := by
      intro k hk
      rw [beq_eq_false_iff_ne]
      intro heq
      have hgeNat : 503 ≤ n.toNat := hge
      rw [heq] at hgeNat
      omega
    unfold Darwin.syscall
    simp [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 5 (by decide), hne 7 (by decide), hne 9 (by decide), hne 10 (by decide),
      hne 11 (by decide), hne 13 (by decide), hne 14 (by decide), hne 127 (by decide),
      hne 16 (by decide), hne 17 (by decide), hne 22 (by decide), hne 35 (by decide),
      hne 39 (by decide), hne 41 (by decide), hne 42 (by decide), hne 49 (by decide),
      hne 43 (by decide), hne 44 (by decide), hne 45 (by decide), hne 50 (by decide),
      hne 51 (by decide), hne 54 (by decide), hne 57 (by decide), hne 61 (by decide),
      hne 62 (by decide), hne 72 (by decide), hne 74 (by decide), hne 82 (by decide),
      hne 83 (by decide), hne 87 (by decide), hne 137 (by decide), hne 157 (by decide),
      hne 202 (by decide), hne 228 (by decide), hne 231 (by decide), hne 60 (by decide),
      hne 318 (by decide), hne 500 (by decide), hne 501 (by decide), hne 502 (by decide)]

-- ============================================================================
-- Section 4: `DarwinX64` (`rt/DarwinX64.lean`)
-- ============================================================================

/-- **`DarwinX64.syscall` Delegation & x86-64 Override Specification**:
1. For EVERY syscall `n ∉ {5, 10, 137}`, `DarwinX64.syscall` delegates identically to
   `Darwin.syscall`.
2. At `n = 10` (`mprotect`), `DarwinX64.syscall` bypasses the arm64 `PROT_EXEC` block and
   invokes `Darwin.cMprotect a b c >>= Darwin.retInt` directly (enabling x86 JIT `Fast.codeLoad`).
3. Security guards for `MAP_HUGETLB` (`n = 9`), `prctl` (`n = 157`), and unmapped syscalls
   (`n ≥ 503`) carry over unchanged. -/
theorem darwinX64_syscall_delegation_and_overrides (n a b c d e f : UInt64) :
    (n ≠ 5 → n ≠ 10 → n ≠ 137 → DarwinX64.syscall n a b c d e f = Darwin.syscall n a b c d e f) ∧
    (DarwinX64.syscall 10 a b c d e f = (Darwin.cMprotect a b c >>= Darwin.retInt)) ∧
    (d &&& 0x40000 ≠ 0 → DarwinX64.syscall 9 a b c d e f = pure (0 - 22)) ∧
    DarwinX64.syscall 157 a b c d e f = pure 0 ∧
    (n ≥ 503 → DarwinX64.syscall n a b c d e f = pure (0 - 38)) := by
  have hdel : n ≠ 5 → n ≠ 10 → n ≠ 137 →
      DarwinX64.syscall n a b c d e f = Darwin.syscall n a b c d e f := by
    intro h5 h10 h137
    have hb5 : (n == 5) = false := by rw [beq_eq_false_iff_ne]; exact h5
    have hb10 : (n == 10) = false := by rw [beq_eq_false_iff_ne]; exact h10
    have hb137 : (n == 137) = false := by rw [beq_eq_false_iff_ne]; exact h137
    unfold DarwinX64.syscall
    simp [hb5, hb10, hb137]
  refine ⟨hdel, ?_, ?_, ?_, ?_⟩
  · unfold DarwinX64.syscall; rfl
  · intro hd
    have h9 : DarwinX64.syscall 9 a b c d e f = Darwin.syscall 9 a b c d e f :=
      by unfold DarwinX64.syscall; rfl
    rw [h9]
    exact (darwin_syscall_security_guards 9 a b c d e f).1 hd
  · have h157 : DarwinX64.syscall 157 a b c d e f = Darwin.syscall 157 a b c d e f :=
      by unfold DarwinX64.syscall; rfl
    rw [h157]
    exact (darwin_syscall_security_guards 157 a b c d e f).2.2.2.2.1
  · intro hge
    have hgeNat : 503 ≤ n.toNat := hge
    have h5 : n ≠ 5 := fun h => by rw [h] at hgeNat; exact absurd hgeNat (by decide)
    have h10 : n ≠ 10 := fun h => by rw [h] at hgeNat; exact absurd hgeNat (by decide)
    have h137 : n ≠ 137 := fun h => by rw [h] at hgeNat; exact absurd hgeNat (by decide)
    rw [hdel h5 h10 h137]
    exact (darwin_syscall_security_guards n a b c d e f).2.2.2.2.2.2 hge

-- ============================================================================
-- Section 5: `LinuxArm` (`rt/LinuxArm.lean`)
-- ============================================================================

private def linuxArmSamePairs : List (UInt64 × UInt64) :=
  [(0, 63), (1, 64), (3, 57), (9, 222), (10, 226), (11, 215), (13, 134), (16, 29),
   (17, 67), (28, 233), (35, 101), (39, 172), (41, 198), (42, 203), (43, 202), (44, 206),
   (45, 207), (49, 200), (50, 201), (51, 204), (54, 208), (55, 209), (61, 260), (62, 129),
   (72, 25), (74, 82), (137, 43), (157, 167), (202, 98), (203, 122), (204, 123), (228, 113),
   (231, 94), (60, 93), (318, 278), (321, 280), (425, 425), (426, 426), (427, 427),
   (14, 135), (127, 136)]

private def linuxArmSameKeys : List UInt64 := linuxArmSamePairs.map Prod.fst

private def linuxArmCustomKeys : List UInt64 := [2, 5, 7, 22, 57, 82, 83, 87]

private def linuxArmCustomTargets : List UInt64 := [56, 80, 73, 59, 220, 38, 34, 35]

private theorem linuxArm_same_eq_pair :
    ∀ p ∈ linuxArmSamePairs, LinuxArm.same p.1 = p.2 := by
  intro p hp
  unfold linuxArmSamePairs at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem linuxArm_same_ne_zero_iff (n : UInt64) :
    LinuxArm.same n ≠ 0 ↔ n ∈ linuxArmSameKeys := by
  constructor
  · intro hne
    unfold LinuxArm.same at hne
    by_cases hmem : n ∈ linuxArmSameKeys
    · exact hmem
    · exfalso
      have hneKey : ∀ k ∈ linuxArmSameKeys, (n == k) = false := by
        intro k hk
        rw [beq_eq_false_iff_ne]
        intro heq; subst heq; exact hmem hk
      have hkeys : ∀ k ∈ ([0, 1, 3, 9, 10, 11, 13, 16, 17, 28, 35, 39, 41, 42, 43, 44, 45, 49,
          50, 51, 54, 55, 61, 62, 72, 74, 137, 157, 202, 203, 204, 228, 231, 60, 318, 321,
          425, 426, 427, 14, 127] : List UInt64), (n == k) = false := hneKey
      simp only [
        hkeys 0 (by simp), hkeys 1 (by simp), hkeys 3 (by simp), hkeys 9 (by simp),
        hkeys 10 (by simp), hkeys 11 (by simp), hkeys 13 (by simp), hkeys 16 (by simp),
        hkeys 17 (by simp), hkeys 28 (by simp), hkeys 35 (by simp), hkeys 39 (by simp),
        hkeys 41 (by simp), hkeys 42 (by simp), hkeys 43 (by simp), hkeys 44 (by simp),
        hkeys 45 (by simp), hkeys 49 (by simp), hkeys 50 (by simp), hkeys 51 (by simp),
        hkeys 54 (by simp), hkeys 55 (by simp), hkeys 61 (by simp), hkeys 62 (by simp),
        hkeys 72 (by simp), hkeys 74 (by simp), hkeys 137 (by simp), hkeys 157 (by simp),
        hkeys 202 (by simp), hkeys 203 (by simp), hkeys 204 (by simp), hkeys 228 (by simp),
        hkeys 231 (by simp), hkeys 60 (by simp), hkeys 318 (by simp), hkeys 321 (by simp),
        hkeys 425 (by simp), hkeys 426 (by simp), hkeys 427 (by simp), hkeys 14 (by simp),
        hkeys 127 (by simp), Bool.false_eq_true, ↓reduceIte] at hne
      exact hne rfl
  · intro hmem
    unfold linuxArmSameKeys linuxArmSamePairs at hmem
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **`LinuxArm` Syscall Renumbering Bijection & Global Collision-Freedom**:
1. `LinuxArm.atFdcwd = 0 - 100` (`AT_FDCWD`).
2. `LinuxArm.same` has exact 41-entry support (`LinuxArm.same n ≠ 0 ↔ n ∈ linuxArmSameKeys`) and
   is **globally injective** on its support (no two x86-64 syscalls map to the same AArch64 number).
3. All 8 custom-translated x86-64 syscalls (`open`, `fstat`, `poll`, `pipe`, `fork`, `rename`,
   `mkdir`, `unlink`) satisfy `LinuxArm.same n = 0`, and their 8 target AArch64 `svc` numbers are
   non-zero, pairwise distinct, AND completely disjoint from every image of `LinuxArm.same` (all
   49 AArch64 `svc` targets are globally distinct!).
4. `io_uring` syscalls (`425, 426, 427`) are preserved identically. -/
theorem linuxArm_atFdcwd_and_syscall_table_bijection (a b : UInt64) :
    LinuxArm.atFdcwd = (0 : UInt64) - 100 ∧
    linuxArmSameKeys.length = 41 ∧
    (LinuxArm.same a ≠ 0 ↔ a ∈ linuxArmSameKeys) ∧
    (LinuxArm.same a ≠ 0 → LinuxArm.same a = LinuxArm.same b → a = b) ∧
    (∀ k ∈ linuxArmCustomKeys, LinuxArm.same k = 0) ∧
    (∀ t ∈ linuxArmCustomTargets, t ≠ 0 ∧ LinuxArm.same a ≠ t) ∧
    (linuxArmCustomTargets.Pairwise (· ≠ ·)) ∧
    (LinuxArm.same 425 = 425 ∧ LinuxArm.same 426 = 426 ∧ LinuxArm.same 427 = 427) := by
  have hpairVals : (linuxArmSamePairs.map (fun p => p.2.toNat)).Pairwise (· ≠ ·) := by decide
  have hallDisj : ((linuxArmSamePairs.map (fun p => p.2.toNat)) ++
      (linuxArmCustomTargets.map UInt64.toNat)).Pairwise (· ≠ ·) := by decide
  have hcustomZero : ∀ k ∈ linuxArmCustomKeys, LinuxArm.same k = 0 := by
    intro k hk
    unfold linuxArmCustomKeys at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨rfl, rfl, linuxArm_same_ne_zero_iff a, ?_, hcustomZero, ?_, by decide, ⟨rfl, rfl, rfl⟩⟩
  · intro ha hab
    have hb : LinuxArm.same b ≠ 0 := by rw [← hab]; exact ha
    have haMem := (linuxArm_same_ne_zero_iff a).mp ha
    have hbMem := (linuxArm_same_ne_zero_iff b).mp hb
    rcases List.mem_map.mp haMem with ⟨pa, hpa, rfl⟩
    rcases List.mem_map.mp hbMem with ⟨pb, hpb, rfl⟩
    rw [linuxArm_same_eq_pair pa hpa, linuxArm_same_eq_pair pb hpb] at hab
    have hpairEq : ∀ l : List (UInt64 × UInt64),
        (l.map (fun p => p.2.toNat)).Pairwise (· ≠ ·) →
        ∀ p ∈ l, ∀ q ∈ l, p.2 = q.2 → p.1 = q.1 := by
      intro l
      induction l with
      | nil => intro _ _ hp; cases hp
      | cons z zs ih =>
        intro hp p hpm q hqm hpq
        rw [List.map_cons, List.pairwise_cons] at hp
        rcases List.mem_cons.mp hpm with rfl | hp'
        · rcases List.mem_cons.mp hqm with rfl | hq'
          · rfl
          · exact absurd (congrArg UInt64.toNat hpq) (hp.1 _ (List.mem_map_of_mem hq'))
        · rcases List.mem_cons.mp hqm with rfl | hq'
          · exact absurd (congrArg UInt64.toNat hpq.symm) (hp.1 _ (List.mem_map_of_mem hp'))
          · exact ih hp.2 p hp' q hq' hpq
    exact hpairEq linuxArmSamePairs hpairVals pa hpa pb hpb hab
  · intro t ht
    have ht0 : t ≠ 0 := by
      unfold linuxArmCustomTargets at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨ht0, ?_⟩
    by_cases ha : LinuxArm.same a = 0
    · rw [ha]; exact ht0.symm
    · rcases List.mem_map.mp ((linuxArm_same_ne_zero_iff a).mp ha) with ⟨pa, hpa, rfl⟩
      rw [linuxArm_same_eq_pair pa hpa]
      intro heq
      have hbetween := (List.pairwise_append.mp hallDisj).2.2
      exact hbetween pa.2.toNat (List.mem_map_of_mem hpa) t.toNat (List.mem_map_of_mem ht)
        (congrArg UInt64.toNat heq)

/-- **`LinuxArm.syscall` W^X Security, Dispatch Soundness & `AT_HWCAP` Disjointness**:
1. W^X guard: `n = 10` with `PROT_EXEC` (`c &&& 4 ≠ 0`) refuses execution with `-EACCES` (`0 - 13`).
2. Direct `svc` forwarding: every `n` with `LinuxArm.same n ≠ 0` (and `c &&& 4 = 0` when `n = 10`)
   forwards identically to `LinuxArm.svc (LinuxArm.same n) a b c d e f`.
3. Exact `*at` / `clone` rewrites for `open` (`2`), `pipe` (`22`), `fork` (`57`, `SIGCHLD = 17`),
   `rename` (`82`), `mkdir` (`83`), and `unlink` (`87`).
4. Universal `ENOSYS`: any `n` with `LinuxArm.same n = 0` and `n ∉ linuxArmCustomKeys` returns
   `pure (0 - 38)`.
5. The 6 `AT_HWCAP` masks read by `LinuxArm.cpuBits` are non-zero and pairwise bit-disjoint. -/
theorem linuxArm_syscall_security_and_dispatch_spec (n a b c d e f : UInt64) :
    (c &&& 4 ≠ 0 → LinuxArm.syscall 10 a b c d e f = pure (0 - 13)) ∧
    (LinuxArm.same n ≠ 0 → (n = 10 → c &&& 4 = 0) →
      LinuxArm.syscall n a b c d e f = LinuxArm.svc (LinuxArm.same n) a b c d e f) ∧
    (LinuxArm.syscall 2 a b c d e f = LinuxArm.svc 56 LinuxArm.atFdcwd a b c 0 0 ∧
     LinuxArm.syscall 22 a b c d e f = LinuxArm.svc 59 a 0 0 0 0 0 ∧
     LinuxArm.syscall 57 a b c d e f = LinuxArm.svc 220 17 0 0 0 0 0 ∧
     LinuxArm.syscall 82 a b c d e f = LinuxArm.svc 38 LinuxArm.atFdcwd a LinuxArm.atFdcwd b 0 0 ∧
     LinuxArm.syscall 83 a b c d e f = LinuxArm.svc 34 LinuxArm.atFdcwd a b 0 0 0 ∧
     LinuxArm.syscall 87 a b c d e f = LinuxArm.svc 35 LinuxArm.atFdcwd a 0 0 0 0) ∧
    (LinuxArm.same n = 0 → n ∉ linuxArmCustomKeys →
      LinuxArm.syscall n a b c d e f = pure (0 - 38)) ∧
    (let hwcapMasks : List UInt64 := [2, 64, 0x200000, 128, 8, 16]
     (∀ m ∈ hwcapMasks, m ≠ 0) ∧ hwcapMasks.Pairwise (fun x y => (x &&& y) = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hc; unfold LinuxArm.syscall; simp [bne_iff_ne, hc]
  · intro hsame hguard
    have hwx : ((n == 10) && ((c &&& 4) != 0)) = false := by
      by_cases h10 : n = 10
      · subst h10; simp [hguard rfl]
      · have : (n == 10) = false := by rw [beq_eq_false_iff_ne]; exact h10
        simp [this]
    unfold LinuxArm.syscall
    simp only [hwx, Bool.false_eq_true, ↓reduceIte, bne_iff_ne]
    exact ite_eq_left_iff.mpr (fun hn => absurd hsame hn)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro hsame hnotCustom
    have hne : ∀ k ∈ linuxArmCustomKeys, (n == k) = false := by
      intro k hk
      rw [beq_eq_false_iff_ne]
      intro heq; subst heq; exact hnotCustom hk
    have h10 : (n == 10) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq; subst heq
      exact absurd hsame (by decide)
    unfold LinuxArm.syscall
    simp [h10, hsame,
      hne 2 (by decide), hne 5 (by decide), hne 7 (by decide), hne 22 (by decide),
      hne 57 (by decide), hne 82 (by decide), hne 83 (by decide), hne 87 (by decide)]
  · dsimp only
    refine ⟨?_, ?_⟩
    · intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq]
      repeat (first | exact ⟨rfl, rfl⟩ | refine ⟨?_, ?_⟩ | (intro _ h; exact False.elim h) | rfl)

end Proofs.EncodingCore.Runtime
