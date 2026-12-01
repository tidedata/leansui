import Sui.FactsBcs
namespace Facts.Spec
open Facts

def encLE (n k : Nat) : List UInt8 :=
  if k = 0 then [] else (n % 256).toUInt8 :: encLE (n / 256) (k - 1)

def encUleb (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: encUleb (n / 128)

mutual
def enc : Ty → V → List UInt8
  | .u8, .num n => encLE n 1
  | .u16, .num n => encLE n 2
  | .u32, .num n => encLE n 4
  | .u64, .num n => encLE n 8
  | .u128, .bytes x => x.data.toList
  | .u256, .bytes x => x.data.toList
  | .addr, .bytes x => x.data.toList
  | .bool, .bool x => [if x then 1 else 0]
  | .bytes, .bytes x => encUleb x.size ++ x.data.toList
  | .str, .bytes x => encUleb x.size ++ x.data.toList
  | .vec u, xs => encUleb xs.count ++ encN u xs
  | .opt _, .nothing => [0]
  | .opt u, .just v => 1 :: enc u v
  | .pair x y, .pair a c => enc x a ++ enc y c
  | _, _ => []
def encN : Ty → V → List UInt8
  | u, .cons h t => enc u h ++ encN u t
  | _, _ => []
end

mutual
def WT : Ty → V → Prop
  | .u8, .num n => n < 2 ^ 8
  | .u16, .num n => n < 2 ^ 16
  | .u32, .num n => n < 2 ^ 32
  | .u64, .num n => n < 2 ^ 64
  | .u128, .bytes x => x.size = 16
  | .u256, .bytes x => x.size = 32
  | .addr, .bytes x => x.size = 32
  | .bool, .bool _ => True
  | .bytes, .bytes x => x.size ≤ maxLen
  | .str, .bytes x => x.size ≤ maxLen ∧ utf8Ok x = true
  | .vec u, xs => xs.count ≤ maxLen ∧ WTN u xs
  | .opt _, .nothing => True
  | .opt u, .just v => WT u v
  | .pair x y, .pair a c => WT x a ∧ WT y c
  | .unit, .unit => True
  | _, _ => False
def WTN : Ty → V → Prop
  | _, .nil => True
  | u, .cons h t => WT u h ∧ WTN u t
  | _, _ => False
end


abbrev L (b : ByteArray) : List UInt8 := b.data.toList

theorem L_length (b : ByteArray) : (L b).length = b.size := by
  simp [L, ByteArray.size_data]

theorem byte_eq (b : ByteArray) (i : Nat) (h : i < b.size) :
    b[i]! = (L b)[i]'(by rw [L_length]; exact h) := by
  rw [getElem!_pos b i h]
  simp [L, ByteArray.getElem_eq_getElem_data]

theorem drop_byte (b : ByteArray) (i : Nat) (h : i < b.size) :
    (L b).drop i = b[i]! :: (L b).drop (i + 1) := by
  rw [byte_eq b i h]
  exact List.drop_eq_getElem_cons _

/-- From a decomposition of the stream at `i`, the byte at `i` and the rest. -/
theorem byte_of_drop {b : ByteArray} {i : Nat} {x : UInt8} {rest : List UInt8}
    (h : (L b).drop i = x :: rest) : i < b.size ∧ b[i]! = x ∧ (L b).drop (i + 1) = rest := by
  have hi : i < b.size := by
    have := congrArg List.length h
    simp at this
    omega
  refine ⟨hi, ?_, ?_⟩
  · have := drop_byte b i hi
    rw [this] at h
    exact (List.cons.inj h).1
  · have := drop_byte b i hi
    rw [this] at h
    exact (List.cons.inj h).2

theorem toUInt8_toNat (x : UInt8) : x.toNat.toUInt8 = x := by
  simp

theorem toNat_toUInt8 (n : Nat) (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8]; omega

theorem encLE_length (n k : Nat) : (encLE n k).length = k := by
  induction k generalizing n with
  | zero => simp [encLE]
  | succ k ih => rw [encLE]; simp [ih]

theorem leNat_complete (b : ByteArray) (k : Nat) : ∀ (i n : Nat) (suf : List UInt8),
    n < 256 ^ k → (L b).drop i = encLE n k ++ suf → leNat b i k = n := by
  induction k with
  | zero => intro i n suf hn _; rw [leNat]; simp at hn ⊢; omega
  | succ k ih =>
    intro i n suf hn h
    rw [encLE] at h
    simp only [Nat.add_one_ne_zero, ↓reduceIte, List.cons_append, Nat.add_sub_cancel] at h
    obtain ⟨_, hx, hr⟩ := byte_of_drop h
    rw [leNat]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hlt : n / 256 < 256 ^ k := by
      rw [Nat.pow_succ] at hn; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
    rw [ih (i + 1) (n / 256) suf hlt hr, hx, toNat_toUInt8 _ (Nat.mod_lt _ (by decide))]
    omega

theorem leNat_sound (b : ByteArray) (k : Nat) : ∀ (i : Nat), i + k ≤ b.size →
    leNat b i k < 256 ^ k ∧ ∃ suf, (L b).drop i = encLE (leNat b i k) k ++ suf := by
  induction k with
  | zero => intro i _; simp [leNat, encLE]
  | succ k ih =>
    intro i hk
    obtain ⟨hlt, suf, hs⟩ := ih (i + 1) (by omega)
    have hi : i < b.size := by omega
    have hx := (b[i]!).toNat_lt
    rw [leNat]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    refine ⟨?_, suf, ?_⟩
    · rw [Nat.pow_succ]; omega
    · rw [encLE]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.cons_append]
      have e1 : ((b[i]!).toNat + 256 * leNat b (i + 1) k) % 256 = (b[i]!).toNat := by omega
      have e2 : ((b[i]!).toNat + 256 * leNat b (i + 1) k) / 256 = leNat b (i + 1) k := by omega
      rw [e1, e2, toUInt8_toNat, drop_byte b i hi, hs]


theorem encUleb_ne_nil (n : Nat) : encUleb n ≠ [] := by
  rw [encUleb]; split <;> simp

theorem encUleb_head_lt (n : Nat) (h : n < 128) : encUleb n = [n.toUInt8] := by
  rw [encUleb]; simp [h]

theorem ulebGo_complete (b : ByteArray) (fuel : Nat) : ∀ (i n : Nat) (suf : List UInt8),
    n < 128 ^ (fuel + 1) → (L b).drop i = encUleb n ++ suf →
    ulebGo b i (fuel + 1) = some (n, i + (encUleb n).length) := by
  induction fuel with
  | zero =>
    intro i n suf hn h
    simp at hn
    rw [encUleb_head_lt n hn] at h ⊢
    obtain ⟨hi, hx, _⟩ := byte_of_drop h
    rw [ulebGo]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, hi, hx, toNat_toUInt8 n (by omega), hn,
      List.length_singleton]
  | succ fuel ih =>
    intro i n suf hn h
    rw [ulebGo]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hs : n < 128
    · rw [encUleb_head_lt n hs] at h ⊢
      obtain ⟨hi, hx, _⟩ := byte_of_drop h
      simp only [hi, ↓reduceIte, hx, toNat_toUInt8 n (by omega), hs, List.length_singleton]
    · have he : encUleb n = (n % 128 + 128).toUInt8 :: encUleb (n / 128) := by
        rw [encUleb]; simp [hs]
      rw [he] at h ⊢
      simp only [List.cons_append] at h
      obtain ⟨hi, hx, hr⟩ := byte_of_drop h
      have hlt : n / 128 < 128 ^ (fuel + 1) := by
        rw [Nat.pow_succ 128 (fuel + 1)] at hn; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
      have hx' : (b[i]!).toNat = n % 128 + 128 := by rw [hx, toNat_toUInt8 _ (by omega)]
      simp only [hi, ↓reduceIte, hx', ih (i + 1) (n / 128) suf hlt hr]
      have h1 : ¬ (n % 128 + 128 < 128) := by omega
      have h2 : ¬ (n / 128 = 0) := by omega
      simp only [h1, h2, ↓reduceIte, List.length_cons, Option.some.injEq, Prod.mk.injEq]
      omega

theorem ulebGo_sound (b : ByteArray) (fuel : Nat) : ∀ (i n j : Nat),
    ulebGo b i fuel = some (n, j) →
    ∃ suf, (L b).drop i = encUleb n ++ suf ∧ j = i + (encUleb n).length := by
  induction fuel with
  | zero => intro i n j h; rw [ulebGo] at h; simp at h
  | succ fuel ih =>
    intro i n j h
    rw [ulebGo] at h
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
    by_cases hi : i < b.size
    · simp only [hi, ↓reduceIte] at h
      by_cases hs : (b[i]!).toNat < 128
      · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨(L b).drop (i + 1), ?_, ?_⟩
        · rw [encUleb_head_lt _ hs, toUInt8_toNat, drop_byte b i hi]; rfl
        · rw [encUleb_head_lt _ hs]; simp
      · simp only [hs, ↓reduceIte] at h
        split at h
        · simp at h
        · rename_i r j' hr
          by_cases hz : r = 0
          · simp [hz] at h
          · simp only [hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨suf, hd, hj⟩ := ih (i + 1) r j' hr
            have hx := (b[i]!).toNat_lt
            have hn : ¬ ((b[i]!).toNat - 128 + 128 * r < 128) := by omega
            have e1 : ((b[i]!).toNat - 128 + 128 * r) % 128 + 128 = (b[i]!).toNat := by omega
            have e2 : ((b[i]!).toNat - 128 + 128 * r) / 128 = r := by omega
            refine ⟨suf, ?_, ?_⟩
            · rw [encUleb]; simp only [hn, ↓reduceIte, e1, e2, toUInt8_toNat, List.cons_append]
              rw [drop_byte b i hi, hd]
            · rw [encUleb]; simp only [hn, ↓reduceIte, e2, List.length_cons]; omega
    · simp [hi] at h

theorem uleb32_complete (b : ByteArray) (i n : Nat) (suf : List UInt8)
    (hn : n < 2 ^ 32) (h : (L b).drop i = encUleb n ++ suf) :
    uleb32 b i = some (n, i + (encUleb n).length) := by
  rw [uleb32, ulebGo_complete b 4 i n suf (by omega) h]
  simp only [show n < 4294967296 by omega, ↓reduceIte]

theorem uleb32_sound (b : ByteArray) (i n j : Nat) (h : uleb32 b i = some (n, j)) :
    n < 2 ^ 32 ∧ ∃ suf, (L b).drop i = encUleb n ++ suf ∧ j = i + (encUleb n).length := by
  rw [uleb32] at h
  split at h
  · simp at h
  · rename_i n' j' hg
    by_cases hlt : n' < 4294967296
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, ulebGo_sound b 5 i n' j' hg⟩
    · simp [hlt] at h


theorem L_extract (b : ByteArray) (i k : Nat) : L (b.extract i (i + k)) = ((L b).drop i).take k := by
  simp [L, Array.toList_extract, List.take_drop]

theorem L_inj {x y : ByteArray} (h : L x = L y) : x = y := by
  apply ByteArray.ext; exact Array.toList_inj.mp h

theorem split_take (l : List UInt8) (k : Nat) : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm

theorem drop_drop' (b : ByteArray) (i k : Nat) : ((L b).drop i).drop k = (L b).drop (i + k) := by
  simp [List.drop_drop]

/-- Reading `k` bytes at `i`: what they are and what is left. -/
theorem fixed_sound (b : ByteArray) (i k : Nat) (h : i + k ≤ b.size) :
    (L b).drop i = L (b.extract i (i + k)) ++ (L b).drop (i + k) ∧ (b.extract i (i + k)).size = k := by
  constructor
  · rw [L_extract, ← drop_drop']; exact split_take _ _
  · rw [ByteArray.size_extract]; omega

theorem fixed_complete (b : ByteArray) (i : Nat) (x : ByteArray) (suf : List UInt8)
    (hi : i ≤ b.size) (h : (L b).drop i = L x ++ suf) : i + x.size ≤ b.size ∧ b.extract i (i + x.size) = x := by
  have hlen := congrArg List.length h
  simp only [List.length_drop, List.length_append, L_length] at hlen
  refine ⟨by omega, L_inj ?_⟩
  rw [L_extract, h]
  have : x.size = (L x).length := (L_length x).symm
  rw [this, List.take_left]


theorem drop_after {b : ByteArray} {i : Nat} {l rest : List UInt8} (h : (L b).drop i = l ++ rest) :
    (L b).drop (i + l.length) = rest := by
  rw [← drop_drop', h]; simp

theorem le_of_drop {b : ByteArray} {i : Nat} {l rest : List UInt8} (h : (L b).drop i = l ++ rest)
    (hne : l ≠ []) : i + l.length ≤ b.size := by
  have hlen := congrArg List.length h
  simp only [List.length_drop, List.length_append, L_length] at hlen
  have : 0 < l.length := List.length_pos_iff.mpr hne
  omega

theorem flag_sound {b : ByteArray} {i : Nat} {x : Bool} {j : Nat} (h : flag b i = some (x, j)) :
    (L b).drop i = (if x then 1 else 0) :: (L b).drop (i + 1) ∧ j = i + 1 := by
  unfold flag at h
  by_cases hi : i < b.size
  · simp only [hi, ↓reduceIte] at h
    have hd := drop_byte b i hi
    by_cases h0 : (b[i]!).toNat = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, rfl⟩
      rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq, and_true]
      exact UInt8.toNat_inj.mp (by simp [h0])
    · by_cases h1 : (b[i]!).toNat = 1
      · simp only [h1, ↓reduceIte] at h
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, rfl⟩
        rw [hd]; simp only [↓reduceIte, List.cons.injEq, and_true]
        exact UInt8.toNat_inj.mp (by simp [h1])
      · simp [h0, h1] at h
  · simp [hi] at h

theorem flag_complete {b : ByteArray} {i : Nat} (x : Bool) {rest : List UInt8}
    (h : (L b).drop i = (if x then 1 else 0) :: rest) : flag b i = some (x, i + 1) := by
  obtain ⟨hi, hx, _⟩ := byte_of_drop h
  unfold flag
  cases x <;> simp_all

theorem byteVec_sound {b : ByteArray} {i : Nat} {text : Bool} {v : V} {j : Nat}
    (h : byteVec b i text = some (v, j)) :
    ∃ x, v = V.bytes x ∧ x.size ≤ maxLen ∧ (text = true → utf8Ok x = true) ∧
      ∃ suf, (L b).drop i = encUleb x.size ++ L x ++ suf ∧ j = i + (encUleb x.size ++ L x).length := by
  unfold byteVec at h
  split at h
  · simp at h
  · rename_i n j0 hu
    obtain ⟨_, suf0, hd0, rfl⟩ := uleb32_sound b i n j0 hu
    by_cases hc : n ≤ maxLen ∧ i + (encUleb n).length + n ≤ b.size
    · have hc' : (decide (n ≤ maxLen) && decide (i + (encUleb n).length + n ≤ b.size)) = true := by
        simp [hc.1, hc.2]
      simp only [hc', ↓reduceIte] at h
      have hfs := fixed_sound b (i + (encUleb n).length) n hc.2
      by_cases ht : (text && !utf8Ok (b.extract (i + (encUleb n).length) (i + (encUleb n).length + n))) = true
      · simp [ht] at h
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, rfl, by rw [hfs.2]; exact hc.1, ?_, ?_⟩
        · intro htx; simp [htx] at ht; exact ht
        · refine ⟨(L b).drop (i + (encUleb n).length + n), ?_, ?_⟩
          · rw [hfs.2, List.append_assoc, ← hfs.1, drop_after hd0]; exact hd0
          · rw [hfs.2]; simp; omega
    · have hc' : (decide (n ≤ maxLen) && decide (i + (encUleb n).length + n ≤ b.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [hc'] at h


theorem byteVec_complete {b : ByteArray} {i : Nat} {text : Bool} {x : ByteArray} {suf : List UInt8}
    (hx : x.size ≤ maxLen) (ht : text = true → utf8Ok x = true)
    (h : (L b).drop i = encUleb x.size ++ L x ++ suf) :
    byteVec b i text = some (V.bytes x, i + (encUleb x.size ++ L x).length) := by
  rw [List.append_assoc] at h
  have hu := uleb32_complete b i x.size (L x ++ suf) (by unfold maxLen at hx; omega) h
  have hle := le_of_drop h (encUleb_ne_nil _)
  have hd := drop_after h
  obtain ⟨hfit, hext⟩ := fixed_complete b _ x suf hle hd
  unfold byteVec
  rw [hu]
  have hc : (decide (x.size ≤ maxLen) && decide (i + (encUleb x.size).length + x.size ≤ b.size)) = true := by
    simp [hx, hfit]
  simp only [hc, ↓reduceIte, hext]
  have ht' : (text && !utf8Ok x) = false := by cases text <;> simp_all
  simp only [ht', Bool.false_eq_true, ↓reduceIte, List.length_append, L_length]
  congr 2; omega

/-- Soundness of `decN`, given soundness of `dec u`. -/
theorem decN_sound_of (u : Ty)
    (ih : ∀ b i v j, dec u b i = some (v, j) →
      WT u v ∧ ∃ suf, (L b).drop i = enc u v ++ suf ∧ j = i + (enc u v).length) :
    ∀ n b i v j, decN u n b i = some (v, j) →
      WTN u v ∧ v.count = n ∧ ∃ suf, (L b).drop i = encN u v ++ suf ∧ j = i + (encN u v).length := by
  intro n
  induction n with
  | zero =>
    intro b i v j h
    rw [decN] at h; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [WTN], by simp [V.count], ⟨(L b).drop i, by simp [encN], by simp [encN]⟩⟩
  | succ n ihn =>
    intro b i v j h
    rw [decN] at h; simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
    split at h
    · simp at h
    · rename_i x j1 h1
      split at h
      · simp at h
      · rename_i xs k h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w1, suf1, d1, rfl⟩ := ih b i x j1 h1
        obtain ⟨w2, c2, suf2, d2, rfl⟩ := ihn b _ xs k h2
        refine ⟨by simp only [WTN]; exact ⟨w1, w2⟩, by simp [V.count, c2]; omega, suf2, ?_, ?_⟩
        · rw [encN, List.append_assoc, ← d2, drop_after d1]; exact d1
        · simp [encN]; omega

theorem decN_complete_of (u : Ty)
    (ih : ∀ b i v suf, WT u v → (L b).drop i = enc u v ++ suf → dec u b i = some (v, i + (enc u v).length)) :
    ∀ (v : V) b i suf, WTN u v → (L b).drop i = encN u v ++ suf →
      decN u v.count b i = some (v, i + (encN u v).length) := by
  intro v
  induction v with
  | nil => intro b i suf _ _; rw [decN]; simp [V.count, encN]
  | cons h t _ iht =>
    intro b i suf hw hd
    simp only [WTN] at hw
    rw [encN, List.append_assoc] at hd
    have h1 := ih b i h _ hw.1 hd
    have h2 := iht b _ suf hw.2 (drop_after hd)
    rw [decN]
    simp only [V.count, show ¬ (1 + t.count = 0) by omega, ↓reduceIte, h1,
      show 1 + t.count - 1 = t.count by omega, h2, encN, List.length_append]
    congr 2; omega
  | _ => intro b i suf hw _; simp [WTN] at hw


theorem fixedNum_sound {b : ByteArray} {i k : Nat} {v : V} {j : Nat} (h : fixedNum b i k = some (v, j)) :
    ∃ n, v = V.num n ∧ n < 256 ^ k ∧ ∃ suf, (L b).drop i = encLE n k ++ suf ∧ j = i + (encLE n k).length := by
  unfold fixedNum at h
  by_cases hk : i + k ≤ b.size
  · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlt, suf, hd⟩ := leNat_sound b k i hk
    exact ⟨_, rfl, hlt, suf, hd, by rw [encLE_length]⟩
  · simp [hk] at h

theorem fixedNum_complete {b : ByteArray} {i k n : Nat} {suf : List UInt8} (hk : 0 < k) (hn : n < 256 ^ k)
    (h : (L b).drop i = encLE n k ++ suf) : fixedNum b i k = some (V.num n, i + (encLE n k).length) := by
  have hne : encLE n k ≠ [] := by
    intro he; have := congrArg List.length he; rw [encLE_length] at this; simp at this; omega
  have hle := le_of_drop h hne
  rw [encLE_length] at hle ⊢
  unfold fixedNum
  simp only [hle, ↓reduceIte, leNat_complete b k i n suf hn h]

theorem fixedBytes_sound {b : ByteArray} {i k : Nat} {v : V} {j : Nat} (h : fixedBytes b i k = some (v, j)) :
    ∃ x, v = V.bytes x ∧ x.size = k ∧ ∃ suf, (L b).drop i = L x ++ suf ∧ j = i + (L x).length := by
  unfold fixedBytes at h
  by_cases hk : i + k ≤ b.size
  · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hd, hs⟩ := fixed_sound b i k hk
    exact ⟨_, rfl, hs, _, hd, by rw [L_length, hs]⟩
  · simp [hk] at h

theorem fixedBytes_complete {b : ByteArray} {i k : Nat} {x : ByteArray} {suf : List UInt8} (hk : 0 < k)
    (hs : x.size = k) (h : (L b).drop i = L x ++ suf) : fixedBytes b i k = some (V.bytes x, i + (L x).length) := by
  have hne : L x ≠ [] := by
    intro he; have := congrArg List.length he; rw [L_length] at this
    simp only [List.length_nil] at this; omega
  have hle := le_of_drop h hne
  obtain ⟨hfit, hext⟩ := fixed_complete b i x suf (by rw [L_length] at hle; omega) h
  unfold fixedBytes
  rw [← hs]
  simp only [hfit, ↓reduceIte, hext, L_length]

theorem dec_sound (t : Ty) : ∀ b i v j, dec t b i = some (v, j) →
    WT t v ∧ ∃ suf, (L b).drop i = enc t v ++ suf ∧ j = i + (enc t v).length := by
  induction t with
  | u8 =>
    intro b i v j h; rw [dec] at h
    obtain ⟨n, rfl, hn, hd⟩ := fixedNum_sound h
    exact ⟨by simp [WT]; omega, by simpa [enc] using hd⟩
  | u16 =>
    intro b i v j h; rw [dec] at h
    obtain ⟨n, rfl, hn, hd⟩ := fixedNum_sound h
    exact ⟨by simp [WT]; omega, by simpa [enc] using hd⟩
  | u32 =>
    intro b i v j h; rw [dec] at h
    obtain ⟨n, rfl, hn, hd⟩ := fixedNum_sound h
    exact ⟨by simp [WT]; omega, by simpa [enc] using hd⟩
  | u64 =>
    intro b i v j h; rw [dec] at h
    obtain ⟨n, rfl, hn, hd⟩ := fixedNum_sound h
    exact ⟨by simp [WT]; omega, by simpa [enc] using hd⟩
  | u128 =>
    intro b i v j h; rw [dec] at h
    obtain ⟨x, rfl, hs, hd⟩ := fixedBytes_sound h
    exact ⟨by simp [WT, hs], by simpa [enc] using hd⟩
  | u256 =>
    intro b i v j h; rw [dec] at h
    obtain ⟨x, rfl, hs, hd⟩ := fixedBytes_sound h
    exact ⟨by simp [WT, hs], by simpa [enc] using hd⟩
  | addr =>
    intro b i v j h; rw [dec] at h
    obtain ⟨x, rfl, hs, hd⟩ := fixedBytes_sound h
    exact ⟨by simp [WT, hs], by simpa [enc] using hd⟩
  | bool =>
    intro b i v j h; rw [dec] at h
    split at h
    · simp at h
    · rename_i x j0 hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hd, rfl⟩ := flag_sound hf
      exact ⟨by simp [WT], _, by simpa [enc] using hd, by simp [enc]⟩
  | bytes =>
    intro b i v j h; rw [dec] at h
    obtain ⟨x, rfl, hx, _, suf, hd, rfl⟩ := byteVec_sound h
    exact ⟨by simpa [WT] using hx, suf, by simpa [enc] using hd, by simp [enc]⟩
  | str =>
    intro b i v j h; rw [dec] at h
    obtain ⟨x, rfl, hx, hu, suf, hd, rfl⟩ := byteVec_sound h
    exact ⟨by simp [WT]; exact ⟨hx, hu rfl⟩, suf, by simpa [enc] using hd, by simp [enc]⟩
  | vec u ih =>
    intro b i v j h; rw [dec] at h
    split at h
    · simp at h
    · rename_i n j0 hu
      obtain ⟨_, suf0, hd0, rfl⟩ := uleb32_sound b i n j0 hu
      by_cases hm : n ≤ maxLen
      · simp only [hm, ↓reduceIte] at h
        obtain ⟨hw, hc, suf, hd, rfl⟩ := decN_sound_of u ih n b _ v j h
        refine ⟨by simp [WT]; exact ⟨by omega, hw⟩, suf, ?_, ?_⟩
        · simp only [enc, hc, List.append_assoc]; rw [← hd, drop_after hd0]; exact hd0
        · simp [enc, hc]; omega
      · simp [hm] at h
  | opt u ih =>
    intro b i v j h; rw [dec] at h
    split at h
    · simp at h
    · rename_i x j0 hf
      obtain ⟨hd0, rfl⟩ := flag_sound hf
      cases x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp [WT], _, by simpa [enc] using hd0, by simp [enc]⟩
      | true =>
        simp only [↓reduceIte] at h
        split at h
        · simp at h
        · rename_i v' k hv
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hw, suf, hd, rfl⟩ := ih b _ v' k hv
          refine ⟨by simpa [WT] using hw, suf, ?_, by simp [enc]; omega⟩
          simp only [enc, List.cons_append]; rw [hd0, hd]; simp
  | pair x y ihx ihy =>
    intro b i v j h; rw [dec] at h
    split at h
    · simp at h
    · rename_i a j1 h1
      split at h
      · simp at h
      · rename_i c k h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w1, suf1, d1, rfl⟩ := ihx b i a j1 h1
        obtain ⟨w2, suf2, d2, rfl⟩ := ihy b _ c k h2
        refine ⟨by simp only [WT]; exact ⟨w1, w2⟩, suf2, ?_, by simp [enc]; omega⟩
        simp only [enc, List.append_assoc]; rw [← d2, drop_after d1]; exact d1
  | unit =>
    intro b i v j h; rw [dec] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [WT], (L b).drop i, by simp [enc], by simp [enc]⟩


theorem dec_complete (t : Ty) : ∀ b i v suf, WT t v → (L b).drop i = enc t v ++ suf →
    dec t b i = some (v, i + (enc t v).length) := by
  induction t with
  | u8 =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    simp only [enc] at hd ⊢
    exact fixedNum_complete (k := 1) (by decide) (by simpa using hw) hd
  | u16 =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    simp only [enc] at hd ⊢
    exact fixedNum_complete (k := 2) (by decide) (by simpa using hw) hd
  | u32 =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    simp only [enc] at hd ⊢
    exact fixedNum_complete (k := 4) (by decide) (by simpa using hw) hd
  | u64 =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    simp only [enc] at hd ⊢
    exact fixedNum_complete (k := 8) (by decide) (by simpa using hw) hd
  | u128 =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    simp only [enc] at hd ⊢
    exact fixedBytes_complete (k := 16) (by decide) hw hd
  | u256 =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    simp only [enc] at hd ⊢
    exact fixedBytes_complete (k := 32) (by decide) hw hd
  | addr =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    simp only [enc] at hd ⊢
    exact fixedBytes_complete (k := 32) (by decide) hw hd
  | bool =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    rename_i x
    simp only [enc, List.cons_append, List.nil_append] at hd
    rw [flag_complete x hd]; simp [enc]
  | bytes =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    simp only [enc] at hd ⊢
    exact byteVec_complete (text := false) hw (fun h => by cases h) hd
  | str =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    simp only [enc] at hd ⊢
    exact byteVec_complete (text := true) hw.1 (fun _ => hw.2) hd
  | vec u ih =>
    intro b i v suf hw hd; rw [dec]
    simp only [WT] at hw
    simp only [enc, List.append_assoc] at hd
    rw [uleb32_complete b i v.count _ (by unfold maxLen at hw; omega) hd]
    simp only [hw.1, ↓reduceIte]
    rw [decN_complete_of u ih v b _ suf hw.2 (drop_after hd)]
    simp [enc]; omega
  | opt u ih =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    · simp only [enc, List.cons_append, List.nil_append] at hd
      rw [flag_complete false hd]; simp [enc]
    · rename_i v'
      simp only [enc, List.cons_append] at hd
      rw [flag_complete true hd]
      simp only [↓reduceIte]
      obtain ⟨_, _, hr⟩ := byte_of_drop hd
      rw [ih b _ v' suf hw hr]; simp [enc]; omega
  | pair x y ihx ihy =>
    intro b i v suf hw hd; rw [dec]
    cases v <;> simp [WT] at hw
    rename_i a c
    simp only [enc, List.append_assoc] at hd
    rw [ihx b i a _ hw.1 hd]
    simp only
    rw [ihy b _ c suf hw.2 (drop_after hd)]
    simp [enc]; omega
  | unit =>
    intro b i v suf hw _; rw [dec]
    cases v <;> simp [WT] at hw
    simp [enc]

/-- **The strictness theorem.** A whole buffer is accepted as a value of layout `t` exactly when
it is the BCS encoding of a well-typed value: decode ∘ encode is the identity and nothing else
(no other bytes, no trailing bytes) is accepted. -/
theorem decodeFull_iff (t : Ty) (b : ByteArray) (v : V) :
    decodeFull t b = some v ↔ WT t v ∧ b.data.toList = enc t v := by
  constructor
  · intro h
    unfold decodeFull at h
    split at h
    · simp at h
    · rename_i v' j hd
      by_cases hj : j = b.size
      · simp only [hj, ↓reduceIte, Option.some.injEq] at h
        subst h
        obtain ⟨hw, suf, hdrop, hjj⟩ := dec_sound t b 0 v' j hd
        refine ⟨hw, ?_⟩
        have hlen := congrArg List.length hdrop
        simp only [List.drop_zero, List.length_append, L_length] at hlen
        have : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this
        simpa using hdrop
      · simp [hj] at h
  · intro ⟨hw, he⟩
    unfold decodeFull
    rw [dec_complete t b 0 v [] hw (by simpa using he)]
    have : (enc t v).length = b.size := by rw [← he]; exact L_length b
    simp [this]

/-- Decoding what `enc` writes gives the value back. -/
theorem decode_encode (t : Ty) (v : V) (hw : WT t v) :
    decodeFull t (List.toByteArray (enc t v)) = some v :=
  (decodeFull_iff t _ v).mpr ⟨hw, List.toList_data_toByteArray⟩

/-- Trailing bytes are refused: nothing longer than an encoding decodes. -/
theorem no_trailing (t : Ty) (v : V) (hw : WT t v) (extra : List UInt8) (hne : extra ≠ []) :
    decodeFull t (List.toByteArray (enc t v ++ extra)) = none := by
  unfold decodeFull
  rw [dec_complete t _ 0 v extra hw (by simp [L])]
  simpa using hne

end Facts.Spec
