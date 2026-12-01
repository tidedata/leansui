import Sui.FactsDeepBookProof

/-!
# The slices supplied are enough: the answer on them is the answer on the whole book

`quantityOutE_eq` says op 24's walk equals Move's `get_quantity_out` on the book made of the
slices the caller supplied. The chain's book has more slices (every one of the BigVector's
dynamic fields). `getQuantityOut_ext` closes the gap: Move reads a slice only by `df::borrow`,
so when the function returns on the supplied slices, it returns the same thing on every book that
has those slices with the same contents (`Ext`: same depth and root, and every supplied node and
leaf is there unchanged), whatever else the book holds.

Together (`quantityOutE_real`): whenever op 24's walk answers `ok`, its answer is what DeepBook's
`get_quantity_out` returns on the real book, provided the slices it was given are the real ones
(which leanverify proves: each slice object verified, its id derived from `(tree, index)`).
-/

namespace Facts.DB.Spec

open Facts.DB

/-- `u` has every slice of `t`, unchanged. -/
structure Ext (t u : Tree) : Prop where
  depth : u.depth = t.depth
  root : u.root = t.root
  node : ∀ i n, t.node i = some n → u.node i = some n
  leaf : ∀ i l, t.leaf i = some l → u.leaf i = some l

theorem bind_some_iff {α β : Type} {x : Option α} {f : α → Option β} {r : β} :
    x.bind f = some r ↔ ∃ a, x = some a ∧ f a = some r := by
  cases x <;> simp

theorem findMinLeaf_ext {t u : Tree} (e : Ext t u) : ∀ d id r, findMinLeaf t id d = some r → findMinLeaf u id d = some r := by
  intro d
  induction d with
  | zero => intro id r h; simpa [findMinLeaf] using h
  | succ d ih =>
    intro id r h
    simp only [findMinLeaf, Option.bind_eq_bind] at h ⊢
    obtain ⟨s, hs, h2⟩ := bind_some_iff.mp h
    obtain ⟨c, hc, h3⟩ := bind_some_iff.mp h2
    rw [e.node id s hs]
    simp only [Option.bind_some, hc]
    exact ih c r h3

theorem findMaxLeaf_ext {t u : Tree} (e : Ext t u) : ∀ d id r, findMaxLeaf t id d = some r → findMaxLeaf u id d = some r := by
  intro d
  induction d with
  | zero => intro id r h; simpa [findMaxLeaf] using h
  | succ d ih =>
    intro id r h
    simp only [findMaxLeaf, Option.bind_eq_bind] at h ⊢
    obtain ⟨s, hs, h2⟩ := bind_some_iff.mp h
    obtain ⟨c, hc, h3⟩ := bind_some_iff.mp h2
    rw [e.node id s hs]
    simp only [Option.bind_some, hc]
    exact ih c r h3

theorem minSlice_ext {t u : Tree} (e : Ext t u) (r : Nat × Nat) (h : minSlice t = some r) : minSlice u = some r := by
  unfold minSlice at h ⊢
  rw [e.root, e.depth]
  by_cases h0 : t.root = 0
  · simpa [h0] using h
  · simp only [h0, ↓reduceIte, Option.bind_eq_bind] at h ⊢
    obtain ⟨ix, hix, h2⟩ := bind_some_iff.mp h
    obtain ⟨l, hl, h3⟩ := bind_some_iff.mp h2
    rw [findMinLeaf_ext e _ _ ix hix]
    simp only [Option.bind_some, e.leaf ix l hl]
    exact h3

theorem maxSlice_ext {t u : Tree} (e : Ext t u) (r : Nat × Nat) (h : maxSlice t = some r) : maxSlice u = some r := by
  unfold maxSlice at h ⊢
  rw [e.root, e.depth]
  by_cases h0 : t.root = 0
  · simpa [h0] using h
  · simp only [h0, ↓reduceIte, Option.bind_eq_bind] at h ⊢
    obtain ⟨ix, hix, h2⟩ := bind_some_iff.mp h
    obtain ⟨l, hl, h3⟩ := bind_some_iff.mp h2
    rw [findMaxLeaf_ext e _ _ ix hix]
    simp only [Option.bind_some, e.leaf ix l hl]
    exact h3

theorem nextSlice_ext {t u : Tree} (e : Ext t u) (ref off : Nat) (r : Nat × Nat) (h : nextSlice t ref off = some r) :
    nextSlice u ref off = some r := by
  unfold nextSlice at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨l, hl, h2⟩ := bind_some_iff.mp h
  rw [e.leaf ref l hl]
  simpa using h2

theorem prevSlice_ext {t u : Tree} (e : Ext t u) (ref off : Nat) (r : Nat × Nat) (h : prevSlice t ref off = some r) :
    prevSlice u ref off = some r := by
  unfold prevSlice at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  obtain ⟨l, hl, h2⟩ := bind_some_iff.mp h
  rw [e.leaf ref l hl]
  simp only [Option.bind_some]
  by_cases ho : off > 0
  · simpa [ho] using h2
  · simp only [ho, ↓reduceIte] at h2 ⊢
    by_cases hp : l.prev = 0
    · simpa [hp] using h2
    · simp only [hp, ↓reduceIte, Option.bind_eq_bind] at h2 ⊢
      obtain ⟨p, hpl, h3⟩ := bind_some_iff.mp h2
      rw [e.leaf l.prev p hpl]
      simpa using h3

theorem loop_ext {t u : Tree} (e : Ext t u) (isBid : Bool) (rate lot now : Nat) :
    ∀ fuel ref off out left fills r, loop t isBid rate lot now fuel ref off out left fills = some r →
      loop u isBid rate lot now fuel ref off out left fills = some r := by
  intro fuel
  induction fuel with
  | zero => intro ref off out left fills r h; simpa [loop] using h
  | succ fuel ih =>
    intro ref off out left fills r h
    simp only [loop] at h ⊢
    by_cases h0 : ref = 0 ∨ left = 0
    · simpa [h0] using h
    · simp only [h0, ↓reduceIte, Option.bind_eq_bind] at h ⊢
      obtain ⟨l, hl, h2⟩ := bind_some_iff.mp h
      rw [e.leaf ref l hl]
      simp only [Option.bind_some]
      obtain ⟨o, ho, h3⟩ := bind_some_iff.mp h2
      rw [ho]
      simp only [Option.bind_some]
      obtain ⟨cq, hcq, h4⟩ := bind_some_iff.mp h3
      rw [hcq]
      simp only [Option.bind_some]
      have hnext : ∀ x, (if isBid then nextSlice t ref off else prevSlice t ref off) = some x →
          (if isBid then nextSlice u ref off else prevSlice u ref off) = some x := by
        intro x hx
        cases isBid
        · exact prevSlice_ext e ref off x (by simpa using hx)
        · exact nextSlice_ext e ref off x (by simpa using hx)
      by_cases he : now ≤ o.expire
      · simp only [he, ↓reduceIte] at h4 ⊢
        obtain ⟨bo, hbo, h5⟩ := bind_some_iff.mp h4
        rw [hbo]
        simp only [Option.bind_some] at h5 ⊢
        obtain ⟨m, out2, l2⟩ := bo
        simp only at h5 ⊢
        by_cases hm : m = 0
        · simpa [hm] using h5
        · simp only [hm, ↓reduceIte, Option.bind_eq_bind] at h5 ⊢
          obtain ⟨nx, hnx, h6⟩ := bind_some_iff.mp h5
          rw [hnext nx hnx]
          simp only [Option.bind_some] at h6 ⊢
          obtain ⟨r2, o2⟩ := nx
          exact ih r2 o2 out2 l2 (fills + 1) r h6
      · simp only [he, ↓reduceIte, Option.bind_eq_bind] at h4 ⊢
        obtain ⟨nx, hnx, h6⟩ := bind_some_iff.mp h4
        rw [hnext nx hnx]
        simp only [Option.bind_some] at h6 ⊢
        obtain ⟨r2, o2⟩ := nx
        exact ih r2 o2 out left (fills + 1) r h6

theorem finish_ext {bids asks bids' asks' : Tree} (eb : Ext bids bids') (ea : Ext asks asks') (isBid : Bool)
    (minSize lot rate now base quote : Nat) (r : Nat × Nat × Nat)
    (h : finish bids asks isBid minSize lot rate now base quote = some r) :
    finish bids' asks' isBid minSize lot rate now base quote = some r := by
  unfold finish at h ⊢
  cases isBid
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h ⊢
    obtain ⟨p, hp, h2⟩ := bind_some_iff.mp h
    rw [maxSlice_ext eb p hp]
    simp only [Option.bind_some] at h2 ⊢
    obtain ⟨ref, off⟩ := p
    simp only at h2 ⊢
    obtain ⟨w, hw, h3⟩ := bind_some_iff.mp h2
    rw [loop_ext eb false rate lot now 100 ref off 0 base 0 w hw]
    simpa using h3
  · simp only [↓reduceIte, Option.bind_eq_bind] at h ⊢
    obtain ⟨p, hp, h2⟩ := bind_some_iff.mp h
    rw [minSlice_ext ea p hp]
    simp only [Option.bind_some] at h2 ⊢
    obtain ⟨ref, off⟩ := p
    simp only at h2 ⊢
    obtain ⟨w, hw, h3⟩ := bind_some_iff.mp h2
    rw [loop_ext ea true rate lot now 100 ref off 0 quote 0 w hw]
    simpa using h3

/-- **What Move returns on the supplied slices it returns on every book that has them.** -/
theorem getQuantityOut_ext {bids asks bids' asks' : Tree} (eb : Ext bids bids') (ea : Ext asks asks')
    (minSize lot takerFee now base quote : Nat) (r : Nat × Nat × Nat)
    (h : getQuantityOut bids asks minSize lot takerFee now base quote = some r) :
    getQuantityOut bids' asks' minSize lot takerFee now base quote = some r := by
  unfold getQuantityOut at h ⊢
  by_cases ha : decide (base > 0) = decide (quote > 0)
  · simp [ha] at h
  · simp only [ha, ↓reduceIte, Option.bind_eq_bind] at h ⊢
    obtain ⟨rate, hrate, h2⟩ := bind_some_iff.mp h
    rw [hrate]
    simp only [Option.bind_some] at h2 ⊢
    by_cases hb : base > 0
    · simp only [hb, ↓reduceIte, Option.bind_eq_bind] at h2 ⊢
      obtain ⟨den, hden, h3⟩ := bind_some_iff.mp h2
      rw [hden]
      simp only [Option.bind_some] at h3 ⊢
      obtain ⟨tb, htb, h4⟩ := bind_some_iff.mp h3
      rw [htb]
      simp only [Option.bind_some] at h4 ⊢
      by_cases hm : tb < minSize
      · simpa [hm] using h4
      · simp only [hm, ↓reduceIte] at h4 ⊢
        exact finish_ext eb ea _ _ _ _ _ _ _ r h4
    · simp only [hb, ↓reduceIte] at h2 ⊢
      exact finish_ext eb ea _ _ _ _ _ _ _ r h2

/-- **Op 24's walk, when it answers, gives DeepBook's answer on the real book.** For book sides
`bids`, `asks` whose `u64` fields are `u64`s, and any real book `bids'`, `asks'` that has every
slice supplied (unchanged): if `quantityOutE` is `ok a b c _ _`, then Move's `get_quantity_out`
on the real book returns `(a, b, c)`. -/
theorem quantityOutE_real (bids asks : ESide) (hbids : SideOk bids) (hasks : SideOk asks)
    (bids' asks' : Tree) (eb : Ext (view bids) bids') (ea : Ext (view asks) asks')
    (minSize lot takerFee now base quote : Nat) (hfee : takerFee < 2 ^ 64) (hbase : base < 2 ^ 64)
    (hquote : quote < 2 ^ 64) (a b c fills moves : Nat)
    (h : quantityOutE bids asks minSize lot takerFee now base quote = QR.ok a b c fills moves) :
    getQuantityOut bids' asks' minSize lot takerFee now base quote = some (a, b, c) := by
  have e := quantityOutE_eq bids asks hbids hasks minSize lot takerFee now base quote hfee hbase hquote
  rw [h] at e
  exact getQuantityOut_ext eb ea minSize lot takerFee now base quote (a, b, c) (by rw [← e]; rfl)

end Facts.DB.Spec
