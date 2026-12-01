import Sui.FactsDeepBook
import Sui.FactsMathProof

/-!
# `get_quantity_out`, written down from the Move source, and the executable equal to it

`Spec` below is `deepbookv3 packages/deepbook/sources/book/book.move` `get_quantity_out` with
`pay_with_deep = false`, and the `big_vector.move` functions it calls (`min_slice`, `max_slice`,
`next_slice`, `prev_slice`, `find_min_leaf`, `find_max_leaf`, `slice_borrow`), transcribed line by
line over unbounded `Nat` in the `Option` monad, where `none` is a Move abort:

* `u64` `+`, `-`, `%` abort on overflow, underflow, `% 0`;
* `math::mul(x, y) = ((x as u128) * (y as u128) / 1e9) as u64` and
  `math::div(x, y) = ((x as u128) * 1e9 / (y as u128)) as u64` abort when the cast does not fit
  (and `div` on `y = 0`);
* `v[i]` aborts out of range; `df::borrow(&id, ix)` aborts when the field is absent or of another
  type (`Tree.node` / `Tree.leaf` are `none`);
* the `while` loop runs while `!ref.is_null() && quantity_in_left > 0 && current_fills < max_fills`,
  `break`s when `matched_base_quantity == 0`.

**Theorem `quantityOutE_eq`.** For every book side whose orders' quantities are `u64`s (`SideOk`)
and every `u64` taker fee, `quantityOutE` (the 64-bit executable leanc compiles) returns
`ok a b c _ _` exactly when the Move function returns `(a, b, c)`, and `abort` or `need ix` exactly
when it aborts on the book as supplied (`need ix`: slice `ix` is not among the inputs, so
`df::borrow` would abort there; the caller fetches it and asks again).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Facts.DB.Spec

open Facts.DB Facts.U64

-- ------------------------------------------------------------------ Move's u64 operations

def add (a b : Nat) : Option Nat := if a + b < 2 ^ 64 then some (a + b) else none
def sub (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none
def mod (a m : Nat) : Option Nat := if m = 0 then none else some (a % m)
/-- `math::mul`. -/
def mul (x y : Nat) : Option Nat := if x * y / 1000000000 < 2 ^ 64 then some (x * y / 1000000000) else none
/-- `math::div`. -/
def div (x y : Nat) : Option Nat :=
  if y = 0 then none else if x * 1000000000 / y < 2 ^ 64 then some (x * 1000000000 / y) else none

-- ------------------------------------------------------------------ BigVector<Order>

/-- A side of the book as Move sees it: `df::borrow<u64, Slice<u64>>(&self.id, ix)` and
`df::borrow<u64, Slice<Order>>(&self.id, ix)`. -/
structure Tree where
  depth : Nat
  root : Nat
  node : Nat → Option ENode
  leaf : Nat → Option ELeaf

/-- `order.order_id`. -/
def orderId (o : EOrd) : Nat := o.idHi * 2 ^ 64 + o.idLo

/-- `order.price()`: `utils::decode_order_id`: `((order_id >> 64) as u64) & ((1 << 63) - 1)`. -/
def price (o : EOrd) : Nat := orderId o / 2 ^ 64 % 2 ^ 63

/-- `find_min_leaf`'s descent: `slice_id = slice.vals[0]` while `depth > 0`. -/
def findMinLeaf (t : Tree) (id : Nat) : Nat → Option Nat
  | 0 => some id
  | d + 1 => do
    let s ← t.node id
    let c ← s.vals[0]?
    findMinLeaf t c d

/-- `find_max_leaf`'s descent: `slice_id = slice.vals[slice.keys.length()]`. -/
def findMaxLeaf (t : Tree) (id : Nat) : Nat → Option Nat
  | 0 => some id
  | d + 1 => do
    let s ← t.node id
    let c ← s.vals[s.nkeys]?
    findMaxLeaf t c d

/-- `min_slice`. -/
def minSlice (t : Tree) : Option (Nat × Nat) :=
  if t.root = 0 then some (0, 0)
  else do
    let ix ← findMinLeaf t t.root t.depth
    let _leaf ← t.leaf ix
    pure (ix, 0)

/-- `max_slice`: the leaf's offset is `leaf.keys.length() - 1`. -/
def maxSlice (t : Tree) : Option (Nat × Nat) :=
  if t.root = 0 then some (0, 0)
  else do
    let ix ← findMaxLeaf t t.root t.depth
    let leaf ← t.leaf ix
    let off ← sub leaf.nkeys 1
    pure (ix, off)

/-- `next_slice`. -/
def nextSlice (t : Tree) (ref off : Nat) : Option (Nat × Nat) := do
  let slice ← t.leaf ref
  if off + 1 < slice.vals.size then pure (ref, off + 1) else pure (slice.next, 0)

/-- `prev_slice`. -/
def prevSlice (t : Tree) (ref off : Nat) : Option (Nat × Nat) := do
  let slice ← t.leaf ref
  if off > 0 then pure (ref, off - 1)
  else
    let prevSlice := slice.prev
    if prevSlice = 0 then pure (prevSlice, 0)
    else do
      let p ← t.leaf prevSlice
      let prevIndex ← sub p.vals.size 1
      pure (prevSlice, prevIndex)

-- ------------------------------------------------------------------ get_quantity_out

/-- The loop body for a live order, `pay_with_deep = false`: `(matched_base_quantity,
quantity_out, quantity_in_left)`. -/
def body (isBid : Bool) (inputFeeRate lotSize curPrice curQuantity quantityOut quantityInLeft : Nat) :
    Option (Nat × Nat × Nat) := do
  let quantityToMatch ← div quantityInLeft (← add 1000000000 inputFeeRate)
  if isBid then
    let matched0 := min (← div quantityToMatch curPrice) curQuantity
    let matched := matched0 - (← mod matched0 lotSize)
    let quantityOut' ← add quantityOut matched
    let matchedQuote ← mul matched curPrice
    let left1 ← sub quantityInLeft matchedQuote
    let left2 ← sub left1 (← mul matchedQuote inputFeeRate)
    pure (matched, quantityOut', left2)
  else
    let matched0 := min quantityToMatch curQuantity
    let matched := matched0 - (← mod matched0 lotSize)
    let quantityOut' ← add quantityOut (← mul matched curPrice)
    let left1 ← sub quantityInLeft matched
    let left2 ← sub left1 (← mul matched inputFeeRate)
    pure (matched, quantityOut', left2)

/-- The `while` loop; the first argument is `max_fills - current_fills`. Returns
`(quantity_out, quantity_in_left, current_fills)`. -/
def loop (side : Tree) (isBid : Bool) (inputFeeRate lotSize now : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _, _, out, left, fills => some (out, left, fills)
  | fuel + 1, ref, offset, out, left, fills =>
    if ref = 0 ∨ left = 0 then some (out, left, fills)
    else do
      let slice ← side.leaf ref
      let order ← slice.vals[offset]?
      let curPrice := price order
      let curQuantity ← sub order.qty order.filled
      let next := if isBid then nextSlice side ref offset else prevSlice side ref offset
      if now ≤ order.expire then
        let (matched, out', left') ← body isBid inputFeeRate lotSize curPrice curQuantity out left
        if matched = 0 then some (out', left', fills)
        else do
          let (ref', offset') ← next
          loop side isBid inputFeeRate lotSize now fuel ref' offset' out' left' (fills + 1)
      else do
        let (ref', offset') ← next
        loop side isBid inputFeeRate lotSize now fuel ref' offset' out left (fills + 1)

/-- `get_quantity_out` from `let book_side = …` on (after the early return for a base input
below `min_size`). -/
def finish (bids asks : Tree) (isBid : Bool) (minSize lotSize inputFeeRate now baseQuantity quoteQuantity : Nat) :
    Option (Nat × Nat × Nat) := do
  let side := if isBid then asks else bids
  let (ref, offset) ← if isBid then minSlice side else maxSlice side
  let (out, left, _) ← loop side isBid inputFeeRate lotSize now 100 ref offset 0
    (if isBid then quoteQuantity else baseQuantity) 0
  if isBid then
    if out < minSize then pure (baseQuantity, quoteQuantity, 0) else pure (out, left, 0)
  else do
    let executedBase ← sub baseQuantity left
    if executedBase > 0 ∧ executedBase < minSize then pure (baseQuantity, quoteQuantity, 0)
    else pure (left, out, 0)

/-- `book::get_quantity_out(base_quantity, quote_quantity, taker_fee, deep_price, lot_size,
pay_with_deep = false, current_timestamp)`. -/
def getQuantityOut (bids asks : Tree) (minSize lotSize takerFee now baseQuantity quoteQuantity : Nat) :
    Option (Nat × Nat × Nat) :=
  if decide (baseQuantity > 0) = decide (quoteQuantity > 0) then none
  else do
    let isBid := decide (quoteQuantity > 0)
    let inputFeeRate ← mul 1250000000 takerFee
    if baseQuantity > 0 then
      let tradingBase ← div baseQuantity (← add 1000000000 inputFeeRate)
      if tradingBase < minSize then return (baseQuantity, quoteQuantity, 0)
    finish bids asks isBid minSize lotSize inputFeeRate now baseQuantity quoteQuantity

-- ------------------------------------------------------------------ the executable's operations

theorem addE_ok {a b : Nat} (hb : b < 2 ^ 64) : addE a b = add a b := by rw [addE_eq a b hb]; rfl
theorem mulE_ok {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : mulE x y = mul x y := by
  rw [mulE_eq x y hx hy]; rfl
theorem divE_ok {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : divE x y = div x y := by
  rw [divE_eq x y hx hy]; rfl
theorem subE_ok (a b : Nat) : subE a b = sub a b := rfl
theorem modE_ok (a m : Nat) : modE a m = mod a m := rfl

theorem add_lt {a b c : Nat} (h : add a b = some c) : c < 2 ^ 64 := by
  unfold add at h; split at h <;> simp_all
theorem mul_lt {a b c : Nat} (h : mul a b = some c) : c < 2 ^ 64 := by
  unfold mul at h; split at h <;> simp_all
theorem div_lt {a b c : Nat} (h : div a b = some c) : c < 2 ^ 64 := by
  unfold div at h; split at h; · simp at h
  split at h <;> simp_all
theorem sub_le {a b c : Nat} (h : sub a b = some c) : c ≤ a := by
  unfold sub at h; split at h <;> simp_all; omega

theorem body_eq (isBid : Bool) (rate lot pr cur out left : Nat) (hr : rate < 2 ^ 64) (hp : pr < 2 ^ 64)
    (hc : cur < 2 ^ 64) (hl : left < 2 ^ 64) :
    matchOne isBid rate lot pr cur out left = body isBid rate lot pr cur out left := by
  unfold matchOne body
  rw [show FLOAT = 1000000000 from rfl, addE_ok hr]
  cases h1 : add 1000000000 rate with
  | none => simp
  | some den =>
    have hden := add_lt h1
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [divE_ok hl hden]
    cases h2 : div left den with
    | none => simp
    | some qtm =>
      have hq := div_lt h2
      simp only [Option.bind_some]
      cases isBid with
      | true =>
        simp only [↓reduceIte]
        rw [divE_ok hq hp]
        cases h3 : div qtm pr with
        | none => simp
        | some m0 =>
          simp only [Option.bind_some]
          rw [modE_ok]
          cases h4 : mod (min m0 cur) lot with
          | none => simp
          | some r =>
            have hm : min m0 cur - r < 2 ^ 64 := by omega
            simp only [Option.bind_some]
            rw [addE_ok hm]
            cases h5 : add out (min m0 cur - r) with
            | none => simp
            | some out2 =>
              simp only [Option.bind_some]
              rw [mulE_ok hm hp]
              cases h6 : mul (min m0 cur - r) pr with
              | none => simp
              | some mq =>
                have hmq := mul_lt h6
                simp only [Option.bind_some]
                rw [subE_ok]
                cases h7 : sub left mq with
                | none => simp
                | some l1 =>
                  simp only [Option.bind_some]
                  rw [mulE_ok hmq hr]
                  cases h8 : mul mq rate with
                  | none => simp
                  | some fee =>
                    simp only [Option.bind_some]
                    rw [subE_ok]
                    cases sub l1 fee <;> simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [modE_ok]
        cases h4 : mod (min qtm cur) lot with
        | none => simp
        | some r =>
          have hm : min qtm cur - r < 2 ^ 64 := by omega
          simp only [Option.bind_some]
          rw [mulE_ok hm hp]
          cases h5 : mul (min qtm cur - r) pr with
          | none => simp
          | some mq =>
            have hmq := mul_lt h5
            simp only [Option.bind_some]
            rw [addE_ok hmq]
            cases h6 : add out mq with
            | none => simp
            | some out2 =>
              simp only [Option.bind_some]
              rw [subE_ok]
              cases h7 : sub left (min qtm cur - r) with
              | none => simp
              | some l1 =>
                simp only [Option.bind_some]
                rw [mulE_ok hm hr]
                cases h8 : mul (min qtm cur - r) rate with
                | none => simp
                | some fee =>
                  simp only [Option.bind_some]
                  rw [subE_ok]
                  cases sub l1 fee <;> simp


theorem body_bounds {isBid : Bool} {rate lot pr cur out left m out2 l2 : Nat}
    (h : body isBid rate lot pr cur out left = some (m, out2, l2)) : out2 < 2 ^ 64 ∧ l2 ≤ left := by
  unfold body at h
  cases h1 : add 1000000000 rate <;> simp only [h1, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at h
  rename_i den
  cases h2 : div left den <;> simp only [h2, Option.bind_none, Option.bind_some, reduceCtorEq] at h
  rename_i qtm
  cases isBid with
  | true =>
    simp only [↓reduceIte] at h
    cases h3 : div qtm pr <;> simp only [h3, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i m0
    cases h4 : mod (min m0 cur) lot <;> simp only [h4, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i r
    cases h5 : add out (min m0 cur - r) <;> simp only [h5, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i o2
    cases h6 : mul (min m0 cur - r) pr <;> simp only [h6, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i mq
    cases h7 : sub left mq <;> simp only [h7, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i l1
    cases h8 : mul mq rate <;> simp only [h8, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i fee
    cases h9 : sub l1 fee <;> simp only [h9, Option.bind_none, Option.bind_some, reduceCtorEq, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨add_lt h5, Nat.le_trans (sub_le h9) (sub_le h7)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h4 : mod (min qtm cur) lot <;> simp only [h4, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i r
    cases h6 : mul (min qtm cur - r) pr <;> simp only [h6, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i mq
    cases h5 : add out mq <;> simp only [h5, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i o2
    cases h7 : sub left (min qtm cur - r) <;> simp only [h7, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i l1
    cases h8 : mul (min qtm cur - r) rate <;> simp only [h8, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rename_i fee
    cases h9 : sub l1 fee <;> simp only [h9, Option.bind_none, Option.bind_some, reduceCtorEq, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨add_lt h5, Nat.le_trans (sub_le h9) (sub_le h7)⟩

-- ------------------------------------------------------------------ the book side

/-- The book side the executable reads, as Move sees it. -/
def view (s : ESide) : Tree := ⟨s.depth, s.root, s.node, s.leaf⟩

/-- The orders' `quantity` and `order_id` are `u64` / `u128` (what the strict BCS decoder of
`Slice<Order>` guarantees). -/
def SideOk (s : ESide) : Prop :=
  ∀ ix leaf, s.leaf ix = some leaf → ∀ i (h : i < leaf.vals.size),
    leaf.vals[i].qty < 2 ^ 64 ∧ leaf.vals[i].idLo < 2 ^ 64

def _root_.Facts.DB.SP.toOpt : SP → Option (Nat × Nat)
  | SP.pos r o => some (r, o)
  | _ => none

def _root_.Facts.DB.WR.toOpt : WR → Option (Nat × Nat × Nat)
  | WR.ok out left fills _ => some (out, left, fills)
  | _ => none

def _root_.Facts.DB.QR.toOpt : QR → Option (Nat × Nat × Nat)
  | QR.ok a b c _ _ => some (a, b, c)
  | _ => none

theorem price_eq (o : EOrd) (h : o.idLo < 2 ^ 64) : price o = o.price := by
  unfold price orderId EOrd.price P63
  have : (o.idHi * 2 ^ 64 + o.idLo) / 2 ^ 64 = o.idHi := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt h]; simp
  rw [this]

theorem missingLeaf_toOpt (s : ESide) (ix : Nat) :
    SP.toOpt (if missingLeaf s ix then SP.need ix else SP.abort) = none := by
  split <;> rfl

theorem nextPos_eq (s : ESide) (fwd : Bool) (ref off : Nat) (leaf : ELeaf) (hl : s.leaf ref = some leaf) :
    (nextPos s fwd ref off leaf).toOpt =
      (if fwd then nextSlice (view s) ref off else prevSlice (view s) ref off) := by
  unfold nextPos nextSlice prevSlice
  simp only [view, hl, Option.bind_eq_bind, Option.bind_some]
  cases fwd with
  | true => simp only [↓reduceIte]; split <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases ho : off > 0
    · simp only [ho, ↓reduceIte]; rfl
    · simp only [ho, ↓reduceIte]
      by_cases hp : leaf.prev = 0
      · simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, ↓reduceIte]
        cases hq : s.leaf leaf.prev with
        | none => simp only [Option.bind_none]; split <;> rfl
        | some p =>
          simp only [Option.bind_some, sub]
          by_cases hs : p.vals.size ≥ 1
          · simp only [hs, ↓reduceIte]; rfl
          · simp only [hs, ↓reduceIte]; rfl


theorem walk_eq (s : ESide) (hs : SideOk s) (isBid : Bool) (rate lot now : Nat) (hr : rate < 2 ^ 64) :
    ∀ fuel ref off out left fills moves, out < 2 ^ 64 → left < 2 ^ 64 →
      (walkE s isBid rate lot now fuel ref off out left fills moves).toOpt =
        loop (view s) isBid rate lot now fuel ref off out left fills := by
  intro fuel
  induction fuel with
  | zero => intro ref off out left fills moves _ _; rw [walkE]; simp [loop, WR.toOpt]
  | succ fuel ih =>
    intro ref off out left fills moves ho hl
    rw [walkE]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, loop]
    by_cases hr0 : ref = 0
    · simp [hr0, WR.toOpt]
    by_cases hl0 : left = 0
    · simp [hl0, WR.toOpt]
    simp only [hr0, hl0, ↓reduceIte, or_self, view]
    cases hleaf : s.leaf ref with
    | none =>
      simp only [Option.bind_eq_bind, Option.bind_none]
      split <;> rfl
    | some leaf =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      by_cases hoff : off < leaf.vals.size
      · have hord := hs ref leaf hleaf off hoff
        rw [getElem?_pos leaf.vals off hoff]
        simp only [hoff, ↓reduceIte, Option.bind_some, getElem!_pos leaf.vals off hoff]
        generalize hO : leaf.vals[off] = o at hord
        have hnp := nextPos_eq s isBid ref off leaf hleaf
        simp only [view] at hnp
        rw [price_eq o hord.2]
        by_cases hf : o.filled ≤ o.qty
        · simp only [hf, ↓reduceIte, sub, Option.bind_some]
          have hcur : o.qty - o.filled < 2 ^ 64 := by omega
          have hpr : o.price < 2 ^ 64 := by
            unfold EOrd.price P63; have := Nat.mod_lt o.idHi (show 0 < 9223372036854775808 by decide); omega
          by_cases he : now ≤ o.expire
          · simp only [he, ↓reduceIte]
            rw [body_eq isBid rate lot o.price (o.qty - o.filled) out left hr hpr hcur hl]
            cases hb : body isBid rate lot o.price (o.qty - o.filled) out left with
            | none => simp [WR.toOpt]
            | some r =>
              obtain ⟨m, out2, l2⟩ := r
              have hbd := body_bounds hb
              simp only [Option.bind_some]
              by_cases hm : m = 0
              · simp [hm, WR.toOpt]
              · simp only [hm, ↓reduceIte]
                cases hn : nextPos s isBid ref off leaf with
                | pos r2 o2 =>
                  rw [hn] at hnp
                  simp only [SP.toOpt] at hnp
                  rw [← hnp]
                  simp only [Option.bind_some]
                  exact ih r2 o2 out2 l2 (fills + 1) _ hbd.1 (by omega)
                | abort =>
                  rw [hn] at hnp; simp only [SP.toOpt] at hnp
                  rw [← hnp]; rfl
                | need i =>
                  rw [hn] at hnp; simp only [SP.toOpt] at hnp
                  rw [← hnp]; rfl
          · simp only [he, ↓reduceIte]
            cases hn : nextPos s isBid ref off leaf with
            | pos r2 o2 =>
              rw [hn] at hnp
              simp only [SP.toOpt] at hnp
              rw [← hnp]
              simp only [Option.bind_some]
              exact ih r2 o2 out left (fills + 1) _ ho hl
            | abort =>
              rw [hn] at hnp; simp only [SP.toOpt] at hnp
              rw [← hnp]; rfl
            | need i =>
              rw [hn] at hnp; simp only [SP.toOpt] at hnp
              rw [← hnp]; rfl
        · simp [hf, sub, WR.toOpt]
      · rw [getElem?_neg leaf.vals off hoff]
        simp [hoff, WR.toOpt]


theorem descend_eq (s : ESide) (isMin : Bool) : ∀ d id,
    (descend s isMin id d).toOpt =
      ((if isMin then findMinLeaf (view s) id d else findMaxLeaf (view s) id d).map (fun x => (x, 0))) := by
  intro d
  induction d with
  | zero => intro id; rw [descend]; cases isMin <;> simp [findMinLeaf, findMaxLeaf, SP.toOpt]
  | succ d ih =>
    intro id
    rw [descend]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    cases hn : s.node id with
    | none =>
      cases isMin <;> simp [findMinLeaf, findMaxLeaf, view, hn] <;> split <;> rfl
    | some n =>
      cases isMin with
      | true =>
        simp only [↓reduceIte, findMinLeaf, view, hn, Option.bind_eq_bind, Option.bind_some]
        by_cases hk : 0 < n.vals.size
        · rw [getElem?_pos n.vals 0 hk, getElem!_pos n.vals 0 hk]
          simp only [hk, ↓reduceIte, Option.bind_some]
          have := ih n.vals[0]
          simp only [↓reduceIte, view] at this
          exact this
        · rw [getElem?_neg n.vals 0 hk]; simp [hk, SP.toOpt]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, findMaxLeaf, view, hn, Option.bind_eq_bind, Option.bind_some]
        by_cases hk : n.nkeys < n.vals.size
        · rw [getElem?_pos n.vals n.nkeys hk, getElem!_pos n.vals n.nkeys hk]
          simp only [hk, ↓reduceIte, Option.bind_some]
          have := ih n.vals[n.nkeys]
          simp only [Bool.false_eq_true, ↓reduceIte, view] at this
          exact this
        · rw [getElem?_neg n.vals n.nkeys hk]; simp [hk, SP.toOpt]

theorem firstPos_eq (s : ESide) (isMin : Bool) :
    (firstPos s isMin).toOpt = (if isMin then minSlice (view s) else maxSlice (view s)) := by
  unfold firstPos minSlice maxSlice
  have hd := descend_eq s isMin s.depth s.root
  by_cases h0 : s.root = 0
  · cases isMin <;> simp [h0, view, SP.toOpt]
  · have h0' : ¬ (view s).root = 0 := h0
    simp only [h0, ↓reduceIte, h0']
    cases hdes : descend s isMin s.root s.depth with
    | pos id z =>
      rw [hdes] at hd
      cases isMin with
      | true =>
        simp only [↓reduceIte, SP.toOpt] at hd ⊢
        cases hf : findMinLeaf (view s) s.root s.depth with
        | none => rw [hf] at hd; simp at hd
        | some x =>
          rw [hf] at hd
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          simp only [view] at hf ⊢
          rw [show findMinLeaf ⟨s.depth, s.root, s.node, s.leaf⟩ s.root s.depth = some id from hf]
          simp only [Option.bind_eq_bind, Option.bind_some]
          cases hl : s.leaf id with
          | none =>
            simp only [Option.bind_none]
            by_cases hm : missingLeaf s id = true <;> simp [hm, SP.toOpt]
          | some leaf => simp [SP.toOpt]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, SP.toOpt] at hd ⊢
        cases hf : findMaxLeaf (view s) s.root s.depth with
        | none => rw [hf] at hd; simp at hd
        | some x =>
          rw [hf] at hd
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          simp only [view] at hf ⊢
          rw [show findMaxLeaf ⟨s.depth, s.root, s.node, s.leaf⟩ s.root s.depth = some id from hf]
          simp only [Option.bind_eq_bind, Option.bind_some]
          cases hl : s.leaf id with
          | none =>
            simp only [Option.bind_none]
            by_cases hm : missingLeaf s id = true <;> simp [hm, SP.toOpt]
          | some leaf =>
            simp only [Option.bind_some, sub]
            by_cases hk : leaf.nkeys ≥ 1
            · simp [hk, SP.toOpt, show 1 ≤ leaf.nkeys from hk]
            · simp [hk, SP.toOpt, show ¬ 1 ≤ leaf.nkeys from hk]
    | abort =>
      rw [hdes] at hd
      simp only [SP.toOpt] at hd ⊢
      cases isMin <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;>
        · rw [eq_comm, Option.map_eq_none_iff] at hd
          simp only [view] at hd ⊢; rw [hd]; rfl
    | need i =>
      rw [hdes] at hd
      simp only [SP.toOpt] at hd ⊢
      cases isMin <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;>
        · rw [eq_comm, Option.map_eq_none_iff] at hd
          simp only [view] at hd ⊢; rw [hd]; rfl


theorem finishE_eq_true (bids asks : ESide) (hbids : SideOk bids) (hasks : SideOk asks)
    (minSize lot rate now base quote : Nat) (hrate : rate < 2 ^ 64) (hbase : base < 2 ^ 64)
    (hquote : quote < 2 ^ 64) :
    (finishE bids asks true minSize lot rate now base quote).toOpt =
      finish (view bids) (view asks) true minSize lot rate now base quote := by
  unfold finishE finish
  simp only [↓reduceIte, Option.bind_eq_bind]
  have hfp := firstPos_eq asks true
  simp only [↓reduceIte] at hfp
  cases hpos : firstPos asks true with
  | abort =>
    rw [hpos] at hfp; simp only [SP.toOpt] at hfp
    rw [← hfp]; simp [QR.toOpt]
  | need i =>
    rw [hpos] at hfp; simp only [SP.toOpt] at hfp
    rw [← hfp]; simp [QR.toOpt]
  | pos ref off =>
    rw [hpos] at hfp; simp only [SP.toOpt] at hfp
    rw [← hfp]
    simp only [Option.bind_some]
    have hw := walk_eq asks hasks true rate lot now hrate MAXFILLS ref off 0 quote 0 0 (by decide) hquote
    rw [show (100 : Nat) = MAXFILLS from rfl, ← hw]
    cases hwalk : walkE asks true rate lot now MAXFILLS ref off 0 quote 0 0 with
    | abort => simp [WR.toOpt, QR.toOpt]
    | need i => simp [WR.toOpt, QR.toOpt]
    | ok out left fills moves =>
    simp only [WR.toOpt, Option.bind_some, ↓reduceIte]
    by_cases hmin : out < minSize <;> simp [hmin, QR.toOpt]

theorem finishE_eq_false (bids asks : ESide) (hbids : SideOk bids) (hasks : SideOk asks)
    (minSize lot rate now base quote : Nat) (hrate : rate < 2 ^ 64) (hbase : base < 2 ^ 64)
    (hquote : quote < 2 ^ 64) :
    (finishE bids asks false minSize lot rate now base quote).toOpt =
      finish (view bids) (view asks) false minSize lot rate now base quote := by
  unfold finishE finish
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
  have hfp := firstPos_eq bids false
  simp only [Bool.false_eq_true, ↓reduceIte] at hfp
  cases hpos : firstPos bids false with
  | abort =>
    rw [hpos] at hfp; simp only [SP.toOpt] at hfp
    rw [← hfp]; simp [QR.toOpt]
  | need i =>
    rw [hpos] at hfp; simp only [SP.toOpt] at hfp
    rw [← hfp]; simp [QR.toOpt]
  | pos ref off =>
    rw [hpos] at hfp; simp only [SP.toOpt] at hfp
    rw [← hfp]
    simp only [Option.bind_some]
    have hw := walk_eq bids hbids false rate lot now hrate MAXFILLS ref off 0 base 0 0 (by decide) hbase
    rw [show (100 : Nat) = MAXFILLS from rfl, ← hw]
    cases hwalk : walkE bids false rate lot now MAXFILLS ref off 0 base 0 0 with
    | abort => simp [WR.toOpt, QR.toOpt]
    | need i => simp [WR.toOpt, QR.toOpt]
    | ok out left fills moves =>
    simp only [WR.toOpt, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
    simp only [subE_ok]
    cases hs : sub base left with
    | none => simp [QR.toOpt]
    | some ex =>
      simp only [Option.bind_some]
      by_cases hx : ex > 0 ∧ ex < minSize <;> simp [hx, QR.toOpt]

theorem finishE_eq (bids asks : ESide) (hbids : SideOk bids) (hasks : SideOk asks) (isBid : Bool)
    (minSize lot rate now base quote : Nat) (hrate : rate < 2 ^ 64) (hbase : base < 2 ^ 64)
    (hquote : quote < 2 ^ 64) :
    (finishE bids asks isBid minSize lot rate now base quote).toOpt =
      finish (view bids) (view asks) isBid minSize lot rate now base quote := by
  cases isBid
  · exact finishE_eq_false bids asks hbids hasks minSize lot rate now base quote hrate hbase hquote
  · exact finishE_eq_true bids asks hbids hasks minSize lot rate now base quote hrate hbase hquote

/-- **`quantityOutE` is `book::get_quantity_out`** (input-fee mode) on every book side with `u64`
order quantities, for every `u64` taker fee and input. -/
theorem quantityOutE_eq (bids asks : ESide) (hbids : SideOk bids) (hasks : SideOk asks)
    (minSize lot takerFee now base quote : Nat) (hfee : takerFee < 2 ^ 64) (hbase : base < 2 ^ 64)
    (hquote : quote < 2 ^ 64) :
    (quantityOutE bids asks minSize lot takerFee now base quote).toOpt =
      getQuantityOut (view bids) (view asks) minSize lot takerFee now base quote := by
  unfold quantityOutE getQuantityOut
  by_cases hassert : decide (base > 0) = decide (quote > 0)
  · simp [hassert, QR.toOpt]
  simp only [hassert, ↓reduceIte]
  rw [show PENALTY = 1250000000 from rfl, mulE_ok (by decide) hfee]
  cases hm : mul 1250000000 takerFee with
  | none => simp [QR.toOpt]
  | some rate =>
    have hrate := mul_lt hm
    have hfin := finishE_eq bids asks hbids hasks (decide (quote > 0)) minSize lot rate now base quote
      hrate hbase hquote
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases hb0 : base > 0
    · simp only [hb0, ↓reduceIte]
      rw [show FLOAT = 1000000000 from rfl, addE_ok hrate]
      cases ha : add 1000000000 rate with
      | none => simp [QR.toOpt]
      | some den =>
        simp only [Option.bind_some]
        rw [divE_ok hbase (add_lt ha)]
        cases hd : div base den with
        | none => simp [QR.toOpt]
        | some tb =>
          simp only [Option.bind_some]
          by_cases ht : tb < minSize
          · simp [ht, QR.toOpt]
          · simp only [ht, ↓reduceIte]
            rw [hfin]
    · simp only [hb0, ↓reduceIte]
      rw [hfin]

end Facts.DB.Spec
