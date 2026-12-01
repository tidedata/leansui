import Sui.FactsMath

/-!
# DeepBook v3 `book::get_quantity_out`, as the mint's SUI → WAL quote needs it

The walk of `deepbookv3 packages/deepbook/sources/book/book.move` `get_quantity_out` with
`pay_with_deep = false` (input-fee mode, what `pool::get_quantity_out_input_fee` and the swaps
without DEEP use), over one side of the book (`BigVector<Order>`: `min_slice` / `next_slice` for a
bid, `max_slice` / `prev_slice` for an ask, as `big_vector.move` defines them), in Move's exact
`u64` arithmetic (`math::mul` / `math::div` with `FLOAT_SCALING = 1e9`, fee penalty 1.25x,
`max_fills = 100`, the lot and the pool's `min_size`). Every Move abort (an overflow, an
underflow, a division or `%` by zero, a vector index out of range, a missing dynamic field) is
`abort` here.

The book is read from slices the caller supplied (`ESide`). When the walk reaches a slice that is
not among them it stops with `need ix`: the caller fetches that slice and asks again.

`Sui/FactsDeepBookProof.lean` writes `get_quantity_out` down a second time as a direct transcription
of the Move code over arbitrary `Nat` (`Spec.getQuantityOut`) and proves (`quantityOutE_eq`) that
this executable gives Move's answer, or `abort` / `need` exactly when Move would abort, for every
book whose `u64` fields are `u64`s.
-/

namespace Facts.DB

open Facts.U64

/-- `constants::fee_penalty_multiplier()`. -/
def PENALTY : Nat := 1250000000
/-- `constants::max_fills()`. -/
def MAXFILLS : Nat := 100
/-- `2^63`. -/
def P63 : Nat := 9223372036854775808

/-- An `Order` as the walk reads it; `order_id = idHi * 2^64 + idLo`. -/
structure EOrd where
  idLo : Nat
  idHi : Nat
  qty : Nat
  filled : Nat
  expire : Nat
  deriving Inhabited

/-- `utils::decode_order_id`'s price: `((order_id >> 64) as u64) & (2^63 − 1)`. -/
def EOrd.price (o : EOrd) : Nat := o.idHi % P63

/-- A leaf, `Slice<Order>`, stored as dynamic field `ix` of the BigVector. -/
structure ELeaf where
  ix : Nat
  prev : Nat
  next : Nat
  nkeys : Nat
  vals : Array EOrd
  deriving Inhabited

/-- An interior node, `Slice<u64>` (its `vals` are child slice ids). -/
structure ENode where
  ix : Nat
  nkeys : Nat
  vals : Array Nat
  deriving Inhabited

/-- One side of a book: the `BigVector`'s `depth` and `root_id`, and the slices supplied. -/
structure ESide where
  depth : Nat
  root : Nat
  nodes : Array ENode
  leaves : Array ELeaf
  deriving Inhabited

def findLeafFrom (ls : Array ELeaf) (ix i n : Nat) : Option ELeaf :=
  if n = 0 then none
  else if i < ls.size then
    if ls[i]!.ix = ix then some ls[i]! else findLeafFrom ls ix (i + 1) (n - 1)
  else none

def findNodeFrom (ns : Array ENode) (ix i n : Nat) : Option ENode :=
  if n = 0 then none
  else if i < ns.size then
    if ns[i]!.ix = ix then some ns[i]! else findNodeFrom ns ix (i + 1) (n - 1)
  else none

def ESide.leaf (s : ESide) (ix : Nat) : Option ELeaf := findLeafFrom s.leaves ix 0 s.leaves.size
def ESide.node (s : ESide) (ix : Nat) : Option ENode := findNodeFrom s.nodes ix 0 s.nodes.size

/-- A position (`SliceRef`, offset), or Move aborted, or slice `ix` is not among the inputs. -/
inductive SP where
  | pos (ref off : Nat)
  | abort
  | need (ix : Nat)
  deriving Inhabited

/-- The walk's end: Move's `(quantity_out, quantity_in_left)` after `fills` iterations, `moves`
of them onto another slice; or an abort; or a slice to fetch. -/
inductive WR where
  | ok (out left fills moves : Nat)
  | abort
  | need (ix : Nat)
  deriving Inhabited

/-- Slice `ix` was asked for as one kind and is not among the inputs as that kind: if it is there
as the other kind, `df::borrow` aborts (wrong type); if it is not there at all, fetch it. -/
def missingLeaf (s : ESide) (ix : Nat) : Bool := (s.node ix).isNone
def missingNode (s : ESide) (ix : Nat) : Bool := (s.leaf ix).isNone

/-- `find_min_leaf` / `find_max_leaf`'s descent through `depth` interior nodes. -/
def descend (s : ESide) (isMin : Bool) (id d : Nat) : SP :=
  if d = 0 then SP.pos id 0
  else
    match s.node id with
    | none => if missingNode s id then SP.need id else SP.abort
    | some n =>
      let k := if isMin then 0 else n.nkeys
      if k < n.vals.size then descend s isMin n.vals[k]! (d - 1) else SP.abort

/-- `min_slice` (`isMin`) / `max_slice`. -/
def firstPos (s : ESide) (isMin : Bool) : SP :=
  if s.root = 0 then SP.pos 0 0
  else
    match descend s isMin s.root s.depth with
    | SP.pos id _ =>
      match s.leaf id with
      | none => if missingLeaf s id then SP.need id else SP.abort
      | some leaf =>
        if isMin then SP.pos id 0
        else if leaf.nkeys ≥ 1 then SP.pos id (leaf.nkeys - 1) else SP.abort
    | SP.abort => SP.abort
    | SP.need i => SP.need i

/-- `next_slice` (`fwd`) / `prev_slice` from `(ref, off)` in `leaf` (the slice `ref`). -/
def nextPos (s : ESide) (fwd : Bool) (ref off : Nat) (leaf : ELeaf) : SP :=
  if fwd then
    if off + 1 < leaf.vals.size then SP.pos ref (off + 1) else SP.pos leaf.next 0
  else if off > 0 then SP.pos ref (off - 1)
  else if leaf.prev = 0 then SP.pos 0 0
  else
    match s.leaf leaf.prev with
    | none => if missingLeaf s leaf.prev then SP.need leaf.prev else SP.abort
    | some p => if p.vals.size ≥ 1 then SP.pos leaf.prev (p.vals.size - 1) else SP.abort

/-- One iteration's matching against a live order (the `if (current_timestamp <= …)` body):
`(matched_base_quantity, quantity_out, quantity_in_left)` afterwards. -/
def matchOne (isBid : Bool) (rate lot price cur out left : Nat) : Option (Nat × Nat × Nat) :=
  match addE FLOAT rate with
  | none => none
  | some den =>
    match divE left den with
    | none => none
    | some qtm =>
      if isBid then
        match divE qtm price with
        | none => none
        | some m0 =>
          let m1 := min m0 cur
          match modE m1 lot with
          | none => none
          | some r =>
            let m := m1 - r
            match addE out m with
            | none => none
            | some out2 =>
              match mulE m price with
              | none => none
              | some mq =>
                match subE left mq with
                | none => none
                | some l1 =>
                  match mulE mq rate with
                  | none => none
                  | some fee =>
                    match subE l1 fee with
                    | none => none
                    | some l2 => some (m, out2, l2)
      else
        let m1 := min qtm cur
        match modE m1 lot with
        | none => none
        | some r =>
          let m := m1 - r
          match mulE m price with
          | none => none
          | some mq =>
            match addE out mq with
            | none => none
            | some out2 =>
              match subE left m with
              | none => none
              | some l1 =>
                match mulE m rate with
                | none => none
                | some fee =>
                  match subE l1 fee with
                  | none => none
                  | some l2 => some (m, out2, l2)

/-- `moves` counts the steps onto another (non-null) slice. -/
def bump (moves ref r2 : Nat) : Nat := if r2 = ref ∨ r2 = 0 then moves else moves + 1

/-- The `while` loop: `fuel` is `max_fills − current_fills`. -/
def walkE (s : ESide) (isBid : Bool) (rate lot now fuel ref off out left fills moves : Nat) : WR :=
  if fuel = 0 then WR.ok out left fills moves
  else if ref = 0 then WR.ok out left fills moves
  else if left = 0 then WR.ok out left fills moves
  else
    match s.leaf ref with
    | none => if missingLeaf s ref then WR.need ref else WR.abort
    | some leaf =>
      if off < leaf.vals.size then
        let o := leaf.vals[off]!
        let np := nextPos s isBid ref off leaf
        if o.filled ≤ o.qty then
          let cur := o.qty - o.filled
          if now ≤ o.expire then
            match matchOne isBid rate lot o.price cur out left with
            | none => WR.abort
            | some (m, out2, l2) =>
              if m = 0 then WR.ok out2 l2 fills moves
              else
                match np with
                | SP.pos r2 o2 => walkE s isBid rate lot now (fuel - 1) r2 o2 out2 l2 (fills + 1) (bump moves ref r2)
                | SP.abort => WR.abort
                | SP.need i => WR.need i
          else
            match np with
            | SP.pos r2 o2 => walkE s isBid rate lot now (fuel - 1) r2 o2 out left (fills + 1) (bump moves ref r2)
            | SP.abort => WR.abort
            | SP.need i => WR.need i
        else WR.abort
      else WR.abort

/-- `get_quantity_out`'s result `(base, quote, deep_fee)` (here `deep_fee` is always 0), with the
loop's `fills` and `moves`. -/
inductive QR where
  | ok (a b c fills moves : Nat)
  | abort
  | need (ix : Nat)
  deriving Inhabited

/-- `get_quantity_out` after its early return: the walk over the side a taker meets and the
`min_size` checks on what it matched. -/
def finishE (bids asks : ESide) (isBid : Bool) (minSize lot rate now base quote : Nat) : QR :=
  let side := if isBid then asks else bids
  let left0 := if isBid then quote else base
  match firstPos side isBid with
  | SP.abort => QR.abort
  | SP.need i => QR.need i
  | SP.pos ref off =>
    match walkE side isBid rate lot now MAXFILLS ref off 0 left0 0 0 with
    | WR.abort => QR.abort
    | WR.need i => QR.need i
    | WR.ok out left fills moves =>
      if isBid then
        if out < minSize then QR.ok base quote 0 fills moves else QR.ok out left 0 fills moves
      else
        match subE base left with
        | none => QR.abort
        | some ex =>
          if ex > 0 ∧ ex < minSize then QR.ok base quote 0 fills moves
          else QR.ok left out 0 fills moves

/-- `book::get_quantity_out(base_quantity, quote_quantity, taker_fee, _, lot_size,
pay_with_deep = false, current_timestamp)` on a book with `bids`, `asks` and `min_size`. -/
def quantityOutE (bids asks : ESide) (minSize lot takerFee now base quote : Nat) : QR :=
  if (decide (base > 0)) = (decide (quote > 0)) then QR.abort
  else
    let isBid := decide (quote > 0)
    match mulE PENALTY takerFee with
    | none => QR.abort
    | some rate =>
      if base > 0 then
        match addE FLOAT rate with
        | none => QR.abort
        | some den =>
          match divE base den with
          | none => QR.abort
          | some tb =>
            if tb < minSize then QR.ok base quote 0 0 0
            else finishE bids asks isBid minSize lot rate now base quote
      else finishE bids asks isBid minSize lot rate now base quote

-- ------------------------------------------------------------------ the mint's routes

/-- `⌈a * b / d⌉` as a `u64`, or `none`. -/
def mulDivUp (a b d : Nat) : Option Nat :=
  let w := mulWide a b
  if w.1 < d then
    let qr := ldiv d w.1 0 w.2 TOP 64
    if qr.2 = 0 then some qr.1 else addE qr.1 1
  else none

/-- The SUI to put into `swap_exact_base_for_quote` so that it trades exactly `base` (a positive
multiple of the lot) and pays its input fee on top: the least `x` with
`lot(div(x, 1 + fee)) = base`, raised if needed to cover the fee DeepBook settles
(`mul(mul(base, 1.25), taker_fee)`). `none`: fee rounding moved the trade by a lot (or overflow). -/
def baseInForExactTrade (base takerFee lot : Nat) : Option Nat :=
  if base = 0 then none
  else
    match modE base lot with
    | none => none
    | some r0 =>
      if r0 ≠ 0 then none
      else
        match mulE PENALTY takerFee with
        | none => none
        | some rate =>
          match addE FLOAT rate with
          | none => none
          | some den =>
            match mulDivUp base den FLOAT with
            | none => none
            | some x0 =>
              match mulE base PENALTY with
              | none => none
              | some bp =>
                match mulE bp takerFee with
                | none => none
                | some settled =>
                  match addE base settled with
                  | none => none
                  | some floor =>
                    let x := if x0 < floor then floor else x0
                    match divE x den with
                    | none => none
                    | some traded =>
                      if traded - traded % lot = base then some x else none

/-- `quoteOut * (10000 − bps) / 10000` (`bps ≤ 10000`). -/
def minOut (quoteOut bps : Nat) : Nat :=
  match mulDiv quoteOut (10000 - bps) 10000 with
  | some v => v
  | none => 0

end Facts.DB
