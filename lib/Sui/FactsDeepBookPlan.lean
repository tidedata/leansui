import Sui.FactsDeepBook
import Sui.FactsObj

/-!
# The mint's SUI → WAL swap, planned from DeepBook pools read as verified objects

Routes (`contracts/walrusos/sdk/walrusosTx.ts` builds both into the mint PTB):

* direct: WAL_SUI, SUI in as the quote asset: a bid walks the asks from the lowest;
* via-usdc: SUI_USDC, SUI in as the base asset: an ask walks the bids from the highest; then
  WAL_USDC, that USDC in as the quote asset: a bid walks the asks from the lowest.

`plan` quotes both and takes the one that gives more WAL (a tie goes to direct, one swap), and the
swap's floor is `minOut walOut bps`. `Sui/FactsDeepBookPlanProof.lean`: `pick_best` (the chosen
route's WAL out is positive and at least every other quoted route's), `minOut_le` (the floor never
exceeds the quote).

What is read and checked, per pool (every object proven by leanverify, in this call or before):

    Pool<B, Q>                       type exactly `<origin>::pool::Pool<B, Q>`, contents strict
    Field<u64, PoolInner<B, Q>>      id = derive(inner.id, inner.version), owned by inner.id,
                                     contents strict (the whole PoolInner), pool_id = the pool
    Field<u64, Slice<u64>>           interior nodes; Field<u64, Slice<Order>> leaves: each owned by
                                     its BigVector, id = derive(tree id, name), contents strict

A slice the walk reaches that is not among the inputs is asked for (status 4); one the caller
could not fetch (listed as unavailable) makes that route fail, not the plan.
-/

namespace Facts.DB

open Facts Facts.U64

-- ------------------------------------------------------------------ layouts

def tyBigVector : Ty := s7 Ty.addr Ty.u8 Ty.u64 Ty.u64 Ty.u64 Ty.u64 Ty.u64
def tyTable : Ty := s2 Ty.addr Ty.u64
def tyTradeParams : Ty := s3 Ty.u64 Ty.u64 Ty.u64
def tyBook : Ty := s7 Ty.u64 Ty.u64 Ty.u64 tyBigVector tyBigVector Ty.u64 Ty.u64
def tyVolumes : Ty := s5 Ty.u128 Ty.u128 (s3 Ty.u64 Ty.u64 Ty.u64) Ty.u128 tyTradeParams
def tyHistory : Ty := s5 Ty.u64 Ty.u64 tyVolumes tyTable Ty.u64
def tyGovernance : Ty :=
  s8 Ty.u64 Ty.bool Ty.bool (Ty.vec (s2 Ty.addr (s4 Ty.u64 Ty.u64 Ty.u64 Ty.u64))) tyTradeParams
    tyTradeParams Ty.u64 Ty.u64
def tyState : Ty := s3 tyTable tyHistory tyGovernance
def tyPrice : Ty := s2 Ty.u64 Ty.u64
def tyDeepPrice : Ty := s4 (Ty.vec tyPrice) Ty.u64 (Ty.vec tyPrice) Ty.u64
/-- `pool::PoolInner<B, Q>` (deepbookv3 `pool.move`). -/
def tyPoolInner : Ty :=
  s7 (Ty.vec Ty.u64) Ty.addr tyBook tyState (s3 Ty.u64 Ty.u64 Ty.u64) tyDeepPrice Ty.bool
/-- `Field<u64, V>`: `{ id: UID, name: u64, value: V }`. -/
def tyFieldU64 (v : Ty) : Ty := s3 Ty.addr Ty.u64 v
/-- `pool::Pool<B, Q>`: `{ id: UID, inner: Versioned { id: UID, version: u64 } }`. -/
def tyPool : Ty := s2 Ty.addr (s2 Ty.addr Ty.u64)
/-- `order::Order`. -/
def tyOrder : Ty :=
  s10 Ty.addr Ty.u128 Ty.u64 Ty.u64 Ty.u64 Ty.bool (s2 Ty.bool Ty.u64) Ty.u64 Ty.u8 Ty.u64
def tyNodeSlice : Ty := s4 Ty.u64 Ty.u64 (Ty.vec Ty.u128) (Ty.vec Ty.u64)
def tyLeafSlice : Ty := s4 Ty.u64 Ty.u64 (Ty.vec Ty.u128) (Ty.vec tyOrder)

-- ------------------------------------------------------------------ configuration

structure Cfg where
  origin : ByteArray
  walType : String
  usdcType : String
  poolWalSui : ByteArray
  poolSuiUsdc : ByteArray
  poolWalUsdc : ByteArray
  deriving Inhabited

def suiType : String := frameworkHex ++ "::sui::SUI"

def poolTy (c : Cfg) (b q : String) : String := hexAddr c.origin ++ "::pool::Pool<" ++ b ++ ", " ++ q ++ ">"
def innerTy (c : Cfg) (b q : String) : String :=
  fieldTy "u64" (hexAddr c.origin ++ "::pool::PoolInner<" ++ b ++ ", " ++ q ++ ">")
def nodeTy (c : Cfg) : String := fieldTy "u64" (hexAddr c.origin ++ "::big_vector::Slice<u64>")
def leafTy (c : Cfg) : String :=
  fieldTy "u64" (hexAddr c.origin ++ "::big_vector::Slice<" ++ hexAddr c.origin ++ "::order::Order>")

-- ------------------------------------------------------------------ objects

def findObjFrom (objs : Array Obj) (id : ByteArray) (i n : Nat) : Option Obj :=
  if n = 0 then none
  else if i < objs.size then
    if sameBytes objs[i]!.id id then some objs[i]! else findObjFrom objs id (i + 1) (n - 1)
  else none

def findObj (objs : Array Obj) (id : ByteArray) : Option Obj := findObjFrom objs id 0 objs.size

def hasId (ids : Array ByteArray) (id : ByteArray) : Bool := Id.run do
  for x in ids do
    if sameBytes x id then return true
  return false

/-- What a step needs: the objects to fetch, or a reason the route fails (`err`), or a reason the
whole answer is refused (`refuse`: an object is not what it must be). -/
structure Need where
  ids : Array ByteArray
  err : String
  refuse : String
  deriving Inhabited

def appendIds (a b : Array ByteArray) : Array ByteArray := Id.run do
  let mut out := a
  for x in b do
    out := out.push x
  return out

def noNeed : Need := ⟨#[], "", ""⟩
def needIds (ids : Array ByteArray) : Need := ⟨ids, "", ""⟩
def needErr (m : String) : Need := ⟨#[], m, ""⟩
def needRefuse (m : String) : Need := ⟨#[], "", m⟩

def Need.isClear (n : Need) : Bool := n.ids.size == 0 && n.err == "" && n.refuse == ""

/-- Both steps' needs: a refusal wins, then an error, else every id of both. -/
def Need.both (a b : Need) : Need :=
  if a.refuse != "" then a else if b.refuse != "" then b
  else if a.err != "" then a else if b.err != "" then b
  else ⟨appendIds a.ids b.ids, "", ""⟩

/-- Fetch `id`, unless the caller said it can't. -/
def ask (unav : Array ByteArray) (id : ByteArray) (what : String) : Need :=
  if hasId unav id then needErr (what ++ " " ++ hexAddr id ++ " is not available")
  else needIds #[id]

/-- A pool as the walks need it. -/
structure PoolO where
  id : ByteArray
  takerFee : Nat
  lot : Nat
  minSize : Nat
  innerVersion : Nat
  bidsTree : ByteArray
  bidsDepth : Nat
  bidsRoot : Nat
  asksTree : ByteArray
  asksDepth : Nat
  asksRoot : Nat
  deriving Inhabited

/-- `Pool<b, q>` `poolId` and its inner state, with every check of the file comment. -/
def openPool (c : Cfg) (objs : Array Obj) (unav : Array ByteArray) (poolId : ByteArray) (b q : String) :
    PoolO × Need :=
  let what := "pool " ++ hexAddr poolId
  match findObj objs poolId with
  | none => (default, ask unav poolId "pool")
  | some o =>
    if o.isPackage || o.typeTag != poolTy c b q then
      (default, needRefuse (what ++ " has type " ++ o.typeTag ++ ", not " ++ poolTy c b q))
    else if o.ownerKind != 2 then (default, needRefuse (what ++ " is not shared"))
    else
      match decodeFull tyPool o.contents with
      | none => (default, needRefuse (what ++ ": contents are not a Pool"))
      | some pv =>
        if !sameBytes (field pv 0).asBytes poolId then (default, needRefuse (what ++ ": its UID is not its id"))
        else
          let innerUid := (field (field pv 1) 0).asBytes
          let ver := (field (field pv 1) 1).asNat
          let fid := dfidU64 innerUid ver
          match findObj objs fid with
          | none => (default, ask unav fid ("state of " ++ what))
          | some f =>
            if f.isPackage || f.typeTag != innerTy c b q then
              (default, needRefuse (what ++ ": inner state has type " ++ f.typeTag))
            else if f.ownerKind != 1 || !sameBytes f.ownerAddr innerUid then
              (default, needRefuse (what ++ ": inner state is not a field of the pool"))
            else
              match decodeFull (tyFieldU64 tyPoolInner) f.contents with
              | none => (default, needRefuse (what ++ ": inner state is not a PoolInner"))
              | some fv =>
                let inner := field fv 2
                if !sameBytes (field fv 0).asBytes fid || (field fv 1).asNat != ver then
                  (default, needRefuse (what ++ ": inner state names another field"))
                else if !sameBytes (field inner 1).asBytes poolId then
                  (default, needRefuse (what ++ ": inner state belongs to another pool"))
                else
                  let book := field inner 2
                  let bids := field book 3
                  let asks := field book 4
                  let gov := field (field inner 3) 2
                  let tp := field gov 4
                  (⟨poolId, (field tp 0).asNat, (field book 1).asNat, (field book 2).asNat, f.version.toNat,
                    (field bids 0).asBytes, (field bids 1).asNat, (field bids 5).asNat,
                    (field asks 0).asBytes, (field asks 1).asNat, (field asks 5).asNat⟩, noNeed)

def toOrds (v : V) (n : Nat) (acc : Array EOrd) : Array EOrd :=
  if n = 0 then acc
  else
    match v with
    | V.cons h t =>
      let idb := (field h 1).asBytes
      toOrds t (n - 1) (acc.push ⟨lo64 idb, hi64 idb, (field h 3).asNat, (field h 4).asNat, (field h 9).asNat⟩)
    | _ => acc

def toNats (v : V) (n : Nat) (acc : Array Nat) : Array Nat :=
  if n = 0 then acc
  else
    match v with
    | V.cons h t => toNats t (n - 1) (acc.push h.asNat)
    | _ => acc

/-- The slices of BigVector `tree` among the inputs, each checked (see the file comment). -/
def sideOf (c : Cfg) (objs : Array Obj) (tree : ByteArray) (depth root : Nat) : ESide × String := Id.run do
  let mut nodes : Array ENode := #[]
  let mut leaves : Array ELeaf := #[]
  for o in objs do
    if o.ownerKind == 1 && sameBytes o.ownerAddr tree then
      let isNode := o.typeTag == nodeTy c
      let isLeaf := o.typeTag == leafTy c
      if !isNode && !isLeaf then
        return (default, "object " ++ hexAddr o.id ++ " under a book has type " ++ o.typeTag)
      match decodeFull (tyFieldU64 (if isNode then tyNodeSlice else tyLeafSlice)) o.contents with
      | none => return (default, "slice " ++ hexAddr o.id ++ " is not a Slice")
      | some fv =>
        let ix := (field fv 1).asNat
        if !sameBytes (field fv 0).asBytes o.id || !sameBytes o.id (dfidU64 tree ix) then
          return (default, "slice " ++ hexAddr o.id ++ " is not field " ++ toString ix ++ " of its book")
        let sl := field fv 2
        let nkeys := (field sl 2).count
        let vs := field sl 3
        if isNode then
          nodes := nodes.push ⟨ix, nkeys, toNats vs vs.count #[]⟩
        else
          leaves := leaves.push ⟨ix, (field sl 0).asNat, (field sl 1).asNat, nkeys, toOrds vs vs.count #[]⟩
  return (⟨depth, root, nodes, leaves⟩, "")

-- ------------------------------------------------------------------ hops and routes

/-- One walk over one pool's book. `isBid`: quote in, base out (`buy-base`); else base in, quote
out (`sell-base`). -/
structure Hop where
  pool : ByteArray
  isBid : Bool
  amountIn : Nat
  out : Nat
  left : Nat
  takerFee : Nat
  lot : Nat
  minSize : Nat
  fills : Nat
  slices : Nat
  innerVersion : Nat
  deriving Inhabited

def hop (c : Cfg) (objs : Array Obj) (unav : Array ByteArray) (p : PoolO) (isBid : Bool) (amountIn now : Nat) :
    Hop × Need :=
  let tree := if isBid then p.asksTree else p.bidsTree
  let depth := if isBid then p.asksDepth else p.bidsDepth
  let root := if isBid then p.asksRoot else p.bidsRoot
  let sd := sideOf c objs tree depth root
  if sd.2 != "" then (default, needRefuse sd.2)
  else
    let base := if isBid then 0 else amountIn
    let quote := if isBid then amountIn else 0
    match quantityOutE sd.1 sd.1 p.minSize p.lot p.takerFee now base quote with
    | QR.ok a b _ fills moves =>
      let slices := if root = 0 then 0 else depth + 1 + moves
      (⟨p.id, isBid, amountIn, (if isBid then a else b), (if isBid then b else a), p.takerFee, p.lot, p.minSize,
        fills, slices, p.innerVersion⟩, noNeed)
    | QR.abort => (default, needErr ("DeepBook aborts on the book of pool " ++ hexAddr p.id ++ " for this amount"))
    | QR.need ix => (default, ask unav (dfidU64 tree ix) "slice")

/-- The first slice a walk on this side would need (to fetch alongside another step's needs). -/
def prefetch (c : Cfg) (objs : Array Obj) (unav : Array ByteArray) (p : PoolO) (isBid : Bool) : Need :=
  let tree := if isBid then p.asksTree else p.bidsTree
  let sd := sideOf c objs tree (if isBid then p.asksDepth else p.bidsDepth) (if isBid then p.asksRoot else p.bidsRoot)
  if sd.2 != "" then noNeed
  else
    match firstPos sd.1 isBid with
    | SP.need ix => if hasId unav (dfidU64 tree ix) then noNeed else needIds #[dfidU64 tree ix]
    | _ => noNeed

structure RouteQ where
  suiIn : Nat
  walOut : Nat
  suiLeft : Nat
  usdcOut : Nat
  usdcLeft : Nat
  hops : Array Hop
  deriving Inhabited

/-- direct: WAL_SUI, `suiIn` of SUI in. -/
def routeDirect (c : Cfg) (objs : Array Obj) (unav : Array ByteArray) (suiIn now : Nat) : RouteQ × Need :=
  if suiIn = 0 then (default, needErr "quote quantity must be positive")
  else
    let pr := openPool c objs unav c.poolWalSui c.walType suiType
    if !pr.2.isClear then (default, pr.2)
    else
      let h := hop c objs unav pr.1 true suiIn now
      if !h.2.isClear then (default, h.2)
      else (⟨suiIn, h.1.out, h.1.left, 0, 0, #[h.1]⟩, noNeed)

/-- via-usdc with exactly `suiIn` SUI into the first swap, both pools already open. -/
def viaWalk (c : Cfg) (objs : Array Obj) (unav : Array ByteArray) (sp bp : PoolO) (suiIn now : Nat) : RouteQ × Need :=
  let sell := hop c objs unav sp false suiIn now
  if !sell.2.isClear then (default, Need.both sell.2 (prefetch c objs unav bp true))
  else
    let s := sell.1
    if s.out = 0 then
      -- DeepBook's second swap aborts on a zero input; there is no WAL on this route.
      (⟨suiIn, 0, s.left, 0, 0, #[s, ⟨bp.id, true, 0, 0, 0, bp.takerFee, bp.lot, bp.minSize, 0, 0, bp.innerVersion⟩]⟩, noNeed)
    else
      let buy := hop c objs unav bp true s.out now
      if !buy.2.isClear then (default, buy.2)
      else
        let b := buy.1
        (⟨suiIn, b.out, s.left, s.out, (if b.out = 0 then s.out else b.left), #[s, b]⟩, noNeed)

def openBoth (c : Cfg) (objs : Array Obj) (unav : Array ByteArray) : PoolO × PoolO × Need :=
  let sp := openPool c objs unav c.poolSuiUsdc suiType c.usdcType
  let bp := openPool c objs unav c.poolWalUsdc c.walType c.usdcType
  (sp.1, bp.1, Need.both sp.2 bp.2)

/-- via-usdc with exactly `suiIn` in (`quoteSuiToWalViaUsdc`). -/
def routeVia (c : Cfg) (objs : Array Obj) (unav : Array ByteArray) (suiIn now : Nat) : RouteQ × Need :=
  if suiIn = 0 then (default, needErr "base quantity must be positive")
  else
    let ob := openBoth c objs unav
    if !ob.2.2.isClear then (default, ob.2.2)
    else viaWalk c objs unav ob.1 ob.2.1 suiIn now

/-- SUI_USDC trades whole lots: the SUI that trades `lot(base)` exactly with the input fee on top,
lowered a lot at a time while above `maxIn`. -/
def sizeVia (fee lot maxIn base fuel : Nat) : Option (Nat × Nat) :=
  if base = 0 then some (0, 0)
  else
    match baseInForExactTrade base fee lot with
    | none => none
    | some x =>
      if x > maxIn then (if fuel = 0 then none else sizeVia fee lot maxIn (base - lot) (fuel - 1))
      else some (base, x)

/-- via-usdc for the plan: `swap` rounded down to SUI_USDC lots, the fee on top, at most `maxIn`. -/
def routeViaPlan (c : Cfg) (objs : Array Obj) (unav : Array ByteArray) (swap maxIn now : Nat) : RouteQ × Need :=
  let ob := openBoth c objs unav
  if !ob.2.2.isClear then (default, ob.2.2)
  else
    let sp := ob.1
    if sp.lot = 0 then (default, needErr "SUI_USDC has a zero lot size")
    else
      let base := swap - swap % sp.lot
      match sizeVia sp.takerFee sp.lot maxIn base (base / sp.lot + 1) with
      | none => (default, needErr "DeepBook: fee rounding moved the trade by a lot")
      | some (b, suiIn) =>
        if b = 0 then (default, needErr "swap amount is below one SUI_USDC lot")
        else viaWalk c objs unav sp ob.2.1 suiIn now

-- ------------------------------------------------------------------ the choice

/-- 0: direct, 1: via-usdc, 2: neither gives WAL. A route counts when it was quoted (`ok`) and
gives some WAL; via-usdc wins only with strictly more (a tie goes to direct, one swap). -/
def pick (dOk : Bool) (dw : Nat) (vOk : Bool) (vw : Nat) : Nat :=
  if dOk && decide (dw > 0) then
    if vOk && decide (vw > dw) then 1 else 0
  else if vOk && decide (vw > 0) then 1 else 2

end Facts.DB
