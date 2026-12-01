import Sui.FactsDeepBookPlan
import Sui.FactsVault
import Sui.FactsMovePkg
import Sui.FactsEffects

/-!
# Facts ops of `leanverify.wasm` (ops 20 and up; ABI in `docs/FACTS.md`)

Each op takes verified objects (or their proofs, checked in the same call) and returns the facts
WalrusOS acts on in a fixed little-endian encoding. Status codes as the other ops (0 ok, 1 bad
input, 2 refused, 3 no answer) and 4: more objects are needed, the output then being
`u32 count ++ count × 32-byte object ids` (fetch them, verified, and call again with them added).
-/

namespace FactsWasm

open Facts Facts.DB

-- ------------------------------------------------------------------ request reading

def readFixed (b : ByteArray) (i k : Nat) : Option (ByteArray × Nat) :=
  if i + k ≤ b.size then some (b.extract i (i + k), i + k) else none

/-- `u32 n ++ n × 32-byte ids` at `i`. -/
def readIds (b : ByteArray) (i : Nat) : Option (Array ByteArray × Nat) := Id.run do
  if i + 4 > b.size then return none
  let n := u32le b i
  if i + 4 + 32 * n > b.size then return none
  let mut out : Array ByteArray := #[]
  for k in [0:n] do
    out := out.push (b.extract (i + 4 + 32 * k) (i + 4 + 32 * k + 32))
  return some (out, i + 4 + 32 * n)

def dedupe (ids : Array ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  for x in ids do
    if !hasId out x then out := out.push x
  return out

def needRes (ids : Array ByteArray) : Res := Id.run do
  let u := dedupe ids
  let mut out := w32 ByteArray.empty u.size
  for x in u do
    out := out ++ x
  return ⟨4, out⟩

-- ------------------------------------------------------------------ op 24: DeepBook

def wHop (out : ByteArray) (h : Hop) : ByteArray :=
  let out := out ++ h.pool
  let out := wBool out h.isBid
  let out := w64 out h.amountIn
  let out := w64 out h.out
  let out := w64 out h.left
  let out := w64 out h.takerFee
  let out := w64 out h.lot
  let out := w64 out h.minSize
  let out := w32 out h.fills
  let out := w32 out h.slices
  w64 out h.innerVersion

def wRoute (out : ByteArray) (r : RouteQ × Need) : ByteArray := Id.run do
  if r.2.isClear then
    let q := r.1
    let mut o := w8 out 1
    o := w64 o q.suiIn
    o := w64 o q.walOut
    o := w64 o q.suiLeft
    o := w64 o q.usdcOut
    o := w64 o q.usdcLeft
    o := w8 o q.hops.size
    for h in q.hops do
      o := wHop o h
    return o
  else
    return wStr (w8 out 0) r.2.err

/-- `0x<hex>::<module>::<name>` (no type arguments) with the address as 64 lowercase hex digits,
as Sui renders types. -/
def normCoinType (s : String) : Option String := Id.run do
  let b := s.toUTF8
  if b.size < 3 || b[0]! != 0x30 || (b[1]! != 0x78 && b[1]! != 0x58) then return none
  let mut i := 2
  let mut hex := ""
  while i < b.size && b[i]! != 0x3a do
    let c := b[i]!.toNat
    if c >= 0x30 && c <= 0x39 then hex := hex.push (Char.ofNat c)
    else if c >= 0x61 && c <= 0x66 then hex := hex.push (Char.ofNat c)
    else if c >= 0x41 && c <= 0x46 then hex := hex.push (Char.ofNat (c + 32))
    else return none
    i := i + 1
  if hex.length == 0 || hex.length > 64 then return none
  if i + 2 > b.size || b[i]! != 0x3a || b[i + 1]! != 0x3a then return none
  let rest := String.fromUTF8! (b.extract i b.size)
  let mut pad := ""
  for _ in [0:64 - hex.length] do
    pad := pad.push '0'
  -- the rest is `::module::Name`: identifiers only, no type arguments
  let mut colons := 0
  for k in [i:b.size] do
    let c := b[k]!.toNat
    if c == 0x3a then colons := colons + 1
    else if !((c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x5a) || (c >= 0x61 && c <= 0x7a) || c == 0x5f) then
      return none
  if colons != 4 then return none
  return some ("0x" ++ pad ++ hex ++ rest)

structure DbReq where
  mode : Nat
  cfg : Cfg
  amount : Nat
  maxIn : Nat
  now : Nat
  bps : Nat
  unav : Array ByteArray
  objsAt : Nat
  deriving Inhabited

/-- The request up to its objects, or why it is malformed. -/
def readDbReq (inp : ByteArray) : DbReq × String :=
  if inp.size < 33 then (default, "truncated request")
  else
    let mode := inp[0]!.toNat
    let origin := inp.extract 1 33
    match rdStr inp 33 with
    | none => (default, "bad WAL type")
    | some (wal0, i1) =>
      match rdStr inp i1 with
      | none => (default, "bad USDC type")
      | some (usdc0, i2) =>
        match normCoinType wal0 with
        | none => (default, "the WAL type is not 0x<hex>::module::Name")
        | some wal =>
        match normCoinType usdc0 with
        | none => (default, "the USDC type is not 0x<hex>::module::Name")
        | some usdc =>
          if i2 + 96 + 28 > inp.size then (default, "truncated request")
          else
            let p1 := inp.extract i2 (i2 + 32)
            let p2 := inp.extract (i2 + 32) (i2 + 64)
            let p3 := inp.extract (i2 + 64) (i2 + 96)
            let i5 := i2 + 96
            let bps := u32le inp (i5 + 24)
            if bps > 10000 then (default, "slippage above 10000 bps")
            else
              match readIds inp (i5 + 28) with
              | none => (default, "bad unavailable list")
              | some (unav, i6) =>
                (⟨mode, ⟨origin, wal, usdc, p1, p2, p3⟩, u64le inp i5, u64le inp (i5 + 8), u64le inp (i5 + 16), bps,
                  unav, i6⟩, "")

def deepbook (inp : ByteArray) : Res := Id.run do
  let rq := readDbReq inp
  if rq.2 != "" then return badRes rq.2
  let r := rq.1
  let ro := rdObjs inp r.objsAt
  if ro.2 != "" then return refuseRes ro.2
  let objs := ro.1
  let c := r.cfg
  let unav := r.unav
  let amount := r.amount
  let now := r.now
  if r.mode = 1 || r.mode = 2 then
    let q := if r.mode = 1 then routeDirect c objs unav amount now else routeVia c objs unav amount now
    if q.2.refuse != "" then return refuseRes q.2.refuse
    if q.2.ids.size > 0 then return needRes q.2.ids
    if q.2.err != "" then return ⟨3, q.2.err.toUTF8⟩
    return okRes (wRoute ByteArray.empty q)
  if r.mode != 0 then return badRes "unknown mode"
  if amount = 0 then return badRes "swap amount must be positive"
  let d := if amount > r.maxIn then ((default : RouteQ), needErr "swap amount is above the most the swap may take")
    else routeDirect c objs unav amount now
  let v := routeViaPlan c objs unav amount r.maxIn now
  if d.2.refuse != "" then return refuseRes d.2.refuse
  if v.2.refuse != "" then return refuseRes v.2.refuse
  if d.2.ids.size + v.2.ids.size > 0 then return needRes (appendIds d.2.ids v.2.ids)
  let dOk := d.2.isClear
  let vOk := v.2.isClear
  let k := pick dOk d.1.walOut vOk v.1.walOut
  if k = 2 then
    let dw := if dOk then "no WAL for this amount" else d.2.err
    let vw := if vOk then "no WAL for this amount" else v.2.err
    return ⟨3, ("no DeepBook route gives WAL for " ++ toString amount ++ " MIST (direct: " ++ dw ++
      "; via-usdc: " ++ vw ++ ")").toUTF8⟩
  let q := if k = 0 then d.1 else v.1
  let mut out := w8 ByteArray.empty k
  out := w64 out q.suiIn
  out := w64 out q.walOut
  out := w64 out (minOut q.walOut r.bps)
  out := w64 out q.suiLeft
  out := w64 out q.usdcLeft
  out := wRoute out d
  out := wRoute out v
  return okRes out

-- ------------------------------------------------------------------ dispatcher

def run (op : Nat) (inp : ByteArray) : Res :=
  if op = 24 then deepbook inp
  else if op = 28 then Facts.Pkg.opMoveFunctions inp
  else if op = 29 then Facts.Eff.opEffects inp
  else if op = 30 then Facts.Eff.opTxBody inp
  else if op = 31 then Facts.Eff.opOwner inp
  else Facts.runVault op inp

end FactsWasm
