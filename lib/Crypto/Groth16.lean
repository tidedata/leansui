import Crypto.Bn254
import Crypto.Poseidon
import Fast

/-!
# Groth16 over BN254, for zkLogin

zkLogin proofs are Groth16 proofs with one public input (the hash of all inputs), checked
against a fixed verifying key: `global_pvk` on mainnet (fastcrypto-zkp da61cd46, ported from zui
`src/crypto/zk/zklogin.zig` and `groth16.zig`). A proof (A, B, C) with input x is accepted when

  e(A, B) = e(α, β) · e(IC₀ + x·IC₁, γ) · e(C, δ)

which is checked as one product of four pairings equal to one (`Bn254.millerAll`, one final
exponentiation). Points come as decimal strings (`fromDecimal`, arkworks `Fp::from_str`:
reduced modulo the field, no sign, no leading zero).
-/

namespace Groth16
open Bn254

/-- arkworks `from_str` into the field `f` (Montgomery form): digits only, no leading zero
(except "0" itself), reduced modulo the field. -/
def fromDecimal (f : Mont.Field) (s : ByteArray) : Option Mont.Num := Id.run do
  if s.size == 0 then
    return none
  if s.size > 1 && s[0]! == 48 then
    return none
  let ten := f.enter #[10, 0, 0, 0, 0, 0, 0, 0]
  let mut acc := Mont.zero
  for c in s do
    if c < 48 || c > 57 then
      return none
    let d := f.enter #[(c - 48).toUInt64, 0, 0, 0, 0, 0, 0, 0]
    acc := Mont.addMod f.m (Mont.mul f acc ten) d
  return some acc

def fq (s : String) : Fq :=
  match fromDecimal Bn254.fq s.toUTF8 with
  | some x => x
  | none => Mont.zero

/-- The decimal digits of an ordinary number (eight 32-bit digits). -/
def toDecimal (a0 : Mont.Num) : String := Id.run do
  let mut a := a0
  let mut out := ByteArray.empty
  let mut guard := 0
  while !(Mont.isZero a) && guard < 100 do
    -- divide by 10, most significant digit first
    let mut rem : UInt64 := 0
    let mut q : Mont.Num := Array.replicate 8 0
    let mut i := 8
    while i > 0 do
      i := i - 1
      let cur := (rem <<< 32) ||| a[i]!
      q := q.set! i (cur / 10)
      rem := cur % 10
    out := out.push (48 + rem.toUInt8)
    a := q
    guard := guard + 1
  if out.size == 0 then
    return "0"
  let mut rev := ByteArray.emptyWithCapacity out.size
  let mut k := out.size
  while k > 0 do
    k := k - 1
    rev := rev.push out[k]!
  return String.fromUTF8! rev

/-- A point of the curve in affine coordinates (Montgomery form), or the point at infinity. -/
structure P1 where
  x : Fq
  y : Fq
  inf : Bool
  deriving Inhabited

def p1Inf : P1 := ⟨Mont.zero, Mont.zero, true⟩

def p1OnCurve (a : P1) : Bool :=
  a.inf || Mont.same (fmul a.y a.y) (fadd (fmul (fmul a.x a.x) a.x) three)

def p2OnCurve (a : G2) : Bool :=
  a.infinite || Fq2.same (Fq2.mul a.y a.y) (Fq2.add (Fq2.mul (Fq2.mul a.x a.x) a.x) twistB)

def p1OfG1 (g : G1) : P1 :=
  if Mont.isZero g.z then p1Inf else
    let (x, y) := g1Affine g
    ⟨x, y, false⟩

def g1OfP1 (a : P1) : G1 := if a.inf then g1Infinity else ⟨a.x, a.y, one⟩

/-- A verifying key with one public input. -/
structure Key where
  alpha : P1
  beta : G2
  gamma : G2
  delta : G2
  ic0 : P1
  ic1 : P1
  deriving Inhabited

def p1Dec (x y : String) : P1 := ⟨fq x, fq y, false⟩
def p2Dec (x0 x1 y0 y1 : String) : G2 := ⟨⟨fq x0, fq x1⟩, ⟨fq y0, fq y1⟩, false⟩

def g2Gen : G2 := p2Dec
  "10857046999023057135944570762232829481370756359578518086990519993285655852781"
  "11559732032986387107991004021392285783925812861821192530917403151452391805634"
  "8495653923123431417604973247489272438418190587263600148770280649306958101930"
  "4082367875863433681332203403145435568316851327593401208105741076214120093531"

/-- `global_pvk`: mainnet's zkLogin key (`global_pvk_v2` returns the same key). -/
def prodKey : Key := ⟨
  p1Dec "21529901943976716921335152104180790524318946701278905588288070441048877064089"
    "7775817982019986089115946956794180159548389285968353014325286374017358010641",
  p2Dec "6600437987682835329040464538375790690815756241121776438004683031791078085074"
    "16207344858883952201936462217289725998755030546200154201671892670464461194903"
    "17943105074568074607580970189766801116106680981075272363121544016828311544390"
    "18339640667362802607939727433487930605412455701857832124655129852540230493587",
  g2Gen,
  p2Dec "19260309516619721648285279557078789954438346514188902804737557357941293711874"
    "2480422554560175324649200374556411861037961022026590718777465211464278308900"
    "14489104692423540990601374549557603533921811847080812036788172274404299703364"
    "12564378633583954025611992187142343628816140907276948128970903673042690269191",
  p1Dec "1607694606386445293170795095076356565829000940041894770459712091642365695804"
    "18066827569413962196795937356879694709963206118612267170825707780758040578649",
  p1Dec "20653794344898475822834426774542692225449366952113790098812854265588083247207"
    "3296759704176575765409730962060698204792513807296274014163938591826372646699"⟩

def insecureAlpha : P1 := p1Dec
  "20491192805390485299153009773594534940189261866228447918068658471970481763042"
  "9383485363053290200918347156157836566562967994039712273449902621266178545958"

def insecureBeta : G2 := p2Dec
  "6375614351688725206403948262868962793625744043794305715222011528459656738731"
  "4252822878758300859123897981450591353533073413197771768651442665752259397132"
  "10505242626370262277552901082094356697409835680220590971873171140371331206856"
  "21847035105528745403288232691147584728191162732299865338377159692350059136679"

/-- `insecure_pvk` (the test key, circuit v1). -/
def testKeyV1 : Key := ⟨insecureAlpha, insecureBeta, g2Gen, g2Gen,
  p1Dec "20701306374481714853949730154526815782802808896228594855451770849676897643964"
    "2766989084754673216772682210231588284954002353414778477810174100808747060165",
  p1Dec "501195541410525737371980194958674422793469475773065719916327137354779402600"
    "13527631693157515024233848630878973193664410306029731429350155106228769355415"⟩

/-- `insecure_pvk_v2` (the test key, circuit v2). -/
def testKeyV2 : Key := ⟨insecureAlpha, insecureBeta, g2Gen, g2Gen,
  p1Dec "7494019946711010262111829149650251402606293243816947408234427261113297488209"
    "15277037309547978131462479061393755632702482465205499508808087107719455935457",
  p1Dec "11337299590256247592846534480065240790944417381563410255189124427241414159992"
    "10513214342948426742825684049934611922239382370302051503558098869981509341761"⟩

def negP1 (a : P1) : P1 := if a.inf then a else ⟨a.x, fneg a.y, false⟩

/-- Is the product of the pairings of these pairs one? Pairs with a point at infinity count as one. -/
def productIsOne (ps : Array P1) (qs : Array G2) : Bool := Id.run do
  let mut g2s : Array G2 := Array.emptyWithCapacity 4
  let mut pxs : Array Fq := Array.emptyWithCapacity 4
  let mut pys : Array Fq := Array.emptyWithCapacity 4
  for k in [0:ps.size] do
    if !ps[k]!.inf && !qs[k]!.infinite then
      g2s := g2s.push qs[k]!
      pxs := pxs.push ps[k]!.x
      pys := pys.push ps[k]!.y
  if g2s.size == 0 then
    return true
  return isOne12 (finalPower (millerAll g2s pxs pys))

/-- `Groth16::verify_with_processed_vk(vk, &[x], (a, b, c))`; `x` an ordinary number below the
group order. The points must already be on their curves (and B in the subgroup). -/
def verify (k : Key) (x : Mont.Num) (a : P1) (b : G2) (c : P1) : Bool :=
  let l := p1OfG1 (g1Add (g1OfP1 k.ic0) (g1Scale x (g1OfP1 k.ic1)))
  productIsOne #[negP1 a, k.alpha, l, c] #[b, k.beta, k.gamma, k.delta]

-- ------------------------------------------------------------------ the byte API (arkworks encodings)
--
-- `fastcrypto_zkp::bn254::api::{prepare_pvk_bytes, verify_groth16_in_bytes}` (the `sui::groth16`
-- Move natives): points compressed as arkworks writes them (x little-endian; in the top bits of
-- the last byte 0x80 = y is the larger root, 0x40 = the point at infinity, both = invalid), the
-- target-group value as twelve little-endian numbers in arkworks' tower order. arkworks' final
-- exponentiation (Fuentes-Castañeda et al.) yields the pairing raised to 2z(6z²+3z+1); `arkPower`
-- turns `Bn254.finalPower`'s value into that one.

def r : Mont.Num := Bn254.order

/-- 2z(6z² + 3z + 1) for the curve parameter z. -/
def arkExponent : Mont.Num := #[0x3DDEDAF4, 0x2E5D4E22, 0xD9D9E38D, 0x1EA96B02, 0x15E307C8, 0x3BEC47DF, 0, 0]

def arkPower (x : Fq12) : Fq12 := pow12 x arkExponent

/-- 32 little-endian bytes at `o`, below the field modulus `m`: the ordinary number. -/
def leCanonical (b : ByteArray) (o : Nat) (m : Mont.Num) : Option Mont.Num :=
  let v := Mont.ofBytes b o false
  if Mont.atLeast v m then none else some v

/-- Is `y` (Montgomery form) the larger of y and −y, as canonical numbers? -/
def larger (y : Fq) : Bool := isLarger y

/-- G1 from 32 compressed bytes at `o`: `none` when invalid. -/
def g1FromCompressed (b : ByteArray) (o : Nat) : Option P1 := Id.run do
  let last := b[o + 31]!
  let neg := last >>> 7 == 1
  let inf := (last >>> 6) &&& 1 == 1
  if neg && inf then
    return none
  let raw := (b.extract o (o + 32)).set! 31 (last &&& 0x3F)
  match leCanonical raw 0 Bn254.p with
  | none => return none
  | some x =>
    if inf then
      return some p1Inf
    let xm := Bn254.fq.enter x
    match fsqrt (fadd (fmul (fmul xm xm) xm) three) with
    | none => return none
    | some y =>
      let y2 := if larger y == neg then y else fneg y
      return some ⟨xm, y2, false⟩

def g1ToCompressed (a : P1) : ByteArray :=
  if a.inf then (Fast.zeroed 32 32).set! 31 0x40
  else
    let out := Mont.toBytes (Bn254.fq.leave a.x) false
    if larger a.y then out.set! 31 (out[31]! ||| 0x80) else out

/-- G2 from 64 compressed bytes at `o` (on the twist and in its subgroup). -/
def g2FromCompressed (b : ByteArray) (o : Nat) : Option G2 := Id.run do
  match leCanonical b o Bn254.p with
  | none => return none
  | some c0 =>
    let last := b[o + 63]!
    let neg := last >>> 7 == 1
    let inf := (last >>> 6) &&& 1 == 1
    if neg && inf then
      return none
    let raw := (b.extract (o + 32) (o + 64)).set! 31 (last &&& 0x3F)
    match leCanonical raw 0 Bn254.p with
    | none => return none
    | some c1 =>
      if inf then
        return some g2Infinity
      let x : Fq2 := ⟨Bn254.fq.enter c0, Bn254.fq.enter c1⟩
      match sqrt2 (Fq2.add (Fq2.mul (Fq2.mul x x) x) twistB) with
      | none => return none
      | some y =>
        let y2 := if isLarger2 y == neg then y else Fq2.neg y
        let q : G2 := ⟨x, y2, false⟩
        if !(g2InSubgroup q) then
          return none
        return some q

def g2ToCompressed (q : G2) : ByteArray :=
  if q.infinite then (Fast.zeroed 64 64).set! 63 0x40
  else
    let out := Mont.toBytes (Bn254.fq.leave q.x.a) false ++ Mont.toBytes (Bn254.fq.leave q.x.b) false
    if isLarger2 q.y then out.set! 63 (out[63]! ||| 0x80) else out

def g2Neg (q : G2) : G2 := if q.infinite then q else ⟨q.x, Fq2.neg q.y, false⟩

/-- The w-power of arkworks' coefficient k (c0.c0, c0.c1, c0.c2, c1.c0, c1.c1, c1.c2). -/
def towerPower : Array Nat := #[0, 2, 4, 1, 3, 5]

/-- arkworks' 384 bytes of a target-group value from `Bn254`'s polynomial form. -/
def gtToBytes (x : Fq12) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 384
  for k in towerPower do
    let y := x[k + 6]!
    let re := fadd x[k]! (fmul nine y)
    out := out ++ Mont.toBytes (Bn254.fq.leave re) false ++ Mont.toBytes (Bn254.fq.leave y) false
  return out

def gtFromBytes (b : ByteArray) (o : Nat) : Option Fq12 := Id.run do
  let mut x : Fq12 := Array.replicate 12 Mont.zero
  for i in [0:6] do
    match leCanonical b (o + 64 * i) Bn254.p, leCanonical b (o + 64 * i + 32) Bn254.p with
    | some re, some im => x := addAt x towerPower[i]! ⟨Bn254.fq.enter re, Bn254.fq.enter im⟩
    | _, _ => return none
  return some x

/-- arkworks' `pairing(a, b)` value. -/
def arkPairing (a : P1) (b : G2) : Fq12 :=
  if a.inf || b.infinite then one12 else arkPower (finalPower (millerAll #[b] #[a.x] #[a.y]))

/-- The result of `prepare_pvk_bytes`: (ok, the four parts). -/
def prepareBytes (vk : ByteArray) : Bool × Array ByteArray := Id.run do
  let bad := (false, #[])
  if vk.size < 32 + 64 * 3 + 8 then
    return bad
  match g1FromCompressed vk 0, g2FromCompressed vk 32, g2FromCompressed vk 96, g2FromCompressed vk 160 with
  | some alpha, some beta, some gamma, some delta =>
    let n := (Fast.le64 vk 224).toNat
    let pos := 232
    if n > (vk.size - pos) / 32 then
      return bad
    let mut part0 := ByteArray.emptyWithCapacity (32 * n)
    for i in [0:n] do
      match g1FromCompressed vk (pos + 32 * i) with
      | none => return bad
      | some q => part0 := part0 ++ g1ToCompressed q
    return (true, #[part0, gtToBytes (arkPairing alpha beta), g2ToCompressed (g2Neg gamma), g2ToCompressed (g2Neg delta)])
  | _, _, _, _ => return bad

/-- `get_public_inputs_num` for BN254 sizes (none: not a key's length). -/
def publicInputsNum (vkLen : Nat) : Option Nat :=
  let prefix_ := 2 * 32 + 3 * 64 + 8
  if vkLen < prefix_ || (vkLen - prefix_) % 32 != 0 then none else some ((vkLen - prefix_) / 32)

/-- `verify_groth16_in_bytes`: (error kind as `ZkFail` text or "", accepted). The error order is
fastcrypto's: input length, prepared key parts, proof points, input scalars, input count. -/
def verifyBytes (part0 ab gneg dneg inputs proof : ByteArray) : String × Bool := Id.run do
  if inputs.size % 32 != 0 then
    return ("InputLengthWrong(32)", false)
  let nIn := inputs.size / 32
  if part0.size % 32 != 0 then
    return ("InvalidInput", false)
  let nPts := part0.size / 32
  let mut acc := g1Infinity
  for j in [0:nPts] do
    match g1FromCompressed part0 (32 * j) with
    | none => return ("InvalidInput", false)
    | some q =>
      if j == 0 then
        acc := g1OfP1 q
      else if j - 1 < nIn && nPts == nIn + 1 then
        match leCanonical inputs (32 * (j - 1)) r with
        | none => pure ()
        | some x => acc := g1Add acc (g1Scale x (g1OfP1 q))
  if ab.size < 384 then
    return ("InvalidInput", false)
  let abv := gtFromBytes ab 0
  if abv.isNone then
    return ("InvalidInput", false)
  if gneg.size < 64 || dneg.size < 64 then
    -- gamma is read (and fails) before delta; both are InvalidInput
    return ("InvalidInput", false)
  match g2FromCompressed gneg 0 with
  | none => return ("InvalidInput", false)
  | some gn =>
    match g2FromCompressed dneg 0 with
    | none => return ("InvalidInput", false)
    | some dn =>
      if proof.size < 128 then
        return ("InvalidInput", false)
      match g1FromCompressed proof 0, g2FromCompressed proof 32, g1FromCompressed proof 96 with
      | some a, some b, some c =>
        for i in [0:nIn] do
          if (leCanonical inputs (32 * i) r).isNone then
            return ("InvalidInput", false)
        if nPts != nIn + 1 then
          return ("GeneralError(\"malformed verifying key\")", false)
        let l := p1OfG1 acc
        let ps := #[a, l, c]
        let qs := #[b, gn, dn]
        let mut g2s : Array G2 := #[]
        let mut pxs : Array Fq := #[]
        let mut pys : Array Fq := #[]
        for k in [0:3] do
          if !ps[k]!.inf && !qs[k]!.infinite then
            g2s := g2s.push qs[k]!
            pxs := pxs.push ps[k]!.x
            pys := pys.push ps[k]!.y
        let e := if g2s.size == 0 then one12 else arkPower (finalPower (millerAll g2s pxs pys))
        let want := match abv with
          | some w => w
          | none => one12
        let mut same := true
        for k in [0:12] do
          if !(Mont.same e[k]! want[k]!) then
            same := false
        return ("", same)
      | _, _, _ => return ("InvalidInput", false)

end Groth16
