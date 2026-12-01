import Crypto.Blake2b
import Crypto.Sha256
import Crypto.Bls12381
import Crypto.Crc32c
import Crypto.ChaChaPoly

/-!
Each kernel a target has for a function defined in Lean, against that Lean definition (or the plain
Lean it stands for), on random inputs: 10,000 cases or more each. On wasm32 these are `gen_wasm.c`'s
kernels (SHA-256, BLAKE2b, the Fp and Fp2 operations, CRC-32C, the byte scans; with `--simd`, the SIMD128
forms);
on the native targets their own, or the same Lean twice. The output is the same everywhere.
-/

/-- xorshift64 -/
def next (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

def randBytes (n : Nat) (seed : UInt64) : ByteArray × UInt64 := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x := seed
  for _ in [0:n] do
    x := next x
    out := out.push (x >>> 24).toUInt8
  return (out, x)

def report (name : String) (cases bad : Nat) : IO Unit :=
  IO.println s!"{name}: {cases} cases, {bad} differ"

-- SHA-256: `Sha256.blocks` (the kernel) against `Fast.Ref.sha256Blocks`, 1 to 9 blocks from any offset.
def testSha256 : IO Unit := do
  let mut x : UInt64 := 0x243F6A8885A308D3
  let mut bad := 0
  let n := 10000
  for _ in [0:n] do
    x := next x
    let blocks := (x % 9).toNat + 1
    let off := ((x >>> 8) % 64).toNat
    let (st, x1) := randBytes 32 x
    let (data, x2) := randBytes (off + 64 * blocks + ((x >>> 16) % 3).toNat) x1
    x := x2
    if Sha256.blocks st data off blocks != Fast.Ref.sha256Blocks st data off blocks then
      bad := bad + 1
  report "sha256 blocks" n bad

-- BLAKE2b: `Blake2b.absorbPortable` (the kernel) against `Fast.Ref.blake2bBlocks` (the loop written
-- out in Lean), every length from 0 to 700 bytes and random ones up to 4 KiB, keyed (before = 128) too.
def b2Ref (s : Blake2b.State) (data : ByteArray) (before : Nat) : Blake2b.State :=
  let blocks := if data.size == 0 then 1 else (data.size + 127) / 128
  let st := Fast.Ref.blake2bBlocks (Blake2b.State.bytes s) data 0 blocks before.toUInt64 true
  ⟨Fast.le64 st 0, Fast.le64 st 8, Fast.le64 st 16, Fast.le64 st 24, Fast.le64 st 32, Fast.le64 st 40,
    Fast.le64 st 48, Fast.le64 st 56⟩

def sameState (a b : Blake2b.State) : Bool :=
  a.h0 == b.h0 && a.h1 == b.h1 && a.h2 == b.h2 && a.h3 == b.h3 && a.h4 == b.h4 && a.h5 == b.h5 &&
    a.h6 == b.h6 && a.h7 == b.h7

def testBlake2b : IO Unit := do
  let mut x : UInt64 := 0x13198A2E03707344
  let mut bad := 0
  let n := 10000
  for i in [0:n] do
    x := next x
    let len := if i < 701 then i else (x % 4097).toNat
    let (data, x1) := randBytes len x
    x := next x1
    let s : Blake2b.State := ⟨x, next x, Blake2b.iv2, Blake2b.iv3, x >>> 3, Blake2b.iv5, Blake2b.iv6, x * 3⟩
    let before := if i % 3 == 0 then 128 else 0
    if !sameState (Blake2b.absorbPortable s data before) (b2Ref s data before) then
      bad := bad + 1
  report "blake2b absorb" n bad

-- Fp: the field kernels against `Fast.Ref`'s Lean, on reduced inputs and on any 384-bit ones.
def randFp (x : UInt64) (reduced : Bool) : Bls.Fp × UInt64 := Id.run do
  let x0 := next x
  let x1 := next x0
  let x2 := next x1
  let x3 := next x2
  let x4 := next x3
  let x5 := next x4
  -- reduced: the top word below p's top word; otherwise the top word anything
  let top := if reduced then x5 % Bls.Fp.p.l5 else x5
  return (⟨x0, x1, x2, x3, x4, top⟩, x5)

def sameFp (a b : Bls.Fp) : Bool :=
  a.l0 == b.l0 && a.l1 == b.l1 && a.l2 == b.l2 && a.l3 == b.l3 && a.l4 == b.l4 && a.l5 == b.l5

def testFp : IO Unit := do
  let mut x : UInt64 := 0xA4093822299F31D0
  let mut badMul := 0
  let mut badAdd := 0
  let mut badSub := 0
  let mut badAny := 0
  let mut badSqr := 0
  let n := 20000
  for i in [0:n] do
    let (a, x1) := randFp x true
    let (b, x2) := randFp x1 true
    x := x2
    if !sameFp (Bls.Fp.mul a b) (Fast.Ref.mulMont381 a b) then badMul := badMul + 1
    if !sameFp (Bls.Fp.add a b) (Fast.Ref.addMod381 a b) then badAdd := badAdd + 1
    if !sameFp (Bls.Fp.subMod a b) (Fast.Ref.subMod381 a b) then badSub := badSub + 1
    -- a square: the same element as both operands
    if !sameFp (Bls.Fp.sqr a) (Fast.Ref.mulMont381 a a) then badSqr := badSqr + 1
    -- products of any 384-bit numbers (the fast path takes those below 2^382, the rest the exact one)
    let (c, x3) := randFp x (i % 2 == 0)
    let (d, x4) := randFp x3 false
    x := x4
    let d := if i % 4 == 1 then ⟨d.l0, d.l1, d.l2, d.l3, d.l4, d.l5 >>> 2⟩ else d
    if !sameFp (Bls.Fp.mul c d) (Fast.Ref.mulMont381 c d) then badAny := badAny + 1
    if !sameFp (Bls.Fp.sqr d) (Fast.Ref.mulMont381 d d) then badAny := badAny + 1
  report "fp mul" n badMul
  report "fp add" n badAdd
  report "fp sub" n badSub
  report "fp sqr" n badSqr
  report "fp mul and sqr, any 384-bit inputs" (2 * n) badAny

-- Fp.pow: the kernel (wasm32: a windowed exponentiation in limbs of its own) against the definition's loop
-- written out again, for the exponents verification uses, random ones of one to six words (leading zero
-- words too), small ones, and bases that are not reduced (which take the definition's own path).
def powRef (a : Bls.Fp) (e : Array UInt64) : Bls.Fp := Id.run do
  let mut acc := Bls.Fp.one
  let mut started := false
  let mut i := 64 * e.size
  while i > 0 do
    i := i - 1
    if started then
      acc := Bls.Fp.sqr acc
    if (e[i / 64]! >>> (i % 64).toUInt64) &&& 1 == 1 then
      acc := if started then Bls.Fp.mulMont acc a else a
      started := true
  return acc

def testFpPow : IO Unit := do
  let mut x : UInt64 := 0x3F84D5B5B5470917
  let mut bad := 0
  let n := 10000
  for i in [0:n] do
    let (a, x1) := randFp x (i % 7 != 0)
    x := next x1
    let a := if i % 97 == 3 then Bls.Fp.zero else if i % 97 == 5 then ⟨Bls.Fp.q0 - 1, Bls.Fp.q1, Bls.Fp.q2, Bls.Fp.q3, Bls.Fp.q4, Bls.Fp.q5⟩ else a
    let k := i % 6
    let e : Array UInt64 :=
      if k == 0 then Bls.Fp.pMinus2
      else if k == 1 then Bls.Fp.pPlus1Div4
      else if k == 2 then Bls.Fp.pMinus3Div4
      else if k == 3 then Bls.Fp.pMinus1Div2
      else if k == 4 then Id.run do
        let words := (x % 6).toNat + 1
        let mut e : Array UInt64 := #[]
        let mut y := x
        for j in [0:words] do
          y := next y
          e := e.push (if j + 1 == words && y &&& 3 == 0 then 0 else y)
        return e
      else #[x % 20, 0]
    if !sameFp (Bls.Fp.pow a e) (powRef a e) then bad := bad + 1
  report "fp pow" n bad

-- Fp2: the fused operations against the same Fp operations written out.
def sameFp2 (a b : Bls.Fp2) : Bool := sameFp a.c0 b.c0 && sameFp a.c1 b.c1

def testFp2 : IO Unit := do
  let mut x : UInt64 := 0x082EFA98EC4E6C89
  let mut bad := 0
  let n := 10000
  for _ in [0:n] do
    let (a0, x1) := randFp x true
    let (a1, x2) := randFp x1 true
    let (b0, x3) := randFp x2 true
    let (b1, x4) := randFp x3 true
    x := x4
    let a : Bls.Fp2 := ⟨a0, a1⟩
    let b : Bls.Fp2 := ⟨b0, b1⟩
    let t0 := Bls.Fp.mul a0 b0
    let t1 := Bls.Fp.mul a1 b1
    let t2 := Bls.Fp.mul (Bls.Fp.add a0 a1) (Bls.Fp.add b0 b1)
    let mul : Bls.Fp2 := ⟨Bls.Fp.subMod t0 t1, Bls.Fp.subMod (Bls.Fp.subMod t2 t0) t1⟩
    let sqr : Bls.Fp2 := ⟨Bls.Fp.mul (Bls.Fp.add a0 a1) (Bls.Fp.subMod a0 a1), Bls.Fp.dbl (Bls.Fp.mul a0 a1)⟩
    let add : Bls.Fp2 := ⟨Bls.Fp.add a0 b0, Bls.Fp.add a1 b1⟩
    let sub : Bls.Fp2 := ⟨Bls.Fp.subMod a0 b0, Bls.Fp.subMod a1 b1⟩
    let xi : Bls.Fp2 := ⟨Bls.Fp.subMod a0 a1, Bls.Fp.add a0 a1⟩
    -- the same value as both operands, and the result fed back in
    let aa := Bls.Fp2.mul a a
    if !(sameFp2 (Bls.Fp2.mul a b) mul && sameFp2 (Bls.Fp2.sqr a) sqr && sameFp2 (Bls.Fp2.add a b) add &&
        sameFp2 (Bls.Fp2.sub a b) sub && sameFp2 (Bls.Fp2.mulByXi a) xi &&
        sameFp2 (Bls.Fp2.sqr a) aa && sameFp2 (Bls.Fp2.mul aa aa) (Bls.Fp2.sqr (Bls.Fp2.sqr a))) then
      bad := bad + 1
  report "fp2 mul sqr add sub mulByXi" n bad

-- The tower: Fp6.mul and Fp12's mul, sqr, mulByLine and cyclotomicSqr (each one kernel on wasm32) against
-- their definitions in Tower.lean written out again over Fp2. Most operands are reduced; one case in
-- 25 has an operand whose top word is not below p's (the kernels' exact path), one in 25 zeros and p - 1.
def rFp2 (x : UInt64) (k : Nat) (i : Nat) : Bls.Fp2 × UInt64 := Id.run do
  let (a, x1) := randFp x (i % 25 != 7 || k != 3)
  let (b, x2) := randFp x1 true
  let pm1 : Bls.Fp := ⟨Bls.Fp.q0 - 1, Bls.Fp.q1, Bls.Fp.q2, Bls.Fp.q3, Bls.Fp.q4, Bls.Fp.q5⟩
  if i % 25 == 11 && k % 2 == 0 then return (⟨Bls.Fp.zero, pm1⟩, x2)
  if i % 25 == 13 && k % 3 == 1 then return (⟨pm1, pm1⟩, x2)
  return (⟨a, b⟩, x2)

def rFp6 (x : UInt64) (k i : Nat) : Bls.Fp6 × UInt64 :=
  let (a, x1) := rFp2 x k i
  let (b, x2) := rFp2 x1 (k + 1) i
  let (c, x3) := rFp2 x2 (k + 2) i
  (⟨a, b, c⟩, x3)

def rFp12 (x : UInt64) (k i : Nat) : Bls.Fp12 × UInt64 :=
  let (a, x1) := rFp6 x k i
  let (b, x2) := rFp6 x1 (k + 3) i
  (⟨a, b⟩, x2)

def sameFp6 (a b : Bls.Fp6) : Bool := sameFp2 a.c0 b.c0 && sameFp2 a.c1 b.c1 && sameFp2 a.c2 b.c2
def sameFp12 (a b : Bls.Fp12) : Bool := sameFp6 a.c0 b.c0 && sameFp6 a.c1 b.c1

open Bls in
def fp6AddR (a b : Fp6) : Fp6 := ⟨Fp2.add a.c0 b.c0, Fp2.add a.c1 b.c1, Fp2.add a.c2 b.c2⟩
open Bls in
def fp6SubR (a b : Fp6) : Fp6 := ⟨Fp2.sub a.c0 b.c0, Fp2.sub a.c1 b.c1, Fp2.sub a.c2 b.c2⟩
open Bls in
def fp6ByVR (a : Fp6) : Fp6 := ⟨Fp2.mulByXi a.c2, a.c0, a.c1⟩
open Bls in
def fp6MulR (a b : Fp6) : Fp6 :=
  let t0 := Fp2.mul a.c0 b.c0
  let t1 := Fp2.mul a.c1 b.c1
  let t2 := Fp2.mul a.c2 b.c2
  let t3 := Fp2.mulByXi (Fp2.sub (Fp2.sub (Fp2.mul (Fp2.add a.c1 a.c2) (Fp2.add b.c1 b.c2)) t1) t2)
  let r1 := Fp2.add (Fp2.sub (Fp2.sub (Fp2.mul (Fp2.add a.c0 a.c1) (Fp2.add b.c0 b.c1)) t0) t1) (Fp2.mulByXi t2)
  let r2 := Fp2.add (Fp2.sub (Fp2.sub (Fp2.mul (Fp2.add a.c0 a.c2) (Fp2.add b.c0 b.c2)) t0) t2) t1
  ⟨Fp2.add t3 t0, r1, r2⟩
open Bls in
def fp6By01R (a : Fp6) (b0 b1 : Fp2) : Fp6 :=
  let t0 := Fp2.mul a.c0 b0
  let t1 := Fp2.mul a.c1 b1
  let t3 := Fp2.mulByXi (Fp2.mul a.c2 b1)
  let r1 := Fp2.sub (Fp2.sub (Fp2.mul (Fp2.add a.c0 a.c1) (Fp2.add b0 b1)) t0) t1
  let r2 := Fp2.add (Fp2.mul a.c2 b0) t1
  ⟨Fp2.add t3 t0, r1, r2⟩
open Bls in
def fp6By1R (a : Fp6) (b : Fp2) : Fp6 := ⟨Fp2.mulByXi (Fp2.mul a.c2 b), Fp2.mul a.c0 b, Fp2.mul a.c1 b⟩
open Bls in
def fp12MulR (a b : Fp12) : Fp12 :=
  let t0 := fp6MulR a.c0 b.c0
  let t1 := fp6MulR a.c1 b.c1
  let r1 := fp6SubR (fp6SubR (fp6MulR (fp6AddR a.c0 a.c1) (fp6AddR b.c0 b.c1)) t0) t1
  ⟨fp6AddR t0 (fp6ByVR t1), r1⟩
open Bls in
def fp12SqrR (a : Fp12) : Fp12 :=
  let t0 := fp6MulR (fp6AddR a.c0 a.c1) (fp6AddR a.c0 (fp6ByVR a.c1))
  let t1 := fp6MulR a.c0 a.c1
  ⟨fp6SubR (fp6SubR t0 t1) (fp6ByVR t1), fp6AddR t1 t1⟩
open Bls in
def fp12LineR (a : Fp12) (l0 l1 l2 : Fp2) : Fp12 :=
  let t0 := fp6By01R a.c0 l0 l1
  let t1 := fp6By1R a.c1 l2
  let r1 := fp6SubR (fp6SubR (fp6By01R (fp6AddR a.c0 a.c1) l0 (Fp2.add l1 l2)) t0) t1
  ⟨fp6AddR t0 (fp6ByVR t1), r1⟩
open Bls in
def sqrFp4R (a0 a1 : Fp2) : Fp2 × Fp2 :=
  let t0 := Fp2.sqr a0
  let t1 := Fp2.sqr a1
  (Fp2.add (Fp2.mulByXi t1) t0, Fp2.sub (Fp2.sub (Fp2.sqr (Fp2.add a0 a1)) t0) t1)
open Bls in
def fp12CycR (a : Fp12) : Fp12 :=
  let (t00, t01) := sqrFp4R a.c0.c0 a.c1.c1
  let (t10, t11) := sqrFp4R a.c1.c0 a.c0.c2
  let (t20, t21) := sqrFp4R a.c0.c1 a.c1.c2
  let r00 := Fp2.add (Fp2.dbl (Fp2.sub t00 a.c0.c0)) t00
  let r01 := Fp2.add (Fp2.dbl (Fp2.sub t10 a.c0.c1)) t10
  let r02 := Fp2.add (Fp2.dbl (Fp2.sub t20 a.c0.c2)) t20
  let x21 := Fp2.mulByXi t21
  let r10 := Fp2.add (Fp2.dbl (Fp2.add x21 a.c1.c0)) x21
  let r11 := Fp2.add (Fp2.dbl (Fp2.add t01 a.c1.c1)) t01
  let r12 := Fp2.add (Fp2.dbl (Fp2.add t11 a.c1.c2)) t11
  ⟨⟨r00, r01, r02⟩, ⟨r10, r11, r12⟩⟩

def testTower : IO Unit := do
  let mut x : UInt64 := 0xC0AC29B7C97C50DD
  let n := 10000
  let mut b6 := 0
  let mut bMul := 0
  let mut bSqr := 0
  let mut bLine := 0
  let mut bCyc := 0
  for i in [0:n] do
    let (a, x1) := rFp12 x 0 i
    let (b, x2) := rFp12 x1 1 i
    let (l0, x3) := rFp2 x2 2 i
    let (l1, x4) := rFp2 x3 3 i
    let (l2, x5) := rFp2 x4 4 i
    x := x5
    if !sameFp6 (Bls.Fp6.mul a.c0 b.c1) (fp6MulR a.c0 b.c1) then b6 := b6 + 1
    if !sameFp12 (Bls.Fp12.mul a b) (fp12MulR a b) then bMul := bMul + 1
    if !sameFp12 (Bls.Fp12.sqr a) (fp12SqrR a) then bSqr := bSqr + 1
    if !sameFp12 (Bls.Fp12.mulByLine a l0 l1 l2) (fp12LineR a l0 l1 l2) then bLine := bLine + 1
    if !sameFp12 (Bls.Fp12.cyclotomicSqr a) (fp12CycR a) then bCyc := bCyc + 1
  report "fp6 mul" n b6
  report "fp12 mul" n bMul
  report "fp12 sqr" n bSqr
  report "fp12 mulByLine" n bLine
  report "fp12 cyclotomicSqr" n bCyc

-- Byte scans: `Fast.zeroRun`, `Fast.plainRun` and `Fast.sameAt` against the byte-at-a-time loops.
def zeroRunRef (b : ByteArray) (i stop : Nat) : Nat := Id.run do
  let mut n := 0
  while i + n < stop && i + n < b.size && b[i + n]! == 0 do
    n := n + 1
  return n

def plainRunRef (b : ByteArray) (i stop : Nat) : Nat := Id.run do
  let mut n := 0
  while i + n < stop && i + n < b.size && b[i + n]! != 0 do
    n := n + 1
  return n

def sameAtRef (b : ByteArray) (o : Nat) (c : ByteArray) (p n : Nat) : Bool := Id.run do
  if o + n > b.size || p + n > c.size then
    return false
  for i in [0:n] do
    if b[o + i]! != c[p + i]! then
      return false
  return true

def testScans : IO Unit := do
  let mut x : UInt64 := 0x452821E638D01377
  let mut badZ := 0
  let mut badP := 0
  let mut badS := 0
  let n := 10000
  for _ in [0:n] do
    x := next x
    let len := (x % 300).toNat
    -- runs of zeros and of other bytes, with lengths around the 8, 16 and 32-byte steps
    let mut b := ByteArray.emptyWithCapacity len
    let mut zero := x &&& 1 == 1
    while b.size < len do
      x := next x
      let run := (x % 70).toNat
      for _ in [0:run] do
        if b.size < len then
          x := next x
          b := b.push (if zero then 0 else ((x >>> 32) % 255 + 1).toUInt8)
      zero := !zero
    x := next x
    let i := if len == 0 then 0 else (x % len.toUInt64).toNat
    let stop := i + ((x >>> 20) % 320).toNat
    if Fast.zeroRun b i stop != zeroRunRef b i stop then badZ := badZ + 1
    if Fast.plainRun b i stop != plainRunRef b i stop then badP := badP + 1
    -- a copy, with one byte changed (or not), compared from shifted offsets
    let pre := ((x >>> 40) % 5).toNat
    let mut c := Fast.zeroed pre pre
    c := c ++ b
    let at_ := (x >>> 8).toNat % (len + 1)
    if x &&& 2 == 2 && at_ < len then
      c := c.set! (pre + at_) (c[pre + at_]! + 1)
    let o := (x >>> 50).toNat % (len + 1)
    let cnt := (x >>> 30).toNat % (len + 2)
    if Fast.sameAt b o c (pre + o) cnt != sameAtRef b o c (pre + o) cnt then badS := badS + 1
  report "zeroRun" n badZ
  report "plainRun" n badP
  report "sameAt" n badS

-- CRC-32C: `Crc32c.updateSliceSoft` (the kernel on wasm32: eight bytes a step) against the bitwise
-- `Fast.Ref.crc32cSlice`, 0 to 600 bytes from any offset, lengths past the end (to 2^64 - 1) and offsets
-- at or past it.
def testCrc32c : IO Unit := do
  let mut x : UInt64 := 0xA4093822299F31D0
  let mut bad := 0
  let n := 10000
  for _ in [0:n] do
    x := next x
    let size := (x % 601).toNat
    let (b, x1) := randBytes size x
    x := next x1
    let off := (x % (size.toUInt64 + 12)).toNat
    let len := match (x >>> 10) % 4 with
      | 0 => 0xFFFFFFFFFFFFFFFF - off
      | 1 => ((x >>> 20) % 700).toNat
      | _ => if off < size then ((x >>> 20) % (size - off + 1).toUInt64).toNat else 0
    let crc := (x >>> 32).toUInt32
    if Crc32c.updateSliceSoft crc b off len != Fast.Ref.crc32cSlice crc b off len then
      bad := bad + 1
  report "crc32c" n bad

-- ChaCha20: `ChaChaPoly.xorStream` (on wasm32 --simd: 4-lane SIMD128 kernel, 256 bytes/step + scalar tail)
-- against the single-block Lean reference `ChaChaPoly.xorStreamWith false 0`, across lengths 0..600 and
-- 32-bit counter wraparound.
def testChaCha20 : IO Unit := do
  let mut x : UInt64 := 0x9E3779B97F4A7C15
  let mut bad := 0
  let n := 2000
  for i in [0:n] do
    x := next x
    let len := if i < 320 then i else (x % 600).toNat
    let (kb, x1) := randBytes 32 x
    let (nonce, x2) := randBytes 12 x1
    let (data, x3) := randBytes len x2
    x := next x3
    let key := ChaChaPoly.keyWords kb
    let ctr : UInt32 := if i % 5 == 0 then (0xFFFFFFFC + (i % 6).toUInt32) else (x >>> 32).toUInt32
    if ChaChaPoly.xorStream key ctr nonce data != ChaChaPoly.xorStreamWith false 0 key ctr nonce data then
      bad := bad + 1
  report "chacha20 xorStream" n bad

def main : IO Unit := do
  testSha256
  testBlake2b
  testFp
  testFpPow
  testFp2
  testTower
  testScans
  testCrc32c
  testChaCha20
