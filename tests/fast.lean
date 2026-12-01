import Fast
import Encoding.Hex
import Crypto.Sha256
import Crypto.Bls12381.Fp
import Crypto.Bls12381.Fp8
import Crypto.Ed25519

/-! `lib/Fast.lean` defines, in Lean, the operations `leanc` compiles to
single instructions. Here both are run on the same inputs: what this
prints under the official toolchain is the definitions' answer, and the
compiled program has to print the same, with the processor's own vector
instructions where it has them (and the definitions, compiled, where it
does not). -/

/-- A file of 40 registers with nothing regular about it. -/
def file : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 2560
  let mut x : UInt64 := 0x9E3779B97F4A7C15
  for _ in [0:2560] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    f := f.push (x >>> 32).toUInt8
  return f

def digest (f : ByteArray) : String := Hex.encode ((Sha256.hash f).extract 0 12)

/-- splitmix64's step: a stream of numbers with nothing regular about them. -/
def splitmix (x : UInt64) : UInt64 :=
  let z := x + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- BLS12-381's Montgomery product, `Fast.mulMont381` (on x86-64 a kernel: `mulx`/`adcx`/`adox`, or
`mul`/`adc`) against its definition: the edges (0, 1, p − 1, R, R², p itself and the largest six words)
in every pair, then 3,000 pairs, every other one reduced below p and the rest any 384-bit numbers (the
definition answers for those too, and the kernel must give the same). Prints a digest of the products. -/
def pairs381 : Array (Bls.Fp × Bls.Fp) := Id.run do
  let edges : Array Bls.Fp := #[Bls.Fp.zero, ⟨1, 0, 0, 0, 0, 0⟩, (Bls.Fp.subRaw Bls.Fp.p ⟨1, 0, 0, 0, 0, 0⟩).1,
    Bls.Fp.one, Bls.Fp.r2, Bls.Fp.p,
    ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩]
  let mut pairs : Array (Bls.Fp × Bls.Fp) := #[]
  for a in edges do
    for b in edges do
      pairs := pairs.push (a, b)
  let mut x : UInt64 := 0x0123456789ABCDEF
  for i in [0:3000] do
    let mut w : Array UInt64 := #[]
    for _ in [0:12] do
      x := splitmix x
      w := w.push x
    let top : UInt64 := if i % 2 == 0 then 0x0FFFFFFFFFFFFFFF else 0xFFFFFFFFFFFFFFFF
    pairs := pairs.push (⟨w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]! &&& top⟩, ⟨w[6]!, w[7]!, w[8]!, w[9]!, w[10]!, w[11]! &&& top⟩)
  return pairs

def push381 (out : ByteArray) (r : Bls.Fp) : ByteArray :=
  Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 out r.l0) r.l1) r.l2) r.l3) r.l4) r.l5

def montCheck : String := Id.run do
  let pairs := pairs381
  let mut out := ByteArray.emptyWithCapacity (48 * pairs.size)
  let mut differ := 0
  for i in [0:pairs.size] do
    let a := pairs[i]!.1
    let b := pairs[i]!.2
    let r := Fast.mulMont381 a b
    if !Bls.Fp.eq r (Fast.Ref.mulMont381 a b) then
      differ := differ + 1
    out := Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 out r.l0) r.l1) r.l2) r.l3) r.l4) r.l5
  return s!"mulMont381: {pairs.size} products {digest out}, {differ} differ from the definition"

/-- The sum and the difference modulo p (`Fast.addMod381`, `Fast.subMod381`: kernels on AArch64 and x86-64)
against their definitions, on the same pairs, both ways round. -/
def addSubCheck : String := Id.run do
  let pairs := pairs381
  let mut sums := ByteArray.emptyWithCapacity (96 * pairs.size)
  let mut diffs := ByteArray.emptyWithCapacity (96 * pairs.size)
  let mut differ := 0
  for i in [0:pairs.size] do
    let a := pairs[i]!.1
    let b := pairs[i]!.2
    let s := Fast.addMod381 a b
    let t := Fast.addMod381 b a
    let d := Fast.subMod381 a b
    let e := Fast.subMod381 b a
    if !Bls.Fp.eq s (Fast.Ref.addMod381 a b) || !Bls.Fp.eq t (Fast.Ref.addMod381 b a) then
      differ := differ + 1
    if !Bls.Fp.eq d (Fast.Ref.subMod381 a b) || !Bls.Fp.eq e (Fast.Ref.subMod381 b a) then
      differ := differ + 1
    sums := push381 (push381 sums s) t
    diffs := push381 (push381 diffs d) e
  return s!"addMod381, subMod381: {2 * pairs.size} sums {digest sums}, differences {digest diffs}, {differ} differ from the definitions"

/-- SHA-512's compression (`Fast.sha512Blocks`: the SHA-512 instructions on AArch64 with FEAT_SHA512)
against its definition, from a state that is not the standard one, at offsets that are not aligned. -/
def sha512Check (f : ByteArray) : String := Id.run do
  let mut st := f.extract 100 164
  let mut differ := 0
  let mut out := ByteArray.empty
  let offs : Array Nat := #[0, 3, 128, 1, 77, 2432]
  let counts : Array Nat := #[1, 2, 5, 19, 0, 1]
  for i in [0:offs.size] do
    let off := offs[i]!
    let blocks := counts[i]!
    let a := if Fast.sha512 then Fast.sha512Blocks st f off blocks else Fast.Ref.sha512Blocks st f off blocks
    let b := Fast.Ref.sha512Blocks st f off blocks
    if a != b then
      differ := differ + 1
    out := out ++ a
    st := a
  return s!"sha512Blocks: {digest out}, {differ} differ from the definition"

/-- BLAKE2b's compression (`Fast.blake2bBlocks`: one routine on AArch64) against its definition: whole
blocks, unaligned ones, blocks that run past the end of the data (read as zero) or lie wholly past it,
with and without the final flag, from a state that is not the standard one; and from offsets past the
end of the data, where the definition reads zeros and counts no bytes of it (none, one or more blocks). -/
def blake2bCheck (f : ByteArray) : String := Id.run do
  let mut st := f.extract 300 364
  let mut differ := 0
  let mut out := ByteArray.empty
  let offs : Array Nat := #[0, 3, 2500, 2560, 1, 2400, 77, 2432, 2561, 2561, 2561, 3000, 5000, 2560, 9000]
  let counts : Array Nat := #[1, 2, 1, 1, 19, 3, 0, 1, 0, 1, 2, 3, 0, 0, 1]
  let ts : Array UInt64 := #[0, 128, 5, 7, 1000, 0xFFFFFFFFFFFFFF00, 0, 1, 9, 0xFFFFFFFFFFFFFF80, 3, 0, 4, 2, 128]
  for i in [0:offs.size] do
    let last := i % 3 != 0
    let a := if Fast.a64 then Fast.blake2bBlocks st f offs[i]! counts[i]! ts[i]! last
      else Fast.Ref.blake2bBlocks st f offs[i]! counts[i]! ts[i]! last
    if a != Fast.Ref.blake2bBlocks st f offs[i]! counts[i]! ts[i]! last then
      differ := differ + 1
    out := out ++ a
    st := a
  return s!"blake2bBlocks: {digest out}, {differ} differ from the definition"

def push25519 (out : ByteArray) (r : Ed25519.Fe) : ByteArray :=
  let out := Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 out r.l0) r.l1) r.l2) r.l3) r.l4
  Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 out r.l5) r.l6) r.l7) r.l8) r.l9

def same25519 (a b : Ed25519.Fe) : Bool :=
  a.l0 == b.l0 && a.l1 == b.l1 && a.l2 == b.l2 && a.l3 == b.l3 && a.l4 == b.l4 && a.l5 == b.l5 &&
    a.l6 == b.l6 && a.l7 == b.l7 && a.l8 == b.l8 && a.l9 == b.l9

/-- Ed25519's field product and square (`Fast.mul25519`, `Fast.sq25519`: routines on AArch64) against
their definitions: limbs within the invariant (below 2^26 + 2^14), at its edge, and any 64-bit words
(the definitions' arithmetic is modulo 2^64, and the routines' must be too). -/
def fe25519Check : String := Id.run do
  let mut x : UInt64 := 0xFEDCBA9876543210
  let mut out := ByteArray.empty
  let mut differ := 0
  for i in [0:2000] do
    let mut w : Array UInt64 := #[]
    for _ in [0:20] do
      x := splitmix x
      w := w.push x
    let m : UInt64 := if i % 3 == 0 then 0x3ffffff else if i % 3 == 1 then 0x3ffffff + 0x4000 else 0xFFFFFFFFFFFFFFFF
    let lim : UInt64 := if i % 3 == 1 then 0x3ffffff + 0x3fff else m
    let a : Ed25519.Fe := ⟨min (w[0]! &&& m) lim, min (w[1]! &&& m) lim, min (w[2]! &&& m) lim, min (w[3]! &&& m) lim,
      min (w[4]! &&& m) lim, min (w[5]! &&& m) lim, min (w[6]! &&& m) lim, min (w[7]! &&& m) lim, min (w[8]! &&& m) lim,
      min (w[9]! &&& m) lim⟩
    let b : Ed25519.Fe := ⟨min (w[10]! &&& m) lim, min (w[11]! &&& m) lim, min (w[12]! &&& m) lim, min (w[13]! &&& m) lim,
      min (w[14]! &&& m) lim, min (w[15]! &&& m) lim, min (w[16]! &&& m) lim, min (w[17]! &&& m) lim,
      min (w[18]! &&& m) lim, min (w[19]! &&& m) lim⟩
    let p := Fast.mul25519 a b
    let q := Fast.sq25519 a
    if !same25519 p (Fast.Ref.mul25519 a b) || !same25519 q (Fast.Ref.sq25519 a) then
      differ := differ + 1
    out := push25519 (push25519 out p) q
  return s!"mul25519, sq25519: 2000 pairs {digest out}, {differ} differ from the definitions"

/-- The number in lane `e` of registers `s` to `s + 7`, eight 52-bit digits (official Lean only: a
`Nat` of 416 bits). -/
def lane52 (f : ByteArray) (s e : Nat) : Nat := Id.run do
  let mut x := 0
  let mut w := 1
  for j in [0:8] do
    x := x + (Fast.le64 f (64 * (s + j) + 8 * e) &&& 0xFFFFFFFFFFFFF).toNat * w
    w := w * 0x10000000000000
  return x

/-- REDC with `R = 2⁴¹⁶`, reduced once, as `Fast.Ref.fpMul8` says it computes (official Lean only). -/
def redc416 (t : Nat) : Nat := Id.run do
  let p := 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
  let mut r := 1
  for _ in [0:8] do
    r := r * 0x10000000000000
  -- p⁻¹ mod 2⁴¹⁶ by Newton's iteration (each step doubles the bits that are right), then negated
  let mut x := 1
  for _ in [0:9] do
    x := x * (2 + r - p * x % r) % r
  let m := t % r * (r - x) % r
  let u := (t + m * p) / r
  return if u >= p then u - p else u

/-- `Fast.fpMul8` (on x86-64 with AVX-512 IFMA the routine, elsewhere the definition) on lanes of
reduced numbers and of any eight 52-bit digits, with bits above the 52 in some digits (they are not
looked at), in place and not: a digest of the products. Under official Lean every lane is also
checked against REDC itself, which is what the expected output's `true` certifies; leanc's programs
cannot hold 416-bit numbers and print it without that check. -/
def fpMul8Check : String := Id.run do
  let native := Fast.x86 && Fast.ifma
  let mut x : UInt64 := 0x5555AAAA0F0F0F0F
  let mut f := Fast.zeroed (64 * 24) (64 * 24)
  let mut redc := true
  let mut all := ByteArray.empty
  for round in [0:24] do
    for k in [0:16] do
      for e in [0:8] do
        x := splitmix x
        -- lanes 0-3 below p (top digit small), lanes 4-7 any digits; garbage above bit 52 in some
        let top := if e < 4 && k % 8 == 7 then x % 0x1A011 else x
        let junk : UInt64 := if e == 6 && round % 3 == 0 then 0xFFF0000000000000 else 0
        f := Fast.put64 f (64 * k + 8 * e) ((top &&& 0xFFFFFFFFFFFFF) ||| junk)
    let g := if native then Fast.fpMul8 f 16 0 8 else Fast.Ref.fpMul8 f 16 0 8
    let h := if native then Fast.fpMul8 g 8 8 16 else Fast.Ref.fpMul8 g 8 8 16
    if !Fast.compiled then
      for e in [0:8] do
        if lane52 g 16 e != redc416 (lane52 f 0 e * lane52 f 8 e) then
          redc := false
        if lane52 h 8 e != redc416 (lane52 g 8 e * lane52 g 16 e) then
          redc := false
    all := all ++ h.extract 512 1536
  return s!"fpMul8: {digest all}, REDC (official Lean): {redc}"

/-- `Bls.Fp8.powManyWith` (eight lanes of `fpMul8`, in and out of the 52-bit form) against `Fp.pow` on
each element: an inverse, a square root's exponent, a one-word exponent and zero, for 1, 3 and 8
elements. -/
def powManyCheck : String := Id.run do
  let native := Fast.x86 && Fast.ifma
  let mut x : UInt64 := 77
  let mut xs : Array Bls.Fp := #[]
  for _ in [0:8] do
    x := splitmix x
    let y := splitmix x
    xs := xs.push (Bls.Fp.mulMont (Bls.Fp.ofNat x) (Bls.Fp.ofNat y))
  let mut agree := true
  let mut all := ByteArray.empty
  for e in #[Bls.Fp.pMinus2, Bls.Fp.pPlus1Div4, #[0xFEDCBA9876543210], #[0]] do
    for n in #[1, 3, 8] do
      let mut part : Array Bls.Fp := #[]
      for i in [0:n] do
        part := part.push xs[i]!
      let got := Bls.Fp8.powManyWith native part e
      for i in [0:n] do
        let want := Bls.Fp.pow part[i]! e
        if !Bls.Fp.eq got[i]! want then
          agree := false
        all := all ++ Bls.Fp.toBytes want
  return s!"powMany: {digest all}, the same as Fp.pow: {agree}, 2^448 mod p: {Bls.Fp.eq Bls.Fp8.c448 (Bls.Fp.enter ⟨0, 1, 0, 0, 0, 0⟩)}"

def main : IO Unit := do
  let f := file
  IO.println s!"the file: {digest f}"
  -- numbers in byte arrays, in range and across the end
  let mut line := ""
  for o in #[0, 1, 7, 2552, 2553, 2555, 2558, 2559, 2560, 5000] do
    line := line ++ s!" {Fast.le16 f o}/{Fast.le32 f o}/{Fast.le64 f o}"
  IO.println s!"reads:{line}"
  let mut g := f
  g := Fast.put16 g 3 0xBEEF
  g := Fast.put32 g 100 0x01234567
  g := Fast.put64 g 2552 0x0123456789ABCDEF
  g := Fast.put64 g 9 0xFFFFFFFFFFFFFFFF
  g := Fast.put32 g 21 0xFFFFFFFF00000000
  g := Fast.put16 g 2558 0x1FFFF
  IO.println s!"writes: {digest g}; the original is untouched: {digest f}"
  IO.println s!"high halves: {Fast.mulHi 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF} {Fast.mulHi 0x123456789ABCDEF0 0xFEDCBA9876543210} {Fast.mulHi 3 5} {Fast.mulHi 0x8000000000000000 2}"
  -- the vector operations: by instruction where the processor has them
  let wide := Fast.wide
  let mut v := f
  v := if wide then Fast.add32 v 3 1 2 else Fast.Ref.add32 v 3 1 2
  IO.println s!"add32: {digest v}"
  v := if wide then Fast.xor v 4 3 0 else Fast.Ref.xor v 4 3 0
  IO.println s!"xor: {digest v}"
  v := if wide then Fast.ror32 v 5 4 7 else Fast.Ref.ror32 v 5 4 7
  v := if wide then Fast.ror32 v 5 5 16 else Fast.Ref.ror32 v 5 5 16
  v := if wide then Fast.ror32 v 6 5 31 else Fast.Ref.ror32 v 6 5 31
  IO.println s!"ror32: {digest v}"
  v := if wide then Fast.and v 7 6 39 else Fast.Ref.and v 7 6 39
  IO.println s!"and: {digest v}"
  v := if wide then Fast.add16 v 8 7 6 else Fast.Ref.add16 v 8 7 6
  v := if wide then Fast.sub16 v 9 8 5 else Fast.Ref.sub16 v 9 8 5
  IO.println s!"add16, sub16: {digest v}"
  v := if wide then Fast.add64 v 10 9 8 else Fast.Ref.add64 v 10 9 8
  v := if wide then Fast.srl64 v 11 10 13 else Fast.Ref.srl64 v 11 10 13
  v := if wide then Fast.sll64 v 12 11 51 else Fast.Ref.sll64 v 12 11 51
  IO.println s!"add64, srl64, sll64: {digest v}"
  -- in place: a register may be an operand and the result
  v := if wide then Fast.add32 v 12 12 12 else Fast.Ref.add32 v 12 12 12
  v := if wide then Fast.xor v 39 39 0 else Fast.Ref.xor v 39 39 0
  IO.println s!"in place, and the last register: {digest v}"
  let ifma := Fast.ifma
  v := if ifma then Fast.madd52lo v 13 12 11 10 else Fast.Ref.madd52lo v 13 12 11 10
  v := if ifma then Fast.madd52hi v 14 13 9 8 else Fast.Ref.madd52hi v 14 13 9 8
  IO.println s!"madd52lo, madd52hi: {digest v}"
  v := if wide then Fast.move v 15 14 else Fast.Ref.move v 15 14
  v := if wide then Fast.set32 v 16 (Fast.le64 f 77) else Fast.Ref.set32 v 16 (Fast.le64 f 77)
  v := if wide then Fast.add32x3 v 17 16 15 14 else Fast.Ref.add32x3 v 17 16 15 14
  v := if wide then Fast.xorRor32 v 18 17 3 12 else Fast.Ref.xorRor32 v 18 17 3 12
  v := if wide then Fast.xorRor32 v 18 18 2 7 else Fast.Ref.xorRor32 v 18 18 2 7
  IO.println s!"move, set32, add32x3, xorRor32: {digest v}"
  v := if wide then Fast.unpackLow32 v 19 18 17 else Fast.Ref.unpackLow32 v 19 18 17
  v := if wide then Fast.unpackHigh32 v 20 18 17 else Fast.Ref.unpackHigh32 v 20 18 17
  v := if wide then Fast.unpackLow64 v 21 20 19 else Fast.Ref.unpackLow64 v 21 20 19
  v := if wide then Fast.unpackHigh64 v 22 20 19 else Fast.Ref.unpackHigh64 v 22 20 19
  v := if wide then Fast.shuffle128 v 23 22 21 0x88 else Fast.Ref.shuffle128 v 23 22 21 0x88
  v := if wide then Fast.shuffle128 v 24 22 21 0xDD else Fast.Ref.shuffle128 v 24 22 21 0xDD
  v := if wide then Fast.shuffle128 v 24 24 23 0x1B else Fast.Ref.shuffle128 v 24 24 23 0x1B
  v := if wide then Fast.unpackLow32 v 19 19 20 else Fast.Ref.unpackLow32 v 19 19 20
  IO.println s!"interleaving and picking quarters: {digest v}"
  v := if wide then Fast.quarter32 v 25 26 27 28 3 4 else Fast.Ref.quarter32 v 25 26 27 28 3 4
  v := if wide then Fast.quarter32 v 28 25 26 27 39 0 else Fast.Ref.quarter32 v 28 25 26 27 39 0
  IO.println s!"the quarter-round: {digest v}"
  -- a count past the lane's width is taken modulo it, as the definitions do (UInt64 and UInt32 shifts)
  v := if wide then Fast.srl64 v 29 12 64 else Fast.Ref.srl64 v 29 12 64
  v := if wide then Fast.sll64 v 30 29 65 else Fast.Ref.sll64 v 30 29 65
  v := if wide then Fast.srl64 v 31 30 255 else Fast.Ref.srl64 v 31 30 255
  v := if wide then Fast.sll64 v 32 31 128 else Fast.Ref.sll64 v 32 31 128
  v := if wide then Fast.ror32 v 33 32 45 else Fast.Ref.ror32 v 33 32 45
  v := if wide then Fast.xorRor32 v 34 33 32 200 else Fast.Ref.xorRor32 v 34 33 32 200
  IO.println s!"counts past the width: {digest v}"
  -- the quarter-round's eight steps in order when its registers repeat
  v := if wide then Fast.quarter32 v 25 26 27 26 3 4 else Fast.Ref.quarter32 v 25 26 27 26 3 4
  v := if wide then Fast.quarter32 v 25 26 27 28 3 25 else Fast.Ref.quarter32 v 25 26 27 28 3 25
  v := if wide then Fast.quarter32 v 30 31 32 33 32 34 else Fast.Ref.quarter32 v 30 31 32 33 32 34
  v := if wide then Fast.quarter32 v 35 35 35 35 35 35 else Fast.Ref.quarter32 v 35 35 35 35 35 35
  v := if wide then Fast.quarter32 v 36 37 36 38 39 39 else Fast.Ref.quarter32 v 36 37 36 38 39 39
  IO.println s!"the quarter-round on repeated registers: {digest v}"
  IO.println s!"and the file they started from: {digest f}"
  -- SHA-256's compression function: the processor's instructions against the definition, on blocks that
  -- begin at every alignment
  let mut agree := true
  let mut states := ByteArray.empty
  for start in [0:19] do
    let st := Fast.Ref.sha256Blocks (f.extract (3 * start) (3 * start + 32)) f (64 + start) (1 + start % 4)
    let quick := if Fast.sha then Fast.sha256Blocks (f.extract (3 * start) (3 * start + 32)) f (64 + start) (1 + start % 4) else st
    if quick != st then
      agree := false
    states := states ++ st
  IO.println s!"sha256Blocks: {Hex.encode (states.extract 0 32)}..., the instructions agree: {agree}"
  -- comparing where the bytes lie
  let mut verdicts := ""
  for o in #[0, 1, 63, 64, 1000, 2500, 2559] do
    for n in #[0, 1, 7, 8, 9, 31, 64, 65] do
      let piece := (f.extract o (o + n)).push 9
      let moved := (ByteArray.empty.push 1) ++ piece
      verdicts := verdicts ++ (if Fast.sameAt f o moved 1 n then "s" else "d") ++ (if Fast.sameAt f o moved 2 n then "s" else "d")
  IO.println s!"sameAt: {verdicts}"
  -- remembering: whatever is recalled is what was noted, and noting returns its value
  let key := Sha256.hash f
  let first := if Fast.remembered key != 0 then Fast.remembered key else Fast.remember key 41
  let again := if Fast.remembered key != 0 then Fast.remembered key else Fast.remember key 41
  IO.println s!"noted and recalled: {first} {again}"
  -- runs of zeros and of anything else, from every position of an array that has both, long and short
  let mut runs := ByteArray.emptyWithCapacity 600
  for i in [0:600] do
    runs := runs.push (if i % 97 < 40 || (i > 300 && i < 420) || i % 7 == 3 then 0 else (i % 251 + 1).toUInt8)
  let mut total := 0
  let mut wrong := 0
  for i in [0:600] do
    for stop in #[i, i + 1, i + 5, i + 16, i + 17, i + 40, 600, 700] do
      let mut zeros := 0
      while i + zeros < stop && i + zeros < 600 && runs[i + zeros]! == 0 do
        zeros := zeros + 1
      let mut others := 0
      while i + others < stop && i + others < 600 && runs[i + others]! != 0 do
        others := others + 1
      if Fast.zeroRun runs i stop != zeros || Fast.plainRun runs i stop != others then
        wrong := wrong + 1
      total := total + zeros + 3 * others
  IO.println s!"zeroRun and plainRun: {total} over every position, {wrong} wrong"
  IO.println montCheck
  IO.println addSubCheck
  IO.println (sha512Check f)
  IO.println (blake2bCheck f)
  IO.println fe25519Check
  IO.println fpMul8Check
  IO.println powManyCheck
  -- `Fast.sha` asks for the SHA instructions alone: Goldmont Plus (CPUID leaf 7 ebx 0x2294E283) has them
  -- and no AVX; AVX2 without SHA is not enough
  IO.println s!"sha with SHA and no AVX: {Fast.shaWith 0x2294E283}, with AVX2 and no SHA: {Fast.shaWith 0x20}, this processor: {Fast.sha == Fast.shaWith Fast.cpuBits}"
