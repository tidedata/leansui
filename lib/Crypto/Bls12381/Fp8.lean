import Crypto.Bls12381.Fp

/-!
# Eight field elements at once, in 52-bit digits (AVX-512 IFMA)

`Fast.fpMul8` multiplies eight independent pairs of numbers modulo `p`, one pair per 64-bit lane,
each number as eight 52-bit digits in eight registers ("digit-major": register `s + j` holds digit
`j` of all eight), in Montgomery form with `R' = 2⁴¹⁶`. This file moves `Bls.Fp` values (six 64-bit
words, `R = 2³⁸⁴`) in and out of that form and runs the one computation that has eight
independent products at every step by construction: the same public exponent applied to up to
eight elements in lockstep (`powMany`), as square roots, inverses and the subgroup and cofactor
exponentiations of a batch of keys or signatures need.

**Not on the verification path yet.** Nothing in the follower calls this: a certificate's
pairing is one serial chain, and the batched forms that would fill eight lanes (eight
certificates' Miller loops in lockstep in catch-up, a committee's G2 keys decompressed together
at an epoch change) are not written. Until one of them is, and its gain over the scalar
`mulx`/`adcx`/`adox` kernel is measured on an AVX-512 IFMA machine, this stays a tested building
block: `powMany` takes the IFMA routine only where `Fast.x86 && Fast.ifma` holds and is called by
the tests alone (docs/SIMD.md, "IFMA").

Moving between the forms:

* **in**: the six words of `x·2³⁸⁴ mod p` cut into eight 52-bit digits are the same number; one
  `fpMul8` by `2⁴⁴⁸ mod p` makes it `x·2³⁸⁴·2⁴⁴⁸/2⁴¹⁶ = x·2⁴¹⁶ mod p`;
* **out**: one `fpMul8` by `2³⁸⁴ mod p` gives `x·2⁴¹⁶·2³⁸⁴/2⁴¹⁶ = x·2³⁸⁴ mod p`, whose digits joined
  are the six words.

Every value along the way is below `p` (each product is reduced once and its inputs are below
`p`), so the result is exactly the scalar code's.
-/

namespace Bls

namespace Fp8

def low52 : UInt64 := 0xFFFFFFFFFFFFF

/-- Digit `j` (bits `52j` to `52j + 51`) of the 384-bit number in the six words of `a`. -/
def digit (a : Fp) (j : Nat) : UInt64 :=
  let k := 52 * j / 64
  let s := 52 * j % 64
  let lo := Fp.word a k >>> s.toUInt64
  let hi := if s > 12 && k + 1 < 6 then Fp.word a (k + 1) <<< (64 - s).toUInt64 else 0
  (lo ||| hi) &&& low52

/-- Word `k` of the number whose eight 52-bit digits are in lane `e` of registers `s` to `s + 7`. -/
def word (f : ByteArray) (s e k : Nat) : UInt64 := Id.run do
  let mut w : UInt64 := 0
  for j in [0:8] do
    let d := Fast.le64 f (64 * (s + j) + 8 * e) &&& low52
    let lo := 52 * j
    if lo + 52 > 64 * k && lo < 64 * k + 64 then
      w := w ||| (if lo >= 64 * k then d <<< (lo - 64 * k).toUInt64 else d >>> (64 * k - lo).toUInt64)
  return w

/-- Up to eight elements' digits into lanes `0, 1, …` of registers `s` to `s + 7` (other lanes zero). -/
def toLanes (f : ByteArray) (s : Nat) (xs : Array Fp) : ByteArray := Id.run do
  let mut out := f
  for e in [0:8] do
    for j in [0:8] do
      out := Fast.put64 out (64 * (s + j) + 8 * e) (if e < xs.size then digit xs[e]! j else 0)
  return out

/-- The first `n` lanes of registers `s` to `s + 7` as elements. -/
def ofLanes (f : ByteArray) (s n : Nat) : Array Fp := Id.run do
  let mut out : Array Fp := Array.emptyWithCapacity n
  for e in [0:n] do
    out := out.push ⟨word f s e 0, word f s e 1, word f s e 2, word f s e 3, word f s e 4, word f s e 5⟩
  return out

/-- `x` in every lane of registers `s` to `s + 7`. -/
def broadcast (f : ByteArray) (s : Nat) (x : Fp) : ByteArray := Id.run do
  let mut out := f
  for j in [0:8] do
    for e in [0:8] do
      out := Fast.put64 out (64 * (s + j) + 8 * e) (digit x j)
  return out

/-- `2⁴⁴⁸ mod p` and `2³⁸⁴ mod p` (`Fp.one`), as plain numbers; the test checks the first. -/
def c448 : Fp := ⟨0x42B7FDE37DBA9366, 0x7784894E27525BC3, 0xB2B91B9DC1F5B1E9, 0x206F497DFCAFB872, 0x594137CC89A9B0BB, 0x0411CD9D20D7E399⟩
def c384 : Fp := Fp.one

/-- `fpMul8` by the instructions (`native`) or by its definition. -/
@[inline] def mul (native : Bool) (f : ByteArray) (d a b : Nat) : ByteArray :=
  if native then Fast.fpMul8 f d a b else Fast.Ref.fpMul8 f d a b

/-- `xs[i]^e` for each of up to eight elements (Montgomery form in, Montgomery form out), `e` a
public exponent in 64-bit words, least significant first: `Fp.pow` on each, computed in lockstep
in the 52-bit form, square and multiply in eight lanes at a time. `native` takes `Fast.fpMul8`'s
instructions (x86-64 with AVX-512 IFMA only), otherwise its definition. Registers: 0-7 the
accumulator, 8-15 the base, 16-23 `2⁴⁴⁸`, 24-31 `2³⁸⁴`. -/
def powManyWith (native : Bool) (xs : Array Fp) (e : Array UInt64) : Array Fp := Id.run do
  let mut f := Fast.zeroed (64 * 32) (64 * 32)
  f := toLanes f 8 xs
  f := broadcast f 16 c448
  f := broadcast f 24 c384
  f := mul native f 8 8 16
  let mut started := false
  let mut i := 64 * e.size
  while i > 0 do
    i := i - 1
    if started then
      f := mul native f 0 0 0
    if (e[i / 64]! >>> (i % 64).toUInt64) &&& 1 == 1 then
      if started then
        f := mul native f 0 0 8
      else
        f := f.copySlice 512 f 0 512
      started := true
  if !started then
    return Array.replicate xs.size Fp.one
  f := mul native f 0 0 24
  return ofLanes f 0 xs.size

/-- `powManyWith`, by the IFMA instructions where the processor has them, else `Fp.pow` on each
element (the eight-lane definition is far slower than the scalar kernel). -/
def powMany (xs : Array Fp) (e : Array UInt64) : Array Fp := Id.run do
  if Fast.x86 && Fast.ifma && xs.size > 1 && xs.size <= 8 then
    return powManyWith true xs e
  let mut out : Array Fp := Array.emptyWithCapacity xs.size
  for x in xs do
    out := out.push (Fp.pow x e)
  return out

end Fp8

end Bls
