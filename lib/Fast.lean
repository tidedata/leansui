/-! # What the compiler does in one instruction

Everything in this file is defined in plain Lean, and that definition is
what each function *means*: it is what the official toolchain runs, and
what the tests hold `leanc` to. `leanc` does not compile these bodies. It
knows the functions by name and puts a few machine instructions in the
place of each call:

* reading and writing numbers of 2, 4 and 8 bytes in a byte array (one
  `mov`, where the Lean reads or writes a byte at a time);
* the high half of a 64 × 64-bit product (one `mul`);
* **vector instructions** (AVX-512): a byte array is treated as a file of
  64-byte registers, and `add32 f 3 1 2` adds registers 1 and 2 into
  register 3, sixteen 32-bit numbers at once, in place. The register
  numbers must be written out as literals (after inlining), because they
  become the instruction's addresses.

Not every processor has the vector instructions. `wide` says whether this
one does; code asks it once and takes a portable path otherwise. Under the
official toolchain `wide` is simply true: the definitions below can do
everything. For the same reason each vector operation has a twin under
`Fast.Ref` that `leanc` compiles as ordinary Lean, so that a test can print
the same thing on any machine. -/

namespace Fast

@[inline] def byte (b : ByteArray) (o : Nat) : UInt64 := if o < b.size then b[o]!.toUInt64 else 0

/-- Two bytes at `o`, least significant first; bytes past the end count as zero. -/
def le16 (b : ByteArray) (o : Nat) : UInt64 := byte b o ||| (byte b (o + 1) <<< 8)

/-- Four bytes at `o`, least significant first; bytes past the end count as zero. -/
def le32 (b : ByteArray) (o : Nat) : UInt64 :=
  byte b o ||| (byte b (o + 1) <<< 8) ||| (byte b (o + 2) <<< 16) ||| (byte b (o + 3) <<< 24)

/-- Eight bytes at `o`, least significant first; bytes past the end count as zero. -/
def le64 (b : ByteArray) (o : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:8] do
    v := v ||| (byte b (o + i) <<< (8 * i).toUInt64)
  return v

/-- Writes the low two bytes of `v` at `o` (which must be inside the array). -/
def put16 (b : ByteArray) (o : Nat) (v : UInt64) : ByteArray :=
  (b.set! o v.toUInt8).set! (o + 1) (v >>> 8).toUInt8

/-- Writes the low four bytes of `v` at `o`. -/
def put32 (b : ByteArray) (o : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut out := b
  for i in [0:4] do
    out := out.set! (o + i) (v >>> (8 * i).toUInt64).toUInt8
  return out

/-- Writes `v` at `o`, eight bytes. -/
def put64 (b : ByteArray) (o : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut out := b
  for i in [0:8] do
    out := out.set! (o + i) (v >>> (8 * i).toUInt64).toUInt8
  return out

/-- 1 for true, 0 for false, without a branch: a comparison leaves its answer in a register, and this is
that register. (Sums of many words carry or do not at the whim of the data; a branch on each carry is
guessed wrong half the time.) -/
def bit (b : Bool) : UInt64 := if b then 1 else 0

/-- Appends the low two bytes of `v`, least significant first. -/
def push16 (b : ByteArray) (v : UInt64) : ByteArray := (b.push v.toUInt8).push (v >>> 8).toUInt8

/-- Appends the low four bytes of `v`. -/
def push32 (b : ByteArray) (v : UInt64) : ByteArray := push16 (push16 b v) (v >>> 16)

/-- Appends `v`, eight bytes. -/
def push64 (b : ByteArray) (v : UInt64) : ByteArray := push32 (push32 b v) (v >>> 32)

/-- Appends `n` zero bytes. -/
def pushZeros (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := b
  for _ in [0:n] do
    out := out.push 0
  return out

/-- `n` zero bytes, in an array with room for `capacity` bytes. -/
def zeroed (n capacity : Nat) : ByteArray := pushZeros (ByteArray.emptyWithCapacity (if capacity > n then capacity else n)) n

/-- Whether the `n` bytes of `b` from `o` and the `n` bytes of `c` from `p` are the same; false if either
range leaves its array. (Compared where they lie, eight at a time.) -/
def sameAt (b : ByteArray) (o : Nat) (c : ByteArray) (p n : Nat) : Bool := Id.run do
  if o + n > b.size || p + n > c.size then
    return false
  for i in [0:n] do
    if b[o + i]! != c[p + i]! then
      return false
  return true

/-- How many bytes of `b` from `i` on are zero, looking no further than `stop` (or the end). -/
def zeroRun (b : ByteArray) (i stop : Nat) : Nat := Id.run do
  let mut n := 0
  while i + n < stop && i + n < b.size && b[i + n]! == 0 do
    n := n + 1
  return n

/-- How many bytes of `b` from `i` on are not zero, looking no further than `stop` (or the end). -/
def plainRun (b : ByteArray) (i stop : Nat) : Nat := Id.run do
  let mut n := 0
  while i + n < stop && i + n < b.size && b[i + n]! != 0 do
    n := n + 1
  return n

/-- The high 64 bits of the 128-bit product `a × b`. -/
def mulHi (a b : UInt64) : UInt64 :=
  let al := a &&& 0xFFFFFFFF
  let ah := a >>> 32
  let bl := b &&& 0xFFFFFFFF
  let bh := b >>> 32
  let mid := ((al * bl) >>> 32) + ((al * bh) &&& 0xFFFFFFFF) + ((ah * bl) &&& 0xFFFFFFFF)
  ah * bh + ((al * bh) >>> 32) + ((ah * bl) >>> 32) + (mid >>> 32)

/-- What the processor can do, as it reports it (CPUID leaf 7: `ebx` in the low half, `ecx` in the high
half; 0 if it has no leaf 7), with the AVX-512 bits cleared if the operating system does not keep the
wide registers, and AVX2 and SHA too if it does not keep the AVX ones. -/
def cpuBits : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- AVX-512 with its byte, word, doubleword and quadword instructions at every width. -/
def wide : Bool := cpuBits &&& 0xC0030000 == 0xC0030000

/-- 52-bit multiply-and-add on eight lanes (AVX-512 IFMA). -/
def ifma : Bool := wide && cpuBits &&& 0x200000 != 0

/-- Is this machine code made by `leanc`? Code that has a vector form and a portable form takes the vector
one only when it is (`quick`): interpreted, the definitions below are far slower than the portable form. -/
def compiled : Bool := false

def quick : Bool := compiled && wide

/-- Is this machine code for x86-64, made by `leanc`? The kernels that only the x86-64 backend has so
far (the composite vector kernels below) are instructions there; on AArch64 `leanc` compiles their
definitions, so code that has a portable path of its own asks this before taking theirs. -/
def x86 : Bool := false

/-- Is this machine code for AArch64, made by `leanc`? The same question for the kernels only the
AArch64 backend has (`blake2bBlocks`; `sha512Blocks` also asks `sha512`). -/
def a64 : Bool := false

/-- The SHA-256 instructions in `bits`, laid out as `cpuBits`: CPUID leaf 7 `ebx` bit 29 (SHA-NI) on x86-64,
FEAT_SHA256 on AArch64. Nothing else is asked: the x86-64 routine is SSE4.1 and the SHA instructions, which
every processor with SHA-NI has, AVX or not (Goldmont, Goldmont Plus and Tremont have no AVX at all), and
it uses `vzeroupper` only where the system keeps the AVX state. -/
def shaWith (bits : UInt64) : Bool := bits &&& 0x20000000 != 0

/-- The SHA-256 instructions on this processor (`shaWith cpuBits`). -/
def sha : Bool := shaWith cpuBits

/-- The shifts whose count is in any register (`shlx`, `shrx`, `sarx`: BMI2). -/
def anyShift : Bool := cpuBits &&& 0x100 != 0

/-- AArch64: the SHA-512 instructions (FEAT_SHA512), reported in bit 58 (CPUID leaf 7 `ecx` bit 26, which
x86 leaves unused). Elsewhere `sha512Blocks` is its definition, compiled. -/
def sha512 : Bool := cpuBits &&& 0x0400000000000000 != 0

/-- AArch64: hardware CRC-32C instructions (FEAT_CRC), reported in bit 59. -/
def crc32 : Bool := cpuBits &&& 0x0800000000000000 != 0

/-- AArch64: hardware AES instructions (FEAT_AES), reported in bit 60. -/
def aes : Bool := cpuBits &&& 0x1000000000000000 != 0

/-- AArch64: hardware 64×64 polynomial multiply (FEAT_PMULL), reported in bit 61. -/
def pmull : Bool := cpuBits &&& 0x2000000000000000 != 0

-- ------------------------------------------------------- machine code made while the program runs
--
-- A program can write machine code into a byte array and have the processor run it. These two functions
-- are the whole of that door. Plain Lean has no such door, and here they do nothing: `codeLoad` answers
-- 0 ("this machine will not run it") and whoever asked carries on the way it would on such a machine.

/-- Makes `code`'s bytes executable: the address of a copy of them that the processor may run, or 0 if it
may not. -/
def codeLoad (code : ByteArray) : UInt64 := if code.size == 0 then 0 else 0

/-- Calls the code at `entry` (an address inside something `codeLoad` returned) with the addresses of the
words of `cpu` and of the bytes of `mem` and `ro`, and returns `cpu` and `mem` as that code left them.
What the code does is up to whoever wrote its bytes; all this promises is that nothing but `cpu` and
`mem` is changed. -/
def run (entry : UInt64) (cpu : Array UInt64) (mem : ByteArray) (ro : ByteArray) : Array UInt64 × ByteArray :=
  if entry == 0 || ro.size == 0 then (cpu, mem) else (cpu, mem)

-- ------------------------------------------------------- a memory outside the language
--
-- Some answers are expensive, a function of 32 bytes alone, and asked for again and again (is this hash
-- a point on the curve?). `leanc` keeps a table of them for as long as the program runs. A pure function
-- cannot have such a table, so in plain Lean these remember nothing: `remembered` answers 0 and the
-- caller works the answer out, every time. The rule that keeps the two the same: only ever `remember`
-- under a key a value that the key alone determines.

/-- What was last noted under `key` (32 bytes that are already well mixed: a hash, an address), or 0. -/
def remembered (key : ByteArray) : UInt64 := if key.size == 32 then 0 else 0

/-- Notes `value` (not 0) under `key`, and returns it. -/
def remember (key : ByteArray) (value : UInt64) : UInt64 := if key.size == 32 then value else value

/-- Its argument. Written where a local is defined (`let mut pc := Fast.hotNat 0`), it tells `leanc` that
this is one of the few values an inner loop turns on, to be kept in a processor register rather than in
memory; `leanc` otherwise picks by counting uses, which says little about a loop with a hundred branches. -/
def hot (x : UInt64) : UInt64 := x
def hotNat (x : Nat) : Nat := x

-- ------------------------------------------------------------ the vector operations, as Lean

namespace Ref

/-- SHA-256's round constants: the first 32 bits of the fractional parts of the cube roots of the first
64 primes. -/
def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] def rotr32 (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- SHA-256's compression function (FIPS 180-4), over `blocks` 64-byte blocks of `data` from `off`.
`state` is the eight working words h0 to h7, four bytes each, least significant byte first. -/
def sha256Blocks (state0 : ByteArray) (data : ByteArray) (off blocks : Nat) : ByteArray := Id.run do
  let mut state := state0
  for block in [0:blocks] do
    let at_ := off + 64 * block
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      let j := at_ + 4 * i
      w := w.set! i ((data[j]!.toUInt32 <<< 24) ||| (data[j + 1]!.toUInt32 <<< 16) |||
        (data[j + 2]!.toUInt32 <<< 8) ||| data[j + 3]!.toUInt32)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := (le32 state 0).toUInt32
    let mut b := (le32 state 4).toUInt32
    let mut c := (le32 state 8).toUInt32
    let mut d := (le32 state 12).toUInt32
    let mut e := (le32 state 16).toUInt32
    let mut f := (le32 state 20).toUInt32
    let mut g := (le32 state 24).toUInt32
    let mut h := (le32 state 28).toUInt32
    for i in [0:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ (~~~e &&& g)
      let t1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    state := put32 state 0 ((le32 state 0).toUInt32 + a).toUInt64
    state := put32 state 4 ((le32 state 4).toUInt32 + b).toUInt64
    state := put32 state 8 ((le32 state 8).toUInt32 + c).toUInt64
    state := put32 state 12 ((le32 state 12).toUInt32 + d).toUInt64
    state := put32 state 16 ((le32 state 16).toUInt32 + e).toUInt64
    state := put32 state 20 ((le32 state 20).toUInt32 + f).toUInt64
    state := put32 state 24 ((le32 state 24).toUInt32 + g).toUInt64
    state := put32 state 28 ((le32 state 28).toUInt32 + h).toUInt64
  return state

def add32 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:16] do
    out := put32 out (64 * d + 4 * i) (le32 out (64 * a + 4 * i) + le32 out (64 * b + 4 * i))
  return out

def xor (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    out := put64 out (64 * d + 8 * i) (le64 out (64 * a + 8 * i) ^^^ le64 out (64 * b + 8 * i))
  return out

def and (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    out := put64 out (64 * d + 8 * i) (le64 out (64 * a + 8 * i) &&& le64 out (64 * b + 8 * i))
  return out

/-- Each of sixteen 32-bit numbers rotated right by `n` bits (0 to 31). -/
def ror32 (f : ByteArray) (d a n : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:16] do
    let x := le32 out (64 * a + 4 * i)
    out := put32 out (64 * d + 4 * i) (if n % 32 == 0 then x else (x >>> (n % 32).toUInt64) ||| (x <<< (32 - n % 32).toUInt64))
  return out

def add16 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:32] do
    out := put16 out (64 * d + 2 * i) (le16 out (64 * a + 2 * i) + le16 out (64 * b + 2 * i))
  return out

def sub16 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:32] do
    out := put16 out (64 * d + 2 * i) (le16 out (64 * a + 2 * i) + 0x10000 - le16 out (64 * b + 2 * i))
  return out

def add64 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    out := put64 out (64 * d + 8 * i) (le64 out (64 * a + 8 * i) + le64 out (64 * b + 8 * i))
  return out

/-- Each of eight 64-bit numbers shifted right by `n` bits (0 to 63). -/
def srl64 (f : ByteArray) (d a n : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    out := put64 out (64 * d + 8 * i) (le64 out (64 * a + 8 * i) >>> n.toUInt64)
  return out

def sll64 (f : ByteArray) (d a n : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    out := put64 out (64 * d + 8 * i) (le64 out (64 * a + 8 * i) <<< n.toUInt64)
  return out

def low52 : UInt64 := 0xFFFFFFFFFFFFF

/-- On each of eight lanes: `acc` plus the low 52 bits of the product of the low 52 bits of `a` and of `b`. -/
def madd52lo (f : ByteArray) (d acc a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    let x := le64 out (64 * a + 8 * i) &&& low52
    let y := le64 out (64 * b + 8 * i) &&& low52
    out := put64 out (64 * d + 8 * i) (le64 out (64 * acc + 8 * i) + ((x * y) &&& low52))
  return out

/-- The same with the next 52 bits of the product (bits 52 to 103). -/
def madd52hi (f : ByteArray) (d acc a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:8] do
    let x := le64 out (64 * a + 8 * i) &&& low52
    let y := le64 out (64 * b + 8 * i) &&& low52
    out := put64 out (64 * d + 8 * i) (le64 out (64 * acc + 8 * i) + ((((mulHi x y) <<< 12) ||| ((x * y) >>> 52)) &&& low52))
  return out

def move (f : ByteArray) (d a : Nat) : ByteArray := f.copySlice (64 * a) f (64 * d) 64

/-- Sixteen copies of the low 32 bits of `x`. -/
def set32 (f : ByteArray) (d : Nat) (x : UInt64) : ByteArray := Id.run do
  let mut out := f
  for i in [0:16] do
    out := put32 out (64 * d + 4 * i) x
  return out

def add32x3 (f : ByteArray) (d a b c : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:16] do
    out := put32 out (64 * d + 4 * i) (le32 out (64 * a + 4 * i) + le32 out (64 * b + 4 * i) + le32 out (64 * c + 4 * i))
  return out

def xorRor32 (f : ByteArray) (d a b n : Nat) : ByteArray := Id.run do
  let mut out := f
  for i in [0:16] do
    let x := le32 out (64 * a + 4 * i) ^^^ le32 out (64 * b + 4 * i)
    out := put32 out (64 * d + 4 * i) (if n % 32 == 0 then x else (x >>> (n % 32).toUInt64) ||| (x <<< (32 - n % 32).toUInt64))
  return out

/-- In each quarter of the register (four 32-bit numbers): the first two of `a` and of `b`, alternating. -/
def unpackLow32 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let x := f.extract (64 * a) (64 * a + 64)
  let y := f.extract (64 * b) (64 * b + 64)
  let mut out := f
  for q in [0:4] do
    out := put32 out (64 * d + 16 * q) (le32 x (16 * q))
    out := put32 out (64 * d + 16 * q + 4) (le32 y (16 * q))
    out := put32 out (64 * d + 16 * q + 8) (le32 x (16 * q + 4))
    out := put32 out (64 * d + 16 * q + 12) (le32 y (16 * q + 4))
  return out

/-- The same with the last two of each quarter. -/
def unpackHigh32 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let x := f.extract (64 * a) (64 * a + 64)
  let y := f.extract (64 * b) (64 * b + 64)
  let mut out := f
  for q in [0:4] do
    out := put32 out (64 * d + 16 * q) (le32 x (16 * q + 8))
    out := put32 out (64 * d + 16 * q + 4) (le32 y (16 * q + 8))
    out := put32 out (64 * d + 16 * q + 8) (le32 x (16 * q + 12))
    out := put32 out (64 * d + 16 * q + 12) (le32 y (16 * q + 12))
  return out

/-- In each quarter (two 64-bit numbers): the first of `a`, then the first of `b`. -/
def unpackLow64 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let x := f.extract (64 * a) (64 * a + 64)
  let y := f.extract (64 * b) (64 * b + 64)
  let mut out := f
  for q in [0:4] do
    out := put64 out (64 * d + 16 * q) (le64 x (16 * q))
    out := put64 out (64 * d + 16 * q + 8) (le64 y (16 * q))
  return out

def unpackHigh64 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let x := f.extract (64 * a) (64 * a + 64)
  let y := f.extract (64 * b) (64 * b + 64)
  let mut out := f
  for q in [0:4] do
    out := put64 out (64 * d + 16 * q) (le64 x (16 * q + 8))
    out := put64 out (64 * d + 16 * q + 8) (le64 y (16 * q + 8))
  return out

/-- Four quarters picked by `sel`, two bits each: the first two from `a`, the last two from `b`. -/
def shuffle128 (f : ByteArray) (d a b sel : Nat) : ByteArray := Id.run do
  let x := f.extract (64 * a) (64 * a + 64)
  let y := f.extract (64 * b) (64 * b + 64)
  let mut out := f
  out := x.copySlice (16 * (sel % 4)) out (64 * d) 16
  out := x.copySlice (16 * (sel / 4 % 4)) out (64 * d + 16) 16
  out := y.copySlice (16 * (sel / 16 % 4)) out (64 * d + 32) 16
  out := y.copySlice (16 * (sel / 64 % 4)) out (64 * d + 48) 16
  return out

/-- The quarter-round of BLAKE2s and BLAKE3 on registers `a`, `b`, `c`, `d`, with the message registers
`mx` and `my`: eight steps of add, exclusive-or and rotate. -/
def quarter32 (f : ByteArray) (a b c d mx my : Nat) : ByteArray :=
  let f := add32x3 f a a b mx
  let f := xorRor32 f d d a 16
  let f := add32 f c c d
  let f := xorRor32 f b b c 12
  let f := add32x3 f a a b my
  let f := xorRor32 f d d a 8
  let f := add32 f c c d
  xorRor32 f b b c 7

/-- BLAKE2b's initialization vector (the first 64 bits of the fractional parts of the square roots of
the first eight primes, as SHA-512's). -/
def blake2bIv : Array UInt64 := #[0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
  0x510E527FADE682D1, 0x9B05688C2B3E6C1F, 0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179]

/-- BLAKE2b's message schedule: which message word each step of rounds 0 to 9 uses (rounds 10 and 11
use rows 0 and 1 again). -/
def blake2bSigma : Array Nat := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3,
  11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4,
  7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8,
  9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13,
  2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9,
  12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11,
  13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10,
  6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5,
  10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]

/-- The working words each of a round's eight G steps mixes: four columns, then four diagonals. -/
def blake2bA : Array Nat := #[0, 1, 2, 3, 0, 1, 2, 3]
def blake2bB : Array Nat := #[4, 5, 6, 7, 5, 6, 7, 4]
def blake2bC : Array Nat := #[8, 9, 10, 11, 10, 11, 8, 9]
def blake2bD : Array Nat := #[12, 13, 14, 15, 15, 12, 13, 14]

@[inline] def rotr64 (x : UInt64) (n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

/-- BLAKE2b's compression function F (RFC 7693, 3.2) on eight messages at once, one per 64-bit lane,
over 26 registers of `f`:

* registers 0-7: the chaining words, lane `e` of register `k` being word `k` of message `e`'s state;
* registers 8-23: the eight current blocks as they lie in the message, block `e` in the 128 bytes
  from byte `512 + 128·e` (registers `8 + 2e` and `9 + 2e`);
* register 24: lane `e` is the number of bytes of message `e` hashed so far, this block included
  (the counter's low word: the high word is zero);
* register 25: lane `e` is all ones if this is message `e`'s last block, else zero.

Registers 0-7 become the chaining words after the block; nothing else changes. -/
def blake2b8 (f : ByteArray) : ByteArray := Id.run do
  let mut out := f
  for e in [0:8] do
    let mut v : Array UInt64 := Array.replicate 16 0
    let mut m : Array UInt64 := Array.replicate 16 0
    for k in [0:8] do
      v := v.set! k (le64 f (64 * k + 8 * e))
      v := v.set! (k + 8) blake2bIv[k]!
    for k in [0:16] do
      m := m.set! k (le64 f (512 + 128 * e + 8 * k))
    v := v.set! 12 (v[12]! ^^^ le64 f (64 * 24 + 8 * e))
    v := v.set! 14 (v[14]! ^^^ le64 f (64 * 25 + 8 * e))
    for r in [0:12] do
      let row := 16 * (r % 10)
      for g in [0:8] do
        let a := blake2bA[g]!
        let b := blake2bB[g]!
        let c := blake2bC[g]!
        let d := blake2bD[g]!
        v := v.set! a (v[a]! + v[b]! + m[blake2bSigma[row + 2 * g]!]!)
        v := v.set! d (rotr64 (v[d]! ^^^ v[a]!) 32)
        v := v.set! c (v[c]! + v[d]!)
        v := v.set! b (rotr64 (v[b]! ^^^ v[c]!) 24)
        v := v.set! a (v[a]! + v[b]! + m[blake2bSigma[row + 2 * g + 1]!]!)
        v := v.set! d (rotr64 (v[d]! ^^^ v[a]!) 16)
        v := v.set! c (v[c]! + v[d]!)
        v := v.set! b (rotr64 (v[b]! ^^^ v[c]!) 63)
    for k in [0:8] do
      out := put64 out (64 * k + 8 * e) (le64 f (64 * k + 8 * e) ^^^ v[k]! ^^^ v[k + 8]!)
  return out

/-- SHA-512's round constants: the first 64 bits of the fractional parts of the cube roots of the first
80 primes. -/
def sha512K : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- Eight bytes at `o`, most significant first. -/
def be64at (b : ByteArray) (o : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:8] do
    v := (v <<< 8) ||| b[o + i]!.toUInt64
  return v

/-- SHA-512's compression function (FIPS 180-4), over `blocks` 128-byte blocks of `data` from `off`.
`state` is the eight working words h0 to h7, eight bytes each, least significant byte first. -/
def sha512Blocks (state0 : ByteArray) (data : ByteArray) (off blocks : Nat) : ByteArray := Id.run do
  let mut state := state0
  for block in [0:blocks] do
    let at_ := off + 128 * block
    let mut w : Array UInt64 := Array.replicate 80 0
    for i in [0:16] do
      w := w.set! i (be64at data (at_ + 8 * i))
    for i in [16:80] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := rotr64 w15 1 ^^^ rotr64 w15 8 ^^^ (w15 >>> 7)
      let s1 := rotr64 w2 19 ^^^ rotr64 w2 61 ^^^ (w2 >>> 6)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := le64 state 0
    let mut b := le64 state 8
    let mut c := le64 state 16
    let mut d := le64 state 24
    let mut e := le64 state 32
    let mut f := le64 state 40
    let mut g := le64 state 48
    let mut h := le64 state 56
    for i in [0:80] do
      let s1 := rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41
      let ch := (e &&& f) ^^^ (~~~e &&& g)
      let t1 := h + s1 + ch + sha512K[i]! + w[i]!
      let s0 := rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    state := put64 state 0 (le64 state 0 + a)
    state := put64 state 8 (le64 state 8 + b)
    state := put64 state 16 (le64 state 16 + c)
    state := put64 state 24 (le64 state 24 + d)
    state := put64 state 32 (le64 state 32 + e)
    state := put64 state 40 (le64 state 40 + f)
    state := put64 state 48 (le64 state 48 + g)
    state := put64 state 56 (le64 state 56 + h)
  return state

/-- BLAKE2b's compression function F (RFC 7693, 3.2) over `blocks` 128-byte blocks of `data` from
`off`. `state` is the chaining words h0 to h7, eight bytes each, least significant first. `t` bytes
were hashed before: block `i` is counted as `t` plus the bytes of `data` from `off` up to its end (at
most `128·(i + 1)`), the counter's high word zero, and the last block is the final one when `last`.
Bytes past the end of `data` read as zero (as `le64` reads them), which is BLAKE2b's padding. -/
def blake2bBlocks (state0 : ByteArray) (data : ByteArray) (off blocks : Nat) (t : UInt64) (last : Bool) :
    ByteArray := Id.run do
  let mut state := state0
  for blk in [0:blocks] do
    let at_ := off + 128 * blk
    let mut m : Array UInt64 := Array.replicate 16 0
    for i in [0:16] do
      m := m.set! i (le64 data (at_ + 8 * i))
    let mut v : Array UInt64 := Array.replicate 16 0
    for i in [0:8] do
      v := v.set! i (le64 state (8 * i))
      v := v.set! (8 + i) blake2bIv[i]!
    let upto := if data.size < off then 0 else min (128 * (blk + 1)) (data.size - off)
    v := v.set! 12 (v[12]! ^^^ (t + upto.toUInt64))
    if last && blk + 1 == blocks then
      v := v.set! 14 (~~~v[14]!)
    for r in [0:12] do
      for g in [0:8] do
        let a := blake2bA[g]!
        let b := blake2bB[g]!
        let c := blake2bC[g]!
        let d := blake2bD[g]!
        let x := m[blake2bSigma[16 * (r % 10) + 2 * g]!]!
        let y := m[blake2bSigma[16 * (r % 10) + 2 * g + 1]!]!
        let va := v[a]! + v[b]! + x
        let vd := rotr64 (v[d]! ^^^ va) 32
        let vc := v[c]! + vd
        let vb := rotr64 (v[b]! ^^^ vc) 24
        let va := va + vb + y
        let vd := rotr64 (vd ^^^ va) 16
        let vc := vc + vd
        let vb := rotr64 (vb ^^^ vc) 63
        v := (((v.set! a va).set! b vb).set! c vc).set! d vd
    for i in [0:8] do
      state := put64 state (8 * i) (le64 state (8 * i) ^^^ v[i]! ^^^ v[8 + i]!)
  return state

/-- The low and the high 52 bits of the 104-bit product of two numbers below 2⁵², which is what
`vpmadd52luq` and `vpmadd52huq` add to their accumulators. -/
@[inline] def lo52 (x y : UInt64) : UInt64 := (x * y) &&& low52
@[inline] def hi52 (x y : UInt64) : UInt64 := ((mulHi x y <<< 12) ||| ((x * y) >>> 52)) &&& low52

/-- BLS12-381's prime in eight digits of 52 bits, least significant first, and `−p⁻¹ mod 2⁵²`. -/
def p52 : Array UInt64 := #[0xEFFFFFFFFAAAB, 0xFEB153FFFFB9F, 0x6B0F6241EABFF, 0x12BF6730D2A0F, 0x764774B84F385,
  0x1BA7B6434BACD, 0x1EA397FE69A4B, 0x1A011]
def p52inv : UInt64 := 0x3FFFCFFFCFFFD

/-- Eight independent Montgomery products modulo BLS12-381's `p` with `R = 2⁴¹⁶`, one per 64-bit lane,
over eight registers per operand: digit `j` (52 bits) of the number in lane `e` of operand `s` is
the low 52 bits of lane `e` of register `s + j` (higher bits are not looked at). In each lane, with
`a` and `b` those numbers, registers `d` to `d + 7` become the digits of

    u = (a·b + m·p) / 2⁴¹⁶,  m = a·b·(−p⁻¹) mod 2⁴¹⁶,  less p if u ≥ p

(REDC, reduced once: below `p` when `a` and `b` are). This is computed the way the instructions do
it, digit by digit with 64-bit accumulators that are never allowed to overflow: for each digit `bᵢ`,
add the low and high halves of `a·bᵢ` (`vpmadd52luq`/`vpmadd52huq`), take `m = t₀·(−p⁻¹) mod 2⁵²`,
add `m·p` the same way, move `t₀`'s carry into `t₁` and drop `t₀`; then carry the digits through and
take `p` off unless that borrows. The output registers may be the input ones. -/
def fpMul8 (f : ByteArray) (d a b : Nat) : ByteArray := Id.run do
  let mut out := f
  for e in [0:8] do
    let mut t : Array UInt64 := Array.replicate 9 0
    for i in [0:8] do
      let bi := le64 f (64 * (b + i) + 8 * e) &&& low52
      for j in [0:8] do
        let aj := le64 f (64 * (a + j) + 8 * e) &&& low52
        t := t.set! j (t[j]! + lo52 aj bi)
        t := t.set! (j + 1) (t[j + 1]! + hi52 aj bi)
      let m := lo52 (t[0]! &&& low52) p52inv
      for j in [0:8] do
        t := t.set! j (t[j]! + lo52 m p52[j]!)
        t := t.set! (j + 1) (t[j + 1]! + hi52 m p52[j]!)
      let carry := t[0]! >>> 52
      for j in [0:8] do
        t := t.set! j t[j + 1]!
      t := t.set! 8 0
      t := t.set! 0 (t[0]! + carry)
    for j in [0:7] do
      t := t.set! (j + 1) (t[j + 1]! + (t[j]! >>> 52))
      t := t.set! j (t[j]! &&& low52)
    -- u − p, digit by digit with the borrow; the top digit is not cut to 52 bits
    let mut u : Array UInt64 := Array.replicate 8 0
    let mut borrow : UInt64 := 0
    for j in [0:8] do
      let x := t[j]! - p52[j]! - borrow
      borrow := x >>> 63
      u := u.set! j (if j < 7 then x &&& low52 else x)
    for j in [0:8] do
      out := put64 out (64 * (d + j) + 8 * e) (if borrow == 1 then t[j]! else u[j]!)
  return out

-- ------------------------------------------ CRC-32C, AES-128, and GHASH reference implementations

/-- Bitwise reflected CRC-32C (Castagnoli, polynomial `0x82F63B78`) over `b[off, min (off + len) b.size)`. -/
def crc32cSlice (crc0 : UInt32) (b : ByteArray) (off len : Nat) : UInt32 := Id.run do
  if off >= b.size then
    return crc0
  let avail := b.size - off
  let n := if len < avail then len else avail
  let mut crc := crc0
  for i in [0:n] do
    crc := crc ^^^ b[off + i]!.toUInt32
    for _ in [0:8] do
      if (crc &&& 1) != 0 then
        crc := (crc >>> 1) ^^^ 0x82F63B78
      else
        crc := crc >>> 1
  return crc

@[inline] def aesXtime (x : UInt8) : UInt8 :=
  (x <<< 1) ^^^ (if x &&& 0x80 != 0 then 0x1b else 0)

@[inline] def aesRotl8 (x n : UInt8) : UInt8 :=
  (x <<< n) ||| (x >>> (8 - n))

def aesSbox : ByteArray := Id.run do
  let mut expT : Array UInt8 := Array.replicate 256 0
  let mut logT : Array Nat := Array.replicate 256 0
  let mut x : UInt8 := 1
  for i in [0:255] do
    expT := expT.set! i x
    logT := logT.set! x.toNat i
    x := x ^^^ aesXtime x
  let mut s := ByteArray.emptyWithCapacity 256
  for a in [0:256] do
    let inv : UInt8 := if a == 0 then 0 else expT[(255 - logT[a]!) % 255]!
    s := s.push (inv ^^^ aesRotl8 inv 1 ^^^ aesRotl8 inv 2 ^^^ aesRotl8 inv 3 ^^^ aesRotl8 inv 4 ^^^ 0x63)
  return s

/-- Single-block AES-128 encryption (FIPS 197) using 176-byte expanded round keys `rk176`
and input `src[off .. off + 16)`. -/
def aes128Block (rk176 src : ByteArray) (off : Nat) : ByteArray := Id.run do
  let sb := aesSbox
  let mut s : ByteArray := ByteArray.emptyWithCapacity 16
  for i in [0:16] do
    s := s.push (src[off + i]! ^^^ rk176[i]!)
  for r in [1:11] do
    -- SubBytes + ShiftRows
    let mut t : ByteArray := ByteArray.emptyWithCapacity 16
    t := t.push sb[s[0]!.toNat]!
    t := t.push sb[s[5]!.toNat]!
    t := t.push sb[s[10]!.toNat]!
    t := t.push sb[s[15]!.toNat]!
    t := t.push sb[s[4]!.toNat]!
    t := t.push sb[s[9]!.toNat]!
    t := t.push sb[s[14]!.toNat]!
    t := t.push sb[s[3]!.toNat]!
    t := t.push sb[s[8]!.toNat]!
    t := t.push sb[s[13]!.toNat]!
    t := t.push sb[s[2]!.toNat]!
    t := t.push sb[s[7]!.toNat]!
    t := t.push sb[s[12]!.toNat]!
    t := t.push sb[s[1]!.toNat]!
    t := t.push sb[s[6]!.toNat]!
    t := t.push sb[s[11]!.toNat]!
    let rkOff := 16 * r
    if r < 10 then
      -- MixColumns + AddRoundKey
      let mut u : ByteArray := ByteArray.emptyWithCapacity 16
      for c in [0:4] do
        let a0 := t[4 * c]!
        let a1 := t[4 * c + 1]!
        let a2 := t[4 * c + 2]!
        let a3 := t[4 * c + 3]!
        let h := a0 ^^^ a1 ^^^ a2 ^^^ a3
        u := u.push ((a0 ^^^ h ^^^ aesXtime (a0 ^^^ a1)) ^^^ rk176[rkOff + 4 * c]!)
        u := u.push ((a1 ^^^ h ^^^ aesXtime (a1 ^^^ a2)) ^^^ rk176[rkOff + 4 * c + 1]!)
        u := u.push ((a2 ^^^ h ^^^ aesXtime (a2 ^^^ a3)) ^^^ rk176[rkOff + 4 * c + 2]!)
        u := u.push ((a3 ^^^ h ^^^ aesXtime (a3 ^^^ a0)) ^^^ rk176[rkOff + 4 * c + 3]!)
      s := u
    else
      let mut u : ByteArray := ByteArray.emptyWithCapacity 16
      for i in [0:16] do
        u := u.push (t[i]! ^^^ rk176[rkOff + i]!)
      s := u
  return s

/-- AES-128-CTR XOR over `data` using 176-byte round keys `rk176`, 12-byte `iv12`, and initial 32-bit big-endian counter `ctr0`. -/
def aes128Ctr (rk176 iv12 : ByteArray) (ctr0 : UInt32) (data : ByteArray) : ByteArray := Id.run do
  let n := data.size
  let mut out := data
  let mut ctr := ctr0
  let mut blk := ByteArray.emptyWithCapacity 16
  for i in [0:12] do
    blk := blk.push iv12[i]!
  blk := blk.push 0
  blk := blk.push 0
  blk := blk.push 0
  blk := blk.push 0
  let mut off := 0
  while off < n do
    blk := blk.set! 12 (ctr >>> 24).toUInt8
    blk := blk.set! 13 (ctr >>> 16).toUInt8
    blk := blk.set! 14 (ctr >>> 8).toUInt8
    blk := blk.set! 15 ctr.toUInt8
    let ks := aes128Block rk176 blk 0
    let take := if n - off < 16 then n - off else 16
    for i in [0:take] do
      out := out.set! (off + i) (out[off + i]! ^^^ ks[i]!)
    off := off + take
    ctr := ctr + 1
  return out

@[inline] def be64Of (b : ByteArray) (o : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:8] do
    v := (v <<< 8) ||| b[o + i]!.toUInt64
  return v

/-- GHASH over `nBlocks` 16-byte blocks starting at `data[off]` (NIST SP 800-38D Algorithm 1). -/
def ghashBlocks (h16 x16 data : ByteArray) (off nBlocks : Nat) : ByteArray := Id.run do
  let hHi := be64Of h16 0
  let hLo := be64Of h16 8
  let mut x := x16
  for blk in [0:nBlocks] do
    let base := off + 16 * blk
    for i in [0:16] do
      x := x.set! i (x[i]! ^^^ data[base + i]!)
    let mut zh : UInt64 := 0
    let mut zl : UInt64 := 0
    let mut vh := hHi
    let mut vl := hLo
    for bit in [0:128] do
      let b := x[bit / 8]!
      let shift := (7 - (bit % 8)).toUInt8
      if ((b >>> shift) &&& 1) != 0 then
        zh := zh ^^^ vh
        zl := zl ^^^ vl
      let lsb := vl &&& 1
      vl := (vh <<< 63) ||| (vl >>> 1)
      vh := (vh >>> 1) ^^^ (if lsb != 0 then 0xE100000000000000 else 0)
    for i in [0:8] do
      x := x.set! i (zh >>> (56 - 8 * i).toUInt64).toUInt8
    for i in [0:8] do
      x := x.set! (8 + i) (zl >>> (56 - 8 * i).toUInt64).toUInt8
  return x

end Ref

/-- Hardware CRC-32C over `data[off, min (off + len) data.size)` (AArch64 `FEAT_CRC`). -/
def crc32cSlice (crc : UInt32) (data : ByteArray) (off len : Nat) : UInt32 :=
  Ref.crc32cSlice crc data off len

/-- Hardware AES-128 single-block encryption using 176-byte round keys (AArch64 `FEAT_AES`). -/
def aes128Block (rk176 src : ByteArray) (off : Nat) : ByteArray :=
  Ref.aes128Block rk176 src off

/-- Hardware AES-128-CTR XOR using 176-byte round keys and 12-byte IV (AArch64 `FEAT_AES`). -/
def aes128Ctr (rk176 iv12 : ByteArray) (ctr0 : UInt32) (data : ByteArray) : ByteArray :=
  Ref.aes128Ctr rk176 iv12 ctr0 data

/-- Hardware GHASH over `nBlocks` 16-byte blocks (AArch64 `FEAT_PMULL`). -/
def ghashBlocks (h16 x16 data : ByteArray) (off nBlocks : Nat) : ByteArray :=
  Ref.ghashBlocks h16 x16 data off nBlocks

/-- SHA-256's compression function over whole blocks (see `Ref.sha256Blocks`); with `sha`, the
processor's own instructions for it. -/
def sha256Blocks (state : ByteArray) (data : ByteArray) (off blocks : Nat) : ByteArray :=
  Ref.sha256Blocks state data off blocks

/-- SHA-512's compression function over whole blocks (see `Ref.sha512Blocks`); on AArch64 with `sha512`,
the processor's own instructions for it. -/
def sha512Blocks (state : ByteArray) (data : ByteArray) (off blocks : Nat) : ByteArray :=
  Ref.sha512Blocks state data off blocks

/-- BLAKE2b's compression function over whole blocks (see `Ref.blake2bBlocks`); on AArch64 (`a64`) one
routine with the sixteen working words in registers. -/
def blake2bBlocks (state : ByteArray) (data : ByteArray) (off blocks : Nat) (t : UInt64) (last : Bool) :
    ByteArray :=
  Ref.blake2bBlocks state data off blocks t last

-- ---------------------------------------- the vector operations, as `leanc` compiles them

/-- Register `d` := register `a` + register `b`, as sixteen 32-bit numbers. -/
def add32 (f : ByteArray) (d a b : Nat) : ByteArray := Ref.add32 f d a b
def xor (f : ByteArray) (d a b : Nat) : ByteArray := Ref.xor f d a b
def and (f : ByteArray) (d a b : Nat) : ByteArray := Ref.and f d a b
def ror32 (f : ByteArray) (d a n : Nat) : ByteArray := Ref.ror32 f d a n
/-- As thirty-two 16-bit numbers. -/
def add16 (f : ByteArray) (d a b : Nat) : ByteArray := Ref.add16 f d a b
def sub16 (f : ByteArray) (d a b : Nat) : ByteArray := Ref.sub16 f d a b
/-- As eight 64-bit numbers. -/
def add64 (f : ByteArray) (d a b : Nat) : ByteArray := Ref.add64 f d a b
def srl64 (f : ByteArray) (d a n : Nat) : ByteArray := Ref.srl64 f d a n
def sll64 (f : ByteArray) (d a n : Nat) : ByteArray := Ref.sll64 f d a n
def madd52lo (f : ByteArray) (d acc a b : Nat) : ByteArray := Ref.madd52lo f d acc a b
def madd52hi (f : ByteArray) (d acc a b : Nat) : ByteArray := Ref.madd52hi f d acc a b
def move (f : ByteArray) (d a : Nat) : ByteArray := Ref.move f d a
def set32 (f : ByteArray) (d : Nat) (x : UInt64) : ByteArray := Ref.set32 f d x
def add32x3 (f : ByteArray) (d a b c : Nat) : ByteArray := Ref.add32x3 f d a b c
def xorRor32 (f : ByteArray) (d a b n : Nat) : ByteArray := Ref.xorRor32 f d a b n
def unpackLow32 (f : ByteArray) (d a b : Nat) : ByteArray := Ref.unpackLow32 f d a b
def unpackHigh32 (f : ByteArray) (d a b : Nat) : ByteArray := Ref.unpackHigh32 f d a b
def unpackLow64 (f : ByteArray) (d a b : Nat) : ByteArray := Ref.unpackLow64 f d a b
def unpackHigh64 (f : ByteArray) (d a b : Nat) : ByteArray := Ref.unpackHigh64 f d a b
def shuffle128 (f : ByteArray) (d a b sel : Nat) : ByteArray := Ref.shuffle128 f d a b sel
/-- (The four registers must be different ones.) -/
def quarter32 (f : ByteArray) (a b c d mx my : Nat) : ByteArray := Ref.quarter32 f a b c d mx my

-- ------------------------------------------- composite kernels (x86-64 with AVX-512; ask `x86 && wide`)

/-- BLAKE2b's compression function on eight messages, one per 64-bit lane, over registers 0-25 (see
`Ref.blake2b8`; `f` must have all 26). One routine on x86-64: the two 8×8 transposes of the blocks
(`vpunpcklqdq`/`vpunpckhqdq`, `vshufi64x2`) into zmm16-31, the sixteen working words in zmm0-15, and
twelve rounds of `vpaddq`, `vpxorq` and `vprorq` by 32, 24, 16 and 63 between registers. -/
def blake2b8 (f : ByteArray) : ByteArray := Ref.blake2b8 f

/-- Eight Montgomery products modulo BLS12-381's `p` in 52-bit digits (see `Ref.fpMul8`; ask
`x86 && ifma`). One routine on x86-64: the eight digits of `a` in zmm0-7, nine accumulators renamed
round by round, `vpmadd52luq`/`vpmadd52huq` with the digits of `b` straight from memory and `p`'s
broadcast from the routine's constants; 256 multiply-adds for the eight products. -/
def fpMul8 (f : ByteArray) (d a b : Nat) : ByteArray := Ref.fpMul8 f d a b

end Fast
