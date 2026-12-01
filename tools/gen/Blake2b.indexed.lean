import Fast

/-!
# BLAKE2b (RFC 7693)

Every digest Sui computes is BLAKE2b with a 32-byte output ("Blake2b-256", fastcrypto's
`Blake2b256` = the `blake2` crate's `Blake2b<U32>`): of a transaction, its effects and events,
an object, a checkpoint's summary and contents, each over a type-name prefix and the value's BCS
bytes (`"CheckpointSummary::" ++ bcs`). This module computes BLAKE2b with any output length from 1
to 64 bytes and an optional key (no salt or personalization, sequential mode).

Note that BLAKE2b-256 is *not* BLAKE2b-512 cut short: the output length is part of the parameter
block mixed into the first state word, so the two differ in every byte.

The compression function keeps its sixteen working words and sixteen message words as plain
`UInt64` locals: no array is written inside the rounds. That is also the shape of the vector
version below.

## The eight-message vector version (planned, `Fast` intrinsics)

A checkpoint asks for thousands of independent digests (each transaction, its effects, its
events), most of them a few hundred bytes. AVX-512 hashes eight of them at once, one per 64-bit
lane, with the same instruction stream as one message here:

* **registers**: 0-15 hold the working words `v0..v15` of eight messages (`v_k` of message `j` is
  lane `j` of register `k`), 16-31 the message words `m0..m15` of the eight current blocks, and
  32-39 the eight chaining words `h0..h7`. Loading a block is eight 128-byte copies followed by a
  transpose of two 8×8 matrices of 64-bit words: `vpunpcklqdq`/`vpunpckhqdq` and `vshufi64x2`
  (`Fast.unpackLow64`, `Fast.unpackHigh64`, `Fast.shuffle128`, which exist for BLAKE3).
* **the G function** on registers `a b c d` with message registers `x y`: `vpaddq` ×2 (`a += b + x`),
  `vpxorq` + `vprorq 32` (`d`), `vpaddq` (`c`), `vpxorq` + `vprorq 24` (`b`), then again with `y`
  and rotations 16 and 63: eight additions, four exclusive-ors and four rotations, each one
  instruction over eight messages. `vprorq` rotates 64-bit lanes by an immediate, so no shift
  pairs are needed. As intrinsics: `Fast.add64` and `Fast.xor` exist; to add are
  `Fast.ror64 f d a n` (`vprorq`), `Fast.add64x3 f d a b c` and, like `Fast.quarter32`,
  `Fast.quarter64 f a b c d mx my` with its plain-Lean twin under `Fast.Ref`.
* **per-lane counters and the last-block flag**: `v12 ^= t` takes a register of eight byte counts
  (`vpbroadcastq` is not enough: messages differ in length), and `v14 ^= f` a register whose lane
  is all ones where that message ends in this block and zero elsewhere. A lane whose message is
  finished is refilled with the next message (its chaining words reset to the parameter-mixed IV),
  as zui's `blake2b256Many` does, so lanes stay busy over messages of mixed length; with no
  message left a lane hashes zeros that are never read.
* **output**: the eight chaining registers transposed back give eight digests of 32 bytes.

`hash256Many` below is the interface that version will sit behind: today it hashes one message
after the other, and `Fast.quick` will select the eight-lane path.
-/

namespace Blake2b

def iv0 : UInt64 := 0x6A09E667F3BCC908
def iv1 : UInt64 := 0xBB67AE8584CAA73B
def iv2 : UInt64 := 0x3C6EF372FE94F82B
def iv3 : UInt64 := 0xA54FF53A5F1D36F1
def iv4 : UInt64 := 0x510E527FADE682D1
def iv5 : UInt64 := 0x9B05688C2B3E6C1F
def iv6 : UInt64 := 0x1F83D9ABFB41BD6B
def iv7 : UInt64 := 0x5BE0CD19137E2179

/-- Which message word each step of each of the twelve rounds uses (rounds 10 and 11 repeat
rounds 0 and 1). -/
def sigma : Array Nat := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3,
  11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4,
  7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8,
  9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13,
  2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9,
  12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11,
  13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10,
  6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5,
  10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0,
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]

@[inline] def rotr (x : UInt64) (n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

/-- The chaining state: eight words. -/
structure State where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64
  deriving Inhabited

/-- The compression function F on the 128-byte block of `b` at `off`, `t` the number of bytes
hashed so far including this block (below 2⁶⁴: the high word of the 128-bit counter is zero),
`last` for the final block. -/
def compress (s : State) (b : ByteArray) (off : Nat) (t : UInt64) (last : Bool) : State := Id.run do
  let mut m : Array UInt64 := Array.emptyWithCapacity 16
  for i in [0:16] do
    m := m.push (Fast.le64 b (off + 8 * i))
  let sg := sigma
  let mut v0 := s.h0
  let mut v1 := s.h1
  let mut v2 := s.h2
  let mut v3 := s.h3
  let mut v4 := s.h4
  let mut v5 := s.h5
  let mut v6 := s.h6
  let mut v7 := s.h7
  let mut v8 := iv0
  let mut v9 := iv1
  let mut v10 := iv2
  let mut v11 := iv3
  let mut v12 := iv4 ^^^ t
  let mut v13 := iv5
  let mut v14 := if last then ~~~iv6 else iv6
  let mut v15 := iv7
  for r in [0:12] do
    let at_ := 16 * r
    -- columns
    v0 := v0 + v4 + m[sg[at_ + 0]!]!
    v12 := rotr (v12 ^^^ v0) 32
    v8 := v8 + v12
    v4 := rotr (v4 ^^^ v8) 24
    v0 := v0 + v4 + m[sg[at_ + 1]!]!
    v12 := rotr (v12 ^^^ v0) 16
    v8 := v8 + v12
    v4 := rotr (v4 ^^^ v8) 63
    v1 := v1 + v5 + m[sg[at_ + 2]!]!
    v13 := rotr (v13 ^^^ v1) 32
    v9 := v9 + v13
    v5 := rotr (v5 ^^^ v9) 24
    v1 := v1 + v5 + m[sg[at_ + 3]!]!
    v13 := rotr (v13 ^^^ v1) 16
    v9 := v9 + v13
    v5 := rotr (v5 ^^^ v9) 63
    v2 := v2 + v6 + m[sg[at_ + 4]!]!
    v14 := rotr (v14 ^^^ v2) 32
    v10 := v10 + v14
    v6 := rotr (v6 ^^^ v10) 24
    v2 := v2 + v6 + m[sg[at_ + 5]!]!
    v14 := rotr (v14 ^^^ v2) 16
    v10 := v10 + v14
    v6 := rotr (v6 ^^^ v10) 63
    v3 := v3 + v7 + m[sg[at_ + 6]!]!
    v15 := rotr (v15 ^^^ v3) 32
    v11 := v11 + v15
    v7 := rotr (v7 ^^^ v11) 24
    v3 := v3 + v7 + m[sg[at_ + 7]!]!
    v15 := rotr (v15 ^^^ v3) 16
    v11 := v11 + v15
    v7 := rotr (v7 ^^^ v11) 63
    -- diagonals
    v0 := v0 + v5 + m[sg[at_ + 8]!]!
    v15 := rotr (v15 ^^^ v0) 32
    v10 := v10 + v15
    v5 := rotr (v5 ^^^ v10) 24
    v0 := v0 + v5 + m[sg[at_ + 9]!]!
    v15 := rotr (v15 ^^^ v0) 16
    v10 := v10 + v15
    v5 := rotr (v5 ^^^ v10) 63
    v1 := v1 + v6 + m[sg[at_ + 10]!]!
    v12 := rotr (v12 ^^^ v1) 32
    v11 := v11 + v12
    v6 := rotr (v6 ^^^ v11) 24
    v1 := v1 + v6 + m[sg[at_ + 11]!]!
    v12 := rotr (v12 ^^^ v1) 16
    v11 := v11 + v12
    v6 := rotr (v6 ^^^ v11) 63
    v2 := v2 + v7 + m[sg[at_ + 12]!]!
    v13 := rotr (v13 ^^^ v2) 32
    v8 := v8 + v13
    v7 := rotr (v7 ^^^ v8) 24
    v2 := v2 + v7 + m[sg[at_ + 13]!]!
    v13 := rotr (v13 ^^^ v2) 16
    v8 := v8 + v13
    v7 := rotr (v7 ^^^ v8) 63
    v3 := v3 + v4 + m[sg[at_ + 14]!]!
    v14 := rotr (v14 ^^^ v3) 32
    v9 := v9 + v14
    v4 := rotr (v4 ^^^ v9) 24
    v3 := v3 + v4 + m[sg[at_ + 15]!]!
    v14 := rotr (v14 ^^^ v3) 16
    v9 := v9 + v14
    v4 := rotr (v4 ^^^ v9) 63
  return ⟨s.h0 ^^^ v0 ^^^ v8, s.h1 ^^^ v1 ^^^ v9, s.h2 ^^^ v2 ^^^ v10, s.h3 ^^^ v3 ^^^ v11,
    s.h4 ^^^ v4 ^^^ v12, s.h5 ^^^ v5 ^^^ v13, s.h6 ^^^ v6 ^^^ v14, s.h7 ^^^ v7 ^^^ v15⟩

/-- The initial state for an output of `outLen` bytes and a key of `keyLen` bytes: the IV with
the parameter block's first word (digest length, key length, fanout 1, depth 1) mixed in. -/
def start (outLen keyLen : Nat) : State :=
  ⟨iv0 ^^^ (0x01010000 : UInt64) ^^^ (keyLen.toUInt64 <<< 8) ^^^ outLen.toUInt64, iv1, iv2, iv3, iv4, iv5, iv6, iv7⟩

/-- Hashes all of `data` from a state that has already taken `before` bytes (0, or 128 for a
key block): every whole block but the last straight from `data`, the last one padded with
zeros. -/
def absorb (s0 : State) (data : ByteArray) (before : Nat) : State := Id.run do
  let n := data.size
  let mut s := s0
  -- the blocks that are certainly not the last
  let full := if n == 0 then 0 else (n - 1) / 128
  for i in [0:full] do
    s := compress s data (128 * i) (before + 128 * (i + 1)).toUInt64 false
  let rest := n - 128 * full
  if rest == 128 then
    return compress s data (128 * full) (before + n).toUInt64 true
  let last := Fast.pushZeros (data.extract (128 * full) n) (128 - rest)
  return compress s last 0 (before + n).toUInt64 true

/-- The first `outLen` bytes of the state, least significant byte of each word first. -/
def output (s : State) (outLen : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 64
  out := Fast.push64 out s.h0
  out := Fast.push64 out s.h1
  out := Fast.push64 out s.h2
  out := Fast.push64 out s.h3
  out := Fast.push64 out s.h4
  out := Fast.push64 out s.h5
  out := Fast.push64 out s.h6
  out := Fast.push64 out s.h7
  return out.extract 0 outLen

/-- BLAKE2b of `data` with an output of `outLen` bytes (1 to 64) and no key. -/
def hash (outLen : Nat) (data : ByteArray) : ByteArray :=
  output (absorb (start outLen 0) data 0) outLen

/-- BLAKE2b with a key of 1 to 64 bytes: the key, padded to a block, is hashed first. With an
empty key this is `hash`. -/
def hashKeyed (outLen : Nat) (key : ByteArray) (data : ByteArray) : ByteArray :=
  if key.size == 0 then hash outLen data
  else
    let block := Fast.pushZeros key (128 - key.size)
    let s := start outLen key.size
    if data.size == 0 then output (compress s block 0 128 true) outLen
    else output (absorb (compress s block 0 128 false) data 128) outLen

/-- BLAKE2b-512. -/
def hash512 (data : ByteArray) : ByteArray := hash 64 data

/-- Sui's digest: BLAKE2b-256. -/
def hash256 (data : ByteArray) : ByteArray := hash 32 data

/-- Sui's digest of a value: BLAKE2b-256 of `prefix` (the type name and "::") followed by the
value's BCS bytes. -/
def digest (pre : String) (bcs : ByteArray) : ByteArray := hash256 (pre.toUTF8 ++ bcs)

/-- BLAKE2b-256 of each message: the interface of the eight-lane vector version (see the module
comment), message by message for now. -/
def hash256Many (msgs : Array ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity msgs.size
  for m in msgs do
    out := out.push (hash256 m)
  return out

end Blake2b
