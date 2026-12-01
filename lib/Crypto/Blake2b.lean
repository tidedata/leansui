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

## Eight messages at once (`hash256Many`)

A checkpoint asks for thousands of independent digests (each transaction, its effects, its
events, each output object), most of them a few hundred bytes. AVX-512 hashes eight of them at
once, one per 64-bit lane, with the same instruction stream as one message here:
`Fast.blake2b8` is the compression function on eight lanes (defined in plain Lean as
`Fast.Ref.blake2b8`, one routine of `leanc`'s x86-64 backend):

* the eight 128-byte blocks go in as they lie in the messages and are transposed (two 8×8
  transposes of 64-bit words: `vpunpcklqdq`/`vpunpckhqdq`, `vshufi64x2`) into zmm16-31, message
  word `k` of every lane in one register;
* the working words `v0..v15` of the eight messages stay in zmm0-15 for all twelve rounds; G is
  `vpaddq` ×2, `vpxorq` + `vprorq 32`, `vpaddq`, `vpxorq` + `vprorq 24`, and again with the second
  message word and rotations 16 and 63, each one instruction over eight messages;
* per-lane counters and the last-block flag come from two registers of eight lanes (`v12 ^= t`,
  `v14 ^= f`), since the messages differ in length.

`hash256Lanes` drives it: a lane whose message ends takes the next one, so lanes stay busy over
messages of mixed length (zui's `blake2b256Many`). `hash256Many` takes that path on x86-64 with
AVX-512 (`Fast.x86 && Fast.wide`) and hashes one message after the other everywhere else.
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
rounds 0 and 1). The scalar rounds below have it written into them; the eight-lane version
indexes its message registers with it. -/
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

/-- Sixteen 64-bit words: the working vector, or a block's message words. -/
structure Words where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  w8 : UInt64
  w9 : UInt64
  w10 : UInt64
  w11 : UInt64
  w12 : UInt64
  w13 : UInt64
  w14 : UInt64
  w15 : UInt64
  deriving Inhabited

/-- Round 0 (and 10): the columns, then the diagonals, message words in schedule 0. -/
def round0 (v : Words) (m : Words) : Words :=
  let a0_1 := v.w0 + v.w4 + m.w0
  let a12_2 := rotr (v.w12 ^^^ a0_1) 32
  let a8_3 := v.w8 + a12_2
  let a4_4 := rotr (v.w4 ^^^ a8_3) 24
  let a0_5 := a0_1 + a4_4 + m.w1
  let a12_6 := rotr (a12_2 ^^^ a0_5) 16
  let a8_7 := a8_3 + a12_6
  let a4_8 := rotr (a4_4 ^^^ a8_7) 63
  let a1_9 := v.w1 + v.w5 + m.w2
  let a13_10 := rotr (v.w13 ^^^ a1_9) 32
  let a9_11 := v.w9 + a13_10
  let a5_12 := rotr (v.w5 ^^^ a9_11) 24
  let a1_13 := a1_9 + a5_12 + m.w3
  let a13_14 := rotr (a13_10 ^^^ a1_13) 16
  let a9_15 := a9_11 + a13_14
  let a5_16 := rotr (a5_12 ^^^ a9_15) 63
  let a2_17 := v.w2 + v.w6 + m.w4
  let a14_18 := rotr (v.w14 ^^^ a2_17) 32
  let a10_19 := v.w10 + a14_18
  let a6_20 := rotr (v.w6 ^^^ a10_19) 24
  let a2_21 := a2_17 + a6_20 + m.w5
  let a14_22 := rotr (a14_18 ^^^ a2_21) 16
  let a10_23 := a10_19 + a14_22
  let a6_24 := rotr (a6_20 ^^^ a10_23) 63
  let a3_25 := v.w3 + v.w7 + m.w6
  let a15_26 := rotr (v.w15 ^^^ a3_25) 32
  let a11_27 := v.w11 + a15_26
  let a7_28 := rotr (v.w7 ^^^ a11_27) 24
  let a3_29 := a3_25 + a7_28 + m.w7
  let a15_30 := rotr (a15_26 ^^^ a3_29) 16
  let a11_31 := a11_27 + a15_30
  let a7_32 := rotr (a7_28 ^^^ a11_31) 63
  let a0_33 := a0_5 + a5_16 + m.w8
  let a15_34 := rotr (a15_30 ^^^ a0_33) 32
  let a10_35 := a10_23 + a15_34
  let a5_36 := rotr (a5_16 ^^^ a10_35) 24
  let a0_37 := a0_33 + a5_36 + m.w9
  let a15_38 := rotr (a15_34 ^^^ a0_37) 16
  let a10_39 := a10_35 + a15_38
  let a5_40 := rotr (a5_36 ^^^ a10_39) 63
  let a1_41 := a1_13 + a6_24 + m.w10
  let a12_42 := rotr (a12_6 ^^^ a1_41) 32
  let a11_43 := a11_31 + a12_42
  let a6_44 := rotr (a6_24 ^^^ a11_43) 24
  let a1_45 := a1_41 + a6_44 + m.w11
  let a12_46 := rotr (a12_42 ^^^ a1_45) 16
  let a11_47 := a11_43 + a12_46
  let a6_48 := rotr (a6_44 ^^^ a11_47) 63
  let a2_49 := a2_21 + a7_32 + m.w12
  let a13_50 := rotr (a13_14 ^^^ a2_49) 32
  let a8_51 := a8_7 + a13_50
  let a7_52 := rotr (a7_32 ^^^ a8_51) 24
  let a2_53 := a2_49 + a7_52 + m.w13
  let a13_54 := rotr (a13_50 ^^^ a2_53) 16
  let a8_55 := a8_51 + a13_54
  let a7_56 := rotr (a7_52 ^^^ a8_55) 63
  let a3_57 := a3_29 + a4_8 + m.w14
  let a14_58 := rotr (a14_22 ^^^ a3_57) 32
  let a9_59 := a9_15 + a14_58
  let a4_60 := rotr (a4_8 ^^^ a9_59) 24
  let a3_61 := a3_57 + a4_60 + m.w15
  let a14_62 := rotr (a14_58 ^^^ a3_61) 16
  let a9_63 := a9_59 + a14_62
  let a4_64 := rotr (a4_60 ^^^ a9_63) 63
  ⟨a0_37, a1_45, a2_53, a3_61, a4_64, a5_40, a6_48, a7_56, a8_55, a9_63, a10_39, a11_47, a12_46, a13_54, a14_62, a15_38⟩

/-- Round 1 (and 11): the columns, then the diagonals, message words in schedule 1. -/
def round1 (v : Words) (m : Words) : Words :=
  let a0_1 := v.w0 + v.w4 + m.w14
  let a12_2 := rotr (v.w12 ^^^ a0_1) 32
  let a8_3 := v.w8 + a12_2
  let a4_4 := rotr (v.w4 ^^^ a8_3) 24
  let a0_5 := a0_1 + a4_4 + m.w10
  let a12_6 := rotr (a12_2 ^^^ a0_5) 16
  let a8_7 := a8_3 + a12_6
  let a4_8 := rotr (a4_4 ^^^ a8_7) 63
  let a1_9 := v.w1 + v.w5 + m.w4
  let a13_10 := rotr (v.w13 ^^^ a1_9) 32
  let a9_11 := v.w9 + a13_10
  let a5_12 := rotr (v.w5 ^^^ a9_11) 24
  let a1_13 := a1_9 + a5_12 + m.w8
  let a13_14 := rotr (a13_10 ^^^ a1_13) 16
  let a9_15 := a9_11 + a13_14
  let a5_16 := rotr (a5_12 ^^^ a9_15) 63
  let a2_17 := v.w2 + v.w6 + m.w9
  let a14_18 := rotr (v.w14 ^^^ a2_17) 32
  let a10_19 := v.w10 + a14_18
  let a6_20 := rotr (v.w6 ^^^ a10_19) 24
  let a2_21 := a2_17 + a6_20 + m.w15
  let a14_22 := rotr (a14_18 ^^^ a2_21) 16
  let a10_23 := a10_19 + a14_22
  let a6_24 := rotr (a6_20 ^^^ a10_23) 63
  let a3_25 := v.w3 + v.w7 + m.w13
  let a15_26 := rotr (v.w15 ^^^ a3_25) 32
  let a11_27 := v.w11 + a15_26
  let a7_28 := rotr (v.w7 ^^^ a11_27) 24
  let a3_29 := a3_25 + a7_28 + m.w6
  let a15_30 := rotr (a15_26 ^^^ a3_29) 16
  let a11_31 := a11_27 + a15_30
  let a7_32 := rotr (a7_28 ^^^ a11_31) 63
  let a0_33 := a0_5 + a5_16 + m.w1
  let a15_34 := rotr (a15_30 ^^^ a0_33) 32
  let a10_35 := a10_23 + a15_34
  let a5_36 := rotr (a5_16 ^^^ a10_35) 24
  let a0_37 := a0_33 + a5_36 + m.w12
  let a15_38 := rotr (a15_34 ^^^ a0_37) 16
  let a10_39 := a10_35 + a15_38
  let a5_40 := rotr (a5_36 ^^^ a10_39) 63
  let a1_41 := a1_13 + a6_24 + m.w0
  let a12_42 := rotr (a12_6 ^^^ a1_41) 32
  let a11_43 := a11_31 + a12_42
  let a6_44 := rotr (a6_24 ^^^ a11_43) 24
  let a1_45 := a1_41 + a6_44 + m.w2
  let a12_46 := rotr (a12_42 ^^^ a1_45) 16
  let a11_47 := a11_43 + a12_46
  let a6_48 := rotr (a6_44 ^^^ a11_47) 63
  let a2_49 := a2_21 + a7_32 + m.w11
  let a13_50 := rotr (a13_14 ^^^ a2_49) 32
  let a8_51 := a8_7 + a13_50
  let a7_52 := rotr (a7_32 ^^^ a8_51) 24
  let a2_53 := a2_49 + a7_52 + m.w7
  let a13_54 := rotr (a13_50 ^^^ a2_53) 16
  let a8_55 := a8_51 + a13_54
  let a7_56 := rotr (a7_52 ^^^ a8_55) 63
  let a3_57 := a3_29 + a4_8 + m.w5
  let a14_58 := rotr (a14_22 ^^^ a3_57) 32
  let a9_59 := a9_15 + a14_58
  let a4_60 := rotr (a4_8 ^^^ a9_59) 24
  let a3_61 := a3_57 + a4_60 + m.w3
  let a14_62 := rotr (a14_58 ^^^ a3_61) 16
  let a9_63 := a9_59 + a14_62
  let a4_64 := rotr (a4_60 ^^^ a9_63) 63
  ⟨a0_37, a1_45, a2_53, a3_61, a4_64, a5_40, a6_48, a7_56, a8_55, a9_63, a10_39, a11_47, a12_46, a13_54, a14_62, a15_38⟩

/-- Round 2: the columns, then the diagonals. -/
def round2 (v : Words) (m : Words) : Words :=
  let a0_1 := v.w0 + v.w4 + m.w11
  let a12_2 := rotr (v.w12 ^^^ a0_1) 32
  let a8_3 := v.w8 + a12_2
  let a4_4 := rotr (v.w4 ^^^ a8_3) 24
  let a0_5 := a0_1 + a4_4 + m.w8
  let a12_6 := rotr (a12_2 ^^^ a0_5) 16
  let a8_7 := a8_3 + a12_6
  let a4_8 := rotr (a4_4 ^^^ a8_7) 63
  let a1_9 := v.w1 + v.w5 + m.w12
  let a13_10 := rotr (v.w13 ^^^ a1_9) 32
  let a9_11 := v.w9 + a13_10
  let a5_12 := rotr (v.w5 ^^^ a9_11) 24
  let a1_13 := a1_9 + a5_12 + m.w0
  let a13_14 := rotr (a13_10 ^^^ a1_13) 16
  let a9_15 := a9_11 + a13_14
  let a5_16 := rotr (a5_12 ^^^ a9_15) 63
  let a2_17 := v.w2 + v.w6 + m.w5
  let a14_18 := rotr (v.w14 ^^^ a2_17) 32
  let a10_19 := v.w10 + a14_18
  let a6_20 := rotr (v.w6 ^^^ a10_19) 24
  let a2_21 := a2_17 + a6_20 + m.w2
  let a14_22 := rotr (a14_18 ^^^ a2_21) 16
  let a10_23 := a10_19 + a14_22
  let a6_24 := rotr (a6_20 ^^^ a10_23) 63
  let a3_25 := v.w3 + v.w7 + m.w15
  let a15_26 := rotr (v.w15 ^^^ a3_25) 32
  let a11_27 := v.w11 + a15_26
  let a7_28 := rotr (v.w7 ^^^ a11_27) 24
  let a3_29 := a3_25 + a7_28 + m.w13
  let a15_30 := rotr (a15_26 ^^^ a3_29) 16
  let a11_31 := a11_27 + a15_30
  let a7_32 := rotr (a7_28 ^^^ a11_31) 63
  let a0_33 := a0_5 + a5_16 + m.w10
  let a15_34 := rotr (a15_30 ^^^ a0_33) 32
  let a10_35 := a10_23 + a15_34
  let a5_36 := rotr (a5_16 ^^^ a10_35) 24
  let a0_37 := a0_33 + a5_36 + m.w14
  let a15_38 := rotr (a15_34 ^^^ a0_37) 16
  let a10_39 := a10_35 + a15_38
  let a5_40 := rotr (a5_36 ^^^ a10_39) 63
  let a1_41 := a1_13 + a6_24 + m.w3
  let a12_42 := rotr (a12_6 ^^^ a1_41) 32
  let a11_43 := a11_31 + a12_42
  let a6_44 := rotr (a6_24 ^^^ a11_43) 24
  let a1_45 := a1_41 + a6_44 + m.w6
  let a12_46 := rotr (a12_42 ^^^ a1_45) 16
  let a11_47 := a11_43 + a12_46
  let a6_48 := rotr (a6_44 ^^^ a11_47) 63
  let a2_49 := a2_21 + a7_32 + m.w7
  let a13_50 := rotr (a13_14 ^^^ a2_49) 32
  let a8_51 := a8_7 + a13_50
  let a7_52 := rotr (a7_32 ^^^ a8_51) 24
  let a2_53 := a2_49 + a7_52 + m.w1
  let a13_54 := rotr (a13_50 ^^^ a2_53) 16
  let a8_55 := a8_51 + a13_54
  let a7_56 := rotr (a7_52 ^^^ a8_55) 63
  let a3_57 := a3_29 + a4_8 + m.w9
  let a14_58 := rotr (a14_22 ^^^ a3_57) 32
  let a9_59 := a9_15 + a14_58
  let a4_60 := rotr (a4_8 ^^^ a9_59) 24
  let a3_61 := a3_57 + a4_60 + m.w4
  let a14_62 := rotr (a14_58 ^^^ a3_61) 16
  let a9_63 := a9_59 + a14_62
  let a4_64 := rotr (a4_60 ^^^ a9_63) 63
  ⟨a0_37, a1_45, a2_53, a3_61, a4_64, a5_40, a6_48, a7_56, a8_55, a9_63, a10_39, a11_47, a12_46, a13_54, a14_62, a15_38⟩

/-- Round 3: the columns, then the diagonals. -/
def round3 (v : Words) (m : Words) : Words :=
  let a0_1 := v.w0 + v.w4 + m.w7
  let a12_2 := rotr (v.w12 ^^^ a0_1) 32
  let a8_3 := v.w8 + a12_2
  let a4_4 := rotr (v.w4 ^^^ a8_3) 24
  let a0_5 := a0_1 + a4_4 + m.w9
  let a12_6 := rotr (a12_2 ^^^ a0_5) 16
  let a8_7 := a8_3 + a12_6
  let a4_8 := rotr (a4_4 ^^^ a8_7) 63
  let a1_9 := v.w1 + v.w5 + m.w3
  let a13_10 := rotr (v.w13 ^^^ a1_9) 32
  let a9_11 := v.w9 + a13_10
  let a5_12 := rotr (v.w5 ^^^ a9_11) 24
  let a1_13 := a1_9 + a5_12 + m.w1
  let a13_14 := rotr (a13_10 ^^^ a1_13) 16
  let a9_15 := a9_11 + a13_14
  let a5_16 := rotr (a5_12 ^^^ a9_15) 63
  let a2_17 := v.w2 + v.w6 + m.w13
  let a14_18 := rotr (v.w14 ^^^ a2_17) 32
  let a10_19 := v.w10 + a14_18
  let a6_20 := rotr (v.w6 ^^^ a10_19) 24
  let a2_21 := a2_17 + a6_20 + m.w12
  let a14_22 := rotr (a14_18 ^^^ a2_21) 16
  let a10_23 := a10_19 + a14_22
  let a6_24 := rotr (a6_20 ^^^ a10_23) 63
  let a3_25 := v.w3 + v.w7 + m.w11
  let a15_26 := rotr (v.w15 ^^^ a3_25) 32
  let a11_27 := v.w11 + a15_26
  let a7_28 := rotr (v.w7 ^^^ a11_27) 24
  let a3_29 := a3_25 + a7_28 + m.w14
  let a15_30 := rotr (a15_26 ^^^ a3_29) 16
  let a11_31 := a11_27 + a15_30
  let a7_32 := rotr (a7_28 ^^^ a11_31) 63
  let a0_33 := a0_5 + a5_16 + m.w2
  let a15_34 := rotr (a15_30 ^^^ a0_33) 32
  let a10_35 := a10_23 + a15_34
  let a5_36 := rotr (a5_16 ^^^ a10_35) 24
  let a0_37 := a0_33 + a5_36 + m.w6
  let a15_38 := rotr (a15_34 ^^^ a0_37) 16
  let a10_39 := a10_35 + a15_38
  let a5_40 := rotr (a5_36 ^^^ a10_39) 63
  let a1_41 := a1_13 + a6_24 + m.w5
  let a12_42 := rotr (a12_6 ^^^ a1_41) 32
  let a11_43 := a11_31 + a12_42
  let a6_44 := rotr (a6_24 ^^^ a11_43) 24
  let a1_45 := a1_41 + a6_44 + m.w10
  let a12_46 := rotr (a12_42 ^^^ a1_45) 16
  let a11_47 := a11_43 + a12_46
  let a6_48 := rotr (a6_44 ^^^ a11_47) 63
  let a2_49 := a2_21 + a7_32 + m.w4
  let a13_50 := rotr (a13_14 ^^^ a2_49) 32
  let a8_51 := a8_7 + a13_50
  let a7_52 := rotr (a7_32 ^^^ a8_51) 24
  let a2_53 := a2_49 + a7_52 + m.w0
  let a13_54 := rotr (a13_50 ^^^ a2_53) 16
  let a8_55 := a8_51 + a13_54
  let a7_56 := rotr (a7_52 ^^^ a8_55) 63
  let a3_57 := a3_29 + a4_8 + m.w15
  let a14_58 := rotr (a14_22 ^^^ a3_57) 32
  let a9_59 := a9_15 + a14_58
  let a4_60 := rotr (a4_8 ^^^ a9_59) 24
  let a3_61 := a3_57 + a4_60 + m.w8
  let a14_62 := rotr (a14_58 ^^^ a3_61) 16
  let a9_63 := a9_59 + a14_62
  let a4_64 := rotr (a4_60 ^^^ a9_63) 63
  ⟨a0_37, a1_45, a2_53, a3_61, a4_64, a5_40, a6_48, a7_56, a8_55, a9_63, a10_39, a11_47, a12_46, a13_54, a14_62, a15_38⟩

/-- Round 4: the columns, then the diagonals. -/
def round4 (v : Words) (m : Words) : Words :=
  let a0_1 := v.w0 + v.w4 + m.w9
  let a12_2 := rotr (v.w12 ^^^ a0_1) 32
  let a8_3 := v.w8 + a12_2
  let a4_4 := rotr (v.w4 ^^^ a8_3) 24
  let a0_5 := a0_1 + a4_4 + m.w0
  let a12_6 := rotr (a12_2 ^^^ a0_5) 16
  let a8_7 := a8_3 + a12_6
  let a4_8 := rotr (a4_4 ^^^ a8_7) 63
  let a1_9 := v.w1 + v.w5 + m.w5
  let a13_10 := rotr (v.w13 ^^^ a1_9) 32
  let a9_11 := v.w9 + a13_10
  let a5_12 := rotr (v.w5 ^^^ a9_11) 24
  let a1_13 := a1_9 + a5_12 + m.w7
  let a13_14 := rotr (a13_10 ^^^ a1_13) 16
  let a9_15 := a9_11 + a13_14
  let a5_16 := rotr (a5_12 ^^^ a9_15) 63
  let a2_17 := v.w2 + v.w6 + m.w2
  let a14_18 := rotr (v.w14 ^^^ a2_17) 32
  let a10_19 := v.w10 + a14_18
  let a6_20 := rotr (v.w6 ^^^ a10_19) 24
  let a2_21 := a2_17 + a6_20 + m.w4
  let a14_22 := rotr (a14_18 ^^^ a2_21) 16
  let a10_23 := a10_19 + a14_22
  let a6_24 := rotr (a6_20 ^^^ a10_23) 63
  let a3_25 := v.w3 + v.w7 + m.w10
  let a15_26 := rotr (v.w15 ^^^ a3_25) 32
  let a11_27 := v.w11 + a15_26
  let a7_28 := rotr (v.w7 ^^^ a11_27) 24
  let a3_29 := a3_25 + a7_28 + m.w15
  let a15_30 := rotr (a15_26 ^^^ a3_29) 16
  let a11_31 := a11_27 + a15_30
  let a7_32 := rotr (a7_28 ^^^ a11_31) 63
  let a0_33 := a0_5 + a5_16 + m.w14
  let a15_34 := rotr (a15_30 ^^^ a0_33) 32
  let a10_35 := a10_23 + a15_34
  let a5_36 := rotr (a5_16 ^^^ a10_35) 24
  let a0_37 := a0_33 + a5_36 + m.w1
  let a15_38 := rotr (a15_34 ^^^ a0_37) 16
  let a10_39 := a10_35 + a15_38
  let a5_40 := rotr (a5_36 ^^^ a10_39) 63
  let a1_41 := a1_13 + a6_24 + m.w11
  let a12_42 := rotr (a12_6 ^^^ a1_41) 32
  let a11_43 := a11_31 + a12_42
  let a6_44 := rotr (a6_24 ^^^ a11_43) 24
  let a1_45 := a1_41 + a6_44 + m.w12
  let a12_46 := rotr (a12_42 ^^^ a1_45) 16
  let a11_47 := a11_43 + a12_46
  let a6_48 := rotr (a6_44 ^^^ a11_47) 63
  let a2_49 := a2_21 + a7_32 + m.w6
  let a13_50 := rotr (a13_14 ^^^ a2_49) 32
  let a8_51 := a8_7 + a13_50
  let a7_52 := rotr (a7_32 ^^^ a8_51) 24
  let a2_53 := a2_49 + a7_52 + m.w8
  let a13_54 := rotr (a13_50 ^^^ a2_53) 16
  let a8_55 := a8_51 + a13_54
  let a7_56 := rotr (a7_52 ^^^ a8_55) 63
  let a3_57 := a3_29 + a4_8 + m.w3
  let a14_58 := rotr (a14_22 ^^^ a3_57) 32
  let a9_59 := a9_15 + a14_58
  let a4_60 := rotr (a4_8 ^^^ a9_59) 24
  let a3_61 := a3_57 + a4_60 + m.w13
  let a14_62 := rotr (a14_58 ^^^ a3_61) 16
  let a9_63 := a9_59 + a14_62
  let a4_64 := rotr (a4_60 ^^^ a9_63) 63
  ⟨a0_37, a1_45, a2_53, a3_61, a4_64, a5_40, a6_48, a7_56, a8_55, a9_63, a10_39, a11_47, a12_46, a13_54, a14_62, a15_38⟩

/-- Round 5: the columns, then the diagonals. -/
def round5 (v : Words) (m : Words) : Words :=
  let a0_1 := v.w0 + v.w4 + m.w2
  let a12_2 := rotr (v.w12 ^^^ a0_1) 32
  let a8_3 := v.w8 + a12_2
  let a4_4 := rotr (v.w4 ^^^ a8_3) 24
  let a0_5 := a0_1 + a4_4 + m.w12
  let a12_6 := rotr (a12_2 ^^^ a0_5) 16
  let a8_7 := a8_3 + a12_6
  let a4_8 := rotr (a4_4 ^^^ a8_7) 63
  let a1_9 := v.w1 + v.w5 + m.w6
  let a13_10 := rotr (v.w13 ^^^ a1_9) 32
  let a9_11 := v.w9 + a13_10
  let a5_12 := rotr (v.w5 ^^^ a9_11) 24
  let a1_13 := a1_9 + a5_12 + m.w10
  let a13_14 := rotr (a13_10 ^^^ a1_13) 16
  let a9_15 := a9_11 + a13_14
  let a5_16 := rotr (a5_12 ^^^ a9_15) 63
  let a2_17 := v.w2 + v.w6 + m.w0
  let a14_18 := rotr (v.w14 ^^^ a2_17) 32
  let a10_19 := v.w10 + a14_18
  let a6_20 := rotr (v.w6 ^^^ a10_19) 24
  let a2_21 := a2_17 + a6_20 + m.w11
  let a14_22 := rotr (a14_18 ^^^ a2_21) 16
  let a10_23 := a10_19 + a14_22
  let a6_24 := rotr (a6_20 ^^^ a10_23) 63
  let a3_25 := v.w3 + v.w7 + m.w8
  let a15_26 := rotr (v.w15 ^^^ a3_25) 32
  let a11_27 := v.w11 + a15_26
  let a7_28 := rotr (v.w7 ^^^ a11_27) 24
  let a3_29 := a3_25 + a7_28 + m.w3
  let a15_30 := rotr (a15_26 ^^^ a3_29) 16
  let a11_31 := a11_27 + a15_30
  let a7_32 := rotr (a7_28 ^^^ a11_31) 63
  let a0_33 := a0_5 + a5_16 + m.w4
  let a15_34 := rotr (a15_30 ^^^ a0_33) 32
  let a10_35 := a10_23 + a15_34
  let a5_36 := rotr (a5_16 ^^^ a10_35) 24
  let a0_37 := a0_33 + a5_36 + m.w13
  let a15_38 := rotr (a15_34 ^^^ a0_37) 16
  let a10_39 := a10_35 + a15_38
  let a5_40 := rotr (a5_36 ^^^ a10_39) 63
  let a1_41 := a1_13 + a6_24 + m.w7
  let a12_42 := rotr (a12_6 ^^^ a1_41) 32
  let a11_43 := a11_31 + a12_42
  let a6_44 := rotr (a6_24 ^^^ a11_43) 24
  let a1_45 := a1_41 + a6_44 + m.w5
  let a12_46 := rotr (a12_42 ^^^ a1_45) 16
  let a11_47 := a11_43 + a12_46
  let a6_48 := rotr (a6_44 ^^^ a11_47) 63
  let a2_49 := a2_21 + a7_32 + m.w15
  let a13_50 := rotr (a13_14 ^^^ a2_49) 32
  let a8_51 := a8_7 + a13_50
  let a7_52 := rotr (a7_32 ^^^ a8_51) 24
  let a2_53 := a2_49 + a7_52 + m.w14
  let a13_54 := rotr (a13_50 ^^^ a2_53) 16
  let a8_55 := a8_51 + a13_54
  let a7_56 := rotr (a7_52 ^^^ a8_55) 63
  let a3_57 := a3_29 + a4_8 + m.w1
  let a14_58 := rotr (a14_22 ^^^ a3_57) 32
  let a9_59 := a9_15 + a14_58
  let a4_60 := rotr (a4_8 ^^^ a9_59) 24
  let a3_61 := a3_57 + a4_60 + m.w9
  let a14_62 := rotr (a14_58 ^^^ a3_61) 16
  let a9_63 := a9_59 + a14_62
  let a4_64 := rotr (a4_60 ^^^ a9_63) 63
  ⟨a0_37, a1_45, a2_53, a3_61, a4_64, a5_40, a6_48, a7_56, a8_55, a9_63, a10_39, a11_47, a12_46, a13_54, a14_62, a15_38⟩

/-- Round 6: the columns, then the diagonals. -/
def round6 (v : Words) (m : Words) : Words :=
  let a0_1 := v.w0 + v.w4 + m.w12
  let a12_2 := rotr (v.w12 ^^^ a0_1) 32
  let a8_3 := v.w8 + a12_2
  let a4_4 := rotr (v.w4 ^^^ a8_3) 24
  let a0_5 := a0_1 + a4_4 + m.w5
  let a12_6 := rotr (a12_2 ^^^ a0_5) 16
  let a8_7 := a8_3 + a12_6
  let a4_8 := rotr (a4_4 ^^^ a8_7) 63
  let a1_9 := v.w1 + v.w5 + m.w1
  let a13_10 := rotr (v.w13 ^^^ a1_9) 32
  let a9_11 := v.w9 + a13_10
  let a5_12 := rotr (v.w5 ^^^ a9_11) 24
  let a1_13 := a1_9 + a5_12 + m.w15
  let a13_14 := rotr (a13_10 ^^^ a1_13) 16
  let a9_15 := a9_11 + a13_14
  let a5_16 := rotr (a5_12 ^^^ a9_15) 63
  let a2_17 := v.w2 + v.w6 + m.w14
  let a14_18 := rotr (v.w14 ^^^ a2_17) 32
  let a10_19 := v.w10 + a14_18
  let a6_20 := rotr (v.w6 ^^^ a10_19) 24
  let a2_21 := a2_17 + a6_20 + m.w13
  let a14_22 := rotr (a14_18 ^^^ a2_21) 16
  let a10_23 := a10_19 + a14_22
  let a6_24 := rotr (a6_20 ^^^ a10_23) 63
  let a3_25 := v.w3 + v.w7 + m.w4
  let a15_26 := rotr (v.w15 ^^^ a3_25) 32
  let a11_27 := v.w11 + a15_26
  let a7_28 := rotr (v.w7 ^^^ a11_27) 24
  let a3_29 := a3_25 + a7_28 + m.w10
  let a15_30 := rotr (a15_26 ^^^ a3_29) 16
  let a11_31 := a11_27 + a15_30
  let a7_32 := rotr (a7_28 ^^^ a11_31) 63
  let a0_33 := a0_5 + a5_16 + m.w0
  let a15_34 := rotr (a15_30 ^^^ a0_33) 32
  let a10_35 := a10_23 + a15_34
  let a5_36 := rotr (a5_16 ^^^ a10_35) 24
  let a0_37 := a0_33 + a5_36 + m.w7
  let a15_38 := rotr (a15_34 ^^^ a0_37) 16
  let a10_39 := a10_35 + a15_38
  let a5_40 := rotr (a5_36 ^^^ a10_39) 63
  let a1_41 := a1_13 + a6_24 + m.w6
  let a12_42 := rotr (a12_6 ^^^ a1_41) 32
  let a11_43 := a11_31 + a12_42
  let a6_44 := rotr (a6_24 ^^^ a11_43) 24
  let a1_45 := a1_41 + a6_44 + m.w3
  let a12_46 := rotr (a12_42 ^^^ a1_45) 16
  let a11_47 := a11_43 + a12_46
  let a6_48 := rotr (a6_44 ^^^ a11_47) 63
  let a2_49 := a2_21 + a7_32 + m.w9
  let a13_50 := rotr (a13_14 ^^^ a2_49) 32
  let a8_51 := a8_7 + a13_50
  let a7_52 := rotr (a7_32 ^^^ a8_51) 24
  let a2_53 := a2_49 + a7_52 + m.w2
  let a13_54 := rotr (a13_50 ^^^ a2_53) 16
  let a8_55 := a8_51 + a13_54
  let a7_56 := rotr (a7_52 ^^^ a8_55) 63
  let a3_57 := a3_29 + a4_8 + m.w8
  let a14_58 := rotr (a14_22 ^^^ a3_57) 32
  let a9_59 := a9_15 + a14_58
  let a4_60 := rotr (a4_8 ^^^ a9_59) 24
  let a3_61 := a3_57 + a4_60 + m.w11
  let a14_62 := rotr (a14_58 ^^^ a3_61) 16
  let a9_63 := a9_59 + a14_62
  let a4_64 := rotr (a4_60 ^^^ a9_63) 63
  ⟨a0_37, a1_45, a2_53, a3_61, a4_64, a5_40, a6_48, a7_56, a8_55, a9_63, a10_39, a11_47, a12_46, a13_54, a14_62, a15_38⟩

/-- Round 7: the columns, then the diagonals. -/
def round7 (v : Words) (m : Words) : Words :=
  let a0_1 := v.w0 + v.w4 + m.w13
  let a12_2 := rotr (v.w12 ^^^ a0_1) 32
  let a8_3 := v.w8 + a12_2
  let a4_4 := rotr (v.w4 ^^^ a8_3) 24
  let a0_5 := a0_1 + a4_4 + m.w11
  let a12_6 := rotr (a12_2 ^^^ a0_5) 16
  let a8_7 := a8_3 + a12_6
  let a4_8 := rotr (a4_4 ^^^ a8_7) 63
  let a1_9 := v.w1 + v.w5 + m.w7
  let a13_10 := rotr (v.w13 ^^^ a1_9) 32
  let a9_11 := v.w9 + a13_10
  let a5_12 := rotr (v.w5 ^^^ a9_11) 24
  let a1_13 := a1_9 + a5_12 + m.w14
  let a13_14 := rotr (a13_10 ^^^ a1_13) 16
  let a9_15 := a9_11 + a13_14
  let a5_16 := rotr (a5_12 ^^^ a9_15) 63
  let a2_17 := v.w2 + v.w6 + m.w12
  let a14_18 := rotr (v.w14 ^^^ a2_17) 32
  let a10_19 := v.w10 + a14_18
  let a6_20 := rotr (v.w6 ^^^ a10_19) 24
  let a2_21 := a2_17 + a6_20 + m.w1
  let a14_22 := rotr (a14_18 ^^^ a2_21) 16
  let a10_23 := a10_19 + a14_22
  let a6_24 := rotr (a6_20 ^^^ a10_23) 63
  let a3_25 := v.w3 + v.w7 + m.w3
  let a15_26 := rotr (v.w15 ^^^ a3_25) 32
  let a11_27 := v.w11 + a15_26
  let a7_28 := rotr (v.w7 ^^^ a11_27) 24
  let a3_29 := a3_25 + a7_28 + m.w9
  let a15_30 := rotr (a15_26 ^^^ a3_29) 16
  let a11_31 := a11_27 + a15_30
  let a7_32 := rotr (a7_28 ^^^ a11_31) 63
  let a0_33 := a0_5 + a5_16 + m.w5
  let a15_34 := rotr (a15_30 ^^^ a0_33) 32
  let a10_35 := a10_23 + a15_34
  let a5_36 := rotr (a5_16 ^^^ a10_35) 24
  let a0_37 := a0_33 + a5_36 + m.w0
  let a15_38 := rotr (a15_34 ^^^ a0_37) 16
  let a10_39 := a10_35 + a15_38
  let a5_40 := rotr (a5_36 ^^^ a10_39) 63
  let a1_41 := a1_13 + a6_24 + m.w15
  let a12_42 := rotr (a12_6 ^^^ a1_41) 32
  let a11_43 := a11_31 + a12_42
  let a6_44 := rotr (a6_24 ^^^ a11_43) 24
  let a1_45 := a1_41 + a6_44 + m.w4
  let a12_46 := rotr (a12_42 ^^^ a1_45) 16
  let a11_47 := a11_43 + a12_46
  let a6_48 := rotr (a6_44 ^^^ a11_47) 63
  let a2_49 := a2_21 + a7_32 + m.w8
  let a13_50 := rotr (a13_14 ^^^ a2_49) 32
  let a8_51 := a8_7 + a13_50
  let a7_52 := rotr (a7_32 ^^^ a8_51) 24
  let a2_53 := a2_49 + a7_52 + m.w6
  let a13_54 := rotr (a13_50 ^^^ a2_53) 16
  let a8_55 := a8_51 + a13_54
  let a7_56 := rotr (a7_52 ^^^ a8_55) 63
  let a3_57 := a3_29 + a4_8 + m.w2
  let a14_58 := rotr (a14_22 ^^^ a3_57) 32
  let a9_59 := a9_15 + a14_58
  let a4_60 := rotr (a4_8 ^^^ a9_59) 24
  let a3_61 := a3_57 + a4_60 + m.w10
  let a14_62 := rotr (a14_58 ^^^ a3_61) 16
  let a9_63 := a9_59 + a14_62
  let a4_64 := rotr (a4_60 ^^^ a9_63) 63
  ⟨a0_37, a1_45, a2_53, a3_61, a4_64, a5_40, a6_48, a7_56, a8_55, a9_63, a10_39, a11_47, a12_46, a13_54, a14_62, a15_38⟩

/-- Round 8: the columns, then the diagonals. -/
def round8 (v : Words) (m : Words) : Words :=
  let a0_1 := v.w0 + v.w4 + m.w6
  let a12_2 := rotr (v.w12 ^^^ a0_1) 32
  let a8_3 := v.w8 + a12_2
  let a4_4 := rotr (v.w4 ^^^ a8_3) 24
  let a0_5 := a0_1 + a4_4 + m.w15
  let a12_6 := rotr (a12_2 ^^^ a0_5) 16
  let a8_7 := a8_3 + a12_6
  let a4_8 := rotr (a4_4 ^^^ a8_7) 63
  let a1_9 := v.w1 + v.w5 + m.w14
  let a13_10 := rotr (v.w13 ^^^ a1_9) 32
  let a9_11 := v.w9 + a13_10
  let a5_12 := rotr (v.w5 ^^^ a9_11) 24
  let a1_13 := a1_9 + a5_12 + m.w9
  let a13_14 := rotr (a13_10 ^^^ a1_13) 16
  let a9_15 := a9_11 + a13_14
  let a5_16 := rotr (a5_12 ^^^ a9_15) 63
  let a2_17 := v.w2 + v.w6 + m.w11
  let a14_18 := rotr (v.w14 ^^^ a2_17) 32
  let a10_19 := v.w10 + a14_18
  let a6_20 := rotr (v.w6 ^^^ a10_19) 24
  let a2_21 := a2_17 + a6_20 + m.w3
  let a14_22 := rotr (a14_18 ^^^ a2_21) 16
  let a10_23 := a10_19 + a14_22
  let a6_24 := rotr (a6_20 ^^^ a10_23) 63
  let a3_25 := v.w3 + v.w7 + m.w0
  let a15_26 := rotr (v.w15 ^^^ a3_25) 32
  let a11_27 := v.w11 + a15_26
  let a7_28 := rotr (v.w7 ^^^ a11_27) 24
  let a3_29 := a3_25 + a7_28 + m.w8
  let a15_30 := rotr (a15_26 ^^^ a3_29) 16
  let a11_31 := a11_27 + a15_30
  let a7_32 := rotr (a7_28 ^^^ a11_31) 63
  let a0_33 := a0_5 + a5_16 + m.w12
  let a15_34 := rotr (a15_30 ^^^ a0_33) 32
  let a10_35 := a10_23 + a15_34
  let a5_36 := rotr (a5_16 ^^^ a10_35) 24
  let a0_37 := a0_33 + a5_36 + m.w2
  let a15_38 := rotr (a15_34 ^^^ a0_37) 16
  let a10_39 := a10_35 + a15_38
  let a5_40 := rotr (a5_36 ^^^ a10_39) 63
  let a1_41 := a1_13 + a6_24 + m.w13
  let a12_42 := rotr (a12_6 ^^^ a1_41) 32
  let a11_43 := a11_31 + a12_42
  let a6_44 := rotr (a6_24 ^^^ a11_43) 24
  let a1_45 := a1_41 + a6_44 + m.w7
  let a12_46 := rotr (a12_42 ^^^ a1_45) 16
  let a11_47 := a11_43 + a12_46
  let a6_48 := rotr (a6_44 ^^^ a11_47) 63
  let a2_49 := a2_21 + a7_32 + m.w1
  let a13_50 := rotr (a13_14 ^^^ a2_49) 32
  let a8_51 := a8_7 + a13_50
  let a7_52 := rotr (a7_32 ^^^ a8_51) 24
  let a2_53 := a2_49 + a7_52 + m.w4
  let a13_54 := rotr (a13_50 ^^^ a2_53) 16
  let a8_55 := a8_51 + a13_54
  let a7_56 := rotr (a7_52 ^^^ a8_55) 63
  let a3_57 := a3_29 + a4_8 + m.w10
  let a14_58 := rotr (a14_22 ^^^ a3_57) 32
  let a9_59 := a9_15 + a14_58
  let a4_60 := rotr (a4_8 ^^^ a9_59) 24
  let a3_61 := a3_57 + a4_60 + m.w5
  let a14_62 := rotr (a14_58 ^^^ a3_61) 16
  let a9_63 := a9_59 + a14_62
  let a4_64 := rotr (a4_60 ^^^ a9_63) 63
  ⟨a0_37, a1_45, a2_53, a3_61, a4_64, a5_40, a6_48, a7_56, a8_55, a9_63, a10_39, a11_47, a12_46, a13_54, a14_62, a15_38⟩

/-- Round 9: the columns, then the diagonals. -/
def round9 (v : Words) (m : Words) : Words :=
  let a0_1 := v.w0 + v.w4 + m.w10
  let a12_2 := rotr (v.w12 ^^^ a0_1) 32
  let a8_3 := v.w8 + a12_2
  let a4_4 := rotr (v.w4 ^^^ a8_3) 24
  let a0_5 := a0_1 + a4_4 + m.w2
  let a12_6 := rotr (a12_2 ^^^ a0_5) 16
  let a8_7 := a8_3 + a12_6
  let a4_8 := rotr (a4_4 ^^^ a8_7) 63
  let a1_9 := v.w1 + v.w5 + m.w8
  let a13_10 := rotr (v.w13 ^^^ a1_9) 32
  let a9_11 := v.w9 + a13_10
  let a5_12 := rotr (v.w5 ^^^ a9_11) 24
  let a1_13 := a1_9 + a5_12 + m.w4
  let a13_14 := rotr (a13_10 ^^^ a1_13) 16
  let a9_15 := a9_11 + a13_14
  let a5_16 := rotr (a5_12 ^^^ a9_15) 63
  let a2_17 := v.w2 + v.w6 + m.w7
  let a14_18 := rotr (v.w14 ^^^ a2_17) 32
  let a10_19 := v.w10 + a14_18
  let a6_20 := rotr (v.w6 ^^^ a10_19) 24
  let a2_21 := a2_17 + a6_20 + m.w6
  let a14_22 := rotr (a14_18 ^^^ a2_21) 16
  let a10_23 := a10_19 + a14_22
  let a6_24 := rotr (a6_20 ^^^ a10_23) 63
  let a3_25 := v.w3 + v.w7 + m.w1
  let a15_26 := rotr (v.w15 ^^^ a3_25) 32
  let a11_27 := v.w11 + a15_26
  let a7_28 := rotr (v.w7 ^^^ a11_27) 24
  let a3_29 := a3_25 + a7_28 + m.w5
  let a15_30 := rotr (a15_26 ^^^ a3_29) 16
  let a11_31 := a11_27 + a15_30
  let a7_32 := rotr (a7_28 ^^^ a11_31) 63
  let a0_33 := a0_5 + a5_16 + m.w15
  let a15_34 := rotr (a15_30 ^^^ a0_33) 32
  let a10_35 := a10_23 + a15_34
  let a5_36 := rotr (a5_16 ^^^ a10_35) 24
  let a0_37 := a0_33 + a5_36 + m.w11
  let a15_38 := rotr (a15_34 ^^^ a0_37) 16
  let a10_39 := a10_35 + a15_38
  let a5_40 := rotr (a5_36 ^^^ a10_39) 63
  let a1_41 := a1_13 + a6_24 + m.w9
  let a12_42 := rotr (a12_6 ^^^ a1_41) 32
  let a11_43 := a11_31 + a12_42
  let a6_44 := rotr (a6_24 ^^^ a11_43) 24
  let a1_45 := a1_41 + a6_44 + m.w14
  let a12_46 := rotr (a12_42 ^^^ a1_45) 16
  let a11_47 := a11_43 + a12_46
  let a6_48 := rotr (a6_44 ^^^ a11_47) 63
  let a2_49 := a2_21 + a7_32 + m.w3
  let a13_50 := rotr (a13_14 ^^^ a2_49) 32
  let a8_51 := a8_7 + a13_50
  let a7_52 := rotr (a7_32 ^^^ a8_51) 24
  let a2_53 := a2_49 + a7_52 + m.w12
  let a13_54 := rotr (a13_50 ^^^ a2_53) 16
  let a8_55 := a8_51 + a13_54
  let a7_56 := rotr (a7_52 ^^^ a8_55) 63
  let a3_57 := a3_29 + a4_8 + m.w13
  let a14_58 := rotr (a14_22 ^^^ a3_57) 32
  let a9_59 := a9_15 + a14_58
  let a4_60 := rotr (a4_8 ^^^ a9_59) 24
  let a3_61 := a3_57 + a4_60 + m.w0
  let a14_62 := rotr (a14_58 ^^^ a3_61) 16
  let a9_63 := a9_59 + a14_62
  let a4_64 := rotr (a4_60 ^^^ a9_63) 63
  ⟨a0_37, a1_45, a2_53, a3_61, a4_64, a5_40, a6_48, a7_56, a8_55, a9_63, a10_39, a11_47, a12_46, a13_54, a14_62, a15_38⟩

/-- The compression function F on the 128-byte block of `b` at `off`, `t` the number of bytes
hashed so far including this block (below 2⁶⁴: the high word of the 128-bit counter is zero),
`last` for the final block.

The rounds are written out (generated): every message word and working word is a local, and the
message schedule `sigma` was applied when the code was written instead of being looked up while
it runs. Each round is eight G steps of four additions, four exclusive-ors and four rotations. -/
def compress (s : State) (b : ByteArray) (off : Nat) (t : UInt64) (last : Bool) : State :=
  let m : Words := ⟨Fast.le64 b off, Fast.le64 b (off + 8), Fast.le64 b (off + 16), Fast.le64 b (off + 24),
    Fast.le64 b (off + 32), Fast.le64 b (off + 40), Fast.le64 b (off + 48), Fast.le64 b (off + 56),
    Fast.le64 b (off + 64), Fast.le64 b (off + 72), Fast.le64 b (off + 80), Fast.le64 b (off + 88),
    Fast.le64 b (off + 96), Fast.le64 b (off + 104), Fast.le64 b (off + 112), Fast.le64 b (off + 120)⟩
  let v : Words := ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
    iv0, iv1, iv2, iv3, iv4 ^^^ t, iv5, (if last then ~~~iv6 else iv6), iv7⟩
  let v := round0 v m
  let v := round1 v m
  let v := round2 v m
  let v := round3 v m
  let v := round4 v m
  let v := round5 v m
  let v := round6 v m
  let v := round7 v m
  let v := round8 v m
  let v := round9 v m
  let v := round0 v m
  let v := round1 v m
  ⟨s.h0 ^^^ v.w0 ^^^ v.w8, s.h1 ^^^ v.w1 ^^^ v.w9, s.h2 ^^^ v.w2 ^^^ v.w10, s.h3 ^^^ v.w3 ^^^ v.w11,
    s.h4 ^^^ v.w4 ^^^ v.w12, s.h5 ^^^ v.w5 ^^^ v.w13, s.h6 ^^^ v.w6 ^^^ v.w14, s.h7 ^^^ v.w7 ^^^ v.w15⟩

/-- The initial state for an output of `outLen` bytes and a key of `keyLen` bytes: the IV with
the parameter block's first word (digest length, key length, fanout 1, depth 1) mixed in. -/
def start (outLen keyLen : Nat) : State :=
  ⟨iv0 ^^^ (0x01010000 : UInt64) ^^^ (keyLen.toUInt64 <<< 8) ^^^ outLen.toUInt64, iv1, iv2, iv3, iv4, iv5, iv6, iv7⟩

/-- Hashes all of `data` from a state that has already taken `before` bytes (0, or 128 for a
key block): every whole block but the last straight from `data`, the last one padded with
zeros. -/
def absorbPortable (s0 : State) (data : ByteArray) (before : Nat) : State := Id.run do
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

/-- The chaining words after hashing all of `data` from `s0` (given as eight words in a byte array)
by `Fast.blake2bBlocks` (one routine on AArch64): one call, the last block read from `data` too, since
the bytes past its end read as zero, which is BLAKE2b's padding, and each block counts the bytes of
`data` up to its end. -/
def absorbBytes (s0 : ByteArray) (data : ByteArray) (before : Nat) : ByteArray :=
  Fast.blake2bBlocks s0 data 0 (if data.size == 0 then 1 else (data.size + 127) / 128) before.toUInt64 true

/-- A state as eight words in a byte array. -/
def State.bytes (s : State) : ByteArray :=
  let st := ByteArray.emptyWithCapacity 64
  let st := Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 st s.h0) s.h1) s.h2) s.h3
  Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 st s.h4) s.h5) s.h6) s.h7

/-- `start 32 0` in bytes, made once. -/
def start256 : ByteArray := State.bytes (start 32 0)

def absorbBlocks (s0 : State) (data : ByteArray) (before : Nat) : State :=
  let st := absorbBytes (State.bytes s0) data before
  ⟨Fast.le64 st 0, Fast.le64 st 8, Fast.le64 st 16, Fast.le64 st 24, Fast.le64 st 32, Fast.le64 st 40,
    Fast.le64 st 48, Fast.le64 st 56⟩

/-- Hashes all of `data` from a state that has already taken `before` bytes: on AArch64 by
`absorbBlocks`, elsewhere `absorbPortable`. -/
def absorb (s0 : State) (data : ByteArray) (before : Nat) : State :=
  if Fast.a64 then absorbBlocks s0 data before else absorbPortable s0 data before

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
  if Fast.a64 then (absorbBytes (if outLen == 32 then start256 else State.bytes (start outLen 0)) data 0).extract 0 outLen
  else output (absorb (start outLen 0) data 0) outLen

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

/-- Lane `e`'s chaining words in the registers of `Fast.blake2b8` set to `s`. -/
def laneState (f : ByteArray) (e : Nat) (s : State) : ByteArray :=
  let f := Fast.put64 f (8 * e) s.h0
  let f := Fast.put64 f (64 + 8 * e) s.h1
  let f := Fast.put64 f (128 + 8 * e) s.h2
  let f := Fast.put64 f (192 + 8 * e) s.h3
  let f := Fast.put64 f (256 + 8 * e) s.h4
  let f := Fast.put64 f (320 + 8 * e) s.h5
  let f := Fast.put64 f (384 + 8 * e) s.h6
  Fast.put64 f (448 + 8 * e) s.h7

/-- BLAKE2b-256 of each message, eight at a time, one per lane of `Fast.blake2b8`: `native` takes the
instruction form (x86-64 with AVX-512 only), otherwise its definition `Fast.Ref.blake2b8`. A lane
whose message ends takes the next one, with the chaining words of a fresh hash, so lanes stay busy
over messages of any mix of lengths (zui's `blake2b256Many`); a lane with nothing left hashes
whatever its block holds, and nobody reads it. Each step copies each lane's next 128 bytes into its
block (the last one padded with zeros), and sets its byte count and, on its last block, its flag:
the blocks, counts and flags `absorb` gives one message. -/
def hash256Lanes (msgs : Array ByteArray) (native : Bool) : Array ByteArray := Id.run do
  let n := msgs.size
  let s0 := start 32 0
  let zeros := Fast.zeroed 128 128
  let mut out : Array ByteArray := Array.replicate n ByteArray.empty
  let mut f := Fast.zeroed (64 * 26) (64 * 26)
  -- which message each lane hashes (`n`: none) and how many of its bytes it has taken
  let mut cur : Array Nat := Array.replicate 8 n
  let mut pos : Array Nat := Array.replicate 8 0
  let mut next := 0
  let mut busy := 0
  for e in [0:8] do
    if next < n then
      cur := cur.set! e next
      f := laneState f e s0
      next := next + 1
      busy := busy + 1
  while busy > 0 do
    for e in [0:8] do
      let i := cur[e]!
      if i < n then
        let m := msgs[i]!
        let p := pos[e]!
        let rest := m.size - p
        let take := if rest > 128 then 128 else rest
        f := m.copySlice p f (512 + 128 * e) take
        if take < 128 then
          f := zeros.copySlice 0 f (512 + 128 * e + take) (128 - take)
        f := Fast.put64 f (64 * 24 + 8 * e) (p + take).toUInt64
        f := Fast.put64 f (64 * 25 + 8 * e) (if rest <= 128 then 0xFFFFFFFFFFFFFFFF else 0)
        pos := pos.set! e (p + take)
    f := if native then Fast.blake2b8 f else Fast.Ref.blake2b8 f
    for e in [0:8] do
      let i := cur[e]!
      if i < n && pos[e]! == msgs[i]!.size then
        -- that was its last block: the first four chaining words are the digest
        let mut d := ByteArray.emptyWithCapacity 32
        for k in [0:4] do
          d := Fast.push64 d (Fast.le64 f (64 * k + 8 * e))
        out := out.set! i d
        pos := pos.set! e 0
        if next < n then
          cur := cur.set! e next
          f := laneState f e s0
          next := next + 1
        else
          cur := cur.set! e n
          busy := busy - 1
  return out

/-- BLAKE2b-256 of each message: eight at a time on an x86-64 processor with AVX-512
(`hash256Lanes`), else one after the other. -/
def hash256Many (msgs : Array ByteArray) : Array ByteArray := Id.run do
  if Fast.x86 && Fast.wide && msgs.size > 1 then
    return hash256Lanes msgs true
  let mut out : Array ByteArray := Array.emptyWithCapacity msgs.size
  for m in msgs do
    out := out.push (hash256 m)
  return out

end Blake2b
