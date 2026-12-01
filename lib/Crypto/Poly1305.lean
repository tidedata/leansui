/-!
# Poly1305 (RFC 8439, section 2.5)

The one-time authenticator of ChaCha20-Poly1305. The accumulator and `r`
are five limbs of 26 bits (the layout of poly1305-donna's 32-bit version),
so every product fits in a `UInt64` and no 128-bit arithmetic is needed.
Each 16-byte block costs 25 multiplications.

A vector form would process four blocks at a time against r, r^2, r^3, r^4
(eight lanes of AVX-512 IFMA hold two such groups in 52-bit limbs, the
shape `Fast.madd52lo`/`madd52hi` already offer). TLS records are at most
16 KB, so the scalar loop is what runs today.
-/

namespace Poly1305

@[inline] def le32 (b : ByteArray) (o : Nat) : UInt64 :=
  b[o]!.toUInt64 ||| (b[o + 1]!.toUInt64 <<< 8) ||| (b[o + 2]!.toUInt64 <<< 16) ||| (b[o + 3]!.toUInt64 <<< 24)

/-- The 16-byte tag of `msg` under the one-time `key` (32 bytes: `r`, then `s`). -/
def mac (key msg : ByteArray) : ByteArray := Id.run do
  let m26 : UInt64 := 0x3ffffff
  -- r, clamped, in five 26-bit limbs
  let t0 := le32 key 0
  let t1 := le32 key 4
  let t2 := le32 key 8
  let t3 := le32 key 12
  let r0 := t0 &&& 0x3ffffff
  let r1 := ((t0 >>> 26) ||| (t1 <<< 6)) &&& 0x3ffff03
  let r2 := ((t1 >>> 20) ||| (t2 <<< 12)) &&& 0x3ffc0ff
  let r3 := ((t2 >>> 14) ||| (t3 <<< 18)) &&& 0x3f03fff
  let r4 := (t3 >>> 8) &&& 0x00fffff
  let s1 := r1 * 5
  let s2 := r2 * 5
  let s3 := r3 * 5
  let s4 := r4 * 5
  let mut h0 : UInt64 := 0
  let mut h1 : UInt64 := 0
  let mut h2 : UInt64 := 0
  let mut h3 : UInt64 := 0
  let mut h4 : UInt64 := 0
  let n := msg.size
  let mut off := 0
  while off < n do
    -- the next block, with a 1 appended (a short last block is padded with zeros after it)
    let mut blk := ByteArray.emptyWithCapacity 17
    let take := if n - off < 16 then n - off else 16
    for i in [0:take] do
      blk := blk.push msg[off + i]!
    blk := blk.push 1
    while blk.size < 17 do
      blk := blk.push 0
    let b0 := le32 blk 0
    let b1 := le32 blk 4
    let b2 := le32 blk 8
    let b3 := le32 blk 12
    let b4 := blk[16]!.toUInt64
    h0 := h0 + (b0 &&& m26)
    h1 := h1 + (((b0 >>> 26) ||| (b1 <<< 6)) &&& m26)
    h2 := h2 + (((b1 >>> 20) ||| (b2 <<< 12)) &&& m26)
    h3 := h3 + (((b2 >>> 14) ||| (b3 <<< 18)) &&& m26)
    h4 := h4 + ((b3 >>> 8) ||| (b4 <<< 24))
    -- h *= r, modulo 2^130 - 5
    let d0 := h0 * r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1
    let d1 := h0 * r1 + h1 * r0 + h2 * s4 + h3 * s3 + h4 * s2
    let d2 := h0 * r2 + h1 * r1 + h2 * r0 + h3 * s4 + h4 * s3
    let d3 := h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * s4
    let d4 := h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0
    let d1 := d1 + (d0 >>> 26)
    let d2 := d2 + (d1 >>> 26)
    let d3 := d3 + (d2 >>> 26)
    let d4 := d4 + (d3 >>> 26)
    let c := d4 >>> 26
    let e0 := (d0 &&& m26) + c * 5
    h0 := e0 &&& m26
    h1 := (d1 &&& m26) + (e0 >>> 26)
    h2 := d2 &&& m26
    h3 := d3 &&& m26
    h4 := d4 &&& m26
    off := off + take
  -- full carry
  h2 := h2 + (h1 >>> 26)
  h1 := h1 &&& m26
  h3 := h3 + (h2 >>> 26)
  h2 := h2 &&& m26
  h4 := h4 + (h3 >>> 26)
  h3 := h3 &&& m26
  h0 := h0 + (h4 >>> 26) * 5
  h4 := h4 &&& m26
  h1 := h1 + (h0 >>> 26)
  h0 := h0 &&& m26
  -- g = h + 5 - 2^130; take g when it does not underflow (h >= p)
  let g0 := h0 + 5
  let g1 := h1 + (g0 >>> 26)
  let g2 := h2 + (g1 >>> 26)
  let g3 := h3 + (g2 >>> 26)
  let g4 := h4 + (g3 >>> 26)
  let useG := (0 : UInt64) - (g4 >>> 26)  -- all ones when h + 5 reached 2^130
  let keep := ~~~useG
  h0 := (h0 &&& keep) ||| ((g0 &&& m26) &&& useG)
  h1 := (h1 &&& keep) ||| ((g1 &&& m26) &&& useG)
  h2 := (h2 &&& keep) ||| ((g2 &&& m26) &&& useG)
  h3 := (h3 &&& keep) ||| ((g3 &&& m26) &&& useG)
  h4 := (h4 &&& keep) ||| ((g4 &&& m26) &&& useG)
  -- h as 128 bits, plus s
  let w0 := (h0 ||| (h1 <<< 26)) &&& 0xffffffff
  let w1 := ((h1 >>> 6) ||| (h2 <<< 20)) &&& 0xffffffff
  let w2 := ((h2 >>> 12) ||| (h3 <<< 14)) &&& 0xffffffff
  let w3 := ((h3 >>> 18) ||| (h4 <<< 8)) &&& 0xffffffff
  let f0 := w0 + le32 key 16
  let f1 := w1 + le32 key 20 + (f0 >>> 32)
  let f2 := w2 + le32 key 24 + (f1 >>> 32)
  let f3 := w3 + le32 key 28 + (f2 >>> 32)
  let mut out := ByteArray.emptyWithCapacity 16
  for w in #[f0, f1, f2, f3] do
    out := out.push w.toUInt8
    out := out.push (w >>> 8).toUInt8
    out := out.push (w >>> 16).toUInt8
    out := out.push (w >>> 24).toUInt8
  return out

end Poly1305
