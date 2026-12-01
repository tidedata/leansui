import Crypto.Ed25519

/-!
# X25519 (RFC 7748)

Diffie-Hellman on Curve25519 in Montgomery form, for TLS 1.3's key share.
The field is Ed25519's (`Ed25519.Fe`, ten 26-bit limbs modulo 2^255 - 19),
so this file is only the Montgomery ladder on top of it.

The ladder runs the same steps for every scalar and swaps with masks, not
branches. (Timing matters little for this client: each key is ephemeral,
used for one handshake, and the data it protects is public and verified by
signatures anyway. But constant time costs nothing here.)
-/

namespace X25519

open Ed25519

/-- Swaps `a` and `b` when `swap` is 1, leaves them when it is 0, with the same instructions either way. -/
def cswap (swap : UInt64) (a b : Fe) : Fe × Fe :=
  let m := 0 - swap
  let t0 := m &&& (a.l0 ^^^ b.l0)
  let t1 := m &&& (a.l1 ^^^ b.l1)
  let t2 := m &&& (a.l2 ^^^ b.l2)
  let t3 := m &&& (a.l3 ^^^ b.l3)
  let t4 := m &&& (a.l4 ^^^ b.l4)
  let t5 := m &&& (a.l5 ^^^ b.l5)
  let t6 := m &&& (a.l6 ^^^ b.l6)
  let t7 := m &&& (a.l7 ^^^ b.l7)
  let t8 := m &&& (a.l8 ^^^ b.l8)
  let t9 := m &&& (a.l9 ^^^ b.l9)
  (⟨a.l0 ^^^ t0, a.l1 ^^^ t1, a.l2 ^^^ t2, a.l3 ^^^ t3, a.l4 ^^^ t4, a.l5 ^^^ t5, a.l6 ^^^ t6, a.l7 ^^^ t7, a.l8 ^^^ t8, a.l9 ^^^ t9⟩,
   ⟨b.l0 ^^^ t0, b.l1 ^^^ t1, b.l2 ^^^ t2, b.l3 ^^^ t3, b.l4 ^^^ t4, b.l5 ^^^ t5, b.l6 ^^^ t6, b.l7 ^^^ t7, b.l8 ^^^ t8, b.l9 ^^^ t9⟩)

/-- (A - 2) / 4 for Curve25519's A = 486662. -/
def a24 : Fe := ⟨121665, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The scalar `k` (32 bytes) clamped as RFC 7748 section 5 says. -/
def clamp (k : ByteArray) : ByteArray := Id.run do
  let mut s := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    s := s.push (if i < k.size then k[i]! else 0)
  s := s.set! 0 (s[0]! &&& 248)
  s := s.set! 31 ((s[31]! &&& 127) ||| 64)
  return s

/-- The X25519 function: scalar `k` times the point with u-coordinate `u`, both 32 bytes little-endian.
Returns the 32-byte u-coordinate of the result. -/
def x25519 (k u : ByteArray) : ByteArray := Id.run do
  let s := clamp k
  let x1 := Fe.fromBytes u
  let mut x2 := Fe.one
  let mut z2 := Fe.zero
  let mut x3 := x1
  let mut z3 := Fe.one
  let mut swap : UInt64 := 0
  for j in [0:255] do
    let t := 254 - j
    let kt := ((s[t / 8]! >>> (t % 8).toUInt8) &&& 1).toUInt64
    swap := swap ^^^ kt
    let (p, q) := cswap swap x2 x3
    let (r, w) := cswap swap z2 z3
    swap := kt
    let a := Fe.add p r
    let aa := Fe.sq a
    let b := Fe.sub p r
    let bb := Fe.sq b
    let e := Fe.sub aa bb
    let c := Fe.add q w
    let d := Fe.sub q w
    let da := Fe.mul d a
    let cb := Fe.mul c b
    x3 := Fe.sq (Fe.add da cb)
    z3 := Fe.mul x1 (Fe.sq (Fe.sub da cb))
    x2 := Fe.mul aa bb
    z2 := Fe.mul e (Fe.add aa (Fe.mul a24 e))
  let (p, _) := cswap swap x2 x3
  let (r, _) := cswap swap z2 z3
  return Fe.toBytes (Fe.mul p (Fe.invert r))

/-- The u-coordinate of the base point, 9. -/
def basePoint : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  b := b.push 9
  for _ in [0:31] do
    b := b.push 0
  return b

/-- The public key for private key `k`. -/
def publicKey (k : ByteArray) : ByteArray := x25519 k basePoint

/-- Whether a shared secret is all zeros: the peer sent a point of small order (RFC 7748, section 6.1),
and the handshake must be abandoned. -/
def isZero (b : ByteArray) : Bool := Id.run do
  let mut acc : UInt8 := 0
  for x in b do
    acc := acc ||| x
  return acc == 0

end X25519
