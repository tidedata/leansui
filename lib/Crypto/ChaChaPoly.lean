import Fast
import Crypto.ChaCha
import Crypto.Poly1305
import Crypto.Blake3

/-!
# ChaCha20-Poly1305 AEAD (RFC 8439)

The cipher suite TLS_CHACHA20_POLY1305_SHA256. ChaCha20 here is RFC 8439's
variant: a 32-bit block counter and a 96-bit nonce (`ChaCha.blockWith`).

Sixteen blocks side by side, one per 32-bit lane (`blocks16`), where `Fast.quick` holds
(AVX-512 on x86-64, NEON on AArch64): the state's sixteen words are sixteen registers of a file
of 64-byte registers, a quarter-round is four `Fast.add32` and four `Fast.xorRor32` (ChaCha's
left rotations by 16, 12, 8 and 7 are right rotations by 16, 20, 24 and 25), and 1 KB of
keystream comes out of 640 vector operations; 64 more turn it so that each block's words are in one
register (`Blake3.Wide.transpose`), and the data is XORed in the same file, sixteen registers at a
time, with one copy in and one out. Elsewhere the keystream is made one 64-byte block at a time
(`blockBytes`). `xorStream` takes sixteen blocks at a time while `laneBlocks` whole blocks or
more are left, and single blocks for the rest.
-/

namespace ChaChaPoly

@[inline] def le32 (b : ByteArray) (o : Nat) : UInt32 :=
  b[o]!.toUInt32 ||| (b[o + 1]!.toUInt32 <<< 8) ||| (b[o + 2]!.toUInt32 <<< 16) ||| (b[o + 3]!.toUInt32 <<< 24)

/-- A 32-byte key as eight words. -/
def keyWords (key : ByteArray) : Array UInt32 := Id.run do
  let mut k : Array UInt32 := Array.emptyWithCapacity 8
  for i in [0:8] do
    k := k.push (le32 key (4 * i))
  return k

/-- Block `counter` of the stream for `key` and the 12-byte `nonce`, as 64 bytes. -/
def blockBytes (key : Array UInt32) (counter : UInt32) (nonce : ByteArray) : ByteArray := Id.run do
  let w := ChaCha.blockWith key counter (le32 nonce 0) (le32 nonce 4) (le32 nonce 8)
  let mut out := ByteArray.emptyWithCapacity 64
  for x in w do
    out := out.push x.toUInt8
    out := out.push (x >>> 8).toUInt8
    out := out.push (x >>> 16).toUInt8
    out := out.push (x >>> 24).toUInt8
  return out

/-- One quarter-round on registers `a b c d` of sixteen lanes (the register numbers are literals
once this is inlined, as the vector operations need). -/
@[inline] def quarter16 (f : ByteArray) (a b c d : Nat) : ByteArray :=
  let f := Fast.add32 f a a b
  let f := Fast.xorRor32 f d d a 16
  let f := Fast.add32 f c c d
  let f := Fast.xorRor32 f b b c 20
  let f := Fast.add32 f a a b
  let f := Fast.xorRor32 f d d a 24
  let f := Fast.add32 f c c d
  Fast.xorRor32 f b b c 25

/-- Blocks `counter` to `counter + 15` (the counter wrapping at 2³², as one block at a time has it)
for `key` and the nonce words `n0 n1 n2`, side by side, in the registers of `f0` (at least 32), which
it overwrites: lane `j` of register `k` (0 to 15) is word `k` of block `counter + j`. Registers 16 to
31 hold the starting state. Only where `Fast.quick` holds is this the vector instructions; it is
defined everywhere. -/
def blocks16In (f0 : ByteArray) (key : Array UInt32) (counter n0 n1 n2 : UInt32) : ByteArray := Id.run do
  let mut f := f0
  f := Fast.set32 f 0 0x61707865
  f := Fast.set32 f 1 0x3320646e
  f := Fast.set32 f 2 0x79622d32
  f := Fast.set32 f 3 0x6b206574
  f := Fast.set32 f 4 key[0]!.toUInt64
  f := Fast.set32 f 5 key[1]!.toUInt64
  f := Fast.set32 f 6 key[2]!.toUInt64
  f := Fast.set32 f 7 key[3]!.toUInt64
  f := Fast.set32 f 8 key[4]!.toUInt64
  f := Fast.set32 f 9 key[5]!.toUInt64
  f := Fast.set32 f 10 key[6]!.toUInt64
  f := Fast.set32 f 11 key[7]!.toUInt64
  for j in [0:16] do
    f := Fast.put32 f (64 * 12 + 4 * j) (counter + j.toUInt32).toUInt64
  f := Fast.set32 f 13 n0.toUInt64
  f := Fast.set32 f 14 n1.toUInt64
  f := Fast.set32 f 15 n2.toUInt64
  f := f.copySlice 0 f 1024 1024
  for _ in [0:10] do
    f := quarter16 f 0 4 8 12
    f := quarter16 f 1 5 9 13
    f := quarter16 f 2 6 10 14
    f := quarter16 f 3 7 11 15
    f := quarter16 f 0 5 10 15
    f := quarter16 f 1 6 11 12
    f := quarter16 f 2 7 8 13
    f := quarter16 f 3 4 9 14
  f := Fast.add32 f 0 0 16
  f := Fast.add32 f 1 1 17
  f := Fast.add32 f 2 2 18
  f := Fast.add32 f 3 3 19
  f := Fast.add32 f 4 4 20
  f := Fast.add32 f 5 5 21
  f := Fast.add32 f 6 6 22
  f := Fast.add32 f 7 7 23
  f := Fast.add32 f 8 8 24
  f := Fast.add32 f 9 9 25
  f := Fast.add32 f 10 10 26
  f := Fast.add32 f 11 11 27
  f := Fast.add32 f 12 12 28
  f := Fast.add32 f 13 13 29
  f := Fast.add32 f 14 14 30
  Fast.add32 f 15 15 31

/-- `blocks16In` in a file of its own. -/
def blocks16 (key : Array UInt32) (counter n0 n1 n2 : UInt32) : ByteArray :=
  blocks16In (Fast.zeroed (64 * 32) (64 * 32)) key counter n0 n1 n2

/-- Blocks `counter` to `counter + 15` one after the other in registers 32 to 47 of `f0` (at least 64
registers, all overwritten but 48 to 63): register `32 + j` is block `counter + j`, as `blockBytes`
gives it. -/
def keystream16 (f0 : ByteArray) (key : Array UInt32) (counter n0 n1 n2 : UInt32) : ByteArray :=
  Blake3.Wide.transpose (blocks16In f0 key counter n0 n1 n2) 0 32 16

/-- Registers 48 to 63 XORed with registers 32 to 47 (`keystream16`), into 48 to 63. -/
@[inline] def xorKeystream (f0 : ByteArray) : ByteArray :=
  let f := Fast.xor f0 48 48 32
  let f := Fast.xor f 49 49 33
  let f := Fast.xor f 50 50 34
  let f := Fast.xor f 51 51 35
  let f := Fast.xor f 52 52 36
  let f := Fast.xor f 53 53 37
  let f := Fast.xor f 54 54 38
  let f := Fast.xor f 55 55 39
  let f := Fast.xor f 56 56 40
  let f := Fast.xor f 57 57 41
  let f := Fast.xor f 58 58 42
  let f := Fast.xor f 59 59 43
  let f := Fast.xor f 60 60 44
  let f := Fast.xor f 61 61 45
  let f := Fast.xor f 62 62 46
  Fast.xor f 63 63 47

/-- How many whole blocks must be left for `xorStream` to take sixteen at a time. On AArch64 (NEON, measured
on an Apple M6) sixteen at once cost about as much as five or six one at a time, so six; elsewhere
three, which has not been measured (no AVX-512 machine here). -/
def laneBlocks : Nat := if Fast.a64 then 6 else 3

/-- `data` XORed with the keystream that starts at block `counter`: sixteen blocks at a time with
`keystream16` while `lanes` holds and at least `least` bytes are left (they must be at least one block),
then one block at a time. -/
def xorStreamWith (lanes : Bool) (least : Nat) (key : Array UInt32) (counter : UInt32) (nonce : ByteArray)
    (data : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity data.size
  let mut ctr := counter
  let mut off := 0
  if lanes && least >= 64 && data.size >= least then
    let n0 := le32 nonce 0
    let n1 := le32 nonce 4
    let n2 := le32 nonce 8
    let mut f := Fast.zeroed (64 * 64) (64 * 64)
    while data.size - off >= least do
      f := keystream16 f key ctr n0 n1 n2
      let blocks := if data.size - off >= 1024 then 16 else (data.size - off) / 64
      f := data.copySlice off f (64 * 48) (64 * blocks)
      f := xorKeystream f
      out := f.copySlice (64 * 48) out out.size (64 * blocks)
      off := off + 64 * blocks
      ctr := ctr + blocks.toUInt32
  while off < data.size do
    let ks := blockBytes key ctr nonce
    let take := if data.size - off < 64 then data.size - off else 64
    for i in [0:take] do
      out := out.push (data[off + i]! ^^^ ks[i]!)
    off := off + take
    ctr := ctr + 1
  return out

/-- `data` XORed with the keystream that starts at block `counter`: sixteen blocks at a time where
`Fast.quick` holds and `laneBlocks` whole blocks are left. -/
def xorStream (key : Array UInt32) (counter : UInt32) (nonce : ByteArray) (data : ByteArray) : ByteArray :=
  xorStreamWith Fast.quick (64 * laneBlocks) key counter nonce data

/-- Appends zeros up to a multiple of 16 bytes. -/
def pad16 (b : ByteArray) : ByteArray := Id.run do
  let mut out := b
  while out.size % 16 != 0 do
    out := out.push 0
  return out

def push64le (b : ByteArray) (v : Nat) : ByteArray := Id.run do
  let mut out := b
  for i in [0:8] do
    out := out.push (v >>> (8 * i)).toUInt8
  return out

/-- The Poly1305 tag over `aad` and `ct` (RFC 8439, section 2.8). -/
def tag (key : Array UInt32) (nonce aad ct : ByteArray) : ByteArray :=
  let otk := (blockBytes key 0 nonce).extract 0 32
  let macData := push64le (push64le (pad16 aad ++ pad16 ct) aad.size) ct.size
  Poly1305.mac otk macData

/-- Encrypts `pt`: the ciphertext followed by the 16-byte tag. -/
def encrypt (key : ByteArray) (nonce aad pt : ByteArray) : ByteArray :=
  let k := keyWords key
  let ct := xorStream k 1 nonce pt
  ct ++ tag k nonce aad ct

/-- Whether two byte strings of the same length are equal, looking at every byte. -/
def ctEq (a b : ByteArray) : Bool := Id.run do
  if a.size != b.size then
    return false
  let mut acc : UInt8 := 0
  for i in [0:a.size] do
    acc := acc ||| (a[i]! ^^^ b[i]!)
  return acc == 0

/-- Decrypts ciphertext-and-tag `ct`; `none` if it is shorter than a tag or the tag does not match. -/
def decrypt (key : ByteArray) (nonce aad ct : ByteArray) : Option ByteArray :=
  if ct.size < 16 then none
  else
    let k := keyWords key
    let body := ct.extract 0 (ct.size - 16)
    if ctEq (tag k nonce aad body) (ct.extract (ct.size - 16) ct.size) then some (xorStream k 1 nonce body)
    else none

end ChaChaPoly
