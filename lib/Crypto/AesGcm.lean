import Fast

/-!
# AES-128-GCM (FIPS 197, NIST SP 800-38D)

The cipher suite TLS_AES_128_GCM_SHA256, which every TLS 1.3 client must
offer (RFC 8446, section 9.1) and which many servers pick first.

**Portable form.** AES is the usual table form: one 256-entry table of
32-bit words (`te0`, the S-box combined with MixColumns; the other three
tables are its byte rotations), applied to four big-endian column words,
ten rounds. GHASH is Shoup's 4-bit method: sixteen multiples of H made once
per key, then two table steps per byte. Both tables are computed from
first principles at first use, not typed in. Table lookups depend on the
data, so this form is not constant time; for this client that is
acceptable (see `Net/Tls13.lean`: what it fetches is public and verified
by signatures), and the vector form below has no tables.

**Where the vector instructions go.** The work is split so each piece has
the shape one AVX-512 instruction sequence would replace:

- `ctrXor` makes keystream from consecutive counter blocks. With VAES,
  four counter blocks sit in one zmm register (`vpaddd` steps them),
  each round is one `vaesenc zmm, zmm, [round key broadcast to 4 lanes]`,
  the last `vaesenclast`; two or four registers in flight hide the
  latency. The intended intrinsic: `Fast.aesCtr4 (rk : Array UInt32)
  (iv : ByteArray) (ctr : UInt32) (data : ByteArray) (off : Nat)`, 64
  bytes per call, defined in `Fast` by this file's `encryptBlock`.
- `ghashBlocks` folds whole 16-byte blocks into the hash. With
  VPCLMULQDQ, four blocks are multiplied by H^4, H^3, H^2, H in one zmm
  (`vpclmulqdq` four times for Karatsuba's lo, hi and middle terms),
  XORed together, and reduced once modulo x^128 + x^7 + x^2 + x + 1 (two
  more carry-less multiplies by the reduction constant). The powers of H
  belong in `Key` next to the 4-bit table. The intended intrinsic:
  `Fast.ghash4 (hpow : ByteArray) (x : ByteArray) (data : ByteArray) (off : Nat)`.
-/

namespace AesGcm

@[inline] def xtime (x : UInt8) : UInt8 := (x <<< 1) ^^^ (if x &&& 0x80 != 0 then 0x1b else 0)

@[inline] def rotl8 (x : UInt8) (n : UInt8) : UInt8 := (x <<< n) ||| (x >>> (8 - n))

/-- The AES S-box: the inverse in GF(2^8) (by logarithms to the base 3), then the affine map. -/
def sbox : ByteArray := Id.run do
  let mut expT : Array UInt8 := Array.replicate 256 0
  let mut logT : Array Nat := Array.replicate 256 0
  let mut x : UInt8 := 1
  for i in [0:255] do
    expT := expT.set! i x
    logT := logT.set! x.toNat i
    x := x ^^^ xtime x
  let mut s := ByteArray.emptyWithCapacity 256
  for a in [0:256] do
    let inv : UInt8 := if a == 0 then 0 else expT[(255 - logT[a]!) % 255]!
    s := s.push (inv ^^^ rotl8 inv 1 ^^^ rotl8 inv 2 ^^^ rotl8 inv 3 ^^^ rotl8 inv 4 ^^^ 0x63)
  return s

/-- The round table: for each byte b, the column (2·S(b), S(b), S(b), 3·S(b)) as a big-endian word. -/
def te0 : Array UInt32 := Id.run do
  let sb := sbox
  let mut t : Array UInt32 := Array.emptyWithCapacity 256
  for i in [0:256] do
    let s := sb[i]!
    let s2 := xtime s
    let s3 := s2 ^^^ s
    t := t.push ((s2.toUInt32 <<< 24) ||| (s.toUInt32 <<< 16) ||| (s.toUInt32 <<< 8) ||| s3.toUInt32)
  return t

@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

@[inline] def sub32 (sb : ByteArray) (w : UInt32) : UInt32 :=
  (sb[(w >>> 24).toNat]!.toUInt32 <<< 24) ||| (sb[((w >>> 16) &&& 255).toNat]!.toUInt32 <<< 16) |||
    (sb[((w >>> 8) &&& 255).toNat]!.toUInt32 <<< 8) ||| sb[(w &&& 255).toNat]!.toUInt32

@[inline] def be32 (b : ByteArray) (o : Nat) : UInt32 :=
  (b[o]!.toUInt32 <<< 24) ||| (b[o + 1]!.toUInt32 <<< 16) ||| (b[o + 2]!.toUInt32 <<< 8) ||| b[o + 3]!.toUInt32

def push32be (b : ByteArray) (w : UInt32) : ByteArray :=
  (((b.push (w >>> 24).toUInt8).push (w >>> 16).toUInt8).push (w >>> 8).toUInt8).push w.toUInt8

def push64be (b : ByteArray) (w : UInt64) : ByteArray :=
  push32be (push32be b (w >>> 32).toUInt32) w.toUInt32

/-- The 44 round-key words of AES-128 (FIPS 197, section 5.2). -/
def expandKey (key : ByteArray) : Array UInt32 := Id.run do
  let sb := sbox
  let mut w : Array UInt32 := Array.emptyWithCapacity 44
  for i in [0:4] do
    w := w.push (be32 key (4 * i))
  let mut rcon : UInt8 := 1
  for i in [4:44] do
    let mut t := w[i - 1]!
    if i % 4 == 0 then
      t := sub32 sb (rotr t 24) ^^^ (rcon.toUInt32 <<< 24)
      rcon := xtime rcon
    w := w.push (w[i - 4]! ^^^ t)
  return w

/-- One AES block as four big-endian column words. -/
structure Block where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

/-- AES-128 encryption of one block. -/
def encryptBlock (rk : Array UInt32) (x : Block) : Block := Id.run do
  let t := te0
  let sb := sbox
  let mut s0 := x.a ^^^ rk[0]!
  let mut s1 := x.b ^^^ rk[1]!
  let mut s2 := x.c ^^^ rk[2]!
  let mut s3 := x.d ^^^ rk[3]!
  for r in [1:10] do
    let k := 4 * r
    let u0 := t[(s0 >>> 24).toNat]! ^^^ rotr t[((s1 >>> 16) &&& 255).toNat]! 8 ^^^
      rotr t[((s2 >>> 8) &&& 255).toNat]! 16 ^^^ rotr t[(s3 &&& 255).toNat]! 24 ^^^ rk[k]!
    let u1 := t[(s1 >>> 24).toNat]! ^^^ rotr t[((s2 >>> 16) &&& 255).toNat]! 8 ^^^
      rotr t[((s3 >>> 8) &&& 255).toNat]! 16 ^^^ rotr t[(s0 &&& 255).toNat]! 24 ^^^ rk[k + 1]!
    let u2 := t[(s2 >>> 24).toNat]! ^^^ rotr t[((s3 >>> 16) &&& 255).toNat]! 8 ^^^
      rotr t[((s0 >>> 8) &&& 255).toNat]! 16 ^^^ rotr t[(s1 &&& 255).toNat]! 24 ^^^ rk[k + 2]!
    let u3 := t[(s3 >>> 24).toNat]! ^^^ rotr t[((s0 >>> 16) &&& 255).toNat]! 8 ^^^
      rotr t[((s1 >>> 8) &&& 255).toNat]! 16 ^^^ rotr t[(s2 &&& 255).toNat]! 24 ^^^ rk[k + 3]!
    s0 := u0
    s1 := u1
    s2 := u2
    s3 := u3
  -- last round: SubBytes and ShiftRows, no MixColumns
  let f0 := (sb[(s0 >>> 24).toNat]!.toUInt32 <<< 24) ||| (sb[((s1 >>> 16) &&& 255).toNat]!.toUInt32 <<< 16) |||
    (sb[((s2 >>> 8) &&& 255).toNat]!.toUInt32 <<< 8) ||| sb[(s3 &&& 255).toNat]!.toUInt32
  let f1 := (sb[(s1 >>> 24).toNat]!.toUInt32 <<< 24) ||| (sb[((s2 >>> 16) &&& 255).toNat]!.toUInt32 <<< 16) |||
    (sb[((s3 >>> 8) &&& 255).toNat]!.toUInt32 <<< 8) ||| sb[(s0 &&& 255).toNat]!.toUInt32
  let f2 := (sb[(s2 >>> 24).toNat]!.toUInt32 <<< 24) ||| (sb[((s3 >>> 16) &&& 255).toNat]!.toUInt32 <<< 16) |||
    (sb[((s0 >>> 8) &&& 255).toNat]!.toUInt32 <<< 8) ||| sb[(s1 &&& 255).toNat]!.toUInt32
  let f3 := (sb[(s3 >>> 24).toNat]!.toUInt32 <<< 24) ||| (sb[((s0 >>> 16) &&& 255).toNat]!.toUInt32 <<< 16) |||
    (sb[((s1 >>> 8) &&& 255).toNat]!.toUInt32 <<< 8) ||| sb[(s2 &&& 255).toNat]!.toUInt32
  return ⟨f0 ^^^ rk[40]!, f1 ^^^ rk[41]!, f2 ^^^ rk[42]!, f3 ^^^ rk[43]!⟩

def blockOf (b : ByteArray) (o : Nat) : Block := ⟨be32 b o, be32 b (o + 4), be32 b (o + 8), be32 b (o + 12)⟩

def blockBytes (x : Block) : ByteArray :=
  push32be (push32be (push32be (push32be (ByteArray.emptyWithCapacity 16) x.a) x.b) x.c) x.d

@[inline] def bswap32 (w : UInt32) : UInt32 :=
  ((w &&& 0xFF) <<< 24) ||| ((w &&& 0xFF00) <<< 8) ||| ((w >>> 8) &&& (0xFF00 : UInt32)) ||| (w >>> 24)

/-- Serializes the 44 big-endian round-key words into the 176-byte layout used by `Fast.aes128*`. -/
def rkToBytes (rk : Array UInt32) : ByteArray := Id.run do
  let mut out := Fast.zeroed 176 176
  for i in [0:44] do
    out := Fast.put32 out (4 * i) (bswap32 rk[i]!).toUInt64
  return out

/-- AES-128 of one 16-byte block (for tests and FIPS 197's vector). -/
def encryptOne (key block : ByteArray) : ByteArray :=
  let rk := expandKey key
  if Fast.a64 && Fast.aes then
    Fast.aes128Block (rkToBytes rk) block 0
  else
    blockBytes (encryptBlock rk (blockOf block 0))

-- ------------------------------------------------------------------ GHASH

/-- Shoup's reduction table: the effect of the four bits shifted out at the low end. -/
def last4 : Array UInt64 := #[0x0000, 0x1c20, 0x3840, 0x2460, 0x7080, 0x6ca0, 0x48c0, 0x54e0,
  0xe100, 0xfd20, 0xd940, 0xc560, 0x9180, 0x8da0, 0xa9c0, 0xb5e0]

/-- An expanded key: AES round keys and the multiples of H = AES(0) that GHASH multiplies with. -/
structure Key where
  rk : Array UInt32
  hh : Array UInt64
  hl : Array UInt64

/-- Expands a 16-byte key. -/
def Key.init (key : ByteArray) : Key := Id.run do
  let rk := expandKey key
  let h :=
    if Fast.a64 && Fast.aes then
      blockOf (Fast.aes128Block (rkToBytes rk) (Fast.zeroed 16 16) 0) 0
    else
      encryptBlock rk ⟨0, 0, 0, 0⟩
  let mut vh : UInt64 := (h.a.toUInt64 <<< 32) ||| h.b.toUInt64
  let mut vl : UInt64 := (h.c.toUInt64 <<< 32) ||| h.d.toUInt64
  let mut hh : Array UInt64 := Array.replicate 16 0
  let mut hl : Array UInt64 := Array.replicate 16 0
  hh := hh.set! 8 vh
  hl := hl.set! 8 vl
  -- entries 4, 2, 1: H times x, x^2, x^3 (in GCM's reflected bit order, a shift right)
  let mut i := 4
  while i > 0 do
    let t := (vl &&& 1) * 0xe100000000000000
    vl := (vh <<< 63) ||| (vl >>> 1)
    vh := (vh >>> 1) ^^^ t
    hh := hh.set! i vh
    hl := hl.set! i vl
    i := i / 2
  -- the rest by linearity
  let mut j := 2
  while j <= 8 do
    let bh := hh[j]!
    let bl := hl[j]!
    for k in [1:j] do
      hh := hh.set! (j + k) (bh ^^^ hh[k]!)
      hl := hl.set! (j + k) (bl ^^^ hl[k]!)
    j := j * 2
  return ⟨rk, hh, hl⟩

/-- A 128-bit GHASH value: the first eight bytes (big-endian) and the last eight. -/
structure G where
  hi : UInt64
  lo : UInt64

@[inline] def byteOf (x : G) (i : Nat) : UInt64 :=
  if i < 8 then (x.hi >>> (56 - 8 * i).toUInt64) &&& 255 else (x.lo >>> (120 - 8 * i).toUInt64) &&& 255

/-- `x` times H in GF(2^128). -/
def mulH (k : Key) (x : G) : G := Id.run do
  let l15 := (byteOf x 15 &&& 15).toNat
  let mut zh := k.hh[l15]!
  let mut zl := k.hl[l15]!
  for j in [0:16] do
    let i := 15 - j
    let byte := byteOf x i
    let lo := (byte &&& 15).toNat
    let hi := (byte >>> 4).toNat
    if i != 15 then
      let rem := (zl &&& 15).toNat
      zl := (zh <<< 60) ||| (zl >>> 4)
      zh := (zh >>> 4) ^^^ (last4[rem]! <<< 48)
      zh := zh ^^^ k.hh[lo]!
      zl := zl ^^^ k.hl[lo]!
    let rem := (zl &&& 15).toNat
    zl := (zh <<< 60) ||| (zl >>> 4)
    zh := (zh >>> 4) ^^^ (last4[rem]! <<< 48)
    zh := zh ^^^ k.hh[hi]!
    zl := zl ^^^ k.hl[hi]!
  return ⟨zh, zl⟩

@[inline] def be64At (b : ByteArray) (o n : Nat) : UInt64 := Id.run do
  -- the 8 bytes at `o`, with bytes at or past `n` counting as zero
  let mut v : UInt64 := 0
  for i in [0:8] do
    let p := o + i
    v := (v <<< 8) ||| (if p < n then b[p]!.toUInt64 else 0)
  return v

def gToBytes (x : G) : ByteArray :=
  push64be (push64be (ByteArray.emptyWithCapacity 16) x.hi) x.lo

def gOfBytes (b : ByteArray) : G :=
  ⟨be64At b 0 b.size, be64At b 8 b.size⟩

/-- Hardware GHASH over `data` (zero-padding any trailing partial block) into 16-byte state `x16`. -/
def ghashBytesFast (h16 x16 data : ByteArray) : ByteArray := Id.run do
  let n := data.size
  let full := n / 16
  let rem := n % 16
  let mut x := x16
  if full > 0 then
    x := Fast.ghashBlocks h16 x data 0 full
  if rem > 0 then
    let base := full * 16
    let mut pad := Fast.zeroed 16 16
    for i in [0:rem] do
      pad := pad.set! i data[base + i]!
    x := Fast.ghashBlocks h16 x pad 0 1
  return x

/-- Portable table-driven GHASH over `data`, zero-padding the last block to 16 bytes. -/
def ghashBlocksSoft (k : Key) (x : G) (data : ByteArray) : G := Id.run do
  let n := data.size
  let mut y := x
  let mut off := 0
  while off < n do
    y := mulH k ⟨y.hi ^^^ be64At data off n, y.lo ^^^ be64At data (off + 8) n⟩
    off := off + 16
  return y

/-- Folds `data` into the GHASH state, zero-padding the last block to 16 bytes. -/
def ghashBlocks (k : Key) (x : G) (data : ByteArray) : G :=
  if Fast.a64 && Fast.pmull then
    let h16 := gToBytes ⟨k.hh[8]!, k.hl[8]!⟩
    gOfBytes (ghashBytesFast h16 (gToBytes x) data)
  else
    ghashBlocksSoft k x data

/-- Portable AES-128-CTR XOR over `data` with counter blocks `iv ‖ ctr`, `iv ‖ ctr + 1`, ... -/
def ctrXorSoft (rk : Array UInt32) (iv : ByteArray) (ctr : UInt32) (data : ByteArray) : ByteArray := Id.run do
  let n := data.size
  let w0 := be32 iv 0
  let w1 := be32 iv 4
  let w2 := be32 iv 8
  let mut out := ByteArray.emptyWithCapacity n
  let mut c := ctr
  let mut off := 0
  while off < n do
    let ks := blockBytes (encryptBlock rk ⟨w0, w1, w2, c⟩)
    let take := if n - off < 16 then n - off else 16
    for i in [0:take] do
      out := out.push (data[off + i]! ^^^ ks[i]!)
    off := off + take
    c := c + 1
  return out

/-- Hardware AES-128-CTR XOR using 176-byte round keys `rk176`. -/
def ctrXorFast (rk176 : ByteArray) (iv : ByteArray) (ctr : UInt32) (data : ByteArray) : ByteArray :=
  Fast.aes128Ctr rk176 iv ctr data

/-- `data` XORed with the keystream of counter blocks `iv ‖ ctr`, `iv ‖ ctr + 1`, ... (`iv` 12 bytes). -/
def ctrXor (rk : Array UInt32) (iv : ByteArray) (ctr : UInt32) (data : ByteArray) : ByteArray :=
  if Fast.a64 && Fast.aes then
    Fast.aes128Ctr (rkToBytes rk) iv ctr data
  else
    ctrXorSoft rk iv ctr data

/-- Portable software GCM tag over `aad` and `ct`. -/
def tagSoft (k : Key) (iv aad ct : ByteArray) : ByteArray :=
  let g0 := ghashBlocksSoft k ⟨0, 0⟩ aad
  let g1 := ghashBlocksSoft k g0 ct
  let g2 := mulH k ⟨g1.hi ^^^ (aad.size.toUInt64 * 8), g1.lo ^^^ (ct.size.toUInt64 * 8)⟩
  let s := push64be (push64be (ByteArray.emptyWithCapacity 16) g2.hi) g2.lo
  ctrXorSoft k.rk iv 1 s

def tagWithRk (k : Key) (rk176 : ByteArray) (iv aad ct : ByteArray) : ByteArray :=
  let s :=
    if Fast.a64 && Fast.pmull then
      let h16 := gToBytes ⟨k.hh[8]!, k.hl[8]!⟩
      let x0 := ghashBytesFast h16 (Fast.zeroed 16 16) aad
      let x1 := ghashBytesFast h16 x0 ct
      let lenBlk := push64be (push64be (ByteArray.emptyWithCapacity 16) (aad.size.toUInt64 * 8)) (ct.size.toUInt64 * 8)
      Fast.ghashBlocks h16 x1 lenBlk 0 1
    else
      let g0 := ghashBlocksSoft k ⟨0, 0⟩ aad
      let g1 := ghashBlocksSoft k g0 ct
      let g2 := mulH k ⟨g1.hi ^^^ (aad.size.toUInt64 * 8), g1.lo ^^^ (ct.size.toUInt64 * 8)⟩
      push64be (push64be (ByteArray.emptyWithCapacity 16) g2.hi) g2.lo
  if Fast.a64 && Fast.aes then
    ctrXorFast rk176 iv 1 s
  else
    ctrXorSoft k.rk iv 1 s

/-- The tag over `aad` and the ciphertext `ct` for the 12-byte `iv`. -/
def tag (k : Key) (iv aad ct : ByteArray) : ByteArray :=
  if Fast.a64 && (Fast.aes || Fast.pmull) then
    let rk176 := if Fast.aes then rkToBytes k.rk else ByteArray.empty
    tagWithRk k rk176 iv aad ct
  else
    tagSoft k iv aad ct

/-- Portable software AES-128-GCM encryption (for benchmarks and non-HW fallback). -/
def encryptSoft (k : Key) (iv aad pt : ByteArray) : ByteArray :=
  let ct := ctrXorSoft k.rk iv 2 pt
  ct ++ tagSoft k iv aad ct

/-- Encrypts `pt` with a 12-byte `iv`: the ciphertext followed by the 16-byte tag. -/
def encrypt (k : Key) (iv aad pt : ByteArray) : ByteArray :=
  if Fast.a64 && (Fast.aes || Fast.pmull) then
    let rk176 := if Fast.aes then rkToBytes k.rk else ByteArray.empty
    let ct := if Fast.aes then ctrXorFast rk176 iv 2 pt else ctrXorSoft k.rk iv 2 pt
    ct ++ tagWithRk k rk176 iv aad ct
  else
    encryptSoft k iv aad pt

/-- Portable software AES-128-GCM decryption. -/
def decryptSoft (k : Key) (iv aad ct : ByteArray) : Option ByteArray := Id.run do
  if ct.size < 16 then
    return none
  let body := ct.extract 0 (ct.size - 16)
  let want := tagSoft k iv aad body
  let mut acc : UInt8 := 0
  for i in [0:16] do
    acc := acc ||| (want[i]! ^^^ ct[ct.size - 16 + i]!)
  if acc != 0 then
    return none
  return some (ctrXorSoft k.rk iv 2 body)

/-- Decrypts ciphertext-and-tag `ct`; `none` if it is shorter than a tag or the tag does not match. -/
def decrypt (k : Key) (iv aad ct : ByteArray) : Option ByteArray := Id.run do
  if ct.size < 16 then
    return none
  let body := ct.extract 0 (ct.size - 16)
  if Fast.a64 && (Fast.aes || Fast.pmull) then
    let rk176 := if Fast.aes then rkToBytes k.rk else ByteArray.empty
    let want := tagWithRk k rk176 iv aad body
    let mut acc : UInt8 := 0
    for i in [0:16] do
      acc := acc ||| (want[i]! ^^^ ct[ct.size - 16 + i]!)
    if acc != 0 then
      return none
    return some (if Fast.aes then ctrXorFast rk176 iv 2 body else ctrXorSoft k.rk iv 2 body)
  else
    let want := tagSoft k iv aad body
    let mut acc : UInt8 := 0
    for i in [0:16] do
      acc := acc ||| (want[i]! ^^^ ct[ct.size - 16 + i]!)
    if acc != 0 then
      return none
    return some (ctrXorSoft k.rk iv 2 body)

end AesGcm
