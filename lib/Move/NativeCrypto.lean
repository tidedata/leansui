import Fast
import Encoding.Hex
import Crypto.Keccak
import Crypto.Sha256
import Crypto.Sha512
import Crypto.Mont
import Crypto.Ed25519
import Crypto.Ed25519Zip215
import Crypto.Ecdsa
import Crypto.Ecmh
import Crypto.Bls12381
import Crypto.Groth16
import Crypto.ZkLogin

/-!
# Sui Move Cryptographic Native Primitives

Provides all cryptographic primitives required by `0x2::*` Sui Move natives on top of
the verified `lib/Crypto/*` modules:
* HMAC-SHA3-256 (`0x2::hmac::hmac_sha3_256`)
* ECDSA secp256k1 & secp256r1 verify, ecrecover (including v142 `secp256r1_ecrecover_checks_x_below_p`),
  and secp256k1 pubkey decompression
* BLS12-381 scalar field `Fr`, `hashToG2`, `min_pk_verify`, `min_sig_verify`, full `group_ops`
  (Scalar, G1, G2, GT, Uncompressed G1: validate, add, sub, mul, div, hash_to, msm, pairing,
  convert, sum), and Groth16 over BLS12-381 (`prepare`, `verify`)
* Ristretto255 `group_ops` (Scalar, Point: validate, add, sub, mul, div) and ECVRF (`ecvrf_verify`)
-/

namespace Move
namespace NativeCrypto

-- ============================================================================
-- HMAC-SHA3-256 (rate = 136 bytes)
-- ============================================================================

def hmacSha3_256 (key msg : ByteArray) : ByteArray := Id.run do
  let block : Nat := 136
  let k0 := if key.size > block then Keccak.sha3_256 key else key
  let mut ipad := ByteArray.emptyWithCapacity (block + msg.size)
  let mut opad := ByteArray.emptyWithCapacity (block + 32)
  for i in [0:block] do
    let kb : UInt8 := if i < k0.size then k0[i]! else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5c)
  ipad := ipad ++ msg
  let inner := Keccak.sha3_256 ipad
  opad := opad ++ inner
  return Keccak.sha3_256 opad

-- ============================================================================
-- ECDSA secp256k1 & secp256r1
-- ============================================================================

/-- `ecdsa_k1::decompress_pubkey`: 33B compressed (or 65B valid SEC1) -> 65B `0x04 || x || y`. -/
def k1DecompressPubkey (pk : ByteArray) : Option ByteArray :=
  match Ecdsa.K1.parse pk with
  | none => none
  | some pt =>
    let (x, y) := Ecdsa.K1.affine pt
    let out := (ByteArray.emptyWithCapacity 65).push 0x04
    some (out ++ Mont.toBytes x true ++ Mont.toBytes y true)

def k1Verify (sig pk msg : ByteArray) (keccak : Bool) : Bool :=
  Ecdsa.K1.verifyDigest pk (Ecdsa.digest keccak msg) sig == Ecdsa.ok

/-- Returns `(status, pk)`: `status = 0` ok, `1` sig error (abort 1), `2` recover error (abort 0). -/
def k1Recover (sig msg : ByteArray) (keccak : Bool) : Nat × ByteArray :=
  let (code, pk) := Ecdsa.K1.recover msg sig keccak
  if code == Ecdsa.ok then (0, pk)
  else if code == Ecdsa.sigInvalidInput || code == Ecdsa.sigInputLengthWrong then (1, ByteArray.empty)
  else (2, ByteArray.empty)

def r1Verify (sig pk msg : ByteArray) (keccak : Bool) : Bool :=
  Ecdsa.R1.verifyDigest pk (Ecdsa.digest keccak msg) sig == Ecdsa.ok

/-- `secp256r1_ecrecover` with v142 `strictXBelowP` (`secp256r1_ecrecover_checks_x_below_p`).
Returns `(status, pk)`: `0` ok, `1` sig error (abort 1), `2` recover error (abort 0). -/
def r1Recover (sig msg : ByteArray) (keccak strictXBelowP : Bool) : Nat × ByteArray := Id.run do
  if sig.size != 65 then return (1, ByteArray.empty)
  let rid := sig[64]!.toNat
  if rid > 3 then return (1, ByteArray.empty)
  let r := Ecdsa.be sig 0
  let s := Ecdsa.be sig 32
  if Mont.isZero r || Mont.isZero s || Mont.atLeast r Ecdsa.R1.n || Mont.atLeast s Ecdsa.R1.n then
    return (1, ByteArray.empty)
  let mut x := r
  if rid &&& 2 != 0 then
    let (sum, carry) := Ecdsa.add256 r Ecdsa.R1.n
    if strictXBelowP && carry then
      return (2, ByteArray.empty)
    x := sum
  if Mont.atLeast x Ecdsa.R1.p then
    return (2, ByteArray.empty)
  match Ecdsa.R1.fromX x (rid &&& 1 != 0) with
  | none => return (2, ByteArray.empty)
  | some bigR =>
    let z := Ecdsa.R1.modN (Ecdsa.be (Ecdsa.digest keccak msg) 0)
    let rInv := Ecdsa.R1.invN r
    let ua := Ecdsa.R1.mulN z rInv
    let ub := Ecdsa.R1.mulN s rInv
    let negUa := Mont.subMod Ecdsa.R1.n Mont.zero ua
    let q := P256.combine negUa P256.generator ub bigR
    if Mont.isZero q.z then
      return (2, ByteArray.empty)
    return (0, Ecdsa.R1.compressed q)

-- ============================================================================
-- BLS12-381 Scalar Field `Fr` (mod r)
-- ============================================================================

/-- BLS12-381 subgroup order `r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`. -/
def blsFrMod : Mont.Num :=
  #[0x00000001, 0xFFFFFFFF, 0xFFFE5BFE, 0x53BDA402, 0x09A1D805, 0x3339D808, 0x299D7D48, 0x73EDA753]

def blsFrField : Mont.Field := Mont.Field.make blsFrMod

/-- Parse 32 BE bytes strictly `< r` (returns ordinary `Mont.Num`). -/
def blsFrFromBeStrict (b : ByteArray) : Option Mont.Num :=
  if b.size != 32 then none
  else
    let v := Mont.ofBytes b 0 true
    if Mont.atLeast v blsFrMod then none else some v

/-- Parse 32 BE bytes reduced mod `r` (`blst_fr_from_scalar` / `from_trusted_byte_array`). -/
def blsFrFromBeReduce (b : ByteArray) : Option Mont.Num := Id.run do
  if b.size != 32 then return none
  let mut v := Mont.ofBytes b 0 true
  -- 2^256 < 3 * r, so at most 2 subtractions
  while Mont.atLeast v blsFrMod do
    v := Mont.subRaw v blsFrMod
  return some v

def blsFrToBe (x : Mont.Num) : ByteArray := Mont.toBytes x true

def blsFrAdd (a b : Mont.Num) : Mont.Num := Mont.addMod blsFrMod a b
def blsFrSub (a b : Mont.Num) : Mont.Num := Mont.subMod blsFrMod a b
def blsFrMul (a b : Mont.Num) : Mont.Num :=
  blsFrField.leave (Mont.mul blsFrField (blsFrField.enter a) (blsFrField.enter b))
def blsFrInv (a : Mont.Num) : Option Mont.Num :=
  if Mont.isZero a then none
  else some (blsFrField.leave (Mont.inv blsFrField (blsFrField.enter a)))

/-- Convert 8x32-bit `Mont.Num` to 4x64-bit little-endian words for `Bls.G1.scale` / `Bls.G2.scale`. -/
def numToWords4 (x : Mont.Num) : Array UInt64 :=
  #[x[0]! ||| (x[1]! <<< 32), x[2]! ||| (x[3]! <<< 32),
    x[4]! ||| (x[5]! <<< 32), x[6]! ||| (x[7]! <<< 32)]

-- ============================================================================
-- BLS12-381 Additional Encodings, `hashToG2`, `minPkVerify`, and `group_ops`
-- ============================================================================

def blsG1Serialize (a : Bls.G1A) : ByteArray :=
  if Bls.G1A.isInf a then (Fast.zeroed 96 96).set! 0 0x40
  else Bls.Fp.toBytes a.x ++ Bls.Fp.toBytes a.y

def blsG2Compress (a : Bls.G2A) : ByteArray :=
  if Bls.G2A.isInf a then (Fast.zeroed 96 96).set! 0 0xC0
  else
    let out := Bls.Fp.toBytes a.x.c1 ++ Bls.Fp.toBytes a.x.c0
    let flags : UInt8 := if Bls.Fp2.isLexLargest a.y then 0xA0 else 0x80
    out.set! 0 (out[0]! ||| flags)

def blsFp12FromBytes (b : ByteArray) : Option Bls.Fp12 := Id.run do
  if b.size != 576 then return none
  let mut ps : Array Bls.Fp2 := Array.emptyWithCapacity 6
  for i in [0:6] do
    match Bls.Fp.ofBytes b (i * 96), Bls.Fp.ofBytes b (i * 96 + 48) with
    | some c0, some c1 => ps := ps.push ⟨c0, c1⟩
    | _, _ => return none
  return some ⟨⟨ps[0]!, ps[2]!, ps[4]!⟩, ⟨ps[1]!, ps[3]!, ps[5]!⟩⟩

/-- `x^k` in `Fp12` for ordinary scalar `k : Mont.Num`. -/
def blsGtPow (x : Bls.Fp12) (k : Mont.Num) : Bls.Fp12 := Id.run do
  if Mont.isZero k then return Bls.Fp12.one
  let ws := numToWords4 k
  let mut acc := Bls.Fp12.one
  let mut started := false
  let mut i : Nat := 256
  while i > 0 do
    i := i - 1
    if started then acc := Bls.Fp12.sqr acc
    if (ws[i / 64]! >>> (i % 64).toUInt64) &&& 1 == 1 then
      acc := if started then Bls.Fp12.mul acc x else x
      started := true
  return acc

-- ---- Hash to G2 (RFC 9380 BLS12381G2_XMD:SHA-256_SSWU_RO_) ----

private def fpHex (s : String) : Bls.Fp :=
  match Bls.Fp.ofBytes (Hex.decode s) 0 with
  | some x => x
  | none => Bls.Fp.zero

private def fp2Hex (s0 s1 : String) : Bls.Fp2 :=
  ⟨fpHex s0, fpHex s1⟩

private def sswu2A : Bls.Fp2 := ⟨Bls.Fp.zero, Bls.Fp.ofNat 240⟩
private def sswu2B : Bls.Fp2 := ⟨Bls.Fp.ofNat 1012, Bls.Fp.ofNat 1012⟩
private def sswu2Z : Bls.Fp2 :=
  fp2Hex "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaa9"
         "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa"

private def iso2XNum : Array Bls.Fp2 := #[
  fp2Hex "05c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6"
         "05c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6",
  fp2Hex "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
         "11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71a",
  fp2Hex "11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71e"
         "08ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38d",
  fp2Hex "171d6541fa38ccfaed6dea691f5fb614cb14b4e7f4e810aa22d6108f142b85757098e38d0f671c7188e2aaaaaaaa5ed1"
         "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
]

private def iso2XDen : Array Bls.Fp2 := #[
  fp2Hex "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
         "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa63",
  fp2Hex "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c"
         "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa9f"
]

private def iso2YNum : Array Bls.Fp2 := #[
  fp2Hex "1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706"
         "1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706",
  fp2Hex "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
         "05c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97be",
  fp2Hex "11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71c"
         "08ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38f",
  fp2Hex "124c9ad43b6cf79bfbf7043de3811ad0761b0f37a1e26286b0e977c69aa274524e79097a56dc4bd9e1b371c71c718b10"
         "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
]

private def iso2YDen : Array Bls.Fp2 := #[
  fp2Hex "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb"
         "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb",
  fp2Hex "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
         "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa9d3",
  fp2Hex "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012"
         "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa99"
]

private def polyAffineFp2 (ks : Array Bls.Fp2) (x : Bls.Fp2) (monic : Bool) : Bls.Fp2 := Id.run do
  let mut acc := if monic then Bls.Fp2.one else Bls.Fp2.zero
  let mut i := ks.size
  while i > 0 do
    i := i - 1
    acc := Bls.Fp2.add (Bls.Fp2.mul acc x) ks[i]!
  return acc

private def sswuG2 (u : Bls.Fp2) : Bls.G2A :=
  let zu2 := Bls.Fp2.mul sswu2Z (Bls.Fp2.sqr u)
  let tv := Bls.Fp2.add (Bls.Fp2.sqr zu2) zu2
  let x1 :=
    if Bls.Fp2.isZero tv then Bls.Fp2.mul sswu2B (Bls.Fp2.invert (Bls.Fp2.mul sswu2Z sswu2A))
    else Bls.Fp2.mul (Bls.Fp2.mul (Bls.Fp2.neg sswu2B) (Bls.Fp2.invert sswu2A)) (Bls.Fp2.add Bls.Fp2.one (Bls.Fp2.invert tv))
  let gx1 := Bls.Fp2.add (Bls.Fp2.mul (Bls.Fp2.add (Bls.Fp2.sqr x1) sswu2A) x1) sswu2B
  match Bls.Fp2.sqrt gx1 with
  | some s =>
    let y := if Bls.Fp2.sgn0 u != Bls.Fp2.sgn0 s then Bls.Fp2.neg s else s
    ⟨x1, y⟩
  | none =>
    let x2 := Bls.Fp2.mul zu2 x1
    let gx2 := Bls.Fp2.add (Bls.Fp2.mul (Bls.Fp2.add (Bls.Fp2.sqr x2) sswu2A) x2) sswu2B
    let s := match Bls.Fp2.sqrt gx2 with | some r => r | none => Bls.Fp2.zero
    let y := if Bls.Fp2.sgn0 u != Bls.Fp2.sgn0 s then Bls.Fp2.neg s else s
    ⟨x2, y⟩

private def isoMapG2 (p : Bls.G2A) : Bls.G2A :=
  let xn := polyAffineFp2 iso2XNum p.x false
  let xd := polyAffineFp2 iso2XDen p.x true
  let yn := polyAffineFp2 iso2YNum p.x false
  let yd := polyAffineFp2 iso2YDen p.x true
  if Bls.Fp2.isZero xd || Bls.Fp2.isZero yd then Bls.G2A.infinity
  else ⟨Bls.Fp2.mul xn (Bls.Fp2.invert xd), Bls.Fp2.mul (Bls.Fp2.mul p.y yn) (Bls.Fp2.invert yd)⟩

private def clearCofactorG2 (p : Bls.G2) : Bls.G2 :=
  let out0 := Bls.G2.psi (Bls.G2.psi (Bls.G2.dbl p))
  let t0 := Bls.G2.neg p
  let t1 := Bls.G2.psi t0
  let out1 := Bls.G2.add (Bls.G2.add out0 t0) t1
  let t2 := Bls.G2.add (Bls.G2.add (Bls.G2.timesMinusZ p) p) t1
  let t3 := Bls.G2.timesMinusZ t2
  Bls.G2.add out1 t3

def blsHashToG2 (msg dst : ByteArray) : Bls.G2 :=
  let buf := Bls.expandMessageXmd msg dst 256
  let u0 : Bls.Fp2 := ⟨Bls.fpFrom64 buf 0, Bls.fpFrom64 buf 64⟩
  let u1 : Bls.Fp2 := ⟨Bls.fpFrom64 buf 128, Bls.fpFrom64 buf 192⟩
  let p0 := Bls.G2.ofAffine (isoMapG2 (sswuG2 u0))
  let p1 := Bls.G2.ofAffine (isoMapG2 (sswuG2 u1))
  clearCofactorG2 (Bls.G2.add p0 p1)

def blsMinPkDst : ByteArray := "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_NUL_".toUTF8

def blsMinSigVerify (sigBytes pkBytes msg : ByteArray) : Bool :=
  match Bls.signatureOfBytes sigBytes, Bls.publicKeyOfBytes pkBytes with
  | some s, some pk =>
    if !(Bls.publicKeyValid pk) then false
    else Bls.coreVerify pk msg s
  | _, _ => false

def blsMinPkVerify (sigBytes pkBytes msg : ByteArray) : Bool :=
  match Bls.g2FromBytes sigBytes, Bls.g1FromBytes pkBytes with
  | some s, some pk =>
    if Bls.G1A.isInf pk || !(Bls.G1.inGroup (Bls.G1.ofAffine pk)) then false
    else if !(Bls.G2A.isInf s) && !(Bls.G2.inGroup (Bls.G2.ofAffine s)) then false
    else
      let h := Bls.G2.toAffine (blsHashToG2 msg blsMinPkDst)
      Bls.pairingCheck #[pk, Bls.G1A.neg Bls.G1A.generator] #[h, s]
  | _, _ => false

-- ---- BLS12-381 `group_ops` ----

private def g1Trusted (b : ByteArray) : Option Bls.G1 :=
  if b.size != 48 then none
  else
    match Bls.g1Uncompress b 0 with
    | some a => some (Bls.G1.ofAffine a)
    | none => none

private def g2Trusted (b : ByteArray) : Option Bls.G2 :=
  if b.size != 96 then none
  else
    match Bls.g2Uncompress b 0 with
    | some a => some (Bls.G2.ofAffine a)
    | none => none

def blsGroupValidate (g : UInt8) (b : ByteArray) : Bool :=
  if g == 0 then (blsFrFromBeStrict b).isSome
  else if g == 1 then
    match g1Trusted b with | some p => Bls.G1.inGroup p | none => false
  else if g == 2 then
    match g2Trusted b with | some p => Bls.G2.inGroup p | none => false
  else false

def blsGroupAdd (g : UInt8) (a b : ByteArray) : Option ByteArray :=
  if g == 0 then
    match blsFrFromBeReduce a, blsFrFromBeReduce b with
    | some x, some y => some (blsFrToBe (blsFrAdd x y))
    | _, _ => none
  else if g == 1 then
    match g1Trusted a, g1Trusted b with
    | some p, some q => some (Bls.g1Compress (Bls.G1.toAffine (Bls.G1.add p q)))
    | _, _ => none
  else if g == 2 then
    match g2Trusted a, g2Trusted b with
    | some p, some q => some (blsG2Compress (Bls.G2.toAffine (Bls.G2.add p q)))
    | _, _ => none
  else if g == 3 then
    match blsFp12FromBytes a, blsFp12FromBytes b with
    | some x, some y => some (Bls.Fp12.toBytes (Bls.Fp12.mul x y))
    | _, _ => none
  else none

def blsGroupSub (g : UInt8) (a b : ByteArray) : Option ByteArray :=
  if g == 0 then
    match blsFrFromBeReduce a, blsFrFromBeReduce b with
    | some x, some y => some (blsFrToBe (blsFrSub x y))
    | _, _ => none
  else if g == 1 then
    match g1Trusted a, g1Trusted b with
    | some p, some q => some (Bls.g1Compress (Bls.G1.toAffine (Bls.G1.add p (Bls.G1.neg q))))
    | _, _ => none
  else if g == 2 then
    match g2Trusted a, g2Trusted b with
    | some p, some q => some (blsG2Compress (Bls.G2.toAffine (Bls.G2.add p (Bls.G2.neg q))))
    | _, _ => none
  else if g == 3 then
    match blsFp12FromBytes a, blsFp12FromBytes b with
    | some x, some y => some (Bls.Fp12.toBytes (Bls.Fp12.mul x (Bls.Fp12.invert y)))
    | _, _ => none
  else none

def blsGroupMul (g : UInt8) (a b : ByteArray) : Option ByteArray :=
  if g == 0 then
    match blsFrFromBeReduce b, blsFrFromBeReduce a with
    | some x, some y => some (blsFrToBe (blsFrMul x y))
    | _, _ => none
  else if g == 1 then
    match blsFrFromBeReduce a, g1Trusted b with
    | some k, some p =>
      let res := if Mont.isZero k then Bls.G1.infinity else Bls.G1.scale p (numToWords4 k)
      some (Bls.g1Compress (Bls.G1.toAffine res))
    | _, _ => none
  else if g == 2 then
    match blsFrFromBeReduce a, g2Trusted b with
    | some k, some p =>
      let res := if Mont.isZero k then Bls.G2.infinity else Bls.G2.scale p (numToWords4 k)
      some (blsG2Compress (Bls.G2.toAffine res))
    | _, _ => none
  else if g == 3 then
    match blsFrFromBeReduce a, blsFp12FromBytes b with
    | some k, some x => some (Bls.Fp12.toBytes (blsGtPow x k))
    | _, _ => none
  else none

def blsGroupDiv (g : UInt8) (a b : ByteArray) : Option ByteArray :=
  if g == 0 then
    match blsFrFromBeReduce a, blsFrFromBeReduce b with
    | some k, some x =>
      match blsFrInv k with
      | some ki => some (blsFrToBe (blsFrMul x ki))
      | none => none
    | _, _ => none
  else if g == 1 then
    match blsFrFromBeReduce a, g1Trusted b with
    | some k, some p =>
      match blsFrInv k with
      | some ki => some (Bls.g1Compress (Bls.G1.toAffine (Bls.G1.scale p (numToWords4 ki))))
      | none => none
    | _, _ => none
  else if g == 2 then
    match blsFrFromBeReduce a, g2Trusted b with
    | some k, some p =>
      match blsFrInv k with
      | some ki => some (blsG2Compress (Bls.G2.toAffine (Bls.G2.scale p (numToWords4 ki))))
      | none => none
    | _, _ => none
  else if g == 3 then
    match blsFrFromBeReduce a, blsFp12FromBytes b with
    | some k, some x =>
      match blsFrInv k with
      | some ki => some (Bls.Fp12.toBytes (blsGtPow x ki))
      | none => none
    | _, _ => none
  else none

def blsGroupHashTo (g : UInt8) (msg : ByteArray) : Option ByteArray :=
  if msg.size == 0 then none
  else if g == 1 then some (Bls.g1Compress (Bls.G1.toAffine (Bls.hashToG1 msg Bls.minSigDst)))
  else if g == 2 then some (blsG2Compress (Bls.G2.toAffine (blsHashToG2 msg blsMinPkDst)))
  else none

inductive BlsMsmInputs where
  | g1 (scalars : Array Mont.Num) (points : Array Bls.G1)
  | g2 (scalars : Array Mont.Num) (points : Array Bls.G2)

def blsGroupMsmDecode (g : UInt8) (scalars points : ByteArray) : Option BlsMsmInputs := Id.run do
  let plen : Nat := if g == 1 then 48 else if g == 2 then 96 else 0
  if plen == 0 || points.size == 0 || scalars.size == 0 ||
     scalars.size % 32 != 0 || points.size % plen != 0 ||
     points.size / plen != scalars.size / 32 then
    return none
  let n := scalars.size / 32
  let mut ks : Array Mont.Num := Array.emptyWithCapacity n
  for i in [0:n] do
    match blsFrFromBeReduce (scalars.extract (32 * i) (32 * i + 32)) with
    | none => return none
    | some k => ks := ks.push k
  if g == 1 then
    let mut pts : Array Bls.G1 := Array.emptyWithCapacity n
    for i in [0:n] do
      match g1Trusted (points.extract (48 * i) (48 * i + 48)) with
      | none => return none
      | some p => pts := pts.push p
    return some (.g1 ks pts)
  else
    let mut pts : Array Bls.G2 := Array.emptyWithCapacity n
    for i in [0:n] do
      match g2Trusted (points.extract (96 * i) (96 * i + 96)) with
      | none => return none
      | some p => pts := pts.push p
    return some (.g2 ks pts)

def blsGroupMsmEval (inp : BlsMsmInputs) : ByteArray := Id.run do
  match inp with
  | .g1 ks pts =>
    let mut acc := Bls.G1.infinity
    for i in [0:ks.size] do
      let k := ks[i]!
      if !(Mont.isZero k) then
        acc := Bls.G1.add acc (Bls.G1.scale pts[i]! (numToWords4 k))
    return Bls.g1Compress (Bls.G1.toAffine acc)
  | .g2 ks pts =>
    let mut acc := Bls.G2.infinity
    for i in [0:ks.size] do
      let k := ks[i]!
      if !(Mont.isZero k) then
        acc := Bls.G2.add acc (Bls.G2.scale pts[i]! (numToWords4 k))
    return blsG2Compress (Bls.G2.toAffine acc)

def blsGroupMsm (g : UInt8) (scalars points : ByteArray) : Option ByteArray :=
  match blsGroupMsmDecode g scalars points with
  | none => none
  | some inp => some (blsGroupMsmEval inp)

def blsGroupPairing (g : UInt8) (a b : ByteArray) : Option ByteArray :=
  if g != 1 then none
  else
    match g1Trusted a, g2Trusted b with
    | some p, some q => some (Bls.Fp12.toBytes (Bls.pairing (Bls.G1.toAffine p) (Bls.G2.toAffine q)))
    | _, _ => none

def blsGroupConvert (fromG toG : UInt8) (e : ByteArray) : Option ByteArray :=
  if fromG == 4 && toG == 1 then
    if e.size != 96 then none
    else if (e[0]! &&& 0x20) != 0 || (e[0]! &&& 0x80) != 0 then none
    else
      match Bls.g1Deserialize e 0 with
      | none => none
      | some a =>
        let p := Bls.G1.ofAffine a
        if !(Bls.G1.inGroup p) then none
        else some (Bls.g1Compress a)
  else if fromG == 1 && toG == 4 then
    match g1Trusted e with
    | none => none
    | some p => some (blsG1Serialize (Bls.G1.toAffine p))
  else none

def blsGroupSum (g : UInt8) (terms : Array ByteArray) : Option ByteArray := Id.run do
  if g != 4 then return none
  for i in [0:terms.size] do
    if terms[i]!.size != 96 then return none
  let mut acc := Bls.G1.infinity
  for i in [0:terms.size] do
    match Bls.g1Deserialize terms[i]! 0 with
    | none => return none
    | some a => acc := Bls.G1.addAffine acc a
  return some (blsG1Serialize (Bls.G1.toAffine acc))

-- ============================================================================
-- Groth16 over BLS12-381 (`groth16_bls.zig`)
-- ============================================================================

private def permuteGt (inp : ByteArray) (perm : Array Nat) : ByteArray := Id.run do
  let mut out := Fast.zeroed 576 576
  for fromIdx in [0:6] do
    let toIdx := perm[fromIdx]!
    for k in [0:96] do
      out := out.set! (toIdx * 96 + k) inp[fromIdx * 96 + k]!
  -- reverse each 48-byte Fp chunk
  for chunk in [0:12] do
    let base := chunk * 48
    for k in [0:24] do
      let a := out[base + k]!
      let b := out[base + 47 - k]!
      out := out.set! (base + k) b
      out := out.set! (base + 47 - k) a
  return out

private def gtToArkworks (fc : ByteArray) : ByteArray := permuteGt fc #[0, 3, 1, 4, 2, 5]
private def arkworksToGt (ark : ByteArray) : ByteArray := permuteGt ark #[0, 2, 4, 1, 3, 5]

/-- Returns `(abortCode, parts)`: `abortCode = 99` means OK (4 parts), else abort code (0 or 2). -/
def groth16BlsPrepare (vk : ByteArray) (limitInputs : Bool) : Nat × Array ByteArray := Id.run do
  let fixed : Nat := 48 + 3 * 96 + 8
  if limitInputs then
    let prefix_ : Nat := 2 * 48 + 3 * 96 + 8
    if vk.size < prefix_ || (vk.size - prefix_) % 48 != 0 then return (0, #[])
    if (vk.size - prefix_) / 48 > 8 then return (2, #[])
  if vk.size < fixed || (vk.size - fixed) % 48 != 0 then return (0, #[])
  let alpha := vk.extract 0 48
  let beta := vk.extract 48 144
  let gamma := vk.extract 144 240
  let delta := vk.extract 240 336
  if !(blsGroupValidate 1 alpha) || !(blsGroupValidate 2 beta) ||
     !(blsGroupValidate 2 gamma) || !(blsGroupValidate 2 delta) then
    return (0, #[])
  let nAbc := (Fast.le64 vk 336).toNat
  if nAbc == 0 then return (0, #[])
  let restLen := vk.size - fixed
  if restLen / 48 != nAbc then return (0, #[])
  let g1Inf := (Fast.zeroed 48 48).set! 0 0xC0
  let g2Inf := (Fast.zeroed 96 96).set! 0 0xC0
  let mut abc := ByteArray.emptyWithCapacity restLen
  for i in [0:nAbc] do
    let p := vk.extract (fixed + i * 48) (fixed + (i + 1) * 48)
    if !(blsGroupValidate 1 p) then return (0, #[])
    match blsGroupAdd 1 p g1Inf with
    | none => return (0, #[])
    | some r => abc := abc ++ r
  match blsGroupPairing 1 alpha beta, blsGroupSub 2 g2Inf gamma, blsGroupSub 2 g2Inf delta with
  | some ab, some gn, some dn =>
    return (99, #[abc, gtToArkworks ab, gn, dn])
  | _, _, _ => return (0, #[])

def groth16BlsVerify (gammaAbc alphaBeta gammaNeg deltaNeg inputs proof : ByteArray) : Bool := Id.run do
  if inputs.size % 32 != 0 then return false
  let n := inputs.size / 32
  if n > 8 then return false
  let mut beScalars := ByteArray.emptyWithCapacity (32 * n)
  for i in [0:n] do
    let mut s := ByteArray.emptyWithCapacity 32
    for j in [0:32] do
      s := s.push inputs[32 * i + 31 - j]!
    if !(blsGroupValidate 0 s) then return false
    beScalars := beScalars ++ s
  if proof.size != 192 then return false
  let a := proof.extract 0 48
  let b := proof.extract 48 144
  let cc := proof.extract 144 192
  if !(blsGroupValidate 1 a) || !(blsGroupValidate 2 b) || !(blsGroupValidate 1 cc) then
    return false
  if gammaAbc.size % 48 != 0 then return false
  let nPts := gammaAbc.size / 48
  for i in [0:nPts] do
    if !(blsGroupValidate 1 (gammaAbc.extract (i * 48) (i * 48 + 48))) then return false
  if alphaBeta.size != 576 then return false
  let abFc := arkworksToGt alphaBeta
  if !(blsGroupValidate 2 gammaNeg) || !(blsGroupValidate 2 deltaNeg) then return false
  if n + 1 != nPts then return false
  let mut prep := gammaAbc.extract 0 48
  if n > 0 then
    match blsGroupMsm 1 beScalars (gammaAbc.extract 48 gammaAbc.size) with
    | none => return false
    | some m =>
      match blsGroupAdd 1 m prep with
      | none => return false
      | some p2 => prep := p2
  match blsGroupPairing 1 a b, blsGroupPairing 1 prep gammaNeg, blsGroupPairing 1 cc deltaNeg with
  | some e1, some e2, some e3 =>
    match blsGroupAdd 3 e1 e2 with
    | none => return false
    | some a1 =>
      match blsGroupAdd 3 a1 e3 with
      | none => return false
      | some a2 => return a2.size == abFc.size && Fast.sameAt a2 0 abFc 0 a2.size
  | _, _, _ => return false

-- ============================================================================
-- Ristretto255 `group_ops` & ECVRF (`0x2::ecvrf::ecvrf_verify`)
-- ============================================================================

/-- Ed25519 subgroup order `L = 2^252 + 27742317777372353535851937790883648493`. -/
def edLMod : Mont.Num :=
  #[0x5CF5D3ED, 0x5812631A, 0xA2F79CD6, 0x14DEF9DE, 0x00000000, 0x00000000, 0x00000000, 0x10000000]

def edLField : Mont.Field := Mont.Field.make edLMod

def edScalarTrusted (b : ByteArray) : Option Mont.Num :=
  if b.size != 32 then none
  else some (Mont.ofBytes (Ed25519.scReduce b) 0 false)

def edScalarToLe (x : Mont.Num) : ByteArray := Mont.toBytes x false

def edScalarAdd (a b : Mont.Num) : Mont.Num := Mont.addMod edLMod a b
def edScalarSub (a b : Mont.Num) : Mont.Num := Mont.subMod edLMod a b
def edScalarMul (a b : Mont.Num) : Mont.Num :=
  edLField.leave (Mont.mul edLField (edLField.enter a) (edLField.enter b))
def edScalarInv (a : Mont.Num) : Option Mont.Num :=
  if Mont.isZero a then none
  else some (edLField.leave (Mont.inv edLField (edLField.enter a)))

/-- `[s]P` for a 32-byte little-endian scalar `s` and Ed25519 point `p`. -/
def edMulPoint (p : Ed25519.Point) (s : ByteArray) : Ed25519.Point := Id.run do
  let tbl := Ed25519.Point.table p
  let mut r := Ed25519.Point.identity
  for i in [0:64] do
    let j := 63 - i
    r := Ed25519.Point.dbl (Ed25519.Point.dbl (Ed25519.Point.dbl (Ed25519.Point.dbl r)))
    let ns := Ed25519.nibble s j
    if ns != 0 then
      r := Ed25519.Point.add r tbl[ns]!
  return r

def ristrettoValidate (g : UInt8) (b : ByteArray) : Bool :=
  if b.size != 32 then false
  else if g == 5 then Ed25519.scIsCanonical b
  else if g == 6 then (Ecmh.Ristretto.decode b).isSome
  else false

def ristrettoOp (g : UInt8) (op : UInt8) (a b : ByteArray) : Option ByteArray :=
  -- op: 0=add, 1=sub, 2=mul, 3=div
  if g == 5 then
    match edScalarTrusted a, edScalarTrusted b with
    | some x, some y =>
      if op == 0 then some (edScalarToLe (edScalarAdd x y))
      else if op == 1 then some (edScalarToLe (edScalarSub x y))
      else if op == 2 then some (edScalarToLe (edScalarMul y x))
      else
        match edScalarInv x with
        | some xi => some (edScalarToLe (edScalarMul y xi))
        | none => none
    | _, _ => none
  else if g == 6 then
    if op == 0 then
      match Ecmh.Ristretto.decode a, Ecmh.Ristretto.decode b with
      | some p, some q => some (Ecmh.Ristretto.encode (Ecmh.Ristretto.add p q))
      | _, _ => none
    else if op == 1 then
      match Ecmh.Ristretto.decode a, Ecmh.Ristretto.decode b with
      | some p, some q => some (Ecmh.Ristretto.encode (Ecmh.Ristretto.sub p q))
      | _, _ => none
    else if op == 2 then
      match edScalarTrusted a, Ecmh.Ristretto.decode b with
      | some k, some p => some (Ecmh.Ristretto.encode ⟨edMulPoint p.p (edScalarToLe k)⟩)
      | _, _ => none
    else
      match edScalarTrusted a, Ecmh.Ristretto.decode b with
      | some k, some p =>
        match edScalarInv k with
        | some ki => some (Ecmh.Ristretto.encode ⟨edMulPoint p.p (edScalarToLe ki)⟩)
        | none => none
      | _, _ => none
  else none

-- ---- ECVRF over Ristretto255 (`sui_vrf`) ----

private def ecvrfSuite : ByteArray := "sui_vrf".toUTF8
private def ecvrfDst : ByteArray := "ECVRF_ristretto255_XMD:SHA-512_R255MAP_RO_sui_vrf".toUTF8

private def ecvrfChallenge (p0 p1 p2 p3 p4 : ByteArray) : ByteArray :=
  let msg := ecvrfSuite ++ (ByteArray.empty.push 0x02) ++ p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ (ByteArray.empty.push 0x00)
  (Sha512.hash msg).extract 0 16

private def ecvrfOutput (gammaBytes : ByteArray) : ByteArray :=
  Sha512.hash (ecvrfSuite ++ (ByteArray.empty.push 0x03) ++ gammaBytes ++ (ByteArray.empty.push 0x00))

/-- Returns: `0` valid, `1` invalid, `2` err_hash (abort 1), `3` err_pk (abort 2), `4` err_proof (abort 3). -/
def ecvrfVerifyNative (hashBytes alpha pkBytes proof : ByteArray) : Nat := Id.run do
  if hashBytes.size != 64 then return 2
  if pkBytes.size != 32 then return 3
  match Ecmh.Ristretto.decode pkBytes with
  | none => return 3
  | some pk =>
    if proof.size != 80 then return 4
    let gammaBytes := proof.extract 0 32
    let cBytes := proof.extract 32 48
    let sBytes := proof.extract 48 80
    match Ecmh.Ristretto.decode gammaBytes with
    | none => return 4
    | some gamma =>
      if !(Ed25519.scIsCanonical sBytes) then return 4
      if Ecmh.Ristretto.isIdentity pk then return 1
      let h := Ecmh.Ristretto.hashWithDst (pkBytes ++ alpha) ecvrfDst
      let hBytes := Ecmh.Ristretto.encode h
      -- neg_c = (0 - c) mod L
      let c32 := cBytes ++ Fast.zeroed 16 16
      let cNum := Mont.ofBytes c32 0 false
      let negC := edScalarToLe (Mont.subMod edLMod Mont.zero cNum)
      let uPt := Ed25519.doubleScalarMul sBytes Ed25519.baseTable negC (Ed25519.Point.table pk.p)
      let vPt := Ed25519.doubleScalarMul sBytes (Ed25519.Point.table h.p) negC (Ed25519.Point.table gamma.p)
      let uBytes := Ecmh.Ristretto.encode ⟨uPt⟩
      let vBytes := Ecmh.Ristretto.encode ⟨vPt⟩
      let c2 := ecvrfChallenge pkBytes hBytes gammaBytes uBytes vBytes
      if !(c2.size == 16 && Fast.sameAt c2 0 cBytes 0 16) then return 1
      let out := ecvrfOutput gammaBytes
      if !(out.size == 64 && Fast.sameAt out 0 hashBytes 0 64) then return 1
      return 0

end NativeCrypto
end Move
