import Crypto.Secp256k1
import Crypto.P256
import Crypto.Sha256
import Crypto.Keccak

/-!
# ECDSA over secp256k1 and secp256r1, as fastcrypto accepts it

Sui's user signatures (flags 1 and 2) and its Move natives check ECDSA through fastcrypto
(da61cd4). The rules, ported from zui's `src/crypto/sig/ecdsa.zig`:

secp256k1 (libsecp256k1 through the `secp256k1` crate):
- key: SEC1 33-byte compressed (02/03, x < p, on the curve) or 65-byte (04, or hybrid 06/07
  whose tag parity matches y), x and y < p, on the curve. Anything else: pk:InvalidInput.
- signature: 64 bytes r || s (else sig:InputLengthWrong), r < n and s < n (else
  sig:InvalidInput). A zero r or s, a high s (s > (n-1)/2) and a failed equation are all
  verify:InvalidSignature.
- recovery: 65 bytes, recovery id 0..3 and r, s < n (else sig:InvalidInput). High s is
  accepted. With id bit 1 the x coordinate is r + n, allowed only when r < p - n. Every
  failure after parsing is recover:GeneralOpaqueError.

secp256r1 (fastcrypto's own verify over p256 0.13 parsing):
- key: SEC1 33-byte compressed (02/03), 33-byte compact (05: y is the smaller root) or 65-byte
  uncompressed (04).
- signature: 64 bytes, 1 <= r, s < n (else sig:InvalidInput). A high s is verify:GeneralError,
  checked before the equation (verify:InvalidSignature).
- recovery: id 0..3 (else sig:InvalidInput); with id bit 1 the x coordinate is (r + n) mod
  2^256 (the wrapping add of `recover_with_hash_legacy`), which must be < p and on the curve.

The message is hashed with SHA-256 or Keccak-256 and reduced modulo n. Numbers are `Mont.Num`
(eight 32-bit digits, least significant first); verdicts are `Ecdsa` codes (0: valid).
-/

namespace Ecdsa

-- verdict codes shared with `Sui.UserSig` (its `Reason` numbering)
def ok : Nat := 0
def pkInvalidInput : Nat := 1
def sigInvalidInput : Nat := 2
def sigInputLengthWrong : Nat := 3
def verifyInvalidSignature : Nat := 4
def verifyInvalidInput : Nat := 5
def verifyGeneralError : Nat := 6
def recoverGeneralOpaqueError : Nat := 7

/-- 32 big-endian bytes at `o` as a number. -/
def be (b : ByteArray) (o : Nat) : Mont.Num := Mont.ofBytes b o true

def zero : Mont.Num := Mont.zero

/-- `a > b`. -/
def gt (a b : Mont.Num) : Bool := !(Mont.atLeast b a)

/-- The hash of `msg` the curve signs: SHA-256 (`keccak` false) or Keccak-256. -/
def digest (keccak : Bool) (msg : ByteArray) : ByteArray :=
  if keccak then Keccak.hash msg else Sha256.hash msg

/-- `x + y` over 256 bits, and whether it carried out. -/
def add256 (x y : Mont.Num) : Mont.Num × Bool := Id.run do
  let mut out : Mont.Num := Array.emptyWithCapacity 8
  let mut carry : UInt64 := 0
  for i in [0:8] do
    let t := x[i]! + y[i]! + carry
    out := out.push (t &&& 0xFFFFFFFF)
    carry := t >>> 32
  return (out, carry != 0)

-- ================================================================== secp256k1

namespace K1

def p : Mont.Num := Secp256k1.p
def n : Mont.Num := Secp256k1.n
def halfN : Mont.Num := #[0x681B20A0, 0xDFE92F46, 0x57A4501D, 0x5D576E73, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF]
/-- p − n -/
def pMinusN : Mont.Num := Mont.subRaw p n
def fp : Mont.Field := Secp256k1.fp
def fq : Mont.Field := Secp256k1.fq
def seven : Mont.Num := Secp256k1.fp.enter #[7, 0, 0, 0, 0, 0, 0, 0]
def sqrtExp : Mont.Num := #[0xBFFFFF0C, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0x3FFFFFFF]

/-- The point with this x (an ordinary number below p) whose y has the parity `odd`. -/
def fromX (x : Mont.Num) (odd : Bool) : Option Secp256k1.Point :=
  let xm := fp.enter x
  let rhs := Secp256k1.fadd (Secp256k1.fmul (Secp256k1.fmul xm xm) xm) seven
  let y := Mont.pow fp rhs sqrtExp
  if !(Mont.same (Secp256k1.fmul y y) rhs) then none
  else
    let isOdd := (fp.leave y)[0]! &&& 1 == 1
    some ⟨xm, if isOdd == odd then y else Secp256k1.fsub zero y, fp.one⟩

def onCurve (x y : Mont.Num) : Bool :=
  let xm := fp.enter x
  let ym := fp.enter y
  Mont.same (Secp256k1.fmul ym ym) (Secp256k1.fadd (Secp256k1.fmul (Secp256k1.fmul xm xm) xm) seven)

/-- libsecp256k1 `ec_pubkey_parse`. -/
def parse (key : ByteArray) : Option Secp256k1.Point :=
  if key.size == 33 then
    if key[0]! != 2 && key[0]! != 3 then none
    else
      let x := be key 1
      if Mont.atLeast x p then none else fromX x (key[0]! == 3)
  else if key.size == 65 then
    let tag := key[0]!
    if tag != 4 && tag != 6 && tag != 7 then none
    else
      let x := be key 1
      let y := be key 33
      if Mont.atLeast x p || Mont.atLeast y p then none
      else if tag != 4 && ((y[0]! &&& 1 == 1) != (tag == 7)) then none
      else if !(onCurve x y) then none
      else some ⟨fp.enter x, fp.enter y, fp.one⟩
  else none

/-- Affine coordinates (ordinary numbers) of a point that is not at infinity. -/
def affine (q : Secp256k1.Point) : Mont.Num × Mont.Num :=
  let zi := Mont.inv fp q.z
  let zz := Secp256k1.fmul zi zi
  (fp.leave (Secp256k1.fmul q.x zz), fp.leave (Secp256k1.fmul q.y (Secp256k1.fmul zz zi)))

/-- SEC1 compressed encoding. -/
def compressed (q : Secp256k1.Point) : ByteArray :=
  let (x, y) := affine q
  let out := (ByteArray.emptyWithCapacity 33).push (if y[0]! &&& 1 == 1 then 3 else 2)
  out ++ Mont.toBytes x true

def modN (x : Mont.Num) : Mont.Num := if Mont.atLeast x n then Mont.subRaw x n else x

def mulN (a b : Mont.Num) : Mont.Num := fq.leave (Mont.mul fq (fq.enter a) (fq.enter b))

def invN (a : Mont.Num) : Mont.Num := fq.leave (Mont.inv fq (fq.enter a))

/-- Verification over a 32-byte message digest with a parsed key. -/
def verifyParsed (q : Secp256k1.Point) (d : ByteArray) (sig : ByteArray) : Nat := Id.run do
  if sig.size != 64 then
    return sigInputLengthWrong
  let r := be sig 0
  let s := be sig 32
  if Mont.atLeast r n || Mont.atLeast s n then
    return sigInvalidInput
  if gt s halfN || Mont.isZero r || Mont.isZero s then
    return verifyInvalidSignature
  let z := modN (be d 0)
  let w := invN s
  let pt := Secp256k1.combine (mulN z w) Secp256k1.generator (mulN r w) q
  if Mont.isZero pt.z then
    return verifyInvalidSignature
  let (x, _) := affine pt
  if Mont.same (modN x) r then ok else verifyInvalidSignature

def verifyDigest (key d sig : ByteArray) : Nat :=
  match parse key with
  | none => pkInvalidInput
  | some q => verifyParsed q d sig

/-- `recover` result: the verdict code and the compressed key (when the code is `ok`). -/
def recover (msg sig : ByteArray) (keccak : Bool) : Nat × ByteArray := Id.run do
  if sig.size != 65 then
    return (sigInputLengthWrong, ByteArray.empty)
  let rid := sig[64]!.toNat
  if rid > 3 then
    return (sigInvalidInput, ByteArray.empty)
  let r := be sig 0
  let s := be sig 32
  if Mont.atLeast r n || Mont.atLeast s n then
    return (sigInvalidInput, ByteArray.empty)
  if Mont.isZero r || Mont.isZero s then
    return (recoverGeneralOpaqueError, ByteArray.empty)
  let mut x := r
  if rid &&& 2 != 0 then
    if Mont.atLeast r pMinusN then
      return (recoverGeneralOpaqueError, ByteArray.empty)
    x := (add256 r n).1
  match fromX x (rid &&& 1 != 0) with
  | none => return (recoverGeneralOpaqueError, ByteArray.empty)
  | some bigR =>
    let z := modN (be (digest keccak msg) 0)
    let rInv := invN r
    let ua := Mont.subMod n zero (mulN z rInv)
    let ub := mulN s rInv
    let q := Secp256k1.combine ua Secp256k1.generator ub bigR
    if Mont.isZero q.z then
      return (recoverGeneralOpaqueError, ByteArray.empty)
    return (ok, compressed q)

end K1

-- ================================================================== secp256r1

namespace R1

def p : Mont.Num := P256.p
def n : Mont.Num := P256.n
def halfN : Mont.Num := P256.halfN
def fp : Mont.Field := P256.fp
def fn : Mont.Field := P256.fn
def sqrtExp : Mont.Num := #[0x00000000, 0x00000000, 0x40000000, 0x00000000, 0x00000000, 0x40000000, 0xC0000000, 0x3FFFFFFF]

def rhsOf (xm : Mont.Num) : Mont.Num :=
  P256.fadd (P256.fsub (P256.fmul (P256.fmul xm xm) xm) (P256.fmul P256.three xm)) P256.curveB

def fromX (x : Mont.Num) (odd : Bool) : Option P256.Point :=
  let xm := fp.enter x
  let rhs := rhsOf xm
  let y := Mont.pow fp rhs sqrtExp
  if !(Mont.same (P256.fmul y y) rhs) then none
  else
    let isOdd := (fp.leave y)[0]! &&& 1 == 1
    some ⟨xm, if isOdd == odd then y else P256.fsub zero y, fp.one⟩

/-- p256 0.13 `PublicKey::from_sec1_bytes` as fastcrypto calls it. -/
def parse (key : ByteArray) : Option P256.Point :=
  if key.size == 33 then
    let tag := key[0]!
    if tag != 2 && tag != 3 && tag != 5 then none
    else
      let x := be key 1
      if Mont.atLeast x p then none
      else
        match fromX x (tag == 3) with
        | none => none
        | some pt =>
          if tag == 5 then
            -- the "compact" form: y is the smaller of y and p − y
            let y := fp.leave pt.y
            let other := Mont.subMod p zero y
            if gt y other then some ⟨pt.x, P256.fsub zero pt.y, pt.z⟩ else some pt
          else some pt
  else if key.size == 65 then
    if key[0]! != 4 then none
    else
      let x := be key 1
      let y := be key 33
      if Mont.atLeast x p || Mont.atLeast y p then none
      else
        let xm := fp.enter x
        let ym := fp.enter y
        if Mont.same (P256.fmul ym ym) (rhsOf xm) then some ⟨xm, ym, fp.one⟩ else none
  else none

def affine (q : P256.Point) : Mont.Num × Mont.Num :=
  let zi := Mont.inv fp q.z
  let zz := P256.fmul zi zi
  (fp.leave (P256.fmul q.x zz), fp.leave (P256.fmul q.y (P256.fmul zz zi)))

def compressed (q : P256.Point) : ByteArray :=
  let (x, y) := affine q
  let out := (ByteArray.emptyWithCapacity 33).push (if y[0]! &&& 1 == 1 then 3 else 2)
  out ++ Mont.toBytes x true

def modN (x : Mont.Num) : Mont.Num := if Mont.atLeast x n then Mont.subRaw x n else x

def mulN (a b : Mont.Num) : Mont.Num := fn.leave (Mont.mul fn (fn.enter a) (fn.enter b))

def invN (a : Mont.Num) : Mont.Num := fn.leave (Mont.inv fn (fn.enter a))

def verifyParsed (q : P256.Point) (d : ByteArray) (sig : ByteArray) : Nat := Id.run do
  if sig.size != 64 then
    return sigInputLengthWrong
  let r := be sig 0
  let s := be sig 32
  if Mont.isZero r || Mont.isZero s || Mont.atLeast r n || Mont.atLeast s n then
    return sigInvalidInput
  if gt s halfN then
    return verifyGeneralError
  let z := modN (be d 0)
  let w := invN s
  let pt := P256.combine (mulN z w) P256.generator (mulN r w) q
  if Mont.isZero pt.z then
    return verifyInvalidSignature
  let (x, _) := affine pt
  if Mont.same (modN x) r then ok else verifyInvalidSignature

def verifyDigest (key d sig : ByteArray) : Nat :=
  match parse key with
  | none => pkInvalidInput
  | some q => verifyParsed q d sig

def recover (msg sig : ByteArray) (keccak : Bool) : Nat × ByteArray := Id.run do
  if sig.size != 65 then
    return (sigInputLengthWrong, ByteArray.empty)
  let rid := sig[64]!.toNat
  if rid > 3 then
    return (sigInvalidInput, ByteArray.empty)
  let r := be sig 0
  let s := be sig 32
  if Mont.isZero r || Mont.isZero s || Mont.atLeast r n || Mont.atLeast s n then
    return (sigInvalidInput, ByteArray.empty)
  let mut x := r
  if rid &&& 2 != 0 then
    x := (add256 r n).1
  if Mont.atLeast x p then
    return (recoverGeneralOpaqueError, ByteArray.empty)
  match fromX x (rid &&& 1 != 0) with
  | none => return (recoverGeneralOpaqueError, ByteArray.empty)
  | some bigR =>
    let z := modN (be (digest keccak msg) 0)
    let rInv := invN r
    let ua := mulN z rInv
    let ub := mulN s rInv
    let q := P256.combine (if Mont.isZero ua then zero else Mont.subRaw n ua) P256.generator ub bigR
    if Mont.isZero q.z then
      return (recoverGeneralOpaqueError, ByteArray.empty)
    return (ok, compressed q)

end R1

/-- Verification over a message hashed with SHA-256 or Keccak-256 (`k1`: secp256k1, else secp256r1). -/
def verifyMsg (k1 : Bool) (key msg sig : ByteArray) (keccak : Bool) : Nat :=
  let d := digest keccak msg
  if k1 then K1.verifyDigest key d sig else R1.verifyDigest key d sig

end Ecdsa
