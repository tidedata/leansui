import Crypto.Poseidon
import Crypto.Groth16
import Crypto.Blake2b
import Crypto.ZkLoginFail
import Encoding.Bcs
import Encoding.JwtBase64
import Encoding.JwtJson

/-!
# zkLogin

Sui's flag-5 signatures as mainnet-v1.83.1 checks them (fastcrypto-zkp da61cd46 and
sui-types), ported from zui `src/crypto/zk/zklogin.zig` and `poseidon.zig`:

- `parse`: `ZkLoginAuthenticator::from_bytes` = BCS (proof points as decimal strings, the base64
  `iss` claim slice and its offset, the base64 JWT header, the address seed, max epoch, the
  ephemeral signature), then `ZkLoginInputs::init` (JWT header: base64url, JSON with `alg` =
  RS256 and a `kid`; the `iss` claim: bit-level base64 decode, then JSON).
- `verify`: `verify_zk_login`: the JWK for (iss, kid) from the validators' JWK map, the RSA
  modulus hashed into the public input with Poseidon, and the Groth16 proof under the
  network's verifying key, in circuit version v1, v2, or both.
- `address`: Blake2b-256(0x05 || len(iss) || iss || seed), the seed unpadded (leading zero bytes
  dropped) or padded to 32 bytes (the legacy derivation).
- `checkEpoch`: `verify_user_authenticator_epoch` (max epoch not passed, and not too far ahead).

Poseidon is circomlib's (BN254 scalar field, x^5, 8 full rounds), for 1 to 16 inputs (state
widths 2 to 17), with longer inputs hashed as a tree of 16-wide chunks (`poseidon_zk_login`).
Field elements here are `Mont.Num` in Montgomery form of `Poseidon.field` (Fr) or `Bn254.fq` (Fq).
-/

namespace ZkLogin
open ZkFail

def fr : Mont.Field := Poseidon.field
def rMod : Mont.Num := Poseidon.modulus

-- ------------------------------------------------------------------ Poseidon, every width

/-- circomlib's partial rounds for widths 2 to 17. -/
def partialRounds : Array Nat := #[56, 57, 56, 60, 60, 63, 64, 63, 60, 66, 60, 65, 70, 60, 64, 68]

/-- `Poseidon.parameters` with the partial rounds of every width up to 17. -/
def parameters (width : Nat) : Poseidon.Parameters := Id.run do
  let partials := partialRounds[width - 2]!
  let f := fr
  let mut g := Poseidon.Grain.start width 8 partials
  let mut constants : Array Mont.Num := Array.emptyWithCapacity ((8 + partials) * width)
  while constants.size < (8 + partials) * width do
    let (v, next) := g.number
    g := next
    if !(Mont.atLeast v rMod) then
      constants := constants.push (f.enter v)
  let mut drawn : Array Mont.Num := Array.emptyWithCapacity (2 * width)
  for _ in [0:2 * width] do
    let (v, next) := g.number
    g := next
    drawn := drawn.push (f.enter (if Mont.atLeast v rMod then Mont.subRaw v rMod else v))
  let mut matrix : Array Mont.Num := Array.emptyWithCapacity (width * width)
  for i in [0:width] do
    for j in [0:width] do
      matrix := matrix.push (Mont.inv f (Mont.addMod rMod drawn[i]! drawn[width + j]!))
  return ⟨width, partials, constants, matrix⟩

def params14 : Poseidon.Parameters := parameters 14
def params15 : Poseidon.Parameters := parameters 15
def params16 : Poseidon.Parameters := parameters 16
def params17 : Poseidon.Parameters := parameters 17

def paramsFor (width : Nat) : Poseidon.Parameters :=
  if width <= 13 then Poseidon.parametersFor width
  else if width == 14 then params14 else if width == 15 then params15
  else if width == 16 then params16 else params17

/-- fastcrypto `poseidon`: 1 to 16 field elements (Montgomery form); state[0] of the permutation. -/
def hash (inputs : Array Mont.Num) : Mont.Num := Id.run do
  let mut state : Array Mont.Num := Array.emptyWithCapacity (inputs.size + 1)
  state := state.push Mont.zero
  for x in inputs do
    state := state.push x
  return (Poseidon.permute (paramsFor (inputs.size + 1)) state)[0]!

/-- `poseidon_merkle_tree`: hash chunks of 16 until one hash remains. `inputs` non-empty. -/
def merkle (inputs0 : Array Mont.Num) : Mont.Num := Id.run do
  let mut level := inputs0
  while level.size > 16 do
    let mut next : Array Mont.Num := Array.emptyWithCapacity (level.size / 16 + 1)
    let mut i := 0
    while i < level.size do
      let stop := if i + 16 < level.size then i + 16 else level.size
      let mut chunk : Array Mont.Num := Array.emptyWithCapacity 16
      for k in [i:stop] do
        chunk := chunk.push level[k]!
      next := next.push (hash chunk)
      i := stop
    level := next
  return hash level

/-- `poseidon_zk_login`: 1 to 64 inputs. -/
def poseidonZk (inputs : Array Mont.Num) : Fail × Mont.Num :=
  if inputs.size == 0 || inputs.size > 64 then (lengthWrong inputs.size, Mont.zero)
  else (success, merkle inputs)

/-- fastcrypto `poseidon_bytes` (the Move native `poseidon_bn254`): each input 32 canonical
little-endian bytes (else InvalidInput, checked first), 1 to 16 of them (else
InputLengthWrong(n)); the hash as 32 little-endian bytes. -/
def poseidonBytes (inputs : Array ByteArray) : Fail × ByteArray := Id.run do
  let mut xs : Array Mont.Num := #[]
  for b in inputs do
    if b.size != 32 then
      return (invalidInput, ByteArray.empty)
    let v := Mont.ofBytes b 0 false
    if Mont.atLeast v rMod then
      return (invalidInput, ByteArray.empty)
    xs := xs.push (fr.enter v)
  if xs.size == 0 || xs.size > 16 then
    return (lengthWrong xs.size, ByteArray.empty)
  return (success, Mont.toBytes (fr.leave (hash xs)) false)

/-- fastcrypto `poseidon_merkle_tree` over canonical little-endian inputs. -/
def poseidonMerkle (inputs : Array ByteArray) : Fail × ByteArray := Id.run do
  if inputs.size == 0 then
    return (lengthWrong 0, ByteArray.empty)
  let mut xs : Array Mont.Num := #[]
  for b in inputs do
    if b.size != 32 then
      return (invalidInput, ByteArray.empty)
    let v := Mont.ofBytes b 0 false
    if Mont.atLeast v rMod then
      return (invalidInput, ByteArray.empty)
    xs := xs.push (fr.enter v)
  return (success, Mont.toBytes (fr.leave (merkle xs)) false)

-- ------------------------------------------------------------------ field helpers

/-- A big-endian byte string (at most 32 bytes) reduced into Fr (Montgomery form). -/
def frOfBe (b : ByteArray) : Mont.Num := Id.run do
  let mut padded := ByteArray.emptyWithCapacity 32
  for _ in [0:32 - b.size] do
    padded := padded.push 0
  padded := padded ++ b
  let v := Mont.ofBytes padded 0 true
  -- below 2^256 < 6r: subtract until reduced
  let mut x := v
  while Mont.atLeast x rMod do
    x := Mont.subRaw x rMod
  return fr.enter x

def frOfNat (n : UInt64) : Mont.Num := fr.enter #[n &&& 0xFFFFFFFF, n >>> 32, 0, 0, 0, 0, 0, 0]

/-- Fr element (Montgomery form) as 32 big-endian bytes. -/
def frBe (x : Mont.Num) : ByteArray := Mont.toBytes (fr.leave x) true

def frLe (x : Mont.Num) : ByteArray := Mont.toBytes (fr.leave x) false

/-- Packs a big-endian byte string into 31-byte chunks taken from the right, and hashes them. -/
def packAndHash (bytes : ByteArray) : Fail × Mont.Num := Id.run do
  let n := (bytes.size + 30) / 31
  if n == 0 || n > 64 then
    return (lengthWrong n, Mont.zero)
  let mut chunks : Array Mont.Num := Array.replicate n Mont.zero
  let mut stop := bytes.size
  let mut i := n
  while i > 0 do
    i := i - 1
    let start := if stop >= 31 then stop - 31 else 0
    chunks := chunks.set! i (frOfBe (bytes.extract start stop))
    stop := start
  return poseidonZk chunks

/-- `hash_ascii_str_to_field(s, max_size)` for a UTF-8 string `s`. -/
def hashAscii (s : ByteArray) (maxSize : Nat) : Fail × Mont.Num := Id.run do
  -- code points, each below 256
  let mut codes := ByteArray.emptyWithCapacity maxSize
  let mut count := 0
  let mut i := 0
  let mut wide := false
  while i < s.size do
    let c := s[i]!
    let len := if c < 0x80 then 1 else if c < 0xE0 then 2 else if c < 0xF0 then 3 else 4
    let cp := if len == 1 then c.toNat
      else if len == 2 && i + 1 < s.size then (c.toNat % 32) * 64 + (s[i + 1]!.toNat % 64)
      else 256
    if cp > 255 then
      wide := true
    codes := codes.push cp.toUInt8
    count := count + 1
    i := i + len
  if count > maxSize then
    return (general "in_arr too long", Mont.zero)
  if wide then
    return (invalidInput, Mont.zero)
  for _ in [0:maxSize - count] do
    codes := codes.push 0
  return packAndHash codes

def bitLen (be : ByteArray) : Nat :=
  if be.size == 0 then 0 else
    let top := be[0]!.toNat
    let mut_bits := if top >= 128 then 8 else if top >= 64 then 7 else if top >= 32 then 6 else if top >= 16 then 5
      else if top >= 8 then 4 else if top >= 4 then 3 else if top >= 2 then 2 else if top >= 1 then 1 else 0
    (be.size - 1) * 8 + mut_bits

/-- `hash_to_field([modulus], max_rsa_bits, 248)` for a modulus without leading zero bytes. -/
def hashModulus (modulus : ByteArray) (maxBits : Nat) : Fail × Mont.Num := Id.run do
  if bitLen modulus > maxBits then
    return (invalidInput, Mont.zero)
  let nb := maxBits / 8
  let mut buf := ByteArray.emptyWithCapacity nb
  for _ in [0:nb - modulus.size] do
    buf := buf.push 0
  return packAndHash (buf ++ modulus)

/-- `split_to_two_frs(flag || pk)`. -/
def splitToTwoFrs (ephFlag : UInt8) (pk : ByteArray) : Fail × Mont.Num × Mont.Num :=
  let len := 1 + pk.size
  if len < 33 then (tooShort 33, Mont.zero, Mont.zero)
  else if len > 47 then (tooLong 47, Mont.zero, Mont.zero)
  else
    let buf := (ByteArray.emptyWithCapacity len).push ephFlag ++ pk
    (success, frOfBe (buf.extract 0 (len - 16)), frOfBe (buf.extract (len - 16) len))

-- ------------------------------------------------------------------ the authenticator

/-- `Signature` lengths by flag: total and public key (0: not a scheme). -/
def sigTotal (flag : UInt8) : Nat :=
  if flag == 0 then 97 else if flag == 1 || flag == 2 then 98 else if flag == 7 then 1 + 3309 + 1952 else 0

def sigPk (flag : UInt8) : Nat :=
  if flag == 0 then 32 else if flag == 1 || flag == 2 then 33 else if flag == 7 then 1952 else 0

structure Authenticator where
  /-- proof points as parsed (Fq, Montgomery form), with the vector shapes checked later -/
  a : Array Mont.Num
  b : Array Mont.Num
  bShapeOk : Bool
  c : Array Mont.Num
  issValue : ByteArray
  indexMod4 : Nat
  headerBase64 : ByteArray
  /-- the address seed, 32 bytes big-endian (reduced) -/
  seed : ByteArray
  maxEpoch : UInt64
  /-- the ephemeral signature `flag || sig || pk` -/
  userSignature : ByteArray
  kid : ByteArray
  iss : ByteArray
  deriving Inhabited

def Authenticator.ephFlag (a : Authenticator) : UInt8 := a.userSignature[0]!

def Authenticator.ephPk (a : Authenticator) : ByteArray :=
  let f := a.ephFlag
  a.userSignature.extract (sigTotal f - sigPk f) (sigTotal f)

/-- Keeps a BCS cursor within `b[_, stop)`. -/
def within (c : Bcs.Cur) (stop : Nat) : Bcs.Cur :=
  if c.err == 0 && c.pos > stop then { c with err := Bcs.errEnd } else c

/-- A UTF-8 string at `c` within `stop`: the cursor after it and the bytes. -/
def readStr (b : ByteArray) (c : Bcs.Cur) (stop : Nat) : Bcs.Cur × ByteArray :=
  let l := Bcs.length b c
  let d := within (Bcs.take b l.cur l.val) stop
  if d.err != 0 then (d, ByteArray.empty)
  else if !(Bcs.utf8Valid b l.cur.pos d.pos) then ({ d with err := Bcs.errUtf8 }, ByteArray.empty)
  else (d, b.extract l.cur.pos d.pos)

/-- A vector of decimal field elements (Fq) within `stop`. -/
def readFqVec (b : ByteArray) (c0 : Bcs.Cur) (stop : Nat) : Bcs.Cur × Array Mont.Num := Id.run do
  let n := Bcs.length b c0
  let mut c := within n.cur stop
  if c.err != 0 then
    return (c, #[])
  if n.val > stop - c.pos then
    return (Bcs.fail c Bcs.errEnd, #[])
  let mut out : Array Mont.Num := #[]
  for _ in [0:n.val] do
    let (c1, s) := readStr b c stop
    c := c1
    if c.err != 0 then
      break
    match Groth16.fromDecimal Bn254.fq s with
    | Option.none =>
      c := Bcs.fail c Bcs.errValue
      break
    | some x => out := out.push x
  return (c, out)

/-- The BCS part of `ZkLoginAuthenticator::from_bytes` over `b[o, o + n)` (after the flag). -/
def parseBcs (b : ByteArray) (o n : Nat) : Option Authenticator := Id.run do
  if o > b.size || n > b.size - o then
    return none
  let stop := o + n
  let (c1, a) := readFqVec b (Bcs.start o) stop
  if c1.err != 0 then
    return none
  let bn := Bcs.length b c1
  let mut c := within bn.cur stop
  if c.err != 0 || bn.val > stop - c.pos then
    return none
  let mut shape := bn.val == 3
  let mut bs : Array Mont.Num := #[]
  for _ in [0:bn.val] do
    let (c2, row) := readFqVec b c stop
    c := c2
    if c.err != 0 then
      return none
    if row.size != 2 then
      shape := false
    for x in row do
      bs := bs.push x
  if c.err != 0 then
    return none
  let (c3, cc) := readFqVec b c stop
  if c3.err != 0 then
    return none
  let (c4, iss) := readStr b c3 stop
  if c4.err != 0 || c4.pos >= stop then
    return none
  let idx := b[c4.pos]!.toNat
  let (c5, hdr) := readStr b (within (Bcs.take b c4 1) stop) stop
  if c5.err != 0 then
    return none
  let (c6, seedStr) := readStr b c5 stop
  if c6.err != 0 then
    return none
  let seedOpt := Groth16.fromDecimal fr seedStr
  if seedOpt.isNone then
    return none
  let c7 := within (Bcs.u64 b c6) stop
  if c7.err != 0 then
    return none
  let maxEpoch := Bcs.u64At b c6.pos
  let l := Bcs.length b c7
  let c8 := within (Bcs.take b l.cur l.val) stop
  if c8.err != 0 || c8.pos != stop then
    return none
  let us := b.extract l.cur.pos c8.pos
  if us.size == 0 || sigTotal us[0]! == 0 || us.size != sigTotal us[0]! then
    return none
  let seed := match seedOpt with
    | some x => x
    | Option.none => Mont.zero
  return some ⟨a, bs, shape, cc, iss, idx, hdr, frBe seed, maxEpoch, us,
    ByteArray.empty, ByteArray.empty⟩

/-- `verify_extended_claim(claim, "iss")`. -/
def extendedClaim (claim : ByteArray) (key : String) : Fail × ByteArray :=
  if claim.size == 0 || (claim[claim.size - 1]! != 125 && claim[claim.size - 1]! != 44) then
    (general "Invalid extended claim", ByteArray.empty)
  else
    let text := ((ByteArray.emptyWithCapacity (claim.size + 1)).push 123 ++ claim.extract 0 (claim.size - 1)).push 125
    let (code, v) := JwtJson.claim text key.toUTF8
    if code == 0 then (success, v) else (invalidInput, ByteArray.empty)

/-- `ZkLoginAuthenticator::from_bytes` of the bytes after the 0x05 flag: the authenticator, or the
error (`InvalidSignature` for any BCS failure, then whatever `ZkLoginInputs::init` returns). -/
def parse (b : ByteArray) (o n : Nat) : Fail × Authenticator :=
  match parseBcs b o n with
  | Option.none => (invalidSignature, default)
  | some a =>
    match JwtBase64.decodeAll a.headerBase64 true with
    | Option.none => (invalidInput, default)
    | some hdr =>
      let (ok, alg, kid) := JwtJson.header hdr
      if !ok then (invalidInput, default)
      else if alg != "RS256".toUTF8 then (general "Invalid header", default)
      else
        let (f, ext) := JwtBase64.decodeBits a.issValue a.indexMod4
        if !f.isNone then (f, default)
        else
          let (f2, iss) := extendedClaim ext "iss"
          if !f2.isNone then (f2, default)
          else (success, { a with kid := kid, iss := iss })

-- ------------------------------------------------------------------ addresses and epochs

/-- Blake2b-256(0x05 || len(iss) as a byte || iss || seed): `padded` keeps all 32 seed bytes
(`get_zk_login_address`), otherwise leading zero bytes are dropped, at least one byte kept
(`try_from_unpadded`). -/
def address (iss seed : ByteArray) (padded : Bool) : ByteArray := Id.run do
  let mut i := 0
  if !padded then
    while i < 31 && seed[i]! == 0 do
      i := i + 1
  let pre := ((ByteArray.emptyWithCapacity (2 + iss.size + 32)).push 5).push (iss.size % 256).toUInt8
  return Blake2b.hash256 (pre ++ iss ++ seed.extract i 32)

/-- `verify_user_authenticator_epoch`: `delta` 0 means no upper bound (`hasDelta` false). -/
def checkEpoch (maxEpoch epoch : UInt64) (hasDelta : Bool) (delta : UInt64) : Bool :=
  if hasDelta && maxEpoch > epoch + delta then false else epoch <= maxEpoch

-- ------------------------------------------------------------------ verification

/-- `JwkId::new`: a Microsoft tenant iss maps to the common one. -/
def normalizeIss (iss : ByteArray) : ByteArray :=
  let pre := "https://login.microsoftonline.com/".toUTF8
  let suf := "/v2.0".toUTF8
  if iss.size >= pre.size + suf.size && iss.extract 0 pre.size == pre &&
     iss.extract (iss.size - suf.size) iss.size == suf then
    "https://login.microsoftonline.com/v2.0".toUTF8
  else iss

/-- The JWK map: parallel arrays of (iss, kid) and the base64url modulus `n`. -/
structure Jwks where
  iss : Array ByteArray
  kid : Array ByteArray
  n : Array ByteArray
  deriving Inhabited

def Jwks.empty : Jwks := ⟨#[], #[], #[]⟩

def Jwks.lookup (j : Jwks) (iss kid : ByteArray) : Option ByteArray := Id.run do
  for k in [0:j.iss.size] do
    if j.iss[k]! == iss && j.kid[k]! == kid then
      return some j.n[k]!
  return Option.none

/-- Adds the entry for (iss, kid) unless the map already holds that id: an existing key is kept
(sui-core `SignatureVerifier::insert_jwk`, `Entry::Occupied` leaves it; the Move
`update_authenticator_state` likewise keeps the old JWK when only the id is equal). So a key
rotated under the same kid, or a second key for one kid in the same update, is ignored until the
next epoch's map is built from the authenticator state. -/
def Jwks.insert (j : Jwks) (iss kid n : ByteArray) : Jwks := Id.run do
  for k in [0:j.iss.size] do
    if j.iss[k]! == iss && j.kid[k]! == kid then
      return j
  return ⟨j.iss.push iss, j.kid.push kid, j.n.push n⟩

/-- Circuit mode (`zklogin_circuit_mode`): 0 v1 only, 1 both (v2 first), 2 v2 only. Key usage:
`prod` (mainnet) or the insecure test keys. -/
structure Env where
  jwks : Jwks
  mode : Nat
  prod : Bool
  deriving Inhabited

/-- The proof as points: A and C on the curve, B on the twist and in its subgroup. -/
structure Proof where
  a : Groth16.P1
  b : Bn254.G2
  c : Groth16.P1
  deriving Inhabited

def affine1 (x y z : Mont.Num) : Groth16.P1 :=
  if Mont.isZero z then Groth16.p1Inf
  else
    let zi := Bn254.finv z
    let zz := Bn254.fmul zi zi
    ⟨Bn254.fmul x zz, Bn254.fmul y (Bn254.fmul zz zi), false⟩

def affine2 (x y z : Bn254.Fq2) : Bn254.G2 :=
  if z.isZero then Bn254.g2Infinity
  else
    let zi := Bn254.Fq2.inv z
    let zz := Bn254.Fq2.mul zi zi
    ⟨Bn254.Fq2.mul x zz, Bn254.Fq2.mul y (Bn254.Fq2.mul zz zi), false⟩

/-- `ZkLoginProof::as_arkworks`: Jacobian coordinates, on-curve and subgroup checks. -/
def proofPoints (a : Authenticator) : Option Proof :=
  if a.a.size != 3 || !a.bShapeOk || a.c.size != 3 then Option.none
  else
    let pa := affine1 a.a[0]! a.a[1]! a.a[2]!
    let pb := affine2 ⟨a.b[0]!, a.b[1]!⟩ ⟨a.b[2]!, a.b[3]!⟩ ⟨a.b[4]!, a.b[5]!⟩
    let pc := affine1 a.c[0]! a.c[1]! a.c[2]!
    if !(Groth16.p1OnCurve pa) || !(Groth16.p1OnCurve pc) || !(Groth16.p2OnCurve pb) then Option.none
    else if !(Bn254.g2InSubgroup pb) then Option.none
    else some ⟨pa, pb, pc⟩

/-- The JWK modulus: strict base64url, leading zero bytes dropped; `big` when it has more
significant bytes than any circuit accepts (more than 1025). -/
def decodeModulus (n : ByteArray) : Option (ByteArray × Bool) :=
  match JwtBase64.decodeAll n true with
  | Option.none => Option.none
  | some raw => Id.run do
    let mut i := 0
    while i < raw.size && raw[i]! == 0 do
      i := i + 1
    let m := raw.extract i raw.size
    return some (m, m.size > 1025)

/-- `ZkLoginInputs::calculate_all_inputs_hash` for circuit version `v2` (else v1). -/
def allInputsHash (a : Authenticator) (modulus : ByteArray) (big : Bool) (v2 : Bool) : Fail × Mont.Num := Id.run do
  let maxHeader := if v2 then 279 else 248
  let maxIss := if v2 then 186 else 224
  let maxBits := if v2 then 8192 else 2048
  if a.headerBase64.size > maxHeader then
    return (general "Header too long", Mont.zero)
  let seed := frOfBe a.seed
  let (f1, two0, two1) := splitToTwoFrs a.ephFlag a.ephPk
  if !f1.isNone then
    return (f1, Mont.zero)
  let maxEpoch := frOfNat a.maxEpoch
  let (f2, headerF) := hashAscii a.headerBase64 maxHeader
  if !f2.isNone then
    return (f2, Mont.zero)
  if big then
    return (invalidInput, Mont.zero)
  let (f3, modulusF) := hashModulus modulus maxBits
  if !f3.isNone then
    return (f3, Mont.zero)
  if !v2 then
    let (f4, issF) := hashAscii a.issValue maxIss
    if !f4.isNone then
      return (f4, Mont.zero)
    return poseidonZk #[two0, two1, seed, maxEpoch, issF, frOfNat a.indexMod4.toUInt64, headerF, modulusF]
  let (f5, ext) := JwtBase64.decodeBits a.issValue a.indexMod4
  if !f5.isNone then
    return (f5, Mont.zero)
  let (f6, issF) := hashAscii ext maxIss
  if !f6.isNone then
    return (f6, Mont.zero)
  return poseidonZk #[two0, two1, seed, maxEpoch, issF, headerF, modulusF, frOfNat (bitLen modulus).toUInt64]

def verifyVersion (env : Env) (a : Authenticator) (modulus : ByteArray) (big : Bool) (p : Proof) (v2 : Bool) : Fail :=
  let (f, h) := allInputsHash a modulus big v2
  if !f.isNone then f
  else
    let key := if env.prod then Groth16.prodKey else if v2 then Groth16.testKeyV2 else Groth16.testKeyV1
    if Groth16.verify key (fr.leave h) p.a p.b p.c then success
    else general "Groth16 proof verify failed"

/-- `verify_zk_login(inputs, max_epoch, eph_pk, jwks, env, mode)`: `none` on success. -/
def verify (env : Env) (a : Authenticator) : Fail :=
  match env.jwks.lookup (normalizeIss a.iss) a.kid with
  | Option.none => jwkNotFound a.iss a.kid
  | some n =>
    match decodeModulus n with
    | Option.none => general "Invalid Base64 encoded jwk modulus"
    | some (modulus, big) =>
      match proofPoints a with
      | Option.none => invalidInput
      | some p =>
        if env.mode == 0 then verifyVersion env a modulus big p false
        else if env.mode == 2 then verifyVersion env a modulus big p true
        else
          let f := verifyVersion env a modulus big p true
          if f.isNone then success else verifyVersion env a modulus big p false

-- ------------------------------------------------------------------ helpers (Move natives, SDK)

/-- `gen_address_seed_with_salt_hash` with the salt hash a field element. -/
def addressSeedWithSaltHash (saltHash : Mont.Num) (name value aud : ByteArray) : Fail × Mont.Num := Id.run do
  let (f1, a) := hashAscii name 32
  if !f1.isNone then
    return (f1, Mont.zero)
  let (f2, b) := hashAscii value 115
  if !f2.isNone then
    return (f2, Mont.zero)
  let (f3, c) := hashAscii aud 145
  if !f3.isNone then
    return (f3, Mont.zero)
  return poseidonZk #[a, b, c, saltHash]

/-- `gen_address_seed(salt, name, value, aud)`. -/
def genAddressSeed (salt name value aud : ByteArray) : Fail × Mont.Num :=
  match Groth16.fromDecimal fr salt with
  | Option.none => (invalidInput, Mont.zero)
  | some s =>
    let (f, h) := poseidonZk #[s]
    if !f.isNone then (f, Mont.zero) else addressSeedWithSaltHash h name value aud

/-- `get_nonce(eph_pk_bytes, max_epoch, jwt_randomness)`: 27 base64url characters. -/
def nonce (ephPkBytes : ByteArray) (maxEpoch : UInt64) (randomness : ByteArray) : Fail × ByteArray :=
  if ephPkBytes.size == 0 then (tooShort 33, ByteArray.empty)
  else
    let (f, two0, two1) := splitToTwoFrs ephPkBytes[0]! (ephPkBytes.extract 1 ephPkBytes.size)
    if !f.isNone then (f, ByteArray.empty)
    else
      match Groth16.fromDecimal fr randomness with
      | Option.none => (invalidInput, ByteArray.empty)
      | some rnd =>
        let (_, h) := poseidonZk #[two0, two1, frOfNat maxEpoch, rnd]
        (success, JwtBase64.encodeUrl ((frBe h).extract 12 32))

/-- `verify_zk_login_iss(address, address_seed, iss)`: `none` when equal, InvalidProof if not. -/
def checkIss (addr seedDec iss : ByteArray) : Fail :=
  match Groth16.fromDecimal fr seedDec with
  | Option.none => invalidInput
  | some seed => if address iss (frBe seed) true == addr then success else invalidProof

/-- `verify_zk_login_id(address, name, value, aud, iss, salt_hash)`. -/
def checkId (addr name value aud iss saltHash : ByteArray) : Fail := Id.run do
  let (f1, a) := hashAscii name 32
  if !f1.isNone then
    return f1
  let (f2, b) := hashAscii value 115
  if !f2.isNone then
    return f2
  let (f3, c) := hashAscii aud 145
  if !f3.isNone then
    return f3
  match Groth16.fromDecimal fr saltHash with
  | Option.none => return invalidInput
  | some sh =>
    let (f4, seed) := poseidonZk #[a, b, c, sh]
    if !f4.isNone then
      return f4
    return if address iss (frBe seed) true == addr then success else invalidProof

end ZkLogin
