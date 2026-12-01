import Crypto.Blake2b
import Crypto.Sha256
import Crypto.Sha512
import Crypto.Keccak
import Crypto.Hmac
import Encoding.Zstd
import ConfJson

/-!
# Suite `hash`, for the hashes the client has

zui's `vectors/hash` (`tools/truth/crypto-hash`, fastcrypto and RustCrypto): `synthetic.tsv.zst`,
one vector per line (`algorithm<TAB>input...<TAB>output`; an input is hex, or `@<len>,<seed>`
for `len` bytes of a splitmix64 stream, the truth tool's `gen_bytes`), and `corpus-blobs.tsv.zst`, the
hashes of every corpus blob as a whole (`<seq>.chk<TAB>algorithm=hex...`).

The client implements BLAKE2b-256 (every Sui digest), SHA-256 (BLS hash-to-curve, ECDSA, TLS),
SHA-512 (Ed25519), Keccak-256 (ECDSA over Keccak), HMAC-SHA-256 and HKDF-SHA-256 (TLS); these are
compared. SHA-384, SHA3-256/512 and the SHA3-based HMAC/HKDF vectors are counted as not
applicable: the client has no such hash.
-/

namespace Conf.Hash

def tabFields (l : ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut s := 0
  for i in [0:l.size] do
    if l[i]! == 9 then
      out := out.push (l.extract s i)
      s := i + 1
  out := out.push (l.extract s l.size)
  return out

/-- The truth tool's generator: splitmix64 from `seed`, each output little-endian. -/
def splitmixBytes (len : Nat) (seed : UInt64) : ByteArray := Id.run do
  let mut s := seed
  let mut out := ByteArray.emptyWithCapacity (len + 8)
  while out.size < len do
    s := s + 0x9E3779B97F4A7C15
    let mut z := s
    z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
    z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
    z := z ^^^ (z >>> 31)
    for k in [0:8] do
      if out.size < len then
        out := out.push (z >>> (8 * k).toUInt64).toUInt8
  return out

/-- An argument: lowercase hex, or `@<len>,<seed>` (`len` bytes of `splitmixBytes`). -/
def unhex (b : ByteArray) : ByteArray := Id.run do
  if b.size > 0 && b[0]! == 64 then
    let mut comma := 0
    for i in [0:b.size] do
      if comma == 0 && b[i]! == 44 then
        comma := i
    return splitmixBytes (numAt b 1) (u64At b (comma + 1))
  return Hex.decode (String.fromUTF8! b)

def text (b : ByteArray) : String := String.fromUTF8! b

/-- The client's output for algorithm `alg` on the fields after it, or `none` when the client has
no such algorithm. -/
def compute (alg : String) (f : Array ByteArray) : Option String :=
  if alg == "blake2b256" then some (Hex.encode (Blake2b.hash256 (unhex f[1]!)))
  else if alg == "sha256" then some (Hex.encode (Sha256.hash (unhex f[1]!)))
  else if alg == "sha512" then some (Hex.encode (Sha512.hash (unhex f[1]!)))
  else if alg == "keccak256" then some (Hex.encode (Keccak.hash (unhex f[1]!)))
  else if alg == "hmac_sha256" then some (Hex.encode (Hmac.sha256 (unhex f[1]!) (unhex f[2]!)))
  else if alg == "hkdf_sha256_extract" then some (Hex.encode (Hkdf.extract (unhex f[1]!) (unhex f[2]!)))
  else if alg == "hkdf_sha256_expand" then
    let len := numAt f[3]! 0
    some (if len > 255 * 32 then "ERR" else Hex.encode (Hkdf.expand (unhex f[1]!) (unhex f[2]!) len))
  else none

structure Counts where
  items : Nat
  differ : Nat
  notApplicable : Nat
  deriving Inhabited

/-- The synthetic vectors (`synthetic.tsv.zst`). -/
def synthetic (path : String) : IO Counts := do
  let z ← IO.FS.readBinFile path
  let (raw, why) := Zstd.decompress z
  let mut c : Counts := ⟨0, 0, 0⟩
  if why != "" then
    IO.println s!"DIFF hash {path}: does not decompress: {why}"
    return ⟨1, 1, 0⟩
  for l in lines raw do
    let f := tabFields l
    let alg := text f[0]!
    match compute alg f with
    | none => c := { c with notApplicable := c.notApplicable + 1 }
    | some got =>
      let want := text f[f.size - 1]!
      c := { c with items := c.items + 1 }
      if got != want then
        c := { c with differ := c.differ + 1 }
        IO.println s!"DIFF hash {alg} {String.fromUTF8! (l.extract 0 (if l.size < 120 then l.size else 120))}: got {got}"
  return c

/-- The lines `k`, `k + n`, `k + 2n`, ... of `corpus-blobs.tsv.zst`: every hash the client has of
each whole blob. -/
def blobs (corpus : String) (k n : Nat) : IO Counts := do
  let z ← IO.FS.readBinFile (corpus ++ "/vectors/hash/corpus-blobs.tsv.zst")
  let (raw, why) := Zstd.decompress z
  let mut c : Counts := ⟨0, 0, 0⟩
  if why != "" then
    IO.println s!"DIFF hash corpus-blobs: does not decompress: {why}"
    return ⟨1, 1, 0⟩
  let ls := lines raw
  let mut i := k
  while i < ls.size do
    let f := tabFields ls[i]!
    let name := text f[0]!
    let b ← IO.FS.readBinFile s!"{corpus}/chk/{name}"
    for j in [1:f.size] do
      let kv := f[j]!
      let mut eq := 0
      for p in [0:kv.size] do
        if eq == 0 && kv[p]! == 61 then
          eq := p
      let alg := text (kv.extract 0 eq)
      let want := text (kv.extract (eq + 1) kv.size)
      let got : Option String :=
        if alg == "blake2b256" then some (Hex.encode (Blake2b.hash256 b))
        else if alg == "sha256" then some (Hex.encode (Sha256.hash b))
        else if alg == "sha512" then some (Hex.encode (Sha512.hash b))
        else if alg == "keccak256" then some (Hex.encode (Keccak.hash b))
        else none
      match got with
      | none => c := { c with notApplicable := c.notApplicable + 1 }
      | some g =>
        c := { c with items := c.items + 1 }
        if g != want then
          c := { c with differ := c.differ + 1 }
          IO.println s!"DIFF hash corpus-blobs {name} {alg}: want {want} got {g}"
    i := i + n
  return c

end Conf.Hash
