import Crypto.Sha256

/-!
# HMAC-SHA256 (RFC 2104) and HKDF-SHA256 (RFC 5869)

What TLS 1.3's key schedule is made of (RFC 8446, section 7.1): HKDF's two
halves, and `expandLabel`, which wraps a label and a context into HKDF's
`info`. Both cipher suites the client offers use SHA-256, so nothing here
is generic over the hash.
-/

namespace Hmac

/-- `key` padded (or first hashed, if it is longer than a block) to 64 bytes and XORed with `pad`. -/
def keyBlock (key : ByteArray) (pad : UInt8) : ByteArray := Id.run do
  let k := if key.size > 64 then Sha256.hash key else key
  let mut out := ByteArray.emptyWithCapacity 128
  for i in [0:64] do
    out := out.push ((if i < k.size then k[i]! else 0) ^^^ pad)
  return out

/-- HMAC-SHA256 of `msg` under `key`: 32 bytes. -/
def sha256 (key msg : ByteArray) : ByteArray :=
  let inner := Sha256.hash (keyBlock key 0x36 ++ msg)
  Sha256.hash (keyBlock key 0x5c ++ inner)

end Hmac

namespace Hkdf

/-- HKDF-Extract: a pseudorandom key from input keying material and a salt (empty means 32 zero bytes,
which HMAC treats the same). -/
def extract (salt ikm : ByteArray) : ByteArray := Hmac.sha256 salt ikm

/-- HKDF-Expand: `len` bytes (at most 255 × 32) from a pseudorandom key and `info`. -/
def expand (prk info : ByteArray) (len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (len + 32)
  let mut t := ByteArray.empty
  let mut i : Nat := 1
  while out.size < len && i < 256 do
    let mut msg := t ++ info
    msg := msg.push i.toUInt8
    t := Hmac.sha256 prk msg
    out := out ++ t
    i := i + 1
  return out.extract 0 len

/-- TLS 1.3's `HkdfLabel`: the output length, "tls13 " ++ `label`, and `context`, each length-prefixed. -/
def label (lbl : String) (context : ByteArray) (len : Nat) : ByteArray := Id.run do
  let full := "tls13 ".toUTF8 ++ lbl.toUTF8
  let mut info := ByteArray.emptyWithCapacity (4 + full.size + context.size)
  info := info.push (len >>> 8).toUInt8
  info := info.push len.toUInt8
  info := info.push full.size.toUInt8
  info := info ++ full
  info := info.push context.size.toUInt8
  return info ++ context

/-- HKDF-Expand-Label (RFC 8446, section 7.1). -/
def expandLabel (secret : ByteArray) (lbl : String) (context : ByteArray) (len : Nat) : ByteArray :=
  expand secret (label lbl context len) len

/-- Derive-Secret: `expandLabel` with the transcript hash as context, 32 bytes. -/
def deriveSecret (secret : ByteArray) (lbl : String) (transcriptHash : ByteArray) : ByteArray :=
  expandLabel secret lbl transcriptHash 32

end Hkdf
