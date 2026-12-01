/-!
# fastcrypto's errors, as zkLogin returns them

A mirror of `fastcrypto::error::FastCryptoError` for the zkLogin, Groth16 and Poseidon code
(zui `src/crypto/zk/errors.zig`). The conformance suites compare `debug` with Rust's
`format!("{:?}", e)` byte for byte, so messages keep their exact text.
-/

namespace ZkFail

/-- `kind`: 0 none (success), 1 InvalidInput, 2 InvalidProof, 3 InvalidSignature,
4 InputLengthWrong(n), 5 InputTooShort(n), 6 InputTooLong(n), 7 GeneralError(msg). -/
structure Fail where
  kind : Nat
  n : Nat
  msg : ByteArray
  deriving Inhabited

def success : Fail := ⟨0, 0, ByteArray.empty⟩
def invalidInput : Fail := ⟨1, 0, ByteArray.empty⟩
def invalidProof : Fail := ⟨2, 0, ByteArray.empty⟩
def invalidSignature : Fail := ⟨3, 0, ByteArray.empty⟩
def lengthWrong (n : Nat) : Fail := ⟨4, n, ByteArray.empty⟩
def tooShort (n : Nat) : Fail := ⟨5, n, ByteArray.empty⟩
def tooLong (n : Nat) : Fail := ⟨6, n, ByteArray.empty⟩
def general (msg : String) : Fail := ⟨7, 0, msg.toUTF8⟩
def generalBytes (msg : ByteArray) : Fail := ⟨7, 0, msg⟩

def Fail.isNone (f : Fail) : Bool := f.kind == 0

/-- `GeneralError("JWK not found ({iss} - {kid})")`. -/
def jwkNotFound (iss kid : ByteArray) : Fail :=
  generalBytes ("JWK not found (".toUTF8 ++ iss ++ " - ".toUTF8 ++ kid ++ ")".toUTF8)

def hexDigit (n : UInt8) : UInt8 := if n < 10 then 48 + n else 87 + n

/-- Rust `str::escape_debug` inside a Debug string literal, with zui's ASCII rules (other bytes
pass through, which is Rust's output for printable characters). -/
def escapeDebug (s : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (s.size + 8)
  for c in s do
    if c == 34 then
      out := (out.push 92).push 34
    else if c == 92 then
      out := (out.push 92).push 92
    else if c == 10 then
      out := (out.push 92).push 110
    else if c == 13 then
      out := (out.push 92).push 114
    else if c == 9 then
      out := (out.push 92).push 116
    else if c == 0 then
      out := (out.push 92).push 48
    else if c < 32 || c == 127 then
      out := out ++ "\\u{".toUTF8
      if c >= 16 then
        out := out.push (hexDigit (c >>> 4))
      out := (out.push (hexDigit (c &&& 15))).push 125
    else
      out := out.push c
  return out

/-- Rust `{:?}` of the error value. -/
def Fail.debug (f : Fail) : String :=
  if f.kind == 0 then "None"
  else if f.kind == 1 then "InvalidInput"
  else if f.kind == 2 then "InvalidProof"
  else if f.kind == 3 then "InvalidSignature"
  else if f.kind == 4 then "InputLengthWrong(" ++ toString f.n ++ ")"
  else if f.kind == 5 then "InputTooShort(" ++ toString f.n ++ ")"
  else if f.kind == 6 then "InputTooLong(" ++ toString f.n ++ ")"
  else "GeneralError(\"" ++ String.fromUTF8! (escapeDebug f.msg) ++ "\")"

end ZkFail
