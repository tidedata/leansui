import Sys
import Net.Ip
import Tiles

/-! Command-line helpers shared by the `leansui` commands. -/

namespace Args

def die (msg : String) : IO Unit := do
  IO.eprintln s!"leansui: {msg}"
  Sys.exit 1

/-- True when `s` is a non-empty run of decimal digits short enough not to overflow. -/
def isNumber (s : String) : Bool := Id.run do
  let b := s.toUTF8
  if b.size == 0 || b.size > 18 then
    return false
  for c in b do
    if c < 48 || c > 57 then
      return false
  return true

def number (name value : String) : IO Nat := do
  if !(isNumber value) then
    die s!"{name} expects a number, got '{value}'"
  return value.toNat!

/-- `PORT` or `IP:PORT` (loopback without an IP), packed; 0 when malformed. -/
def parseListen (v : String) : UInt64 := Id.run do
  let b := v.toUTF8
  let mut colon := b.size
  for i in [0:b.size] do
    if b[i]! == 58 then
      colon := i
  let portText := if colon == b.size then v else String.fromUTF8! (b.extract (colon + 1) b.size)
  if !(isNumber portText) then
    return 0
  let port := portText.toNat!
  if port == 0 || port > 65535 then
    return 0
  if colon == b.size then
    return packAddr 0x7F000001 port.toUInt16
  let host := String.fromUTF8! (b.extract 0 colon)
  let ip := Ip.parse host
  if ip == 0 && host != "0.0.0.0" then
    return 0
  return packAddr ip port.toUInt16

/-- `rename(2)`. -/
def rename (src dst : String) : IO Bool := do
  let a := src.toUTF8.push 0
  let b := dst.toUTF8.push 0
  let r ← Sys.syscall 82 (Unsafe.addr a + 24) (Unsafe.addr b + 24) 0 0 0 0
  return !(Sys.isErr r)

end Args
