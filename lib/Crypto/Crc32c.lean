import Fast

/-!
# CRC-32C (Castagnoli)

Reflected polynomial `0x82F63B78`, initial `0xFFFFFFFF`, final XOR `0xFFFFFFFF`.
Used by Snappy framing (Anemo P2P RPC) and persistent store checksums.
-/

namespace Crc32c

def poly : UInt32 := 0x82F63B78

/-- Single-byte lookup table (256 entries). -/
def table0 : Array UInt32 := Id.run do
  let mut t : Array UInt32 := Array.emptyWithCapacity 256
  for i in [0:256] do
    let mut c : UInt32 := i.toUInt32
    for _ in [0:8] do
      if (c &&& 1) != 0 then
        c := (c >>> 1) ^^^ poly
      else
        c := c >>> 1
    t := t.push c
  return t

/-- Portable table-driven CRC-32C update over `b[off, off + len)`. -/
def updateSliceSoft (crc0 : UInt32) (b : ByteArray) (off len : Nat) : UInt32 := Id.run do
  let mut crc := crc0
  let stop := if off + len <= b.size then off + len else b.size
  let mut i := off
  while i < stop do
    let idx := ((crc ^^^ b[i]!.toUInt32) &&& 0xFF).toNat
    crc := table0[idx]! ^^^ (crc >>> 8)
    i := i + 1
  return crc

/-- Updates a running pre-inverted CRC-32C over `b[off, off + len)`. -/
def updateSlice (crc0 : UInt32) (b : ByteArray) (off len : Nat) : UInt32 :=
  if Fast.a64 && Fast.crc32 then
    Fast.crc32cSlice crc0 b off len
  else
    updateSliceSoft crc0 b off len

/-- CRC-32C of `b[off, off + len)`. -/
def hashSlice (b : ByteArray) (off len : Nat) : UInt32 :=
  (updateSlice 0xFFFFFFFF b off len) ^^^ 0xFFFFFFFF

/-- Portable table-driven CRC-32C of `b`. -/
def hashSoft (b : ByteArray) : UInt32 :=
  (updateSliceSoft 0xFFFFFFFF b 0 b.size) ^^^ 0xFFFFFFFF

/-- CRC-32C of `b`. -/
def hash (b : ByteArray) : UInt32 :=
  hashSlice b 0 b.size

/-- Snappy framed stream masked CRC-32C: `((crc >> 15) | (crc << 17)) + 0xa282ead8`. -/
def mask (crc : UInt32) : UInt32 :=
  (((crc >>> 15) ||| (crc <<< 17)) + 0xA282EAD8)

end Crc32c
