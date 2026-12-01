import Fast
import Encoding.Hex
import Crypto.AesGcm

/-! Verifies the AArch64 hardware crypto intrinsics (`Fast.crc32cSlice`, `Fast.aes128Block`,
`Fast.aes128Ctr`, `Fast.ghashBlocks`) against their plain-Lean `Fast.Ref.*` definitions across
every length/alignment/offset edge case, counter wraparound, and COW (shared refcount > 1) inputs. -/

def pseudoBytes (seed n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt64 := seed.toUInt64 + 0x9E3779B97F4A7C15
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    out := out.push (x >>> 32).toUInt8
  return out

def rk176Of (key : ByteArray) : ByteArray := Id.run do
  let rk := AesGcm.expandKey key
  let mut out := ByteArray.emptyWithCapacity 176
  for i in [0:44] do
    let w := rk[i]!
    out := out.push (w >>> 24).toUInt8
    out := out.push (w >>> 16).toUInt8
    out := out.push (w >>> 8).toUInt8
    out := out.push w.toUInt8
  return out

def baEq (a b : ByteArray) : Bool :=
  a.size == b.size && Fast.sameAt a 0 b 0 a.size

def main : IO Unit := do
  -- 1. CRC-32C: check standard "123456789" vector (0xE3069283) + all lengths 0..135 + offsets
  let checkVec := "123456789".toUTF8
  let crcVec := (Fast.crc32cSlice 0xFFFFFFFF checkVec 0 checkVec.size) ^^^ 0xFFFFFFFF
  let crcVecRef := (Fast.Ref.crc32cSlice 0xFFFFFFFF checkVec 0 checkVec.size) ^^^ 0xFFFFFFFF
  let mut crcDiffs := 0
  if crcVec != 0xE3069283 || crcVec != crcVecRef then
    crcDiffs := crcDiffs + 1
  let buf := pseudoBytes 1 200
  for len in [0:136] do
    for off in [0:17] do
      let seed : UInt32 := (len * 0x10001 + off * 37).toUInt32
      let a := Fast.crc32cSlice seed buf off len
      let b := Fast.Ref.crc32cSlice seed buf off len
      if a != b then
        crcDiffs := crcDiffs + 1
  -- Past-end offset / clamping
  if Fast.crc32cSlice 0x12345678 buf 250 10 != 0x12345678 then
    crcDiffs := crcDiffs + 1
  if Fast.crc32cSlice 0x12345678 buf 190 50 != Fast.Ref.crc32cSlice 0x12345678 buf 190 50 then
    crcDiffs := crcDiffs + 1
  IO.println s!"crc32c: vec={Hex.encode (Fast.push32 ByteArray.empty crcVec.toUInt64)} diffs={crcDiffs}"

  -- 2. AES-128 block: FIPS 197 Appendix B vector + 32 random blocks at varying offsets
  let fipsKey := Hex.decode "2b7e151628aed2a6abf7158809cf4f3c"
  let fipsPt := Hex.decode "3243f6a8885a308d313198a2e0370734"
  let fipsRk := rk176Of fipsKey
  let fipsCt := Fast.aes128Block fipsRk fipsPt 0
  let fipsCtRef := Fast.Ref.aes128Block fipsRk fipsPt 0
  let mut aesBlkDiffs := 0
  if Hex.encode fipsCt != "3925841d02dc09fbdc118597196a0b32" || !baEq fipsCt fipsCtRef then
    aesBlkDiffs := aesBlkDiffs + 1
  for off in [0:32] do
    let a := Fast.aes128Block fipsRk buf off
    let b := Fast.Ref.aes128Block fipsRk buf off
    if !baEq a b then
      aesBlkDiffs := aesBlkDiffs + 1
  IO.println s!"aes128Block: fips={Hex.encode fipsCt} diffs={aesBlkDiffs}"

  -- 3. AES-128-CTR: lengths 0..140, counter wraparound (0xFFFFFFFE), and shared COW input
  let iv := pseudoBytes 7 12
  let mut ctrDiffs := 0
  for len in [0:141] do
    let pt := pseudoBytes (100 + len) len
    let ptSnap := pt.extract 0 pt.size
    let a := Fast.aes128Ctr fipsRk iv 0xFFFFFFFE pt
    let b := Fast.Ref.aes128Ctr fipsRk iv 0xFFFFFFFE pt
    if !baEq a b then
      ctrDiffs := ctrDiffs + 1
    -- Verify COW preserved `pt` untouched when referenced twice (above `a` and `b`)
    if !baEq pt ptSnap then
      ctrDiffs := ctrDiffs + 1
  IO.println s!"aes128Ctr: lengths=141 diffs={ctrDiffs}"

  -- 4. GHASH: 0..12 blocks at varying offsets, nonzero initial X, shared COW X
  let h16 := Fast.aes128Block fipsRk (Fast.zeroed 16 16) 0
  let mut ghashDiffs := 0
  for nb in [0:13] do
    for off in [0:9] do
      let x0 := pseudoBytes (500 + nb * 17 + off) 16
      let xSnap := x0.extract 0 16
      let a := Fast.ghashBlocks h16 x0 buf off nb
      let b := Fast.Ref.ghashBlocks h16 x0 buf off nb
      if !baEq a b then
        ghashDiffs := ghashDiffs + 1
      if !baEq x0 xSnap then
        ghashDiffs := ghashDiffs + 1
  IO.println s!"ghash: blocks=0..12 diffs={ghashDiffs}"
