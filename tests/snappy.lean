import Encoding.Snappy
import Encoding.Hex

def mkData (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt64 := 0x123456789ABCDEF0
  for i in [0:n] do
    if i % 3 == 0 then
      x := x * 6364136223846793005 + 1442695040888963407
      out := out.push (x >>> 56).toUInt8
    else
      out := out.push (i % 11).toUInt8
  return out

def main : IO Unit := do
  -- Known Rust snap 1.1.0 reference vectors
  let vEmptyBlock := Hex.encode (Snappy.compressBlock ByteArray.empty)
  let vEmptyFrame := Hex.encode (Snappy.compressFrame ByteArray.empty)
  let b12 := (ByteArray.emptyWithCapacity 1).push 0x12
  let v12Block := Hex.encode (Snappy.compressBlock b12)
  let v12Frame := Hex.encode (Snappy.compressFrame b12)
  let b00 := (ByteArray.emptyWithCapacity 1).push 0x00
  let v00Frame := Hex.encode (Snappy.compressFrame b00)
  IO.println s!"empty block={vEmptyBlock} frame={vEmptyFrame}"
  IO.println s!"0x12 block={v12Block} frame={v12Frame}"
  IO.println s!"0x00 frame={v00Frame}"

  -- Raw block + framed round-trips across sizes
  let sizes : Array Nat := #[0, 1, 15, 16, 17, 64, 1000, 65536, 70000]
  let mut blockOk := 0
  let mut frameOk := 0
  for i in [0:sizes.size] do
    let n := sizes[i]!
    let src := mkData n
    let cb := Snappy.compressBlock src
    let blOk := match Snappy.blockLen cb with | some v => v == n | none => false
    let db := Snappy.decompressBlock cb (n + 16)
    if blOk && db.err == "" && db.data == src then
      blockOk := blockOk + 1
    let cf := Snappy.compressFrame src
    let df := Snappy.decompressFrame cf (n + 16)
    if df.err == "" && df.data == src then
      frameOk := frameOk + 1
  IO.println s!"roundtrip block={blockOk}/{sizes.size} frame={frameOk}/{sizes.size}"

  -- Repeated compressible string (uses compressed chunk 0x00)
  let rep := "hello hello hello hello hello hello hello hello hello hello".toUTF8
  let repFrame := Snappy.compressFrame rep
  let repDec := Snappy.decompressFrame repFrame 1024
  IO.println s!"compressed chunk type={repFrame[10]!} ok={repDec.err == "" && repDec.data == rep} len={repFrame.size}"

  -- Skippable chunk (0x80) inside framed stream is ignored
  let mut withSkip := ByteArray.emptyWithCapacity (repFrame.size + 7)
  withSkip := withSkip ++ Snappy.streamIdentifier
  withSkip := withSkip.push 0x80; withSkip := withSkip.push 3; withSkip := withSkip.push 0; withSkip := withSkip.push 0
  withSkip := withSkip.push 1; withSkip := withSkip.push 2; withSkip := withSkip.push 3
  withSkip := withSkip ++ repFrame.extract 10 repFrame.size
  let skipDec := Snappy.decompressFrame withSkip 1024
  IO.println s!"skippable ok={skipDec.err == "" && skipDec.data == rep}"

  -- Error paths: bad header, bad CRC, unsupported chunk, maxOut exceeded
  let badHdr := Snappy.decompressFrame (Hex.decode "010500000931166c12") 1024
  let badCrc := Snappy.decompressFrame (repFrame.set! 14 (repFrame[14]! ^^^ 1)) 1024
  let badChunk := Snappy.decompressFrame (Snappy.streamIdentifier ++ Hex.decode "02000000") 1024
  let tooBig := Snappy.decompressFrame repFrame 10
  IO.println s!"errors: hdr={badHdr.err} crc={badCrc.err} chunk={badChunk.err} maxOut={tooBig.err}"
