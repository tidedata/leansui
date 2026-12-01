import Sui.Convert
import Crypto.Sha256
import Encoding.Hex

/-! The archive's protobuf, converted to the checkpoint blob.

Each `tests/fixtures/binpb/<seq>.binpb.zst` (zstd-compressed `sui.rpc.v2.Checkpoint`, as Mysten's
archive serves it) is decompressed (`Encoding.Zstd`), taken apart (`Encoding.Protobuf`) and
reassembled into `0x01 ++ BCS(CheckpointData)` (`Sui.Convert`); the result must be byte for byte
the `.chk` zui made from the same proto. Then a few damaged protos must be refused. -/

open Sui

def seqs : Array String := #["342451157", "342451158", "342451159", "342451160", "342451161"]

def putVarint (b0 : ByteArray) (v0 : Nat) : ByteArray := Id.run do
  let mut b := b0
  let mut v := v0
  while v >= 128 do
    b := b.push (v % 128 + 128).toUInt8
    v := v / 128
  return b.push v.toUInt8

/-- The first object message in the checkpoint's object set (field 7, then field 1), as bytes. -/
def firstObject (p : ByteArray) : ByteArray := Id.run do
  let mut r := Protobuf.Reader.over p 0 p.size
  while true do
    let (r2, f) := Protobuf.next p r
    r := r2
    match f with
    | none => return ByteArray.empty
    | some x =>
      if x.number == 7 then
        let (_, g) := Protobuf.next p (Protobuf.Reader.over p x.off x.len)
        match g with
        | none => return ByteArray.empty
        | some y => return p.extract y.off (y.off + y.len)
  return ByteArray.empty

def main : IO Unit := do
  let mut same := 0
  for s in seqs do
    let z ← IO.FS.readBinFile s!"tests/fixtures/binpb/{s}.binpb.zst"
    let want ← IO.FS.readBinFile s!"tests/fixtures/chk/{s}.chk"
    let t0 ← IO.monoMsNow
    let r := archiveToBlob z
    let t1 ← IO.monoMsNow
    let ok := r.err == "" && r.blob == want
    if ok then
      same := same + 1
    IO.println s!"{s}: {z.size}-byte archive file to a {r.blob.size}-byte blob: {if ok then "identical to the .chk" else s!"DIFFERENT ({r.err}, want {want.size} bytes)"}"
    IO.eprintln s!"{s}: {t1 - t0} ms"
  IO.println s!"{same} of {seqs.size} converted blobs are identical to zui's"

  -- damaged protos: cut short, a bad wire type, a summary that is not length-delimited
  let z ← IO.FS.readBinFile "tests/fixtures/binpb/342451158.binpb.zst"
  let (p, _) := Zstd.decompress z
  let cut := protoToBlob (p.extract 0 (p.size - 7))
  IO.println s!"cut short by 7 bytes: {if cut.err == "" then "accepted" else cut.err}"
  let wire := protoToBlob ((ByteArray.empty.push 0x0f) ++ p)
  IO.println s!"a field of wire type 7 first: {if wire.err == "" then "accepted" else wire.err}"
  let scalar := protoToBlob (((ByteArray.empty.push 0x18).push 1) ++ p)
  IO.println s!"a summary sent as a varint: {if scalar.err == "" then "accepted" else scalar.err}"
  let none_ := protoToBlob ByteArray.empty
  IO.println s!"an empty message: {if none_.err == "" then "accepted" else none_.err}"
  -- what prost refuses too: a tenth varint byte above 1, field 0 inside a group, and
  -- Checkpoint.digest (2) that is not a length-delimited UTF-8 string
  let cases : Array (String × String) := #[
    ("a varint whose tenth byte is 0x7f", "a006ffffffffffffffffff7f"),
    ("a varint whose tenth byte is 0x01", "a006ffffffffffffffffff01"),
    ("field 0 inside a group", "ab060000ac06"),
    ("a group holding field 1", "ab060800ac06"),
    ("digest as a varint", "1005"),
    ("digest of bytes that are not UTF-8", "1202fffe"),
    ("digest \"abc\"", "1203616263")]
  for c in cases do
    let r := protoToBlob (p ++ Hex.decode c.2)
    IO.println s!"{c.1} after the checkpoint's fields: {if r.err == "" then "accepted" else r.err}"

  -- an object set padded with copies of one object: the same blob, and no search through the
  -- copies for each of the effects' keys
  let z160 ← IO.FS.readBinFile "tests/fixtures/binpb/342451160.binpb.zst"
  let (p160, _) := Zstd.decompress z160
  let obj := firstObject p160
  let mut inner := ByteArray.empty
  for _ in [0:20000] do
    inner := putVarint (inner.push 0x0a) obj.size ++ obj
  let padded := putVarint (p160.push 0x3a) inner.size ++ inner
  let t0 ← IO.monoMsNow
  let plain := protoToBlob p160
  let t1 ← IO.monoMsNow
  let pad := protoToBlob padded
  let t2 ← IO.monoMsNow
  IO.println s!"160 with 20000 more copies of a {obj.size}-byte object ({padded.size} bytes): {if pad.err == "" then "converted" else pad.err}, the same blob: {pad.blob == plain.blob}"
  IO.eprintln s!"160: {t1 - t0} ms; padded: {t2 - t1} ms"
