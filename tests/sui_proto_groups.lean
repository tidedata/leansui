import Sui.Convert
import Encoding.Hex

/-! Protobuf groups (wire types 3 and 4) in the archive's `sui.rpc.v2.Checkpoint`.

prost skips a group only when its field number is unknown to the message. For a field it decodes,
the generated `merge_field` calls `uint64::merge`, `string::merge` or `message::merge`, and each
first checks the wire type (`check_wire_type`): a group there is "invalid wire type: StartGroup",
and `Checkpoint::decode` fails. So the converter must refuse a group wherever the number is one it
decodes, at the top and in the nested messages, and still skip one whose number it does not. -/

open Sui

def main : IO Unit := do
  let z ← IO.FS.readBinFile "tests/fixtures/binpb/342451158.binpb.zst"
  let (p, _) := Zstd.decompress z
  IO.println s!"342451158 as it is: {let r := protoToBlob p; if r.err == "" then s!"a {r.blob.size}-byte blob" else r.err}"

  -- Protobuf.next gives a group as a field of wire type 3 over the group's contents
  let g := Hex.decode "0b080110020c1805"
  let (r1, f1) := Protobuf.next g (Protobuf.Reader.over g 0 g.size)
  match f1 with
  | none => IO.println s!"a group, then field 3: no field (bad {r1.bad})"
  | some x => IO.println s!"a group, then field 3: field {x.number}, wire {x.wire}, bytes {x.off} to {x.off + x.len}"
  let (r2, f2) := Protobuf.next g r1
  match f2 with
  | none => IO.println s!"and then: no field (bad {r2.bad})"
  | some x => IO.println s!"and then: field {x.number}, wire {x.wire}, value {x.varint}"
  let (r3, f3) := Protobuf.next g r2
  IO.println s!"and then: {if f3.isSome then "a field" else "the end"} (bad {r3.bad})"
  let open_ := Hex.decode "0b0801"
  let (r4, f4) := Protobuf.next open_ (Protobuf.Reader.over open_ 0 open_.size)
  IO.println s!"a group that is never closed: {if f4.isSome then "a field" else "no field"} (bad {r4.bad})"

  let cases : Array (String × String) := #[
    ("sequence_number (1) as an empty group", "0b0c"),
    ("digest (2) as an empty group", "1314"),
    ("summary (3) as an empty group", "1b1c"),
    ("signature (4) as an empty group", "2324"),
    ("contents (5) as an empty group", "2b2c"),
    ("a transaction (6) as an empty group", "3334"),
    ("objects (7) as an empty group", "3b3c"),
    ("an unknown field (8) as a group holding field 1", "43080144"),
    ("a summary whose bcs (1) is a group", "1a020b0c"),
    ("a summary whose bcs holds its name (1) as a group", "1a040a020b0c"),
    ("a summary whose bcs holds its value (2) as a group", "1a040a021314"),
    ("a summary whose bcs holds an unknown group (3)", "1a040a021b1c"),
    ("a summary holding an unknown group (9)", "1a024b4c"),
    ("a signature whose epoch (1) is a group", "22020b0c"),
    ("a signature whose signature (2) is a group", "22021314"),
    ("a signature whose bitmap (3) is a group", "22021b1c"),
    ("contents whose bcs (1) is a group", "2a020b0c"),
    ("a transaction whose transaction (2) is a group", "32021314"),
    ("a transaction whose effects (4) are a group", "32022324"),
    ("a transaction whose events (5) are a group", "32022b2c"),
    ("a transaction whose effects hold field 15 as a group", "320422027b7c"),
    ("a transaction holding an unknown group (3)", "32021b1c"),
    ("an object set whose object (1) is a group", "3a020b0c"),
    ("an object set holding an unknown group (2)", "3a021314")]
  -- each after the checkpoint's fields; the first eight (the checkpoint's own fields) before them too
  for i in [0:cases.size] do
    let c := cases[i]!
    let after := protoToBlob (p ++ Hex.decode c.2)
    let last := if after.err == "" then "accepted" else after.err
    if i < 8 then
      let before := protoToBlob ((Hex.decode c.2) ++ p)
      IO.println s!"{c.1}: first {if before.err == "" then "accepted" else before.err}; last {last}"
    else
      IO.println s!"{c.1}: {last}"
