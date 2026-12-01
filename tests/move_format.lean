import Move.Format
import Sui.Protocol
import Sui.Checkpoint
import Fast

/-!
# Move Binary Format Deserializer, Bounds Checker, and Serializer Tests

1. Extracts every Move CompiledModule from the Sui genesis framework packages inside
   `tests/fixtures/chk/0.chk`, deserializes each under both protocol v1 and v142 configs,
   checks self-module names and table counts, and verifies byte-exact round-trip
   re-serialization (`Move.Format.serialize m m.version == bytes`).
2. Tests malformed/negative cases, version gates, unpublishable magic, table-header errors,
   type-parameter index limit profile (LEGACY 65536 vs V1 65535), bounds-checker errors with
   exact `IndexKind` and `OffsetEntry`, deprecated global storage ops, and v7 enum/variant
   opcodes + jump tables round-trip.
-/

open Move.Format
open Sui

def bytesOf (xs : Array Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity xs.size
  for i in [0:xs.size] do
    b := b.push xs[i]!.toUInt8
  return b

def bytesEq (a b : ByteArray) : Bool :=
  a.size == b.size && Fast.sameAt a 0 b 0 a.size

def errSummary (res : DeserializeResult) : String :=
  match res with
  | .ok m => s!"ok(v={m.version},pub={m.publishable},mods={m.moduleHandles.size})"
  | .err e =>
    let idxStr :=
      if e.indices.size > 0 then
        s!" idx=({IndexKind.name e.indices[0]!.kind},{e.indices[0]!.idx})"
      else ""
    let offStr :=
      if e.offsets.size > 0 then
        s!" off=({e.offsets[0]!.fdef},{e.offsets[0]!.offset})"
      else ""
    s!"err({StatusCode.name e.major}={e.major}{idxStr}{offStr})"

/-- Minimal valid Move v6 module: 1 module handle (addr 0, name 0 = "m"). -/
def minimalV6Module : CompiledModule :=
  let m0 := CompiledModule.empty VERSION_6 true 0
  let addr0 := Id.run do
    let mut b := ByteArray.emptyWithCapacity 32
    for _ in [0:31] do b := b.push 0
    return b.push 1
  { m0 with
    moduleHandles := #[⟨0, 0⟩],
    identifiers := #["m".toUTF8],
    addressIdentifiers := #[addr0] }

/-- Minimal valid Move v7 module with an enum, variant handles, jump table, and v7 opcodes. -/
def minimalV7EnumModule : CompiledModule :=
  let m0 := CompiledModule.empty VERSION_7 true 0
  let addr0 := Id.run do
    let mut b := ByteArray.emptyWithCapacity 32
    for _ in [0:31] do b := b.push 0
    return b.push 2
  -- Signatures: 0 = [], 1 = [Datatype(0)]
  let sigEmpty : Array SignatureToken := #[]
  let sigEnum : Array SignatureToken := #[#[⟨TokenTag.datatype, 0, 0⟩]]
  let code : Array Bytecode := #[
    ⟨Opcode.packVariant, 0, 0⟩,
    ⟨Opcode.stLoc, 0, 0⟩,
    ⟨Opcode.immBorrowLoc, 0, 0⟩,
    ⟨Opcode.variantSwitch, 0, 0⟩,
    ⟨Opcode.moveLoc, 0, 0⟩,
    ⟨Opcode.unpackVariant, 0, 0⟩,
    ⟨Opcode.ret, 0, 0⟩,
    ⟨Opcode.moveLoc, 0, 0⟩,
    ⟨Opcode.unpackVariant, 1, 0⟩,
    ⟨Opcode.ret, 0, 0⟩
  ]
  let jt : JumpTable := ⟨0, #[4, 7]⟩
  let cu : CodeUnit := ⟨1, code, #[jt]⟩
  { m0 with
    moduleHandles := #[⟨0, 0⟩],
    datatypeHandles := #[⟨0, 1, AbilitySet.dropBit, #[]⟩],
    functionHandles := #[⟨0, 2, 0, 0, #[]⟩],
    signatures := #[sigEmpty, sigEnum],
    identifiers := #["e_mod".toUTF8, "MyEnum".toUTF8, "f".toUTF8, "A".toUTF8, "B".toUTF8],
    addressIdentifiers := #[addr0],
    enumDefs := #[⟨0, #[⟨3, #[]⟩, ⟨4, #[]⟩]⟩],
    variantHandles := #[⟨0, 0⟩, ⟨0, 1⟩],
    functionDefs := #[⟨0, Visibility.publicVis, false, #[], some cu⟩] }

def testGenesisPackages : IO Unit := do
  let blob ← IO.FS.readBinFile "tests/fixtures/chk/0.chk"
  let r := index blob
  if r.err != 0 then
    IO.println s!"genesis index error: {Bcs.errName r.err}"
    return
  let cfgV1 := Sui.Protocol.binaryConfig 1 none
  let cfgV142 := Sui.Protocol.binaryConfig 142 none
  let mut pkgCount : Nat := 0
  let mut modCount : Nat := 0
  let mut okV1 : Nat := 0
  let mut okV142 : Nat := 0
  let mut nameMatch : Nat := 0
  let mut roundTripOk : Nat := 0
  let mut totalStructs : Nat := 0
  let mut totalFns : Nat := 0
  let mut totalBytecodes : Nat := 0
  for oi in [0:r.idx.objs.size] do
    let sp := r.idx.objs[oi]!
    -- Data::MovePackage has enum tag 1 at sp.off
    if Bcs.u8At blob sp.off == 1 then
      pkgCount := pkgCount + 1
      -- Skip tag (1) + ObjectID (32) + version u64 (8) = 41 bytes
      let mn := Bcs.length blob (Bcs.start (sp.off + 41))
      let mut c := mn.cur
      for _ in [0:mn.val] do
        let kl := Bcs.length blob c
        let kBytes := blob.extract kl.cur.pos (kl.cur.pos + kl.val)
        let kName := String.fromUTF8! kBytes
        let c1 := Bcs.take blob kl.cur kl.val
        let vl := Bcs.length blob c1
        let mBytes := blob.extract vl.cur.pos (vl.cur.pos + vl.val)
        c := Bcs.take blob vl.cur vl.val
        modCount := modCount + 1
        match deserialize mBytes cfgV1 with
        | .ok _ => okV1 := okV1 + 1
        | .err e => IO.println s!"  v1 FAIL {kName}: {StatusCode.name e.major}"
        match deserialize mBytes cfgV142 with
        | .err e => IO.println s!"  v142 FAIL {kName}: {StatusCode.name e.major}"
        | .ok m =>
          okV142 := okV142 + 1
          if m.selfName == kName then
            nameMatch := nameMatch + 1
          totalStructs := totalStructs + m.structDefs.size
          totalFns := totalFns + m.functionDefs.size
          totalBytecodes := totalBytecodes + m.totalCodeLen
          match serialize m m.version with
          | .ok serBytes =>
            if bytesEq mBytes serBytes then
              roundTripOk := roundTripOk + 1
            else
              IO.println s!"  roundtrip diff {kName}: in={mBytes.size} out={serBytes.size}"
          | .err => IO.println s!"  serialize err {kName}"
  IO.println s!"genesis packages={pkgCount} modules={modCount} ok_v1={okV1} ok_v142={okV142} names={nameMatch} roundtrip={roundTripOk}"
  IO.println s!"genesis totals: structs={totalStructs} functions={totalFns} bytecodes={totalBytecodes}"

def testEdgeCases : IO Unit := do
  let cfg := BinaryConfig.default
  IO.println "negative & edge cases:"
  IO.println s!"  empty: {errSummary (deserialize ByteArray.empty cfg)}"
  IO.println s!"  bad magic: {errSummary (deserialize (bytesOf #[0, 1, 2, 3, 6, 0, 0, 0]) cfg)}"
  -- Unpublishable magic (0xDEADC0DE)
  let minBytes := match serialize minimalV6Module VERSION_6 with | .ok b => b | .err => ByteArray.empty
  let unpubBytes := (((minBytes.set! 0 0xDE).set! 1 0xAD).set! 2 0xC0).set! 3 0xDE
  IO.println s!"  unpub default: {errSummary (deserialize unpubBytes cfg)}"
  let cfgUnpub := { cfg with allowUnpublishable := true }
  IO.println s!"  unpub allowed: {errSummary (deserialize unpubBytes cfgUnpub)}"
  -- Versions
  let v0Bytes := minBytes.set! 4 0
  let v8Bytes := minBytes.set! 4 8
  let v7NoFlavor := minBytes.set! 4 7
  IO.println s!"  version 0: {errSummary (deserialize v0Bytes cfg)}"
  IO.println s!"  version 8: {errSummary (deserialize v8Bytes cfg)}"
  IO.println s!"  v7 no flavor: {errSummary (deserialize v7NoFlavor cfg)}"
  -- Trailing bytes
  let trailing := minBytes.push 0x00
  IO.println s!"  trailing strict: {errSummary (deserialize trailing cfg)}"
  IO.println s!"  trailing lax: {errSummary (deserialize trailing { cfg with checkNoExtraneousBytes := false })}"
  -- Invalid table type 0x09 (byte 9 is first table kind in minBytes)
  let badTbl := minBytes.set! 9 0x09
  IO.println s!"  unknown table 0x09: {errSummary (deserialize badTbl cfg)}"
  -- Empty module handles (NO_MODULE_HANDLES)
  let emptyModBytes := bytesOf #[0xA1, 0x1C, 0xEB, 0x0B, 6, 0, 0, 0, 0, 0]
  IO.println s!"  no module handles: {errSummary (deserialize emptyModBytes cfg)}"
  -- Bounds check: self_module_handle_idx out of bounds
  let badSelf := minBytes.set! (minBytes.size - 1) 5
  IO.println s!"  bad self handle: {errSummary (deserialize badSelf cfg)}"
  -- TypeParameter index 65536: LEGACY -> UNKNOWN_INVARIANT_VIOLATION_ERROR, V1 (pv 142) -> MALFORMED
  -- Construct a module with 1 signature containing 1 token: TypeParameter(65536) = [0x09, 0x80, 0x80, 0x04]
  -- Table: SIGNATURES (0x05), offset=0, count=5: [len=1, 0x09, 0x80, 0x80, 0x04], selfIdx=0
  let tp65536 := bytesOf #[
    0xA1, 0x1C, 0xEB, 0x0B, 6, 0, 0, 0,
    1, 0x05, 0, 5,
    1, 0x09, 0x80, 0x80, 0x04,
    0
  ]
  IO.println s!"  tp 65536 LEGACY (v141): {errSummary (deserialize tp65536 (Sui.Protocol.binaryConfig 141 none))}"
  IO.println s!"  tp 65536 V1 (v142): {errSummary (deserialize tp65536 (Sui.Protocol.binaryConfig 142 none))}"
  -- Version 7 enum + variant opcodes + jump table round-trip
  match serialize minimalV7EnumModule VERSION_7 with
  | .err => IO.println "  v7 enum serialize err"
  | .ok v7b =>
    let rV6Cfg := deserialize v7b (Sui.Protocol.binaryConfig 54 none)
    let rV7Cfg := deserialize v7b (Sui.Protocol.binaryConfig 55 none)
    IO.println s!"  v7 enum under pv54 (max=6): {errSummary rV6Cfg}"
    IO.println s!"  v7 enum under pv55 (max=7): {errSummary rV7Cfg}"
    match rV7Cfg with
    | .ok m =>
      let rt := match serialize m m.version with
        | .ok b2 => bytesEq v7b b2
        | .err => false
      let jts := match m.functionDefs[0]!.code with | some cu => cu.jumpTables.size | none => 0
      IO.println s!"  v7 enum details: name={m.selfName} enums={m.enumDefs.size} variants={m.variantHandles.size} jts={jts} roundtrip={rt}"
    | .err _ => pure ()

def main : IO Unit := do
  testGenesisPackages
  testEdgeCases
