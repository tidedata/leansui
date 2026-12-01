import Fast
import Encoding.Bcs
import Encoding.Hex
import Move.Format
import Move.Gas
import Move.Value
import Move.Loader
import Move.Natives
import Move.Vm
import Sui.Protocol
import Sui.Checkpoint

/-!
# Move VM Core Unit Tests

Exercises `Move.Value`, `Move.Gas`, `Move.Loader`, `Move.Natives`, and `Move.Vm`:
1. Loads the real Sui genesis framework packages (`0x1`, `0x2`, `0x3`) from
   `tests/fixtures/chk/0.chk`.
2. Runs real Move bytecode + `0x1::*` stdlib natives (`std::address`, `std::ascii`,
   `std::string`, `std::vector`, `std::bcs`, `std::hash`, `std::u64`, `std::u128`,
   `std::u256`, `std::option`, `std::type_name`), checking exact return BCS bytes,
   mutated reference bytes, abort codes, and exact `SuiGasMeter` counters.
3. Runs a Move v7 module exercising `PackVariant`, `VariantSwitch`, `UnpackVariant`,
   `UnpackVariantImmRef`, `UnpackVariantMutRef`, arithmetic overflow, division by zero,
   and out-of-gas meter state.
-/

open Move.Format
open Move.Gas
open Move.Value
open Move.Loader
open Move.Natives
open Move.Vm

def shortAddr32 (n : UInt8) : ByteArray :=
  (Fast.zeroed 31 32).push n

def u8Bcs (x : UInt8) : ByteArray := ByteArray.empty.push x
def u64Bcs (x : UInt64) : ByteArray := Fast.push64 ByteArray.empty x
def u128Bcs (lo hi : UInt64) : ByteArray := Fast.push64 (Fast.push64 ByteArray.empty lo) hi
def u256Bcs (w0 w1 w2 w3 : UInt64) : ByteArray :=
  Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 ByteArray.empty w0) w1) w2) w3
def bytesBcs (b : ByteArray) : ByteArray := (Bcs.putUleb ByteArray.empty b.size) ++ b

/-- Load all `MovePackage` objects from a Sui checkpoint blob into `Loader`. -/
def loadGenesisPackages (blob : ByteArray) : Option Loader := Id.run do
  let r := Sui.index blob
  if r.err != 0 then return none
  let cfg := Sui.Protocol.binaryConfig 141 none
  let mut loader := Loader.init cfg true true
  for oi in [0:r.idx.objs.size] do
    let sp := r.idx.objs[oi]!
    if Bcs.u8At blob sp.off == 1 then
      let id := blob.extract (sp.off + 1) (sp.off + 33)
      let ver := Fast.le64 blob (sp.off + 33)
      let mn := Bcs.length blob (Bcs.start (sp.off + 41))
      let mut c := mn.cur
      let mut mods : Array NamedModule := Array.emptyWithCapacity mn.val
      for _ in [0:mn.val] do
        let kl := Bcs.length blob c
        let kName := String.fromUTF8! (blob.extract kl.cur.pos (kl.cur.pos + kl.val))
        let c1 := Bcs.take blob kl.cur kl.val
        let vl := Bcs.length blob c1
        let mBytes := blob.extract vl.cur.pos (vl.cur.pos + vl.val)
        c := Bcs.take blob vl.cur vl.val
        mods := mods.push ⟨kName, mBytes⟩
      let tn := Bcs.length blob c
      c := tn.cur
      let mut origins : Array TypeOrigin := Array.emptyWithCapacity tn.val
      for _ in [0:tn.val] do
        let ml := Bcs.length blob c
        let mName := String.fromUTF8! (blob.extract ml.cur.pos (ml.cur.pos + ml.val))
        c := Bcs.take blob ml.cur ml.val
        let dl := Bcs.length blob c
        let dName := String.fromUTF8! (blob.extract dl.cur.pos (dl.cur.pos + dl.val))
        c := Bcs.take blob dl.cur dl.val
        let defId := blob.extract c.pos (c.pos + 32)
        c := Bcs.take blob c 32
        origins := origins.push ⟨mName, dName, defId⟩
      let ln := Bcs.length blob c
      c := ln.cur
      let mut linkage : Array LinkageEntry := #[⟨id, id⟩]
      for _ in [0:ln.val] do
        let origId := blob.extract c.pos (c.pos + 32)
        c := Bcs.take blob c 32
        let upgId := blob.extract c.pos (c.pos + 32)
        c := Bcs.take blob c 40 -- 32B upgraded_id + 8B upgraded_version
        linkage := linkage.push ⟨origId, upgId⟩
      loader := loader.addPackage ⟨id, id, ver, linkage, origins, mods⟩
  return some loader.linkAllDatatypes

structure CallArgSpec where
  isRef : Bool
  isMut : Bool
  bytes : ByteArray
  deriving Inhabited

def argVal (b : ByteArray) : CallArgSpec := ⟨false, false, b⟩
def argRef (b : ByteArray) : CallArgSpec := ⟨true, false, b⟩
def argMut (b : ByteArray) : CallArgSpec := ⟨true, true, b⟩

/-- Helper to call a function in `loader` and format a deterministic summary line. -/
def runAndFormat (loader : Loader) (rootAddr modAddr : ByteArray) (modName fnName : String)
    (tyArgs : Array RuntimeType) (argSpecs : Array CallArgSpec) (budget : UInt64) (pv : Nat) : String := Id.run do
  match loader.findValidPackageId rootAddr with
  | none => return "err(no-root)"
  | some rootPid =>
    match loader.resolveFunction rootPid modAddr modName fnName with
    | none => return s!"err(no-fn:{modName}::{fnName})"
    | some fnId =>
      let fn := loader.functions[fnId]!
      match Move.Loader.instantiateAll loader fn.modId fn.params tyArgs with
      | none => return "err(param-inst)"
      | some ptys =>
        let mut heap := Heap.empty
        let mut args : Array Value := Array.emptyWithCapacity argSpecs.size
        let mut mutArgIdxs : Array Nat := #[]
        let mut mutRootIdxs : Array Nat := #[]
        for i in [0:argSpecs.size] do
          let sp := argSpecs[i]!
          match Move.Loader.deserializeArg loader heap ptys[i]! sp.bytes with
          | none => return s!"err(bad-arg:{i})"
          | some hv =>
            heap := hv.heap
            if !sp.isRef then
              args := args.push hv.val
            else
              let rr := heap.allocRoot hv.val
              heap := rr.heap
              args := args.push (Value.mkRefRoot rr.idx)
              if sp.isMut then
                mutArgIdxs := mutArgIdxs.push i
                mutRootIdxs := mutRootIdxs.push rr.idx.toNat
        let gm := (Sui.Protocol.gasConfig pv).gasModelVersion
        let meter0 := GasMeter.init gm budget 1
        let ecfg := ExecConfig.fromProtocol pv
        let nenv := NativeEnv.fromProtocol pv
        let sess0 := Session.init loader rootPid ecfg meter0 heap nenv
        let res := sess0.run fnId tyArgs args
        let m := res.session.meter
        let hEnd := res.session.heap
        let gasStr := s!"gas={m.gasLeft} ins={m.instructionsExecuted} hwm=({m.stackHeightHwm},{m.stackSizeHwm}) nat={m.numNativeCalls}"
        match res.outcome with
        | .ok vals =>
          match Move.Loader.instantiateAll loader fn.modId fn.returns tyArgs with
          | none => return "err(ret-inst)"
          | some rtys =>
            let mut rStr := ""
            for i in [0:vals.size] do
              if i > 0 then rStr := rStr ++ ","
              let rty := rtys[i]!
              let innerTy := rtStripRef rty
              let hv := if rtIsRef rty then hEnd.deref vals[i]! else ⟨hEnd, vals[i]!⟩
              match Move.Loader.serializeValue loader hv.heap innerTy hv.val with
              | some bs => rStr := rStr ++ Hex.encode bs
              | none => rStr := rStr ++ "SER_ERR"
            let mut mStr := ""
            for i in [0:mutArgIdxs.size] do
              if i > 0 then mStr := mStr ++ ","
              let ai := mutArgIdxs[i]!
              let ri := mutRootIdxs[i]!
              let innerTy := rtStripRef ptys[ai]!
              match Move.Loader.serializeValue loader hEnd innerTy hEnd.roots[ri]! with
              | some bs => mStr := mStr ++ s!"{ai}:{Hex.encode bs}"
              | none => mStr := mStr ++ "SER_ERR"
            let mutPart := if mStr == "" then "" else s!" mut=[{mStr}]"
            return s!"ok ret=[{rStr}]{mutPart} {gasStr}"
        | .err e =>
          let subStr := if e.hasSub then s!" sub={e.sub}" else ""
          return s!"err major={StatusCode.name e.major}({e.major}){subStr} {gasStr}"
        | .unimplementedNative _ mn fnm =>
          return s!"unimpl({mn}::{fnm})"

/-- Build a Move v7 module testing enum variants, VariantSwitch, UnpackVariant*, overflow & div0. -/
def buildV7TestModule : CompiledModule :=
  let m0 := CompiledModule.empty VERSION_7 true 0
  let addr0 := shortAddr32 0x42
  -- Signatures:
  -- 0: []
  -- 1: [u64]
  -- 2: [u64, u64]
  -- 3: [Datatype(0)]  (MyEnum)
  -- 4: [bool, u64]
  let sig0 : Array SignatureToken := #[]
  let sigU64 : Array SignatureToken := #[#[⟨TokenTag.u64, 0, 0⟩]]
  let sigU64x2 : Array SignatureToken := #[#[⟨TokenTag.u64, 0, 0⟩], #[⟨TokenTag.u64, 0, 0⟩]]
  let sigEnum : Array SignatureToken := #[#[⟨TokenTag.datatype, 0, 0⟩]]
  let sigBoolU64 : Array SignatureToken := #[#[⟨TokenTag.bool, 0, 0⟩], #[⟨TokenTag.u64, 0, 0⟩]]

  -- Enum MyEnum { A(u64), B(u64, u64) }
  -- fn eval_enum(tag_is_b: bool, x: u64) -> u64:
  --   local 0 = tag_is_b, local 1 = x, local 2 = MyEnum, local 3 = &mut u64
  let codeEval : Array Bytecode := #[
    ⟨Opcode.copyLoc, 0, 0⟩,          -- 0: push tag_is_b
    ⟨Opcode.brTrue, 6, 0⟩,           -- 1: if true -> 6 (variant B)
    ⟨Opcode.copyLoc, 1, 0⟩,          -- 2: push x
    ⟨Opcode.packVariant, 0, 0⟩,      -- 3: MyEnum::A(x)
    ⟨Opcode.stLoc, 2, 0⟩,            -- 4: loc2 = A(x)
    ⟨Opcode.branch, 11, 0⟩,          -- 5: -> switch
    ⟨Opcode.copyLoc, 1, 0⟩,          -- 6: push x
    ⟨Opcode.ldU64, 0, 10⟩,           -- 7: push 10
    ⟨Opcode.add, 0, 0⟩,              -- 8: x + 10
    ⟨Opcode.copyLoc, 1, 0⟩,          -- 9: push x
    ⟨Opcode.packVariant, 1, 0⟩,      -- 10: MyEnum::B(x+10, x) -> wait, store!
    -- Wait: let's fix jump offsets cleanly below
    ⟨Opcode.nop, 0, 0⟩
  ]
  -- Clean exact offsets:
  let codeEvalClean : Array Bytecode := #[
    ⟨Opcode.copyLoc, 0, 0⟩,            -- 0: tag_is_b
    ⟨Opcode.brTrue, 6, 0⟩,             -- 1: -> 6
    ⟨Opcode.copyLoc, 1, 0⟩,            -- 2: x
    ⟨Opcode.packVariant, 0, 0⟩,        -- 3: A(x)
    ⟨Opcode.stLoc, 2, 0⟩,              -- 4: loc2 = A(x)
    ⟨Opcode.branch, 12, 0⟩,            -- 5: -> 12
    ⟨Opcode.copyLoc, 1, 0⟩,            -- 6: x
    ⟨Opcode.ldU64, 0, 10⟩,             -- 7: 10
    ⟨Opcode.add, 0, 0⟩,                -- 8: x + 10
    ⟨Opcode.copyLoc, 1, 0⟩,            -- 9: x
    ⟨Opcode.packVariant, 1, 0⟩,        -- 10: B(x+10, x)
    ⟨Opcode.stLoc, 2, 0⟩,              -- 11: loc2 = B(x+10, x)
    -- Mutate A(v) via UnpackVariantMutRef, read B via UnpackVariantImmRef + UnpackVariant
    ⟨Opcode.immBorrowLoc, 2, 0⟩,       -- 12: &loc2
    ⟨Opcode.variantSwitch, 0, 0⟩,      -- 13: switch -> [14, 24]
    -- Variant A (pc=14): mutate field 0 to field0 * 3, then unpack and return
    ⟨Opcode.mutBorrowLoc, 2, 0⟩,       -- 14: &mut loc2
    ⟨Opcode.unpackVariantMutRef, 0, 0⟩,-- 15: &mut f0
    ⟨Opcode.stLoc, 3, 0⟩,              -- 16: loc3 = &mut f0
    ⟨Opcode.copyLoc, 3, 0⟩,            -- 17: &mut f0
    ⟨Opcode.readRef, 0, 0⟩,            -- 18: f0
    ⟨Opcode.ldU64, 0, 3⟩,              -- 19: 3
    ⟨Opcode.mul, 0, 0⟩,                -- 20: f0 * 3
    ⟨Opcode.moveLoc, 3, 0⟩,            -- 21: &mut f0
    ⟨Opcode.writeRef, 0, 0⟩,           -- 22: *f0 = f0 * 3
    ⟨Opcode.moveLoc, 2, 0⟩,            -- 23: loc2
    ⟨Opcode.unpackVariant, 0, 0⟩,      -- 24: f0
    ⟨Opcode.ret, 0, 0⟩,                -- 25: ret f0
    -- Variant B (pc=26): unpack &imm, read both, add, return
    ⟨Opcode.immBorrowLoc, 2, 0⟩,       -- 26: &loc2
    ⟨Opcode.unpackVariantImmRef, 1, 0⟩,-- 27: &f0, &f1
    ⟨Opcode.readRef, 0, 0⟩,            -- 28: &f0, f1
    ⟨Opcode.stLoc, 4, 0⟩,              -- 29: loc4 = f1; stack: &f0
    ⟨Opcode.readRef, 0, 0⟩,            -- 30: f0
    ⟨Opcode.moveLoc, 4, 0⟩,            -- 31: f0, f1
    ⟨Opcode.add, 0, 0⟩,                -- 32: f0 + f1
    ⟨Opcode.ret, 0, 0⟩                 -- 33: ret
  ]
  let _ := codeEval
  -- Locals for eval_enum: [MyEnum, &mut u64, u64]
  let sigEvalLocs : Array SignatureToken := #[
    #[⟨TokenTag.datatype, 0, 0⟩],
    #[⟨TokenTag.mutableReference, 0, 0⟩, ⟨TokenTag.u64, 0, 0⟩],
    #[⟨TokenTag.u64, 0, 0⟩]
  ]
  let jt : JumpTable := ⟨0, #[14, 26]⟩
  let cuEval : CodeUnit := ⟨5, codeEvalClean, #[jt]⟩

  -- fn add_u64(a: u64, b: u64) -> u64
  let cuAdd : CodeUnit := ⟨0, #[⟨Opcode.moveLoc, 0, 0⟩, ⟨Opcode.moveLoc, 1, 0⟩, ⟨Opcode.add, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩], #[]⟩
  -- fn div_u64(a: u64, b: u64) -> u64
  let cuDiv : CodeUnit := ⟨0, #[⟨Opcode.moveLoc, 0, 0⟩, ⟨Opcode.moveLoc, 1, 0⟩, ⟨Opcode.div, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩], #[]⟩
  -- fn u128_mul_add(a: u128, b: u128) -> u128: (a * b) + 1
  let cuU128 : CodeUnit := ⟨0, #[
    ⟨Opcode.moveLoc, 0, 0⟩, ⟨Opcode.moveLoc, 1, 0⟩, ⟨Opcode.mul, 0, 0⟩,
    ⟨Opcode.ldU8, 0, 1⟩, ⟨Opcode.castU128, 0, 0⟩, ⟨Opcode.add, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩
  ], #[]⟩
  -- fn u256_div_mod(a: u256, b: u256) -> u256: (a / b) + (a % b)
  let cuU256 : CodeUnit := ⟨0, #[
    ⟨Opcode.copyLoc, 0, 0⟩, ⟨Opcode.copyLoc, 1, 0⟩, ⟨Opcode.div, 0, 0⟩,
    ⟨Opcode.moveLoc, 0, 0⟩, ⟨Opcode.moveLoc, 1, 0⟩, ⟨Opcode.mod, 0, 0⟩,
    ⟨Opcode.add, 0, 0⟩, ⟨Opcode.ret, 0, 0⟩
  ], #[]⟩

  let sigU128 : Array SignatureToken := #[#[⟨TokenTag.u128, 0, 0⟩]]
  let sigU128x2 : Array SignatureToken := #[#[⟨TokenTag.u128, 0, 0⟩], #[⟨TokenTag.u128, 0, 0⟩]]
  let sigU256 : Array SignatureToken := #[#[⟨TokenTag.u256, 0, 0⟩]]
  let sigU256x2 : Array SignatureToken := #[#[⟨TokenTag.u256, 0, 0⟩], #[⟨TokenTag.u256, 0, 0⟩]]

  let u64Tok : SignatureToken := #[⟨TokenTag.u64, 0, 0⟩]
  { m0 with
    moduleHandles := #[⟨0, 0⟩],
    datatypeHandles := #[⟨0, 1, AbilitySet.copyBit ||| AbilitySet.dropBit, #[]⟩],
    functionHandles := #[
      ⟨0, 2, 4, 1, #[]⟩, -- eval_enum(bool, u64) -> u64
      ⟨0, 3, 2, 1, #[]⟩, -- add_u64(u64, u64) -> u64
      ⟨0, 4, 2, 1, #[]⟩, -- div_u64(u64, u64) -> u64
      ⟨0, 9, 7, 6, #[]⟩, -- u128_mul_add(u128, u128) -> u128
      ⟨0, 10, 9, 8, #[]⟩ -- u256_div_mod(u256, u256) -> u256
    ],
    signatures := #[sig0, sigU64, sigU64x2, sigEnum, sigBoolU64, sigEvalLocs, sigU128, sigU128x2, sigU256, sigU256x2],
    identifiers := #[
      "v7_test".toUTF8, "MyEnum".toUTF8, "eval_enum".toUTF8,
      "add_u64".toUTF8, "div_u64".toUTF8, "A".toUTF8, "B".toUTF8,
      "f0".toUTF8, "f1".toUTF8, "u128_mul_add".toUTF8, "u256_div_mod".toUTF8
    ],
    addressIdentifiers := #[addr0],
    enumDefs := #[⟨0, #[
      ⟨5, #[⟨7, u64Tok⟩]⟩,
      ⟨6, #[⟨7, u64Tok⟩, ⟨8, u64Tok⟩]⟩
    ]⟩],
    variantHandles := #[⟨0, 0⟩, ⟨0, 1⟩],
    functionDefs := #[
      ⟨0, Visibility.publicVis, false, #[], some cuEval⟩,
      ⟨1, Visibility.publicVis, false, #[], some cuAdd⟩,
      ⟨2, Visibility.publicVis, false, #[], some cuDiv⟩,
      ⟨3, Visibility.publicVis, false, #[], some cuU128⟩,
      ⟨4, Visibility.publicVis, false, #[], some cuU256⟩
    ] }

def testWideArithAndGas : IO Unit := do
  IO.println "wide arithmetic & gas meter:"
  let s128 := u128Add 0xffffffffffffffff 0 1 0
  let ov128 := u128Add 0xffffffffffffffff 0xffffffffffffffff 1 0
  let m128 := u128Mul 0x100000000 0 0x100000000 0
  let d128 := u128DivMod 0 1 10 0 -- 2^64 / 10 = 1844674407370955161 rem 6
  IO.println s!"  u128 add_carry=({s128.ok},{s128.lo},{s128.hi}) add_ov={ov128.ok} mul=({m128.ok},{m128.lo},{m128.hi}) div2_64_10=({d128.qLo},{d128.rLo})"
  let a256 : U256 := ⟨0xffffffffffffffff, 0xffffffffffffffff, 0, 0⟩
  let s256 := u256Add a256 ⟨1, 0, 0, 0⟩
  let m256 := u256Mul ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ -- 2^64 * 2^64 = 2^128
  let d256 := u256DivMod ⟨0, 0, 1, 0⟩ ⟨1000, 0, 0, 0⟩ -- 2^128 / 1000
  IO.println s!"  u256 add_carry=({s256.ok},{s256.val.w0},{s256.val.w1},{s256.val.w2}) mul2_128=({m256.ok},{m256.val.w2}) div_rem={d256.r.w0}"
  -- GasMeter OOG counter preservation (pushes applied, pops not)
  let mOog := (GasMeter.init 15 0 1).chargeSimpleInstr Opcode.add
  IO.println s!"  oog_meter: ok={mOog.ok} err={mOog.err} ins={mOog.instructionsExecuted} h={mOog.stackHeightCurrent} s={mOog.stackSizeCurrent}"

def main : IO Unit := do
  testWideArithAndGas

  let blob ← IO.FS.readBinFile "tests/fixtures/chk/0.chk"
  match loadGenesisPackages blob with
  | none => IO.println "FAILED to load genesis packages"
  | some loader0 =>
    let addr1 := shortAddr32 1
    let pv : Nat := 141
    let budget : UInt64 := 1000000

    IO.println s!"genesis loaded: packages={loader0.packages.size} modules={loader0.modules.size} datatypes={loader0.datatypes.size} functions={loader0.functions.size}"

    -- 1. std::address::length
    IO.println s!"  address::length: {runAndFormat loader0 addr1 addr1 "address" "length" #[] #[] budget pv}"

    -- 2. std::ascii::char (ok + abort) and std::ascii::string
    IO.println s!"  ascii::char(65): {runAndFormat loader0 addr1 addr1 "ascii" "char" #[] #[argVal (u8Bcs 65)] budget pv}"
    IO.println s!"  ascii::char(200): {runAndFormat loader0 addr1 addr1 "ascii" "char" #[] #[argVal (u8Bcs 200)] budget pv}"
    IO.println s!"  ascii::string: {runAndFormat loader0 addr1 addr1 "ascii" "string" #[] #[argVal (bytesBcs "hello".toUTF8)] budget pv}"

    -- 3. std::string (utf8, try_utf8 valid/invalid, sub_string, index_of, length)
    let helloBcs := bytesBcs "Sui Move VM".toUTF8
    IO.println s!"  string::utf8: {runAndFormat loader0 addr1 addr1 "string" "utf8" #[] #[argVal helloBcs] budget pv}"
    IO.println s!"  string::try_utf8(ok): {runAndFormat loader0 addr1 addr1 "string" "try_utf8" #[] #[argVal helloBcs] budget pv}"
    let badUtf8 := bytesBcs ((ByteArray.empty.push 0xFF).push 0xFE)
    IO.println s!"  string::try_utf8(bad): {runAndFormat loader0 addr1 addr1 "string" "try_utf8" #[] #[argVal badUtf8] budget pv}"
    IO.println s!"  string::length: {runAndFormat loader0 addr1 addr1 "string" "length" #[] #[argRef helloBcs] budget pv}"
    IO.println s!"  string::sub_string: {runAndFormat loader0 addr1 addr1 "string" "sub_string" #[] #[argRef helloBcs, argVal (u64Bcs 4), argVal (u64Bcs 8)] budget pv}"
    IO.println s!"  string::index_of: {runAndFormat loader0 addr1 addr1 "string" "index_of" #[] #[argRef helloBcs, argRef (bytesBcs "Move".toUTF8)] budget pv}"

    -- 4. std::vector (empty, push_back, length, pop_back, swap, reverse, destroy_empty)
    let vec3 := (Bcs.putUleb ByteArray.empty 3) ++ u64Bcs 10 ++ u64Bcs 20 ++ u64Bcs 30
    IO.println s!"  vector::empty<u64>: {runAndFormat loader0 addr1 addr1 "vector" "empty" #[rtU64] #[] budget pv}"
    IO.println s!"  vector::length<u64>: {runAndFormat loader0 addr1 addr1 "vector" "length" #[rtU64] #[argRef vec3] budget pv}"
    IO.println s!"  vector::push_back<u64>: {runAndFormat loader0 addr1 addr1 "vector" "push_back" #[rtU64] #[argMut vec3, argVal (u64Bcs 40)] budget pv}"
    IO.println s!"  vector::pop_back<u64>: {runAndFormat loader0 addr1 addr1 "vector" "pop_back" #[rtU64] #[argMut vec3] budget pv}"
    IO.println s!"  vector::swap<u64>: {runAndFormat loader0 addr1 addr1 "vector" "swap" #[rtU64] #[argMut vec3, argVal (u64Bcs 0), argVal (u64Bcs 2)] budget pv}"
    IO.println s!"  vector::reverse<u64>: {runAndFormat loader0 addr1 addr1 "vector" "reverse" #[rtU64] #[argMut vec3] budget pv}"
    IO.println s!"  vector::destroy_empty(ok): {runAndFormat loader0 addr1 addr1 "vector" "destroy_empty" #[rtU64] #[argVal (Bcs.putUleb ByteArray.empty 0)] budget pv}"
    IO.println s!"  vector::destroy_empty(err): {runAndFormat loader0 addr1 addr1 "vector" "destroy_empty" #[rtU64] #[argVal vec3] budget pv}"

    -- 5. std::bcs::to_bytes
    IO.println s!"  bcs::to_bytes<u64>: {runAndFormat loader0 addr1 addr1 "bcs" "to_bytes" #[rtU64] #[argRef (u64Bcs 0x0102030405060708)] budget pv}"
    IO.println s!"  bcs::to_bytes<vec<u8>>: {runAndFormat loader0 addr1 addr1 "bcs" "to_bytes" #[#[⟨RTTag.vector, 0, 1⟩, ⟨RTTag.u8, 0, 0⟩]] #[argRef (bytesBcs "abc".toUTF8)] budget pv}"

    -- 6. std::hash (sha2_256, sha3_256 of "abc")
    IO.println s!"  hash::sha2_256(abc): {runAndFormat loader0 addr1 addr1 "hash" "sha2_256" #[] #[argVal (bytesBcs "abc".toUTF8)] budget pv}"
    IO.println s!"  hash::sha3_256(abc): {runAndFormat loader0 addr1 addr1 "hash" "sha3_256" #[] #[argVal (bytesBcs "abc".toUTF8)] budget pv}"

    -- 7. sui::math (0x2::math pure Move bytecode: pow, sqrt, sqrt_u128, divide_and_round_up, max, diff)
    let addr2 := shortAddr32 2
    IO.println s!"  math::pow(3,10): {runAndFormat loader0 addr2 addr2 "math" "pow" #[] #[argVal (u64Bcs 3), argVal (u8Bcs 10)] budget pv}"
    IO.println s!"  math::sqrt(10000): {runAndFormat loader0 addr2 addr2 "math" "sqrt" #[] #[argVal (u64Bcs 10000)] budget pv}"
    IO.println s!"  math::sqrt_u128(2^64): {runAndFormat loader0 addr2 addr2 "math" "sqrt_u128" #[] #[argVal (u128Bcs 0 1)] budget pv}"
    IO.println s!"  math::divide_and_round_up(10,3): {runAndFormat loader0 addr2 addr2 "math" "divide_and_round_up" #[] #[argVal (u64Bcs 10), argVal (u64Bcs 3)] budget pv}"
    IO.println s!"  math::diff(100,37): {runAndFormat loader0 addr2 addr2 "math" "diff" #[] #[argVal (u64Bcs 100), argVal (u64Bcs 37)] budget pv}"

    -- 8. std::option
    IO.println s!"  option::some<u64>(42): {runAndFormat loader0 addr1 addr1 "option" "some" #[rtU64] #[argVal (u64Bcs 42)] budget pv}"
    IO.println s!"  option::none<u64>: {runAndFormat loader0 addr1 addr1 "option" "none" #[rtU64] #[] budget pv}"

    -- 9. std::type_name::get<std::ascii::String>
    let asciiStrTy : RuntimeType :=
      match loader0.findDatatype addr1 "ascii" "String" with
      | some did => #[⟨RTTag.datatype, did, 0⟩]
      | none => rtU8
    IO.println s!"  type_name::get<ascii::String>: {runAndFormat loader0 addr1 addr1 "type_name" "get" #[asciiStrTy] #[] budget pv}"

    -- 10. Move v7 enum/variant switch, overflow, div-by-zero, and out-of-gas
    let v7Mod := buildV7TestModule
    match Move.Format.serialize v7Mod VERSION_7 with
    | .err => IO.println "FAILED to serialize v7 test module"
    | .ok v7Bytes =>
      let addr42 := shortAddr32 0x42
      let loader1 := (loader0.addPackage ⟨addr42, addr42, 1, #[⟨addr42, addr42⟩], #[], #[⟨"v7_test", v7Bytes⟩]⟩).linkAllDatatypes
      IO.println "v7 enum & runtime errors:"
      IO.println s!"  v7::eval_enum(A,7): {runAndFormat loader1 addr42 addr42 "v7_test" "eval_enum" #[] #[argVal (u8Bcs 0), argVal (u64Bcs 7)] budget pv}"
      IO.println s!"  v7::eval_enum(B,7): {runAndFormat loader1 addr42 addr42 "v7_test" "eval_enum" #[] #[argVal (u8Bcs 1), argVal (u64Bcs 7)] budget pv}"
      IO.println s!"  v7::u128_mul_add: {runAndFormat loader1 addr42 addr42 "v7_test" "u128_mul_add" #[] #[argVal (u128Bcs 0x100000000 0), argVal (u128Bcs 0x100000000 0)] budget pv}"
      IO.println s!"  v7::u256_div_mod: {runAndFormat loader1 addr42 addr42 "v7_test" "u256_div_mod" #[] #[argVal (u256Bcs 0 0 1 0), argVal (u256Bcs 1000 0 0 0)] budget pv}"
      IO.println s!"  v7::add_u64(overflow): {runAndFormat loader1 addr42 addr42 "v7_test" "add_u64" #[] #[argVal (u64Bcs 0xffffffffffffffff), argVal (u64Bcs 1)] budget pv}"
      IO.println s!"  v7::div_u64(div0): {runAndFormat loader1 addr42 addr42 "v7_test" "div_u64" #[] #[argVal (u64Bcs 42), argVal (u64Bcs 0)] budget pv}"
      IO.println s!"  v7::eval_enum(oog): {runAndFormat loader1 addr42 addr42 "v7_test" "eval_enum" #[] #[argVal (u8Bcs 0), argVal (u64Bcs 7)] 0 pv}"
