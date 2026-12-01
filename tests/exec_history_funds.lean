import Fast
import Encoding.Bcs
import Encoding.Hex
import Move.Format
import Sui.Checkpoint
import Sui.Digest
import Sui.Bitmap
import Sui.Bundle
import Sui.ObjectVerify
import Sui.Protocol
import Sui.ExecGas
import Sui.Exec
import Sui.HistoryFetch

/-!
# Full-History Execution, `FundsWithdrawal`, Coin-Reservation Gas & Verified Fetch Tests

Exercises:
1. Coin-reservation encoding, epoch XOR unmasking, balance accumulator field ID derivation,
   and `ObjectView.parseBalanceAccumulatorField` (SUI tag 4 & generic Balance tag 5).
2. `CallArg::FundsWithdrawal` PTB execution (`Sender` and `Sponsor`) with real Move VM
   execution of `0x2::funds_accumulator::{withdraw_from_accumulator_address, add_to_accumulator_address}`
   emitting exact `EffectsV2` `AccumulatorWriteV1` `Split` & `Merge` records, SUI conservation,
   over-withdrawal detection, and pre-execution `InsufficientFundsForWithdraw`.
3. Address-balance & coin-reservation gas charging (`payment = []`, pure reservation,
   mixed concrete+reservation, mixed reservation+concrete with storage rebate, `TransferObjects([GasCoin])`,
   abort rollback, and `MakeMoveVec([GasCoin])` by-value rejection).
4. On-demand missing package & dynamic-field child reporting (`ExecResult.missing`) and
   `Sui.HistoryFetch` cryptographic verification (`verifyAgainstCertifiedDigest`,
   `verifyFetchedObjectProof`, `verifyFetchedObjectFromCheckpointBlob`) accepting valid
   BLS12-381 mainnet proofs and refusing tampered payloads/versions/IDs/effects/signatures.
-/

open Sui
open Sui.Exec
open Sui.HistoryFetch

private def check (cond : Bool) (label : String) : IO Unit := do
  if !cond then
    IO.println ("FAIL: " ++ label)
    IO.Process.exit 1

private def mkAddr (b : UInt8) : ByteArray :=
  (Fast.zeroed 31 32).push b

private def flipByte (b : ByteArray) (pos : Nat) (mask : UInt8) : ByteArray :=
  b.set! pos (b[pos]! ^^^ mask)

private def mkCoinObj (id : ByteArray) (ver : UInt64) (bal : UInt64) (owner : ByteArray)
    (prevTx : ByteArray) (rebate : UInt64) : ByteArray :=
  let hdr := moveObjectHeader gasCoinTypeTagBcs true
  let contents := Fast.push64 id bal
  let ownerBcs := (ByteArray.empty.push 0) ++ owner
  encodeMoveObjectBcs hdr ver contents ownerBcs prevTx rebate

private def mkAccBalFieldObj (owner : ByteArray) (innerCoinTy : ByteArray) (ver : UInt64)
    (balLo balHi : UInt64) (prevTx : ByteArray) : ByteArray × ByteArray :=
  let fid := balanceAccumulatorFieldId owner innerCoinTy
  let isSui := bytesEq innerCoinTy suiCoinTypeTagBcs
  let hdr : ByteArray :=
    if isSui then
      (ByteArray.empty.push 0).push 4 |>.push 0
    else
      ((ByteArray.empty.push 0).push 5 ++ innerCoinTy).push 0
  let contents := Fast.push64 (Fast.push64 (fid ++ owner) balLo) balHi
  let ownerBcs := (ByteArray.empty.push 1) ++ idAccumulatorRoot
  (fid, encodeMoveObjectBcs hdr ver contents ownerBcs prevTx 0)

-- BCS TransactionDataV1 PTB builders
private def encodeTxPtb (inputsBcs cmdsBcs : Array ByteArray)
    (sender : ByteArray) (gasPay : Array ObjRef) (gasOwner : ByteArray)
    (gasPrice gasBudget : UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 256
  out := out.push 0 -- TransactionData::V1
  out := out.push 0 -- TransactionKind::ProgrammableTransaction
  out := Exec.pushUleb out inputsBcs.size
  for i in [0:inputsBcs.size] do out := out ++ inputsBcs[i]!
  out := Exec.pushUleb out cmdsBcs.size
  for i in [0:cmdsBcs.size] do out := out ++ cmdsBcs[i]!
  out := out ++ sender
  out := Exec.pushUleb out gasPay.size
  for i in [0:gasPay.size] do out := pushObjRef out gasPay[i]!
  out := out ++ gasOwner
  out := Fast.push64 out gasPrice
  out := Fast.push64 out gasBudget
  out := out.push 0 -- TransactionExpiration::None
  return out

private def encPure (b : ByteArray) : ByteArray :=
  pushBytes (ByteArray.empty.push 0) b

private def encImmOwned (r : ObjRef) : ByteArray :=
  pushObjRef ((ByteArray.empty.push 1).push 0) r

private def encFundsWd (amount : UInt64) (innerCoinTypeTagBcs : ByteArray) (withdrawFromTag : UInt8) : ByteArray := Id.run do
  -- CallArg::FundsWithdrawal (tag 2)
  -- Reservation::MaxAmountU64 (tag 0) + u64
  -- WithdrawalTypeArg::Balance (tag 0) + TypeInput (= TypeTag BCS)
  -- WithdrawFrom: 0 = Sender, 1 = Sponsor
  let mut b := ByteArray.empty.push 2
  b := Fast.push64 (b.push 0) amount
  b := (b.push 0) ++ innerCoinTypeTagBcs
  b := b.push withdrawFromTag
  return b

private def encArgGas : ByteArray := ByteArray.empty.push 0
private def encArgIn (i : UInt16) : ByteArray := pushU16 (ByteArray.empty.push 1) i
private def encArgRes (i : UInt16) : ByteArray := pushU16 (ByteArray.empty.push 2) i

private def encCmdSplit (coinArg : ByteArray) (amts : Array ByteArray) : ByteArray := Id.run do
  let mut out := (ByteArray.empty.push 2) ++ coinArg
  out := Exec.pushUleb out amts.size
  for i in [0:amts.size] do out := out ++ amts[i]!
  return out

private def encCmdTransfer (objs : Array ByteArray) (recip : ByteArray) : ByteArray := Id.run do
  let mut out := Exec.pushUleb (ByteArray.empty.push 1) objs.size
  for i in [0:objs.size] do out := out ++ objs[i]!
  return out ++ recip

private def encCmdMakeVec (optTy : Option ByteArray) (elems : Array ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty.push 5
  match optTy with
  | none => out := out.push 0
  | some tb => out := (out.push 1) ++ tb
  out := Exec.pushUleb out elems.size
  for i in [0:elems.size] do out := out ++ elems[i]!
  return out

private def encCmdMoveCall (pkg : ByteArray) (modName fnName : String)
    (tyArgs : Array ByteArray) (args : Array ByteArray) : ByteArray := Id.run do
  let mut out := (ByteArray.empty.push 0) ++ pkg
  out := pushStr out modName
  out := pushStr out fnName
  out := Exec.pushUleb out tyArgs.size
  for i in [0:tyArgs.size] do out := out ++ tyArgs[i]!
  out := Exec.pushUleb out args.size
  for i in [0:args.size] do out := out ++ args[i]!
  return out

-- Parsed summary of TransactionEffectsV2 for exact assertions
structure ParsedAccWrite where
  fieldId : ByteArray
  owner : ByteArray
  op : UInt8   -- 0 = Merge, 1 = Split
  amount : UInt64
  deriving Inhabited

structure ParsedFxV2 where
  ok : Bool
  statusTag : UInt8
  gasObjIdx : Option UInt32
  lamport : UInt64
  changedCount : Nat
  accWrites : Array ParsedAccWrite
  deriving Inhabited

private def parseFxV2Summary (b : ByteArray) : ParsedFxV2 := Id.run do
  if b.size < 4 || b[0]! != 1 then return ⟨false, 255, none, 0, 0, #[]⟩
  let statusTag := b[1]!
  let mut c := Sui.executionStatus b (Bcs.start 1)
  c := Sui.u64Struct b (Bcs.u64 b c) 4 -- epoch + gas_used
  c := Sui.digestNt b c -- tx_digest
  let gOpt := Bcs.option b c
  let mut gasIdx : Option UInt32 := none
  if gOpt.val == 1 then
    gasIdx := some (Bcs.u32At b gOpt.cur.pos).toUInt32
    c := Bcs.u32 b gOpt.cur
  else
    c := gOpt.cur
  c := Sui.vecDigestNt b (Sui.optDigestNt b c) -- events_digest, dependencies
  let lamport := Bcs.u64At b c.pos
  c := Bcs.u64 b c
  let nCh := Bcs.length b c
  c := nCh.cur
  let mut accs : Array ParsedAccWrite := #[]
  for _ in [0:nCh.val] do
    let fid := b.extract c.pos (c.pos + 32)
    c := Sui.objectId b c
    c := Sui.objectIn b c
    let outTag := Bcs.u8At b c.pos
    if outTag == 3 then
      -- AccumulatorWriteV1 { address: { address, ty }, operation, value }
      let mut ac := Bcs.start (c.pos + 1)
      let own := b.extract ac.pos (ac.pos + 32)
      ac := Bcs.take b ac 32
      ac := Sui.typeTag b ac
      let op := (Bcs.u8At b ac.pos).toUInt8
      ac := Bcs.take b ac 1
      let valTag := Bcs.u8At b ac.pos
      let amt := if valTag == 0 then Bcs.u64At b (ac.pos + 1) else 0
      accs := accs.push ⟨fid, own, op, amt⟩
    c := Sui.objectOut b c
    c := Bcs.take b c 1 -- id_operation
  return ⟨c.err == 0, statusTag, gasIdx, lamport, nCh.val, accs⟩

private def findAccWrite (accs : Array ParsedAccWrite) (owner : ByteArray) : Option ParsedAccWrite := Id.run do
  for i in [0:accs.size] do
    if bytesEq accs[i]!.owner owner then return some accs[i]!
  return none

/-- Builds a valid compiled Move v6 module `0x2::funds_accumulator` defining:
- `struct Withdrawal<phantom T> has drop { owner: address, limit: u256 }`
- `native fun withdraw_from_accumulator_address<T>(acc: address, owner: address, value: u256): T;`
- `native fun add_to_accumulator_address<T>(acc: address, recip: address, value: T);`
- `public fun transfer_funds<T>(w: Withdrawal<T>, recip: address)`
- `public fun redeem_to_coin<T>(w: Withdrawal<0x2::balance::Balance<T>>, ctx: &mut 0x2::tx_context::TxContext): 0x2::coin::Coin<T>`
- `public fun withdraw_over<T>(w: Withdrawal<T>, extra: u256, recip: address)` -/
private def buildFundsAccumulatorModule : ByteArray := Id.run do
  let m0 := Move.Format.CompiledModule.empty 6 true 0
  let tAddr : Move.Format.SignatureToken := #[⟨Move.Format.TokenTag.address, 0, 0⟩]
  let tU256 : Move.Format.SignatureToken := #[⟨Move.Format.TokenTag.u256, 0, 0⟩]
  let tTP0 : Move.Format.SignatureToken := #[⟨Move.Format.TokenTag.typeParameter, 0, 0⟩]
  -- Withdrawal<T0> (datatype handle 0, arity 1)
  let tWd0 : Move.Format.SignatureToken := #[⟨Move.Format.TokenTag.datatypeInstantiation, 1, 0⟩, ⟨Move.Format.TokenTag.typeParameter, 0, 0⟩]
  -- Balance<T0> (datatype handle 1, arity 1)
  let tBal0 : Move.Format.SignatureToken := #[⟨Move.Format.TokenTag.datatypeInstantiation, 1, 1⟩, ⟨Move.Format.TokenTag.typeParameter, 0, 0⟩]
  -- Withdrawal<Balance<T0>>
  let tWdBal0 : Move.Format.SignatureToken := #[
    ⟨Move.Format.TokenTag.datatypeInstantiation, 1, 0⟩,
    ⟨Move.Format.TokenTag.datatypeInstantiation, 1, 1⟩,
    ⟨Move.Format.TokenTag.typeParameter, 0, 0⟩
  ]
  -- Coin<T0> (datatype handle 2, arity 1)
  let tCoin0 : Move.Format.SignatureToken := #[⟨Move.Format.TokenTag.datatypeInstantiation, 1, 2⟩, ⟨Move.Format.TokenTag.typeParameter, 0, 0⟩]
  -- &mut TxContext (datatype handle 3)
  let tMutCtx : Move.Format.SignatureToken := #[⟨Move.Format.TokenTag.mutableReference, 0, 0⟩, ⟨Move.Format.TokenTag.datatype, 0, 3⟩]

  -- Signatures:
  -- 0: []
  -- 1: [T0]
  -- 2: [address, address, u256]                              (withdraw_from_accumulator_address params)
  -- 3: [address, address, T0]                                (add_to_accumulator_address params)
  -- 4: [Withdrawal<T0>, address, address, address]           (transfer_funds: w, srcAcc, recip, dstAcc)
  -- 5: [address, u256]                                       (locals: owner, limit)
  -- 6: [Withdrawal<Balance<T0>>, address, &mut TxContext]    (redeem_to_coin: w, srcAcc, ctx)
  -- 7: [Coin<T0>]                                            (redeem_to_coin return)
  -- 8: [Balance<T0>, &mut TxContext]                         (coin::from_balance params)
  -- 9: [Balance<T0>]                                         (type arg inst: [Balance<T0>])
  -- 10: [Withdrawal<T0>, address, u256, address, address]    (withdraw_over: w, srcAcc, extra, recip, dstAcc)
  let sigs : Array (Array Move.Format.SignatureToken) := #[
    #[],
    #[tTP0],
    #[tAddr, tAddr, tU256],
    #[tAddr, tAddr, tTP0],
    #[tWd0, tAddr, tAddr, tAddr],
    #[tAddr, tU256],
    #[tWdBal0, tAddr, tMutCtx],
    #[tCoin0],
    #[tBal0, tMutCtx],
    #[tBal0],
    #[tWd0, tAddr, tU256, tAddr, tAddr]
  ]

  let modHandles : Array Move.Format.ModuleHandle := #[⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩]

  let dtHandles : Array Move.Format.DatatypeHandle := #[
    ⟨0, 4, Move.Format.AbilitySet.dropBit, #[⟨Move.Format.AbilitySet.empty, true⟩]⟩,
    ⟨1, 5, Move.Format.AbilitySet.storeBit, #[⟨Move.Format.AbilitySet.empty, true⟩]⟩,
    ⟨2, 6, Move.Format.AbilitySet.keyBit ||| Move.Format.AbilitySet.storeBit, #[⟨Move.Format.AbilitySet.empty, true⟩]⟩,
    ⟨3, 7, Move.Format.AbilitySet.empty, #[]⟩
  ]

  let fnHandles : Array Move.Format.FunctionHandle := #[
    ⟨0, 8, 2, 1, #[Move.Format.AbilitySet.empty]⟩,
    ⟨0, 9, 3, 0, #[Move.Format.AbilitySet.empty]⟩,
    ⟨0, 10, 4, 0, #[Move.Format.AbilitySet.empty]⟩,
    ⟨0, 11, 6, 7, #[Move.Format.AbilitySet.empty]⟩,
    ⟨2, 12, 8, 7, #[Move.Format.AbilitySet.empty]⟩,
    ⟨0, 15, 10, 0, #[Move.Format.AbilitySet.empty]⟩
  ]

  let sdInsts : Array Move.Format.StructDefInstantiation := #[⟨0, 1⟩, ⟨0, 9⟩]
  let fnInsts : Array Move.Format.FunctionInstantiation := #[⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 9⟩, ⟨4, 1⟩]
  let consts : Array Move.Format.Constant := #[]

  -- transfer_funds(loc0: w, loc1: srcAcc, loc2: recip, loc3: dstAcc); locals=[loc4: owner, loc5: limit]
  let cuTransfer : Move.Format.CodeUnit := ⟨5, #[
    ⟨Move.Format.Opcode.moveLoc, 0, 0⟩,
    ⟨Move.Format.Opcode.unpackGeneric, 0, 0⟩,
    ⟨Move.Format.Opcode.stLoc, 5, 0⟩,
    ⟨Move.Format.Opcode.stLoc, 4, 0⟩,
    ⟨Move.Format.Opcode.moveLoc, 3, 0⟩, -- dstAcc
    ⟨Move.Format.Opcode.moveLoc, 2, 0⟩, -- recip
    ⟨Move.Format.Opcode.moveLoc, 1, 0⟩, -- srcAcc
    ⟨Move.Format.Opcode.moveLoc, 4, 0⟩, -- owner
    ⟨Move.Format.Opcode.moveLoc, 5, 0⟩, -- limit
    ⟨Move.Format.Opcode.callGeneric, 0, 0⟩,
    ⟨Move.Format.Opcode.callGeneric, 1, 0⟩,
    ⟨Move.Format.Opcode.ret, 0, 0⟩
  ], #[]⟩

  -- redeem_to_coin(loc0: w, loc1: srcAcc, loc2: ctx); locals=[loc3: owner, loc4: limit]
  let cuRedeem : Move.Format.CodeUnit := ⟨5, #[
    ⟨Move.Format.Opcode.moveLoc, 0, 0⟩,
    ⟨Move.Format.Opcode.unpackGeneric, 1, 0⟩,
    ⟨Move.Format.Opcode.stLoc, 4, 0⟩,
    ⟨Move.Format.Opcode.stLoc, 3, 0⟩,
    ⟨Move.Format.Opcode.moveLoc, 1, 0⟩, -- srcAcc
    ⟨Move.Format.Opcode.moveLoc, 3, 0⟩, -- owner
    ⟨Move.Format.Opcode.moveLoc, 4, 0⟩, -- limit
    ⟨Move.Format.Opcode.callGeneric, 2, 0⟩,
    ⟨Move.Format.Opcode.moveLoc, 2, 0⟩, -- ctx
    ⟨Move.Format.Opcode.callGeneric, 3, 0⟩,
    ⟨Move.Format.Opcode.ret, 0, 0⟩
  ], #[]⟩

  -- withdraw_over(loc0: w, loc1: srcAcc, loc2: extra, loc3: recip, loc4: dstAcc); locals=[loc5: owner, loc6: limit]
  let cuOver : Move.Format.CodeUnit := ⟨5, #[
    ⟨Move.Format.Opcode.moveLoc, 0, 0⟩,
    ⟨Move.Format.Opcode.unpackGeneric, 0, 0⟩,
    ⟨Move.Format.Opcode.stLoc, 6, 0⟩,
    ⟨Move.Format.Opcode.stLoc, 5, 0⟩,
    ⟨Move.Format.Opcode.moveLoc, 4, 0⟩, -- dstAcc
    ⟨Move.Format.Opcode.moveLoc, 3, 0⟩, -- recip
    ⟨Move.Format.Opcode.moveLoc, 1, 0⟩, -- srcAcc
    ⟨Move.Format.Opcode.moveLoc, 5, 0⟩, -- owner
    ⟨Move.Format.Opcode.moveLoc, 6, 0⟩, -- limit
    ⟨Move.Format.Opcode.moveLoc, 2, 0⟩, -- extra
    ⟨Move.Format.Opcode.add, 0, 0⟩,
    ⟨Move.Format.Opcode.callGeneric, 0, 0⟩,
    ⟨Move.Format.Opcode.callGeneric, 1, 0⟩,
    ⟨Move.Format.Opcode.ret, 0, 0⟩
  ], #[]⟩

  let m : Move.Format.CompiledModule := { m0 with
    moduleHandles := modHandles,
    datatypeHandles := dtHandles,
    functionHandles := fnHandles,
    structDefInstantiations := sdInsts,
    functionInstantiations := fnInsts,
    signatures := sigs,
    identifiers := #[
      "funds_accumulator".toUTF8,
      "balance".toUTF8,
      "coin".toUTF8,
      "tx_context".toUTF8,
      "Withdrawal".toUTF8,
      "Balance".toUTF8,
      "Coin".toUTF8,
      "TxContext".toUTF8,
      "withdraw_from_accumulator_address".toUTF8,
      "add_to_accumulator_address".toUTF8,
      "transfer_funds".toUTF8,
      "redeem_to_coin".toUTF8,
      "from_balance".toUTF8,
      "owner".toUTF8,
      "limit".toUTF8,
      "withdraw_over".toUTF8
    ],
    addressIdentifiers := #[idSuiFramework],
    constantPool := consts,
    structDefs := #[⟨0, false, #[⟨13, tAddr⟩, ⟨14, tU256⟩]⟩],
    functionDefs := #[
      ⟨0, Move.Format.Visibility.privateVis, false, #[], none⟩,
      ⟨1, Move.Format.Visibility.privateVis, false, #[], none⟩,
      ⟨2, Move.Format.Visibility.publicVis, false, #[], some cuTransfer⟩,
      ⟨3, Move.Format.Visibility.publicVis, false, #[], some cuRedeem⟩,
      ⟨5, Move.Format.Visibility.publicVis, false, #[], some cuOver⟩
    ]
  }
  match Move.Format.serialize m 6 with
  | .ok bytes => return bytes
  | .err => return ByteArray.empty

/-- Augments genesis `0x2` package with compiled `0x2::funds_accumulator` module for offline tests. -/
private def augmentFramework0x2 (chk0 : ByteArray) : Option (PackageCache × ByteArray) := Id.run do
  let pc0 := PackageCache.empty.loadFromCheckpoint chk0
  match pc0.get idSuiFramework 0 with
  | none => return none
  | some raw0x2 =>
    match MovePackageView.parseFromObject raw0x2 with
    | none => return none
    | some pv2 =>
      let faBytes := buildFundsAccumulatorModule
      if faBytes.size == 0 then return none
      let pvAug : MovePackageView := { pv2 with
        version := 61,
        modules := pv2.modules.push ⟨"funds_accumulator", faBytes⟩,
        typeOrigins := pv2.typeOrigins.push ⟨"funds_accumulator", "Withdrawal", idSuiFramework⟩
      }
      let augRaw := pvAug.encodeObjectBcs zero32 0
      let pc1 := pc0.addSystem idSuiFramework 100 augRaw
      return some (pc1, raw0x2)

def main : IO Unit := do
  -- ==========================================================================
  -- 1. Coin-Reservation Primitives & Balance Accumulator Field Parser
  -- ==========================================================================
  let crDig := makeCoinReservationDigest 42_000_000 1303
  check (isCoinReservationDigest crDig) "isCoinReservationDigest true"
  check (coinReservationAmount crDig == 42_000_000) "coinReservationAmount exact"
  check (!(isCoinReservationDigest (mkAddr 0x77))) "non-reservation digest rejected"

  let sender := mkAddr 0x11
  let sponsor := mkAddr 0x22
  let recip := mkAddr 0x33
  let prevTx := mkAddr 0x55
  let suiBalField := balanceAccumulatorFieldId sender suiCoinTypeTagBcs
  let masked := unmaskCoinReservationId suiBalField mainnetChainId
  check (!(bytesEq masked suiBalField)) "chain-id mask alters ID"
  check (bytesEq (unmaskCoinReservationId masked mainnetChainId) suiBalField) "chain-id XOR unmask involution"

  -- Parse MoveObjectType::SuiBalanceAccumulatorField (tag 4) and BalanceAccumulatorField(T) (tag 5)
  let (fidSui, rawBalSui) := mkAccBalFieldObj sender suiCoinTypeTagBcs 15 900_000_000 0 prevTx
  check (bytesEq fidSui suiBalField) "SUI accumulator field ID matches"
  let ovSui := match ObjectView.parse rawBalSui with | some v => v | none => default
  let parsedSuiOk := match ovSui.parseBalanceAccumulatorField with
    | some (o, bt, lo, hi) =>
      bytesEq o sender && bytesEq bt (structTagBcs idSuiFramework "balance" "Balance" #[suiCoinTypeTagBcs]) &&
      lo == 900_000_000 && hi == 0
    | none => false
  check parsedSuiOk "parseBalanceAccumulatorField tag 4 (SUI)"

  let customCoinTy := structTagBcs (mkAddr 0x99) "usdc" "USDC" #[]
  let (_, rawBalCustom) := mkAccBalFieldObj sponsor customCoinTy 22 123_456 7 prevTx
  let ovCustom := match ObjectView.parse rawBalCustom with | some v => v | none => default
  let parsedCustomOk := match ovCustom.parseBalanceAccumulatorField with
    | some (o, bt, lo, hi) =>
      bytesEq o sponsor && bytesEq bt (structTagBcs idSuiFramework "balance" "Balance" #[customCoinTy]) &&
      lo == 123_456 && hi == 7
    | none => false
  check parsedCustomOk "parseBalanceAccumulatorField tag 5 (custom coin)"
  IO.println "coin_res_primitives: ok"

  -- ==========================================================================
  -- 2. FundsWithdrawal PTB Execution & Accumulator Debit/Credit
  -- ==========================================================================
  let chk0 ← IO.FS.readBinFile "tests/fixtures/chk/0.chk"
  let mut pcAug := PackageCache.empty
  let mut raw0x2Genesis := ByteArray.empty
  match augmentFramework0x2 chk0 with
  | some (pc, r2) => pcAug := pc; raw0x2Genesis := r2
  | none => check false "augmentFramework0x2"

  let env141 : ReplayEnv := ⟨141, 100, 1700000000000, 1000, pcAug, ObjectTable.empty⟩
  let gasId := mkAddr 0xA1
  let gasRaw := mkCoinObj gasId 10 500_000_000 sender prevTx 988_000
  let gasRef : ObjRef := ⟨gasId, 10, objDigest gasRaw⟩
  let balSuiTag := structTagBcs idSuiFramework "balance" "Balance" #[suiCoinTypeTagBcs]

  let recipBalField := balanceAccumulatorFieldId recip suiCoinTypeTagBcs
  let sponsorBalField := balanceAccumulatorFieldId sponsor suiCoinTypeTagBcs

  -- 2a. CallArg::FundsWithdrawal(Sender, Balance<SUI>, 5_000_000) -> transfer_funds(w, srcAcc, recip, dstAcc)
  let txWdTransfer := encodeTxPtb
    #[encFundsWd 5_000_000 suiCoinTypeTagBcs 0, encPure suiBalField, encPure recip, encPure recipBalField]
    #[encCmdMoveCall idSuiFramework "funds_accumulator" "transfer_funds" #[balSuiTag] #[encArgIn 0, encArgIn 1, encArgIn 2, encArgIn 3]]
    sender #[gasRef] sender 1000 50_000_000
  let resWdTr := executeTx env141 txWdTransfer #[gasRaw]
  check (resWdTr.supported && resWdTr.status.isSuccess) ("FundsWithdrawal transfer failed: " ++ resWdTr.unsupportedReason)
  let fxWdTr := parseFxV2Summary resWdTr.effectsBcs
  check (fxWdTr.ok && fxWdTr.statusTag == 0 && fxWdTr.accWrites.size == 2)
    s!"FundsWithdrawal emits 2 AccumulatorWriteV1 entries (ok={fxWdTr.ok}, st={fxWdTr.statusTag}, ch={fxWdTr.changedCount}, acc={fxWdTr.accWrites.size}, fxLen={resWdTr.effectsBcs.size})"
  let sDebitOk := match findAccWrite fxWdTr.accWrites sender with
    | some aw => aw.op == 1 && aw.amount == 5_000_000 && bytesEq aw.fieldId suiBalField
    | none => false
  let rCreditOk := match findAccWrite fxWdTr.accWrites recip with
    | some aw => aw.op == 0 && aw.amount == 5_000_000 && bytesEq aw.fieldId recipBalField
    | none => false
  check (sDebitOk && rCreditOk) "FundsWithdrawal exact Split(5M) sender & Merge(5M) recip"
  IO.println s!"funds_wd_transfer: ok comp={resWdTr.gasUsed.computationCost} stor={resWdTr.gasUsed.storageCost} acc_writes={fxWdTr.accWrites.size}"

  -- 2b. CallArg::FundsWithdrawal(Sponsor, Balance<SUI>, 3_000_000) -> redeem_to_coin<SUI> + TransferObjects(recip)
  let sponsorGasId := mkAddr 0xA2
  let sponsorGasRaw := mkCoinObj sponsorGasId 12 400_000_000 sponsor prevTx 988_000
  let sponsorGasRef : ObjRef := ⟨sponsorGasId, 12, objDigest sponsorGasRaw⟩
  let txWdRedeem := encodeTxPtb
    #[encFundsWd 3_000_000 suiCoinTypeTagBcs 1, encPure sponsorBalField, encPure recip]
    #[encCmdMoveCall idSuiFramework "funds_accumulator" "redeem_to_coin" #[suiCoinTypeTagBcs] #[encArgIn 0, encArgIn 1],
      encCmdTransfer #[encArgRes 0] (encArgIn 2)]
    sender #[sponsorGasRef] sponsor 1000 50_000_000
  let resWdRed := executeTx env141 txWdRedeem #[sponsorGasRaw]
  check (resWdRed.supported && resWdRed.status.isSuccess) ("FundsWithdrawal sponsor redeem failed: " ++ resWdRed.unsupportedReason)
  check (resWdRed.writtenObjects.size == 2) "FundsWithdrawal redeem writes gas coin + new concrete Coin<SUI>"
  let fxWdRed := parseFxV2Summary resWdRed.effectsBcs
  let spDebitOk := match findAccWrite fxWdRed.accWrites sponsor with
    | some aw => aw.op == 1 && aw.amount == 3_000_000 && bytesEq aw.fieldId sponsorBalField
    | none => false
  check spDebitOk "sponsor accumulator debited exact Split(3_000_000)"
  let mut mintedOk := false
  for i in [0:resWdRed.writtenObjects.size] do
    let w := resWdRed.writtenObjects[i]!
    if !(bytesEq w.id sponsorGasId) then
      match ObjectView.parse w.bytes with
      | some ov =>
        match ov.coinBalance with
        | some bal =>
          if bal == 3_000_000 && bytesEq ov.ownerBytes ((ByteArray.empty.push 0) ++ recip) then
            mintedOk := true
        | none => pure ()
      | none => pure ()
  check mintedOk "redeemed Coin<SUI> has balance 3_000_000 owned by recip"
  IO.println s!"funds_wd_sponsor_redeem: ok written={resWdRed.writtenObjects.size} comp={resWdRed.gasUsed.computationCost}"

  -- 2c. Over-withdrawal conservation guard (attempt to withdraw limit + 1 > reserved limit!)
  let extraOne := Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 ByteArray.empty 1) 0) 0) 0
  let txWdOver := encodeTxPtb
    #[encFundsWd 1_000_000 suiCoinTypeTagBcs 0, encPure suiBalField, encPure extraOne, encPure recip, encPure recipBalField]
    #[encCmdMoveCall idSuiFramework "funds_accumulator" "withdraw_over" #[balSuiTag] #[encArgIn 0, encArgIn 1, encArgIn 2, encArgIn 3, encArgIn 4]]
    sender #[gasRef] sender 1000 50_000_000
  let resWdOver := executeTx env141 txWdOver #[gasRaw]
  let overStatusOk := match resWdOver.status with
    | .failure .vmInvariantViolation none => true
    | _ => false
  check (resWdOver.supported && overStatusOk)
    "over-withdrawal must fail with ExecutionStatus::VMInvariantViolation"
  IO.println "funds_wd_conservation_guard: ok"

  -- 2d. Pre-execution InsufficientFundsForWithdraw failure
  let resInsuff := executeTxFull env141 txWdTransfer #[gasRaw] #[] CertifiedEffectsHints.empty #[] true none
  let insuffStatusOk := match resInsuff.status with
    | .failure .insufficientFundsForWithdraw none => true
    | _ => false
  check (resInsuff.supported && insuffStatusOk && resInsuff.writtenObjects.size == 1) "InsufficientFundsForWithdraw status & gas only"
  IO.println s!"funds_wd_insufficient: ok comp={resInsuff.gasUsed.computationCost}"

  -- ==========================================================================
  -- 3. Address-Balance & Coin-Reservation Gas Payments (Exact Gas + Rebate)
  -- ==========================================================================

  -- 3a. Pure address-balance gas (`payment = []`, `budget = 50_000_000`): pays gas for a FundsWithdrawal PTB!
  -- During execution ephemeral GasCoin has balance 0; unmoved GasCoin is dropped and payer is debited exact Split(5M + netGas)!
  let txAbGas := encodeTxPtb
    #[encFundsWd 5_000_000 suiCoinTypeTagBcs 0, encPure suiBalField, encPure recip, encPure recipBalField]
    #[encCmdMoveCall idSuiFramework "funds_accumulator" "transfer_funds" #[balSuiTag] #[encArgIn 0, encArgIn 1, encArgIn 2, encArgIn 3]]
    sender #[] sender 1000 50_000_000
  let resAbGas := executeTx env141 txAbGas #[]
  check (resAbGas.supported && resAbGas.status.isSuccess) ("pure address-balance gas failed: " ++ resAbGas.unsupportedReason)
  check (resAbGas.writtenObjects.size == 0) "pure address-balance gas drops ephemeral GasCoin (0 written objects)"
  let fxAbGas := parseFxV2Summary resAbGas.effectsBcs
  check (fxAbGas.ok && fxAbGas.gasObjIdx.isNone) "address-balance gas has gasObjectIndex = none"
  let (abNeg, abNetMag) := resAbGas.gasUsed.netGasSigned
  check (!abNeg && resAbGas.gasUsed.computationCost > 0 && resAbGas.gasUsed.storageCost == 0 && resAbGas.gasUsed.storageRebate == 0)
    "address-balance gas exact summary (no concrete object storage)"
  let abDebitOk := match findAccWrite fxAbGas.accWrites sender with
    | some aw => aw.op == 1 && aw.amount == 5_000_000 + abNetMag && bytesEq aw.fieldId suiBalField
    | none => false
  let abRecipOk := match findAccWrite fxAbGas.accWrites recip with
    | some aw => aw.op == 0 && aw.amount == 5_000_000 && bytesEq aw.fieldId recipBalField
    | none => false
  check (abDebitOk && abRecipOk) "address-balance gas + FundsWithdrawal debits exact 5M + netGas"
  IO.println s!"ab_gas_pure: ok comp={resAbGas.gasUsed.computationCost} stor={resAbGas.gasUsed.storageCost} split_debit={5_000_000 + abNetMag}"

  -- 3b. Pure address-balance gas with TransferObjects([GasCoin], recip) -> ephemeral coin materialized!
  let txAbTransferGas := encodeTxPtb
    #[encPure recip]
    #[encCmdTransfer #[encArgGas] (encArgIn 0)]
    sender #[] sender 1000 50_000_000
  let resAbTg := executeTx env141 txAbTransferGas #[]
  check (resAbTg.supported && resAbTg.status.isSuccess) ("ab transfer GasCoin failed: " ++ resAbTg.unsupportedReason)
  check (resAbTg.writtenObjects.size == 1) "transferred ephemeral GasCoin materialized"
  let fxAbTg := parseFxV2Summary resAbTg.effectsBcs
  let (_, tgNet) := resAbTg.gasUsed.netGasSigned
  let tgOv := match ObjectView.parse resAbTg.writtenObjects[0]!.bytes with | some v => v | none => default
  let tgBalOk := match tgOv.coinBalance with | some b => b == 50_000_000 - tgNet | none => false
  let tgDebitOk := match findAccWrite fxAbTg.accWrites sender with
    | some aw => aw.op == 1 && aw.amount == 50_000_000
    | none => false
  check (fxAbTg.gasObjIdx.isNone && tgBalOk && tgDebitOk && bytesEq tgOv.ownerBytes ((ByteArray.empty.push 0) ++ recip))
    "transferred ephemeral GasCoin has budget - netGas, payer debited full budget"
  IO.println s!"ab_gas_transfer_gascoin: ok comp={resAbTg.gasUsed.computationCost} stor={resAbTg.gasUsed.storageCost} out_bal={50_000_000 - tgNet}"

  -- 3c. Pure coin-reservation gas (`payment = [coinRes(25_000_000)]`, `budget = 20_000_000`)
  let crGasRef : ObjRef := ⟨unmaskCoinReservationId suiBalField mainnetChainId, 0, makeCoinReservationDigest 25_000_000 100⟩
  let txCrGas := encodeTxPtb
    #[encPure (Fast.push64 ByteArray.empty 500_000), encPure recip]
    #[encCmdSplit encArgGas #[encArgIn 0], encCmdTransfer #[encArgRes 0] (encArgIn 1)]
    sender #[crGasRef] sender 1000 20_000_000
  let resCrGas := executeTx env141 txCrGas #[]
  check (resCrGas.supported && resCrGas.status.isSuccess) ("coin-reservation gas failed: " ++ resCrGas.unsupportedReason)
  let fxCrGas := parseFxV2Summary resCrGas.effectsBcs
  let (_, crNet) := resCrGas.gasUsed.netGasSigned
  let crDebitOk := match findAccWrite fxCrGas.accWrites sender with
    | some aw => aw.op == 1 && aw.amount == 500_000 + crNet
    | none => false
  check (fxCrGas.gasObjIdx.isNone && crDebitOk) "coin-reservation gas exact Split(500k + netGas)"
  IO.println s!"cr_gas_pure: ok comp={resCrGas.gasUsed.computationCost} stor={resCrGas.gasUsed.storageCost}"

  -- 3d. Mixed concrete primary coin (10M) + coin-reservation (45M), budget = 50M (5M available during PTB)
  let smallGasId := mkAddr 0xA3
  let smallGasRaw := mkCoinObj smallGasId 5 10_000_000 sender prevTx 988_000
  let smallGasRef : ObjRef := ⟨smallGasId, 5, objDigest smallGasRaw⟩
  let cr45Ref : ObjRef := ⟨unmaskCoinReservationId suiBalField mainnetChainId, 0, makeCoinReservationDigest 45_000_000 100⟩
  let txMix1 := encodeTxPtb
    #[encPure (Fast.push64 ByteArray.empty 1_000_000), encPure recip]
    #[encCmdSplit encArgGas #[encArgIn 0], encCmdTransfer #[encArgRes 0] (encArgIn 1)]
    sender #[smallGasRef, cr45Ref] sender 1000 50_000_000
  let resMix1 := executeTx env141 txMix1 #[smallGasRaw]
  check (resMix1.supported && resMix1.status.isSuccess) ("mixed concrete+cr failed: " ++ resMix1.unsupportedReason)
  let fxMix1 := parseFxV2Summary resMix1.effectsBcs
  let (m1Neg, m1Net) := resMix1.gasUsed.netGasSigned
  let expMix1Bal := if !m1Neg then 55_000_000 - 1_000_000 - m1Net else 55_000_000 - 1_000_000 + m1Net
  let mut mix1CoinOk := false
  for i in [0:resMix1.writtenObjects.size] do
    let w := resMix1.writtenObjects[i]!
    if bytesEq w.id smallGasId then
      match ObjectView.parse w.bytes with
      | some ov => match ov.coinBalance with | some b => if b == expMix1Bal then mix1CoinOk := true | none => pure ()
      | none => pure ()
  let mix1AccOk := match findAccWrite fxMix1.accWrites sender with
    | some aw => aw.op == 1 && aw.amount == 45_000_000
    | none => false
  check (fxMix1.gasObjIdx.isSome && mix1CoinOk && mix1AccOk) "mixed concrete+cr smashes 45M into primary gas coin"
  IO.println s!"cr_gas_mixed_concrete_first: ok out_gas_bal={expMix1Bal} cr_split=45000000"

  -- 3e. Mixed coin-reservation primary (45M) + concrete secondary coin (10M, rebate 988k), budget = 50M
  -- Concrete coin is deleted (rebate credited!), netGas < 10M so payer gets net Merge(10M - netGas)!
  let txMix2 := encodeTxPtb
    #[]
    #[]
    sender #[cr45Ref, smallGasRef] sender 1000 50_000_000
  let resMix2 := executeTx env141 txMix2 #[smallGasRaw]
  check (resMix2.supported && resMix2.status.isSuccess) ("mixed cr+concrete failed: " ++ resMix2.unsupportedReason)
  check (resMix2.writtenObjects.size == 0) "secondary concrete coin deleted, ephemeral gas coin dropped"
  check (resMix2.gasUsed.storageRebate == 987_901 && resMix2.gasUsed.nonRefundableStorageFee == 99)
    ("exact storage rebate 987901 + nonref 99 (rate=9999 at pv=141), got " ++ toString resMix2.gasUsed.storageRebate)
  let fxMix2 := parseFxV2Summary resMix2.effectsBcs
  let (m2Neg, m2Net) := resMix2.gasUsed.netGasSigned
  let expCredit := if m2Neg then 10_000_000 + m2Net else 10_000_000 - m2Net
  let mix2AccOk := match findAccWrite fxMix2.accWrites sender with
    | some aw => aw.op == 0 && aw.amount == expCredit
    | none => false
  check (fxMix2.gasObjIdx.isNone && mix2AccOk) "mixed cr+concrete credits Merge(10M - netGas) with rebate"
  IO.println s!"cr_gas_mixed_cr_first: ok comp={resMix2.gasUsed.computationCost} rebate={resMix2.gasUsed.storageRebate} net_merge={expCredit}"

  -- 3f. Address-balance gas abort rollback (split > budget -> MoveAbort, 0 written objects, Split(netGas))
  let txAbAbort := encodeTxPtb
    #[encPure (Fast.push64 ByteArray.empty 99_000_000), encPure recip]
    #[encCmdMoveCall idSuiFramework "coin" "split" #[suiCoinTypeTagBcs] #[encArgGas, encArgIn 0],
      encCmdTransfer #[encArgRes 0] (encArgIn 1)]
    sender #[] sender 1000 50_000_000
  let resAbAbort := executeTx env141 txAbAbort #[]
  check (resAbAbort.supported && !resAbAbort.status.isSuccess && resAbAbort.writtenObjects.size == 0)
    "ab gas abort rolls back cleanly"
  let fxAbAbort := parseFxV2Summary resAbAbort.effectsBcs
  let (_, abAbNet) := resAbAbort.gasUsed.netGasSigned
  let abAbDebitOk := match findAccWrite fxAbAbort.accWrites sender with
    | some aw => aw.op == 1 && aw.amount == abAbNet
    | none => false
  check abAbDebitOk "ab gas abort charges exact Split(netGas)"
  IO.println s!"ab_gas_abort_rollback: ok comp={resAbAbort.gasUsed.computationCost}"

  -- 3g. GasCoin by-value into MakeMoveVec rejected with InvalidGasObject
  let txBadGasVec := encodeTxPtb
    #[]
    #[encCmdMakeVec (some gasCoinTypeTagBcs) #[encArgGas]]
    sender #[gasRef] sender 1000 50_000_000
  let resBadGasVec := executeTx env141 txBadGasVec #[gasRaw]
  let badGasStatusOk := match resBadGasVec.status with
    | .failure (.commandArgumentError 0 .invalidGasCoinUsage) (some 0) => true
    | _ => false
  check (resBadGasVec.supported && badGasStatusOk) "GasCoin into MakeMoveVec fails with InvalidGasObject"
  IO.println "gascoin_by_value_guard: ok"

  -- ==========================================================================
  -- 4. On-Demand Missing Package + Dynamic-Field Child Detection & Verified Fetch
  -- ==========================================================================

  -- 4a. Missing package detection in ExecResult.missing.packages
  let emptyEnv : ReplayEnv := ReplayEnv.init 141 100 1700000000000 1000
  let txNeed0x2 := encodeTxPtb
    #[encPure (Fast.push64 ByteArray.empty 1000), encPure recip]
    #[encCmdMoveCall idSuiFramework "coin" "split" #[suiCoinTypeTagBcs] #[encArgGas, encArgIn 0],
      encCmdTransfer #[encArgRes 0] (encArgIn 1)]
    sender #[gasRef] sender 1000 50_000_000
  let resMissPkg := executeTx emptyEnv txNeed0x2 #[gasRaw]
  let mut reported0x2 := false
  for i in [0:resMissPkg.missing.packages.size] do
    if bytesEq resMissPkg.missing.packages[i]! idSuiFramework then reported0x2 := true
  check (!resMissPkg.supported && reported0x2) "missing 0x2 package reported in ExecResult.missing.packages"
  IO.println s!"missing_pkg_detect: ok count={resMissPkg.missing.packages.size}"

  -- 4b. Missing dynamic-field child detection in ExecResult.missing.objects
  -- Call 0x2::dynamic_field::exists_with_type<u64, u64>(&gasCoin.id? no, use Clock or UID-bearing object)
  -- Call 0x2::dynamic_field::borrow_child_object<u64>(&mut uid, childId) via a real child lookup on a parent UID!
  -- Wait: 0x2::dynamic_field::exists_with_type_ takes (&UID, K) -> use 0x2::clock::Clock? No, check 0x2::bag or 0x2::object_table!
  -- Simplest: 0x2::bag::Bag has layout { id: UID, size: u64 }, and 0x2::bag::contains<u64>(&Bag, u64) calls ObjectRuntime.fromStore!
  let bagId := mkAddr 0xB1
  let bagTag := structTagBcs idSuiFramework "bag" "Bag" #[]
  let bagRaw := encodeMoveObjectBcs (moveObjectHeader bagTag true) 77
    (Fast.push64 bagId 1) ((ByteArray.empty.push 0) ++ sender) prevTx 988_000
  let bagRef : ObjRef := ⟨bagId, 77, objDigest bagRaw⟩
  let keyBytes := Fast.push64 ByteArray.empty 42
  let expectedChildId := Blake2b.hash256 (Fast.push64 ((ByteArray.empty.push 0xf0) ++ bagId) keyBytes.size.toUInt64 ++ keyBytes ++ (ByteArray.empty.push 2)) -- TypeTag::U64 = 2
  let txReadChild := encodeTxPtb
    #[encImmOwned bagRef, encPure keyBytes]
    #[encCmdMoveCall idSuiFramework "bag" "contains" #[ByteArray.empty.push 2] #[encArgIn 0, encArgIn 1]]
    sender #[gasRef] sender 1000 50_000_000
  let resMissChild := executeTx env141 txReadChild #[gasRaw, bagRaw]
  let mut foundMissingChild := false
  for i in [0:resMissChild.missing.objects.size] do
    let mo := resMissChild.missing.objects[i]!
    if bytesEq mo.id expectedChildId && mo.versionBound == 77 then
      foundMissingChild := true
  check (resMissChild.supported && foundMissingChild)
    "missing dynamic-field child ID & parent rootVersion(77) reported in ExecResult.missing.objects"
  IO.println "missing_df_child_detect: ok bound=77"

  -- 4c. HistoryFetch.verifyAgainstCertifiedDigest: accept valid, refuse tampered payload/version/ID
  let compObj ← IO.FS.readBinFile "tests/fixtures/objverify/computer/object.bcs"
  let compPo := match Sui.parseObjectBcs compObj with | some p => p | none => default
  let compDig := Sui.objectDigest compObj ⟨0, compObj.size⟩
  check (verifyAgainstCertifiedDigest compObj compPo.id (some compPo.version) compDig).isOk
    "verifyAgainstCertifiedDigest accepts valid mainnet object"
  let tamperedComp := flipByte compObj (compObj.size - 10) 1
  let resTamperDig := verifyAgainstCertifiedDigest tamperedComp compPo.id (some compPo.version) compDig
  let tamperDigRefused := match resTamperDig with | .err .objectDigestMismatch => true | _ => false
  check tamperDigRefused "verifyAgainstCertifiedDigest refuses tampered payload"
  let resWrongVer := verifyAgainstCertifiedDigest compObj compPo.id (some (compPo.version + 1)) compDig
  let wrongVerRefused := match resWrongVer with | .err (.versionMismatch _ _) => true | _ => false
  check wrongVerRefused "verifyAgainstCertifiedDigest refuses wrong version"
  let resWrongId := verifyAgainstCertifiedDigest compObj (mkAddr 0xEE) (some compPo.version) compDig
  let wrongIdRefused := match resWrongId with | .err .objectIdMismatch => true | _ => false
  check wrongIdRefused "verifyAgainstCertifiedDigest refuses wrong ID"
  IO.println "verify_certified_digest: ok (accept=1, refuse_tampered=3)"

  -- 4d. HistoryFetch.verifyFetchedObjectProof & verifyFetchedObjectFromCheckpointBlob (real BLS12-381!)
  let tc1326Raw ← IO.FS.readBinFile "tests/fixtures/objverify/committee_1326.bin"
  let tc1326 := match TrustedCommittee.decode tc1326Raw with | some c => c | none => default
  let compSum ← IO.FS.readBinFile "tests/fixtures/objverify/computer/summary.bcs"
  let compSig ← IO.FS.readBinFile "tests/fixtures/objverify/computer/sig.bcs"
  let compCon ← IO.FS.readBinFile "tests/fixtures/objverify/computer/contents.bcs"
  let compEff ← IO.FS.readBinFile "tests/fixtures/objverify/computer/effects.bcs"
  check (verifyFetchedObjectProof tc1326 compSum compSig compCon compEff compObj (some compPo.id) (some compPo.version)).isOk
    "BLS12-381 proof accepts valid mainnet computer object"
  let badObjBls := verifyFetchedObjectProof tc1326 compSum compSig compCon compEff tamperedComp (some compPo.id) none
  check (match badObjBls with | .err .objectDigestMismatch => true | _ => false)
    "BLS12-381 proof refuses tampered object"
  let badEffBls := verifyFetchedObjectProof tc1326 compSum compSig compCon (flipByte compEff 5 1) compObj (some compPo.id) none
  check (match badEffBls with | .err .effectsDigestMismatch => true | _ => false)
    "BLS12-381 proof refuses tampered effects"
  let badSigBls := verifyFetchedObjectProof tc1326 compSum (flipByte compSig 10 1) compCon compEff compObj (some compPo.id) none
  check (match badSigBls with | .err (.badCertificate _) => true | _ => false)
    "BLS12-381 proof refuses tampered quorum signature"

  -- Vault proof (shared object)
  let vaultObj ← IO.FS.readBinFile "tests/fixtures/objverify/vault/object.bcs"
  let vaultPo := match Sui.parseObjectBcs vaultObj with | some p => p | none => default
  let vaultSum ← IO.FS.readBinFile "tests/fixtures/objverify/vault/summary.bcs"
  let vaultSig ← IO.FS.readBinFile "tests/fixtures/objverify/vault/sig.bcs"
  let vaultCon ← IO.FS.readBinFile "tests/fixtures/objverify/vault/contents.bcs"
  let vaultEff ← IO.FS.readBinFile "tests/fixtures/objverify/vault/effects.bcs"
  check (verifyFetchedObjectProof tc1326 vaultSum vaultSig vaultCon vaultEff vaultObj (some vaultPo.id) (some vaultPo.version)).isOk
    "BLS12-381 proof accepts valid mainnet shared vault object"

  -- 4e. End-to-end verified on-demand package fetch from genesis checkpoint blob + retry execution!
  let bdRaw ← IO.FS.readBinFile "data/epochs/mainnet.epochs"
  let bd := Bundle.parse bdRaw
  let tc0 := match TrustedCommittee.fromBundleAtEpoch bd mainnetGenesisDigest 0 with
    | .ok c => c
    | .err _ => default
  let pkg0x2Ver := verifyFetchedObjectFromCheckpointBlob tc0 chk0 raw0x2Genesis (some idSuiFramework) (some 1)
  check pkg0x2Ver.isOk "verifyFetchedObjectFromCheckpointBlob BLS-verifies 0x2 MovePackage from 0.chk"
  let tamperedPkg := flipByte raw0x2Genesis (raw0x2Genesis.size / 2) 1
  let pkgBad := verifyFetchedObjectFromCheckpointBlob tc0 chk0 tamperedPkg (some idSuiFramework) (some 1)
  check (match pkgBad with | .err .objectDigestMismatch => true | _ => false)
    "verifyFetchedObjectFromCheckpointBlob refuses tampered MovePackage bytecode"
  let tamperedPkgPrev := flipByte raw0x2Genesis (raw0x2Genesis.size - 20) 1
  let pkgBadPrev := verifyFetchedObjectFromCheckpointBlob tc0 chk0 tamperedPkgPrev (some idSuiFramework) (some 1)
  check (match pkgBadPrev with | .err .txNotInCheckpoint => true | _ => false)
    "verifyFetchedObjectFromCheckpointBlob refuses tampered previous_transaction"

  -- Extract transitive linkage deps from verified 0x2 -> finds 0x1, verify 0x1, retry txNeed0x2!
  let deps0x2 := extractPackageLinkageIds raw0x2Genesis
  let mut hasDep0x1 := false
  for i in [0:deps0x2.size] do
    if bytesEq deps0x2[i]! idMoveStdlib then hasDep0x1 := true
  check hasDep0x1 "extractPackageLinkageIds finds 0x1 dependency of 0x2"
  let raw0x1Genesis := match (PackageCache.empty.loadFromCheckpoint chk0).get idMoveStdlib 0 with | some r => r | none => ByteArray.empty
  check (verifyFetchedObjectFromCheckpointBlob tc0 chk0 raw0x1Genesis (some idMoveStdlib) (some 1)).isOk
    "BLS-verifies transitive dependency 0x1 MovePackage from 0.chk"
  let envRecovered : ReplayEnv := { emptyEnv with
    pkgs := (emptyEnv.pkgs.addObject raw0x2Genesis 0).addObject raw0x1Genesis 0 }
  let resAfterFetch := executeTx envRecovered txNeed0x2 #[gasRaw]
  check (resAfterFetch.supported && resAfterFetch.status.isSuccess && resAfterFetch.writtenObjects.size == 2)
    "re-execution succeeds after BLS-verified package closure fetch"
  IO.println "verify_bls_and_retry: ok (computer+vault+0x2+0x1 verified, tampered refused)"

  -- 4f. HistoryFetch wire helpers: RoaringBitmap encoder, ISO-8601 UTC ms parser, JSON navigator
  let testSigners : Array UInt16 := #[0, 2, 5, 17, 42, 99, 124]
  let roar := encodeSignersRoaring testSigners
  let bInfo := Bitmap.validate roar 0 roar.size
  let members := Bitmap.members roar 0
  check (bInfo.ok && bInfo.card == 7 && members.size == 7 && members[0]! == 0 && members[6]! == 124)
    "encodeSignersRoaring round-trip validated by Bitmap.validate & Bitmap.members"
  check (match parseIso8601Ms "1970-01-01T00:00:00.000Z" with | some v => v == 0 | none => false) "parseIso8601Ms epoch 0"
  check (match parseIso8601Ms "2026-11-06T00:05:44.619Z" with | some v => v == 1793923544619 | none => false) "parseIso8601Ms epoch 1303"
  let sampleJson := "{\"data\":{\"epoch\":{\"referenceGasPrice\":\"100\",\"epochId\":1303,\"signersMap\":[0,3,7]}}}".toUTF8
  let jOk := match jsonField sampleJson 0 "data" with
    | some d => match jsonField sampleJson d "epoch" with
      | some e =>
        let rOk := match jsonField sampleJson e "referenceGasPrice" with
          | some o => match jsonGetU64 sampleJson o with | some v => v == 100 | none => false
          | none => false
        let iOk := match jsonField sampleJson e "epochId" with
          | some o => match jsonGetU64 sampleJson o with | some v => v == 1303 | none => false
          | none => false
        let sOk := match jsonField sampleJson e "signersMap" with
          | some o => match jsonGetU16Array sampleJson o with | some a => a.size == 3 && a[2]! == 7 | none => false
          | none => false
        rOk && iOk && sOk
      | none => false
    | none => false
  check jOk "JSON span navigator (quoted BigInt, bare int, u16 array)"
  IO.println "history_fetch_wire: ok"
  IO.println "ALL EXEC HISTORY & FUNDS TESTS PASSED"
