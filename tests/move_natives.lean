import Fast
import Encoding.Bcs
import Encoding.Hex
import Crypto.Blake2b
import Crypto.Keccak
import Crypto.Bls12381
import Crypto.Bn254
import Crypto.Groth16
import Crypto.ZkLogin
import Move.Format
import Move.Value
import Move.ObjectRuntime
import Move.NativeCrypto
import Move.NativeValidator
import Move.NativeNitro
import Move.Natives
import Sui.Protocol

open Move.Format
open Move.Value
open Move.ObjectRuntime
open Move.Natives
open Move.NativeCrypto

private def hexToBytes (s : String) : ByteArray :=
  Hex.decode s

private def mkAddr (last : UInt8) : ByteArray :=
  (Fast.zeroed 31 32).push last

private def mkStructTagBcs (addr : ByteArray) (modName structName : String) : ByteArray :=
  let mb := modName.toUTF8
  let sb := structName.toUTF8
  let b0 := ((ByteArray.empty.push 7) ++ addr)
  let b1 := (Bcs.putUleb b0 mb.size) ++ mb
  let b2 := (Bcs.putUleb b1 sb.size) ++ sb
  b2.push 0

private def mkObjU64Layout : MoveLayout :=
  #[⟨LTag.struct_, 2, 0, false⟩,
    ⟨LTag.struct_, 1, 0, true⟩, ⟨LTag.struct_, 1, 0, false⟩, ⟨LTag.address, 0, 0, false⟩,
    ⟨LTag.u64, 0, 0, false⟩]

private def mkObjU64Val (h0 : Heap) (id : ByteArray) (v : UInt64) : HeapVal :=
  let ra := h0.allocAddress id
  let rId := ra.heap.allocStruct #[ra.val]
  let rUid := rId.heap.allocStruct #[rId.val]
  rUid.heap.allocStruct #[rUid.val, Value.mkU64 v]

private def mkUidVal (h0 : Heap) (id : ByteArray) : HeapVal :=
  let ra := h0.allocAddress id
  let rId := ra.heap.allocStruct #[ra.val]
  rId.heap.allocStruct #[rId.val]

private def mkIdVal (h0 : Heap) (id : ByteArray) : HeapVal :=
  let ra := h0.allocAddress id
  ra.heap.allocStruct #[ra.val]

private def readBoolRet (res : NativeResult) : Bool × UInt64 :=
  match res with
  | .ok cost rets _ _ => (rets.size == 1 && rets[0]!.a != 0, cost)
  | _ => (false, 0)

private def readBytesRet (res : NativeResult) : ByteArray × UInt64 :=
  match res with
  | .ok cost rets h _ =>
    if rets.size == 1 && rets[0]!.tag == ValueTag.container then
      let c := h.containers[rets[0]!.a.toNat]!
      (c.bytes.extract 0 c.len, cost)
    else (ByteArray.empty, cost)
  | _ => (ByteArray.empty, 0)

private def abortCode (res : NativeResult) : Option UInt64 :=
  match res with | .abort _ c _ _ => some c | _ => none

private def vmErrMajor (res : NativeResult) : Option Nat :=
  match res with | .vmErr m _ _ _ _ => some m | _ => none

private def bytesEq (a b : ByteArray) : Bool :=
  a.size == b.size && Fast.sameAt a 0 b 0 a.size

private def optU64Eq (a : Option UInt64) (b : UInt64) : Bool :=
  match a with | some v => v == b | none => false

private def optNatEq (a : Option Nat) (b : Nat) : Bool :=
  match a with | some v => v == b | none => false

private def chk (st : Nat × Nat) (name : String) (cond : Bool) : IO (Nat × Nat) := do
  if cond then
    return (st.1 + 1, st.2)
  else
    IO.println s!"FAIL: {name}"
    return (st.1, st.2 + 1)

def main : IO Unit := do
  let mut st : Nat × Nat := (0, 0)

  let pv : Nat := 142
  let budget : UInt64 := 100000000
  let sender := mkAddr 0x5a
  let digest := mkAddr 0xd1
  let sponsor := mkAddr 0x77
  let envBase := (NativeEnv.fromProtocol pv).withTxContext sender digest 1304 1762400000000 538 750 50000000 (some sponsor) 0

  -- 1. 0x2::address::{from_bytes, to_u256, from_u256}
  let h0 := Heap.empty
  let aBytes := hexToBytes "0000000000000000000000000000000000000000000000000000000000000102"
  let rBv := h0.allocBytesVec aBytes
  match dispatchTy envBase budget rBv.heap 2 "address" "from_bytes" #[] #[rBv.val] with
  | .ok c rets h1 _ =>
    let gotA := h1.readBox32 rets[0]!.a
    st ← chk st "address::from_bytes" (bytesEq gotA aBytes && c > 0)
    match dispatchTy envBase budget h1 2 "address" "to_u256" #[] #[rets[0]!] with
    | .ok _ uRets h2 _ =>
      let uLe := h2.readBox32 uRets[0]!.a
      st ← chk st "address::to_u256" (uLe[0]! == 2 && uLe[1]! == 1 && uLe[31]! == 0)
      match dispatchTy envBase budget h2 2 "address" "from_u256" #[] #[uRets[0]!] with
      | .ok _ aRets h3 _ => st ← chk st "address::from_u256" (bytesEq (h3.readBox32 aRets[0]!.a) aBytes)
      | _ => st ← chk st "address::from_u256" false
    | _ => st ← chk st "address::to_u256" false
  | _ => st ← chk st "address::from_bytes" false
  let rBad := h0.allocBytesVec (hexToBytes "deadbeef")
  st ← chk st "address::from_bytes abort" (optU64Eq (abortCode (dispatchTy envBase budget rBad.heap 2 "address" "from_bytes" #[] #[rBad.val])) 0)

  -- 2. 0x2::hash::{blake2b256, keccak256} & 0x2::hmac::hmac_sha3_256
  let rMsg := h0.allocBytesVec "hello".toUTF8
  let (b2, cB2) := readBytesRet (dispatchTy envBase budget rMsg.heap 2 "hash" "blake2b256" #[] #[rMsg.val])
  st ← chk st "hash::blake2b256" (bytesEq b2 (Blake2b.hash256 "hello".toUTF8) && cB2 > 0)
  let (kk, cKk) := readBytesRet (dispatchTy envBase budget rMsg.heap 2 "hash" "keccak256" #[] #[rMsg.val])
  st ← chk st "hash::keccak256" (bytesEq kk (Keccak.hash "hello".toUTF8) && cKk > 0)
  let rKey := rMsg.heap.allocBytesVec "key".toUTF8
  let (hm, cHm) := readBytesRet (dispatchTy envBase budget rKey.heap 2 "hmac" "hmac_sha3_256" #[] #[rKey.val, rMsg.val])
  st ← chk st "hmac::hmac_sha3_256" (hm.size == 32 && bytesEq hm (hmacSha3_256 "key".toUTF8 "hello".toUTF8) && cHm > 0)

  -- 3. 0x2::tx_context
  match dispatchTy envBase budget h0 2 "tx_context" "native_sender" #[] #[] with
  | .ok _ rets h1 _ => st ← chk st "tx_context::sender" (bytesEq (h1.readBox32 rets[0]!.a) sender)
  | _ => st ← chk st "tx_context::sender" false
  match dispatchTy envBase budget h0 2 "tx_context" "native_epoch" #[] #[] with
  | .ok _ rets _ _ => st ← chk st "tx_context::epoch" (rets[0]!.a == 1304)
  | _ => st ← chk st "tx_context::epoch" false
  match dispatchTy envBase budget h0 2 "tx_context" "native_epoch_timestamp_ms" #[] #[] with
  | .ok _ rets _ _ => st ← chk st "tx_context::epoch_ts" (rets[0]!.a == 1762400000000)
  | _ => st ← chk st "tx_context::epoch_ts" false
  match dispatchTy envBase budget h0 2 "tx_context" "native_rgp" #[] #[] with
  | .ok _ rets _ _ => st ← chk st "tx_context::rgp" (rets[0]!.a == 538)
  | _ => st ← chk st "tx_context::rgp" false
  match dispatchTy envBase budget h0 2 "tx_context" "native_gas_price" #[] #[] with
  | .ok _ rets _ _ => st ← chk st "tx_context::gas_price" (rets[0]!.a == 750)
  | _ => st ← chk st "tx_context::gas_price" false
  match dispatchTy envBase budget h0 2 "tx_context" "native_gas_budget" #[] #[] with
  | .ok _ rets _ _ => st ← chk st "tx_context::gas_budget" (rets[0]!.a == 50000000)
  | _ => st ← chk st "tx_context::gas_budget" false
  match dispatchTy envBase budget h0 2 "tx_context" "native_sponsor" #[] #[] with
  | .ok _ rets h1 _ =>
    let c := h1.containers[rets[0]!.a.toNat]!
    st ← chk st "tx_context::sponsor" (c.len == 1 && bytesEq (c.bytes.extract 0 32) sponsor)
  | _ => st ← chk st "tx_context::sponsor" false
  match dispatchTy envBase budget h0 2 "tx_context" "fresh_id" #[] #[] with
  | .ok _ rets h1 env1 =>
    let fid0 := h1.readBox32 rets[0]!.a
    st ← chk st "tx_context::fresh_id" (env1.txIdsCreated == 1 && env1.rt.newIds.contains fid0)
    match dispatchTy env1 budget h1 2 "tx_context" "last_created_id" #[] #[] with
    | .ok _ rets2 h2 _ => st ← chk st "tx_context::last_created_id" (bytesEq (h2.readBox32 rets2[0]!.a) fid0)
    | _ => st ← chk st "tx_context::last_created_id" false
  | _ => st ← chk st "tx_context::fresh_id" false

  -- 4. 0x2::types::is_one_time_witness & 0x2::protocol_config::is_feature_enabled
  let otwTag := mkStructTagBcs (mkAddr 0x42) "my_coin" "MY_COIN"
  let otwLay : MoveLayout := #[⟨LTag.struct_, 1, 0, false⟩, ⟨LTag.bool, 0, 0, false⟩]
  let otwTy := TyArgInfo.fromBcs otwTag ByteArray.empty true true otwLay
  let notOtwTag := mkStructTagBcs (mkAddr 0x42) "my_coin" "OTHER"
  let notOtwTy := TyArgInfo.fromBcs notOtwTag ByteArray.empty true true otwLay
  st ← chk st "types::is_one_time_witness true" (readBoolRet (dispatchTy envBase budget h0 2 "types" "is_one_time_witness" #[otwTy] #[])).1
  st ← chk st "types::is_one_time_witness false" (!(readBoolRet (dispatchTy envBase budget h0 2 "types" "is_one_time_witness" #[notOtwTy] #[])).1)
  let rFeat := h0.allocBytesVec "enable_poseidon".toUTF8
  st ← chk st "protocol_config::is_feature_enabled" (readBoolRet (dispatchTy envBase budget rFeat.heap 2 "protocol_config" "is_feature_enabled" #[] #[rFeat.val])).1

  -- 5. ObjectRuntime: UIDs, transfer, share, freeze, dynamic_field, event, accumulator, scratch, clock, is_shared_input
  let parentId := mkAddr 0x10
  let childId := mkAddr 0x11
  let sharedId := mkAddr 0x12
  let newObjId := mkAddr 0x13
  let recObjId := mkAddr 0x14
  let objTag := mkStructTagBcs (mkAddr 0x99) "m" "Obj"
  let objTy := TyArgInfo.fromBcs objTag ByteArray.empty true true mkObjU64Layout
  let clkBytes := (mkAddr 0x06) ++ (Fast.push64 ByteArray.empty 1762600000123)
  let recBcs := recObjId ++ (Fast.push64 ByteArray.empty 777)
  let mut rt := ObjectRuntime.empty 1304 true
  rt := rt.addInput ⟨parentId, 10, Owner.address sender, #[parentId]⟩
  rt := rt.addInput ⟨sharedId, 5, Owner.shared 5, #[sharedId]⟩
  rt := rt.addWorldObject ⟨recObjId, Owner.address parentId, 3, Fast.zeroed 32 32, 0, Fast.zeroed 32 32, true, objTag, recBcs⟩
  rt := rt.addWorldBalance ⟨parentId, ByteArray.empty.push 3, 500, 0⟩
  rt := rt.setClockBytes (some clkBytes)
  let mut env := envBase.withRuntime rt
  let mut h := Heap.empty

  -- object::is_shared_input_impl
  let rSh := h.allocAddress sharedId; h := rSh.heap
  let rOw := h.allocAddress parentId; h := rOw.heap
  st ← chk st "object::is_shared_input true" (readBoolRet (dispatchTy env budget h 2 "object" "is_shared_input_impl" #[] #[rSh.val])).1
  st ← chk st "object::is_shared_input false" (!(readBoolRet (dispatchTy env budget h 2 "object" "is_shared_input_impl" #[] #[rOw.val])).1)

  -- clock::native_borrow
  match dispatchTy env budget h 2 "clock" "native_borrow" #[] #[] with
  | .ok _ rets h1 env1 =>
    h := h1; env := env1
    let dv := h.deref rets[0]!; h := dv.heap
    let c := h.containers[dv.val.a.toNat]!
    st ← chk st "clock::native_borrow" (c.vals[1]!.a == 1762600000123)
  | _ => st ← chk st "clock::native_borrow" false

  -- record_new_uid + share_object_impl (new succeeds, non-new aborts 0)
  let rNewAddr := h.allocAddress newObjId; h := rNewAddr.heap
  match dispatchTy env budget h 2 "object" "record_new_uid" #[] #[rNewAddr.val] with
  | .ok _ _ h1 env1 => h := h1; env := env1; st ← chk st "object::record_new_uid" true
  | _ => st ← chk st "object::record_new_uid" false
  let rNewObj := mkObjU64Val h newObjId 42; h := rNewObj.heap
  match dispatchTy env budget h 2 "transfer" "share_object_impl" #[objTy] #[rNewObj.val] with
  | .ok _ _ h1 env1 => h := h1; env := env1; st ← chk st "transfer::share_new" true
  | _ => st ← chk st "transfer::share_new" false
  let rNonNewObj := mkObjU64Val h parentId 99; h := rNonNewObj.heap
  st ← chk st "transfer::share_non_new abort" (optU64Eq (abortCode (dispatchTy env budget h 2 "transfer" "share_object_impl" #[objTy] #[rNonNewObj.val])) 0)

  -- receive_impl
  let rRecId := mkIdVal h recObjId; h := rRecId.heap
  match dispatchTy env budget h 2 "transfer" "receive_impl" #[objTy] #[rOw.val, rRecId.val, Value.mkU64 3] with
  | .ok _ rets h1 env1 =>
    h := h1; env := env1
    let c := h.containers[rets[0]!.a.toNat]!
    st ← chk st "transfer::receive_impl" (c.vals[1]!.a == 777)
  | _ => st ← chk st "transfer::receive_impl" false

  -- dynamic_field: hash_type_and_key, add, has, has_with_ty, borrow_mut + mutate
  let u64Tag := ByteArray.empty.push 2
  let u64Ty := TyArgInfo.fromBcs u64Tag ByteArray.empty true true #[⟨LTag.u64, 0, 0, false⟩]
  match dispatchTy env budget h 2 "dynamic_field" "hash_type_and_key" #[u64Ty] #[rOw.val, Value.mkU64 123] with
  | .ok _ rets h1 _ =>
    h := h1
    let exp := Blake2b.hash256 (((ByteArray.empty.push 0xf0) ++ parentId) ++ (Fast.push64 ByteArray.empty 8) ++ (Fast.push64 ByteArray.empty 123) ++ u64Tag)
    st ← chk st "df::hash_type_and_key" (bytesEq (h.readBox32 rets[0]!.a) exp)
  | _ => st ← chk st "df::hash_type_and_key" false
  let rChild := mkObjU64Val h childId 100; h := rChild.heap
  match dispatchTy env budget h 2 "dynamic_field" "add_child_object" #[objTy] #[rOw.val, rChild.val] with
  | .ok _ _ h1 env1 => h := h1; env := env1; st ← chk st "df::add_child" true
  | _ => st ← chk st "df::add_child" false
  let rChildAddr := h.allocAddress childId; h := rChildAddr.heap
  st ← chk st "df::has_child" (readBoolRet (dispatchTy env budget h 2 "dynamic_field" "has_child_object" #[] #[rOw.val, rChildAddr.val])).1
  st ← chk st "df::has_child_with_ty" (readBoolRet (dispatchTy env budget h 2 "dynamic_field" "has_child_object_with_ty" #[objTy] #[rOw.val, rChildAddr.val])).1
  let rParentUid := mkUidVal h parentId; h := rParentUid.heap
  match dispatchTy env budget h 2 "dynamic_field" "borrow_child_object_mut" #[objTy] #[rParentUid.val, rChildAddr.val] with
  | .ok _ rets h1 env1 =>
    h := h1; env := env1
    let rUpdated := mkObjU64Val h childId 200; h := rUpdated.heap
    h := h.writeRef rets[0]! rUpdated.val
    st ← chk st "df::borrow_mut_write" true
  | _ => st ← chk st "df::borrow_mut_write" false

  -- event::emit
  let evVal := rChild.val
  match dispatchTy env budget h 2 "event" "emit" #[objTy] #[evVal] with
  | .ok _ _ h1 env1 => h := h1; env := env1; st ← chk st "event::emit" true
  | _ => st ← chk st "event::emit" false

  -- accumulator & settlement
  let accId := mkAddr 0xac
  let rAcc := h.allocAddress accId; h := rAcc.heap
  match dispatchTy env budget h 2 "accumulator" "emit_deposit_event" #[u64Ty] #[rAcc.val, rOw.val, Value.mkU64 250] with
  | .ok _ _ h1 env1 => h := h1; env := env1; st ← chk st "accumulator::deposit" true
  | _ => st ← chk st "accumulator::deposit" false
  match dispatchTy env budget h 2 "accumulator_settlement" "record_settlement_sui_conservation" #[] #[Value.mkU64 1000, Value.mkU64 900] with
  | .ok _ _ h1 env1 => h := h1; env := env1; st ← chk st "accumulator::settlement" true
  | _ => st ← chk st "accumulator::settlement" false

  -- scratch: add, exists, exists_with_type, read, remove
  let scrKey := mkAddr 0x5c
  let rScrKey := h.allocAddress scrKey; h := rScrKey.heap
  match dispatchTy env budget h 2 "scratch" "add_impl" #[u64Ty] #[rScrKey.val, Value.mkU64 555] with
  | .ok _ _ h1 env1 => h := h1; env := env1; st ← chk st "scratch::add" true
  | _ => st ← chk st "scratch::add" false
  st ← chk st "scratch::exists" (readBoolRet (dispatchTy env budget h 2 "scratch" "exists_impl" #[] #[rScrKey.val])).1
  st ← chk st "scratch::exists_with_type" (readBoolRet (dispatchTy env budget h 2 "scratch" "exists_with_type_impl" #[u64Ty] #[rScrKey.val])).1
  match dispatchTy env budget h 2 "scratch" "read_impl" #[u64Ty] #[rScrKey.val] with
  | .ok _ rets h1 env1 => h := h1; env := env1; st ← chk st "scratch::read" (rets[0]!.a == 555)
  | _ => st ← chk st "scratch::read" false
  match dispatchTy env budget h 2 "scratch" "remove_impl" #[u64Ty] #[rScrKey.val] with
  | .ok _ rets h1 env1 => h := h1; env := env1; st ← chk st "scratch::remove" (rets[0]!.a == 555)
  | _ => st ← chk st "scratch::remove" false
  st ← chk st "scratch::exists_after_remove" (!(readBoolRet (dispatchTy env budget h 2 "scratch" "exists_impl" #[] #[rScrKey.val])).1)

  -- ObjectRuntime.finishFor verification
  match env.rt.finishFor h pv with
  | .ok fin =>
    st ← chk st "objrt::finish writes" (fin.writes.size == 2)
    st ← chk st "objrt::finish events" (fin.events.size == 1)
    st ← chk st "objrt::finish acc" (fin.accEvents.size == 1 && fin.accEvents[0]!.val == 250)
    st ← chk st "objrt::finish loaded" (fin.loaded.size == 1 && fin.loaded[0]!.modified)
    st ← chk st "objrt::finish created" (fin.created.size == 1)
    st ← chk st "objrt::finish settle" (fin.settlementInputSui == 1000 && fin.settlementOutputSui == 900)
  | .err _ => st ← chk st "objrt::finish" false

  -- 6. Crypto & System Natives
  let edPk := hexToBytes "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
  let edSig := hexToBytes "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
  let rEdS := h.allocBytesVec edSig; h := rEdS.heap
  let rEdP := h.allocBytesVec edPk; h := rEdP.heap
  let rEmpty := h.allocBytesVec ByteArray.empty; h := rEmpty.heap
  st ← chk st "ed25519::verify valid" (readBoolRet (dispatchTy envBase budget h 2 "ed25519" "ed25519_verify" #[] #[rEdS.val, rEdP.val, rEmpty.val])).1
  let rEdBad := h.allocBytesVec (edSig.set! 0 (edSig[0]! ^^^ 1)); h := rEdBad.heap
  st ← chk st "ed25519::verify invalid" (!(readBoolRet (dispatchTy envBase budget h 2 "ed25519" "ed25519_verify" #[] #[rEdBad.val, rEdP.val, rEmpty.val])).1)

  -- secp256k1 decompress_pubkey
  let k1G := hexToBytes "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
  let rK1G := h.allocBytesVec k1G; h := rK1G.heap
  let (k1Unc, _) := readBytesRet (dispatchTy envBase budget h 2 "ecdsa_k1" "decompress_pubkey" #[] #[rK1G.val])
  st ← chk st "ecdsa_k1::decompress_pubkey" (k1Unc.size == 65 && k1Unc[0]! == 4)

  -- secp256r1 verify
  let r1G := hexToBytes "036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296"
  let rR1G := h.allocBytesVec r1G; h := rR1G.heap
  st ← chk st "ecdsa_r1::verify invalid" (!(readBoolRet (dispatchTy envBase budget h 2 "ecdsa_r1" "secp256r1_verify" #[] #[rEdS.val, rR1G.val, rEmpty.val, Value.mkU8 1])).1)

  -- BLS12-381 group_ops: validate, add, sub, convert, pairing
  let g1Gen := Bls.g1Compress Bls.G1A.generator
  let g2Gen := blsG2Compress Bls.G2A.generator
  let rG1 := h.allocBytesVec g1Gen; h := rG1.heap
  let rG2 := h.allocBytesVec g2Gen; h := rG2.heap
  st ← chk st "group_ops::validate g1" (readBoolRet (dispatchTy envBase budget h 2 "group_ops" "internal_validate" #[] #[Value.mkU8 1, rG1.val])).1
  st ← chk st "group_ops::validate g2" (readBoolRet (dispatchTy envBase budget h 2 "group_ops" "internal_validate" #[] #[Value.mkU8 2, rG2.val])).1
  let (g1Two, _) := readBytesRet (dispatchTy envBase budget h 2 "group_ops" "internal_add" #[] #[Value.mkU8 1, rG1.val, rG1.val])
  let rG1Two := h.allocBytesVec g1Two; h := rG1Two.heap
  let (g1Back, _) := readBytesRet (dispatchTy envBase budget h 2 "group_ops" "internal_sub" #[] #[Value.mkU8 1, rG1Two.val, rG1.val])
  st ← chk st "group_ops::g1 add/sub" (bytesEq g1Back g1Gen)
  let (g1U, _) := readBytesRet (dispatchTy envBase budget h 2 "group_ops" "internal_convert" #[] #[Value.mkU8 1, Value.mkU8 4, rG1.val])
  st ← chk st "group_ops::g1 convert" (g1U.size == 96)
  let (gtVal, _) := readBytesRet (dispatchTy envBase budget h 2 "group_ops" "internal_pairing" #[] #[Value.mkU8 1, rG1.val, rG2.val])
  st ← chk st "group_ops::pairing" (gtVal.size == 576)

  -- Ristretto255 group_ops: disabled on mainnet, helper op verified directly
  let sc1 := (Fast.zeroed 32 32).set! 0 1
  let sc2 := (Fast.zeroed 32 32).set! 0 2
  let sc3 := (Fast.zeroed 32 32).set! 0 3
  let rSc1 := h.allocBytesVec sc1; h := rSc1.heap
  let rSc2 := h.allocBytesVec sc2; h := rSc2.heap
  st ← chk st "group_ops::ristretto_mainnet_disabled" (optU64Eq (abortCode (dispatchTy envBase budget h 2 "group_ops" "internal_add" #[] #[Value.mkU8 5, rSc1.val, rSc2.val])) 0)
  match ristrettoOp 5 0 sc1 sc2 with
  | some scSum => st ← chk st "group_ops::ristretto_scalar_add" (bytesEq scSum sc3)
  | none => st ← chk st "group_ops::ristretto_scalar_add" false

  -- Poseidon BN254
  let rPIn := h.allocContainer ⟨ContainerKind.vec, 0, 1, #[rSc1.val], ByteArray.empty⟩; h := rPIn.heap
  let (posOut, _) := readBytesRet (dispatchTy envBase budget h 2 "poseidon" "poseidon_bn254_internal" #[] #[Value.mkContainer rPIn.idx])
  st ← chk st "poseidon::bn254([1])" (Hex.encode posOut == "33018202c57d898b84338b16d1a4960e133c6a4d656cfec1bd62a9ea00611729")

  -- Groth16 BN254 prepare + verify
  let bnG1Pt := Groth16.p1Dec "1" "2"
  let bnG1 := Groth16.g1ToCompressed bnG1Pt
  let bnG1Neg := Groth16.g1ToCompressed (Groth16.negP1 bnG1Pt)
  let bnG2 := Groth16.g2ToCompressed Groth16.g2Gen
  let bnVk := bnG1 ++ bnG2 ++ bnG2 ++ bnG2 ++ (Fast.push64 ByteArray.empty 1) ++ bnG1
  let rBnVk := h.allocBytesVec bnVk; h := rBnVk.heap
  match dispatchTy envBase budget h 2 "groth16" "prepare_verifying_key_internal" #[] #[Value.mkU8 1, rBnVk.val] with
  | .ok _ rets h1 _ =>
    h := h1
    let pvk := h.containers[rets[0]!.a.toNat]!
    let proof := bnG1 ++ bnG2 ++ bnG1Neg
    let rProof := h.allocBytesVec proof; h := rProof.heap
    let vOk := (readBoolRet (dispatchTy envBase budget h 2 "groth16" "verify_groth16_proof_internal" #[]
      #[Value.mkU8 1, pvk.vals[0]!, pvk.vals[1]!, pvk.vals[2]!, pvk.vals[3]!, rEmpty.val, rProof.val])).1
    st ← chk st "groth16::bn254 prepare+verify valid" vOk
    let badProof := bnG1 ++ bnG2 ++ bnG1
    let rBadProof := h.allocBytesVec badProof; h := rBadProof.heap
    let vBad := (readBoolRet (dispatchTy envBase budget h 2 "groth16" "verify_groth16_proof_internal" #[]
      #[Value.mkU8 1, pvk.vals[0]!, pvk.vals[1]!, pvk.vals[2]!, pvk.vals[3]!, rEmpty.val, rBadProof.val])).1
    st ← chk st "groth16::bn254 verify invalid" (!vBad)
  | _ => st ← chk st "groth16::bn254 prepare" false

  -- zkLogin issuer check
  let issBytes := "https://accounts.google.com".toUTF8
  let seedBe := (Fast.zeroed 31 32).push 42
  let zlAddr := ZkLogin.address issBytes seedBe true
  let rZlAddr := h.allocAddress zlAddr; h := rZlAddr.heap
  let rZlSeed := h.allocU256 42 0 0 0; h := rZlSeed.heap
  let rIss := h.allocBytesVec issBytes; h := rIss.heap
  st ← chk st "zklogin::issuer valid" (readBoolRet (dispatchTy envBase budget h 2 "zklogin_verified_issuer" "check_zklogin_issuer_internal" #[] #[rZlAddr.val, rZlSeed.val, rIss.val])).1

  -- Nitro attestation parse error on garbage bytes
  let rBad2 := h.allocBytesVec (hexToBytes "deadbeef"); h := rBad2.heap
  st ← chk st "nitro::parse_error" (optU64Eq (abortCode (dispatchTy envBase budget h 2 "nitro_attestation" "load_nitro_attestation_internal" #[] #[rBad2.val, Value.mkU64 1762400000000])) 1)

  -- Validator metadata BCS malformed error
  st ← chk st "validator::malformed" (optNatEq (vmErrMajor (dispatchTy envBase budget h 3 "validator" "validate_metadata_bcs" #[] #[rBad2.val])) StatusCode.MALFORMED)

  IO.println s!"move_natives: {st.1} passed, {st.2} failed"
