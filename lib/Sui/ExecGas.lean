import Fast
import Encoding.Bcs
import Crypto.Blake2b
import Sui.Types
import Sui.Checkpoint
import Sui.Digest
import Sui.Protocol
import Move.Format
import Move.Gas
import Move.Loader
import Move.ObjectRuntime

/-!
# Sui Execution Core: Transaction Codec, Object Views, Gas Accounting & Effects Encoding

Modeled on `zui/src/exec/{gas,objects,classify,packages}.zig` and `sui-types 1.83.1`:
* Full `TransactionData` (`TransactionDataV1`, all 11 `TransactionKind`s, `ProgrammableTransaction`,
  all 7 `Command`s, `CallArg`, `ObjectArg`, `FundsWithdrawalArg`, `EndOfEpochTransactionKind`,
  `ChangeEpoch`, `GenesisTransaction`, `GasData`).
* Zero-copy `ObjectView` + `MovePackageView` parser and canonical `Object` BCS re-encoder
  (`MoveObjectType` <-> `TypeTag` BCS, `Object::` digest).
* Exact `TxGasStatus` wrapping `Move.Gas.GasMeter` for Gas Model V2 and V3 (gas model 1–15+),
  computation buckets / stepped / half-digit rounding, per-object storage cost & rebate tracking,
  half-up `senderRebate`, unmetered mode.
* Canonical BCS encoding of `TransactionEffects` (both V1 and V2), `ExecutionStatus` /
  `ExecutionErrorKind` (all 42 variants), and `TransactionEvents`, plus decoding of certified
  `TransactionEffectsV2` metadata for checkpoint replay.
-/

namespace Sui
namespace Exec

open Bcs

-- ============================================================================
-- Well-known 32-byte Addresses & ByteArray Utilities
-- ============================================================================

def zero32 : ByteArray := Fast.zeroed 32 32

def shortId (n : Nat) : ByteArray :=
  ((Fast.zeroed 30 32).push (n / 256).toUInt8).push (n % 256).toUInt8

def idMoveStdlib : ByteArray := shortId 0x1
def idSuiFramework : ByteArray := shortId 0x2
def idSuiSystem : ByteArray := shortId 0x3
def idSystemState : ByteArray := shortId 0x5
def idClock : ByteArray := shortId 0x6
def idAuthenticatorState : ByteArray := shortId 0x7
def idRandomnessState : ByteArray := shortId 0x8
def idBridge : ByteArray := shortId 0x9
def idDeepbook : ByteArray := shortId 0xdee9
def idBridgePkg : ByteArray := shortId 0xb
def idDenyList : ByteArray := shortId 0x403
def idAccumulatorRoot : ByteArray := shortId 0xacc
def idCoinRegistry : ByteArray := shortId 0xc
def idDisplayRegistry : ByteArray := shortId 0xd
def idAddressAliasState : ByteArray := shortId 0xa
def idForwardingRegistry : ByteArray := shortId 0x10

@[inline] def bytesEq (a b : ByteArray) : Bool :=
  a.size == b.size && Fast.sameAt a 0 b 0 a.size

def bytesLt (a b : ByteArray) : Bool := Id.run do
  let n := if a.size < b.size then a.size else b.size
  for i in [0:n] do
    if a[i]! < b[i]! then return true
    if a[i]! > b[i]! then return false
  return a.size < b.size

def isZero32 (a : ByteArray) : Bool :=
  a.size == 32 && Fast.sameAt a 0 zero32 0 32

def isSystemPackage (id : ByteArray) : Bool := Id.run do
  if id.size != 32 then return false
  for i in [0:30] do
    if id[i]! != 0 then return false
  let tail := id[30]!.toNat * 256 + id[31]!.toNat
  return tail == 0x1 || tail == 0x2 || tail == 0x3 || tail == 0xb || tail == 0xdee9

-- ---- Coin-reservation & address-balance accumulator helpers ----

/-- Mainnet chain identifier (genesis checkpoint digest), used to mask/unmask coin-reservation IDs
(`sui-types` `ParsedObjectRefWithdrawal` / `mask_or_unmask_id`). -/
def mainnetChainId : ByteArray :=
  Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 (ByteArray.emptyWithCapacity 32)
    0x8fa47cc18a4a8335) 0x87c9179cf9c84ab1) 0x41ae9472d05de947) 0x9b49a44622386ba4

/-- `sui-types` `ParsedDigest::is_coin_reservation_digest`: an `ImmOrOwnedObject` or gas payment ref
whose 32-byte digest ends in 20 bytes of `0xac` reserves address-balance funds (`amount` = LE u64 in
bytes `0..8`, `epoch` = LE u32 in bytes `8..12`) rather than naming a concrete on-chain object. -/
def isCoinReservationDigest (digest : ByteArray) : Bool := Id.run do
  if digest.size != 32 then return false
  for i in [12:32] do
    if digest[i]! != 0xac then return false
  return true

/-- Reserved u64 amount encoded in the first 8 LE bytes of a coin-reservation digest. -/
def coinReservationAmount (digest : ByteArray) : UInt64 :=
  if digest.size >= 8 then Fast.le64 digest 0 else 0

/-- Build a canonical 32-byte coin-reservation digest (`u64 LE amount ++ u32 LE epoch ++ 20 * 0xac`). -/
def makeCoinReservationDigest (amount : UInt64) (epoch : UInt32) : ByteArray := Id.run do
  let mut out := Fast.push32 (Fast.push64 (ByteArray.emptyWithCapacity 32) amount) epoch.toUInt64
  for _ in [0:20] do
    out := out.push 0xac
  return out

/-- `sui-types` `mask_or_unmask_id`: 32-byte XOR of a coin-reservation object ID with `chainId`. -/
def unmaskCoinReservationId (maskedId chainId : ByteArray) : ByteArray := Id.run do
  if maskedId.size != 32 || chainId.size != 32 then return maskedId
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    out := out.push (maskedId[i]! ^^^ chainId[i]!)
  return out

-- ============================================================================
-- BCS Encoding Helpers
-- ============================================================================

def pushUleb (b : ByteArray) (n0 : Nat) : ByteArray := Id.run do
  let mut out := b
  let mut n := n0
  while n >= 0x80 do
    out := out.push ((n % 0x80) + 0x80).toUInt8
    n := n / 0x80
  return out.push n.toUInt8

@[inline] def pushU16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8

@[inline] def pushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  Fast.push32 b v.toUInt64

@[inline] def pushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  Fast.push64 b v

def pushBytes (b : ByteArray) (data : ByteArray) : ByteArray :=
  (pushUleb b data.size) ++ data

def pushStr (b : ByteArray) (s : String) : ByteArray :=
  pushBytes b s.toUTF8

def pushDigest (b : ByteArray) (d : ByteArray) : ByteArray :=
  (b.push 32) ++ d

def pushOptDigest (b : ByteArray) (d : Option ByteArray) : ByteArray :=
  match d with
  | none => b.push 0
  | some x => ((b.push 1).push 32) ++ x

def pushOptU64 (b : ByteArray) (v : Option UInt64) : ByteArray :=
  match v with
  | none => b.push 0
  | some x => Fast.push64 (b.push 1) x

def pushOptU32 (b : ByteArray) (v : Option UInt32) : ByteArray :=
  match v with
  | none => b.push 0
  | some x => Fast.push32 (b.push 1) x.toUInt64

-- Digests directly over ByteArrays
def hashWithPrefix (prefixStr : String) (payload : ByteArray) : ByteArray :=
  Blake2b.hash256 (prefixStr.toUTF8 ++ payload)

def txDataDigest (raw : ByteArray) : ByteArray := hashWithPrefix "TransactionData::" raw
def objDigest (raw : ByteArray) : ByteArray := hashWithPrefix "Object::" raw
def fxDigest (raw : ByteArray) : ByteArray := hashWithPrefix "TransactionEffects::" raw
def evDigest (raw : ByteArray) : ByteArray := hashWithPrefix "TransactionEvents::" raw

-- ============================================================================
-- BCS Reading Helpers (returning value + next Cur)
-- ============================================================================

structure ReadBytes where
  cur : Cur
  val : ByteArray
  deriving Inhabited

structure ReadStr where
  cur : Cur
  val : String
  deriving Inhabited

structure ReadU64 where
  cur : Cur
  val : UInt64
  deriving Inhabited

structure ReadU16 where
  cur : Cur
  val : UInt16
  deriving Inhabited

def readFixed (b : ByteArray) (c : Cur) (n : Nat) : ReadBytes :=
  let c1 := take b c n
  if c1.err != 0 then ⟨c1, ByteArray.empty⟩
  else ⟨c1, b.extract c.pos c1.pos⟩

def readDigestNt (b : ByteArray) (c0 : Cur) : ReadBytes :=
  let n := length b c0
  if n.cur.err != 0 || n.val != 32 then ⟨fail n.cur errValue, ByteArray.empty⟩
  else readFixed b n.cur 32

def readBytesVec (b : ByteArray) (c0 : Cur) : ReadBytes :=
  let n := length b c0
  if n.cur.err != 0 then ⟨n.cur, ByteArray.empty⟩
  else readFixed b n.cur n.val

def readString (b : ByteArray) (c0 : Cur) : ReadStr :=
  let rb := readBytesVec b c0
  if rb.cur.err != 0 then ⟨rb.cur, ""⟩
  else if !(Bcs.utf8Valid rb.val 0 rb.val.size) then ⟨fail rb.cur errUtf8, ""⟩
  else ⟨rb.cur, String.fromUTF8! rb.val⟩

def readU64 (b : ByteArray) (c : Cur) : ReadU64 :=
  let c1 := u64 b c
  if c1.err != 0 then ⟨c1, 0⟩
  else ⟨c1, u64At b c.pos⟩

def readU16 (b : ByteArray) (c : Cur) : ReadU16 :=
  let c1 := u16 b c
  if c1.err != 0 then ⟨c1, 0⟩
  else ⟨c1, (Fast.le16 b c.pos).toUInt16⟩

def readOptU64 (b : ByteArray) (c0 : Cur) : Cur × Option UInt64 :=
  let t := option b c0
  if t.cur.err != 0 then (t.cur, none)
  else if t.val == 0 then (t.cur, none)
  else
    let r := readU64 b t.cur
    (r.cur, some r.val)

def readVecBytes (b : ByteArray) (c0 : Cur) : Cur × Array ByteArray := Id.run do
  let n := length b c0
  let mut c := n.cur
  if c.err != 0 then return (c, #[])
  if n.val > b.size - c.pos then return (fail c errEnd, #[])
  let mut out : Array ByteArray := Array.emptyWithCapacity (min n.val (b.size - c.pos))
  for _ in [0:n.val] do
    let r := readBytesVec b c
    c := r.cur
    if c.err != 0 then return (c, #[])
    out := out.push r.val
  return (c, out)

def readVecIds (b : ByteArray) (c0 : Cur) : Cur × Array ByteArray := Id.run do
  let n := length b c0
  let mut c := n.cur
  if c.err != 0 then return (c, #[])
  if n.val > (b.size - c.pos) / 32 then return (fail c errEnd, #[])
  let mut out : Array ByteArray := Array.emptyWithCapacity (min n.val (b.size - c.pos))
  for _ in [0:n.val] do
    let r := readFixed b c 32
    c := r.cur
    if c.err != 0 then return (c, #[])
    out := out.push r.val
  return (c, out)

-- ============================================================================
-- TransactionData AST & Decoder
-- ============================================================================

structure ObjRef where
  id : ByteArray
  version : UInt64
  digest : ByteArray
  deriving Inhabited

def readObjRef (b : ByteArray) (c0 : Cur) : Cur × ObjRef :=
  let rId := readFixed b c0 32
  let rVer := readU64 b rId.cur
  let rDig := readDigestNt b rVer.cur
  (rDig.cur, ⟨rId.val, rVer.val, rDig.val⟩)

def pushObjRef (b : ByteArray) (r : ObjRef) : ByteArray :=
  pushDigest (Fast.push64 (b ++ r.id) r.version) r.digest

structure GasData where
  payment : Array ObjRef
  owner : ByteArray
  price : UInt64
  budget : UInt64
  deriving Inhabited

inductive ObjectArg where
  | immOrOwned (ref : ObjRef)
  | shared (id : ByteArray) (initialSharedVersion : UInt64) (mutability : UInt8)
  | receiving (ref : ObjRef)
  deriving Inhabited

structure FundsWithdrawalArg where
  reservationAmount : UInt64
  typeTagBcs : ByteArray   -- T in WithdrawalTypeArg::Balance(T)
  withdrawFromTag : UInt8  -- 0 = Sender, 1 = Sponsor, 2 = SenderAllowance, 3 = FrozenAddress
  funder : ByteArray       -- funder (SenderAllowance) or seized_from (FrozenAddress)
  allowance : ByteArray    -- allowance (SenderAllowance) or seize_auth (FrozenAddress)
  deriving Inhabited

inductive CallArg where
  | pure (bytes : ByteArray)
  | object (arg : ObjectArg)
  | fundsWithdrawal (arg : FundsWithdrawalArg)
  deriving Inhabited

inductive Argument where
  | gasCoin
  | input (idx : Nat)
  | result (idx : Nat)
  | nestedResult (idx : Nat) (sub : Nat)
  deriving Inhabited

inductive Command where
  | moveCall (pkg : ByteArray) (modName : String) (fnName : String)
      (typeArgsBcs : Array ByteArray) (args : Array Argument)
  | transferObjects (objs : Array Argument) (recipient : Argument)
  | splitCoins (coin : Argument) (amounts : Array Argument)
  | mergeCoins (dest : Argument) (sources : Array Argument)
  | publish (modules : Array ByteArray) (deps : Array ByteArray)
  | makeMoveVec (optTypeBcs : Option ByteArray) (elems : Array Argument)
  | upgrade (modules : Array ByteArray) (deps : Array ByteArray) (packageId : ByteArray) (ticket : Argument)
  deriving Inhabited

structure ProgrammableTransaction where
  inputs : Array CallArg
  commands : Array Command
  deriving Inhabited

structure SystemPackageUpgrade where
  version : UInt64
  modules : Array ByteArray
  deps : Array ByteArray
  deriving Inhabited

structure ChangeEpochData where
  epoch : UInt64
  protocolVersion : UInt64
  storageCharge : UInt64
  computationCharge : UInt64
  storageRebate : UInt64
  nonRefundableStorageFee : UInt64
  epochStartTimestampMs : UInt64
  systemPackages : Array SystemPackageUpgrade
  deriving Inhabited

structure GenesisObjectRaw where
  dataBcs : ByteArray
  isPackage : Bool
  ownerBcs : ByteArray
  deriving Inhabited

structure ActiveJwkData where
  iss : String
  kid : String
  kty : String
  e : String
  n : String
  alg : String
  epoch : UInt64
  deriving Inhabited

inductive EndOfEpochKind where
  | changeEpoch (ce : ChangeEpochData)
  | authenticatorStateCreate
  | authenticatorStateExpire (minEpoch : UInt64) (initialSharedVersion : UInt64)
  | randomnessStateCreate
  | denyListStateCreate
  | bridgeStateCreate (chainId : ByteArray)
  | bridgeCommitteeInit (bridgeSharedVersion : UInt64)
  | storeExecutionTimeObservations (rawBcs : ByteArray)
  | accumulatorRootCreate
  | coinRegistryCreate
  | displayRegistryCreate
  | addressAliasStateCreate
  | writeAccumulatorStorageCost (storageCost : UInt64)
  | forwardingAddressRegistryCreate
  | freezeListCreate
  deriving Inhabited

inductive TransactionKind where
  | programmable (pt : ProgrammableTransaction)
  | changeEpoch (ce : ChangeEpochData)
  | genesis (objects : Array GenesisObjectRaw)
  | ccpV1 (epoch round commitTimestampMs : UInt64)
  | authenticatorStateUpdate (epoch round : UInt64) (newActiveJwks : Array ActiveJwkData) (initialSharedVersion : UInt64)
  | endOfEpoch (kinds : Array EndOfEpochKind)
  | randomnessStateUpdate (epoch randomnessRound : UInt64) (randomBytes : ByteArray) (initialSharedVersion : UInt64)
  | ccpV2 (epoch round commitTimestampMs : UInt64) (commitDigest : ByteArray)
  | ccpV3 (epoch round : UInt64) (subDagIndex : Option UInt64) (commitTimestampMs : UInt64) (commitDigest : ByteArray)
  | ccpV4 (epoch round : UInt64) (subDagIndex : Option UInt64) (commitTimestampMs : UInt64) (commitDigest : ByteArray) (additionalStateDigest : ByteArray)
  | programmableSystem (pt : ProgrammableTransaction)
  deriving Inhabited

structure TransactionDataV1 where
  kind : TransactionKind
  sender : ByteArray
  gasData : GasData
  deriving Inhabited

-- ---- Decoding helpers for TransactionData ----

private def readArgument (b : ByteArray) (c0 : Cur) : Cur × Argument :=
  let t := tag b c0 4
  if t.cur.err != 0 then (t.cur, .gasCoin)
  else if t.val == 0 then (t.cur, .gasCoin)
  else if t.val == 1 then
    let r := readU16 b t.cur
    (r.cur, .input r.val.toNat)
  else if t.val == 2 then
    let r := readU16 b t.cur
    (r.cur, .result r.val.toNat)
  else
    let r1 := readU16 b t.cur
    let r2 := readU16 b r1.cur
    (r2.cur, .nestedResult r1.val.toNat r2.val.toNat)

private def readVecArgument (b : ByteArray) (c0 : Cur) : Cur × Array Argument := Id.run do
  let n := length b c0
  let mut c := n.cur
  if c.err != 0 then return (c, #[])
  if n.val > b.size - c.pos then return (fail c errEnd, #[])
  let mut out : Array Argument := Array.emptyWithCapacity (min n.val (b.size - c.pos))
  for _ in [0:n.val] do
    let (c1, a) := readArgument b c
    c := c1
    if c.err != 0 then return (c, #[])
    out := out.push a
  return (c, out)

private def readTypeInputBcs (b : ByteArray) (c0 : Cur) : Cur × ByteArray :=
  let s := c0.pos
  let c1 := Sui.typeInput b c0
  if c1.err != 0 then (c1, ByteArray.empty)
  else (c1, b.extract s c1.pos)

private def readVecTypeInputBcs (b : ByteArray) (c0 : Cur) : Cur × Array ByteArray := Id.run do
  let n := length b c0
  let mut c := n.cur
  if c.err != 0 then return (c, #[])
  if n.val > b.size - c.pos then return (fail c errEnd, #[])
  let mut out : Array ByteArray := Array.emptyWithCapacity (min n.val (b.size - c.pos))
  for _ in [0:n.val] do
    let (c1, tb) := readTypeInputBcs b c
    c := c1
    if c.err != 0 then return (c, #[])
    out := out.push tb
  return (c, out)

private def readCallArg (b : ByteArray) (c0 : Cur) : Cur × CallArg :=
  let t := tag b c0 3
  if t.cur.err != 0 then (t.cur, .pure ByteArray.empty)
  else if t.val == 0 then
    let rb := readBytesVec b t.cur
    (rb.cur, .pure rb.val)
  else if t.val == 1 then
    let ot := tag b t.cur 3
    if ot.cur.err != 0 then (ot.cur, .pure ByteArray.empty)
    else if ot.val == 0 then
      let (c1, r) := readObjRef b ot.cur
      (c1, .object (.immOrOwned r))
    else if ot.val == 1 then
      let rId := readFixed b ot.cur 32
      let rIsv := readU64 b rId.cur
      let rMut := tag b rIsv.cur 3
      (rMut.cur, .object (.shared rId.val rIsv.val rMut.val.toUInt8))
    else
      let (c1, r) := readObjRef b ot.cur
      (c1, .object (.receiving r))
  else
    -- FundsWithdrawalArg { reservation: MaxAmountU64(u64), type_arg: Balance(TypeTag), withdraw_from }
    let rResTag := tag b t.cur 1
    let rAmt := readU64 b rResTag.cur
    let rTyTag := tag b rAmt.cur 1
    let tyStart := rTyTag.cur.pos
    let cTy := Sui.typeTag b rTyTag.cur
    let tyBcs := if cTy.err == 0 then b.extract tyStart cTy.pos else ByteArray.empty
    let rWf := tag b cTy 4
    if rWf.cur.err != 0 then (rWf.cur, .pure ByteArray.empty)
    else if rWf.val == 2 || rWf.val == 3 then
      let rF := readFixed b rWf.cur 32
      let rA := readFixed b rF.cur 32
      (rA.cur, .fundsWithdrawal ⟨rAmt.val, tyBcs, rWf.val.toUInt8, rF.val, rA.val⟩)
    else
      (rWf.cur, .fundsWithdrawal ⟨rAmt.val, tyBcs, rWf.val.toUInt8, zero32, zero32⟩)

private def readCommand (b : ByteArray) (c0 : Cur) : Cur × Command :=
  let t := tag b c0 7
  let c := t.cur
  if c.err != 0 then (c, .publish #[] #[])
  else if t.val == 0 then
    let rPkg := readFixed b c 32
    let rMod := readString b rPkg.cur
    let rFn := readString b rMod.cur
    let (c1, tys) := readVecTypeInputBcs b rFn.cur
    let (c2, args) := readVecArgument b c1
    (c2, .moveCall rPkg.val rMod.val rFn.val tys args)
  else if t.val == 1 then
    let (c1, objs) := readVecArgument b c
    let (c2, rec) := readArgument b c1
    (c2, .transferObjects objs rec)
  else if t.val == 2 then
    let (c1, coin) := readArgument b c
    let (c2, amts) := readVecArgument b c1
    (c2, .splitCoins coin amts)
  else if t.val == 3 then
    let (c1, dst) := readArgument b c
    let (c2, srcs) := readVecArgument b c1
    (c2, .mergeCoins dst srcs)
  else if t.val == 4 then
    let (c1, mods) := readVecBytes b c
    let (c2, deps) := readVecIds b c1
    (c2, .publish mods deps)
  else if t.val == 5 then
    let o := option b c
    if o.cur.err != 0 then (o.cur, .makeMoveVec none #[])
    else if o.val == 1 then
      let (c1, tb) := readTypeInputBcs b o.cur
      let (c2, elems) := readVecArgument b c1
      (c2, .makeMoveVec (some tb) elems)
    else
      let (c2, elems) := readVecArgument b o.cur
      (c2, .makeMoveVec none elems)
  else
    let (c1, mods) := readVecBytes b c
    let (c2, deps) := readVecIds b c1
    let rPkg := readFixed b c2 32
    let (c3, ticket) := readArgument b rPkg.cur
    (c3, .upgrade mods deps rPkg.val ticket)

private def readProgrammable (b : ByteArray) (c0 : Cur) : Cur × ProgrammableTransaction := Id.run do
  let ni := length b c0
  let mut c := ni.cur
  if c.err != 0 then return (c, ⟨#[], #[]⟩)
  if ni.val > b.size - c.pos then return (fail c errEnd, ⟨#[], #[]⟩)
  let mut inputs : Array CallArg := Array.emptyWithCapacity (min ni.val (b.size - c.pos))
  for _ in [0:ni.val] do
    let (c1, a) := readCallArg b c
    c := c1
    if c.err != 0 then return (c, ⟨#[], #[]⟩)
    inputs := inputs.push a
  let nc := length b c
  c := nc.cur
  if c.err != 0 then return (c, ⟨#[], #[]⟩)
  if nc.val > b.size - c.pos then return (fail c errEnd, ⟨#[], #[]⟩)
  let mut cmds : Array Command := Array.emptyWithCapacity (min nc.val (b.size - c.pos))
  for _ in [0:nc.val] do
    let (c1, cmd) := readCommand b c
    c := c1
    if c.err != 0 then return (c, ⟨#[], #[]⟩)
    cmds := cmds.push cmd
  return (c, ⟨inputs, cmds⟩)

private def readChangeEpoch (b : ByteArray) (c0 : Cur) : Cur × ChangeEpochData := Id.run do
  let rEpoch := readU64 b c0
  let rPv := readU64 b rEpoch.cur
  let rSc := readU64 b rPv.cur
  let rCc := readU64 b rSc.cur
  let rSr := readU64 b rCc.cur
  let rNr := readU64 b rSr.cur
  let rTs := readU64 b rNr.cur
  let n := length b rTs.cur
  let mut c := n.cur
  if c.err != 0 then return (c, ⟨0, 0, 0, 0, 0, 0, 0, #[]⟩)
  if n.val > b.size - c.pos then return (fail c errEnd, ⟨0, 0, 0, 0, 0, 0, 0, #[]⟩)
  let mut pkgs : Array SystemPackageUpgrade := Array.emptyWithCapacity (min n.val (b.size - c.pos))
  for _ in [0:n.val] do
    let rv := readU64 b c
    let (c1, mods) := readVecBytes b rv.cur
    let (c2, deps) := readVecIds b c1
    c := c2
    if c.err != 0 then return (c, ⟨0, 0, 0, 0, 0, 0, 0, #[]⟩)
    pkgs := pkgs.push ⟨rv.val, mods, deps⟩
  return (c, ⟨rEpoch.val, rPv.val, rSc.val, rCc.val, rSr.val, rNr.val, rTs.val, pkgs⟩)

private def readEndOfEpochKind (b : ByteArray) (c0 : Cur) : Cur × EndOfEpochKind :=
  let t := tag b c0 15
  let c := t.cur
  if c.err != 0 then (c, .authenticatorStateCreate)
  else if t.val == 0 then
    let (c1, ce) := readChangeEpoch b c
    (c1, .changeEpoch ce)
  else if t.val == 1 then (c, .authenticatorStateCreate)
  else if t.val == 2 then
    let rMin := readU64 b c
    let rIsv := readU64 b rMin.cur
    (rIsv.cur, .authenticatorStateExpire rMin.val rIsv.val)
  else if t.val == 3 then (c, .randomnessStateCreate)
  else if t.val == 4 then (c, .denyListStateCreate)
  else if t.val == 5 then
    let rd := readDigestNt b c
    (rd.cur, .bridgeStateCreate rd.val)
  else if t.val == 6 then
    let rv := readU64 b c
    (rv.cur, .bridgeCommitteeInit rv.val)
  else if t.val == 7 then
    let s := c.pos
    let c1 := Id.run do
      let sv := tag b c 1
      let n := length b sv.cur
      let mut cc := n.cur
      if cc.err != 0 then return cc
      if n.val > b.size - cc.pos then return fail cc errEnd
      for _ in [0:n.val] do
        let k := tag b cc 7
        cc := k.cur
        if cc.err != 0 then break
        if k.val == 0 then
          cc := Sui.vecTypeInput b (Bcs.string b (Bcs.string b (Sui.objectId b cc)))
        let m := length b cc
        cc := m.cur
        if cc.err != 0 then break
        if m.val > b.size - cc.pos then
          cc := fail cc errEnd; break
        for _ in [0:m.val] do
          cc := Sui.duration b (Sui.fixedBytes b cc 96)
          if cc.err != 0 then break
        if cc.err != 0 then break
      return cc
    (c1, .storeExecutionTimeObservations (if c1.err == 0 then b.extract s c1.pos else ByteArray.empty))
  else if t.val == 8 then (c, .accumulatorRootCreate)
  else if t.val == 9 then (c, .coinRegistryCreate)
  else if t.val == 10 then (c, .displayRegistryCreate)
  else if t.val == 11 then (c, .addressAliasStateCreate)
  else if t.val == 12 then
    let rv := readU64 b c
    (rv.cur, .writeAccumulatorStorageCost rv.val)
  else if t.val == 13 then (c, .forwardingAddressRegistryCreate)
  else (c, .freezeListCreate)

/-- Decode raw `TransactionData` BCS bytes into `TransactionDataV1`. -/
def parseTxData (raw : ByteArray) : Option TransactionDataV1 := Id.run do
  let t0 := tag raw (start 0) 1
  if t0.cur.err != 0 then return none
  let tk := tag raw t0.cur 11
  let mut c := tk.cur
  if c.err != 0 then return none
  let mut kind : TransactionKind := .ccpV1 0 0 0
  let v := tk.val
  if v == 0 then
    let (c1, pt) := readProgrammable raw c
    c := c1; kind := .programmable pt
  else if v == 1 then
    let (c1, ce) := readChangeEpoch raw c
    c := c1; kind := .changeEpoch ce
  else if v == 2 then
    let n := length raw c
    c := n.cur
    if c.err != 0 || n.val > raw.size - c.pos then return none
    let mut objs : Array GenesisObjectRaw := Array.emptyWithCapacity (min n.val (raw.size - c.pos))
    for _ in [0:n.val] do
      let gt := tag raw c 1
      c := gt.cur
      if c.err != 0 then return none
      let dStart := c.pos
      let isPkg := c.pos < raw.size && raw[c.pos]! == 1
      c := Sui.objData raw c
      if c.err != 0 then return none
      let dBcs := raw.extract dStart c.pos
      let oStart := c.pos
      c := Sui.owner raw c
      if c.err != 0 then return none
      let oBcs := raw.extract oStart c.pos
      objs := objs.push ⟨dBcs, isPkg, oBcs⟩
    kind := .genesis objs
  else if v == 3 then
    let re := readU64 raw c
    let rr := readU64 raw re.cur
    let rt := readU64 raw rr.cur
    c := rt.cur; kind := .ccpV1 re.val rr.val rt.val
  else if v == 4 then
    let re := readU64 raw c
    let rr := readU64 raw re.cur
    let n := length raw rr.cur
    c := n.cur
    if c.err != 0 || n.val > raw.size - c.pos then return none
    let mut jwks : Array ActiveJwkData := Array.emptyWithCapacity (min n.val (raw.size - c.pos))
    for _ in [0:n.val] do
      let rIss := readString raw c
      let rKid := readString raw rIss.cur
      let rKty := readString raw rKid.cur
      let rE := readString raw rKty.cur
      let rN := readString raw rE.cur
      let rAlg := readString raw rN.cur
      let rEp := readU64 raw rAlg.cur
      c := rEp.cur
      if c.err != 0 then return none
      jwks := jwks.push ⟨rIss.val, rKid.val, rKty.val, rE.val, rN.val, rAlg.val, rEp.val⟩
    let rIsv := readU64 raw c
    c := rIsv.cur
    kind := .authenticatorStateUpdate re.val rr.val jwks rIsv.val
  else if v == 5 then
    let n := length raw c
    c := n.cur
    if c.err != 0 || n.val > raw.size - c.pos then return none
    let mut ks : Array EndOfEpochKind := Array.emptyWithCapacity (min n.val (raw.size - c.pos))
    for _ in [0:n.val] do
      let (c1, ek) := readEndOfEpochKind raw c
      c := c1
      if c.err != 0 then return none
      ks := ks.push ek
    kind := .endOfEpoch ks
  else if v == 6 then
    let re := readU64 raw c
    let rr := readU64 raw re.cur
    let rb := readBytesVec raw rr.cur
    let rIsv := readU64 raw rb.cur
    c := rIsv.cur
    kind := .randomnessStateUpdate re.val rr.val rb.val rIsv.val
  else if v == 7 then
    let re := readU64 raw c
    let rr := readU64 raw re.cur
    let rt := readU64 raw rr.cur
    let rd := readDigestNt raw rt.cur
    c := rd.cur
    kind := .ccpV2 re.val rr.val rt.val rd.val
  else if v == 8 || v == 9 then
    let re := readU64 raw c
    let rr := readU64 raw re.cur
    let (cSub, subOpt) := readOptU64 raw rr.cur
    let rt := readU64 raw cSub
    let rd := readDigestNt raw rt.cur
    let cVa := Sui.versionAssignments raw rd.cur
    if v == 8 then
      c := cVa
      kind := .ccpV3 re.val rr.val subOpt rt.val rd.val
    else
      let rAdd := readDigestNt raw cVa
      c := rAdd.cur
      kind := .ccpV4 re.val rr.val subOpt rt.val rd.val rAdd.val
  else
    let (c1, pt) := readProgrammable raw c
    c := c1; kind := .programmableSystem pt

  if c.err != 0 then return none
  let rSender := readFixed raw c 32
  c := rSender.cur
  let np := length raw c
  c := np.cur
  if c.err != 0 || np.val > raw.size - c.pos then return none
  let mut pay : Array ObjRef := Array.emptyWithCapacity (min np.val (raw.size - c.pos))
  for _ in [0:np.val] do
    let (c1, r) := readObjRef raw c
    c := c1
    if c.err != 0 then return none
    pay := pay.push r
  let rGasOwner := readFixed raw c 32
  let rPrice := readU64 raw rGasOwner.cur
  let rBudget := readU64 raw rPrice.cur
  c := Sui.expiration raw rBudget.cur
  c := finish raw c
  if c.err != 0 then return none
  return some ⟨kind, rSender.val, ⟨pay, rGasOwner.val, rPrice.val, rBudget.val⟩⟩

-- ============================================================================
-- Transaction Classification (`zui/src/exec/classify.zig`)
-- ============================================================================

inductive TxClass where
  | ptbCoinTransfer
  | ptbMakeVec
  | ptbMoveCall
  | ptbPublish
  | ccp
  | randomness
  | authenticator
  | endOfEpoch
  | changeEpoch
  | genesis
  | programmableSystem
  deriving Inhabited

def TxClass.toNat (c : TxClass) : Nat :=
  match c with
  | .ptbCoinTransfer => 0
  | .ptbMakeVec => 1
  | .ptbMoveCall => 2
  | .ptbPublish => 3
  | .ccp => 4
  | .randomness => 5
  | .authenticator => 6
  | .endOfEpoch => 7
  | .changeEpoch => 8
  | .genesis => 9
  | .programmableSystem => 10

def TxClass.name (c : TxClass) : String :=
  match c with
  | .ptbCoinTransfer => "ptb_coin_transfer"
  | .ptbMakeVec => "ptb_make_vec"
  | .ptbMoveCall => "ptb_move_call"
  | .ptbPublish => "ptb_publish"
  | .ccp => "ccp"
  | .randomness => "randomness"
  | .authenticator => "authenticator"
  | .endOfEpoch => "end_of_epoch"
  | .changeEpoch => "change_epoch"
  | .genesis => "genesis"
  | .programmableSystem => "programmable_system"

def classifyPtb (pt : ProgrammableTransaction) : TxClass := Id.run do
  let mut c := TxClass.ptbCoinTransfer
  for i in [0:pt.commands.size] do
    match pt.commands[i]! with
    | .publish _ _ => return .ptbPublish
    | .upgrade _ _ _ _ => return .ptbPublish
    | .moveCall _ _ _ _ _ => c := .ptbMoveCall
    | .makeMoveVec _ _ =>
      match c with
      | .ptbCoinTransfer => c := .ptbMakeVec
      | _ => ()
    | _ => ()
  return c

def classifyKind (k : TransactionKind) : TxClass :=
  match k with
  | .programmable pt => classifyPtb pt
  | .programmableSystem _ => .programmableSystem
  | .ccpV1 _ _ _ => .ccp
  | .ccpV2 _ _ _ _ => .ccp
  | .ccpV3 _ _ _ _ _ => .ccp
  | .ccpV4 _ _ _ _ _ _ => .ccp
  | .randomnessStateUpdate _ _ _ _ => .randomness
  | .authenticatorStateUpdate _ _ _ _ => .authenticator
  | .endOfEpoch _ => .endOfEpoch
  | .changeEpoch _ => .changeEpoch
  | .genesis _ => .genesis

-- ============================================================================
-- MoveObjectType <-> TypeTag BCS Conversion & ObjectView / MovePackageView
-- ============================================================================

def structTagBcs (addr : ByteArray) (modName name : String) (typeArgsBcs : Array ByteArray) : ByteArray := Id.run do
  let mut out := (ByteArray.emptyWithCapacity 64).push 7
  out := out ++ addr
  out := pushStr out modName
  out := pushStr out name
  out := pushUleb out typeArgsBcs.size
  for i in [0:typeArgsBcs.size] do
    out := out ++ typeArgsBcs[i]!
  return out

def suiCoinTypeTagBcs : ByteArray :=
  structTagBcs idSuiFramework "sui" "SUI" #[]

def gasCoinTypeTagBcs : ByteArray :=
  structTagBcs idSuiFramework "coin" "Coin" #[suiCoinTypeTagBcs]

def stakedSuiTypeTagBcs : ByteArray :=
  structTagBcs idSuiSystem "staking_pool" "StakedSui" #[]

def suiBalanceTagBcs : ByteArray :=
  structTagBcs idSuiFramework "balance" "Balance" #[suiCoinTypeTagBcs]

def balanceAccFieldTagBcs (coinTypeBcs : ByteArray) : ByteArray :=
  let bal := structTagBcs idSuiFramework "balance" "Balance" #[coinTypeBcs]
  let key := structTagBcs idSuiFramework "accumulator" "Key" #[bal]
  let val := structTagBcs idSuiFramework "accumulator" "U128" #[]
  structTagBcs idSuiFramework "dynamic_field" "Field" #[key, val]

/-- Dynamic field object ID of `0x2::accumulator::Key<accTypeTagBcs>` for `owner` under `0xacc`. -/
def accumulatorFieldIdForType (owner : ByteArray) (accTypeTagBcs : ByteArray) : ByteArray :=
  let key := structTagBcs idSuiFramework "accumulator" "Key" #[accTypeTagBcs]
  let pre := Fast.push64 ((ByteArray.empty.push 0xf0) ++ idAccumulatorRoot) 32
  Blake2b.hash256 (pre ++ owner ++ key)

/-- Dynamic field object ID of `0x2::accumulator::Key<0x2::balance::Balance<coinTypeBcs>>` for `owner` under `0xacc`. -/
def balanceAccumulatorFieldId (owner : ByteArray) (coinTypeBcs : ByteArray) : ByteArray :=
  let bal := structTagBcs idSuiFramework "balance" "Balance" #[coinTypeBcs]
  accumulatorFieldIdForType owner bal

/-- Parsed top-level fields of a `TypeTag::Struct` (tag byte 7). -/
structure StructTagParts where
  ok : Bool
  addr : ByteArray
  modName : String
  name : String
  typeArgs : Array ByteArray
  deriving Inhabited

def parseStructTypeTag (b : ByteArray) : StructTagParts := Id.run do
  if b.size < 35 || b[0]! != 7 then return ⟨false, ByteArray.empty, "", "", #[]⟩
  let addr := b.extract 1 33
  let rMod := readString b (start 33)
  let rName := readString b rMod.cur
  let n := length b rName.cur
  let mut c := n.cur
  if c.err != 0 || n.val > b.size - c.pos then return ⟨false, ByteArray.empty, "", "", #[]⟩
  let mut args : Array ByteArray := Array.emptyWithCapacity (min n.val (b.size - c.pos))
  for _ in [0:n.val] do
    let s := c.pos
    c := Sui.typeTag b c
    if c.err != 0 then return ⟨false, ByteArray.empty, "", "", #[]⟩
    args := args.push (b.extract s c.pos)
  if c.pos != b.size then return ⟨false, ByteArray.empty, "", "", #[]⟩
  return ⟨true, addr, rMod.val, rName.val, args⟩

/-- Convert a `TypeTag::Struct` BCS (starting with byte `7`) into compact `MoveObjectType` BCS. -/
def typeTagToMoveObjectTypeBcs (typeTagBcs : ByteArray) : ByteArray :=
  let p := parseStructTypeTag typeTagBcs
  if !p.ok then
    (ByteArray.empty.push 0) ++ (typeTagBcs.extract 1 typeTagBcs.size)
  else if bytesEq p.addr idSuiFramework && p.modName == "coin" && p.name == "Coin" && p.typeArgs.size == 1 then
    if bytesEq p.typeArgs[0]! suiCoinTypeTagBcs then
      ByteArray.empty.push 1  -- GasCoin
    else
      (ByteArray.empty.push 3) ++ p.typeArgs[0]!  -- Coin(T)
  else if bytesEq p.addr idSuiSystem && p.modName == "staking_pool" && p.name == "StakedSui" && p.typeArgs.size == 0 then
    ByteArray.empty.push 2  -- StakedSui
  else if bytesEq p.addr idSuiFramework && p.modName == "dynamic_field" && p.name == "Field" && p.typeArgs.size == 2 then
    let kp := parseStructTypeTag p.typeArgs[0]!
    let vp := parseStructTypeTag p.typeArgs[1]!
    if kp.ok && vp.ok &&
       bytesEq kp.addr idSuiFramework && kp.modName == "accumulator" && kp.name == "Key" && kp.typeArgs.size == 1 &&
       bytesEq vp.addr idSuiFramework && vp.modName == "accumulator" && vp.name == "U128" && vp.typeArgs.size == 0 then
      let bp := parseStructTypeTag kp.typeArgs[0]!
      if bp.ok && bytesEq bp.addr idSuiFramework && bp.modName == "balance" && bp.name == "Balance" && bp.typeArgs.size == 1 then
        if bytesEq bp.typeArgs[0]! suiCoinTypeTagBcs then
          ByteArray.empty.push 4  -- SuiBalanceAccumulatorField
        else
          (ByteArray.empty.push 5) ++ bp.typeArgs[0]!  -- BalanceAccumulatorField(T)
      else
        (ByteArray.empty.push 0) ++ (typeTagBcs.extract 1 typeTagBcs.size)
    else
      (ByteArray.empty.push 0) ++ (typeTagBcs.extract 1 typeTagBcs.size)
  else
    (ByteArray.empty.push 0) ++ (typeTagBcs.extract 1 typeTagBcs.size)

/-- Build `Data::Move` header bytes up to version: `0x00 ++ MoveObjectType ++ has_public_transfer`. -/
def moveObjectHeader (typeTagBcs : ByteArray) (hasPublicTransfer : Bool) : ByteArray :=
  ((ByteArray.empty.push 0) ++ typeTagToMoveObjectTypeBcs typeTagBcs).push (if hasPublicTransfer then 1 else 0)

/-- Full BCS `Object` encoding for a `MoveObject`. -/
def encodeMoveObjectBcs (header : ByteArray) (version : UInt64) (contents : ByteArray)
    (ownerBcs : ByteArray) (prevTx : ByteArray) (storageRebate : UInt64) : ByteArray :=
  let b1 := Fast.push64 header version
  let b2 := pushBytes b1 contents
  let b3 := b2 ++ ownerBcs
  let b4 := pushDigest b3 prevTx
  Fast.push64 b4 storageRebate

/-- Zero-copy view of a validated BCS `Object`. -/
structure ObjectView where
  raw : ByteArray
  isPackage : Bool
  id : ByteArray
  version : UInt64
  versionAt : Nat
  moveObjTypeTag : UInt8   -- 0..5 for MoveObject
  typeTagBcs : ByteArray   -- Full TypeTag BCS (starting with 7) for MoveObject
  hasPublicTransfer : Bool
  contentsAt : Nat
  contentsLen : Nat
  ownerAt : Nat
  prevTxAt : Nat
  rebateAt : Nat
  deriving Inhabited

def ObjectView.parse (raw : ByteArray) : Option ObjectView := Id.run do
  let t := tag raw (start 0) 2
  let mut c := t.cur
  if c.err != 0 then return none
  let mut isPkg := false
  let mut id := zero32
  let mut version : UInt64 := 0
  let mut versionAt : Nat := 0
  let mut motTag : UInt8 := 0
  let mut typeTagBcs := ByteArray.empty
  let mut hasPub := false
  let mut contentsAt : Nat := 0
  let mut contentsLen : Nat := 0
  if t.val == 0 then
    let k := tag raw c 6
    c := k.cur
    if c.err != 0 then return none
    motTag := k.val.toUInt8
    if k.val == 0 then
      let s := c.pos
      c := Sui.structTag raw c
      if c.err != 0 then return none
      typeTagBcs := (ByteArray.emptyWithCapacity (1 + c.pos - s)).push 7 ++ raw.extract s c.pos
    else if k.val == 1 then
      typeTagBcs := gasCoinTypeTagBcs
    else if k.val == 2 then
      typeTagBcs := stakedSuiTypeTagBcs
    else if k.val == 3 then
      let s := c.pos
      c := Sui.typeTag raw c
      if c.err != 0 then return none
      typeTagBcs := structTagBcs idSuiFramework "coin" "Coin" #[raw.extract s c.pos]
    else if k.val == 4 then
      typeTagBcs := balanceAccFieldTagBcs suiCoinTypeTagBcs
    else
      let s := c.pos
      c := Sui.typeTag raw c
      if c.err != 0 then return none
      typeTagBcs := balanceAccFieldTagBcs (raw.extract s c.pos)
    if c.pos >= raw.size then return none
    let hb := raw[c.pos]!
    if hb > 1 then return none
    hasPub := hb == 1
    c := take raw c 1
    versionAt := c.pos
    let rv := readU64 raw c
    c := rv.cur
    version := rv.val
    let nl := length raw c
    c := nl.cur
    contentsAt := c.pos
    contentsLen := nl.val
    c := take raw c nl.val
    if c.err != 0 || nl.val < 32 then return none
    id := raw.extract contentsAt (contentsAt + 32)
  else
    isPkg := true
    let pStart := c.pos
    let rId := readFixed raw c 32
    versionAt := rId.cur.pos
    let rv := readU64 raw rId.cur
    if rv.cur.err != 0 then return none
    id := rId.val
    version := rv.val
    -- Skip full MovePackage via Sui.objData starting from the Data enum tag 1
    c := Sui.objData raw (start 0)
    if c.err != 0 then return none
    let _ := pStart
  let ownerAt := c.pos
  c := Sui.owner raw c
  if c.err != 0 then return none
  let prevTxAt := c.pos
  c := Sui.digestNt raw c
  let rebateAt := c.pos
  c := u64 raw c
  c := finish raw c
  if c.err != 0 then return none
  return some ⟨raw, isPkg, id, version, versionAt, motTag, typeTagBcs, hasPub,
               contentsAt, contentsLen, ownerAt, prevTxAt, rebateAt⟩

def ObjectView.header (v : ObjectView) : ByteArray :=
  v.raw.extract 0 v.versionAt

def ObjectView.contents (v : ObjectView) : ByteArray :=
  v.raw.extract v.contentsAt (v.contentsAt + v.contentsLen)

def ObjectView.ownerBytes (v : ObjectView) : ByteArray :=
  v.raw.extract v.ownerAt v.prevTxAt

def ObjectView.owner (v : ObjectView) : Move.ObjectRuntime.Owner :=
  match Move.ObjectRuntime.Owner.decodeBcs v.ownerBytes with
  | some o => o
  | none => .party v.ownerBytes

def ObjectView.prevTx (v : ObjectView) : ByteArray :=
  v.raw.extract (v.prevTxAt + 1) (v.prevTxAt + 33)

def ObjectView.storageRebate (v : ObjectView) : UInt64 :=
  u64At v.raw v.rebateAt

def ObjectView.digest (v : ObjectView) : ByteArray :=
  objDigest v.raw

def ObjectView.toStoredObject (v : ObjectView) : Move.ObjectRuntime.StoredObject :=
  ⟨v.id, v.owner, v.version, v.prevTx, v.storageRebate, v.digest, !v.isPackage, v.typeTagBcs, v.contents⟩

/-- Coin balance u64 from a `Coin<T>` MoveObject's contents (`id: [32], balance: u64`). -/
def ObjectView.coinBalance (v : ObjectView) : Option UInt64 :=
  if v.isPackage || v.contentsLen != 40 then none
  else if v.moveObjTypeTag != 1 && v.moveObjTypeTag != 3 then none
  else some (u64At v.raw (v.contentsAt + 32))

/-- Coin inner type `T` BCS bytes if this is a `Coin<T>` (`GasCoin` or `Coin(T)`). -/
def ObjectView.coinInnerType (v : ObjectView) : Option ByteArray :=
  if v.isPackage then none
  else if v.moveObjTypeTag == 1 then some suiCoinTypeTagBcs
  else if v.moveObjTypeTag == 3 then
    let p := parseStructTypeTag v.typeTagBcs
    if p.ok && p.typeArgs.size == 1 then some p.typeArgs[0]! else none
  else none

/-- Parse a `0xacc` balance accumulator dynamic field object:
`Field<Key<Balance<T>>, U128>` (`moveObjTypeTag` 4, 5, or matching struct tag).
Returns `(owner, balanceTypeTagBcs, amountLo, amountHi)`. -/
def ObjectView.parseBalanceAccumulatorField (v : ObjectView) : Option (ByteArray × ByteArray × UInt64 × UInt64) :=
  if v.isPackage || v.contentsLen != 80 then none
  else
    let owner := v.raw.extract (v.contentsAt + 32) (v.contentsAt + 64)
    let lo := u64At v.raw (v.contentsAt + 64)
    let hi := u64At v.raw (v.contentsAt + 72)
    if v.moveObjTypeTag == 4 then
      some (owner, suiBalanceTagBcs, lo, hi)
    else if v.moveObjTypeTag == 5 then
      let p := parseStructTypeTag v.typeTagBcs
      if p.ok && p.typeArgs.size == 2 then
        let kp := parseStructTypeTag p.typeArgs[0]!
        if kp.ok && kp.typeArgs.size == 1 then some (owner, kp.typeArgs[0]!, lo, hi)
        else none
      else none
    else
      let p := parseStructTypeTag v.typeTagBcs
      if p.ok && bytesEq p.addr idSuiFramework && p.modName == "dynamic_field" && p.name == "Field" && p.typeArgs.size == 2 then
        let kp := parseStructTypeTag p.typeArgs[0]!
        let vp := parseStructTypeTag p.typeArgs[1]!
        if kp.ok && vp.ok &&
           bytesEq kp.addr idSuiFramework && kp.modName == "accumulator" && kp.name == "Key" && kp.typeArgs.size == 1 &&
           bytesEq vp.addr idSuiFramework && vp.modName == "accumulator" && vp.name == "U128" && vp.typeArgs.size == 0 then
          some (owner, kp.typeArgs[0]!, lo, hi)
        else none
      else none

-- ---- MovePackage parser & encoder ----

structure UpgradeInfo where
  upgradedId : ByteArray
  upgradedVersion : UInt64
  deriving Inhabited

structure LinkageItem where
  originalId : ByteArray
  info : UpgradeInfo
  deriving Inhabited

structure MovePackageView where
  id : ByteArray
  version : UInt64
  modules : Array Move.Loader.NamedModule
  typeOrigins : Array Move.Loader.TypeOrigin
  linkage : Array LinkageItem
  deriving Inhabited

def MovePackageView.parseFromObject (raw : ByteArray) : Option MovePackageView := Id.run do
  let t := tag raw (start 0) 2
  if t.cur.err != 0 || t.val != 1 then return none
  let rId := readFixed raw t.cur 32
  let rVer := readU64 raw rId.cur
  let nm := length raw rVer.cur
  let mut c := nm.cur
  if c.err != 0 || nm.val > raw.size - c.pos then return none
  let mut mods : Array Move.Loader.NamedModule := Array.emptyWithCapacity (min nm.val (raw.size - c.pos))
  for _ in [0:nm.val] do
    let rName := readString raw c
    let rBytes := readBytesVec raw rName.cur
    c := rBytes.cur
    if c.err != 0 then return none
    mods := mods.push ⟨rName.val, rBytes.val⟩
  let nt := length raw c
  c := nt.cur
  if c.err != 0 || nt.val > raw.size - c.pos then return none
  let mut origins : Array Move.Loader.TypeOrigin := Array.emptyWithCapacity (min nt.val (raw.size - c.pos))
  for _ in [0:nt.val] do
    let rMod := readString raw c
    let rTyp := readString raw rMod.cur
    let rDef := readFixed raw rTyp.cur 32
    c := rDef.cur
    if c.err != 0 then return none
    origins := origins.push ⟨rMod.val, rTyp.val, rDef.val⟩
  let nl := length raw c
  c := nl.cur
  if c.err != 0 || nl.val > raw.size - c.pos then return none
  let mut links : Array LinkageItem := Array.emptyWithCapacity (min nl.val (raw.size - c.pos))
  for _ in [0:nl.val] do
    let rOrig := readFixed raw c 32
    let rUpg := readFixed raw rOrig.cur 32
    let rUVer := readU64 raw rUpg.cur
    c := rUVer.cur
    if c.err != 0 then return none
    links := links.push ⟨rOrig.val, ⟨rUpg.val, rUVer.val⟩⟩
  return some ⟨rId.val, rVer.val, mods, origins, links⟩

/-- Extract the package's `original_id` (self-address of its first compiled module, or `id` if empty). -/
def MovePackageView.originalId (p : MovePackageView) (binCfg : Move.Format.BinaryConfig) : ByteArray :=
  if p.modules.size == 0 then p.id
  else
    match Move.Format.deserialize p.modules[0]!.bytes binCfg with
    | .ok cm =>
      if cm.selfModuleHandleIdx < cm.moduleHandles.size then
        let mh := cm.moduleHandles[cm.selfModuleHandleIdx]!
        if mh.address < cm.addressIdentifiers.size then
          cm.addressIdentifiers[mh.address]!
        else p.id
      else p.id
    | .err _ => p.id

/-- Convert `MovePackageView` into `Move.Loader.PackageInput`. -/
def MovePackageView.toPackageInput (p : MovePackageView) (binCfg : Move.Format.BinaryConfig) : Move.Loader.PackageInput := Id.run do
  let orig := p.originalId binCfg
  let mut links : Array Move.Loader.LinkageEntry := Array.emptyWithCapacity (p.linkage.size + 1)
  links := links.push ⟨orig, p.id⟩
  for i in [0:p.linkage.size] do
    let l := p.linkage[i]!
    links := links.push ⟨l.originalId, l.info.upgradedId⟩
  return ⟨p.id, orig, p.version, links, p.typeOrigins, p.modules⟩

/-- BCS key order for `BTreeMap<String, _>`: ULEB128 length prefix, then UTF-8 bytes. -/
def bcsStrLt (a b : String) : Bool :=
  let pa := pushUleb ByteArray.empty a.toUTF8.size
  let pb := pushUleb ByteArray.empty b.toUTF8.size
  if bytesEq pa pb then bytesLt a.toUTF8 b.toUTF8 else bytesLt pa pb

/-- Canonical BCS encoding of a `MovePackage` as a full `Object` (`Owner::Immutable`). -/
def MovePackageView.encodeObjectBcs (p : MovePackageView) (prevTx : ByteArray) (storageRebate : UInt64) : ByteArray := Id.run do
  -- Sort modules by BCS map key order (ULEB length prefix, then UTF-8 bytes)
  let mut mods := p.modules
  for i in [1:mods.size] do
    let key := mods[i]!
    let mut j := i
    while j > 0 && bcsStrLt key.name mods[j - 1]!.name do
      mods := mods.set! j mods[j - 1]!
      j := j - 1
    mods := mods.set! j key
  -- Sort linkage by originalId (32-byte lex order)
  let mut links := p.linkage
  for i in [1:links.size] do
    let key := links[i]!
    let mut j := i
    while j > 0 && bytesLt key.originalId links[j - 1]!.originalId do
      links := links.set! j links[j - 1]!
      j := j - 1
    links := links.set! j key
  let mut out := ByteArray.emptyWithCapacity 512
  out := out.push 1  -- Data::Package
  out := out ++ p.id
  out := Fast.push64 out p.version
  out := pushUleb out mods.size
  for i in [0:mods.size] do
    out := pushStr out mods[i]!.name
    out := pushBytes out mods[i]!.bytes
  out := pushUleb out p.typeOrigins.size
  for i in [0:p.typeOrigins.size] do
    let o := p.typeOrigins[i]!
    out := pushStr out o.moduleName
    out := pushStr out o.typeName
    out := out ++ o.definingId
  out := pushUleb out links.size
  for i in [0:links.size] do
    let l := links[i]!
    out := out ++ l.originalId
    out := out ++ l.info.upgradedId
    out := Fast.push64 out l.info.upgradedVersion
  -- Owner::Immutable (tag 3)
  out := out.push 3
  out := pushDigest out prevTx
  out := Fast.push64 out storageRebate
  return out

-- ============================================================================
-- Exact Sui Transaction Gas Charger (`TxGasStatus`, port of `zui/src/exec/gas.zig`)
-- ============================================================================

structure PerObjectStorage where
  id : ByteArray
  storageCost : UInt64
  storageRebate : UInt64
  newSize : UInt64
  deriving Inhabited

structure StorageGas where
  perObject : Array PerObjectStorage
  totalStorageCost : UInt64
  totalStorageRebate : UInt64
  unmeteredStorageRebate : UInt64
  storageGasPrice : UInt64
  storagePerByteCost : UInt64
  deriving Inhabited

def StorageGas.reset (s : StorageGas) : StorageGas :=
  { s with perObject := #[], totalStorageCost := 0, totalStorageRebate := 0, unmeteredStorageRebate := 0 }

def StorageGas.trackMutation (s : StorageGas) (id : ByteArray) (newSize storageRebate : UInt64)
    (unmetered : Bool) : StorageGas × Option UInt64 :=
  if unmetered then
    let u := s.unmeteredStorageRebate + storageRebate
    if u < s.unmeteredStorageRebate then (s, none)
    else ({ s with unmeteredStorageRebate := u }, some 0)
  else
    if Fast.mulHi newSize s.storagePerByteCost != 0 then (s, none)
    else
      let a := newSize * s.storagePerByteCost
      if Fast.mulHi a s.storageGasPrice != 0 then (s, none)
      else
        let cost := a * s.storageGasPrice
        let tc := s.totalStorageCost + cost
        if tc < s.totalStorageCost then (s, none)
        else
          let tr := s.totalStorageRebate + storageRebate
          if tr < s.totalStorageRebate then (s, none)
          else
            ({ s with
              perObject := s.perObject.push ⟨id, cost, storageRebate, newSize⟩,
              totalStorageCost := tc,
              totalStorageRebate := tr }, some cost)

/-- Exact 128-bit `((a * b) + addend) / divisor`, saturating to `MAX_U64`. -/
private def mulAddDivU64 (a b addend divisor : UInt64) : UInt64 :=
  -- Compute 128-bit product a * b = (hi, lo)
  let lo0 := a * b
  let hi0 := Fast.mulHi a b
  let lo := lo0 + addend
  let hi := hi0 + (if lo < lo0 then 1 else 0)
  if hi >= divisor then Move.Gas.MAX_U64
  else Id.run do
    -- Long division of 128-bit (hi, lo) by 64-bit divisor (hi < divisor guarantees 64-bit quotient)
    let mut rem : UInt64 := hi
    let mut q : UInt64 := 0
    for i in [0:64] do
      let bit := (lo >>> (63 - i).toUInt64) &&& 1
      let carry := (rem >>> 63) &&& 1
      rem := (rem <<< 1) ||| bit
      q := q <<< 1
      if carry != 0 || rem >= divisor then
        rem := rem - divisor
        q := q ||| 1
    return q

/-- `gas_common.rs` `sender_rebate`: `storage_rebate * rate / 10000` rounded half up, saturating. -/
def senderRebate (storageRebate rate : UInt64) : UInt64 :=
  mulAddDivU64 storageRebate rate 5000 10000

/-- `gas_common.rs` `package_read_internal_gas`: `ceil(size * cost_per_kb / 1024)`, saturating. -/
def packageReadInternalGas (size costPerKb : UInt64) : UInt64 :=
  mulAddDivU64 size costPerKb 1023 1024

structure GasCostSummary where
  computationCost : UInt64
  storageCost : UInt64
  storageRebate : UInt64
  nonRefundableStorageFee : UInt64
  deriving Inhabited

def GasCostSummary.zero : GasCostSummary := ⟨0, 0, 0, 0⟩

def GasCostSummary.encodeBcs (g : GasCostSummary) : ByteArray :=
  Fast.push64 (Fast.push64 (Fast.push64 (Fast.push64 (ByteArray.emptyWithCapacity 32) g.computationCost) g.storageCost) g.storageRebate) g.nonRefundableStorageFee

/-- Signed net gas usage: `(computationCost + storageCost) - storageRebate`.
Returns `(isNeg, magnitude)`. -/
def GasCostSummary.netGasSigned (g : GasCostSummary) : Bool × UInt64 :=
  let used := g.computationCost + g.storageCost
  if used >= g.storageRebate then (false, used - g.storageRebate)
  else (true, g.storageRebate - used)

inductive GasRounding where
  | bucketize (buckets : Array Sui.Protocol.ComputationBucket)
  | stepped (step : UInt64)
  | keepHalfDigits
  deriving Inhabited

structure TxGasStatus where
  meter : Move.Gas.GasMeter
  v3 : Bool
  gasBudget : UInt64
  charge : Bool
  effectiveGasPrice : UInt64
  userGasPrice : UInt64
  referenceGasPrice : UInt64
  rebateRate : UInt64
  storage : StorageGas
  minTransactionCost : UInt64
  maxGasBudget : UInt64
  packagePublishPerByteCost : UInt64
  objectReadPerByteCost : UInt64
  packageReadPerKbCost : Option UInt64
  maxGasPriceRgpFactorForAborted : Option UInt64
  forceComputationToBudget : Bool
  computationCost : UInt64
  rounding : GasRounding
  preExecution : UInt64 := 0
  executionSettled : Bool := false
  maxComputationBudget : UInt64 := 0
  deriving Inhabited

def TxGasStatus.initWithBudget (pv : Nat) (gasBudget gasPrice referenceGasPrice : UInt64) : TxGasStatus :=
  let gc := Sui.Protocol.gasConfig pv
  let gm := gc.gasModelVersion
  let v3 := Sui.Protocol.bumpOnlyEnabled gm
  let maxBucket := gc.maxGasComputationBucket
  let maxCompBudget := Move.Gas.u64MulSat maxBucket gasPrice
  let compBudget := if gasBudget < maxCompBudget then gasBudget else maxCompBudget
  let minTx :=
    if v3 || gc.txnBaseCostAsMultiplier then Move.Gas.u64MulSat gc.baseTxCostFixed gasPrice
    else gc.baseTxCostFixed
  let rounding : GasRounding :=
    if gc.gasRoundingHalveDigits then .keepHalfDigits
    else
      match gc.gasRoundingStep with
      | some step => .stepped (if step > 1 then step else 1)
      | none => .bucketize (Sui.Protocol.computationBucket maxBucket)
  let pkgReadKb := if v3 then gc.objAccessCostReadPerPackageKb else none
  ⟨Move.Gas.GasMeter.init gm compBudget gasPrice, v3, gasBudget, true, gasPrice, gasPrice,
   referenceGasPrice, gc.storageRebateRate, ⟨#[], 0, 0, 0, gc.storageGasPrice, gc.objDataCostRefundable⟩,
   minTx, gc.maxTxGas, gc.packagePublishCostPerByte, gc.objAccessCostReadPerByte, pkgReadKb,
   gc.maxGasPriceRgpFactorForAbortedTransactions, false, 0, rounding, 0, false, maxCompBudget⟩

def TxGasStatus.initUnmetered (pv : Nat) : TxGasStatus :=
  let gc := Sui.Protocol.gasConfig pv
  let v3 := Sui.Protocol.bumpOnlyEnabled gc.gasModelVersion
  ⟨Move.Gas.GasMeter.unmetered, v3, 0, false, 0, 0, 0, 0, ⟨#[], 0, 0, 0, 0, 0⟩,
   0, Move.Gas.MAX_U64, 0, 0, none, none, false, 0,
   .bucketize (Sui.Protocol.computationBucket 5000000), 0, false, 0⟩

def TxGasStatus.isUnmetered (s : TxGasStatus) : Bool := !s.charge

def TxGasStatus.gasUsedPreGasPrice (s : TxGasStatus) : UInt64 :=
  let used := if s.meter.initialBudget >= s.meter.gasLeft then s.meter.initialBudget - s.meter.gasLeft else s.meter.initialBudget
  used / Move.Gas.INTERNAL_UNIT_MULTIPLIER

/-- Protocol 143 (`package_publish_charge`) pre-execution MIST charge across `Publish` and
`Upgrade` commands in a PTB. -/
def computePublishPreCharge (pv : Nat) (cmds : Array Command) : UInt64 := Id.run do
  if !(Sui.Protocol.packagePublishChargeEnabled pv) then return 0
  let fixed := match Sui.Protocol.packagePublishChargeFixed pv with | some v => v | none => 0
  let perMod := match Sui.Protocol.packagePublishChargePerModule pv with | some v => v | none => 0
  let perDep := match Sui.Protocol.packagePublishChargePerDependency pv with | some v => v | none => 0
  let mut total : UInt64 := 0
  for i in [0:cmds.size] do
    match cmds[i]! with
    | .publish mods deps =>
      let c := Move.Gas.u64AddSat
        (Move.Gas.u64AddSat fixed (Move.Gas.u64MulSat mods.size.toUInt64 perMod))
        (Move.Gas.u64MulSat deps.size.toUInt64 perDep)
      total := Move.Gas.u64AddSat total c
    | .upgrade mods deps _ _ =>
      let c := Move.Gas.u64AddSat
        (Move.Gas.u64AddSat fixed (Move.Gas.u64MulSat mods.size.toUInt64 perMod))
        (Move.Gas.u64MulSat deps.size.toUInt64 perDep)
      total := Move.Gas.u64AddSat total c
    | _ => ()
  return total

/-- `GasState::settle_pre_execution` (Protocol 143 `package_publish_charge`): settles
pre-execution MIST against `gasBudget` and caps the execution gas meter at
`min(gasBudget - mist, maxComputationBudget)`. Returns `(updatedStatus, ok)` where
`ok = false` means `InsufficientGas`. -/
def TxGasStatus.settlePreExecution (s : TxGasStatus) (mist : UInt64) : TxGasStatus × Bool :=
  let s1 := { s with preExecution := mist }
  if !s1.isUnmetered && mist >= s1.gasBudget then
    ({ s1 with forceComputationToBudget := true }, false)
  else if !s1.isUnmetered && mist > 0 then
    let rem := Move.Gas.u64SubSat s1.gasBudget mist
    let cap := if rem < s1.maxComputationBudget then rem else s1.maxComputationBudget
    let m1 := Move.Gas.GasMeter.init s1.meter.gasModelVersion cap s1.userGasPrice
    ({ s1 with meter := m1 }, true)
  else
    (s1, true)

def TxGasStatus.uncappedComputationCost (s : TxGasStatus) : UInt64 :=
  if s.forceComputationToBudget then s.gasBudget
  else
    let comp :=
      if s.executionSettled || s.preExecution == 0 then
        Move.Gas.u64MulSat (Sui.Protocol.halfDigitsRounding s.gasUsedPreGasPrice) s.effectiveGasPrice
      else 0
    Move.Gas.u64AddSat s.preExecution comp

def TxGasStatus.derivedComputationCost (s : TxGasStatus) : UInt64 :=
  let uncapped := s.uncappedComputationCost
  let sender := senderRebate s.storage.totalStorageRebate s.rebateRate
  let netStorage := Move.Gas.u64SubSat s.storage.totalStorageCost sender
  let cap := Move.Gas.u64SubSat s.gasBudget netStorage
  if uncapped < cap then uncapped else cap

/-- Deduct internal gas units directly from the underlying `Move.Gas.GasMeter`. -/
def TxGasStatus.deductInternal (s : TxGasStatus) (units : UInt64) : TxGasStatus × Bool :=
  if !s.meter.chargeEnabled then (s, true)
  else if s.meter.gasLeft < units then
    ({ s with meter := { s.meter with gasLeft := 0, err := Move.Format.StatusCode.OUT_OF_GAS } }, false)
  else
    ({ s with meter := { s.meter with gasLeft := s.meter.gasLeft - units } }, true)

/-- Charge bytes (`MoveGasStatus::charge_bytes`). -/
def TxGasStatus.chargeBytes (s : TxGasStatus) (size costPerByte : UInt64) : TxGasStatus × Bool :=
  if !s.meter.chargeEnabled then (s, true)
  else if Sui.Protocol.chargeInputAsMemory s.meter.gasModelVersion then
    let m1 := s.meter.increaseStackSize size
    if !m1.ok then ({ s with meter := m1 }, false)
    else
      let cost := Move.Gas.u64MulSat (Move.Gas.u64MulSat m1.stackSizeCurrentTierMult size) costPerByte
      ({ s with meter := m1 }).deductInternal cost
  else
    let cost := Move.Gas.u64MulSat size costPerByte
    s.deductInternal cost

def TxGasStatus.chargeStorageRead (s : TxGasStatus) (size : UInt64) : TxGasStatus × Bool :=
  s.chargeBytes size s.objectReadPerByteCost

def TxGasStatus.chargePackageObjectRead (s : TxGasStatus) (size : UInt64) : TxGasStatus × Bool :=
  if s.v3 then
    match s.packageReadPerKbCost with
    | some kb => s.deductInternal (packageReadInternalGas size kb)
    | none => s.chargeStorageRead size
  else
    s.chargeStorageRead size

def TxGasStatus.chargePublishPackage (s : TxGasStatus) (size : UInt64) : TxGasStatus × Bool :=
  s.chargeBytes size s.packagePublishPerByteCost

/-- `charge_min_tx_gas`: in V2/V3 if gasUsed == 0 etc., actually `bucketizeComputation` enforces minimum!
Returns `(updatedStatus, ok)` where `ok = false` means `InsufficientGas`. -/
def TxGasStatus.bucketizeComputation (s : TxGasStatus) (aborted : Bool) : TxGasStatus × Bool :=
  if !s.charge then (s, true)
  else if s.v3 then
    let effPrice :=
      match s.maxGasPriceRgpFactorForAborted with
      | some f =>
        if !aborted then s.userGasPrice
        else
          let cap := Move.Gas.u64MulSat f s.referenceGasPrice
          if s.userGasPrice < cap then s.userGasPrice else cap
      | none => s.userGasPrice
    let s1 := { s with effectiveGasPrice := effPrice, executionSettled := true }
    let comp := Move.Gas.u64MulSat (Sui.Protocol.halfDigitsRounding s1.gasUsedPreGasPrice) effPrice
    if comp >= Move.Gas.u64SubSat s1.gasBudget s1.preExecution then
      ({ s1 with forceComputationToBudget := true }, false)
    else (s1, true)
  else
    let used := s.gasUsedPreGasPrice
    let price :=
      match s.maxGasPriceRgpFactorForAborted with
      | some f =>
        if !aborted then s.userGasPrice
        else
          let cap := Move.Gas.u64MulSat f s.referenceGasPrice
          if s.userGasPrice < cap then s.userGasPrice else cap
      | none => s.userGasPrice
    let cost :=
      match s.rounding with
      | .keepHalfDigits => Move.Gas.u64MulSat (Sui.Protocol.halfDigitsRounding used) price
      | .stepped step =>
        if used > 0 && used % step == 0 then Move.Gas.u64MulSat used price
        else Move.Gas.u64MulSat ((used / step + 1) * step) price
      | .bucketize table => Move.Gas.u64MulSat (Sui.Protocol.bucketCost table used) price
    if s.gasBudget <= cost then
      ({ s with computationCost := s.gasBudget }, false)
    else
      ({ s with computationCost := cost }, true)

def TxGasStatus.trackStorageMutation (s : TxGasStatus) (id : ByteArray) (newSize storageRebate : UInt64) : TxGasStatus × Option UInt64 :=
  let (st1, res) := s.storage.trackMutation id newSize storageRebate s.isUnmetered
  ({ s with storage := st1 }, res)

def TxGasStatus.chargeStorageAndRebate (s : TxGasStatus) : Bool :=
  if !s.charge then true
  else
    let rebate := s.storage.totalStorageRebate
    let cost := s.storage.totalStorageCost
    let sender := senderRebate rebate s.rebateRate
    if s.v3 then
      let net := Move.Gas.u64SubSat cost sender
      let left := Move.Gas.u64SubSat s.gasBudget s.uncappedComputationCost
      net <= left
    else
      if sender >= cost then true
      else
        let left := Move.Gas.u64SubSat s.gasBudget s.computationCost
        left >= cost - sender

def TxGasStatus.adjustComputationOnOutOfGas (s : TxGasStatus) : TxGasStatus :=
  let st1 := s.storage.reset
  if s.v3 then { s with storage := st1, forceComputationToBudget := true }
  else { s with storage := st1, computationCost := s.gasBudget }

def TxGasStatus.resetStorage (s : TxGasStatus) : TxGasStatus :=
  { s with storage := s.storage.reset }

def TxGasStatus.summary (s : TxGasStatus) : GasCostSummary :=
  let rebate := s.storage.totalStorageRebate
  let sender := senderRebate rebate s.rebateRate
  let comp := if s.v3 then s.derivedComputationCost else s.computationCost
  ⟨comp, s.storage.totalStorageCost, sender, rebate - sender⟩

-- ============================================================================
-- ExecutionStatus, TransactionEvents, TransactionEffects (V1 & V2)
-- ============================================================================

structure MoveLocation where
  moduleAddr : ByteArray
  moduleName : String
  function : UInt16
  instruction : UInt16
  functionName : Option String
  deriving Inhabited

def MoveLocation.encodeBcs (loc : MoveLocation) : ByteArray :=
  let b1 := pushStr loc.moduleAddr loc.moduleName
  let b2 := pushU16 (pushU16 b1 loc.function) loc.instruction
  match loc.functionName with
  | none => b2.push 0
  | some fn => pushStr (b2.push 1) fn

inductive CommandArgError where
  | typeMismatch
  | invalidBcsBytes
  | invalidUsageOfPureArg
  | invalidArgumentToPrivateEntryFunction
  | indexOutOfBounds (idx : UInt16)
  | secondaryIndexOutOfBounds (resultIdx : UInt16) (secondaryIdx : UInt16)
  | invalidResultArity (resultIdx : UInt16)
  | invalidGasCoinUsage
  | invalidValueUsage
  | invalidObjectByValue
  | invalidObjectByMutRef
  | sharedObjectOperationNotAllowed
  | invalidArgumentArity
  | invalidTransferObject
  | invalidMakeMoveVecNonObjectArgument
  | argumentWithoutValue
  | cannotMoveBorrowedValue
  | cannotWriteToExtendedReference
  | invalidReferenceArgument
  | invalidTxContext
  deriving Inhabited

def CommandArgError.encodeBcs (e : CommandArgError) : ByteArray :=
  match e with
  | .typeMismatch => ByteArray.empty.push 0
  | .invalidBcsBytes => ByteArray.empty.push 1
  | .invalidUsageOfPureArg => ByteArray.empty.push 2
  | .invalidArgumentToPrivateEntryFunction => ByteArray.empty.push 3
  | .indexOutOfBounds i => pushU16 (ByteArray.empty.push 4) i
  | .secondaryIndexOutOfBounds r s => pushU16 (pushU16 (ByteArray.empty.push 5) r) s
  | .invalidResultArity r => pushU16 (ByteArray.empty.push 6) r
  | .invalidGasCoinUsage => ByteArray.empty.push 7
  | .invalidValueUsage => ByteArray.empty.push 8
  | .invalidObjectByValue => ByteArray.empty.push 9
  | .invalidObjectByMutRef => ByteArray.empty.push 10
  | .sharedObjectOperationNotAllowed => ByteArray.empty.push 11
  | .invalidArgumentArity => ByteArray.empty.push 12
  | .invalidTransferObject => ByteArray.empty.push 13
  | .invalidMakeMoveVecNonObjectArgument => ByteArray.empty.push 14
  | .argumentWithoutValue => ByteArray.empty.push 15
  | .cannotMoveBorrowedValue => ByteArray.empty.push 16
  | .cannotWriteToExtendedReference => ByteArray.empty.push 17
  | .invalidReferenceArgument => ByteArray.empty.push 18
  | .invalidTxContext => ByteArray.empty.push 19

inductive PackageUpgradeError where
  | unableToFetchPackage (pkgId : ByteArray)
  | notAPackage (objId : ByteArray)
  | incompatibleUpgrade
  | digestDoesNotMatch (digest : ByteArray)
  | unknownUpgradePolicy (policy : UInt8)
  | packageIdDoesNotMatch (pkgId : ByteArray) (ticketId : ByteArray)
  deriving Inhabited

def PackageUpgradeError.encodeBcs (e : PackageUpgradeError) : ByteArray :=
  match e with
  | .unableToFetchPackage p => (ByteArray.empty.push 0) ++ p
  | .notAPackage o => (ByteArray.empty.push 1) ++ o
  | .incompatibleUpgrade => ByteArray.empty.push 2
  | .digestDoesNotMatch d => pushBytes (ByteArray.empty.push 3) d
  | .unknownUpgradePolicy p => (ByteArray.empty.push 4).push p
  | .packageIdDoesNotMatch p t => ((ByteArray.empty.push 5) ++ p) ++ t

inductive ExecutionErrorKind where
  | insufficientGas
  | invalidGasObject
  | invariantViolation
  | featureNotYetSupported
  | moveObjectTooBig (objSize maxSize : UInt64)
  | movePackageTooBig (objSize maxSize : UInt64)
  | circularObjectOwnership (id : ByteArray)
  | insufficientCoinBalance
  | coinBalanceOverflow
  | publishErrorNonZeroAddress
  | suiMoveVerificationError
  | movePrimitiveRuntimeError (loc : Option MoveLocation)
  | moveAbort (loc : MoveLocation) (code : UInt64)
  | vmVerificationOrDeserializationError
  | vmInvariantViolation
  | functionNotFound
  | arityMismatch
  | typeArityMismatch
  | nonEntryFunctionInvoked
  | commandArgumentError (argIdx : UInt16) (kind : CommandArgError)
  | typeArgumentError (argIdx : UInt16) (isConstraint : Bool)
  | unusedValueWithoutDrop (resultIdx secondaryIdx : UInt16)
  | invalidPublicFunctionReturnType (idx : UInt16)
  | invalidTransferObject
  | effectsTooLarge (curSize maxSize : UInt64)
  | publishUpgradeMissingDependency
  | publishUpgradeDependencyDowngrade
  | packageUpgradeError (err : PackageUpgradeError)
  | writtenObjectsTooLarge (curSize maxSize : UInt64)
  | certificateDenied
  | suiMoveVerificationTimedout
  | sharedObjectOperationNotAllowed
  | inputObjectDeleted
  | executionCancelledDueToSharedObjectCongestion (ids : Array ByteArray)
  | addressDeniedForCoin (addr : ByteArray) (coinType : String)
  | coinTypeGlobalPause (coinType : String)
  | executionCancelledDueToRandomnessUnavailable
  | moveVectorElemTooBig (valSize maxSize : UInt64)
  | moveRawValueTooBig (valSize maxSize : UInt64)
  | invalidLinkage
  | insufficientFundsForWithdraw
  | nonExclusiveWriteInputObjectModified (id : ByteArray)
  | transactionExpired
  deriving Inhabited

def ExecutionErrorKind.encodeBcs (e : ExecutionErrorKind) : ByteArray :=
  match e with
  | .insufficientGas => ByteArray.empty.push 0
  | .invalidGasObject => ByteArray.empty.push 1
  | .invariantViolation => ByteArray.empty.push 2
  | .featureNotYetSupported => ByteArray.empty.push 3
  | .moveObjectTooBig a b => Fast.push64 (Fast.push64 (ByteArray.empty.push 4) a) b
  | .movePackageTooBig a b => Fast.push64 (Fast.push64 (ByteArray.empty.push 5) a) b
  | .circularObjectOwnership id => (ByteArray.empty.push 6) ++ id
  | .insufficientCoinBalance => ByteArray.empty.push 7
  | .coinBalanceOverflow => ByteArray.empty.push 8
  | .publishErrorNonZeroAddress => ByteArray.empty.push 9
  | .suiMoveVerificationError => ByteArray.empty.push 10
  | .movePrimitiveRuntimeError loc =>
    match loc with
    | none => (ByteArray.empty.push 11).push 0
    | some l => ((ByteArray.empty.push 11).push 1) ++ l.encodeBcs
  | .moveAbort loc code =>
    Fast.push64 ((ByteArray.empty.push 12) ++ loc.encodeBcs) code
  | .vmVerificationOrDeserializationError => ByteArray.empty.push 13
  | .vmInvariantViolation => ByteArray.empty.push 14
  | .functionNotFound => ByteArray.empty.push 15
  | .arityMismatch => ByteArray.empty.push 16
  | .typeArityMismatch => ByteArray.empty.push 17
  | .nonEntryFunctionInvoked => ByteArray.empty.push 18
  | .commandArgumentError argIdx kind =>
    (pushU16 (ByteArray.empty.push 19) argIdx) ++ kind.encodeBcs
  | .typeArgumentError argIdx isConstraint =>
    (pushU16 (ByteArray.empty.push 20) argIdx).push (if isConstraint then 1 else 0)
  | .unusedValueWithoutDrop r s => pushU16 (pushU16 (ByteArray.empty.push 21) r) s
  | .invalidPublicFunctionReturnType idx => pushU16 (ByteArray.empty.push 22) idx
  | .invalidTransferObject => ByteArray.empty.push 23
  | .effectsTooLarge a b => Fast.push64 (Fast.push64 (ByteArray.empty.push 24) a) b
  | .publishUpgradeMissingDependency => ByteArray.empty.push 25
  | .publishUpgradeDependencyDowngrade => ByteArray.empty.push 26
  | .packageUpgradeError err => (ByteArray.empty.push 27) ++ err.encodeBcs
  | .writtenObjectsTooLarge a b => Fast.push64 (Fast.push64 (ByteArray.empty.push 28) a) b
  | .certificateDenied => ByteArray.empty.push 29
  | .suiMoveVerificationTimedout => ByteArray.empty.push 30
  | .sharedObjectOperationNotAllowed => ByteArray.empty.push 31
  | .inputObjectDeleted => ByteArray.empty.push 32
  | .executionCancelledDueToSharedObjectCongestion ids => Id.run do
    let mut out := pushUleb (ByteArray.empty.push 33) ids.size
    for i in [0:ids.size] do
      out := out ++ ids[i]!
    return out
  | .addressDeniedForCoin addr ct => pushStr ((ByteArray.empty.push 34) ++ addr) ct
  | .coinTypeGlobalPause ct => pushStr (ByteArray.empty.push 35) ct
  | .executionCancelledDueToRandomnessUnavailable => ByteArray.empty.push 36
  | .moveVectorElemTooBig a b => Fast.push64 (Fast.push64 (ByteArray.empty.push 37) a) b
  | .moveRawValueTooBig a b => Fast.push64 (Fast.push64 (ByteArray.empty.push 38) a) b
  | .invalidLinkage => ByteArray.empty.push 39
  | .insufficientFundsForWithdraw => ByteArray.empty.push 40
  | .nonExclusiveWriteInputObjectModified id => (ByteArray.empty.push 41) ++ id
  | .transactionExpired => ByteArray.empty.push 42

inductive ExecutionStatus where
  | success
  | failure (error : ExecutionErrorKind) (command : Option UInt64)
  deriving Inhabited

def ExecutionStatus.isSuccess (s : ExecutionStatus) : Bool :=
  match s with
  | .success => true
  | .failure _ _ => false

def ExecutionStatus.encodeBcs (s : ExecutionStatus) : ByteArray :=
  match s with
  | .success => ByteArray.empty.push 0
  | .failure err cmd => pushOptU64 ((ByteArray.empty.push 1) ++ err.encodeBcs) cmd

-- ---- TransactionEvents ----

structure TxEvent where
  packageId : ByteArray
  transactionModule : String
  sender : ByteArray
  structTagBcs : ByteArray   -- StructTag BCS (WITHOUT leading TypeTag byte 7!)
  contents : ByteArray
  deriving Inhabited

def encodeTransactionEvents (evs : Array TxEvent) : ByteArray := Id.run do
  let mut out := pushUleb (ByteArray.emptyWithCapacity (evs.size * 128)) evs.size
  for i in [0:evs.size] do
    let e := evs[i]!
    out := out ++ e.packageId
    out := pushStr out e.transactionModule
    out := out ++ e.sender
    out := out ++ e.structTagBcs
    out := pushBytes out e.contents
  return out

-- ---- TransactionEffects V2 ----

inductive ObjectIn where
  | notExist
  | exist (version : UInt64) (digest : ByteArray) (ownerBcs : ByteArray)
  deriving Inhabited

def ObjectIn.encodeBcs (i : ObjectIn) : ByteArray :=
  match i with
  | .notExist => ByteArray.empty.push 0
  | .exist ver dig own => (pushDigest (Fast.push64 (ByteArray.empty.push 1) ver) dig) ++ own

inductive AccValue where
  | integer (v : UInt64)
  | integerTuple (a b : UInt64)
  | eventDigest (items : Array (UInt64 × ByteArray))
  deriving Inhabited

inductive ObjectOut where
  | notExist
  | objectWrite (digest : ByteArray) (ownerBcs : ByteArray)
  | packageWrite (version : UInt64) (digest : ByteArray)
  | accumulatorWriteV1 (addr : ByteArray) (typeTagBcs : ByteArray) (isSplit : Bool) (val : AccValue)
  deriving Inhabited

def ObjectOut.encodeBcs (o : ObjectOut) : ByteArray :=
  match o with
  | .notExist => ByteArray.empty.push 0
  | .objectWrite dig own => (pushDigest (ByteArray.empty.push 1) dig) ++ own
  | .packageWrite ver dig => pushDigest (Fast.push64 (ByteArray.empty.push 2) ver) dig
  | .accumulatorWriteV1 addr tyBcs isSplit val => Id.run do
    let mut out := (ByteArray.empty.push 3) ++ addr ++ tyBcs
    out := out.push (if isSplit then 1 else 0)
    match val with
    | .integer v => out := Fast.push64 (out.push 0) v
    | .integerTuple a b => out := Fast.push64 (Fast.push64 (out.push 1) a) b
    | .eventDigest items =>
      out := pushUleb (out.push 2) items.size
      for i in [0:items.size] do
        let (idx, dig) := items[i]!
        out := pushDigest (Fast.push64 out idx) dig
    return out

/-- `IDOperation`: 0 = None, 1 = Created, 2 = Deleted. -/
structure ChangedObjectV2 where
  id : ByteArray
  inputState : ObjectIn
  outputState : ObjectOut
  idOperation : UInt8
  deriving Inhabited

inductive UnchangedConsensusKind where
  | readOnlyRoot (version : UInt64) (digest : ByteArray)
  | mutateConsensusStreamEnded (version : UInt64)
  | readConsensusStreamEnded (version : UInt64)
  | cancelled (version : UInt64)
  | perEpochConfig
  deriving Inhabited

def UnchangedConsensusKind.encodeBcs (k : UnchangedConsensusKind) : ByteArray :=
  match k with
  | .readOnlyRoot ver dig => pushDigest (Fast.push64 (ByteArray.empty.push 0) ver) dig
  | .mutateConsensusStreamEnded ver => Fast.push64 (ByteArray.empty.push 1) ver
  | .readConsensusStreamEnded ver => Fast.push64 (ByteArray.empty.push 2) ver
  | .cancelled ver => Fast.push64 (ByteArray.empty.push 3) ver
  | .perEpochConfig => ByteArray.empty.push 4

structure UnchangedConsensusEntry where
  id : ByteArray
  kind : UnchangedConsensusKind
  deriving Inhabited

structure EffectsV2 where
  status : ExecutionStatus
  executedEpoch : UInt64
  gasUsed : GasCostSummary
  transactionDigest : ByteArray
  gasObjectIndex : Option UInt32
  eventsDigest : Option ByteArray
  dependencies : Array ByteArray
  lamportVersion : UInt64
  changedObjects : Array ChangedObjectV2
  unchangedConsensusObjects : Array UnchangedConsensusEntry
  auxDataDigest : Option ByteArray
  deriving Inhabited

/-- Sort `ByteArray`s in ascending lex order and deduplicate. -/
def sortUniqueIds (xs0 : Array ByteArray) : Array ByteArray := Id.run do
  if xs0.size <= 1 then return xs0
  let sorted := Move.ObjectRuntime.sortIds xs0
  let mut out : Array ByteArray := Array.emptyWithCapacity sorted.size
  for i in [0:sorted.size] do
    if i == 0 || !(bytesEq sorted[i - 1]! sorted[i]!) then
      out := out.push sorted[i]!
  return out

/-- Encode `TransactionEffects::V2` (leading tag byte `1`).
Automatically ensures `changedObjects` and `unchangedConsensusObjects` are in ID order
and `dependencies` are sorted & unique (matching Rust `BTreeMap`/`BTreeSet`!). -/
def EffectsV2.encodeBcs (fx : EffectsV2) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 512
  out := out.push 1 -- TransactionEffects::V2
  out := out ++ fx.status.encodeBcs
  out := Fast.push64 out fx.executedEpoch
  out := out ++ fx.gasUsed.encodeBcs
  out := pushDigest out fx.transactionDigest
  out := pushOptU32 out fx.gasObjectIndex
  out := pushOptDigest out fx.eventsDigest
  -- dependencies (BTreeSet -> sorted)
  let deps := sortUniqueIds fx.dependencies
  out := pushUleb out deps.size
  for i in [0:deps.size] do
    out := pushDigest out deps[i]!
  out := Fast.push64 out fx.lamportVersion
  -- changed_objects (caller should keep sorted if gasObjectIndex relies on index, we encode as given)
  out := pushUleb out fx.changedObjects.size
  for i in [0:fx.changedObjects.size] do
    let co := fx.changedObjects[i]!
    out := out ++ co.id
    out := out ++ co.inputState.encodeBcs
    out := out ++ co.outputState.encodeBcs
    out := out.push co.idOperation
  -- unchanged_consensus_objects
  out := pushUleb out fx.unchangedConsensusObjects.size
  for i in [0:fx.unchangedConsensusObjects.size] do
    let u := fx.unchangedConsensusObjects[i]!
    out := out ++ u.id
    out := out ++ u.kind.encodeBcs
  out := pushOptDigest out fx.auxDataDigest
  return out

-- ---- TransactionEffects V1 ----

structure RefOwner where
  ref : ObjRef
  ownerBcs : ByteArray
  deriving Inhabited

structure EffectsV1 where
  status : ExecutionStatus
  executedEpoch : UInt64
  gasUsed : GasCostSummary
  modifiedAtVersions : Array (ByteArray × UInt64)
  sharedObjects : Array ObjRef
  transactionDigest : ByteArray
  created : Array RefOwner
  mutated : Array RefOwner
  unwrapped : Array RefOwner
  deleted : Array ObjRef
  unwrappedThenDeleted : Array ObjRef
  wrapped : Array ObjRef
  gasObject : RefOwner
  eventsDigest : Option ByteArray
  dependencies : Array ByteArray
  deriving Inhabited

def zeroGasObjectV1 : RefOwner :=
  ⟨⟨zero32, 0, zero32⟩, (ByteArray.empty.push 0) ++ zero32⟩

private def pushVecRefOwner (b : ByteArray) (xs : Array RefOwner) : ByteArray := Id.run do
  let mut out := pushUleb b xs.size
  for i in [0:xs.size] do
    out := (pushObjRef out xs[i]!.ref) ++ xs[i]!.ownerBcs
  return out

private def pushVecObjRef (b : ByteArray) (xs : Array ObjRef) : ByteArray := Id.run do
  let mut out := pushUleb b xs.size
  for i in [0:xs.size] do
    out := pushObjRef out xs[i]!
  return out

def EffectsV1.encodeBcs (fx : EffectsV1) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 512
  out := out.push 0 -- TransactionEffects::V1
  out := out ++ fx.status.encodeBcs
  out := Fast.push64 out fx.executedEpoch
  out := out ++ fx.gasUsed.encodeBcs
  out := pushUleb out fx.modifiedAtVersions.size
  for i in [0:fx.modifiedAtVersions.size] do
    let (id, ver) := fx.modifiedAtVersions[i]!
    out := Fast.push64 (out ++ id) ver
  out := pushVecObjRef out fx.sharedObjects
  out := pushDigest out fx.transactionDigest
  out := pushVecRefOwner out fx.created
  out := pushVecRefOwner out fx.mutated
  out := pushVecRefOwner out fx.unwrapped
  out := pushVecObjRef out fx.deleted
  out := pushVecObjRef out fx.unwrappedThenDeleted
  out := pushVecObjRef out fx.wrapped
  out := (pushObjRef out fx.gasObject.ref) ++ fx.gasObject.ownerBcs
  out := pushOptDigest out fx.eventsDigest
  let deps := sortUniqueIds fx.dependencies
  out := pushUleb out deps.size
  for i in [0:deps.size] do
    out := pushDigest out deps[i]!
  return out

-- ============================================================================
-- Certified Effects Reader (extracts consensus-assigned versions for replay)
-- ============================================================================

structure InputVersion where
  id : ByteArray
  version : UInt64
  deriving Inhabited

structure CertifiedEffectsHints where
  isV2 : Bool
  failed : Bool
  statusErrorTag : Nat
  lamportVersion : UInt64
  /-- `(id, inputVersion)` for every existing changed object + unchanged consensus object. -/
  inputVersions : Array InputVersion
  /-- Unchanged consensus objects that were read-only roots (`id, version, digest`). -/
  unchangedReadOnly : Array ObjRef
  /-- Unchanged consensus objects that were per-epoch config (`id`). -/
  perEpochConfigs : Array ByteArray
  /-- Cancelled / stream-ended consensus objects (`id, kindTag, version`). -/
  cancelledConsensus : Array (ByteArray × UInt8 × UInt64)
  /-- Accumulator write types seen in certified effects (for reservation coin types). -/
  accTypes : Array ByteArray
  /-- Certified pre-execution `(id, version, digest)` from `ObjectIn::Exist` and `ReadOnlyRoot`. -/
  inputDigests : Array ObjRef
  /-- Certified `dependencies` transaction digests from Effects V2/V1. -/
  dependencies : Array ByteArray
  deriving Inhabited

def CertifiedEffectsHints.empty : CertifiedEffectsHints :=
  ⟨true, false, 0, 0, #[], #[], #[], #[], #[], #[], #[]⟩

/-- Extract consensus input versions and hints from certified `TransactionEffects` BCS bytes. -/
def parseCertifiedEffectsHints (raw : ByteArray) : CertifiedEffectsHints := Id.run do
  if raw.size < 2 then return CertifiedEffectsHints.empty
  let verTag := raw[0]!
  let failed := raw[1]! == 1
  let errTag := if failed && raw.size > 2 then (uleb32 raw (start 2)).val else 0
  if verTag == 0 then
    -- V1: walk to shared_objects
    let mut c := Sui.executionStatus raw (start 1)
    c := u64 raw c -- epoch
    c := take raw c 32 -- gas_used
    let nm := length raw c
    c := nm.cur
    let mut ivs : Array InputVersion := #[]
    let mut idigs : Array ObjRef := #[]
    for _ in [0:nm.val] do
      let rId := readFixed raw c 32
      let rV := readU64 raw rId.cur
      c := rV.cur
      if c.err != 0 then break
      ivs := ivs.push ⟨rId.val, rV.val⟩
    let ns := length raw c
    c := ns.cur
    for _ in [0:ns.val] do
      let (c1, r) := readObjRef raw c
      c := c1
      if c.err != 0 then break
      ivs := ivs.push ⟨r.id, r.version⟩
      idigs := idigs.push r
    return ⟨false, failed, errTag, 0, ivs, #[], #[], #[], #[], idigs, #[]⟩
  else
    let mut c := Sui.executionStatus raw (start 1)
    c := u64 raw c -- epoch
    c := take raw c 32 -- gas_used
    c := Sui.digestNt raw c -- tx digest
    let go := option raw c
    c := if go.val == 1 then u32 raw go.cur else go.cur
    c := Sui.optDigestNt raw c -- events digest
    let nd := length raw c
    c := nd.cur
    let mut depsArr : Array ByteArray := Array.emptyWithCapacity (min nd.val (raw.size - c.pos))
    for _ in [0:nd.val] do
      let rd := readDigestNt raw c
      c := rd.cur
      if c.err != 0 then break
      depsArr := depsArr.push rd.val
    let rLamp := readU64 raw c
    c := rLamp.cur
    let nc := length raw c
    c := nc.cur
    let mut ivs : Array InputVersion := #[]
    let mut idigs : Array ObjRef := #[]
    let mut accTypes : Array ByteArray := #[]
    for _ in [0:nc.val] do
      let rId := readFixed raw c 32
      c := rId.cur
      let it := tag raw c 2
      c := it.cur
      if it.val == 1 then
        let rv := readU64 raw c
        let rd := readDigestNt raw rv.cur
        c := Sui.owner raw rd.cur
        ivs := ivs.push ⟨rId.val, rv.val⟩
        idigs := idigs.push ⟨rId.val, rv.val, rd.val⟩
      let ot := tag raw c 4
      c := ot.cur
      if ot.val == 1 then
        c := Sui.owner raw (Sui.digestNt raw c)
      else if ot.val == 2 then
        c := Sui.digestNt raw (u64 raw c)
      else if ot.val == 3 then
        -- AccumulatorWriteV1 { address: { address, ty }, op, value }
        c := take raw c 32
        let ts := c.pos
        c := Sui.typeTag raw c
        if c.err == 0 then
          let tb := raw.extract ts c.pos
          accTypes := accTypes.push tb
        c := take raw c 1 -- op
        let vt := tag raw c 3
        c := vt.cur
        if vt.val == 0 then c := u64 raw c
        else if vt.val == 1 then c := take raw c 16
        else
          let ne := length raw c
          c := ne.cur
          for _ in [0:ne.val] do
            c := Sui.digest raw (u64 raw c)
            if c.err != 0 then break
      c := take raw c 1 -- id_operation
      if c.err != 0 then break
    let nu := length raw c
    c := nu.cur
    let mut ro : Array ObjRef := #[]
    let mut pec : Array ByteArray := #[]
    let mut canc : Array (ByteArray × UInt8 × UInt64) := #[]
    for _ in [0:nu.val] do
      let rId := readFixed raw c 32
      c := rId.cur
      let kt := tag raw c 5
      c := kt.cur
      if kt.val == 0 then
        let rv := readU64 raw c
        let rd := readDigestNt raw rv.cur
        c := rd.cur
        ivs := ivs.push ⟨rId.val, rv.val⟩
        ro := ro.push ⟨rId.val, rv.val, rd.val⟩
        idigs := idigs.push ⟨rId.val, rv.val, rd.val⟩
      else if kt.val <= 3 then
        let rv := readU64 raw c
        c := rv.cur
        ivs := ivs.push ⟨rId.val, rv.val⟩
        canc := canc.push (rId.val, kt.val.toUInt8, rv.val)
      else
        pec := pec.push rId.val
      if c.err != 0 then break
    return ⟨true, failed, errTag, rLamp.val, ivs, ro, pec, canc, accTypes, idigs, depsArr⟩

/-- Look up a certified pre-execution digest for `(id, verOpt)` in `CertifiedEffectsHints`. -/
def CertifiedEffectsHints.findInputDigest (h : CertifiedEffectsHints) (id : ByteArray)
    (verOpt : Option UInt64) : Option ObjRef := Id.run do
  for i in [0:h.inputDigests.size] do
    let r := h.inputDigests[i]!
    if bytesEq r.id id then
      match verOpt with
      | some v => if r.version == v then return some r
      | none => return some r
  return none

-- ============================================================================
-- Demand-Driven Missing Historical Dependencies (`MissingDeps`)
-- ============================================================================

structure MissingObjReq where
  id : ByteArray
  versionOpt : Option UInt64
  versionBound : UInt64
  expectedDigest : Option ByteArray
  deriving Inhabited

structure MissingDeps where
  packages : Array ByteArray
  objects : Array MissingObjReq
  balances : Array (ByteArray × ByteArray)
  deriving Inhabited

def MissingDeps.empty : MissingDeps := ⟨#[], #[], #[]⟩

def MissingDeps.isEmpty (m : MissingDeps) : Bool :=
  m.packages.size == 0 && m.objects.size == 0 && m.balances.size == 0

def MissingDeps.addPackage (m : MissingDeps) (pid : ByteArray) : MissingDeps := Id.run do
  for i in [0:m.packages.size] do
    if bytesEq m.packages[i]! pid then return m
  return { m with packages := m.packages.push pid }

private def optU64Eq (a b : Option UInt64) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

def MissingDeps.addObject (m : MissingDeps) (req : MissingObjReq) : MissingDeps := Id.run do
  for i in [0:m.objects.size] do
    let e := m.objects[i]!
    if bytesEq e.id req.id && optU64Eq e.versionOpt req.versionOpt then
      -- Upgrade with digest if newly known
      if e.expectedDigest.isNone && req.expectedDigest.isSome then
        return { m with objects := m.objects.set! i req }
      return m
  return { m with objects := m.objects.push req }

def MissingDeps.addBalance (m : MissingDeps) (owner tyBcs : ByteArray) : MissingDeps := Id.run do
  for i in [0:m.balances.size] do
    let (o, t) := m.balances[i]!
    if bytesEq o owner && bytesEq t tyBcs then return m
  return { m with balances := m.balances.push (owner, tyBcs) }

def MissingDeps.merge (a b : MissingDeps) : MissingDeps := Id.run do
  let mut out := a
  for i in [0:b.packages.size] do out := out.addPackage b.packages[i]!
  for i in [0:b.objects.size] do out := out.addObject b.objects[i]!
  for i in [0:b.balances.size] do
    let (o, t) := b.balances[i]!
    out := out.addBalance o t
  return out

-- ============================================================================
-- Written Object & Shared Execution World / Package Cache
-- ============================================================================

structure WrittenObject where
  id : ByteArray
  bytes : ByteArray
  deriving Inhabited

structure SystemPkgWrite where
  visibleFromEpoch : UInt64
  raw : ByteArray
  deriving Inhabited

/-- In-memory package cache storing both immutable user packages (`id -> raw`) and
epoch-versioned system packages (`0x1`, `0x2`, `0x3`, `0xb`, `0xdee9`). -/
structure PackageCache where
  userKeys : Array ByteArray
  userVals : Array ByteArray
  userIndex : Move.ObjectRuntime.IdIndex
  sysIds : Array ByteArray
  sysWrites : Array (Array SystemPkgWrite)
  deriving Inhabited

def PackageCache.empty : PackageCache :=
  ⟨#[], #[], Move.ObjectRuntime.IdIndex.empty, #[], #[]⟩

def PackageCache.addUser (pc : PackageCache) (id raw : ByteArray) : PackageCache :=
  match pc.userIndex.findWithKeys pc.userKeys id with
  | some ei => { pc with userVals := pc.userVals.set! ei raw }
  | none =>
    let ei := pc.userKeys.size
    let ks := pc.userKeys.push id
    let vs := pc.userVals.push raw
    let idx := pc.userIndex.putAllAlive ks id ei
    { pc with userKeys := ks, userVals := vs, userIndex := idx }

def PackageCache.addSystem (pc : PackageCache) (id : ByteArray) (visibleFromEpoch : UInt64) (raw : ByteArray) : PackageCache := Id.run do
  for i in [0:pc.sysIds.size] do
    if bytesEq pc.sysIds[i]! id then
      let ws := pc.sysWrites[i]!
      -- Insert sorted by visibleFromEpoch (overwrite if same epoch)
      let mut out : Array SystemPkgWrite := Array.emptyWithCapacity (ws.size + 1)
      let mut inserted := false
      for j in [0:ws.size] do
        let w := ws[j]!
        if !inserted && w.visibleFromEpoch == visibleFromEpoch then
          out := out.push ⟨visibleFromEpoch, raw⟩
          inserted := true
        else if !inserted && visibleFromEpoch < w.visibleFromEpoch then
          out := out.push ⟨visibleFromEpoch, raw⟩
          out := out.push w
          inserted := true
        else
          out := out.push w
      if !inserted then out := out.push ⟨visibleFromEpoch, raw⟩
      return { pc with sysWrites := pc.sysWrites.set! i out }
  return { pc with sysIds := pc.sysIds.push id, sysWrites := pc.sysWrites.push #[⟨visibleFromEpoch, raw⟩] }

/-- Add a package object raw BCS (auto-detects system vs user package). -/
def PackageCache.addObject (pc : PackageCache) (raw : ByteArray) (visibleFromEpoch : UInt64) : PackageCache :=
  match ObjectView.parse raw with
  | none => pc
  | some v =>
    if !v.isPackage then pc
    else if isSystemPackage v.id then pc.addSystem v.id visibleFromEpoch raw
    else pc.addUser v.id raw

def PackageCache.get (pc : PackageCache) (id : ByteArray) (epoch : UInt64) : Option ByteArray := Id.run do
  if isSystemPackage id then
    for i in [0:pc.sysIds.size] do
      if bytesEq pc.sysIds[i]! id then
        let ws := pc.sysWrites[i]!
        let mut best : Option ByteArray := none
        for j in [0:ws.size] do
          if ws[j]!.visibleFromEpoch <= epoch then
            best := some ws[j]!.raw
        return best
    return none
  else
    match pc.userIndex.findWithKeys pc.userKeys id with
    | some ei => return some pc.userVals[ei]!
    | none => return none

/-- In-memory object lookup table keyed by `(id, version)` plus latest-by-`id` map
and optional child-version history for `read_child_object(parent, child, bound)`. -/
structure ObjectTable where
  -- Exact (id, version) entries: parallel arrays grouped by id via IdIndex -> array of (ver, raw)
  idKeys : Array ByteArray
  idVersions : Array (Array (UInt64 × ByteArray))
  idIndex : Move.ObjectRuntime.IdIndex
  -- Latest object by id (for config/deny-list reads or latest-version lookups)
  latestKeys : Array ByteArray
  latestVals : Array ByteArray
  latestIndex : Move.ObjectRuntime.IdIndex
  deriving Inhabited

def ObjectTable.empty : ObjectTable :=
  ⟨#[], #[], Move.ObjectRuntime.IdIndex.empty, #[], #[], Move.ObjectRuntime.IdIndex.empty⟩

def ObjectTable.putVersion (t : ObjectTable) (id : ByteArray) (version : UInt64) (raw : ByteArray) : ObjectTable :=
  match t.idIndex.findWithKeys t.idKeys id with
  | some ei =>
    let vs := t.idVersions[ei]!
    let vs1 := Id.run do
      for i in [0:vs.size] do
        if vs[i]!.1 == version then
          return vs.set! i (version, raw)
      return vs.push (version, raw)
    { t with idVersions := t.idVersions.set! ei vs1 }
  | none =>
    let ei := t.idKeys.size
    let ks := t.idKeys.push id
    let vs := t.idVersions.push #[(version, raw)]
    let idx := t.idIndex.putAllAlive ks id ei
    { t with idKeys := ks, idVersions := vs, idIndex := idx }

def ObjectTable.putLatest (t : ObjectTable) (id raw : ByteArray) : ObjectTable :=
  match t.latestIndex.findWithKeys t.latestKeys id with
  | some ei => { t with latestVals := t.latestVals.set! ei raw }
  | none =>
    let ei := t.latestKeys.size
    let ks := t.latestKeys.push id
    let vs := t.latestVals.push raw
    let idx := t.latestIndex.putAllAlive ks id ei
    { t with latestKeys := ks, latestVals := vs, latestIndex := idx }

def ObjectTable.putRaw (t : ObjectTable) (raw : ByteArray) : ObjectTable :=
  match ObjectView.parse raw with
  | none => t
  | some v => t.putVersion v.id v.version raw

def ObjectTable.get (t : ObjectTable) (id : ByteArray) (version : UInt64) : Option ByteArray :=
  match t.idIndex.findWithKeys t.idKeys id with
  | none => none
  | some ei => Id.run do
    let vs := t.idVersions[ei]!
    for i in [0:vs.size] do
      if vs[i]!.1 == version then return some vs[i]!.2
    return none

def ObjectTable.getLatest (t : ObjectTable) (id : ByteArray) : Option ByteArray :=
  match t.latestIndex.findWithKeys t.latestKeys id with
  | some ei => some t.latestVals[ei]!
  | none =>
    -- Fallback to highest version in idVersions
    match t.idIndex.findWithKeys t.idKeys id with
    | none => none
    | some ei => Id.run do
      let vs := t.idVersions[ei]!
      if vs.size == 0 then return none
      let mut bestV : UInt64 := 0
      let mut bestRaw := vs[0]!.2
      let mut hasBest := false
      for i in [0:vs.size] do
        if !hasBest || vs[i]!.1 >= bestV then
          bestV := vs[i]!.1
          bestRaw := vs[i]!.2
          hasBest := true
      return some bestRaw

/-- Newest version of `id` at or below `bound` (used for `ObjectRuntime` child object reads). -/
def ObjectTable.getAtOrBelow (t : ObjectTable) (id : ByteArray) (bound : UInt64) : Option ByteArray :=
  match t.idIndex.findWithKeys t.idKeys id with
  | none => none
  | some ei => Id.run do
    let vs := t.idVersions[ei]!
    let mut bestV : UInt64 := 0
    let mut bestRaw : Option ByteArray := none
    for i in [0:vs.size] do
      let (ver, raw) := vs[i]!
      if ver <= bound && (bestRaw.isNone || ver > bestV) then
        bestV := ver
        bestRaw := some raw
    return bestRaw

/-- Populate `Move.ObjectRuntime.ObjectRuntime` world objects from an `ObjectTable` + latest objects. -/
def populateRuntimeWorld (rt0 : Move.ObjectRuntime.ObjectRuntime) (objs : ObjectTable)
    (extraLoaded : Array ByteArray) : Move.ObjectRuntime.ObjectRuntime := Id.run do
  let mut rt := rt0
  -- Add latest objects (for config/deny-list reads)
  for i in [0:objs.latestVals.size] do
    match ObjectView.parse objs.latestVals[i]! with
    | some v =>
      if !v.isPackage then
        rt := rt.addWorldObject v.toStoredObject
    | none => ()
  -- Add extra loaded objects
  for i in [0:extraLoaded.size] do
    match ObjectView.parse extraLoaded[i]! with
    | some v =>
      if !v.isPackage then
        rt := rt.addWorldObject v.toStoredObject
    | none => ()
  return rt

/-- Check if a `RuntimeType` has the `store` ability (for `has_public_transfer`). -/
partial def rtHasStore (l : Move.Loader.Loader) (t : Move.Loader.RuntimeType) : Bool := Id.run do
  if t.size == 0 then return false
  let n := t[0]!
  let g := n.tag
  if g == Move.Loader.RTTag.bool || g == Move.Loader.RTTag.u8 || g == Move.Loader.RTTag.u16 ||
     g == Move.Loader.RTTag.u32 || g == Move.Loader.RTTag.u64 || g == Move.Loader.RTTag.u128 ||
     g == Move.Loader.RTTag.u256 || g == Move.Loader.RTTag.address then
    return true
  else if g == Move.Loader.RTTag.vector then
    return rtHasStore l (Move.Loader.rtSlice t 1 t.size)
  else if g == Move.Loader.RTTag.datatype then
    let dt := l.datatypes[n.idx]!
    if !(Move.Format.AbilitySet.hasStore dt.abilities) then return false
    let m := l.modules[dt.modId]!
    let dhIdx :=
      if dt.isEnum then m.cm.enumDefs[dt.defIdx]!.enumHandle
      else m.cm.structDefs[dt.defIdx]!.structHandle
    let dh := m.cm.datatypeHandles[dhIdx]!
    let args := Move.Loader.rtDatatypeArgs t
    for i in [0:dh.typeParameters.size] do
      if !dh.typeParameters[i]!.isPhantom then
        if i >= args.size || !(rtHasStore l args[i]!) then return false
    return true
  else
    return false

/-- Check if a `RuntimeType` has `key` ability. -/
def rtHasKey (l : Move.Loader.Loader) (t : Move.Loader.RuntimeType) : Bool :=
  if t.size == 0 || t[0]!.tag != Move.Loader.RTTag.datatype then false
  else Move.Format.AbilitySet.hasKey l.datatypes[t[0]!.idx]!.abilities

/-- Check if a `RuntimeType` has `drop` ability. -/
partial def rtHasDrop (l : Move.Loader.Loader) (t : Move.Loader.RuntimeType) : Bool := Id.run do
  if t.size == 0 then return false
  let n := t[0]!
  let g := n.tag
  if g == Move.Loader.RTTag.bool || g == Move.Loader.RTTag.u8 || g == Move.Loader.RTTag.u16 ||
     g == Move.Loader.RTTag.u32 || g == Move.Loader.RTTag.u64 || g == Move.Loader.RTTag.u128 ||
     g == Move.Loader.RTTag.u256 || g == Move.Loader.RTTag.address || g == Move.Loader.RTTag.signer ||
     g == Move.Loader.RTTag.ref || g == Move.Loader.RTTag.mutRef then
    return true
  else if g == Move.Loader.RTTag.vector then
    return rtHasDrop l (Move.Loader.rtSlice t 1 t.size)
  else if g == Move.Loader.RTTag.datatype then
    let dt := l.datatypes[n.idx]!
    if !(Move.Format.AbilitySet.hasDrop dt.abilities) then return false
    let m := l.modules[dt.modId]!
    let dhIdx :=
      if dt.isEnum then m.cm.enumDefs[dt.defIdx]!.enumHandle
      else m.cm.structDefs[dt.defIdx]!.structHandle
    let dh := m.cm.datatypeHandles[dhIdx]!
    let args := Move.Loader.rtDatatypeArgs t
    for i in [0:dh.typeParameters.size] do
      if !dh.typeParameters[i]!.isPhantom then
        if i >= args.size || !(rtHasDrop l args[i]!) then return false
    return true
  else
    return false

/-- Check if a `RuntimeType` has `copy` ability. -/
partial def rtHasCopy (l : Move.Loader.Loader) (t : Move.Loader.RuntimeType) : Bool := Id.run do
  if t.size == 0 then return false
  let n := t[0]!
  let g := n.tag
  if g == Move.Loader.RTTag.bool || g == Move.Loader.RTTag.u8 || g == Move.Loader.RTTag.u16 ||
     g == Move.Loader.RTTag.u32 || g == Move.Loader.RTTag.u64 || g == Move.Loader.RTTag.u128 ||
     g == Move.Loader.RTTag.u256 || g == Move.Loader.RTTag.address ||
     g == Move.Loader.RTTag.ref || g == Move.Loader.RTTag.mutRef then
    return true
  else if g == Move.Loader.RTTag.vector then
    return rtHasCopy l (Move.Loader.rtSlice t 1 t.size)
  else if g == Move.Loader.RTTag.datatype then
    let dt := l.datatypes[n.idx]!
    if !(Move.Format.AbilitySet.hasCopy dt.abilities) then return false
    let m := l.modules[dt.modId]!
    let dhIdx :=
      if dt.isEnum then m.cm.enumDefs[dt.defIdx]!.enumHandle
      else m.cm.structDefs[dt.defIdx]!.structHandle
    let dh := m.cm.datatypeHandles[dhIdx]!
    let args := Move.Loader.rtDatatypeArgs t
    for i in [0:dh.typeParameters.size] do
      if !dh.typeParameters[i]!.isPhantom then
        if i >= args.size || !(rtHasCopy l args[i]!) then return false
    return true
  else
    return false

/-- Load a package and its full transitive linkage closure into a `Move.Loader.Loader`,
returning `(loader, ok, missingPkgIds)` so callers can fetch all missing transitive packages at once.
When `unifyLinkage` is true (`enable_unified_linkage`, PV >= 129), every package's linkage
entries are unified to the highest-version package seen for each `originalId`. -/
def loadPackageClosureMissing (l0 : Move.Loader.Loader) (pkgs : PackageCache) (epoch : UInt64)
    (rootPkgIds : Array ByteArray) (extraPkgs : Array ByteArray) (unifyLinkage : Bool)
    : Move.Loader.Loader × Bool × Array ByteArray := Id.run do
  let mut l := l0
  let mut queue : Array ByteArray := rootPkgIds
  let mut visited : Array ByteArray := #[]
  let mut collected : Array MovePackageView := #[]
  let mut missing : Array ByteArray := #[]
  let mut qi : Nat := 0
  while qi < queue.size do
    let pid := queue[qi]!
    qi := qi + 1
    let mut seen := false
    for j in [0:visited.size] do
      if bytesEq visited[j]! pid then seen := true; break
    if seen then continue
    visited := visited.push pid
    if (l.findPackageId pid).isSome then continue
    -- Check extraPkgs first, then PackageCache
    let mut rawOpt : Option ByteArray := none
    for j in [0:extraPkgs.size] do
      match ObjectView.parse extraPkgs[j]! with
      | some v => if v.isPackage && bytesEq v.id pid then rawOpt := some extraPkgs[j]!; break
      | none => ()
    if rawOpt.isNone then
      rawOpt := pkgs.get pid epoch
    match rawOpt with
    | none =>
      let mut dup := false
      for j in [0:missing.size] do if bytesEq missing[j]! pid then dup := true; break
      if !dup then missing := missing.push pid
    | some raw =>
      match MovePackageView.parseFromObject raw with
      | none =>
        let mut dup := false
        for j in [0:missing.size] do if bytesEq missing[j]! pid then dup := true; break
        if !dup then missing := missing.push pid
      | some mpv =>
        collected := collected.push mpv
        for k in [0:mpv.linkage.size] do
          queue := queue.push mpv.linkage[k]!.info.upgradedId
  if missing.size > 0 then
    return (l, false, missing)
  if !unifyLinkage then
    for i in [0:collected.size] do
      l := l.addPackage (collected[i]!.toPackageInput l.binaryCfg)
  else
    -- Build best (highest-version) mapping originalId -> (version, versionId) across existing + collected
    let mut bestOrig : Array ByteArray := #[]
    let mut bestVer : Array UInt64 := #[]
    let mut bestId : Array ByteArray := #[]
    for pi in [0:l.packages.size] do
      let p := l.packages[pi]!
      let mut found : Option Nat := none
      for j in [0:bestOrig.size] do
        if bytesEq bestOrig[j]! p.originalId then found := some j; break
      match found with
      | some j =>
        if p.version > bestVer[j]! then
          bestVer := bestVer.set! j p.version
          bestId := bestId.set! j p.versionId
      | none =>
        bestOrig := bestOrig.push p.originalId
        bestVer := bestVer.push p.version
        bestId := bestId.push p.versionId
    for i in [0:collected.size] do
      let mpv := collected[i]!
      let orig := mpv.originalId l.binaryCfg
      let mut found : Option Nat := none
      for j in [0:bestOrig.size] do
        if bytesEq bestOrig[j]! orig then found := some j; break
      match found with
      | some j =>
        if mpv.version > bestVer[j]! then
          bestVer := bestVer.set! j mpv.version
          bestId := bestId.set! j mpv.id
      | none =>
        bestOrig := bestOrig.push orig
        bestVer := bestVer.push mpv.version
        bestId := bestId.push mpv.id
    -- Add collected packages with unified linkage entries
    for i in [0:collected.size] do
      let mpv := collected[i]!
      let mut newLink : Array LinkageItem := Array.emptyWithCapacity mpv.linkage.size
      for k in [0:mpv.linkage.size] do
        let le := mpv.linkage[k]!
        let mut upId := le.info.upgradedId
        let mut upVer := le.info.upgradedVersion
        for j in [0:bestOrig.size] do
          if bytesEq bestOrig[j]! le.originalId then
            upId := bestId[j]!
            upVer := bestVer[j]!
            break
        newLink := newLink.push ⟨le.originalId, ⟨upId, upVer⟩⟩
      let mpv1 := { mpv with linkage := newLink }
      l := l.addPackage (mpv1.toPackageInput l.binaryCfg)
  l := l.linkAllDatatypes
  return (l, true, #[])

def loadPackageClosureEx (l0 : Move.Loader.Loader) (pkgs : PackageCache) (epoch : UInt64)
    (rootPkgIds : Array ByteArray) (extraPkgs : Array ByteArray) (unifyLinkage : Bool)
    : Move.Loader.Loader × Bool :=
  let (l, ok, _) := loadPackageClosureMissing l0 pkgs epoch rootPkgIds extraPkgs unifyLinkage
  (l, ok)

/-- Load a package and its full transitive linkage closure into a `Move.Loader.Loader`. -/
def loadPackageClosure (l0 : Move.Loader.Loader) (pkgs : PackageCache) (epoch : UInt64)
    (rootPkgIds : Array ByteArray) (extraPkgs : Array ByteArray) : Move.Loader.Loader × Bool :=
  loadPackageClosureEx l0 pkgs epoch rootPkgIds extraPkgs false

end Exec
end Sui
