import Fast
import Sys
import Encoding.Bcs
import Encoding.Hex
import Encoding.Base58
import Encoding.Base64
import Encoding.Protobuf
import Encoding.Json
import Net.Http2
import Sui.Types
import Sui.Checkpoint
import Sui.Digest
import Sui.Bundle
import Sui.Store
import Sui.Exec
import Sui.RpcProto

/-!
# Sui JSON-RPC + gRPC v2 Server Engine (`Sui.RpcServer`)

Production-grade Sui RPC service layer backed directly by a verified `Sui.Store` and `Sui.Exec`:

- **Sui JSON-RPC 2.0 (`POST /`)**:
  `sui_getChainIdentifier`, `sui_getLatestCheckpointSequenceNumber`,
  `sui_getTotalTransactionNumbers`, `sui_getCheckpoint`, `sui_getCheckpoints`,
  `sui_getObject`, `sui_multiGetObjects`, `sui_getTransactionBlock`,
  `suix_getReferenceGasPrice`, `suix_getBalance`, `suix_getAllBalances`,
  `suix_getCoins`, `suix_getOwnedObjects`, `sui_dryRunTransactionBlock`, `rpc.discover`.
- **Sui gRPC v2 (`POST /sui.rpc.v2.*`)**:
  - `LedgerService`: `GetServiceInfo`, `GetObject`, `BatchGetObjects`,
    `GetTransaction`, `BatchGetTransactions`, `GetCheckpoint`, `GetEpoch`
  - `StateService`: `ListOwnedObjects`, `GetBalance`, `ListBalances`, `GetCoinInfo`
  - `TransactionExecutionService`: `SimulateTransaction` (backed by `Sui.Exec`)
  - `SubscriptionService`: `SubscribeCheckpoints` (live server-streaming)
-/

namespace Sui.RpcServer

open Sui.RpcProto
open Net.Http2

-- ============================================================================
-- Secondary In-Memory Indexes over `Sui.Store`
-- ============================================================================

structure DigestSeqEntry where
  digest : ByteArray
  seq : UInt64
  deriving Inhabited

structure DigestSeqTable where
  slots : Array Nat
  entries : Array DigestSeqEntry
  deriving Inhabited

def DigestSeqTable.create (cap : Nat) : DigestSeqTable :=
  let c := Sui.Store.nextPow2 cap
  ⟨Array.replicate c 0, Array.emptyWithCapacity (c / 2)⟩

def DigestSeqTable.rehash (t : DigestSeqTable) : DigestSeqTable := Id.run do
  let newCap := t.slots.size * 2
  let mask := (newCap - 1).toUInt64
  let mut slots := Array.replicate newCap 0
  for i in [0:t.entries.size] do
    let mut slot := (Sui.Store.hashId t.entries[i]!.digest &&& mask).toNat
    while slots[slot]! != 0 do
      slot := ((slot.toUInt64 + 1) &&& mask).toNat
    slots := slots.set! slot (i + 1)
  return ⟨slots, t.entries⟩

def DigestSeqTable.upsert (t0 : DigestSeqTable) (dig : ByteArray) (seq : UInt64) : DigestSeqTable := Id.run do
  let t1 := if (t0.entries.size + 1) * 5 >= t0.slots.size * 3 then t0.rehash else t0
  let mask := (t1.slots.size - 1).toUInt64
  let mut slot := (Sui.Store.hashId dig &&& mask).toNat
  for _ in [0:t1.slots.size] do
    let s := t1.slots[slot]!
    if s == 0 then
      let idx := t1.entries.size
      return ⟨t1.slots.set! slot (idx + 1), t1.entries.push ⟨dig, seq⟩⟩
    let idx := s - 1
    if Fast.sameAt t1.entries[idx]!.digest 0 dig 0 32 then
      return ⟨t1.slots, t1.entries.set! idx ⟨dig, seq⟩⟩
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return t1

def DigestSeqTable.find (t : DigestSeqTable) (dig : ByteArray) : Option UInt64 := Id.run do
  if dig.size != 32 then return none
  let mask := (t.slots.size - 1).toUInt64
  let mut slot := (Sui.Store.hashId dig &&& mask).toNat
  for _ in [0:t.slots.size] do
    let s := t.slots[slot]!
    if s == 0 then return none
    let e := t.entries[s - 1]!
    if Fast.sameAt e.digest 0 dig 0 32 then return some e.seq
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return none

structure TxLocEntry where
  digest : ByteArray
  cpSeq : UInt64
  txIdx : Nat
  deriving Inhabited

structure TxLocTable where
  slots : Array Nat
  entries : Array TxLocEntry
  deriving Inhabited

def TxLocTable.create (cap : Nat) : TxLocTable :=
  let c := Sui.Store.nextPow2 cap
  ⟨Array.replicate c 0, Array.emptyWithCapacity (c / 2)⟩

def TxLocTable.rehash (t : TxLocTable) : TxLocTable := Id.run do
  let newCap := t.slots.size * 2
  let mask := (newCap - 1).toUInt64
  let mut slots := Array.replicate newCap 0
  for i in [0:t.entries.size] do
    let mut slot := (Sui.Store.hashId t.entries[i]!.digest &&& mask).toNat
    while slots[slot]! != 0 do
      slot := ((slot.toUInt64 + 1) &&& mask).toNat
    slots := slots.set! slot (i + 1)
  return ⟨slots, t.entries⟩

def TxLocTable.upsert (t0 : TxLocTable) (dig : ByteArray) (cpSeq : UInt64) (txIdx : Nat) : TxLocTable := Id.run do
  let t1 := if (t0.entries.size + 1) * 5 >= t0.slots.size * 3 then t0.rehash else t0
  let mask := (t1.slots.size - 1).toUInt64
  let mut slot := (Sui.Store.hashId dig &&& mask).toNat
  for _ in [0:t1.slots.size] do
    let s := t1.slots[slot]!
    if s == 0 then
      let idx := t1.entries.size
      return ⟨t1.slots.set! slot (idx + 1), t1.entries.push ⟨dig, cpSeq, txIdx⟩⟩
    let idx := s - 1
    if Fast.sameAt t1.entries[idx]!.digest 0 dig 0 32 then
      return ⟨t1.slots, t1.entries.set! idx ⟨dig, cpSeq, txIdx⟩⟩
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return t1

def TxLocTable.find (t : TxLocTable) (dig : ByteArray) : Option (UInt64 × Nat) := Id.run do
  if dig.size != 32 then return none
  let mask := (t.slots.size - 1).toUInt64
  let mut slot := (Sui.Store.hashId dig &&& mask).toNat
  for _ in [0:t.slots.size] do
    let s := t.slots[slot]!
    if s == 0 then return none
    let e := t.entries[s - 1]!
    if Fast.sameAt e.digest 0 dig 0 32 then return some (e.cpSeq, e.txIdx)
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return none

/-- Indexed metadata for one live address-owned object. -/
structure OwnedMeta where
  id : ByteArray
  alive : Bool
  owner : ByteArray
  version : UInt64
  digest : ByteArray
  typeCanon : String
  typeShort : String
  isCoin : Bool
  coinInnerCanon : String
  coinInnerShort : String
  coinBalance : UInt64
  prevTx : ByteArray
  storageRebate : UInt64
  deriving Inhabited

structure OwnedTable where
  slots : Array Nat
  entries : Array OwnedMeta
  deriving Inhabited

def OwnedTable.create (cap : Nat) : OwnedTable :=
  let c := Sui.Store.nextPow2 cap
  ⟨Array.replicate c 0, Array.emptyWithCapacity (c / 2)⟩

def OwnedTable.rehash (t : OwnedTable) : OwnedTable := Id.run do
  let newCap := t.slots.size * 2
  let mask := (newCap - 1).toUInt64
  let mut slots := Array.replicate newCap 0
  for i in [0:t.entries.size] do
    let mut slot := (Sui.Store.hashId t.entries[i]!.id &&& mask).toNat
    while slots[slot]! != 0 do
      slot := ((slot.toUInt64 + 1) &&& mask).toNat
    slots := slots.set! slot (i + 1)
  return ⟨slots, t.entries⟩

def OwnedTable.upsert (t0 : OwnedTable) (e : OwnedMeta) : OwnedTable := Id.run do
  let t1 := if (t0.entries.size + 1) * 5 >= t0.slots.size * 3 then t0.rehash else t0
  let mask := (t1.slots.size - 1).toUInt64
  let mut slot := (Sui.Store.hashId e.id &&& mask).toNat
  for _ in [0:t1.slots.size] do
    let s := t1.slots[slot]!
    if s == 0 then
      let idx := t1.entries.size
      return ⟨t1.slots.set! slot (idx + 1), t1.entries.push e⟩
    let idx := s - 1
    if Fast.sameAt t1.entries[idx]!.id 0 e.id 0 32 then
      return ⟨t1.slots, t1.entries.set! idx e⟩
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return t1

def OwnedTable.markDead (t : OwnedTable) (id : ByteArray) : OwnedTable := Id.run do
  if id.size != 32 then return t
  let mask := (t.slots.size - 1).toUInt64
  let mut slot := (Sui.Store.hashId id &&& mask).toNat
  for _ in [0:t.slots.size] do
    let s := t.slots[slot]!
    if s == 0 then return t
    let idx := s - 1
    let cur := t.entries[idx]!
    if Fast.sameAt cur.id 0 id 0 32 then
      return ⟨t.slots, t.entries.set! idx { cur with alive := false }⟩
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return t

structure EpochMeta where
  epoch : UInt64
  firstCheckpoint : UInt64
  hasLast : Bool
  lastCheckpoint : UInt64
  startMs : UInt64
  hasEnd : Bool
  endMs : UInt64
  rgp : UInt64
  protocolVersion : UInt64
  deriving Inhabited

structure CoinInfoEntry where
  coinTypeCanon : String
  coinTypeShort : String
  hasMeta : Bool
  metaId : ByteArray
  decimals : UInt8
  name : String
  symbol : String
  description : String
  iconUrl : String
  hasTreasury : Bool
  treasuryId : ByteArray
  totalSupply : UInt64
  supplyState : UInt64    -- 1 = VARIABLE, 2 = FIXED
  deriving Inhabited

structure RpcServer where
  store : Sui.Store.Store
  chainIdHex : String
  chainIdB58 : String
  chainName : String
  serverName : String
  hasCheckpoint : Bool
  lowestSeq : UInt64
  latestSeq : UInt64
  latestEpoch : UInt64
  latestTimestampMs : UInt64
  totalNetworkTxs : UInt64
  referenceGasPrice : UInt64
  protocolVersion : Nat
  cpDigests : DigestSeqTable
  txLocs : TxLocTable
  cpSeqs : Array UInt64
  epochs : Array EpochMeta
  owned : OwnedTable
  coins : Array CoinInfoEntry
  execPkgs : Sui.Exec.PackageCache
  deriving Inhabited

-- ============================================================================
-- CoinMetadata / TreasuryCap BCS Extraction + Store Indexing
-- ============================================================================

private def insertSortedSeq (arr : Array UInt64) (seq : UInt64) : Array UInt64 := Id.run do
  for i in [0:arr.size] do
    if arr[i]! == seq then return arr
  let mut out := arr.push seq
  let mut j := out.size - 1
  while j > 0 && out[j - 1]! > out[j]! do
    let tmp := out[j - 1]!
    out := out.set! (j - 1) out[j]!
    out := out.set! j tmp
    j := j - 1
  return out

private def updateEpochMeta (epochs : Array EpochMeta) (sm : Sui.Summary) (rgp : UInt64) : Array EpochMeta := Id.run do
  for i in [0:epochs.size] do
    let e := epochs[i]!
    if e.epoch == sm.epoch then
      let firstCp := if sm.sequenceNumber < e.firstCheckpoint then sm.sequenceNumber else e.firstCheckpoint
      let startMs := if sm.sequenceNumber < e.firstCheckpoint then sm.timestampMs else e.startMs
      let hasLast := e.hasLast || sm.endOfEpoch
      let lastCp := if sm.endOfEpoch then sm.sequenceNumber else e.lastCheckpoint
      let hasEnd := e.hasEnd || sm.endOfEpoch
      let endMs := if sm.endOfEpoch then sm.timestampMs else e.endMs
      let pv := if sm.endOfEpoch && sm.nextProtocolVersion > 0 then sm.nextProtocolVersion else e.protocolVersion
      return epochs.set! i ⟨e.epoch, firstCp, hasLast, lastCp, startMs, hasEnd, endMs, rgp, pv⟩
  let pv : UInt64 := if sm.endOfEpoch && sm.nextProtocolVersion > 0 then sm.nextProtocolVersion else 68
  return epochs.push ⟨sm.epoch, sm.sequenceNumber, sm.endOfEpoch, sm.sequenceNumber,
    sm.timestampMs, sm.endOfEpoch, sm.timestampMs, rgp, pv⟩

private def upsertCoinMeta (coins : Array CoinInfoEntry) (ctCanon ctShort : String)
    (id : ByteArray) (dec : UInt8) (name sym desc icon : String) : Array CoinInfoEntry := Id.run do
  for i in [0:coins.size] do
    let c := coins[i]!
    if c.coinTypeCanon == ctCanon then
      let upd : CoinInfoEntry := { c with
        hasMeta := true, metaId := id, decimals := dec,
        name := name, symbol := sym, description := desc, iconUrl := icon
      }
      return coins.set! i upd
  return coins.push ⟨ctCanon, ctShort, true, id, dec, name, sym, desc, icon, false, ByteArray.empty, 0, 0⟩

private def upsertCoinTreasury (coins : Array CoinInfoEntry) (ctCanon ctShort : String)
    (id : ByteArray) (supply state : UInt64) : Array CoinInfoEntry := Id.run do
  for i in [0:coins.size] do
    let c := coins[i]!
    if c.coinTypeCanon == ctCanon then
      return coins.set! i { c with hasTreasury := true, treasuryId := id, totalSupply := supply, supplyState := state }
  return coins.push ⟨ctCanon, ctShort, false, ByteArray.empty, 0, "", "", "", "", true, id, supply, state⟩

/-- Inspects a live `ObjectView` for `0x2::coin::CoinMetadata<T>` or `0x2::coin::TreasuryCap<T>`. -/
private def indexCoinInfoObj (coins : Array CoinInfoEntry) (v : Sui.Exec.ObjectView) : Array CoinInfoEntry := Id.run do
  if v.isPackage || v.moveObjTypeTag != 0 then return coins
  let st := Sui.Exec.parseStructTypeTag v.typeTagBcs
  if !st.ok || st.typeArgs.size != 1 then return coins
  if st.addr != Sui.Exec.idSuiFramework || st.modName != "coin" then return coins
  let innerBcs := st.typeArgs[0]!
  let ctCanon := formatTypeTagBcs innerBcs true
  let ctShort := formatTypeTagBcs innerBcs false
  let raw := v.contents
  if st.name == "CoinMetadata" && raw.size >= 34 then
    -- CoinMetadata<T> { id: UID(32), decimals: u8, name: String, symbol: String, description: String, icon_url: Option<String> }
    let dec := raw[32]!
    let mut c := Bcs.start 33
    let rName := Sui.Exec.readString raw c
    let rSym := Sui.Exec.readString raw rName.cur
    let rDesc := Sui.Exec.readString raw rSym.cur
    c := rDesc.cur
    if c.err != 0 then return coins
    let opt := Bcs.option raw c
    let mut icon := ""
    if opt.val == 1 then
      let rIcon := Sui.Exec.readString raw opt.cur
      if rIcon.cur.err == 0 then icon := rIcon.val
    return upsertCoinMeta coins ctCanon ctShort v.id dec rName.val rSym.val rDesc.val icon
  else if st.name == "TreasuryCap" && raw.size == 40 then
    let supply := Bcs.u64At raw 32
    return upsertCoinTreasury coins ctCanon ctShort v.id supply 1
  return coins

/-- Indexes one live BCS `Object` into `owned`, `coins`, and `execPkgs`. -/
private def indexLiveObject (srv0 : RpcServer) (raw : ByteArray) : RpcServer := Id.run do
  let mut srv := srv0
  match Sui.Exec.ObjectView.parse raw with
  | none => return srv
  | some v =>
    if v.isPackage then
      srv := { srv with execPkgs := srv.execPkgs.addObject raw srv.latestEpoch }
      srv := { srv with owned := srv.owned.markDead v.id }
      return srv
    srv := { srv with coins := indexCoinInfoObj srv.coins v }
    let ownerAddrOpt :=
      match v.owner with
      | .address a => some a
      | .consensus _ a => some a
      | _ => none
    match ownerAddrOpt with
    | none =>
      srv := { srv with owned := srv.owned.markDead v.id }
    | some ownAddr =>
      let tCanon := formatObjectType v true
      let tShort := formatObjectType v false
      let (isCoin, ciCanon, ciShort, cBal) :=
        match v.coinBalance, v.coinInnerType with
        | some bal, some inner => (true, formatTypeTagBcs inner true, formatTypeTagBcs inner false, bal)
        | _, _ => (false, "", "", 0)
      let om : OwnedMeta := ⟨v.id, true, ownAddr, v.version, v.digest, tCanon, tShort,
        isCoin, ciCanon, ciShort, cBal, v.prevTx, v.storageRebate⟩
      srv := { srv with owned := srv.owned.upsert om }
    return srv

/-- Indexes one checkpoint blob's summary, digests, transactions, and epoch metadata into `srv`. -/
private def indexCheckpointBlob (srv0 : RpcServer) (blob : ByteArray) (idx : Sui.Index) (sm : Sui.Summary)
    (updateChainFromGenesis : Bool) : RpcServer := Id.run do
  let mut srv := srv0
  let sumDig := Sui.summaryDigest blob sm.span
  srv := { srv with
    cpDigests := srv.cpDigests.upsert sumDig sm.sequenceNumber,
    cpSeqs := insertSortedSeq srv.cpSeqs sm.sequenceNumber
  }
  if updateChainFromGenesis && sm.sequenceNumber == 0 then
    srv := { srv with chainIdB58 := Base58.encode sumDig }
  -- Extract reference gas price hint from non-system tx if present
  let mut rgp := srv.referenceGasPrice
  for ti in [0:idx.txs.size] do
    let tx := idx.txs[ti]!
    let txDig := Sui.transactionDigest blob tx.data
    srv := { srv with txLocs := srv.txLocs.upsert txDig sm.sequenceNumber ti }
    if Sui.txKind blob tx.data == 0 then
      match Sui.Exec.parseTxData (tx.data.bytes blob) with
      | some td =>
        if td.gasData.price > 0 && rgp == 750 then
          rgp := td.gasData.price
      | none => pure ()
  let firstCp := !srv.hasCheckpoint
  let lowSeq := if firstCp || sm.sequenceNumber < srv.lowestSeq then sm.sequenceNumber else srv.lowestSeq
  let isNewer := firstCp || sm.sequenceNumber >= srv.latestSeq
  let hiSeq := if isNewer then sm.sequenceNumber else srv.latestSeq
  let hiEp := if isNewer then sm.epoch else srv.latestEpoch
  let hiTs := if isNewer then sm.timestampMs else srv.latestTimestampMs
  let totTx := if isNewer then sm.networkTotalTransactions else srv.totalNetworkTxs
  let pv := if sm.endOfEpoch && sm.nextProtocolVersion > 0 then sm.nextProtocolVersion.toNat else srv.protocolVersion
  srv := { srv with
    hasCheckpoint := true,
    lowestSeq := lowSeq,
    latestSeq := hiSeq,
    latestEpoch := hiEp,
    latestTimestampMs := hiTs,
    totalNetworkTxs := totTx,
    referenceGasPrice := rgp,
    protocolVersion := pv,
    epochs := updateEpochMeta srv.epochs sm rgp
  }
  return srv

private def deriveChainIdentity (chainIdArg : String) : String × String × String :=
  let raw := if chainIdArg == "" then "35834a8a" else chainIdArg
  let b := raw.toUTF8
  let cleanHex :=
    if b.size >= 2 && b[0]! == 48 && (b[1]! == 120 || b[1]! == 88) then
      String.fromUTF8! (b.extract 2 b.size)
    else raw
  let (hexId, b58Id) :=
    if cleanHex.utf8ByteSize == 64 then
      let dec := Hex.decode cleanHex
      if dec.size == 32 then
        (String.fromUTF8! (cleanHex.toUTF8.extract 0 8), Base58.encode dec)
      else (cleanHex, Base58.encode Sui.mainnetGenesisDigest)
    else if cleanHex == "35834a8a" then
      ("35834a8a", Base58.encode Sui.mainnetGenesisDigest)
    else
      (cleanHex, cleanHex)
  let name :=
    if hexId == "35834a8a" then "mainnet"
    else if hexId == "4c78adac" then "testnet"
    else "unknown"
  (hexId, b58Id, name)

/-- Initializes `RpcServer` from an open `Sui.Store`, building all secondary indexes. -/
def fromStore (st : Sui.Store.Store) (chainIdArg : String) : IO RpcServer := do
  let (hexId, b58Id, cname) := deriveChainIdentity chainIdArg
  let useGenesisDigest := chainIdArg == "" || chainIdArg == "35834a8a"
  let mut srv : RpcServer := {
    store := st,
    chainIdHex := hexId,
    chainIdB58 := b58Id,
    chainName := cname,
    serverName := "leansui/0.3.0",
    hasCheckpoint := st.hasHead,
    lowestSeq := if st.hasHead then st.headSeq else 0,
    latestSeq := st.headSeq,
    latestEpoch := st.epoch,
    latestTimestampMs := 0,
    totalNetworkTxs := 0,
    referenceGasPrice := 750,
    protocolVersion := 68,
    cpDigests := DigestSeqTable.create (st.cps.entries.size * 2 + 16),
    txLocs := TxLocTable.create 256,
    cpSeqs := #[],
    epochs := #[],
    owned := OwnedTable.create (st.live.entries.size * 2 + 64),
    coins := #[],
    execPkgs := Sui.Exec.PackageCache.empty
  }
  -- Built-in SUI coin info fallback (overridden if CoinMetadata/Currency exists in store)
  let suiZeroId := Fast.zeroed 32 32
  srv := { srv with
    coins := #[⟨canonicalSuiType, shortSuiType, true, suiZeroId, 9, "Sui", "SUI", "", "",
      true, suiZeroId, 10000000000000000000, 2⟩]
  }
  -- Index all stored checkpoints
  for i in [0:st.cps.entries.size] do
    let e := st.cps.entries[i]!
    match (← Sui.Store.getCheckpoint st e.seq) with
    | none => pure ()
    | some blob =>
      let ix := Sui.index blob
      if ix.err == 0 then
        let sm := Sui.Summary.parse blob ix.idx.summary
        if sm.ok then
          srv := indexCheckpointBlob srv blob ix.idx sm useGenesisDigest
  -- Index all live objects
  for i in [0:st.live.entries.size] do
    let e := st.live.entries[i]!
    if e.alive then
      match (← Sui.Store.readObjPayload st e.logOff e.payloadLen) with
      | some raw => srv := indexLiveObject srv raw
      | none => pure ()
  return srv

/-- Applies a new checkpoint blob into `srv.store` and incrementally updates all RPC indexes.
Returns `(ok, seq, updatedServer)`. -/
def ingestCheckpoint (srv0 : RpcServer) (blob : ByteArray) : IO (Bool × UInt64 × RpcServer) := do
  let ix := Sui.index blob
  if ix.err != 0 then return (false, 0, srv0)
  let sm := Sui.Summary.parse blob ix.idx.summary
  if !sm.ok then return (false, 0, srv0)
  let st1 ← Sui.Store.applyCheckpoint srv0.store blob ix.idx
  let mut srv := { srv0 with store := st1 }
  srv := indexCheckpointBlob srv blob ix.idx sm false
  -- Incrementally update live owned/coin/package indexes for all tx outputs & removals
  for ti in [0:ix.idx.txs.size] do
    let tx := ix.idx.txs[ti]!
    for k in [0:tx.outCount] do
      let sp := ix.idx.objs[tx.outFirst + k]!
      srv := indexLiveObject srv (sp.bytes blob)
    let rems := Sui.Store.parseEffectsRemovals blob tx.effects
    for j in [0:rems.size] do
      srv := { srv with owned := srv.owned.markDead rems[j]!.id }
  return (true, sm.sequenceNumber, srv)

/-- Checks if an external writer appended new checkpoints to the on-disk store directory.
If so, reloads and returns the newly visible checkpoint sequence numbers in ascending order. -/
def pollExternalDiskUpdates (srv0 : RpcServer) : IO (Array UInt64 × RpcServer) := do
  if !srv0.store.onDisk || !Fast.compiled then
    return (#[], srv0)
  let diskCpSize ← Sys.fileSize srv0.store.cpRdFd
  let diskObjSize ← Sys.fileSize srv0.store.objRdFd
  if diskCpSize <= srv0.store.cpLogSize && diskObjSize <= srv0.store.objLogSize then
    return (#[], srv0)
  let oldHad := srv0.hasCheckpoint
  let oldLatest := srv0.latestSeq
  let dir := srv0.store.dir
  let cid := srv0.chainIdHex
  Sui.Store.closeReadOnly srv0.store
  let stNew ← Sui.Store.openDir dir true
  let srvNew ← fromStore stNew cid
  let mut added : Array UInt64 := #[]
  for i in [0:srvNew.cpSeqs.size] do
    let s := srvNew.cpSeqs[i]!
    if !oldHad || s > oldLatest then
      added := added.push s
  return (added, srvNew)

/-- Standard `x-sui-*` + `server` response headers matching `sui-node 1.83.1`. -/
def suiHeaders (srv : RpcServer) : Array Header := Id.run do
  let mut hdrs : Array Header := #[
    ⟨"x-sui-chain-id", srv.chainIdB58⟩,
    ⟨"x-sui-chain", srv.chainName⟩
  ]
  if srv.hasCheckpoint then
    hdrs := hdrs.push ⟨"x-sui-epoch", toString srv.latestEpoch⟩
    hdrs := hdrs.push ⟨"x-sui-checkpoint-height", toString srv.latestSeq⟩
    hdrs := hdrs.push ⟨"x-sui-timestamp-ms", toString srv.latestTimestampMs⟩
    hdrs := hdrs.push ⟨"x-sui-timestamp", formatTimestampUtc srv.latestTimestampMs⟩
    hdrs := hdrs.push ⟨"x-sui-lowest-available-checkpoint", toString srv.lowestSeq⟩
    hdrs := hdrs.push ⟨"x-sui-lowest-available-checkpoint-objects", toString srv.lowestSeq⟩
  hdrs := hdrs.push ⟨"server", srv.serverName⟩
  return hdrs

-- ============================================================================
-- Shared Transaction Simulation Engine (backed by `Sui.Exec`)
-- ============================================================================

structure SimOutcome where
  ok : Bool
  err : String
  txDataRaw : ByteArray
  effectsBcs : ByteArray
  eventsBcs : Option ByteArray
  inObjs : Array ByteArray
  outObjs : Array ByteArray
  status : Sui.Exec.ExecutionStatus
  gasUsed : Sui.Exec.GasCostSummary
  suggestedGasPrice : UInt64
  deriving Inhabited

private def pushSystemObjIfPresent (st : Sui.Store.Store) (t0 : Sui.Exec.ObjectTable) (lastByte : UInt8) : IO Sui.Exec.ObjectTable := do
  let mut id := Fast.zeroed 32 32
  id := id.set! 31 lastByte
  match (← Sui.Store.getObject st id) with
  | some raw => return t0.putRaw raw
  | none => return t0

private def loadObjForSim (st : Sui.Store.Store) (id : ByteArray) (verOpt : Option UInt64) : IO (Option ByteArray) := do
  match verOpt with
  | some v =>
    match (← Sui.Store.getObjectVersion st id v) with
    | some raw => return some raw
    | none => Sui.Store.getObject st id
  | none => Sui.Store.getObject st id

private def simFail (srv : RpcServer) (txDataRaw : ByteArray) (msg : String) : SimOutcome :=
  ⟨false, msg, txDataRaw, ByteArray.empty, none, #[], #[], .success, Sui.Exec.GasCostSummary.zero, srv.referenceGasPrice⟩

private def pushDirectDedup (arr : Array ByteArray) (raw : ByteArray) : Array ByteArray := Id.run do
  match Sui.Exec.ObjectView.parse raw with
  | none => return arr
  | some v =>
    for i in [0:arr.size] do
      match Sui.Exec.ObjectView.parse arr[i]! with
      | some ev => if ev.id == v.id then return arr
      | none => pure ()
    return arr.push raw

private def loadSysDirect (st : Sui.Store.Store) (lastByte : UInt8) : IO (Array ByteArray) := do
  let mut id := Fast.zeroed 32 32
  id := id.set! 31 lastByte
  match (← Sui.Store.getObject st id) with
  | some raw => return #[raw]
  | none => return #[]

/-- Simulates raw BCS `TransactionData` against the live store state using `Sui.Exec.executeTx`. -/
def simulateTxData (srv : RpcServer) (txDataRaw : ByteArray) : IO SimOutcome := do
  match Sui.Exec.parseTxData txDataRaw with
  | none => return simFail srv txDataRaw "failed to decode BCS TransactionData"
  | some td =>
    let mut directInputs : Array ByteArray := #[]
    let mut objs := Sui.Exec.ObjectTable.empty
    -- Load gas payment objects
    for i in [0:td.gasData.payment.size] do
      let p := td.gasData.payment[i]!
      match (← loadObjForSim srv.store p.id (some p.version)) with
      | some raw =>
        directInputs := pushDirectDedup directInputs raw
        objs := objs.putRaw raw
      | none => pure ()
    -- Load kind-specific input objects
    match td.kind with
    | .programmable pt =>
      for i in [0:pt.inputs.size] do
        match pt.inputs[i]! with
        | .object (.immOrOwned ref) =>
          match (← loadObjForSim srv.store ref.id (some ref.version)) with
          | some raw =>
            directInputs := pushDirectDedup directInputs raw
            objs := objs.putRaw raw
          | none => pure ()
        | .object (.shared id _ _) =>
          match (← loadObjForSim srv.store id none) with
          | some raw =>
            directInputs := pushDirectDedup directInputs raw
            objs := objs.putRaw raw
          | none => pure ()
        | .object (.receiving ref) =>
          match (← loadObjForSim srv.store ref.id (some ref.version)) with
          | some raw =>
            directInputs := pushDirectDedup directInputs raw
            objs := objs.putRaw raw
          | none => pure ()
        | _ => pure ()
    | .ccpV1 _ _ _ => directInputs ← loadSysDirect srv.store 6
    | .ccpV2 _ _ _ _ => directInputs ← loadSysDirect srv.store 6
    | .ccpV3 _ _ _ _ _ => directInputs ← loadSysDirect srv.store 6
    | .ccpV4 _ _ _ _ _ _ => directInputs ← loadSysDirect srv.store 6
    | .authenticatorStateUpdate _ _ _ _ => directInputs ← loadSysDirect srv.store 7
    | .randomnessStateUpdate _ _ _ _ => directInputs ← loadSysDirect srv.store 8
    | _ => pure ()
    -- Preload standard system objects (0x5 SystemState, 0x6 Clock, 0x7 AuthState, 0x8 Random)
    objs ← pushSystemObjIfPresent srv.store objs 5
    objs ← pushSystemObjIfPresent srv.store objs 6
    objs ← pushSystemObjIfPresent srv.store objs 7
    objs ← pushSystemObjIfPresent srv.store objs 8
    let env : Sui.Exec.ReplayEnv := ⟨srv.protocolVersion, srv.latestEpoch, srv.latestTimestampMs,
      srv.referenceGasPrice, srv.execPkgs, objs⟩
    let res := Sui.Exec.executeTx env txDataRaw directInputs
    if !res.supported then
      return simFail srv txDataRaw s!"simulation unsupported: {res.unsupportedReason}"
    let mut outObjs : Array ByteArray := Array.emptyWithCapacity res.writtenObjects.size
    for i in [0:res.writtenObjects.size] do
      outObjs := outObjs.push res.writtenObjects[i]!.bytes
    return ⟨true, "", txDataRaw, res.effectsBcs, res.eventsBcs, directInputs, outObjs,
      res.status, res.gasUsed, srv.referenceGasPrice⟩

-- ============================================================================
-- JSON Formatting Helpers for Sui JSON-RPC 2.0
-- ============================================================================

private def joinJsonArray (items : Array String) : String := Id.run do
  let mut out := "["
  for i in [0:items.size] do
    if i > 0 then out := out ++ ","
    out := out ++ items[i]!
  return out ++ "]"

private def ownerToJson (o : Move.ObjectRuntime.Owner) : String :=
  match o with
  | .address a => "{\"AddressOwner\":" ++ Json.quote (formatAddr a) ++ "}"
  | .object a => "{\"ObjectOwner\":" ++ Json.quote (formatAddr a) ++ "}"
  | .shared v => "{\"Shared\":{\"initial_shared_version\":" ++ toString v ++ "}}"
  | .immutable => "\"Immutable\""
  | .consensus start a =>
    "{\"ConsensusAddressOwner\":{\"start_version\":" ++ toString start ++
    ",\"owner\":" ++ Json.quote (formatAddr a) ++ "}}"
  | .party _ => "\"Immutable\""

private def gasSummaryToJson (comp stor reb nonref : UInt64) : String :=
  "{\"computationCost\":" ++ Json.quote (toString comp) ++
  ",\"storageCost\":" ++ Json.quote (toString stor) ++
  ",\"storageRebate\":" ++ Json.quote (toString reb) ++
  ",\"nonRefundableStorageFee\":" ++ Json.quote (toString nonref) ++ "}"

private def bytesToJsonArray (b : ByteArray) : String := Id.run do
  let mut out := "["
  for i in [0:b.size] do
    if i > 0 then out := out ++ ","
    out := out ++ toString b[i]!.toNat
  return out ++ "]"

structure ObjectOptions where
  showType : Bool
  showOwner : Bool
  showPrevTx : Bool
  showDisplay : Bool
  showContent : Bool
  showBcs : Bool
  showStorageRebate : Bool
  deriving Inhabited

def defaultObjectOptions : ObjectOptions := ⟨false, false, false, false, false, false, false⟩

private def optBoolField (b : ByteArray) (sp : JsonSpan) (key : String) : Bool :=
  match jsonObjField b sp key with
  | some v => match jsonAsBool b v with | some x => x | none => false
  | none => false

private def parseObjectOptions (b : ByteArray) (spOpt : Option JsonSpan) : ObjectOptions :=
  match spOpt with
  | none => defaultObjectOptions
  | some sp =>
    if jsonKind b sp != 123 then defaultObjectOptions
    else ⟨optBoolField b sp "showType", optBoolField b sp "showOwner",
      optBoolField b sp "showPreviousTransaction", optBoolField b sp "showDisplay",
      optBoolField b sp "showContent", optBoolField b sp "showBcs",
      optBoolField b sp "showStorageRebate"⟩

private def formatObjectJson (v : Sui.Exec.ObjectView) (opts : ObjectOptions) : String := Id.run do
  let mut fields := "\"objectId\":" ++ Json.quote (formatAddr v.id) ++
    ",\"version\":" ++ Json.quote (toString v.version) ++
    ",\"digest\":" ++ Json.quote (Base58.encode v.digest)
  let tyStr := formatObjectType v false
  if opts.showType then
    fields := fields ++ ",\"type\":" ++ Json.quote tyStr
  if opts.showOwner then
    fields := fields ++ ",\"owner\":" ++ ownerToJson v.owner
  if opts.showPrevTx then
    fields := fields ++ ",\"previousTransaction\":" ++ Json.quote (Base58.encode v.prevTx)
  if opts.showStorageRebate then
    fields := fields ++ ",\"storageRebate\":" ++ Json.quote (toString v.storageRebate)
  if opts.showDisplay then
    fields := fields ++ ",\"display\":{\"data\":null,\"error\":null}"
  if opts.showBcs then
    if v.isPackage then
      fields := fields ++ ",\"bcs\":{\"dataType\":\"package\",\"id\":" ++ Json.quote (formatAddr v.id) ++
        ",\"version\":" ++ toString v.version ++ ",\"bcsBytes\":" ++ Json.quote (Base64.encode v.raw) ++ "}"
    else
      fields := fields ++ ",\"bcs\":{\"dataType\":\"moveObject\",\"type\":" ++ Json.quote tyStr ++
        ",\"hasPublicTransfer\":" ++ (if v.hasPublicTransfer then "true" else "false") ++
        ",\"version\":" ++ toString v.version ++
        ",\"bcsBytes\":" ++ Json.quote (Base64.encode v.contents) ++ "}"
  if opts.showContent then
    if v.isPackage then
      fields := fields ++ ",\"content\":{\"dataType\":\"package\",\"disassembled\":{}}"
    else
      let mut flds := "{\"id\":{\"id\":" ++ Json.quote (formatAddr v.id) ++ "}"
      match v.coinBalance with
      | some bal => flds := flds ++ ",\"balance\":" ++ Json.quote (toString bal)
      | none => pure ()
      flds := flds ++ "}"
      fields := fields ++ ",\"content\":{\"dataType\":\"moveObject\",\"type\":" ++ Json.quote tyStr ++
        ",\"hasPublicTransfer\":" ++ (if v.hasPublicTransfer then "true" else "false") ++
        ",\"fields\":" ++ flds ++ "}"
  return "{\"data\":{" ++ fields ++ "}}"

private def formatCheckpointJson (blob : ByteArray) (idx : Sui.Index) (sm : Sui.Summary) : String := Id.run do
  let sumDig := Sui.summaryDigest blob sm.span
  let si := Sui.SigInfo.parse blob idx.sig
  let sigBytes := blob.extract si.signature (si.signature + 48)
  let mut txs : Array String := Array.emptyWithCapacity idx.txs.size
  for i in [0:idx.txs.size] do
    let d := Sui.transactionDigest blob idx.txs[i]!.data
    txs := txs.push (Json.quote (Base58.encode d))
  let mut out := "{\"epoch\":" ++ Json.quote (toString sm.epoch) ++
    ",\"sequenceNumber\":" ++ Json.quote (toString sm.sequenceNumber) ++
    ",\"digest\":" ++ Json.quote (Base58.encode sumDig) ++
    ",\"networkTotalTransactions\":" ++ Json.quote (toString sm.networkTotalTransactions)
  if sm.hasPrevious then
    let prev := blob.extract sm.previousDigest (sm.previousDigest + 32)
    out := out ++ ",\"previousDigest\":" ++ Json.quote (Base58.encode prev)
  out := out ++ ",\"epochRollingGasCostSummary\":" ++
    gasSummaryToJson sm.computationCost sm.storageCost sm.storageRebate sm.nonRefundableStorageFee ++
    ",\"timestampMs\":" ++ Json.quote (toString sm.timestampMs) ++
    ",\"transactions\":" ++ joinJsonArray txs ++
    ",\"checkpointCommitments\":[]" ++
    ",\"validatorSignature\":" ++ Json.quote (Base64.encode sigBytes) ++ "}"
  return out

private def formatEffectsJson (pe : ParsedEffects) : String := Id.run do
  let statusStr :=
    if pe.success then "{\"status\":\"success\"}"
    else "{\"status\":\"failure\",\"error\":" ++ Json.quote s!"ExecutionError({pe.errorTag})" ++ "}"
  let mut deps : Array String := Array.emptyWithCapacity pe.dependencies.size
  for i in [0:pe.dependencies.size] do
    deps := deps.push (Json.quote (Base58.encode pe.dependencies[i]!))
  let mut created : Array String := #[]
  let mut mutated : Array String := #[]
  let mut deleted : Array String := #[]
  for i in [0:pe.changedObjects.size] do
    let ch := pe.changedObjects[i]!
    let ver := match ch.outputVersion with | some v => v | none => pe.lamportVersion
    let dig := match ch.outputDigest with | some d => Base58.encode d | none => ""
    let refJson := "{\"objectId\":" ++ Json.quote (formatAddr ch.id) ++
      ",\"version\":" ++ toString ver ++ ",\"digest\":" ++ Json.quote dig ++ "}"
    if ch.outputState == 2 || ch.outputState == 3 then
      let ownJson := match ch.outputOwner with | some o => ownerToJson o | none => "\"Immutable\""
      let item := "{\"owner\":" ++ ownJson ++ ",\"reference\":" ++ refJson ++ "}"
      if ch.idOp == 2 then created := created.push item
      else mutated := mutated.push item
    else if ch.outputState == 1 && ch.idOp == 3 then
      deleted := deleted.push refJson
  let mut out := "{\"messageVersion\":\"v1\",\"status\":" ++ statusStr ++
    ",\"executedEpoch\":" ++ Json.quote (toString pe.executedEpoch) ++
    ",\"gasUsed\":" ++ gasSummaryToJson pe.gasUsed.computationCost pe.gasUsed.storageCost
      pe.gasUsed.storageRebate pe.gasUsed.nonRefundableStorageFee ++
    ",\"transactionDigest\":" ++ Json.quote (Base58.encode pe.txDigest)
  if created.size > 0 then out := out ++ ",\"created\":" ++ joinJsonArray created
  if mutated.size > 0 then out := out ++ ",\"mutated\":" ++ joinJsonArray mutated
  if deleted.size > 0 then out := out ++ ",\"deleted\":" ++ joinJsonArray deleted
  match pe.eventsDigest with
  | some ed => out := out ++ ",\"eventsDigest\":" ++ Json.quote (Base58.encode ed)
  | none => pure ()
  out := out ++ ",\"dependencies\":" ++ joinJsonArray deps ++ "}"
  return out

private def formatEventsJson (evRawOpt : Option ByteArray) (txDig : ByteArray) : String := Id.run do
  match evRawOpt with
  | none => return "[]"
  | some evRaw =>
    let evs := parseEvents evRaw
    let mut items : Array String := Array.emptyWithCapacity evs.size
    for i in [0:evs.size] do
      let e := evs[i]!
      let tyStr := (formatStructTagAt e.structTagBcs 0 false).1
      let item := "{\"id\":{\"txDigest\":" ++ Json.quote (Base58.encode txDig) ++
        ",\"eventSeq\":" ++ Json.quote (toString i) ++ "}" ++
        ",\"packageId\":" ++ Json.quote (formatAddr e.packageId) ++
        ",\"transactionModule\":" ++ Json.quote e.moduleName ++
        ",\"sender\":" ++ Json.quote (formatAddr e.sender) ++
        ",\"type\":" ++ Json.quote tyStr ++
        ",\"bcs\":" ++ Json.quote (Base58.encode e.contents) ++ "}"
      items := items.push item
    return joinJsonArray items

private def formatBalanceChangesJson (inObjs outObjs : Array ByteArray) : String := Id.run do
  let deltas := deriveBalanceChanges inObjs outObjs
  let mut items : Array String := Array.emptyWithCapacity deltas.size
  for i in [0:deltas.size] do
    let d := deltas[i]!
    items := items.push ("{\"owner\":{\"AddressOwner\":" ++ Json.quote (formatAddr d.address) ++
      "},\"coinType\":" ++ Json.quote d.coinTypeShort ++
      ",\"amount\":" ++ Json.quote d.amountString ++ "}")
  return joinJsonArray items

private def formatObjectChangesJson (pe : ParsedEffects) (outObjs : Array ByteArray) : String := Id.run do
  let mut items : Array String := #[]
  for i in [0:pe.changedObjects.size] do
    let ch := pe.changedObjects[i]!
    if ch.outputState == 2 then
      let kind := if ch.idOp == 2 then "created" else "mutated"
      let mut tyStr := ""
      for j in [0:outObjs.size] do
        match Sui.Exec.ObjectView.parse outObjs[j]! with
        | some v =>
          if v.id == ch.id then
            tyStr := formatObjectType v false
            break
        | none => pure ()
      let ver := match ch.outputVersion with | some v => v | none => pe.lamportVersion
      let dig := match ch.outputDigest with | some d => Base58.encode d | none => ""
      let ownJson := match ch.outputOwner with | some o => ownerToJson o | none => "\"Immutable\""
      items := items.push ("{\"type\":" ++ Json.quote kind ++
        ",\"owner\":" ++ ownJson ++
        ",\"objectType\":" ++ Json.quote tyStr ++
        ",\"objectId\":" ++ Json.quote (formatAddr ch.id) ++
        ",\"version\":" ++ Json.quote (toString ver) ++
        ",\"digest\":" ++ Json.quote dig ++ "}")
    else if ch.outputState == 3 then
      let ver := match ch.outputVersion with | some v => v | none => pe.lamportVersion
      let dig := match ch.outputDigest with | some d => Base58.encode d | none => ""
      items := items.push ("{\"type\":\"published\",\"packageId\":" ++ Json.quote (formatAddr ch.id) ++
        ",\"version\":" ++ Json.quote (toString ver) ++ ",\"digest\":" ++ Json.quote dig ++ "}")
    else if ch.outputState == 1 && ch.idOp == 3 then
      let ver := match ch.outputVersion with | some v => v | none => pe.lamportVersion
      items := items.push ("{\"type\":\"deleted\",\"objectId\":" ++ Json.quote (formatAddr ch.id) ++
        ",\"version\":" ++ Json.quote (toString ver) ++ "}")
  return joinJsonArray items

private def formatTxDataJson (txDataRaw : ByteArray) : String := Id.run do
  match Sui.Exec.parseTxData txDataRaw with
  | none => return "{\"messageVersion\":\"v1\",\"transaction\":{\"kind\":\"Unknown\"},\"sender\":\"\",\"gasData\":{\"payment\":[],\"owner\":\"\",\"price\":\"0\",\"budget\":\"0\"}}"
  | some td =>
    let kindName :=
      match td.kind with
      | .programmable _ => "ProgrammableTransaction"
      | .changeEpoch _ => "ChangeEpoch"
      | .genesis _ => "Genesis"
      | .ccpV1 _ _ _ => "ConsensusCommitPrologue"
      | .ccpV2 _ _ _ _ => "ConsensusCommitPrologueV2"
      | .ccpV3 _ _ _ _ _ => "ConsensusCommitPrologueV3"
      | .ccpV4 _ _ _ _ _ _ => "ConsensusCommitPrologueV4"
      | .authenticatorStateUpdate _ _ _ _ => "AuthenticatorStateUpdate"
      | .endOfEpoch _ => "EndOfEpochTransaction"
      | .randomnessStateUpdate _ _ _ _ => "RandomnessStateUpdate"
      | .programmableSystem _ => "ProgrammableSystemTransaction"
    let mut pays : Array String := Array.emptyWithCapacity td.gasData.payment.size
    for i in [0:td.gasData.payment.size] do
      let p := td.gasData.payment[i]!
      pays := pays.push ("{\"objectId\":" ++ Json.quote (formatAddr p.id) ++
        ",\"version\":" ++ toString p.version ++
        ",\"digest\":" ++ Json.quote (Base58.encode p.digest) ++ "}")
    return "{\"messageVersion\":\"v1\",\"transaction\":{\"kind\":" ++ Json.quote kindName ++ "}" ++
      ",\"sender\":" ++ Json.quote (formatAddr td.sender) ++
      ",\"gasData\":{\"payment\":" ++ joinJsonArray pays ++
      ",\"owner\":" ++ Json.quote (formatAddr td.gasData.owner) ++
      ",\"price\":" ++ Json.quote (toString td.gasData.price) ++
      ",\"budget\":" ++ Json.quote (toString td.gasData.budget) ++ "}}"

-- ============================================================================
-- JSON-RPC 2.0 Dispatch (`POST /`)
-- ============================================================================

private def rpcOk (idRaw resultJson : String) : String :=
  "{\"jsonrpc\":\"2.0\",\"result\":" ++ resultJson ++ ",\"id\":" ++ idRaw ++ "}"

private def rpcErr (idRaw : String) (code : String) (msg : String) : String :=
  "{\"jsonrpc\":\"2.0\",\"error\":{\"code\":" ++ code ++ ",\"message\":" ++ Json.quote msg ++ "},\"id\":" ++ idRaw ++ "}"

private def openRpcDiscoverJson : String :=
  "{\"openrpc\":\"1.2.6\",\"info\":{\"title\":\"Sui JSON-RPC (leansui)\",\"version\":\"0.3.0\"},\"methods\":[" ++
  "{\"name\":\"sui_getChainIdentifier\"}," ++
  "{\"name\":\"sui_getLatestCheckpointSequenceNumber\"}," ++
  "{\"name\":\"sui_getTotalTransactionNumbers\"}," ++
  "{\"name\":\"sui_getCheckpoint\"}," ++
  "{\"name\":\"sui_getCheckpoints\"}," ++
  "{\"name\":\"sui_getObject\"}," ++
  "{\"name\":\"sui_multiGetObjects\"}," ++
  "{\"name\":\"sui_getTransactionBlock\"}," ++
  "{\"name\":\"suix_getReferenceGasPrice\"}," ++
  "{\"name\":\"suix_getBalance\"}," ++
  "{\"name\":\"suix_getAllBalances\"}," ++
  "{\"name\":\"suix_getCoins\"}," ++
  "{\"name\":\"suix_getOwnedObjects\"}," ++
  "{\"name\":\"sui_dryRunTransactionBlock\"}," ++
  "{\"name\":\"rpc.discover\"}]}"

private def queryOwnerCoins (srv : RpcServer) (owner : ByteArray) (coinTypeFilter : Option String) : Array OwnedMeta := Id.run do
  let normFilter := match coinTypeFilter with
    | some f => some (normalizeTypeString f true)
    | none => none
  let mut out : Array OwnedMeta := #[]
  for i in [0:srv.owned.entries.size] do
    let e := srv.owned.entries[i]!
    if e.alive && e.isCoin && Fast.sameAt e.owner 0 owner 0 32 then
      match normFilter with
      | none => out := out.push e
      | some nf =>
        if e.coinInnerCanon == nf then
          out := out.push e
  return out

structure AggBalance where
  coinTypeCanon : String
  coinTypeShort : String
  coinCount : Nat
  totalBalance : UInt64
  deriving Inhabited

private def aggregateOwnerBalances (srv : RpcServer) (owner : ByteArray) : Array AggBalance := Id.run do
  let mut acc : Array AggBalance := #[]
  for i in [0:srv.owned.entries.size] do
    let e := srv.owned.entries[i]!
    if e.alive && e.isCoin && Fast.sameAt e.owner 0 owner 0 32 then
      let mut found := false
      for j in [0:acc.size] do
        let cur := acc[j]!
        if cur.coinTypeCanon == e.coinInnerCanon then
          acc := acc.set! j { cur with coinCount := cur.coinCount + 1, totalBalance := cur.totalBalance + e.coinBalance }
          found := true
          break
      if !found then
        acc := acc.push ⟨e.coinInnerCanon, e.coinInnerShort, 1, e.coinBalance⟩
  return acc

private def dispatchOneJsonRpc (srv : RpcServer) (b : ByteArray) (reqSp : JsonSpan) : IO String := do
  if jsonKind b reqSp != 123 then
    return rpcErr "null" "-32600" "Invalid Request"
  let idRaw := match jsonObjField b reqSp "id" with
    | some isp => jsonRaw b isp
    | none => "null"
  let method := match jsonObjField b reqSp "method" with
    | some msp => match jsonAsString b msp with | some m => m | none => ""
    | none => ""
  if method == "" then
    return rpcErr idRaw "-32600" "Invalid Request: missing method"
  let params : Array JsonSpan :=
    match jsonObjField b reqSp "params" with
    | some psp =>
      if jsonKind b psp == 91 then jsonArrayElems b psp
      else #[]
    | none => #[]

  if method == "sui_getChainIdentifier" then
    return rpcOk idRaw (Json.quote srv.chainIdHex)

  else if method == "sui_getLatestCheckpointSequenceNumber" then
    return rpcOk idRaw (Json.quote (toString srv.latestSeq))

  else if method == "sui_getTotalTransactionNumbers" then
    return rpcOk idRaw (Json.quote (toString srv.totalNetworkTxs))

  else if method == "suix_getReferenceGasPrice" then
    return rpcOk idRaw (Json.quote (toString srv.referenceGasPrice))

  else if method == "rpc.discover" then
    return rpcOk idRaw openRpcDiscoverJson

  else if method == "sui_getCheckpoint" then
    if params.size < 1 then
      return rpcErr idRaw "-32602" "missing checkpoint id parameter"
    let p0 := params[0]!
    let seqOpt : Option UInt64 :=
      match jsonAsU64 b p0 with
      | some n => some n
      | none =>
        match jsonAsString b p0 with
        | some s =>
          match parseDigest32 s with
          | some dig => srv.cpDigests.find dig
          | none => none
        | none => none
    match seqOpt with
    | none => return rpcErr idRaw "-32602" "invalid or unknown checkpoint id"
    | some seq =>
      match (← Sui.Store.getCheckpoint srv.store seq) with
      | none => return rpcErr idRaw "-32000" s!"Checkpoint {seq} not found"
      | some blob =>
        let ix := Sui.index blob
        if ix.err != 0 then return rpcErr idRaw "-32000" "corrupt checkpoint blob"
        let sm := Sui.Summary.parse blob ix.idx.summary
        return rpcOk idRaw (formatCheckpointJson blob ix.idx sm)

  else if method == "sui_getCheckpoints" then
    let cursorOpt : Option UInt64 :=
      if params.size >= 1 && !jsonIsNull b params[0]! then jsonAsU64 b params[0]! else none
    let limit : Nat :=
      if params.size >= 2 && !jsonIsNull b params[1]! then
        match jsonAsU64 b params[1]! with
        | some n => min (max n.toNat 1) 100
        | none => 50
      else 50
    let desc : Bool :=
      if params.size >= 3 && !jsonIsNull b params[2]! then
        match jsonAsBool b params[2]! with | some x => x | none => false
      else false
    let mut seqs : Array UInt64 := #[]
    if !desc then
      for i in [0:srv.cpSeqs.size] do
        let s := srv.cpSeqs[i]!
        let keep := match cursorOpt with | none => true | some c => s > c
        if keep then seqs := seqs.push s
    else
      let n := srv.cpSeqs.size
      for i in [0:n] do
        let s := srv.cpSeqs[n - 1 - i]!
        let keep := match cursorOpt with | none => true | some c => s < c
        if keep then seqs := seqs.push s
    let hasNext := seqs.size > limit
    let takeN := min seqs.size limit
    let mut items : Array String := Array.emptyWithCapacity takeN
    let mut lastSeq : UInt64 := 0
    for i in [0:takeN] do
      let s := seqs[i]!
      lastSeq := s
      match (← Sui.Store.getCheckpoint srv.store s) with
      | some blob =>
        let ix := Sui.index blob
        if ix.err == 0 then
          let sm := Sui.Summary.parse blob ix.idx.summary
          items := items.push (formatCheckpointJson blob ix.idx sm)
      | none => pure ()
    let nextCur := if takeN > 0 then Json.quote (toString lastSeq) else "null"
    return rpcOk idRaw ("{\"data\":" ++ joinJsonArray items ++
      ",\"nextCursor\":" ++ nextCur ++
      ",\"hasNextPage\":" ++ (if hasNext then "true" else "false") ++ "}")

  else if method == "sui_getObject" then
    if params.size < 1 then
      return rpcErr idRaw "-32602" "missing objectId parameter"
    let idStr := match jsonAsString b params[0]! with | some s => s | none => ""
    match parseAddress idStr with
    | none => return rpcErr idRaw "-32602" s!"invalid objectId: {idStr}"
    | some id =>
      let opts := parseObjectOptions b (if params.size >= 2 then some params[1]! else none)
      match (← Sui.Store.getObject srv.store id) with
      | none =>
        return rpcOk idRaw ("{\"error\":{\"code\":\"notExists\",\"object_id\":" ++ Json.quote (formatAddr id) ++ "}}")
      | some raw =>
        match Sui.Exec.ObjectView.parse raw with
        | none => return rpcErr idRaw "-32000" "failed to decode stored object"
        | some v => return rpcOk idRaw (formatObjectJson v opts)

  else if method == "sui_multiGetObjects" then
    if params.size < 1 || jsonKind b params[0]! != 91 then
      return rpcErr idRaw "-32602" "expected array of objectIds"
    let idElems := jsonArrayElems b params[0]!
    let opts := parseObjectOptions b (if params.size >= 2 then some params[1]! else none)
    let mut items : Array String := Array.emptyWithCapacity idElems.size
    for i in [0:idElems.size] do
      let idStr := match jsonAsString b idElems[i]! with | some s => s | none => ""
      match parseAddress idStr with
      | none =>
        items := items.push ("{\"error\":{\"code\":\"notExists\",\"object_id\":" ++ Json.quote idStr ++ "}}")
      | some id =>
        match (← Sui.Store.getObject srv.store id) with
        | none =>
          items := items.push ("{\"error\":{\"code\":\"notExists\",\"object_id\":" ++ Json.quote (formatAddr id) ++ "}}")
        | some raw =>
          match Sui.Exec.ObjectView.parse raw with
          | some v => items := items.push (formatObjectJson v opts)
          | none => items := items.push ("{\"error\":{\"code\":\"notExists\",\"object_id\":" ++ Json.quote (formatAddr id) ++ "}}")
    return rpcOk idRaw (joinJsonArray items)

  else if method == "sui_getTransactionBlock" then
    if params.size < 1 then
      return rpcErr idRaw "-32602" "missing transaction digest"
    let digStr := match jsonAsString b params[0]! with | some s => s | none => ""
    match parseDigest32 digStr with
    | none => return rpcErr idRaw "-32602" s!"invalid transaction digest: {digStr}"
    | some dig =>
      match srv.txLocs.find dig with
      | none => return rpcErr idRaw "-32000" s!"Could not find the referenced transaction [{digStr}]."
      | some (cpSeq, txIdx) =>
        match (← Sui.Store.getCheckpoint srv.store cpSeq) with
        | none => return rpcErr idRaw "-32000" "checkpoint missing from store"
        | some blob =>
          let ix := Sui.index blob
          if ix.err != 0 || txIdx >= ix.idx.txs.size then
            return rpcErr idRaw "-32000" "corrupt checkpoint"
          let sm := Sui.Summary.parse blob ix.idx.summary
          let tx := ix.idx.txs[txIdx]!
          let txDataRaw := tx.data.bytes blob
          let effRaw := tx.effects.bytes blob
          let evOpt := if tx.hasEvents then some (tx.events.bytes blob) else none
          let sigs := extractTxSigs blob ix.idx txIdx
          let (ins, outs) := extractTxObjects blob ix.idx txIdx
          let optSp := if params.size >= 2 && jsonKind b params[1]! == 123 then some params[1]! else none
          let showInput := match optSp with | some s => optBoolField b s "showInput" | none => false
          let showRawInput := match optSp with | some s => optBoolField b s "showRawInput" | none => false
          let showEffects := match optSp with | some s => optBoolField b s "showEffects" | none => false
          let showRawEffects := match optSp with | some s => optBoolField b s "showRawEffects" | none => false
          let showEvents := match optSp with | some s => optBoolField b s "showEvents" | none => false
          let showObjChg := match optSp with | some s => optBoolField b s "showObjectChanges" | none => false
          let showBalChg := match optSp with | some s => optBoolField b s "showBalanceChanges" | none => false
          let pe := parseEffects effRaw
          let mut body := "\"digest\":" ++ Json.quote (Base58.encode dig) ++
            ",\"checkpoint\":" ++ Json.quote (toString cpSeq) ++
            ",\"timestampMs\":" ++ Json.quote (toString sm.timestampMs)
          if showInput then
            let mut sigArr : Array String := Array.emptyWithCapacity sigs.size
            for s in [0:sigs.size] do
              sigArr := sigArr.push (Json.quote (Base64.encode sigs[s]!))
            body := body ++ ",\"transaction\":{\"data\":" ++ formatTxDataJson txDataRaw ++
              ",\"txSignatures\":" ++ joinJsonArray sigArr ++ "}"
          if showRawInput then
            body := body ++ ",\"rawTransaction\":" ++ Json.quote (Base64.encode (tx.transaction.bytes blob))
          if showEffects then
            body := body ++ ",\"effects\":" ++ formatEffectsJson pe
          if showRawEffects then
            body := body ++ ",\"rawEffects\":" ++ bytesToJsonArray effRaw
          if showEvents then
            body := body ++ ",\"events\":" ++ formatEventsJson evOpt dig
          if showObjChg then
            body := body ++ ",\"objectChanges\":" ++ formatObjectChangesJson pe outs
          if showBalChg then
            body := body ++ ",\"balanceChanges\":" ++ formatBalanceChangesJson ins outs
          return rpcOk idRaw ("{" ++ body ++ "}")

  else if method == "suix_getBalance" then
    if params.size < 1 then
      return rpcErr idRaw "-32602" "missing owner address"
    let ownStr := match jsonAsString b params[0]! with | some s => s | none => ""
    match parseAddress ownStr with
    | none => return rpcErr idRaw "-32602" s!"invalid owner address: {ownStr}"
    | some owner =>
      let ctRaw :=
        if params.size >= 2 && !jsonIsNull b params[1]! then
          match jsonAsString b params[1]! with | some s => s | none => shortSuiType
        else shortSuiType
      let ctShort := normalizeTypeString ctRaw false
      let matching := queryOwnerCoins srv owner (some ctRaw)
      let mut total : UInt64 := 0
      for i in [0:matching.size] do
        total := total + matching[i]!.coinBalance
      return rpcOk idRaw ("{\"coinType\":" ++ Json.quote ctShort ++
        ",\"coinObjectCount\":" ++ toString matching.size ++
        ",\"totalBalance\":" ++ Json.quote (toString total) ++
        ",\"lockedBalance\":{}}")

  else if method == "suix_getAllBalances" then
    if params.size < 1 then
      return rpcErr idRaw "-32602" "missing owner address"
    let ownStr := match jsonAsString b params[0]! with | some s => s | none => ""
    match parseAddress ownStr with
    | none => return rpcErr idRaw "-32602" s!"invalid owner address: {ownStr}"
    | some owner =>
      let aggs := aggregateOwnerBalances srv owner
      let mut items : Array String := Array.emptyWithCapacity aggs.size
      for i in [0:aggs.size] do
        let a := aggs[i]!
        items := items.push ("{\"coinType\":" ++ Json.quote a.coinTypeShort ++
          ",\"coinObjectCount\":" ++ toString a.coinCount ++
          ",\"totalBalance\":" ++ Json.quote (toString a.totalBalance) ++
          ",\"lockedBalance\":{}}")
      return rpcOk idRaw (joinJsonArray items)

  else if method == "suix_getCoins" then
    if params.size < 1 then
      return rpcErr idRaw "-32602" "missing owner address"
    let ownStr := match jsonAsString b params[0]! with | some s => s | none => ""
    match parseAddress ownStr with
    | none => return rpcErr idRaw "-32602" s!"invalid owner address: {ownStr}"
    | some owner =>
      let ctRaw :=
        if params.size >= 2 && !jsonIsNull b params[1]! then
          match jsonAsString b params[1]! with | some s => s | none => shortSuiType
        else shortSuiType
      let cursorAddrOpt : Option ByteArray :=
        if params.size >= 3 && !jsonIsNull b params[2]! then
          match jsonAsString b params[2]! with | some s => parseAddress s | none => none
        else none
      let limit : Nat :=
        if params.size >= 4 && !jsonIsNull b params[3]! then
          match jsonAsU64 b params[3]! with | some n => min (max n.toNat 1) 100 | none => 50
        else 50
      let allCoins := queryOwnerCoins srv owner (some ctRaw)
      let mut startIdx := 0
      match cursorAddrOpt with
      | some cid =>
        for i in [0:allCoins.size] do
          if Fast.sameAt allCoins[i]!.id 0 cid 0 32 then
            startIdx := i + 1
            break
      | none => pure ()
      let rem := if startIdx < allCoins.size then allCoins.size - startIdx else 0
      let takeN := min rem limit
      let hasNext := rem > limit
      let mut items : Array String := Array.emptyWithCapacity takeN
      let mut lastId := ""
      for k in [0:takeN] do
        let c := allCoins[startIdx + k]!
        lastId := formatAddr c.id
        items := items.push ("{\"coinType\":" ++ Json.quote c.coinInnerShort ++
          ",\"coinObjectId\":" ++ Json.quote lastId ++
          ",\"version\":" ++ Json.quote (toString c.version) ++
          ",\"digest\":" ++ Json.quote (Base58.encode c.digest) ++
          ",\"balance\":" ++ Json.quote (toString c.coinBalance) ++
          ",\"previousTransaction\":" ++ Json.quote (Base58.encode c.prevTx) ++ "}")
      let nextCur := if hasNext && lastId != "" then Json.quote lastId else "null"
      return rpcOk idRaw ("{\"data\":" ++ joinJsonArray items ++
        ",\"nextCursor\":" ++ nextCur ++
        ",\"hasNextPage\":" ++ (if hasNext then "true" else "false") ++ "}")

  else if method == "suix_getOwnedObjects" then
    if params.size < 1 then
      return rpcErr idRaw "-32602" "missing owner address"
    let ownStr := match jsonAsString b params[0]! with | some s => s | none => ""
    match parseAddress ownStr with
    | none => return rpcErr idRaw "-32602" s!"invalid owner address: {ownStr}"
    | some owner =>
      let mut opts := defaultObjectOptions
      let mut structFilter : Option String := none
      let mut pkgFilter : Option ByteArray := none
      if params.size >= 2 && !jsonIsNull b params[1]! && jsonKind b params[1]! == 123 then
        opts := parseObjectOptions b (jsonObjField b params[1]! "options")
        match jsonObjField b params[1]! "filter" with
        | some fsp =>
          if jsonKind b fsp == 123 then
            match jsonObjField b fsp "StructType" with
            | some tsp => structFilter := jsonAsString b tsp
            | none => pure ()
            match jsonObjField b fsp "Package" with
            | some psp =>
              match jsonAsString b psp with
              | some ps => pkgFilter := parseAddress ps
              | none => pure ()
            | none => pure ()
        | none => pure ()
      let cursorAddrOpt : Option ByteArray :=
        if params.size >= 3 && !jsonIsNull b params[2]! then
          match jsonAsString b params[2]! with | some s => parseAddress s | none => none
        else none
      let limit : Nat :=
        if params.size >= 4 && !jsonIsNull b params[3]! then
          match jsonAsU64 b params[3]! with | some n => min (max n.toNat 1) 100 | none => 50
        else 50
      let mut matching : Array OwnedMeta := #[]
      for i in [0:srv.owned.entries.size] do
        let e := srv.owned.entries[i]!
        if e.alive && Fast.sameAt e.owner 0 owner 0 32 then
          let okType := match structFilter with
            | none => true
            | some sf => typeMatchesFilter e.typeCanon sf
          let okPkg := match pkgFilter with
            | none => true
            | some pf =>
              let pfx := (formatAddr pf ++ "::").toUTF8
              let eb := e.typeCanon.toUTF8
              eb.size >= pfx.size && Fast.sameAt eb 0 pfx 0 pfx.size
          if okType && okPkg then
            matching := matching.push e
      let mut startIdx := 0
      match cursorAddrOpt with
      | some cid =>
        for i in [0:matching.size] do
          if Fast.sameAt matching[i]!.id 0 cid 0 32 then
            startIdx := i + 1
            break
      | none => pure ()
      let rem := if startIdx < matching.size then matching.size - startIdx else 0
      let takeN := min rem limit
      let hasNext := rem > limit
      let mut items : Array String := Array.emptyWithCapacity takeN
      let mut lastId := ""
      for k in [0:takeN] do
        let e := matching[startIdx + k]!
        lastId := formatAddr e.id
        match (← Sui.Store.getObject srv.store e.id) with
        | some raw =>
          match Sui.Exec.ObjectView.parse raw with
          | some v => items := items.push (formatObjectJson v opts)
          | none => pure ()
        | none => pure ()
      let nextCur := if hasNext && lastId != "" then Json.quote lastId else "null"
      return rpcOk idRaw ("{\"data\":" ++ joinJsonArray items ++
        ",\"nextCursor\":" ++ nextCur ++
        ",\"hasNextPage\":" ++ (if hasNext then "true" else "false") ++ "}")

  else if method == "sui_dryRunTransactionBlock" then
    if params.size < 1 then
      return rpcErr idRaw "-32602" "missing base64 tx_bytes parameter"
    let b64 := match jsonAsString b params[0]! with | some s => s | none => ""
    let txRaw := Base64.decode b64
    if txRaw.size == 0 then
      return rpcErr idRaw "-32602" "invalid base64 tx_bytes"
    let sim ← simulateTxData srv txRaw
    if !sim.ok then
      return rpcErr idRaw "-32000" sim.err
    let pe := parseEffects sim.effectsBcs
    let txDig := Sui.Exec.txDataDigest txRaw
    let resJson := "{\"effects\":" ++ formatEffectsJson pe ++
      ",\"events\":" ++ formatEventsJson sim.eventsBcs txDig ++
      ",\"objectChanges\":" ++ formatObjectChangesJson pe sim.outObjs ++
      ",\"balanceChanges\":" ++ formatBalanceChangesJson sim.inObjs sim.outObjs ++
      ",\"input\":" ++ formatTxDataJson txRaw ++
      ",\"suggestedGasPrice\":" ++ Json.quote (toString sim.suggestedGasPrice) ++ "}"
    return rpcOk idRaw resJson

  else
    return rpcErr idRaw "-32601" s!"Method not found: {method}"

/-- Handles a raw HTTP POST `/` JSON-RPC 2.0 body (single request or JSON array batch). -/
def handleJsonRpc (srv : RpcServer) (body : ByteArray) : IO ByteArray := do
  match jsonParseRoot body with
  | none =>
    return (rpcErr "null" "-32700" "Parse error").toUTF8
  | some root =>
    if jsonKind body root == 91 then
      let elems := jsonArrayElems body root
      if elems.size == 0 then
        return (rpcErr "null" "-32600" "Invalid Request: empty batch").toUTF8
      let mut resps : Array String := Array.emptyWithCapacity elems.size
      for i in [0:elems.size] do
        resps := resps.push (← dispatchOneJsonRpc srv body elems[i]!)
      return (joinJsonArray resps).toUTF8
    else
      let resp ← dispatchOneJsonRpc srv body root
      return resp.toUTF8

-- ============================================================================
-- Sui gRPC v2 Dispatch (`POST /sui.rpc.v2.*`)
-- ============================================================================

structure GrpcOutcome where
  status : Nat
  message : String
  payload : ByteArray
  isSubscribeCheckpoints : Bool
  subscribeMask : Mask
  deriving Inhabited

private def grpcOk (payload : ByteArray) : GrpcOutcome :=
  ⟨grpcStatusOk, "", payload, false, Mask.all⟩

private def grpcErr (code : Nat) (msg : String) : GrpcOutcome :=
  ⟨code, msg, ByteArray.empty, false, Mask.all⟩

def isKnownGrpcService (path : String) : Bool :=
  startsWithStr path "/sui.rpc.v2.LedgerService/" ||
  startsWithStr path "/sui.rpc.v2.StateService/" ||
  startsWithStr path "/sui.rpc.v2.TransactionExecutionService/" ||
  startsWithStr path "/sui.rpc.v2.SubscriptionService/"

private def encodePageTokenNat (idx : Nat) : ByteArray :=
  Fast.push64 (ByteArray.emptyWithCapacity 8) idx.toUInt64

private def decodePageTokenNat (b : ByteArray) : Option Nat :=
  if b.size == 8 then some (Fast.le64 b 0).toNat else none

private def handleGetServiceInfo (srv : RpcServer) : GrpcOutcome :=
  let body :=
    pbString 1 srv.chainIdB58 ++
    pbString 2 srv.chainName ++
    pbVarint 3 srv.latestEpoch ++
    pbVarint 4 srv.latestSeq ++
    (if srv.hasCheckpoint then pbTimestamp 5 srv.latestTimestampMs else ByteArray.empty) ++
    pbVarint 6 srv.lowestSeq ++
    pbVarint 7 srv.lowestSeq ++
    pbString 8 srv.serverName
  grpcOk body

private def handleGetObject (srv : RpcServer) (req : ByteArray) : IO GrpcOutcome := do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut idText : Option String := none
  let mut verOpt : Option UInt64 := none
  let mut maskPaths : Array String := #[]
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        idText := some (String.fromUTF8! (req.extract x.off (x.off + x.len)))
      else if x.number == 2 && x.wire == 0 then
        verOpt := some x.varint
      else if x.number == 3 && x.wire == 2 then
        maskPaths := appendFieldMask maskPaths req x.off x.len
  if r.bad then return grpcErr grpcStatusInternal "failed to decode GetObjectRequest"
  match idText with
  | none => return grpcErr grpcStatusInvalidArgument "missing object_id"
  | some txt =>
    match parseAddress txt with
    | none => return grpcErr grpcStatusInvalidArgument s!"invalid object_id: {txt}"
    | some id =>
      let m := Mask.ofOrDefault maskPaths #["object_id", "version", "digest"]
      let rawOpt ← match verOpt with
        | some v => Sui.Store.getObjectVersion srv.store id v
        | none => Sui.Store.getObject srv.store id
      match rawOpt with
      | none =>
        let msg := match verOpt with
          | some v => s!"Object {formatAddr id} with version {v} not found"
          | none => s!"Object {formatAddr id} not found"
        return grpcErr grpcStatusNotFound msg
      | some raw =>
        match Sui.Exec.ObjectView.parse raw with
        | none => return grpcErr grpcStatusInternal "stored object failed BCS decode"
        | some v => return grpcOk (encodeObjectProto 1 v m)

private def handleBatchGetObjects (srv : RpcServer) (req : ByteArray) : IO GrpcOutcome := do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut subReqs : Array (Option String × Option UInt64) := #[]
  let mut maskPaths : Array String := #[]
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        let mut qr := Protobuf.Reader.over req x.off x.len
        let mut idT : Option String := none
        let mut vOpt : Option UInt64 := none
        while true do
          let (qr2, g) := Protobuf.next req qr
          qr := qr2
          match g with
          | none => break
          | some y =>
            if y.number == 1 && y.wire == 2 then
              idT := some (String.fromUTF8! (req.extract y.off (y.off + y.len)))
            else if y.number == 2 && y.wire == 0 then
              vOpt := some y.varint
        subReqs := subReqs.push (idT, vOpt)
      else if x.number == 2 && x.wire == 2 then
        maskPaths := appendFieldMask maskPaths req x.off x.len
  if r.bad then return grpcErr grpcStatusInternal "failed to decode BatchGetObjectsRequest"
  if subReqs.size > 1000 then
    return grpcErr grpcStatusInvalidArgument "number of batch requests exceed limit of 1000"
  let m := Mask.ofOrDefault maskPaths #["object_id", "version", "digest"]
  let mut out := ByteArray.emptyWithCapacity (subReqs.size * 128)
  for i in [0:subReqs.size] do
    let (idT, vOpt) := subReqs[i]!
    match idT with
    | none => return grpcErr grpcStatusInvalidArgument s!"requests[{i}].object_id missing"
    | some txt =>
      match parseAddress txt with
      | none => return grpcErr grpcStatusInvalidArgument s!"requests[{i}].object_id invalid: {txt}"
      | some id =>
        let rawOpt ← match vOpt with
          | some v => Sui.Store.getObjectVersion srv.store id v
          | none => Sui.Store.getObject srv.store id
        match rawOpt with
        | some raw =>
          match Sui.Exec.ObjectView.parse raw with
          | some v => out := out ++ pbMsg 1 (encodeObjectProto 1 v m)
          | none => out := out ++ pbMsg 1 (pbRpcStatus 2 grpcStatusInternal "corrupt stored object")
        | none =>
          let msg := match vOpt with
            | some v => s!"Object {formatAddr id} with version {v} not found"
            | none => s!"Object {formatAddr id} not found"
          out := out ++ pbMsg 1 (pbRpcStatus 2 grpcStatusNotFound msg)
  return grpcOk out

private def renderStoredTxProto (srv : RpcServer) (dig : ByteArray) (m : Mask) : IO (Option ByteArray) := do
  match srv.txLocs.find dig with
  | none => return none
  | some (cpSeq, txIdx) =>
    match (← Sui.Store.getCheckpoint srv.store cpSeq) with
    | none => return none
    | some blob =>
      let ix := Sui.index blob
      if ix.err != 0 || txIdx >= ix.idx.txs.size then return none
      let sm := Sui.Summary.parse blob ix.idx.summary
      let tx := ix.idx.txs[txIdx]!
      let txDataRaw := tx.data.bytes blob
      let effRaw := tx.effects.bytes blob
      let evOpt := if tx.hasEvents then some (tx.events.bytes blob) else none
      let sigs := extractTxSigs blob ix.idx txIdx
      let (ins, outs) := extractTxObjects blob ix.idx txIdx
      return some (encodeExecutedTxBody txDataRaw sigs effRaw evOpt ins outs true cpSeq sm.timestampMs m)

private def handleGetTransaction (srv : RpcServer) (req : ByteArray) : IO GrpcOutcome := do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut digText : Option String := none
  let mut maskPaths : Array String := #[]
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        digText := some (String.fromUTF8! (req.extract x.off (x.off + x.len)))
      else if x.number == 2 && x.wire == 2 then
        maskPaths := appendFieldMask maskPaths req x.off x.len
  if r.bad then return grpcErr grpcStatusInternal "failed to decode GetTransactionRequest"
  match digText with
  | none => return grpcErr grpcStatusInvalidArgument "missing digest"
  | some txt =>
    match parseDigest32 txt with
    | none => return grpcErr grpcStatusInvalidArgument s!"invalid digest: {txt}"
    | some dig =>
      let m := Mask.ofOrDefault maskPaths #["digest"]
      match (← renderStoredTxProto srv dig m) with
      | none => return grpcErr grpcStatusNotFound s!"Transaction {Base58.encode dig} not found"
      | some txBody => return grpcOk (pbMsg 1 txBody)

private def handleBatchGetTransactions (srv : RpcServer) (req : ByteArray) : IO GrpcOutcome := do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut digests : Array String := #[]
  let mut maskPaths : Array String := #[]
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        digests := digests.push (String.fromUTF8! (req.extract x.off (x.off + x.len)))
      else if x.number == 2 && x.wire == 2 then
        maskPaths := appendFieldMask maskPaths req x.off x.len
  if r.bad then return grpcErr grpcStatusInternal "failed to decode BatchGetTransactionsRequest"
  if digests.size > 200 then
    return grpcErr grpcStatusInvalidArgument "number of batch requests exceed limit of 200"
  let m := Mask.ofOrDefault maskPaths #["digest"]
  let mut out := ByteArray.emptyWithCapacity (digests.size * 128)
  for i in [0:digests.size] do
    let txt := digests[i]!
    match parseDigest32 txt with
    | none =>
      out := out ++ pbMsg 1 (pbRpcStatus 2 grpcStatusInvalidArgument s!"invalid digest: {txt}")
    | some dig =>
      match (← renderStoredTxProto srv dig m) with
      | some txBody => out := out ++ pbMsg 1 (pbMsg 1 txBody)
      | none => out := out ++ pbMsg 1 (pbRpcStatus 2 grpcStatusNotFound s!"Transaction {Base58.encode dig} not found")
  return grpcOk out

private def handleGetCheckpoint (srv : RpcServer) (req : ByteArray) : IO GrpcOutcome := do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut seqOpt : Option UInt64 := none
  let mut digOpt : Option String := none
  let mut maskPaths : Array String := #[]
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 0 then
        seqOpt := some x.varint
        digOpt := none
      else if x.number == 2 && x.wire == 2 then
        digOpt := some (String.fromUTF8! (req.extract x.off (x.off + x.len)))
        seqOpt := none
      else if x.number == 3 && x.wire == 2 then
        maskPaths := appendFieldMask maskPaths req x.off x.len
  if r.bad then return grpcErr grpcStatusInternal "failed to decode GetCheckpointRequest"
  let m := Mask.ofOrDefault maskPaths #["sequence_number", "digest"]
  let wantSeqOpt : Option UInt64 :=
    match digOpt with
    | some txt =>
      match parseDigest32 txt with
      | some dg => srv.cpDigests.find dg
      | none => none
    | none =>
      match seqOpt with
      | some s => some s
      | none => if srv.hasCheckpoint then some srv.latestSeq else none
  match digOpt with
  | some txt =>
    if (parseDigest32 txt).isNone then
      return grpcErr grpcStatusInvalidArgument s!"invalid digest: {txt}"
  | none => pure ()
  match wantSeqOpt with
  | none => return grpcErr grpcStatusNotFound "Checkpoint not found"
  | some seq =>
    match (← Sui.Store.getCheckpoint srv.store seq) with
    | none => return grpcErr grpcStatusNotFound s!"Checkpoint {seq} not found"
    | some blob =>
      let ix := Sui.index blob
      if ix.err != 0 then return grpcErr grpcStatusInternal "corrupt checkpoint in store"
      let sm := Sui.Summary.parse blob ix.idx.summary
      return grpcOk (pbMsg 1 (encodeCheckpointBody blob ix.idx sm m))

private def handleGetEpoch (srv : RpcServer) (req : ByteArray) : GrpcOutcome := Id.run do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut reqEpoch : Option UInt64 := none
  let mut maskPaths : Array String := #[]
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 0 then
        reqEpoch := some x.varint
      else if x.number == 2 && x.wire == 2 then
        maskPaths := appendFieldMask maskPaths req x.off x.len
  if r.bad then return grpcErr grpcStatusInternal "failed to decode GetEpochRequest"
  let m := Mask.ofOrDefault maskPaths
    #["epoch", "first_checkpoint", "last_checkpoint", "start", "end", "reference_gas_price", "protocol_config.protocol_version"]
  let wantEp := match reqEpoch with | some e => e | none => srv.latestEpoch
  let mut foundOpt : Option EpochMeta := none
  for i in [0:srv.epochs.size] do
    if srv.epochs[i]!.epoch == wantEp then
      foundOpt := some srv.epochs[i]!
      break
  match foundOpt with
  | some _ => pure ()
  | none =>
    if wantEp == srv.latestEpoch && srv.hasCheckpoint then
      foundOpt := some ⟨srv.latestEpoch, srv.lowestSeq, false, 0, srv.latestTimestampMs, false, 0,
        srv.referenceGasPrice, srv.protocolVersion.toUInt64⟩
    else
      return grpcErr grpcStatusNotFound s!"Epoch {wantEp} not found"
  match foundOpt with
  | none => return grpcErr grpcStatusNotFound s!"Epoch {wantEp} not found"
  | some em =>
    let mut body := ByteArray.empty
    if m.wants "epoch" then body := body ++ pbVarint 1 em.epoch
    if m.wants "first_checkpoint" then body := body ++ pbVarint 4 em.firstCheckpoint
    if m.wants "last_checkpoint" && em.hasLast then body := body ++ pbVarint 5 em.lastCheckpoint
    if m.wants "start" then body := body ++ pbTimestamp 6 em.startMs
    if m.wants "end" && em.hasEnd then body := body ++ pbTimestamp 7 em.endMs
    if m.wants "reference_gas_price" then body := body ++ pbVarint 8 em.rgp
    let pcm := m.sub "protocol_config"
    if !pcm.isEmpty then
      let pcBody := if pcm.wants "protocol_version" then pbVarint 1 em.protocolVersion else ByteArray.empty
      body := body ++ pbMsg 9 pcBody
    return grpcOk (pbMsg 1 body)

private def handleListOwnedObjects (srv : RpcServer) (req : ByteArray) : IO GrpcOutcome := do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut ownerText : Option String := none
  let mut pageSize : Nat := 50
  let mut tokenOpt : Option ByteArray := none
  let mut maskPaths : Array String := #[]
  let mut objTypeFilter : Option String := none
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        ownerText := some (String.fromUTF8! (req.extract x.off (x.off + x.len)))
      else if x.number == 2 && x.wire == 0 then
        pageSize := min (max x.varint.toNat 1) 1000
      else if x.number == 3 && x.wire == 2 then
        tokenOpt := some (req.extract x.off (x.off + x.len))
      else if x.number == 4 && x.wire == 2 then
        maskPaths := appendFieldMask maskPaths req x.off x.len
      else if x.number == 5 && x.wire == 2 then
        objTypeFilter := some (String.fromUTF8! (req.extract x.off (x.off + x.len)))
  if r.bad then return grpcErr grpcStatusInternal "failed to decode ListOwnedObjectsRequest"
  match ownerText with
  | none => return grpcErr grpcStatusInvalidArgument "missing owner"
  | some txt =>
    match parseAddress txt with
    | none => return grpcErr grpcStatusInvalidArgument s!"invalid owner: {txt}"
    | some owner =>
      let startIdx := match tokenOpt with
        | none => 0
        | some tb =>
          match decodePageTokenNat tb with
          | some n => n
          | none => 0
      let m := Mask.ofOrDefault maskPaths #["object_id", "version", "object_type"]
      let mut matching : Array OwnedMeta := #[]
      for i in [0:srv.owned.entries.size] do
        let e := srv.owned.entries[i]!
        if e.alive && Fast.sameAt e.owner 0 owner 0 32 then
          let okT := match objTypeFilter with
            | none => true
            | some f => typeMatchesFilter e.typeCanon f
          if okT then matching := matching.push e
      let rem := if startIdx < matching.size then matching.size - startIdx else 0
      let takeN := min rem pageSize
      let mut out := ByteArray.emptyWithCapacity (takeN * 128)
      for k in [0:takeN] do
        let e := matching[startIdx + k]!
        match (← Sui.Store.getObject srv.store e.id) with
        | some raw =>
          match Sui.Exec.ObjectView.parse raw with
          | some v => out := out ++ encodeObjectProto 1 v m
          | none => pure ()
        | none => pure ()
      if rem > pageSize then
        out := out ++ pbBytes 2 (encodePageTokenNat (startIdx + takeN))
      return grpcOk out

private def handleGetBalance (srv : RpcServer) (req : ByteArray) : GrpcOutcome := Id.run do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut ownerText : Option String := none
  let mut typeText : Option String := none
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        ownerText := some (String.fromUTF8! (req.extract x.off (x.off + x.len)))
      else if x.number == 2 && x.wire == 2 then
        typeText := some (String.fromUTF8! (req.extract x.off (x.off + x.len)))
  if r.bad then return grpcErr grpcStatusInternal "failed to decode GetBalanceRequest"
  match ownerText, typeText with
  | none, _ => return grpcErr grpcStatusInvalidArgument "missing owner"
  | _, none => return grpcErr grpcStatusInvalidArgument "missing coin_type"
  | some otxt, some ctxt =>
    match parseAddress otxt with
    | none => return grpcErr grpcStatusInvalidArgument s!"invalid owner: {otxt}"
    | some owner =>
      let canon := normalizeTypeString ctxt true
      let coins := queryOwnerCoins srv owner (some canon)
      let mut sum : UInt64 := 0
      for i in [0:coins.size] do
        sum := sum + coins[i]!.coinBalance
      return grpcOk (encodeBalanceProto 1 canon sum 0)

private def handleListBalances (srv : RpcServer) (req : ByteArray) : GrpcOutcome := Id.run do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut ownerText : Option String := none
  let mut pageSize : Nat := 50
  let mut tokenOpt : Option ByteArray := none
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        ownerText := some (String.fromUTF8! (req.extract x.off (x.off + x.len)))
      else if x.number == 2 && x.wire == 0 then
        pageSize := min (max x.varint.toNat 1) 1000
      else if x.number == 3 && x.wire == 2 then
        tokenOpt := some (req.extract x.off (x.off + x.len))
  if r.bad then return grpcErr grpcStatusInternal "failed to decode ListBalancesRequest"
  match ownerText with
  | none => return grpcErr grpcStatusInvalidArgument "missing owner"
  | some otxt =>
    match parseAddress otxt with
    | none => return grpcErr grpcStatusInvalidArgument s!"invalid owner: {otxt}"
    | some owner =>
      let startIdx := match tokenOpt with
        | none => 0
        | some tb => match decodePageTokenNat tb with | some n => n | none => 0
      let aggs := aggregateOwnerBalances srv owner
      let rem := if startIdx < aggs.size then aggs.size - startIdx else 0
      let takeN := min rem pageSize
      let mut out := ByteArray.emptyWithCapacity (takeN * 96)
      for k in [0:takeN] do
        let a := aggs[startIdx + k]!
        out := out ++ encodeBalanceProto 1 a.coinTypeCanon a.totalBalance 0
      if rem > pageSize then
        out := out ++ pbBytes 2 (encodePageTokenNat (startIdx + takeN))
      return grpcOk out

private def handleGetCoinInfo (srv : RpcServer) (req : ByteArray) : GrpcOutcome := Id.run do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut typeText := ""
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        typeText := String.fromUTF8! (req.extract x.off (x.off + x.len))
  if r.bad then return grpcErr grpcStatusInternal "failed to decode GetCoinInfoRequest"
  if typeText == "" then return grpcErr grpcStatusInvalidArgument "missing coin_type"
  let canon := normalizeTypeString typeText true
  for i in [0:srv.coins.size] do
    let c := srv.coins[i]!
    if c.coinTypeCanon == canon then
      let mut out := pbString 1 c.coinTypeCanon
      if c.hasMeta then
        let mb :=
          pbString 1 (formatAddr c.metaId) ++
          pbVarint 2 c.decimals.toUInt64 ++
          pbString 3 c.name ++
          pbString 4 c.symbol ++
          pbString 5 c.description ++
          (if c.iconUrl != "" then pbString 6 c.iconUrl else ByteArray.empty)
        out := out ++ pbMsg 2 mb
      if c.hasTreasury then
        let tb :=
          pbString 1 (formatAddr c.treasuryId) ++
          pbVarint 2 c.totalSupply ++
          pbVarint 3 c.supplyState
        out := out ++ pbMsg 3 tb
      return grpcOk out
  return grpcErr grpcStatusNotFound s!"Coin type {canon} not found"

private def handleSimulateTransaction (srv : RpcServer) (req : ByteArray) : IO GrpcOutcome := do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut txMsgOpt : Option (Nat × Nat) := none
  let mut maskPaths : Array String := #[]
  let mut maskPresent := false
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        txMsgOpt := some (x.off, x.len)
      else if x.number == 2 && x.wire == 2 then
        maskPresent := true
        maskPaths := appendFieldMask maskPaths req x.off x.len
  if r.bad then return grpcErr grpcStatusInternal "failed to decode SimulateTransactionRequest"
  match txMsgOpt with
  | none => return grpcErr grpcStatusInvalidArgument "missing transaction"
  | some (txOff, txLen) =>
    -- Extract Transaction.bcs.value (field 1 -> field 2)
    let mut tr := Protobuf.Reader.over req txOff txLen
    let mut txBcsOpt : Option ByteArray := none
    while true do
      let (tr2, tf) := Protobuf.next req tr
      tr := tr2
      match tf with
      | none => break
      | some txF =>
        if txF.number == 1 && txF.wire == 2 then
          let mut br := Protobuf.Reader.over req txF.off txF.len
          while true do
            let (br2, bf) := Protobuf.next req br
            br := br2
            match bf with
            | none => break
            | some bcsF =>
              if bcsF.number == 2 && bcsF.wire == 2 then
                txBcsOpt := some (req.extract bcsF.off (bcsF.off + bcsF.len))
    match txBcsOpt with
    | none => return grpcErr grpcStatusInvalidArgument "missing transaction.bcs.value"
    | some txRaw =>
      let m := if maskPresent then ⟨maskPaths⟩ else Mask.all
      let sim ← simulateTxData srv txRaw
      if !sim.ok then
        return grpcErr grpcStatusInvalidArgument sim.err
      let mut out := ByteArray.empty
      let txM := m.sub "transaction"
      if !txM.isEmpty then
        let execBody := encodeExecutedTxBody sim.txDataRaw #[] sim.effectsBcs sim.eventsBcs
          sim.inObjs sim.outObjs false 0 0 txM
        out := out ++ pbMsg 1 execBody
      if m.wants "suggested_gas_price" then
        out := out ++ pbVarint 3 sim.suggestedGasPrice
      return grpcOk out

private def handleSubscribeCheckpointsReq (req : ByteArray) : GrpcOutcome := Id.run do
  let mut r := Protobuf.Reader.over req 0 req.size
  let mut maskPaths : Array String := #[]
  while true do
    let (r2, f) := Protobuf.next req r
    r := r2
    match f with
    | none => break
    | some x =>
      if x.number == 1 && x.wire == 2 then
        maskPaths := appendFieldMask maskPaths req x.off x.len
  if r.bad then return grpcErr grpcStatusInternal "failed to decode SubscribeCheckpointsRequest"
  let m := Mask.ofOrDefault maskPaths #["sequence_number", "digest"]
  return ⟨grpcStatusOk, "", ByteArray.empty, true, m⟩

/-- Dispatches a `sui.rpc.v2.*` gRPC method call with decoded protobuf request bytes. -/
def handleGrpc (srv : RpcServer) (path : String) (reqProto : ByteArray) : IO GrpcOutcome := do
  if path == "/sui.rpc.v2.LedgerService/GetServiceInfo" then
    return handleGetServiceInfo srv
  else if path == "/sui.rpc.v2.LedgerService/GetObject" then
    handleGetObject srv reqProto
  else if path == "/sui.rpc.v2.LedgerService/BatchGetObjects" then
    handleBatchGetObjects srv reqProto
  else if path == "/sui.rpc.v2.LedgerService/GetTransaction" then
    handleGetTransaction srv reqProto
  else if path == "/sui.rpc.v2.LedgerService/BatchGetTransactions" then
    handleBatchGetTransactions srv reqProto
  else if path == "/sui.rpc.v2.LedgerService/GetCheckpoint" then
    handleGetCheckpoint srv reqProto
  else if path == "/sui.rpc.v2.LedgerService/GetEpoch" then
    return handleGetEpoch srv reqProto
  else if path == "/sui.rpc.v2.StateService/ListOwnedObjects" then
    handleListOwnedObjects srv reqProto
  else if path == "/sui.rpc.v2.StateService/GetBalance" then
    return handleGetBalance srv reqProto
  else if path == "/sui.rpc.v2.StateService/ListBalances" then
    return handleListBalances srv reqProto
  else if path == "/sui.rpc.v2.StateService/GetCoinInfo" then
    return handleGetCoinInfo srv reqProto
  else if path == "/sui.rpc.v2.TransactionExecutionService/SimulateTransaction" then
    handleSimulateTransaction srv reqProto
  else if path == "/sui.rpc.v2.SubscriptionService/SubscribeCheckpoints" then
    return handleSubscribeCheckpointsReq reqProto
  else
    return grpcErr grpcStatusUnimplemented s!"unimplemented method: {path}"

/-- Renders a `SubscribeCheckpointsResponse` protobuf message for stored checkpoint `seq`. -/
def renderSubscribeCheckpoint (srv : RpcServer) (seq : UInt64) (m : Mask) : IO (Option ByteArray) := do
  match (← Sui.Store.getCheckpoint srv.store seq) with
  | none => return none
  | some blob =>
    let ix := Sui.index blob
    if ix.err != 0 then return none
    let sm := Sui.Summary.parse blob ix.idx.summary
    if !sm.ok then return none
    return some (encodeSubscribeCheckpointResp blob ix.idx sm m)

-- ============================================================================
-- Health Probe (`GET /health?threshold_seconds=N&max_history_lag_seconds=M`, Sui 1.85.1)
-- ============================================================================

/-- Query parameters for `GET /health` (`sui-rpc-api` PR #28597 / `zui/src/serve/router.zig`). -/
structure HealthQuery where
  thresholdSeconds : Option UInt64
  maxHistoryLagSeconds : Option UInt64
  deriving Inhabited

private def parseQueryU64 (raw : ByteArray) (a b : Nat) : Option UInt64 := Id.run do
  if a >= b || b - a > 19 then return none
  let mut acc : UInt64 := 0
  for i in [a:b] do
    let ch := raw[i]!
    if ch < 48 || ch > 57 then return none
    acc := acc * 10 + (ch - 48).toUInt64
  return some acc

/-- Parses `threshold_seconds` and `max_history_lag_seconds` from an HTTP query string
(without leading `?`). Invalid or non-numeric values are ignored cleanly. -/
def parseHealthQuery (query : String) : HealthQuery := Id.run do
  let raw := query.toUTF8
  let mut thresh : Option UInt64 := none
  let mut maxLag : Option UInt64 := none
  let mut pos : Nat := 0
  for _ in [0:raw.size + 1] do
    if pos >= raw.size then break
    let mut amp := pos
    for _ in [0:raw.size] do
      if amp < raw.size && raw[amp]! != 38 then amp := amp + 1 else break
    let mut eq := pos
    for _ in [0:raw.size] do
      if eq < amp && raw[eq]! != 61 then eq := eq + 1 else break
    if eq < amp then
      let key := String.fromUTF8! (raw.extract pos eq)
      match parseQueryU64 raw (eq + 1) amp with
      | some v =>
        if key == "threshold_seconds" then thresh := some v
        else if key == "max_history_lag_seconds" then maxLag := some v
      | none => ()
    pos := amp + 1
  return ⟨thresh, maxLag⟩

/-- Pure health decision matching `sui-rpc-api` (`GET /health`, PR #28597) and
`zui/src/serve/router.zig::health`:
1. Requires at least one committed checkpoint (`hasCheckpoint = true`).
2. If `q.thresholdSeconds = some t`, requires `nowMs -| tipTsMs <= t * 1000`.
3. Requires live-object index caught up (`indexCaughtUp = true`).
4. If `q.maxHistoryLagSeconds = some maxLag`, requires both live & ledger-history indexes
   ready (`liveReady = true`, `liveTsMs = some lt`, `allTsMs = some at_`), both chain
   timestamps nonzero (`lt > 0 && at_ > 0`), and `lt -| at_ <= maxLag * 1000`. -/
def evalHealth (hasCheckpoint : Bool) (tipTsMs nowMs : UInt64) (indexCaughtUp : Bool)
    (liveReady : Bool) (liveTsMs allTsMs : Option UInt64) (q : HealthQuery) : Bool :=
  if !hasCheckpoint then false
  else
    let threshOk :=
      match q.thresholdSeconds with
      | none => true
      | some t =>
        let ageMs := if nowMs >= tipTsMs then nowMs - tipTsMs else 0
        ageMs <= t * 1000
    if !threshOk || !indexCaughtUp then false
    else
      match q.maxHistoryLagSeconds with
      | none => true
      | some maxLag =>
        if !liveReady then false
        else
          match liveTsMs, allTsMs with
          | some lt, some at_ =>
            if lt == 0 || at_ == 0 then false
            else
              let lagMs := if lt >= at_ then lt - at_ else 0
              lagMs <= maxLag * 1000
          | _, _ => false

/-- Evaluates `GET /health` against a live `RpcServer` state at wall-clock `nowMs`. -/
def checkServerHealth (srv : RpcServer) (nowMs : UInt64) (query : String) : Bool :=
  let q := parseHealthQuery query
  let tsOpt : Option UInt64 := if srv.hasCheckpoint then some srv.latestTimestampMs else none
  evalHealth srv.hasCheckpoint srv.latestTimestampMs nowMs true srv.hasCheckpoint tsOpt tsOpt q

end Sui.RpcServer
