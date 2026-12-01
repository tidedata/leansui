import Fast
import Sys
import Net.IoUring
import Crypto.Blake2b
import Crypto.Crc32c
import Crypto.Ecmh
import Encoding.Bcs
import Sui.Types
import Sui.Checkpoint
import Sui.Digest

/-!
# Persistent Crash-Safe Sui Object & Checkpoint Store

Modeled on `zui`'s storage engine (`src/store/`) and `GlobalStateHasher` (`src/exec/state_hash.zig`):

On-disk directory layout (`Store.open dir`):
- `MANIFEST`: 85-byte atomic binary header (`Sys.writeFileAtomic`) with magic `"LSUI"`,
  version, `hasHead`, `headSeq`, `epoch`, `liveCount`, 32-byte canonical ECMH accumulator,
  committed `objects.log` size, committed `checkpoints.log` size, and trailing CRC-32C.
- `objects.log`: append-only CRC-32C-framed object records (`"OBJ1"` + kind + id + version +
  digest + payloadLen + BCS `Object` bytes + CRC-32C).
- `checkpoints.log`: append-only CRC-32C-framed checkpoint records (`"CPK1"` + seq + epoch +
  blobLen + raw `.chk` blob + CRC-32C).
- `index.bin`: compacted CRC-32C-protected on-disk lookup table (`"LIDX"`) written atomically
  on `Store.flush` / `Store.close` for fast O(N) reopen without rescanning object payloads.

Crash safety:
- Every record in `objects.log` and `checkpoints.log` is framed with a magic number and CRC-32C.
- On `Store.open`, if `MANIFEST` and `index.bin` match the log sizes and pass CRC-32C checks,
  the hash indices load directly from `index.bin`.
- Otherwise (crash before flush, torn/truncated tail, corrupt index, or missing manifest),
  `Store.open` scans both logs record-by-record, stops cleanly at the first truncated or
  CRC-mismatched record, truncates any torn tail atomically, and rebuilds the live table,
  version table, checkpoint table, and ECMH accumulator from the valid log prefix.
-/

namespace Sui.Store

-- ------------------------------------------------------------------ constants & helpers

def manifestMagic : UInt32 := 0x4955534C   -- "LSUI"
def objRecMagic   : UInt32 := 0x314A424F   -- "OBJ1"
def cpRecMagic    : UInt32 := 0x314B5043   -- "CPK1"
def idxMagic      : UInt32 := 0x5844494C   -- "LIDX"
def formatVersion : UInt32 := 1

def recKindPut    : UInt8 := 1
def recKindDelete : UInt8 := 2
def recKindWrap   : UInt8 := 3

def objHdrLen     : Nat := 84  -- 4 magic + 1 kind + 3 pad + 32 id + 8 ver + 32 digest + 4 len
def cpHdrLen      : Nat := 24  -- 4 magic + 8 seq + 8 epoch + 4 len
def manifestLen   : Nat := 85  -- 4 + 4 + 1 + 8 + 8 + 8 + 32 + 8 + 8 + 4

def zero32 : ByteArray := Fast.zeroed 32 32

def wrappedDigest : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for _ in [0:32] do
    b := b.push 88
  return b

/-- BCS of `WrappedObject { id, wrapped_at, digest: OBJECT_DIGEST_WRAPPED }` (73 bytes). -/
def wrappedObjectBytes (id : ByteArray) (version : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 73
  b := b ++ id
  b := Fast.push64 b version
  b := b.push 32
  for _ in [0:32] do
    b := b.push 88
  return b

@[inline] def mix64 (x0 : UInt64) : UInt64 :=
  let x := x0 ^^^ (x0 >>> 30)
  let x := x * 0xbf58476d1ce4e5b9
  let x := x ^^^ (x >>> 27)
  let x := x * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

@[inline] def hashId (id : ByteArray) : UInt64 :=
  mix64 (Fast.le64 id 0 ^^^ Fast.le64 id 8)

@[inline] def hashIdVer (id : ByteArray) (ver : UInt64) : UInt64 :=
  mix64 (Fast.le64 id 0 ^^^ (ver * 0x9e3779b97f4a7c15))

def objectDigestBytes (raw : ByteArray) : ByteArray :=
  Blake2b.hash256 ("Object::".toUTF8 ++ raw)

-- ------------------------------------------------------------------ BCS Object key extraction

structure ObjectKey where
  id : ByteArray
  version : UInt64
  ok : Bool
  deriving Inhabited

/-- Extracts `(id, version)` from BCS `Object` bytes inside `b[off, stop)`. -/
def objectKeySlice (b : ByteArray) (off stop : Nat) : ObjectKey := Id.run do
  if off >= stop || stop > b.size then
    return ⟨zero32, 0, false⟩
  let t := Bcs.tag b (Bcs.enter (Bcs.start off)) 2
  let mut c := Bcs.enter t.cur
  if c.err != 0 then
    return ⟨zero32, 0, false⟩
  if t.val == 0 then
    -- MoveObject { type_: MoveObjectType, has_public_transfer: bool, version: u64, contents: Vec<u8> }
    let k := Bcs.tag b (Bcs.enter (Bcs.enter c)) 6
    c := k.cur
    if k.val == 0 then
      c := Sui.structTag b c
    else if k.val == 3 || k.val == 5 then
      c := Sui.typeTag b c
    c := Bcs.leave (Bcs.leave c)
    c := Bcs.bool b c
    if c.err != 0 || c.pos + 8 > stop then
      return ⟨zero32, 0, false⟩
    let ver := Bcs.u64At b c.pos
    c := Bcs.u64 b c
    let n := Bcs.length b c
    c := n.cur
    if c.err != 0 || n.val < 32 || c.pos + n.val > stop then
      return ⟨zero32, 0, false⟩
    return ⟨b.extract c.pos (c.pos + 32), ver, true⟩
  else
    -- MovePackage { id: ObjectID, version: SequenceNumber, ... }
    if c.pos + 40 > stop then
      return ⟨zero32, 0, false⟩
    let id := b.extract c.pos (c.pos + 32)
    let ver := Bcs.u64At b (c.pos + 32)
    return ⟨id, ver, true⟩

/-- Extracts `(id, version)` from raw BCS `Object` bytes. -/
def objectKey (raw : ByteArray) : ObjectKey :=
  objectKeySlice raw 0 raw.size

/-- Validates the entire BCS `Object` and extracts `(id, version)`. -/
def objectKeyValidated (raw : ByteArray) : ObjectKey :=
  let c := Bcs.finish raw (Sui.object raw (Bcs.start 0))
  if c.err != 0 then ⟨zero32, 0, false⟩
  else objectKeySlice raw 0 raw.size

-- ------------------------------------------------------------------ Hash tables (first-order)

def nextPow2 (n : Nat) : Nat := Id.run do
  let mut p := 16
  while p < n do
    p := p * 2
  return p

structure LiveEntry where
  id : ByteArray
  version : UInt64
  digest : ByteArray
  logOff : UInt64
  payloadLen : UInt32
  alive : Bool
  wrapped : Bool
  deriving Inhabited

structure LiveTable where
  slots : Array Nat       -- 0 = empty, k + 1 = index k in `entries`
  entries : Array LiveEntry
  liveCount : Nat
  deriving Inhabited

def LiveTable.create (cap : Nat) : LiveTable :=
  let c := nextPow2 cap
  ⟨Array.replicate c 0, Array.emptyWithCapacity (c / 2), 0⟩

def LiveTable.findIdx (t : LiveTable) (id : ByteArray) : Option Nat := Id.run do
  let mask := (t.slots.size - 1).toUInt64
  let mut slot := (hashId id &&& mask).toNat
  for _ in [0:t.slots.size] do
    let s := t.slots[slot]!
    if s == 0 then
      return none
    let idx := s - 1
    if Fast.sameAt t.entries[idx]!.id 0 id 0 32 then
      return some idx
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return none

def LiveTable.rehash (t : LiveTable) : LiveTable := Id.run do
  let ⟨oldSlots, entries, liveCount⟩ := t
  let newCap := oldSlots.size * 2
  let mask := (newCap - 1).toUInt64
  let mut slots := Array.replicate newCap 0
  for i in [0:entries.size] do
    let mut slot := (hashId entries[i]!.id &&& mask).toNat
    while slots[slot]! != 0 do
      slot := ((slot.toUInt64 + 1) &&& mask).toNat
    slots := slots.set! slot (i + 1)
  return ⟨slots, entries, liveCount⟩

def LiveTable.upsert (t0 : LiveTable) (e : LiveEntry) : LiveTable := Id.run do
  let t1 := if (t0.entries.size + 1) * 5 >= t0.slots.size * 3 then t0.rehash else t0
  let ⟨slots0, entries0, lc0⟩ := t1
  let nSlots := slots0.size
  let mask := (nSlots - 1).toUInt64
  let mut slot := (hashId e.id &&& mask).toNat
  for _ in [0:nSlots] do
    let s := slots0[slot]!
    if s == 0 then
      let idx := entries0.size
      let entries := entries0.push e
      let slots := slots0.set! slot (idx + 1)
      let lc := if e.alive then lc0 + 1 else lc0
      return ⟨slots, entries, lc⟩
    let idx := s - 1
    if Fast.sameAt entries0[idx]!.id 0 e.id 0 32 then
      let oldAlive := entries0[idx]!.alive
      let lc :=
        if oldAlive && !e.alive then lc0 - 1
        else if !oldAlive && e.alive then lc0 + 1
        else lc0
      let entries := entries0.set! idx e
      return ⟨slots0, entries, lc⟩
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return ⟨slots0, entries0, lc0⟩

structure VersionEntry where
  id : ByteArray
  version : UInt64
  digest : ByteArray
  logOff : UInt64
  payloadLen : UInt32
  deriving Inhabited

structure VersionTable where
  slots : Array Nat
  entries : Array VersionEntry
  deriving Inhabited

def VersionTable.create (cap : Nat) : VersionTable :=
  let c := nextPow2 cap
  ⟨Array.replicate c 0, Array.emptyWithCapacity (c / 2)⟩

def VersionTable.findIdx (t : VersionTable) (id : ByteArray) (ver : UInt64) : Option Nat := Id.run do
  let mask := (t.slots.size - 1).toUInt64
  let mut slot := (hashIdVer id ver &&& mask).toNat
  for _ in [0:t.slots.size] do
    let s := t.slots[slot]!
    if s == 0 then
      return none
    let idx := s - 1
    let e := t.entries[idx]!
    if e.version == ver && Fast.sameAt e.id 0 id 0 32 then
      return some idx
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return none

def VersionTable.rehash (t : VersionTable) : VersionTable := Id.run do
  let ⟨oldSlots, entries⟩ := t
  let newCap := oldSlots.size * 2
  let mask := (newCap - 1).toUInt64
  let mut slots := Array.replicate newCap 0
  for i in [0:entries.size] do
    let e := entries[i]!
    let mut slot := (hashIdVer e.id e.version &&& mask).toNat
    while slots[slot]! != 0 do
      slot := ((slot.toUInt64 + 1) &&& mask).toNat
    slots := slots.set! slot (i + 1)
  return ⟨slots, entries⟩

def VersionTable.upsert (t0 : VersionTable) (e : VersionEntry) : VersionTable := Id.run do
  let t1 := if (t0.entries.size + 1) * 5 >= t0.slots.size * 3 then t0.rehash else t0
  let ⟨slots0, entries0⟩ := t1
  let nSlots := slots0.size
  let mask := (nSlots - 1).toUInt64
  let mut slot := (hashIdVer e.id e.version &&& mask).toNat
  for _ in [0:nSlots] do
    let s := slots0[slot]!
    if s == 0 then
      let idx := entries0.size
      return ⟨slots0.set! slot (idx + 1), entries0.push e⟩
    let idx := s - 1
    let cur := entries0[idx]!
    if cur.version == e.version && Fast.sameAt cur.id 0 e.id 0 32 then
      return ⟨slots0, entries0.set! idx e⟩
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return ⟨slots0, entries0⟩

structure CpEntry where
  seq : UInt64
  epoch : UInt64
  logOff : UInt64
  blobLen : UInt32
  deriving Inhabited

structure CpTable where
  slots : Array Nat
  entries : Array CpEntry
  deriving Inhabited

def CpTable.create (cap : Nat) : CpTable :=
  let c := nextPow2 cap
  ⟨Array.replicate c 0, Array.emptyWithCapacity (c / 2)⟩

def CpTable.findIdx (t : CpTable) (seq : UInt64) : Option Nat := Id.run do
  let mask := (t.slots.size - 1).toUInt64
  let mut slot := (mix64 seq &&& mask).toNat
  for _ in [0:t.slots.size] do
    let s := t.slots[slot]!
    if s == 0 then
      return none
    let idx := s - 1
    if t.entries[idx]!.seq == seq then
      return some idx
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return none

def CpTable.rehash (t : CpTable) : CpTable := Id.run do
  let ⟨oldSlots, entries⟩ := t
  let newCap := oldSlots.size * 2
  let mask := (newCap - 1).toUInt64
  let mut slots := Array.replicate newCap 0
  for i in [0:entries.size] do
    let mut slot := (mix64 entries[i]!.seq &&& mask).toNat
    while slots[slot]! != 0 do
      slot := ((slot.toUInt64 + 1) &&& mask).toNat
    slots := slots.set! slot (i + 1)
  return ⟨slots, entries⟩

def CpTable.upsert (t0 : CpTable) (e : CpEntry) : CpTable := Id.run do
  let t1 := if (t0.entries.size + 1) * 5 >= t0.slots.size * 3 then t0.rehash else t0
  let ⟨slots0, entries0⟩ := t1
  let nSlots := slots0.size
  let mask := (nSlots - 1).toUInt64
  let mut slot := (mix64 e.seq &&& mask).toNat
  for _ in [0:nSlots] do
    let s := slots0[slot]!
    if s == 0 then
      let idx := entries0.size
      return ⟨slots0.set! slot (idx + 1), entries0.push e⟩
    let idx := s - 1
    if entries0[idx]!.seq == e.seq then
      return ⟨slots0, entries0.set! idx e⟩
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return ⟨slots0, entries0⟩

-- ------------------------------------------------------------------ Record & Manifest codecs

/-- Appends a CRC-32C-framed object record directly onto `b0` without intermediate allocations. -/
def appendObjRecordTo (b0 : ByteArray) (kind : UInt8) (id : ByteArray) (version : UInt64)
    (digest : ByteArray) (payload : ByteArray) : ByteArray := Id.run do
  let startOff := b0.size
  let mut b := b0
  b := Fast.push32 b objRecMagic.toUInt64
  b := b.push kind
  b := b.push 0 |>.push 0 |>.push 0
  b := b ++ id
  b := Fast.push64 b version
  b := b ++ digest
  b := Fast.push32 b payload.size.toUInt64
  b := b ++ payload
  let crc := Crc32c.hashSlice b startOff (objHdrLen + payload.size)
  b := Fast.push32 b crc.toUInt64
  return b

def encodeObjRecord (kind : UInt8) (id : ByteArray) (version : UInt64)
    (digest : ByteArray) (payload : ByteArray) : ByteArray :=
  appendObjRecordTo (ByteArray.emptyWithCapacity (objHdrLen + payload.size + 4)) kind id version digest payload

def encodeCpRecord (seq epoch : UInt64) (blob : ByteArray) : ByteArray := Id.run do
  let total := cpHdrLen + blob.size + 4
  let mut b := ByteArray.emptyWithCapacity total
  b := Fast.push32 b cpRecMagic.toUInt64
  b := Fast.push64 b seq
  b := Fast.push64 b epoch
  b := Fast.push32 b blob.size.toUInt64
  b := b ++ blob
  let crc := Crc32c.hash b
  b := Fast.push32 b crc.toUInt64
  return b

structure Manifest where
  hasHead : Bool
  headSeq : UInt64
  epoch : UInt64
  liveCount : UInt64
  ecmhBytes : ByteArray
  objLogSize : UInt64
  cpLogSize : UInt64
  deriving Inhabited

def encodeManifest (m : Manifest) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity manifestLen
  b := Fast.push32 b manifestMagic.toUInt64
  b := Fast.push32 b formatVersion.toUInt64
  b := b.push (if m.hasHead then 1 else 0)
  b := Fast.push64 b m.headSeq
  b := Fast.push64 b m.epoch
  b := Fast.push64 b m.liveCount
  b := b ++ m.ecmhBytes
  b := Fast.push64 b m.objLogSize
  b := Fast.push64 b m.cpLogSize
  let crc := Crc32c.hash b
  b := Fast.push32 b crc.toUInt64
  return b

def decodeManifest (raw : ByteArray) : Option Manifest :=
  if raw.size != manifestLen then none
  else if Fast.le32 raw 0 != manifestMagic.toUInt64 then none
  else if Fast.le32 raw 4 != formatVersion.toUInt64 then none
  else
    let wantCrc := Fast.le32 raw (manifestLen - 4)
    let gotCrc := (Crc32c.hashSlice raw 0 (manifestLen - 4)).toUInt64
    if wantCrc != gotCrc then none
    else
      let ecmhBytes := raw.extract 33 65
      match Ecmh.fromBytes ecmhBytes with
      | none => none
      | some _ =>
        some ⟨raw[8]! != 0, Fast.le64 raw 9, Fast.le64 raw 17, Fast.le64 raw 25,
          ecmhBytes, Fast.le64 raw 65, Fast.le64 raw 73⟩

def encodeIndex (objLogSize cpLogSize : UInt64) (live : LiveTable)
    (vers : VersionTable) (cps : CpTable) : ByteArray := Id.run do
  let est := 36 + live.entries.size * 86 + vers.entries.size * 84 + cps.entries.size * 28 + 4
  let mut b := ByteArray.emptyWithCapacity est
  b := Fast.push32 b idxMagic.toUInt64
  b := Fast.push32 b formatVersion.toUInt64
  b := Fast.push64 b objLogSize
  b := Fast.push64 b cpLogSize
  b := Fast.push32 b live.entries.size.toUInt64
  b := Fast.push32 b vers.entries.size.toUInt64
  b := Fast.push32 b cps.entries.size.toUInt64
  for i in [0:live.entries.size] do
    let e := live.entries[i]!
    b := b ++ e.id
    b := Fast.push64 b e.version
    b := b ++ e.digest
    b := Fast.push64 b e.logOff
    b := Fast.push32 b e.payloadLen.toUInt64
    b := b.push (if e.alive then 1 else 0)
    b := b.push (if e.wrapped then 1 else 0)
  for i in [0:vers.entries.size] do
    let e := vers.entries[i]!
    b := b ++ e.id
    b := Fast.push64 b e.version
    b := b ++ e.digest
    b := Fast.push64 b e.logOff
    b := Fast.push32 b e.payloadLen.toUInt64
  for i in [0:cps.entries.size] do
    let e := cps.entries[i]!
    b := Fast.push64 b e.seq
    b := Fast.push64 b e.epoch
    b := Fast.push64 b e.logOff
    b := Fast.push32 b e.blobLen.toUInt64
  let crc := Crc32c.hash b
  b := Fast.push32 b crc.toUInt64
  return b

structure DecodedIndex where
  live : LiveTable
  versions : VersionTable
  cps : CpTable
  deriving Inhabited

def decodeIndex (raw : ByteArray) (expectObjSize expectCpSize : UInt64) : Option DecodedIndex := Id.run do
  if raw.size < 40 then return none
  if Fast.le32 raw 0 != idxMagic.toUInt64 then return none
  if Fast.le32 raw 4 != formatVersion.toUInt64 then return none
  let wantCrc := Fast.le32 raw (raw.size - 4)
  if wantCrc != (Crc32c.hashSlice raw 0 (raw.size - 4)).toUInt64 then return none
  let objSz := Fast.le64 raw 8
  let cpSz := Fast.le64 raw 16
  if objSz != expectObjSize || cpSz != expectCpSize then return none
  let nLive := (Fast.le32 raw 24).toNat
  let nVer := (Fast.le32 raw 28).toNat
  let nCp := (Fast.le32 raw 32).toNat
  let expectedLen := 36 + nLive * 86 + nVer * 84 + nCp * 28 + 4
  if raw.size != expectedLen then return none
  let mut live := LiveTable.create (nextPow2 (nLive * 2 + 16))
  let mut vers := VersionTable.create (nextPow2 (nVer * 2 + 16))
  let mut cps := CpTable.create (nextPow2 (nCp * 2 + 16))
  let mut off := 36
  for _ in [0:nLive] do
    let id := raw.extract off (off + 32)
    let ver := Fast.le64 raw (off + 32)
    let dig := raw.extract (off + 40) (off + 72)
    let loff := Fast.le64 raw (off + 72)
    let plen := (Fast.le32 raw (off + 80)).toUInt32
    let alive := raw[off + 84]! != 0
    let wrapped := raw[off + 85]! != 0
    live := live.upsert ⟨id, ver, dig, loff, plen, alive, wrapped⟩
    off := off + 86
  for _ in [0:nVer] do
    let id := raw.extract off (off + 32)
    let ver := Fast.le64 raw (off + 32)
    let dig := raw.extract (off + 40) (off + 72)
    let loff := Fast.le64 raw (off + 72)
    let plen := (Fast.le32 raw (off + 80)).toUInt32
    vers := vers.upsert ⟨id, ver, dig, loff, plen⟩
    off := off + 84
  for _ in [0:nCp] do
    let seq := Fast.le64 raw off
    let epoch := Fast.le64 raw (off + 8)
    let loff := Fast.le64 raw (off + 16)
    let blen := (Fast.le32 raw (off + 24)).toUInt32
    cps := cps.upsert ⟨seq, epoch, loff, blen⟩
    off := off + 28
  return some ⟨live, vers, cps⟩

-- ------------------------------------------------------------------ Store core

structure Store where
  dir : String
  onDisk : Bool
  objRdFd : UInt64
  objWrFd : UInt64
  cpRdFd : UInt64
  cpWrFd : UInt64
  objLogSize : UInt64
  cpLogSize : UInt64
  mmapAddr : UInt64
  mmapLen : UInt64
  cpMmapAddr : UInt64
  cpMmapLen : UInt64
  hasIoRing : Bool
  ioRing : Net.IoUring.Ring
  memObjLog : ByteArray
  memCpLog : ByteArray
  hasHead : Bool
  headSeq : UInt64
  epoch : UInt64
  ecmh : Ecmh.Accumulator
  trackEcmh : Bool
  live : LiveTable
  versions : VersionTable
  cps : CpTable
  deriving Inhabited

/-- Creates a fresh in-memory store (works in both official Lean and `leanc`). -/
def openMemory (trackEcmh : Bool) (initCap : Nat) : Store :=
  ⟨"", false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false, default, ByteArray.empty, ByteArray.empty,
    false, 0, 0, Ecmh.empty, trackEcmh,
    LiveTable.create initCap, VersionTable.create initCap, CpTable.create 256⟩

private def probeStorageRing : IO (Bool × Net.IoUring.Ring) := do
  if !Fast.compiled then
    return (false, default)
  let r ← Net.IoUring.openStorageRing
  if r.ok then
    return (true, r.ring)
  return (false, default)

/-- Reads `len` bytes directly from a memory-mapped file region at `base + off` (zero syscalls). -/
def readMmapSlice (base off : UInt64) (len : Nat) : IO ByteArray := do
  let buf := Sys.scratch len
  if len > 0 then
    Mem.copy (Unsafe.addr buf + 24) (base + off) len.toUInt64
  Sys.setSize buf len.toUInt64

/-- Remaps `objects.log` and `checkpoints.log` into virtual memory via `Sys.mapFile` for
zero-copy reads. Cleanly unmaps any previous mapping via `Sys.unmap` first.
Guarded by `Fast.compiled && s.onDisk`; if `Sys.mapFile` returns 0, cleanly leaves `mmapAddr = 0`
so reads fall back to `Sys.readAt`. -/
def remap (s : Store) : IO Store := do
  if !s.onDisk || !Fast.compiled then
    return s
  let mut objAddr := s.mmapAddr
  let mut objLen := s.mmapLen
  if objAddr == 0 || objLen != s.objLogSize then
    if objAddr != 0 then
      Sys.unmap objAddr objLen
      objAddr := 0
      objLen := 0
    if s.objLogSize > 0 then
      let p ← Sys.mapFile s.objRdFd s.objLogSize
      if p != 0 then
        objAddr := p
        objLen := s.objLogSize
  let mut cpAddr := s.cpMmapAddr
  let mut cpLen := s.cpMmapLen
  if cpAddr == 0 || cpLen != s.cpLogSize then
    if cpAddr != 0 then
      Sys.unmap cpAddr cpLen
      cpAddr := 0
      cpLen := 0
    if s.cpLogSize > 0 then
      let p ← Sys.mapFile s.cpRdFd s.cpLogSize
      if p != 0 then
        cpAddr := p
        cpLen := s.cpLogSize
  return { s with
    mmapAddr := objAddr,
    mmapLen := objLen,
    cpMmapAddr := cpAddr,
    cpMmapLen := cpLen
  }

def head (s : Store) : Option UInt64 :=
  if s.hasHead then some s.headSeq else none

def liveCount (s : Store) : Nat :=
  s.live.liveCount

def stateAccumulator (s : Store) : ByteArray :=
  Ecmh.toBytes s.ecmh

def stateDigest (s : Store) : ByteArray :=
  Ecmh.digest s.ecmh

def manifestOf (s : Store) : Manifest :=
  ⟨s.hasHead, s.headSeq, s.epoch, s.live.liveCount.toUInt64,
    Ecmh.toBytes s.ecmh, s.objLogSize, s.cpLogSize⟩

def getObjectEntry (s : Store) (id : ByteArray) : Option LiveEntry :=
  match s.live.findIdx id with
  | none => none
  | some idx =>
    let e := s.live.entries[idx]!
    if e.alive then some e else none

/-- Applies one decoded object-log event to the in-memory index and ECMH accumulator. -/
def applyObjIndex (s : Store) (kind : UInt8) (id : ByteArray) (version : UInt64)
    (digest : ByteArray) (logOff : UInt64) (payloadLen : UInt32) : Store := Id.run do
  let ⟨dir, onDisk, objRdFd, objWrFd, cpRdFd, cpWrFd, objLogSize, cpLogSize,
       mmapAddr, mmapLen, cpMmapAddr, cpMmapLen, hasIoRing, ioRing,
       memObjLog, memCpLog, hasHead, headSeq, epoch, ecmh0, trackEcmh,
       live0, versions0, cps⟩ := s
  let mut versions := versions0
  let mut live := live0
  let mut ecmh := ecmh0
  if kind == recKindPut then
    versions := versions.upsert ⟨id, version, digest, logOff, payloadLen⟩
    match live.findIdx id with
    | none =>
      if trackEcmh then
        ecmh := Ecmh.insert ecmh digest
      live := live.upsert ⟨id, version, digest, logOff, payloadLen, true, false⟩
    | some idx =>
      let old := live.entries[idx]!
      if version >= old.version then
        if trackEcmh then
          if old.alive then
            ecmh := Ecmh.remove ecmh old.digest
          ecmh := Ecmh.insert ecmh digest
        live := live.upsert ⟨id, version, digest, logOff, payloadLen, true, false⟩
  else
    let isWrap := kind == recKindWrap
    match live.findIdx id with
    | none =>
      live := live.upsert ⟨id, version, digest, logOff, 0, false, isWrap⟩
    | some idx =>
      let old := live.entries[idx]!
      if version >= old.version then
        if trackEcmh && old.alive then
          ecmh := Ecmh.remove ecmh old.digest
        live := live.upsert ⟨id, version, digest, logOff, 0, false, isWrap⟩
  return ⟨dir, onDisk, objRdFd, objWrFd, cpRdFd, cpWrFd, objLogSize, cpLogSize,
          mmapAddr, mmapLen, cpMmapAddr, cpMmapLen, hasIoRing, ioRing,
          memObjLog, memCpLog, hasHead, headSeq, epoch, ecmh, trackEcmh,
          live, versions, cps⟩

/-- Recovers a store from raw log, manifest, and index byte buffers.
Stops cleanly at the first truncated or CRC-32C-corrupted record in either log. -/
def recoverFromBytes (objLog cpLog manifestRaw indexRaw : ByteArray) (trackEcmh : Bool) : Store := Id.run do
  let mOpt := decodeManifest manifestRaw
  -- Fast path: manifest + index valid and matching exact log sizes
  match mOpt with
  | some m =>
    if m.objLogSize.toNat == objLog.size && m.cpLogSize.toNat == cpLog.size then
      match decodeIndex indexRaw m.objLogSize m.cpLogSize with
      | some di =>
        match Ecmh.fromBytes m.ecmhBytes with
        | some acc =>
          return ⟨"", false, 0, 0, 0, 0, m.objLogSize, m.cpLogSize, 0, 0, 0, 0, false, default, objLog, cpLog,
            m.hasHead, m.headSeq, m.epoch, acc, trackEcmh, di.live, di.versions, di.cps⟩
        | none => pure ()
      | none => pure ()
  | none => pure ()

  -- Recovery scan of objects.log and checkpoints.log (CRC-32C validated)
  let mut st := openMemory trackEcmh 1024
  let mut oOff : Nat := 0
  while oOff + objHdrLen + 4 <= objLog.size do
    if Fast.le32 objLog oOff != objRecMagic.toUInt64 then
      break
    let plen := (Fast.le32 objLog (oOff + 80)).toNat
    let recLen := objHdrLen + plen + 4
    if oOff + recLen > objLog.size then
      break
    let wantCrc := Fast.le32 objLog (oOff + objHdrLen + plen)
    let gotCrc := (Crc32c.hashSlice objLog oOff (objHdrLen + plen)).toUInt64
    if wantCrc != gotCrc then
      break
    let kind := objLog[oOff + 4]!
    let id := objLog.extract (oOff + 8) (oOff + 40)
    let ver := Fast.le64 objLog (oOff + 40)
    let dig := objLog.extract (oOff + 48) (oOff + 80)
    st := applyObjIndex st kind id ver dig oOff.toUInt64 plen.toUInt32
    oOff := oOff + recLen

  let mut cOff : Nat := 0
  while cOff + cpHdrLen + 4 <= cpLog.size do
    if Fast.le32 cpLog cOff != cpRecMagic.toUInt64 then
      break
    let blen := (Fast.le32 cpLog (cOff + 20)).toNat
    let recLen := cpHdrLen + blen + 4
    if cOff + recLen > cpLog.size then
      break
    let wantCrc := Fast.le32 cpLog (cOff + cpHdrLen + blen)
    let gotCrc := (Crc32c.hashSlice cpLog cOff (cpHdrLen + blen)).toUInt64
    if wantCrc != gotCrc then
      break
    let seq := Fast.le64 cpLog (cOff + 4)
    let epoch := Fast.le64 cpLog (cOff + 12)
    st := { st with
      cps := st.cps.upsert ⟨seq, epoch, cOff.toUInt64, blen.toUInt32⟩,
      hasHead := true,
      headSeq := if !st.hasHead || seq > st.headSeq then seq else st.headSeq,
      epoch := if !st.hasHead || epoch > st.epoch then epoch else st.epoch
    }
    cOff := cOff + recLen

  -- If manifest was valid and matched valid sizes, preserve its head/epoch if logs had no checkpoints
  match mOpt with
  | some m =>
    if !st.hasHead && m.hasHead then
      st := { st with hasHead := true, headSeq := m.headSeq, epoch := m.epoch }
  | none => pure ()

  return { st with
    objLogSize := oOff.toUInt64,
    cpLogSize := cOff.toUInt64,
    memObjLog := if oOff == objLog.size then objLog else objLog.extract 0 oOff,
    memCpLog := if cOff == cpLog.size then cpLog else cpLog.extract 0 cOff
  }

/-- Reads an entire file using `Sys.openFile` + `Sys.fileSize` + `Sys.readAt`. -/
def readWholeFileSys (path : String) : IO ByteArray := do
  let fd ← Sys.openFile path 0
  if Sys.isErr fd then
    return ByteArray.empty
  let sz ← Sys.fileSize fd
  let data ← if sz == 0 then pure ByteArray.empty else Sys.readAt fd 0 sz.toNat
  Sys.close fd
  if data.size != sz.toNat then
    return ByteArray.empty
  return data

/-- Opens (or creates / recovers) a persistent on-disk store at `dir`. -/
def openDir (dir : String) (trackEcmh : Bool) : IO Store := do
  Sys.mkdir dir
  let objPath := dir ++ "/objects.log"
  let cpPath := dir ++ "/checkpoints.log"
  let manPath := dir ++ "/MANIFEST"
  let idxPath := dir ++ "/index.bin"

  -- Ensure both log files exist
  let f1 ← Sys.openFile objPath 0x441
  if Sys.isErr f1 then
    IO.eprintln s!"Sui.Store.openDir: cannot open {objPath} (errno {Sys.errno f1})"
    Sys.exit 1
  Sys.close f1
  let f2 ← Sys.openFile cpPath 0x441
  if Sys.isErr f2 then
    IO.eprintln s!"Sui.Store.openDir: cannot open {cpPath} (errno {Sys.errno f2})"
    Sys.exit 1
  Sys.close f2

  let objRdFd ← Sys.openFile objPath 0
  if Sys.isErr objRdFd then
    IO.eprintln s!"Sui.Store.openDir: cannot open {objPath} for read (errno {Sys.errno objRdFd})"
    Sys.exit 1
  let cpRdFd ← Sys.openFile cpPath 0
  if Sys.isErr cpRdFd then
    Sys.close objRdFd
    IO.eprintln s!"Sui.Store.openDir: cannot open {cpPath} for read (errno {Sys.errno cpRdFd})"
    Sys.exit 1
  let diskObjSize ← Sys.fileSize objRdFd
  let diskCpSize ← Sys.fileSize cpRdFd

  let manRaw ← readWholeFileSys manPath
  let idxRaw ← readWholeFileSys idxPath

  -- Fast path: MANIFEST + index.bin match exact disk log sizes (no payload scan!)
  match decodeManifest manRaw with
  | some m =>
    if m.objLogSize == diskObjSize && m.cpLogSize == diskCpSize then
      match decodeIndex idxRaw m.objLogSize m.cpLogSize with
      | some di =>
        match Ecmh.fromBytes m.ecmhBytes with
        | some acc =>
          let objWrFd ← Sys.openFile objPath 0x441
          if Sys.isErr objWrFd then
            Sys.close objRdFd
            Sys.close cpRdFd
            IO.eprintln s!"Sui.Store.openDir: cannot open {objPath} for append (errno {Sys.errno objWrFd})"
            Sys.exit 1
          let cpWrFd ← Sys.openFile cpPath 0x441
          if Sys.isErr cpWrFd then
            Sys.close objRdFd
            Sys.close cpRdFd
            Sys.close objWrFd
            IO.eprintln s!"Sui.Store.openDir: cannot open {cpPath} for append (errno {Sys.errno cpWrFd})"
            Sys.exit 1
          let (hasRing, ring) ← probeStorageRing
          let stFast : Store := ⟨dir, true, objRdFd, objWrFd, cpRdFd, cpWrFd,
            diskObjSize, diskCpSize, 0, 0, 0, 0, hasRing, ring, ByteArray.empty, ByteArray.empty,
            m.hasHead, m.headSeq, m.epoch, acc, trackEcmh,
            di.live, di.versions, di.cps⟩
          return (← remap stFast)
        | none => pure ()
      | none => pure ()
  | none => pure ()

  -- Recovery path: read and CRC-validate logs, strip any torn tail atomically
  let objBytes ← if diskObjSize == 0 then pure ByteArray.empty else Sys.readAt objRdFd 0 diskObjSize.toNat
  let cpBytes ← if diskCpSize == 0 then pure ByteArray.empty else Sys.readAt cpRdFd 0 diskCpSize.toNat
  Sys.close objRdFd
  Sys.close cpRdFd

  if objBytes.size != diskObjSize.toNat then
    IO.eprintln s!"Sui.Store.openDir: short read on {objPath} ({objBytes.size} of {diskObjSize} bytes); refusing to overwrite log"
    Sys.exit 1
  if cpBytes.size != diskCpSize.toNat then
    IO.eprintln s!"Sui.Store.openDir: short read on {cpPath} ({cpBytes.size} of {diskCpSize} bytes); refusing to overwrite log"
    Sys.exit 1

  let recStore := recoverFromBytes objBytes cpBytes manRaw idxRaw trackEcmh
  -- If torn/corrupted tails were trimmed, rewrite the clean prefix atomically
  if recStore.objLogSize != diskObjSize then
    let okObj ← Sys.writeFileAtomic objPath recStore.memObjLog
    if !okObj then
      IO.eprintln s!"Sui.Store.openDir: failed to atomically rewrite trimmed {objPath}"
      Sys.exit 1
  if recStore.cpLogSize != diskCpSize then
    let okCp ← Sys.writeFileAtomic cpPath recStore.memCpLog
    if !okCp then
      IO.eprintln s!"Sui.Store.openDir: failed to atomically rewrite trimmed {cpPath}"
      Sys.exit 1

  let objRdFd2 ← Sys.openFile objPath 0
  if Sys.isErr objRdFd2 then
    IO.eprintln s!"Sui.Store.openDir: cannot reopen {objPath} for read (errno {Sys.errno objRdFd2})"
    Sys.exit 1
  let objWrFd2 ← Sys.openFile objPath 0x441
  if Sys.isErr objWrFd2 then
    Sys.close objRdFd2
    IO.eprintln s!"Sui.Store.openDir: cannot reopen {objPath} for append (errno {Sys.errno objWrFd2})"
    Sys.exit 1
  let cpRdFd2 ← Sys.openFile cpPath 0
  if Sys.isErr cpRdFd2 then
    Sys.close objRdFd2
    Sys.close objWrFd2
    IO.eprintln s!"Sui.Store.openDir: cannot reopen {cpPath} for read (errno {Sys.errno cpRdFd2})"
    Sys.exit 1
  let cpWrFd2 ← Sys.openFile cpPath 0x441
  if Sys.isErr cpWrFd2 then
    Sys.close objRdFd2
    Sys.close objWrFd2
    Sys.close cpRdFd2
    IO.eprintln s!"Sui.Store.openDir: cannot reopen {cpPath} for append (errno {Sys.errno cpWrFd2})"
    Sys.exit 1
  let (hasRing, ring) ← probeStorageRing
  let stRec : Store := { recStore with
    dir := dir,
    onDisk := true,
    objRdFd := objRdFd2,
    objWrFd := objWrFd2,
    cpRdFd := cpRdFd2,
    cpWrFd := cpWrFd2,
    mmapAddr := 0,
    mmapLen := 0,
    cpMmapAddr := 0,
    cpMmapLen := 0,
    hasIoRing := hasRing,
    ioRing := ring,
    memObjLog := ByteArray.empty,
    memCpLog := ByteArray.empty
  }
  remap stRec

/-- Alias for `openDir`. -/
def openStore (dir : String) : IO Store := openDir dir true

/-- Appends raw bytes to the object log (disk or memory). Returns `(true, s')` on success,
or `(false, s)` unchanged if the underlying write failed. -/
def appendObjLog (s : Store) (rec : ByteArray) : IO (Bool × Store) := do
  if s.onDisk then
    let ok ← Sys.writeFully s.objWrFd rec
    if !ok then
      return (false, s)
    return (true, { s with objLogSize := s.objLogSize + rec.size.toUInt64 })
  else
    return (true, { s with
      memObjLog := s.memObjLog ++ rec,
      objLogSize := s.objLogSize + rec.size.toUInt64
    })

/-- Appends raw bytes to the checkpoint log (disk or memory). Returns `(true, s')` on success,
or `(false, s)` unchanged if the underlying write failed. -/
def appendCpLog (s : Store) (rec : ByteArray) : IO (Bool × Store) := do
  if s.onDisk then
    let ok ← Sys.writeFully s.cpWrFd rec
    if !ok then
      return (false, s)
    return (true, { s with cpLogSize := s.cpLogSize + rec.size.toUInt64 })
  else
    return (true, { s with
      memCpLog := s.memCpLog ++ rec,
      cpLogSize := s.cpLogSize + rec.size.toUInt64
    })

/-- Stores a live object `(id, version, digest, bytes)` and updates the live set + ECMH. -/
def putObject (s : Store) (id : ByteArray) (version : UInt64)
    (digest : ByteArray) (bytes : ByteArray) : IO Store := do
  let off := s.objLogSize
  let rawRec := encodeObjRecord recKindPut id version digest bytes
  let (ok, s1) ← appendObjLog s rawRec
  if !ok then return s
  return applyObjIndex s1 recKindPut id version digest off bytes.size.toUInt32

/-- Stores a BCS `Object`, deriving `(id, version, digest)` automatically. -/
def putObjectRaw (s : Store) (bytes : ByteArray) : IO Store := do
  let k := objectKey bytes
  if !k.ok then return s
  let dig := objectDigestBytes bytes
  putObject s k.id k.version dig bytes

/-- Deletes an object at `version` from the live set and updates ECMH. -/
def deleteObject (s : Store) (id : ByteArray) (version : UInt64) : IO Store := do
  let off := s.objLogSize
  let rawRec := encodeObjRecord recKindDelete id version zero32 ByteArray.empty
  let (ok, s1) ← appendObjLog s rawRec
  if !ok then return s
  return applyObjIndex s1 recKindDelete id version zero32 off 0

/-- Wraps an object at `version` (removes from live set) and updates ECMH. -/
def wrapObject (s : Store) (id : ByteArray) (version : UInt64) : IO Store := do
  let off := s.objLogSize
  let rawRec := encodeObjRecord recKindWrap id version wrappedDigest ByteArray.empty
  let (ok, s1) ← appendObjLog s rawRec
  if !ok then return s
  return applyObjIndex s1 recKindWrap id version wrappedDigest off 0

/-- Appends a batch of pre-framed CRC-32C object records (`objBatch`) to `objects.log`
in a single write and updates the in-memory indices (`live`, `versions`, and `ecmh` when
`trackEcmh` is true). Validates record framing (`objRecMagic` and bounds) while indexing. -/
def appendFramedObjLog (s0 : Store) (objBatch : ByteArray) : IO (Bool × Store) := do
  if objBatch.size == 0 then
    return (true, s0)
  let baseOff := s0.objLogSize
  let (ok, s1) ← appendObjLog s0 objBatch
  if !ok then
    return (false, s0)
  let mut s := s1
  let mut off : Nat := 0
  while off + objHdrLen + 4 <= objBatch.size do
    if Fast.le32 objBatch off != objRecMagic.toUInt64 then
      return (false, s)
    let plen := (Fast.le32 objBatch (off + 80)).toNat
    let recLen := objHdrLen + plen + 4
    if off + recLen > objBatch.size then
      return (false, s)
    let kind := objBatch[off + 4]!
    let id := objBatch.extract (off + 8) (off + 40)
    let ver := Fast.le64 objBatch (off + 40)
    let dig := objBatch.extract (off + 48) (off + 80)
    s := applyObjIndex s kind id ver dig (baseOff + off.toUInt64) plen.toUInt32
    off := off + recLen
  if off != objBatch.size then
    return (false, s)
  return (true, s)

/-- Reads and CRC-verifies an object record payload at `logOff`.
Uses the zero-copy `mmap` virtual memory region when mapped and in bounds (zero `pread` syscalls),
falling back cleanly to `Sys.readAt` otherwise. -/
def readObjPayload (s : Store) (logOff : UInt64) (payloadLen : UInt32) : IO (Option ByteArray) := do
  let recLen := objHdrLen + payloadLen.toNat + 4
  let rawRec ←
    if s.onDisk then
      if Fast.compiled && s.mmapAddr != 0 && logOff <= s.mmapLen && recLen.toUInt64 <= s.mmapLen - logOff then
        readMmapSlice s.mmapAddr logOff recLen
      else
        Sys.readAt s.objRdFd logOff recLen
    else
      let off := logOff.toNat
      if off + recLen <= s.memObjLog.size then pure (s.memObjLog.extract off (off + recLen))
      else pure ByteArray.empty
  if rawRec.size != recLen then return none
  if Fast.le32 rawRec 0 != objRecMagic.toUInt64 then return none
  let wantCrc := Fast.le32 rawRec (objHdrLen + payloadLen.toNat)
  if wantCrc != (Crc32c.hashSlice rawRec 0 (objHdrLen + payloadLen.toNat)).toUInt64 then return none
  return some (rawRec.extract objHdrLen (objHdrLen + payloadLen.toNat))

/-- Reads the current live version's BCS bytes for `id`. -/
def getObject (s : Store) (id : ByteArray) : IO (Option ByteArray) := do
  match s.live.findIdx id with
  | none => return none
  | some idx =>
    let e := s.live.entries[idx]!
    if !e.alive then return none
    readObjPayload s e.logOff e.payloadLen

/-- Reads a specific historical or live version `(id, version)`'s BCS bytes. -/
def getObjectVersion (s : Store) (id : ByteArray) (version : UInt64) : IO (Option ByteArray) := do
  match s.versions.findIdx id version with
  | none => return none
  | some idx =>
    let e := s.versions.entries[idx]!
    readObjPayload s e.logOff e.payloadLen

/-- Stores a checkpoint blob at `(seq, epoch)`. -/
def putCheckpoint (s : Store) (seq epoch : UInt64) (blob : ByteArray) : IO Store := do
  let off := s.cpLogSize
  let rawRec := encodeCpRecord seq epoch blob
  let (ok, s1) ← appendCpLog s rawRec
  if !ok then return s
  let cps := s1.cps.upsert ⟨seq, epoch, off, blob.size.toUInt32⟩
  let newHead := if !s1.hasHead || seq > s1.headSeq then seq else s1.headSeq
  let newEpoch := if !s1.hasHead || epoch > s1.epoch then epoch else s1.epoch
  return { s1 with cps := cps, hasHead := true, headSeq := newHead, epoch := newEpoch }

/-- Reads and CRC-verifies a stored checkpoint blob by sequence number.
Uses zero-copy `mmap` when mapped and in bounds, falling back to `Sys.readAt`. -/
def getCheckpoint (s : Store) (seq : UInt64) : IO (Option ByteArray) := do
  match s.cps.findIdx seq with
  | none => return none
  | some idx =>
    let e := s.cps.entries[idx]!
    let recLen := cpHdrLen + e.blobLen.toNat + 4
    let rawRec ←
      if s.onDisk then
        if Fast.compiled && s.cpMmapAddr != 0 && e.logOff <= s.cpMmapLen && recLen.toUInt64 <= s.cpMmapLen - e.logOff then
          readMmapSlice s.cpMmapAddr e.logOff recLen
        else
          Sys.readAt s.cpRdFd e.logOff recLen
      else
        let off := e.logOff.toNat
        if off + recLen <= s.memCpLog.size then pure (s.memCpLog.extract off (off + recLen))
        else pure ByteArray.empty
    if rawRec.size != recLen then return none
    if Fast.le32 rawRec 0 != cpRecMagic.toUInt64 then return none
    let wantCrc := Fast.le32 rawRec (cpHdrLen + e.blobLen.toNat)
    if wantCrc != (Crc32c.hashSlice rawRec 0 (cpHdrLen + e.blobLen.toNat)).toUInt64 then return none
    return some (rawRec.extract cpHdrLen (cpHdrLen + e.blobLen.toNat))

/-- Fsyncs both append logs and atomically persists `index.bin` and `MANIFEST` on disk.
When `!s.trackEcmh`, skips writing `MANIFEST` so a non-ECMH handle can never clobber a
valid `MANIFEST` with `Ecmh.empty`. -/
def flush (s : Store) : IO Bool := do
  if !s.onDisk then return true
  Sys.fsync s.objWrFd
  Sys.fsync s.cpWrFd
  let idxBytes := encodeIndex s.objLogSize s.cpLogSize s.live s.versions s.cps
  let ok1 ← Sys.writeFileAtomic (s.dir ++ "/index.bin") idxBytes
  if !ok1 then return false
  if !s.trackEcmh then return true
  let manBytes := encodeManifest (manifestOf s)
  Sys.writeFileAtomic (s.dir ++ "/MANIFEST") manBytes

/-- Unmaps any active `mmap` regions and closes all open file descriptors without flushing
or modifying files on disk. -/
def closeReadOnly (s : Store) : IO Unit := do
  if s.onDisk then
    if Fast.compiled then
      if s.mmapAddr != 0 then
        Sys.unmap s.mmapAddr s.mmapLen
      if s.cpMmapAddr != 0 then
        Sys.unmap s.cpMmapAddr s.cpMmapLen
      if s.hasIoRing then
        s.ioRing.close
    Sys.close s.objRdFd
    Sys.close s.objWrFd
    Sys.close s.cpRdFd
    Sys.close s.cpWrFd

/-- Flushes metadata/index and closes all open file descriptors. -/
def close (s : Store) : IO Bool := do
  let ok ← flush s
  closeReadOnly s
  return ok

-- ------------------------------------------------------------------ Effects parsing & Checkpoint application

structure ObjRemoval where
  id : ByteArray
  version : UInt64
  wrapped : Bool
  deriving Inhabited

/-- Extracts deleted and wrapped object removals from `TransactionEffects` (V1 or V2). -/
def parseEffectsRemovals (b : ByteArray) (sp : Bcs.Span) : Array ObjRemoval := Id.run do
  let mut out : Array ObjRemoval := #[]
  let t := Bcs.tag b (Bcs.enter (Bcs.start sp.off)) 2
  if t.cur.err != 0 then return out
  if t.val == 0 then
    -- TransactionEffectsV1
    let mut c := Bcs.enter t.cur
    c := Sui.executionStatus b c
    c := Sui.u64Struct b (Bcs.u64 b c) 4          -- epoch, gas_used
    c := Sui.vecFixed b c 40                      -- modified_at_versions
    c := Sui.vecObjRef b c                        -- shared_objects
    c := Sui.digestNt b c                         -- tx_digest
    c := Sui.vecRefOwner b c                      -- created
    c := Sui.vecRefOwner b c                      -- mutated
    c := Sui.vecRefOwner b c                      -- unwrapped
    -- deleted: Vec<ObjectRef>
    let nd := Bcs.length b c
    c := nd.cur
    for _ in [0:nd.val] do
      let id := b.extract c.pos (c.pos + 32)
      let ver := Bcs.u64At b (c.pos + 32)
      out := out.push ⟨id, ver, false⟩
      c := Sui.objRef b c
    -- unwrapped_then_deleted: Vec<ObjectRef>
    let nud := Bcs.length b c
    c := nud.cur
    for _ in [0:nud.val] do
      let id := b.extract c.pos (c.pos + 32)
      let ver := Bcs.u64At b (c.pos + 32)
      out := out.push ⟨id, ver, false⟩
      c := Sui.objRef b c
    -- wrapped: Vec<ObjectRef>
    let nw := Bcs.length b c
    c := nw.cur
    for _ in [0:nw.val] do
      let id := b.extract c.pos (c.pos + 32)
      let ver := Bcs.u64At b (c.pos + 32)
      out := out.push ⟨id, ver, true⟩
      c := Sui.objRef b c
    return out
  else
    -- TransactionEffectsV2
    let mut c := Bcs.enter t.cur
    c := Sui.executionStatus b c
    c := Sui.u64Struct b (Bcs.u64 b c) 4          -- epoch, gas_used
    c := Sui.digestNt b c                         -- tx_digest
    let g := Bcs.option b c
    c := if g.val == 1 then Bcs.u32 b g.cur else g.cur
    c := Sui.optDigestNt b c                      -- events_digest
    c := Sui.vecDigestNt b c                      -- dependencies
    let lamport := Bcs.u64At b c.pos
    c := Sui.u64Nt b c                            -- lamport_version
    let n := Bcs.length b c
    c := n.cur
    for _ in [0:n.val] do
      let id := b.extract c.pos (c.pos + 32)
      c := Bcs.enter (Sui.objectId b c)
      -- input_state
      let inT := Bcs.tag b (Bcs.enter c) 2
      let existed := inT.val == 1
      c := if inT.val == 0 then Bcs.leave inT.cur
           else Bcs.leave (Sui.owner b (Sui.digestNt b (Sui.u64Nt b inT.cur)))
      -- output_state
      let outT := Bcs.tag b (Bcs.enter c) 4
      let outNotExist := outT.val == 0
      c := Sui.objectOut b c
      -- id_operation: 0 None, 1 Created, 2 Deleted
      let idOp := Bcs.tag b (Bcs.enter c) 3
      c := Bcs.leave (Bcs.leave idOp.cur)
      if outNotExist then
        if idOp.val == 2 then
          out := out.push ⟨id, lamport, false⟩
        else if existed && idOp.val == 0 then
          out := out.push ⟨id, lamport, true⟩
    return out

structure PendingObjOp where
  kind : UInt8
  id : ByteArray
  version : UInt64
  digest : ByteArray
  logOff : UInt64
  payloadLen : UInt32
  deriving Inhabited

/-- Applies a verified checkpoint blob (`0x01 ++ BCS(CheckpointData)`) and its `Sui.Index`
to the store using a single coalesced `objects.log` write + checkpoint write, optionally
`fsync`ing both logs when `durable` is true, and refreshes `mmap` mappings for zero-copy reads. -/
def applyCheckpointDurable (s0 : Store) (blob : ByteArray) (idx : Sui.Index) (durable : Bool) : IO Store := do
  let mut estBytes : Nat := 0
  for i in [0:idx.txs.size] do
    let tx := idx.txs[i]!
    for k in [0:tx.outCount] do
      let sp := idx.objs[tx.outFirst + k]!
      estBytes := estBytes + objHdrLen + (sp.stop - sp.off) + 4
    estBytes := estBytes + (objHdrLen + 4) * 2
  let baseOff := s0.objLogSize
  let mut objBatch := ByteArray.emptyWithCapacity estBytes
  let mut ops : Array PendingObjOp := Array.emptyWithCapacity (idx.objs.size + idx.txs.size)
  for i in [0:idx.txs.size] do
    let tx := idx.txs[i]!
    for k in [0:tx.outCount] do
      let sp := idx.objs[tx.outFirst + k]!
      let raw := sp.bytes blob
      let okKey := objectKey raw
      if okKey.ok then
        let dig := Sui.objectDigest blob sp
        let recOff := baseOff + objBatch.size.toUInt64
        objBatch := appendObjRecordTo objBatch recKindPut okKey.id okKey.version dig raw
        ops := ops.push ⟨recKindPut, okKey.id, okKey.version, dig, recOff, raw.size.toUInt32⟩
    let rems := parseEffectsRemovals blob tx.effects
    for j in [0:rems.size] do
      let r := rems[j]!
      let recOff := baseOff + objBatch.size.toUInt64
      if r.wrapped then
        objBatch := appendObjRecordTo objBatch recKindWrap r.id r.version wrappedDigest ByteArray.empty
        ops := ops.push ⟨recKindWrap, r.id, r.version, wrappedDigest, recOff, 0⟩
      else
        objBatch := appendObjRecordTo objBatch recKindDelete r.id r.version zero32 ByteArray.empty
        ops := ops.push ⟨recKindDelete, r.id, r.version, zero32, recOff, 0⟩
  let mut s := s0
  let mut objSynced := false
  if objBatch.size > 0 then
    if durable && s.onDisk && Fast.compiled && s.hasIoRing then
      let wr ← Net.IoUring.submitWriteAndFsync s.ioRing s.objWrFd objBatch 0xFFFFFFFFFFFFFFFF
      s := { s with ioRing := wr.ring }
      if wr.ok && wr.written == objBatch.size then
        s := { s with objLogSize := s.objLogSize + objBatch.size.toUInt64 }
        objSynced := true
      else if wr.ok && wr.written > 0 then
        -- Partial write via io_uring: finish the remaining tail via writeFully
        let tail := objBatch.extract wr.written objBatch.size
        let okTail ← Sys.writeFully s.objWrFd tail
        if !okTail then return s0
        s := { s with objLogSize := s.objLogSize + objBatch.size.toUInt64 }
      else
        let (okObj, s1) ← appendObjLog s objBatch
        if !okObj then return s0
        s := s1
    else
      let (okObj, s1) ← appendObjLog s objBatch
      if !okObj then return s0
      s := s1
    for i in [0:ops.size] do
      let op := ops[i]!
      s := applyObjIndex s op.kind op.id op.version op.digest op.logOff op.payloadLen
  let sm := Sui.Summary.parse blob idx.summary
  let cpOff := s.cpLogSize
  let cpRec := encodeCpRecord sm.sequenceNumber sm.epoch blob
  let mut cpSynced := false
  if durable && s.onDisk && Fast.compiled && s.hasIoRing then
    let wr ← Net.IoUring.submitWriteAndFsync s.ioRing s.cpWrFd cpRec 0xFFFFFFFFFFFFFFFF
    s := { s with ioRing := wr.ring }
    if wr.ok && wr.written == cpRec.size then
      s := { s with cpLogSize := s.cpLogSize + cpRec.size.toUInt64 }
      cpSynced := true
    else if wr.ok && wr.written > 0 then
      let tail := cpRec.extract wr.written cpRec.size
      let okTail ← Sys.writeFully s.cpWrFd tail
      if !okTail then return s
      s := { s with cpLogSize := s.cpLogSize + cpRec.size.toUInt64 }
    else
      let (okCp, s2) ← appendCpLog s cpRec
      if !okCp then return s
      s := s2
  else
    let (okCp, s2) ← appendCpLog s cpRec
    if !okCp then return s
    s := s2
  let cps := s.cps.upsert ⟨sm.sequenceNumber, sm.epoch, cpOff, blob.size.toUInt32⟩
  let newHead := if !s.hasHead || sm.sequenceNumber > s.headSeq then sm.sequenceNumber else s.headSeq
  let newEpoch := if !s.hasHead || sm.epoch > s.epoch then sm.epoch else s.epoch
  s := { s with cps := cps, hasHead := true, headSeq := newHead, epoch := newEpoch }
  if durable && s.onDisk && Fast.compiled then
    if !objSynced then Sys.fsync s.objWrFd
    if !cpSynced then Sys.fsync s.cpWrFd
  remap s

/-- Applies a verified checkpoint blob (`0x01 ++ BCS(CheckpointData)`) and its `Sui.Index`
to the store: coalesces all output object / delete / wrap records into a single `objects.log`
write, appends the checkpoint record, updates the running ECMH live object set digest, and
refreshes `mmap` mappings. -/
def applyCheckpoint (s0 : Store) (blob : ByteArray) (idx : Sui.Index) : IO Store :=
  applyCheckpointDurable s0 blob idx false

-- ------------------------------------------------------------------ GlobalStateHasher (exec-state-hash)

structure KeyRef where
  id : ByteArray
  version : UInt64
  deriving Inhabited

/-- Result of Sui's `GlobalStateHasher::accumulate_effects` over one checkpoint. -/
structure CheckpointHash where
  acc : Ecmh.Accumulator
  lookups : Array KeyRef
  missing : Array KeyRef
  deriving Inhabited

/-- Lightweight local object table `(id, version) -> digest` for a single checkpoint's objects. -/
structure LocalObjEntry where
  id : ByteArray
  version : UInt64
  digest : ByteArray
  deriving Inhabited

structure LocalObjTable where
  slots : Array Nat
  entries : Array LocalObjEntry
  deriving Inhabited

def LocalObjTable.create (cap : Nat) : LocalObjTable :=
  let c := nextPow2 cap
  ⟨Array.replicate c 0, Array.emptyWithCapacity (c / 2)⟩

def LocalObjTable.rehash (t : LocalObjTable) : LocalObjTable := Id.run do
  let newCap := t.slots.size * 2
  let mask := (newCap - 1).toUInt64
  let mut slots := Array.replicate newCap 0
  for i in [0:t.entries.size] do
    let e := t.entries[i]!
    let mut slot := (hashIdVer e.id e.version &&& mask).toNat
    while slots[slot]! != 0 do
      slot := ((slot.toUInt64 + 1) &&& mask).toNat
    slots := slots.set! slot (i + 1)
  return { t with slots := slots }

def LocalObjTable.insert (t0 : LocalObjTable) (id : ByteArray) (ver : UInt64) (dig : ByteArray) : LocalObjTable := Id.run do
  let mut t := if (t0.entries.size + 1) * 5 >= t0.slots.size * 3 then t0.rehash else t0
  let mask := (t.slots.size - 1).toUInt64
  let mut slot := (hashIdVer id ver &&& mask).toNat
  for _ in [0:t.slots.size] do
    let s := t.slots[slot]!
    if s == 0 then
      let idx := t.entries.size
      return ⟨t.slots.set! slot (idx + 1), t.entries.push ⟨id, ver, dig⟩⟩
    let idx := s - 1
    let cur := t.entries[idx]!
    if cur.version == ver && Fast.sameAt cur.id 0 id 0 32 then
      return t
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return t

def LocalObjTable.find (t : LocalObjTable) (id : ByteArray) (ver : UInt64) : Option ByteArray := Id.run do
  let mask := (t.slots.size - 1).toUInt64
  let mut slot := (hashIdVer id ver &&& mask).toNat
  for _ in [0:t.slots.size] do
    let s := t.slots[slot]!
    if s == 0 then return none
    let cur := t.entries[s - 1]!
    if cur.version == ver && Fast.sameAt cur.id 0 id 0 32 then
      return some cur.digest
    slot := ((slot.toUInt64 + 1) &&& mask).toNat
  return none

def arrayContainsId (arr : Array ByteArray) (id : ByteArray) : Bool := Id.run do
  for i in [0:arr.size] do
    if Fast.sameAt arr[i]! 0 id 0 32 then return true
  return false

/-- Computes Sui's `GlobalStateHasher::accumulate_effects` over one checkpoint blob.
`path`: `1` = v1 (legacy wrapped tombstones + lookups), `2` = v2 (`simplified_unwrap_then_delete`),
`3` = v3 (`enable_effects_v2`, reads `changed_objects` in place). -/
def accumulateCheckpoint (path : Nat) (blob : ByteArray) (idx : Sui.Index) : CheckpointHash := Id.run do
  let mut acc := Ecmh.empty
  let mut lookups : Array KeyRef := #[]
  let mut missing : Array KeyRef := #[]
  if path == 3 then
    -- V3 path: scan Effects V2 changed_objects in place
    let mut remAcc := Ecmh.empty
    for i in [0:idx.txs.size] do
      let sp := idx.txs[i]!.effects
      let t := Bcs.tag blob (Bcs.enter (Bcs.start sp.off)) 2
      if t.cur.err == 0 && t.val == 1 then
        let mut c := Bcs.enter t.cur
        c := Sui.executionStatus blob c
        c := Sui.u64Struct blob (Bcs.u64 blob c) 4
        c := Sui.digestNt blob c
        let g := Bcs.option blob c
        c := if g.val == 1 then Bcs.u32 blob g.cur else g.cur
        c := Sui.optDigestNt blob c
        c := Sui.vecDigestNt blob c
        c := Sui.u64Nt blob c
        let n := Bcs.length blob c
        c := n.cur
        for _ in [0:n.val] do
          c := Bcs.enter (Sui.objectId blob c)
          let inT := Bcs.tag blob (Bcs.enter c) 2
          let mut existed := false
          if inT.val == 0 then
            c := Bcs.leave inT.cur
          else
            let c1 := Sui.u64Nt blob inT.cur
            -- digestNt: length byte 32 + 32 bytes
            let inDig := blob.extract (c1.pos + 1) (c1.pos + 33)
            remAcc := Ecmh.insert remAcc inDig
            existed := true
            c := Bcs.leave (Sui.owner blob (Sui.digestNt blob c1))
          let outT := Bcs.tag blob (Bcs.enter c) 4
          let mut hasWritten := false
          let mut writtenDig := zero32
          let mut isPkg := false
          if outT.val == 1 then
            hasWritten := true
            writtenDig := blob.extract (outT.cur.pos + 1) (outT.cur.pos + 33)
          else if outT.val == 2 then
            hasWritten := true
            isPkg := true
            writtenDig := blob.extract (outT.cur.pos + 9) (outT.cur.pos + 41)
          c := Sui.objectOut blob c
          let idOp := Bcs.tag blob (Bcs.enter c) 3
          c := Bcs.leave (Bcs.leave idOp.cur)
          if hasWritten then
            let counted := existed || idOp.val == 1 || (!isPkg && idOp.val == 0)
            if counted then
              acc := Ecmh.insert acc writtenDig
    acc := Ecmh.diff acc remAcc
    return ⟨acc, lookups, missing⟩
  else
    -- Legacy V1 / V2 path: build checkpoint-local object table
    let mut tbl := LocalObjTable.create (nextPow2 (idx.objs.size * 2 + 16))
    for i in [0:idx.objs.size] do
      let sp := idx.objs[i]!
      let k := objectKeySlice blob sp.off sp.stop
      if k.ok then
        tbl := tbl.insert k.id k.version (Sui.objectDigest blob sp)
    -- Pass 1: inserts + wrapped tombstones (v1)
    for i in [0:idx.txs.size] do
      let sp := idx.txs[i]!.effects
      let t := Bcs.tag blob (Bcs.enter (Bcs.start sp.off)) 2
      if t.cur.err == 0 && t.val == 0 then
        let mut c := Bcs.enter t.cur
        c := Sui.executionStatus blob c
        c := Sui.u64Struct blob (Bcs.u64 blob c) 4
        c := Sui.vecFixed blob c 40
        c := Sui.vecObjRef blob c
        c := Sui.digestNt blob c
        -- created, mutated, unwrapped: Vec<(ObjectRef, Owner)>
        for _ in [0:3] do
          let nv := Bcs.length blob c
          c := nv.cur
          for _ in [0:nv.val] do
            let dig := blob.extract (c.pos + 41) (c.pos + 73)
            acc := Ecmh.insert acc dig
            c := Sui.owner blob (Sui.objRef blob c)
        if path == 1 then
          c := Sui.vecObjRef blob c -- deleted
          c := Sui.vecObjRef blob c -- unwrapped_then_deleted
          let nw := Bcs.length blob c
          c := nw.cur
          for _ in [0:nw.val] do
            let id := blob.extract c.pos (c.pos + 32)
            let ver := Bcs.u64At blob (c.pos + 32)
            acc := Ecmh.insert acc (wrappedObjectBytes id ver)
            c := Sui.objRef blob c
      else if t.cur.err == 0 && t.val == 1 then
        let mut c := Bcs.enter t.cur
        c := Sui.executionStatus blob c
        c := Sui.u64Struct blob (Bcs.u64 blob c) 4
        c := Sui.digestNt blob c
        let g := Bcs.option blob c
        c := if g.val == 1 then Bcs.u32 blob g.cur else g.cur
        c := Sui.optDigestNt blob c
        c := Sui.vecDigestNt blob c
        let lamport := Bcs.u64At blob c.pos
        c := Sui.u64Nt blob c
        let n := Bcs.length blob c
        c := n.cur
        for _ in [0:n.val] do
          let id := blob.extract c.pos (c.pos + 32)
          c := Bcs.enter (Sui.objectId blob c)
          let inT := Bcs.tag blob (Bcs.enter c) 2
          let existed := inT.val == 1
          c := if inT.val == 0 then Bcs.leave inT.cur
               else Bcs.leave (Sui.owner blob (Sui.digestNt blob (Sui.u64Nt blob inT.cur)))
          let outT := Bcs.tag blob (Bcs.enter c) 4
          let outTag := outT.val
          let mut writtenDig := zero32
          if outTag == 1 then
            writtenDig := blob.extract (outT.cur.pos + 1) (outT.cur.pos + 33)
          else if outTag == 2 then
            writtenDig := blob.extract (outT.cur.pos + 9) (outT.cur.pos + 41)
          c := Sui.objectOut blob c
          let idOp := Bcs.tag blob (Bcs.enter c) 3
          c := Bcs.leave (Bcs.leave idOp.cur)
          if outTag == 1 && (existed || idOp.val != 2) then
            acc := Ecmh.insert acc writtenDig
          else if outTag == 2 && (existed || idOp.val == 1) then
            acc := Ecmh.insert acc writtenDig
          else if path == 1 && existed && outTag == 0 && idOp.val == 0 then
            acc := Ecmh.insert acc (wrappedObjectBytes id lamport)

    -- Pass 2: removals from modified_at_versions + v1 history lookups
    for i in [0:idx.txs.size] do
      let sp := idx.txs[i]!.effects
      let t := Bcs.tag blob (Bcs.enter (Bcs.start sp.off)) 2
      if t.cur.err == 0 && t.val == 0 then
        let mut c := Bcs.enter t.cur
        c := Sui.executionStatus blob c
        c := Sui.u64Struct blob (Bcs.u64 blob c) 4
        let modAtPos := c.pos
        let nMod := Bcs.length blob c
        c := Sui.vecFixed blob c 40
        c := Sui.vecObjRef blob c -- shared
        c := Sui.digestNt blob c  -- tx_digest
        c := Sui.vecRefOwner blob c -- created
        c := Sui.vecRefOwner blob c -- mutated
        -- unwrapped
        let mut unwrIds : Array ByteArray := #[]
        let mut unwrKeys : Array KeyRef := #[]
        let nu := Bcs.length blob c
        c := nu.cur
        for _ in [0:nu.val] do
          let id := blob.extract c.pos (c.pos + 32)
          let ver := Bcs.u64At blob (c.pos + 32)
          unwrIds := unwrIds.push id
          unwrKeys := unwrKeys.push ⟨id, ver⟩
          c := Sui.owner blob (Sui.objRef blob c)
        c := Sui.vecObjRef blob c -- deleted
        -- unwrapped_then_deleted
        let mut utdIds : Array ByteArray := #[]
        let mut utdKeys : Array KeyRef := #[]
        let nutd := Bcs.length blob c
        c := nutd.cur
        for _ in [0:nutd.val] do
          let id := blob.extract c.pos (c.pos + 32)
          let ver := Bcs.u64At blob (c.pos + 32)
          utdIds := utdIds.push id
          utdKeys := utdKeys.push ⟨id, ver⟩
          c := Sui.objRef blob c
        -- Now iterate modified_at_versions
        let mut mp := (Bcs.length blob (Bcs.start modAtPos)).cur.pos
        for _ in [0:nMod.val] do
          let id := blob.extract mp (mp + 32)
          let ver := Bcs.u64At blob (mp + 32)
          mp := mp + 40
          let skip := arrayContainsId utdIds id || (path == 1 && arrayContainsId unwrIds id)
          if !skip then
            match tbl.find id ver with
            | some dig => acc := Ecmh.remove acc dig
            | none => missing := missing.push ⟨id, ver⟩
        if path == 1 then
          for k in [0:unwrKeys.size] do
            lookups := lookups.push unwrKeys[k]!
          for k in [0:utdKeys.size] do
            lookups := lookups.push utdKeys[k]!
      else if t.cur.err == 0 && t.val == 1 then
        let mut c := Bcs.enter t.cur
        c := Sui.executionStatus blob c
        c := Sui.u64Struct blob (Bcs.u64 blob c) 4
        c := Sui.digestNt blob c
        let g := Bcs.option blob c
        c := if g.val == 1 then Bcs.u32 blob g.cur else g.cur
        c := Sui.optDigestNt blob c
        c := Sui.vecDigestNt blob c
        let lamport := Bcs.u64At blob c.pos
        c := Sui.u64Nt blob c
        let n := Bcs.length blob c
        c := n.cur
        let mut unwrIds : Array ByteArray := #[]
        let mut existKeys : Array KeyRef := #[]
        let mut unwrKeys : Array KeyRef := #[]
        for _ in [0:n.val] do
          let id := blob.extract c.pos (c.pos + 32)
          c := Bcs.enter (Sui.objectId blob c)
          let inT := Bcs.tag blob (Bcs.enter c) 2
          let existed := inT.val == 1
          let inVer := if existed then Bcs.u64At blob inT.cur.pos else 0
          c := if inT.val == 0 then Bcs.leave inT.cur
               else Bcs.leave (Sui.owner blob (Sui.digestNt blob (Sui.u64Nt blob inT.cur)))
          let outT := Bcs.tag blob (Bcs.enter c) 4
          let outTag := outT.val
          c := Sui.objectOut blob c
          let idOp := Bcs.tag blob (Bcs.enter c) 3
          c := Bcs.leave (Bcs.leave idOp.cur)
          if existed then
            existKeys := existKeys.push ⟨id, inVer⟩
          else
            let isUnwrap := (outTag == 1 && idOp.val == 0) || (outTag == 0 && idOp.val == 2)
            if isUnwrap then
              unwrIds := unwrIds.push id
              unwrKeys := unwrKeys.push ⟨id, lamport⟩
        for k in [0:existKeys.size] do
          let kr := existKeys[k]!
          if !(path == 1 && arrayContainsId unwrIds kr.id) then
            match tbl.find kr.id kr.version with
            | some dig => acc := Ecmh.remove acc dig
            | none => missing := missing.push kr
        if path == 1 then
          for k in [0:unwrKeys.size] do
            lookups := lookups.push unwrKeys[k]!
    return ⟨acc, lookups, missing⟩

end Sui.Store
