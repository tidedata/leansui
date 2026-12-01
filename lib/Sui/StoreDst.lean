import Fast
import Crypto.Crc32c
import Sui.StoreChunk

/-!
# Deterministic Storage Crash & Fault-Injection Simulator (`DST`)

Pure-Lean 4 deterministic simulation testing engine modeled on `zui/src/store/sim.zig`
and `zui/src/store/dst.zig`:

- **CRC-32C-framed WAL records (`"WAL1"`)** carrying compressed `Sui.StoreChunk` payloads:
  - `[0..4)`   magic `"WAL1"` (`0x314C4157`, LE)
  - `[4..12)`  `seq : UInt64` (checkpoint sequence number, LE)
  - `[12..20)` `epoch : UInt64` (LE)
  - `[20..24)` `payloadLen : UInt32` (LE)
  - `[24 .. 24 + payloadLen)` payload bytes (e.g. `"ZCHK"` chunk frame)
  - `[24 + payloadLen .. 28 + payloadLen)` CRC-32C over header + payload
- **Simulated Disk (`SimDisk`)** with volatile page cache (`cache`), durable platter (`disk`),
  unsynced pending write queue (`pending`), and `fsync` barrier.
- **Deterministic SplitMix64 PRNG (`DstRng`)** and 6-mode fault injector (`FaultKind`):
  `tornWrite`, `lostWrite`, `reorderedWrite`, `bitFlip`, `crashBeforeFsync`, `crashAfterFsync`.
- **Workload Verifier (`runDstWorkload`)**: runs N randomized write / fsync / `kill -9` crash /
  recovery cycles and checks durability, prefix-atomicity, monotonic watermark recovery, and
  zero corrupted committed records after every crash.
-/

namespace Sui.StoreDst

-- ------------------------------------------------------------------ WAL Record Framing

def walMagic     : UInt32 := 0x314C4157 -- "WAL1"
def walHdrLen    : Nat    := 24         -- 4 magic + 8 seq + 8 epoch + 4 payloadLen
def walFooterLen : Nat    := 4          -- 4 CRC-32C
def walMinLen    : Nat    := walHdrLen + walFooterLen

structure WalRecord where
  seq     : UInt64
  epoch   : UInt64
  payload : ByteArray
  deriving Inhabited

/-- Encodes one CRC-32C-framed WAL record (`"WAL1"` + seq + epoch + payloadLen + payload + CRC-32C). -/
def encodeWalRecord (seq epoch : UInt64) (payload : ByteArray) : ByteArray :=
  let b := ByteArray.emptyWithCapacity (walMinLen + payload.size)
  let b := Fast.push32 b walMagic.toUInt64
  let b := Fast.push64 b seq
  let b := Fast.push64 b epoch
  let b := Fast.push32 b payload.size.toUInt64
  let body := b ++ payload
  let crc := Crc32c.hash body
  Fast.push32 body crc.toUInt64

/-- Decodes and strictly verifies one CRC-32C-framed WAL record starting at `off` in `buf`.
Returns `some (record, nextOff)` iff bounds, magic `"WAL1"`, and CRC-32C all match. -/
def decodeWalRecordAt (buf : ByteArray) (off : Nat) : Option (WalRecord × Nat) :=
  if off + walMinLen > buf.size then none
  else if Fast.le32 buf off != walMagic.toUInt64 then none
  else
    let seq := Fast.le64 buf (off + 4)
    let epoch := Fast.le64 buf (off + 12)
    let plen := (Fast.le32 buf (off + 20)).toNat
    let bodyLen := walHdrLen + plen
    let recLen := bodyLen + walFooterLen
    if off + recLen > buf.size then none
    else
      let wantCrc := Fast.le32 buf (off + bodyLen)
      let gotCrc := (Crc32c.hashSlice buf off bodyLen).toUInt64
      if wantCrc != gotCrc then none
      else
        let payload := buf.extract (off + walHdrLen) (off + bodyLen)
        some (⟨seq, epoch, payload⟩, off + recLen)

structure RecoveryResult where
  records       : Array WalRecord
  validBytes    : Nat
  hasHead       : Bool
  headSeq       : UInt64
  truncatedTail : Bool
  deriving Inhabited

/-- Crash-recovery scanner: reads the longest contiguous valid, CRC-32C-verified, strictly
monotonic prefix of WAL records starting at offset 0. Stops cleanly at the first torn, truncated,
bad-magic, out-of-order, or CRC-mismatched record. -/
def recoverWalPrefix (buf : ByteArray) : RecoveryResult := Id.run do
  let mut records : Array WalRecord := #[]
  let mut off : Nat := 0
  let mut hasHead : Bool := false
  let mut headSeq : UInt64 := 0
  for _ in [0:buf.size] do
    if off >= buf.size then break
    match decodeWalRecordAt buf off with
    | none => break
    | some (rec, nextOff) =>
      if hasHead && rec.seq <= headSeq then
        break
      records := records.push rec
      hasHead := true
      headSeq := rec.seq
      off := nextOff
  return ⟨records, off, hasHead, headSeq, off < buf.size⟩

-- ------------------------------------------------------------------ Deterministic SplitMix64 PRNG

structure DstRng where
  state : UInt64
  deriving Inhabited

def DstRng.seed (s : UInt64) : DstRng :=
  ⟨if s == 0 then 0x9e3779b97f4a7c15 else s⟩

/-- SplitMix64 step: deterministic bit-for-bit across `leanc` and official Lean 4. -/
def DstRng.next64 (r : DstRng) : UInt64 × DstRng :=
  let s := r.state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  let out := z ^^^ (z >>> 31)
  (out, ⟨s⟩)

def DstRng.nextRange (r : DstRng) (bound : Nat) : Nat × DstRng :=
  if bound == 0 then (0, r)
  else
    let (v, r1) := r.next64
    (v.toNat % bound, r1)

-- ------------------------------------------------------------------ Fault Kinds & Simulated Disk

inductive FaultKind where
  | tornWrite
  | lostWrite
  | reorderedWrite
  | bitFlip
  | crashBeforeFsync
  | crashAfterFsync
  deriving Inhabited

def FaultKind.code (k : FaultKind) : UInt8 :=
  match k with
  | .tornWrite => 0
  | .lostWrite => 1
  | .reorderedWrite => 2
  | .bitFlip => 3
  | .crashBeforeFsync => 4
  | .crashAfterFsync => 5

def FaultKind.name (k : FaultKind) : String :=
  match k with
  | .tornWrite => "tornWrite"
  | .lostWrite => "lostWrite"
  | .reorderedWrite => "reorderedWrite"
  | .bitFlip => "bitFlip"
  | .crashBeforeFsync => "crashBeforeFsync"
  | .crashAfterFsync => "crashAfterFsync"

def DstRng.nextFault (r : DstRng) : FaultKind × DstRng :=
  let (n, r1) := r.nextRange 6
  let k :=
    if n == 0 then FaultKind.tornWrite
    else if n == 1 then FaultKind.lostWrite
    else if n == 2 then FaultKind.reorderedWrite
    else if n == 3 then FaultKind.bitFlip
    else if n == 4 then FaultKind.crashBeforeFsync
    else FaultKind.crashAfterFsync
  (k, r1)

structure PendingWrite where
  off  : Nat
  data : ByteArray
  deriving Inhabited

structure SimDisk where
  cache          : ByteArray
  disk           : ByteArray
  syncedBytes    : Nat
  pending        : Array PendingWrite
  fsyncCount     : Nat
  crashCount     : Nat
  faultsInjected : Nat
  deriving Inhabited

def SimDisk.empty : SimDisk :=
  ⟨ByteArray.empty, ByteArray.empty, 0, #[], 0, 0, 0⟩

/-- Appends bytes to the volatile page cache and queues an unsynced pending write.
Does NOT touch durable `disk` until `fsync` or crash partial write-back. -/
def SimDisk.appendWrite (d : SimDisk) (data : ByteArray) : SimDisk :=
  let off := d.cache.size
  { d with
    cache := d.cache ++ data,
    pending := d.pending.push ⟨off, data⟩
  }

/-- Durable `fsync` barrier: flushes all volatile page-cache bytes onto the platter. -/
def SimDisk.fsync (d : SimDisk) : SimDisk :=
  { d with
    disk := d.cache,
    syncedBytes := d.cache.size,
    pending := #[],
    fsyncCount := d.fsyncCount + 1
  }

/-- Truncates torn tail after recovery to `validBytes` and syncs platter & cache cleanly. -/
def SimDisk.truncateAndSync (d : SimDisk) (validBytes : Nat) : SimDisk :=
  let cut := if validBytes <= d.disk.size then validBytes else d.disk.size
  let clean := d.disk.extract 0 cut
  { d with
    cache := clean,
    disk := clean,
    syncedBytes := clean.size,
    pending := #[],
    fsyncCount := d.fsyncCount + 1
  }

/-- Writes `data` at offset `off` onto `img`, zero-filling any gap past `img.size`. -/
def writeAtOverlay (img : ByteArray) (off : Nat) (data : ByteArray) : ByteArray := Id.run do
  let endPos := off + data.size
  let newLen := if endPos > img.size then endPos else img.size
  let mut out := img
  if newLen > out.size then
    out := Fast.pushZeros out (newLen - out.size)
  for i in [0:data.size] do
    out := out.set! (off + i) data[i]!
  return out

/-- Flips bits at `byteOff` using `xorMask` inside `buf` (no-op if out of bounds). -/
def flipByteAt (buf : ByteArray) (byteOff : Nat) (xorMask : UInt8) : ByteArray :=
  if byteOff < buf.size then
    let mask := if xorMask == 0 then (1 : UInt8) else xorMask
    buf.set! byteOff (buf[byteOff]! ^^^ mask)
  else
    buf

/-- Injects a deterministic durable bit-flip onto the platter (for latent sector error tests). -/
def SimDisk.corruptDurableByte (d : SimDisk) (byteOff : Nat) (xorMask : UInt8) : SimDisk :=
  let bad := flipByteAt d.disk byteOff xorMask
  { d with disk := bad, cache := bad, faultsInjected := d.faultsInjected + 1 }

/-- Injects a crash fault `kind` into `d` using `rng`, simulating power loss / `kill -9`.
Every fault except `corruptDurableByte` preserves the already-fsynced durable prefix
`d.disk[0 .. d.syncedBytes)` untouched, while applying torn/lost/reordered/flipped unsynced writes
in `[d.syncedBytes ..)` and resetting volatile `cache := newDisk`. -/
def SimDisk.injectFault (d : SimDisk) (kind : FaultKind) (rng0 : DstRng) : SimDisk × DstRng := Id.run do
  let mut rng := rng0
  match kind with
  | .lostWrite =>
    -- All unsynced writes vanish; durable platter survives intact
    return ({ d with
      cache := d.disk,
      pending := #[],
      crashCount := d.crashCount + 1,
      faultsInjected := d.faultsInjected + 1
    }, rng)
  | .crashAfterFsync =>
    -- Fsync completes before power loss; every committed byte survives
    let synced := d.fsync
    return ({ synced with
      cache := synced.disk,
      crashCount := synced.crashCount + 1,
      faultsInjected := synced.faultsInjected + 1
    }, rng)
  | .tornWrite =>
    let mut platter := d.disk
    if d.pending.size > 0 then
      let pw := d.pending[0]!
      if pw.data.size > 1 then
        let (cutOff, rng1) := rng.nextRange (pw.data.size - 1)
        rng := rng1
        let tearLen := cutOff + 1
        platter := writeAtOverlay platter pw.off (pw.data.extract 0 tearLen)
    return ({ d with
      disk := platter,
      cache := platter,
      pending := #[],
      crashCount := d.crashCount + 1,
      faultsInjected := d.faultsInjected + 1
    }, rng)
  | .reorderedWrite =>
    let mut platter := d.disk
    if d.pending.size >= 2 then
      -- Persist the LAST unsynced write while dropping earlier unsynced writes (gap zero-filled!)
      let lastPw := d.pending[d.pending.size - 1]!
      platter := writeAtOverlay platter lastPw.off lastPw.data
    else if d.pending.size == 1 then
      let pw := d.pending[0]!
      if pw.data.size > 2 then
        let half := pw.data.size / 2
        platter := writeAtOverlay platter (pw.off + half) (pw.data.extract half pw.data.size)
    return ({ d with
      disk := platter,
      cache := platter,
      pending := #[],
      crashCount := d.crashCount + 1,
      faultsInjected := d.faultsInjected + 1
    }, rng)
  | .bitFlip =>
    let mut platter := d.disk
    if d.pending.size > 0 then
      let pw := d.pending[0]!
      if pw.data.size > 0 then
        let (pos, rng1) := rng.nextRange pw.data.size
        let (bit, rng2) := rng1.nextRange 8
        rng := rng2
        let mask : UInt8 := (1 : UInt8) <<< bit.toUInt8
        let corrupted := flipByteAt pw.data pos mask
        platter := writeAtOverlay platter pw.off corrupted
    return ({ d with
      disk := platter,
      cache := platter,
      pending := #[],
      crashCount := d.crashCount + 1,
      faultsInjected := d.faultsInjected + 1
    }, rng)
  | .crashBeforeFsync =>
    -- Arbitrary subset of unsynced writes lands (whole, torn, or dropped) before power loss
    let mut platter := d.disk
    for i in [0:d.pending.size] do
      let pw := d.pending[i]!
      let (choice, rng1) := rng.nextRange 3
      rng := rng1
      if choice == 0 then
        -- dropped
        pure ()
      else if choice == 1 && pw.data.size > 1 then
        -- torn prefix
        let (cutOff, rng2) := rng.nextRange (pw.data.size - 1)
        rng := rng2
        platter := writeAtOverlay platter pw.off (pw.data.extract 0 (cutOff + 1))
      else
        -- persisted whole
        platter := writeAtOverlay platter pw.off pw.data
    return ({ d with
      disk := platter,
      cache := platter,
      pending := #[],
      crashCount := d.crashCount + 1,
      faultsInjected := d.faultsInjected + 1
    }, rng)

-- ------------------------------------------------------------------ Deterministic Workload Simulator

structure ModelEntry where
  seq        : UInt64
  epoch      : UInt64
  codec      : UInt8
  logical    : ByteArray
  chunkFrame : ByteArray
  deriving Inhabited

structure DstReport where
  ok                 : Bool
  err                : String
  seed               : UInt64
  cycles             : Nat
  totalWrites        : Nat
  ackedCommits       : Nat
  totalCrashes       : Nat
  totalRecoveries    : Nat
  corruptedCommitted : Nat
  tornTailsTruncated : Nat
  inFlightSurvived   : Nat
  inFlightLost       : Nat
  finalWatermark     : UInt64
  tornFaults         : Nat
  lostFaults         : Nat
  reorderedFaults    : Nat
  bitFlipFaults      : Nat
  beforeFsyncFaults  : Nat
  afterFsyncFaults   : Nat
  deriving Inhabited

/-- Builds a deterministic synthetic checkpoint logical payload of `len` bytes from `(seed, seq)`. -/
def makeSyntheticPayload (seed seq : UInt64) (len : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity len
  let mut r := DstRng.seed (seed ^^^ (seq * 0x9e3779b97f4a7c15))
  -- Mix compressible runs with pseudo-random bytes to exercise Raw, Snappy, and Zstd codecs
  for i in [0:len] do
    if i % 8 < 4 then
      b := b.push ((seq + (i / 8).toUInt64) &&& 0xFF).toUInt8
    else
      let (v, r1) := r.next64
      r := r1
      b := b.push (v &&& 0xFF).toUInt8
  return b

/-- Runs `cycles` deterministic write / fsync / crash / recovery cycles over `SimDisk` with
CRC-32C-framed WAL records wrapping `Sui.StoreChunk` compressed chunks (Raw, Snappy, Zstd).
Verifies after EVERY crash:
1. Durability: every `fsync`-acknowledged record is recovered intact (`rec.records.size >= acked.size`).
2. Prefix-atomicity: recovered records form an exact contiguous prefix of written records.
3. Zero corrupted committed records: every recovered WAL record & inner `StoreChunk` decodes
   byte-for-byte identically to the ground-truth model.
4. Monotonic watermark: recovered `headSeq >= prevAckedWatermark`. -/
def runDstWorkload (seed : UInt64) (cycles : Nat) : DstReport := Id.run do
  let mut rng := DstRng.seed seed
  let mut disk := SimDisk.empty
  let mut committed : Array ModelEntry := #[]
  let mut prevAckedWatermark : UInt64 := 0
  let mut hasAcked : Bool := false

  let mut totalWrites : Nat := 0
  let mut totalRecoveries : Nat := 0
  let mut corruptedCommitted : Nat := 0
  let mut tornTailsTruncated : Nat := 0
  let mut inFlightSurvived : Nat := 0
  let mut inFlightLost : Nat := 0
  let mut tornFaults : Nat := 0
  let mut lostFaults : Nat := 0
  let mut reorderedFaults : Nat := 0
  let mut bitFlipFaults : Nat := 0
  let mut beforeFsyncFaults : Nat := 0
  let mut afterFsyncFaults : Nat := 0

  for cyc in [0:cycles] do
    -- Decide batch size (1..3 checkpoints) in this cycle
    let (bDraw, rng1) := rng.nextRange 3
    rng := rng1
    let batchLen := bDraw + 1
    let ackedCountBefore := committed.size
    let mut fullModel := committed

    for k in [0:batchLen] do
      let nextSeq : UInt64 := (fullModel.size + 1).toUInt64
      let epoch : UInt64 := (nextSeq - 1) / 10
      let (lenDraw, rng2) := rng.nextRange 96
      rng := rng2
      let payLen := 24 + lenDraw
      let codec : UInt8 := ((cyc + k) % 3).toUInt8
      let logical := makeSyntheticPayload seed nextSeq payLen
      let chunkFrame := Sui.StoreChunk.encodeChunk (epoch + 1).toUInt32 nextSeq nextSeq codec logical
      let walRec := encodeWalRecord nextSeq epoch chunkFrame
      disk := disk.appendWrite walRec
      fullModel := fullModel.push ⟨nextSeq, epoch, codec, logical, chunkFrame⟩
      totalWrites := totalWrites + 1

    -- Draw a fault covering all 6 FaultKinds deterministically
    let (fault, rng3) :=
      if cyc < 6 then
        let fk :=
          if cyc == 0 then FaultKind.tornWrite
          else if cyc == 1 then FaultKind.lostWrite
          else if cyc == 2 then FaultKind.reorderedWrite
          else if cyc == 3 then FaultKind.bitFlip
          else if cyc == 4 then FaultKind.crashBeforeFsync
          else FaultKind.crashAfterFsync
        (fk, rng)
      else
        rng.nextFault
    rng := rng3

    match fault with
    | .tornWrite => tornFaults := tornFaults + 1
    | .lostWrite => lostFaults := lostFaults + 1
    | .reorderedWrite => reorderedFaults := reorderedFaults + 1
    | .bitFlip => bitFlipFaults := bitFlipFaults + 1
    | .crashBeforeFsync => beforeFsyncFaults := beforeFsyncFaults + 1
    | .crashAfterFsync => afterFsyncFaults := afterFsyncFaults + 1

    let ackedAfterFault :=
      match fault with
      | .crashAfterFsync => fullModel.size
      | _ => ackedCountBefore

    -- Inject crash fault
    let (crashedDisk, rng4) := disk.injectFault fault rng
    disk := crashedDisk
    rng := rng4

    -- Recover from crashed platter
    let recRes := recoverWalPrefix disk.disk
    totalRecoveries := totalRecoveries + 1
    if recRes.truncatedTail then
      tornTailsTruncated := tornTailsTruncated + 1

    -- Invariant 1: Durability of all acknowledged commits
    if recRes.records.size < ackedAfterFault then
      return ⟨false, "durability violation: acknowledged commit lost after crash",
        seed, cyc + 1, totalWrites, committed.size, disk.crashCount, totalRecoveries,
        corruptedCommitted, tornTailsTruncated, inFlightSurvived, inFlightLost,
        prevAckedWatermark, tornFaults, lostFaults, reorderedFaults, bitFlipFaults,
        beforeFsyncFaults, afterFsyncFaults⟩

    -- Invariant 2: No phantom records beyond written model
    if recRes.records.size > fullModel.size then
      return ⟨false, "prefix violation: more records recovered than written",
        seed, cyc + 1, totalWrites, committed.size, disk.crashCount, totalRecoveries,
        corruptedCommitted, tornTailsTruncated, inFlightSurvived, inFlightLost,
        prevAckedWatermark, tornFaults, lostFaults, reorderedFaults, bitFlipFaults,
        beforeFsyncFaults, afterFsyncFaults⟩

    -- Invariant 3: Exact prefix-atomicity & zero corrupted records (WAL + inner StoreChunk)
    for j in [0:recRes.records.size] do
      let got := recRes.records[j]!
      let want := fullModel[j]!
      let dec := Sui.StoreChunk.decodeChunk got.payload
      if got.seq != want.seq || got.epoch != want.epoch || got.payload != want.chunkFrame ||
         !dec.ok || dec.payload != want.logical then
        corruptedCommitted := corruptedCommitted + 1
        return ⟨false, "corrupted committed record detected on recovery",
          seed, cyc + 1, totalWrites, committed.size, disk.crashCount, totalRecoveries,
          corruptedCommitted, tornTailsTruncated, inFlightSurvived, inFlightLost,
          prevAckedWatermark, tornFaults, lostFaults, reorderedFaults, bitFlipFaults,
          beforeFsyncFaults, afterFsyncFaults⟩

    -- Invariant 4: Monotonic recovered watermark
    if hasAcked && (!recRes.hasHead || recRes.headSeq < prevAckedWatermark) then
      return ⟨false, "watermark regressed after crash recovery",
        seed, cyc + 1, totalWrites, committed.size, disk.crashCount, totalRecoveries,
        corruptedCommitted, tornTailsTruncated, inFlightSurvived, inFlightLost,
        prevAckedWatermark, tornFaults, lostFaults, reorderedFaults, bitFlipFaults,
        beforeFsyncFaults, afterFsyncFaults⟩

    if recRes.records.size > ackedCountBefore then
      inFlightSurvived := inFlightSurvived + (recRes.records.size - ackedCountBefore)
    if fullModel.size > recRes.records.size then
      inFlightLost := inFlightLost + (fullModel.size - recRes.records.size)

    -- Truncate torn tail, resync disk, and adopt recovered prefix as committed state
    disk := disk.truncateAndSync recRes.validBytes
    let mut newCommitted : Array ModelEntry := Array.emptyWithCapacity recRes.records.size
    for j in [0:recRes.records.size] do
      newCommitted := newCommitted.push fullModel[j]!
    committed := newCommitted
    if recRes.hasHead then
      hasAcked := true
      prevAckedWatermark := recRes.headSeq

  return ⟨true, "", seed, cycles, totalWrites, committed.size, disk.crashCount,
    totalRecoveries, corruptedCommitted, tornTailsTruncated, inFlightSurvived,
    inFlightLost, prevAckedWatermark, tornFaults, lostFaults, reorderedFaults,
    bitFlipFaults, beforeFsyncFaults, afterFsyncFaults⟩

end Sui.StoreDst
