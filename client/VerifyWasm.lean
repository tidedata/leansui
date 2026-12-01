import Wasm
import Sui.Bundle
import Sui.VerifyBls
import Crypto.Blake2b
import Crypto.Sha256
import Sui.ObjectVerify
import FactsWasm

/-!
# `leanverify.wasm` — Browser / Web Worker Verification Module

Pure-Lean Sui verification exported for JavaScript callers (WalrusOS Web Worker & Node):
- Committee bundle walk from genesis or trusted checkpoint (`Sui.Bundle`) with BLS12-381 checks
- Parallelizable bundle walk shard (`Sui.walkShare`) for multi-worker browser verification
- Full checkpoint verification (`Sui.verifyCheckpointBls` + `Sui.verifyOutputObjects`)
- Authenticated output-object extraction from a certified checkpoint
- BLAKE2b-256 and SHA-256 digests
- Light-mode object verification (`Sui.verifyObjectBundleBytes`, `SUIOV001`) and live committee
  advance across end-of-epoch checkpoints (`Sui.advanceCommitteeBytes`, `SUICA001`), so a browser
  can verify a single object from ~5–10 KB of gRPC data instead of a full checkpoint blob

All operations take `(inPtr, inLen : UInt32)` in Wasm linear memory, return a status code
(`0 = OK`, `1 = ERR_BAD_INPUT`, `2 = ERR_REFUSED`, `3 = ERR_NOT_FOUND`), and place the
structured result (or UTF-8 refusal message) in the output buffer readable via `out_ptr()` / `out_len()`.
See `docs/WASM.md` for the exact binary ABI specification.
-/

namespace VerifyWasm

open Sui

def statusOk : UInt32 := 0
def statusBadInput : UInt32 := 1
def statusRefused : UInt32 := 2
def statusNotFound : UInt32 := 3

def outPtrSlot : UInt64 := Rt.page 0x30
def outLenSlot : UInt64 := Rt.page 0x38

-- --------------------------------------------------------- memory / output ABI

def alloc (size : UInt32) : IO UInt32 := do
  let n : UInt64 := if size == 0 then 16 else size.toUInt64
  let p ← Rt.alloc n
  return p.toUInt32

def free (ptr size : UInt32) : IO Unit := do
  if ptr != 0 then
    let n : UInt64 := if size == 0 then 16 else size.toUInt64
    Rt.free ptr.toUInt64 n

def clear_output : IO Unit := do
  let p ← Mem.load64 outPtrSlot
  let n ← Mem.load64 outLenSlot
  if p != 0 then
    Rt.free p (if n == 0 then 16 else n)
    Mem.store64 outPtrSlot 0
    Mem.store64 outLenSlot 0

def out_ptr : IO UInt32 := do
  let p ← Mem.load64 outPtrSlot
  return p.toUInt32

def out_len : IO UInt32 := do
  let n ← Mem.load64 outLenSlot
  return n.toUInt32

def setOutput (b : ByteArray) : IO Unit := do
  clear_output
  let res ← Wasm.bytesToLinear b
  Mem.store64 outPtrSlot res.1
  Mem.store64 outLenSlot res.2

def failWith (code : UInt32) (msg : String) : IO UInt32 := do
  setOutput msg.toUTF8
  return code

-- ------------------------------------------------------- wire encoding helpers

def encodeCommittee (c : Committee) : ByteArray := Id.run do
  let n := c.keys.size
  let mut out := ByteArray.emptyWithCapacity (12 + 104 * n)
  out := Fast.push64 out c.epoch
  out := Fast.push32 out n.toUInt64
  for i in [0:n] do
    out := out ++ c.keys[i]!
    out := Fast.push64 out c.stakes[i]!
  return out

def decodeCommittee (b : ByteArray) (off len : Nat) : Option Committee := Id.run do
  if len < 12 || off + len > b.size then
    return none
  let epoch := Fast.le64 b off
  let count := (Fast.le32 b (off + 8)).toNat
  if 12 + count * 104 != len then
    return none
  let mut keys : Array ByteArray := Array.mkEmpty count
  let mut stakes : Array UInt64 := Array.mkEmpty count
  for i in [0:count] do
    let p := off + 12 + i * 104
    keys := keys.push (b.extract p (p + 96))
    stakes := stakes.push (Fast.le64 b (p + 96))
  let r := Committee.new epoch keys stakes
  if r.err != 0 then
    return none
  return some r.committee

def decodePrev (b : ByteArray) (off : Nat) : Option Prev :=
  if off + 49 > b.size then none
  else
    let seq := Fast.le64 b off
    let epoch := Fast.le64 b (off + 8)
    let eoe := b[off + 16]! != 0
    let dg := b.extract (off + 17) (off + 49)
    some ⟨dg, seq, epoch, eoe⟩

def isAllZero (b : ByteArray) : Bool := Id.run do
  for i in [0:b.size] do
    if b[i]! != 0 then
      return false
  return true

-- ---------------------------------------------------------- Op 1: bundle walk

def verify_committee_bundle (inPtr inLen : UInt32) : IO UInt32 := do
  let inp ← Wasm.bytesFromLinear inPtr.toUInt64 inLen.toUInt64
  if inp.size < 1 then
    return (← failWith statusBadInput "empty input")
  let mode := inp[0]!
  if mode == 0 then
    if inp.size < 37 then
      return (← failWith statusBadInput "truncated genesis bundle request")
    let rawAnchor := inp.extract 1 33
    let anchor := if isAllZero rawAnchor then mainnetGenesisDigest else rawAnchor
    let maxSteps := (Fast.le32 inp 33).toNat
    let bundleBytes := inp.extract 37 inp.size
    let bd := Bundle.parse bundleBytes
    if bd.err != "" then
      return (← failWith statusRefused bd.err)
    let mut w := Walk.genesis bd anchor
    if w.err != "" then
      return (← failWith statusRefused w.err)
    let mut steps : Nat := 0
    let limit := if maxSteps == 0 then bd.entries.size else maxSteps
    while !(Walk.done bd w) && steps < limit do
      w := Walk.step bd w
      steps := steps + 1
    if w.err != "" then
      return (← failWith statusRefused w.err)
    let comBytes := encodeCommittee w.committee.committee
    let mut out := ByteArray.emptyWithCapacity (52 + comBytes.size)
    out := Fast.push64 out w.epoch
    out := Fast.push64 out w.last.sequenceNumber
    out := out ++ w.last.digest
    out := Fast.push32 out (steps + 1).toUInt64
    out := out ++ comBytes
    setOutput out
    return statusOk
  else if mode == 1 then
    if inp.size < 45 then
      return (← failWith statusBadInput "truncated trusted bundle request")
    let trustedSeq := Fast.le64 inp 1
    let trustedDigest := inp.extract 9 41
    let maxSteps := (Fast.le32 inp 41).toNat
    let bundleBytes := inp.extract 45 inp.size
    let bd := Bundle.parse bundleBytes
    if bd.err != "" then
      return (← failWith statusRefused bd.err)
    let mut w := Walk.trusted bd trustedSeq trustedDigest
    if w.err != "" then
      return (← failWith statusRefused w.err)
    let mut steps : Nat := 0
    let limit := if maxSteps == 0 then bd.entries.size else maxSteps
    while !(Walk.done bd w) && steps < limit do
      w := Walk.step bd w
      steps := steps + 1
    if w.err != "" then
      return (← failWith statusRefused w.err)
    let comBytes := encodeCommittee w.committee.committee
    let mut out := ByteArray.emptyWithCapacity (52 + comBytes.size)
    out := Fast.push64 out w.epoch
    out := Fast.push64 out w.last.sequenceNumber
    out := out ++ w.last.digest
    out := Fast.push32 out steps.toUInt64
    out := out ++ comBytes
    setOutput out
    return statusOk
  else
    return (← failWith statusBadInput "unknown bundle mode")

-- -------------------------------------------------- Op 6: parallel bundle part

def verify_committee_bundle_part (inPtr inLen : UInt32) : IO UInt32 := do
  let inp ← Wasm.bytesFromLinear inPtr.toUInt64 inLen.toUInt64
  if inp.size < 48 then
    return (← failWith statusBadInput "truncated bundle part request")
  let rawAnchor := inp.extract 0 32
  let anchor := if isAllZero rawAnchor then mainnetGenesisDigest else rawAnchor
  let first := (Fast.le32 inp 32).toNat
  let stopRaw := (Fast.le32 inp 36).toNat
  let part := (Fast.le32 inp 40).toNat
  let parts := (Fast.le32 inp 44).toNat
  if parts == 0 || part >= parts then
    return (← failWith statusBadInput "invalid part/parts")
  let bundleBytes := inp.extract 48 inp.size
  let bd := Bundle.parse bundleBytes
  if bd.err != "" then
    return (← failWith statusRefused bd.err)
  let stop := if stopRaw == 0 || stopRaw > bd.entries.size then bd.entries.size else stopRaw
  let ws := walkShare bd anchor first stop part parts
  if ws.err != "" then
    return (← failWith statusRefused ws.err)
  -- Include final committee at `stop - 1` (or genesis if stop == 0) so the coordinator has it ready.
  let mut out := ByteArray.emptyWithCapacity 64
  out := Fast.push32 out ws.checked.toUInt64
  out := Fast.push32 out ws.pairings.toUInt64
  out := Fast.push32 out ws.decoded.toUInt64
  if stop > 0 then
    match Bundle.nextCommittee bd (stop - 1) with
    | some (com, prev) =>
      out := Fast.push64 out com.epoch
      out := Fast.push64 out prev.sequenceNumber
      out := out ++ prev.digest
      out := out ++ encodeCommittee com
    | none =>
      return (← failWith statusRefused "cannot decode final committee")
  setOutput out
  return statusOk

-- ----------------------------------------------------- Op 2: verify checkpoint

def verify_checkpoint (inPtr inLen : UInt32) : IO UInt32 := do
  let inp ← Wasm.bytesFromLinear inPtr.toUInt64 inLen.toUInt64
  if inp.size < 5 then
    return (← failWith statusBadInput "truncated checkpoint request")
  let flags := inp[0]!
  let hasPrev := (flags &&& 1) != 0
  let checkOutputs := (flags &&& 2) != 0
  let comLen := (Fast.le32 inp 1).toNat
  let mut pos := 5
  let mut com : Committee := default
  match decodeCommittee inp pos comLen with
  | some c => com := c
  | none => return (← failWith statusBadInput "invalid committee encoding")
  pos := pos + comLen
  let mut prep : PreparedCommittee := default
  match prepare com with
  | some p => prep := p
  | none => return (← failWith statusRefused "invalid committee BLS key")
  let mut prev : Option Prev := none
  if hasPrev then
    match decodePrev inp pos with
    | some p =>
      prev := some p
      pos := pos + 49
    | none => return (← failWith statusBadInput "truncated prev checkpoint")
  if pos >= inp.size then
    return (← failWith statusBadInput "missing checkpoint blob")
  let blob := inp.extract pos inp.size
  let v := verifyCheckpointBls prep blob prev
  if !v.isOk then
    return (← failWith statusRefused v.name)
  let ix := (index blob).idx
  if checkOutputs then
    let vo := verifyOutputObjects blob ix
    if !vo.isOk then
      return (← failWith statusRefused vo.name)
  let s := Summary.parse blob ix.summary
  let dg := summaryDigest blob ix.summary
  let mut out := ByteArray.emptyWithCapacity 96
  out := Fast.push64 out s.epoch
  out := Fast.push64 out s.sequenceNumber
  out := out ++ dg
  out := out ++ blob.extract s.contentDigest (s.contentDigest + 32)
  out := Fast.push64 out s.timestampMs
  out := Fast.push32 out ix.txs.size.toUInt64
  let mut nOut : Nat := 0
  for i in [0:ix.txs.size] do
    nOut := nOut + ix.txs[i]!.outCount
  out := Fast.push32 out nOut.toUInt64
  setOutput out
  return statusOk

-- ------------------------------------------------- Op 3: verify output object

def verify_output_object (inPtr inLen : UInt32) : IO UInt32 := do
  let inp ← Wasm.bytesFromLinear inPtr.toUInt64 inLen.toUInt64
  if inp.size < 45 then
    return (← failWith statusBadInput "truncated output object request")
  let flags := inp[0]!
  let hasPrev := (flags &&& 1) != 0
  let wantId := inp.extract 1 33
  let wantVer := Fast.le64 inp 33
  let anyVer := wantVer == 0xFFFFFFFFFFFFFFFF
  let comLen := (Fast.le32 inp 41).toNat
  let mut pos := 45
  let mut com : Committee := default
  match decodeCommittee inp pos comLen with
  | some c => com := c
  | none => return (← failWith statusBadInput "invalid committee encoding")
  pos := pos + comLen
  let mut prep : PreparedCommittee := default
  match prepare com with
  | some p => prep := p
  | none => return (← failWith statusRefused "invalid committee BLS key")
  let mut prev : Option Prev := none
  if hasPrev then
    match decodePrev inp pos with
    | some p =>
      prev := some p
      pos := pos + 49
    | none => return (← failWith statusBadInput "truncated prev checkpoint")
  if pos >= inp.size then
    return (← failWith statusBadInput "missing checkpoint blob")
  let blob := inp.extract pos inp.size
  -- 1. Full BLS12-381 certificate + transaction + effects verification
  let v := verifyCheckpointBls prep blob prev
  if !v.isOk then
    return (← failWith statusRefused v.name)
  let ix := (index blob).idx
  -- 2. Authenticate every output object against certified transaction effects
  let vo := verifyOutputObjects blob ix
  if !vo.isOk then
    return (← failWith statusRefused vo.name)
  -- 3. Locate the requested output object and return its certified BCS bytes
  let s := Summary.parse blob ix.summary
  let cpDigest := summaryDigest blob ix.summary
  for ti in [0:ix.txs.size] do
    let tx := ix.txs[ti]!
    for oi in [tx.outFirst : tx.outFirst + tx.outCount] do
      let sp := ix.objs[oi]!
      match outputRef blob sp with
      | some oref =>
        if Fast.sameAt oref 0 wantId 0 32 then
          let ver := Fast.le64 oref 32
          if anyVer || ver == wantVer then
            let objDigest := oref.extract 40 72
            let objBytes := blob.extract sp.off (sp.off + sp.len)
            let mut out := ByteArray.emptyWithCapacity (124 + objBytes.size)
            out := Fast.push64 out s.epoch
            out := Fast.push64 out s.sequenceNumber
            out := out ++ cpDigest
            out := out ++ wantId
            out := Fast.push64 out ver
            out := out ++ objDigest
            out := Fast.push32 out objBytes.size.toUInt64
            out := out ++ objBytes
            setOutput out
            return statusOk
      | none => pure ()
  return (← failWith statusNotFound "object not found in certified checkpoint outputs")

-- ---------------------------------------------------------- Op 4 & 5: hashes

def blake2b_256 (inPtr inLen : UInt32) : IO UInt32 := do
  let inp ← Wasm.bytesFromLinear inPtr.toUInt64 inLen.toUInt64
  setOutput (Blake2b.hash256 inp)
  return statusOk

def sha256 (inPtr inLen : UInt32) : IO UInt32 := do
  let inp ← Wasm.bytesFromLinear inPtr.toUInt64 inLen.toUInt64
  setOutput (Sha256.hash inp)
  return statusOk

-- ---------------------------------------------- Op 7: light-mode object verify

/-- `SUIOV001` request (see `docs/OBJECT-VERIFY.md`). On success the output is the
`verifyObjectBundleBytes` success payload without its leading `0x00` status byte. On refusal the
output is the typed error frame `code (u8, 1..16) ++ u32le(msgLen) ++ msgUTF8`. -/
def verify_object_light (inPtr inLen : UInt32) : IO UInt32 := do
  let inp ← Wasm.bytesFromLinear inPtr.toUInt64 inLen.toUInt64
  let r := Sui.verifyObjectBundleBytes inp
  if r.size == 0 then
    return (← failWith statusBadInput "empty verifier response")
  if r[0]! == 0 then
    setOutput (r.extract 1 r.size)
    return statusOk
  setOutput r
  return statusRefused

-- ------------------------------------------ Op 8: advance committee one epoch

/-- `SUICA001` request. On success the output is the next epoch's `SUITC001` committee state.
On refusal the output is the typed error frame `code (u8) ++ u32le(msgLen) ++ msgUTF8`. -/
def advance_committee (inPtr inLen : UInt32) : IO UInt32 := do
  let inp ← Wasm.bytesFromLinear inPtr.toUInt64 inLen.toUInt64
  let r := Sui.advanceCommitteeBytes inp
  if r.size == 0 then
    return (← failWith statusBadInput "empty verifier response")
  if r[0]! == 0 then
    if r.size < 5 then
      return (← failWith statusBadInput "truncated advance response")
    setOutput (r.extract 5 r.size)
    return statusOk
  setOutput r
  return statusRefused

-- ------------------------------------------------------ unified RPC dispatcher

-- ------------------------------------------ Ops 20..: facts (client/FactsWasm.lean, docs/FACTS.md)

/-- The facts WalrusOS acts on, from verified objects: `op` as in `docs/FACTS.md`. Status 4: more
objects are needed (`u32 count ++ count × 32-byte ids`). -/
def facts (op inPtr inLen : UInt32) : IO UInt32 := do
  let inp ← Wasm.bytesFromLinear inPtr.toUInt64 inLen.toUInt64
  let r := FactsWasm.run op.toNat inp
  setOutput r.out
  return r.status

def run_op (op inPtr inLen : UInt32) : IO UInt32 := do
  if op == 1 then verify_committee_bundle inPtr inLen
  else if op == 2 then verify_checkpoint inPtr inLen
  else if op == 3 then verify_output_object inPtr inLen
  else if op == 4 then blake2b_256 inPtr inLen
  else if op == 5 then sha256 inPtr inLen
  else if op == 6 then verify_committee_bundle_part inPtr inLen
  else if op == 7 then verify_object_light inPtr inLen
  else if op == 8 then advance_committee inPtr inLen
  else if op >= 20 then facts op inPtr inLen
  else failWith statusBadInput "unknown op"

end VerifyWasm

def main : IO Unit := pure ()
